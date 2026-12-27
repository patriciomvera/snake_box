import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s2715732 : Store4 := (node (node (node (node (node (lf 57349) (lf 417811) (lf 12913153249393756520526) (lf 3260715)) (node (lf 113811198713999) (lf 1040447) (lf 62129454243941) (lf 126454307012636)) (node (lf 1286173) (lf 1053962173398220994) (lf 132507191861423) (lf 1597566)) (node (lf 92919941079177) (lf 14430134419) (lf 2056315) (lf 92919941079177))) (node (node (lf 2483101701) (lf 3422871575) (lf 141302345490641) (lf 3342667)) (node (lf 5570207763) (lf 1728707) (lf 136905372803301) (lf 1925283)) (node (lf 14966546583) (lf 5436465223) (lf 8892402629997261095088) (lf 138553498501216)) (node (lf 1925307) (lf 47834259308566) (lf 68726725247036) (lf 1925307))) (node (node (lf 4764803079) (lf 16845873339) (lf 486445941139456068) (lf 3244397)) (node (lf 10537312403) (lf 6912794631) (lf 62129722662957) (lf 16912810108)) (node (lf 417827) (lf 8781650092566125265038) (lf 2023651) (lf 16108052592)) (node (lf 7449485359) (lf 136904298930391) (lf 141304224686305) (lf 7449485359))) (node (node (lf 1140924421) (lf 8389107741) (lf 61029808365607) (lf 123154966773776)) (node (lf 14429642887) (lf 468418346409820168) (lf 139104127590573) (lf 15033172035)) (node (lf 125906229469349) (lf 132506252353741) (lf 16980549813) (lf 125906229469349)) (node (lf 7583703085) (lf 68725718605853) (lf 3211535) (lf 7583703085)))) (node (node (node (lf 1106053) (lf 837768498751226002) (lf 15101321435) (lf 3211569)) (node (lf 44533509398541) (lf 12819316910) (lf 7584161895) (lf 138548935098396)) (node (lf 103914654638235) (lf 7315529805) (lf 1974385) (lf 14362173526)) (node (lf 128104447385737) (lf 14564237461) (lf 8523833435) (lf 128104447385737))) (node (node (lf 4630683653) (lf 3355754518) (lf 1153045214564909264) (lf 3277139)) (node (lf 10403094675) (lf 5167947781) (lf 1925227) (lf 1032227)) (node (lf 855771900466610318) (lf 7449731143) (lf 1007715) (lf 15772450916)) (node (lf 4094042157) (lf 135804653084887) (lf 1153060609606975724) (lf 4094042157))) (node (node (lf 10134560903) (lf 16845856923) (lf 486445941139210276) (lf 3244399)) (node (lf 12147990677) (lf 127008023109831) (lf 68726792429645) (lf 117659824472116)) (node (lf 1466531) (lf 62128917192783) (lf 2056403) (lf 16913358972)) (node (lf 11879702695) (lf 6376104027) (lf 141304157569248) (lf 11879702695))) (node (node (lf 92918464454789) (lf 103916399665309) (lf 495453140528414758) (lf 131951059927056)) (node (lf 180232) (lf 630851) (lf 1957999) (lf 15435874371)) (node (lf 6641602578041397330052) (lf 1080987069898670284) (lf 16712130791) (lf 6641602578041397330052)) (node (lf 132503030849705) (lf 68725718491165) (lf 3326235) (lf 132503030849705)))) (node (node (node (lf 1204359) (lf 29140413874196) (lf 14967070935) (lf 3293509)) (node (lf 6493974569610265067656) (lf 491568) (lf 8121032805) (lf 548899)) (node (lf 103914386137229) (lf 3984911095072614285324) (lf 62129722499121) (lf 138552827412566)) (node (lf 10994736881380318609442) (lf 1098997070428668052) (lf 16846119099) (lf 10994736881380318609442))) (node (node (lf 13221601413) (lf 2031796) (lf 9445746397715736690848) (lf 3293533)) (node (lf 1220629) (lf 13758931077) (lf 1007723) (lf 1597608)) (node (lf 999903581619536014) (lf 4058707078566841466894) (lf 811059) (lf 15301853284)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 1153060609204256956) (lf 15906250925))) (node (node (lf 13355835527) (lf 8389107771) (lf 130307497435301) (lf 3187075)) (node (lf 188435) (lf 963883583311200390) (lf 110016824881924623630434348) (lf 12080472116)) (node (lf 55528357404677) (lf 53331750395921) (lf 1728691) (lf 138554572243056)) (node (lf 12819226791) (lf 8255168603) (lf 3195139) (lf 12819226791))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 131407143297191) (lf 10940022812)) (node (lf 10537361555) (lf 1695949) (lf 69826572574799) (lf 1597547)) (node (lf 6912532487) (lf 6107619411) (lf 17249018103) (lf 6912532487)) (node (lf 132503030833297) (lf 1826911) (lf 3326245) (lf 132503030833297)))) (node (node (node (lf 1597587) (lf 12685058213) (lf 53332622934096) (lf 3195211)) (node (lf 7674638256168252850312) (lf 680003) (lf 128108608659625) (lf 15033720928)) (node (lf 846764701413179532) (lf 13758931085) (lf 508966138500743216) (lf 15033262176)) (node (lf 1433763) (lf 52232641470535) (lf 68726792364093) (lf 1433763))) (node (node (lf 7231862348606289805445) (lf 8254890043) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 3557007381) (lf 5839118407) (lf 2056427) (lf 15436415078)) (node (lf 15100813457) (lf 14966972615) (lf 2056437) (lf 136354877866086)) (node (lf 15906218125) (lf 9076798002144061472918) (lf 69827176415294) (lf 15906218125))) (node (node (lf 7305658333200028598407) (lf 4094074909) (lf 9003056068993060733092) (lf 98965710602256)) (node (lf 712727) (lf 7047012361) (lf 132507057823917) (lf 138550545711156)) (node (lf 99517413531813) (lf 101553901350691461298487312) (lf 2040053) (lf 16912466044)) (node (lf 1450033) (lf 16846119067) (lf 3293443) (lf 1450033))) (node (node (lf 9731956871) (lf 1564735) (lf 9076843046387410583718) (lf 13087506460)) (node (lf 120409073885339) (lf 1695939) (lf 110620845065368920025317422) (lf 16644595832)) (node (lf 127004935774343) (lf 1761491) (lf 17249018089) (lf 127004935774343)) (node (lf 434227) (lf 69825498701911) (lf 3326247) (lf 434227))))) (node (node (node (node (lf 548869) (lf 12550840499) (lf 12913288357932669026382) (lf 3309867)) (node (lf 11745222791) (lf 8523341871) (lf 66527500755045) (lf 15771861020)) (node (lf 33537050976269) (lf 1679437) (lf 131407143362735) (lf 123159664394326)) (node (lf 11879653543) (lf 14698569875) (lf 8523849851) (lf 11879653543))) (node (node (lf 4630585349) (lf 4228177943) (lf 123710025113761) (lf 3293521)) (node (lf 1812127763) (lf 1859779) (lf 132506789388457) (lf 16107462768)) (node (lf 14966546575) (lf 6376005711) (lf 9445818464107209818288) (lf 15033417824)) (node (lf 1053944579064430754) (lf 51682885550102) (lf 141304224768237) (lf 1053944579064430754))) (node (node (lf 2617434119) (lf 12819325083) (lf 486445941139456036) (lf 3309933)) (node (lf 12147925139) (lf 56630687948871) (lf 68727060930637) (lf 1376382)) (node (lf 811043) (lf 1712209) (lf 2023635) (lf 16643981419)) (node (lf 4228243495) (lf 16711950553) (lf 141303956250849) (lf 4228243495))) (node (node (lf 73733) (lf 68723570810925) (lf 56631493189671) (lf 125353990062096)) (node (lf 1543675913) (lf 57179302821896) (lf 8855504637150434525356) (lf 15033983072)) (node (lf 125905424130181) (lf 123709085556881) (lf 2007269) (lf 125905424130181)) (node (lf 7583703057) (lf 68725987057741) (lf 3326223) (lf 7583703057)))) (node (node (node (lf 1204357) (lf 1482805) (lf 123710025162959) (lf 3277117)) (node (lf 360297316978098184) (lf 4161241136) (lf 8121032807) (lf 10470015004)) (node (lf 86322065875085) (lf 6241755205) (lf 62129856946257) (lf 15772336214)) (node (lf 8560081976655523119240) (lf 134154915823812) (lf 8523833403) (lf 8560081976655523119240))) (node (node (lf 4630814725) (lf 4161060886) (lf 1013431976446263456) (lf 3342675)) (node (lf 12013707411) (lf 6778560517) (lf 893035) (lf 1335422)) (node (lf 999887088542466190) (lf 5302181903) (lf 1007699) (lf 131956697071716)) (node (lf 7315267629) (lf 135804250415303) (lf 1153060609606975676) (lf 7315267629))) (node (node (lf 11208302727) (lf 1548349) (lf 125909316706469) (lf 3285391)) (node (lf 12147925125) (lf 118211393151111) (lf 68726792429613) (lf 123157382692916)) (node (lf 1859747) (lf 6510223437) (lf 2056371) (lf 1032299)) (node (lf 12819243183) (lf 6241869907) (lf 141303889133792) (lf 12819243183))) (node (node (lf 9887797121270329483268) (lf 139100906021045) (lf 468430992672604198) (lf 136349106503696)) (node (lf 163848) (lf 647235) (lf 69826572574823) (lf 15436636262)) (node (lf 8412526040113556504708) (lf 1008921229322190992) (lf 16712130775) (lf 8412526040113556504708)) (node (lf 132503030849681) (lf 12839492374438441861196) (lf 3178789) (lf 132503030849681)))) (node (node (node (lf 1335431) (lf 32988905898004) (lf 14967038159) (lf 3293511)) (node (lf 7674566190327676371080) (lf 1597507) (lf 8121098345) (lf 1335363)) (node (lf 720662262378037388) (lf 14027432133) (lf 508967238281003088) (lf 14362329174)) (node (lf 1433773) (lf 134154513055892) (lf 1135045110511911098) (lf 1433773))) (node (node (lf 11074183301) (lf 2031784) (lf 1153045214162190496) (lf 3211615)) (node (lf 1946329107) (lf 15369543813) (lf 1941739) (lf 14362673238)) (node (lf 999903581216882830) (lf 14027448519) (lf 679987) (lf 15435915366)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 69826438225983) (lf 12684992677))) (node (node (lf 11208417415) (lf 68723570860085) (lf 9003074085041039229124) (lf 3219847)) (node (lf 5838659603) (lf 1035941177349128326) (lf 110016824868412175078228012) (lf 15772057652)) (node (lf 55528894275589) (lf 7584096337) (lf 9224480056518695862450) (lf 16107159664)) (node (lf 16040452263) (lf 16846151899) (lf 3227907) (lf 16040452263))) (node (node (lf 918828891648401540) (lf 139100905971869) (lf 9076870068535266394310) (lf 11275567132)) (node (lf 12550643867) (lf 1679555) (lf 69826572574767) (lf 16107044931)) (node (lf 10847144907794593103878) (lf 5839151123) (lf 16712130777) (lf 10847144907794593103878)) (node (lf 132503030800529) (lf 53332690034775) (lf 3211559) (lf 132503030800529)))) (node (node (node (lf 873787397950718084) (lf 12685058197) (lf 6510329948) (lf 3244363)) (node (lf 7674638256168252833928) (lf 811075) (lf 136905372803303) (lf 15302156388)) (node (lf 10805797007) (lf 15906480269) (lf 141303419363565) (lf 15772418144)) (node (lf 1532079) (lf 52232641470487) (lf 68727664902236) (lf 1532079))) (node (node (lf 1105927) (lf 4501284810151336230938) (lf 15504023779) (lf 3342687)) (node (lf 3556941829) (lf 6912860231) (lf 1941613) (lf 1925288)) (node (lf 123705863938193) (lf 16040714439) (lf 2007267) (lf 138553901154406)) (node (lf 1433647) (lf 9076798001593970114710) (lf 69826371108926) (lf 1433647))) (node (node (lf 1122313) (lf 8389107765) (lf 9003074083391570215076) (lf 9664225296)) (node (lf 5838659603) (lf 5436383241) (lf 139104396091597) (lf 12080627764)) (node (lf 95119098552453) (lf 132506252353743) (lf 16712114357) (lf 95119098552453)) (node (lf 3288719377) (lf 1126021967331868826) (lf 3326211) (lf 3288719377))) (node (node (lf 113809185431687) (lf 516155) (lf 9076870068535266164902) (lf 117658213859356)) (node (lf 12550627475) (lf 1794255) (lf 110621361578709332567638062) (lf 16912449603)) (node (lf 127005338427527) (lf 1794259) (lf 17249018073) (lf 127005338427527)) (node (lf 3959857203) (lf 69825498701903) (lf 3162411) (lf 3959857203))))) (node (node (node (node (lf 155655) (lf 12148170899) (lf 12913288357382577635406) (lf 3326251)) (node (lf 927837190414786694) (lf 8523341883) (lf 7047274597) (lf 131951865233436)) (node (lf 51131384569877) (lf 5436448837) (lf 1080995317913600174) (lf 125358687682646)) (node (lf 128104984289445) (lf 14564352197) (lf 8389615707) (lf 128104984289445))) (node (node (lf 1409392645) (lf 4161159206) (lf 141302345441489) (lf 3162451)) (node (lf 5570224147) (lf 1613893) (lf 136904835899561) (lf 16644333688)) (node (lf 14966841499) (lf 7449747535) (lf 9445818464106941382832) (lf 126459138850916)) (node (lf 1417261) (lf 423386199232135190) (lf 141304224768189) (lf 1417261))) (node (node (lf 4764917767) (lf 16845889723) (lf 468429893160960036) (lf 3342701)) (node (lf 99516339626117) (lf 56630687883271) (lf 68727060930605) (lf 12080144436)) (node (lf 1351843) (lf 6510223439) (lf 2023603) (lf 16644923512)) (node (lf 7449468967) (lf 136354476007638) (lf 141304157634800) (lf 7449468967))) (node (node (lf 139273) (lf 68723570745373) (lf 61029808136231) (lf 126453501706256)) (node (lf 180244) (lf 57179973926920) (lf 9298240007368015970476) (lf 15301640259)) (node (lf 125906229502117) (lf 132505178579089) (lf 16443547829) (lf 125906229502117)) (node (lf 11216124826914795126800) (lf 53332555702301) (lf 3227925) (lf 11216124826914795126800)))) (node (node (node (lf 1335429) (lf 32988906012708) (lf 15101321431) (lf 3350935)) (node (lf 97316510998665) (lf 507964) (lf 66528037642341) (lf 1376419)) (node (lf 103914386186381) (lf 7315497029) (lf 62129856946225) (lf 131955757547606)) (node (lf 385069) (lf 118761350267028) (lf 16980599003) (lf 385069))) (node (node (lf 9463472261) (lf 16711590057) (lf 1153045214564909216) (lf 3178845)) (node (lf 12013756563) (lf 11953940561512599404548) (lf 909419) (lf 12080971828)) (node (lf 999903581619568790) (lf 7449862223) (lf 1007667) (lf 136354743648356)) (node (lf 7315234853) (lf 119311441649815) (lf 1153060609606910140) (lf 7315234853))) (node (node (lf 13355786375) (lf 4094124085) (lf 130307766132933) (lf 3342703)) (node (lf 810733704834072708) (lf 127007486173319) (lf 68726792233005) (lf 125356405981236)) (node (lf 1351717) (lf 7583965261) (lf 1859795) (lf 1925246)) (node (lf 11879702671) (lf 8255152219) (lf 3162371) (lf 11879702671))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 495453140528185382) (lf 138548129792016)) (node (lf 1269787) (lf 745539) (lf 62129856897103) (lf 876611)) (node (lf 1368103) (lf 1080978823360118928) (lf 16577781975) (lf 1368103)) (node (lf 97318390276241) (lf 12839366271999406604316) (lf 3227941) (lf 97318390276241)))) (node (node (node (lf 1597575) (lf 12148170901) (lf 1008928926708973774) (lf 3342663)) (node (lf 7674638247921714299016) (lf 565315) (lf 132506789404901) (lf 1597603)) (node (lf 846764701413228692) (lf 15906513101) (lf 508967238281003056) (lf 125359358771296)) (node (lf 1532077) (lf 134154915709076) (lf 2072701) (lf 1532077))) (node (node (lf 13221666949) (lf 4228358203) (lf 1859683) (lf 3244383)) (node (lf 3556941843) (lf 1026932878448541828) (lf 1958123) (lf 15033761888)) (node (lf 10805813393) (lf 14966989007) (lf 67076786634802) (lf 15772467302)) (node (lf 15906218149) (lf 9076798002144061571222) (lf 69827176546398) (lf 15906218149))) (node (node (lf 13355901063) (lf 68723570860061) (lf 9003074085041039229092) (lf 10939924496)) (node (lf 188423) (lf 4765294601) (lf 139104396091621) (lf 131953475846196)) (node (lf 10773132750418740527108) (lf 6510223377) (lf 16980582645) (lf 138555109113976)) (node (lf 16040583343) (lf 14967070875) (lf 3252619) (lf 16040583343))) (node (node (lf 918828892453707908) (lf 139100905906333) (lf 9076870068535266394278) (lf 98966515908636)) (node (lf 14698127515) (lf 1794253) (lf 69826438291535) (lf 16107724912)) (node (lf 96218610196615) (lf 6107586579) (lf 17249018101) (lf 96218610196615)) (node (lf 1080961229026328744) (lf 69825498701915) (lf 3227943) (lf 1080961229026328744)))) (node (node (node (lf 1089541) (lf 12148056213) (lf 6510329936) (lf 3260747)) (node (lf 1204243) (lf 1614019) (lf 132506789404841) (lf 15436374118)) (node (lf 14966595739) (lf 1062963875027648652) (lf 9445818464107210014928) (lf 131956428636256)) (node (lf 1925295) (lf 51682885648454) (lf 68727664902204) (lf 1925295))) (node (node (lf 1543577607) (lf 12685107379) (lf 8634112179769926238370) (lf 3342691)) (node (lf 10182836931262867980292) (lf 6912925767) (lf 68727060930661) (lf 16107503728)) (node (lf 303139) (lf 13893165199) (lf 2007251) (lf 15436071014)) (node (lf 3288719399) (lf 15101272279) (lf 141304224751857) (lf 3288719399))) (node (node (lf 1140924423) (lf 4094009373) (lf 9003074085041038983332) (lf 13087408144)) (node (lf 5838659591) (lf 57179973926980) (lf 139104396091565) (lf 14362001475)) (node (lf 125905692598437) (lf 123709085573265) (lf 16980549861) (lf 125905692598437)) (node (lf 7583703087) (lf 68725987057755) (lf 3350935) (lf 7583703087))) (node (node (lf 11745239183) (lf 8523341883) (lf 9076870067985174806694) (lf 123155772080156)) (node (lf 14698111123) (lf 1925327) (lf 132507192058063) (lf 16913031292)) (node (lf 783718705347707014) (lf 1728659) (lf 16712016089) (lf 783718705347707014)) (node (lf 3557187603) (lf 69825364451415) (lf 3195179) (lf 3557187603))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824083) (lf 123710025195735) (lf 3178801)) (node (lf 1187857) (lf 8523341871) (lf 66528037642343) (lf 136349911810076)) (node (lf 414364153013288972) (lf 6241787981) (lf 1076488969238724782) (lf 126458199326806)) (node (lf 15637749925) (lf 14161584277) (lf 8389615675) (lf 15637749925))) (node (node (lf 2483200005) (lf 4161159190) (lf 141302345375905) (lf 3227987)) (node (lf 10134659219) (lf 6778626117) (lf 136905372803241) (lf 16912769148)) (node (lf 14966513807) (lf 6375989319) (lf 9445818463007429755056) (lf 15301697636)) (node (lf 3288703013) (lf 122610110881991) (lf 139105067180221) (lf 3288703013))) (node (node (lf 4765048839) (lf 12550824091) (lf 486444291670442020) (lf 3211631)) (node (lf 10537312389) (lf 98531217821735768159698950) (lf 62129722466349) (lf 13087703092)) (node (lf 1368227) (lf 7583965263) (lf 2056419) (lf 16912449643)) (node (lf 7449600047) (lf 1794139) (lf 141304157634784) (lf 7449600047))) (node (node (lf 92918464454791) (lf 95509714816837451367415836) (lf 495453140528414790) (lf 15771762704)) (node (lf 1476558856) (lf 57179973910536) (lf 9298226494919463764140) (lf 15302418532)) (node (lf 125906229436549) (lf 132506252353681) (lf 2007221) (lf 125906229436549)) (node (lf 97318524493969) (lf 68725987057693) (lf 3277077) (lf 97318524493969)))) (node (node (node (lf 1597573) (lf 32988906012692) (lf 15101321423) (lf 3178821)) (node (lf 114908697043081) (lf 507952) (lf 7584161893) (lf 12080930868)) (node (lf 103914654638229) (lf 7315628109) (lf 62129856716849) (lf 136353804124246)) (node (lf 483373) (lf 134154915823764) (lf 16980598971) (lf 483373))) (node (node (lf 13221568645) (lf 1474728) (lf 1153045214564843680) (lf 3277149)) (node (lf 7748434236364146507923) (lf 15369609413) (lf 876643) (lf 1376323)) (node (lf 999903581619568782) (lf 7449731087) (lf 811091) (lf 138553766936676)) (node (lf 7315365933) (lf 135804250415255) (lf 1139548161054703804) (lf 7315365933))) (node (node (lf 11208351879) (lf 4094124061) (lf 128108474179749) (lf 3252619)) (node (lf 1237015) (lf 127008023044231) (lf 110016382146554406048989228) (lf 126455917625396)) (node (lf 55528894341157) (lf 62128917192781) (lf 1859763) (lf 136355548954736)) (node (lf 16040468655) (lf 6376087635) (lf 3187075) (lf 16040468655))) (node (node (lf 95118293082253) (lf 103915996946589) (lf 128108608413863) (lf 9664708624)) (node (lf 1270064574820999186) (lf 12175328519692063703106) (lf 62129856897071) (lf 1925187)) (node (lf 6912598055) (lf 1728595) (lf 2039929) (lf 6912598055)) (node (lf 132503030833321) (lf 12839492372788972978204) (lf 3309861) (lf 132503030833321)))) (node (node (node (lf 1335443) (lf 103915996995749) (lf 1843297) (lf 3162443)) (node (lf 7674638256168252850316) (lf 581699) (lf 136904835916005) (lf 14362632278)) (node (lf 846763051944411276) (lf 15906480325) (lf 508967238012370992) (lf 126458870415456)) (node (lf 1925293) (lf 1761367) (lf 68727732019293) (lf 1925293))) (node (node (lf 13221798021) (lf 4094124083) (lf 6913040483) (lf 3293535)) (node (lf 1946329093) (lf 1630279) (lf 1925347) (lf 15302197348)) (node (lf 15100813469) (lf 16040730831) (lf 2023669) (lf 131956831289446)) (node (lf 15906349229) (lf 9076770979996205891734) (lf 69827176546366) (lf 15906349229))) (node (node (lf 13356032135) (lf 4094074925) (lf 8707908163813707907236) (lf 11275468816)) (node (lf 5838659591) (lf 5436399625) (lf 132507057823949) (lf 136351522422836)) (node (lf 10773348923200854310916) (lf 7583965201) (lf 16712114405) (lf 16644030584)) (node (lf 8781505959783715618958) (lf 14698569883) (lf 3260675) (lf 8781505959783715618958))) (node (node (lf 1216014783430647814) (lf 851282596235411612) (lf 8781695141208057757862) (lf 10469531676)) (node (lf 120407060603027) (lf 1925325) (lf 69826438291503) (lf 16643981379)) (node (lf 127005338443943) (lf 12470404365078690807826) (lf 16712114409) (lf 127005338443943)) (node (lf 1466419) (lf 53332690001999) (lf 3309863) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 6510313552) (lf 3293515)) (node (lf 1543675923) (lf 1630403) (lf 136904835915945) (lf 1335403)) (node (lf 14966595727) (lf 1695823) (lf 9445818464107210014896) (lf 136354475212896)) (node (lf 1532067) (lf 51682885648406) (lf 68727664771132) (lf 1532067))) (node (node (lf 2617319431) (lf 12685107355) (lf 1876069) (lf 3178861)) (node (lf 99516339626131) (lf 5839052807) (lf 62129722662989) (lf 16644374648)) (node (lf 319523) (lf 16040845519) (lf 2056439) (lf 16107044971)) (node (lf 4228259887) (lf 16711885015) (lf 141304224751841) (lf 4228259887))) (node (node (lf 73735) (lf 8389107757) (lf 1892455) (lf 117657408552976)) (node (lf 14429642899) (lf 43985163288584) (lf 139104127590605) (lf 14362894422)) (node (lf 99517145063557) (lf 132505178595473) (lf 2072821) (lf 99517145063557)) (node (lf 3288702993) (lf 53332555816989) (lf 3178765) (lf 3288702993))) (node (node (lf 13892722831) (lf 516143) (lf 1908841) (lf 125354795368476)) (node (lf 981886983818403986) (lf 1794243) (lf 132507192058031) (lf 1032259)) (node (lf 11342766245) (lf 14698602707) (lf 9445854497302812360920) (lf 11342766245)) (node (lf 483379) (lf 69825364418639) (lf 3244331) (lf 483379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16ba3adc2bd0739 0x160c2dc475d8496 0x4c402a83408ebf 0x1d860e581cf081e) (w 0x16b62d885390b59 0x115e22b853b08b9 0x17342e785eb02ad 0x153c23a4157800e)) (q (w 0x364072445d8a8a 0x1d8e27585b68b63 0xc0403a807b0129 0x135401a82b48ecb) (w 0x16342d4838b071e 0x3a23b3c37b0abe 0x14b4113476980ca 0x1db6299839e8ed7))) (q (q (w 0xe3c01a80c10035 0x14f41c6476f8716 0x15241c7438d872a 0x89a1cac55f0b52) (w 0x150c1dc453d83f2 0x2e410743b38766 0x1b323b8c2590773 0x1dce36a86d909aa)) (q (w 0x119a3bac53f0b51 0x194c30c4777886e 0x1dee2aa857e8ef3 0x17f23bec5590afd) (w 0x1354229477f8ca6 0x1e0e2c185b48f03 0x16d23c2c40d0769 0x1e261ce87878a56)))) (q (q (q (w 0x68a3c5c5830b6d 0x5140ac81610e52 0x1e3e14085b88f1b 0x5e402c47918b06) (w 0x1e560fc82108f27 0x1e5e2ad85550db1 0x187a3ccc4d50b59 0x64417786030c72)) (q (w 0x1e76061801a8f37 0xcae195832f0f11 0x1812197c24b0b55 0xe3a302c1910bba) (w 0x15842d5478986f2 0x163c0d1479f84e6 0x1e8e27585ba8f43 0x6a3d2c55f071d))) (q (q (w 0x6a37cc6a50df2 0x16242dc47a781e2 0x1eae2c683da8f53 0xf6a301c6030321) (w 0x1e721c1c38301ee 0x12f42d0479d8196 0x1ebe0ec82908f5b 0xa3a3d8c5830b3d)) (q (w 0xa0411247b38502 0x1ede12d87b08f6b 0xce43dcc3d50829 0x17ea3ddc1310252) (w 0x1ac0c885df0ca2 0x177e2c8855280d7 0xfe43dec3530839 0xbbc3bc86468f7f))))) (q (q (q (q (w 0x1dba3e1c4f90f83 0x51c14f82d106f2 0x14b43c7476f80ae 0xfe43e3c7b50f8b) (w 0x1f2e0fc82248f93 0x1c2ff864f0ba5 0x11640da84e48f9b 0x9c40d147cf88a6)) (q (w 0x7e410647d184d6 0x1f5629484428fa7 0xf6a3ebc3f90739 0xa043e547d981ea) (w 0x1f7629882248fb7 0x9d613682750345 0x4c409582430511 0x176e2ee85da8487))) (q (q (w 0x166a2eec205015d 0x5b43ed47df8b06 0x1f8e14f82d08fc3 0x83a3f2c5570afd) (w 0x1fa60fc87e784b6 0x8aa3f5c353083d 0xefc2bf47ed81b2 0x96c14647ef8ab2)) (q (w 0x1fce3ed86c88fe3 0x5b40a3817d045a 0x1fd40bb86b28feb 0xe8a3fac0570e26) (w 0x1fe61fc87f781b2 0x16723fdc16d0f91 0x4d433b47fd898a 0x1fec3fa47ff8cb6)))) (q (q (q (w 0x1f243a947fb8d86 0xa7c16883330a4a 0x200e286859c9003 0x201606c81f90451) (w 0x2004403c7bf0db6 0x1fd43fd822d0306 0x11bc238805702da 0x1fd623785690fde)) (q (w 0x174e2ea85d3000d 0x166a2eac55708a5 0xdfc2ef47fb897a 0x2006302864c8bbf) (w 0x166a404c0cf01c9 0x5dc0d1480b861a 0x1f363e68190901b 0x83a407c355083d))) (q (q (w 0xd4c16e48118a5a 0x17fe2ff81909027 0xbba40ac5290881 0x9a40d1461b8c36) (w 0x14ac2cf426f84de 0x206624782dc902f 0x206e3ac85bd0ea5 0x14940e4818302f9)) (q (w 0x8b4361481d828e 0x208611686da903f 0x195a411c1e30f65 0x138422a482580ca) (w 0x20a629685b8904f 0x17362e785cd000d 0x1fea2e7c0d90741 0x1ed4389482b8b06)))))) (q (q (q (q (q (w 0x20be16d841c905b 0x2002418c7ef0fc5 0x16e40e384f904fa 0x18c07548018b6a) (w 0x20d63df86c29067 0xb44199881d0d79 0x11bc02b8397053e 0xb4240ec83508e2)) (q (w 0x20d614f85250666 0xadc3fb83f90ea5 0x60c4038397106a 0x15c0b6881d045a) (w 0x20b20c1c46f08e2 0xefc364847183f2 0x8b42bf818302da 0x201e2aa846f0ad2))) (q (q (w 0x201c40ec3bf0d65 0x11bc2b4857f0306 0x5b43f941838aaa 0x2c41c747f387f2) (w 0x6c01a838a900f 0xde41da838f014e 0x51c2b4829f077e 0x1fcc416c55500ae)) (q (w 0xa9416f47f387e2 0x143e287841c906b 0x1fce0b687f30f8d 0x1c4c41bc0d90451) (w 0x7e43de83f1105a 0x1fcc36d881b02da 0x1e223f9c1830b2a 0xa7c168882d877e)))) (q (q (q (w 0xfe420e42d18aaa 0xb441a982c90d66 0x51c02b879d0d7a 0x1fcc40f822d053e) (w 0x8a20c1c1830b7a 0x364168c3a10a66 0x1e2415b86b30fe7 0x156c0b687f50af6)) (q (w 0xa7c0a380570f3a 0xacc22c479d845a 0x20ee2ab84549073 0x18ca41ec0bb01d5) (w 0x1f8a3bfc1910efe 0x3c408a483f80ae 0x210e0f182909083 0x2116107852d0b3d))) (q (q (w 0x1dba423c0b90fcd 0x1dbe2ac883f077e 0x1dbc16487f30e25 0x20fe3f0816d056e) (w 0xee441f87e10d15 0xed21dcc1f904b6 0x2e43de83f11012 0xefc1bc876f0d12)) (q (w 0x20fe0c185690592 0x206c41f87f30e21 0x60c0b682b70772 0x1b43d343b98fc2) (w 0x1e9e1c48119022a 0x19ca3f0c1f9108d 0x19ba41fc41b07ce 0x2c41c94849826a))))) (q (q (q (q (w 0x1acc1fc86c29097 0xee43f986c8909b 0xb243ce82b702da 0x1ec436d47f58fea) (w 0x19d436c83e704c2 0x1e740c183b90ede 0x15c23787f51062 0x16f429241838ad2)) (q (w 0x11be07a81148773 0x154a3b7c3790769 0x16723cec249048e 0x18ca3fac4c504c6) (w 0x10143bcc2ef0ef2 0x214612d859c909f 0x9841484853897a 0x215e11686b490ab))) (q (q (w 0x21661d0852f08cd 0x16d242dc07d0131 0x10ec23c485d89d6 0xec242fc569092e) (w 0x101c1d848618816 0xcec282486386fe 0x13d427b879a90cb 0x21a6297846a90cf)) (q (w 0x10b2435c52908cd 0x12f42ce486d880e 0x21a643483a090df 0x11aa438c2bd0745) (w 0xef43b74873856e 0x21d615284448edf 0x1c3243bc0f30229 0xaf41d04879857a)))) (q (q (q (w 0x21f6026847890f7 0x1a43fc56d08f9 0x15b423c45db8bb6 0x145a440c43b092a) (w 0x11a21abc35709d6 0x13ac28a4883886e 0x221e1b3809a910b 0x222615e843708d5)) (q (w 0x16a2445c43b08e5 0x984340488d889a 0x524104488f8e76 0x164e25c85928413) (w 0xb4a283c4b50a0d 0xa8c21e42d3853e 0xad614e82b4887b 0x14120bec14702f9))) (q (q (w 0x12cc2714505896a 0x139625984e489c7 0x5a2273c4b309cd 0x5140b54169828a) (w 0x1fbe2b587ee82d7 0x134a432c4b510c9 0x12ac26844d38956 0x133e25584ce89a3)) (q (w 0xdda0b9c13f02e5 0xa5415643778532 0xb1e14b82c6855b 0x13ea0aac13d02a9) (w 0x12b427c44fb895a 0x10e6257843889f3 0x20e2413c55d104d 0x121444448398ac6))))))) (q (q (q (q (q (q (w 0x1d9e17f87669113 0xcaa448c55f0eb9 0x12b4433432b87fe 0x7360e6876090cf) (w 0xd5a3b0c29d0f4d 0x543b243578912 0x4f609e81568ecb 0x1a0abc5d9000d)) (q (w 0x175c00345d18ba2 0x175e2fd8190800f 0x6422ecc5fd0321 0x185c17741918c02) (w 0x17f630c82ee8bf7 0xbba300c61d05dd 0x188417746178c3e 0x1866313837685df))) (q (q (w 0xdda30ec62906ed 0x18941bb461f8c56 0x10e631e843886ef 0x17ea2ebc6510bad) (w 0x19441bb45fb8ca2 0x174632985d086ef 0x17f22ecc6530bb1 0x193c2f245fd8ca6)) (q (w 0x17b632785ec8bcb 0x18622fac64f0be9 0x192c00346198c9e 0x6463258190800f) (w 0x1842300c64b0c01 0x18e430946118c72 0x188631c86228c27 0x18da311c6390c61)))) (q (q (q (w 0x18e40ab46258c72 0x185e31c861682af 0x17c22f1c60d0bc5 0x18342f445f18c1a) (w 0x17e630685f88bd3 0x6a17cc2f90035 0xa7400d42a18542 0x1836378801a853b)) (q (w 0x6a149c2930035 0xa8c00d429f853e 0xbce179801a8547 0x6a17fc2ff0035) (w 0x1b9c00d46278d62 0x18ae37e801a8c53 0x6a318c7010035 0x1b7c00d46378dea))) (q (q (w 0x18f6375801a8c73 0x6a325c6e30035 0x197400d464f8d8e 0x6e33c801a8ca3) (w 0xc0200cc0190601 0x3c18046538d2a 0x5600a8300801f 0x10f2180c6a10ca5)) (q (w 0x1a7c306443d8296 0xa4e34982928c1b 0x10e2151c14b0545 0x1a3431341438286) (w 0x189e34d86288873 0x18c2314c6a70c55 0x1a8c31b462b8d56 0x18de34b86388c63))))) (q (q (q (q (w 0x192a31cc69d0c79 0x1a3c327463d8d32 0x193e32a86508c97 0x1d9a00dc6710035) (w 0x4d43b0465185ea 0x195600487648ca7 0x1f3232ec4bb08b5 0x1be233cc1fd03f6)) (q (w 0x1d1400780150032 0x138c0db85aa8d2b 0xe3418b85490d43 0x1ac61ca855f071e) (w 0x174a363c1f9041d 0xe7c1d18373057e 0x1b5427586ce8dbf 0x1b9e0f1828e8dc7))) (q (q (w 0x1cda375c4910e61 0x19d2378c483091a 0x16a237ac25b04c2 0xd6c21446a18d42) (w 0x1c0624886cc8dfb 0x166a3b0c4910e5d 0xb9a3b2c4430a52 0x6c43d0476786a6)) (q (w 0x174a3d0c5ad0b56 0xfd43d447a781a2 0xd241a782ee8f53 0x28e05180ee8693) (w 0x1f62077c4bf0a25 0x1f362c6841106fe 0xe04449c0df015d 0x2fe05f80f1040a)))) (q (q (q (w 0x134e30b864309a5 0x34444ac201044d 0x22661fa841a912f 0x16aa44dc533044d) (w 0x644305489d8b1e 0x1c2f3426784ce 0x182e1ef88988bcf 0xa4a44cc31900e9)) (q (w 0xe3a44fc0c30196 0x228e2b088a18192 0x1a52452c0cb071d 0x55a453c4130822) (w 0x13ac23348a98166 0x26a456c4371157 0x14b411248af80da 0x3c00a862a9163))) (q (q (w 0x1bc04848b38e9a 0x110c39848b580f2 0x22e61968512916f 0x11023d3c0d50f4d) (w 0x1b9437d88bb897a 0x1d1a45ec2950536 0x22fe25584b10b3a 0xad2460c58310dd)) (q (w 0x4641c983190062 0x166a461c5670192 0x7fc29a48c58962 0x23262c3859e918f) (w 0x232e06f80e10df1 0x23360df81c10b6d 0x1342467c0b101d5 0xc24468c5fb0c7e)))))) (q (q (q (q (q (w 0x2342469c4ab0356 0x23560d588d18956 0x6fc0de88b11199 0x235e0d584d09163) (w 0x23660df81bd0455 0x1682462c4ab1189 0x94446448db8352 0xc1440a859a9193)) (q (w 0x179c05e48dd8992 0x237e022846a8bcf 0x23860e081bd1105 0x119a471c4370885) (w 0x237a472c327065a 0x10dc22048df8086 0x23a61a2861a91cf 0x23ae185830f0891))) (q (q (w 0x174c31780b307dd 0x16aa476c61b0c02 0x2352477c21f0a96 0x181432248d5861e) (w 0x16d246bc4ab11ae 0x16e2478c4b1095a 0x1102479c27d0b16 0x158447748f5861e)) (q (w 0x23de21b88de91df 0xa3247cc3790725 0xc942da48fb8496 0x167247ec3fb083a) (w 0xa3247fc4cb0352 0x20542ce490184fa 0x240e04f85e6902b 0xb9a482c0370539)))) (q (q (q (w 0x1f5447f490786aa 0x5431348ff8996 0x236a484c00f0032 0xa9447c48db8356) (w 0xde406483929217 0x24160a28904921b 0x243e15b83f10765 0x16da488c3fb0b71)) (q (w 0xd7c04b49138b16 0xb241a0491580fe 0x104c03f835f09fa 0x246632684f8922f) (w 0x18da480c2511201 0x1c2c00c800f002a 0x94413d828c9237 0x247e479879a923b))) (q (q (w 0x89a490c58f0b5d 0xaac17147c58f8a 0x11cc0e981a29247 0x13742a3858f08f2) (w 0xe3a492c5ad0b56 0x13fc23d49278186 0x24ae15282e29253 0xad2496c0151209)) (q (w 0x9842cf492f801e 0xfd430b493187ce 0xfd430d493387f6 0x64459493587f6) (w 0xd4420f48b38e9a 0x24e61f3841a926f 0xeea49dc3550839 0x6a49ec0cf056e))))) (q (q (q (q (w 0xa7a49fc0c90196 0x16142cd49418186 0x24fe061893e9287 0x5f23e2c2810f89) (w 0x251623c847303a6 0xec44a3c3f10839 0x252e2c187629293 0x4624a6c3810541)) (q (w 0x1f404b494f80e2 0x1e4048495183d6 0x241e032890692a7 0xd1416e83270839) (w 0x255e02f80e892ab 0xa3a4acc4170b8d 0x132422048e191c2 0xc5c15a495b854e))) (q (q (w 0xa5c14a82dc92bb 0xb7402f82c692bf 0x258e19382dc92c3 0xb724b2c8e50839) (w 0x258417349678576 0x9fc0b7822492c3 0x25ae0b8822892d3 0x180c2ff81570f4e)) (q (w 0xc94190846692db 0xb724b2c965064b 0x191c27d496f856e 0x264016809692e3) (w 0x77e0ef8290805b 0x5524b9c0df0c4d 0x17042d44975835a 0x25e626a85a892ef)))) (q (q (q (w 0x21f24bdc44d0d41 0x96c3d6487d8096 0xed419c82d292fb 0x15ac1c0897f876e) (w 0x13b415d84668703 0x260e1bd83929303 0x261626c816508a9 0x60e239818308e9)) (q (w 0x17524c3c43b08a9 0xeda4c4c4970876 0x30c21c498b86f2 0x10ec0c1498d8196) (w 0xe7a0c1c569092e 0xcac198498f81b2 0x1e22195c4f10572 0x12042214331877a))) (q (q (w 0xfcc20d4991886e 0xf8c3f5499387ba 0x97c46d8290932b 0x265e032865a91b7) (w 0xa5c1a1836705be 0x265c07442df852a 0xa6414b85ce932f 0x1b9424688bc9333)) (q (w 0x267621d85529337 0xa0437f499f8aae 0x19dc05c80e49343 0xf541da80cf01ea) (w 0x268e1df856b07ae 0x26961c58035071d 0x8b435749a78ab2 0x268e4d189a98d8a)))))))) (q (q (q (q (q (q (q (w 0x1b724d5c22d0d89 0x3d413b49ad9332 0x268e4d189ac84ef 0x14d2401c8030b6d) (w 0x26be14d829903f2 0x160c37f49b18b06 0xa6c14c89b38a6a 0x26de1de89ac936b)) (q (w 0xe2c05480350199 0xd607a83d7071e 0xa5414b84931025 0x26e62af86fa9027) (w 0x92c4ddc9a10519 0x11024dfc5af137b 0x135437289c18922 0x270e14d82950976))) (q (q (w 0x204c37989c5937e 0x1bec1ec89b9138f 0x27264de85aa9373 0x11024e5c3d90b82) (w 0x273614d8295091a 0x273e1a1849312bd 0x273c1de81390855 0x78c32d89990dba)) (q (w 0xf5437f8281051e 0x26e437089cb0de6 0x273c21543d58df6 0x17041b3842e9373) (w 0x1bec2af83d4939f 0x27321eac9a30dee 0x7e44d949a3897a 0x274614d82991367)))) (q (q (q (w 0x159c36249d387aa 0x229401a49d393a6 0xa4c4e983d7136e 0x9fc3bf403581fa) (w 0x232446d828d080a 0xf9c130841b0f62 0xbac4cc80f50cee 0xbb617686ed0d22)) (q (w 0xa4413f808900d5 0x41c46488db051a 0x19dc1f38261083e 0xf5401a86e101ea) (w 0xba400186ed0d22 0xd9418e403581da 0x22640986f280d7 0x1f5a076c55f138d))) (q (q (w 0x24ba083c299052e 0x8e4463431d8566 0x101614d829907ab 0x1dfe36289b30df5) (w 0x1f5e00c800f0525 0x16c17148c786b6 0x271e2b683b69367 0xe4a463c361118d)) (q (w 0x157c2d749d388a2 0x275e2e786dc93ab 0xa6c14c85810a69 0x2a4063829293b3) (w 0x19dc13089ba93b7 0x277615988f89377 0x158c4ed80f10526 0x277e4cc86dd1376))))) (q (q (q (q (w 0x1e224f0c56f0461 0x27844cc86dd0ace 0x16c0f988ae93c7 0xd54171865b0ffe) (w 0x1abc248895f0686 0x4044f189b70dc2 0x268c3798295052e 0x26ec37d89df0dca)) (q (w 0x3c44dd47ff8df6 0x227c37d87ff0526 0x123446b47ff93c2 0x111422384050352) (w 0xa54348828f051a 0x1b940dd82e90536 0x22aa223c1610346 0x22be2b686e9090e))) (q (q (w 0x1b7420683bd076a 0x268e14d82971332 0x8cc0a68159088d 0x1a4c146824b043e) (w 0x16544d0856f0dde 0x1ffc07d81598ac2 0x19da056c0ad0152 0x1b140fc80f10ee2)) (q (w 0xef44eb40ad815a 0x3ee14c8297134a 0x3ec223c3791359 0x8ca07dc2930abe) (w 0x1ffa4d0c21f02be 0x99a07dc0ad01f6 0x22c40ff81f90352 0x16041478535051a)))) (q (q (q (w 0x1bb4348829901da 0x3b614085950536 0x1dc24d0c89f1341 0x2684362877183f2) (w 0x40407f8247047e 0xa4c2af856f006a 0x1bfa056c7ff015a 0x3ec37080ad01da)) (q (w 0xde44d240ad8ffe 0x41c36e83bf01f7 0x41e37f82930aaa 0xe3420783150639) (w 0x4dc4ed842d0866 0x16ac2d4823f01fe 0x16fc1e189a70a92 0x91e14985550dde))) (q (q (w 0x1bdc12381070dc1 0x26b201ac035015a 0x19407541078782 0xc761ae8430848f) (w 0xce61da8339076d 0x10c62b583bf0769 0x26b42aa80a91059 0xe9606c83a48153)) (q (w 0xa323ffc5690afd 0xf0c1c749bb8502 0x2a401a49df8aaa 0x26a201ac0ad0dee) (w 0x2a633b86fb0fc2 0xe3a3f0c25b0419 0x156401a80a913b6 0xd622380ad0dee)))))) (q (q (q (q (q (w 0xa5c01a83bf13ad 0xd605686f70532 0x2a637484e908cd 0x1bfa056c6ef118d) (w 0x231e1f884478f22 0x21724edc49f0d5d 0x126c2bf49e38b06 0x125c3ff49e58ad2)) (q (w 0x27a646386fa93cf 0xe9614c82970749 0xe961d2840d0db9 0x27ae1d880550769) (w 0x1b9437988ad0dfd 0x1ba435784a5094e 0x276e14b847f13b6 0x1bca4f6c48908cd))) (q (q (w 0xefc4f549ef8912 0x231c4f8c56b06f2 0x27d602683b693e7 0x27de02d81f30315) (w 0x16f437988ab0dfd 0xa6c14b83bf0afe 0x27ba455c5550ad6 0x15542b5857f0b7a)) (q (w 0x1d8a455c8ab077e 0x22ac37d49ef8502 0x22ae4ed803513e6 0x5ec4f9c33f0a09) (w 0x1aba4fcc47908e6 0xeea4fdc47902f2 0x170c2bf49fd81c2 0x196a4ffc56b0782)))) (q (q (q (w 0x48c02c80671276 0x5e407083bb07e2 0x1534167856b0d5e 0x16fc4f441238dc2) (w 0x48c1e0857f13d6 0x48e2b5853b0a9a 0x27ea4f4c4d508a9 0x22ac37482cf0246)) (q (w 0x48e2b5803513b6 0x26b2455c053076d 0x26c437d41238246 0x27ee09b842c93b7) (w 0xa5414b88190dc9 0x28062c189ee9033 0x170c37f86fb0de6 0x86422a4a038b7e))) (q (q (w 0x28161f884288433 0x15fa503c40f0851 0xe541c68543089a 0x135426d82b49413) (w 0x265e09c89969417 0x196c37981f30a49 0xd0c1aa835309d2 0xa5414b82dd08ce)) (q (w 0xfe43c84a0d8536 0x7e44ec89be941f 0x10140d482671386 0x1a44147828d1162) (w 0x157c2ca82810dda 0x163c1ec80fe8ddb 0x157c26a89be87b3 0x172c376810107b2))))) (q (q (q (q (w 0x48c37b84170b8e 0x27024dfc0350022 0x22c412e840511ae 0x26fc372828f051a) (w 0x172c2ca85090dda 0xa5434882810b8e 0x1bdc20b82e90536 0x1b12202c6ff0246)) (q (w 0x157c37d856713a2 0x10f40fb85528d23 0x122c50684a3136a 0x204c37486f30d5e) (w 0xde437783bb059e 0x283221ec9990dba 0x87c11981870916 0x24c412586770192))) (q (q (w 0x1ba41408583051a 0x1a442a2856d0dfe 0x274436289990dba 0x1bb609186f7080a) (w 0x164a409c187043d 0x231c376843d0492 0xbb44cc86dd01c2 0x101401a86910df6)) (q (w 0x3b2124c1230dee 0x1bfc00883d90202 0x1a4412489c90dee 0x3b601a8123080a) (w 0x262124c55d12f1 0x157c2d541cd839a 0x137c4e686e485db 0x170425d80150de6)))) (q (q (q (w 0xecc2d585af0596 0x38411f83bd0abe 0x4420683d901fe 0x268c37940ff8dde) (w 0x27ac29b86ff1396 0x38407f83d7081a 0x26dc37040ff877a 0x22bc4f543d781da)) (q (w 0x170437f86f306f2 0x1b74370829b052e 0x14fc2a489ea87b3 0x10b408482ec880b) (w 0x3fc1eb840507b2 0x3b437089990dba 0x103401a81230dee 0x266436e80ed0dc2))) (q (q (w 0x42612c86c681ff 0x10aa176c2610519 0x11ac1a18221132e 0x1ba4245853512be) (w 0x27ac37f856d0b06 0xa6414b8379077a 0x1bca1ebc40d0536 0xd0c16f895f0926)) (q (w 0xb3c0bc888085bf 0x124c24586f30dd2 0x26641eb86dc887b 0x48c37b80ff0df6) (w 0xd607686e1006a 0x1b741bc88cf071d 0x4e432d80651332 0x170422386fa81db))))))) (q (q (q (q (q (q (w 0x3fe215843307e2 0x3fa056c0150159 0x15944db80ed05be 0x48e25186ae81db) (w 0xd6216fc37d071d 0xbac2f7862100ca 0x6b40aa841705d2 0x1114220895f05c6)) (q (w 0xa5c07686e50922 0x82c14d82950006 0x543eb40ed8a12 0xd6c37780ac85d7) (w 0xbae37782ea815b 0x11621ebc1b909c9 0xde44eb44478876 0xa6414b8561071e))) (q (q (w 0x15943c44691936e 0x1a444cc899b0dba 0x1a4607686f3136e 0x1bb614a829705c5) (w 0x39406789a30dfd 0xa5c2e786dd06f2 0x1bcc34880b10532 0xd8407f40ed81da)) (q (w 0x1f5e140828a8d23 0x10b41ec80c10525 0xde4206838f134a 0xa5c2af85cf0dba) (w 0xf664db84170532 0xf6437d88c71371 0x1b721ecc137136e 0xf6c1f88407073a)))) (q (q (q (w 0xa6414b89af0b02 0x3fc056837b006a 0x3b436281370d22 0x3fe1ec86f3136e) (w 0x19da1ecc40905d5 0x3b436280ff0ee2 0xe2c2a485a881db 0x3fe2af8313062a)) (q (w 0x19de2df89db0dfd 0x19dc21483f10749 0x1ff21d2c0ed0dee 0xe944d4469184be) (w 0x89a1d2c0ed0dee 0x22be0fc87fd8502 0x6dc27248c781b2 0x170c253877c919f))) (q (q (w 0x1bea46bc0ed0dee 0x25e637f89b10d42 0x12944bc858d1179 0x1b142ac857f08fe) (w 0x1bdc46b86f3045a 0x26aa46bc6af01da 0x1bdc46b86778cee 0xb8246bc6af01da)) (q (w 0x11fc14a829700ca 0x15fc2ab881885c3 0x196c33b82e185c2 0xbac056835d0de6) (w 0xd0c07686f711ae 0x27b2175c6af074a 0x19de275829b052e 0x20662b486e90dfe))))) (q (q (q (q (w 0x235e07686f705d6 0x235c37983db0159 0x150c29f83a5006a 0xcd41ec40ad85d6) (w 0xb82056c3a5015a 0x3b437b86f31032 0xd8c32d83610686 0x22f2170c3a5015a)) (q (w 0x1ba44c486e5091e 0x1bcc17085bf1406 0x2b41898361062a 0x41c07686f7074a) (w 0xa4a056c0ed0dee 0x27ac41689a5014e 0x15ac20e83f1076a 0x1b741df83790ab2))) (q (q (w 0xd4c05686e11332 0x16ea076c0ad0dc2 0x1c404d410787e2 0x8b43bf42e186ca) (w 0xa6c14c87ef0b7a 0x1abc25389990dba 0x2682076c0ed0de6 0x3b42b381f7137a)) (q (w 0x1bec135815885d7 0x227c2b389a1136a 0x56607686f705d6 0x3b437b85671389) (w 0x26d437d43a58a96 0x5661758159074a 0x56414982051125 0xd61bc8035113e)))) (q (q (q (w 0x58437284910889 0x3b437b829b052a 0x2a20acc6af029a 0x25642938523093a) (w 0x17c432284d10b2a 0x196c0d6815503e6 0x241c22284bb0686 0x1b94248844112be)) (q (w 0xa6c14a8003052e 0x1bdc05686e105d2 0xe105850901da 0x5b40bc846b0dd1) (w 0x16c32d81f30316 0x48c21e86ed120e 0xa6c14a82970006 0x2b437080ed0dee))) (q (q (w 0x26b43578159006a 0x1b8404480ed0462 0xe07686f7015a 0xec201ac5010a3d) (w 0x10441da408985a6 0xdfc1da40a986fe 0x3b612c828c815b 0xe2a091c55d0f01)) (q (w 0x1db411441598abe 0xed4167894c852b 0x1e4a14bc56d0766 0x44a174c2cf00f2) (w 0x7a428f42eb80e2 0xe962d6827509fe 0xf6618783c905dd 0x5a221ec3c30ef9)))))) (q (q (q (q (q (w 0x17540d985f1806e 0x1e642d4854708aa 0x26022eac5bd09aa 0x9d449046458912) (w 0x30c2ee465b8346 0x124c39b45dd86fa 0x1db411346ed8916 0x854104476d81b2)) (q (w 0x19e4107477d8156 0x8a402383a08cf3 0x1e1c1cf477f81ba 0x1e1e0b288268f03) (w 0x4fe0a0813f0f69 0xb720a0c06705d1 0x180430e42e9861a 0x4fe09f86a88f27))) (q (q (w 0xeea354c1771251 0xcec3f14819819e 0x6e4271489388ea 0x79c42d44e38636) (w 0x22f619a8432913f 0x235e26d83610a4d 0xde42af83bd071d 0x50e14d81429243)) (q (w 0x20b214dc31b07ad 0xde421843d78ab2 0x20b62b3890c8863 0x267a47bc48311ed) (w 0x159c452490d8ad2 0x5060708140914b 0xf62175c13b05d5 0x127435443d98956)))) (q (q (q (w 0x120624088ac8d53 0x249a456c48311c5 0x144446948e38ace 0xe0600883808a23) (w 0x22ea269c4ab09a5 0x155c2ea48bb891a 0x234e0d388fe8bab 0xe92195c3ff0655)) (q (w 0x150423d43a5893a 0xdf4471447788ee 0x175625085d488f7 0xcaa46ec30711b9) (w 0x2dc454432b868e 0x15244e948a9827e 0x9cc2d585ad11de 0x6449648e38192))) (q (q (w 0xe4c01b895c91ff 0x1e7c47785ad0a92 0x1e7e2af80c904e6 0x16b4271c4e30231) (w 0x24a618b85ac924f 0xaf41b980d30741 0x5bc11a896c925b 0x253609f8229044e)) (q (w 0x257e11a82370449 0x7040df87dd08d1 0x25e615e84668fbb 0x3640734981886e) (w 0x24263948908932f 0x9c626e82710b59 0x266e2fe86330805 0x267e15384bf0881))))) (q (q (q (q (w 0x32c4a049a18a5e 0x36c10082289283 0x124c248872a9347 0x1f563ea886e9353) (w 0x10b24d5c02905cd 0xef40ac48bd917a 0x145c0d584d2935b 0xf3c30e44d38a26)) (q (w 0x14c02b83b28c3b 0x12402683b2935f 0x103406f82969363 0x16da005c0170016) (w 0xffc3cd49b58ed6 0x3a4dbc13f07fa 0xe4a4dcc36306ba 0x106a4dec53b0a9a))) (q (q (w 0x1dea4dfc41d060e 0x20023bdc56b0b7a 0x4fc4334801827e 0x173609f85cc90cf) (w 0x1742003c13f000d 0x4fc2ed45d1827e 0x174e09f85d28bb7 0x180a0abc13f02ad)) (q (w 0x4fc3024603827e 0x17fe09f85fe8c0b 0x17622ebc13f0bad 0x4fc0c845d9827e) (w 0x1b7e09f86de8323 0x1e6a48fc13f123d 0x4fc133479b827e 0x23b609f88ec84cf)))) (q (q (q (w 0x240a2f3c13f0bcd 0x4fc3d34903827e 0x25b609f896c8f4f 0x1e6a09fc13f0cf1) (w 0x17dc0b94679868a 0x180431749c182ae 0x270e0ab86028c5f 0x145a4e2c3ff0b75)) (q (w 0x5431e49c986a6 0x272e38d8019001e 0x4624e6c5db05dd 0x203208bc117023a) (w 0x18b41f6411d828e 0x9c09e480d8bf6 0x144a09ec20d041e 0x274627885b50646))) (q (q (w 0x11e24e9c14f0419 0x15b40bc89d7859e 0xfdc1f9861a93b3 0x27b60e084f893b7) (w 0x280e0fc80d9044d 0x2224fec2cf13f9 0x2262b589f106f2 0x11da262c4c50f35)) (q (w 0x1f243854a0d856e 0x11dc239816d0ada 0x1d223e4c4b7096a 0x17c42294a1193aa) (w 0x12dc259819708aa 0x17c60508534832f 0x284e1fc80d90f89 0x674394878d08a9))))))))) (q (q (q (q (q (q (q (q (w 0x1e3625b84b30342 0x173a112c8290449 0x285606c889b9136 0x285e0ec87b30e99) (w 0x26b250cc2810e99 0x157c07d49ad86f2 0x274e12b89d281f7 0xe4a50dc1d90f65)) (q (w 0x96c508487590ea 0x284625984b90496 0x1e6a50ec56308a9 0x15943c64a1f84fe) (w 0xaf450a478d8e52 0x288e01381549443 0x21a616280dd10d1 0x1932455c0571155))) (q (q (w 0x12cc41d4a258c0a 0x1fbc385483b896e 0x8b43698a191406 0x160c2ce4a278d76) (w 0x28ae1a985129453 0x1d342de87bf0e81 0x28b651385bf0e36 0x1e92517c22d0d75)) (q (w 0x154c2bd81a10efa 0x12e4516870b06f2 0x289c2aa8571096e 0x1df63be838e945b) (w 0x28b43a48a0f0e99 0x154c0d0877c9463 0x12e4518870b06f2 0x12dc2bd85750ae2)))) (q (q (q (w 0x280439a41a1944e 0x28bc42986d28efb 0x28b43a4874d0b06 0x68438d85c30e82) (w 0x11d43be4853944e 0x20ec517819702fe 0x170c3a088530e52 0x15d43a681a10e36)) (q (w 0x289c51687490ae2 0x1aea0cbc4b7096a 0x6860cb8741094e 0x15c626084bf0f35) (w 0x15dc25c84b30b51 0x1df22bac1970af2 0x6843a68197093e 0xb4a0cbc5750e92))) (q (q (w 0x65c35d41a180a2 0x10341de83b2832f 0x15d606780d90e16 0x25b22bbc0630f4d) (w 0xecc385477d816a 0x186c1ee84189077 0x214e37784a9126a 0x174c07382010be1)) (q (w 0x17c617382ab0f4e 0x2532513c0d101c9 0x14d24a6c0b504c6 0x2d40fe80e7014a) (w 0x29617382ab0ba6 0x25d622289750881 0x17b42f8806305aa 0x1bbc16082bb10a6))))) (q (q (q (q (w 0xaee21b895b0b06 0x17b61fd84f50b69 0x25622f8c0291205 0x20ea429c1970b2a) (w 0x122c17282b7057a 0x90a41dc1970e8a 0x36438589d9010a 0x3a4067883b0e6a)) (q (w 0x10941b3866700ca 0x14841a18421084e 0x12cc17e819d096a 0x292042ca17096e) (w 0x79403280e911ee 0x23342ff85d90c12 0x1bbc25489010522 0x96c2ce84cb086e))) (q (q (w 0x2962c181970e8a 0x67620683bd0855 0x3a441e88f702ad 0x14d41ac81fd00ca) (w 0x1e6c30183cb0c42 0x12a44808291119a 0x167426584370dde 0x160c0cb874504b6)) (q (w 0x96c3d880a5064a 0x15d20fec43712b6 0xd6607482e5056e 0x225c27b88d31385) (w 0x12a4140878b051e 0x17c1e5c9010dde 0xd661ac842180c6 0xe4415a801d0795)))) (q (q (q (w 0xbdc2b383bd06f2 0x2c439480e911ee 0x1b4c0cb874501d6 0xf2c06c870a8797) (w 0x1ca438d842101d2 0x128c39a872903fa 0x1d34042847f093a 0x18fa042c7410e36)) (q (w 0x21435d41fd8bae 0xd643a6408590a6 0x127439a847f0686 0x148c35d84a30e52) (w 0x12cc25a8a170a3e 0xaec16e43598e82 0x1b4c385882d054a 0x1a0c20e80a507f2))) (q (q (w 0x1c6c3a6841f07ce 0x128c39a872906b2 0x11fc1a186bb093a 0x12d4042851f0a46) (w 0x2163a08a170966 0xd2c173830b083d 0xaac0138444814b 0x3ac47b809f0ba6)) (q (w 0x65c3a286ef01d2 0x1bbc3d342bb886e 0x1a0c13989d486b3 0x39405a80b30da6) (w 0x18c02f85d306b2 0x12a425c89350576 0x107a1acc6ef0966 0xf2e1a582a711ea)))))) (q (q (q (q (q (w 0x108620d83cd0f1d 0x17c47687a701c9 0x108430d82bb00c6 0x25941e583590836) (w 0x1d2437784a9086e 0x1b4c50889ba8577 0xd6639484a30f1a 0x18c02f85d10c11)) (q (w 0x6a4172842183ca 0xa3444b82b71162 0xa043e48087051e 0x1274290834306d6) (w 0x12d41ac82bb0e6a 0x1bbc25982fd05ee 0x170438d874d142e 0xd6217bc7410e92))) (q (q (w 0x1d043a682f70922 0x1c2a17bc1970e8a 0xb9415282bd135a 0xd9c333806505ce) (w 0xaec3a642fd8686 0x1cd439482fd0e36 0x148c23f849d0946 0x1d2435d82f70a3e)) (q (w 0x12cc25a8741010a 0x9f44894085942e 0x16141e4859a8577 0x10741ee834885ef) (w 0x35c2ed42fd8836 0x159c2a9435981a6 0x94c2ce436b8da6 0xf8c3cd42538b0e)))) (q (q (q (w 0x12e4448828a884f 0x12d63a48a190966 0x8943b5804302e5 0x23cc27585d90be6) (w 0x78425485b90b76 0x1d3450c808503ba 0x1d7c3a64225896a 0x7e41b54225844a)) (q (w 0x1dbc067822703ee 0xdae25b84b906f2 0x144a112ca190449 0x26dc18384b5861e) (w 0xa0c13e829103c2 0x21437784a90b66 0xa9c16e44b7844a 0x92c4dd874c8aeb))) (q (q (w 0x12cc25c855f0b5e 0x92c4dd44b38e92 0xb42310c5af0973 0xb4606c8041007e) (w 0x17ca333c75d0519 0x9842f346838bb2 0xb4450c828d112e 0x36407280e9003e)) (q (w 0x1aee38584b30dde 0x1d3425984b70f61 0x12cc385825b051a 0x15b41b544b78d76) (w 0xdae50c822507e2 0xdac39a894b0e99 0x1c6c04284b31432 0xc8c4b1436b896e))))) (q (q (q (q (w 0x1a0c0b944b7854a 0x1fac48084268d77 0x21437784a90d22 0xfec1fa84b30b06) (w 0x16dc279836b044a 0x21425985831432 0x9f430142258e9a 0x124c112427d8506)) (q (w 0x2160cb8745010a 0x1d8a0cbc86b0ec5 0x15b43b742258b16 0x109e0b6822a86d7) (w 0x11a2254c1a70419 0xf8c49b44b38a52 0x1bbe0b888688da7 0x1c2e0e181c708d1))) (q (q (w 0x145a38dc14d0f29 0xe82394c32d0646 0x1cd61ac85db058a 0xffc1ce83290f05) (w 0x1d0609c866e873b 0x16723a2c4cb0b39 0x144c39f45878b0e 0x1d3614085b68e93)) (q (w 0x176a3aec4650455 0x84a3c6c2ef057e 0x1d123e4c257029e 0x9442c3474584be) (w 0x12c425785348b0f 0x20ee03c8058895f 0x114a429c54708a5 0x36c44a4869892a)))) (q (q (q (w 0x21a621d886881b7 0x1b3c3b986d50aba 0x2140d147738d9a 0x195604286548347) (w 0x9ba13ac08504e9 0x2143e7426f810a 0x1f4604287d08f9f 0x1e82007c085001d)) (q (w 0x21400a47a1810a 0x660428018802b 0x24ba435c0851249 0x2141d24895810a) (w 0x196e042865a874b 0x23fa47ac0851371 0x21408e48ff810a 0x476007864a810b))) (q (q (w 0x18e2492c27f0c05 0x24be0078019002a 0x1dfa49bc2b70741 0x5408e477f83f2) (w 0x136422a411d8032 0x10e24acc4a302ba 0xe24b1c00f0032 0x96c2d049b980da)) (q (w 0x285e296820c9423 0xa2a223c499088d 0x2866106813d034e 0x28b612682570c05) (w 0xe82517c2610ce5 0x111206ec0dd057e 0x4dc2174a31886e 0x28d6128828c9467))))))) (q (q (q (q (q (q (w 0x28de2b28161088d 0x68a02ec05d01d1 0x68a51cc1e903de 0x4540378a3b81e6) (w 0x16251ec2750232 0x16b251fc1750106 0x544b14a418366 0x290e0ee828e92c7)) (q (w 0x21dc0d14a4584fe 0x5ca523c27510ef 0x268c06d8a498386 0x2936053864a9497) (w 0xb72527c1a70521 0x13cc2db4307860e 0x294e0d6820c94a3 0x29562db89ed0515))) (q (q (w 0x295e2e0835b085d 0x145252cc8cd0515 0x1574429451589e6 0x214e12484a309aa) (w 0x11e252dc8670b75 0x11d2449c49f1126 0x5744134a5d90ca 0x2986032866a94bf)) (q (w 0x10ca531c4ff08e9 0x1a52532c5c106ce 0x19c45a4a67881e 0x29a62e08248916b) (w 0x29ae26a84a308a9 0x4c2536c4e10345 0x233428a4a6f8396 0x22d60f688b494e3)))) (q (q (q (w 0xe8a539c2d101d1 0x11a253ac3f70586 0x1312234c4ef02de 0x21f444944c38986) (w 0x68c0428a62898b 0x2962277c5470b1e 0x20444284a598506 0x77428a481184b6)) (q (w 0x29de02f80e68a2b 0x8c253cc4e908ed 0x150422c4a7b8416 0x9ec50f4a7d8a6e) (w 0x29fe14d8118943f 0x19aa0fec1fd099d 0xd842194a819086 0x2a1607a81129507))) (q (q (w 0x2a1e253849f0e6d 0x29e2449c5691125 0x162442e4a79856e 0x33c1134a8987fa) (w 0x68a546c1f91517 0x24920f6c1ed03ce 0x9d4435492584f6 0x78c1ab46a98d52)) (q (w 0x51453586a290d7 0x24de49b847294d7 0x2a3e396848f0e9d 0x11e24f4c55d13d1) (w 0x15743964a9194ba 0x1cac24387249527 0x2a5e27e88b2952b 0x216a54cc4dd0345))))) (q (q (q (q (w 0x240b441eb83d6 0x2a6e2c685ae90b7 0x261a53cc16d14f1 0x55c5164987892a) (w 0x2a7e0dd879a953b 0x16a2536c58f14d9 0xc543504aa189be 0x16ac53685ac862b)) (q (w 0xc542d446a184ea 0xcbe2c0832e862b 0x29062708a41104d 0x28b228bc5b30a2d) (w 0xc444c4a6d83ba 0x3ee1de80fa8063 0x268244cc55713cd 0x159447149a1891e))) (q (q (w 0x235e2e088d691c7 0x29aa4f3c1370339 0x15745504a6b8296 0x221624388849543) (w 0x1dca044c3bf0111 0x157435047738b2a 0x130e25584c28d43 0x1f722b8c4ab0ae1)) (q (w 0x1452547dd82de 0x20064788800800b 0x1e7a354c49d0d51 0x1574535479f91c6) (w 0x2606242898091c7 0x2a6245ac1351169 0x9d42d585ad0b1e 0x299e2048a669497)))) (q (q (q (w 0x90a535c35d085d 0x299c2174a6f94de 0x16f44f24a99826e 0x7840ee86049547) (w 0x1cc4241873c954b 0x2aa62458724954f 0x68a555c48b0d9d 0x22762b087d1113a)) (q (w 0x2ab634d84830d39 0x1a6a554c4911551 0x1bc454a4aaf8922 0x63c126813c8de3) (w 0x63e06788ae827b 0x4fa54ac1f70ff9 0x4fe3e4821302a6 0x10f23e4c0d7073d))) (q (q (w 0xdf43d24ab18b7e 0xcc1c64ab38182 0xa34536828e956b 0xa0c5284a6d84fa) (w 0x1b40638118956f 0x103c03f81309573 0x4c419a80989577 0x69c28c4abd80fe)) (q (w 0x18c41e4519835a 0x2afe0f0827c907b 0x2b0621d81631071 0x2b0e127825d0c05) (w 0x2afe1468abf0521 0x12fc153834d0621 0xdc44d0861a8623 0xad2562c39f0dbe)))))) (q (q (q (q (q (w 0x6345164ac78626 0x20ea0c6ca6d157e 0x7ec1074a6d80ce 0x13a45068a149593) (w 0x36421380d9136a 0x2702506c49d084f 0x29e43c04acb86e6 0x192a3c0c7f9052a)) (q (w 0x3044204acd8182 0xe7c1438aca9083 0x364001876d052a 0x95c5278212850f) (w 0xfe406c8780949f 0x75c51d812e8f03 0xcd61b48337066a 0x144a1b4c0150fc5))) (q (q (w 0xcec1b44acb8926 0x214157847908ea 0x15242c7858d0726 0x126421d855f0a7e) (w 0x273e09c89ce86d3 0xc0400a80190539 0xe4a567c2b3055e 0x3c44a80190542)) (q (w 0x249a44ac301002a 0xa9c3c64927826a 0xb8a3c6c2e705ca 0xdec3ec4ad1860a) (w 0x1fe256ac58d15a7 0x36414a8287008e 0x3744e0428787f2 0x28543b683990456)))) (q (q (q (w 0x20c214ac00301b2 0x26f419982b50012 0x298c26d84d50772 0x2264358439983d2) (w 0xe621dcc5bf0786 0x15a41d286a902ee 0x16f452584ff0936 0xee21ccc22f0aaa)) (q (w 0xe962aa83c31546 0x2c41d287bf0d95 0x1b5424d87808773 0x8c41d286cb0772) (w 0xee646385b10162 0xcd2190c32111d9 0x244501807104f2 0x64c0f3889f02ee))) (q (q (w 0x19bc09a8a3d00fa 0x3a4355805b00ca 0x8c436183a501b2 0x16c405c868b0162) (w 0x1aac34583990772 0x2c411880b90772 0xee436d43358b62 0xdc41cf4399866a)) (q (w 0x28f2354c3fd0773 0x182c474476d826a 0x195a418c9bf083a 0x23b635e88e983c6) (w 0x24624dec0790125 0xad40ac49198c0a 0x2b5e2ae8986947b 0xe2a56cc37b071d))))) (q (q (q (q (w 0x15d256dc55f06f6 0x14bc43a45758696 0x1ee4098487586de 0x1ee603e8abd0252) (w 0xe2a55ec37105dd 0x157c2d489a712ba 0x15ce29f85430ae6 0x924429858d159d)) (q (w 0x2b3c2c6824890a7 0x13540c1898909fa 0x2b762a4838a9313 0x297c51c80350345) (w 0x128c26a85470b1e 0xe5426d8894806b 0x55a56fc6510abe 0x2b8605a80bb05a2))) (q (q (w 0x10241ed823f04ed 0xdec4bb85ab09ba 0x1cf211fc55f0b1a 0x148c24e84e91302) (w 0x163c51c827791ae 0x22cc26d836112ee 0x8fe2af8731047e 0x14c421b89c10451)) (q (w 0xb441c982a50882 0x3a405880b70166 0x25dc25d80d901ca 0x6ec2af858d06f6) (w 0x1bac3cf868b0dfe 0xd8413b44dd8e62 0x1cc426e88b309b6 0x9de138889d03d2)))) (q (q (q (w 0x180a26ec5f50c91 0x3a413f827b15c2 0x36450189d301ca 0x2e4123497783f2) (w 0x4e4345866f1473 0x1b6c2078a57026e 0x1cd41e786de94af 0x193432485fd06b2)) (q (w 0xaac15384fb0c8e 0xaf4220892d0eee 0x1d2c37f873d086e 0x12ec23f849d0e62) (w 0x7a428085230a4a 0xc7c284889d0376 0x295c355827106b6 0x157c4d28a3c86b3))) (q (q (w 0xd601a88528dbf 0x140c0bd82cd08f9 0x214e05380cc8e6b 0x1e642ea85470431) (w 0x86625084d50492 0x5622eac5490dbd 0x16ac4ae86df8a92 0x1e6610d80cb0b5a)) (q (w 0x281e56f835b140d 0x17523ccc55f0f31 0xc562af831501fe 0x92451ec53f1561) (w 0x28244ef4a578942 0x2b6a4efc3c30abe 0x22362af858d111a 0x16b42d5844d0dbd)))))))) (q (q (q (q (q (q (q (w 0xc0415046df8abe 0x16ac36f8a3c9413 0x3a236fc3c30abe 0x9c444e4a3d81b2) (w 0x2b7e1058398913b 0xd2c570c3e5083d 0xa340ee8ac295c7 0x14ac3ad4ae5851e)) (q (w 0x2b742d5475b90ba 0x7844924add8abe 0x2b82573c291051a 0x15bc1194ae1869e) (w 0x2ba631783ee8467 0x1dda271c4e313a9 0x1d2a161c4ed0586 0x21343de477791e2))) (q (q (w 0x2bae50986c291e3 0x107420d83df0691 0x2b9c5228ac287bf 0x1cca577c61715db) (w 0x1d22578c4ad1302 0x25c23a4c4ab095a 0x260444485fd038a 0x2b0c573497195e2)) (q (w 0xb7401182ac95e3 0x2b84577402385ca 0x144c1878ae895e7 0x2ec05a85da95eb) (w 0x107416b83a295ef 0x2cc2e98ae313b6 0x2bd420f42d7803e 0x26fc1b8832095eb)))) (q (q (q (w 0xe8c1cf841d0836 0x12a414843218eee 0x55c4e0896d145a 0x2d4114813d04fe) (w 0xc0fc89771406 0xc0c54b413d81b2 0x12742f984770bfa 0xadc496873d000a)) (q (w 0x268c2e585cf02da 0x1b6c2f3879f06e6 0xfdc1f98ad5027a 0xb5c190868b07e2) (w 0x3a43a582d1003e 0xc06c80e51426 0x8cc20b856f0b2a 0xb5e2498752827b))) (q (q (w 0x1cf2190c4910cfd 0x4f435a44a98916 0xaf41408a148eef 0x268e36186b912ef) (w 0x27ba57cc3f10eb5 0x13ac57dc9790a52 0x2bfe4548ac295fb 0x21ec1b889a11335)) (q (w 0xb0c444822310e2 0xb0e14087530e96 0x9de2e0835904ed 0x25dc444c13d0e45) (w 0x2c0635582769343 0xd643558277047d 0x8fe4d189a10b82 0x8fa13bc0631245))))) (q (q (q (q (w 0xb141d1423f92ee 0x22a4578435981ae 0x2664161492381ca 0x288411f86f1027a) (w 0x29a211fc9770e62 0xd628488e3006a 0x88e42c822308d9 0x216201ac5c10069)) (q (w 0x36450a88710b66 0xaa403182e28587 0x95c52988848de3 0x1bc42e848e383c2) (w 0xcb4201899b0c66 0x21641d18371095a 0x36437785cf0006 0x20ca377c92d057a))) (q (q (w 0x17cc2fb85d11152 0x25dc09e86ee8de3 0x8fc4d080350dda 0x216639e823f9346) (w 0x4e444f4999918e 0x3a4332805b06ce 0x1a742e0889d0ed2 0x4140818310913b)) (q (w 0x174c1fe8abf0c36 0x2cc02f8ac502ae 0x40e07280e9003e 0x4dc27185491185) (w 0x1a0413980c9020b 0x227439b832b0206 0x36439287330dd2 0x268c42c89990d9e)))) (q (q (q (w 0x40e09e823f0e2e 0x2942188ca731245 0x17c14089230ed6 0x227639986e901d2) (w 0x9cc0648a95043d 0x58406c889d0d02 0x1cdc42c89990d9e 0x268c2af8103006a)) (q (w 0x40e09e823f0e2e 0x40a11fc409125d 0x22c414a48598732 0x36c2d8828f016e) (w 0x2224081845f0502 0xa0450685ca852b 0xa5433e879f1112 0x4f4081856f10b2))) (q (q (w 0xa04213413d8eee 0x22a44198156852b 0x20ce05885b08eef 0x8ca444c3170b5d) (w 0xa5409e88591602 0x22761198103093a 0xc4434549998ea6 0xc4600180d90e96)) (q (w 0x9cc146899b84fe 0x266c52149a18496 0x26644d081050622 0x41644e8859027a) (w 0x176432681e109f1 0x92c2f985f90fae 0x12b40e2881302e6 0xffc02381f703fe)))))) (q (q (q (q (q (w 0x28541158227136a 0x41414a82810f8a 0x40c22f855f01b2 0x416419823310b2) (w 0x16bc27cc451043d 0x73e0e7818a8f8b 0x2140d1887d08ba 0xa5418887529027)) (q (w 0x1f440dd849904e6 0x80c409829c8623 0x1f12409c545040a 0x157c1cb83690622) (w 0x28dc409813d006a 0x2b0452f885902c2 0x41421d82330932 0x1aaa09ec8330206))) (q (q (w 0x8cc24c813d052a 0x1afc081c103020a 0x4f63ad86c2820b 0x794188c5d70c0d) (w 0x1f162df86be86d3 0x1b0a409c5730afd 0x1ae415e86b50ff2 0x1e6450386b090b3)) (q (w 0x216411781050786 0x41608188590f8a 0x1b0a3e2c2810d85 0x117c51e8063050e) (w 0xe62143c6b5020a 0x16fc1e183a50f32 0x1ac2082c287020a 0x41435f42878f32)))) (q (q (q (w 0xd4c3a441058206 0x12c442843a58e7e 0x13f444547498956 0x222e2de898890b3) (w 0x68a44ec4c30b39 0xf9c3d6498983e2 0x220e0b788828f5b 0xbd417d865106d9)) (q (w 0x194621681390852 0xb924ccc2bd05c9 0xa2249ec0e9127a 0x52c2a9499b83aa) (w 0x3343d249a18292 0x268e1bc83bd01f6 0x11f2503c33b03ad 0x541694a0d8a9a))) (q (q (w 0xa744d64a3d8666 0x23d400a80190602 0x102c18e4a4386c6 0x1dd629b8774863b) (w 0x16ea529c4070ca1 0x392534c3fb09e2 0x1fca539c0e9003e 0x110a162c171058a)) (q (w 0x9444db415182a2 0x18c3b34a9584be 0x134c263830d12da 0xc361fa83530a26) (w 0x15a421d849708e5 0x2afe567838a898f 0xbba277c49d09dd 0x1042354ac587ba))))) (q (q (q (q (w 0x10647b80e9007e 0xcc62b380c90661 0x270a235c8d9051d 0x29cc07481ff007e) (w 0x225c23582270456 0xa7c15083b091ef 0x2c06140862a9387 0x2c0e1f3882d0035)) (q (w 0xb6c074890301d5 0x10dc02084450556 0xd3c0774b058922 0xd3e1fc875a81df) (w 0x11e2583c49708b1 0x2792584c1470296 0x127c35649e58b86 0x2c3627586389617))) (q (q (w 0x21fe0a5814710fd 0x2b5a587c49f0871 0x157c4d04ad789aa 0xc2c18349a186f2) (w 0x2c46187880c860f 0x1002589c1a9123d 0xa044da47798ef2 0x52c0a28a1c962b)) (q (w 0xc961928966943b 0x5142ae84d508b5 0x13d43bc445b8296 0x18141ec841e92cf) (w 0x1a7c34987a31226 0x272428981e109d6 0x12241a984eb0502 0x1914294885c87b3)))) (q (q (q (w 0x27240ee83d907f6 0x1e6a1ecc48909d6 0x28d41f185991172 0xf24146869f0d26) (w 0x22e614781dd03c2 0x2c4072857701d5 0x28b43478561043e 0x5140a486170c36)) (q (w 0x2c5e125869f0d26 0x1aaa58cc3fb0d55 0xadc274887f161a 0x2c5c1f2830715ea) (w 0x1a9c08186371632 0xf2414781dd1172 0x124c14687bd0fd6 0x1a4c009800d002e))) (q (q (w 0x1aaa1f2c3530d3e 0xf64355487f87f2 0x4c00b800d0c72 0x5c587847487b3) (w 0x52c0a38013001a 0x3400b8b0e9173 0x21945844af58026 0x15ac1ec88b915ea)) (q (w 0x5c284887f0c6e 0x1a940cc8013001a 0xf661a9841d07ca 0x1aaa1f2c22d0871) (w 0xf661ec88658502 0x21fe347893f043d 0x217a45cc3dd1285 0x250e2b4849714ba))))))) (q (q (q (q (q (q (w 0x52c0a385091521 0x5c58785690332 0x18e20a5c013001a 0x3400b814b1402) (w 0x297635386ab0026 0x92c12d826110fd 0x21fe0a280130292 0xa1c4ef821b0dbd)) (q (w 0x10b2143c3c30b7e 0x43c355869715f2 0x1b7c25280cd0fde 0x5c0a5863913be) (w 0xf0c2df8013001a 0xf6434c8a5d050e 0x257456e414b8a12 0x334219810f0b5a))) (q (q (w 0x8ba57ac6b1062a 0x14241438af50296 0x29742df800d002e 0x52e1ec86990786) (w 0x5c0068b010519 0x55c57242878026 0xf40318b0101a2 0x1a7c34980e501d6)) (q (w 0x2c40098017001a 0x15840a28149043e 0x3400b80130036 0x1a4c12582868d27) (w 0x1a9c43282ec850f 0x5c009801b050e 0xcc434c4287801a 0x1f5a349c28707b2)))) (q (q (q (w 0x1a7e2c182811006 0x32410f824b0d56 0x1a5c08186a70ace 0x5140a482870d26) (w 0x5c006814b0df2 0x231c35541498026 0xdc41fe87c88297 0x2e405a83ed02ae)) (q (w 0x192a143c6230176 0x5c00681490296 0xef457a414b8026 0x1a4e06a853c87fb) (w 0x192c355825b0d3d 0x4c00b800d0292 0xc041b1819c8f93 0x193c3e681371576))) (q (q (w 0x3b437380cf0ce2 0x6641448281115e 0x18dc1ec8699033e 0x52432586ab0296) (w 0x5c00687c90d4e 0xefc4e140ed8026 0x5262b580ed07e2 0x13a431c849f08e5)) (q (w 0xa7c15185bb0f46 0xa0421c814901da 0x272a0a4c62b0ad6 0xfc420685bb0a1e) (w 0x1e6c1e5830c8297 0x119c31283270802 0x14b429483d10c06 0x1e8c4a587631226))))) (q (q (q (q (w 0x15b431c848709d6 0x23dc067814b0776 0xa3c44b81e103ba 0xbfc149860d0502) (w 0xa8417982f9053e 0x1be4315839701da 0x74c28241498292 0x24220a5c47908e6)) (q (w 0xef41c5419f8cba 0xa262b3838a83a7 0x285a180c5590715 0x53e3fa8263029e) (w 0x2012186c4a50f9d 0x52448d889302da 0xf9432582ff05f2 0xf6615180ed05e6))) (q (q (w 0x18e4243c0d910f5 0xbe40a4891b07b2 0xf6607682f305fe 0x143e4e583c302b1) (w 0x1e32180c3c30601 0xfdc4ed85d300be 0xaac153837106e6 0x123c438852f0882)) (q (w 0x107232ec353097a 0xa4c306865d0736 0x272c1a981491236 0x156418686270602) (w 0xf6431485090546 0xbcc17c829d0542 0x20da186c0ed05fe 0xc3431c889302da)))) (q (q (q (w 0xbe40a4891b0546 0x14cc07682ff05e6 0xd3c315430d87b2 0xf9418683990c72) (w 0xbcc17c81491236 0xc3428780ed05fe 0xbcc17c829d05fe 0xc3621c80ed0542)) (q (w 0x534437819f10a1 0x96c10782130a5a 0xa7415183930162 0x246c08186290542) (w 0xbfc17982f90292 0x67e18686f901da 0x1be424982bd0585 0xbe40a4891b061a))) (q (q (w 0xe6e07682ff05e6 0x9541328a710f35 0xe4c49f83e907c2 0x189c3fd84bd10de) (w 0xcac1cd8639146e 0xa74149860d0b06 0x40c31484930542 0xbcc17c81491236)) (q (w 0xc3437c80ed05fe 0x67c32584390c56 0xd1c55e877e833f 0x13a42898173069a) (w 0x1834151863908fa 0x192c29b829f0526 0x158c31384bd0ace 0x1be408186290926)))))) (q (q (q (q (q (w 0xbe40a4891b061a 0x5b407682ff05e6 0x24b413b896c84ab 0x18142fa8255057a) (w 0x280c11481c30bfe 0xa4c30680d903f2 0x189c25e8253029e 0x67c2b3864b0ac6)) (q (w 0x246c08186290926 0xbfc17982f90292 0x52618686f901da 0xe820a7c40713d5) (w 0x17c4075419f8a56 0x159c4c141c381d2 0x130c132859c84a7 0x151c44442558c0a))) (q (q (w 0x2d42e842658a76 0x10dc38588e0861b 0xd741b188b28657 0xf0c4ef86b0868f) (w 0xc5c4bd857e869b 0xe341ca85430a92 0x186a1cac55f071e 0x21c42e983f3133e)) (q (w 0x2664071805f14ea 0xcd405d873d086e 0x1c4c1a9848f016a 0x206c37f874b077e) (w 0x1b6c2df87230b2a 0x3443bb8af08737 0x143e410875687b3 0xd2c289c3e3083d)))) (q (q (q (w 0x174616488588a77 0x2ad232ec50f0d85 0x135c2294671806e 0x1f843ac46998942) (w 0x1dfe51687d28e17 0x1f4a3c6c3f70745 0x1d2c3bf47c984b6 0x1bfc06c895702ae)) (q (w 0x1c2a3bfc1f912d2 0x1c4c3bf873d0732 0x2d405d81870fde 0x82c0a681f90e36) (w 0x1c2e0a687d2830f 0x1c6e06f80e10c55 0x2c43ac839b0f49 0x7e43e9821104b6))) (q (q (w 0x1d623bfc14d0416 0x15243e9825b13aa 0x5ac0da81b30efe 0x6d6398820b029a) (w 0x96c3ac839b0719 0x82c0fc87d30422 0x1cc40da80370066 0x19743618187029a)) (q (w 0x1c2c32e41878eae 0xe6e2098ace836b 0x1c6c21887cd0716 0x1c2e2ac83bf06f2) (w 0x25a405a80bb1539 0x3640fc89570422 0x1c2c38983990e7a 0x96c12c87590d16))))) (q (q (q (q (w 0x1d2c0c38163036a 0x82c3ab814d0dfe 0x1b0a0c3c65d0d86 0x276436141b582c6) (w 0x84623f84a90876 0x84436181630c55 0x19760b086c28423 0x1e5436d470b8db6)) (q (w 0x197632e814d0162 0x15b4239833f0761 0x1f3e3de87528eff 0x14723f0c1f30d85) (w 0x1fd6337835f0b8e 0x1e2632e85630f11 0xd2c1e3809d1399 0x18ac02f8063068a))) (q (q (w 0xb3c17182dd11fe 0x15b41dd82b70592 0xdc15286ff0e96 0x1f4c071894c8ff7) (w 0x58436d81f90f2a 0x1bfc3a580630d86 0x22e2401c73d029a 0x174c320861b099e)) (q (w 0x1f4c05a80bb04c6 0xd2c160870b0f2a 0x1d9c17382e3068a 0x1bfc3a587591006) (w 0x1cf4152843f029a 0xef439182af0ff6 0x1b6a131c3790f12 0x92c36181610fa6)))) (q (q (q (w 0xadc1dd853f0b5e 0xa942b1814d05c6 0x1906131837908a2 0x2040f38a070775) (w 0x2a6c32d853f159e 0x1a2c4ea827902da 0x2e4125853d0452 0x7e43ca87d301c6)) (q (w 0x1b6c2b183790d56 0x1904361816102ba 0x19bc228814d04c6 0xef439182a5120e) (w 0x83436d42638f12 0x16942a981f7042e 0x10740ec83430a4e 0x53412582910f9e))) (q (q (w 0x16bc2c6839a842f 0x1c8c2b18379042e 0xfc4228844b077a 0x1fd210bc7890752) (w 0x104447f43a9867e 0x11442b787cf0752 0x1c8c1f882a5120e 0xef40c38263042e)) (q (w 0x177a10bc789055e 0x11cc0428a97040e 0x2ba131c56d1102 0xe0c07b83a98a96) (w 0x98c1d382c911fe 0x1b6c3ca80b90d16 0x844361816102ba 0xabc10b84a905ae)))))))))) (q (q (q (q (w 0x158c1bc814d0896 0x8463c481870cba 0x10e02f804301d1 0x19742b1821111f1) (w 0x84422788f88423 0x1c6a108c65d0ac6 0x21820dac211036a 0x1e12108c56d0592)) (q (w 0xde41c783790a6e 0x45c49c868a842f 0x5ac3ac83f10366 0x159c2af8319076a) (w 0x1c8c1c782b50a6e 0x45e01b8379042e 0x5ae39e8aa71461 0x45e01b871b022d))) (q (q (w 0x26c08d85dd0461 0xd4c3a987e1012a 0xadc17182dd00b6 0x26a08dc9070cde) (w 0x52a04ac095023e 0x11e208fc18503e6 0x47c04a81890302 0x504315811b0776)) (q (w 0x10dc337873d0ada 0x5342228907086a 0xdc15283790ade 0xc4c38d80958e46) (w 0x1bac15a82f10632 0xdc3988117077a 0x46e0b58730822f 0x104c18c83130129)))) (q (w 0xa5c37582b5081a 0x1cc40a686ab0236 0x45c1c48037054a 0x1c6c0c381b50d86) (w 0x95806e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(2,161635055099923),(3,1805979735667294212),(5,1040455223477985427),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,11953958589105986699334),(22,7674638256168252850309),(24,108313439338637),(26,1139543212245655721),(32,4464580496830585651207),(33,319495),(46,1476534279),(53,8892393605753159688332),(66,1040433780048076967),(68,1121522765952377038),(74,118210721783934),(81,1270064574820999191),(82,57181114834952),(84,1108005919353659542),(86,9076798003793396162710),(95,118209647976595),(109,5838979091),(110,5839142919),(118,1335409),(119,4169459613798752854093),(125,139103322169477),(127,1153060607324987597),(129,16979533911),(130,139103523110999),(131,122604070223934),(132,3557007380),(141,8486529163898787495972),(142,981897982156111924),(145,9335137996365948010692),(158,756666866718195799),(159,262473816140686350512724017158),(160,1040449722765156487),(161,224307217989731),(164,80273342496881),(165,74357793388417197140459718),(167,74357239927539943622721671),(168,3984965149814423920645),(170,1315079681447600132),(171,1823994134176776196),(172,139102718148804),(180,810742502202318980),(185,1324114368627269638),(190,95668787273862),(193,1121527164602982497),(195,11073994872),(198,1819524076030214197),(199,10134478901),(200,1806001728584532012),(203,38387564232378275183771710),(206,123709488234656),(207,67625804152854),(208,126457663250575),(209,102266259734690),(218,125908511137918),(225,2545947948336506011654),(230,4564057206446336809721012212007047),(231,72241877799447149084442760),(233,1099002018566652100),(239,4026900497),(245,8892267488468502978696),(246,837766848812695697),(254,277331515939669825596911108140),(260,102266662445202),(264,8523409190731657134287),(268,77380587629368028023267496),(273,4058752127208035762239),(274,572019281995743291),(281,1376377),(287,8486515706431924699238),(289,999894785526513806),(291,163857),(292,1153060609606951141),(297,120409678061716),(298,556722723944823243670832252445381093605405),(306,1139535514053419196),(307,307041168527758110209454997532),(311,851279847053607069),(312,1153060609002479789),(314,1139514621251829917),(315,57181383213061),(318,1819524075560099884),(323,8214690355266556165292224770646037),(324,118761350267061),(329,80273342496835),(330,127558852010071),(331,69823657410009289765077124),(333,138554573168781),(334,887298196832829572),(335,896305396087570564),(336,950348591616016516),(337,124804368744580),(342,1459221259950268420),(346,125358017388676),(349,8523726907),(353,572014334193623110),(354,6912925703),(355,12027736550504854511622),(360,5838544903),(361,126457663250566),(367,134154915315859),(368,72845344589573134576918664),(372,490949539357368390),(373,8301958157414907936913),(374,8389115933),(375,15053020595190753755202),(377,923326993851793540),(379,68726725271643),(380,932334193106534532),(382,123315045795675641727402050),(383,986377388634980484),(384,136904298873028),(387,57180846399558),(390,14499438108649581494276),(392,1373656164356964396),(394,9445872508401713086673),(398,77379554463065167384281233),(400,1026906485068472348),(402,468430992672677956),(405,57181517684783),(407,1153060609203331133),(408,123709488013469),(410,1139537711398051893),(412,9076770979996205965462),(419,1013429776952729726),(420,123314603042287727034376258),(422,9445872513350320791700),(423,572019281996030039),(427,572019281995628561),(428,56631157776391),(436,33853833920188962826453008),(437,1040455223880638614),(443,1751949738842415122),(448,9187514495383337353363),(454,14497120404),(458,9445872513350320717972),(460,139103724535895),(461,1031446924845834437),(462,572025877991931983),(466,131948576833633),(468,9261211365596405596307),(473,999917878962077846),(476,51683154124822),(485,468429893161197645),(490,53881573187643),(491,16711868564),(492,34156065411119766730629126),(495,123314603042287727302688797),(498,1121495822816559236),(510,5192923328738667936553083063124100),(514,1130525566757953671),(528,277318517883936931955645480969),(531,1044962115666501694),(536,136904097587350),(540,92368775725188),(542,1153058410315186401),(547,9003051565391419875492),(555,1062977070777794724),(557,1139543212245418147),(558,1071984270166614182),(564,508963939410526255),(565,4161134614),(567,986391683225854100),(568,117653515968550),(571,1071984270166769830),(573,14496997523),(576,572019281996062790),(579,6912925778),(596,126452293902441),(599,7181320242),(601,554003234286264358),(602,4169459613798215843917),(603,108308875436111),(604,1548415),(609,309519165997544756919495245870),(610,5050929127934815293999836757803145),(611,1121527164602982598),(615,13429734148748914294828),(616,13429788193594314162220),(617,20605326119329653072614739004164243522),(622,3006759),(625,626473226597592412882832957588),(626,1135039063399170220),(627,1135037413527748780),(631,626473529050466815860102471842),(636,604186376475573839181181763732),(637,13503584177088541343790),(642,131957436039342),(643,131407076245678),(647,92917189247028),(648,37480722203630075017445425),(649,68725986951245),(650,572019282331631663),(651,38387564205351728073662512),(652,508963937866588197),(669,8389402701),(696,279807395833728110513388732462),(697,1153060609539891428),(698,468429893093924934),(699,218257487486985),(707,8389492795),(713,138555311210682),(726,140754468831420),(728,712724),(742,1751936540138848260),(743,5839142982),(744,74357830281905344760963279),(745,1787965337157812228),(746,1139548709736612044),(747,1751958533056086060),(748,1769972931565568044),(749,1842008532686258180),(751,74357940935341591244529842),(753,3350799),(754,3252501),(755,19949194611137382822494212),(756,3350811),(758,572024229798355023),(760,20856405592772658254225414),(762,3252519),(764,3350823),(765,14352044320389790793794),(766,14499618272979467206722),(767,1783483730447679532),(768,14794766178158820032578),(769,1819512527466643500),(770,1842030525603495980),(773,69825498669085),(774,80273342496875),(776,3318085),(777,3318087),(779,14942340130748496445506),(780,1787978535861379090),(781,14610298737421724516418),(782,1801492083522560018),(783,1837518131762454546),(784,1139548161054703743),(785,3318109),(786,3318111),(787,1026900988382969956),(788,1134987379439861884),(789,80273342496894),(791,12876304794493026664514),(792,1080944183911415920),(795,963850593599782998),(796,1035908187637710950),(798,1008886589873487968),(802,62129319985231),(805,810728206269186100),(807,657604719426961424),(808,9445872500154973249752),(809,65591494578024475215929478),(810,4422080338314117699579800034803847),(813,76473561164678446676459677),(819,1139548161054703678),(824,14496866437),(827,69826572509251),(828,2150175605558518084890695901233196),(833,1328620168083259436),(840,68727664943149),(841,4161183751),(842,1117012568181407864),(844,75264635367612055832600772),(847,69827377897532),(848,9445872502350774812829),(852,69825095983126),(856,9445872508401713086612),(861,32040297616812779986280454),(867,4026966036),(873,68725986926609),(879,9445872513349582594236),(881,8855473082259450224692),(883,7583809553),(885,125352782274665),(886,131956831363177),(887,567510734566326359),(888,1328598175904317446),(890,98966516506685),(892,1116972980930379896),(894,9445818456959444779215),(896,1026919679208005684),(909,118207634505854),(916,508963938873499696),(922,9076838540037728886919),(928,123705863684112),(930,68727664844845),(932,8389484597),(934,8523825262),(941,572019281996005463),(942,499956188252192790),(943,69827377741886),(944,1135032458745421929),(945,572024230469492798),(946,4612172464368527310884),(947,508963939007627272),(948,180241),(949,8254898198),(950,9334836216703174738065),(951,1108009218291196054),(952,434205),(953,76471790025011701868167220),(954,140754468921580),(955,1823994134915072006),(956,262472306053458114634320543810),(957,9335174030110970544343),(958,17614360195764928003663795611616059396),(959,574474002033400409435856822470),(960,1044962115666583639),(961,69827377872990),(963,9335097462319832539309),(965,69827377872958),(966,436896997912920086),(967,8523825246),(968,8523849822),(969,262470492332655769768214151186),(970,3557064724),(971,136905640345652),(972,9445872501803837726869),(973,262470492037476332793191841836),(974,9076897086833086128283),(975,140754468380829),(976,77380587606819239265419426),(977,572019281996005438),(978,139102718148756),(979,218257487486980),(980,69825498669118),(981,1139532766213980314),(982,4612194980717128024093),(983,1450044),(984,69827377725500),(985,1040432),(986,8523235366),(987,69827377725493),(988,4543789646985258791548578461524104),(989,67707742001203571661652110),(990,7584096350),(991,69826572460119),(992,13540387581146570522690),(993,2271904730338006202848682145497134),(994,1376319),(995,8523595814),(996,8389042212),(997,4161183782),(998,139102919516317),(1000,1139514621721690274),(1001,4026966052),(1002,37783101313563761207377956),(1003,8523317296),(1004,1126021967331868829),(1005,8523259942),(1006,57181517258799),(1007,69827377856604),(1009,117661570228358),(1010,9445854497302007029976),(1011,68723033915412),(1012,8389042196),(1013,7584096348),(1014,5838979110),(1015,140754200363223),(1016,8389115957),(1017,5839044646),(1019,6308945990),(1020,69825498636358),(1022,8523235350),(1023,9445854496202495418584),(1024,38387896282777701094899756),(1027,134154915823637),(1028,1237012),(1029,563017029805252677),(1030,262472305979671133941301526556),(1031,6510313489),(1032,68726724927508),(1033,77380587629368027419279576),(1034,4612172464368527114300),(1035,68725651431484),(1036,9076798001593970114583),(1037,1157562001888608368),(1038,136903761657942),(1039,16711590014),(1041,8523751441),(1042,11275468809),(1043,9335097462319832473764),(1044,69825297104947),(1045,572025879736918108),(1046,118210654806173),(1047,53332622745609),(1048,119688342092277903646015517),(1049,1220695),(1050,108307264618504),(1052,1044961022799282309),(1053,7305658333200229924999),(1054,434181),(1055,756690507694612574),(1056,103364831715475),(1057,7583793169),(1058,563000534983155732),(1059,68723033915421),(1060,88521223159824),(1061,134154513055765),(1062,117659019255903),(1063,311992929939422362203222278210),(1064,68727664902197),(1065,810733704968315012),(1066,8389001245),(1067,136904231526496),(1068,74357830281905344760897734),(1069,810742502202318983),(1070,572024230469492830),(1071,1121523316177813670),(1073,9076811514592278274246),(1075,314470321470415540720478142508),(1076,9003096605238333579460),(1077,69826572509201),(1078,9445746396066469306528),(1079,563017031214735420),(1081,896273507364388902),(1082,9002677697896495341604),(1083,56825933763533429223432340),(1084,1080981565830127687),(1086,9076843046387410083975),(1087,134151358357565),(1089,495453140528439343),(1090,4686017992406793510960),(1091,72846082459336082153635976),(1093,9335174030110903541857),(1094,9445872504553489522904),(1095,1135033560404377661),(1096,139105000063037),(1097,75264155684703894810968198),(1098,9003038048545895186580),(1099,507923),(1100,1153058409308528856),(1101,47833453936662),(1102,2535603291981519605144082547425326),(1103,7674633757517434462344),(1104,1098997070428545181),(1105,1139529467074879645),(1106,118761350144133),(1107,1117015317564457080),(1108,1823994134915096582),(1109,9076770979996205637767),(1110,544994935452770340),(1111,8523259926),(1112,8523227183),(1114,779215654804922503),(1115,8412282810545212244004),(1117,4612231016111485501508),(1118,1153045214162182304),(1119,16912310332),(1120,572025879736918076),(1121,8412661156899544367261),(1122,8389484636),(1123,8523538485),(1124,8389361723),(1125,1117010915222388856),(1126,69827176046639),(1127,1135039063399170237),(1128,307042983687519092713074475052),(1129,563007134804353069),(1130,307042983687532610109160570929),(1131,9335137996365679403184),(1132,3288719382),(1133,8389361709),(1134,563007134804615245),(1135,468430992672219143),(1137,38387859393793700307288109),(1138,468430992672809039),(1139,486445941273698372),(1140,92368641335345),(1141,468429892825489444),(1142,131952670801969),(1143,9445872479811256221844),(1144,117659019386977),(1145,8523595835),(1146,1013429776952729733),(1147,477417848546099222),(1148,134154848600212),(1149,1548350),(1150,69827176439887),(1152,8523849787),(1153,19949194611138482535448580),(1154,108312969494662),(1155,57181114761233),(1156,1026940575633997924),(1157,134154848206917),(1158,9224493560170953719986),(1159,972895727079120967),(1160,572024229395554366),(1162,8892262985418631422092),(1163,1085494518219399313),(1164,277332120402588641210264829996),(1165,981902380337037398),(1166,1024059),(1167,2576128491365168170659189658861612),(1168,139103322169492),(1169,34156065411119766730620934),(1170,222108462866476),(1171,633901773527669405503907332241),(1172,1153060606586691772),(1173,108308875231240),(1174,6912925715),(1175,1035947774888738918),(1176,68727664812061),(1177,122408425186410819356295234),(1178,119688342092277903713206338),(1179,609138438975003871652071751702),(1180,68725987065885),(1181,6510329873),(1182,74357129229057796870897672),(1183,99515802632220),(1184,896315842521899142),(1185,75264487748623469882228902),(1186,74357498236005667501834374),(1187,14966071376),(1188,74356907868128918664650832),(1189,572025879736934462),(1191,7564011834922329342097),(1192,8892267488468502978700),(1193,6493974569610130817159),(1194,57181114851396),(1195,180231),(1196,9003096601389706879145),(1197,563007134804754509),(1198,130307430326404),(1199,4094124070),(1200,98531291680774055686422596),(1201,119860593524904),(1202,468430992672825423),(1203,21103746043025966528323443807335579714),(1204,6912622639),(1205,56628204453895),(1206,2150190453584585924434242635448324),(1207,109408386940996),(1208,38217860739756093822885803305158148162),(1209,8412683654553561759844),(1210,88255422209552704338296836),(1211,8523669591),(1212,495453140528414807),(1214,563012082607030325),(1215,74357424381469331744276614),(1216,60480052568151),(1218,73753367372096930460377261),(1219,9003096605238333579428),(1220,8892168410377152118929),(1221,1108004270018969750),(1222,99517077823622),(1223,6308946002),(1224,508966138433806372),(1225,68725987041367),(1226,68727060832333),(1227,5838635016),(1229,16040583354),(1230,75566940623003906559590578),(1232,1139548161188749475),(1233,9335065929422772338834),(1234,134154915823749),(1235,136903694893189),(1236,131956697145449),(1237,468418343120994309),(1238,139103322169540),(1239,999917878961823879),(1240,999917878961578119),(1241,75323526398020),(1242,69826370846742),(1243,2576128491667288936085707345477676),(1244,59243416400319521383055493),(1245,1040444),(1246,7674566190327542120583),(1247,6510329933),(1248,30830043577577798159613956),(1249,609133602681357510002217107588),(1250,572017631654699070),(1251,8523368657784919343254),(1252,508967238012510256),(1253,1008926177124515936),(1255,1139543211977195665),(1256,4686022496006420889679),(1257,55528894382125),(1258,139105000063164),(1259,74357498236005668642668679),(1260,8560329705974398263431),(1261,119687567288493311217205314),(1262,1099004217589399685),(1263,9445872513349582594196),(1264,1474681),(1265,572025879736934494),(1266,9187577559523090243800),(1267,123709488234653),(1268,9335137996365948010660),(1269,9076798002144061571207),(1270,13503521126143398363185),(1271,69827176570983),(1272,136904097587335),(1273,131957436178606),(1274,74356907868128915443753095),(1275,72846340682231216505757705),(1276,609139043437913678975786860679),(1277,1153045214564909213),(1278,9076838537839242788999),(1279,9187577559523157352663),(1280,69827377897575),(1281,5838979125),(1282,1153045214162190431),(1284,65894242622850078675615876),(1285,1139543212782297220),(1286,9076870067984168173734),(1287,69827377766487),(1288,68726725247029),(1289,8523620439),(1290,5839044670),(1292,247607957420766206619247853574),(1293,1450111),(1294,129757943210147),(1295,32039854985043497655459884),(1296,6912925758),(1297,1315079681447600149),(1298,1652879341253935148),(1299,163859),(1300,69827377856572),(1301,508967238281003105),(1302,1819512527668027438),(1303,92369446740029),(1304,468430992873914404),(1305,1153045214564843677),(1306,8389115963),(1308,3557007377),(1309,783720904035377307),(1310,1035947775090065607),(1311,7305698876042572267655),(1312,9445872504003733766317),(1313,76472860107361394892587153),(1314,925743),(1315,76470978332271153312407700),(1316,1324114369768120326),(1317,77380587606848376122130589),(1318,6641507992001781465140),(1319,3557138452),(1320,572024230469156911),(1321,9445872500154771898583),(1322,906210496653181138926179958844),(1323,9445872513350387933409),(1324,69827176136751),(1325,2576121063724932449364843182899244),(1327,9335097462319832473769),(1328,136349106503689),(1329,74357830281905344559308966),(1330,9335137992516784357521),(1331,1117016417612955768),(1332,572019281593229374),(1333,9445746397715132317841),(1334,7305671852795540676743),(1335,999896434793955470),(1336,4686022496006420889647),(1337,180229),(1339,1476558855),(1340,1044962114592628775),(1341,2031669),(1342,1112516666678870180),(1343,76171182140333495109787796),(1344,1116971880479072316),(1345,9445818456959042035872),(1346,986376289861664908),(1347,1121524411662205030),(1348,572019281995980887),(1349,10133946418),(1350,10133946421),(1351,1117024664285020265),(1352,74357793388417197140197542),(1353,1139547061609234532),(1354,2576175536713622981926657091674158),(1356,77380403053821106177941624),(1358,262463237855265752722788368388),(1359,433311053604868139712348897324),(1360,1153060609606852813),(1361,9335174031760842088664),(1362,1842034377115516977),(1364,126459139006569),(1365,1035926878462746676),(1366,1035953269560516713),(1367,125355265302633),(1368,1139547611433074913),(1369,139102717714579),(1371,69827176570927),(1372,846764701413154949),(1375,9003042552146193694926),(1376,1044962122512277637),(1377,1819512527667970077),(1378,1010196854899879905402200621122),(1379,125358352932996),(1380,32989308690452),(1381,544997684701659216),(1382,6641535013599545688116),(1383,125908712800453),(1384,468418896635412488),(1385,137453853434013),(1386,139103120875677),(1387,1139543212379906212),(1388,134155117199508),(1389,139102919524548),(1390,1153060607324881084),(1391,139103723774005),(1392,62128917159965),(1393,6510190621),(1395,222108932980796),(1396,307041169708493860410606764060),(1397,11275083863),(1398,222108932980765),(1399,34156065519223753128034333),(1400,1819516378978566173),(1401,34156065550755547723612189),(1402,5192923328738667936553632818937988),(1403,1842008535035191302),(1405,4685981961960238669911),(1406,572019282063188055),(1407,32038969464750270773895174),(1408,80273342496831),(1409,4361203391989789400602839052197981),(1410,299612623073524233973356855324),(1411,75264635322576059558822052),(1413,1121524415823511604),(1416,269902968640626434001976442908),(1417,21103644601263457654040081686400999470),(1418,8523726870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715732,get4 s2715732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e058825b0425 0x53408b821d0db5 0x1d6208bc095071a 0x2541bc811702b2) (w 0x1d642af8392822f 0x7e410680b104b6 0x19ba08fc6db0f2a 0x30c123862b0282)) (q (w 0x5062b388f90162 0x5ae0d781ab0521 0x14d416d83cd083d 0x804068837501d2) (w 0x1ef20c0c61702ae 0xf5400384d10c3a 0x24941468897146a 0x5ac0c086430c06))) (q (q (w 0x259402082a70556 0x46c21b832b115a 0x47c0af81410e7a 0xe5c0a686ff0e96) (w 0x45c1de872306f2 0x1b0c04a86eb0e62 0x3a2003c187036a 0xc4204ac05f01aa)) (q (w 0x19446c81e504f6 0x132c0748291051a 0x1b6c0b08731097a 0x5343a585990fa6) (w 0x1b0c06c81030eb2 0x14a40b088b6822f 0x5343e9859d0db6 0xe8416a80e8823f)))) (q (q (q (w 0x32439888750892 0x1b6c345856702c2 0x45c08f825b04c2 0x3640818759029a) (w 0x58436d41178d86 0x5343b28a110e62 0xb542f38996823f 0x285406d822b008e)) (q (w 0x24b4002414181b2 0x176404a81570be6 0xaac0a0827f124a 0x9fc3418a488283) (w 0x14bc113822901ba 0x46c222845f0a62 0x50208dc7310e96 0xae450f414184c2))) (q (q (w 0x167c1d085850ed6 0x132408d8141102e 0x82c0b087310996 0x3640a686ff0e96) (w 0x1b0c08b811f1192 0x1c38981030eb2 0x1b6c0b086eb030e 0x1c4c08187590f92)) (q (w 0x1b0c0a68187000e 0x35c02e81e4800f 0x180c2ec81570c12 0x176148828d037e) (w 0x2bd208bc3050559 0x1fbc253849f0702 0x3ec118822f0b7e 0x2b620380ac8237))))) (q (q (q (q (w 0x47e1ad85c30851 0x5062ab843b160d 0x20ea0c0c411159d 0x1e43dd87b90392) (w 0x61e2aa8a92830b 0x115a0c4c2611375 0x1d603a80310636 0x16ec1f880df0861)) (q (w 0x276432586db0502 0x2b041cc84e90d92 0x1b5c36781830876 0x124c24486cd0d5a) (w 0x1ab20d7c47f091e 0xd7408e41b3894a 0x2c2c36741b586c6 0x83624086ce8393))) (q (q (w 0x1dea10bca130db5 0x269c14f4263894e 0x27ac21883b101be 0x1b6c34785bb07e2) (w 0x1b241bc83bf0ad6 0x117c36d86e3042e 0x85c36483bf04c6 0xab636d82810db2)) (q (w 0x141a16bc2810db5 0x1e5c1c54305922a 0x2522188c379077e 0x6bc18882a512de) (w 0x1b642b583bf06f2 0x1b541a982170d92 0x38406f89c2835f 0x16f43f74297852e)))) (q (q (q (w 0xab4367849f035e 0x6be10b86c90db2 0x1ab2066c0090199 0x30442941af835e) (w 0x3ec08d834d07fa 0x98c08dc3c10b7e 0x6bc36586d90782 0x1d6a10bc6ad087e)) (q (w 0x129c36a8315140a 0x1b241e185731562 0x1b6c21f86ad042e 0x6bc36586d90b7e) (w 0x6d44358658842f 0x1d6c1f886510852 0x1b241e18a570daa 0x1b2c36c85bf0db6))) (q (q (w 0x6d610b86cd035e 0xf043cb81b30afd 0x85c36681b50ad6 0x1b640d786cb0b7e) (w 0x6d6206842c8367 0x1b241e08b0b0ffd 0x16fc0d986cf0732 0x1b643cb81af0d96)) (q (w 0x6ce25386ac835f 0x130444281a71321 0x98e07a811c842f 0xe3a156c563157d) (w 0x192c15680ad014e 0x158c35689d91582 0x1c042b6843b0422 0x11fc1bc83bd1556)))))) (q (q (q (q (q (w 0xed41e985528623 0xde41c780a70156 0x2ae21d856d0ac6 0x21a21bac56d0ba1) (w 0x4741c0cacf09ae 0x2b0432580ab06ea 0x10ec35686d513b2 0x158c23f8aab0926)) (q (w 0xea41ed43838e02 0xe24567841101fa 0x30433a40fd86f2 0x160c2cd83e70726) (w 0x1dcc22986d90976 0xde407e83a98ac6 0x37c1ba848b0922 0x11fc4ec8ac10c96))) (q (q (w 0x10ec24986d50d5a 0x1b6c1c187011556 0xe0c18886ca8707 0xe0e4d28a4c8623) (w 0xab4056814f071e 0x15b42b183790422 0x14140cd8208876b 0xb3c1e9847d0aa6)) (q (w 0x15b41bc88ab13d6 0xcc22386ac879b 0xf3432582b30722 0x10ec2b183790156) (w 0xe4624c86ac8067 0x158c1bc8033157d 0xb241c8877e8067 0xce21d83790066)))) (q (q (q (w 0x11e4239817713e5 0x126421d856d074e 0xc0c2ef811c8723 0x183c0428023040e) (w 0x17c27485cd08ea 0x1b141728acb00c6 0x1b541a9843f0622 0x111c0ae82b7013a)) (q (w 0xb2407e84530976 0x37c1bc856d0776 0x192c1de86cb0722 0x10ec01989d91582) (w 0xce35684990ac6 0x1b2c1d480df01f9 0x142422f843f077a 0x192c1bc86db06ea))) (q (q (w 0xcc24a89d91582 0x2b3c1d440fd8876 0x3f41da80ab0d96 0xdd4284845f087e) (w 0x2b0432583790db6 0x10ec019849513b2 0xef41da40338d5a 0x18c02f85d281fb)) (q (w 0x22c01280ea8723 0xde41d8402580c2 0x65a045c56b077e 0x237c4b5419789d6) (w 0x1044209811c8753 0xf3606f864a876b 0xb721bac49506e9 0xfec1a285b50652))))) (q (q (q (q (w 0xfec1a284188653 0x10ec24c89d887a7 0xf3c050879287fb 0x3bc15d879a8143) (w 0x13ac21b821708d2 0x85e16789c681df 0x129424f820d0d99 0xadc3f786d50d5a)) (q (w 0x8363f781b30116 0x6ba0d9c1b30fdd 0x6cc36a81c913c6 0x6ce3f7820d07e2) (w 0x16540d9840d0b91 0x29c17941c9835e 0xde44d383d7056a 0x7244f884310716))) (q (q (w 0x15641bc868f01fa 0x6bc2ca81b30b92 0x6bc2c1874c81fb 0x26f207ec0fd0dc6) (w 0xc64070813513ea 0xe2c06082b50c96 0x19d41a189a707ae 0x24ec49c841d0cb2)) (q (w 0x15ac2ac81af06f2 0x3f42e186cb07e2 0x31c56640fd8366 0xde42ac838e8367) (w 0x3f44f884310706 0xa7a07ec55906f2 0x22c4f88431014e 0x22c15783b48117)))) (q (q (q (w 0x3f44d383d70716 0x29e2ac83790d1e 0xde407ec0e1042d 0x83607083cc8393) (w 0x29e05389e10dad 0x47210bc0b101c9 0x44066429f8fb2 0xc663d3861a819b)) (q (w 0x22d451f8a3b0255 0xe0e09a80e100f2 0x14dc47c84b90ca5 0xde4053868f0776) (w 0xe0c1e6c8090366 0x241c32c83838d1e 0xb7415b82e700b6 0xc441de86cb0d5a))) (q (q (w 0x106605383bf0dae 0x39457189550631 0x18c20c86750c16 0xc4436886c505ce) (w 0xef436583bf0dae 0x15dc49a4419814e 0x39457180eb083a 0xef436586d10d8a)) (q (w 0x56c01c4445814e 0x24c199838282b7 0x16c542811d00fe 0x19d40328659026a) (w 0xb2c1c14447888a 0x1fc09580f10c96 0x1b4106813500b6 0xf6a224c0650cb2))))))) (q (q (q (q (q (q (w 0x47407a88f90a72 0xa941bc84470892 0xf6e22286750832 0x1e416582630255) (w 0xf6c0d9838301c2 0x16c0328659026a 0x1ab407584450cea 0xd04079899a8707)) (q (w 0xebc1d5812b0262 0x24a1d5c07f026a 0x834073806d00b6 0x2622049c135019e) (w 0x1b401680e792a2 0x3c407982cb0c96 0xeac049812b0776 0x29c1bc868f00fe))) (q (q (w 0x24c095402d826a 0x1bc5424093826a 0x1e403e81b30346 0x3d43ec85910126) (w 0x1a3c09a802d023a 0xd4c36a834306f2 0x1b2c1c183550cb2 0x186a016c0a7077a)) (q (w 0x182c07280eb0aee 0x1b44362802d0cea 0x1b2c1c183450696 0xa3a016c0a7077a) (w 0x23dc4dd80938352 0x1b14067811d8502 0x1fc131420d8da2 0x225a096c131025a)))) (q (q (q (w 0x179c33a812d04f2 0x29cc074805f0d8a 0xb410687690cb2 0x1da432c8675026a) (w 0xe0e49a883084c7 0x98c0598ae30ba6 0x1b1453980e900be 0xef4365802d0da2)) (q (w 0x1e9c49a4263814e 0x38c05286d10d8a 0xef4365802d04c6 0x29c1df86d70622) (w 0x11449588f8875f 0x20c436c85d30abe 0xc4436886c51272 0xefc36b83bd0d96))) (q (q (w 0x2c405b83af014e 0xb413180e3013e 0xb9402281c2875f 0x186a1edc355120e) (w 0x4b41a282790f52 0x2f417285e5026a 0x1b443628001008a 0x11633a809f01c6)) (q (w 0xeec29f83ab053d 0xb9c1718343056e 0xf6c32c80450386 0x38c05283af0cea) (w 0x1b14016820d04c6 0xef4365831106f2 0xb605383bf0dae 0x1b3c1578b050d99))))) (q (q (q (q (w 0xeec29b856d11f2 0x9c17382e3056e 0xde436289030386 0xefc36b83110162) (w 0x38c067802d014e 0x27e4ab804581aa 0x1f4325815b0345 0x26c048831300f2)) (q (w 0x4d408980f303da 0x1ab404e80710d1e 0x3a402d801f0bce 0x1b1433a8045013e) (w 0x23e200fc0b1005a 0x1e9c07440458abe 0x2dc1c185d300be 0x1b44362801f0166))) (q (q (w 0xc0c05383bd0d96 0xe44075401f805a 0x1b2c36886c5126a 0xb418180a7077a) (w 0x26c1c888308137 0x1b2c07586d10d8a 0x289c00f80a7077a 0x1ac36a409b803e)) (q (w 0x160c2ce886f0976 0xac447c855f0db2 0x464078824b0c96 0x6cc03881350226) (w 0xcc16786cd00d7 0x19d405383bf0dae 0x1ab204ec02d0136 0x24409580f303da)))) (q (q (q (w 0xb4c028804d026a 0x29c34783ad013a 0x26c33a807105e2 0x3bc2694051805a) (w 0x1b8c1a9894b14d2 0x1b3c36886c50daa 0x39c04b409d8f52 0x3cc13c809d06ca)) (q (w 0x38403c812b0262 0x4d403883030d1e 0xef43658311079a 0x7c05383bf0dae) (w 0x144016809b0cea 0xeec070806a803f 0x7c019856d0d9a 0xde404d867500a2))) (q (q (w 0xb405383bf0dae 0x14dc4858906803f 0xd5407580b1127a 0xde400f865900ca) (w 0x1b5c1de86cb0622 0x25a00fc0a7077e 0x714589402d80f2 0x1f1c14787a90b76)) (q (w 0x1b4436282811376 0xed41a2830307e2 0x29c1de86cb003e 0x1b2c00f83f1083a) (w 0x277200fc0a7077a 0x6a447b40338ac6 0x7e00f86da80a3 0xefc4d3808b07ad)))))) (q (q (q (q (q (w 0x126452f406b86f2 0x2ec186408b8876 0x26e22f8970812f 0x87a04ec1030df5) (w 0x6dc10f409f8186 0x29e2b2816508aa 0xa7205ec5651309 0x18c2071c4591072)) (q (w 0x38c0b380e78292 0x3b435140e38aca 0xe6062803881db 0x114a062c19b0a09) (w 0x1f0a077c563159e 0x704286832d0792 0x22fc14585b90b6e 0x160c428830f0b2a))) (q (q (w 0x1e6a079c25b0f62 0xa342d081bf0612 0x4b646d88c90522 0x56e17882f50829) (w 0x167452a830f0f81 0x167c1e485830f62 0x1e2c3af832d0b06 0x59e2b3868e82cb)) (q (w 0x6ce14687f110fe 0x59e43f825b02cd 0x19e20dbc5631339 0x26fc20d841d07ba) (w 0x89c52482288387 0x27b44588a24841b 0xa2c0d5859c84c7 0xc24174428b84be)))) (q (q (q (w 0x3b214fc3070fbe 0x155455142e988b6 0xc4624c8ac0861b 0x1b7a1b2c5bf13bd) (w 0x125442c43ab8b7e 0x53e1bf814e875b 0xd321bfc5570d31 0x155c10c434d8b7e)) (q (w 0xebe1ae8a428433 0x1dfa1dac53f09dd 0x15b414b43cd8592 0xf6e2568918852f) (w 0x1e3220ac43b1285 0x9fc23542b98572 0x10624180408833 0x1c4a096c8c50259))) (q (q (w 0x102451944458fae 0x112625d8a28888f 0x1a020efc25f03bd 0x124c3a8444b8916) (w 0x116e00780e6889f 0x1f7a234c0f501e2 0x160c261825507da 0x9562fd862d05de)) (q (w 0xfb62c283c90b3d 0x23da0d3c1a70885 0x11ae14087b303c2 0x8d611b8235044d) (w 0xdfc00a82cd0759 0x16b211bc5690876 0x30416f437f8b82 0xeb61b1892e85bf))))) (q (q (q (q (w 0x4ec219886d075d 0x4ec1d7819c88e7 0x1c1c3e681030e0e 0xd741d643af8206) (w 0x16fc1d78738875b 0x62a1d7c3bd08e6 0x11440f6806702ea 0x22342d4826d045e)) (q (w 0x2b6c17f83ab0d42 0xeb418a80c70b1a 0x1e7c53282df072a 0x1ce42df83c30866) (w 0x157c1d787070206 0x10b20f6c69d0276 0x16fc1e188bd047e 0x8fe38381030e72))) (q (q (w 0xc541a6810f0755 0x108c328892f06b6 0xf0c2df80ff047e 0x3fe38381030e72) (w 0x2b741d589290569 0x3fc21980c7021e 0x40c39c83c30b7e 0x2a1c21e40ff8e0e)) (q (w 0xd942a18509020a 0xf0c07f838f069a 0x40c39c855f0b7e 0x27ec20680ff8e0e) (w 0x7b44118664847f 0x8fc39e85c10e6e 0x7b41de80fe83db 0xb9408b82e281ff)))) (q (q (q (w 0xecc15b8196822f 0xa0424488af019e 0x23d421541ed8db2 0x1a9c14b8139015a) (w 0x7e40f6873b1516 0x1b6420683c10ad6 0x1b043ac8281045a 0x7b625389fe815b)) (q (w 0x1d4405686e70cd9 0x15643ac828103da 0x231c36c40ad8d82 0x1b040568711045a) (w 0x1f8c4a240ad8eb2 0x176c4ed83de847f 0x289a136c5e70ba6 0x29a457942df9152))) (q (q (w 0x181c075806103ca 0x2b0c2eb81571152 0x3443d987a91162 0x474127825d01aa) (w 0x2a7212ec2811376 0x27021b2c003107a 0xeea1d6c0d50006 0x7431482cf141a)) (q (w 0x5b41f884e9075a 0x2fc4af88f30576 0xa0444b868904ce 0x1cec2b687470352) (w 0xd9412e86d9019e 0x1d1c388811d01aa 0xa0444b89bb0006 0xeb650987b31162)))))))) (q (q (q (q (q (q (q (w 0x107a12ec00304b9 0xb1c4f68349060e 0x17e42fe86130c9a 0x24440b985f30bee) (w 0x99c11c895f0576 0xd940d487a91426 0x22c4001811d01aa 0x26ec14088970f66)) (q (w 0x166a163c45f04ba 0x98c3cd84c307c6 0x160c3c582511222 0xc22f82c704c7) (w 0x6a414087a91162 0x98a163c9bb0f66 0xa043d488b10006 0x29b433242638352))) (q (q (w 0x27b449781e30596 0x18e42fe864d0606 0x5cc00e85f30bf2 0xaec488816d1382) (w 0x99c3e6823912be 0x1ae405f8263075a 0x284c38386cf0d02 0xd9406781a90f52)) (q (w 0x22c4001811d01aa 0x26ec14088970f66 0x239a08ec2c704ba 0xd2428941e38906) (w 0xbf41fb83f305de 0x6e418d84e68473 0xe4456882e48373 0x13ec32386490bfa)))) (q (q (q (w 0xb1e169886284c7 0x364074803f0fd9 0x17d415e8172807f 0x28d414781dd0bfe) (w 0x6bc12f86d1007e 0x36411580d91136 0xac41c6403f851a 0xfe16b803e85a7)) (q (w 0x10b409b86f50519 0x1b6c140879107e2 0x1b542e181af0786 0x4dc219403f807e) (w 0xfc00f86c885af 0x1b2c50786da807f 0x6bc00f86c9007e 0xfe13087ac803f))) (q (q (w 0xfdc0d7c3450839 0xc6e0b58a2885fb 0x107a1a2c563130d 0xd961a9834987ce) (w 0x984096c12d083d 0x70423643ad87ce 0x9fc2eb43af837a 0x7e00f82308783)) (q (w 0x682118c0d514ed 0x124438241a1867a 0xf7e185880a867b 0x108e21d84950179) (w 0x162c0ff82850475 0xa162e084288477 0x189c1bd823d015d 0x1f403c89090346))))) (q (q (q (q (w 0x2be34d812900fe 0x242456982410345 0x1a6c03f812700fa 0x1cc2093c07100de) (w 0x103c484423d9426 0x3844b942418812 0x90438a823d0e0a 0x4d40578127025e)) (q (w 0x444036807100de 0x104448440af821a 0x284c382410d8826 0x4461208715021a) (w 0x2be057827911f5 0x164047c08f0681 0x4c416581d103aa 0x189c07a80e1002a))) (q (q (w 0x1b409a8841022a 0x1c4086807d015e 0x49e1ae81cc821b 0x124093823d0e29) (w 0x1f44208627002a 0x1c403680af026a 0x134047404981ea 0x1641998098809b)) (q (w 0x7440ea81cb009a 0x3d400a80490262 0x4d442081150c4e 0x1f4057806d00e2) (w 0x75a024c10d0e0a 0x4840c2808d0096 0x43408a807d024a 0x11bc484833f0482)))) (q (q (q (w 0x1240388135015e 0x12442086268093 0x21dc057806d026a 0x4d4057806f0d36) (w 0x33c45787308093 0x7c08581350252 0x30431380790192 0x4aa025c06d0092)) (q (w 0x1c409a8111151a 0x1e4064801f0216 0x1b402480c10c4e 0x126025873104f2) (w 0x12409a80c10225 0x304073404b81e2 0x40c3a8404d818e 0x2362b188f880b3))) (q (q (w 0x1c12047c1030e0d 0xabc27240af8206 0x10ec2ab814108aa 0x16fc381410b892e) (w 0x6542c9410d8732 0x2b43904111921a 0x2ae442081488243 0x4a64a3806a824b)) (q (w 0xd8c219412f86a6 0x61612f86048263 0x65616484130775 0x1f5201fc03f0ce5) (w 0x21f431541cb897a 0x15542df87fe839b 0x756421866e83a3 0x27a11ec22d003d)))))) (q (q (q (q (q (w 0x1fa400f409f840a 0x4a43894241845a 0x1d6440d833506a6 0x8b43ff801f0482) (w 0x2c41c486c3093e 0x4a639185590d56 0x1eba017c02f0399 0x16c07441cd84b6)) (q (w 0x8a40b6818b0483 0xe640fc8759039a 0x3640e6c22d003e 0x1c4c00386c3093e) (w 0xee2094c12907ae 0x1f9c3ac422987e6 0x2c4361849f1562 0x7c0fc81290ad2))) (q (q (w 0x103c28242cb903e 0xd1c09c842b113e 0xbc06c893703aa 0x1c4c3a98569093e) (w 0xdf42a6836f07ae 0x7c12d838f06f6 0xb2c1a68759103e 0x156409483c313ca)) (q (w 0xefc1c5402f8d86 0xbc094c55906f2 0x1c24f81cc805f 0x1b0c017871301b2) (w 0x736169800e805f 0xf5c55980c70291 0x41c1d841d581fa 0x13a43a642cb8502)))) (q (q (q (w 0x163c103890c85a7 0x68c0e78474840f 0x1e6411741cf810a 0x27942df834d1132) (w 0x10ca199c5590786 0x12c073433f862a 0xa04476828e8683 0xe260078a08868f)) (q (w 0x1aca1ccca2f0d81 0xde435a802f0ff2 0x8b415b83e5114a 0x23c435e43b188f6) (w 0xde44a2849b0d6a 0x8b42b488a50a9a 0x126c4a243b98762 0xec41dc82a301ce))) (q (q (w 0xec623d822d0ad2 0x1ad4359884d131d 0xee6116836f06f2 0x14c027815b0265) (w 0x914282847d1156 0x24a42c9819b0f3a 0xad42a982f105ea 0xe3c14482150436)) (q (w 0x126c1d880090772 0x13e2ad8569092e 0x1b0435b803f0d79 0x15e4027403f8d6a) (w 0x15e42d4803e809f 0xa2406482b5062e 0x13c2a3854d071e 0x8b42ad849b092e))))) (q (q (q (q (w 0xba01fc3b10012 0x1acc08286c1141e 0x72442b804f845a 0x146c2e440538762) (w 0x87448684550b46 0x156c3ff838f042a 0x2b3c11b41338876 0xe1c27c415b89fa)) (q (w 0x8740a042378aa2 0x8dc2d74245871a 0x29c0d185c904d6 0xdec0ad8245070e) (w 0x5ec09985490aa2 0x14c21d84c710be 0x4c2ad803f0ffe 0x2b3c122403f8762))) (q (q (w 0x56c02786b482b7 0xec416782cd06f6 0x11d2027c22d007e 0x14c21d84970266) (w 0xec401f8057009e 0x874085403f8ad2 0x10541bd8193071e 0x38c1668057159e)) (q (w 0x2794076847b0876 0x125c0e882450ab6 0x854088810a809f 0x14e2ad838f043a) (w 0x7d409b8655068d 0x14c2a88387014e 0xbec39a83370856 0x13c0a584c713f2)))) (q (q (q (w 0xabc43e81d1005e 0x10ec24b80e3048a 0x3b4116847b0ad2 0x13e2ad803f13ca) (w 0x52c02b82d308e9 0xb5c01785690af2 0x153415a82f10626 0x2794064838f071a)) (q (w 0xbc2c1804f0ab6 0x105c11683330242 0xba027c009007e 0x105c19981210312) (w 0xfc116804f0ce6 0x12e4017404f803e 0x32c3388551043e 0x11ec02780e7114a))) (q (q (w 0x7c01f855b13ca 0x6400a845a807f 0x14e09d8130809f 0x14c436831d009d) (w 0x178403b40538276 0x44c036836c80af 0x3a2053c00908d2 0x3742f3410b9032)) (q (w 0x37600185330402 0xfc00f83c310ad 0x15f43c0802e8223 0xfa088c111007e) (w 0xfe11e8111103a 0x1aea088c0150711 0x9343d982571162 0x7e414087b5051a))))))) (q (q (q (q (q (q (w 0x4c6457803e8227 0x292c0dd883d1381 0xfc001845f0b7a 0x7144e441338aaa) (w 0x93435d815b837a 0x123c146825702f7 0x1dc433d81330e1a 0x34406a82810f6a)) (q (w 0x1a5c0fc845f0262 0x82c19a87050e12 0xf0c3814131807e 0xfc10583350262) (w 0x216c0be4131805e 0xcec281885f02fe 0x8fa099c03f0416 0x5f621d80090622))) (q (q (w 0x7461bd858d036d 0x74407784df1235 0x14140cd80ef8412 0x5a40bf88930022) (w 0x15a4520813302fa 0x10ec01f820b066a 0xdf41034133892e 0x60c2bd813282d3)) (q (w 0x4c41e187031116 0x4ce01f820b066a 0x81c14e81790d65 0xcec281885f0346) (w 0xf0c38181830d2e 0x20e401f820b066a 0xe1421d8497104e 0x50609881330282)))) (q (q (q (w 0xfc10583350d65 0x21426281ce82fb 0x209c0a0817d018a 0x1c0c0c1888b0266) (w 0x4c421d84970786 0x82c19a85690d2e 0x3544e04085807e 0x212062c8af112e)) (q (w 0x56c0624085877e 0x1f6c01740c58fb6 0x127c1174131807e 0x155401f820b0ffe) (w 0x5ec1074133810a 0x1c243868a4f091e 0xe3409480b10283 0x82c19a81f908be))) (q (q (w 0x56e01f8085061a 0x1e9405881c90281 0x56c4ae89d50a92 0x7e422f80e70076) (w 0xfc186820b066a 0x10fc09880851566 0xde444986b28077 0xcd400489a70a9a)) (q (w 0x26042803f0416 0xbc00484b90075 0x312004c13102da 0xa04001848f107a) (w 0xbc22f87710d0a 0xfc042830d0012 0x1dc40ea867c8013 0x16fc086871d06f2))))) (q (q (q (q (w 0xfc10580090266 0x2b3a004c085061a 0x4a431e803b8156 0xf3411783fd0622) (w 0x1c541bc843b092e 0x82c09985bf021a 0xfa055c085007e 0x75433f40c58ee2)) (q (w 0x214186872b018a 0x82c19a870506f2 0x44077410d807e 0x52c28287e30336) (w 0x5a431b40118876 0x140c54881a302f2 0x82c19a85690022 0x21418680ed007e))) (q (q (w 0xc4404584970876 0x39c01d81288023 0x441bc83cd07fa 0x125c0c1822f0622) (w 0x82c055810d0876 0x24042830d007e 0x4620889ca8013 0xee1bc83bf134d)) (q (w 0xe3c06080fd0c51 0xde41df85590012 0xee00486890076 0x2163f88281005d) (w 0xee01f80c50076 0xfa045c25b1375 0xec0048711010a 0xee05a80e48013)))) (q (q (q (w 0x2401788c7007d 0x15542df857e8013 0xfe13d83c0805f 0x1af2042c9a70871) (w 0x2dc3d340ab869e 0xa3c1d78ac2816f 0xc6c13e40c1851a 0xac45428894818b)) (q (w 0x4d403688f90066 0x213c2d980c08067 0x112060cae30c2e 0x67c2ce40458162) (w 0x436198801e81df 0xa12098c0c9003d 0x1fa4360413386c2 0x15641bc838f0162))) (q (q (w 0x32441f4141877e 0xde4044838f07e2 0x7c2ad800905e2 0x2263608141077e) (w 0x2260448aeb0d65 0x258a064c25b1089 0x15ac21883390822 0x22c00f414186f2)) (q (w 0x1b0c0a080e1131a 0x1aca044c6c10112 0x2220a0c0b10b62 0x258a044c141077e) (w 0x2241eb41418826 0x52e102801e8113 0x106a0adc2bd0fed 0x21343c8416987ba)))))) (q (q (q (q (q (w 0x5ee36080890d86 0xa3a0bec5630701 0x40c3a3417f8a2e 0xaf424582c28307) (w 0x67e10f801e8337 0x7a061c0c3003d 0x32c00f41c98436 0x73e2ad801e8197)) (q (w 0x7a0e8c561003d 0x159400f41d58ace 0x57e0af801e83eb 0x7a101c203003d) (w 0x58400f420584d2 0x81e139801e82c3 0x7a104c26f003d 0x228c00f42158fa2))) (q (q (w 0x2fe05f801e8437 0x7a10ec82d003d 0x11ec00f421f9186 0x8be477801e845b) (w 0x7a11fc93f003d 0x9c400f4245914a 0x9ae3cf801e84d3 0x7a137c941003d)) (q (w 0x2c0c00f42718f0e 0xa16105885284e7 0x7a144c20b1345 0x82c08d425384a6) (w 0xe601c801e8237 0x7a071c0e3003d 0x82c06640bd817a 0x27e04f801e819b)))) (q (q (q (w 0x7a105c423003d 0x228400f4237846e 0x22c4561828c803f 0x1de2161c2810f66) (w 0x160c2db875f065a 0xb4e0b787b4859b 0x1faa16bc5551025 0xfd451584bf15d2)) (q (w 0xa043b885bb07f6 0xc54083842885eb 0x10fc17a87030786 0x122428486dd0e12) (w 0x2804388828109d6 0x1d341978a18820f 0x1f2c58a817101a2 0xa0427581f90dba))) (q (q (w 0x280438887050aba 0x18940b7860285eb 0x1e8c47183d10802 0x1f2c322874d0576) (w 0x13ac0fc87090e1e 0x41c17a42fb8502 0x1f2c231819685eb 0xbee140848905f6)) (q (w 0x1c0c17d85bf05e9 0x1d9a17aca010e22 0x25b43cd80630552 0x7e424488970576) (w 0x13ac2dd83f507f6 0x122416989c903c2 0xaa60fc828109d6 0x8161018205033d))))) (q (q (q (q (w 0xab61de83790559 0x2c520c2c2510309 0x20ac39b42d389d6 0xbee39d873d0e4a) (w 0x18fc0ab8277099d 0x219c2eb860305ee 0x11940b881ff053e 0x1e2c27b822b044e)) (q (w 0xc36245875f112e 0x1e2c3af83e112cd 0xfa43d843118f62 0x2c42188c2610622) (w 0xc563d88a2907da 0x69a18dc49d0529 0x18d420041a78356 0x14d42dc83cf0c32))) (q (q (w 0x3ec50589ac863b 0xd44012432f86fe 0x87a03bc1e500ee 0x81c09884e30a92) (w 0x22bc11a82668663 0x70a199c281051a 0x23f43cd41c39266 0x7140e387ca866b)) (q (w 0xcde296859c838f 0x4461be837b0221 0xcee3a6875d1429 0xcd2062c0c50519) (w 0xf8c1ee81ab1202 0x1ec44288a590522 0x5a219ac58304b6 0x10440a0434787ea)))) (q (q (q (w 0xa0c466828e8283 0xeb4191893886a3 0xf9c2cf8585083e 0xdfe15b89b286f7) (w 0xedc07080df0109 0x1afc2b583bf06f2 0x120435c40858466 0x16043c740df8012)) (q (w 0x37c35e85bd0b52 0xe2c56783170d6e 0x104420981410d86 0xefc1bc855907e2) (w 0x8cc35f8085056e 0x8cc35f868d00d6 0x1afc346806a810b 0x22435a840d0466))) (q (q (w 0x21611986bf010a 0x2a241ff82831139 0x1abc42e82bb0b6e 0x13ac2c180850d66) (w 0x8cc35f80090d72 0xaf441a838a8113 0xd0c1b088250222 0x47c21684290272)) (q (w 0x1acc00486b90ab2 0x1afc2e183c3010a 0x22435e80df8466 0x7c1b784868113) (w 0x1564044839904b6 0x21435980090d72 0x165411986bf0786 0xd5c361401f8d86))))))))) (q (q (q (q (q (q (q (q (w 0x1af409c88e90cae 0x2b42df80df085a 0xf0c00486b9003e 0x86200fc2330d7e) (w 0x412044c6bd0b7a 0x21447840df8432 0x1af2088c01f0d6a 0x214359811101be)) (q (w 0x1afc00f86b502f6 0x16f405540df8466 0x1ad40bd86c301be 0x1afc00486b9003e) (w 0x7e04286b30466 0x1afc004813d0d71 0x1acc00f83f10466 0x8cc35f8089010a))) (q (q (w 0x21604286b3020a 0xfc436187c50ebd 0x7e04286c1003e 0xb0a042c24d1591) (w 0x24c14640898eee 0x2ae27b878a8127 0xa3414881bf027d 0x4160a68a3081bf)) (q (w 0x7a088c40f14d5 0x85c117411f83da 0x89c2988443029a 0x1ce413483b4827b) (w 0xa0409e8485151e 0x364352872d0eae 0x4f60e885ab0206 0xa0404a88970111)))) (q (q (q (w 0x1c24389867b0283 0x16b413584bb027a 0x22209ec23d0006 0x4e4198867b012a) (w 0xa0444b88230cbe 0xc384870d0e26 0x8ac02189228113 0x3643d981dd0006)) (q (w 0x4e419886870502 0x1d3c06c87690cd6 0x22408187430eae 0x10e09e85c10b7e) (w 0x92c14682810a1d 0x1c4a044c0430206 0x536146813d8502 0x10e021824b0112))) (q (q (w 0xb5c25388330d61 0x1d5a044c5bf0786 0x1c4a044c089118e 0xb5c253870d020e) (w 0x242df83c30e0e 0x10c04487050e1e 0xc742c5896c8113 0x54c3898281112e)) (q (w 0x105c0018a31064a 0x25a421b870913a6 0xa32083c49103f2 0xc44b8157145a) (w 0xaac09e81538e12 0x10dc1d48969020e 0x2bc021849103f2 0x145438641078112))))) (q (q (q (q (w 0x16bc2d584bb0b82 0x1aec0e3874d0b02 0x1c4c14087db0d26 0x274c125824d0abe) (w 0x4f6384849103f2 0xa040de869302a5 0x2ec2388713088a 0x7e4083813d041e)) (q (w 0x40c0218089015e 0x24a42ea40438112 0x2262af8add0b56 0x90a083c043003d) (w 0x136c291413d8376 0x11fc4ec801e82a7 0x1a403386f882f7 0x2460ec8091003e))) (q (q (w 0x7a019c0c70065 0x256400f415d82ba 0x7a0dec43b0ac6 0xd402141c78946) (w 0x1e9c1c14043803e 0x3ac0728ae300c6 0x86611e801e83db 0x17fc0ab87a70075)) (q (w 0x19ec52581bb145a 0x20f412c824d04ae 0x1c2411e8095029a 0x16f42aa86970dba) (w 0x1c24154403b803e 0x1c3400487070dba 0xbd410c87130076 0x1c1c01d870d0e26)))) (q (q (q (w 0x7a01dc2190012 0x127400f4035806a 0x3141a88184829b 0x1b4c1a3861705de) (w 0x57c00f40c58b06 0x8ce252801e82bf 0x7a0bcc179003d 0x5dc00f416182c2)) (q (w 0x90e40386c682ef 0x42134c26f033d 0xcb41ed40118826 0x14b4414874d04df) (w 0x122424987388587 0xbd6081867a85af 0xc7626483df03c5 0x13dc27a8a950629))) (q (q (w 0xc562c185b70ebe 0x28a2091c4a30245 0x2874198c4bb02ce 0x27a4314862b053a) (w 0x71c48282a301ce 0x59c4dd435781ce 0x7221b7c62b053a 0x2484541810f0512)) (q (w 0xdbc35385c10112 0x39c1ab82b5077a 0x129c28e41c9853a 0x242e18507003e) (w 0x66614e819901ce 0x39c0cd831b0d39 0x66437c801f0c6e 0x72418b831305e2)))))) (q (q (q (q (q (w 0x66614e86ab053a 0x39a144c18b003d 0x66415a4313838e 0x287419886288333) (w 0xa8c07384a113d2 0xc6e0cc829d120a 0x59c18984491439 0xc4e14e81030c52)) (q (w 0x18dc189831b0d49 0x1aac0cc829d0392 0x23cc2eb4199853a 0x1344468863f07ea) (w 0xc24187841e8393 0x52419589650392 0x6b421b82930c1a 0xa9431c81e31462))) (q (q (w 0x66431e862b0c4e 0x1ea446687c28613 0xc0c140828f0b6e 0x268415a85810652) (w 0x524184845f0ada 0x18ac15282930c1a 0x1a9c0cc863d0c6e 0xc2614e8aaf053a)) (q (w 0x193c00f89f705c5 0x39c23c8907056e 0x51c48282a50546 0x5340cc863d053a) (w 0x2abc31b80e70ada 0xfb40b44313853a 0xa440f286090bfa 0xc94483832b02ce)))) (q (q (q (w 0xa74149860d0292 0x132451881ad086e 0xa940cc863d11ce 0x2abc18986270c72) (w 0x90a0b4c29d0612 0x15641df823d04b6 0x5a4352801f06f2 0x7a11ec29d0c6e)) (q (w 0xc4e3bd8309894e 0xefc073823d0d4e 0x18dc14e81690d4a 0x23f41a3891e82d3) (w 0x1324355858307f2 0xa4440a81ab037e 0x40c31481670366 0xa7415282930c1a))) (q (q (w 0x5a40cc863d0c4e 0x7cc032864e82cf 0x51c482805b0316 0x1a9400f80e7094e) (w 0xb8a0d5c29d02ce 0x2431c82a5057a 0x6ac14e81670d4a 0x121431c416782d2)) (q (w 0x6ae0b386270012 0x6ac37c87811559 0x5a40b3847f0d56 0xd5c0cc863d053a) (w 0x7220b4c9ad02cf 0x304574419982d6 0x107c20e846707ea 0x66422082db05aa))))) (q (q (q (q (w 0x10dc19589650796 0x7cc0c5849d0c72 0x91c075864f00b6 0x51c0a2814901ce) (w 0x5a431e8397155e 0xa4c00f862b0c1a 0x18a40b382e90c4e 0x1163148167008a)) (q (w 0x1a942de84a70fdd 0x7c31480e7008a 0x284c083863c808b 0xba402286370c56) (w 0x18aa022c62902ce 0x5641e1863d1426 0xa840b381030d2a 0x11417982ff05f2))) (q (q (w 0xc243f740c18c52 0x97431541458b7a 0x6c4d6863d0c1a 0x18dc3148167043a) (w 0x48c00f41478182 0x48e0b382a301ce 0x20ba0acc55f1095 0x66451681e31266)) (q (w 0x10dc19589650796 0x37c31581130922 0x189c07580e5007a 0xa4c30681490246) (w 0x18f407381450df2 0x5640608637135a 0x18a402282a1028e 0x25a4516403d82ce)))) (q (q (q (w 0x27e0ea809e808b 0x732008c40d0021 0xbc40be40c1818e 0x37e09c8110818f) (w 0x7f2088c1d5046d 0x59c13941138956 0x51e27b88828247 0x282071c0ed01c5)) (q (w 0x4d409240a18532 0x206040812681db 0x2962092c1d504d1 0x10dc02041278b06) (w 0x5660f7801e8083 0x7a0b4c499003d 0x7a400f417d83e6 0x6660f3801e8317))) (q (q (w 0x7a034c069003d 0x5d400f406780ce 0x7e0b1801e82eb 0xa320b1c4ad04c5) (w 0x114a028c28f00a2 0x58422c41ab838e 0x7260e381b383ea 0x183414983350c55)) (q (w 0x2c436341cd807a 0xef40b3838d03c7 0xf412d81cd0c7a 0x4fc1ac880083cf) (w 0x49c1ce89b70226 0xc3c29981fb0c56 0x83c10981ad0b2e 0xa4c12d80c91022))))))) (q (q (q (q (q (q (w 0x18dc01e81490c1a 0xc54079411383ce 0x1ec4514830f04fa 0x158c0d540f384b6) (w 0xa1c07987450c4e 0x1ec451484bb061e 0x2e412d862b0b06 0x39c30682930226)) (q (w 0x105c01e82a302ce 0x1682079c1e70c6e 0x18f2089c3e3099a 0x864079c0f3039a) (w 0x43400d41278df2 0xf4079828d04c2 0x23341b4413f9602 0x7fc0e282c28357))) (q (q (w 0x4b20d6c2270456 0x4b620f832307da 0x4b4130821d0035 0x48c0b382930836) (w 0x4fc31e803d01e6 0x48e24881268037 0x39c0a682950c55 0x26a096c01b0c6e)) (q (w 0xe8c2d9837111ca 0xaf406c889b0b9e 0xa4c4ad843712f2 0x4b431c84370292) (w 0x6c31b803d0246 0x1d343a281ac8037 0x189a01ec5830502 0xa8c07981c90036)))) (q (q (q (w 0x198a00dc0e702ce 0x221a025c67f0096 0x1b404dc17d0276 0x48e0ea819e81e7) (w 0x68a096c1c70a41 0x115a09fc1590316 0x74a0a4c4d7055e 0x5a422a415986f2)) (q (w 0x20e20b3c5630876 0x7e0b4843b003e 0x65e3d1890f032d 0x12020cfc1c50d75) (w 0x15ac4c581ad856e 0x74e1bc897e839b 0x59202ac0550595 0xe7a0f3c2810d3e))) (q (q (w 0x254a0f4c3a1064e 0xa0c05541ef80ce 0x5340bb8a628157 0x7f620586fc83e7) (w 0x83e0e3816108ad 0x6400a800f0035 0x560a782c6801f 0x115200cc3bd0369)) (q (w 0x53e2ae84e102ba 0x24920aecaa505dd 0x1ec02741a7834e 0xb6016809900e2) (w 0x20ea03dc07f001d 0xb3c0bc806701c2 0x17d400285d280ff 0x6d618b88ce800b))))) (q (q (q (q (w 0x29ea101c2030bbd 0x19421042138ade 0x19c03480e6844f 0x8de3ee8ac281cf) (w 0x7ba11ec26106f5 0xcc007801b00e2 0x5840e382888067 0x34009801a80e3)) (q (w 0xf64491400d802e 0x5e25b884e8027 0x1dda131c17913ad 0x9ce04a826985be) (w 0x6aa046cacf0119 0x26213ec901018a 0x1ee09a82e100f6 0xb8403d835f001d))) (q (q (w 0x12b43a6407b82fa 0x95c52d42838962 0x1ea042c085051a 0x19ac02d807b826a) (w 0x16ea143c24701d6 0x53a149c3fb09ea 0x13542d7865b0a8e 0x3413a872d030e)) (q (w 0x342e586a0829f 0xa6614087a8830f 0xd7c14ec9070cd5 0x1f3434a8501025a) (w 0x71c26a814f0316 0xc2c18788e70e5a 0xa4c14c8ae90606 0x1d0c08085950e72)))) (q (q (q (w 0xa863ab82810dee 0xa8e57483fb035d 0xb24085ca610215 0x1f344538695122e) (w 0xa6415183030ada 0x1d0c08085950542 0xa863ab83790dee 0xabe37b87430545)) (q (w 0x232a0e0c1c107b5 0xeec4f48453006e 0x26ec448853f0a8e 0x62c2808521147a) (w 0x1214396814f09aa 0x11fc3ab83790e72 0xde3e68695114e 0x245c164856d0215))) (q (q (w 0x1f344538695006e 0x157c150830306f2 0xdc14c82ae806f 0xde08085950eae) (w 0x12d41f786230319 0x1d0c080873909d6 0x92c493410b86a6 0x1da4146801f0cd6)) (q (w 0xb241dd80cf1196 0x1f344fe804f009a 0xa041518303114e 0x1bdc3a181010b2a) (w 0x105c3ab85cb06f2 0x1654085856d006e 0x13e3ab80370e9e 0xd4c02783f50839)))))) (q (q (q (q (q (w 0x13e3ab80370e9e 0x23407b83a70f55 0xb3c0268127071e 0x15b40bb84790592) (w 0xb5c00f843b030e 0x1d3c027847f151e 0x157c20b8379006e 0x212027c145006f)) (q (w 0xfc418182810f52 0x21600487370de6 0x21415a87cd0735 0xefc1bc89a70ea6) (w 0xf5c058812900d6 0x340974085801a 0xde01b804f010a 0x26ea027c4d50259))) (q (q (w 0x1a1c3ab808d84b2 0x7ec0ae829081ef 0x49e01b80f68217 0x269c14280cd03a5) (w 0x15ac1bc83bf07ae 0xdc09380cd8012 0x49e0458756806f 0xf5a096c0370eaa)) (q (w 0x1d42097c25b03c6 0x1ac1f8812f0f7a 0x9c3be414f801a 0x1f4c3f4827b03c2) (w 0x96c3f8829112d2 0x53c096415d83f2 0x4bc096414f806e 0x142440d87ee830f)))) (q (q (q (w 0xc0c007418d8612 0x1ea457484130822 0x2c408482810526 0x1d1c37d806b07ae) (w 0x63400680090e76 0xdc096814f030e 0x4262098180806f 0x1c5207fc0ff0e2d)) (q (w 0x1540e6412d8236 0x4b4391871d09d6 0xf5c02681090236 0xde40358129077e) (w 0x3400480ff0ad6 0x1c8a02ac037028a 0x15641f889ff0f22 0x4a6006830900d6))) (q (q (w 0x1c5c38e89e30e45 0x10341f881210012 0x484094800d00d6 0x65a02ac03700aa) (w 0x3a035c281031e 0x332094c35d06c6 0x43c00c405580aa 0x66490832f0b82)) (q (w 0x3ec55980fd0035 0x15438f83bd06f2 0x1ac39c40cd806e 0x1d3c066806b85ae) (w 0x1c7c1de80190eae 0x2b4a066c055006e 0xd6c34a80150a7e 0x117c20689e706c2))))) (q (q (q (q (w 0x15401b871f077a 0x30429c8ad2802b 0x8442068297134a 0xef41bc80150e72) (w 0x3402a80370e3e 0x17140298a80802b 0x1c7c1de80150e9e 0x3343aa825b006e)) (q (w 0x19c00d401580aa 0x14e14082cc806f 0x3a060c1890d0d 0x17040998a5303fa) (w 0x15400a80f6819b 0x27f400f801a802b 0x27f202ac3790ada 0x102c156412d8ada))) (q (q (w 0x543f54133880e 0x53e38f874f028b 0xfd41a58a9f0ed9 0x106c20f83d30cd6) (w 0x3437b8743101e 0x2c44dd8257049a 0x1edc3aa87cd050e 0x3dc38f8757002a)) (q (w 0x340d1414f829e 0x61e00682748303 0x194a0c6c00d0411 0x3410a418f801a) (w 0x73600687a08347 0x292a0e9c00d0d41 0x3452341e3801a 0x7f6006876c83f7)))) (q (q (q (w 0x492104c00d052d 0x3409f4125801a 0x27ac2b6806a801b 0x24840998757009a) (w 0x53c3a78379077a 0x2b1c4f3406b81ee 0x3dc0a780fb135a 0x158c121406b80d6)) (q (w 0x53c1de837904b6 0x4fc4be872c827f 0x543a7806b0eaa 0x4fe00c814e80d7) (w 0x96c00a87b10ead 0x1ac07b813f0eaa 0xce40548abe80d7 0xefc03540a986f2))) (q (q (w 0x243f5873681ef 0x12c44f7874a827f 0x216042806a829f 0x1d4c042808d0d09) (w 0x8cc3f24085828a 0x53c33b82a8811b 0x1d644be8730828b 0x1edc3a84145828a)) (q (w 0x172404681450ea6 0x15ac00a813f010a 0x21620b80f700d6 0x1c8c45780cf0151) (w 0x15542b58233005e 0x15ac0d682ca8153 0x1c5c39184eb06f2 0x24054811b0e2a)))))))) (q (q (q (q (q (q (w 0xbc119811a8153 0x2a438e402f8ad6 0x21407b806b005e 0x2a605883d6805f) (w 0x214017812f0241 0x1edc39d402f80d6 0x55c02240858e7a 0x3ac06880631376)) (q (w 0x2543ac874701ca 0x21405480c903f2 0x241df83130006 0x56017806b002a) (w 0xf241ff862f07d5 0xd3c15e875b060e 0xb5c38787430dee 0x1c3c3aa8adf0e72))) (q (q (w 0x211a017c757002a 0x116406825b0216 0xfe4022830f10a1 0x1d3c3a186f70792) (w 0x5438787570b06 0x1143c88756808b 0x1e0a022c74f005e 0xbc02284f107fe)) (q (w 0x5438787570e9e 0x1ce416b8afc805f 0x1d5c3aa8adf008b 0x18e00a870f0e9e) (w 0x96c2c1802f0b3d 0x392017c75700c6 0xb94177805f15ee 0x18e15e89930572)))) (q (q (q (w 0xbbc1c88af701d5 0x1ae4c983f713b6 0x100c31980970fd1 0x216162825b07da) (w 0x25e178835b1531 0x1c7c3ab8a130e1d 0x54c53340a9802a 0x5f44e781eb0a0e)) (q (w 0x16c09c836701be 0x2e451c80eb0cd6 0xbc05485c10d0e 0x54387875515be) (w 0x299c56a86948173 0x13a44c0872c8193 0x235c1b08523038e 0x25c0c580c909b6))) (q (q (w 0x17042af80b903c6 0x2b7c39c802f0152 0x49c00a870f0eaa 0x25e1528a7c805f) (w 0x1982054c34f0eb1 0x19a4332866f069e 0x122457e40b98cbe 0x122457e868a8193)) (q (w 0x1a1400486810cf6 0x3463b8802f002a 0x1cf201dc03b0e21 0x2438b80090f7e) (w 0xa22064c0c901ef 0x42e11981d30332 0x46e2be82170729 0x49e0cc81870399))))) (q (q (q (q (w 0x1564093811b0511 0x66410b81fc8237 0x15e4144412781b2 0x19405c811b024e) (w 0xb940b6800700b6 0x32400480d90fe6 0xec07b8489057a 0xd4c01780d1002a)) (q (w 0xbc01d80c90e46 0x2a407b405b802a 0x16c09080150076 0x284c3a9405b805e) (w 0x16c00a803b0e3a 0x43c19f405b805e 0x39c08540898112 0x2a84180836d08a2))) (q (q (w 0x150c3ba88bd0866 0x23408781750a7e 0x16fc04483ab03a6 0xd3402683c31566) (w 0x16c01780ad01a2 0x1c2436e815c809b 0x5402680090e0e 0x96c573405b805e)) (q (w 0x1ba439989950c2e 0xfcc026802f0012 0x1aa044c05b07ee 0xc03180d301ae) (w 0x12241a989950e92 0x1ef402d8089009a 0x280c276822280c7 0x1b84042ca01010a)))) (q (q (q (w 0x2438b8489057a 0x18c00a8703009a 0xaf40424089805e 0x2240ad40858912) (w 0x1c0c01780090e2e 0x17fa031c063002a 0x2d42e9806b0226 0x2544b4891d0176)) (q (w 0x1ae12d81f90b62 0x2439b873f009a 0x1bcc00a870d005e 0x2439b88790fee) (w 0x1c7400a870d005e 0x231c39e406380c6 0x105c04240898012 0xaf41d180890006))) (q (q (w 0x18c02d808901b2 0x1d4a026c04d005e 0x13400a870d118e 0x1b4542807a809b) (w 0x22c01d405b80d2 0x54389802f002a 0xde0348036802b 0x5201dc05b0035)) (q (w 0x16c400a405b918e 0x9242a389e880c7 0x1b44e9873080db 0x2540ab8a03124a) (w 0xc243ac874b000e 0x540fc802f009a 0xc03180b50176 0x1ac3fb406380b6)))))) (q (q (q (q (q (w 0x1cf43a58723057a 0x2400a806b8006 0x18e02d8063005e 0x10f42a18833071d) (w 0x13418485590786 0x18e0318015005e 0x2402d806b1035 0xbc03185c30a12)) (q (w 0x147a00ac015009a 0x7c426c806f060a 0xfc449e402f8326 0x23c39d404d9276) (w 0x12b43a6874a80b7 0x4b400d40638962 0x1361aa804c80d7 0x1c4200ac2130029))) (q (q (w 0x31c007406d8086 0x10340058054810b 0x111c042400b877a 0x132042c36701be) (w 0xef4066404d80ca 0xb0402081168113 0x17fc30881570722 0x2ac480848b0c06)) (q (w 0x23608187208117 0x182c49981af0c2d 0x3fc340408f95c6 0x103404440a98e76) (w 0x2b60c187088113 0x3a05ac3e31589 0x2b3a05cc46f129e 0x1cf205dc56315b2)))) (q (q (q (w 0x24aa063c731068a 0x72411382bb08ca 0x153c45882670f6a 0x1ecc049889703ee) (w 0x974146824b0246 0x14243a386fb0916 0x540b087590502 0x60400a82028193)) (q (w 0xdd40f981c9159e 0x7d42b6843b0416 0x4c434440cd802a 0x33439d825d0192) (w 0x543ac87110e8e 0x47411282668193 0x54140825d1376 0x5fc0f081dd01a3))) (q (q (w 0x113c3a883530f7a 0x284c3a387590192 0x24b411481628193 0xaf450a827f0446) (w 0x34e06c82b90916 0x1a22064c0c90eb1 0x1d6408680d78282 0x1c843a386fb0e22)) (q (w 0x16a064c0150192 0xe5c0e3819b084e 0xa5207bc0c90502 0x1d44169805b02d2) (w 0x32406c839701ee 0x8dc14740c98eb2 0x3de140808f1376 0xa0458a80cf032d))))) (q (q (w 0x169c0db40ff89d6 0x1882085c14b013e 0x13540e389e90a8e 0x540fa8161021f) (w 0xd0c274804e8227 0xeec15b82dd08ce 0x31c25481090e36 0x16bc0d1818b0226)) (q (w 0x151c21a82a50566 0x3344f4820f0a82 0x7d421f84d5038e 0x13e00a837902c2) (w 0x1f7413580d10d09 0x47414785cb0126 0xa0c140856f082e 0x113802a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(2,14647174209520560816132),(3,1351806),(4,2040039),(5,127008962781399),(6,16174760113),(7,14631420108),(8,122609976574048),(9,4169441578505830899718),(10,53),(11,3995946684849650559793336194531394),(12,1139543211977138333),(13,9798992004),(15,15504023685),(17,11953958589105986699334),(18,43981606076421),(22,4868318109604165922084120947654791),(23,5192893615759947253164829396148369),(24,108313439338637),(25,4949447750135499664809177692389521),(26,139104396026081),(27,9799082121),(28,59243416400315122732539956),(29,72843684297031509989269638),(30,4686036006255144509462),(31,213862125658156),(32,66527366520839),(33,139104395993302),(34,9150620958301275168855),(36,1026907036435193956),(37,1026901535856230416),(38,9076766473640685084689),(39,1139543212245573753),(40,58278545965078),(41,314474552821491685660534865986),(42,1040457422903894162),(43,1765453937969848326),(44,1080932088410931287),(45,1035945570361876582),(46,2271892345193887405184151401414660),(49,107),(51,9731907719),(52,9731907717),(53,8523395679382683140228),(54,1085491219616727126),(56,8892362064610836152372),(58,70126146921143557438939268),(59,413828221892588972035676979155030820044805),(61,1085487367500996744),(63,127008022601863),(64,68009715093587312283549831),(66,77380144826437218289819793),(68,139104395993303),(69,2576175541247500705903233109999620),(70,1008874494372872279),(71,14942434715138039234589),(72,614066621905435571060833452081),(73,507949),(74,7),(75,1112516666678607941),(77,8892344039765556953224),(78,68177841807427),(79,103365100068916),(80,32040039488516880866050069),(81,1270064574820999191),(82,57181114834952),(83,594274392832034776989744398469),(84,1035896090862026780),(85,69827377815599),(86,117656066662507),(87,1139536064412590180),(90,123315045764145496264917058),(91,1787965337896149013),(92,7600905323069748445329),(93,1031443075749683348),(94,8892375604550803234868),(95,118208037281844),(96,1116978478018699384),(97,10000425012),(98,38388006936217795735076881),(99,8892393583208473346148),(100,138553834045561),(101,10000310324),(102,132506655170775),(104,314474250848336242728767963180),(105,38085627934386446339334210),(107,9297861644518794543170),(109,5838979091),(110,3209967684045510975492),(111,140752589545617),(113,72544109497576520995094580),(115,131951194415241),(118,846763051340316785),(119,4612172455020597837846),(121,8892344039765556920453),(123,38387305950939095327326237),(125,139103322169477),(126,1040450275608510599),(127,7969961783588983472231),(129,16979533911),(130,743151120033816644),(131,139103523578070),(132,125909048418501),(133,5132058767860579263722511754485812),(134,123709487816756),(135,9335151512112631939199),(136,8744788131264694026292),(137,626470200113610804452892876828),(142,572015433772482657),(143,1121530463808921815),(144,138555176222816),(145,846774597487591476),(146,7342650915933889019956),(148,123709689569425),(150,1040453574143393927),(152,10537312308),(153,125909182701783),(158,999887088273965103),(160,69826102444061),(161,224307217989731),(163,572014334193737775),(164,1085495068914720932),(166,16175145191),(168,3984965149814423920645),(170,1315079681447600132),(171,1823994134176776196),(172,134155519844548),(175,11074052148),(176,15369281588),(178,314474553042897657137050665020),(179,129757876101284),(180,15638257893),(181,892973),(185,1324114368627269638),(186,11745419399),(187,15503581351),(188,15503515783),(189,1040455773166035049),(190,16174686353),(191,4685981958661099618352),(192,12483674284),(193,68177841971287),(194,1842040974185308206),(196,8523849757),(197,16174686383),(198,103915527053364),(199,8006774240481167679622),(200,1806001728584532012),(202,9076838533990616522902),(204,11879702673),(205,69827109380183),(206,123709488234656),(207,33551602663448636805144582),(208,15436669071),(209,139100905914420),(211,122105418959251066231185457),(213,314473646348532921974772826128),(217,1044961022799544372),(218,1135039063399112893),(220,138554371768461),(222,132506655170733),(224,33854018585804027250221100),(225,67294743462148079762474590284626116652),(227,16175145189),(229,4612194982366663901220),(231,16712114228),(232,16980549684),(234,2007092),(239,8388976657),(243,4686036002956609339452),(244,47834259382294),(245,8892267488468502978696),(246,4685950429613470752788),(247,792721505079361671),(250,16443547700),(253,9334836222200934277268),(254,1139506373773656209),(258,9002853371271070253108),(259,139100905775156),(260,1040453574210543748),(262,1324114368895565830),(268,2039860),(269,1139529467074682932),(270,118210654609460),(271,8412661156898135056436),(275,33852358140129020014116873),(276,53332421566486),(278,14496718900),(279,9445872479810115239988),(280,163847),(282,4094124054),(284,123315045795675641727344706),(285,69823015378970),(286,68725986836509),(287,81922609283100),(288,1122326),(290,118761349750836),(291,163857),(297,120409677791284),(298,172884213875445636268416117091897860112430),(302,69826102698013),(305,9076843046387410722951),(306,1139535514053419196),(307,307041168527758110209454997532),(308,222655534047238),(309,140754468184116),(310,153825244086817491713834762387834452099076),(311,33854018585813373099032620),(312,9335097462319832473652),(313,27179630621),(315,57181383213061),(318,21104030036377219360879562856302256172),(321,1040491),(324,1044931881714614408),(325,68727664525357),(329,572013784035090494),(330,127558852010071),(333,138554573168781),(334,9150233644883956736068),(335,572025879132741702),(346,125358017388676),(349,8523726907),(354,6912925703),(358,2576175536713659888931101622157374),(360,5838544903),(363,136354877808745),(368,72845344589573134576918664),(373,8301958157414907936913),(374,8389115933),(375,15053020595190753755202),(378,1139528363938881564),(379,68726725271643),(381,9298240003519321784412),(382,6510272591),(390,21104030033901339282335817306929987606),(392,2576175536713918170369730648981533),(396,32039854985043497655132164),(398,4612235524109293625421),(400,1026906485068472348),(405,57181517684783),(407,1139543211977138364),(409,38387970042701608487452694),(411,68726724984883),(413,4686022490507453120534),(414,1026938370905677910),(416,72543961599320227121758308),(420,68725986951197),(424,8523825199),(434,68727060832285),(437,1040455223880638614),(443,1751949738842415122),(447,109410601730116),(454,14497120404),(466,131948576833633),(473,999917878962077846),(485,468429893161197645),(490,53881573187643),(493,33854018585804027250196524),(495,68727664648261),(502,68725852823612),(514,1130525566757953671),(524,385046),(549,1035913684323213340),(558,1071984270166614182),(565,572019282197102614),(571,1071984270166769830),(599,7181320242),(601,554003234286264358),(604,1548415),(622,3006759),(626,1135039063399170220),(648,37480722203630075017445425),(652,508963937866588197),(669,8389402701),(696,279807395833728110513388732462),(698,468429893093924934),(707,8389492795),(728,712724),(747,1751958533056086060),(748,1769972931565568044),(749,1842008532686258180),(753,3350799),(755,19949194611137382822494212),(756,3350811),(758,572024229798355023),(760,20856405592772658254225414),(767,1783483730447679532),(768,14794766178158820032578),(769,1819512527466643500),(770,1842030525603495980),(776,3318085),(779,14942340130748496445506),(781,14610298737421724516418),(782,1801492083522560018),(783,1837518131762454546),(819,1139548161054703678),(840,68727664943149),(847,69827377897532),(852,69825095983126),(861,32040297616812779986280454),(883,7583809553),(885,125352782274665),(886,131956831363177),(887,567510734566326359),(888,1328598175904317446),(892,1116972980930379896),(909,118207634505854),(916,508963938873499696),(928,123705863684112),(934,8523825262),(942,499956188252192790),(943,69827377741886),(944,1135032458745421929),(945,572024230469492798),(948,180241),(951,1108009218291196054),(955,1823994134915072006),(965,69827377872958),(968,8523849822),(973,262470492037476332793191841836),(978,139102718148756),(979,218257487486980),(980,69825498669118),(985,1040432),(990,7584096350),(998,139102919516317),(1007,69827377856604),(1013,7584096348),(1022,8523235350),(1030,262472305979671133941301526556),(1034,4612172464368527114300),(1041,8523751441),(1056,103364831715475),(1060,88521223159824),(1063,311992929939422362203222278210),(1066,8389001245),(1079,563017031214735420),(1081,896273507364388902),(1095,1135033560404377661),(1099,507923),(1101,47833453936662),(1112,8523227183),(1117,4612231016111485501508),(1119,16912310332),(1120,572025879736918076),(1124,8389361723),(1129,563007134804353069),(1130,307042983687532610109160570929),(1134,563007134804615245),(1141,468429892825489444),(1145,8523595835),(1147,477417848546099222),(1148,134154848600212),(1149,1548350),(1150,69827176439887),(1152,8523849787),(1153,19949194611138482535448580),(1154,108312969494662),(1155,57181114761233),(1160,572024229395554366),(1163,1085494518219399313),(1166,1024059),(1168,139103322169492),(1169,34156065411119766730620934),(1174,6912925715),(1176,68727664812061),(1177,122408425186410819356295234),(1189,572025879736934462),(1194,57181114851396),(1198,130307430326404),(1199,4094124070),(1200,98531291680774055686422596),(1202,468430992672825423),(1210,88255422209552704338296836),(1211,8523669591),(1226,68727060832333),(1236,131956697145449),(1237,468418343120994309),(1238,139103322169540),(1239,999917878961823879),(1240,999917878961578119),(1242,69826370846742),(1244,59243416400319521383055493),(1245,1040444),(1246,7674566190327542120583),(1248,30830043577577798159613956),(1250,572017631654699070),(1256,4686022496006420889679),(1268,9335137996365948010660),(1270,13503521126143398363185),(1280,69827377897575),(1287,69827377766487),(1289,8523620439),(1290,5839044670),(1293,1450111),(1296,6912925758),(1297,1315079681447600149),(1300,69827377856572),(1304,468430992873914404),(1306,8389115963),(1314,925743),(1320,572024230469156911),(1328,136349106503689),(1335,999896434793955470),(1336,4686022496006420889647),(1337,180229),(1340,1044962114592628775),(1343,76171182140333495109787796),(1364,126459139006569),(1371,69827176570927),(1372,846764701413154949),(1377,1819512527667970077),(1379,125358352932996),(1387,1139543212379906212),(1392,62128917159965),(1393,6510190621),(1395,222108932980796),(1398,222108932980765),(1399,34156065519223753128034333),(1400,1819516378978566173),(1405,4685981961960238669911),(1406,572019282063188055),(1407,32038969464750270773895174),(1418,8523726870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x542e5826b0cf9 0x3f407f8680822f 0x4341de823f0d0a 0x50408981171242) (w 0xc1bc856f0506 0x5408540fd802a 0x3fc13180e281ff 0x1bb42b6843b02ce)) (q (w 0x541bc816108fe 0x8c3088af081ff 0x2bbc394832703ba 0x9ac345802395c2) (w 0xd4c3de85cb0792 0xc2b784170fd6 0x42e00a87530e96 0x68457881390279))) (q (q (w 0x91c1d982690cde 0x2c438d868b0462 0x4341de800b081a 0x42c391892101f6) (w 0x10fc07e874b0ea6 0x32402780ff0006 0x19c038400b802a 0x13e00a818b02ea)) (q (w 0x122c33d80f70e25 0xf1402d854d0436 0x71c56b89e90e06 0x1b7405681610086) (w 0x324081856f0016 0x15440914071802a 0x5409882070436 0x3dc011867a81ef)))) (q (q (q (w 0x1fac1e2841d0792 0x1b742b7841706a6 0x262011c4930206 0x39c21281990106) (w 0x4dc42080ed01ee 0x4c4103826b03fa 0x50441182f50cbe 0x54081870d0dba)) (q (w 0x10fc01187030e26 0x54081870d02c2 0x2c05680c900e2 0xacc084806a8017) (w 0x5410c402386f2 0x1c6005875500d7 0x5840fa810f0e9d 0x20e0358757002a))) (q (q (w 0x7b204cc015045d 0x1d0c25c80990162 0x105c2e5826b0d0e 0xc03580830a12) (w 0x54005807102c2 0x20e035800b0eae 0x5842268a1b0511 0x10141408667002a)) (q (w 0x4cc4d889af0eae 0xef44d680c30df2 0x20c38f892101f6 0x1c400581f500d6) (w 0x15b40ca4071802a 0xd4022874e8107 0x7ec0738080808b 0x3dc420818f0172))))) (q (q (q (q (w 0x20600a8139040e 0x1be43d284251379 0x27c117811101ce 0x5409c803502c2) (w 0xd404080750972 0x6cc00f816102ce 0x5421d816904e2 0x1be403c8090806b)) (q (w 0x4c4061828f00ea 0x9c400f8161006a 0x19ac09c843b02d2 0x36400a82810ed2) (w 0x1c3c509871f008a 0x1d5c005875500e2 0x1162005c06b0016 0x7d40b48167036a))) (q (q (w 0x540b0800b0b2a 0x31451a81aa806b 0xc140828f0516 0x25c48340458b06) (w 0x1a44dc4071809a 0x604027801b0566 0x2fc1028135005e 0x71c0b081f50262)) (q (w 0x114005402f802a 0x2c2c185ed0506 0x22c1a189aa809f 0x19842928065048e) (w 0x4c4102802f001a 0x50444b84e90cfa 0x171c140874d0516 0x584001859503ea)))) (q (q (q (w 0x1c6422f800b0b06 0x13c38e8015038e 0x1c0c2f68044809f 0x2c2c1804f0e12) (w 0x334399811c808b 0x1cfc08e404f808a 0x1c72027c045009e 0x13c03ac717019a)) (q (w 0x474381404f808a 0x116022804f0e12 0xa2c488827d051d 0x13e2c180030502) (w 0x122c00580cd0e66 0x20439f804e8103 0x1d624580750016 0x1d4384804f0e05))) (q (q (w 0x1a2a022c00b008a 0x16542e3823d005e 0x334391800b0006 0x1c433780450ea6) (w 0x1d4c0e3872306f2 0x1c600a8161008a 0x241c3b485f1048d 0x1c43894075802a)) (q (w 0x3343894071808a 0x1d4c038848b0e7a 0x280408e4045808a 0x142400583a500e3) (w 0x4402a40818926 0xd40d98317013e 0x1c5c21d816902ce 0x2c0b080811402)))))) (q (q (q (q (q (w 0x1c0a008c0150a12 0x2c008870900e2 0x872008c0450926 0x1ef429d83dd002e) (w 0x1d2c24980030fd6 0x541a983490d16 0x213c18f80ba802f 0x14ec1ee83c5071a)) (q (w 0x4c43f580170f7a 0x1c8c1a983490d16 0xc02280110e96 0x1c5a008c0150016) (w 0x1c740e3819b052a 0x186a022c00b141e 0x179c0028373095e 0x3a4539805f01ba))) (q (q (w 0x8f4072853b05fa 0x364114800301a6 0x2c0228005802a 0x4402287230022) (w 0x185c0c28ae6808b 0xdcc25781e90472 0x29cc16885e70402 0x394522899501d2)) (q (w 0x3641148003047a 0x440058055802a 0xc235405f808a 0x4438c872301b2) (w 0x2f2008c04500be 0x46409180730a9e 0x6ac125801d010e 0x24043d9828d0116)))) (q (q (q (w 0x5840e381490006 0xa0444b85830516 0x4dc00a81310016 0xbdc16640458506) (w 0xadc22a829f0976 0xef43b783b30a82 0xc3406780450cf6 0xa0c3c8828b07e2)) (q (w 0xc0fa85830502 0x71c005841702c2 0x4343894045802a 0x1ce00a868b00bf) (w 0x59412881c10f65 0xa2c0018283008a 0x160c3a6832d0502 0x11600580730f22))) (q (q (w 0x6042c381bb07b5 0x1c1c0b381bd0976 0x7d40868131040a 0x20600a81610016) (w 0x20433d80cd0895 0xa2c19680450916 0x160c14087910e9a 0x6a022c00b00e6)) (q (w 0xc409c808183de 0x564337822d048a 0x1c4c00a8379077a 0x91a018c1a503be) (w 0x181c0f28769016e 0x9ec018803f0bfe 0xa340ec81bf0502 0x4041308855117e))))) (q (q (q (q (w 0xc2ca81f5008a 0x1a12018c0150016 0x1c3439f810d0282 0x5400180310ea6) (w 0xafc0cf40318022 0xa2c11584ad03fe 0xa043a687fd1136 0xfe06c85830336)) (q (w 0x11da022c48b0ddd 0x5dc0f582a506fe 0x146c21d81810366 0x1cf41b3808509b2) (w 0x81409b866f018e 0x5840fa843f0262 0x832043c015038e 0x89c378816b066e))) (q (q (w 0x2cc0748419012a 0x1a2c2d8826110aa 0x3643b48003010e 0x2c01f8417008a) (w 0xadc13c8a14810f 0x5dc03e847703ae 0x21426c851b0302 0x3433780c70e7a)) (q (w 0x7d421f8131040a 0x3600a81c702c2 0x89c16c816b01dd 0x215405980e90832) (w 0x3434585b104c2 0x3643b48003010e 0x105c005803f008a 0x27c0d88080801b)))) (q (q (q (w 0x6cc18b829b09ca 0x5a40b3801f006a 0x11409c87370876 0x16543b4803f0cd2) (w 0x2c06c841702c2 0x440188015001a 0x59c098888e801b 0xbdc0fb84bb0246)) (q (w 0x50c30e84010a6a 0x61427881910c76 0x225c528824b04a2 0x1e443a686911296) (w 0x160c14182810d3e 0x2c0b08595087e 0x5402f4031802a 0x1f61398ae680bf))) (q (q (w 0x1d2c02f868b04c2 0x105c00580030062 0x59c01a8a7e8063 0x58400585950876) (w 0x4dc39e80150262 0x142401f80450d16 0xc620b80310016 0xc413088bf00f9)) (q (w 0x3400580030b2a 0xbc530400d8022 0x76c2ec80568023 0x1ecc48081df004a) (w 0x19ac1aa82471206 0x1d0c00180d5005e 0x33439c85830bda 0x5400686870016))))))) (q (q (q (q (q (q (w 0x3340068010804b 0x4401280e88023 0x171c498800d0d0e 0x1c7c00585830b2a) (w 0x343a78757001a 0x160c3b187388023 0x5a401181b2804b 0x1a1c05f80250876)) (q (w 0x44005828106ca 0x1d5c00a800d0e3e 0x6240054011801a 0x1c3c008810d0d0e) (w 0x343ab8015001a 0x8e14087568023 0x340118a210021 0x48c2a28478804b))) (q (q (w 0x1a1c37c813102f2 0xadc1258261013e 0x7c00a8a15051a 0x8c01287390876) (w 0x440b0800b038e 0x1d5a00fc015001a 0x1d3c16b801115fa 0x360068739003e)) (q (w 0x38c0bc82410511 0xc5c272809f0362 0x5a40b380350366 0x2c2ca800d0876) (w 0x7c00880d902c2 0x4c2005c06b002a 0x54061400d802a 0x7e00a80ca8023)))) (q (q (q (w 0x73a011c01502a9 0x540e84025802a 0xc600a81d4805f 0x63201ac015040d) (w 0x540d14057802a 0x1f600a80be80bf 0x99a040c015043d 0x544814085802a)) (q (w 0x22e00a8244810f 0x432048c01504d5 0x541294097802a 0xe600a80388133) (w 0x9b2056c01512e9 0x5410e40b7802a 0x27e00a809e8177 0x57a05ec0150249))) (q (q (w 0x5451140bf802a 0x5600a81228187 0x1e2c128825f04dd 0x16e2062c1650ebe) (w 0x1d3a063c5890792 0x1a407940c980d6 0x32e03c8a6e80d3 0x8ec2f480a30ff9)) (q (w 0x1e6c17781ff04a2 0x33609087548147 0xb206ec4b30b6d 0x2ae400d80e10196) (w 0x39c3e680350252 0xb609c840d00fa 0x19c09580f500f5 0x19e09a80e100f2))))) (q (q (q (q (w 0x259447980a107a9 0x21407580a5086e 0x1d840a08227023a 0xa0c0d4804f0e5e) (w 0xa3c14688971162 0x198a03cc00b0502 0x107a03dc00b120e 0x1ec22088d50a22)) (q (w 0x2f203dc11d08c2 0x117423b812d120a 0x13a403d847f1552 0xaec488816d07e2) (w 0x2142c5895f11e6 0x22c414187a90352 0xa041bc87b3051a 0x20409a800b054a))) (q (q (w 0x40403e80350176 0x1ee005859506f2 0x23cc1ea86010c39 0x21421b83cb0526) (w 0x1ea408e825d0cfe 0x24c44b88b10506 0x2c14089bb0f66 0x79403080ea8127)) (q (w 0x3543d3860715fe 0x93c47b85ff0bae 0xa3445882830352 0x702030c2810f66) (w 0x18419040a19222 0x1e42ca807b0126 0xb9a03cc0030016 0x24cc1aa8065054e)))) (q (q (q (w 0x2d4303841b03ca 0x51c30285d70c06 0x2843c540658526 0x70c301407b8b06) (w 0x19403d40938a76 0x1ecc14689010352 0x2c140872d0e86 0x24040d4807a80cb)) (q (w 0x121414087b3051a 0x196005872d00ca 0x20415281350539 0x1ee00583790176) (w 0x1ddc07480010f4d 0x22c456182270bfe 0x93c3d981a9112e 0x1a1c000c281051a))) (q (q (w 0x92c3a1807b0143 0x5ea03dc281051a 0x74007801b04ca 0x33c06a89c10106) (w 0x214199889712be 0x20409a866b03b6 0x40403e87cd0176 0x6a43aa874306f2)) (q (w 0x1cb424287390496 0x1ec050800b0502 0xa043a187b3051a 0x196001807900ca) (w 0x178c2ed80770c01 0xddc30f861d0c0e 0x5cc26e89ec80ef 0x23f403b83d5086e)))))) (q (q (q (q (q (w 0x162c4af82bb11e6 0x1ea406a81a9010a 0x14414688971162 0xa04027828f00c2) (w 0xc03287050e12 0x4b4054404f8016 0xfc400e8a310036 0x23cc04380270052)) (q (w 0x19f404280eb00fa 0xde42488001044e 0xa340d488b1112e 0x1c6402880d5051e) (w 0x600587150502 0xaac07580271461 0x55c1ed8483044e 0x1e443c58603065a))) (q (q (w 0x6a406a80011202 0xa3c14680511162 0x1c5414088970e32 0xd404040018016) (w 0x19c01d40278016 0x1c0a014c07d001a 0xc027871f0002 0x4400f801a8003)) (q (w 0xa0c03880d08023 0x1ef40bf81e103ba 0x7e00083530926 0x24a01ac08f15d9) (w 0xa3455b825104be 0x1a1c04887550b06 0x7c3a18281006a 0x400185090b96)))) (q (q (q (w 0x21bc1258080803f 0x19f439081350b06 0x1b9c3308141022e 0x1c0c38c828106f2) (w 0x4284801f0e2a 0x6035800b0006 0x1643a7401f9426 0x1cb4057872e806b)) (q (w 0x25dc38b403b8016 0x4046871f0012 0x1d7401e404f803e 0x3641408b151136) (w 0x400f871500a3 0xcea02cc04f0016 0x196140800101b2 0xf7c45d85310ff9))) (q (q (w 0x364354823504aa 0x23044e887190dc2 0x123400084bd14e2 0x160c00f871500b2) (w 0x192000c00b009e 0x1c7c00487170b06 0x6027801f0002 0x18400580190cfd)) (q (w 0x1cac38280010dca 0x66005872f0016 0x641cb806b0075 0x25c176867e8033) (w 0x6400087050502 0x9408f401f8016 0x11940ff83da804b 0x8ac3fe83ff038a))))) (q (q (q (q (w 0x1e4450a874d0516 0x7c2c1828101b2 0x23ec19740198032 0x184344401f8086) (w 0xa040008097003e 0xc06b401f8006 0xecc11088728087 0xc341e780cf0a6a)) (q (w 0xc44055831d0146 0xcb41f88417086e 0xc3c584ad0ebe 0x6414085830516) (w 0xdaa027c001077a 0x59401e888f019e 0x12b41f88097009e 0x64000878b0ebe))) (q (q (w 0xf62ca80030502 0x7e00c801f0922 0x2027c00304e5 0x41202cc01f00da) (w 0x7dc0ab80150556 0x232412585350c06 0x31c1f683cf01aa 0x2ac18e8053061a)) (q (w 0x1d7c0008417086e 0x1b740a0867b001a 0xa0414588970e12 0x31200ac0190b06) (w 0x1b742c1828106a2 0x16419e80150e12 0x1c3200ac00b003e 0x543a889a901fa)))) (q (q (q (w 0x26a4386803d0016 0x82200ac00b002a 0xef41bc840d0116 0x105c04480cc803f) (w 0x1c3a01ec001002a 0x5401e805380d6 0x3c07c8114807b 0x13fc27e80570302)) (q (w 0xb840dc806f0a42 0x5f41b3814d0136 0x202cc00b0276 0xbb43434061812e) (w 0xf400a806100cb 0x9600080250502 0x96012801500a5 0x5601280150191))) (q (q (w 0x119402d814d0529 0xa044da822b142a 0x52012c39701b2 0x9400cc01900a2) (w 0x2c0834025802a 0xa045108014807b 0x8ac53c878a80a3 0x14439c814d1136)) (q (w 0xf43aa828101b2 0x940008015072e 0x6401a402580d6 0x560358025002a) (w 0x19fc373802d0cc5 0x1c9c39782810282 0xc00a85090002 0x25c02140198016)))))))) (q (q (q (q (q (w 0x142407e40258002 0x7c0004035802a 0x18c01a80248087 0x6600a8019091a) (w 0x19ac01680130d0d 0x1d0c00185091046 0x5bc0008417019a 0xa0427580dd02e2)) (q (w 0x10c39c4013802a 0x5424780190026 0x4e00580190e5a 0xa941a080bf0071) (w 0x258403f804901ce 0xbec331867f0096 0xbdc06384bd0a16 0x61430a863b0802))) (q (q (w 0x13cc27881e704c2 0x1d7c3c586e7095a 0x105c1408a010926 0xc00a85090002) (w 0x6600580130b2a 0x4c00c80610181 0xf4388401380d6 0x3aa00cc0130002)) (q (w 0x17ac01180210186 0x97c3cd85d711d6 0xf2427984f104a2 0x1d7c3c587df1452) (w 0x1c2436e870f091a 0x5400c84bd0502 0x8600580130e0a 0x84004894b0e0d)))) (q (q (q (w 0xa0400980150032 0x175c2f580228013 0x123457d80088027 0xe5c01d801509d6) (w 0x271200cc56f0012 0x86004801509e2 0x1aec4e0857102a1 0x11c279853103fe)) (q (w 0x1aa458a87fd0456 0x60c04e80d9142a 0x123401080db0032 0x241cb803b002a) (w 0x2200cc2810ade 0x41a00cc019007e 0x2c0008009072e 0x26405382b48043))) (q (q (w 0x37c217812906c6 0x1da43c8866b07e2 0x1424000800d026e 0x2406c80150032) (w 0x171414080650016 0x84066850900d6 0x5400084170032 0x400587308003)) (q (w 0x9c03a88488013 0xa3200ac0010202 0x9a45618291034e 0xcac02080150d16) (w 0xde43a58483086e 0x1d040ce40198002 0x26b40588ac7048e 0x64391892101f6))))) (q (q (q (q (w 0xc389800b0002 0x6600087590002 0x15d406980b701c9 0xaf4022892d04ee) (w 0x640c182c501b2 0x400484830006 0xca00cc0010eae 0x4d401484110826)) (q (w 0x5c337875302fa 0x5e000803100fa 0x8f434580750e26 0x120c00c80030082) (w 0xbb2010c0010012 0x1cc42a804f034e 0x120c3a580210e46 0x400c8009086e))) (q (q (w 0x34a004c0010eae 0x2032010c00100aa 0x14642d0858511ba 0x161c009825f0d22) (w 0x840224013897a 0x2400c80010006 0x17a004c0010eae 0x257404f852109fe)) (q (w 0x66005801b158e 0x14c41e383190419 0x7415880ad001e 0x23e415289550032) (w 0x1d4c0a6891702fa 0x13c2f785f715da 0x1fc345801115c6 0x13404a866f002a)))) (q (q (q (w 0xde4375801f0e46 0x1cf4389856d000e 0xbc398874b0012 0x1a2a003c00b0002) (w 0x1c8c11e804d002e 0x1cf42b686eb003e 0x438983790012 0x400387590016)) (q (w 0x15400240078006 0x7a400940058002 0x20540dd852b0056 0x92c02b886f0396) (w 0x171425e80df0172 0x40c3ac874b0ea6 0x1a2c00681390e62 0x3e00580010e46))) (q (q (w 0x3c41c982eb0569 0x3c02c803706fa 0x2439e868b001a 0x1c8c37581030062) (w 0x172004c0010016 0x29cc05988d31246 0x215404a891d0832 0x3606c82610b62)) (q (w 0x1a2c00780690011 0x19bc0028723001a 0x3643ac86eb0ed2 0x1d2c39880070206) (w 0x1d5c00580010006 0x6b0002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h20 h27 h28 h32 h36 h44 h58 h59 h64 h79 h92 h100 h106 h110 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715732 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 (R u27 Z1251 27) 57),(R Z2404 u15 15),Z3522⟩,⟨Z336,(R u32 (R u27 Z1560 27) 32),Z2648,Z3954⟩,⟨Z671,(R u101 (R Z1904 u69 69) 101),Z2842,(R Z4102 u127 127)⟩,⟨Z1018,(R u121 Z2106 121),Z3105,Z1018⟩⟩,⟨⟨(R u1 Z38 1),(R u27 Z1355 27),Z2469,Z3670⟩,⟨(R u1 Z415 1),(R u101 (R u65 Z1703 65) 101),Z2684,Z4008⟩,⟨(R u79 Z763 79),(R u37 Z1959 37),Z2908,Z4139⟩,⟨(R u85 Z1073 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1073 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1482 85),(R (R Z2562 u58 58) u178 178),Z3813⟩,⟨(R u106 Z492 106),(R u36 Z1775 36),Z2766,(R Z4032 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2009,(R u121 Z2936 121),Z4155⟩,⟨(R u21 Z1133 21),Z2255,Z3304,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1516 32),Z2607,Z3909⟩,⟨(R u79 Z556 79),(R (R u36 Z1841 36) u164 164),Z2797,Z4085⟩,⟨Z924,Z2051,(R u121 Z2979 121),Z924⟩,⟨(R u32 Z1197 32),Z2339,Z3384,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1282 u91 91),(R u79 Z2412 79),Z3546⟩,⟨Z369,(R (R (R Z1601 u91 91) u96 96) u127 127),(R u36 Z2653 36),Z3959⟩,⟨Z700,(R u37 Z1908 37),Z2859,Z4127⟩,⟨Z1031,(R u106 Z2158 106),(R u57 Z3117 57),Z1031⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2482 u110 110),Z3703⟩,⟨(R u65 Z437 65),(R u36 Z1725 36),Z2700,(R Z4015 u127 127)⟩,⟨(R u79 Z771 79),(R u37 Z1970 37),(R u57 Z2923 57),Z4143⟩,⟨(R u21 Z1078 21),Z2202,(R Z3205 u110 110),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1493 85),(R (R Z2567 u58 58) u178 178),Z3821⟩,⟨(R u106 Z504 106),Z1808,Z2770,Z4040⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,(R u121 Z2940 121),Z4159⟩,⟨(R u85 Z1156 85),(R u37 Z2278 37),(R (R Z3314 u96 96) u127 127),(R u85 Z1156 85)⟩⟩,⟨⟨Z179,Z1532,(R (R Z2616 u59 59) u179 179),Z3914⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1874 37),Z2806,Z4089⟩,⟨Z930,(R Z2058 u100 100),(R u121 Z3027 121),Z930⟩,⟨Z1215,Z2349,Z3449,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3639⟩,⟨Z400,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R u36 Z2661 36),Z3989⟩,⟨Z714,(R Z1931 u166 166),Z2875,Z4131⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2167 106),(R u121 Z3150 121),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),Z2486,Z3747⟩,⟨Z459,(R u106 Z1756 106),(R u37 (R u21 Z2720 21) 37),(R Z4021 u20 20)⟩,⟨(R u79 Z775 79),(R Z1983 u167 167),(R u57 Z2927 57),(R Z4147 u127 127)⟩,⟨(R u85 Z1106 85),Z2217,(R Z3210 u110 110),(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1504 32),Z2586,Z3866⟩,⟨(R u27 (R u12 Z515 12) 27),(R Z1813 u100 100),Z2777,Z4044⟩,⟨Z902,Z2026,(R u121 Z2944 121),Z4163⟩,⟨(R u85 Z1166 85),(R u37 Z2290 37),Z3319,(R u85 Z1166 85)⟩⟩,⟨⟨Z288,Z1544,Z2639,Z3942⟩,⟨(R u79 Z645 79),(R u101 Z1889 101),Z2814,Z4093⟩,⟨(R u27 Z956 27),(R u57 Z2076 57),(R u92 Z3085 92),(R u27 Z956 27)⟩,⟨Z1224,Z2382,Z3496,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1325 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨Z404,(R u37 (R u1 Z1677 1) 37),Z2677,Z4000⟩,⟨(R Z723 u110 110),(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184),Z4135⟩,⟨(R u85 Z1065 85),Z2181,Z3178,(R u85 Z1065 85)⟩⟩,⟨⟨Z87,(R u21 Z1456 21),Z2511,Z3756⟩,⟨(R u12 Z471 12),(R u36 Z1770 36),(R u101 (R u85 Z2746 85) 101),(R Z4027 u20 20)⟩,⟨(R u79 Z812 79),(R u101 Z1995 101),(R u121 Z2931 121),Z4151⟩,⟨(R u85 Z1112 85),Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1112 85)⟩⟩,⟨⟨Z139,(R u32 Z1512 32),Z2591,Z3901⟩,⟨(R u27 (R u12 Z522 12) 27),(R u36 Z1828 36),Z2792,Z4048⟩,⟨Z920,Z2035,(R u121 (R u106 Z2975 106) 121),(R Z4167 u127 127)⟩,⟨Z1182,(R u101 Z2322 101),Z3325,Z1182⟩⟩,⟨⟨(R u79 Z331 79),Z1553,Z2644,Z3948⟩,⟨Z654,(R u101 Z1894 101),Z2829,Z4098⟩,⟨Z972,(R u121 (R u106 Z2093 106) 121),(R u92 Z3096 92),Z972⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2388,Z3506,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z1268 121),(R Z2406 u15 15),Z3524⟩,⟨(R u79 Z343 79),(R u32 Z1562 32),Z2649,Z3956⟩,⟨Z688,Z1905,Z2851,Z4124⟩,⟨(R u92 Z1020 92),(R u121 Z2109 121),(R u57 Z3106 57),(R u92 Z1020 92)⟩⟩,⟨⟨(R u1 Z39 1),(R u27 Z1358 27),Z2470,Z3694⟩,⟨(R u1 Z417 1),(R u101 (R u65 Z1704 65) 101),Z2686,Z4010⟩,⟨(R u79 Z765 79),(R u37 Z1960 37),Z2909,(R Z4140 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3186,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1487 85),(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨(R u106 Z495 106),Z1782,Z2767,(R (R Z4033 u20 20) u127 127)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,(R u121 Z2937 121),Z4156⟩,⟨(R u21 Z1140 21),(R u106 Z2261 106),Z3307,(R u21 Z1140 21)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1518,Z2610,Z3910⟩,⟨(R u12 Z567 12),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2802,Z4086⟩,⟨Z925,Z2052,(R u121 (R u106 Z2980 106) 121),Z925⟩,⟨(R u32 Z1202 32),Z2343,Z3390,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1288,Z2413,Z3602⟩,⟨(R (R Z375 u16 16) u136 136),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u36 Z2655 36),(R Z3960 u127 127)⟩,⟨Z702,(R u37 Z1910 37),Z2862,Z4128⟩,⟨Z1038,(R (R u106 Z2164 106) u110 110),(R u57 Z3118 57),Z1038⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2483 u110 110),Z3706⟩,⟨(R u65 Z440 65),(R u36 Z1728 36),(R u37 (R u21 Z2710 21) 37),(R Z4016 u127 127)⟩,⟨(R u79 Z772 79),(R u37 Z1971 37),(R u57 Z2924 57),Z4144⟩,⟨(R u21 Z1080 21),Z2204,(R Z3207 u110 110),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2577,Z3823⟩,⟨(R u106 Z505 106),Z1809,Z2771,Z4041⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z2022 36),(R u121 Z2941 121),(R Z4160 u127 127)⟩,⟨(R u85 Z1157 85),(R u37 Z2281 37),(R (R Z3315 u96 96) u127 127),(R u85 Z1157 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1533,(R (R Z2618 u59 59) u179 179),Z3915⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u37 Z1878 37),Z2811,Z4090⟩,⟨Z934,(R Z2059 u100 100),(R u121 Z3028 121),Z934⟩,⟨Z1218,(R Z2350 u42 42),Z3488,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z3649⟩,⟨Z401,Z1659,(R u36 Z2664 36),Z3991⟩,⟨(R Z719 u110 110),(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),(R Z4132 u127 127)⟩,⟨(R u85 Z1060 85),(R (R u106 Z2168 106) u110 110),(R Z3155 u127 127),(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R Z2487 u110 110),Z3752⟩,⟨(R u12 Z460 12),(R u106 Z1758 106),(R u101 (R u85 Z2736 85) 101),(R Z4024 u20 20)⟩,⟨(R u79 Z776 79),(R u101 Z1985 101),(R u57 Z2928 57),Z4148⟩,⟨(R u85 Z1107 85),Z2218,Z3231,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1507,Z2588,Z3868⟩,⟨(R u12 Z516 12),(R Z1814 u100 100),Z2778,Z4045⟩,⟨Z903,(R u36 Z2028 36),(R u121 Z2945 121),(R Z4164 u127 127)⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3321,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1545,Z2641,(R Z3943 u20 20)⟩,⟨(R u79 Z647 79),(R u101 Z1890 101),Z2815,Z4095⟩,⟨(R Z959 u20 20),(R u57 Z2080 57),(R u92 Z3088 92),(R Z959 u20 20)⟩,⟨Z1227,Z2383,Z3500,Z1227⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u92 Z1326 92),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3665⟩,⟨Z405,(R u37 (R u1 Z1678 1) 37),Z2678,Z4002⟩,⟨(R u79 Z752 79),(R u101 Z1941 101),Z2887,Z4136⟩,⟨(R u85 Z1066 85),Z2183,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1066 85)⟩⟩,⟨⟨Z88,(R Z1470 u157 157),(R u121 Z2516 121),Z3757⟩,⟨(R u12 Z473 12),(R u36 Z1771 36),Z2753,(R Z4029 u20 20)⟩,⟨Z818,(R u101 Z1996 101),(R u121 Z2932 121),Z4152⟩,⟨Z1129,Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1129⟩⟩,⟨⟨Z141,(R u32 Z1513 32),Z2592,Z3904⟩,⟨(R u27 Z528 27),(R u36 Z1831 36),Z2793,(R Z4049 u127 127)⟩,⟨Z921,Z2045,(R u121 Z2976 121),Z921⟩,⟨(R u32 Z1190 32),(R Z2325 u110 110),Z3327,(R u32 Z1190 32)⟩⟩,⟨⟨Z333,(R u32 (R u27 Z1554 27) 32),Z2645,Z3951⟩,⟨(R u79 Z656 79),(R u101 Z1895 101),Z2830,Z4099⟩,⟨Z981,(R u121 (R u106 Z2096 106) 121),(R u92 Z3097 92),Z981⟩,⟨(R u57 Z1242 57),Z2390,Z3517,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1271 121),(R Z2408 u15 15),Z3525⟩,⟨(R Z349 u69 69),(R u27 Z1566 27),(R u36 Z2650 36),Z3957⟩,⟨Z690,(R u37 Z1906 37),(R Z2856 u127 127),Z4125⟩,⟨Z1028,(R u106 Z2145 106),(R u57 Z3111 57),Z1028⟩⟩,⟨⟨(R u1 Z40 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2478,Z3697⟩,⟨(R u1 Z421 1),Z1712,Z2688,Z4012⟩,⟨(R u79 Z766 79),(R u37 Z1961 37),Z2910,Z4141⟩,⟨Z1076,(R (R Z2196 u59 59) u171 171),Z3188,Z1076⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1488 85),(R (R Z2565 u58 58) u178 178),Z3817⟩,⟨Z502,Z1785,Z2768,Z4036⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z2016 36),(R u121 Z2938 121),Z4157⟩,⟨(R u21 Z1142 21),(R (R Z2274 u76 76) u100 100),(R (R Z3312 u96 96) u127 127),(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1520,Z2613,Z3911⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2803,Z4087⟩,⟨Z927,Z2053,(R u121 Z2981 121),Z927⟩,⟨(R Z1205 u20 20),Z2344,Z3415,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3613⟩,⟨Z391,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2658,(R Z3982 u20 20)⟩,⟨Z705,(R u37 Z1911 37),Z2863,Z4129⟩,⟨(R u21 Z1044 21),(R (R u106 Z2165 106) u110 110),(R u121 Z3137 121),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z62 65),(R u92 Z1435 92),(R Z2484 u110 110),Z3742⟩,⟨(R u65 Z449 65),(R Z1737 u42 42),(R u37 (R u21 Z2716 21) 37),(R Z4017 u20 20)⟩,⟨(R u79 Z773 79),(R u37 Z1972 37),(R u57 Z2925 57),Z4145⟩,⟨(R u21 Z1083 21),Z2205,(R Z3208 u110 110),(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1501 32),Z2579,Z3825⟩,⟨(R Z506 u76 76),Z1810,Z2773,Z4042⟩,⟨Z883,(R u36 Z2023 36),(R u121 Z2942 121),(R Z4161 u127 127)⟩,⟨(R u85 Z1158 85),(R u37 Z2284 37),Z3317,(R u85 Z1158 85)⟩⟩,⟨⟨Z284,Z1536,(R (R Z2619 u59 59) u179 179),Z3916⟩,⟨Z618,(R u37 Z1882 37),Z2812,Z4091⟩,⟨Z936,(R Z2060 u100 100),(R u121 Z3039 121),Z936⟩,⟨Z1220,(R Z2351 u42 42),Z3491,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1317 92),(R Z2429 u127 127),Z3651⟩,⟨Z402,(R u37 (R u1 Z1666 1) 37),Z2674,Z3992⟩,⟨(R Z720 u110 110),(R u101 Z1934 101),(R (R Z2881 u64 64) u184 184),Z4133⟩,⟨(R u85 Z1062 85),(R (R u106 Z2169 106) u110 110),Z3158,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1449 21),Z2488,Z3753⟩,⟨(R u12 Z462 12),(R Z1761 u100 100),(R u101 (R u85 Z2742 85) 101),(R Z4025 u20 20)⟩,⟨(R u79 Z805 79),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4149⟩,⟨(R u85 Z1109 85),Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1510,Z2589,Z3899⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z1822 36),Z2790,Z4046⟩,⟨(R Z904 u20 20),(R u36 Z2029 36),(R u121 Z2973 121),Z4165⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),Z3322,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1546,Z2642,Z3944⟩,⟨(R u79 Z648 79),(R u101 Z1891 101),Z2823,Z4096⟩,⟨Z968,(R u57 Z2083 57),(R u92 Z3091 92),Z968⟩,⟨(R Z1230 u96 96),Z2385,Z3501,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(R u92 Z1328 92),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3666⟩,⟨Z406,(R u101 (R u65 Z1692 65) 101),Z2680,Z4004⟩,⟨(R u79 Z754 79),(R Z1957 u110 110),Z2906,Z4137⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1478 85),Z2537,Z3774⟩,⟨(R Z484 u42 42),(R u36 Z1773 36),Z2764,(R Z4030 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),(R u121 Z2933 121),(R Z4153 u127 127)⟩,⟨(R u21 Z1130 21),(R u106 Z2250 106),Z3301,(R u21 Z1130 21)⟩⟩,⟨⟨(R u12 Z146 12),(R u32 Z1514 32),Z2593,Z3905⟩,⟨(R u27 Z532 27),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2794,Z4083⟩,⟨Z922,Z2046,(R u121 Z2977 121),Z922⟩,⟨(R u32 Z1191 32),Z2332,Z3328,(R u32 Z1191 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1557 32),Z2646,Z3952⟩,⟨(R u79 Z657 79),(R u101 Z1896 101),Z2838,Z4100⟩,⟨(R Z983 u91 91),(R u121 (R u106 Z2100 106) 121),(R u92 Z3098 92),(R Z983 u91 91)⟩,⟨(R u57 Z1245 57),Z2394,Z3519,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1280 121),Z2409,Z3545⟩,⟨Z353,(R u27 Z1571 27),Z2652,Z3958⟩,⟨(R (R Z695 u16 16) u142 142),(R u37 Z1907 37),(R Z2858 u127 127),Z4126⟩,⟨(R u92 Z1030 92),(R u106 Z2152 106),(R u57 Z3112 57),(R u92 Z1030 92)⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2481,Z3701⟩,⟨(R u65 Z434 65),(R u36 Z1724 36),Z2691,Z4014⟩,⟨(R u79 Z768 79),(R u37 Z1969 37),Z2911,Z4142⟩,⟨(R u21 Z1077 21),Z2201,Z3193,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R (R Z2566 u58 58) u178 178),Z3820⟩,⟨(R u106 Z503 106),Z1791,Z2769,Z4037⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z2017 36),(R u121 Z2939 121),Z4158⟩,⟨(R u21 Z1144 21),Z2276,(R (R Z3313 u96 96) u127 127),(R u21 Z1144 21)⟩⟩,⟨⟨Z173,Z1525,(R (R Z2615 u59 59) u179 179),Z3913⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2804,Z4088⟩,⟨Z929,Z2057,(R u121 (R u106 Z2982 106) 121),Z929⟩,⟨Z1214,Z2345,Z3417,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3632⟩,⟨Z392,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u36 Z2659 36),Z3984⟩,⟨Z709,(R u37 Z1913 37),Z2869,Z4130⟩,⟨(R u21 Z1046 21),(R (R u106 Z2166 106) u110 110),(R u121 Z3138 121),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z65 65),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R Z2485 u110 110),Z3746⟩,⟨Z455,(R u106 Z1755 106),(R u37 (R u21 Z2719 21) 37),(R Z4020 u20 20)⟩,⟨(R u79 Z774 79),(R u37 Z1974 37),(R u57 Z2926 57),Z4146⟩,⟨(R u21 Z1085 21),Z2206,(R Z3209 u110 110),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1503 32),Z2583,Z3854⟩,⟨Z512,Z1811,Z2776,Z4043⟩,⟨Z901,Z2025,(R u121 Z2943 121),Z4162⟩,⟨(R u85 Z1159 85),(R u37 Z2287 37),Z3318,(R u85 Z1159 85)⟩⟩,⟨⟨Z287,Z1543,Z2630,(R Z3917 u127 127)⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 (R Z1888 u5 5) 37),Z2813,Z4092⟩,⟨(R u27 Z954 27),Z2064,Z3052,(R u27 Z954 27)⟩,⟨Z1221,(R Z2354 u42 42),Z3495,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1319,Z2435,Z3661⟩,⟨Z403,(R u37 (R u1 Z1672 1) 37),Z2675,Z3998⟩,⟨(R Z722 u110 110),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184),Z4134⟩,⟨(R u85 Z1064 85),Z2170,Z3166,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1452 21),(R u57 Z2490 57),Z3755⟩,⟨(R u12 Z470 12),Z1765,(R u101 (R u85 Z2745 85) 101),(R Z4026 u20 20)⟩,⟨(R u79 Z807 79),(R u101 Z1987 101),(R u121 Z2930 121),Z4150⟩,⟨(R u85 Z1111 85),Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1511 32),Z2590,(R Z3900 u20 20)⟩,⟨(R u12 Z521 12),(R u36 Z1825 36),Z2791,Z4047⟩,⟨(R Z906 u20 20),(R u36 Z2030 36),(R u121 Z2974 121),(R Z4166 u127 127)⟩,⟨Z1180,(R u101 Z2320 101),Z3323,Z1180⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1547 u96 96),Z2643,Z3947⟩,⟨Z651,(R u101 Z1892 101),Z2824,Z4097⟩,⟨Z969,(R Z2086 u42 42),(R u92 Z3093 92),Z969⟩,⟨Z1235,Z2387,Z3505,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3668⟩,⟨(R u1 Z408 1),(R u101 (R u65 Z1698 65) 101),Z2682,Z4007⟩,⟨(R u79 Z759 79),Z1958,Z2907,Z4138⟩,⟨(R u85 Z1069 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1481 85),Z2541,Z3810⟩,⟨Z491,(R u36 Z1774 36),Z2765,(R Z4031 u20 20)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),(R u121 Z2935 121),Z4154⟩,⟨(R u21 Z1131 21),(R u106 Z2252 106),Z3302,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1515 32),Z2594,Z3908⟩,⟨(R u79 Z551 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2796,Z4084⟩,⟨Z923,Z2047,(R u121 (R u106 Z2978 106) 121),Z923⟩,⟨(R u32 Z1196 32),Z2333,Z3372,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 (R u27 Z1558 27) 32),Z2647,Z3953⟩,⟨(R Z669 u69 69),(R u101 Z1898 101),Z2839,(R Z4101 u127 127)⟩,⟨(R u92 Z1017 92),(R u121 Z2102 121),Z3099,(R u92 Z1017 92)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2399,Z3521,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
