import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s2751197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 57349) (lf 57349)) (lf 26940786647049) (lf 876623) (lf 1958123)) (node (node (lf 9731907717) (lf 139650862661696) (lf 9731907717) (lf 9731907717)) (lf 16040468655) (lf 14027432081) (lf 16712130775)) (node (node (lf 117110136283283) (lf 17047715966) (lf 117110136283283) (lf 117110136283283)) (lf 1107989974287270054) (lf 1117015867454570708) (lf 141304224555201)) (node (lf 4362346513) (lf 106115691323553) (lf 1843297) (lf 3326269))) (node (node (node (lf 1089541) (lf 14227767331) (lf 1089541) (lf 1089541)) (lf 101716705222793) (lf 7315529805) (lf 1957999)) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (lf 97318524493969) (lf 14430134419) (lf 8523833403)) (node (lf 14429642887) (lf 4094124083) (lf 53332555767885) (lf 3211529)) (node (lf 319523) (lf 1859779) (lf 6913040483) (lf 3162443))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 5436465223) (lf 17248936173)) (node (node (lf 97317584773257) (lf 126458199326806) (lf 97317584773257) (lf 97317584773257)) (lf 1466419) (lf 990910679573217476) (lf 140754468831452)) (node (lf 14698111123) (lf 1564735) (lf 14832804045) (lf 3326241)) (node (lf 95119098552453) (lf 8412670172895966150788) (lf 129757741858980) (lf 3277149))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 11879686285) (lf 8781650092566125265038) (lf 811059)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (lf 29140413874196) (lf 9076798002144061571270) (lf 9445881518900173848766)) (node (lf 10805764239) (lf 17114325179) (lf 140202833862875) (lf 3309867)) (node (lf 10846892702916925472774) (lf 14564253893) (lf 1108016365720846534) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 468396903785332744) (lf 1695949) (lf 1639370194860933196)) (node (node (lf 1207006484530044932) (lf 14362894422) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 12819226767) (lf 15101206673) (lf 2089207)) (node (lf 117110136283269) (lf 1107989973884518550) (lf 8255152219) (lf 9482770506747171569856)) (node (lf 1297089473536073744) (lf 1153027620231119008) (lf 436900847076114464) (lf 3326271))) (node (node (node (lf 1409392645) (lf 15435874339) (lf 1409392645) (lf 1409392645)) (lf 828759099802173576) (lf 7315628109) (lf 13503516619794991923246)) (node (node (lf 1187857) (lf 17047249022) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 51132995625029) (lf 16980598971)) (node (lf 2214764553) (lf 8254906427) (lf 139103322218715) (lf 3178765)) (node (lf 29140078370853) (lf 55531042021381) (lf 1876069) (lf 3293515))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 1925307) (lf 7449731143) (lf 17248919729)) (node (node (lf 7674638256168252850316) (lf 16913186902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482931) (lf 990910679573102740) (lf 69827243532351)) (node (lf 14832328845) (lf 1432213954964701230) (lf 1826911) (lf 3309861)) (node (lf 125905424130181) (lf 12027664488512300269574) (lf 61029942616135) (lf 3211615))) (node (node (node (lf 7305658333200028598407) (lf 139650057355316) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1513254010252525584) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 15772467302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167217918100) (lf 9076798002144061472918) (lf 141304359002337)) (node (lf 10403111055) (lf 17114325167) (lf 15101321431) (lf 3326257)) (node (lf 127005338443943) (lf 14564237449) (lf 9076870067985174806694) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 136349106503696) (lf 548883) (lf 548883)) (lf 101716168335525) (lf 1794255) (lf 15906676909)) (node (node (lf 11610988677) (lf 15302418532) (lf 11610988677) (lf 11610988677)) (lf 35737416622121) (lf 5704933395) (lf 2039929)) (node (lf 5838659591) (lf 12953526441) (lf 14967087323) (lf 3227907)) (node (lf 12953329809) (lf 1597507) (lf 123710025113761) (lf 3227973))) (node (node (node (lf 4630814725) (lf 2064419) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 15906513101) (lf 16040911023)) (node (node (lf 2951695242168969052172) (lf 126458065109076) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751766673) (lf 414377900465750036) (lf 9372081034554964132026)) (node (lf 2147663880) (lf 16845889723) (lf 16980353243) (lf 3195157)) (node (lf 55528088969221) (lf 15369609413) (lf 486445941139456068) (lf 3244369))) (node (node (node (lf 2617434119) (lf 105565196386356) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 14966989007) (lf 130857723101360)) (node (node (lf 1543675923) (lf 15033262176) (lf 1543675923) (lf 1543675923)) (lf 1466515) (lf 47834326425623) (lf 69827176415294)) (node (lf 120957017735316) (lf 12953575599) (lf 69825498701911) (lf 3227943)) (node (lf 125906229436549) (lf 13893165191) (lf 61029808136231) (lf 3162467))) (node (node (node (lf 1140924421) (lf 117660629778496) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 15101206735) (lf 2056403)) (node (node (lf 46732801122323) (lf 16643981419) (lf 46732801122323) (lf 46732801122323)) (lf 12416606375) (lf 136903762043093) (lf 17249067233)) (node (lf 14966841487) (lf 35738356162593) (lf 140202699612375) (lf 3277107)) (node (lf 11745419399) (lf 118760544960648) (lf 66527500738601) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 12080021539) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 1053962173398220994) (lf 139104127590605)) (node (node (lf 1216014783430647814) (lf 1925187) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35737416605713) (lf 14430150867) (lf 136905708208312)) (node (lf 14429642899) (lf 136901614280873) (lf 14698569883) (lf 3318163)) (node (lf 15100813457) (lf 811075) (lf 9445746397716005126304) (lf 3211591))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 15906611405) (lf 140203773452495)) (node (node (lf 97316511015049) (lf 16913170516) (lf 97316511015049) (lf 97316511015049)) (lf 12953460905) (lf 121510599237843) (lf 1153060609606910172)) (node (lf 155037179789339) (lf 35738222026805) (lf 139103322218701) (lf 3326231)) (node (lf 88253503491431971867082756) (lf 15369543813) (lf 486445941139210276) (lf 3162451))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 4094009357) (lf 13893165199) (lf 1007715)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 29140480991253) (lf 47834259308566) (lf 9445881521099734106334)) (node (lf 10805797015) (lf 140200686117039) (lf 12913153249393756520526) (lf 3162411)) (node (lf 1026919682631049348) (lf 127008023109831) (lf 495453140528185382) (lf 3195245))) (node (node (node (lf 92918464454791) (lf 12885778496) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1712333) (lf 1728691)) (node (node (lf 46732801122309) (lf 17046683755) (lf 46732801122309) (lf 46732801122309)) (lf 12819161239) (lf 15101272277) (lf 141304224751841)) (node (lf 999903581619568782) (lf 35738289143840) (lf 14967038159) (lf 3195197)) (node (lf 1384489) (lf 630851) (lf 909419) (lf 92368640737296))))) (node (node (node (node (node (lf 155653) (lf 116557896908816) (lf 155653) (lf 155653)) (lf 57727649128457) (lf 745539) (lf 1925347)) (node (node (lf 11342520453) (lf 14227767363) (lf 11342520453) (lf 11342520453)) (lf 12819226791) (lf 1843409) (lf 2040055)) (node (lf 12147925125) (lf 1107989974287270038) (lf 1794139) (lf 17249018081)) (node (lf 6509830161) (lf 141300197695649) (lf 53332690051153) (lf 3162431))) (node (node (node (lf 1409359877) (lf 14362001443) (lf 1409359877) (lf 1409359877)) (lf 828759099802173604) (lf 6241755205) (lf 69826438291535)) (node (node (lf 13892706439) (lf 2064451) (lf 13892706439) (lf 13892706439)) (lf 11879702697) (lf 14698569875) (lf 13946306040904549089338)) (node (lf 2214780949) (lf 8254890043) (lf 1567305453124927564) (lf 3227913)) (node (lf 417827) (lf 1613893) (lf 106993846205060452603936802) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 6376005711) (lf 17248936145)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 990910679573217428) (lf 2089087)) (node (lf 12550627475) (lf 69823350956091) (lf 16980353237) (lf 3178789)) (node (lf 125905692598437) (lf 1630279) (lf 125909249589412) (lf 3293533))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 1712209) (lf 679987)) (node (node (lf 10403111059) (lf 16913301604) (lf 10403111059) (lf 10403111059)) (lf 32988905898004) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (lf 14966595735) (lf 1564847) (lf 15101321435) (lf 3326251)) (node (lf 10847144907794593103878) (lf 14564335815) (lf 1108016365720846502) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 126453501706256) (lf 286727) (lf 286727)) (lf 468400752277372936) (lf 1679555) (lf 1639370194860736556)) (node (node (lf 9731940485) (lf 15033172035) (lf 9731940485) (lf 9731940485)) (lf 16040583343) (lf 1728595) (lf 16577781975)) (node (lf 954862087049461892) (lf 12953526453) (lf 6376087635) (lf 3162371)) (node (lf 1319057) (lf 1153027620231053472) (lf 53332622934048) (lf 3350935))) (node (node (node (lf 4630618117) (lf 876579) (lf 4630618117) (lf 4630618117)) (lf 828759099802157192) (lf 6241755149) (lf 13503584176538449985582)) (node (node (lf 44533509398537) (lf 117661971955796) (lf 44533509398537) (lf 44533509398537)) (lf 106114751766697) (lf 51132995624981) (lf 17114816731)) (node (lf 17593662603272) (lf 3959840795) (lf 15101305051) (lf 3211535)) (node (lf 55528357437477) (lf 11953868503918561476612) (lf 55531981545509) (lf 3342667))) (node (node (node (lf 4764803079) (lf 136350717116456) (lf 4764803079) (lf 4764803079)) (lf 128655344124076) (lf 7449862223) (lf 17248690353)) (node (node (lf 7674638256168252850312) (lf 139652339056726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550840499) (lf 1761367) (lf 69826438225983)) (node (lf 14832377997) (lf 12953575611) (lf 53332690034775) (lf 3326245)) (node (lf 99517413499013) (lf 12027736546106338197510) (lf 61029808365639) (lf 3244383))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 1062946280693858444) (lf 15101206735) (lf 2023635)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 9076798001593970114710) (lf 141304359002305)) (node (lf 14966546583) (lf 1581121) (lf 140202833862863) (lf 3162419)) (node (lf 11342766215) (lf 118761216065732) (lf 66527500755045) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912613392) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92919941079177) (lf 1925327) (lf 16980484301)) (node (node (lf 13758472325) (lf 15435874371) (lf 13758472325) (lf 13758472325)) (lf 35737416622097) (lf 6107619411) (lf 140754200477912)) (node (lf 1252047976952643590) (lf 16711688377) (lf 16846135515) (lf 3252619)) (node (lf 15100813457) (lf 565315) (lf 9445746397716005191888) (lf 3260741))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 876589) (lf 14832738501) (lf 17114718415)) (node (node (lf 2951695242168969052168) (lf 14227955796) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12953460909) (lf 50583239802900) (lf 141304224768237)) (node (lf 2147647496) (lf 12550824091) (lf 123709890928845) (lf 3162391)) (node (lf 29140078338053) (lf 13758931077) (lf 486445941139456036) (lf 3260753))) (node (node (node (lf 4764917767) (lf 12080144436) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 16040730831) (lf 1153052362329948336)) (node (node (lf 3422724115) (lf 15772418144) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 52232641372183) (lf 69826371108926)) (node (lf 120957017735308) (lf 1581247) (lf 69825498701903) (lf 3260711)) (node (lf 810742502202318980) (lf 15503909063) (lf 495453140528414790) (lf 3342691))) (node (node (node (lf 2751537157) (lf 123158187999296) (lf 2751537157) (lf 2751537157)) (lf 7449485359) (lf 123709085573265) (lf 2056371)) (node (node (lf 3556941829) (lf 16644923512) (lf 3556941829) (lf 3556941829)) (lf 12819308711) (lf 15101272279) (lf 17249067201)) (node (lf 855771900466610318) (lf 35738221944865) (lf 14967070935) (lf 3309875)) (node (lf 15503581351) (lf 118761216065672) (lf 1621361843598311464) (lf 3277179)))) (node (node (node (node (lf 1597575) (lf 12885426211) (lf 1597575) (lf 1597575)) (lf 101716705222821) (lf 1679437) (lf 139104127590573)) (node (node (lf 9731956871) (lf 1597547) (lf 9731956871) (lf 9731956871)) (lf 35737416572945) (lf 14698586323) (lf 140754200232120)) (node (lf 1237127) (lf 1116998273120764072) (lf 9224371956933029675162) (lf 3326211)) (node (lf 15101075617) (lf 1614019) (lf 9445746397715736690848) (lf 3227975))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 483363) (lf 15906480269) (lf 140203773452463)) (node (node (lf 97316510998665) (lf 139652204838996) (lf 97316510998665) (lf 97316510998665)) (lf 11879653521) (lf 119311307530389) (lf 140754468946156)) (node (lf 1269907) (lf 35738221977645) (lf 15101305037) (lf 3195163)) (node (lf 88255274378863047984037892) (lf 125908377247941) (lf 130307497681061) (lf 3195219))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 16040845519) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 126459138850916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 33538661720085) (lf 51682885550102) (lf 9445881521099734106302)) (node (lf 10805797007) (lf 17114341567) (lf 12913288357932669026382) (lf 3195179)) (node (lf 1368103) (lf 118211393151111) (lf 495452590436827174) (lf 3244397))) (node (node (node (lf 9731907719) (lf 15772155968) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 14027432081) (lf 1126035161941164210)) (node (node (lf 10182981059645083369476) (lf 17047576702) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16577454247) (lf 136904298930389) (lf 141304224751809)) (node (lf 999903581619536014) (lf 35738289045536) (lf 17114587351) (lf 3244349)) (node (lf 26940786663461) (lf 745549) (lf 876643) (lf 98965710602256))))) (node (node (node (node (node (lf 286725) (lf 117657408552976) (lf 286725) (lf 286725)) (lf 216195324652584968) (lf 876635) (lf 2056427)) (node (node (lf 11342585993) (lf 14228676692) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 15101206673) (lf 17114783975)) (node (lf 14295408773) (lf 1107986675349635222) (lf 6376104027) (lf 17249018049)) (node (lf 6510092321) (lf 869299194036617376) (lf 53332690051105) (lf 3211583))) (node (node (node (lf 2483101701) (lf 15033172003) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 7315497029) (lf 69826438291503)) (node (node (lf 13892968591) (lf 2064579) (lf 13892968591) (lf 13892968591)) (lf 106114751783057) (lf 8043744303020015894674) (lf 17114833147)) (node (lf 1543675913) (lf 4228341811) (lf 1567303803656110156) (lf 3293449)) (node (lf 811043) (lf 55531042086981) (lf 15504023779) (lf 3244363))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 7449747535) (lf 17248936113)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 972894631594852500) (lf 69827243663455)) (node (lf 14698373275) (lf 69823350956079) (lf 16980353229) (lf 3227941)) (node (lf 99517145063557) (lf 56630687948871) (lf 129757741613220) (lf 3342685))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 53331750412305) (lf 67076786634802)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 101716973625493) (lf 9076798002144061571222) (lf 141304359002361)) (node (lf 12819112079) (lf 17114325167) (lf 123710025162959) (lf 3178801)) (node (lf 11745435815) (lf 14564253833) (lf 1108012517094375590) (lf 3244399)))) (node (node (node (node (lf 548871) (lf 9664552976) (lf 548871) (lf 548871)) (lf 468400752277356552) (lf 1925325) (lf 16980484325)) (node (node (lf 11611021453) (lf 15033983072) (lf 11611021453) (lf 11611021453)) (lf 8781505959783715618958) (lf 5839167571) (lf 2023655)) (node (lf 1237015) (lf 12416622761) (lf 8255168603) (lf 3187075)) (node (lf 1581217) (lf 9445602264933327044768) (lf 53332622835744) (lf 3178821))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 14027432133) (lf 17114718439)) (node (node (lf 1771031555610981269512) (lf 123159530176596) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 97318390276241) (lf 51132995510293) (lf 17114816699)) (node (lf 2147663892) (lf 4501284810151336230938) (lf 139103053766869) (lf 3326223)) (node (lf 29139809902597) (lf 11953940561512599404548) (lf 57731139018789) (lf 3178833))) (node (node (node (lf 1543626759) (lf 16912810024) (lf 1543626759) (lf 1543626759)) (lf 1417261) (lf 7449731087) (lf 140753462198480)) (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 52232641470535) (lf 69827176546398)) (node (lf 87971266199692) (lf 12953575611) (lf 69825498701915) (lf 3162407)) (node (lf 125906229502117) (lf 14430101703) (lf 61029808365607) (lf 3318163))) (node (node (node (lf 1140924423) (lf 13087801408) (lf 1140924423) (lf 1140924423)) (lf 1433647) (lf 1712335) (lf 2023603)) (node (node (lf 3556941843) (lf 16913317990) (lf 3556941843) (lf 3556941843)) (lf 99517749035156) (lf 123709622509781) (lf 17249067257)) (node (lf 12819062927) (lf 35738356260913) (lf 15101321423) (lf 3195187)) (node (lf 15503532199) (lf 972891882010476680) (lf 57731273498665) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 139647641436176) (lf 1106053) (lf 1106053)) (lf 101716705222823) (lf 1794243) (lf 16980484269)) (node (node (lf 13758734477) (lf 15436636262) (lf 13758734477) (lf 13758734477)) (lf 35737416605737) (lf 5839151123) (lf 140754200477880)) (node (lf 1237139) (lf 16711622825) (lf 14967070931) (lf 3260675)) (node (lf 15101075617) (lf 581699) (lf 8302034753247350751392) (lf 3293509))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 385059) (lf 15906480325) (lf 17114718383)) (node (node (lf 2951695242168969035784) (lf 15772319828) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 11879686289) (lf 46734747664404) (lf 139105067180253)) (node (lf 155035032051730) (lf 16845856923) (lf 139103322218709) (lf 3277079)) (node (lf 55528894341157) (lf 15369674949) (lf 468429893160960036) (lf 3293521))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 14966972615) (lf 140753461969072)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 1482805) (lf 51682885648454) (lf 572024230268092478)) (node (lf 120956615032972) (lf 17114341567) (lf 69825364451415) (lf 3309863)) (node (lf 1026915284316102788) (lf 14430036103) (lf 495453140528414758) (lf 3342697))) (node (node (node (lf 2751602697) (lf 125357211287616) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 14027448465) (lf 1859795)) (node (node (lf 5704425477) (lf 2064491) (lf 5704425477) (lf 5704425477)) (lf 12416508055) (lf 136904298930391) (lf 141304358772929)) (node (lf 999887088542466190) (lf 292768064666468384) (lf 17114587355) (lf 3326259)) (node (lf 15503515783) (lf 118761216049288) (lf 1925227) (lf 3342715)))) (node (node (node (node (lf 1597587) (lf 548899) (lf 1597587) (lf 1597587)) (lf 97318121808009) (lf 5436448837) (lf 139104127393965)) (node (node (lf 96216999387271) (lf 1925315) (lf 96216999387271) (lf 96216999387271)) (lf 11215908654132681342992) (lf 14295916691) (lf 2056315)) (node (lf 14429642887) (lf 1531963) (lf 1810525) (lf 3350935)) (node (lf 123708011454609) (lf 1630403) (lf 9445746396616225063072) (lf 3293511))) (node (node (node (lf 11074183301) (lf 116559507521576) (lf 11074183301) (lf 11074183301)) (lf 876603) (lf 8707854109071898083468) (lf 140203773255855)) (node (node (lf 114908697043081) (lf 123159664394326) (lf 114908697043081) (lf 114908697043081)) (lf 12953460881) (lf 117112149942421) (lf 140754468946140)) (node (lf 1532059) (lf 1423172670715281452) (lf 16980386013) (lf 3244315)) (node (lf 88255274414894044026257412) (lf 125907840311429) (lf 130307497435301) (lf 3178845))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 3984766962290204639244) (lf 14966972559) (lf 1007667)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 32988906012708) (lf 119311441748167) (lf 9445881521099733975230)) (node (lf 12819112091) (lf 1564859) (lf 12913288357382577635406) (lf 3244331)) (node (lf 56628003282983) (lf 127008023044231) (lf 127008828350631) (lf 3309933))) (node (node (node (lf 11342520455) (lf 136352327729216) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 15101206733) (lf 17114800375)) (node (node (lf 12147925139) (lf 16913465464) (lf 12147925139) (lf 12147925139)) (lf 16577257623) (lf 16711885013) (lf 17249050849)) (node (lf 999903581216882830) (lf 35738154827808) (lf 17114587343) (lf 3277117)) (node (lf 22542605918217) (lf 876621) (lf 1007723) (lf 105562780467216))))) (node (node (node (node (node (lf 548869) (lf 123154966773776) (lf 548869) (lf 548869)) (lf 468400752277372964) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 756683911430455428) (lf 14362001475) (lf 756683911430455428) (lf 756683911430455428)) (lf 16040452263) (lf 1712273) (lf 17114783959)) (node (lf 14295670933) (lf 1107989974287171734) (lf 6241869907) (lf 17248821441)) (node (lf 53330676293649) (lf 1153027620231119024) (lf 53332622934096) (lf 3277119))) (node (node (node (lf 4630585349) (lf 15301640227) (lf 4630585349) (lf 4630585349)) (lf 828755251310133384) (lf 5167947789) (lf 69826438094895)) (node (node (lf 927837190414786694) (lf 17046683715) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460911) (lf 1744981) (lf 16980599003)) (node (lf 2214780937) (lf 4228341787) (lf 123709890978005) (lf 3326217)) (node (lf 1351717) (lf 46734412128261) (lf 1053968771944571074) (lf 3260747))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 6375989319) (lf 17248919761)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289668610479358230546) (lf 990909030104334484) (lf 69827243663423)) (node (lf 10403094669) (lf 1432179870104240174) (lf 9298167940976811344076) (lf 3260709)) (node (lf 125906229469349) (lf 56630687883271) (lf 1892455) (lf 3162463))) (node (node (node (lf 13356032135) (lf 16912908340) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 53331750395921) (lf 2056439)) (node (node (lf 14161240211) (lf 15435915366) (lf 14161240211) (lf 14161240211)) (lf 101167217918116) (lf 9076770979996205891734) (lf 17249067261)) (node (lf 14966595727) (lf 2089151) (lf 140202833862871) (lf 3211569)) (node (lf 96218610196615) (lf 14564335813) (lf 1108016365720617126) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 15771762704) (lf 286739) (lf 286739)) (lf 97318121824421) (lf 1695939) (lf 15906676941)) (node (node (lf 13758505101) (lf 15301640259) (lf 13758505101) (lf 13758505101)) (lf 1450033) (lf 6107603027) (lf 2023639)) (node (lf 5838659603) (lf 16711622837) (lf 4501428942933745877018) (lf 3195139)) (node (lf 1843361) (lf 1153027619828400288) (lf 53332488618016) (lf 3195205))) (node (node (node (lf 4630683653) (lf 16643981347) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 14832771277) (lf 16040911055)) (node (node (lf 2951623176328392572936) (lf 125358553464916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686313) (lf 50583239802948) (lf 16846119099)) (node (lf 1476558856) (lf 12819325083) (lf 14832853205) (lf 3178773)) (node (lf 55528894308389) (lf 14295867589) (lf 59930162274341) (lf 3211601))) (node (node (node (lf 2617368583) (lf 139649252048936) (lf 2617368583) (lf 2617368583)) (lf 3288703013) (lf 14027448519) (lf 140753462198448)) (node (node (lf 1204243) (lf 126458870415456) (lf 1204243) (lf 1204243)) (lf 1532083) (lf 52232641470487) (lf 69827176546366)) (node (lf 990879889287708812) (lf 140200686117051) (lf 53332690001999) (lf 3211559)) (node (lf 125905692565637) (lf 15503843527) (lf 56631493189671) (lf 3342687))) (node (node (node (lf 2751537159) (lf 116561118134336) (lf 2751537159) (lf 2751537159)) (lf 3288719399) (lf 14027448465) (lf 2056419)) (node (node (lf 5704425491) (lf 139653412798566) (lf 5704425491) (lf 5704425491)) (lf 101167217803412) (lf 14564384981) (lf 141304358969537)) (node (lf 14966513807) (lf 35738356260897) (lf 17114603743) (lf 3227955)) (node (lf 127004935774343) (lf 114362498449544) (lf 66527500754985) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 1925339) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 876611) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941055115281) (lf 102157552558725185994768402) (lf 1153058410315055288)) (node (lf 14429642899) (lf 106115288703145) (lf 14967070875) (lf 3293443)) (node (lf 12953329809) (lf 680003) (lf 9445746397716005191840) (lf 3342661))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 13758931085) (lf 16040714415)) (node (node (lf 79724190736521) (lf 136353669906516) (lf 79724190736521) (lf 79724190736521)) (lf 106114751733905) (lf 50583239688212) (lf 141304224653533)) (node (lf 155037179535378) (lf 1126004372998078618) (lf 15101305045) (lf 3293463)) (node (lf 55528894275589) (lf 14295801989) (lf 486444291670442020) (lf 3342673))) (node (node (node (lf 2582715319200744800263) (lf 116560312827956) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 7315234853) (lf 16040714439) (lf 140753327751344)) (node (node (lf 3422740499) (lf 16913268832) (lf 3422740499) (lf 3422740499)) (lf 33538661834789) (lf 51682885648406) (lf 141304358887615)) (node (lf 120957017686156) (lf 12953575599) (lf 69825364418639) (lf 3326247)) (node (lf 1026919682362613892) (lf 15503777927) (lf 468430992672604198) (lf 3178861))) (node (node (node (lf 9740061023700435124228) (lf 126456722931776) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449468967) (lf 15101206733) (lf 1859763)) (node (node (lf 5704687637) (lf 2064619) (lf 5704687637) (lf 5704687637)) (lf 16577405079) (lf 16711885015) (lf 17249050873)) (node (lf 999903581619568790) (lf 35738289143856) (lf 140202699579599) (lf 3178813)) (node (lf 1035923583082487942) (lf 647245) (lf 893035) (lf 9663963152)))) (node (node (node (node (lf 106662426886276) (lf 1597475) (lf 106662426886276) (lf 106662426886276)) (lf 101716168319113) (lf 6241787981) (lf 9298226494919463764140)) (node (node (lf 11745239183) (lf 16643981379) (lf 11745239183) (lf 11745239183)) (lf 106114751783081) (lf 14698602707) (lf 8523833435)) (node (lf 1761431) (lf 4228358203) (lf 53332555817045) (lf 3178761)) (node (lf 303139) (lf 1728707) (lf 1859683) (lf 3342663))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 1695823) (lf 9372022478413690945710)) (node (node (lf 114910844559501) (lf 125358687682646) (lf 114910844559501) (lf 114910844559501)) (lf 7084346957107568115856) (lf 121510599237781) (lf 139105000063196)) (node (lf 1794203) (lf 1423171021246464044) (lf 139103053717709) (lf 3326235)) (node (lf 99517413531813) (lf 125908377182341) (lf 129757741859012) (lf 3195229))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 11879686309) (lf 16040714383) (lf 811091)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 32988906012692) (lf 122610110881991) (lf 9445881521099197104318)) (node (lf 14966595739) (lf 17114325179) (lf 123710025195735) (lf 3260715)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 16913006656) (lf 92918464454789) (lf 92918464454789)) (lf 11879702671) (lf 123709085556881) (lf 16712130791)) (node (node (lf 14295408787) (lf 139654620758136) (lf 14295408787) (lf 14295408787)) (lf 855785096216887446) (lf 16711950553) (lf 17249050817)) (node (lf 1318945) (lf 106115691389105) (lf 9371954918371161194702) (lf 3309885)) (node (lf 26940786663433) (lf 745551) (lf 1941739) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1352351c5fd0d45 0x1afa481c3c50a9e 0x19b418349058a86 0x3dc09642ff85fe) (w 0x40c0e582ee860f 0x24261648302920f 0x40c485c1c505dd 0x243e24684d6921b)) (q (w 0xd3e1a783590495 0x1182488c65b0da1 0xa042b6817b00ca 0x10dc04b428184fa) (w 0x245607b82de9227 0x245e343857709c1 0x246621b843302a9 0x85e10c82170709))) (q (q (w 0x246e33686770bc5 0x247633586710db1 0x247e2b685630831 0x7a490c66309ad) (w 0x1304261803f01fe 0x249633884c29247 0x12ca493c6a50d71 0x3f40a64929891a)) (q (w 0x19ac274492b8276 0x15941e684e389c6 0x24b617b82e889d3 0x424497c3b70989) (w 0x1d4e3f387529263 0x24ce433860d10b9 0x24d645c860d115d 0x24de37d86f910e5)))) (q (q (q (w 0x24e646b819510fd 0xd361a683570495 0x1af249dc5a10ba5 0x135249ec6a50dd6) (w 0x1b9443f493f891a 0x1bec44046ef8dde 0x1e8a377c6ef1202 0x101c39589418fe2)) (q (w 0x250e00380010132 0x1af24a2c4830b25 0x1b9434949478d4a 0x252e1ea80689293) (w 0x7b44a6c36705fd 0x1a241b38302929f 0x254e30685be92a3 0x7b42f24955876a))) (q (q (w 0x21dc4abc3d30d16 0xc0a4acc871106e 0x2544440495b8d1e 0x257e1e984e692bb) (w 0x13024b0c65b0d99 0x12342584963875e 0x259635286ba8963 0x92a4b3c2c912a1)) (q (w 0x25a60df81c711be 0x251a4b5c3d509c5 0x1aa419b496d8dd2 0x25c62f588cc92df) (w 0xba239dc7f10e75 0xaac12549738cda 0x25de1d784c892eb 0x1b024bcc2b9071d))))) (q (q (q (q (w 0x1c6439b497b8c1a 0x1cde133824a8e33 0x101c3b087cd0f51 0x18d4125497d847e) (w 0x1a0434b497f8c02 0x260e0f583049303 0xe1a4c2c2cd05d1 0xf5400f49878572)) (q (w 0x262e1a083029313 0x1d8a4c6c51d0d79 0xc0a3b1c23f0e3a 0x7ac17f498f8d12) (w 0x19842da499186a6 0x2656354824a9327 0x130a4cbc34106f5 0x150420c49998a86))) (q (q (w 0x10b41f9499b8a5e 0x1c7439c499d87e2 0x267e12f824a8e73 0x1b02450c8a1003d) (w 0x268e2a289a18c26 0x13224d2c3d509cd 0x269e1d7854101fe 0x179a4d4c5510b19)) (q (w 0x79417f49ab8d1a 0xd7e1af824a935b 0x1b024c4c39d1311 0x123425a49af8c0e) (w 0xae437f838e9363 0x26d634f86d09367 0x26de33586790609 0x164a4dcc6a70a35)))) (q (q (q (w 0x14c420c49bb8a72 0x26fe33184b4937b 0x1af23b0c761047d 0x115c31f49c18a7a) (w 0x271621a864c9387 0x50625181410a35 0xe324e3c2af0455 0xabc32b438d8572)) (q (w 0x244426b49c98c2a 0x273634783049397 0x8a24e7c2c905d1 0x266c49149d18572) (w 0x266e289867a9247 0x15041d781050991 0x126c24e8419003e 0x15044bb49239246))) (q (q (w 0x118c03583f493a7 0x275e28b857e93ab 0x27660bd817308aa 0x19ea4edc3b50b85) (w 0x11e41fa49dd8d5e 0xb7a4f0c3af13bf 0x154426a49e38cc6 0x279e37b869293cb)) (q (w 0x18a420389410fc5 0x81a4f5c34513d3 0x1bb434949ed834e 0x27c635286d893df) (w 0x1c424f9c27b0ca9 0x4c3ae89f58fda 0x27e628e84c693ef 0x101c00989f50f49)))))) (q (q (q (q (q (w 0x27ee0c5817a93eb 0xbaa4fec7ed0f49 0x12344f249ff8592 0x4fc298851a9403) (w 0x281630c85be9407 0x26f2503c08f0189 0x6bc2da49bd8a8a 0x1c6e38e871a9413)) (q (w 0x1e8238ec2cd01d1 0x22420387290fde 0x283607584b69417 0x283e257865f0b61) (w 0x16fa508c2cf0cf5 0x28562578a138746 0x1b424c2c0fd1309 0x6bc1034a178d3a))) (q (q (w 0x286e167824a9433 0x19ea50ec103139d 0x18741254a1f8d4e 0x1af435386a90832) (w 0x27924dec9bd0d82 0x6142c54a218786 0x289607b84b29447 0x193c22786170831)) (q (w 0x1932513c39d0caa 0x1a4a514c65504c6 0x28a430f4a2b89e2 0x1ab4125461f8c9a) (w 0x28be27e88aa945b 0x1392518c13d0495 0x6341c74a338ae6 0x28de1a68388946b)))) (q (q (q (w 0x4a51cc4630b1d 0x12ca388c7130e22 0xe2a389c2e10cc6 0xc0a51dc28304f6) (w 0x6140994a3d86a6 0x290609e8176947f 0x21a2521c0750261 0x127c4ee4a45861e)) (q (w 0x29263b187ea948f 0xc0a525c10d0259 0xb9a526c1f31436 0xcc433d4a4f8592) (w 0x7cc1258a4d059e 0x294e07b84b694a3 0x8fa52ac3410d9d 0x73452749f793ee))) (q (q (w 0x296632e82de94af 0x101a3aec75d047d 0x1bb447d47a58f4a 0x1bb437b890094b7) (w 0x92c3548a1094bb 0x297e32a8a2904f6 0x15d4530c13f0a35 0x1ac0994a638d56)) (q (w 0x299e30685c094cb 0x332534c9bf05c1 0xf41744a6b8316 0x29be07b82e094db) (w 0x1632135c08d04d5 0xb041764a71830a 0x29d61878a4e94e7 0x170253bc30f1211))))) (q (q (q (q (w 0xe8c25a4a798c36 0x29f637b869494f7 0x12ba53fc65d0da1 0x1c2c0094a818a42) (w 0x3dc099470b8e1a 0x2a0e1a983848e1b 0x15244808a5d0dc1 0x19fc1e184d513ca)) (q (w 0x279448083670bbe 0xf4c46483c3091a 0x2a1e07b8928950b 0x1b8a544c10d09b5) (w 0x2a362a48a8b86ce 0x29ba516c6051459 0x1b8a547c19f0346 0xe8c2574a918aea))) (q (q (w 0x2a560c883849527 0x4b254bc2cf066d 0x1bdc5424a9981d6 0x2a7635286da9537) (w 0x7cc32685ff1379 0xf3c1f185df073a 0x19fc5428a9b0d26 0x2a1624684d8937b)) (q (w 0x292254dc31310e1 0x1b4413c86290686 0x122c4f24a498d9a 0xf8c45a88bb14be) (w 0x26f42ee83c309fa 0x1a541798a9d0d26 0x28ba1f1c67f0bbe 0x1a4c4de83e307a6)))) (q (q (q (w 0x1fbc3a143e38cfe 0x297e27e8698945f 0x162a1f1c6f707c5 0x3cc0994a9f8aa2) (w 0xf8c4de88b89543 0x26f609d815087c7 0x19c1ce84fd1245 0x2a8e33189e49247)) (q (w 0x248a552c2b50191 0x1322491c3e3079e 0xa3c3284aa7877e 0x20fc2a8884e9553) (w 0x1274168867a9557 0x2abe09d80e8955b 0x12741688ab181fe 0x2ad61b086e29567))) (q (q (w 0x1a4a55bc1ed106d 0x279452d4ab989fa 0x1814462867b0916 0x2ae42ee83c31246) (w 0x13f434c82f107a6 0x22e21f1c3e30cfe 0x4fc0a845dd8dee 0x296e06f81749247)) (q (w 0x19ea55dc49909c9 0xdf2199c3350666 0x25043e443358536 0x2ad24a0c55d080e) (w 0xa140534ab58d5a 0x39607284a4957b 0x1a5255fc075100d 0x3dc1714ac1861e))))))) (q (q (q (q (q (q (w 0x13fc3494ac3835e 0x2b1e2b48594958b 0x1312564c3a30991 0x19842d94acb8932) (w 0x39433d4acd85c2 0x181420b8603113a 0x260627a898081cb 0x1aec339825f05cd)) (q (w 0x27c0654acf84c6 0x2b4e2b284e095a3 0x29b61648a6d14e9 0x8fc0de8a2f0eb1) (w 0x127c2af84e0945f 0x46425084e695ab 0x15bc36e4ad78d1e 0x1e3e3f8878e95b3))) (q (q (w 0x4344ae4adb8f5e 0xb2c0ea82e695bb 0x19c18242438486 0x18944be4adf80ca) (w 0x120c1fa4ae18c46 0x2b9627f869a95c7 0x28da573c5a50bc5 0x167251bc38f0566)) (q (w 0x247a574c53908ee 0x166a48fc85510c6 0x17a2575c4710aca 0xc12576c6210786) (w 0xa32577c1db021a 0x19cc1744af1813e 0x12d428e80eb0d7a 0x7cc1804af3895e)))) (q (q (q (w 0x2bde1d1843c95eb 0xcda57cc34b0495 0xd541804afb827a 0x13b455d4afd8d12) (w 0x2bfe1d185b49577 0x2c06019803505dd 0x1aea581c13d02a1 0x9f44cf4b058c1a)) (q (w 0x2c1e02e85e4933f 0xba417782cb133d 0x19bc36d4b09871e 0x2c3631686d89617) (w 0x138a38dc71b0025 0x1a2c2f24b0f8ace 0x16c1824b118b4a 0x2c560fa83049627))) (q (q (w 0x32a58bc09f02f5 0xd941af4b198136 0x2c6e241865686bf 0xc0258ec1d105d5) (w 0xa0c1824b1f850e 0x1752590c2c91212 0x1a344844b238b42 0x76c1a082fe964b)) (q (w 0x2ca637e887e964f 0x55a595c4890199 0x16842eb4b2d8072 0x2cc634e86be965f) (w 0x2422599c29b1021 0x118259ac3550d12 0x28b436d4b378142 0x2cee24183f29673))))) (q (q (q (q (w 0x2cf602d80610185 0x16fa59fc5350985 0x17825a0c60f0762 0xd4c17f4b438b4a) (w 0x2d1e1eb8b3a968b 0x1b8436e86351459 0x2d2e44a84189693 0xeb420389fd0f21)) (q (w 0x19cc2ff86ba93fb 0x2c261c482e91612 0x1b7e36f86670dc1 0x1b8601c826503a9) (w 0x2af2489c03b1225 0x18143584abd80c2 0x18fe300863e8d63 0x169a1efc39d07bd))) (q (q (w 0xe7c25245a78742 0xf061cd83c0894b 0x270a274c4f309d1 0x1a0c53b49c38c02) (w 0x28ae3408a2a94ef 0x2cd2560c6831581 0x1c0c5724b358616 0x18262fb860895cb)) (q (w 0x24b2305c5f70c15 0x6840f0492d8cda 0x78e0d081e283c3 0x125a163c1a3058d) (w 0xe4c1d64497872e 0xf261ca83c8875b 0x6e21e5c3950795 0x17e431541b9833e)))) (q (q (q (w 0xeae1c983aa8c57 0x168a314c5f90c51 0x67c0dd45a38bf6 0x6f60cf81bc8377) (w 0x29b24c8c11b1321 0x1a345264a6d861e 0x289e1228a26949b 0xa02570c5f915c1)) (q (w 0x1a34528427f84fe 0x1c5e38b80128503 0x4a387c70f0025 0x1d6411f40138e2a) (w 0x1d663ad823e8e2b 0xb1a11fc75f047d 0x1dc4163475b8ede 0x1db63b682c68ebf))) (q (q (w 0xb1a3b7c773058d 0x1dd4163476b8ed6 0x1dc63d08406858f 0x101a3b9c7a3080d) (w 0x1ea420347758f4e 0x101e3d584068f43 0x125a3d1c7bb092d 0x1f4c2d144978f72)) (q (w 0x168e3e885a28f4f 0x1a8a3d4c7f30d45 0x1fbc3c146a38fea 0x1cce3f787328f07) (w 0x1f1a3a6c7ef0e99 0x1fbc3f047ab8fde 0x1c563f787148f73 0x1dc23b5c7ef0ed5)))))) (q (q (q (q (q (w 0x1fbc24b47718fde 0x168e3f785a2892f 0x1de2398c7f10e61 0x1fc43df47798fe2) (w 0x1efe3f887d88f77 0x1d62387c7f10e1d 0x1fc43b647598fe2 0x1dce3f887728edb)) (q (w 0x1c8a3d1c7f10f45 0x1fb43a247238fda 0x1d463f687508e8b 0x1e6a3c8c7ed0f21) (w 0x1fb43ad479b8fda 0x1d1e3f387468eb7 0x1eca3c9c7e70f25 0x1f9c00947b38fce))) (q (q (w 0x8fe3f3823e8027 0x1c923bac7e70ee9 0x1f343ca47258f9a 0x1e763e6879c8f2b) (w 0x1f0a3dac7cd0f69 0x1f3438b47c38f9a 0x1e863e687a08e2f 0x1cb23c4c78b0f11)) (q (w 0x1e2c3a5472d8f16 0x1cfe3c5873e8e97 0x1c9a3abc78b0ead 0x1e2c3c047278f16) (w 0x1d063c587408f03 0xb1a3b4c78b0ed1 0x227400f42c78f16 0x103e207801e8f17)))) (q (q (q (w 0x7a1cfc39f003d 0x207c00f439b8736 0x1f3644d801e8f8f 0x7a1c8c391003d) (w 0xe8400f439d873a 0x102e205801e8743 0x7a20ac415003d 0x224400f47d19076)) (q (w 0x1f66442801e8fa7 0x7a3f0c86d003d 0x22a400f47e7914a 0x1fbe444801e8fdb) (w 0x7a3f8c895003d 0x215400f47f3911a 0x7e400801e8feb 0x106200ec01d0831))) (q (q (w 0x6c20c4017802e 0x106618889908037 0x168a3d3c1a50f4d 0x293417f45a3834a) (w 0x207e33082e09003 0x16e241dc1af1599 0x264c16e4855835e 0xedc1cf486d835e)) (q (w 0x14d426184c9093a 0xb1416189f6910b 0x6c00e88a09113 0x1792446c8f3002e) (w 0x22560f688918d1a 0x25f244dc35f131d 0x16d42fb8253084a 0x714175489d8b66))))) (q (q (q (q (w 0x26dc0f5839e85d7 0x22a62388592914b 0x178a4c8c62d1235 0xac457c499383da) (w 0x26de1c78389054a 0x1a3c0908b3d0609 0x294631086ce949b 0xb2c566c03d05cd)) (q (w 0x9f412582438486 0x2c241c78389159e 0x2c26370815695f3 0x123c4fa4b4d85de) (w 0x69c2da4b4f8922 0x2d4e4df82de96a3 0x1b0435e82631329 0x7740ef89f684c7))) (q (q (w 0x2d5635286dc93ef 0xba401e826703a9 0x1b0435e867305ce 0x2d660ed820696af) (w 0x90c1744b5b834e 0xa9412542438596 0x15140a942b18562 0x26d62a689b496bb)) (q (w 0x2bea5afc0fd0fb1 0xac43548b618596 0x67c1034b638716 0x1a9c19b4b658342) (w 0x2234125813b059a 0x26c050809f1142 0x32c045808f011a 0x280a5b3c8f3019a)))) (q (q (q (w 0x280e3538573093e 0x2d9c237847b1119 0x45c0744b6780d6 0x3f409d82cd0942) (w 0x44c009873481d3 0x3d4077805116d3 0x2d9409981310416 0xc2c08f8a3c96d7)) (q (w 0x292a51ec68f0592 0x5fc5414b6d82fe 0x2dc628f84ae96df 0x2dce28f854d0b15) (w 0x2bbe1038aef0259 0x1a1c5bac57b16a9 0x2de63438b5496ef 0x293a5bdc51d135d))) (q (q (w 0x14742c54b7d8616 0x116c2b8888c96ff 0x2e063438a9d16f2 0x3ac5c1c1a705d9) (w 0x16d45c3c2c9170b 0xe4c1cc888f096a 0x1aa435e4b89872e 0xcfc11f877c9717)) (q (w 0x15ec1ad8b78971b 0x97c0ea4b8f8dd6 0x16cc0d883aa9723 0x3ac5774b938b62) (w 0xc2c52782e9034e 0x1ff2577c68f0592 0x13bc2614b958316 0x150c5ccc107172f)))))))) (q (q (q (q (q (q (q (w 0x96c5c64b9b8932 0x4040848390973b 0x150c08384c2973f 0x2e8e21c86bc9743) (w 0x2e0635289651702 0x258a48bc3cd122d 0x15cc4464ba58a7e 0x47c2728ba78af2)) (q (w 0x12642778ba50d1e 0x6c00e87e09753 0x6c3f64bab802e 0x3325d6c8fb002e) (w 0x2d525d7c08b0102 0x1ec58c4bb18dd6 0x2ece28e84b29633 0x1bac5dac35b0715))) (q (q (w 0x1e243508346976f 0x2eee18583849773 0x20400b846f0199 0x2340614bbd8116) (w 0xc2c1814bbf8136 0x2f0e51e88749783 0x2eea5b7c30b16dd 0x16cc4134bbb86a6)) (q (w 0x1fb25e2c19f034a 0x4744b54bc78242 0x2f260e5804292d7 0xf0c1e9893b11d9) (w 0x2e6624c8b989797 0xeaa4d2c11d1349 0x2f3610685b900e6 0x2f3e5d78b191141)))) (q (q (q (w 0x2f4608b811d1141 0x2f4e13882730d9d 0x2f561cb8393095d 0x2f5e13882730da5) (w 0x4744a5808d1679 0x1fb41a6807b0136 0x1bfc2438baf16c6 0x2f6607488fb102a)) (q (w 0x2ebc0748b190fc1 0x2f6e51e87fd090e 0x60c0c2817f051e 0x294634e8a5097bb) (w 0x8240d080510e15 0x3d407785af0262 0x11a425984af00ea 0x1f743b887b5091e))) (q (q (w 0x1084221860b0fae 0x17dc5ea858f0b16 0x2ebc58c87e68b5f 0x2f7e40980e9090e) (w 0x16be1298bdd0b5d 0x17fc5eec6150699 0x194e24386ff0ca6 0x2f625f0c6ff0715)) (q (w 0x5fc5ed4bb7976e 0x1b3a5ecc183030a 0x2eea5edc5fd0bf2 0x3ac0994be3831a) (w 0x69c10082ed17cb 0x17ec44e8be78592 0x1ebc3b9823d0472 0x2e0e1648b8297d3))))) (q (q (q (q (w 0x101c38d80510412 0x4c443c80eb01de 0x11a403a829b0266 0xb241764be997d2) (w 0x4c4028820897d7 0x44c0984bed80de 0x1cd43db846900ea 0x69c5f680130e36)) (q (w 0x12cc07580ef17d6 0x2f5451e8be9091e 0x283c1d483a5178a 0x163c2c584430b5e) (w 0x2de22d7c28f17b2 0x2f7a3dbc6e706ce 0x2ed25efc17f0306 0x1d9a5f7c6f3031a))) (q (q (w 0x2fc614e860b0f7e 0x182a5f9c2530842 0x10845fac7710fae 0x8225fbc5f704a6) (w 0x17dc5fa4bf980e6 0xd04528865297eb 0x2e6c1c586bb1006 0x60c0bf8bb70dfe)) (q (w 0x18541a6838a8ca7 0x5fc32985ff0dfe 0x6145cd886e8ca7 0x2fd2329cbdf0ca6) (w 0x1bcc5da4a5184a6 0x168431486cc976b 0x93c44e8bfb8cb2 0x1d9c3f1829d0462)))) (q (q (q (w 0x1c543b24bfd8ee6 0xbc2dc4bff853a 0x16bc14786529803 0x11a43b887ac8ca7) (w 0x1dcc1cc8b929807 0x301623487af0f1e 0x301e34583d309c1 0x1e5a604c2530c15)) (q (w 0xe4c01783ab0e36 0xb2418582e89817 0x1c2c39780fa981b 0x30142fd8b928e5f) (w 0x1ebc3c787bf1812 0x13bc2724c0588d2 0xd8c5784c0f8932 0x4cc0758bea95e3))) (q (q (w 0x304e5f385b89823 0x3056602841d0842 0x21bc086868f181d 0x305403a829b0262) (w 0x305622185490a9a 0x2d5260bc6e713e1 0x306e3738c1986ce 0x1a3c08f8c0f1176)) (q (w 0xbc0994c1d8a92 0x28f460a8c1c983f 0x194c2c5858f0b5e 0x19940d38a72982b) (w 0x17ec39c840694e7 0x1ce65f685b30226 0x2de260ec5fb0b65 0x1d6c3ae4c218dce)))))) (q (q (q (q (q (w 0x1b3a612c3251847 0x47c6074c278c52 0x30a645c85490d1e 0x1bcc1858355070d) (w 0x48408c87e69857 0x162c60a8c28985b 0x19922d7c5af0ca6 0x168433246538642)) (q (w 0x67c1044c158c52 0x1ed42344c298342 0x30c63b68664985f 0x11a2619c1911769) (w 0x14c2eb4adb95b6 0x30de0378112986b 0x30e6139826f1645 0x240440a8191176d))) (q (q (w 0x1cc07a8132976f 0x30f62d085b29877 0x12cc25b83a5169d 0xc2c1774c3f97aa) (w 0x310e22585d29883 0x1e5c1d54c45888e 0x307e0398c1e988f 0x4cc09880d10e35)) (q (w 0x752624c2010362 0x14461a4c4b807a 0x1a1c2bd86dc986b 0x21fc44086a506ce) (w 0x313e20e83aa989b 0x2f12628c57b1201 0x1952629c23517e6 0x16842d84c558c5a)))) (q (q (q (w 0x30060d88c0098af 0x1f7c3858c4917f1 0x2df443c4bf98fae 0xffc1fd84689893) (w 0xd961b28a9c98b3 0x10a45fa4c5b8c6a 0x317644e85b30462 0x317e21184290b71)) (q (w 0x1f04630c0ef0a49 0x318e3d287750e22 0x18a411883470d9d 0x1da43f48bd3053a) (w 0x101c3d086590f0e 0x30f42d985fb0eea 0x16145f38c5f14a2 0x21aa3b4c5530a0a))) (q (q (w 0x282a632c8a30dfe 0x2da402680af0856 0x3440d381b11892 0x317c52887389417) (w 0x4cc61480d11416 0x1da403a82970262 0x16142c185050aa6 0x141c06a8496852f)) (q (w 0x3bc38540d58956 0x1134224852500ae 0x168431483f707fe 0x1ee409780d50cca) (w 0x2cf4046824a80af 0x2fac08187e103e2 0xc2c43d87fd01d2 0x15c08689090612))))) (q (q (q (q (w 0x1b443668341064a 0x1d9418e86a10f76 0x312414e8bff0ece 0x93c10081fb0362) (w 0x1a3c14781a7033e 0x2fc202bcbd70592 0x47c184444d84a6 0xb24255c68f092f)) (q (w 0xc9c06d870e8e73 0xc9e14e8bff0ece 0xeac06d851f0271 0x1e1439d878f0e1e) (w 0x2f141938231068e 0x1cc0378129024e 0xd0439c81db0412 0x196432f85fb0da2))) (q (q (w 0x11342d985b90cc2 0x5fc0c1805718be 0x111460a405797ae 0x35436886cd184a) (w 0x1d9435080d10f72 0xa745ff81310266 0x69c12782011892 0x313a06acbd705aa)) (q (w 0x2ff43f1851f0f1e 0x307c36684450c52 0x16cc2dc86590bf6 0x2fcc62980d5187a) (w 0x3562c6841f17ae 0x304206dc499172d 0x196462e413980ea 0xc241a089b50da2)))) (q (q (q (w 0x4e40d3820903b6 0x11940988c29021a 0x15c2c680d500ea 0x1a3c164829717ae) (w 0x35663280578b5e 0x14943e087930755 0x2e4c25685b08273 0xbb433986bc852f)) (q (w 0x1f5c3998112853b 0x228c4d785b0864f 0x35402b83930732 0x294202bc5af0a3a) (w 0x6145f340d58852 0xd0c3f18c26889b 0x19642fd897d0ee6 0x1ce662f85b3187a))) (q (q (w 0x154c06a8bc5089a 0xa5414885af0a0a 0x1d8c3ef473b80ae 0x1b323b2c5f71812) (w 0x3ea3b3c5fd0bf2 0xd0c4da40fb8a3e 0x292206ac76501aa 0x3542d98c3d0cb2)) (q (w 0x1d942d940d58ece 0x1b4c36683430cb2 0x35620f80d5088a 0xeac25681130259) (w 0x1f5c3ee87330f2a 0x6945e285b51812 0x2fb406a8005001e 0x1cec2c6841f089a))))))) (q (q (q (q (q (q (w 0xa5414881850b5e 0x168414b400580ae 0xd0c35086cf0c52 0x1e944be87e30f22) (w 0x1a84368400f8ee6 0x113406a47338686 0xc9c09840d58b1a 0x16d42d882011812)) (q (w 0x441c9839907f2 0x15c0c28005001a 0x1b9c37f8880800b 0xc9e282894080af) (w 0x15c43f86f31201 0x1cee5cc886e87f3 0x1da61fc8a3d1899 0x1b7a3c9c4290b61))) (q (q (w 0x23b462887b98c5a 0x12b409c49419202 0x1da600287688273 0x23b431684870ca1) (w 0x1782505c9011026 0x2e5e3168b9387a6 0x25025f3c5a11869 0xa5a4a0c90106ce)) (q (w 0x3ec60487730bf6 0x1ebc398878f0f7e 0x11343b440fb88d2 0xc9c2fd8c5c852f) (w 0x16e2193cc5f0a0a 0x1e3c3df83ab1812 0x3ec23480ef0f5e 0x4b462f83270b1a)))) (q (q (q (w 0x318207dc13100e6 0x30243ee8bf90f86 0x3ec1ff81390b72 0x4c4096807303fe) (w 0x1dca07dcc5f17da 0x16cc62785fb0a3e 0x1e3c3df8c090b72 0x4e662f84690f5e)) (q (w 0x30241d5cc3d03c5 0x1c6c38787df0e9e 0x1136104813301a2 0x4e619381390b19) (w 0xf4c193c48707dd 0x1b9c398c8ef102a 0x149425a878f8746 0x1efe60487dd0f86))) (q (q (w 0x317c3df878f0b71 0x17842cf85b28f1f 0x282c31683d30c0e 0x1a3c3c7890111da) (w 0x251c398478f851e 0x1b0430385b90746 0x364597878f1282 0x1474223878f96d2)) (q (w 0x11043c747bf87fe 0x4e41ff87bf0b1a 0x113403581ff024a 0x3ec62f8bed0a3a) (w 0xb540c2829b0522 0x1f5c3a681e281f7 0x16e42da8c090b42 0x3ec0398c1f0412))))) (q (q (q (q (w 0x16bc14b8bed18be 0x1da41488185000a 0x1a1c3738b7481f7 0x1a9430386b88273) (w 0x20cc5e282978dce 0xa5c2d8444d9062 0xe4c1cc88a3114e 0x1474002844d01f6)) (q (w 0x111436640058b5e 0x307207dc5530b1a 0x2e6444142978bee 0x16be1648bc0889b) (w 0xe6a3a6c0d10e5d 0x28f439d47698082 0x1b0430a81d48f1f 0x2df460686ff007a))) (q (q (w 0x32c04d87d28f7f 0x4cc035818b175e 0x4ca4a0c0cf01de 0x282e0378bed170a) (w 0x209c5b484871281 0x29aa4a0cc3b111e 0x3ac17684870dc2 0x2504098812d00d6)) (q (w 0x7e414d88091416 0x21d24a0c2c9051e 0x14740fc89410f7e 0x238c5cd88af11c6) (w 0x1b045ee8b628f7f 0x60c43a88090dfe 0x238c3df817f030a 0x1efe00288df0a3a)))) (q (q (q (w 0x4643e984ef1261 0x1a3c60784990242 0xb41044941915e 0x3bc06c84b296c7) (w 0x2dd45058b6896eb 0x61461d888f104e 0x1041e04b858592 0x175c46d83d307de)) (q (w 0x107425782ed0cbe 0x1e7c23483c90836 0x3bc388871b0f62 0x1ac03781ff01d6) (w 0xb245c28131025a 0x118c14d888f104e 0x61461d84a70886 0x162c2c785491282))) (q (q (w 0x6c3e941ff830a 0x2f0a4a0c017003a 0x1600287bf03fe 0x1b8a0ffc0fb0691) (w 0x2fb41d547bf8c5a 0x1d4c0d5825b040e 0x2d943c287870eb2 0xc7c5b28b8c8757)) (q (w 0x1e5a5c2c37b06fa 0x30f45e681e30eae 0x96c1038c5f17da 0x2e161be8b850356) (w 0x2e6e0d880730419 0x12641d184ef0981 0x17dc2fd88b30b62 0x141462c858c9783)))))) (q (q (q (q (q (w 0x107c2ae858c979b 0x1f0c5e6852507ee 0x1df43bf87ab0f66 0x257a5e6c33f0eee) (w 0x2f325f8c49909de 0xd1413a820b00ea 0xdec18f82d5045a 0xb545e08b8506fa)) (q (w 0x7fc3b94bc18a3a 0x19645f681e30e9e 0x96c1038c3d0b66 0x2d941d58b8d0356) (w 0x7fe28f8521063e 0x1c2c09680d70cc9 0x1ddc25684a91416 0x17ec19f85b10592))) (q (q (w 0x7fc2fb85fd0466 0x2e6c18f8b6505aa 0x204c5e5832683ff 0x12a637386bc8757) (w 0x1cc41d58a0b8d4a 0x3bc24884b50746 0x1ac03780750e16 0xcfc5b58b230eee)) (q (w 0x8b413c834504ea 0x147416a8b8903fe 0xdf41bd831f16ca 0xeae0028bc11736) (w 0x4c409980510e99 0x1e3a5b5cb650416 0x1a3c2d7478f8a3a 0x2f060ed820a9713)))) (q (q (q (w 0x1e3a5e5c1a70419 0x18b42f3478f8756 0x26c3ec4bcd8d0e 0x32c5d78bed81d2) (w 0x55a5f9c487057a 0x7e45f586e1172a 0xfba5fcc0750a3a 0x121c24884b50746)) (q (w 0x1f845b483d50ffa 0x3ac08180fd025a 0x1cc037807517f2 0x2fe640d886b00d6) (w 0x2ff60998b870419 0x14577800517f2 0x92a1d5c78f0756 0x61439d478f854e))) (q (q (w 0x2e645f9880297f3 0x28f45fc4bf380d6 0x30461d5851d17f3 0xfba584cb0917d5) (w 0x121c062808f0782 0x1f8404d807b07aa 0x1ff40748b090206 0x30560c1818502fe)) (q (w 0x60c40982bd17bd 0x30761a086d097bf 0x1aa43c78bb70716 0x1af42ff86150d3a) (w 0x24f40bf86ff0d82 0x129c60a818317be 0x14741d585851822 0x2e6440143ab83f2))))) (q (q (q (q (w 0x2dac03a818b176f 0x2f7e16a8b9b089a 0x4b40868bed02f5 0x2edc07581070206) (w 0x2f7c2a483411612 0x11342c58b6b00ea 0xb5439d837b1736 0x11361d5800503f2)) (q (w 0x2fca39dc87b1755 0x2dac03a8803032e 0x2e6444182d51736 0x1ec2226c44d000a) (w 0x30fc23480ef0e22 0x2dae5ea806f00ea 0x283e20e8421141d 0x1ebc1be8779067d))) (q (q (w 0x11a411e823310f2 0xb545fe807516d6 0x162c2218a0f1876 0x143bccb650b1e) (w 0x11362268b6b8756 0x1136226800515dd 0x7e460a4b9997f2 0x154c3684bab894e)) (q (w 0x2f7e15e8814976f 0x11345cc8a3d1755 0x313c20e8ada889b 0x16e413a8b9c95b7) (w 0xc7c5b28207052e 0xff41a28b8c9733 0x1ecc62c84690aba 0xcfc3bb877d0f56)))) (q (q (q (w 0x110c5b28b990356 0x2ff403a8adb063e 0x2e6c16a837d06f6 0x15762c7858b0886) (w 0x138c08b811d081d 0x13bc39d8931079a 0x21fc24c853f0a5a 0x162c2a4855d10de)) (q (w 0xeae1d5844d000a 0xeaa3d5c6a10d9d 0x18cc4f843ab947a 0x2e6630a896495b7) (w 0xeae51e8b6b0755 0x15e4050835d02f5 0xad4154873b0496 0x21fc5ec85450a62))) (q (q (w 0x1ff443d817f023e 0xeac2268183030a 0x28423a80c88757 0x2dae3108a54889b) (w 0x11d431783d908c1 0x204a5cec5790142 0x28f41d54bab8a86 0x2f6650588e28757)) (q (w 0x238a5f6c01d0739 0x14742c585491842 0x6141bd834117b2 0x2f661d58875000a) (w 0x76c1038255145d 0x47c5fe830900e6 0x23941a2868f0592 0xdec1a0831f17b2))))))))) (q (q (q (q (q (q (q (q (w 0xb5443a818506fa 0xeac41388dd000a 0x2d24159838a945f 0x2f66379835b031a) (w 0x1f4a5f9c7eb0c51 0x2fe62438baf1632 0x2ff640480e9057a 0x28bc577817f0306)) (q (w 0x13aa002c0050756 0x19d42bd86e305f2 0x2f3431685e10cde 0x1aa457d43ab8d16) (w 0x2e34126824b145f 0x238c41388dd11be 0xb2408f830903e6 0xd041a1834506fa))) (q (q (w 0xeae1d588e506f6 0x3a4577c18b17f1 0x17c4147829b1012 0x1a2c16a88750756) (w 0x17c42f788db07a6 0xdac5e143ab800a 0xe2c5ee86569787 0x17c45e183aa979b)) (q (w 0x2ff443a43ab800a 0xeac0bf81850306 0x2322002c0050be2 0xa543b043ab9416) (w 0x17c406a4bc38522 0x4ca06ac2950522 0x294439c8201001e 0x3e14a82910be2)))) (q (q (q (w 0x69c39cc10717d5 0x154c0074bdd98be 0x2e12007c0d50a0a 0x2f74007837b068a) (w 0x230c443882305aa 0x35625385f110e2 0x178a5c2c34506f5 0x304a5eec63103e6)) (q (w 0xa6c5fb8c05083a 0x163c221854d0aba 0xeac46580d50b16 0x17c44388887094e) (w 0xeaa06ac005117e 0xd140ff43ab800a 0x1484007837d06f6 0x17c446188871046))) (q (q (w 0xa6c2218c02801f 0x1de42c5858f141e 0xeac4658b73001e 0x230c44380d51156) (w 0x1445f85f110e2 0x23141af8b54801f 0x1b9c5cc86890dce 0x14742c585491192)) (q (w 0x2e6206ac005001e 0x150c46441ff8dce 0x1de45078be88757 0x15341d588ab1876) (w 0x163c22180d51196 0x208c007851d0b16 0x1445f85f1110e 0x30ac1598b48801f))))) (q (q (q (q (w 0x356379868906aa 0x7400b801b0fdd 0x1de62be855d918a 0x312a51ac30b1469) (w 0x30345be8a35159e 0x3c46486ff0616 0x2dba007c00503f2 0x21c40c18805057a)) (q (w 0x16002800f030a 0x3a4007c18b179d 0x20441478487146b 0x1e1c1a44b6f8536) (w 0x5dc15a8a3097d3 0x28c6479818b179e 0x26925fbc66f0dc5 0xd7c36e49a58d1e))) (q (q (w 0x2fe635286e71732 0x1b9c5cc835f1701 0x14925c0c8fd11e6 0x8225ccc7710f7a) (w 0x1ccc4be4bfd83b6 0x304624784ae980b 0xaa4518835d0495 0x121c0c58bcf056a)) (q (w 0x250c0444a3191e6 0x2d4059834504b2 0x1d414d837b06fa 0x1ca40748a311022) (w 0x23c42c185210ee2 0x15342a98549113e 0x23f45d488b7023e 0x47c0748a308113)))) (q (q (q (w 0x1d44a1c8110e53 0x2f2c1764a31918e 0x2f2e14d813301d6 0xecc04985450879) (w 0x7d444688a10c26 0x19d42f085e50c5e 0x17b447583d309d6 0x1a3c0748a031796)) (q (w 0x250c47e811f0592 0x224518858f08c6 0x28d2044c8c70a92 0x265435f4943851e) (w 0x2042518c2a9132b 0x28c24a1c0751286 0x2e9c5b38613056a 0xd043948a030316))) (q (q (w 0x1ca603a881111e6 0x2044243894306f5 0x23f428e872900ea 0x2e0447f80890b16) (w 0x1447088c710fa 0x76c0d582048113 0xd140868309171a 0xdf409883410686)) (q (w 0x20bc16a8b6f06f6 0x1ca6164868f11e2 0x13612c804d0159 0x23fc47080890e51) (w 0x1443e88c71702 0x1bcc1a78b488113 0xa9c1a78b38815b 0x16d2394c6f30566)))))) (q (q (q (q (q (w 0x1fa431449438b42 0xaf40c8838a9463 0x121c0c88bcc946b 0x231a59cc6ff057a) (w 0x2260448005147a 0x28f62778499180d 0x31a5b3c6210d99 0x92a0b0c0cd02c2)) (q (w 0x1aa42f285e1050e 0x1b0435e86150cde 0x2e06317888c96df 0x22325e5c3d307e5) (w 0x1b025e6c46d08f2 0x22c0644c0796fe 0x30564d1888c9827 0x3a415e8487179d))) (q (q (w 0x6140c1887d1022 0x14463808902fe 0x11d40c580c4800b 0x1aa435d40898142) (w 0x307e221858a979f 0x1aea613c6310bcd 0x30ae1258c298c2a 0x1e82624c01b0ed1)) (q (w 0x1e92625c5530a9a 0x1b4a629c5530a9a 0xf3c2f34c5d8c42 0x14742c74c618c5e) (w 0x123e2478b7098cf 0x2dc647d801d1759 0x130a5d6c67509d5 0x1cea634c49909e2)))) (q (q (q (w 0x2542635c5730af2 0x1b944b24c6d823e 0x1e3e159878e98df 0x31c627586750bc9) (w 0x2fb61e683d517d9 0x24c2639c2a90191 0xecc1fa49318932 0xf342bc84e098eb)) (q (w 0x26741e083f098ef 0x31e61878004933b 0xfaa2d3c6030b4d 0xfaa63dc3f3006e) (w 0x4042624c7d8782 0x2b3656682e898ff 0x13dc3408c790d31 0x2e8c6374c79800a))) (q (q (w 0x31b61648c6c9747 0x249a640c6330c3d 0x322641c6130a7e 0x2bd2642c2a9013e) (w 0x41c1744af586c6 0x31e663c88c8990f 0x2b02644c09b0185 0x1463c8c8b8dee)) (q (w 0x27be33e89ee800b 0xdea63cc66b0985 0x2f544414c8d9872 0x3116622858c991f) (w 0x163a648c0550791 0x11042e94c1f983e 0x1f82622cc45088a 0x32c066809b0116))))) (q (q (q (q (w 0x1e403f87e09927 0x32563158b2280ff 0xdf264bc7e30c55 0x15c42704c998532) (w 0x327608b87d29937 0x12da5cbc687172d 0x1ac264fc3a901ea 0x13f434d46b18662)) (q (w 0x14f437e86bc8d37 0x15b4235859a9943 0x5d414480a69947 0x11541ef40a782ee) (w 0x32961e98ad68513 0x1ae2653c6891539 0x14d42644ca98dfa 0x32b630686b89957))) (q (q (w 0x1a3458a4caf8d4e 0x1a143168728962b 0x2c1e02d8b068e53 0x1f42658c60f0cad) (w 0x177c0fb4cb3802e 0x28da2efc067050e 0x6c6594cb58dfe 0x1bfc41b4cb3803a)) (q (w 0x32e623183ee996f 0x32ee385878d0759 0x131a65ec08d0199 0x7342e04cbf8936) (w 0x19fc34a4cc18c22 0x17841f185e29987 0x331e2d285c0998b 0x2c7a664c6ed0d29)))) (q (q (q (w 0x46c3e84b1f8516 0x3f43e84ccb822a 0x333e30686be999b 0x24f2668c06303ed) (w 0x95c5fa4cd38a86 0xf4c1f54cd58b6a 0x12642604cd789ee 0x336e27b869899b3)) (q (w 0x63466ec35b0711 0x3386153838699bf 0x338e27c83b50981 0x5ea672c5350d81) (w 0x26da673c2ff00c2 0x40c58e419d833a 0x2c760818ccc936f 0x58e0b1816b029d))) (q (q (w 0x166e27984830b35 0x142e282850b0965 0xe544d8812509b1 0x12d2666c393072e) (w 0xe4c1cb8ce981ee 0x228c37f8af299d7 0x214c1c983970616 0xcbc4cf4af399d6)) (q (w 0x166a197c38f0712 0x1c1c0cd859b8ad2 0x33be2d2867a99db 0x33c6260803f0985) (w 0xbbc17482cd0ed1 0x279444542cd898e 0x33d631a86de99e7 0x33de24184f30b25))))))) (q (q (q (q (q (q (w 0x33e608283b70991 0x16623d4c23f0f51 0x33f637e8cfb8912 0x1efa67fc4830b29) (w 0xf3c2f047bf8d0a 0x340e2f885b49a03 0x2792586c6851619 0x2e4a682c397072a)) (q (w 0xe5426c4d078d16 0x15ac36f4d09872e 0x6bc6814d0b8c66 0x74a681c3990726) (w 0x1a2c4af4d0d84ce 0xcbe19782ee92bf 0x1312687c5bd098d 0x15bc36f4d11876a))) (q (q (w 0x18cc2be86de9a27 0x31f663d8c7c9a2b 0x2c6c24184f30c26 0x34663788ad89a2f) (w 0x139268dcceb1105 0x1a4a68ec68109e2 0xa6c1bd4d1f8cfe 0x138403284e49a43)) (q (w 0x11f4238801a9a47 0x4741ed84e29a4b 0x12642788d229a4f 0xaec1124d298d02) (w 0x279e34089e69a57 0x1a0427a87030d25 0x34be2a485929a5b 0x2e92698c3b50b7d)))) (q (q (q (w 0x220a699c49909de 0x11b41fa4d3595e6 0x34e630389049a6f 0x34ee2b484f312d5) (w 0x323a69ec4770b29 0x166269fc51d0a6e 0xae432b4d418906 0x351603a81329a87)) (q (w 0x13225f2cbe50985 0x12742614d47876a 0x2f3e3068bce9a93 0x16526a5c5a50b85) (w 0x1c0435e4d4d8ada 0x348e691839c9a9f 0x10c426086710d71 0xf4c2f3442d885a))) (q (q (w 0x16526a8c68b0863 0x146a6a9c53b031e 0x23c0664d558a56 0x1a9458240cd8902) (w 0x356623686549aaf 0x356e32b84530c9d 0x16fa62dc6e718b5 0x27542c74d5d8b4a)) (q (w 0xed41f549d58266 0x17126afc3cd08da 0x18dc3274d61834e 0xe4c2f585b09ac7) (w 0xed466c4d658732 0x28ce24f8a3299b3 0x16fa6b3c49f09c9 0x343633a85c31a1a))))) (q (q (q (q (w 0x35a644c835f1001 0x25ea6b5c6110b89 0x1a3c1844d6d8dfa 0x199444382c11adf) (w 0xd0436586c709aa 0x35c61cc8397072a 0x1a9430686e70d71 0x35d613b862a9ae7)) (q (w 0x1a94545c6891515 0x228c45385490c42 0xe544f284d50ba6 0x25326bbc399072e) (w 0x2cbc453810d03b6 0xe5c1ca89e509b2 0x7b441c4d798bd6 0x35ee2f585f11126))) (q (q (w 0xc126bec5350981 0x19dc1824d7f83da 0x306e3448c1a9b03 0x2b6a6c1c51d0d7d) (w 0x9940e94adb8ad6 0xf5c16883909b0b 0x84444a81c90612 0x16fc1338d690636)) (q (w 0x35a634485a50b86 0xc8c19d826d0f51 0xb3c33282dd0496 0x20741cb88990582) (w 0x1ea62018399112e 0x263c18482110635 0x16fc0d382670f52 0x1a2416a836b0b86)))) (q (q (q (w 0x76c2ed47a9914e 0x19dc37183090c42 0x1a241cc83950cde 0x35a444987a91b0f) (w 0x279445383b506ce 0x152408682d506d6 0xe541cb84d909aa 0x18442e047a9910e)) (q (w 0x362627c888a9ad3 0x33ac44186910f52 0xd9c4c883088f53 0x13e444589e5114e) (w 0x33ac441868d03da 0xe541cb84d9021a 0xde24c8cd031072 0xb7c33281230652))) (q (q (w 0x1d3c3ac83390586 0x16d413b81b503c2 0x224c2f58b2f0ba6 0x1ea44478d031322) (w 0x20741cb839509b2 0xe641c9800d112e 0x2a2c4534329910e 0x18842a4869d0d8a)) (q (w 0xde41908c228d8b 0x4444b881d184a 0xdec6b883488f53 0x1d4c3c281e1052a) (w 0x1ea4118875f0eda 0x9dc0ed8011001a 0x12d427c8882801b 0x340c281231116)))))) (q (q (q (q (q (w 0x174c2eb86c50cca 0xe641c98397072a 0x3624441400d821a 0x3ac45384b50aa2) (w 0xc340e389ff12a2 0x17bc2f58839111e 0x136426a810d001a 0x221c1c98397072a)) (q (w 0x3619488530592 0x4634483670611 0xa6c0ab808d0ffd 0x3ac091837b1a7e) (w 0x13e444189b1031e 0x20e4682824b1116 0xc341a0836306ba 0xe4c44c83050612))) (q (q (w 0xca442982c9110e 0x43400688930d1a 0xe44048824a8d8b 0x5440ab813b027a) (w 0x26c40c780eb1a7e 0xe4c44c88830a02 0x33ca048c8870d22 0x7cc0fa809109f2)) (q (w 0x221c1cb83950d8a 0xcda362c00d1126 0x28b41c881438286 0x276c0e681d10496) (w 0xd9c16488990b4a 0x2a2e5c185b49323 0x2e7c4c8888f0be2 0x7cc0fa88390122)))) (q (q (q (w 0xd9c4c78011061a 0xe4c08686c5114e 0xca442982c90732 0xe5426c800d1126) (w 0x13bc006c887072e 0xc340e389fe8123 0x83403a87fe8653 0x1ea432882950552)) (q (w 0x16fc332824b07ce 0x1afc337869d0d52 0x14741cc88990c1a 0x7340d38185191e) (w 0x13cc44588a305da 0x3ac00683291072 0xb241cb8393096a 0x2444418ceb10a6))) (q (q (w 0x175c2e981dd0c42 0xe5419488390bde 0x3ac67588530732 0x2444418393096a) (w 0x17ac54546c5872e 0x214c1cc86c5111e 0xe4c25a80eb19d6 0x1b160488883072e)) (q (w 0x214c3d4c3991515 0xe4c25a80eb19d6 0x26460488883072e 0x20e44ffc30d139d) (w 0x33ac42989910be2 0xe5c1c984b501d6 0x50a4c8c0911106 0x74412583910d52))))) (q (q (q (q (w 0x273c5f582f3039a 0x17940f981f51146 0x264444785a507a6 0x12d407586c51126) (w 0x220c67588530592 0x2264006868f0122 0x224a006c393072e 0x2b2048c5a51b0e)) (q (w 0x22644ed85bf04ce 0xd4c0488689076a 0x27940868549114e 0x221c44584d909aa) (w 0xe5c1ca84ef09f2 0x21ac69a800d10d6 0xe4c2da4091801a 0x2e7c17441438732))) (q (q (w 0x35ec41c89d100fa 0xe4618582c90be2 0xe440a181a7149d 0x2bcc441888f0616) (w 0x4344a788a68287 0x35e426c89e51126 0x13bc27c88871116 0x214c68188390622)) (q (w 0x223c57988830286 0xe54006886b0122 0x11c4640400d872e 0x1f62048c6f10812) (w 0x22d400d8017003a 0x28b41b08b608287 0xad4154824b0723 0x253e14f89748d8b)))) (q (q (q (w 0xf7a4bac68d0601 0xfac1fa845700ba 0x274634285e09323 0x2a2e2148505080d) (w 0x2842579c68b17e1 0x1a142f34a118d1a 0x1040e945e78c5a 0x2e0e37b897a96c3)) (q (w 0x174c2eb827703c1 0x2fc62d28894973f 0x163259bc46f166d 0x1bfc3604c23824e) (w 0x3c407c871a9903 0x296e06e8a5a991f 0xb7a653c35f194d 0x127c64d48899112))) (q (q (w 0x14cc4b14c9b8d0e 0x33ce22083ca92c7 0x243a69ac6ed1065 0xca44134d3f8aa2) (w 0x35c62f785eb102e 0x1afa6bcccdb1045 0x20c45278267142e 0x206c0c2858b0a3a)) (q (w 0xd041ae83530496 0x34fc0868a771642 0xc3c341882d1042 0x1a0c6bc8a5f0aa2) (w 0x3743e34a17861e 0x46c3e34d7985d2 0x361e08187c69af7 0x34d26c4c0dd0236)))))))) (q (q (q (q (q (q (q (w 0x13fc34b4a17942e 0x34d61878ae48d2f 0x34d44128a171581 0xbae08482ea942f) (w 0x24c24c1c1211305 0x2b346bc493189de 0x35e608f83049a6b 0x822598c51d1661)) (q (w 0x1fdc0cf81a100ea 0x362e4168701033a 0xc140f580fd1b0d 0x89a6c6c30d0592) (w 0x35ee6bd81c50066 0xbe606e830d05f2 0xbe418080631b0d 0xc341648d8d01ba))) (q (q (w 0x37417e8d7a85f3 0x293a17ec2f9061a 0xd8c17f4d7b861a 0x1f1a6c6c1e51b0f) (w 0xbfc19b81eb01be 0x6fc6c6824b06ba 0x199c17e8d7b007a 0xc34164882d05f2)) (q (w 0x2bc43fb42f993fe 0x7cc57342fd8c42 0x2bd63468af495cf 0x36245904d8d8592) (w 0xa3c17e4b21939e 0x4bc5b285d500ea 0x3ac0d281a1021a 0x363441485ef139e)))) (q (q (q (w 0x285c41782f9102e 0xc9c3fb42fd9b0e 0x1d46c3c3a30786 0x82425a85d700d6) (w 0x6940cf81a1091a 0x4043e34d898bde 0x7c46c488210212 0x2c84347882305fa)) (q (w 0x273c0758d8d1052 0xbe440b8a17105e 0xa6c0358d8685fb 0x2d9410484b50bae) (w 0x17bc0838821091a 0x205c0d2819f0342 0x3ac185881b05f2 0x1f1e50b882f05fa))) (q (q (w 0x194441386070b65 0x1fdc318848715ce 0x67c5b2828f0536 0x2b9a590c68d034a) (w 0x2c842f888270c62 0x1f1c590c8290d1a 0xbe440b8a17105e 0x1f1e17e830b1036)) (q (w 0x209c6c3c3d31621 0x7cc2184d898be2 0x10c631888230d1e 0x18ac1e4879b0fc9) (w 0x1b0c2eb85d50892 0x8d40d2800b0342 0x205c50b882f0bde 0x18341e0400b85f2))))) (q (q (q (q (w 0x13cc01f84350e12 0x19541f983ef09de 0x18843fb84870ca2 0xa3c14d806b0786) (w 0x2d9410485d70baa 0x206c0d2819f0342 0xc2c005882f0bde 0x208c17c8817142e)) (q (w 0xbf43e384311052 0x10c630688308017 0x19443038c3d104e 0xa6c31087f7090e) (w 0x6845b285d5051e 0x35c43e3c1a5033e 0x206c00582f9102e 0x285c41782fd0616))) (q (q (w 0xbf4185881b1642 0xbe440b8a17105e 0x128450f801c8017 0x17042df87690762) (w 0x47c27542fd8c1a 0xbf44184a1f8a92 0xf4c0fa85e10c5e 0x1694346882d1b12)) (q (w 0x17bc41485f1104e 0x35c66c184ae9643 0x92c41086a9091a 0x16fc0e683a3076a) (w 0x208c418860d0b82 0x2c164882d1642 0x20a42f888270b4a 0x20bc17c88170bde)))) (q (q (q (w 0x46c69a482f942e 0x135a590c30b0592 0x1bf4418496192c2 0x25842a888251b13) (w 0x195c310862d1066 0x1f1c41484870ca2 0xa3c0868b211036 0x82403a87f716ca)) (q (w 0x205c417819f0342 0x2cc42c54b2185f2 0x1c242a881850d9a 0x20cc3108657104a) (w 0x1fdc24386510c5a 0x67c0d0820900ea 0x1f1c4148b65051e 0xbe440b882f1036))) (q (q (w 0x121c32b8d89142e 0x1d43fb8b65051e 0x20bc0cf81a10412 0x20c23e3c2f9102e) (w 0xd0454a4b319b16 0x1fdc5b2828f0da2 0x67c0d0820900ea 0xc2c17c8817105e)) (q (w 0x1afa54acb351066 0x135c418812716fe 0x154454a869d0cb6 0x2cd44198b31104a) (w 0x82459087c70616 0x205c417819f0342 0x32e42c647c785f2 0x181c2188bc4952b)))))) (q (q (q (q (q (w 0x11a43da87e88863 0x107c36680fb0c52 0x15440c2858d0b16 0x20bc21887c69643) (w 0x2cc62d28b968f8f 0x34d2218c82f0861 0x92c1a585af0242 0x7d417e87088697)) (q (w 0x2e5c3178b1109e6 0x1a3c1e985a51796 0xbf42ea882885fb 0x121c32b86510c42) (w 0xa3c0d2882d0342 0x2df40e6834a85fb 0xb2441682fd0616 0x1a3c417800b142e))) (q (q (w 0x121427983f48017 0x142da88250746 0x208c218800b104e 0x1ac03a87f70f8e) (w 0x67c0d08b650412 0x20bc17c8817034a 0x68630989648017 0x344217cc1cd14f1)) (q (w 0x2a7217ec49909de 0x2e4a1a5c62d0d0a 0x1a1436e44318b4a 0x7a60f48c268f8f) (w 0x35623fbc3b5098d 0xf5c2f248178c66 0x13f44f7482783de 0x20b616783009053)))) (q (q (q (w 0x20be34183150d31 0x285e0058a8f1031 0xf02549c51d1525 0x55c01d8437199e) (w 0x129c1d184af0a3a 0x67c0d182e08077 0x1af221bc00b1032 0x19c42634b118a86)) (q (w 0x2b260758ac896cb 0x16725c9c2a115a1 0x1a7c3324bc588a2 0x309e0d281a30926) (w 0x288a65cc41f0a49 0x13e459f4d358aa2 0x20c450b88210916 0x1a7437e8b109ab3))) (q (q (w 0x20840d28d590cca 0x68c0758831142e 0xd8c0bd41a5886e 0x209204ec09d1ab3) (w 0x362669a81a5834a 0x362e24184f90b39 0x14d43808d8d832a 0x363e4188a171042)) (q (w 0x135c3c183471221 0x162c19e81230eee 0x20942a8843705ba 0x68c6c4881b1b1e) (w 0x8ec11a822f033e 0x272a40dc00b1032 0x32e42c68123068e 0x1ddc3bf87830f86))))) (q (q (q (q (w 0x8ec11a822f067a 0x2792117c551142e 0x8d607d84410cb6 0x32e420f87bd0ee2) (w 0xb7411781850b1a 0x68c2a88437184e 0x285c415881d033e 0x67e40d800b1032)) (q (w 0x6920d1c68d15cd 0xb3c57d419f833e 0x8be231858c834b 0x8ee35285430951) (w 0x285c410819f1066 0x2bb44b0419f9062 0xc04086867709b6 0x12a62a8868d05fe))) (q (q (w 0x255a3c1c18506f9 0x114c31f481b8b4a 0x208240ec64f0cae 0x20642a18825951e) (w 0x11f432b482b8016 0x13b459f48338c26 0xc441c749578932 0x13bc4124a8f8572)) (q (w 0x2c40c819f1046 0x20c441584c28017 0x208424c843701d6 0x2c0cf8823142e) (w 0x67e1cc87a68017 0x347221bc3990b45 0x1b9c1a545a38932 0x1e9e2778cd88697)))) (q (q (q (w 0x242a40cc6ff1345 0x17ac5974821861a 0x20962f58b229047 0x30ca415c5eb17cd) (w 0x19fc6624831857a 0x285e33f8cda9217 0x260a216c42f0859 0x1b9c6ab49838d1e)) (q (w 0x2bb62778d5e95cf 0x2212545c5f71515 0x17ac61e488589f2 0x2e8e3528ba297cf) (w 0x28da048c4130121 0x1a245fc4c278616 0x676380819c97f3 0x324a619c1811a41))) (q (q (w 0x1bf468b4c938316 0x2e8e3728ba2998b 0x2672507c41f141d 0x236a66cc3f1007e) (w 0x204268bc5ef0be2 0x1fe268ec84b010a 0x22826abcb1d00f6 0x101a6afc84b00fa)) (q (w 0x28226c4c51f0a42 0x14f44bd4a098b42 0xa743388d0e9b1f 0x41c2a186bd0d82) (w 0x312600e8c489a1f 0x86c1f386550c6e 0x92c020843503aa 0x99c26184c705d2))))))) (q (q (q (q (q (q (w 0x19c433986a90d4e 0x1af414e86c10c0a 0x28226c8c543020e 0x6dc1704d938bd6) (w 0x77c03782089b2b 0x32ee0058cba9b2f 0x33ea6ccc6e913e1 0xc5434a4d9b8de2)) (q (w 0xad432b4d9d8d06 0x1ae26d0c6151b3f 0x14c435e4da39766 0x17026d3c6a71b4b) (w 0x1b026d4cb050cde 0x12142ce4dab886a 0x30663448c189b5b 0x1f1e35286eb0f8d))) (q (q (w 0x19ea4a0c8df1281 0x36c63528daf8d12 0x164a6d9c6150d81 0x7826dac48309f2) (w 0x3446054db78092 0x36e600581330262 0x213a6ddc10f09ad 0xf144fa4dbd8be2)) (q (w 0x2c48784d5021e 0x1dcc3e4855a93eb 0x37061f084c29b7f 0x370e343849f09d5) (w 0x26aa6e2c24f0379 0x95c3054dc78c62 0x197c12bc5b50b62 0x5c00e801e9b93)))) (q (q (q (w 0x165a6e5c80f0036 0x1b944f84bc5978a 0x373e29e86be9b9b 0x374623e853b0b31) (w 0x374e1a9831105fd 0x2bf26eac4ed1af9 0x20ea57ec31103da 0x60464c4dd781ee)) (q (w 0x1a2c1e98ad49933 0x1a7c2aa86cc95ab 0x376e3cf83ca9bb3 0x2c2aa855712f9) (w 0x245616189149bbb 0x377e23f8473002d 0x131a6f0c6e91831 0x107c2c54de38cea))) (q (q (w 0x2c524441f8b1a 0x2b860058ae09493 0x22724fbc00b13ed 0x2c385489d8016) (w 0x4e00580128e17 0x2d3a387c00b0e1d 0x2c38d4b4f8016 0x1c4600587108e37)) (q (w 0x1d8238bc00b0e2d 0x2c3b147618016 0x1d76005875c8ec7 0x1d6238ac00b0e29) (w 0x2c11f47598016 0x30fe0058c3e847f 0x30125b4c00b16d1 0x2c4be4c058016))))) (q (q (q (q (w 0x30960058c2492fb 0x2ffa5e1c00b1785 0x2c5c64bff8016 0x318e0058c62971b) (w 0x1d32397c00b0e5d 0x2c605474d8016 0x1d9600587649817 0x323a444c00b1111)) (q (w 0x6c3e8400b8016 0x379607f87d0991f 0x1f026f3c6f71b39 0x1d826f4ccb90eea) (w 0xa644be4deb8e2e 0x16944c94ded9806 0xf4c17a89aa9bdf 0x31a6f8ca1715e6))) (q (q (w 0x1854132865108be 0x16cc212860a818f 0x37ce0d785a11412 0x199c33981e50609) (w 0x92a6fac6bf132a 0x19cc354830503ca 0x97c3284df78cce 0x1c2c38f4df984ce)) (q (w 0x1c5c3a4471f80ee 0x1d440f04dfb8376 0x19f46e64dfd8eba 0x37fe2ab86d29b9b) (w 0x162a700c4f7105d 0x1fca701c54b0a3e 0x234c00e80170036 0x184c23c864c9c0b)))) (q (q (q (w 0x382608c84e49c0f 0x195a705c4a10d1e 0x57c0ab4e0d8c1a 0x10cc6d5415f82aa) (w 0x383e0d782e09b57 0x384611480350445 0x55a709c6730d71 0x73c2e24e1584d2)) (q (w 0x2fa611f8be8839f 0x1e9270bc1b505b9 0x18a270cc54f0a96 0x79450d4e1b84e6) (w 0x1a0c17f83031437 0x286c44d4e1d862a 0xd7c3714a1b85fe 0x35fe3468d7e9c3f))) (q (q (w 0x131a175c30d05d5 0x6bc38941098212 0x1804241864c9c43 0x1a346f74e238bfe) (w 0x147436088f69bdf 0x17fc6984e258bfe 0x1a344c94d318c06 0x19ec070878a9327)) (q (w 0x180c3028acd05d2 0x1e943cd83ca9c4f 0x38ae0d789409c53 0x381471281830b1d) (w 0x180432684631c46 0x104c15e8dcb0bfe 0x23da206c40d082e 0x10362068e238dfe)))))) (q (q (q (q (q (w 0xc02712c0f7025d 0x1a0466d4e2d83b6 0xc04668830299b7 0x16bc66883009c5f) (w 0x1a1436d4cd18592 0x376e38d8dda9c63 0x2fca719c4950e5d 0xf0c5444bf38ec6)) (q (w 0x1a342f48a898612 0x38d648288f68bd3 0x38de2e08b610b7d 0x38e630185ff048a) (w 0x234c38184890c99 0x180c2ff86011216 0x1814245867a9c77 0xf4c4624e3d8c06))) (q (q (w 0x180c34685e09c7f 0x1bf447b4e418c02 0x1804721c4890c9a 0x91c12282bf0bfe) (w 0xd145904e45881a 0x15444f2865b1222 0x23ec1e983c3118a 0x391446980a90b8e)) (q (w 0x103443d8245057e 0x18145464e45848e 0xb2471e4a8d8c02 0x37c1ce4e3d90c6) (w 0x3914720403f807e 0x81c0d78e3c9c8b 0x22d469888df0be2 0x23cc54684d5091a)))) (q (q (q (w 0x178c0ed83c31c76 0x38fc30086030d0a 0x21241478e411c8a 0x91c2068245057e) (w 0x237c4b485c0951b 0x180c2ff8249048e 0x180c30089928493 0x264e0c2837a92d3)) (q (w 0x33c26eac4991ba9 0x2a3271dc5350932 0x147469a496992d2 0x373c35f88d3151b) (w 0x23142ff860511ee 0x38f6206887b0d1e 0x38d257fcaff098d 0x12ba71ac5ff0c0a))) (q (q (w 0x1a2447d4e3f8a3a 0x14745294e3d9c7a 0x22d42df86bf0746 0x17fc3028e3511ee) (w 0x3dc45a4a538c06 0x20ac5a74e419c6a 0x12cc0c2812d188a 0x17d41d483a51c82)) (q (w 0x23a42d085eb1132 0x147471a88b512d2 0x23dc6e788d30d7e 0x103443d86050bfe) (w 0x16d416d84b69b9f 0x181435f851d1b9e 0x237c2d085eb0bfe 0x22d447b896911d2))))) (q (q (q (q (w 0x1bf43604dcf9c6a 0xc22722c53d1c83 0x373a723c10d0682 0x13cc2724a5394a6) (w 0x23da724c6791b9f 0x1e0a722c5ff1c8a 0xa3c72288d314a6 0x1e2a529c40d10f6)) (q (w 0xb241804e4b838a 0x12ec25e83f09c9b 0x19ec10e80e515be 0x27fc52783051c4e) (w 0x180c302830d0592 0x12f652988631c7a 0x389e12a825b0b65 0xb244c18e4b044d))) (q (q (w 0xb241828119061a 0x294c4318e3d061a 0xb246bc4e4b897a 0x218c25e8e4b0442) (w 0x237a110ce3d14a6 0xc1a25ec5eb1a62 0x3941824d79830a 0x23ca072c6830592)) (q (w 0x1d8a71ec22109fe 0xbfa725c3390676 0x3dc096810d132e 0x61427b80e510c6) (w 0x103443d88d3051e 0x23cc71e8315116a 0x88447984fd0442 0x39611088f3105e)))) (q (q (q (w 0x27da110c6f711ed 0x19324cbc2c3058a 0x8843264e3d890e 0xafc2ff8601090e) (w 0x394123840d048a 0x394608f84e29c9f 0x17fc3008e4311a5 0x3941238245057e)) (q (w 0x12544fb4e43881a 0x22642fa89e51046 0x26c08d80689ca7 0x18943ae4e5580f6) (w 0x33c4fb87111646 0xf0c72a83c70f16 0x16d40d581b11ca6 0x34c41db88df0b42))) (q (q (w 0x91415f88990bea 0x17bc2a88733048e 0x3944b488e91092 0x21ec7218e4f11e6) (w 0xea729c3a3081a 0x12344d880eb0316 0x18141d18e53116a 0xafc243864d0e12)) (q (w 0x18042ff8247048a 0x393c07286c30b02 0x27e201dc40d1c86 0x1e2c69a849d14b6) (w 0x2e406080810a02 0x121c1f78e5507d6 0x15fc1238245057e 0x160420b84130d86)))))))))) (q (q (q (q (w 0x21ec7218e4f01ca 0xee462803b081a 0x26c488834113f5 0xf0c1ef806513ca) (w 0x23142bf85510076 0x91415f84170826 0x25a407286c3048e 0xee7218581081a)) (q (w 0x2e617f82c90635 0xdec1a0811f1ade 0x394147803b030a 0x390c206887b1c9e) (w 0x30608683088077 0x23da209c25506f9 0x1804243864d0dce 0xafc01d88fb0bfe))) (q (q (w 0x91c122840d01ca 0x3963a2875c8077 0x105e344836715b1 0x17022bfc17f06f5) (w 0xec30185ff041e 0x1e2e2b484e08c0b 0x234a4fcc20f0b89 0x27b42e049fb9c8a)) (q (w 0x180c2ff82491092 0x16a401d81db051e 0x27b43028e3893db 0x17bc302884893db) (w 0x18164b488e913da 0x83c5298d7b10c5 0x61443d49ed8076 0x1b2c2c54a53881a)))) (q (w 0x1d8c3f58d890c56 0xdf41bd8279063e 0x212410381ab14a6 0xa3c44c85f513da) (w 0x2c8c2248e35116a 0x21ec4fd85eb1046 0x23a430288df081a 0xee01d81db12d2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(5,15089819494550180372486),(6,14563614787),(7,9150521906049252991096),(8,140199679279254),(9,1805979735667294212),(11,1053962173398220933),(13,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(29,15772033145),(31,896324638145159302),(38,151043193563002863555249766407),(43,141304223744064),(63,7084310912915574169664),(68,113809185407112),(72,1148556458747240655),(78,8191142586632828493959),(83,67102983767830900373586054),(86,9408947491757964665004),(92,74960485221613660066332822),(96,1107989973884518423),(99,626460531658767154985043107976),(102,923334691372802184),(106,140202632290485),(109,120960709206164),(114,1319612968828518444),(116,14429888659),(125,572024229395554336),(132,8117526774614708363397),(156,140204712845502),(160,1126021967399051411),(161,981901280825409620),(175,122610311659660),(176,7674638251220450508936),(177,1004423673317326988),(206,9335106467317849456785),(207,224307217989731),(208,140754603188429),(209,130857387729071),(210,16778772667),(220,10773132750418941878276),(221,10773348923201055662084),(222,10773348927599370608644),(231,1062975419295572101),(240,1324083581899038726),(241,1324114368627269638),(244,1108012515215138985),(255,17114833069),(267,7121298989301028356233),(272,17249018091),(279,114905475432480),(282,4685909891720273322016),(285,17114833109),(287,1806001728584532012),(289,1026923531727184040),(292,129204764352612),(299,13429698115553714602052),(305,9445872505102641012910),(309,1062946280693858449),(319,68009752131199995640807559),(320,579425762190514891892708401302),(324,1035950524204638342),(331,58830852235300),(334,9445872497403442266260),(344,1053948428160475281),(355,1842004136921817106),(358,66498779337637093843304582),(373,959366238378991749),(380,1139536614974202029),(382,125908511531156),(383,104465954029718),(387,46732801212438),(403,108864805675144),(404,125906229469332),(407,633896029395834130854936010900),(409,1108009767241474203),(410,292766963879641105),(421,140204712976574),(422,128655814025388),(423,1148546560793501868),(431,140203437580460),(434,9445881522749001547951),(454,9445602264933326987424),(456,1148520721464803500),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(469,121510397911126),(470,1459221259950268420),(480,1026937276964839556),(484,1468220762757849094),(485,1468229558850871302),(495,1035945575865442438),(497,1121523314164293729),(508,17248010304),(515,15053020595190753755202),(517,112709740839044),(518,15772164273),(519,113809252466820),(521,292760367078350880),(522,120406322233476),(523,140754603163873),(524,12953395335),(527,53332622811168),(534,9445872495206566863053),(536,1108016365720871127),(539,213861857525859),(550,932341890627543180),(583,53332421550148),(587,1108003718585270438),(594,981902380739747986),(596,69822476674246443893792855),(597,118210252128422),(600,414379000178704404),(606,1058463018541457511),(625,999917878962077846),(628,123709488226454),(645,52232909922324),(686,981902380337037398),(703,88515048620080),(717,140752589611168),(721,1121518367436087446),(723,15436906723),(727,1107991623957389462),(750,141303956013140),(751,131404995559591),(755,140203236311206),(756,589329282504707858800415850583),(772,200118431940684),(773,200118431744044),(783,77380550686334786272362700),(788,1648378493358686254),(789,1648386740299874350),(799,1144045712428351662),(809,549493036112388155),(843,1153058410315129016),(845,140754200207544),(849,1837537925454839866),(856,1144052860663316671),(866,1148546559988080785),(879,1153061708313116862),(880,125355601207437),(887,141303955308608),(901,1751936540138848260),(902,46732801212424),(903,1769950938648330244),(904,1787965337157812228),(905,414377898519330836),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,7748447747163028619411),(911,19948751844240868136501252),(913,3252489),(914,3318025),(915,3350793),(916,1148546563343655089),(918,3350799),(919,25389877416323669033009156),(920,76774722528260949912895504),(921,69825297129531),(923,1067481767030931621),(924,14295670948),(925,981897982156210240),(927,3350811),(928,3350817),(930,3252517),(931,3285285),(933,3350821),(934,25389877416324768745963524),(936,3252519),(937,3285287),(939,3350823),(940,1769972931565568044),(941,1787960941393371154),(942,1783483730447679532),(943,1801471740275482642),(944,1819512527466643500),(945,1842030525603495980),(946,4021732513529488326700),(947,8523702366),(948,108312969494662),(949,1751932144374407186),(950,1769946542883889170),(951,1819486138784964626),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(956,9408843900169905340502),(960,3350845),(961,53330676514864),(964,3350847),(965,9076811512942943682758),(967,128655813984433),(968,3252549),(969,3837377684776262672452),(970,3318085),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,14499546213186808733714),(978,14610298737421724516418),(979,125908847091925),(980,6678387944609091715139),(981,69826370846779),(985,3285329),(986,3318097),(987,140204712902871),(988,1153061707843354814),(989,3219805),(991,1148555359436914878),(993,3318109),(995,9408979015306088816830),(998,80273342496875),(1000,756685010740740136),(1001,1026900988382969956),(1004,954843394345042004),(1008,864771401797632064),(1011,138548264091780),(1014,1143994578694602878),(1015,963850593599782998),(1016,1035908187637710950),(1017,1008886589873487968),(1018,810728206269186100),(1019,1031445275242807444),(1024,8634116662475946819734),(1035,140754602811568),(1036,16980222145),(1037,127008962699433),(1038,9445877009802451091630),(1039,54429382639636),(1040,99517144924293),(1041,544992186539229222),(1042,544996034964398118),(1043,1108012517094137991),(1044,17114800341),(1045,544992186538844167),(1046,1107989974488645798),(1047,16711876777),(1048,17114341521),(1049,1153060607928934576),(1053,3984965149811403989012),(1066,3984965149812410720297),(1078,3837377668281373466665),(1090,1139534415078260870),(1092,2150098844208105591415719610859524),(1094,1117012568181407864),(1096,127008761233574),(1098,127008761233577),(1101,9408893421071692562582),(1102,17282012711237326575327518455906025508),(1104,1116972980930379896),(1106,7785354754355667026052),(1108,9445746397716005191887),(1153,463924093772251215),(1154,139105000063189),(1155,101167217877125),(1156,1107989974287294614),(1157,1121527164602957921),(1158,101167217844357),(1159,51682885672982),(1160,69825297276990),(1161,108313439240333),(1162,46733271195701),(1163,1148536666665402575),(1164,112713163554964),(1165,130857387319462),(1166,1153061708313116883),(1167,1013432525396541492),(1168,51682885394454),(1169,120960977207444),(1170,1130524467246309524),(1171,1153061709319864540),(1172,50583374045204),(1173,99516540936332),(1174,135801833971860),(1175,972894631594459269),(1176,118211795656837),(1177,130304208306228),(1178,130306355789908),(1179,1157564209166024768),(1180,138549270413376),(1181,495453140528439366),(1182,140204712886465),(1183,51682885673030),(1184,1026940575633997924),(1185,468430992873914404),(1186,1153045214564942040),(1187,140754603188444),(1188,1148557009912512728),(1189,7932847631706153353351),(1190,140200081932438),(1191,1053948428160475305),(1192,140200082030742),(1193,139103590695108),(1194,139103590695125),(1195,1139534415213011092),(1196,8338793068526037368872),(1197,968378385838784662),(1198,7084378484502506225728),(1199,1040450275608510614),(1200,572017632124526614),(1201,1013428677710069965),(1202,140754603188460),(1203,140200082055318),(1205,122060287959175),(1206,140204712927452),(1207,1139515171880190106),(1208,8412724170455587283040),(1209,135802035544212),(1210,1040435979876712614),(1211,990910679573176468),(1212,1153027619828342944),(1213,140754468774108),(1214,262470492037476332793191841836),(1215,140203773083820),(1216,1153058408905760952),(1217,968375086901174407),(1218,12349513875),(1219,1153027620231119017),(1220,118210855846020),(1221,1107986675349504063),(1222,140754468946013),(1223,1148522370933604502),(1224,8818579613909079687364),(1225,53330676531248),(1226,9335115479466718380204),(1227,2150190453584401461496005454520324),(1228,1139529467276443796),(1229,9076816019291618558130),(1230,8412688191692588777604),(1231,1053947328648847525),(1232,140754468700365),(1233,17181941965),(1234,118761685926023),(1235,118761551667347),(1236,572010484829126688),(1237,130857387475110),(1238,855785096015585430),(1239,140754468700269),(1240,47834460618772),(1241,1139516820946231456),(1242,69825498669118),(1243,1031425481885761669),(1244,9335052421375286984858),(1245,77380587521269540660576461),(1246,120957017686163),(1247,46733808001044),(1248,140754468946145),(1249,1144045712428294318),(1250,1153052360450875589),(1251,828757450534715528),(1252,1153060606787821737),(1253,572008835561537558),(1254,968375086901149846),(1255,12349513876),(1256,1148548762367180998),(1257,118761551667348),(1258,7969876198701979140116),(1259,9371954918370892693659),(1260,628941247698974383220416757902),(1261,125909249728676),(1262,9076816018191502762162),(1263,118761014722696),(1264,118761551667336),(1265,45633759518740),(1266,572010484829143110),(1267,139104932790487),(1268,274854729019115366590001463342),(1269,21103746043025664075431042373938323519),(1271,17114800344),(1272,9445881522749001547998),(1273,1153052360450629799),(1274,144296839291692997547935750815164783443972),(1275,2150190453584585897409895756611588),(1276,8707894634869595381927),(1278,262473514794756239832709087236),(1279,12148088980),(1280,572010484829167686),(1281,16980336855),(1282,1139536614974398660),(1283,7674768860557446594696),(1284,3837386693623106936873),(1285,17114833116),(1286,81919790981188),(1287,468429892288651341),(1288,1126026915603955899),(1289,129757741858885),(1290,8707894651356564856914),(1291,136904701567160),(1292,3837377660034230853670),(1293,77077654932444201771933846),(1294,12349513861),(1295,1108003719927611487),(1296,896286151345365074),(1297,53332622934081),(1298,50583239802933),(1299,9445804942310728138925),(1300,140753461969069),(1301,140754200223957),(1302,140204578291884),(1303,139100973129906),(1304,1819515279198765102),(1305,1108005919353659542),(1306,140750441922705),(1307,1153050160420815008),(1308,114905475416096),(1309,1153027619224346784),(1310,127008492937429),(1311,53330676187144),(1312,999903583431557270),(1313,22542136033297),(1314,1144051206965936180),(1315,9076816018191838306482),(1316,314473646127153998484904353836),(1317,10133700628),(1318,532369834048249402894339637383),(1319,12349513892),(1320,4021795574921199894577),(1322,105011884277870),(1323,125906430894253),(1324,67623992074260),(1326,17249017982),(1327,136905708183736),(1328,1126021967399051474),(1329,140202498285778),(1330,9194176532),(1331,139103590695076),(1332,382843355278901268),(1333,936845489248239752),(1334,16711590021),(1335,46732801359908),(1336,53332622835777),(1337,6678387954504495153189),(1338,16711590052),(1339,136901949825174),(1340,1139536614974136484),(1341,108307600261140),(1342,139104933036216),(1343,69825297104947),(1344,436895898602676292),(1345,106115221553312),(1346,47834460635158),(1347,50583374045237),(1348,74356280566222827522080855),(1349,15053034108739421585474),(1350,995365343147515969),(1351,140750441750688),(1352,9408965512754617868478),(1353,121509256011858),(1354,7305793433489248075808),(1355,137451705688218),(1356,9999482902),(1357,1121513967375269952),(1358,9445881522749001547966),(1359,572010485164728352),(1360,29139205685253),(1361,572010484829044787),(1362,7674624745369370738828),(1363,8449599696438547349637),(1364,130857723101233),(1365,9371909852130196578344),(1366,1126035161941188755),(1367,945853788350218387),(1368,959382181297438867),(1369,14295416979),(1370,1148553160883421371),(1371,1040437078246555688),(1372,140754200477909),(1373,9076811516241478590614),(1374,113260906021007),(1375,1008885487810977801),(1376,17181909173),(1377,454910295635566633),(1378,140754200477921),(1379,8302025743849005645984),(1380,990910679572062229),(1381,972895731307806868),(1382,101167217918085),(1383,9445872477612233072813),(1384,7674638264415596716168),(1385,74357239914028594649227462),(1386,1040455223679320279),(1387,118761685827731),(1389,9445881522749001441487),(1390,7084378484500895105047),(1391,1107994922089595015),(1392,314470321470415540720478142508),(1393,123709555245192),(1394,16711950520),(1395,17114833125),(1396,9445872500154570481824),(1397,9445746394417134690464),(1398,125908511531215),(1399,1026917481862799460),(1400,1071953480082833553),(1401,127008023158934),(1402,127005942497455),(1403,8707854109071897624645),(1404,5192923326925279062998908862267552),(1405,137451705688242),(1406,1148544911525953705),(1407,544758000333760900843413717028),(1408,101167217582213),(1409,120958829723796),(1410,140754468946149),(1411,1108012517093875847),(1412,8412706189046654959764),(1413,9445881518900173889726),(1414,1153061709118496990),(1415,9408852906269715513494),(1416,140754468946133),(1417,9076626844463137890439),(1418,1040432680938946695),(1419,8191210148874247389329),(1420,936845490254913671),(1421,140753327890608),(1422,815243901531111464),(1423,1108016912322150575),(1424,314473645979557524047927820304),(1425,495453140528439334),(1426,1040435979876737174),(1427,101165136601127),(1428,141302345236544),(1429,8301827554674377588872),(1430,990882638469431429),(1431,468430992873930790),(1432,140203236565207),(1433,9150233644881339097129),(1434,140200686035094),(1435,1071978770998018193),(1436,139103925969041),(1437,123709555261576),(1438,6494006103054195196039),(1439,9335065929974743187604),(1440,15369781453),(1441,1108016365720871110),(1442,106115221471382),(1443,1040455223477338247),(1444,9445881518899099844780),(1445,8634112174270958895206),(1446,68916889114188143675048084),(1447,262468981064678267941168398340),(1448,743151119899574340),(1449,382843355748802580),(1450,9445881522749001416894),(1451,77380587534779237883355304),(1452,752158315597078564),(1453,752191854459879465),(1454,1139523416405262476),(1455,7822234720708013883476),(1456,887308094182588581),(1457,3837107435808439205893),(1458,1130524467044843668),(1459,131400163344478),(1460,3173137230899041058820),(1461,131404458352762),(1462,10805764116),(1463,77380587615851730911854790),(1464,1144034165945630846),(1465,572010485097603104),(1466,50583239319571),(1467,1153061709319692478),(1468,9445881522747390746814),(1469,140754467790941),(1470,12953493668),(1471,121502545199136),(1472,9150661547879103561848),(1473,139104932896988),(1474,571992890025566240),(1475,12147007509),(1476,968380035508904086),(1477,140754468700347),(1478,3910984495093021786156),(1479,140204712845505),(1480,1026918033095172228),(1481,7674633757517434462344),(1482,105563921317904),(1483,140203236540631),(1484,32039965719555534293139522),(1485,468429889805295621),(1486,127008023109777),(1487,88859885128367218314510342),(1488,1139529467276443829),(1489,140204713124045),(1490,1139529467276443853),(1491,1117015317564457080),(1492,1139547059596730488),(1493,121510330236944),(1494,9076820523440733208726),(1495,936845490254913669),(1496,9408979023552426025150),(1497,121501739794452),(1498,140200685994144),(1499,572024229395554366),(1500,15090008677071349866542),(1501,106115020226720),(1502,70730204146703035830247557),(1503,6494033124651959386247),(1504,752158315597078536),(1505,14905446628855839596585),(1506,9445746396616225054880),(1507,9371914346387263750270),(1508,59244043661675621210194053),(1509,1040450275608494216),(1510,136354073288824),(1511,140754468774075),(1512,1117010915222388856),(1513,69827176046639),(1514,6174711875),(1515,69825296998447),(1516,140204243140801),(1517,8523702334),(1518,135255434215599),(1519,1144020420103487504),(1520,1139516821348941984),(1521,12953493680),(1522,8117540287063796219912),(1523,544994935452770340),(1524,4649056922773817245740),(1525,12148048020),(1526,8634058129426028748932),(1527,17114341552),(1528,127008962560169),(1529,33551602663459632861003820),(1530,4021795574921199894572),(1531,9408947493957323702462),(1532,140204713001182),(1533,110621398422651286210592814),(1534,752158315127275528),(1535,32038895664264827462058000),(1536,3984965149810598518789),(1537,32039854998555396720312336),(1538,21103644601263457654040081686669410348),(1539,9445872506193897570336),(1540,200118431744049),(1541,3099395315889445421062),(1542,12953493652),(1543,1108007568553975958),(1544,50583642480708),(1545,7674638256168252850309),(1546,9445872512799088427128),(1547,1148557009711120606),(1548,140754603188446),(1549,17114833118),(1550,105011884277854),(1551,53332488609824),(1552,1148557008100319422),(1553,436900846270341129),(1554,32038858743756181790359570),(1555,1153050160420790432),(1556,140754468946093),(1557,9445872513899673632942),(1558,138552894742660),(1559,1824002384541089808),(1560,118781463224089148897263634),(1561,35738288988177),(1562,468430992672219143),(1563,10256777037091996581897),(1564,468430992873758767),(1565,46731995906053),(1566,486445941273698340),(1567,262473817100029646078455365636),(1568,106115020128404),(1569,3837386691975651647558),(1570,3837386691975785865248),(1571,1837514832556367876),(1572,8634058124478226407589),(1573,122408425186410819356295234),(1574,1153039714992767040),(1575,1459212464192790532),(1576,138553432137854),(1577,119688342092277903713206338),(1578,1153061707843240112),(1579,486445941273698372),(1580,184724061036560),(1581,140204713099439),(1582,131400163115070),(1583,468429892825489444),(1584,135255434059942),(1585,2150165702038093121384051967574020),(1586,17247526976),(1587,121502545084448),(1588,1121517267924459668),(1589,1004420928095387712),(1590,140202162454709),(1591,140204713124076),(1592,74357461301979076122427542),(1593,7674633752568625479820),(1594,972891882479747205),(1595,1108004270019068111),(1596,1112510068736827540),(1597,118761216065669),(1598,8412688191693260423366),(1599,7969952822025031950483),(1600,139104060408001),(1601,1153061709319676109),(1602,936844940499099788),(1603,117110337872050),(1604,6493974569610130817159),(1605,16980582581),(1606,31435871794158843363450912),(1607,579421832443704351003906179112),(1608,1468220762757849127),(1609,62871226962398830050476096),(1610,906210193757602915668940144678),(1611,1765480330611507246),(1612,35738154803217),(1613,1148538315999994054),(1614,8412683654553561759844),(1615,55531511914501),(1616,16980590817),(1617,1153045214162182304),(1618,127008090284179),(1619,9445881522748464644268),(1620,1139548160517742812),(1621,9335065929974743072916),(1622,1153060609606852828),(1623,1153060608197492955),(1624,1153047412648550576),(1625,8634058124478226169896),(1626,1139539361538703520),(1627,1157564203729944616),(1628,1567303803656110161),(1629,30225949706249592599789572),(1630,7674638263316085088392),(1631,990912328840544404),(1632,125909249466541),(1633,140754200355000),(1634,76472970819351034742751408),(1635,129757876101284),(1636,140204444663992),(1637,92369111253032),(1638,47834460610569),(1639,139105000005852),(1640,609136019684333933976219926696),(1641,140204712829121),(1642,2211040168855196347782115659120706),(1643,1121523315238371524),(1644,8412688191692588884104),(1645,16711868600),(1646,1153061705292906656),(1647,140754602696888),(1648,1153027620231119023),(1649,1031448024491663570),(1650,1153060608667295957),(1651,8191210153822049714311),(1652,46734747664437),(1653,5704802357),(1654,15101255873),(1655,9224480049372071608498),(1656,990910679573217413),(1657,1468229559052197894),(1658,1153061707239112879),(1659,1153045214564942039),(1660,120960776315013),(1661,9445746397716004733073),(1662,9335065933273747423377),(1663,1013431976714764448),(1664,1108016365720846543),(1665,544991084745760809),(1666,69825498636355),(1667,130857387704535),(1668,5839020054),(1669,1153061707440578750),(1670,8449559153044570308740),(1671,1153060608197435573),(1672,1031443076219551892),(1673,1153061708313141438),(1674,140754602811582),(1675,1035953266741813289),(1676,1148555360443572414),(1677,14227628085),(1678,1116968032187777040),(1679,140754200355032),(1680,292768063391268881),(1681,609133602681357536394053042308),(1682,1053966022494265479),(1683,999917878962151559),(1684,1121518367436087431),(1685,761199607497760904),(1686,16711950551),(1687,9445746396616225063007),(1688,15772459221),(1689,139102651064525),(1690,572010485164728385),(1691,118761148940424),(1692,139104999874669),(1693,15101255815),(1694,8302034753247350726816),(1695,572010484829167638),(1696,1153045214564941984),(1697,1153051260939149481),(1698,22542136016913),(1699,1031445275444158612),(1700,990910679572709523),(1701,127008962543780),(1702,8302025743848535875744),(1703,1139548159779504321),(1704,130857387614374),(1705,1013431976446263501),(1706,9224385468831423414426),(1707,6678478041343066439696),(1708,999895335282327694),(1709,140753327743152),(1710,129757876101316),(1711,9150242661430939549736),(1712,129757741613093),(1713,1153051260871901359),(1714,544994935452770371),(1715,9076798003793396162710),(1716,125909249400996),(1717,125907236135076),(1718,139103590686940),(1719,968378385436033174),(1720,9335178530951952744516),(1721,140204712960220),(1722,1648386740299874343),(1723,468430992605634627),(1724,436895897461628950),(1725,12148088996),(1726,9335065929974743187652),(1727,1040432680939102358),(1728,1108010315252285590),(1729,139105000063069),(1730,810740302977540228),(1731,127008962699430),(1732,123314344747336099095494722),(1733,1153045214430666912),(1734,1153045214430666945),(1735,140754468774113),(1736,1153060608130326709),(1737,4464575992129231691817),(1738,454892702778163205),(1739,468430988847120391),(1740,9408979023553500029150),(1741,9408852909568585629841),(1742,17181909161),(1743,1153051260938985617),(1744,1153060606787821713),(1745,77380587633867219133939732),(1746,140754468946139),(1747,17181941979),(1748,1153060608667328676),(1749,140754468577477),(1750,9445746396616224669841),(1751,1148555359101272242),(1752,1148557008368713906),(1753,140754468700333),(1754,1153045214564942037),(1755,1324083581899038729),(1756,3099395315890183536646),(1757,51682885648403),(1758,9371702663459204046949),(1759,311992929976338370547801489474),(1760,8117526774614909821076),(1761,9408839397120100843670),(1762,10773348927599706152964),(1763,127006881996966),(1764,13429698115552707969092),(1765,981897982155816976),(1766,1148557009912447198),(1767,9076811516241478566038),(1768,1153045214564819104),(1769,106114214838422),(1770,1139534415213011140),(1771,3984965149813551570985),(1772,69826371084375),(1773,30830486412040401280090116),(1774,2576128491667288936085707345477676),(1775,8634089656273022886021),(1776,140204712927454),(1777,1022438075987951764),(1778,7859069662060277170216),(1779,16980582569),(1780,262471399174598938578800705602),(1781,262463237744553761983627837444),(1782,17614096561584327188230061121174118446),(1783,130857387729065),(1784,1121527164602867925),(1785,110016086971624876998492201),(1786,626468995135826801800970051734),(1787,76473819410093776913637526),(1788,130855843766437),(1789,247607956756593339174915981316),(1790,32038674249289998237229062),(1791,572017631654699070),(1792,16711868585),(1793,436899197473169440),(1794,1008926177124515936),(1795,140754468847821),(1796,9076798002144061571219),(1797,122060287959187),(1798,1153060608197394608),(1799,454892702778335252),(1800,828759099802173573),(1801,1153060608667254963),(1802,1067474069577007252),(1803,454896551270432813),(1804,119687567288493311217205314),(1805,1648378493358686257),(1806,9187532495485310148758),(1807,77078245480485830585467052),(1808,3726656680787848798228),(1809,17248903361),(1810,46732801130504),(1811,468429893160902701),(1812,262474119257666047147430658054),(1813,68916815426303677304217637),(1814,1107989974287269927),(1815,74357424264358696855126184),(1816,9445881521099197178046),(1817,215426957340324857445020123140),(1819,8707894651362471149736),(1821,9335065929974877429893),(1822,140753462198417),(1823,121501739794500),(1824,139104060448988),(1827,1107983376008601623),(1828,9076811516241478312086),(1829,15089914069593136472110),(1830,1107989974287294630),(1832,122060287959238),(1834,108862792409223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751197,get4 s2751197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec4798de711ed 0x17fc3008e3c8c0b 0x1814123840d057e 0xec4798221048a) (w 0x8863418a5e8077 0xec2ff86010c9d 0x91e1d489f4848b 0x1d5215fc6f70489)) (q (w 0x43c5cf840d8e2e 0xafe15f88f68c0b 0x2d4a4b4c1af05b9 0xc2c66849ed81ee) (w 0x21ee711887a93f7 0x1b32529c0f31b29 0x91252dc5530c46 0x1c5c5e1487b90f6))) (q (q (w 0x6ac14a820c95b3 0xb4408a8ab099a3 0x3bc0974ab1893a 0xea42da4e23821e) (w 0xf1c4114e358362 0x101a71ec1df1c73 0x18043284e438aae 0x318a722c03b0bfe)) (q (w 0x4cc02780290856 0x1d405980b50416 0x203c28285530536 0x118c243858f0b1a) (w 0x212444c85f51c8a 0x21ec0c286e711f6 0xa647b86fd11a6 0x118c68389a91189)))) (q (q (q (w 0xa42f7865111d2 0xec30185ff0c02 0x61437388fb1092 0x23dc37e88d310f6) (w 0xa612282bf11e6 0x218c631882b0491 0x22642fa80f701ea 0x22d429082bf11e6)) (q (w 0x4c409980eb01b6 0x180c68388e90a3a 0x12d445a404f8c02 0x168434783ad181e) (w 0xf2406c810d173e 0x1e443cd8711025a 0x17d46298c630ea2 0x154c2a485051132))) (q (q (w 0x237a059c551118a 0x10a445a8d3118ae 0x1b405985210846 0x341c474804f00e2) (w 0x14142a98551118a 0x121c2c7858d101e 0x17fc300865108c6 0x23ec0fc803b0c06)) (q (w 0x1bf446981850dce 0x27f425a40b391ee 0x14846c48b4f0016 0x12f412488b510c6) (w 0x1c403688e90bd6 0x121c0278d07101e 0x23cc44c86030bea 0x180401d8651057e))))) (q (q (q (q (w 0x154c2a888c50bfe 0x118c2c7858d0a0a 0x234c0c280b30ca2 0x180437386fd11f6) (w 0x193c47b803b0bfe 0x17fc300887b0052 0xd0c3d540298076 0x13e2798ac68077)) (q (w 0x1652059cb7516d1 0x9d410540b5890a 0x243c0918928848b 0x43c088871a8493) (w 0x10ae1868908857f 0x12f61a283430ec1 0x101a2fac68d0611 0x14f436045ff8892))) (q (q (w 0x41455346018e02 0x1e463ab81e08c07 0x1752407c6590ba9 0x2aba424c27504f2) (w 0x118c1f6486385a2 0x22660c38d2090f7 0x22d60378111025d 0x231602580550415)) (q (w 0xd7419b48d38796 0x92c00e813b0d5e 0x26c04f80a10fa2 0x378246fc0290592) (w 0x9543b048e98ade 0x83438b8275063e 0x4441bd837d0416 0x6f2479c123024a)))) (q (q (q (w 0x82c10381290826 0x1c6c1e384d88827 0x141460848f7857e 0x23ee3cb8407075a) (w 0xf1c10580471509 0xa140fb41df83be 0x441b3817b00c2 0xc841bb49a9831e)) (q (w 0x16c2553c76f064a 0x1e941d284af1516 0x243c26c84470a1a 0x3bc07a848d11e6) (w 0x1c4455386650bfa 0x3d424688f70e2e 0x77e2d081df01de 0xdec1be831f1719))) (q (q (w 0x208c0918cd103ba 0xe5444b8d09199a 0xcac28741df83be 0xe943c984ae8657) (w 0x23645fc88d68f27 0x8f43af86649517 0x1124315475f8bfa 0x2f9c0fd8b231046)) (q (w 0x30e43ef87eb1812 0x35945bd88a2955f 0x15543994ac797aa 0x17e43118761080e) (w 0x30245f381fb1646 0x23dc38b87df155e 0x7ee71e8291052a 0x222c45186fd158d)))))) (q (q (q (q (q (w 0x1e4c07780f503f6 0xa72563c48d0b42 0x199214ec6fd0a7a 0x2a9c2918b758a12) (w 0x302647b87170f8a 0x17e414b81fd1645 0x148c3de87711823 0x243c26c850b088e)) (q (w 0xb54604810f1c46 0xea425984230726 0x38f42d0848d096a 0x27d41e28c429813) (w 0x268c2b68b4a9887 0x63c37e8da71a82 0x15bc4d44b4b8052 0x14745a588ec9353))) (q (q (w 0x268c2b68cb29697 0x63c37e8da71a82 0x60403b4cb38052 0x1474659884c999b) (w 0x34c624684b31a43 0x142c2238a5117cd 0x388c48784d90402 0x108c1c981fb021e)) (q (w 0x123425a83a90966 0x1d7c62187a49acb 0x310e24680130e22 0x1f063ba87c10a45) (w 0x233c2468b4b0965 0x1ccc56c4b4b9812 0x243c477810f0222 0x2b6647385490ade)))) (q (q (q (w 0x32c22c809b07bd 0x33f44764c0987de 0x202c467819315b2 0x14745a5829b1aca) (w 0x12d41d484b30726 0x1f142914ad9891a 0x136426a82bf0a16 0x12cc25a84230726)) (q (w 0x120c2804b4b891a 0x148a6f0c3f107de 0xffc1e54e4587fe 0x1e7c3e28e4f8a46) (w 0x1ac0978111057e 0x394e26583c31bc2 0xe8c25386911696 0xea425984230726))) (q (q (w 0x2b642e3848d096a 0x19642d08b2095b3 0xcfc1168e270692 0x6144c9837d063e) (w 0x395e67984d49643 0xa5c70c8e598b1a 0x108c5908d650402 0x1c4409980750966)) (q (w 0x1c3c3c282bf0f3e 0xe4c08787170efe 0xea40c2812d0222 0x2b64590c48d096a) (w 0x21046988ad985aa 0x15bc6cd4d3195b2 0x38644818e589acb 0xafc388879f080e))))) (q (q (q (q (w 0x147c096810f0222 0x2b644238d31030a 0x12d41c984230752 0x77c481c48d0966) (w 0x2b1e4818ac705aa 0xafc38d88c509b1 0x136422383ca918b 0x136422388d295b3)) (q (w 0x23ca698c48d121e 0x1c3c3a781e30472 0x34c409281110416 0x3d424688c50f3e) (w 0x342ca4d3181de 0x120c2a4818f1b37 0x2f5444584d50a3a 0x3966698848d072a))) (q (q (w 0x1b7a72dc29d11d9 0x18b42b783670de2 0xd2a72fc9011cbb 0xa7472f4e6186ce) (w 0x3984467429d9cb6 0x1ccc14e88d711b2 0x82420081a70eba 0x243c26a81250796)) (q (w 0x1eaa72dc0eb091a 0x12f42ab8e5f9c36 0xa414e8a8a9cc7 0x2a2e731875c853b) (w 0xa723afc5fb0ebd 0x3ac0928209034e 0x15243af8a8b15b2 0x1fac3a781e31cb6)))) (q (q (q (w 0x1c3c38b80130f3e 0xb54246871b0e22 0xa4414a80ef01ea 0x1f9472f875c9517) (w 0x1e4c32c86ce95b3 0x396e3f584071c36 0x1f8c33087930ee5 0x1eac3508629065a)) (q (w 0x396c39f8763026e 0x69c14e855517b6 0x1541b883730412 0x13640988549088e) (w 0x2a2c088806f121e 0xa5407780eb091a 0x366a09bce590522 0x147424181990a92))) (q (q (w 0x2f5444587ff09aa 0x396414d8137072a 0x4de4818ac7091a 0x16840ef879303f5) (w 0x3bc07a848d1aee 0x110428f87a483bf 0x163426a841f0b16 0x283c2c741fb891a)) (q (w 0x7ec2a78e191b12 0xafc38880130ebe 0xa760c2848d0222 0x4c42a7806f1bb5) (w 0x123414e890f09b2 0xe4c3d4432d830a 0xb5409b81df065a 0x240c07780f501d6))))))) (q (q (q (q (q (q (w 0x77e29e8b08826f 0x77a196c18f109a 0xcb442041df831e 0x4dc48180eb0b52) (w 0x101c1d284ae865b 0x153c2a5871b1b12 0x4c448784d90096 0x211c1968185053a)) (q (w 0x3d407781371072 0x4de16a848d1206 0x3bc07a84471bb5 0xbfc1478bc0865b) (w 0x21fc1858bbb06a6 0xb9c18588808e7f 0x8342e881a70daa 0x15b439d46d58416))) (q (q (w 0x2aba3d4cd411346 0xb044b686d514fe 0x2eec0818b908dab 0x1b544398c0d16fa) (w 0x16a4099817f0e7e 0x2d5c18587a88dab 0x1b44440473f831e 0x16a44b6873f0e02)) (q (w 0xac40c58bba8e7f 0xa439f880710e6 0x204c15e8bba8563 0x1d4158893910fe) (w 0x1dbc192831d0daa 0x147428f85090cca 0x43409b82d50966 0x1e4c26a890f021e)))) (q (q (q (w 0xac6281848d0b42 0x12b42848a730b69 0xcac3b746d581d6 0x2ff4008432b8cba) (w 0x2fac44082c9034e 0x199434f8c0d0e7f 0x43416a86d50656 0x494075848d121e)) (q (w 0xafc38b8c430562 0x12342d08e350f26 0x444087813705aa 0x282c44042b1921e) (w 0x23bc34685ae8657 0x1ffe1a9893d0dab 0x2f5c122432b8656 0x16343508347024e))) (q (q (w 0xcac36686d3024f 0x91628e810d0a46 0xcae43988e91101 0x7cc6e347ff8ffe) (w 0x1a341a985ae9207 0x108c09b8244941f 0x1e1415f87c50966 0x112422083ff0e1e)) (q (w 0x44425a83a91bb6 0x1354158890f021e 0x2cd436a4245891a 0x23b4507887e8dab) (w 0x43409b8245141f 0x78a122c2b1121e 0x29ce104820d04de 0x3d4387874f170e))))) (q (q (q (q (w 0xac41228125021e 0x622122c90f0222 0x161460884070e82 0x13640968075088e) (w 0x142c621810f1c46 0x91409b82d50966 0x16843c98e351c7a 0x30341954189891a)) (q (w 0xbfc49683008563 0x76c64a47418616 0x1d410647418e82 0x21fc1a98740925b) (w 0xb043b782370562 0x14342aa87e30cca 0x1c3c38b83ff0a96 0x62407580ef1886))) (q (q (w 0x168471e8e350f26 0x91409b82d5091a 0x1ef422387708313 0x108c28585231696) (w 0xac624684b3096a 0x4b43a0c2bf1b11 0x123425985850a9e 0x1c6c037812e9517)) (q (w 0x155c1954aaf857e 0x136400483ca8657 0x1dcc15f8aaf0f32 0x2a2c1958009880e) (w 0x12d4211850b10f2 0x2df2563c48d0966 0x1ffa59ac297034e 0x111c2ab84d9021a)))) (q (q (q (w 0x2b1c59a80091516 0x12cc211851d0a16 0x1ffe24684b50752 0x22c08180811791) (w 0x4ec09e87e10496 0xc240308285157a 0xd9c0c7817b02ee 0x155c26c8881021a)) (q (w 0x1a34439843f088e 0x21dc54580090592 0xe8c285854910f2 0x123425984b50846) (w 0x43436a4abd8052 0x111c2ab84d906a6 0x2af447a8009091a 0x142c21183a90ffe))) (q (q (w 0x2624684b3096a 0x1bc26c80550411 0x49453946d58222 0xcb438784d90e9e) (w 0x3bc07a848d0daa 0x62409b8009170e 0x69c1774009848a 0xc2c25a85b501d6)) (q (w 0x6261c9839910d6 0x2609b848d0012 0x36244208d4f1099 0x12d428e83a9057e) (w 0x211c41c848d0966 0x4341a985af0cce 0x1ffe0758c0c848b 0x1a3442283c5048a)))))) (q (q (q (q (q (w 0x135408683530b5e 0x4dc41b848d121e 0x332c67342458012 0x2d340818b1d06a6) (w 0x20dc18585a90336 0x12cc28e8549026e 0x12d41d48a8b1082 0x20e41228847091a)) (q (w 0x1c1c19745af8012 0xbbc370819b029a 0x2aaa197c0290b52 0x3ac197884101aa) (w 0xc2c12285490b5e 0x2409b88370996 0x1c0429e8d408013 0xd6c3e341378336))) (q (q (w 0x21e46ec87c0848b 0x1f8403d8c92865f 0x1b345dc86d28b5f 0x44440832f1b12) (w 0x8240ed81dd0ba2 0xf1465d80270062 0xe54088810f021a 0x12cc25a842309aa)) (q (w 0xcbe4878879091a 0xe54088810f1975 0x2af621184d50f8f 0xc410481db0bc9) (w 0x1a342d28abd004e 0x123426a83c310ee 0xb241974ac790ea 0x123425984b5158e)))) (q (q (q (w 0x1a74366432f921e 0x1bf46c74ac78d7e 0x4447288d9166b 0xdc43698b4d8592) (w 0x8340c281db0ba2 0x9c0188c3b0412 0x1d725c3c3951976 0x8341378751052a)) (q (w 0x9c018820914e6 0x4443b38733157a 0x1eec3ce8e4e9723 0x29cc0c2874f0eaa) (w 0x2af401380311876 0x123426a8b870f77 0x108c088810f021a 0x2ee61648010970f))) (q (q (w 0xdc43698bc19202 0x82410681db0ba2 0x32ec01380311876 0x2e1c3dd8423072a) (w 0x12cc25a8423065e 0x43c086848d09aa 0x2b1a197c90f0222 0x16ba3ddc51d0c1a)) (q (w 0x14f424281510276 0x2bc43987fd172a 0x32ec20e84270b12 0xa3c04c87bb095e) (w 0x8340ee85d1078a 0x74439f820914e6 0x243c0868beb034e 0xe54387874f0e56))))) (q (q (q (q (w 0x2be43a848d09aa 0x6f4105822d03c5 0x21fa213ca731b8a 0x2f0c47940af815e) (w 0x43c08887170e66 0x9541a483748b13 0x37140de8231045a 0x76c5a68bc08463)) (q (w 0x7ec2c482310412 0x1e143a4875f015e 0x1c3c38b80130e22 0x3ac07a8123024a) (w 0x43400482d5065e 0xe544878111021e 0x2d12057c48d09aa 0x8c610481db0616))) (q (q (w 0x12d455e80270062 0x1234487810d0966 0xdd60d38c40865f 0xdd4106828f17c5) (w 0xcbc075812506eb 0x2be004890f015e 0xcbe08783931975 0xcae43c832b0ee1)) (q (w 0x2d342ab8bdb0ee1 0x148c3de832b06e2 0x1734332432b8b0a 0x2f02190c3210f56) (w 0xcac47a87c10aae 0xe4c0ed8585021a 0x9c018820d0412 0x22d4211832f1876)))) (q (q (q (w 0x12cc00484b50a16 0x2202195c0af091a 0x8c419545cd9772 0x43419780270062) (w 0x12d421188b50012 0xfba118c48d0966 0x27f4468880d090a 0x1ac03980750b0a)) (q (w 0x4bc09683c3088e 0xe4c211823109b2 0x12cc25a850b0746 0x8c60578009091a) (w 0x1ef43888e190a45 0x1234009875f0e16 0xb5408880f501de 0x27404b432b8a0a))) (q (q (w 0x4ec09e87e10496 0x2fac0a8803904ca 0xa4439818f02ae 0x1a841908378813b) (w 0x37145e182090686 0x156c04e832191e6 0xcac1fb841b0a42 0x2bc2a4851d0a0a)) (q (w 0x1f24091810d01d6 0x109c24680130ebe 0x1c3c3a787170e92 0x8c407a812501de) (w 0xcae16a80090222 0x21fa395c111065d 0x276439809d0a7a 0x3ac2a4855b0642)))))))) (q (q (q (q (q (q (q (w 0x1d7c3e48123021a 0x1c5c3a484270026 0x444092870f0e9e 0x3064440432185aa) (w 0x10742c78320884f 0x1cac1fb83fb0836 0x24246832b095e 0x48c07780f5015e)) (q (w 0x10742c743218462 0xc82195cd89095e 0x8c409280eb06ea 0x63c0068cfe8643) (w 0x228a1bac5491116 0xdd42a888a715ce 0xc845ea888f0a3a 0x1b52190c0af0012))) (q (q (w 0x1d2c462871b1b8a 0x2fac0e887e086eb 0x106c04e81150236 0x21d443c809d880e) (w 0x4c0de86d48e57 0x4e119875f0e8e 0x82435085d10d9d 0x1d246e28bc306e2)) (q (w 0x95436483768e7f 0x2a9c2e781bd0cca 0x1d2439f820b041a 0x1cfe22387171bb6) (w 0x37141b8874515b1 0x1b54469824f0522 0x111c098873f078e 0x4c1ba879f09b2)))) (q (q (q (w 0xde42e586528e7f 0x2f0c25e86a10f56 0x173c3324653852a 0xdec2098aa70d92) (w 0x1c5c6ed87490ca6 0x104e39f806f0252 0x3ac2a4855b0e56 0x34241ba80130f9e)) (q (w 0xb5400480f501de 0x123419084d9088e 0x362411880af0a0a 0x2bc26c84470026) (w 0x3bc1908d0906ea 0xb54004823101ea 0x155404e45cf891a 0x23ea04ec8790a92))) (q (q (w 0x2741fdc55b07f6 0x2bc26c844701d6 0xc8468483750f9e 0xb5411880f501de) (w 0x21e40048875091a 0x13642238412813b 0x3d40778d090026 0x111c00983fb091a)) (q (w 0x34241ba87cf09b2 0x27424680f501de 0x241188321015e 0x306c43f401385aa) (w 0x2bc2a888810a92 0x10741d6409d8026 0x4c04e81850b1e 0xc8468483750f2e))))) (q (q (q (q (w 0x2411880f501de 0x12342e784af05aa 0x8246e2820a8027 0x8c43ff8012813b) (w 0x2be2118cba8027 0x6a118c111021e 0x2c746ab809b140e 0x323a190c0290ff2)) (q (w 0x5440ab813b011e 0x63c2b1856d0642 0xc8601487f9090a 0x26c0ba81470189) (w 0xfee3fc8b1d1aae 0x23c12588df1ab1 0x5440ab81cd027a 0xc841fd841385da))) (q (q (w 0x4cc0c087f9090a 0x20e41188021004e 0xb24086851d1086 0x240148841031e) (w 0x8c624684b3096a 0x32ea190c013121e 0x61419043fb804e 0x43c08883fb0266)) (q (w 0x108c41c8009121e 0x4c24684b3096a 0xa416484128643 0x111c01389fc8827) (w 0x4ca2adc4d9025e 0x2a2c2c285cf804e 0x194e24684b50966 0xc84285855b0462)))) (q (q (q (w 0x108c42388390012 0x4c24684b3096a 0x92c09e81728463 0x295c58e827b00c2) (w 0x30341a98bbb05fe 0xc86014810d0616 0x108c487850b0ab5 0x1cae24684b3096a)) (q (w 0x20dc395818d0641 0x210c42388390462 0x32ca118c0130012 0x2132190c84d0a7a) (w 0xc84420474b91d2 0x73420980968643 0x14f4176815703a2 0x63c164841b109a))) (q (q (w 0x3862209c5491082 0xc840fd854f0656 0x44409182bf0e22 0x3d44238839091a) (w 0xc86009823101de 0x170c18e81f30e6d 0x169416385e50b7e 0x10dc42286650d1a)) (q (w 0x27f43c683c70a1a 0x12341d68cbb11f6 0xf0c42188471072 0xb5401483a3088e) (w 0x332c0e88bea858f 0x243c42182c70826 0x3ac004848d09b2 0xc8411880ef01ea)))))) (q (q (q (q (q (w 0x348425740098026 0x4c24688410012 0xb1e19584068013 0x152c098804b0e36) (w 0x20e441b8009030a 0x8c407780f5108e 0x243c24684d9088e 0x3ac60680130642)) (q (w 0x389c19e40098462 0x21440d782e30586 0x8c62e88a188027 0x1ccc5e1876f1bb2) (w 0xcec6f94321880a 0x21a2195c1af05c6 0xc84195841392a2 0x168433282c10026))) (q (q (w 0x148c1ff85091bb6 0x4341ca87170efe 0x12cc25a84230222 0xe5455787df0f8a) (w 0x243c087848d09aa 0x12cc25a890f157a 0x23a44344013891a 0x1df2190c86710b6)) (q (w 0x94411fc33d047e 0x214453782e30586 0x1744369432b90f2 0xdcc17183211722) (w 0x243c19584d506e2 0x9bc24684b50966 0xc461d8209041a 0x12d400983a9004e)))) (q (q (q (w 0xd9c68c4013891a 0x104c434866d0ce6 0x2184428885b0b12 0xc6c00980f701ea) (w 0x13541ca890f021a 0x4e3488009091a 0x19943b7831d0f1d 0x14246ed838b0b42)) (q (w 0x1c5c246852307fe 0x1c040ca8353072a 0x1f14014885b10ce 0x243c0878111057e) (w 0x12cc21184d5072a 0x182a195c48d096a 0x375c0d782e304b6 0xe5415f87df0656))) (q (q (w 0x12d4211890f09aa 0x243c55e848d0966 0xcae24684b3096a 0xe2c0a8813d0f1d) (w 0x216c43387010a7a 0x3dc0148353031a 0xe2a195c32b01d6 0x216c43383530e02)) (q (w 0x1014291443782fe 0x1dfc38a87c30b13 0xb0c128833d0eee 0xdac21b8a6f05c6) (w 0x824106826f051e 0x12cc25a84230062 0xcac07a80731876 0x4e004848d0026))))) (q (q (q (q (w 0x12d41c988610561 0x17dc158432b891a 0x123425a83931bae 0xcbc2ad432b8656) (w 0xcbe1c988b510c2 0x19922adc4d31695 0xfec2fe85fb058a 0xcbc2ad812f0e56)) (q (w 0xe4c28588b50656 0x123425984b50846 0xc82195c0090026 0xcbe43082bf1c86) (w 0x1e4c14885a115b1 0x155c25e832f11e6 0x1c441908cd10aaa 0x123408881250e2e))) (q (q (w 0x3dc430885301de 0x156e2aa8320865f 0xa545e18e630641 0x1e8447b88c50fc6) (w 0x218442984070ee6 0x5fc67e455b8ab6 0x1bc14d81310ff6 0x1e4c2d0832d1a62)) (q (w 0xcbc26c84470ab6 0x152424688670a7a 0x3dc42d885301de 0xcbe38b876e865b) (w 0xcb4428813710cd 0xcb607b885b0a92 0xa6c2adccfd0ff5 0x2184429818f11e6)))) (q (q (q (w 0x1cde42d88670a7a 0x63c39f80750ab5 0x14f4429832d0642 0x152439b885b10ce) (w 0x214424680f701de 0xcac07b80090026 0x121400b80968ab7 0x9a430c86a708d6)) (q (w 0x180435e859902ae 0xa40cd87010a7a 0xcb442e855b10ce 0xcac07580f710b6) (w 0x9a600985490012 0x21a4195c5570f81 0x10dc430831b129a 0x4c61d850b000e))) (q (q (w 0x4bc08684b30846 0x824106828f03b6 0x123407a84b50062 0x9a403986910012) (w 0x2b7443c8ddc865b 0x174c53944378636 0x25f43ac844b0e9e 0x156e104820d04de)) (q (w 0x174c1a985f511cd 0x94421b855b0bf2 0xb0433082c306e6 0x9bc1968a6f05c6) (w 0x134c104820d03b6 0x4bc2118031021a 0x30ec25984b50a16 0x1c00080f500e6))))))) (q (q (q (q (q (q (w 0x24246801304d2 0x49c6ff40078d22 0xd2c43440138d9a 0x112442883530026) (w 0x1e14590885f19e6 0x2af44fa879f1b12 0x44408782bf0e1e 0x243c43084d5072a)) (q (w 0x219c290851f096a 0x2f82009c48d0966 0x834428828f06a6 0x30ec018817f030a) (w 0x12d4433801300e6 0x48c0fd4013891a 0x4c07a871110c2 0x13541ca810f0222))) (q (q (w 0x2a02009c90f091a 0x308c5394127874a 0x36243a789f50882 0x6bc15f870f0bee) (w 0x44408783a91bae 0x12d426a8395121e 0x3dc25985210a3e 0x20c447c4269891a)) (q (w 0xcb643c8767101a 0xb0c128826f047d 0x29bc1718209041a 0x60c19687c70062) (w 0x9a41fd8133030a 0x3dc25984b50a42 0x43c08883950026 0x4e246890f09aa)))) (q (q (q (w 0x21441a98bb110cd 0x217c0988685030a 0x1c4415f88f700de 0x15242468e19080e) (w 0x1544434854b0a9e 0x218432980ef01ea 0x123409388530026 0x9a60c2858e824f)) (q (w 0x219c196c6eb1831 0x12bc20e826910a2 0x49c1ba84071b12 0x21a432980f501de) (w 0x1524246885310c2 0x4c2a585510a9e 0x2542093c0070012 0xcb408682c10636))) (q (q (w 0x23d447c812d0cca 0x194c2c285fd0bf6 0x49c67580f70966 0x1c00985490aa2) (w 0x1e3488009091a 0x4e19d81b505c5 0x1b4436985090bfd 0x4c15f8717097a)) (q (w 0x43c21180f70752 0x108c3e341278222 0xb8c1b78a7e86eb 0x4cc1ba803114de) (w 0x1d2c427812707f6 0x108c4238839106e 0x20d407b84b3096a 0x444087848d09aa))))) (q (q (q (q (w 0x10de0038009121e 0xe2c1608a2f0f1d 0x21342d087010cca 0x20e41ff85091bb6) (w 0x44408784d50966 0x243c21b8353032a 0x20d407b84b50752 0xa4004848d000e)) (q (w 0x210425984230a46 0x12d41d482bf0f8a 0x243c246883501ee 0x156e00388390012) (w 0xc222fac60d0c01 0xe2c33382631476 0x213401487010d7a 0xdd40188a6f0582))) (q (q (w 0x10dc0ca83530ab6 0x147448784d5021a 0x20d407b84b3096a 0x1c4208009091a) (w 0x4b40258ccc86eb 0x1c9c15f84d9025e 0x1d2c195884e886f 0x12d421188471072)) (q (w 0x142c420848d0966 0x1c41a80f706ea 0x6140fd432b8012 0xb7c116833c83f7) (w 0x37fc32e86a1068e 0xd2c42743758d9a 0x7ec41b835306ea 0x1e143bf88450892)))) (q (q (q (w 0x1c5c38889f51b12 0x108c1d482bf0e1e 0x213426a851f096a 0x444087848d0966) (w 0x3dc1958653121e 0x2441c8847106a 0x1e241a341fb800e 0x29fc2248279080e)) (q (w 0xb0c49e884f0d9a 0x61453788370cba 0xfec3e381330062 0x2134087811103f6) (w 0x194c28f890f09aa 0x12d428e84230656 0x20e442380f70966 0x12340048007106a))) (q (q (w 0x1a1431d83648013 0xcae3788d4083f7 0x27c21b2c48307d5 0xdd6342862d0ade) (w 0x37641e585cb0cc9 0x38a21e5c3ff0a12 0x1124563450b8892 0x17fe0fa85e48ab7)) (q (w 0xc0a31dc6ff0d79 0x1c9e333869d183a 0x1cde014834d0605 0x83239fc02316c5) (w 0xb8a016c023005a 0x101a3a5c1a90676 0x1b4c36884490d3e 0x1a7c22487c08edf)))))) (q (q (q (q (q (w 0x1a23bec6d10da6 0xc7c368478d8136 0x11042c647bb8d42 0x233447488e48f7b) (w 0x16261fe85888f8f 0xd7a3e4c029194d 0x14f4466435f8052 0x20c630685c48fff)) (q (w 0x12d21fbc3f71c89 0x1a8a057c4b3015e 0x21da191c5090646 0x2f0a351c8810bce) (w 0x63c6a048c58586 0x1bf437f887291a7 0x1f6e38887da91bf 0x3612479cc1911b1))) (q (q (w 0x1c0446c40398072 0x1bac374887291f7 0x27c447d888093e3 0x27c63168e3091f7) (w 0x1b72503c5551c85 0x216a51dc68906aa 0x23e2539c87316fa 0x1bf446c4a8197f2)) (q (w 0x1bf442d4a8b8dce 0x2abe25e87aa954f 0x2af61d687950e91 0x16fa540c0291501) (w 0x306c4344ad98cde 0x2d1630d81d29643 0x92a1a7c029069d 0xa41a6424b8052)))) (q (q (q (w 0x20060148800869b 0x187a140c0290501 0xa451b461f8052 0x2d2e0148c26946f) (w 0x226a4cfc029133d 0xa400b489b8052 0x2be60148af8802f 0x6a131c02904c5)) (q (w 0xa400e401b8052 0x2ce60148b38803b 0x30aa5a6c02916dd 0xa45de4b638052) (w 0x2b601480ac96df 0x1ca23c7c0290f1d 0xa465a47298052 0x2e460148bec970f))) (q (q (w 0x253a0cec0290339 0xa4362494f8052 0x2ec60148d248d8b 0x377a4cac0291329) (w 0xa46244bb98052 0x2f060148e1c977b 0x387a5e4c0291be9 0xa450d4bdb8052)) (q (w 0xa60148df69437 0x2144434824510bd 0x2d2e3838b4a848b 0x1fd25f0c0d511b1) (w 0x46c17f4bed802e 0x216c5f0887297f3 0xaa43188af097c3 0x64c67e4bfd83e6))))) (q (q (q (q (w 0x308e30a86be9823 0x2dc2613c01d0fcd 0x1fc2615c47708d6 0x1fc600b801d0036) (w 0x101a003c1f9000d 0x2f5407783a511ee 0x123464f84b3095e 0x35606a88769883)) (q (w 0x2e5257ec2c915f9 0x2adc3514b95831a 0x13641e180d515fa 0x31041d28407057e) (w 0x12340c48c9f095e 0x152c2a78549000e 0x24ea351c9010012 0xe946df84470896))) (q (q (w 0x2bf624684af17aa 0x63c18b86f519b9 0x310455b85cc9883 0x43416a8be101aa) (w 0xd4c3dc4c41800e 0xb241b389748f73 0x111c62084d89893 0x62425783a51b7e)) (q (w 0x6262a4848d15fa 0xcbc3aa823703c1 0x24ec2ea83c70e2e 0x38e41974afd8b42) (w 0x2bf4315823704ee 0x12cc06988f70fd6 0x1c2468665193e 0x1ee257ec2d50b42)))) (q (q (q (w 0xc3462447b98dea 0x2f8406a87b9156e 0x100c2868afd05aa 0x1524003818907fe) (w 0x22040ca8b4a81ab 0x1a8c00480d511b2 0x626379838c81ab 0x13621c6c0eb05dd)) (q (w 0xc440c443ff8786 0x228c3294189831a 0x241a981888807 0x214407b84028313) (w 0x337a201c0d50312 0x3dc42d83110dea 0x354004848d0966 0x289442844038806))) (q (q (w 0x1a8e51288688a1b 0x123406a850d0806 0xaac1a7838881ab 0xc5c379818d071e) (w 0x1a8a1a7c9010012 0x6261a7848d0312 0xd3e00e801b17d9 0x35aa201c1c31ad1)) (q (w 0x3ac19446f58386 0x12342868007106e 0x12cc06a818910ea 0xd9c50d40d5891a) (w 0x1ee61af8b488313 0xcb406a4a1b8d12 0x4dc42d4afd8a92 0x2f864a783849693))))))))) (q (q (q (q (q (q (q (q (w 0x6fc165818d069a 0xc5c07582ef05d2 0xe2218bc8a70ca6 0x23625f6c353032a) (w 0x2bf43518317026e 0x2406a8549091a 0x5c00e87d0862f 0x310607589ce95fb)) (q (w 0x194a624c48d0a1a 0xc346244c8f90d6 0x14340038837191e 0x2704439450d891a) (w 0x2204352850d11f6 0x33d206ac0d5062e 0x30d45cf431786d2 0x312604580428a1b))) (q (q (w 0x4c438d804b09b1 0x12340c280ef057e 0x152c2a78407191f 0x1234257802f17aa) (w 0x2f5420e826897ab 0x9a6494848d095e 0xfba5eac30d0011 0x6c6134c95810a)) (q (w 0xcec3b04c27802e 0x3dc4334ca78672 0x32d607b885a9967 0x46c08a890d0fcd) (w 0x2134666c2c912a2 0x33765ea8901000e 0x123466e8a2510cd 0x337e37e859899bb)))) (q (q (q (w 0x12345ea8c410965 0x1ba42a488d299cf 0x217267accb50a7a 0x9a467a4cff81ee) (w 0x35467384b30d46 0x381206accdd091a 0x18544d186c10a62 0x9a6373835f0c66)) (q (w 0x323a351c33b12f9 0xe4c3294c8f81ea 0x244ff80eb096a 0x63c1954cdd891a) (w 0x339e28e85490657 0x235a67ac2bb0451 0x337406a851d1416 0x35428e832a99bb))) (q (q (w 0x55a195ccdd0a92 0x27c0614cdd8116 0x346664786529a13 0xcac2a48c1b10cd) (w 0x348603681308657 0x349615182af0495 0xcac67580f70ca5 0x152437388f28657)) (q (w 0x92a195c32b11ae 0x55c0a8808d027a 0x354673832a91e7 0x339e0e38d7a8657) (w 0x34c61b1835d0495 0x76c47282ff14ae 0x35fc47785d91276 0x111c22584d9021a))))) (q (q (q (q (w 0x16845cf444b8592 0x10644c287ec9aaf 0x21a418882c9159a 0x66c4bc4d599102) (w 0x35aa6bbc3111ad7 0x3dc32988d911f6 0x213c44083111ab2 0xcac48088a7000e)) (q (w 0x153c68c8d888ca7 0x1f0421184b49a33 0x12344e7844b01d6 0x1c42780d50a0a) (w 0x34645ea832b114e 0x35419588a70ca6 0xea46b688e48897 0x2364480851d0562))) (q (q (w 0xcac06a88a71a32 0x21a424680f7096a 0x35619586530896 0x3332124c2490b15) (w 0xac628e80091416 0x219c1aa86eb130d 0x92400482b110a2 0x2f5418888508563)) (q (w 0xac600482b10657 0x323c15f85cf0969 0x11046c4444b891a 0x614329c44b0b1a) (w 0xac448784d5072a 0x92606a848d0492 0x27d43cf8cf30b19 0x5fc0998027057e)))) (q (q (q (w 0xac624684d50222 0xd4c4c782cf17c1 0x21dc01889f48dd7 0x253416081ed14de) (w 0x12d415886eb15ba 0x243c086811119d6 0x147c004848d01ee 0x3541248a870a42)) (q (w 0x1634035887a8563 0x60c3fe46eb8266 0xfc403580850266 0x13541d183c30622) (w 0x123415880f7096a 0x132c280800901aa 0x9242c084a70d22 0x6143298a248563))) (q (q (w 0xac44878ceb09aa 0x92606a848d0492 0x249a158c5310e75 0x1992329c6e70c2a) (w 0xc8e38d85ab0646 0x21ee2ba857d0e75 0xb8416f8d950645 0x28a41af4323896a)) (q (w 0x243c0868966924f 0x15bc469494d81aa 0xc82469c51d0de2 0x32524a6c249129a) (w 0x2f541904967890a 0x1fd24a6c249129a 0x120c32a49878276 0x24f449c8384931f)))))) (q (q (q (q (q (w 0x21cc18881890556 0x289428e80071082 0x2ba0c4c367091a 0xb8419183858062) (w 0x4cc0c088068647 0xe8c1f8806b010a 0x2fc4466493d896a 0x24f40c44add919e)) (q (w 0x243c08684d50786 0x132c2538501196a 0xb5406a8691091a 0x9240038841129a) (w 0x12d419184b28313 0xc8e19d8e168493 0x3dc24688d30965 0x193a0c4c94d0312))) (q (q (w 0x2c32469c62d055e 0x6c57e493d8ade 0xc419d8dfa929b 0x71c0e2899c95fb) (w 0x374c1e18b7d0426 0x129c487810d09aa 0x2676003884f091a 0x374c0c6821707e1)) (q (w 0xd4c1d183c3042f 0x243c08684b509aa 0x14044ce886901ee 0x1a4424684cb094e) (w 0x1c0c4884f01aa 0x240447d8bec933b 0x213c188899d0b02 0x23ee0c48881000e)))) (q (q (q (w 0x35fc4cec6771129 0x162c2258d8897c3 0x181c5e4444b830a 0x23940d381bf17ce) (w 0x35fc4778ce705ce 0x3104259851d0592 0x12344348bd51202 0x4340c48007109e)) (q (w 0x1baa173c0d5121e 0x129c46c8501030a 0x13541e186910996 0x123407b84b50746) (w 0xb5c3058be697db 0x1d8461c884906ee 0x2bc38b87df0026 0x289425a8423057e))) (q (q (w 0x3dc12482c30cc2 0x229c4878111021e 0x123447d818905ce 0x325440a424981aa) (w 0xe8c01381330302 0x1f042818c2b0492 0x12d42c084230786 0xf1407b8007109e)) (q (w 0x28944538bed09aa 0x62447d82e7091a 0xea4729424981aa 0x9244778bf111ca) (w 0x108c1d18bed0b02 0xb9c07b8a25096a 0x123425384d50786 0x1c42780d50d22))))) (q (q (q (q (w 0x35647d8189114e 0x92a0c4c2c91afd 0x110420342499606 0x16345b9841f057e) (w 0xe542a8812301ea 0xdde37f838685cf 0x27942a882e7121d 0x238a47dc48d01aa)) (q (w 0x18ec2468a0f048e 0x3541648ce70e4e 0x1f82123c90f021a 0x287407e83f100fa) (w 0x14044e783a3048e 0x129c34884cb0b02 0x279402983c3072a 0x12d42118551121e))) (q (q (w 0x23ec259851f0a3a 0x2419580d5091a 0x21441a98216848f 0x16042808009048e) (w 0x43425386910996 0x27941e18551121e 0x123447d84b50746 0x794125421781aa)) (q (w 0x253c06f896e848f 0xb245dd81c50fe6 0x235c539841906a6 0x85c606818d1696) (w 0x7ac5fc44198012 0x37406f81768c77 0x6fc698863b0fc2 0x63c1648d7b159a)))) (q (q (q (w 0x2420c887313fe 0x219a47dc549042e 0x85c47d88511692 0x23ee004832b0a92) (w 0x79406f83370495 0xa431d82ff0fc2 0x35ec56681bf1a62 0x243c08689ff0592)) (q (w 0x253e692822881bf 0x106419580df10fd 0x35da06fc8fb0012 0x1c046b544198e02) (w 0x216c428832b10ce 0x37e004821701be 0x1fca10bc6a90495 0x1c6a195c1150236))) (q (q (w 0x273a47dc0ef01ea 0x93c1be496f97aa 0x29ce21187c0941f 0x15443e04b498726) (w 0x15544948b4b8846 0x3ac25a83930aae 0x25be4b780d5091a 0x34c25ddcce711b5)) (q (w 0x18a25f6cd7b037e 0x7845914c2b84f2 0x12d2647c3450d8e 0x1e4a64ac48d1882) (w 0x2f5464a47938b42 0x143e647850e992b 0x2eea647cbd51881 0x182412e4bbb8312))))))) (q (q (q (q (q (q (w 0x19943b58c250fae 0xdc434f8dd90b96 0x1df43e0834506de 0xac5dd83c50266) (w 0x123401383a90062 0xae21183950e66 0x1e7c3e283cb0a45 0xe54399871b065e)) (q (w 0x97624684d500a6 0x123426a802b0011 0x24a4211825d021a 0x37c4b7890f191e) (w 0x43c5ea8c9501aa 0x2ba015c96f121e 0x28fa14ec48d053a 0xac087829d004e))) (q (q (w 0x14c1ca8c95191e 0x25bc487848d09aa 0x2a9c6a0402b81be 0x259c3fd429d90b6) (w 0x14f40c7829c86e3 0x3542a8885b0a92 0xa72304c02b10ce 0x27d414ec41b123e)) (q (w 0x63c1fb8ddb0796 0x216c197879f0f8a 0x219c17380f511f6 0x12d425780d10a3a) (w 0x14c399802b10a6 0x1824487848d09aa 0xdc21e5c0d501be 0x97401381330302)))) (q (q (q (w 0x13541d183c310b6 0x12b40878835091a 0x6143de425d8846 0xdc624684d50896) (w 0x1d3c6ed850f080d 0x2674184444b8e1e 0xf1442f868d03da 0xe943b783410896)) (q (w 0x4d447d83c3021a 0x14c01787110e7a 0x214c1b8825d0966 0x1c1e5883509aa) (w 0x243c015810f091a 0x35406f86090e66 0x4d414e83ac826b 0x23ec29e818f0f2e))) (q (q (w 0x216c12e84b3005e 0x14c1e5886706e2 0x1234304890f09aa 0xac42980d501be) (w 0x1234674402b800e 0xb3c4a740df8056 0x7b45f08d7f07ca 0x1bf42388598826b)) (q (w 0x34c4520824a84bb 0xf2e3838b28853b 0x3542ab85551695 0xac51280df0726) (w 0x183456c444b891a 0xb8a304ccad0a1f 0x2bc099803106de 0x1234093810f07f6))))) (q (q (q (q (w 0x14c21184ad0726 0x49e21183930efa 0x135401580d50b02 0x1cf6225890f091a) (w 0x63c6a085630f51 0x28da3b5c87f0796 0x1dac188818f0796 0xf2e06f873d0a3a)) (q (w 0x76670881d90445 0x2f840bf858d119d 0x2b84369473d970e 0xe4c1b881268ed7) (w 0x49e487848d09aa 0xc441a982b906ed 0x1cf21b8c8d710e6 0x38a443b88ed0882))) (q (q (w 0x2143fe43778786 0x129c3758de10306 0xf0c1d186910996 0xd1a39ec48d09aa) (w 0x19841618a7f1092 0x1e244fa803114de 0x2f841bb83c51b12 0x147c029810d0726)) (q (w 0x123426a83c306e2 0xf2c06a8127121e 0xac22580df0846 0x1404256873d0622) (w 0xdc425386910996 0xf2c01580df024e 0xac54380d50896 0x9540dd40098012)))) (q (q (q (w 0x624473402b85be 0x7843e685d5022a 0x1d7c19787530042 0x17ec2fc8239047a) (w 0x3564308847112e 0x37e067890d0f99 0xf1c46e8bf111cd 0x6e426c82970786)) (q (w 0x3543a380010222 0x37c42382330ebe 0x199436783410c76 0x17ec2fc85fd091a) (w 0x21845ea8007108e 0x175447340d58012 0x17ec2fc81db03da 0x49e1b3830081bf))) (q (q (w 0x1a24003884701be 0x2f5416480d511f2 0xc1206ac00910c2 0x211c487810d01be) (w 0x3520dcc0070012 0x9c206423381ee 0x17541e3812f1b6e 0xbfc473810d0ba6)) (q (w 0x23e4367834112ea 0x17e411c85fd11d2 0x211c06f88970bf6 0x23e4344812686e3) (w 0xdc446841278aa2 0xb1411984b5024e 0x1c42380df11ea 0x17ec2fe86650582)))))) (q (q (q (q (q (w 0x49e004848d01aa 0x1b340dc868911f1 0x199416085f9024e 0x242fd848d0bfa) (w 0x10dc3e28588824f 0x6e644b812f004e 0xc242e9868d11cd 0xd040dc810d09a6)) (q (w 0x234447488f90d9e 0x289406f82c10bf2 0x21e447a80f7096a 0x123433281270622) (w 0x35400388470bf6 0x42093c0090bfa 0x161447c812d021a 0x37c16081270aa2))) (q (q (w 0x1c07b8847144a 0x17ec24685fd0cca 0x23e206ac00901aa 0x243c366810d0022) (w 0x199416080df01aa 0x17ec2fc85fd091a 0x1e0038009108e 0x2608d81151141)) (q (w 0x3564328de710cd 0x123448782e709a9 0x245f682fe824f 0x3f408188a103d6) (w 0x85a0dcc007139e 0xe7c180867b03ca 0x46c69883a10fce 0x3f40818a75037e)))) (q (q (q (w 0x6e434182c9139e 0x85c5f68a76842f 0x1c0c6ce41b98372 0x8ce28e8928842f) (w 0x4d634181350d31 0x3560dc800701a9 0x23820dcc7051b39 0x70c53c42e799ce)) (q (w 0xc54186886486e3 0x33d206ac00701aa 0x6040984377810a 0x103631885e28797) (w 0x92a21bc52b1119 0x79c11443918722 0x1bf46d641e78546 0x1a9c2b68c148897))) (q (q (w 0x1cf62b6888c8b13 0x328437e85891a81 0x9722c4c18f11fa 0x14f42c447478ada) (w 0x1d4e2ba888c8b13 0x32b203cc079177d 0x186c125475f8dfa 0x1df61eb8cd88edf)) (q (w 0x92a3d4c67d1991 0xba417782cb037e 0x1f061d484b48f7b 0x1f9a03cc2ad00f1) (w 0x27d2156c10301fa 0x154429087c18f82 0x24a60c2848d1c06 0x34aa4a7c0fd0fe5))))) (q (q (q (q (w 0x259e0fc88111a3a 0x1b8a4b7c0490e2d 0x155c26a49758c7a 0x14ec21b499d878a) (w 0x183c1d885c4886f 0x1d4e2be875293eb 0x29062948539069d 0x29e61f883c309a9)) (q (w 0x1bd40e183e9138d 0x7241dc85c4938f 0x2ca609d88a0950f 0x2f025a5c00711f9) (w 0xc45a94bbb9a62 0x2f063818b4a977f 0xe725eac6690b85 0x3dc5254adf95be))) (q (q (w 0x235c0c280d51497 0x4444944be19782 0x61406a80f7025a 0x23b4647c58b1253) (w 0x228c48081350aa2 0x2f0446b818511c6 0x1bb45f08b4b062a 0x271c5dd4be19696)) (q (w 0x1f9a4e3c82f062a 0x271a64ac1150236 0x2f8406a81851496 0x271e5e088d71696) (w 0x19422d5c5ab0969 0x271c43f4a4b855e 0x161a4e3cb4b0e0a 0xd8c1844bc19cae)))) (q (q (q (w 0x33260c0812c97c3 0xfba666c4790cad 0x15446474ce98786 0x271c6ce4c8f830a) (w 0xf9411449c79696 0x23525a5c1ed112a 0x33d600389c70dfa 0x21f268cc6e711fd)) (q (w 0xc425a4d2b8dfe 0x27f26acc2e1015e 0x12cc0018d6b8a42 0x6ea6bbcd59096a) (w 0x6ee16f82e10676 0x34626b5c0011ad5 0x1c67a89c70aa2 0x12d453984b29a33))) (q (q (w 0x361638b84bc94e7 0x3dc16f8afd14dd 0x12cc1d4874095fb 0xdea6cdc48d096a) (w 0x1d844b38db78526 0x29bc25e8339034e 0x259e07b801305be 0x259a375c3c30dd5)) (q (w 0x1c5c49488eb03da 0x123425a84b30752 0x4b4088810f11fe 0x3dc0c289c70dce) (w 0x354003889f19ea 0xc241a08a7e9253 0x323c475868d03da 0x4b408689290582)))))))) (q (q (q (q (q (q (w 0x227c4e386e711fe 0x3dc68c8cf5030a 0x271c695800701aa 0x35e46954929800e) (w 0x19dc0f2830892cf 0x16fc69889950cd2 0x12cc1d1851d0dea 0x3dc246860d096a)) (q (w 0x259e4b3810d11c2 0x271c06a8cf51252 0x18541254929800e 0x1d4a68cc6c119eb) (w 0x1a94586862d1c0e 0x2f3c6928d5a9a57 0x1514298888d0c1a 0x35042b18c149b7f))) (q (q (w 0x271c0c7853d0e8e 0x305600388d51252 0x92a6e3c0711541 0x19dc167840d881a) (w 0x374e3468d310612 0x7b46e9851d1b65 0x43464784b311d6 0x227c4e3848d025a)) (q (w 0x61406a80f71252 0x1d4a60ac007182a 0x305447f8c190342 0x30560038929138e) (w 0xe165a9838505c5 0x18641d88ad90d71 0x123453d8608991f 0x23846df88e101ee)))) (q (q (q (w 0x271c0038c151b7f 0x8fa06ac0d51252 0x271e18f892984aa 0x25e6188818d12f1) (w 0x302209ac3150269 0x15145b84c15810a 0xac62a282b09baf 0x98a6eecb671215)) (q (w 0x181c42a4ddf84fa 0x6bc2d94de18d82 0x1b6c22d8b549beb 0x2ecc35e4b558d4a) (w 0x21426fdc48d1bef 0x60c6a24dff9916 0x290e0c18a429c23 0x1a5270bc34d0715))) (q (q (w 0x1a5a70ec6fb0626 0x387234bc6fb0626 0x268439d4e1f8d06 0x366c259843f0a3a) (w 0x243c435848d0d4e 0x12346fb80f70aa2 0x8ca711ce1f01ee 0x21d45c1823381ee)) (q (w 0x388e37b8e1f1c46 0x1bbc44086a51bed 0x3dc70f848d1c46 0x26be4d7883a8ddf) (w 0x1bbc43989371589 0x1a0c70f8dff1c3e 0x1bbc70e88788ddf 0x18bc4d546ef8d06))))) (q (q (q (q (w 0x1cec35386bc926f 0x37fe57d824a9bef 0x2e4a70ec5ad0969 0xc4c6614b93810a) (w 0x388e31786549c3f 0x170a71cc5111119 0x170a5a2c5bf168a 0x1e7a721c3b903a2)) (q (w 0x12342598bc10016 0x17c429e88408017 0x356c5de47ff8ffe 0x16fc353878f0762) (w 0x17c44664bc18b82 0x19bc5e04d5b9082 0x2f063068b05179e 0x20d26decdbd11c9))) (q (q (w 0x2852722c85d0be2 0x25ec582851d0cde 0x1aa454b4e4f8c1a 0x2dec41d4a97827a) (w 0x2a5c3c74b7b8966 0xd4c1c5437f86fe 0x28da1bfc18d06fe 0x37fa1bfc37f031a)) (q (w 0x2a5e346830903e6 0x38321bfc6ff06fd 0xb140574dff8906 0x142c3664e5799d6) (w 0x19744f283a70a3e 0x26c46ac80af0966 0x24fa057c48d19d6 0x173c65d43a7872a)))) (q (q (q (w 0x7940ec493f9362 0x2ecc30441d98622 0x32ee24689b10746 0x1b342e480af15b9) (w 0x43c1e18d590cba 0x243c26a87670222 0x2be6758007091a 0xe1c56ecbcf0f1d)) (q (w 0x1cea6acc1cd069a 0x2c1432786a70c5e 0x38dc2df825f1b56 0x21dc30685a50b82) (w 0x7e42f885ef10ea 0xb047238a7e9cb3 0x26c42d68a6f121e 0x391e07b80070aa2))) (q (q (w 0x1cea49bc3cf126d 0x37da72dc5290a72 0x24dc72d86c10c26 0x2adc3468e4710e6) (w 0x396442885eb10ee 0xdfc377887d000e 0x37dc65d88749bef 0x32ee1bf885101ee)) (q (w 0x2c343168e0710f5 0xdfc65d88810d4a 0x17ac58288749bef 0x22043528df710ee) (w 0x1bbc43e80071976 0x18544694cbb86fe 0x28161d88a0491a7 0x195410a820f0719)))))) (q (q (q (q (w 0x1cec236862f126e 0x388a1c6cda71346 0x184c32b4df788da 0x34946fb873b08f2) (w 0x37ea711c6a70d52 0x17ac43b8e23071a 0x1c65d85f1106e 0xe361bf86ef10fa)) (q (w 0x1cec318846d0c99 0x2c145e786a70496 0xbe42df83b10c1a 0x18342f788770b4a) (w 0x37ee3378b04979f 0x2f3c41b81c71b51 0x1c1c688750c1a 0x32ec377837f10fa))) (q (q (w 0x2adc3468e46871b 0x1c2f588770be2 0x1bbc43e83f911be 0x2f3e1bf8851071a) (w 0x1484029850b158d 0x123c4f2890f0a3a 0x16942df83a3095e 0x21ac24685ef10ee)) (q (w 0x1bbc43e800710f2 0xdfc5e788750c1a 0xe341fc88df0aa2 0x21f407b80ae8a17) (w 0x2f3c37e88510dde 0xe341fc88df0aa2 0x2be1bf850b106e 0x2a12285c2a30ca1)))) (q (w 0x49c4d84bcf821a 0x16942df83a30aa2 0xfe443b88df0c1a 0x21e42f885ef10ea) (w 0x1bbc1bf887d000e 0xcbb871a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,136349576364152),(5,2069045968353243100729199479398406),(6,14563614787),(7,9150521906049252991096),(8,140199679279254),(9,454899300049461268),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,657604719426961424),(20,9335183005970116976790),(21,722987208043732520057752944644),(22,468400752277233669),(28,98967322140813),(29,69826370871355),(31,896324638145159302),(38,151043193563002863555249766407),(39,1013430876867526816),(43,141304223744064),(60,779215655006249095),(63,7084310912915574169664),(68,113809185407112),(72,1148556458747240655),(78,722988418703555085364703068164),(83,67102983767830900373586054),(86,1148553159809441964),(87,1139509667610402880),(89,27808467073959402814881796),(90,8302034753247350358161),(92,74960485221613660066332822),(96,1107989973884518423),(99,626460531658767154985043107976),(102,923334691372802184),(106,74959636293042663605313601),(109,120960709206164),(111,92919940604008),(114,1319612968828518444),(116,14429888659),(125,572024229395554336),(132,8117526774614708363397),(147,38387305919408949462474773),(154,136904701190294),(155,139103322226881),(156,140204712845502),(160,1126021967399051411),(161,981901280825409620),(175,122610311659660),(176,7674638251220450508936),(177,1004423673317326988),(196,1040432681140428950),(206,1139534413736378513),(207,224307217989731),(208,140754603188429),(209,130857387729071),(210,16778772667),(220,16711688361),(221,722987208486467894123423760388),(222,10773348927599370608644),(231,1062975419295572101),(236,68915892971991016540569769),(239,9335079445719279796372),(240,1324083581899038726),(241,1324114368627269638),(243,828758550046113927),(244,1108012515215138985),(253,1153061709319823535),(255,17114833069),(267,16711950505),(272,16711852216),(279,114905475432480),(280,274854124593148583168899940393),(281,121501874036789),(282,4685909891720273322016),(285,17114833109),(287,3910998007541573992492),(289,1026923531727184040),(290,76472749255711231345950772),(291,102266125492391),(292,990887587077161108),(293,12483674284),(299,13429698115553714602052),(302,9335065933273747808416),(305,1153060607593160878),(308,9408979019704269529184),(309,1062946280693858449),(319,68009752131199995640807559),(320,69823804956923239918264470),(324,1035950524204638342),(331,58830852235300),(334,999894786331902102),(342,138550613024902),(344,1139532215585603648),(351,1842020080779714564),(355,8275485590897981956027835883208736),(358,66498779337637093843304582),(371,1116992224732577892),(373,959366238378991749),(380,1139536614974202029),(382,125908511531156),(383,104465954029718),(387,46732801212438),(395,140754602934447),(400,98964503003188),(401,454899300049502253),(403,108864805675144),(404,125906229469332),(405,123155436830816),(406,140204712902849),(407,19949416080169151068422148),(409,1108009767241474203),(410,292766963879641105),(421,140204712976574),(422,12953575596),(423,981897982156111924),(431,17114325164),(434,123709555261636),(440,1139536614974136489),(442,1153061709319823585),(443,101166412513425),(447,2072769),(450,2028451434957260099604201764700166),(454,1153060598666928192),(456,140199880671404),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,51682885673027),(469,121510397911126),(470,1459221259950268420),(480,1026937276964839556),(484,1468220762757849094),(485,35735604437000),(495,1035945575865442438),(497,1121523314164293729),(507,191321466445903),(508,17248010304),(509,30225949706249592599814150),(511,109407246106646),(513,125909249401001),(515,15053020595190753755202),(517,112709740839044),(518,9076838540036319576230),(519,113809252466820),(521,6789212564924643917876),(522,120406322233476),(523,140754603163873),(524,139103321989289),(527,53332622811168),(531,9445872498503691780160),(533,1107989974085869718),(534,9445872495206566863053),(536,1108016365720871127),(539,1117016417478754424),(549,9335065932173967360145),(550,932341890627543180),(583,53332421550148),(587,1108003718585270438),(594,981902380739747986),(596,69822476674246443893792855),(597,118210252128422),(600,414379000178704404),(606,14905541226988472623148),(625,999917878962077846),(628,123709488226454),(645,1071986467646333097),(646,88859885128367218314510359),(647,139105067114692),(685,76473265944689829527281735),(686,981902380337037398),(703,88515048620080),(708,139104865755256),(717,140752589611168),(721,1121518367436087446),(723,15436906723),(725,3726688205987186515988),(727,62871226962398830050443328),(742,7084364967106554347584),(743,37935298805765),(750,141303956013140),(751,131404995559591),(755,140203236311206),(756,589329282504707858800415850583),(762,139103590686913),(767,1108012517094375559),(768,139104060448961),(769,1031445275444158597),(770,17282053276055626889155740301824933892),(772,1153060608197492932),(773,200118431744044),(783,9445868003702574022860),(788,1648378493358686254),(789,1648386740299874350),(797,104465954054279),(799,1144045712428351662),(809,140204712886445),(843,1139547611433017537),(845,140754200207544),(849,17614096554156082120668584884350394414),(856,1144052860663316671),(866,140199880695953),(874,3837314625581896466439),(879,1153061708313116862),(880,125355601207437),(885,65289225819767715244802068),(887,1139547600761561152),(890,125907236135081),(901,1751936540138848260),(902,46732801212424),(903,1769950938648330244),(904,1787965337157812228),(905,414377898519330836),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,7748447747163028619411),(911,19948751844240868136501252),(913,3252489),(914,3318025),(915,9261094285200233324638),(916,140203236270257),(917,32040223960462316294815764),(918,3350799),(919,25389877416323669033009156),(920,76774722528260949912895504),(921,69825297129531),(923,9076667380160198443158),(924,14295670948),(925,981897982156210240),(926,9150598493086273863800),(927,468396903785209861),(928,2150175606465433851069546549665796),(930,3252517),(931,1139534415548506272),(933,292763115857453076),(934,25389877416324768745963524),(936,3252519),(937,1148554259388268664),(939,3350823),(940,1769972931565568044),(941,1787960941393371154),(942,1783483730447679532),(943,1139548160047980764),(944,1819512527466643500),(945,1842030525603495980),(946,4021732513529488326700),(947,8523702366),(948,108312969494662),(949,2576121063724932449364843182899244),(950,1769946542883889170),(951,1139541013222080686),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(956,9408843900169905340502),(958,69823878770936524139724935),(960,3350845),(961,53330676514864),(964,3350847),(965,9076811512942943682758),(966,7305658333200229924999),(967,12953534641),(968,1841997539046645766),(969,3837386693624248025165),(970,3318085),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,14499546213186808733714),(978,14610298737421724516418),(979,125908847091925),(980,17114800312),(981,69826370846779),(985,3285329),(986,3318097),(987,140204712902871),(988,1153061708849987756),(989,69825297096763),(990,828761848916811924),(991,1148555359436914878),(992,1182079708640704669291150475479937378311897094),(993,3318109),(995,1139536058506838112),(996,1153061709319880876),(998,80273342496875),(1000,756685010740740136),(1001,1026900988382969956),(1004,954843394345042004),(1005,1643850149081956356),(1008,864771401797632064),(1011,138548264091780),(1014,1143994578694602878),(1015,963850593599782998),(1016,1035947774888738918),(1017,1008886589873487968),(1018,810728206269186100),(1019,1031445275242807444),(1023,76472970801310791602348128),(1024,1040435979876663446),(1031,554003234286264358),(1035,140754602811568),(1036,16980222145),(1037,127008962699433),(1038,9445877009802451091630),(1039,54429382639636),(1040,99517144924293),(1041,544992186539229222),(1042,544996034964398118),(1043,1108012517094137991),(1044,17114800341),(1045,544992186538844167),(1046,1107989974488645798),(1047,16711876777),(1048,139103590449316),(1049,1153060607928934576),(1053,3984965149811403989012),(1060,468430992672546863),(1066,3984965149812410720297),(1073,115458788458643),(1078,3837377668281373466665),(1085,1148540514217754688),(1090,1139534415078260870),(1092,2150098844208105591415719610859524),(1094,1117012568181407864),(1096,127008761233574),(1098,127008761233577),(1100,436884902143926289),(1101,1148519071996018838),(1102,17282012711237326575327518455906025508),(1104,1116972980930379896),(1106,7785354754355667026052),(1108,9445746397716005191887),(1114,47831507435527),(1122,122105418783584289330438185),(1129,9445881522747994382505),(1135,141304223498304),(1140,17114833121),(1145,990887586271756433),(1147,123616465476733269268643844),(1149,1842018981268070406),(1153,15503769775),(1154,139105000063189),(1155,101167217877125),(1156,1107989974287294614),(1157,1121527164602957921),(1158,101167217844357),(1159,51682885672982),(1160,69825297276990),(1161,108313439240333),(1162,46733271195701),(1163,1148536666665402575),(1164,112713163554964),(1165,130857387319462),(1166,1153061708313116883),(1167,1013432525396541492),(1168,51682885394454),(1169,120960977207444),(1170,1130524467246309524),(1171,1153061708313002175),(1172,3910998007541573992485),(1173,99516540936332),(1174,468400752277356561),(1175,972894631594459269),(1176,118211795656837),(1177,130304208306228),(1178,130306355789908),(1179,15503843494),(1180,138549270413376),(1181,495453140528439366),(1182,1153061709118496993),(1183,2028456387624480567727800325390342),(1184,1026940575633997924),(1185,468430992873914404),(1186,1153045214564942040),(1187,140754603188444),(1188,1148557009912512728),(1189,7932847631706153353351),(1190,981897982156013608),(1191,8264956578477043122272),(1192,140200082030742),(1193,139103590695108),(1194,139103590695125),(1195,1139534415213011092),(1196,8338793068526037368872),(1197,968378385838784662),(1198,7084378484502506225728),(1199,1040450275608510614),(1200,572017632124526614),(1201,1013428677710069965),(1202,140754603188460),(1203,42706581428289487318748385883860934709),(1204,454896551270432809),(1205,122060287959175),(1206,140204712927452),(1207,14942159958721828036612),(1208,8412724170455587283040),(1209,135802035544212),(1210,77078245480477032680243375),(1211,990910679573176468),(1212,17181450409),(1213,140754468774108),(1214,262470492037476332793191841836),(1215,140203773083820),(1216,1153058408905760952),(1217,968375086901174407),(1218,12349513875),(1219,810733154071511092),(1220,118210855846020),(1221,1107986675349504063),(1222,140754468946013),(1223,140753462108336),(1224,8818579613909079687364),(1225,53330676531248),(1226,1139540462862188716),(1227,2150190453584401461496005454520324),(1228,1139529467276443796),(1229,9076816019291618558130),(1230,572013783364026447),(1231,105015844151461),(1232,140754468700365),(1233,17181941965),(1234,118761685926023),(1235,118761551667347),(1236,9408875429213171417238),(1237,130857387475110),(1238,855785096015585430),(1239,633901772789241148365995319316),(1240,47834460618772),(1241,1139516820946231456),(1242,69825498669118),(1243,1031425481885761669),(1244,9335052421375286984858),(1245,77380587521269540660576461),(1246,120957017686163),(1247,46733808001044),(1248,140754468946145),(1249,1144045712428294318),(1250,1153052360450875589),(1251,3910998008641286946853),(1252,1153060606787821737),(1253,572008835561537558),(1254,968375086901149846),(1255,12349513876),(1256,1148548762367180998),(1257,118761551667348),(1258,7969876198701979140116),(1259,9371954918370892693659),(1260,628941247698974383220416757902),(1261,125909249728676),(1262,9076816018191502762162),(1263,118761014722696),(1264,118761551667336),(1265,45633759518740),(1266,572010484829143110),(1267,139104932790487),(1268,274854729019115366590001463342),(1269,21103746043025664075431042373938323519),(1270,46733808074805),(1271,17114800344),(1272,1153061709118496958),(1273,1153052360450629799),(1274,15369609380),(1275,2150190453584585897409895756611588),(1276,8707894634869595381927),(1277,74357424277872794473447592),(1278,262473514794756239832709087236),(1279,12148088980),(1280,572010484829167686),(1281,16980336855),(1282,139103590695117),(1283,123315119551120691188826178),(1284,3837386693623106936873),(1285,17114833116),(1286,81919790981188),(1287,292766964148117536),(1288,1126026915603955899),(1289,129757741858885),(1290,8707894651356564856914),(1291,136904701567160),(1292,3837377660034230853670),(1293,140754602934444),(1294,12349513861),(1295,1108003719927611487),(1296,896286151345365074),(1297,53332622934081),(1298,50583239802933),(1299,9445804942310728138925),(1300,140753461969069),(1301,140754200223957),(1302,140204578291884),(1303,139100973129906),(1304,1819515279198765102),(1305,1108005919353659542),(1306,140750441922705),(1307,140750441873568),(1308,114905475416096),(1309,1153061709118423233),(1310,127008492937429),(1311,53330676187144),(1312,9335065932723052249140),(1313,53329065590801),(1314,1144051206965936180),(1315,9076816018191838306482),(1316,314473646127153998484904353836),(1317,1071986467646316713),(1318,532369834048249402894339637383),(1319,12349513892),(1320,4021795574921199894577),(1321,55528894382085),(1322,105011884277870),(1323,125906430894253),(1324,67623992074260),(1325,572024229798355023),(1326,17249017982),(1327,136905708183736),(1328,1126021967399051474),(1329,140202498285778),(1330,9194176532),(1331,139103590695076),(1332,382843355278901268),(1333,936845489248239752),(1334,16711590021),(1335,46732801359908),(1336,53332622835777),(1337,262472305868968153700064837652),(1338,16711590052),(1339,136901949825174),(1340,7969876220142590550098),(1341,108307600261140),(1342,139104933036216),(1343,69825297104947),(1344,139103120113771),(1345,106115221553312),(1346,47834460635158),(1347,129757741392005),(1348,74356280566222827522080855),(1349,141304223744096),(1350,995365343147515969),(1351,140750441750688),(1352,9408965512754617868478),(1353,121509256011858),(1354,7305793433489248075808),(1355,9224412472834249818262),(1356,9999482902),(1357,1121513967375269952),(1358,9445881522749001547966),(1359,572010485164728352),(1360,29139205685253),(1361,572010484829044787),(1362,7674624745369370738828),(1363,1157564204535513140),(1364,130857723101233),(1365,9371909852130196578344),(1366,1126035161941188755),(1367,122106193749526506361020460),(1368,1745043),(1369,14295416979),(1370,1148553160883421371),(1371,1040437078246555688),(1372,140754200477909),(1373,9076811516241478590614),(1374,1319609671501783044),(1375,1008885487810977801),(1376,17181909173),(1377,454910295635566633),(1378,140754200477921),(1379,9335115471763895337054),(1380,990910679572062229),(1381,972895731307806868),(1382,101167217918085),(1383,9445872477612233072813),(1384,7674638264415596716168),(1385,74357239914028594649227462),(1386,1040455223679320279),(1387,118761685827731),(1388,138004548853956),(1389,9445881522749001441487),(1390,1153060608197271729),(1391,9076694401757962453124),(1392,314470321470415540720478142508),(1393,123709555245192),(1394,16711950520),(1395,17114833125),(1396,9445872500154570481824),(1397,9445746394417134690464),(1398,125908511531215),(1399,1026917481862799460),(1400,1071953480082833553),(1401,127008023158934),(1402,127005942497455),(1403,8707854109071897624645),(1404,633901773084789919550507647136),(1405,137451705688242),(1406,16617074122983433899005190940292956166),(1407,544758000333760900843413717028),(1408,101167217582213),(1409,120958829723796),(1410,140754468946149),(1411,1108012517093875847),(1412,8412706189046654959764),(1413,9445881518900173889726),(1414,1153061709118496990),(1415,9408852906269715513494),(1416,140754468946133),(1417,9076626844463137890439),(1418,1040432680938946695),(1419,8191210148874247389329),(1420,936845490254913671),(1421,140753327890608),(1422,815243901531111464),(1423,1108016912322150575),(1424,1139532763596046388),(1425,495453140528439334),(1426,1040435979876737174),(1427,101165136601127),(1428,1116977928732704888),(1429,8301827554674377588872),(1430,990882638469431429),(1431,468430992873930790),(1432,140203236565207),(1433,9150233644881339097129),(1434,16980418785),(1435,1071978770998018193),(1436,16980123793),(1437,123709555261576),(1438,6494006103054195196039),(1439,9335065929974743187604),(1440,15369781453),(1441,1108016365720871110),(1442,76473007717332334281031812),(1443,1040455223477338247),(1444,3911142140323983638597),(1445,8523413694878959665321),(1446,9445872511700449329350),(1447,262468981064678267941168398340),(1448,743151119899574340),(1449,382843355748802580),(1450,9445881522749001294014),(1451,77380587534779237883355304),(1452,752158315597078564),(1453,752191854459879465),(1454,1139523416405262476),(1455,7822234720708013883476),(1456,887308094182588581),(1457,1153060609606500526),(1458,1130524467044843668),(1459,131400163344478),(1460,3173137230899041058820),(1461,131404458352762),(1462,10805764116),(1463,8043699247229109936261),(1464,1144034165945630846),(1465,572010485097603104),(1466,441403896880578610),(1467,1153061709319692478),(1468,9445881522747390746814),(1469,5192923287630503966083895018201108),(1470,12953493668),(1471,121502545199136),(1472,9150661547879103561848),(1473,139104932896988),(1474,571992890025566240),(1475,139101174431904),(1476,968380035508904086),(1477,140754468700347),(1478,3910984495093021786156),(1479,140204712845505),(1480,981902929958592644),(1481,936844941103202449),(1482,10805051408),(1483,140203236540631),(1484,32039965719555534293139522),(1485,468429889805295621),(1486,127008023109777),(1487,88859885128367218314510342),(1488,1139529467276443829),(1489,140204713124045),(1490,1139529467276443853),(1491,1117015317564457080),(1492,1139547059596730488),(1493,121510330236944),(1494,9076820523440733208726),(1495,936845490254913669),(1496,123709689569415),(1497,121501739794452),(1498,140200685994144),(1499,572024229395554366),(1500,1013429776952729733),(1501,136900741767318),(1502,981897982156251301),(1503,3136216737647807332357),(1504,140754468774081),(1505,14905446628855839596585),(1506,9445746396616225054880),(1507,9371914346387263750270),(1508,76473265944721170843902102),(1509,1040450275608494216),(1510,136354073288824),(1511,83018967064646),(1512,1117010915222388856),(1513,69827176046639),(1514,135805055565988),(1515,69825296998447),(1516,140204243140801),(1517,9408965512754617893036),(1518,135255434215599),(1519,1144020420103487504),(1520,1107983376613425302),(1521,12953493680),(1522,8117540287063796219912),(1523,544994935452770340),(1524,4649056922773817245740),(1525,12148048020),(1526,12819275945),(1527,17114341552),(1528,127008962560169),(1529,33551602663459632861003820),(1530,4021795574921199894572),(1531,9408947493957323702462),(1532,104465954029703),(1533,110621398422651286210592814),(1534,15503581329),(1535,32038895664264827462058000),(1536,3984965149810598518789),(1537,32039854998555396720312336),(1538,21103644601263457654040081686669410348),(1539,9445872506193897570336),(1540,569517103277352646072343863432),(1541,3099395315889445421062),(1542,12953493652),(1543,1108007568553975958),(1544,1139534415682830481),(1545,7674638256168252850309),(1546,569517103277352646072947966097),(1547,1148557009711120606),(1548,140754603188446),(1549,17114833118),(1550,105011884277854),(1551,53332488609824),(1552,1148557008100319422),(1553,139104999932077),(1554,32038858743756181790359570),(1555,138553096519884),(1556,140754468946093),(1557,1648378493358686271),(1558,138552894742660),(1559,1824002384541089808),(1560,118781463224089148897263634),(1561,35738288988177),(1562,468430992672219143),(1563,10256777037091996581897),(1564,468430992873758767),(1565,46731995906053),(1566,486445941273698340),(1567,262473817100029646078455365636),(1568,12349513749),(1569,1159778962943632410663611667451112498042814468),(1570,3837386691975785865248),(1571,1837514832556367876),(1572,7231862348606625349765),(1573,122408425186410819356295234),(1574,1153039714992767040),(1575,1459212464192790532),(1576,138553432137854),(1577,119688342092277903713206338),(1578,1153061707843240112),(1579,486445941273698372),(1580,184724061036560),(1581,140204713099439),(1582,131400163115070),(1583,468429892825489444),(1584,135255434059942),(1585,2150165702038093121384051967574020),(1586,17247526976),(1587,121502545084448),(1588,1121517267924459668),(1589,1004420928095387712),(1590,140202162454709),(1591,140204713124076),(1592,74357461301979076122427542),(1593,7674633752568625479820),(1594,972891882479747205),(1595,1108004270019068111),(1596,1112510068736827540),(1597,118761216065669),(1598,8412688191693260423366),(1599,7969952822025031950483),(1600,139104060408001),(1601,1153061709319676109),(1602,936844940499099788),(1603,117110337872050),(1604,6493974569610130817159),(1605,16980582581),(1606,31435871794158843363450912),(1607,1153060608197492941),(1608,1468220762757849127),(1609,62871226962398830050476096),(1610,16912670852),(1611,1765480330611507246),(1612,35738154803217),(1613,1148538315999994054),(1614,8412683654553561759844),(1615,55531511914501),(1616,16980590817),(1617,1153045214162182304),(1618,127008090284179),(1619,14905446628856040955950),(1620,1139548160517742812),(1621,9335065929974743072916),(1622,1153060609606852828),(1623,1153060608197492955),(1624,1153047412648550576),(1625,138550545391637),(1626,1008905279020638229),(1627,1157564203729944616),(1628,1567303803656110161),(1629,1139458540185321513),(1630,7674638263316085088392),(1631,990912328840544404),(1632,125909249466541),(1633,140754200355000),(1634,76472970819351034742751408),(1635,129757876101284),(1636,35735604461585),(1637,92369111253032),(1638,140753327726768),(1639,139105000005852),(1640,3837377666631099293704),(1641,140204712829121),(1642,2211040168855196347782115659120706),(1643,1121523315238371524),(1644,8412688191692588884104),(1645,16711868600),(1646,990879888885031045),(1647,9335065933273747816608),(1648,1153027620231119023),(1649,1031448024491663570),(1650,1153060608667295957),(1651,15369412777),(1652,114362363740231),(1653,5704802357),(1654,15101255873),(1655,9224480049372071608498),(1656,990910679573217413),(1657,1468229559052197894),(1658,139104127238318),(1659,1153045214564942039),(1660,120960776315013),(1661,9445746397716004733073),(1662,9335065933273747423377),(1663,1026919677798555669),(1664,1108016365720846543),(1665,544991084745760809),(1666,69825498636355),(1667,130857387704535),(1668,6494042131851214160008),(1669,1153061707440578750),(1670,8449559153044570308740),(1671,1153060608197435573),(1672,1031443076219551892),(1673,1153061708313141438),(1674,140754602811582),(1675,1035953266741813289),(1676,1153060607593234606),(1677,14227628085),(1678,1116968032187777040),(1679,140754200355032),(1680,17593662578695),(1681,609133602681357536394053042308),(1682,12483698857),(1683,999917878962151559),(1684,1121518367436087431),(1685,9445881522749135708280),(1686,16711950551),(1687,9445746396616225063007),(1688,1564844),(1689,139102651064525),(1690,572010485164728385),(1691,118761148940424),(1692,139104999874669),(1693,15101255815),(1694,8302034753247350726816),(1695,572010484829167638),(1696,1153045214564941984),(1697,1153051260939149481),(1698,22542136016913),(1699,1031445275444158612),(1700,990910679572709523),(1701,127008962543780),(1702,8302025743848535875744),(1703,1139548159779504321),(1704,130857387614374),(1705,1013431976446263501),(1706,9224385468831423414426),(1707,88859885128368867581952006),(1708,77380587539267994103750821),(1709,8412724196295184293984),(1710,129757876101316),(1711,9150242661430939549736),(1712,129757741613093),(1713,1153051260871901359),(1714,1148541614802862225),(1715,9076798003793396162710),(1716,125909249400996),(1717,17614299425298978950484433854215503879),(1718,139103590686940),(1719,968378385436033174),(1720,9335178530951952744516),(1721,140204712960220),(1722,1648386740299874343),(1723,1182075624587606478117804563396240571059306502),(1724,436895897461628950),(1725,12148088996),(1726,9335065929974743187652),(1727,1040432680939102358),(1728,1108010315252285590),(1729,139105000063069),(1730,2576128482901765028581510140182532),(1731,127008962699430),(1732,123314344747336099095494722),(1733,1153045214430666912),(1734,1153045214430666945),(1735,140754468774113),(1736,1153060608130326709),(1737,4464575992129231691817),(1738,454892702778163205),(1739,468430988847120391),(1740,9408979023553500029150),(1741,2150185511194673953726374917365780),(1742,17181909161),(1743,1153051260938985617),(1744,1153060606787821713),(1745,77380587633867219133939732),(1746,140754468946139),(1747,17181941979),(1748,1153060608667328676),(1749,140754468577477),(1750,9445746396616224669841),(1751,1148555359101272242),(1752,1148557008368713906),(1753,140754468700333),(1754,1153045214564942037),(1755,292768063793922065),(1756,3099395315890183536646),(1757,51682885648403),(1758,9371972902526926135401),(1759,5192923331154342387040454651322421),(1760,8117526774614909821076),(1761,9408839397120100843670),(1762,10773348927599706152964),(1763,29139205758981),(1764,13429698115552707969092),(1765,981897982155816976),(1766,1148557009912447198),(1767,9076811516241478566038),(1768,1153045214564819104),(1769,127005137092758),(1770,1139534415213011140),(1771,9372085521660843245694),(1772,69826371084375),(1773,30830486412040401280090116),(1774,75264155684656062900478046),(1775,1153060607593275569),(1776,633901772789241148367002050601),(1777,1022438075987951764),(1778,7859069662060277170216),(1779,16980582569),(1780,262471399174598938578800705602),(1781,262463237744553761983627837444),(1782,17614096561584327188230061121174118446),(1783,130857387729065),(1784,1121527164602867925),(1785,110016086971624876998492201),(1786,3984965149814423986217),(1787,140752992198832),(1788,130855843766437),(1789,140754468774115),(1790,32038674249289998237229062),(1791,1153060608197533872),(1792,16711868585),(1793,436899197473169440),(1794,1008926177124515936),(1795,140754468847821),(1796,9076798002144061571219),(1797,122060287959187),(1798,1153060608197394608),(1799,454892702778335252),(1800,53329065574417),(1801,1153060608667254963),(1802,1067474069577007252),(1803,1153027619291496608),(1804,119687567288493311217205314),(1805,1648378493358686257),(1806,3874271165776117669908),(1807,140754200355009),(1808,3726656680787848798228),(1810,46732801130504),(1811,468429893160902701),(1812,262474119257666047147430658054),(1813,68916815426303677304217637),(1814,1107989974287269927),(1815,74357424264358696855126184),(1816,9445881521099197178046),(1817,215426957340324857445020123140),(1818,3837377684775725506565),(1819,8707894651362471149736),(1820,9150589484786702188664),(1821,9335065929974877429893),(1822,4464575992130506661895),(1823,121501739794500),(1824,139104060448988),(1825,125909249466501),(1826,8412526037911579992116),(1828,9076811516241478312086),(1829,15089914069593136472110),(1830,1107989974287294630),(1831,1153060608196386898),(1832,122060287959238),(1833,2765580996633101165590055642176848905862545412),(1834,108862792409223),(1835,247613700556247612757293187076),(1836,633901771756565764808546713641),(1838,17114652897),(1840,17114833127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3743f0807d0ef9 0xc344ff8189159a 0x132c25385010592 0x21d42f58877106e) (w 0x2bc377887d000e 0xdfc1c686fd1976 0x32ec41b80af19ce 0xf3c5a640af86fe)) (q (w 0xe3635386b5111a 0x31bc31686150f91 0xe36333838c8d6b 0x92a377cd2b11fd) (w 0x19bc354890b0c62 0x2dfc35e477d8c2a 0x2bc0c2877d13ff 0x2bc2a88185180e))) (q (q (w 0x1a9c1e78e04980f 0x184c5d986bd169a 0x32ec5d986c09977 0x19fc5628c07196a) (w 0xe3435e4bb3891a 0x162c28e89a30d82 0x301e0578551030a 0xe36309838d1381)) (q (w 0x193429c85291701 0x2354241838d0d82 0x2dc21c6cbb3180e 0x2a5a5c0c62d0c5e) (w 0x18b43e44a979a62 0x1df435e823310d2 0x147451242338c2a 0x8cc63786c110d2)))) (q (q (q (w 0x1ad446c4233891a 0x1bbc33f8ac50466 0x2f7468c4233871a 0xe3635e866f0d52) (w 0xdea35ac2a915a1 0x1c5c377cbc3097a 0x44408784b50752 0x614096833b0672)) (q (w 0x23c424680f71586 0x19bc5ee477d913e 0x289634686bf132a 0x238446a877d11fd) (w 0x1bdc37e86e710ca 0x3402119c0af0466 0x17b45bd477d8c5e 0x239447780f715a3))) (q (q (w 0x6941254bb3891a 0x1a941b38c5b034b 0x31bc30a8683180f 0x8cc37b8bb318df) (w 0x2ecc63788689767 0x31be28e8a229767 0x27ca546ca8d015d 0x92c6988309050e)) (q (w 0x4b4086822f13e7 0x154407b81851977 0x17b461e4d01815e 0x346623689f2987b) (w 0x185433986a91a01 0x1a0c54686c10d7a 0x2b444674a8d8dee 0x3dc37b848d119a))))) (q (q (q (q (w 0x1bdc3498a8d09fe 0x3dc5bd4a8d8d06 0x2ecc1198a8c95a3 0x6142a889fe951b) (w 0x154465d4b7b815e 0x1b0430a8127030a 0x19cc3548a9f0a3a 0x216c2a8818516f6)) (q (w 0x2bc341869309fe 0xd3a54fc8610dee 0x2a3454f4b7b88da 0x38d46214a8d9766) (w 0x162c088810f0a42 0x16842f6812d1c06 0x18cc71c86dc953f 0x185430987c906be))) (q (q (w 0x1b9c35289650d7a 0x1d4c60c4bb38d12 0x17b42468ad09887 0x32ee16282e095a3) (w 0x27dc38b8bc31431 0xcec19c8111021e 0xea40c28ac3025a 0x17b42d081af0b6a)) (q (w 0x1bf446a80f7015e 0x23ac568889f11e2 0x2a3443288e10466 0x27de12f86568467) (w 0xf9e71b85c107ce 0x2a3637b86671609 0x37ec1f3c3e70b7d 0x183437b8a8d0d26)))) (q (q (q (w 0x27dc2e04a8d8466 0x14c43378bcd1c6e 0x27de30686c10d76 0x2b0e71b825f0b81) (w 0x27de54689f70465 0x2b4635385310d7d 0x31be37e8c6f11a9 0x1afc3378a7b0b7d)) (q (w 0x1544246860d18de 0x235405786e711fe 0x9ec3284a7b8dfa 0x219407b8a7a98df) (w 0x8ce1198a8d13ee 0x15f44a686131b45 0x12343528c190aea 0x25324fbc6f701ee))) (q (q (w 0x19cc35386a91a32 0x43435e86130c2a 0x147407b8185025a 0x147436080af1446) (w 0x1a0c4fb8aab1446 0x20d437b80af0996 0x29ee341869293ef 0x2a3637b84ff89fe)) (q (w 0x212c54689f71081 0x2f7412542338466 0x5ea4fbc66f0d52 0x11bc0624d019a62) (w 0x19bc34e8ddc88df 0x33a667484d49a33 0x2b126d1c18f0b39 0x15b42c94ddd8cfe)))))) (q (q (q (q (q (w 0x34c44004e2388d6 0x391e232858c9c73 0x1d472dc1810265 0x398e38b8ca69cbf) (w 0x6923b7c6a90edd 0x69635f861b1a62 0x35dc2598d6b0969 0x18642a286b89ad7)) (q (w 0x39962ba894c9aef 0x247a733c06f0261 0x328c520859715d2 0x39ae161897c9cd3) (w 0x1dbe35e876f0d81 0x1dba5f0c1f317c1 0x23c21e4e6d8a7a 0x18641d8854508f6))) (q (q (w 0x2f863468be09cdf 0xcdc07385190949 0x2b52252c2cf1422 0x15c46e1451989e6) (w 0xbae16482ea9423 0x38ea218c68b0861 0xc340c44ad589da 0x2b6e3748ada8313)) (q (w 0x20ca504c5ed1411 0x64c6b248338dfa 0x370e37e8dfe9acb 0x2d3a5eec68d17b9) (w 0x15ec3db4b4f872e 0x1d9612987648f6f 0x31c25edc68917b5 0xe546ed4c718d16)))) (q (q (q (w 0xfee1ca83fa9bb7 0x27f26ffc6e70341 0xe5471443938726 0x33166e18cc493fb) (w 0x28626f9c5ed1be5 0xad40634e298bda 0x1c9e3398726818f 0x79a524c7671491)) (q (w 0xb2c12584c307d2 0xb3400a826703aa 0x1afc33c84c70b7a 0xbbc2a182e90ce6) (w 0x1be434d42cb820e 0xbbe6878d90859b 0x1e21fdc04b07f5 0x11d406340798316))) (q (q (w 0x1a6e0c58cdc818f 0x377266ec67f14f9 0x322c1194d0f8df2 0xe8c1e183ea9917) (w 0x2d5e29e8b569b23 0x37762b185290b25 0x33d271dcde71915 0x39c635e86c10d52)) (q (w 0x39ce23686370ca9 0x288c2908e030f81 0x6140968111091a 0xdc412547c18aa2) (w 0x39d60d2866f0d52 0x193273bc3d107dd 0x1a0c34b4e799322 0x264421986b88d2f))))) (q (q (q (q (w 0x310c54e84790c26 0x1a943738d2b06ce 0x1ae671d84cb0d12 0x7946e987c111d5) (w 0x227c6df8e710482 0x288c28e8e3b11e2 0x17ca4c8c0af0aa2 0xea415f87d50f82)) (q (w 0x43425a899112ce 0x123435c88ff025a 0x23c406a81f9113e 0x140405781851c76) (w 0x38ec26584a711aa 0x162671d858881ab 0x38ec432823301aa 0x199c339830881ab))) (q (q (w 0x1ae62b1873c8be7 0x1afa39ec3171ce1 0x1f5628e87c18cde 0x259e5e6864715a1) (w 0xe8c4b38a6507e9 0x14745f08e71096a 0x123454f858b11d6 0x35416482d5113e)) (q (w 0x38ec05781850aa2 0x264656c86be92cf 0x2792511c51d0746 0x12c624684b11b22) (w 0x92c2f9828718dd 0x19bc35482f91a62 0x2f34258851d0d7e 0x183406a8e3b15a2)))) (q (q (q (w 0x43471d896711c2 0x132c2808185025a 0x38ec47f88d5094e 0x192473844b1815e) (w 0x79c0328bc90452 0x22840df8cd903d6 0x24344c28d7b1abe 0x16a42c5851d139e)) (q (w 0xc342a884a705ce 0x61471d884b01aa 0x132c46a85010962 0x38ec47f80af094e) (w 0x2c5c14e40d58b12 0x11ac00b41e79a62 0x2ecc06a42e788ee 0x4fc0bb40d59c76))) (q (q (w 0x16260d682e08963 0xf2a486c05b07dd 0x49c06a43cb80ea 0x235447f855111e2) (w 0x1ac1f749679916 0x19f462d839094cb 0x2a764b3823303fe 0x259e54e8bb312cd)) (q (w 0x25d62be836912e9 0x1662237c0a108dd 0x2cd44b34a9d831e 0x35407581de953f) (w 0x16620efc23312ce 0x77a119c18f0d72 0x3dc43441df953e 0x2a7e2438b9292cf))))))) (q (q (q (q (q (q (w 0x252256cc6f71a3d 0x3dc06a49498cfa 0x77a58bce3b10ca 0x3520efcb17061a) (w 0x35658b81df1882 0x1df45028ad11779 0x18342d28cc70b7e 0x17c447788e50d1a)) (q (w 0x354003884f0bde 0x1f442f887d283bf 0x2f840fa824b0396 0x4ec09e81590612) (w 0xb240aa815702ba 0x1ffa58bc6e10d1a 0x1c58b851d1a6a 0x2c5e5f580d5015e))) (q (q (w 0x7342df8a931449 0x123458b860d0b4a 0x17ac4224a2597d6 0x12ca549cd171086) (w 0x288e24689b11446 0x2c5e42085ef119d 0x2e4e2a88767024d 0x2a4c3068a23162e)) (q (w 0x289606a8007144a 0x15444f281850dd5 0xdac512831a8dd7 0x289606a8691015e) (w 0xd7c1a58ae71525 0x1bac6ad4bb383fe 0x1bac3068a228dd7 0x289407589b10746)))) (q (q (q (w 0x1c2468bb303be 0x1a442658501015e 0x2a120efc4a701aa 0x19541e1827d0182) (w 0x1a340f986311356 0x18c62c087fe8183 0x1c549868d071a 0x23ba3ffc6fd01aa)) (q (w 0x1ffa512c84f0bde 0x77e0ef86fd1b1e 0x1b4c07b836f14b1 0x1104224858d0d9a) (w 0x1ffe246855113ca 0x2c290851f13f9 0x2e24684d700a6 0x12342a889e50ffe))) (q (q (w 0x2ece6ee894094b3 0x279456384491491 0x1a74057848d0aa2 0x28147024a498d7e) (w 0x2dc25e4c5a50efa 0x310e33386a70efa 0x35aa645c60d1ae1 0x3764366865d01ee)) (q (w 0x15444f287ff0b92 0x29623ffc007091a 0x2852663c5510ece 0x353266cc51d0d6e) (w 0x48c2c54d2b88d6 0x135c35e851d0966 0x1b9c5868549091a 0x3540038a930d4a))))) (q (q (q (q (w 0x25042f8894c9a9b 0x35346ad8adb0ac2 0x18b458686851c0e 0x1c54986a50dce) (w 0xe6c3754d4d81aa 0x140418280eb03ea 0x261416489cf143a 0x43452c8e450d1a)) (q (w 0x27943b384d7072a 0x129c2658d5b0aa2 0x171c0ef8691091a 0x35405780071526) (w 0x6046d088088dd7 0x434211893f1c72 0x1cac4d884b3021e 0x17c467f88dd116a))) (q (q (w 0x1bf454981df091a 0x391467586eb0906 0x2bc0038d4d1b7a 0x63c14e4d5f81aa) (w 0x30408685490c2a 0xb0454284d50d82 0x16b41d282e11ca6 0x26c425983a30752)) (q (w 0x18c46af884301ee 0x171c348848d094e 0x120c37e85811526 0x36f47228ceb0dd6) (w 0xa7606a80071a9a 0x92c30a8acf0cad 0xa7412182c90182 0x120c37e8a9303be)))) (q (q (q (w 0x1c6a68dbd0dd6 0x27dc64540c181aa 0x18342df83a305f2 0x310a14ec5a50d1a) (w 0x393c3738c8b140a 0x12342d285bf0746 0x2892318c0c10c1a 0x354003863115ce)) (q (w 0x1a9c5e446318182 0x9346458a490cce 0xe8c257851d0b8e 0x30430685a50b7e) (w 0x27f2375c631091a 0x1d9c26b80530ab6 0x15444f2848f0a42 0x1234257851d0b8e))) (q (q (w 0x2b444b98bc8891f 0x26c407581df091e 0x38dc31885bf0746 0x30430685a50dd6) (w 0x1724005885e891f 0x2e1ca80070892 0x156e33486770605 0x16fc375c3a31915)) (q (w 0xd0430687270ab6 0x3040ef800b0da6 0x135c086876713ca 0x1c2478b170aa2) (w 0x2e06a848d0c62 0x77c4e780eb1445 0x2e00580c10c1a 0x30400586fd1c9d)))))) (q (q (q (q (q (w 0x33ac663400b891a 0x12d407589188183 0xecc20583a30276 0x11e42a28095087a) (w 0x2b445c040958c2a 0x4346e98615012a 0x178c1e183d7150a 0x7b4346848d112a)) (q (w 0x4346bc40958016 0x1afa247c1ed1ba6 0x123c30a8ad11bae 0x398400580af10d2) (w 0x7b473088d9126e 0x234c1af448f8016 0x123a318c6e70696 0x2a1204ac0950cde))) (q (q (w 0x1a341c6448f8786 0x12cc48cc51d11a7 0x25437e848d12ce 0x25604a86fd06ea) (w 0xdd647285eb11dd 0x12cc28e8653180d 0x194e246868901ee 0x259e42e85eb10bd)) (q (w 0x2544b3865306e9 0x233a04ac0d5000e 0xafc503465392e2 0xea47298a8509aa) (w 0x26c425983a30846 0x1a4424684a701ee 0x304468897199d6 0xd0436940c18b8e)))) (q (q (q (w 0x26ac33b86210612 0x135c1e1810d0bca 0x25ce2a8868d13ca 0x27f60f6848d10b6) (w 0x27f406089731199 0x254005848d03da 0x2f3a060c0d5015e 0xe8c1d48dd31ca6)) (q (w 0x25c44d884b307fa 0x1a4424684a701ee 0x120c4e48ceb0b8e 0x2c0f686fd0b02) (w 0x29041c649fd81aa 0x1a340f689fd126e 0x30437e80950016 0x374c086872a93fb))) (q (q (w 0x1bf424189c919fe 0x27f446e888f0182 0x112a060c00b03da 0x2964467444b8326) (w 0x259c67585eb11ce 0x2bc04a80070182 0x1ffc46649fd81aa 0x27f467588db11ba)) (q (w 0x25400380c112ce 0x25c23ffc0d5015e 0x259c04a85eb11ce 0x160406a80070182) (w 0x152453f48db8ffe 0xe140bf836f1a82 0x444087893f15fa 0x12cc39584230a3a))))) (q (q (q (q (w 0x236c46e8cff1362 0x33ac00581f9091a 0x25400380c112ce 0x1ffc37e80d5015e) (w 0x183407b8a22812b 0xdbe37389648183 0x21a2060c0c10129 0x25430680c106de)) (q (w 0xe162e484d486df 0x2e4c087841f127d 0x135c4f28053030a 0x216c429848d0aa2) (w 0x304057836f0b52 0x46c3f640c1812a 0x370c1518e6c86df 0x2c04a80c10dfa))) (q (q (w 0x61c620812c812b 0x43446c8377102a 0xc340c481ed0c62 0x116c28a87f08183) (w 0x1b9c60d8dff0f92 0x14544a0463183fe 0x306c6ff87c908b6 0x1b9c0ff86310bd6)) (q (w 0x3042d383751b62 0x35405780070592 0x25ca060c0950016 0x145600581ed091a) (w 0x14541bb8cc9100d 0x7b418680af0182 0x2540058189021a 0x1ef424781e88a2b)))) (q (q (q (w 0x1a34086851501d6 0x254005830d0312 0xfec2208d9a891f 0x4cc4f287670b1a) (w 0x4b42c5810f0a42 0xe9c24681851362 0x1c32980af0aa2 0x2c1868c4101aa)) (q (w 0x2be24780c1012a 0x299c418866f0dd5 0x2c24680af038e 0x2e2c12540af812a) (w 0x43401489c08183 0xa8c114806b025e 0x36cc18680c103ca 0x3104259851d0dfa))) (q (q (w 0x25418680af091a 0x5c1d0400b8016 0x1af2014c01b003a 0x297455c40958cde) (w 0x35647f80af9176 0x190445b8b650d7d 0x162c28e8e710dee 0x14c42a18142874f)) (q (w 0x123e346838d1346 0x190456883af1119 0x22dc3be85e1074e 0x1df42478a210dee) (w 0x614346800b17ba 0x185454b43a78aa2 0x185471c448f8d76 0x1bdc18d88b7120a)))))))) (q (q (q (q (q (q (q (w 0x2c26b810d091e 0xe9c33786770aa2 0x1bdc55c43a786d6 0x18c646a88ad0a2b) (w 0x21944258e0f11c1 0x15445bf838c8dd7 0x2c3468e6101aa 0x19043e0472b830a)) (q (w 0x7d41eb89ab0bca 0x150c07f81051142 0xe323e4c6f70d1a 0x18c468788b70a6a) (w 0xe36005868d0e56 0x398406a87c9074d 0x1a3437e8631116e 0x3561c686f70016))) (q (q (w 0x1bdc06a86630dd5 0xce43b240d5871a 0x1b3407d89ea871b 0x2ff473843a79222) (w 0x4b2318c8070a86 0x6dc44446eb821e 0x1352395c01305c6 0x1e743d08cf30a0e)) (q (w 0x141c08884d68f93 0x22b23ffc7a10f92 0x78a46dc8b71a1e 0x18341f341e38092) (w 0xf9e2d28ad90dee 0x16944aa493f81aa 0x25c600588b712ab 0x13e45a2803d1955)))) (q (q (q (w 0x27ae2d283b513b6 0x35606a893f12e1 0x1bee43786fb1c3d 0x24fe07f849d1331) (w 0x39524b8c07b0f19 0x1bea4fec1f507ae 0x35433f800b0a2a 0x15242a882448df7)) (q (w 0x216c18982cc848b 0x2aaa166c85710a2 0x109a503c549065a 0x1b02213c5490aa2) (w 0x2ce44084a218a86 0xaf41c54a239c22 0x288e511884a944b 0x21f2524c03d0991))) (q (q (w 0x288e37d80d51446 0x22dc380853511a5 0xa941314a598016 0x296446a42a58716) (w 0x35437d8a2310fa 0x1bee73088ba81ab 0x14fc5c08a291c71 0x163c23186fb0a5a)) (q (w 0x288e005851d1a6a 0x1c5c2a887330ddd 0x2c44188b30df6 0xdf410082e294b3) (w 0x2bf62a88726959f 0x4b40868a2311a5 0x354348836b0636 0x109e213858a9447))))) (q (q (q (q (w 0x15441968b391029 0x109c708858b0a92 0x162a213ca231232 0x109c41b8a071232) (w 0x2202213ca230996 0x7cc0fd83630952 0x150c4d788750ede 0x21bc428831b1cb2)) (q (w 0x7ee0c286910016 0x2eaa254ca251005 0x24661a984a9144a 0x2462254c3530951) (w 0xa9c1c549198016 0x24641a98a079ce2 0x7ee0c1817f03f6 0x1fe41a985430549))) (q (q (w 0x2c0fd883d106e 0x109c0c1818502fe 0x34d437d41fb81aa 0x14742a1800b10de) (w 0x246630a8904884f 0x1a3440083030ce6 0x2f0a511c6910636 0x264c38b8a258672)) (q (w 0x104c47c88a706f2 0xd043398afd12ba 0x308c71c441386ce 0xc0c3398c2292bb) (w 0x104c6114b458d1a 0x22d42138e39168a 0x434087813300e6 0x354348831b025a)))) (q (q (q (w 0x2c2a1883c884f 0x2dfe339895c968b 0x213c57ecafd12b9 0x4345a28b7f12a2) (w 0x1a4418d8427025a 0x109e0fd86ff01aa 0x288c1b38afd1101 0x2c43785430636)) (q (w 0x4140ab4b458d22 0x4543f08b7f8116 0x21bc2a18b450236 0x6140bf800b0ffa) (w 0xf5c4b84b458306 0x11246ed497183ea 0x35437f8b449703 0x2e120fdc42703f6))) (q (q (w 0x329c45d84278522 0x21bc38b8acf11d2 0x2d1644188b3115a 0x19cc18286150501) (w 0x25435e86c10ce2 0x1cc5a285430d1a 0x43c086831b0016 0xa0634881330222)) (q (w 0x2d1671c861519c9 0x2c140883d1082 0xa06348831b021a 0x2b3c38b83390ddd) (w 0x237c468888b0e96 0x43c0398a8b0dfa 0x1bbe14081330222 0xa0437786fd1081)))))) (q (q (q (q (q (w 0x39a2140c0d503f6 0x1d43fd8193154e 0x20d442d84f90266 0x7ec005828110ae) (w 0x17c441d4281825a 0x1b0445786070ddf 0x38e4120853d0ede 0x2d143184acf915a)) (q (w 0x35b443a46318302 0x21cc72c8535135e 0x1a4418d8acf0c62 0x2b3e37e88ac8c63) (w 0x1fcc061866f160d 0x4140b6895d056a 0x2acc046815702a6 0x201c71c85431446))) (q (q (w 0x1bf434686910636 0x237c0bf81811447 0x2c0fd8631159e 0x2c1e06a810d0502) (w 0x216c5a2c6fd1689 0x7ec0868b0710ae 0x354348831b0016 0x22c0b780c4960f)) (q (w 0x45429e87d919f6 0x200c24286310236 0xa040bf81fb115a 0x2c1c097807500d6) (w 0x36b20b7c0d50016 0x150c5bf4b8589f2 0x33d25c5c8070656 0x1af433986a915ea)))) (q (q (q (w 0x18c45c5853519ca 0x5fc18d81fb02de 0x2c1c09780750502 0x5be06a86910016) (w 0x288a318c00b159d 0x38aa511c07502fe 0x24840a982e1011e 0x16542a4856302d6)) (q (w 0x22120b5cd2b090a 0x27ac0b5801f020a 0x5ae03a853509f2 0x248426c84471bb5) (w 0x5aa442c663058a 0x288c5c5811b022a 0x5fc0fd816f0c62 0x2c1c09780750502))) (q (q (w 0x122c5d2416b81aa 0x16542a4891f09ae 0x1fec29a84f9090a 0x1d40b5885710b6) (w 0x2c0fd8b07025e 0x3120b5c28102fe 0x5be09f81691772 0x22c082806b029e)) (q (w 0x2d140868ccb025e 0x21040c085350ff2 0x7ec0b5883d106e 0x354348831b0016) (w 0x5ea0a7c28102fe 0xa062b6816b8142 0x181c3778d6d115d 0x20f442b853d0c02))))) (q (q (q (q (w 0x18c600588ad0016 0x288e5598b7f0fe5 0x32a567c5a513b5 0x2c1e050817b08a2) (w 0x1af413181f30be5 0x150c37f82638716 0x53c318810d06a6 0x23325a2c0d503f6)) (q (w 0xb840d381af159e 0x171c0978073110a 0x2afc0994b93916a 0x2e4c5a2817f0322) (w 0x53c318884110b6 0x98a55fc0d503f6 0x1c0429a810d06a6 0x2e144f58808968b))) (q (q (w 0x1cc44282e1035e 0x171c5a2812f00ea 0x221645a87010a6a 0x4bc03a8b850ff5) (w 0x1c0429a8885168a 0x19c427c8cf0910b 0x332c38085350d7a 0x14d4380835304c6)) (q (w 0x18c455f8195110a 0x3560a780d503f6 0x53e1c48ddf071d 0x19c43538ba51119) (w 0x1aec133822283f7 0xbfc3398381069a 0x2a3c0f683111afe 0x3ec1a286a28447)))) (q (q (q (w 0x196c249891105be 0x25cc399841f0cc6 0x15244ff40fb8aa2 0x3ec45d86a51832) (w 0x215c456886f030a 0x98e00588831166 0x98c1c0c54311a5 0x61407d426383da)) (q (w 0x220c45988ad0df6 0xf5c44a43898016 0x1afc0e0866f0fda 0x2acc1578615044a) (w 0x3ea1c7c1ed1ba6 0x15443b38973072e 0xe242a1838e81f7 0x4cc035812d021a))) (q (q (w 0x3ee0f6818501f6 0x1a742f98b6b0bc5 0x374c30a86bf0cde 0x1a6c403438f8d1a) (w 0xcac09681050302 0xe242a1838f021a 0x3ec54580fb03da 0x124c1d340fb8dce)) (q (w 0x154420f89730cb6 0x214c42d8869030a 0x171c37380fb10c2 0x3ee06a826303da) (w 0x18844d5891b1511 0x196c48886cd0682 0xe26346855112e6 0x3ec43981ed00ae))))))) (q (q (q (q (q (q (w 0x50a02bc0d504c6 0x268c35e87470d4e 0xe0407dc53d031e 0x2252131c00b0dfa) (w 0x15a1d3c3a1073a 0x63c0b7405784c6 0x329c395416f8116 0xb8c0da888884c7)) (q (w 0x4b408682228c63 0x15c37f8a8f02fe 0x9c2da405781aa 0x2e943388ca881ab) (w 0xa4c4c942238c26 0x1a6e0f683888cb7 0x26f2351c2c305bd 0x283c17146bb81fe))) (q (q (w 0x13e46a348858676 0x122c1ff8894916b 0x19d46e08de287ff 0x2d347388bdd11a7) (w 0x17a2488c5430d1a 0x19bc339869d16ce 0x362a2f4c69d183a 0x244248dc535031e)) (q (w 0xe6a4b9c05701d6 0xefc1dd801b003a 0xefe0f98e708777 0x2c4b980fb1159) (w 0xefc2f486bc81f7 0x150c2f4c551077f 0x14742f4497381f6 0x25cc43781850b16)))) (q (q (q (w 0x3ee00580fb0aa2 0x13521d3c115074d 0xe3a1cbc395072e 0x378c1ff438f83da) (w 0x43419583b7098e 0x2c4568543071e 0x2e2c4b88a22871f 0xffe2a188070316)) (q (w 0x4c41a281111cc5 0xa6c0c0837b06fa 0xe3c42083ff00ea 0x1bf444588ad11a2) (w 0x3cc075800b11be 0xe3e07d805701da 0x19d42f186410d7d 0x12c6ed43ff8ce2))) (q (q (w 0x136c4b0844912e3 0x154407680f3024a 0x26f60868afc92e7 0x171c4b981850262) (w 0x92413085ae93d7 0x121c0ab86bb16fe 0x9262a187fd172a 0x150c12489bd1485)) (q (w 0x7cc2a189eb106e 0x92634d80eb0712 0x44471c824d14b1 0x6144b98131021a) (w 0xc6c124886f107a 0x171c005838f0d36 0x92602b80ed01e6 0x50a1c7c18f04b9))))) (q (q (q (q (w 0x55c28b843b0efa 0x180409b809502a2 0x2e0209bc53d0336 0x197c36689e50daa) (w 0x6bc2f885b30cb2 0x15440058607126a 0x5fc0c184a88a2f 0x145c640851d0b16)) (q (w 0x22b42a88979107a 0x2c1c0868d026e 0x3b407980eb0b8e 0xa9209bc24900ae) (w 0x55c70a8913069a 0x36ac3be888c854b 0x1af433886a7098e 0x22dc3468543012a))) (q (q (w 0x15c075800b026e 0x4de24584d6812b 0x25612486ff0129 0x399a1c0c10d164d) (w 0x124c60144a98222 0x290c26b89610892 0x107c4de855109b6 0x1a6c18d88350b1a)) (q (w 0x2a9c2a881850a86 0x218442b885101f6 0x3ee04a800b10a6 0x180435e82a516c9) (w 0x3ac2a187010336 0x11260058857054b 0x216c1228543077d 0x3ec1b586ff0892)))) (q (q (q (w 0x171c005809510ae 0x126c530409580ae 0x53a07dc5430d4e 0x53e3808535032a) (w 0x254122c4fd15b1 0x112600588da877f 0x346417882f5091d 0x25437b8cdd0712)) (q (w 0x1a441df84490aa2 0x36940a14095812a 0xde41a18bc285e3 0x1a9458843bf86fa) (w 0x246c247c8d90893 0x50a28bc0951516 0x2c3456d85610342 0x22ec45686a50d0a))) (q (q (w 0x2540058a8b0a2e 0x13642a789708343 0xebc263451789ae 0x2dc43208ad08b5f) (w 0xf841d789371356 0x24441ff8999098e 0x150c730868d03da 0x23cc1f0890287ff)) (q (w 0x122c0c58999098e 0x4c45218517102a 0x16ce73085430b8e 0x257433984130605) (w 0x6142d9810d0222 0x3b407988810636 0xffc42785430d1a 0x398402b80eb0342)))))) (q (q (q (q (q (w 0x6345034057812a 0xffe37f81a186a6 0x2c37d854300ae 0x9161228057812a) (w 0x18e4209c57d1b99 0x16cc5d182f08b67 0x91445d86e50d4a 0x15e02b80950016)) (q (w 0x15f4122c53f069d 0x1b9c58686bd0aea 0x21a400588570d4a 0x91202bc057012a) (w 0x124c26b42458a5a 0xd5c50342f18aaa 0x14fe0c588f286af 0x131a062c09b0189))) (q (q (w 0x37d446645b3893a 0xb8a372c6070c1a 0x1bee0d7886d1592 0x236e17182c51815) (w 0x240e296849b0981 0x2bfa0d0c5430341 0x5ea488c48b0cbe 0x27c583817313ae)) (q (w 0x257617788689227 0xd8468a496199a6 0x104a1b0cb630e76 0x1a9c1dd44138c66) (w 0x2152304ccad0c12 0x19c430384c70746 0x3ac35e86c110ab 0x215435e4971935e)))) (q (q (q (w 0x14d44d780eb19ca 0x2c324b9c5f110ab 0x25cc4a649798ac2 0x5fc54c49739282) (w 0x14d427c8d8b167e 0x26f61ad8d149333 0xdc46928d630495 0x275e306866f0d52)) (q (w 0x14d4738819506ad 0x25b629a896c86af 0x1cea4f5cddd16e1 0x13e42418ddd0446) (w 0x15b41c749ff8a6a 0x275c304438f8a6a 0x281e09b84c693af 0x2142507c4f91151))) (q (q (w 0x181c61e4a2390aa 0x2a2600d839e94b3 0x24fc30186711aee 0x2a6629a83bb1afa) (w 0x216a55fc0a308c1 0x181c4b24ac985de 0x20d256cc1af17ce 0x15c4774adb85de)) (q (w 0x2bfe1918dfc95fb 0x150c4b84b118cc6 0x2202593c8411ab6 0xbbc42e496192c2) (w 0x2d360d08836968b 0x162c605851d1bc1 0x21da5b1c00b083e 0x18b44934b6799a6))))) (q (q (q (q (w 0x161c2318b670696 0x249e56c89470a3a 0x135c36a80d116c5 0x14744d780eb1222) (w 0x2b660d785f10b16 0x60c1a98bdf0715 0x249c4408ad902fe 0x2bf452c8a208717)) (q (w 0x6bc1c585491832 0x258466988508717 0xd821c5cb4d0716 0x282c296887b062e) (w 0x25846698c830d4a 0x135a18bc38b05aa 0x26bc07589110246 0x2b642a181af0be2))) (q (q (w 0xbbc42843618aa2 0xc5c5a683610342 0xc5c0d08874862f 0xc5c59388cc862f) (w 0x399218bc3171592 0x320c1b38c191a2a 0x10943d24361909e 0x1b543888d93187a)) (q (w 0x244407980ed11de 0x251c4d780eb00ae 0xb542a7854b0a86 0x17c40d782971a06) (w 0xe2e0c28ad8852f 0xa5e18b8361052e 0xa5e14b844912b9 0x1cac3b282d917cd)))) (q (q (q (w 0x181c5f342d986fa 0x14c16c82d70d82 0x1a7c4f284d70cca 0x16846228de90926) (w 0x1ccc3b38d050016 0x154420f858b0b1a 0x9b42f48a93108a 0xe2c2a181851ce2)) (q (w 0x1cc66843618aa2 0x1b06612832f0717 0xcbc0d580d519a1 0x168433280d7184a) (w 0x14c17785e910be 0x26d44f284d7068a 0x8d46f484930d3e 0x16342c5841f0a3a))) (q (q (w 0x1ccc3b38d050016 0xd8456d85f10aa2 0x35e18b8297030a 0xc6c14bc7270d79) (w 0x37a424984d7021a 0x163420f851d046a 0x1a4400582d50b16 0x61444788dd06d6)) (q (w 0x11244728b450aa2 0x42206bc31701ae 0x25c45644109876e 0x35c4668d5b1082) (w 0x150c4bd40d78a86 0xaa412540d781ae 0xd041958308862f 0xd860f18206865f))))))))) (q (q (q (q (q (q (q (q (w 0x107c25e8235185d 0xa5414d83790b1a 0x35a2f4c55106fa 0x316236ac581196e) (w 0x1ed438b887b9b8e 0x26d41a28185194e 0x1ed624984d7021e 0x7545f380211bb5)) (q (w 0x2fac126825504b6 0x1ed441a8b8d020e 0x8d439988471072 0x26d41a281850b1a) (w 0x135c08789e500a6 0x315a488c8430926 0x25409288451b72 0x20e400582d50e56))) (q (q (w 0x376a493c185108e 0x16e45f38db9004e 0x20d40838beb034e 0x24441be8765124e) (w 0x14c4da83450e66 0x124c26b810f13ca 0x107c2c682351bd2 0x1b5469a8847030a)) (q (w 0x2aac0058839109e 0x132c2c080d70dce 0x1f2451849119086 0xd1402989110bd6) (w 0x26d46ec89e509ae 0x163411a8de90926 0x2aac0c28d35083e 0x2c26586e7109e)))) (q (q (q (w 0x211c41c858101ae 0x2e6236ac6d51086 0xebc21e491198be 0x1cbc600873b0c0e) (w 0x2e540ad8e1108c2 0x1b840ab815502be 0x21d4428810717d6 0x34e45f3415b8a86)) (q (w 0x92418d88770e4e 0x43c0ad82d5035e 0x18841e18053021a 0x124c6ec89e509ae) (w 0x118c11a8b990a06 0x2c20f858b0b1a 0x21d42f885510d22 0x1b5463283f910f2))) (q (q (w 0x56e2c080d70dfe 0x21440afc1071611 0x1c9c48242498a86 0x2f9c3f086070236) (w 0xc6c43b86bb16fe 0x92416a81af012a 0x56c0bf81830ffa 0xfe443a85510a86)) (q (w 0x160406b86910dfe 0x236c43640958daa 0x318a0adc1af12d2 0xafc096813100de) (w 0x21b60398aa08493 0x162c2c381831805 0x163246dc3971732 0x8c43e44927846a))))) (q (q (q (q (w 0x17c42f48ca706da 0x8c62c6858b068a 0x101a3e4c76711f1 0x290c23442498492) (w 0x9243d682bf0b1e 0x236a124c771080e 0x35c37387c90016 0x9c3ed47ad8b02)) (q (w 0x23bc5048df31b72 0xb540ad833b00ae 0xa6c49647db8016 0x55c0c5881511b7) (w 0x41c5f581a70dc2 0x28c23edc7db10d2 0x19942d0892d8ffe 0x376421382310d82))) (q (q (w 0x43c3ed8733136a 0x17c42c5851d0a12 0x135c02987c9072e 0x1eb4538849309aa) (w 0x2542c080d70dce 0x8c604a81850daa 0x136c088810f0fb5 0x163411a851d0882)) (q (w 0x1b542f880950b16 0xe5c2c080d70dce 0x150c0af42318462 0x2540c2823082bf) (w 0x8d60c2841e8463 0x3002118c0950462 0x1cc5cd813314a2 0x21a2124c5f10492)))) (q (q (q (w 0x1b060d381af0e72 0x163c210841d0b71 0x61412486c11222 0x153c2a588a711f2) (w 0x2c37382310aa2 0x17c404a858101ae 0x154449342318daa 0x6143da85e88493)) (q (w 0x154424984d70222 0x69c46d88088b73 0x41c0af8beb0316 0x16345cc85b910ba) (w 0x9242a8800b0b16 0x35c37388e5030a 0x25446e888f0b02 0x1f4a2dcc2310daa))) (q (q (w 0x2f8412581f50396 0x56409e813b0612 0xb24370815502ba 0x41c0af8beb0d1a) (w 0x150c2dc8a9300ae 0x23942a882350462 0x2542c080d70dce 0x30ac36640958462)) (q (w 0x8c646282dc82bb 0x241211ac2a91225 0xed416ec5bf0cde 0x25604a85b98c1a) (w 0x17a647c834b11cd 0x1822360c6ff1a85 0x193c231845318ce 0x183437f82b90d82)))))) (q (q (q (q (q (w 0x1b0c1fc844888a7 0x3cc076871a8893 0x193e373873c8c13 0x1b5644083f90341) (w 0x76239ece271931 0x1bfc15c8e711392 0xed41f741d988a6 0x197c26685d288a7)) (q (w 0xb2e18682ca8f5b 0x4c424a80f30e3d 0xf1c1cb84d7025a 0x3cc63147db89b6) (w 0xe5c26b812d0926 0x21ea447c41f0b16 0x1e143c3870f0f66 0x43c33282c3068e))) (q (q (w 0x135413c85cb0222 0x14244da8dd909ae 0x1b544938de90926 0x1f242c6858b083e) (w 0x9e6224800b072e 0x162c231851d03b1 0x9e442880950b1a 0x2540ec887684f3)) (q (w 0x162c28e858d08c6 0x2a220ecc27900ae 0x12c4474279802e 0x1f6c09884db08ca) (w 0x31146f444498b1a 0x282a2e5c65f0926 0x38ca36ac58b0a3a 0x135c26d80230096)))) (q (q (q (w 0x8e1cb8131025a 0x35655081b701a9 0x1e5c3ef8c4f04ad 0x6de2d080d50e36) (w 0x12f412bcaa10e2d 0x2bbc4048c990156 0x1ed4559837d051e 0x16341cb88e5136a)) (q (w 0x19a46c047878f92 0x17142df821f0426 0x1e1c30683b508a6 0x4440db810d08c6) (w 0x11240878de90786 0x1f241cb809503f2 0xf142c5858d083e 0x2c2e584d50016))) (q (q (w 0x162c2c6841f072e 0x326462c41b78f92 0x1d6c61287b11c4e 0x142c73a42138cca) (w 0x84a1e2c85d1266 0x18841e284930b42 0x14244da8dd9068a 0x14742c684631bd2)) (q (w 0x43c39982490b16 0xe5c20f800b0046 0x1b543e481b710d2 0x18a2011c1d9012a) (w 0x37a44da8dd9068a 0x23bc12487ff0fd2 0x107c01188e70daa 0x7641cb858d0b16))))) (q (q (q (q (w 0x1432011c0570016 0x134c15f8025103e 0x6de3ab812d0266 0x6dc07980ed11ed) (w 0x7661968878836f 0x84e01185491835 0x13343d68d750bad 0x101c3f181b70cbe)) (q (w 0x294146432d8ee6 0x79415183630c6e 0x2dc462b88e51cea 0x1474211842901f6) (w 0x15442a480950b1e 0x30221e2c41b0046 0x2140c588e5076a 0x107440a8c570576))) (q (q (w 0xf1423184670842 0x84c47c88a7065a 0x15c04a81f90996 0x8c2a5854f0aa2) (w 0x8c2a885491642 0x84c60d88ee8427 0x15c01185490aa2 0xdba011c0950596)) (q (w 0xc444d94213822a 0x5fc54f432d82fe 0x1e4323899486df 0x3fc3f0807f1926) (w 0xdbc4798e71020a 0xcb43fe85430576 0x60c0c2817f012a 0x18846ec40238046)))) (q (q (q (w 0x107c2318b990caa 0x249c3e4858d0b16 0x378c2df40798aa2 0x37642e489e480ff) (w 0xed4418432d8926 0x21dc2f5887486df 0x15441cb8078878b 0x334c5c3837502fe)) (q (w 0xf1418882b90dfe 0x1e601180950016 0x35ca214c6ff1781 0xe146ec44498a86) (w 0x107c5cc43858926 0x154449384d38b16 0x150c54f81a48a13 0x14240bf81830ffa))) (q (q (w 0x11244408551070a 0x10a4435887910ee 0x18341da85bf0cde 0x8c04a800b00f2) (w 0x62408d83a680f3 0x1e40d2c05705d6 0x5c1cf4079812a 0xe141a2892c8a17)) (q (w 0x107c28489b51bb2 0x1d9c6828d350b1a 0x8ec1ba85510492 0x1e401181850016) (w 0x156c10883088047 0xe8203cc6770cd2 0x3fc03c823b8236 0x16fc2a18de31a62))))))) (q (q (q (q (q (q (w 0xed454386f51062 0x15c04a80230c1a 0x21d2011c0950596 0x1bf417740959446) (w 0x152409b89988a13 0x1b3a09bc5351b6a 0x1a7438a83450c4a 0xcec6f989050fae)) (q (w 0x30f4212815b0672 0x6bc5048e3d0dca 0x8c468800b0b42 0x14342dc88cc8a1b) (w 0x237c545884110b6 0x1fa06bc02301ae 0x36e203fc60d076a 0x16d40bf8c3d084a))) (q (q (w 0x23340af81a70b42 0x2c083807f17d6 0x57a286c0231082 0x201c083818b00fe) (w 0x8c420850d00ea 0x23340d3836e80ff 0x1fc0118e3d1b2e 0x35c2a180231082)) (q (w 0x1fe01188cf162e 0x213a04ac6fd0129 0x65441b40d79416 0xdbc0ca809486df) (w 0x14d437e8d8b1526 0xed473c409580fe 0xbbc04a436f8c1a 0x1bf427c848306de)))) (q (q (q (w 0x35a04ac4cb00fe 0x184c4b940d78a6a 0x1c9c7118ddd1952 0x35c18d8137021a) (w 0x120c27c8691106a 0x14d437e8db50a92 0x21543e340d786d6 0x43414b86fd0642)) (q (w 0x1a4406b831b026e 0x1bf46da85490046 0x88a06bc36b0a6a 0x35a111c4f90a6a) (w 0xdbc549809505de 0x1fc37e84f90906 0x126c531407f8996 0x35e08d8308812b))) (q (q (w 0x8c46f838f13fd 0x237c0d08872852f 0x237c1ab83218046 0xa5c19043578046) (w 0xb14387429786ae 0x1b240f086650e9e 0x2a2c24743579092 0x3264403436f8046)) (q (w 0xfbc25e8ca7090e 0x20ac08783c30e2e 0x234444584d709aa 0xf1c1ab448f868a) (w 0x123c3658b231276 0x131a286c5a11116 0xedc286848b020a 0x14360fc80210106))))) (q (q (q (q (w 0x1b341e3865d15fd 0xd141a18b231276 0x13544158b108b73 0x1baa2e4c5d109b6) (w 0x35438b85cb81da 0x7ac3c688070302 0xcac4458ab30fe6 0x16d41d1848e8c53)) (q (w 0xc8c0da80f30cc6 0x222c31484bd04c6 0x17242eb83c70786 0x23441a183450b72) (w 0x1fca247c5a103f2 0x16ce03e83e90b66 0xd5c6fe80f30025 0x2c8c49d87ad078e))) (q (q (w 0xd141a185a10d96 0x201c0758e5a86af 0x123c03580850b66 0x2344445850d06ae) (w 0x4043de45b383f2 0x18ec19587f3135a 0x2f92080c30d05d6 0x1fcc403849d0302)) (q (w 0x123c035807d010a 0x23441ab850d0b66 0x216c2a181f91116 0xbae01183410202) (w 0xc8c415810f1bd5 0x1ccc53f89cb0c4a 0x11e400b43578da6 0x20ac302448f88da)))) (q (q (q (w 0x123c1f783c309b2 0x842d0848b0936 0xedc08284c7076e 0xd5a26cc1f90106) (w 0x101a1abca7f14a6 0x60400d81b70836 0x1e3403488070146 0x234444583c3099a)) (q (w 0xf442368abe836f 0x1d3c3b9841b1c0a 0x6dc49d8b9f0c42 0x15242ab855501f6) (w 0x11403e81eb06ae 0x13641958ab30fe6 0x1684468888b03f2 0x4020dbc2eb0046))) (q (q (w 0x150c0db410197da 0x23341b7810110b6 0x25b44f541018046 0xe3c27c82230906) (w 0x1fc14b81010dfa 0x12541918d84836f 0xb62175c4d71242 0x48c2da8be7084a)) (q (w 0x12f46538263036a 0x43c26887170cca 0x17242eb83c705d6 0x16843b385b90d8e) (w 0xe5a091c3450686 0x98e241800d1a5e 0x5fc1cb80d50245 0x16846da8d8b0a92)))))) (q (q (q (q (q (w 0x48e3b3835681ab 0xb6c33284cf0259 0x1af444e869d05ae 0xdec1bc8c390672) (w 0x3ec6e542d78b42 0x33f412e859908fa 0x155416b817f0302 0x14d409185490aae)) (q (w 0x1bf413180d50dfa 0x26b406040d58a6a 0x4344e4891f061a 0x4dc11184831b6a) (w 0x3061a086fd0a6a 0xdec310828f131d 0x362c2a4817f0da6 0x7e406a80c11b6a))) (q (q (w 0x1fc08086fd0a6a 0x2eca060c297036e 0x13e411184831c46 0x30406ac6fd0a6a) (w 0x30614b807f0202 0x30432985eb01a9 0xf1c26d40c18046 0x12546dd40d58222)) (q (w 0x2d60cc80b48203 0x1bf429a89d70ebd 0x171419580788247 0xd8c3068a870b7e) (w 0x8c2a183b51cea 0x1fe03f80c10246 0x3061a281110e55 0x8c46786fd1235)))) (q (q (q (w 0x158c3f8407f80fe 0x115422c81788247 0x6de7138b8c826f 0x201a131c05700fd) (w 0x1ce40c581a711b6 0x1fc420805702be 0x98a0afc3210046 0x356a0afc15f0596)) (q (w 0x1fc011815f034a 0x19d433588268047 0x8c284826282bf 0x35e0fa80d68047) (w 0x7b4186868d1c99 0x8c4aa807e834b 0x1fe16a80568047 0x98e2b384f309c1))) (q (q (w 0x2f742f08a270495 0x38c433786ab0d5a 0xd54379862d0e52 0xd9c2f488f4852f) (w 0xc3c66d42cb91f2 0xb663768ab885af 0x6c00b801d0f99 0x23d427b894885d7)) (q (w 0x1e8c0798c308643 0x384406888fb0e1e 0x101411e85fd1486 0x2a02191c8970bf6) (w 0xc8c234858d0a92 0x1e6c3ab87b103c2 0x1541e487990f3e 0x8e420085d30baa))))) (q (q (q (q (w 0x23d42fd85f907fa 0x2b9c46e43238596 0x23c447a83230bd6 0xb2c46188f90642) (w 0x6142bd81d88597 0x230c47c88f50596 0x6c00b87cc83b3 0x382c6b386bd0a72)) (q (w 0xb2e2b386a50d1e 0xb2a190c4f311a1 0x1a3c6cc86e908ae 0x174a165cb0f0ace) (w 0xb2c47a43238bde 0x1382165c8d10642 0xb2a190c49909da 0x23e446181d9023e))) (q (q (w 0xb2e0c3833483b3 0xd5e1a085490da5 0x17ec2fc85ef0ba9 0x3dc4ab88b286df) (w 0x18bc5a1438f81d6 0xf1e08f84e8872f 0x29546b743fd9186 0x11a61e988e688b3)) (q (w 0x1f3a24ac11f1575 0x10042ac83470f12 0x8f62028239047a 0x1f32200c4f31c15) (w 0xc344c18401159a 0x14e417544018592 0x1bf473842eb8a52 0x1b3c1a0830903e6)))) (q (q (q (w 0xb2434785f90bfa 0xdbc0ed8458880b 0x17e42fe840511ce 0x1004423811f0592) (w 0x384c181440185d6 0x237418d86fd0c1a 0x1a442fb81f90dde 0x3922202c36b10c2)) (q (w 0x1166461868f023e 0x176c1e184f31675 0x8640ed81ed11ce 0x211c22c83030612) (w 0x1f241a0823d080a 0x21841c7811f0d9e 0x17ec2fc85fd0802 0x7642c086c30d1e))) (q (q (w 0xff447a82eb1186 0x13d437c86928433 0x1a3c47a821911e2 0x86646185691186) (w 0x8f608c81210f99 0x1b3c1a0811f0605 0xbae34785f90bfa 0x14b411e8b9109cd)) (q (w 0x1e9c4988d3309de 0x13aa11ec4990d1e 0x239c1e9829d0916 0xc2445981db06de) (w 0x1408f88f5047a 0xc341a08549108e 0x17f417586cf0f92 0x1b0c461868f0bf2)))))))) (q (q (q (q (q (q (w 0xb5c461423d8592 0xa7411e88f0853b 0xdbc234423d91a2 0xbfc33c81db09d6) (w 0x1b3c1a0868f05d6 0x47c2a485f90bfa 0xc6a14ec6c30f92 0x203447a829d1672)) (q (w 0x3dc34888471c22 0x15243478c0f1166 0x218436187c9023e 0xf0c5d68a66853b) (w 0x239c2f585db11ba 0x76c0f680df0422 0x37e34785fb0bf2 0x1994012849116d1))) (q (q (w 0x37c6b782c105c2 0x4b409988f5008e 0x17ec1888879030a 0x17f43678341112e) (w 0x303c45980f70bf2 0x1f2408f85490d1e 0x8f414e88610d86 0x230c0ec821911a2)) (q (w 0x239c1e185da81bf 0x19e40ed81ed09d6 0xa7406f82eb05fe 0x1b3c1a0868f0bf6) (w 0x47c2a485f90bfa 0x764361823d0f92 0x37e461821911a2 0x23d20ecc9e30965)))) (q (q (q (w 0x13dc34786930dee 0x37e46180df11e2 0x102423c863f1bf1 0x1c0c46b42198482) (w 0x69c2cf85c0847b 0x92a14ec2070baa 0x1c1c54742d7856a 0x199c3368afa85d7)) (q (w 0xe3e294894486df 0xff6437802310e1 0x4ca200c3111359 0x19c1844405808e) (w 0x215c005885880cf 0x11a62b08a3a88b3 0x1c0435385290d79 0x2f9c3038600899b))) (q (q (w 0xc2c57c44cf835e 0x8c43244d1951e 0x2e1a166c857059a 0x353a26bc8b70626) (w 0x133c26b44d98a7a 0x2a3c41e88af1162 0x17d426882cd00ae 0xb362c0836b0e02)) (q (w 0x1a5c27c8bc503f5 0x136416680230a6a 0x35620fdc1950e02 0xb361858b7d0e02) (w 0x133e380830b16ae 0x13460d785f10411 0xd3226bc3cd09c1 0xc1417f86731852))))) (q (q (q (q (w 0x17c408f820903b6 0x260403a81af116e 0x20f445788570d1e 0x7ec38088ab1006) (w 0x53e0a7819d099e 0x26945c88ad70735 0x13b46ea8ad51a66 0x26ba26cc4cd0932)) (q (w 0x22fc46385f1054a 0x14d426c8859107e 0x972152c3130e02 0x10ec0a184d98aca) (w 0x3ac300819b02ae 0x22bc2f88701135e 0x20f442b88b70a7a 0x53c18982a51156))) (q (q (w 0x53e26681fb099e 0x1802152c5651151 0x66c26c81430c32 0x7ec45584cd0a7a) (w 0x382c691443b829e 0x2b5454c85650642 0xc86347849909da 0x1c042b68535141d)) (q (w 0x157430c8ce4899f 0x53c21d8321099e 0x10640fd84cd0e02 0x7ee40786ce829f) (w 0x3ac07b8c0d10b1 0x5fc6a243218016 0xb340ce8af9100a 0x106441f87010616)))) (q (q (q (w 0x6760a7800b0642 0x20fc377860d117d 0x181c0ce88590832 0x53c00586010642) (w 0x67434b88c6833b 0x135a0a7c14f0016 0x2baa0cec56509e6 0xe7c3c542cd89e6)) (q (w 0x6c00e80171722 0x1c040cd8ae9059a 0x53c279868f099a 0xe6c5c88364829f) (w 0x13cc00d801d002e 0x157400581428643 0x10ee23e834e8833 0x98a266c55f071d))) (q (q (w 0x2db427442638d0e 0x14bc04a42cd859a 0x18e41ec89d0812b 0x48408c839a899f) (w 0x35bc10a830289af 0x8563478d31023e 0x4b40998047187d 0xd4c4ad44d9993e)) (q (w 0x1a2c1e7839689b7 0x11c0138b4e872f 0x4b409984b70966 0x12402585d689eb) (w 0x300a284c82b0262 0xe7c270450d8526 0x1c4384557873a 0xcd60c083348acb)))))) (q (q (q (q (q (w 0xbaa2d9cc410265 0x8c45642eb832a 0x8c22c45b58016 0x94c10345b990b2) (w 0x98a129c1ab187a 0x34f2131c567123a 0x124425945c98a76 0x174a2f4c0f10bb7)) (q (w 0x422fac5d51922 0x12409745f7823e 0x17f608f81e68bf7 0x36c2300c549045d) (w 0x3d438b46058592 0xb246d7461981de 0x18e623d83ee8c53 0x3232323c0ed0e1d))) (q (q (w 0x312336c5a11092 0x19b44be469780f6 0x1b5627e882e8d8f 0x2072372c67f14bd) (w 0x99e120825f04ce 0x22ec47f8a450441 0x1c061da81d68ddf 0x2402387c1951945)) (q (w 0x33c438047298a86 0x10452447018982 0x1c041da8d0c8e73 0xb54394873903ae) (w 0xfd20ebc8ff09fa 0x45c5e34701891e 0x1bbc36a81d68e53 0x92a0ebc8bb11fe)))) (q (q (q (w 0x1fb236ac737059e 0x13bc24c89a501fe 0x1bbe45d82fd007a 0x1cde2a0852f002d) (w 0x1ce634583d915a5 0x257c47783751285 0xe8c4728499034e 0x1bbc27780410e52)) (q (w 0x13021bac8bb03ae 0x126448086ef8a86 0x22ec27788bb06ea 0x1d6e2d2889086eb) (w 0x38e06e80e30299 0x232c3afc0231201 0x75e0eb88bb06ea 0x16521bac49d18fd))) (q (q (w 0x157c6b3459589f2 0xeee2b983ba8abf 0x130a3c3c3d306c9 0x9ec3c647898a5e) (w 0x1e2e04d89d91226 0x279a2cac5370b29 0x93c171478d89ee 0x1bc462a424f84a2)) (q (w 0x1e8e30b8ccc8f2f 0x1eb61e9805710b1 0x1ec65c883cd002d 0x1444228842f069d) (w 0x1ece293834e885f 0x219c253878d08b1 0x15cc3d884e688b3 0x47c24c8d33181e))))) (q (q (w 0x1ed6341851489cf 0x116622c885710ce 0xd3c04784811909 0x29fa31bc18b0c6e) (w 0x11c421d45858b0a 0x1f1e12883788877 0x242a24ac68f0929 0x2f623e4c67d1616)) (q (w 0x13dc4f747cd8af6 0x1f6e0c187fa8f9f 0x32c23e6c6870f99 0x4f40a647ff88f2) (w 0x14641d7834e901b 0x1ce624c87390f0e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,136349576364152),(5,16979255381),(6,14563614787),(7,9150521906049252991096),(8,140199679279254),(9,454899300049461268),(11,119860593524869),(13,119860593524871),(14,119860593524883),(15,657604719426961424),(17,139102516093015),(20,124809201172684),(21,722987208043732520057752944644),(22,468400752277233669),(28,98967322140813),(29,69826370871355),(31,896324638145159302),(38,151043193563002863555249766407),(39,1013430876867526816),(43,139103724535895),(51,9076694405056497369223),(60,1022421580360491158),(63,139103723774005),(68,113809185407112),(72,1148556458747240655),(74,17114554581),(78,722988418703555085364703068164),(83,67102983767830900373586054),(86,1148553159809441964),(87,1144051211059576916),(89,27808467073959402814881796),(90,1013431976714764433),(92,74960485221613660066332822),(96,172881056715519681060039029136120847982612),(98,7674566190327542120583),(99,9334984841538728763528),(102,923334691372802184),(106,56631157776391),(107,1108012514678292615),(109,120960709206164),(111,876630),(113,87971064864908),(114,1319612968828518444),(116,14429888659),(125,139103120875733),(128,6308945939),(132,990909030104211589),(145,8486515706431924699238),(147,38387305919408949462474773),(154,136904701190294),(155,932354537024651418),(156,140204712845502),(160,1126021967399051411),(161,981901280825409620),(167,16980385985),(173,257522056647699677509469937670),(174,110621398517228527652814911),(175,127007754363015),(176,7674638251220450508936),(177,1004423673317326988),(181,8191286718314249896081),(183,8301732974134400450693),(196,127005741097110),(206,1108009217821393103),(207,224307217989731),(208,140754468643009),(209,130857387729071),(210,127006345175209),(219,262474724126494287828965818414),(220,16711688361),(221,722987208486467894123423760388),(222,10773348927599370608644),(231,1062975419295572101),(235,139649050722388),(236,414377898989232148),(239,1139512421825306709),(240,1324083581899038726),(241,1324114368627269641),(243,999893686014886033),(244,1108012515215138985),(253,4685968447862754230310),(255,17114833069),(265,139648111247486),(266,968371788299206825),(267,16711950505),(268,1144040762948034725),(272,16711852216),(273,139103322153165),(279,114905475432480),(280,1000287590675154024491852832804),(281,77380403053827703516528760),(282,5152286701149666038394332898271368),(285,124804704387204),(286,141304157642848),(287,3910998007541573992492),(289,1026923531727184040),(290,9335047913926496256052),(291,102266125492391),(292,572010484829118496),(293,12483674284),(295,29140346839060),(297,3837386693621563334694),(299,122406174444907307244519430),(302,9335065933273747808416),(305,9445881514501254865094),(307,1153061158020030629),(308,9408979019704269529184),(309,1062946280693858449),(316,981900731069595794),(319,68009752131199995640807559),(320,8301967182756507205777),(324,1035950524204638342),(331,140204243214529),(334,584376913604624554478056841254),(338,9445746396616225120463),(342,138550613024902),(344,1139532215585603648),(351,1842020080779714564),(355,8275485590897981956027835883208736),(357,436884902009708561),(358,1153045214095073300),(363,102266461077649),(364,140204444664021),(366,1139540463466488004),(371,123709689569413),(373,15101075625),(375,140754468642997),(376,69825095983126),(380,1139536614974202029),(382,125908511531156),(383,104465954029718),(387,46732801212438),(395,102266461061265),(400,1013429777355882700),(401,4464607518428148318249),(403,108864805675144),(404,125906229469332),(405,123155436830816),(406,4685945929314459148375),(407,74357202849376718119764031),(409,1108009767241474203),(410,35738154770449),(421,140204712976574),(422,12953575596),(423,981897982156111924),(427,122608365330542),(431,17114325164),(432,727940178934465571109608914953),(434,123709555261636),(439,16577446075),(440,1139536614974136489),(442,972894630655205523),(443,101166412513425),(447,2072769),(448,101159297933335),(450,4685945929314257821783),(452,1040422781911310423),(453,3837377666631099293701),(454,32946032782365363303489582),(455,9445872500154973249752),(456,140199880671404),(457,32040223973969267557703684),(459,127008962699471),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,1040424432789667972),(469,121510397911126),(470,1459221259950268420),(477,8449613206687674122437),(479,122106193731489567527477280),(480,1026937276964839556),(482,8486529200182671515712),(483,15101255887),(484,1468220762757849094),(485,35736879546385),(495,1035945575865442438),(497,1121523314164293729),(499,9335174024613210783912),(507,191321466445903),(508,17248010304),(509,3689691127350883926025),(510,9335016377178527531072),(511,16980345025),(512,869299193432580246),(513,125909249401001),(514,17593729712135),(515,15053020595190753755202),(517,112709740839044),(518,9076838540036319576230),(519,113809252466820),(521,140204713124047),(522,120406322233476),(523,140754603163873),(524,9335034403677772824780),(527,53332622811168),(531,571992889958408224),(532,16980418753),(533,1107989974085869718),(534,9445872495206566863053),(535,1004424226965717044),(536,130857387729111),(539,1117016417478754424),(541,1013429776953016372),(548,140204712960213),(549,1139534415548579985),(550,932341890627543180),(553,1031441426616467592),(556,16711581748),(564,9445881521098324664513),(567,932333093527847048),(583,14631444613),(586,123709958054101),(587,1108003718585270438),(594,75566387139607554990522555),(596,47831507533831),(597,118210252128422),(600,999919526551486614),(606,14905541226988472623148),(614,9445872500154771898583),(615,1148544913740849359),(616,4464566958539885821960),(617,262472608248019529044683407392),(619,118210721669252),(620,32040260876468462656159764),(621,968380035106226326),(625,999917878962077846),(627,1139545960152228053),(628,123709488226454),(634,32039928803546090067722260),(639,17181909217),(644,36573843430036157654892551),(645,8043730788922128744582),(646,2150158271677774314969489882882095),(647,139105067114692),(650,139104933036245),(651,252569087675446006927650267140),(652,127008694296791),(671,120957957210257),(683,74357129233564148096352388),(685,124807321944214),(686,981902380337037398),(687,9076811514592278274198),(690,7896071221203576725568),(703,88515048620080),(706,4685909895017532907553),(708,238718270792957957),(714,1013431976244936864),(717,140752589611168),(721,1121518367436087446),(723,15436906723),(725,3726688205987186515988),(727,990909030104408212),(729,101167216721928),(730,1139533859148005463),(732,1139528365549494324),(740,1013431976446238880),(741,47832312840211),(742,7084364967106554347584),(743,37935298805765),(749,50583239294995),(750,141303956013140),(751,131404995559591),(755,140203236311206),(756,50583239565331),(761,138001461330070),(762,98531513050719486512644174),(763,140202162405542),(765,21441953300487),(766,999917326320271505),(767,1108012517094375559),(768,122609573044256),(769,1031445275444158597),(770,1148557008368713909),(772,1842008535035191302),(773,200118431744044),(780,1824004582758588422),(783,9445868003702574022860),(788,1148555359101272245),(789,1648386740299874350),(792,2150185501824502583400235148558340),(795,8818525550919724179508),(796,923346788416626824),(797,104465954054279),(799,1144045712428351662),(803,14499438108649581494276),(807,140204712902876),(809,8486529217774857560160),(813,436884902143975441),(822,3837386693622905561120),(843,936836693155217543),(845,1040424431178752087),(849,32989308690452),(856,1144052860663316671),(858,936844940499099784),(860,1117016417612955768),(861,120960574554259),(864,1139540462057037993),(866,140199880695953),(867,1182081070102621328855738443689696616910258208),(874,9076667380159930007702),(879,1153061708313116862),(880,125355601207437),(882,136904701550776),(885,47830903455763),(887,1139529467276443844),(890,125907236135081),(893,544758907138607916221928480809),(896,981903479177019525),(901,1751936540138848260),(902,46732801212424),(903,1153045214162182337),(904,1787965337157812228),(905,414377898519330836),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,1842008532686258180),(910,7748447747163028619411),(911,19948751844240868136501252),(913,3252489),(914,3318025),(915,1130504671607119966),(916,1144032512986611838),(917,2150185501824687082370019671310342),(918,3350799),(919,25389877416323669033009156),(920,76774722528260949912895504),(921,69825297129531),(923,121510330744965),(924,69823768090473735445184564),(925,981897982156210240),(926,3837377684774383362065),(927,468396903785209861),(928,2150175606465433851069546549665796),(930,3252517),(931,1139534415548506272),(933,292763115857453076),(934,25389877416324768745963524),(936,3252519),(937,1148554259388268664),(939,3350823),(940,1769972931565568044),(941,127008962560166),(942,1783483730447679532),(943,1144031411797172311),(944,1819512527466643500),(945,1842030525603495980),(946,490934144717955118),(947,8523702366),(948,108312969494662),(949,2576121063724932449364843182899244),(950,1769946542883889170),(951,1153060608197492910),(952,14352044320389790793794),(953,14499618272979467206722),(954,14794766178158820032578),(956,9408843900169905340502),(958,135255434215631),(960,3350845),(961,53330676514864),(963,1040455223477985476),(964,986407079945846932),(965,42207532655818064186526375102639046791),(966,16980582615),(967,12953534641),(968,1841997539046645766),(969,3837386693624248025165),(970,3318085),(971,1148544913673683120),(973,3252551),(974,3318087),(976,14942340130748496445506),(977,140751247114413),(978,14610298737421724516418),(979,125908847091925),(980,17114800312),(981,69826370846779),(982,1139537712673882164),(984,119861197504711),(985,68010231773583454718296116),(986,16980582613),(987,17114833111),(988,1153061708849987756),(989,69825297096763),(990,828761848916811924),(991,1148555359436914878),(992,139104060465372),(993,3318109),(995,292768063928246304),(996,77380661416341023655182433),(998,17114521793),(999,17114800343),(1000,756685010740740136),(1001,1026900988382969956),(1002,139104060465245),(1004,954843394345042004),(1005,810727104273874977),(1008,864771401797632064),(1011,138548264091780),(1014,1143994578694602878),(1015,963850593599782998),(1016,1035947774888738918),(1017,1008886589873487968),(1018,810728206269186100),(1019,1031445275242807444),(1023,140752857964720),(1024,1040435979876663446),(1030,102815075827852),(1031,554003234286264358),(1035,140754602811568),(1036,16980222145),(1037,127008962699433),(1040,99517144924293),(1041,544992186539229222),(1042,544996034964398118),(1044,17114800341),(1045,544992186538844167),(1046,1107989974488645798),(1047,16711876777),(1048,139103590449316),(1049,139103322087600),(1053,3984965149811403989012),(1073,115458788458643),(1078,29139809861637),(1090,292763115857379348),(1092,2150098844208105591415719610859524),(1094,1117012568181407864),(1096,127008761233574),(1098,127008761233577),(1100,436884902143926289),(1101,1148519071996018838),(1104,1116972980930379896),(1106,7785354754355667026052),(1114,1031448024491663508),(1129,1022438075987976340),(1135,141304223498304),(1140,17114833121),(1147,123616465476733269268643844),(1149,1842018981268070406),(1153,1139531116745236676),(1154,139105000063189),(1155,101167217877125),(1156,1107989974287294614),(1157,1121527164602957921),(1158,936857587298918535),(1159,51682885672982),(1162,46733271195701),(1163,1148536666665402575),(1164,139104999874733),(1168,51682885394454),(1169,120960977207444),(1170,1130524467246309524),(1172,3910998007541573992485),(1173,99516540936332),(1175,972894631594459269),(1178,130306355789908),(1179,15503843494),(1180,138549270413376),(1181,495453140528439366),(1182,1153061709118496993),(1183,139102718173331),(1184,1026940575633997924),(1189,7932847631706153353351),(1190,981897982156013608),(1191,8264956578477043122272),(1192,140200082030742),(1193,139103590695108),(1196,8338793068526037368872),(1199,1040450275608510614),(1201,1013428677710069965),(1202,140754603188460),(1203,8486529193585601749044),(1204,454896551270432809),(1205,122060287959175),(1207,14942159958721828036612),(1210,1148555360443424943),(1211,990910679573176468),(1212,9445881521098727366875),(1213,140754468774108),(1214,262470492037476332793191841836),(1215,140203773083820),(1218,12349513875),(1219,810733154071511092),(1220,118210855846020),(1221,1107986675349504063),(1222,140754468946013),(1224,1139540463466545348),(1225,53330676531248),(1226,1139540462862188716),(1227,2150190453584401461496005454520324),(1229,9076816019291618558130),(1230,572013783364026447),(1231,105015844151461),(1232,140754468700365),(1233,17181941965),(1234,118761685926023),(1235,118761551667347),(1236,9408875429213171417238),(1237,130857387475110),(1239,633901772789241148365995319316),(1240,47834460618772),(1242,69825498669118),(1243,1031425481885761669),(1244,9335052421375286984858),(1245,77380587521269540660576461),(1246,140754602811585),(1247,46733808001044),(1248,140754468946145),(1249,1144045712428294318),(1250,1153052360450875589),(1251,3910998008641286946853),(1254,968375086901149846),(1255,12349513876),(1257,118761551667348),(1258,7969876198701979140116),(1261,125909249728676),(1262,9076816018191502762162),(1263,118761014722696),(1264,118761551667336),(1266,572010484829143110),(1268,274854729019115366590001463342),(1270,46733808074805),(1272,1153061709118496958),(1273,77380329190271521301823638),(1274,15369609380),(1275,1139548710944694444),(1276,8707894634869595381927),(1277,74357424277872794473447592),(1278,15503335559),(1280,572010484829167686),(1281,16980336855),(1282,139103590695117),(1283,66498779274566902011846678),(1284,463926291520200745),(1285,17114833116),(1286,81919790981188),(1288,1148538315932745878),(1289,129757741858885),(1290,8707894651356564856914),(1291,136904701567160),(1292,3837377660034230853670),(1293,140754602934444),(1294,12349513861),(1295,1108003719927611487),(1298,122105418783588687511167017),(1300,140753461969069),(1301,140754200223957),(1302,140204578291884),(1303,139100973129906),(1305,1108005919353659542),(1306,140750441922705),(1307,140750441873568),(1308,114905475416096),(1310,127008492937429),(1311,53330676187144),(1312,9335065932723052249140),(1313,53329065590801),(1315,9076816018191838306482),(1317,1071986467646316713),(1318,532369834048249402894339637383),(1319,12349513892),(1323,125906430894253),(1325,572024229798355023),(1326,17249017982),(1327,136905708183736),(1328,1126021967399051474),(1330,114362498449417),(1331,139103590695076),(1332,382843355278901268),(1333,936845489248239752),(1334,16711590021),(1335,46732801359908),(1337,262472305868968153700064837652),(1338,16711590052),(1339,136901949825174),(1340,7969876220142590550098),(1341,17181909208),(1342,139104933036216),(1343,69825297104947),(1345,106115221553312),(1346,47834460635158),(1347,129757741392005),(1350,16980582625),(1352,9408965512754617868478),(1354,7305793433489248075808),(1355,1126026912382419094),(1357,1121513967375269952),(1358,1153045214564942032),(1361,572010484829044787),(1362,7674624745369370738828),(1363,1157564204535513140),(1364,130857723101233),(1366,1126035161941188755),(1367,122106193749526506361020460),(1368,1745043),(1370,1148553160883421371),(1371,1040437078246555688),(1372,140754200477909),(1374,1319609671501783044),(1376,17181909173),(1377,8707894651362471190696),(1378,140754200477921),(1379,9335115471763895337054),(1381,972895731307806868),(1382,101167217918085),(1383,127008962683044),(1384,16980476123),(1387,118761685827731),(1390,1153060608197271729),(1391,9076694401757962453124),(1392,314470321470415540720478142508),(1393,123709555245192),(1394,16711950520),(1395,17114833125),(1396,9445872500154570481824),(1398,125908511531215),(1399,1026917481862799460),(1400,1071953480082833553),(1401,127008023158934),(1402,127005942497455),(1403,8707854109071897624645),(1405,137451705688242),(1408,101167217582213),(1409,120958829723796),(1410,140754468946149),(1411,62568921720526574835605640),(1414,1153061709118496990),(1417,9076626844463137890439),(1418,1040432680938946695),(1419,8486511172590022500448),(1420,936845490254913671),(1421,140753327890608),(1422,815243901531111464),(1423,1108016912322150575),(1425,495453140528439334),(1426,1040435979876737174),(1428,1116977928732704888),(1429,8301827554674377588872),(1430,990882638469431429),(1431,468430992873930790),(1432,140203236565207),(1433,9150233644881339097129),(1434,16980418785),(1435,1071978770998018193),(1437,123709555261576),(1438,6494006103054195196039),(1439,9335065929974743187604),(1440,15369781453),(1443,1040455223477338247),(1444,3911142140323983638597),(1445,8523413694878959665321),(1448,743151119899574340),(1449,382843355748802580),(1450,9445881522749001294014),(1452,752158315597078564),(1453,752191854459879465),(1454,1139523416405262476),(1455,7822234720708013883476),(1456,887308094182588581),(1458,1130524467044843668),(1460,3173137230899041058820),(1463,8043699247229109936261),(1465,572010485097603104),(1466,441403896880578610),(1467,1153061709319692478),(1468,9445881522747390746814),(1469,981899631423553588),(1471,990909026748473477),(1473,139104932896988),(1476,968380035508904086),(1478,3910984495093021786156),(1479,140204712845505),(1482,10805051408),(1483,140203236540631),(1485,468429889805295621),(1486,127008023109777),(1487,88859885128367218314510342),(1488,1139529467276443829),(1490,1139529467276443853),(1491,1117015317564457080),(1492,1139547059596730488),(1495,936845490254913669),(1496,123709689569415),(1498,140200685994144),(1499,572024229395554366),(1501,136900741767318),(1502,981897982156251301),(1503,3136216737647807332357),(1505,14905446628855839596585),(1506,9445746396616225054880),(1509,1040450275608494216),(1510,136354073288824),(1512,1117010915222388856),(1513,69827176046639),(1514,135805055565988),(1515,69825296998447),(1517,1148555359906676908),(1518,15503999151),(1520,127005539819670),(1521,12953493680),(1523,544994935452770340),(1524,4649056922773817245740),(1525,12148048020),(1527,17114341552),(1528,127008962560169),(1529,33551602663459632861003820),(1530,4021795574921199894572),(1531,9408947493957323702462),(1532,104465954029703),(1533,110621398422651286210592814),(1535,32038895664264827462058000),(1537,32039854998555396720312336),(1538,21103644601263457654040081686669410348),(1541,3099395315889445421062),(1544,1139534415682830481),(1545,7674638256168252850309),(1546,569517103277352646072947966097),(1547,1148557009711120606),(1549,17114833118),(1551,53332488609824),(1552,1148557008100319422),(1554,32038858743756181790359570),(1555,138553096519884),(1558,138552894742660),(1561,35738288988177),(1562,468430992672219143),(1563,10256777037091996581897),(1565,46731995906053),(1566,486445391383175204),(1570,3837386691975785865248),(1571,1837514832556367876),(1572,7231862348606625349765),(1573,122408425186410819356295234),(1574,1153039714992767040),(1576,138553432137854),(1577,119688342092277903713206338),(1579,486445941273698372),(1580,184724061036560),(1581,140204713099439),(1582,131400163115070),(1584,135255434059942),(1585,2150165702038093121384051967574020),(1587,121502545084448),(1588,1121517267924459668),(1589,1004420928095387712),(1590,140202162454709),(1591,1071986467646333095),(1592,8523395679381877997718),(1593,7674633752568625479820),(1594,972891882479747205),(1595,1108004270019068111),(1596,1112510068736827540),(1597,118761216065669),(1598,8412688191693260423366),(1600,139104060408001),(1601,1153061709319676109),(1602,936844940499099788),(1603,117110337872050),(1604,6493974569610130817159),(1607,1153060608197492941),(1610,16912670852),(1611,1765480330611507246),(1612,35738154803217),(1613,1148538315999994054),(1614,8412683654553561759844),(1615,55531511914501),(1616,16980590817),(1617,1153045214162182304),(1618,127008090284179),(1619,14905446628856040955950),(1622,1153060609606852828),(1623,1153060608197492955),(1625,138550545391637),(1626,1008905279020638229),(1628,1567303803656110161),(1629,29139474219027),(1630,7674638263316085088392),(1631,990912328840544404),(1632,125909249466541),(1633,140754200355000),(1634,9335065929424920166576),(1636,35735604461585),(1639,139105000005852),(1640,3837377666631099293704),(1642,2211040168855196347782115659120706),(1643,1121523315238371524),(1644,77682818994189795821527122),(1645,16711868600),(1647,9335065933273747816608),(1648,1153027620231119023),(1649,1031448024491663570),(1651,15369412777),(1652,7674728314963237724242),(1653,5704802357),(1654,15101255873),(1655,9224480049372071608498),(1656,990910679573217413),(1659,1153045214564942039),(1660,120960776315013),(1664,999893686014886030),(1665,544991084745760809),(1666,69825498636355),(1667,130857387704535),(1668,6494042131851214160008),(1669,1153061707440578750),(1670,8449559153044570308740),(1671,139104932913377),(1672,1031443076219551892),(1673,1153061708313141438),(1674,140754602811582),(1675,1035953266741813289),(1677,14227628085),(1678,1116968032187777040),(1679,140754200355032),(1680,17593662578695),(1682,12483698857),(1683,999917878962151559),(1684,1121518367436087431),(1685,1013430876934627488),(1686,16711950551),(1688,1564844),(1689,139102651064525),(1690,572010485164728385),(1691,118761148940424),(1693,15101255815),(1695,572010484829167638),(1698,22542136016913),(1700,990910679572709523),(1701,127008962543780),(1704,130857387614374),(1705,1013431976446263501),(1706,9224385468831423414426),(1707,88859885128368867581952006),(1709,8412724196295184293984),(1710,129757876101316),(1712,129757741613093),(1714,140202833838225),(1715,9076798003793396162710),(1716,125909249400996),(1719,968378385436033174),(1721,140204712960220),(1725,12148088996),(1729,139105000063069),(1731,127008962699430),(1732,123314344747336099095494722),(1734,1153045214430666945),(1738,454892702778163205),(1739,468430988847120391),(1742,17181909161),(1743,1153051260938985617),(1744,1153060606787821713),(1745,1153045214430691536),(1747,17181941979),(1748,1153060608667328676),(1749,140754468577477),(1755,292768063793922065),(1761,139103590686896),(1762,10773348927599706152964),(1764,13429698115552707969092),(1765,981897982155816976),(1767,9076811516241478566038),(1768,1153045214564819104),(1769,127005137092758),(1770,1139534415213011140),(1772,69826371084375),(1777,1022438075987951764),(1778,7859069662060277170216),(1779,16980582569),(1782,17614096561584327188230061121174118446),(1783,130857387729065),(1784,1121527164602867925),(1787,140752992198832),(1788,130855843766437),(1789,140754468774115),(1790,32038674249289998237229062),(1791,17114833101),(1792,16711868585),(1793,436899197473169440),(1794,1008926177124515936),(1796,9076798002144061571219),(1797,122060287959187),(1798,1153060608197394608),(1799,454892702778335252),(1800,53329065574417),(1803,1153027619291496608),(1804,119687567288493311217205314),(1805,1648378493358686257),(1806,3874271165776117669908),(1808,3726656680787848798228),(1810,46732801130504),(1811,468429893160902701),(1812,3800484171886811750438),(1814,1107989974287269927),(1815,74357424264358696855126184),(1818,3837377684775725506565),(1819,8707894651362471149736),(1820,127005942448278),(1823,121501739794500),(1824,139104060448988),(1825,125909249466501),(1826,8412526037911579992116),(1827,436900846203306001),(1828,9076811516241478312086),(1829,15089914069593136472110),(1832,122060287959238),(1835,247613700556247612757293187076),(1838,17114652897),(1839,35736879530001),(1840,17114833127),(1845,2150158270771006118239079124811820),(1846,1153060608197533870),(1847,139103590523025),(1848,140754468700334),(1849,140751381332143),(1851,936862535100989575)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e9c57689630f65 0x13b424c873912ce 0x1ce63078d5c89db 0x28f41e9842f07d5) (w 0x11e4297834e885f 0x4ca3d9c7a715da 0x2143fd881d8306 0x3ac3d983f500d6)) (q (w 0x17bc41a83b505fa 0xed43d3842f10be 0x1fec0c1813085fb 0x4345e5806b010a) (w 0xd3a217c49912be 0x10bc23c84510ae6 0xbf44b38e45147a 0x13b442d42fd89de))) (q (q (w 0x1a3c27542fd85fa 0x6340bb442f823e 0x147451c44ed823e 0x121c3fd47b390b6) (w 0x1ece42d87b30306 0x10ee3d9852b0875 0x1382056c6890159 0x1ece34084f10932)) (q (w 0x216a40fc6111ab9 0xe942c388571baa 0x21942dc8423083a 0x209e1d1886708b2) (w 0xf341a78a41191d 0x1e1c1f584cd12ce 0x16e424184f30dfa 0x16e2424c45910ca)))) (q (q (q (w 0x215622c88651406 0x21662c6854914c1 0x11b41a7849f0d4e 0x16e4231843b08f2) (w 0x1af243cc45910ca 0x19c443dc6bf0c82 0xfba447c6751a0e 0xd3c43d80830866)) (q (w 0x57c3be8d070fea 0x19c433a84a1093e 0x259c1e9868b1c8a 0x57e22c88650b72) (w 0x21942dc8a1f0b15 0x26aa44bc18508b2 0x22540f6866f10f6 0x21e40af88970a3a))) (q (q (w 0xf4c3458e45030a 0x116443289670b72 0x21246d58c7c82bf 0x216c553848309e6) (w 0x259c1e982fd02be 0x57e22c88650b72 0x184c424ca03069d 0xae437f8df70d82)) (q (w 0x16e4722815f10a2 0x225622c886512ce 0x225424387db10f1 0x214415c8cc510b6) (w 0xf4c72282fd02be 0x116443289670b72 0x11b4657834e82bf 0x18343ff86570876))))) (q (q (q (q (w 0x21541a742fd82be 0x21e623c846d0fb7 0x1fd4108821f1295 0x19d425088a514ce) (w 0x1834543811f085e 0x57c22c88650b72 0x117c42f85ef106a 0x1ec41a7845b072e)) (q (w 0x183443c865110aa 0x116443285b902be 0xa1c145849690ab 0x19a433b85a50c7e) (w 0x194442a8409140a 0x183417e86e710f2 0x116443285b902be 0x17bc2d2885e85fb))) (q (q (w 0x133242ac8351586 0x16e442d8aa709e6 0x85243cc45910ca 0xabc6928215859e) (w 0x57c30682fd10aa 0x57e22c88650b72 0x91217ec6ff15b9 0x21942dc87a715da)) (q (w 0x38b414e424588b2 0x162c1a088690d96 0x18340c2899315ce 0x216c0ce8a40853b) (w 0xa3c2dc851d053a 0x19dc334831b106a 0x2b0c2d2885f0cea 0x57c17e88510c1a)))) (q (q (q (w 0x19bc35f845910ca 0x16e20cec60d1586 0xabc22c8865042a 0x33620cec19d1a4a) (w 0x1e7a10ac65f0b3e 0x17542fa80550f22 0x110c36582150ba6 0x10ec2c7858b0cae)) (q (w 0x18340af84cb0a3a 0x215c0ce8dc310b6 0x206c42f81f9048a 0x85622c88650b72) (w 0x1aa42f98371048d 0x183410a86bf0cde 0x2d6c2e042158682 0x25ba123c66f0be6))) (q (q (w 0x8341038761005a 0x69c1268491096e 0x170471b8cd90746 0x20d443088530b7e) (w 0xc6c2ad429d8a3a 0x91c6678b05053a 0xd1408f8215106a 0xdec4348341063e)) (q (w 0x18342dc837d15ce 0x91442b815f06d6 0x216a10ac45910ca 0x91e0ce8dc3030a) (w 0x11943fd8e6f1091 0x16345eb8ded087e 0x21844298733083e 0x21a45b982150b72)))))) (q (q (q (q (q (w 0x370c42d824715ce 0x21941228857033a 0x122c217429d88b2 0x1074017839285fb) (w 0xbf4017c4af0966 0x154c2a488610b06 0x12b42e7839286e3 0x280c31b853e8877)) (q (w 0x110e22c88650b72 0xa641498aaf12f9 0x121c2218650895b 0x12d407584ad0ff6) (w 0x16e4430885305fa 0x2dea17ec45910ca 0xbf4310865108f2 0x14846258a030876))) (q (q (w 0x214c1b88c670b1e 0x21945b985b910c2 0xbf62a9854908b2 0x19442cf86210be9) (w 0x280c3d88479140a 0x214c2908c530f36 0x154c2dc84cb10c2 0xa7417e87ad10be)) (q (w 0x8540af8ae710d2 0x6746e1885b048e 0x91442b845910ca 0x28521b8c5a90c1a) (w 0x18842e9865f0b3e 0xdc42c784630ca2 0xbf41e187ad10be 0x8545738869053a)))) (q (q (q (w 0x18342d4815f048e 0x215c0ce8dc310b6 0x10a4428419d848a 0x24c21e419d833a) (w 0xdf2122c3b3042b 0x1ccc6028ded1c4e 0x162c2c688690a3e 0x9dc05385490af6)) (q (w 0x61c49d8c450bae 0x2184429804f10b6 0x16841e683c302be 0x67442e83d310be) (w 0x34cc42b841b0ff6 0x4ec08b881910a2 0x184c2a282450fea 0xf5450187b108f2))) (q (q (w 0x29e22c88650b72 0x147c3b98c05192d 0x1a1c60b41878b16 0x1c441d48c56848f) (w 0x21a45b98c5317ea 0x1cf40c38549048e 0x24ec622866d0c42 0x5fc0c7885b0a12)) (q (w 0x9143fa80cf014e 0x20642a2885710a2 0x106c23c86131a66 0x21844298a030f62) (w 0x16841ea83c302be 0x21942dc83d310be 0x1fec0ce885d08b2 0x13cc5208592814f))))) (q (q (q (q (w 0x16e442d8aa70906 0x359a0c3c45910ca 0xaf432a4277823e 0x188405384870dfe) (w 0xf0c0ce885d1276 0x16e41e9885f02be 0x1ec214ec45910ca 0x16e4347861304ee)) (q (w 0x125a13bc45910ca 0xad4125835d059e 0x195417ec68f0552 0x175c0ed80a7090e) (w 0x217449d86210b42 0x217c0af83c3033a 0x116443285b907a6 0x614601885886e3))) (q (q (w 0x13742818857074a 0x9dc62b87b109de 0x181c30986b30d6e 0x29c054886110a6) (w 0xa7442883710c46 0x24ec310824710d2 0x67442e83cd030e 0xf4c42f815f0786)) (q (w 0x194422c88650b72 0x76c053848705fa 0x24ec31085a10bae 0x57c1e1819d10ba) (w 0x21942dc83d310be 0x2d4411240a988b2 0x2cba13bc0850576 0xe8c2d0827703b6)))) (q (q (q (w 0x21740af808507ea 0xf4c42f83c3033a 0x2a426f80a7090e 0x9de22c88650b72) (w 0xf5415481f705f9 0x116443285b907a6 0x2b8214ec277014e 0x1ec40d588270a06)) (q (w 0x181c3098be718ae 0xc8c39986210ca2 0x1bfc373885110d2 0x57c429829d06e2) (w 0xf4c42f85a10786 0x217422c88650b72 0x15240538487033a 0x29e13b88350152))) (q (q (w 0x216c2048569030d 0x2a622c88650b72 0xd3c152853d10b5 0x13cc55388790152) (w 0x116443285b910b6 0xd3c2988e708153 0x3084123828b1346 0x1b9c22c88650b72)) (q (w 0x16e4434857b10d2 0x2b1a0c3c45910ca 0xa762a282778c26 0x189c3bb89b50ee1) (w 0x389c5c6833f068a 0xbf63c180a8854b 0x167c2d08d0710bd 0x191414e82fd054a))))))) (q (q (q (q (q (q (w 0x21744308853051e 0x6740af87330836 0x116443280a90b72 0x23c57b85b0853b) (w 0xb2c17e87fb0eca 0x1b341a28659036e 0x218432886210da6 0x184c23c841b10ba)) (q (w 0x57c2a28733106a 0xa7614e80a9033a 0x95466885a106c1 0xd0c1a284bd036e) (w 0x6de3aa829b1132 0x62c34b898702a5 0x6dc152c7fb011e 0xb2c15241b790c2))) (q (q (w 0x21742a28245036e 0x57c054861308f2 0x268c14e8c4b033a 0x106c4308853106a) (w 0x12d20dbc1870152 0x23ec1f783a31b92 0x10ba14ec04500fa 0xa743fa82a58942)) (q (w 0x15342a987dd080e 0x218442985491896 0x2a4053885d0b72 0x1164432819d02be) (w 0x8b45fd8e2685fb 0xa4c6f6434f867e 0x1ddc3f1834f06fa 0x1ccc3b887731806)))) (q (q (q (w 0x23c535434f8b1a 0x11943fd82bb010a 0x6145b9858d069e 0x11e420d886110a6) (w 0x6dc2a2824505fa 0x11e43098d3310ae 0x21740af85b90836 0x2a422c8865033a)) (q (w 0x21420c3c7db030e 0x16e442481871032 0x17d20c3c45910ca 0x2e74310885f0b42) (w 0x6de21f84cb166e 0x10ba17ec633048d 0x116443285b9014e 0x61c2bc85b8869f))) (q (q (w 0xd3a1b0c45910ca 0x116443285b90af2 0x335462b434f830e 0x1fd404183ef0746) (w 0x1dc420387d7053a 0xa762d0886110a6 0x34c3b687af18b1 0x161c2598183064a)) (q (w 0x15344da8b730cca 0x44a069c69f0a3e 0x290c708850901a2 0x20d40db87fb0306) (w 0x1e9414e87350f36 0x21a43c980d30eea 0x2184429836105fa 0x10fc053815f0996))))) (q (q (q (q (w 0x215c250848b08da 0x219405485b90932 0x1df442f85a108b2 0xd3c33581870cea) (w 0x91a053c19d10ba 0x1b42054c6330aee 0x62c2fe40d382ba 0xb4408c830482bb)) (q (w 0xf44229415f8d1e 0x3741ce418780fa 0x6763d98d290b46 0x146a053c0a710cd) (w 0x113201fc4c1007e 0x321416b41b7811a 0xdea123c08b1826 0x26c064425184a2))) (q (q (w 0xa763738c828193 0x13c4678819d18d1 0x25fc5ed419d8932 0xedc26b8af285af) (w 0xc96079864685fb 0x195436c86ad1a49 0xd8623d8696869f 0xdc66958563184d)) (q (w 0x101e45180231105 0x10ee34683d70bfd 0x3302221c4a31335 0x128c4ee44978b4a) (w 0x1df45ee8c270496 0xbd438e44ad8d1a 0x12b217ac2c905d2 0x390c3f382c90c1e)))) (q (q (q (w 0x12b624b85a50876 0x7cc0d1828b0611 0x2d0400e41a38d1a 0x169444884dd88ae) (w 0xbcc17444a38946 0x1df400e42f38592 0x10d62e185c1086a 0x127433885a50949)) (q (w 0x128c2f144df8942 0x1a3407084df05e6 0x13742f142f38b4a 0xbcc33d86af1122) (w 0x128e34685a50592 0x37459282e50869 0x1abc19884a305ea 0x1a34179867b0666))) (q (q (w 0x92a179c2c90b4a 0xbcc2d281f31982 0x92c1728d6885eb 0xb2406e81a3060a) (w 0x1a342d282f505e6 0xcc60e682ec8347 0xbcc17a81a3081a 0x68e16485a50d1a)) (q (w 0x1fba179c5a50875 0x68c17987d903be 0x27dc25241df861a 0xb243468af50496) (w 0xbd62d282f91a62 0x169417a8e4303bd 0x68c17987e683bf 0x77e2d28e4303be)))))) (q (q (q (q (q (w 0xed42df860d0959 0x2bca0efc5a503be 0xf742ff42f3823e 0x18bc00b42f58d1a) (w 0x1f9a199c39b077a 0x170c2df81d10c1a 0x125c1258a470666 0x1a342f285e103e6)) (q (w 0x77c17a81a30592 0x77e0ef83d30b4a 0x20fa06bc68d01ad 0x231a0f9c83d0016) (w 0x10f2199c8b70016 0x2e418443bd8072 0x242c33a84c48173 0x121c32180870066))) (q (q (w 0x21e27e83eb07e2 0x5e21eec3b5103d 0x1bcc4de440d827a 0x12562b48494886b) (w 0xa021a8c3510801 0x14f460842818326 0x11a635584688803 0x1e1a24bc11f09b5)) (q (w 0x1bfc0d044a389e6 0xa5e34482968343 0x2fca252c35309d9 0x199c4fb44ad8bf2) (w 0x79e0c581e6898b 0x32ea129c5ed04a5 0x8e428644db81da 0x17ac28442399bda)))) (q (q (q (w 0x23b42f588e289bb 0x4bc1fd8a8489bf 0x26c424684b30846 0xc223839287f7) (w 0xfee54283fb121e 0xe8c08686f51ba5 0xf0c0f689b1150a 0x2c0ef8cb317e2)) (q (w 0x183c1de89f489db 0x32cc50989b0877b 0x142600581df0b4a 0x108c71c810d07f5) (w 0xc6c65989b10966 0x2c47a848d0d22 0x514357833687f7 0x13b42d483fb069a))) (q (q (w 0x183c613850303be 0xb3c346877d0016 0x2f7428486110496 0xec439c43378b4a) (w 0x14ac2b18a9c87f7 0x1bc4355897889db 0x143600589008a13 0x16622a6c5ef11d9)) (q (w 0x15de1bd817f1c7e 0x15dc43b85ef106d 0xabc12f85c50746 0xd7c3088b1b051e) (w 0x18fc3088a4a8aef 0xfba2c3c3631a62 0xf7c3f380830772 0x161c0bb811b022a))))) (q (q (q (q (w 0x21342b1818f027e 0x2c26588ed0bde 0x104419b8483000e 0x1b741a085768b0f) (w 0x1a2423486ab0ac2 0x1c24685870de2 0x1ee2234c3370906 0x18cc61383b10dea)) (q (w 0x20b21a7c689069e 0x86c107857786be 0x27d43ff86f51a4a 0xd3c2b58c270762) (w 0x83e24186f10d12 0x32ca1a7c5550709 0x29ca1c2c0eb0652 0x24041a78385133a))) (q (q (w 0x11a42468581041e 0x17bc42688a311ea 0x2c003833711da 0x4bc1d18a64841f) (w 0xcde54283c31362 0x1c005820f09bd 0x238c2f8884c869f 0x11a64e2861e870b)) (q (w 0x195c30b819b1c2d 0x1c17583848aab 0xe122c3c20f0016 0x168e10780070016) (w 0xafc47d83a91361 0xc343de45b98222 0x3ac659868d03d2 0x12f42828a7e83d3)))) (q (q (q (w 0x219c126852314de 0x6246e987170f8a 0x43408781110b72 0x12cc1d485ad074a) (w 0x23d424689b1066e 0x2c00381ed1146 0x6241eb83a6866f 0x3ac65981e91042)) (q (w 0x2c2c0887f066e 0x168c2c3834f0906 0x626107800b11c6 0x19bc516827b0bc5) (w 0x1e5c49e81e98d0a 0xd3c241862d0de2 0x83e0c4800b1202 0x28a20c4c1890a19))) (q (q (w 0x83c0c4862d0de2 0xc820c4c483069e 0x128c1cb85190762 0x233450488ce841f) (w 0xcde00588ae84f7 0x23c1b0434f917e 0xe9e07f8d4886c3 0x31ca189c313146d)) (q (w 0x8c45844a38912 0x15a420045058016 0x2f1409185968803 0x23ac37c84fb0a7a) (w 0x230400588b10a0a 0xe3c23887f08247 0x1be421681230b22 0x22c428288eb09f6)))))))) (q (q (q (q (q (q (q (w 0x1be46d188c10016 0x141447584fb0a7a 0x48e460800b1162 0x14f423e825d0fe1) (w 0x14f42cc81231406 0x48c0c785690dfa 0x976201824a8247 0x9721c7c1211add)) (q (w 0x20f212ec677059e 0x273a201c84d0046 0x10b60758cb3061e 0x11c62c0823d09fd) (w 0x33e227dc0751025 0x17243d8450d8a6e 0x161e09f8d548a47 0x164624d852719c5))) (q (q (w 0x151a2cbc1831025 0x151e0a981750a22 0x23b22ccc3150f51 0x154445181350ed6) (w 0x168e23888d71202 0x16b6238818911f9 0x235c2a888f5024d 0x386453c41278b5a)) (q (w 0x1ac01385210e22 0x4cc259810f0222 0x23d44d883a3025a 0x129c280848d1146) (w 0x16e62d688d70996 0x14c220851f18c5 0x107c2c6890f0b16 0x123445188f509aa)))) (q (q (q (w 0x110607a85ad11ae 0xafc47b85170261 0x153c2a582c7091a 0x16e407a80ef0882) (w 0x235c24688a311ea 0xd6c51a42bf8b5a 0x61443f81831026 0xfe42d688d7057e)) (q (w 0x235c15f81850d86 0x121c1f542c78b5a 0x26c41d18a010786 0x204c26584a70a02) (w 0x16b446b82bf0306 0x49e1638901024e 0x4ca15fc1c90455 0x235a163c48709f6))) (q (q (w 0x18e21adc5ad0492 0x1c1418944418762 0x49c43f8313831a 0x145e560845889f7) (w 0x62c34b454b824e 0x1f9c53a881304ca 0xd046988c33058e 0x29dc216810301fa)) (q (w 0x614426810d139e 0x49c22c830f09f6 0x154448785ad11ae 0x16b446b854b14ba) (w 0x18b43e44265824e 0x28a44f942c78dda 0x19cc3568c2708f2 0x345436f86db0aea))))) (q (q (q (q (w 0x15d436e442d86ce 0x24340fb454b8d56 0xad43d1454f8bbe 0x153c18482cf0496) (w 0x12d472f83a31026 0x152c6138479109a 0x3454163842d0c6a 0xb1e34186ed06ce)) (q (w 0x162c436835b0e81 0x4b408682c71202 0x228c47a8cb3030a 0xb542d688d7091a) (w 0x49c42684fb04ca 0xecc28e843c885b 0x185c64a82610966 0x309c16384790f46))) (q (q (w 0x286c2a58cb31a2a 0x15444808a5d06ce 0x235c246842d0a92 0xb5409386830b5a) (w 0x1a62130c4fb04ca 0xce42d14265861e 0x9343d084bd06f2 0x4342908bbb06b6)) (q (w 0x1544701812d0b16 0x23d40c285991202 0x49c2d688d71146 0xb1e27d80f704c2) (w 0xc6418281eb0559 0x1164164868304c2 0x3252156c127058e 0xb1c22c82ad0206)))) (q (q (q (w 0x116418c89cf024e 0xab61308127058e 0x2b3c04081df03a5 0x17bc476838507ba) (w 0x14bc3fb42c7909a 0x126c0ef81d3007a 0xb1c1f783cf184e 0x2b3c1da83dd07f6)) (q (w 0x121c2f788ed070a 0x15cc21742c7909a 0xf4c2208c27093e 0x18446b04319872e) (w 0x197434e8a9714de 0x13ac1f485490d9a 0x128456b82d110ce 0x2043f381a3185a))) (q (q (w 0x2404310831900f6 0x2e5c1e984310d16 0xb1c45c81271192 0x17bc47685a50d22) (w 0x33ba093c385109a 0x309c16786af0936 0x1a345ee877d0496 0x68e1fd83dd0b4a)) (q (w 0x17bc47682ad1172 0x3842163c385109a 0x68c45c81df1966 0xb1c464820f11ae) (w 0x17bc47681271026 0xfb2093c84d070a 0xb244e6420f891e 0xc6658f8e2e858f)))))) (q (q (q (q (q (w 0x6da18bc2b5062d 0x20c63a41b7856a 0x343401a89da86b7 0x18446cf43858cea) (w 0x10b63838d8c879f 0x138a220c08d1549 0x63c2ca445989e6 0x13ee27c850c891b)) (q (w 0x114e243808508a5 0x143615e84871631 0x9761a8825d0605 0x123215fc083057d) (w 0x13cc29143518ade 0xd2e1a588c0891b 0x148e2b0856b0ab9 0x1e3a2b0c73f0e5d))) (q (q (w 0x1bf44dd456b827a 0xcde01183368b33 0x168e558811b0fa5 0x16b604a857d1281) (w 0x16e62b1856d1281 0x25022e7c11d1939 0x11822efc5790ae6 0xa2c03480bd817a)) (q (w 0x6c0bd83db0506 0x5443e9813f023a 0x27c045818b0d76 0x5d21edc08f0bbe) (w 0x177c1ed81490b9e 0x27c045808f0316 0x5242d1817487b7 0x11cc13f80ca8b9f)))) (q (q (q (w 0xa3405f846084ff 0x168a05fc8e50c7a 0x17405e428d8116 0x1a422780ca80bb) (w 0xa0c145827d00ba 0x4fc00d828d02f6 0x173c35d81510fa6 0x27c045808f0316)) (q (w 0x9f42d1878a80bb 0x248a05ec08b0316 0x16c578427d8a5e 0x2f406540bb8176) (w 0x16b41ed809f0176 0x2504228845b0b72 0x174047818b04fa 0x17455887d280bb))) (q (q (w 0x168c0b9405d8116 0x92c09e8d310177 0x284045808d00ba 0x23c0c5827d1282) (w 0x51c0c580ba80bb 0x17407f87d30136 0x1760468d310116 0x177c45f800b11c5)) (q (w 0x2ee02e88af011e 0x1f4c35782d315f5 0x27c04d89410496 0x22c047808d0142) (w 0x233469f80be817b 0x19403188bf04fe 0x25043e9811d00b2 0x4fc09d824b021a))))) (q (q (q (q (w 0x2f40bc840d02f6 0x22c047808d0316 0x34c405d805d115e 0x14c4471405d811a) (w 0x2ec4dc88e28177 0x5c4050813b1282 0x2d7447140bb81c2 0x4ec02e818b0176)) (q (w 0x4ec02e818b029a 0x151c00588be8177 0x5d402e85b90bbe 0x238a05ec8af0316) (w 0x54c05e80bf8a8a 0x62c05d814d01fe 0x62c071813b00ba 0x2fc4a040bb80ba))) (q (q (w 0x5dc0b985110142 0x4ec05d80e302a6 0x10f202ec05d0316 0x227a05dc4810c26) (w 0x2042ab400d801a 0x13cc56b83ed12d6 0x2f634583d3090a 0xf2205fc2fd07e1)) (q (w 0xab445c40e18f3a 0x414497411d9192 0x9fe1d18a0882eb 0x2ffa145c00b0559) (w 0xb6c102428d849e 0xb4e2b18586855b 0x1aac2b881411311 0xf6e29989768283)))) (q (q (q (w 0x13621f6c3d107d5 0x13bc273444f983e 0x116e2bc842e88a3 0x11760bb845d02e5) (w 0x54a239c3d318f5 0x14ec04985550ad6 0x24e24187070336 0x2b8a0cdc5330859)) (q (w 0x5c29384c90066 0x13e438783b709f2 0x3dc38944e78e0e 0x24c273811c8a67) (w 0x3582049c14f19da 0x53c08e44e78746 0x15740c481428a8f 0xe6c1ce83648aab))) (q (q (w 0x155e27c801b003a 0x15ae27c87071945 0x161e02d805905fd 0x151c2ab81950ad5) (w 0x654293842c832b 0xfaa049c0930a8e 0x48408c84d7073a 0x741cd83ea832b)) (q (w 0x6542af87b10036 0x65634784f3078e 0x46456b855f0f61 0x24a216c68f09e6) (w 0x13e41ed409399da 0x23040c488b087b7 0x33b40cd854689af 0x1e141a340938126))))))) (q (q (q (q (q (q (w 0x634581878e8337 0x1e3c1b789fa868f 0xae45f142a7854e 0xa9c5f14527814e) (w 0xa9e05381df06a6 0xc2c5f182430f1d 0x90e0538527054e 0x2302153c7b109d5)) (q (w 0x16d445e430b8a0a 0x114634784508a0b 0x302a19bc337117d 0x1d640cd4527884a) (w 0x151e19c89148337 0xefa2abc1850e19 0x1c5c1dfc427194e 0x168e27b811c8ad7))) (q (q (w 0x32922d6cd1f0346 0x10ec08e839b09ee 0x170402085a50346 0x242c2d686410b7e) (w 0x19145a541a38b4a 0x16b62d283151b3a 0x77c0d18de707cd 0x16b62d6882e8347)) (q (w 0x235a258c5750961 0x2c45e45b988e2 0x16e40ef83e68b9f 0x16b46f741a38346) (w 0x1405341a38346 0xf9e3c685b8800b 0xbf46f8864319ad 0x145411e45ad9456)))) (q (q (q (w 0x7e4130423d9572 0xf9c45e88ad0016 0x332211ec67f047a 0x22b440382d5196a) (w 0xc540f686e506ee 0x8f44208135021a 0x4d40dc8872826b 0xcaa09ac23d1082)) (q (w 0x6e609a80a714da 0x273c58a8103129d 0x29c0dc82c9061e 0x14ac00b4135826a) (w 0x343c23841b98a76 0x15140a14135826a 0x2634227423d8a62 0x20142438da1098a))) (q (q (w 0x3dc0c2855700ea 0x37c45f88ab1536 0x13dc08e805703e6 0x4d40d1867f1572) (w 0x347c6ce8ac1014e 0xf644d540579986 0xecc66b41a38c5e 0xdde0fa838884c3)) (q (w 0x15c38286f710fd 0xf660818b5e8767 0xc3c50b86e50239 0x204a238c0570dee) (w 0x1ac03a8bcb090e 0x1bdc09a884d0aae 0x29c70084f700ae 0xe7a1d9c3b308e2))))) (q (q (q (q (w 0xbd40a1864304c2 0x138c33a85791216 0xecc08f895f1466 0x47427b83d315ae) (w 0x15c37b81350cfe 0x15c37b88c884c3 0xddc17ac2610b5a 0xe2417a4377826a)) (q (w 0x2ac41cd42f5826a 0xddc18a8087076e 0xf8c02b867f14be 0x2974130813505ea) (w 0x1ec3f6405780ae 0x13c426040878102 0x173c45641358932 0xbd624d878884c3))) (q (q (w 0x5e604f836902f1 0x5e40a6808d0721 0xb9e1738c7a82f3 0xda623b846b0e75) (w 0x11dc2358bb10a15 0x21bc005887086ef 0x13f427b88aa8767 0x11ae27e85a287c7)) (q (w 0x3812238c31310e1 0x15a445f44778ae6 0x155e2508e0889e3 0x338c1fa849d06ed) (w 0x33e21bbc3b50b22 0xfc26143f58a86 0x253201fc6a70a5a 0x130e2a285310152)))) (q (q (q (w 0x5aa296cacd014d 0xdfc426416b8afa 0x100e14584028b23 0x29ba0f9c1f31099) (w 0x3dc330865f0b56 0x16ae21f83c88b47 0x16622d6c107014d 0xa2c41f459988fa)) (q (w 0x177e53b80a68b9f 0xb7a2f0c5791299 0xdf413888851cd6 0x29b405345f386f2) (w 0x41e08381568bfb 0x17fe47a80231165 0x50a30bcdd10285 0x1bf43a384ed1346))) (q (q (w 0x50e29e81930912 0x29a0c9c1cb014d 0x241c05341bf837e 0x187e48480a68397) (w 0x29a174c2e9014d 0xbb4053430f861e 0x189e49580a685db 0x29a085c2d50215)) (q (w 0x3f405341038206 0xb9617280a681fb 0x29a0e2c1c5014d 0xb24053430d861a) (w 0x71e0e380a68593 0x29a0e6c1cd014d 0xb5418d41d183a2 0x74e16a81d28637)))))) (q (q (q (q (q (w 0x29a317c9cf014d 0x29d40534635949e 0x18e650e80a68c6f 0x29a31ecb01014d) (w 0x3a4053463f9742 0x190e5c480a681d3 0x29a322cbeb014d 0x31b40534647990e)) (q (w 0x1a1658e80a68cff 0x29a34eca57014d 0xb5468646af936e 0xca619480a68d67) (w 0x29a35bc6c5014d 0xb545b042ef85de 0x1b166bd80a68d77 0x29a215c42b014d))) (q (q (w 0x2c9405345cd8b9a 0xe461c880a68d97 0x29a36fc985014d 0xbe405346e599ce) (w 0x1be672180a685f3 0x29a0d2c1a5014d 0x18a405345b38b66 0xdd61ba80a68c53)) (q (w 0x29a01cc2d50071 0x77c05346058c0a 0xef616a83bc83bf 0x29a198c331014d) (w 0xb541c242c7858e 0x99613280a685ab 0x29a084c109014d 0x5e4053438587b2)))) (q (q (q (w 0x29e08380a682f3 0x41e1d489bf1b29 0x9e013802514d1 0xea645b80571161) (w 0xf6607c8bbf05c5 0x1c1608d81150fdd 0x1622287c50f1609 0x2c460458981e6)) (q (w 0x13bc48b43a98752 0x63c6e847078932 0x13b42b786168e1b 0x15c436c46178de2) (w 0xff236cc6870d56 0x1c3e26585b5029e 0x22e446b84951191 0x21bc24a83fc8e27))) (q (q (w 0x68445643fd829e 0xff638983fd10e6 0x235a093c2eb024d 0x1c4e43f82eb8126) (w 0x125a1fec3fd0e1e 0x47c34783111c92 0x15a46e744978ad2 0xe8c05e470f823a)) (q (w 0x7dc03a8813096a 0x35bc07b80610416 0x213438786790916 0x15a40bd8127092e) (w 0x24e4347811f0c86 0x129c08e88d710fe 0x2f61fe837f00c3 0x19e46b7835b03ed))))) (q (q (q (q (w 0xe7c1b4850b07a6 0x382c6b384e309ca 0x47c2798d3b09d2 0xecc43985690d1e) (w 0xff42538061017a 0x9b41a2827104ea 0x1e043ef40618682 0x338205ec60b067a)) (q (w 0x1ab457d41278de6 0xd545f7878f059e 0x14121b4c87106b7 0xb5468843fd8a6a) (w 0xb561da80830066 0xf7e20483fb07bd 0x2d0403e8d370035 0x19d424d86b3073e))) (q (q (w 0xed42608603074e 0xe7c23681868813 0xed424e82790d66 0x6c23683ec830f) (w 0x7c0c189d487db 0xe743f983eb090e 0x61c68880eb01fe 0x14bc1f685370a3a)) (q (w 0x125e1da84090a82 0x14bc24b82d50e01 0x103a16ac3b50812 0x19d413c83ed0df2) (w 0x16b44e98d1105ea 0xb561da82d506ea 0x165c01181831009 0xed4306899086eb)))) (q (q (q (w 0x154404a890087db 0x14741f688c9184e 0x11e4231858f0b1a 0x13bc243837508da) (w 0x126c13c43ed85aa 0x141446b4409893a 0x13e427783ed092f 0x13bc24b43ed85aa)) (q (w 0x14d603e8e768983 0x1bcc3ff4603881e 0x13e4260460b8572 0x190454844c185aa) (w 0x16418446438a96 0x92a359c3ef00b6 0x15f42308ab5014a 0x19403340a58c66))) (q (q (w 0x18440e685c480cb 0x11863be840880cf 0x61a380c66917ed 0x30542cb41878936) (w 0x154434d858b02fe 0x972387c2b91192 0xc445ea82bf0426 0x129c38781d7069a)) (q (w 0x13041f682d509de 0x84e15c83b50dea 0x205c12ec52f184d 0x147410986f30c16) (w 0x183436042138572 0xfba109c3ed0426 0x193410e82a31386 0xc0210ec7090cae))))))))) (q (q (q (q (q (q (q (q (w 0xa210dc9f90436 0x86c32886330a82 0x19dc10e835f0a5e 0x16fc6ae85c50cd2) (w 0xed437a83ed09f2 0xb5427e82130a86 0x14d455887e68437 0x97210ec513184e)) (q (w 0x8742dd8aad0c06 0x150c10d860f0392 0x21fa0e4c3b507da 0x75c10ec8c91a6a) (w 0x13bc25381c90d12 0x13042a182d50a3a 0x52c09b41c98426 0x20c02183ef0292))) (q (q (w 0x10e29a8ab10742 0x34c4021852f0051 0x183c0e489db097e 0xb541da86f50436) (w 0x15f45ed404387da 0x4de29780290c66 0x14bc5588b6f0741 0x5fc2cb82bd0a1a)) (q (w 0x154469a858b10fe 0x4dc48041498a3a 0x19bc27788c90292 0x20c44ed85c50c22) (w 0xb5426083b513ea 0x2241ba858a826f 0xd401c88c90aa2 0x147402184ef03a6)))) (q (q (q (w 0x1304253813703ae 0x4dc0e9873705aa 0x290c40940898086 0x19240868161109a) (w 0xc6c33985bf0606 0x2b450d86e30e02 0x14bc00b845708aa 0xf7c044835f0d12)) (q (w 0x74c00a803507de 0x13041f684ef076a 0x4dc01c82d509fa 0xc6c71740898086) (w 0xe82056c6f30dae 0xc241c1805901c6 0x1c241f783531c5e 0x19a433b80ad1386))) (q (q (w 0x37e42a785bf0cae 0xf7430881cf04be 0x13e41da80890482 0xe416a84fd07da) (w 0xe62a18043026e 0x10e480851d0439 0x175410386211551 0x1c1469880b903b6)) (q (w 0x20fc334859f0bde 0xc2c2df81a703a2 0x10c30688310046 0x13bc0ef82430652) (w 0x12fc26083ed09fa 0xed401c806705aa 0x29403287e68087 0x1be42898c271562))))) (q (q (q (q (w 0xb2416a84b90c52 0x1a241da806706be 0xfb402184490072 0x16ec32240598c1e) (w 0xb5401c84bf00b2 0x14bc4ba802880b3 0x16fc33783910a82 0x1a241da806700b2)) (q (w 0x2c1a01cc0430072 0xc6c01482bd0322 0x19bc2ad86431026 0x21344ed85c51c22) (w 0xb5427e83b503a6 0x32541b386890982 0x180c61340298892 0xed40148ab1012a))) (q (q (w 0xf9407583ed0892 0x51416b402985aa 0x10e35585750a36 0x112401480a5184d) (w 0xb5425d804307da 0x8ea014c6890072 0x27d41de807901ba 0xfb41da80291682)) (q (w 0x1c02014c3670072 0xfbc00b82890c66 0xcc56789f513b6 0x10c0148015007a) (w 0xe41f684ef076a 0xa61b382d50976 0x97c6fc80ad0cad 0x18442df85c50cee)))) (q (q (q (w 0xed412086f507ba 0x1a241f682d509fa 0x19435940298052 0x16640e801e8087) (w 0x162032caa305c1 0xe741f7845300d6 0x130407583ed01fe 0xed42df861103a6)) (q (w 0x232202cc9db007a 0x1f41f783c300ca 0x183430881d300b2 0x16fc0d3803d03ae) (w 0xfb41da84a713b6 0x13bc01480eb0982 0x1f04464405985aa 0x16ec01c82d509de))) (q (q (w 0x1e40e9406580b2 0x18841a0810d1bf2 0x154436686d11242 0xfb4170865d00ca) (w 0xf40d3805901d6 0x1304253802903ae 0x10e69880428053 0x19dc33480ff0742)) (q (w 0xa42e28611020a 0xa61f683b500b2 0x2f6c0eb89e51191 0xfbc1e1828908ae) (w 0x18443be8015006a 0x122c20481870c1a 0x16fc5a0866b0ce2 0xa46f187f713b6)))))) (q (q (q (q (q (w 0xb5427783b5094e 0xa601c84c107da 0x19ac24e8043073d 0xfb46f187f70df2) (w 0xb241da80670072 0xa601485ad0052 0xed447e860d05b9 0xa616a84fd0052)) (q (w 0xe60fe899705c1 0x63c021c4830b29 0x1963788d0a80b3 0x1132033c19305d9) (w 0x178203cc6b70116 0x150c42640898ae6 0x2244b58de4814b 0x2e9405280db19e2))) (q (q (w 0x20fc24c884d09de 0x145442640898806 0x212c34180891096 0x1a0c13240898112) (w 0x15602a8dfc814b 0x7ca056c3390d45 0x15a467b40e38112 0x9346378994826f)) (q (w 0x1ccc306862115c2 0x1634231841f16e6 0x20f408f80b9030a 0x1a3c1a088390112) (w 0x21345c1836b01c6 0x2e43e389928173 0x2dcc20f8ac715c2 0x1ccc3068839030a)))) (q (q (q (w 0x2e6044883d109a 0x210409bc6fd026d 0x2e6071884d0172 0x2e40a2c591106d) (w 0x213c6b9884c8173 0x40c0ab40b98172 0x2b444a641498116 0xa1c3b783970c82)) (q (w 0x28140718d870862 0x213405c88450b4a 0xe8c0d38a688173 0x52e07b85bf0b82) (w 0x10ba0b0c25106f1 0x19c43538b410f62 0x152430686bf0cde 0x17d205cc84d0172))) (q (q (w 0x1b3c3ac86590f32 0x9bc40741878f56 0x1bf467b41c997a6 0xa640ae87f8839f) (w 0x2e407141d3849a 0x28e05180688173 0xb243e881d105d9 0x20f407580f710c6)) (q (w 0x107427a40e38112 0xf5407141d7896e 0x122c0eb811f085e 0x20fc2a48553005e) (w 0x34d42c78b730b16 0x2e428e85a9108e 0xbe044883d030a 0x2132071c78d1099))))) (q (q (q (q (w 0xbc42780b90986 0x75e50682ec805f 0x22441e802f0b9d 0x1c0c27f402f828a) (w 0x22441e81891096 0x6520a2c02f1082 0x120c1e381b90a76 0x20fc01788410172)) (q (w 0x18ac2fa402f828a 0x5163db884c8173 0x6e625e82391325 0x1f443b4803507dd) (w 0x211c6298711008a 0x16da0f9c4631072 0xe9421084af0cbe 0x1ec432281a703e6))) (q (q (w 0x3a442685310a8a 0x163c07580f701de 0x213c64f844f0b16 0x210c423851d028a) (w 0x164441b8185005e 0x4c20fec089107a 0xf4c03688451056 0x119c62981f30e22)) (q (w 0x1b840ab818b0ff2 0x3dc07780e90c8a 0x113c2c5858f01d6 0x210c41c8847193e) (w 0x164441b8185005e 0x20f4071884b03fa 0x13419f40ef8112 0x1b43c087830262)))) (q (q (q (w 0x11946318d890472 0x1b840ab818b0ff2 0x211c07580f50c8a 0x20dc0c2802f1072) (w 0x136044883d0a42 0x92c0f9cbe11089 0xf2412682c91046 0x1e6419f834503c2)) (q (w 0x1e0c4c987570f02 0x11940558d890ee6 0x5540c5813d0ff2 0x211c32286e102ae) (w 0x2dcc01788431072 0x160c3998521030a 0x22441e88371096 0x35c5f388448157))) (q (q (w 0xd04164825504b6 0x1e043c18993067e 0x20e44238d890472 0x20f4290802f1086) (w 0x9dc4a642138112 0x1a14109843f088a 0x4cc08680470156 0x6145b9804d025a)) (q (w 0x212c2c18733109a 0x13641b8089107a 0x12f2055c7a10371 0x119436980770e4a) (w 0x41c02380ab088a 0x3dc18381330026 0x211c2c18733009a 0x2dcc01788431072))))))) (q (q (q (q (q (q (w 0x20f42908837030a 0x196c725404d8112 0x17cc0238077097a 0xc1c0998013020e) (w 0x2ae0c28b7301ee 0xec0f088231c35 0x264c1bc833f046e 0xbc4218847097a)) (q (w 0x1fa43bf8755030a 0x1e0c12c80b08373 0x2640f381d30ff2 0xf240dc824d045a) (w 0x4b4099810d008e 0x2ac396879b0a92 0x312c6c48c530e46 0x280c026858d0aa6))) (q (q (w 0x61426581fd109a 0x38c42580ef0a42 0xbc4218591106e 0x211c41c8089107a) (w 0x20ac16481f28133 0x1fe4125806d0262 0x64c0c58159027a 0x1b843e8815702aa)) (q (w 0x3d46318645008a 0x2ac074809901d6 0x312c6298d890e46 0x280c026858d0aa6) (w 0x2dcc0778521109a 0xbc4218839108e 0x164441b81850996 0x38c4258089107a)))) (q (q (q (w 0x514427402f83fa 0x14f409b402f805e 0x14ac2468e50809b 0x13cc2b4818f009e) (w 0x2104055c4830133 0x3e4083402f805e 0x20f401785ce8163 0x14e44d0402f8112)) (q (w 0x8c18988fe8113 0x33b4465800b1176 0x3be0a1880281c7 0x15aa07cc71b188d) (w 0x14b4450410790da 0xc3431d82c90dbe 0x7c41b18d6e826f 0xcc56541438242))) (q (q (w 0x516372802e8067 0x55645d800b1195 0x566401800b1009 0x6e630686f71b51) (w 0xf8c55c83ab18f1 0x74e07580f71156 0x1a9c1548e730ab9 0x7c64d186bd1ce2)) (q (w 0x14c42ae843f09b1 0x397c40281f10a3a 0xf8c0e989a31186 0x22f40c286f714f6) (w 0x99c35d41d3951a 0x15c57381b90a1e 0x74c45f41b98dee 0x41a0dcc1f90372))))) (q (q (q (q (w 0x6e428b41d39b2e 0x2d042ae41b98dee 0x6e46f3802e83e3 0xc03b41b988e2) (w 0x1de437141f38226 0x1d1c0f841fd9522 0x14f4656866f0d4e 0x232a0f8c18f0dfa)) (q (w 0x8ac017421386d2 0x87615c802e8437 0xe420e3c1c7005d 0x8ae35a86b7197a) (w 0xba116c67305d1 0xc7c3d54227844e 0xb843308e268473 0x11da11dc929047e))) (q (q (w 0xfc3d842518af2 0xfe1ea84991a66 0xdf41a182950ec5 0x9662138e4b06f2) (w 0x5ec0bb809b1651 0x61420b88bc82ef 0x144421c855c84bb 0x90404d81f684bf)) (q (w 0xd9c2bd815d02f6 0x29e2a080a682f7 0x27c04580810185 0x15f439b81628187) (w 0x99616489a882c7 0xb24132830d12a1 0x1c05388ac84cb 0x381445e8b17011e)))) (q (q (q (w 0x5ac215817b11aa 0xd9c00884b10bbe 0x5fc1648265100e 0x29e0c281810d12) (w 0xe42061c6b70185 0x40c16480c300ce 0x1b12033c8070656 0xc040f28391037e)) (q (w 0xd9c34482c9061a 0x624187800e8187 0x14dc30b83190d6e 0x1946b284891a26) (w 0xb2400f87ef0de2 0x7e06183670d12 0x194386854b002d 0x45400f856f0de2))) (q (q (w 0x1a241b3811f0236 0x6040c280a700ce 0x19e72e801f82fe 0x1e412384811c09) (w 0x1efc0bc86ad02d2 0x1c456809502c6 0xcac0458d5b0206 0x61440388d5117a)) (q (w 0x77c02b817f0302 0x19c1b381a5023e 0x2046244079803e 0x40c0a481930866) (w 0x23470286270fe6 0x6040c2880702d6 0x35c5f084b10722 0x5fc164806706ce)))))) (q (q (q (q (q (w 0x200a00fc01f00f2 0x19e40288110312 0xe1203cc2c90c8d 0x29e08d87050312) (w 0x30e1c281890fdd 0x6c0a3847f0189 0xbec02d828102e6 0x26c335866705a6)) (q (w 0x234242869681af 0x19c06b82ff1a62 0x3f405380c30302 0x1a3c03c862f0206) (w 0x31203cc69102fe 0x189c3ec811b1626 0x35e16481cb011a 0x22c31e816f0299))) (q (q (w 0x4541c287d9029b 0x35c698861f0236 0x34c40a6861e81af 0x3120b1c1030396) (w 0x1b7c3f7805b80b6 0x187c1828d31011a 0x35c0c481630e0a 0x5fc03384890592)) (q (w 0x191c0c080790d22 0x2b7c22c40d78592 0x3a430f8d310396 0x1e406b811f0ad2) (w 0x61440340798592 0x1fcc15a8a4c81af 0x34c40e5808d030a 0x1a3c08f80e90c3e)))) (q (q (q (w 0x60406b817f0592 0x61424b416380f2 0x2cf203cc07902c6 0x2343f98637133e) (w 0x34c41ae810301fa 0x1a0c2ef862f060a 0x5fc0c282c911aa 0x58e0c080d700f2)) (q (w 0x58c0c2852d0655 0x22c25141638592 0x2b94004409f813e 0x40c0a6409f813e) (w 0x10643588e2e829b 0x15c34182170cf6 0xe7c205840f0742 0x191c0a68009082a))) (q (q (w 0x45408d811f0592 0x7c03c8163013e 0x2b94408401f82fe 0x1e400f809f8302) (w 0x1e404f401f82c6 0x2b940b1409f82c6 0x1ae404780c4829b 0x110469881e70b0e)) (q (w 0x2232062c4890136 0x7dc1698c85011e 0xa0409b86670cd6 0x122430f86cb05fe) (w 0x1b7c4504137818a 0x31409b8d310396 0x58c00f809f029a 0x10ba00fc17f00f2))))) (q (q (q (q (w 0x7400d839d0ad2 0x184c17780170832 0x1bf43a386710d4e 0x14f40bf8ca11c82) (w 0x28cc28584e480f3 0x34ec27484f30b92 0xe74217409f8ad2 0x47c074809e818b)) (q (w 0x5da04fc17f0d1e 0x16c45041378292 0x4dc35c808f0292 0xb241848281086e) (w 0x10dc0a9405b8912 0xad4220844d02da 0x4de2448d31011a 0xdbc0478c850495))) (q (q (w 0x26c02d86b90882 0x524450800902ee 0x91a02dc1370912 0xa040508009081a) (w 0x122429d84370d72 0x4ec07e8150829b 0x4dc0a6805b01fb 0x26c0b9405b9022)) (q (w 0x5442d680c3014e 0x322053c0fd0292 0x30e2d680c3028e 0x32608d82810035) (w 0xe7c0c484c70fb1 0x23c06487ef0736 0x4f418b80c302ae 0x52424480a7027e)))) (q (q (q (w 0x30c0a940a781fa 0x34c404682b502ae 0x12240a480fd014e 0x29c29b811c814f) (w 0xc3c0c0805b00f2 0x16e04f817f003e 0x372a03cc56d0085 0x5fc0a8813f07b6)) (q (w 0x1e40c085ad0a6e 0xc3c0bf805b00ce 0x16e04f8181003e 0x1fcc18b807b1911) (w 0x23c35f81490d52 0x572033c5450c26 0x19c1288e05036e 0x22f446b80e91406))) (q (q (w 0x60406b817f000e 0x7c187805b11aa 0x11442824067830a 0x235403388ad11ae) (w 0x61402d801f061e 0x356c0ef8b1680cf 0x61402d88d500ce 0x7e00f830f061a)) (q (w 0x306c4b28b5504bd 0x1a241af8a0b0dce 0x1bf4044405b83fe 0x1e62a1823c80cf) (w 0x2232044c69b005d 0x105420780230f6a 0x131a04fc7e70816 0x1bba053c0eb0a86)))))))) (q (q (q (q (q (q (w 0xe6c04f87ef09de 0x2a5204fc39f0fce 0x43403582a70a92 0x1f840c2812d0266) (w 0xe6c1cf839d06fe 0x106434787d901ee 0x102c3f38415013e 0xc843f940c3881e)) (q (w 0x1f9c04f84190186 0x30e20a840b081e 0x17fa064c28b080d 0x7413c40fd8516) (w 0x51e2b38522826f 0x1c120a4c5791a4d 0xc2c1d4414d823e 0x58e2b4825082a3))) (q (q (w 0x143206bc18101ad 0x62c1b041698322 0x5be08a886282db 0x2bba093c359024d) (w 0x1254662405d80ba 0x5e62fc89e882ef 0x2f20bdc2730391 0x3d401340bd84b6)) (q (w 0x3d62d084dc804f 0xba0c9c2c91135 0xabc01741a58556 0x7060e0802e836f) (w 0xba0dfc1bf005d 0xadc01741c9853e 0x85e18a802e83ff 0xba11ec311005d)))) (q (q (q (w 0xa8c01742478576 0x96e150802e84a3 0xba042c085005d 0x714017407d80fa) (w 0x97e186802e838b 0xba0f2c1e5005d 0x7b401741ef83de 0x70e0e1802e83db)) (q (w 0xba041c083005d 0x87c01742118422 0x7ae0f5802e843f 0xba114c229005d) (w 0x7e40fb402f844a 0x7560fc81d483ef 0x10620fcc1f90635 0x27c2078415018a))) (q (q (w 0x3163f3839f0816 0x534002825f0e4d 0x2c062854902c6 0x1064347867b0fb2) (w 0x102c04f840f082a 0xe8430287ed0592 0x254c3f380c3073e 0x2e3f3839b0742)) (q (w 0x179204fc21d0451 0x21419340c383da 0x30e34680c2818b 0x882112c23d1505) (w 0x12a40834221842e 0x91c0cc8b2a84cb 0x209447142678116 0x4bc01282e084df))))) (q (q (q (q (w 0x7b4017402581e6 0x163c28e815684e7 0x55e231848311ae 0x117c3848a111779) (w 0xec42de86510cae 0x9de1f983ef09e6 0x127c0ab816709d5 0x11e4613809701ae)) (q (w 0x9dc23684870906 0x71c11e810b10fe 0x1a4401782290386 0x25e014811d0d1e) (w 0x92c1678d31071d 0x252c04b8251036e 0x4742f7812100fa 0x643ad802911da))) (q (q (w 0x5c46384015802a 0x474090894b071e 0x1a342f2867700fa 0x10a00cc3d703da) (w 0x1b4c46b854902ca 0xc2446483410712 0x26ac310805f15e6 0x240434685e50cee)) (q (w 0x46c03483d70bce 0x640f683d700fa 0x6647184df0be2 0x17e0f581f50a99) (w 0xa400a83d50239 0x2a00ac05f0032 0x6601a821f02be 0x235c07b85970265)))) (q (q (q (w 0x27d40af842d04be 0x20c04280190016 0xa408e88b900d6 0x33413381948033) (w 0x204c46b8247090e 0x17e0bf8181030a 0x395a04bc23d013d 0x108c1d6409f8cc6)) (q (w 0x176c0abc4b50217 0x1d2438587950922 0x11c04f81bb0e86 0x17c099812d004e) (w 0x3dc04b887f1146 0x97c0e3822680bf 0x23b42f7801900be 0xa445c811d1b0e))) (q (q (w 0x13ec46b40198b52 0x378c2f1405f8712 0x17c480862d0e6e 0x25e1db89370d1a) (w 0x2ac4005403d807a 0x6426f803d02cb 0x20c0b2403d9192 0x6447185f1005e)) (q (w 0x3ac04b403d807a 0xd7c184810d025a 0x232412582cf0d1a 0x25c02f8900812f) (w 0x204c0c08ab10fce 0x91c12881b710fe 0x137c464803d043a 0xf600c88e30be2)))))) (q (q (q (q (q (w 0x2bcc1f880831859 0xf41e982fd09de 0x6447185f109be 0x12ac1ab842e807b) (w 0x18b448086770c42 0xf4c2f286751aa2 0x137c01e811d0d1a 0x12471240198032)) (q (w 0x3114363403d9056 0x61422785210a3e 0x7fc11240498b42 0x7b400a801880bf) (w 0x18642ed8716802b 0x13ac1f084e48033 0xec43348ba7012f 0xee45e885c50b82))) (q (q (w 0x1e3443841718b8a 0x24ea0cac31310fe 0x6dc10d41c78c46 0x1fc011815083ff) (w 0x3fc005421f8996 0x2e6c07c40ff820a 0x14c09740f98be2 0x374264404b8096)) (q (w 0x20c70287f30a22 0xfc423c846d00fa 0x1cdc67c405387d6 0x326c297814081bb) (w 0x26aa0a0c70701ba 0x2fa0f7c3d703de 0x111c1e440bf87a6 0x8a61d889de844f)))) (q (q (q (w 0xca133c2170d31 0xa0c0fb4033806e 0xb4408c815f0606 0x4662f88a18806f) (w 0x2a0afc6890aed 0x154406a427781ba 0x9e6014865281ab 0x57c36a806303ed)) (q (w 0x49c10e878f0566 0x2de2031c355070e 0x14142b886d904d2 0x49c6ff8e04824f) (w 0x49e46b85050152 0xba031c23d00c5 0x123c63a402f8382 0x70631681ee82bf))) (q (q (w 0x4720f7c02911c5 0x137a0fbc4a70f9a 0x181c64042698052 0xa0625b85b10a3a) (w 0x4b4086857309d5 0xe8c06288150306 0x127c07b85a30502 0x14e42948320818b)) (q (w 0xa0e0a7886e8503 0x309c3d8863304c5 0x159c67b853b0a56 0x1e5c51481e884c7) (w 0x22e2143c62d03d3 0x6c0054289860e 0x1aac00bc017003a 0x1a1c2b380650dba))))) (q (q (q (w 0x186c0e185c08037 0xa660df8634803b 0x97c0f58121058d 0xa6612f82988243) (w 0x19fa14fc56510dd 0x141c5ba42a184be 0x235c37381268547 0x48e09188ec824f)) (q (w 0x194153c54b002d 0x28400b42a98de2 0xabe55e81ba8557 0x14843db88ed0092) (w 0xb1424885db096a 0x2214013804716d2 0x3dc2a383070266 0x33ac26580df030a))) (q (w 0x1b0c1fc8c4c8093 0x12609380490567 0x12d42908031055d 0x29bc24882af8966) (w 0x11c013809f16d2 0x228c2f58133025a 0x15ec1b38c2111da 0xade265818501ee)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1026874047126208553),(3,66527433515093),(4,136349576364152),(5,9798992004),(6,16644776003),(7,9150521906049252991096),(8,140199679279254),(9,454899300049461268),(10,1135034107811405864),(11,14631420108),(12,14942277077604128309252),(13,9445881507353758105790),(14,1139536614974136360),(15,4362502177),(17,139102516093015),(18,29140413759493),(19,46732801024005),(20,1876181),(21,722987208043732520057752944644),(22,468400752277233669),(23,6494033127949890265128),(25,972895731307323525),(27,74357424376948685458685993),(28,17614360195763416514307347751828004868),(29,69826370871355),(30,36573806527532011868184583),(31,9335052419175995318471),(33,123709958037664),(36,42373807874515157779755724426868858920),(37,4764893191),(38,16980386007),(39,1013430876867526816),(41,4543811937765348918552653493698600),(42,32039153918680209994088487),(43,2040039),(44,15101313237),(45,140204712837206),(46,125356137914468),(47,106113610686504),(48,572023679572500527),(49,9445881518899636740136),(50,140202833731774),(51,16980385997),(60,139103053660244),(62,9195020328),(63,139103723774005),(65,9195003944),(66,9731907624),(67,1143994579432841342),(68,1040401339421220904),(72,1148556458747240655),(73,1843393),(74,17114554581),(75,9076798001593970106518),(76,15101255888),(78,722988418703555085364703068164),(79,30226281675577079130800132),(81,7637843850511506276487),(82,16711876660),(83,1139527817807560725),(84,140204712845519),(85,1843415),(86,35738087759892),(87,1144051211059576916),(88,55531041890309),(89,27808467073959402814881796),(90,1013431976714764433),(92,7424169089927126147656722250580014),(93,9335043405928150999180),(94,490934145120706618),(95,1040450275608535176),(96,172881056715519681060039029136120847982612),(97,127008761233448),(98,190088477669539340108655071098469043943409175794982952),(99,9334984841538728763528),(100,8120885315),(102,923334691372802184),(105,13503588686185123004494),(106,572013784035155975),(107,123154966519841),(109,120960709206164),(110,118761551675525),(111,876630),(112,1824005133320118278),(113,1144053408674095230),(114,1319612968828518444),(116,14429610036),(119,1139534415010627600),(122,544992186538917895),(124,20106622167613720132847410734847639558),(125,139103120875733),(126,8121049175),(127,14295408774),(128,6308945939),(129,10000310324),(131,2576128482901764983543865538658310),(132,990909030103818292),(133,1459221261091119108),(140,4464566958540355608614),(142,16913187028),(144,118206560108584),(145,15436882022),(147,140202765918304),(154,1121517267924459716),(155,119860929085644),(156,140204712845502),(160,1148538315999994069),(161,118209446797447),(162,15368355880),(163,1148541615004549206),(164,118761685901447),(165,1062975421308117045),(166,10134519894),(167,16980385985),(168,1139537163924963430),(170,1144053407936053374),(171,97926681156481205154250756),(172,1139528367697166352),(173,257522056647699677509469937670),(174,122060220498065),(175,981903479780999301),(176,35738289020960),(177,122609976574048),(178,14295285892),(180,12953198727),(181,9408771827179080302737),(182,13758505095),(183,14094074003),(184,74962108710752326002180216),(186,118761551708293),(187,1139534415212888240),(188,33551455035463848864268334),(189,572014334193311791),(195,21103725760616665366321801553984733228),(196,123703179010133),(201,1148519071593185332),(202,16710811712),(205,3910998008641085620268),(206,1121518367771648213),(207,224307217989731),(208,16980287681),(209,127008023109798),(210,106114751766568),(219,11879686184),(220,139104932773974),(221,722987208486467894123423760388),(222,10773348927599370608644),(223,95118829191208),(224,140203235794984),(225,125905692565544),(226,90718635196456),(227,4685941425715100115014),(228,106114751782952),(229,101166680678452),(230,125905692565556),(231,1139534415682830551),(232,125905155432500),(233,172881056776406523952251127530316598870034),(234,1026915284114505769),(235,6567779531162728824884),(236,414377898989232148),(239,15504023604),(240,1324083581899038726),(241,1324114368627269641),(242,11745419304),(243,122057334636689),(244,77380661425348222910210256),(245,11208286248),(246,15503515688),(247,16913178724),(248,1139536614907363414),(249,688374454119786135678038908934),(251,140204645556309),(252,1116998273119723561),(253,4685968447862754230310),(254,631424986976139913159822000214),(255,828757450198941736),(263,8043753302521682133125),(264,101716034101288),(265,117656200593472),(266,8707854109071898083461),(267,16711622696),(268,1144040762948034725),(269,828759099466383400),(270,12953460776),(271,1139477233024032821),(272,16711852072),(273,139103322153165),(274,106114684551208),(275,1468225711097044998),(276,125908578574472),(277,9408776314285026508852),(278,138001058529332),(279,114905475432480),(280,1000287590675154024491852832804),(281,77380403053827703516528760),(282,5152286701149666038394332898271368),(284,69826370838587),(285,2150192940042986827297875802046484),(286,12953526312),(287,3910998007541573992492),(289,1581108),(290,1062970472298815621),(291,11879456808),(292,572010484829118496),(293,12483674284),(295,29140346839060),(296,11879702568),(297,463926289976598566),(299,122406174444907307244519430),(300,123617351006007853526097952),(301,97318524297256),(302,77380661420831419411210273),(303,12415565864),(304,1139533865390080096),(305,1153061709252665559),(306,2576128489248662484058609327276050),(307,136905708208168),(308,1135033564229738601),(309,1062946280693858449),(311,9298185900392490786854),(313,1040428281952796712),(315,972894631326007430),(316,8486511197329034125408),(317,69521647351997886754103337),(318,120410818740372),(319,887265758219247657),(320,1139534415615680718),(321,1139534415010627648),(323,9445881521648483180752),(324,1135023657886941206),(325,712789),(326,262462633281675482617090310160),(331,17114652865),(332,11610259496),(334,140204712829133),(335,7896161332229927927872),(336,140202161373224),(337,53882311630898),(338,122060220711059),(339,9445881518898026217662),(340,1148553160010858686),(341,119860458823823),(342,18438074320190232779202568),(343,16617317551517594679460905620779343892),(344,1139532215585603648),(345,140202162520128),(347,42373807852203824106016370029857513512),(356,1466420),(357,436884902009708561),(358,1153045214095073300),(361,137454054760658),(364,140204444664021),(370,101715899752500),(371,1013429777422925957),(373,16913014880),(374,97867541938228),(376,69825095983126),(377,15503909077),(378,120411020501140),(380,1139536614974136372),(382,127008023158981),(383,104465954029718),(387,46732801212438),(389,1139537163924217958),(391,16711622708),(393,2040001),(395,12483698833),(401,4464607518428148318249),(402,1769950940997263366),(406,4685945929314459148375),(407,74357202849376718119764031),(408,1031422182813761588),(409,1139547059529613432),(410,35738154770449),(411,1139536064412590180),(419,120959232516244),(421,9408979005958091751510),(423,1139536064413335652),(424,140202833780944),(429,2089153),(434,123709555261636),(436,140202094542912),(440,76170628674978484984578208),(443,8449622216635909316744),(447,2072769),(448,101159297933335),(452,1040422781911310423),(453,3837377666631099293701),(454,32946032782365363303489582),(457,32040223973969267557703684),(459,127008962699471),(461,108311694327940),(467,120960776315027),(470,1459221259950268420),(473,1139528367697559616),(477,8449613206687674122437),(479,122106193731489567057715232),(480,1026937276964839556),(482,8486529200182671515712),(483,15101255887),(484,1468220762757849094),(485,35736879546385),(487,1153047412648288401),(492,46733271146501),(493,123709353992340),(497,136903760986196),(499,16711868512),(506,139102718173317),(507,191321466445903),(508,17248010304),(509,15504023757),(510,9335047914476721348704),(511,16980345025),(512,139103322169489),(514,17593729712135),(516,117112150016204),(519,113809252466820),(521,140204713124047),(524,9335034403677772824780),(527,53332622811168),(531,571992889958408224),(532,16980418753),(535,122060220809414),(538,17114456257),(541,15503999111),(544,936843840987472014),(545,9076816019291618295955),(549,1139534415548579985),(552,16980304085),(557,118211594543302),(558,932349587209011350),(560,9076838540038131835084),(564,9445868003702574022853),(565,16913473753),(567,932333093527847048),(569,1040450275608494213),(582,8302034752147771941024),(583,14631444613),(586,15101255893),(594,122060220670106),(596,47831507533831),(597,118210252128422),(598,4095636594410358423596),(606,14905541226988472623148),(610,139105067131052),(614,9445872500154771898583),(615,1148544913740849359),(616,4464566958539885821960),(617,262472608248019529044683407392),(619,8486515701484524347494),(620,32040260876468462656159764),(621,3557064723),(625,999917878962077846),(627,129757740572709),(628,123709488226454),(630,140752589643984),(632,1026944425064693846),(637,15101239429),(642,1139533865389334624),(644,140203236532443),(650,139104933036245),(651,17181909044),(652,127008694296791),(659,4021768548371941965830),(665,50583239565348),(671,120957957210257),(675,46733606740021),(682,68010121097625910757654649),(683,1108007568621101203),(685,124807321944214),(687,9076811514592278274198),(688,2109578592655568337670221215186950),(703,88515048620080),(706,4685909895017532907553),(708,29140413915141),(714,1013431976244936864),(715,138548129570849),(716,1139534415682797773),(717,140752589611168),(723,15436906723),(725,1468287283748200454),(726,14295408692),(727,990909030104408212),(729,101158559678472),(730,1139533859148005463),(732,16913473632),(741,47832312840211),(742,7084297404314439647284),(750,141303956013140),(751,136901949571124),(755,140203236311206),(756,50583239565331),(762,98531513050719486512644174),(763,140202162405542),(765,21441953300487),(766,16711196724),(768,122609573044256),(772,1842008535035191302),(780,1824004582758588422),(789,1648386740299874350),(792,2150185501824502583400235148558340),(795,16711450676),(796,12349120564),(799,1139529467276443700),(807,140204712902876),(813,436884902143975441),(822,3837386693622905561120),(846,125906430828596),(855,1031425481684066356),(860,1117016417612955768),(874,9076667380159930007702),(879,12349235252),(885,47830903455763),(887,1139529467276443844),(893,544758907138607916221928480809),(899,140202162692303),(901,1751936540138848260),(902,140752589668557),(904,1787965337157812228),(905,16912220224),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(911,19948751844240868136501252),(914,3318025),(916,1144032512986611838),(917,2150185501824687082370019671310342),(920,76774722528260949912895504),(921,69825297129531),(930,3252517),(931,1139534415548506272),(933,292763115857453076),(934,25389877416324768745963524),(936,3252519),(937,1148554259388268664),(939,3350823),(940,1769972931565568044),(942,1783483730447679532),(943,1144031411797172311),(944,1819512527466643500),(945,1842030525603495980),(946,490934144717955118),(947,8523702366),(948,108312969494662),(953,14499618272979467206722),(958,135255434215631),(961,53330676514864),(966,16980582615),(969,3837386693624248025165),(970,3318085),(973,3252551),(974,3318087),(977,140751247114413),(984,119861197504711),(986,16980582613),(987,17114833111),(989,69825297096763),(993,3318109),(998,17114521793),(999,17114800343),(1002,139104060465245),(1014,1143994578694602878),(1016,1035947774888738918),(1024,1040435979876663446),(1030,102815075827852),(1031,554003234286264358),(1036,16980222145),(1041,544992186539229222),(1044,17114800341),(1048,139103590449316),(1049,139103322087600),(1053,3984965149811403989012),(1078,29139809861637),(1085,139105000087772),(1090,292763115857379348),(1092,2150098844208105591415719610859524),(1094,1117012568181407864),(1095,1139537714083455187),(1100,436884902143926289),(1114,1031448024491663508),(1129,1022438075987976340),(1135,141304223498304),(1140,17114833121),(1153,1139531116745236676),(1154,139105000063189),(1162,46733271195701),(1164,139104999874733),(1170,1130524467246309524),(1172,3910998007541573992485),(1178,130306355789908),(1179,15503843494),(1183,139102718173331),(1192,140200082030742),(1196,8338793068526037368872),(1204,454896551270432809),(1205,122060287959175),(1213,140754468774108),(1214,262470492037476332793191841836),(1220,118210855846020),(1221,1107986675349504063),(1225,53330676531248),(1233,17181941965),(1234,118761685926023),(1235,118761551667347),(1237,130857387475110),(1239,633901772789241148365995319316),(1242,69825498669118),(1247,46733808001044),(1248,140754468946145),(1251,3910998008641286946853),(1257,118761551667348),(1264,118761551667336),(1266,572010484829143110),(1270,46733808074805),(1272,1153061709118496958),(1274,15369609380),(1278,15503335559),(1281,16980336855),(1282,139103590695117),(1283,66498779274566902011846678),(1284,463926291520200745),(1285,17114833116),(1292,3837377660034230853670),(1298,122105418783588687511167017),(1303,139100973129906),(1305,1108005919353659542),(1310,127008492937429),(1311,53330676187144),(1313,53329065590801),(1325,572024229798355023),(1331,139103590695076),(1332,382843355278901268),(1335,46732801359908),(1342,139104933036216),(1343,69825297104947),(1368,1745043),(1371,1040437078246555688),(1378,140754200477921),(1379,9335115471763895337054),(1384,16980476123),(1387,118761685827731),(1392,314470321470415540720478142508),(1395,17114833125),(1396,9445872500154570481824),(1401,127008023158934),(1414,1153061709118496990),(1425,495453140528439334),(1430,990882638469431429),(1432,140203236565207),(1433,9150233644881339097129),(1434,16980418785),(1437,123709555261576),(1439,9335065929974743187604),(1440,15369781453),(1443,1040455223477338247),(1444,3911142140323983638597),(1449,382843355748802580),(1450,9445881522749001294014),(1452,752158315597078564),(1453,752191854459879465),(1458,1130524467044843668),(1460,3173137230899041058820),(1465,572010485097603104),(1467,1153061709319692478),(1471,990909026748473477),(1478,3910984495093021786156),(1479,140204712845505),(1482,10805051408),(1485,468429889805295621),(1486,127008023109777),(1487,88859885128367218314510342),(1492,1139547059596730488),(1495,936845490254913669),(1498,140200685994144),(1499,572024229395554366),(1505,14905446628855839596585),(1510,136354073288824),(1524,4649056922773817245740),(1532,104465954029703),(1535,32038895664264827462058000),(1541,3099395315889445421062),(1549,17114833118),(1552,1148557008100319422),(1554,32038858743756181790359570),(1558,138552894742660),(1561,35738288988177),(1562,468430992672219143),(1563,10256777037091996581897),(1565,46731995906053),(1566,486445391383175204),(1570,3837386691975785865248),(1572,7231862348606625349765),(1573,122408425186410819356295234),(1574,1153039714992767040),(1576,138553432137854),(1577,119688342092277903713206338),(1581,140204713099439),(1582,131400163115070),(1584,135255434059942),(1588,1121517267924459668),(1589,1004420928095387712),(1592,8523395679381877997718),(1595,1108004270019068111),(1598,8412688191693260423366),(1612,35738154803217),(1619,14905446628856040955950),(1628,1567303803656110161),(1631,990912328840544404),(1645,16711868600),(1647,9335065933273747816608),(1652,7674728314963237724242),(1653,5704802357),(1654,15101255873),(1659,1153045214564942039),(1664,999893686014886030),(1665,544991084745760809),(1666,69825498636355),(1668,6494042131851214160008),(1674,140754602811582),(1675,1035953266741813289),(1677,14227628085),(1678,1116968032187777040),(1680,17593662578695),(1685,1013430876934627488),(1686,16711950551),(1688,1564844),(1689,139102651064525),(1690,572010485164728385),(1698,22542136016913),(1701,127008962543780),(1704,130857387614374),(1705,1013431976446263501),(1707,88859885128368867581952006),(1729,139105000063069),(1732,123314344747336099095494722),(1739,468430988847120391),(1747,17181941979),(1755,292768063793922065),(1761,139103590686896),(1762,10773348927599706152964),(1768,1153045214564819104),(1769,127005137092758),(1772,69826371084375),(1777,1022438075987951764),(1787,140752992198832),(1789,140754468774115),(1791,17114833101),(1797,122060287959187),(1798,1153060608197394608),(1799,454892702778335252),(1800,53329065574417),(1806,3874271165776117669908),(1808,3726656680787848798228),(1811,468429893160902701),(1812,3800484171886811750438),(1818,3837377684775725506565),(1820,127005942448278),(1827,436900846203306001),(1829,15089914069593136472110),(1839,35736879530001),(1840,17114833127),(1846,1153060608197533870),(1847,139103590523025),(1848,140754468700334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751197 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xadc1e28ae710fd 0xd9c61088d6856f 0x12415b82b98af6 0x13e241804e8093) (w 0x33dc13180a90501 0x124054c5670de2 0x1243db88b88093 0x1e743f580b88093)) (q (w 0x19b46228ca71c96 0x19b439540b98b42 0x11c57388bf0172 0x3dc1838133023a) (w 0x22f446088c3030a 0x2e667586c3000e 0xa2c45f8ae70239 0x23b215bc5eb04c7))) (q (q (w 0x2e40a8c2b702a2 0x23a408e40b98092 0x2e602480b9056f 0x12405c83b30239) (w 0x2e61dc8c488093 0x1b9c6ff8d15054d 0x12445c868906ce 0xa9e27680168093)) (q (w 0x168407a83c9173d 0xa8602482a08577 0x4340c981bf03fd 0x97c099812d00d6) (w 0x1c02d811c8327 0x12320ffc2a100b7 0x2d40cc83f30a56 0x2d62798485010a)))) (q (q (q (w 0x17041d1867703ad 0x1a944e041d78b8a 0xa840a881fe857f 0x1c34048855482a3) (w 0x15bc37884ed057e 0xfcc32586da8123 0x7141e186210436 0x175c591822d00d6)) (q (w 0x4540ed81310016 0x2544180810d0236 0x1a24348850106ce 0x3ac2d0825f0592) (w 0x7c45785eb0326 0x120c0484193828a 0x22c415081450326 0x126024815110de))) (q (q (w 0x124379868900c5 0x18e2ba80168093 0x3542048ce1d055d 0x546024862d03da) (w 0x1240c9ce610239 0x11f400b404982a2 0x2c343378287099e 0x54628486f10ace)) (q (w 0x7161bd8a2506f1 0x7fe17084e7096d 0x2c15283e51c15 0x281210dc08100f6) (w 0x111c191422d8b4a 0x40c59682ec850f 0x73430d826a8543 0x74404080b884d7))))) (q (q (q (q (w 0x383c29083ac8173 0x17a416282bf896a 0x3c600180f10922 0x472163c3ad0969) (w 0x2cc447642d58696 0x170a16ac2d515ce 0xe8c09c88e30ab6 0x46425a81a704c6)) (q (w 0x2da413a849109b6 0x7e45f4810d008e 0x30ec183813319d6 0x151c07b8185110a) (w 0xd043618691024e 0x1241b5828b01be 0x1d143bd833e84c7 0x76c1038255037a))) (q (q (w 0x2b9c08e82c90bee 0x1e0c2d48c3b063e 0x1241458005030a 0xae615c88bc85af) (w 0x1416b85ef05a9 0xd0402482630572 0xacc1b442638516 0x7dc43f42b38516)) (q (w 0x31345c781f68573 0xa2c131836907f2 0x2d0400b41f78d86 0x233c0ef88cc84c7) (w 0x21d216ac5ef0be2 0x78a16bc2971662 0x6bc50c820d04ea 0xb5c3e6887683c7)))) (q (q (q (w 0xda213ac5ef0be2 0x1c3400b42d78516 0x1a1c2b386dd0d56 0xaa216ec0650de2) (w 0xd042b782a98e1a 0x7de34481f70de2 0x1bc431681e913e1 0x24c43f41e98906)) (q (w 0x19bc355826285d3 0x159c0a886dd1a2e 0x19437880490d0e 0x1940f484d680cb) (w 0x49a032c0490bde 0xae20a8c1f71326 0x7a636183f916ee 0xd4c159426382a2))) (q (q (w 0x98e1b382628567 0x98c1b489931179 0x7a2131c00703ee 0x15fc6e841e98566) (w 0xd9c2b386f10036 0xdea00dc26303ee 0x6c08e86a504ba 0x98c378800703ee)) (q (w 0x1c16e83688037 0x6e1b382630036 0x17c45988e6111c5 0x9d402441f78092) (w 0x6c0a8825d85ae 0x6c1b3806482a3 0x151c5f4401b82a2 0xa5414880df0d86)))))) (q (q (q (q (q (w 0xa2461b813280cb 0x1c643ca80f101ee 0x1943db8185038a 0x6c00380df024e) (w 0x26c00540658092 0x62c0ae8441175e 0x204c628848701d2 0xa6c14786c30272)) (q (w 0xd9c02480650036 0x383202dc05b03d2 0x202c24388ed0dce 0x17bc68b825d0536) (w 0x6c147804900b6 0x6c0fb81928037 0xadc054801b80b6 0x306c45c401b8036))) (q (q (w 0x37fc031405b8036 0x22e4373868916aa 0x6e02d83670036 0x1a2437883670551) (w 0x18e21f801680b7 0x5044c489a70f61 0x138438384ef01ba 0x6c24c868709de)) (q (w 0xaac06540658af6 0x91c04dc18b019a 0x32e23a80168153 0x33612380cd0136) (w 0x6940e4811f0da9 0x49e3dd891481e3 0x340209cc239047d 0x11d405084410af2)))) (q (q (q (w 0x1fb20a0c18b023e 0x5a0a8c68f006e 0x4f422e415d8a8a 0xb7c4e382e0827b) (w 0xc601883928327 0x1afa066c18b0199 0x4c01841c98ce6 0x2042018cb5305c6)) (q (w 0xc20f4cd1d0136 0x147c6c4897d1c96 0x227c47880318a42 0x33c00541f781ee) (w 0x12ac38c811303d6 0xc1c0e484bd008e 0x184c12288850266 0x2f340fb843f111a))) (q (q (w 0xd041a183451406 0x1edc47f88f10996 0x14743c6818501ee 0xc60568030819f) (w 0xdec1478c5d0ca1 0x280c5e6888d0c26 0x23fc2a9843f030a 0x227c47880310f6e)) (q (w 0xc63c680f7019e 0x2f34147829303d1 0x33c0188a031326 0x2a440840318f1a) (w 0x22da054cbcd1a3a 0x1a4a067c0311752 0xc426586f707c6 0xc647e80cf0d02))))) (q (q (q (q (w 0x34c412582cf0605 0x13dc3408266819f 0x15cc00b40318062 0x7a62bc83ba8393) (w 0x52a0fbcba911f9 0x2a11cc5a50c1a 0x5b412281530276 0x62c4468613011e)) (q (w 0x5a122c4871406 0x97630683fb15a2 0x98e07b81851a89 0x98c40881410489) (w 0x23f40fb88b70a3a 0xe8c53442458062 0x18e737806284c7 0x91402b878d11d9))) (q (q (w 0x4cc01c8e2884cf 0x1d9441d40399876 0xcec19c80390522 0x17b40d7818505c6) (w 0x31a43c688b88073 0x4d213ac51d01d6 0x26ba13fc8b904fe 0x9d428e827f0dee)) (q (w 0x99c01885ed048a 0x6740f4813484eb 0x1e3428e88b911c6 0x5a09ac275048a) (w 0x204c03581410452 0x47c5198e110266 0x238c07b868108d6 0x383a0cec78d030a)))) (q (q (q (w 0x3dc01c41e9937e 0x6743c688a311ea 0x91413381350a42 0xe61f380318062) (w 0xbfc00e81e5019d 0x63c027401d8ab6 0xe401888d50a3a 0xe626581950063)) (q (w 0x3422067c579002d 0x17c2cb413584b6 0x14741ff405f82fe 0xc6018803910fa) (w 0x23f20cec18d0449 0x2002018c0390062 0x6741a9811f034a 0x3c40ce4039847a))) (q (q (w 0x5a078c23d0d1e 0xba0d2c5410a5e 0xf34107402f8106 0x37404183b70822) (w 0x2ee1d180ba81bb 0x4cc03680710165 0x132c50180a9060e 0x3dc0c2889f0062)) (q (w 0x21f40fb88b711fa 0x9da059c0f111aa 0x1a3c55889a518ee 0x5c2078c4ef0932) (w 0x198c2458a6f034e 0x183407b80310966 0x23f407b8e2111c2 0x2cc07888b70062))))))) (q (q (q (q (q (q (w 0x13a42af80168167 0x13405941e589e6 0x1ec40bb40b391fa 0x13cc37e84cd1066) (w 0xb044c58a7e82ef 0x4d4406824a83ef 0x47c698801c826b 0x7740bd820a803b)) (q (w 0x5260a4840e844b 0x269c16884430f61 0x5d40058ad7074e 0xa424c85a7134a) (w 0x8f627b868100ae 0x65605984cb0329 0x2c3d8806b02bd 0x25ac2ab84e30266))) (q (q (w 0x162c08685491466 0x1a0445c80f7025a 0x8f43c6818509ee 0x1e3401881950b72) (w 0x16446a40318166 0xd4202cc5490aa2 0x121c00740b38906 0x6560c18d2082bf)) (q (w 0x204211ec28b116d 0x68447e415f82be 0xc4463823d10fa 0xa743a9864e847b) (w 0x96e0f68dd2848b 0x150c02c864f11fd 0x152446388fd0666 0x3041bc40598062)))) (q (q (q (w 0x2384478889f025a 0x8f40c283330052 0x30601888c711fa 0x8f2007c247001d) (w 0x1c438b4247947e 0x1d7425e8db684cf 0x9d603887110e2e 0x9d44088487001d)) (q (w 0x1bac123812d0222 0x30419c833b030a 0xccc44f88f11562 0x8f401888c711fa) (w 0x6bc2f681d2801f 0x23c444f800f0183 0xccc01488e111d6 0x1fc11e81850dd6))) (q (q (w 0x3e01888c711fa 0x150c0078a0b11fd 0x3e01888fd0666 0x120c37e82230465) (w 0xccc2a1800f11aa 0x592007c03111fa 0x15bc02d416589f6 0x28e1e880a280b7)) (q (w 0xf84034816704f9 0x28c44680fb05ea 0xedc1cd800903d6 0x281c004cab1075e) (w 0x3ac02c813100d6 0x3dc45b8543030a 0x8f401888c7001e 0xde464c84bc80b3))))) (q (q (q (q (w 0x1a4147815e80d3 0x164088871706fa 0x3b407988f1113e 0xc44638ab1030a) (w 0x3dc45b823d11fe 0x1b413a4059801e 0x24263849b0152 0x150c478889f00d6)) (q (w 0x14fc14988108013 0x1d7425e826d1326 0x4c408887110e2e 0x16419d83390012) (w 0x3cc07588f1113e 0x22dc2a1818501da 0xc4463800f01ee 0x302004c23d11fe))) (q (q (w 0x23ac004818501da 0x2384478889f00fe 0x3c07b88b70052 0x8f401888c711fe) (w 0x1ae42ca400991fa 0x235424183db031e 0x3dc45b80eb0012 0x150c1224009801e)) (q (w 0x2400780f7116e 0x234c2f1400991fa 0x1a2431681ed0bce 0x10d40d28346801f) (w 0xd8c11a4059976a 0x28e165881080db 0x2322054c1eb05fd 0x1f400540c18372)))) (q (q (q (w 0xa445f407d8106 0x2401880c08107 0x316c03c8e7081f7 0x1a520afc67d0826) (w 0x59e0048683042e 0x1bdc01882210239 0x74a0b3c00902ce 0x6bc2f681b989b6)) (q (w 0x15c28a88ec83a7 0x21fa02bc0090d06 0x2418986830a2a 0x8863da8008842f) (w 0x88401481d311c5 0x85c0c2805702ce 0x3ec2a88d050ece 0x15c11085b880af))) (q (q (w 0xa2c43740578012 0x2418980fb00ae 0x220c459810683a7 0x15c14584a90b96) (w 0x3ec0b381d3030a 0x22b43818ac482cf 0x59c02b80090d06 0x1a0c05780fb0516)) (q (w 0x1a0c16c80578012 0x1bb40af40af8012 0xc408e800900ae 0xa2c07d4009815e) (w 0x158c00b40098012 0x15e18588ec8063 0x22e2057c14f10e1 0x1542ea40fb8506)))))) (q (q (q (q (q (w 0x2bc46440558ba6 0x53e0fa8bf8815f 0x57e47780651181 0x69c13981b704b5) (w 0x59e0868b6909b6 0x74e48080651191 0x24265808900ad 0x48e09188ce8113)) (q (w 0x34e3f28c5301a5 0x7d6440806510e1 0x85e45e806511b1 0x8860bd83451325) (w 0x88e45e81f1066d 0x23e2119c747002d 0x229a11ac8c300ca 0x7f211ec88700ca))) (q (q (w 0x1a241b3854310f6 0x232c0fec6a5053a 0x91e2da88d6848b 0x8fa136c02301dd) (w 0x10140964273849e 0x2be05788bc84eb 0x36a13bc0fb1159 0x38c46c40db8a86)) (q (w 0x38e0e980af00ca 0x13841f984a100f9 0x1a2c27984830ad2 0x9d40f9427d87a6) (w 0x22fa0f9c12d0266 0x21da13fc8e500ca 0x21c2141c8ed06fe 0xa0c179828986fe)))) (q (q (q (w 0x37dc03c83fe8527 0xa4c437821d0dfe 0xe443f42938506 0xa4c155c8c90553) (w 0x2edc0bc42938506 0x17a4350831f0a42 0x22245b4823f0272 0x4cc13a8b73004e)) (q (w 0x76209cc0f7025a 0x8fc0cd82df0b0a 0x7b44d5417981ee 0x1a840c986cf0c42) (w 0x3dc09c81790586 0xfbc625822e8273 0x148419e83a30efe 0x3642f482df096a))) (q (q (w 0x1ac0138b69058a 0x3dc096813304ea 0x64e04280cc82f3 0x47c3fe8c710ae6) (w 0x5e40c1837f03da 0x4e411b828907a6 0xa4c155828907a6 0xe443941398506)) (q (w 0x2bc141803984fa 0x206400b41398272 0xf4c0d088bb018a 0x38c2148df704fe) (w 0x7d43458065043a 0x57c10983f903a6 0x391a062c0090272 0x4e6653897d1896))))) (q (q (q (q (w 0x148409c83450cb5 0x202c16285e905be 0x1ac01380cd16d2 0x4cc0968b7304ea) (w 0x280c45880f70a8e 0x61402b88ed01e2 0x1e443d40cd8012 0x30c0d18d510cde)) (q (w 0x13aa03cc3d303da 0xe8c44783ef0c02 0x3642f484b50a3a 0x1ac013810d16d2) (w 0x3dc099812d04ea 0x72209cc3d300f2 0x68c63881b70f46 0x1c240f6811f04b6))) (q (q (w 0x1a4434783d30272 0x10ea09cc5810012 0xbc482800b0cde 0x5e60f681b70c2a) (w 0x102424786130429 0x4b41db80a70936 0x5e46e9810d029a 0x7b45588543014f)) (q (w 0x1ac013816682f3 0x3dc099812d04ea 0x1a3463081791156 0x33409c88c903da) (w 0x336361836b030a 0x15242b4832f0da5 0x19dc0db802f0c42 0x47c12d8d5118e2)))) (q (q (q (w 0xf4c34581ed0186 0x21ec298815c805f 0x318403382a68273 0x7b434684830dfa) (w 0xbc46488bd02bb 0xbe06280cd0246 0x68c6a8866f0271 0x57c1e981ed0186)) (q (w 0x7f400d40c58012 0x2406280cd9196 0x37c004802f03a6 0x1f405f8882805f) (w 0x221c1e98ad719d6 0x243488893001a 0x24fc0a48016801b 0x280c69984ef01ba))) (q (q (w 0x136c06c8090817f 0x11c0138b69058a 0x24607b83070266 0x48c0c280bf1162) (w 0x3401788ed0506 0x3761bf886e818b 0x68c33782b110f5 0xdfc55b89591356)) (q (w 0x4e606282a907a6 0x22e2048c1850121 0x4e4179809100f2 0x1e6062800d005e) (w 0x28f427782fd00a5 0x14e1e98af3092a 0x14641e38067002d 0x23320a4c8ad0273)))))))) (q (q (q (q (q (q (q (w 0x36470e41398272 0x4cc0238b6909b6 0x59e05880f7025a 0x35c0bcca030325) (w 0x2ba417383c081af 0x13cc28c83650dfa 0x4e40b3817f01ae 0xf4c00681490472)) (q (w 0x1e401c801500a6 0x24006802f018a 0x5414488c8802b 0x2ac463080a68073) (w 0x7b434688ab0a86 0xbc01c81850122 0x5446488c1001a 0xbe03e8b46801b))) (q (q (w 0x3445e815d1181 0x592006c0151192 0x91c27c8ab1005e 0x132c02b811d0112) (w 0x3fc00740158012 0x7b449b81c1034a 0x3e08e80151202 0x34265821f00ae)) (q (w 0x36c458400d8012 0x48a00ac0eb01ee 0x93c141833b0f06 0x3ba017c8ed002a) (w 0x34c425540398302 0x7b4061867700a7 0x3401783d3049a 0x22c0828134805f)))) (q (q (q (w 0x1e60c58ab10016 0xe8c45f81a71a95 0x3dc5a9801305c6 0x2144fe80791156) (w 0xcec1268c99100a 0x15c006807f0512 0x2322006c009005e 0xbc02b800d001e)) (q (w 0x36415f400d8012 0x11c0898019058a 0x4cc45887190f2a 0x11441df886d025a) (w 0x541418123030a 0x132c06f800d1126 0x5602882ac801f 0x11ba017c47b0195))) (q (q (w 0x1e600b8c6b0436 0x21d421e81af04c5 0x1e411685450c3a 0x2e5471c802f011a) (w 0x38443fe811f1406 0xdfc0fc886f01ee 0x31f203cc0090d22 0x13cc11c84830b32)) (q (w 0x9dc1bf88730ad2 0x1e61e982f300f2 0x126427782fd0ddd 0x162c1638cb8810b) (w 0x1a7c364858d083e 0x8040cf89930cca 0xb1426d80d91c1e 0x4b40998047020e))))) (q (q (q (q (w 0x1f0c3ca825910da 0x972044c185077e 0x1344457408b872e 0x1bc09880510116) (w 0x22407b80ed020e 0x346c26580df030a 0x3c0068079010a 0x14f422540518012)) (q (w 0x22b42008802811b 0x1524447842e814f 0x383c71081f70a3a 0xf4c08f82390272) (w 0x2143478e5f014e 0x4c400a81068187 0x1d40c0829b066a 0x30c07b80ed014e))) (q (q (w 0x7e40428d1b00a2 0x1a44007807906d6 0x2426580df001a 0x1941bf8880801f) (w 0x240c10740158012 0x13bc17e87290066 0xf4c004806515e6 0x22c0f4827e8067)) (q (w 0x4cc03587310746 0x22ec07b8e5f030a 0x132c032815f0066 0x21c59d40518012) (w 0x14446c84f315ae 0x22ec07b8e5f102a 0x57c1e980150066 0x24032800d001e)))) (q (q (q (w 0xdfc43a400f8996 0x238c0d389f4802b 0x54c28e8e210a66 0x5cc00b809b016e) (w 0x2c152813b0ae6 0xf4c1a989fd173a 0x30b417988b901ee 0x65c15e8487175e)) (q (w 0x22e407b8e111026 0x23b4175887f05e6 0xce007887f001a 0x2b5c23989fd0015) (w 0x235c40984f3090a 0x3dc01980891cbe 0x74c1e982f31172 0x3c45188f511da))) (q (q (w 0x3e00680090996 0x3c02b807f0511 0x2d9448c40338012 0x2c08683b71c72) (w 0x1bc2a18ab10262 0x3b438b88ab008a 0xefc43680eb01ee 0x230c02b81850112)) (q (w 0x2012028c009110e 0x1e627c8e5f011a 0x2cfc1ed867508c1 0x1a3427c807901d6) (w 0x1d1c033803080f3 0x2014242819919be 0x1e445580f71cbe 0x7e402888bd0a7a)))))) (q (q (q (q (q (w 0x34348803306d6 0x24007805700fe 0x2403f80cc8063 0x2400780570062) (w 0x29fc138828c8063 0x76c70781190586 0x3844014838911c6 0x1544004811d11ea)) (q (w 0x1f1429240339192 0x1824178858b083e 0x82403781250252 0x238c0ed81af0be2) (w 0x154401980290712 0x4744518057001a 0x2400788c90516 0x24c12340338062))) (q (q (w 0xc4464887f0066 0x992019c009001e 0x1462a881850202 0x53c40983411865) (w 0x144123816513fa 0x1a44019836b03f2 0x23d44518057001a 0x3c01888c9023a)) (q (w 0xa5c02b40338012 0xcc4808009001e 0x8c202bc03110fe 0x1d540e281e306da) (w 0x6bc2f884db0e2e 0x12a4436802911c6 0x23d4451800d030a 0x3c01888c9023a)))) (q (q (q (w 0x91a006c0570012 0xcc480800d0166 0x3c01888c9023a 0xdfc0fa400d8012) (w 0x3dc6c181fe801f 0x12ca018c14b0cde 0x19bc01886631b06 0x3dc00a860d0296)) (q (w 0x1d5c3cc82ba8067 0x13642908d890ee6 0x168406f8b73188a 0x19e501809a80af) (w 0x1e60c181790ff9 0x3dc00480570065 0x7fc3ea814a80ff 0x17ac1e2809f0c1a))) (q (q (w 0x4cc013804700fe 0x3dc1bf8079060e 0x2fc68d85c701ba 0x240078009001a) (w 0x8c06e40798512 0x1e600480790516 0x383c0bd82c317fd 0x302c07c8e271c22)) (q (w 0x136c61e842502b6 0x6bc50485a11b2e 0x17bc01480151a06 0x3403c80df094e) (w 0x8c00780090046 0xb0c05e400f8012 0x383c41d82e3074a 0x3dc01981af1412))))) (q (q (q (q (w 0x3c00485ef01ba 0x37a007c00d00f2 0x311415d403381fa 0x1c416281bb0b42) (w 0x1d143a881f30226 0x1d7439287190f3a 0x4b409982750ec2 0x61400480ad110a)) (q (w 0x1a6653806880e3 0x1ec43b484a108b5 0x16fc5a08a67002e 0x1140ca8c350b3e) (w 0x8840c280690e2e 0x1c5c07a88af126a 0x280c0c9880300d2 0x1c407b80f301da))) (q (q (w 0x346c26581850442 0x3c004803308a2 0x1ec422d4079801a 0x299c4fa8675002e) (w 0x2d04067809680ff 0x14c33b86790b7e 0x1fc0e1801d0422 0x24d4347811f1406)) (q (w 0x1e42f58091115e 0x3c26584511a36 0xaba00ec009001a 0xb1406c84db0cda) (w 0x11c0488b6900e2 0x3dc1838133004e 0x7411e80bf1176 0x3426580650066)))) (q (q (q (w 0x7600781850012 0x1c84098806900ed 0x3d41928b690e2e 0x3cc0768029117e) (w 0x221c0c2822100e2 0x20a03bc0090046 0x2401180770bd6 0x22ac07b807080ef)) (q (w 0x1ac12b806880f3 0xf0c0c983f302b2 0x118c281849313ca 0x924080858d09a6) (w 0x1e4145855101aa 0x1dc68d81850442 0x346c04888aa80f3 0x92419684d28107))) (q (q (w 0x1e4041828b0aa2 0x1a4403b8d1b0a02 0x3400781850b02 0x240198009003a) (w 0x1e607e88c280ef 0x20e00480230489 0x20c042c01b02a9 0x2400e80770107)) (q (w 0x242f781b8803b 0x202418b805c80ef 0xc0c2ad82cf14ce 0x434100837b0682) (w 0x61472f812d0266 0x17634781af034e 0x3dc4578a0300fd 0x69c0d7845100ba))))))) (q (q (q (q (q (q (w 0x1a441b581f900ee 0x3c0068033030a 0x346a02ec009003a 0x26fa02ec05d08a2) (w 0x22ac1d1803101ee 0xcdc01488310c1a 0x14403b81a7035e 0x21e0048033030a)) (q (w 0x17404380c9110d 0x74007800d0012 0x5d44d2815080bb 0xe4a043c49909de) (w 0x148428f827f00c6 0x17a45018e0f096a 0x2da440a82c501b2 0x3dc1838e5f04ea))) (q (q (w 0x19411a80871176 0x61443685c70996 0x18e00480830012 0x17403180c90479) (w 0x3c1b5801d03f2 0x3e00680090d22 0x138c08b83f50015 0x13bc0b1803f12d6)) (q (w 0xac537401d9a66 0x21ca015c0f7013e 0xfe1bf88df0b36 0x237c3068dfb0295) (w 0x17600485eb002a 0x1e5400c80d902ad 0xac3a187490e16 0x184369402b81ee)))) (q (q (q (w 0x2b840e384471252 0x6d41518b490d42 0xb7c25a87930cca 0xb1406c84db0bd2) (w 0x2da42d0800901ee 0x4cc13a80270056 0x208a031c0f7025a 0x2407b804b007a)) (q (w 0x18c0bf803e807b 0x7413b84cb00ba 0x3ea01fc4cb01be 0x141405781890046) (w 0xfc675827680bb 0xfe004805d003a 0x18e24a837f10e5 0x89410682c304e5))) (q (q (w 0x1cc0d6858907b2 0x1ce00480f70bde 0x7644f687950215 0x20e07b823f0ec2) (w 0x17bc6cb809f14dd 0x7ea043c00901ee 0x17bc31281dd00c2 0x54306803080c3)) (q (w 0x21c0d480830586 0x9dc019807300c2 0xfc004805d00c6 0xb8c161823a802b) (w 0xcc00a81af1c1e 0x174031827701ee 0x2401f85ef00c2 0x5407181f4802b))))) (q (q (q (q (w 0x56004805d0996 0x1545cf86230791 0x44c01286610063 0x1e7438c80030002) (w 0x2b43ac874f0ec2 0x17ec2eb400181be 0x1c5c001c04b186a 0x40dd8661058a)) (q (w 0x37c3b087150e86 0x1c7c0974001815a 0xb140d9800316d2 0x60416f82e30cc2) (w 0x600088850676 0x1d3c3b0879d0061 0x7445640038eb2 0x1f2a00ec00f009a))) (q (q (w 0x111c2fa85590f36 0x1b4c32c869f0ba6 0x9631283450d9e 0xf4001c0130005) (w 0x62a380010b42 0x37c012801d01ee 0x3400780150996 0x7627c83768027)) (q (w 0xe2d080ad0005 0x1e6420485ab1aad 0xc9459f89d30e9e 0x7445f800301d6) (w 0x13ec03e800b008a 0x22ac29e84f9127e 0x54004850500f2 0x9d408782668007)))) (q (q (q (w 0x348200ec12d0266 0x3cc07687170222 0x3bc01c8069003a 0x1e400a80030046) (w 0xe2001c0090a0a 0xd14012837b0046 0x141400a800302f6 0x9400040038012)) (q (w 0xc0c4800181ee 0x2400980790a0a 0xe006800f002a 0x39b2009c2791159) (w 0x22bc0bb802584a2 0x171c00986fd092a 0x2400185eb001e 0x11c0154013801a))) (q (q (w 0x3dc0968133004e 0xb34140859c804f 0x35c27986fd0906 0x4c07b802702fe) (w 0xc2f5800f002a 0x370a009c00d0012 0x141419b86fd004a 0x2400185eb0026)) (q (w 0x220a001c00d001e 0x33ac4458887092a 0x2a009c0090192 0x1a3c4d28175006e) (w 0x171c45684ef0932 0x50400b4025809a 0x23c05d827a8057 0x280c01585451cde)))))) (q (q (q (q (q (w 0x25ec278402b900e 0x1bf41668281039e 0x3dc72f802b0996 0xae2e38015004a) (w 0x38d401e84db0e2d 0xac018c1af0b42 0x3dc2a3874b0ec2 0xcc0308013004a)) (q (w 0x9600480150bde 0xcdc282826d03e1 0x82c1c0837a8057 0x1d40c0829b0256) (w 0x542f780250056 0xe4132402b8012 0x3ac07688b51156 0xcc29e83370056))) (q (q (w 0x9428280150026 0xe3407c402b8012 0x136c61e842502b6 0xac0d78a091b2e) (w 0x17bc0308013002a 0xc4111402b8012 0x3dc2a3874b0ec2 0x94282802b0312)) (q (w 0x17bc0fc80610066 0x541b586910006 0x24006800f0026 0x236424a88ba8007) (w 0xa740a3402580ca 0x232c37484830b26 0x141401183fd09f2 0x960048025010a)))) (q (q (q (w 0xae29e817f009d 0x1f0c3f583f70c55 0x1d843b180550032 0x1684058803d0cda) (w 0xac01388850bd6 0x129c024815511b2 0x2b414582350026 0x5401280f70012)) (q (w 0x2054279844a8027 0x55472f88d90a7a 0x129c07b80130036 0x3c00a8003004a) (w 0x22e2001c009001a 0x21fa007c00301e2 0x21fc10e8003033a 0x11a41f740138006))) (q (q (w 0x188403e83c30052 0x124c6ec8ab113ca 0x9242c684d308c6 0x4c1b581850e12) (w 0x1b0c47a88a30d22 0x23242a888b90b02 0x560048003001e 0x121c012cbaf0015)) (q (w 0x384440982bd02d2 0x23d4028887f031a 0x149c61e402b9146 0xa447181af1412) (w 0x40400a8ab10056 0x3c464855101aa 0x3e00680031172 0x17c01385eb00ad))))) (q (q (q (q (w 0x3414580f710fe 0xc451800f0012 0x2441108070802b 0xc47a88a3002a) (w 0x34007828b01ee 0x129409f809a802b 0x129c08e85490436 0x1b32015c487057a)) (q (w 0xc631281dd101e 0xce04381a90105 0xcc01e823b0c61 0x1cc01581270062) (w 0x228c47a85ef10fe 0x2407b8e111026 0x148406c82c68057 0x1e5400c8717035e))) (q (q (w 0x30ec1df807704ea 0x540158185060e 0x228c006800f01ee 0xdc2007c00311ea) (w 0x2ac403e804313c2 0x235c27c8537031e 0x1dc1b980f8802b 0x282437d81010836)) (q (w 0x238c2a48371035e 0x63c02280290086 0x54389853702ca 0x125427c88c904d2) (w 0x2400685c71172 0x3c46b88f51146 0x33b408e40158006 0xae46b887f094e)))) (q (q (q (w 0x60440985690169 0xac00085eb004e 0xa2c46b88f51146 0x600484a7023a) (w 0x15a408f8d5303c9 0xba472f8813090a 0x47427980010d1e 0x235c00a84a701ee)) (q (w 0x6001800d001e 0x204c336801d0ec1 0x2214014819311c6 0x6142e38269015a) (w 0x23d445181d3012a 0x3e48080090036 0x1f8c0f0862b04dd 0x19b462283250e9e))) (q (q (w 0xa447185a101ea 0x228c0098185001e 0x171c480801b04d2 0x2400680030002) (w 0x4e05988d6801f 0x4480801b001e 0x92007c0090006 0xbc0c882bd02d2)) (q (w 0x384440980951562 0x5643f80090036 0x63400480590035 0x240443f801501d6) (w 0x560018001001e 0x5c5bf816d0015 0x4340c5816b034a 0x254708812d1026))))))))) (q (q (q (q (q (q (q (w 0x76004801b1562 0xd24161896903dd 0x240400d88f5194e 0xb6c10340258012) (w 0x940ee82910f06 0xc9438b8785038a 0x12a4436801d01da 0x228c1b38015030a)) (q (w 0x240400d826911ea 0x74c006800f0b8e 0x4c00180090002 0xc00089010036) (w 0x6c45d40018012 0x102416980168007 0x13e41ed8d2b124a 0x92a004c18f0a6e))) (q (q (w 0x11d42208d31027a 0xbb2006c06d0142 0x42d6863f0cf2 0x150c4928904801f) (w 0x1582009c0010b5a 0x75a00ac1db0002 0x19bc00ec0011b06 0x8aa012c60d14ce)) (q (w 0x5c2013c0010316 0xae3068a670cea 0x302017c0010171 0x20400540318516) (w 0x40e5403380f6 0xe600082ec806f 0xb9201ec0010b59 0x4164403f8002)))) (q (q (q (w 0x11e00081bc8087 0x742024c0010399 0x431b404b8002 0x13e00085de809b) (w 0x17f2028c0010c71 0x428b40558002 0x16600080e880af 0x2e3202ec0011849)) (q (w 0x43a6405f8002 0x16000800480c3 0x1aba031c0010d39 0x46e240698002) (w 0x1c6000809c80db 0xbe2039c0010b99 0x436f40778002 0x1ee00085b280f3))) (q (q (w 0x77a03ec0010661 0x405240818002 0x21600082428107 0xc3a043c0010211) (w 0x408140898002 0x7e000801e8117 0x6fa046c00104bd 0x40a2408f8002)) (q (w 0x24e00082988123 0xb5204ac0010241 0x413540978002 0x600082a08137) (w 0x2352001c003116d 0x6c465409d842e 0x2b4403f409f918e 0x296c0708bc280ff))))) (q (q (q (q (w 0x1884407803b0bb2 0xa6c40184870ca2 0x14c0ed8207051e 0x10c0d380491b2e) (w 0x2442f784cb01be 0x1fc04080291162 0xa457388bb115a 0x22e42d48935166a)) (q (w 0x22453e407f8052 0x22e4347807f116e 0x22466d407f8052 0x1b3c0ed880e8143) (w 0x19541e7862100a6 0x22641478813090e 0x2442f780431326 0x203c52d8d88814b))) (q (q (w 0x195403786210032 0x204c3a2848700e2 0xa6c5e187630eba 0x2442d4828f052a) (w 0x228c03f84cb01be 0x9540728046814f 0x29c056c37d040e 0xd041a184ab03b6)) (q (w 0x37c02185a9014a 0x1fc61d84270996 0x1c2404885ef003e 0x296361836b11ae) (w 0x5f400580e702dd 0x92c2a48143050a 0x14c08f831d0e66 0xfc02f8d310086)))) (q (q (q (w 0x12c6988303007f 0xde40b080250092 0x132c06f868f0086 0x47c00f807f084e) (w 0x124416340a78122 0x186400c87170a42 0xe642eb40198f2a 0x1bc03840af872a)) (q (w 0x2f0c3ae80190e8a 0x37c04885a9052a 0x12f2058c07f0996 0x81c03782550032) (w 0x2ce058837d0416 0xd0c25581db015e 0x37c02185a90682 0x1fc61d84270996))) (q (q (w 0x29c04885ef003e 0x196414340a7814a 0x188436781870da6 0xa6c40384870ca2) (w 0x109c1bd8161051e 0x89c36640af8bde 0x1bc310880f0bb2 0x1d1424380710ca2)) (q (w 0x2f0c3ae88070f3a 0x16a414782950536 0x76c05680df0122 0x2bc1a083430956) (w 0x132c06f80430b52 0x7c03f8c3b084e 0x29c30680910bde 0xec0584071814a)))))) (q (q (q (q (q (w 0x14c32881db0c42 0xa3c4058049090e 0x10c4c98899004a 0x24403f8c3b084e) (w 0x18340408893003e 0x12ac0ed80b2814b 0x16a405283410686 0x109c26580df0086)) (q (w 0x7c048807f1876 0x1ea052c0811126 0x80c024804b007e 0x264c1bc8025052a) (w 0x1fc21384cb01be 0x2a012c091003e 0x3ac022802f00b2 0x2f0c40581330032))) (q (q (w 0x37c2d4829b0406 0x1fc0488c3b0996 0xbe0408893003e 0xd0c26580df00bd) (w 0x50473787f0807f 0x81450180751016 0xbc1be803f04aa 0xd041a184ab03b6)) (q (w 0x109c02180a5004a 0x23b44678091003e 0x92a012c0710102 0x1640058143145e) (w 0x12c017cd310086 0x9447e802b0092 0x1640198066804b 0xa6c40a802b890e)))) (q (q (q (w 0x244014801b051e 0x11c00c8748807f 0x82c103806f04aa 0xdf41a084ab03b6) (w 0x10c2d4803f1326 0x132c0af85ef047a 0x24403f80811876 0x9404e81d3003e)) (q (w 0x2b9c47f403f8996 0x2ac012803f11fa 0x12c0458038804b 0x13c0318d30807f) (w 0x960508024808b 0x1d1400c806d1b2d 0x188401d875d0ec2 0xa6c40284870ca2))) (q (q (w 0x17bc2d4828f052a 0x221c06f8c3b084e 0x231c04880811182 0x7c01488ab013e) (w 0x79c4024019804a 0x8342c580750a92 0x1afc03b81a70a3a 0x199c33482f7003a)) (q (w 0xa4455860d0032 0x24404088c10bde 0xee01288c7003e 0x76c103825500bd) (w 0x109c021810d0612 0xdf418f809f01be 0xd0404088c10bde 0x7c4130801906f6))))) (q (q (q (q (w 0x7c014811d0c1a 0x11e01288c70122 0x62c0a6800d0831 0xe4114804b15a2) (w 0x290c075806b100a 0x6c021812d0262 0xa430682610a02 0x94463801f0122)) (q (w 0x745ad82fe801b 0x43402386670076 0x641bd8341001a 0x47430681f104c2) (w 0x20446085ef003e 0x9446388ab0122 0x224022400d8052 0x94060800c8033))) (q (q (w 0x83403a8158801b 0x19440d3828f062e 0x19bc354862114ce 0x24401486bf158e) (w 0x34d42c6851d08c6 0x17bc012801f0aa2 0x24404080291162 0x6c59a88ac8037)) (q (w 0xc2d4811d126a 0x340148025116e 0xfa006c00d0516 0x1a4005401b8086) (w 0x10c00c811b022a 0x3600680198112 0x21dc43e85ef053d 0x1ff415a809a803b)))) (q (q (q (w 0xbc03e80eb1c22 0x3404880430036 0x34439887110fe 0x21400688710156) (w 0x204014801c8037 0x6c265800d0122 0x34c2006c019010a 0x164181800b006e)) (q (w 0x2343478043023e 0x6e0028019812a 0x144005401d801a 0x2d64029400b80f2) (w 0x10c12682950356 0x201c147802a804b 0x235c02f833506fa 0xac4034029803e))) (q (q (w 0xd0c1bd828f0536 0x7c21388d70052 0x25c46680df004a 0x66006801d0032) (w 0x3400c801b10e5 0x6400d88d48033 0x5340544019801a 0x24c028800b1a62)) (q (w 0x6445e8005011a 0x13a00cc085001a 0x154047814d1a62 0x6e0028019009a) (w 0x6466d80890031 0x6400d88bc8033 0x7ac5fc4019801a 0x24c698800b011a))))))) (q (q (q (q (q (w 0x18540ea400b811a 0x341fa8013001e 0x1744129805c801f 0x26d46ec82a309aa) (w 0x4e2d085510926 0x6e0c2828b09a5 0x34c256838b0e21 0x4e34f8dd90026)) (q (w 0x92469a841f0036 0x109c25481010e66 0x238c47a88a30be2 0x340c2855111fa) (w 0x31c599837a8037 0x241400b8b6507d2 0x1b0c30a821915a2 0x33a2007c00f0a86))) (q (q (w 0x21c65f848b179a 0x3c0ea8041006a 0x342a180230aa2 0x14fc02f80a2801f) (w 0x23c40ea8241049a 0x3402180390a86 0x397c0308130803b 0x40c5881100ea)) (q (w 0xd141a1801d0042 0x171c44f828b001e 0x150c0c284a90046 0x601e80430072) (w 0x32fc309877d026d 0x10404389051bc6 0x150c34681d5098a 0x3e00680430072)))) (q (q (q (w 0x19c43be85af002d 0x185456889050cde 0x23ac3468543001e 0x64011803d0002) (w 0x21fa000c0190036 0x64000887d0046 0x4c26940018016 0x34d42138249083e)) (q (w 0x1ccc0c284a90202 0x21bc45988830be2 0x408e834f116e 0x2c2a884cb0516) (w 0x20a000c00d0032 0x4e000800f89fa 0x132c01885dd00ad 0x21400980010032))) (q (q (w 0x238419b88e28003 0x1ed446a4013801a 0x446b8019048e 0x5c14588ac802f) (w 0x22000c0010032 0x2640004009807a 0x8ca00bc0010906 0x14f46d389a3031e)) (q (w 0x232400080198dfa 0x240004017802e 0x6c00c811c8037 0x600b84cb0002) (w 0x5e2438033004d 0x2c000875f0009 0x3c47f4019801a 0x2362007c0010032))))) (q (q (q (q (w 0x3e000800f0012 0x290c14d802d00c1 0x2a00cc00b1c22 0x20a446a401b8796) (w 0x6400b8812803b 0x1a4400985f11562 0x8c0c284a900ca 0x3c006800b000a)) (q (w 0x3400580050192 0x44400a80728027 0x384452180d1021a 0x21ac55880170ffa) (w 0x21d42f880010016 0x14042800f0026 0x182009c00d0016 0x397c14d801b1736))) (q (q (w 0x3c5588017100e 0x233404b84a91116 0x85c0428873003e 0x34000800b0026) (w 0x6c40ed82048027 0x384408680610022 0x238402184a91486 0x5c4088075113e)) (q (w 0x3400588291562 0x2ac400b88110536 0x3c4148005030a 0x46009800d0016) (w 0x56414835b10f9 0x4c00a80110039 0x15a004c009001e 0x2400188bb0dda)))) (q (q (q (w 0x132c00240038002 0x4002809c8013 0xa002c00b001a 0x1c002400f894e) (w 0xc47f88e50be2 0x2ac006800b0002 0x23fc2f88007013e 0x3c001800b11ca)) (q (w 0x12003c00d0002 0x1c02d80030516 0x34004800a800b 0x1c69688d8800f) (w 0x12000c0050002 0x1401880010f9e 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h12 h15 h28 h44 h58 h59 h62 h64 h76 h78 h79 h81 h91 h94 h100 h116 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3905,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1001,(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z180 100),Z4078,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1159 85),(R u120 Z2053 120),(R u121 Z3028 121)⟩,⟨⟨Z495,(R Z4167 u62 62),Z495,Z495⟩,(R u91 Z1389 91),(R Z2272 u76 76),Z3306⟩,⟨(R u12 Z794 12),Z1640,Z2435,Z3604⟩⟩,⟨⟨⟨Z35,Z3995,Z35,Z35⟩,Z1032,(R u37 Z1908 37),Z2806⟩,⟨⟨(R u79 Z335 79),Z4098,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1214,(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R u91 Z558 91),(R u21 Z1452 21),Z2340,Z3352⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u57 Z2490 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u120 Z2887 120)⟩,⟨⟨Z396,Z4126,Z396,Z396⟩,Z1235,(R Z2164 u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u78 Z651 78),Z1553,(R u78 Z2373 78),Z3475⟩,⟨Z921,Z1763,(R (R Z2589 u116 116) u122 122),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1105 85),Z2009,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2217,Z3262⟩,⟨(R u79 Z755 79),(R u79 Z1595 79),Z2411,Z3524⟩,⟨(R Z957 u27 27),(R u100 Z1846 100),(R Z2641 u116 116),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4084,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1169 85),(R u120 Z2057 120),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z505,(R u91 Z1393 91),(R u37 Z2284 37),Z3313⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1655 u94 94),(R (R Z2457 u44 44) u176 176),Z3612⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4003,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1040 u116 116),(R u37 Z1913 37),(R Z2829 u56 56)⟩,⟨⟨Z353,Z4102,Z353,Z353⟩,(R u120 Z1218 120),Z2122,(R u121 Z3138 121)⟩,⟨(R u12 Z576 12),(R u21 Z1462 21),Z2358,Z3372⟩,⟨Z894,Z1732,Z2541,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R u120 Z2900 120)⟩,⟨⟨Z403,(R Z4131 u62 62),Z403,Z403⟩,(R u121 (R u91 Z1265 91) 121),(R Z2169 u122 122),Z3227⟩,⟨(R u78 Z706 78),(R (R Z1579 u15 15) u27 27),Z2382,Z3495⟩,⟨Z925,(R Z1787 u36 36),Z2600,Z3752⟩⟩,⟨⟨⟨Z139,Z4049,Z139,Z139⟩,(R u85 Z1112 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2936 121)⟩,⟨⟨Z455,Z4149,Z455,Z455⟩,(R (R Z1337 u94 94) u122 122),Z2221,Z3293⟩,⟨(R u79 Z761 79),(R u79 Z1599 79),(R u79 Z2415 79),Z3551⟩,⟨Z969,(R u100 Z1859 100),Z2646,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3915,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1017,(R u101 Z1895 101),(R u120 Z2792 120)⟩,⟨⟨(R u78 Z290 78),Z4088,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1187,(R u57 Z2074 57),Z3052⟩,⟨(R u12 Z521 12),(R u91 Z1425 91),(R u101 Z2304 101),Z3321⟩,⟨(R u79 Z811 79),Z1659,Z2470,Z3635⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4013 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u120 Z2839 120)⟩,⟨⟨(R Z377 u136 136),Z4117,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1222,(R (R Z2139 u44 44) u170 170),Z3155⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u85 Z1488 85),(R u78 Z2365 78),Z3413⟩,⟨Z899,(R u100 Z1750 100),(R (R Z2562 u58 58) u178 178),Z3691⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4035,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u1 Z408 1),Z4135,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u91 Z1277 91) 121),Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z720 78) u94 94),(R u91 Z1584 91),Z2388,Z3501⟩,⟨Z929,(R u100 Z1798 100),Z2613,Z3765⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4069,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1131 21),(R u120 Z2045 120),(R u121 Z2940 121)⟩,⟨⟨Z469,Z4156,Z469,Z469⟩,(R u91 Z1369 91),Z2252,(R u120 Z3298 120)⟩,⟨(R u79 Z770 79),Z1614,Z2420,Z3559⟩,⟨(R u91 Z979 91),(R (R u100 Z1868 100) u116 116),Z2662,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u101 (R Z1904 u69 69) 101),Z2796⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4092,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1196,(R u121 Z2093 121),(R (R Z3102 u116 116) u122 122)⟩,⟨(R u91 Z554 91),Z1435,(R u101 Z2320 101),Z3326⟩,⟨(R u78 Z818 78),(R u37 (R u1 Z1678 1) 37),Z2485,Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),(R u101 Z1939 101),Z2849⟩,⟨⟨Z385,(R Z4122 u62 62),Z385,Z385⟩,(R u120 Z1226 120),Z2144,(R Z3205 u122 122)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1501,Z2369,Z3430⟩,⟨Z904,(R u100 Z1754 100),(R (R Z2567 u58 58) u178 178),Z3697⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1084 21),(R u101 Z1997 101),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z421 1),Z4140,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1296,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3258⟩,⟨(R u79 Z751 79),Z1588,(R Z2404 u15 15),Z3517⟩,⟨(R Z934 u81 81),Z1808,(R (R Z2619 u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨Z173,Z4073,Z173,Z173⟩,(R u21 Z1144 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2944 121)⟩,⟨⟨Z479,Z4160,Z479,Z479⟩,(R u91 Z1384 91),(R u100 Z2260 100),Z3302⟩,⟨(R u79 Z774 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2426 79),Z3599⟩,⟨Z989,(R u37 Z1874 37),(R u37 (R u21 Z2716 21) 37),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1008,(R u37 Z1882 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u100 Z183 100),Z4081,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1166 85),(R u120 (R u100 Z2054 100) 120),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R u78 Z502 78),(R u91 Z1390 91),Z2276,(R u120 Z3307 120)⟩,⟨(R u12 Z795 12),Z1651,Z2437,Z3606⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3997,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1037 u116 116),(R u37 Z1910 37),Z2823⟩,⟨⟨(R u79 Z344 79),(R Z4099 u62 62),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1215 120),(R u121 Z2109 121),(R Z3129 u62 62)⟩,⟨(R u12 Z566 12),(R u21 Z1456 21),(R (R Z2353 u14 14) u62 62),Z3353⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,Z2511,Z3663⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R u120 Z2893 120)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,(R u57 Z1242 57),(R Z2166 u122 122),Z3211⟩,⟨(R u79 Z656 79),Z1557,(R u78 Z2374 78),Z3488⟩,⟨Z922,Z1765,(R (R Z2591 u116 116) u122 122),Z3747⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1106 85),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z443 65),(R Z4146 u62 62),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2218,Z3263⟩,⟨(R u79 Z757 79),(R u91 (R u79 Z1596 79) 91),(R u79 Z2412 79),Z3525⟩,⟨(R Z962 u27 27),(R u100 Z1849 100),(R Z2642 u116 116),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3911,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1890 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u78 Z284 78),Z4085,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1170 85),Z2064,(R u121 Z3039 121)⟩,⟨(R Z509 u76 76),(R u91 Z1421 91),(R u37 Z2287 37),Z3317⟩,⟨(R u79 (R u78 Z805 78) 79),(R Z1656 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4005,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1041 u116 116),(R u37 Z1914 37),(R Z2830 u56 56)⟩,⟨⟨Z372,Z4114,Z372,Z372⟩,Z1219,Z2124,(R u121 Z3143 121)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u21 Z1464 21),(R u78 Z2359 78),Z3384⟩,⟨Z896,(R Z1734 u36 36),Z2551,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4031,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1972 37),(R u120 Z2905 120)⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,(R u121 Z1268 121),Z2170,Z3231⟩,⟨(R u78 Z712 78),(R u91 Z1580 91),Z2383,Z3496⟩,⟨Z926,(R Z1788 u36 36),Z2606,Z3753⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R Z1128 u94 94),(R u100 Z2042 100),(R u121 Z2937 121)⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,(R Z1338 u122 122),Z2222,Z3294⟩,⟨(R u79 Z763 79),Z1606,Z2416,Z3553⟩,⟨(R u91 Z970 91),(R (R u100 Z1865 100) u116 116),Z2649,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3916 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1018,(R u101 Z1896 101),(R u120 Z2793 120)⟩,⟨⟨(R u78 Z291 78),Z4089,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1190,(R u57 Z2076 57),(R (R Z3099 u116 116) u122 122)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1427 91),(R u101 Z2310 101),Z3322⟩,⟨(R u79 Z812 79),(R u37 (R u1 Z1666 1) 37),Z2482,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1048 21),(R u101 Z1936 101),(R u120 Z2840 120)⟩,⟨⟨(R Z378 u136 136),Z4118,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u120 Z1223 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3186⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u85 Z1490 85),Z2366,Z3422⟩,⟨Z900,(R u100 Z1751 100),(R (R Z2563 u58 58) u178 178),Z3692⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4036,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z414 1),Z4136,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1280 121),Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z721 78) u94 94),(R u91 (R u79 Z1585 79) 91),Z2390,Z3503⟩,⟨(R Z930 u81 81),(R u100 Z1799 100),(R (R Z2615 u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4070,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1133 21),Z2046,(R u121 Z2941 121)⟩,⟨⟨(R u12 Z473 12),Z4157,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u91 Z1372 91),(R u100 Z2254 100),(R u120 Z3299 120)⟩,⟨(R u79 Z771 79),Z1620,(R u79 Z2421 79),Z3560⟩,⟨(R u91 Z980 91),(R (R u100 Z1869 100) u116 116),(R (R Z2672 u36 36) u56 56),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1026,Z1905,Z2797⟩,⟨⟨(R u79 Z331 79),Z4093,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1199,(R u121 Z2096 121),(R (R Z3104 u116 116) u122 122)⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1446 u76 76),Z2325,Z3327⟩,⟨(R u78 Z819 78),(R u101 (R u65 Z1692 65) 101),Z2486,Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1053 21),(R u101 Z1941 101),Z2850⟩,⟨⟨Z391,Z4123,Z391,Z391⟩,(R u120 Z1227 120),Z2147,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u79 (R u78 Z645 78) 79),Z1511,(R u78 Z2370 78),Z3443⟩,⟨Z906,Z1755,Z2574,Z3699⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R u57 Z2924 57)⟩,⟨⟨(R Z429 u137 137),Z4141,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1305,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3259⟩,⟨(R u79 Z752 79),(R u79 Z1589 79),(R Z2406 u15 15),Z3519⟩,⟨Z936,Z1809,(R (R Z2620 u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4074,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),(R u100 Z2050 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z484 u14 14),Z4161,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u91 Z1385 91),Z2261,Z3303⟩,⟨(R u79 Z775 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2427 79),Z3601⟩,⟨Z990,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3908,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1010 u28 28) u148 148),(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u100 Z186 100),Z4082,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1167 85),(R u100 Z2055 100),(R u121 Z3036 121)⟩,⟨(R u78 Z503 78),(R u91 Z1391 91),(R u37 Z2278 37),(R u120 Z3308 120)⟩,⟨(R u12 Z796 12),(R Z1653 u94 94),Z2439,Z3608⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1038 u116 116),(R u37 Z1911 37),Z2824⟩,⟨⟨(R u79 Z346 79),(R Z4100 u62 62),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1216,Z2112,(R u121 Z3132 121)⟩,⟨(R u12 Z567 12),(R u21 Z1458 21),(R (R Z2354 u14 14) u62 62),Z3357⟩,⟨(R u21 (R u1 Z849 1) 21),Z1729,(R u121 Z2516 121),Z3665⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R u120 Z2894 120)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,(R u57 Z1245 57),(R Z2167 u122 122),Z3225⟩,⟨(R u79 Z660 79),Z1562,(R u78 Z2375 78),Z3491⟩,⟨Z923,Z1782,(R (R Z2593 u116 116) u122 122),Z3749⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2020,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1328,Z2219,Z3291⟩,⟨(R u79 Z758 79),(R u91 Z1597 91),Z2413,Z3545⟩,⟨(R u91 Z967 91),(R u100 Z1853 100),(R Z2644 u116 116),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3912,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2790 120)⟩,⟨⟨(R u78 Z287 78),Z4086,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1180,(R u57 Z2067 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z512,(R u91 Z1422 91),(R u37 Z2290 37),Z3318⟩,⟨(R u79 (R u78 Z806 78) 79),Z1657,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u120 Z2837 120)⟩,⟨⟨(R Z374 u136 136),Z4115,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1220,Z2135,(R u121 Z3144 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2361,Z3390⟩,⟨Z897,(R Z1735 u36 36),Z2557,Z3689⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4032 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1076,(R u37 Z1974 37),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z405,Z4133,Z405,Z405⟩,(R u121 Z1271 121),Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R u78 Z718 78) u94 94),(R u79 Z1582 79),Z2385,Z3498⟩,⟨Z927,(R u100 Z1796 100),Z2607,Z3756⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4066,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1129,(R u120 (R u100 Z2043 100) 120),(R u121 Z2938 121)⟩,⟨⟨(R u12 Z462 12),(R Z4152 u62 62),(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1339 u94 94) u122 122),Z2250,(R u120 Z3295 120)⟩,⟨(R u79 Z764 79),Z1608,(R u79 Z2417 79),Z3555⟩,⟨(R u91 Z971 91),(R u100 Z1866 100),Z2651,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3917,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R u101 Z1898 101),(R u120 Z2794 120)⟩,⟨⟨(R u78 Z293 78),Z4090,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1193,(R u57 Z2080 57),(R (R Z3100 u116 116) u122 122)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1429 91),(R u101 Z2313 101),Z3323⟩,⟨(R u79 Z813 79),(R u37 (R u1 Z1672 1) 37),Z2483,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1049 21),(R u101 Z1937 101),(R u120 Z2841 120)⟩,⟨⟨(R Z379 u136 136),Z4119,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u120 Z1224 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3192⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1493 85),Z2367,Z3427⟩,⟨Z901,(R u100 Z1752 100),(R (R Z2565 u58 58) u178 178),Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u1 Z415 1),Z4138,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨(R (R u78 Z722 78) u94 94),(R u91 Z1586 91),Z2394,Z3505⟩,⟨(R Z932 u81 81),(R u100 Z1800 100),(R (R Z2616 u59 59) u179 179),Z3800⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4071,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1140 21),(R u120 Z2047 120),(R u121 Z2942 121)⟩,⟨⟨(R u12 Z474 12),(R Z4158 u62 62),(R u12 Z474 12),(R u12 Z474 12)⟩,(R u91 Z1375 91),Z2255,Z3300⟩,⟨(R u79 Z772 79),(R (R Z1627 u28 28) u160 160),(R u79 Z2424 79),Z3561⟩,⟨(R u91 Z982 91),(R (R u100 Z1870 100) u116 116),Z2700,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3989,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1027,(R u37 Z1906 37),Z2799⟩,⟨⟨Z332,Z4094,Z332,Z332⟩,(R Z1206 u56 56),(R u121 Z2100 121),Z3105⟩,⟨(R u79 Z556 79),Z1447,Z2329,Z3328⟩,⟨Z823,(R u101 (R u65 Z1698 65) 101),Z2487,Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4023,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1057 21),Z1957,Z2852⟩,⟨⟨Z392,Z4124,Z392,Z392⟩,(R u120 Z1228 120),Z2152,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1524 u14 14) u62 62),(R u78 Z2371 78),Z3445⟩,⟨Z908,Z1757,Z2586,Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1102 u150 150),(R u101 Z1999 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2198,Z3260⟩,⟨(R u79 Z753 79),(R u91 (R u79 Z1591 79) 91),(R Z2408 u15 15),Z3521⟩,⟨Z943,Z1811,Z2636,Z3816⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4076,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1157 85),(R u120 Z2051 120),(R u121 Z3026 121)⟩,⟨⟨(R u78 Z491 78),(R Z4165 u62 62),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u91 Z1387 91),(R u100 Z2263 100),(R u120 Z3304 120)⟩,⟨(R u79 Z776 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2428 79),Z3602⟩,⟨Z992,(R u37 Z1876 37),(R u37 (R u21 Z2720 21) 37),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3909,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨(R Z188 u76 76),Z4083,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1168 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z3037 121)⟩,⟨(R u78 Z504 78),(R u91 Z1392 91),(R u37 Z2281 37),(R u120 Z3310 120)⟩,⟨Z797,(R Z1654 u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4001,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u116 116),(R u37 Z1912 37),Z2826⟩,⟨⟨(R Z349 u69 69),Z4101,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1217 120),Z2117,(R u121 Z3137 121)⟩,⟨(R u12 Z570 12),(R u21 Z1461 21),Z2356,Z3359⟩,⟨Z883,Z1730,(R Z2537 u81 81),Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R u120 Z2899 120)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,(R Z1256 u27 27),(R Z2168 u122 122),Z3226⟩,⟨(R u78 Z702 78),(R (R Z1574 u15 15) u27 27),Z2376,Z3493⟩,⟨Z924,Z1785,Z2594,Z3750⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4048 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z2026,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4148,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1336 u94 94) u122 122),Z2220,(R u120 Z3292 120)⟩,⟨(R u79 Z759 79),(R u91 (R u79 Z1598 79) 91),Z2414,Z3546⟩,⟨Z968,(R u100 Z1855 100),(R Z2645 u116 116),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1016,(R u101 Z1894 101),(R u120 Z2791 120)⟩,⟨⟨(R u78 Z288 78),Z4087,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1182,(R u57 Z2070 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u12 Z516 12),(R u91 Z1424 91),(R Z2299 u173 173),Z3319⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1658 u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4011,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),(R u101 Z1933 101),(R u120 Z2838 120)⟩,⟨⟨(R Z375 u136 136),Z4116,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1221 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1487 85),(R u78 Z2362 78),Z3412⟩,⟨Z898,(R u100 Z1749 100),Z2560,Z3690⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4033,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z406,Z4134,Z406,Z406⟩,(R u121 (R u91 Z1274 91) 121),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z719 78),Z1583,Z2387,Z3500⟩,⟨Z928,(R u100 Z1797 100),Z2610,Z3757⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4068,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1130 21),(R u100 Z2044 100),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z463 12),Z4153,(R u12 Z463 12),(R u12 Z463 12)⟩,(R (R Z1340 u94 94) u122 122),(R u100 Z2251 100),Z3297⟩,⟨(R u79 Z768 79),Z1609,(R u79 Z2418 79),Z3557⟩,⟨Z972,(R (R u100 Z1867 100) u116 116),Z2656,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1021,(R u101 Z1901 101),(R u120 Z2795 120)⟩,⟨⟨(R Z296 u69 69),Z4091,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1194,Z2086,(R Z3101 u122 122)⟩,⟨(R u79 Z551 79),Z1431,(R u101 Z2317 101),Z3325⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1677 1) 37),Z2484,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),(R u101 Z1938 101),(R u120 Z2842 120)⟩,⟨⟨Z380,Z4121,Z380,Z380⟩,Z1225,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3198⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1496 u94 94),(R u78 Z2368 78),Z3428⟩,⟨Z903,(R u100 Z1753 100),(R (R Z2566 u58 58) u178 178),Z3696⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4039,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u1 Z420 1),(R Z4139 u62 62),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1293,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨(R (R u78 Z723 78) u94 94),(R u79 Z1587 79),Z2399,Z3506⟩,⟨(R Z933 u81 81),(R u100 Z1801 100),(R (R Z2618 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4072,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1142 21),(R u100 Z2048 100),(R u121 Z2943 121)⟩,⟨⟨(R u12 Z475 12),(R Z4159 u62 62),(R u12 Z475 12),(R u12 Z475 12)⟩,(R u91 Z1377 91),(R u100 Z2257 100),(R u120 Z3301 120)⟩,⟨(R u79 Z773 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2425,Z3598⟩,⟨(R Z985 u81 81),(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37),Z3898⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3990,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1029,(R u37 Z1907 37),Z2804⟩,⟨⟨(R u79 Z334 79),Z4097,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1213,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u21 Z1449 21),Z2330,Z3351⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2488,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,Z2858⟩,⟨⟨Z395,Z4125,Z395,Z395⟩,Z1229,Z2156,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1525 u14 14) u62 62),Z2372,Z3449⟩,⟨Z920,Z1758,(R (R Z2588 u116 116) u122 122),Z3743⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,Z3261⟩,⟨(R u79 Z754 79),(R u91 Z1592 91),Z2409,Z3522⟩,⟨Z946,Z1817,Z2639,Z3817⟩⟩,⟨⟨⟨Z179,(R Z4077 u62 62),Z179,Z179⟩,(R u85 Z1158 85),Z2052,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z492 78),Z4166,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u91 Z1388 91),(R u100 Z2266 100),(R u120 Z3305 120)⟩,⟨Z777,Z1637,Z2429,Z3603⟩,⟨Z995,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
