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
private def s2751197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 1925293) (lf 15101206733) (lf 140754200477912)) (node (lf 112709673787525) (lf 29140480991253) (lf 16711950553) (lf 3178761)) (node (lf 2214780949) (lf 17114341567) (lf 53332689952801) (lf 3162451)) (node (lf 55528894275589) (lf 972891882010476680) (lf 16980484325) (lf 117659824472116))) (node (node (node (lf 4630585349) (lf 17046683755) (lf 4630585349) (lf 4630585349)) (lf 1941677) (lf 102157552558725185994768402) (lf 16980599021)) (node (lf 2951695242168969035784) (lf 1107986675349635222) (lf 1567303803656110156) (lf 3260709)) (node (lf 14698373275) (lf 141300197695665) (lf 1053968771944571074) (lf 3342701)) (node (lf 56628003282983) (lf 1925325) (lf 16040911055) (lf 12885778496))) (node (node (lf 1543577607) (lf 16040583343) (lf 121510599237829) (lf 9445881521099197104318)) (node (lf 3025491222364862709779) (lf 1564859) (lf 16980353229) (lf 3211569)) (node (lf 14966841495) (lf 11953940561512599404548) (lf 61029808365639) (lf 117657408552976)) (node (lf 26940786663433) (lf 14832771277) (lf 1153052362329948336) (lf 1925187))) (node (node (lf 7305658333200028598407) (lf 11879686313) (lf 122610110881991) (lf 141304224555201)) (node (lf 117110136283283) (lf 1482925) (lf 140202833862871) (lf 3342661)) (node (lf 15100813457) (lf 14430101703) (lf 57731273498665) (lf 11274838056)) (node (lf 101716168319113) (lf 16040730831) (lf 2056371) (lf 16913170516)))) (node (node (node (node (lf 548871) (lf 136354743648356) (lf 548871) (lf 548871)) (lf 1417261) (lf 123709085556881) (lf 140754200232120)) (node (lf 13758734477) (lf 3557064724) (lf 6241869907) (lf 3178765)) (node (lf 17593662603272) (lf 1564847) (lf 53332488618016) (lf 3277149)) (node (lf 95119098552453) (lf 118761216049288) (lf 16980484269) (lf 12080472116))) (node (node (node (lf 4630683653) (lf 17047715966) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 14698602707) (lf 69827243663455)) (node (lf 6493974569610265067656) (lf 12416622761) (lf 139103053766869) (lf 3211559)) (node (lf 1319061) (lf 581699) (lf 486445941139456068) (lf 3285391)) (node (lf 11745435815) (lf 1794243) (lf 16040714415) (lf 139650862661696))) (node (node (lf 2617368583) (lf 35737416622097) (lf 972894631594852500) (lf 17249067261)) (node (lf 7748434236364146507923) (lf 12953542837) (lf 53332690001999) (lf 3227955)) (node (lf 999903581619568790) (lf 15369674949) (lf 495453140528414758) (lf 9664552976)) (node (lf 468400752277372964) (lf 13758931085) (lf 1007699) (lf 16644595832))) (node (node (lf 1140924421) (lf 11879653521) (lf 9076770979996205891734) (lf 17248821441)) (node (lf 117110136283269) (lf 1564735) (lf 17114603743) (lf 3342663)) (node (lf 15101075617) (lf 14430036103) (lf 1925227) (lf 123156577386536)) (node (lf 828755251310133384) (lf 16040845519) (lf 1126035161941164210) (lf 126458199326806)))) (node (node (node (node (lf 1106053) (lf 15772467302) (lf 1106053) (lf 1106053)) (lf 486415151055273996) (lf 1712273) (lf 17114833147)) (node (lf 11745222791) (lf 828761849185206420) (lf 4501428942933745877018) (lf 3162391)) (node (lf 2147647496) (lf 1581121) (lf 9445746397716005191840) (lf 3244383)) (node (lf 125905424130181) (lf 876621) (lf 139104127393965) (lf 139650057355316))) (node (node (lf 13221568645) (lf 11879702695) (lf 51132995624981) (lf 69827176546398)) (node (lf 7674638256168252850312) (lf 16711622825) (lf 139103322218709) (lf 3326247)) (node (lf 1810573) (lf 1630403) (lf 130307497681061) (lf 3187075)) (node (lf 127004935774343) (lf 5436448837) (lf 9372022478413690945710) (lf 14362894422))) (node (node (lf 2582715319200744800263) (lf 35737416572945) (lf 52232641470535) (lf 17249067233)) (node (lf 46732801122323) (lf 16980074677) (lf 69825364418639) (lf 3277119)) (node (lf 4362346513) (lf 125907840311429) (lf 127008828350631) (lf 139647641436176)) (node (lf 97318121824421) (lf 6376005711) (lf 679987) (lf 17047249022))) (node (node (lf 9731907719) (lf 3959857203) (lf 14564384981) (lf 3195139)) (node (lf 1252047976952643590) (lf 1432213954964701230) (lf 140202699579599) (lf 3260747)) (node (lf 811043) (lf 127008023044231) (lf 1007723) (lf 15771959336)) (node (lf 483373) (lf 53331750412305) (lf 2040055) (lf 16913186902)))) (node (node (node (node (lf 106662426886276) (lf 16643981419) (lf 106662426886276) (lf 106662426886276)) (lf 15906250925) (lf 6107603027) (lf 17114816699)) (node (lf 1187857) (lf 16577405079) (lf 1810525) (lf 3195163)) (node (lf 1269907) (lf 4362584096) (lf 1859683) (lf 3342697)) (node (lf 1026915284316102788) (lf 876635) (lf 69826438291503) (lf 117660629778496))) (node (node (lf 13221666949) (lf 12819226791) (lf 46734747664404) (lf 141304358887615)) (node (lf 3422724115) (lf 4228341811) (lf 16980386013) (lf 3260715)) (node (lf 10403111055) (lf 55531042086981) (lf 1062975421309026468) (lf 105562780467216)) (node (lf 1035923583082487942) (lf 7315497029) (lf 17248919729) (lf 15302418532))) (node (node (lf 11208351879) (lf 11879702697) (lf 51682885648406) (lf 141304224751841)) (node (lf 46732801122309) (lf 16980123829) (lf 123710025195735) (lf 3195205)) (node (lf 1319057) (lf 56630687948871) (lf 1108012517094375590) (lf 2064419)) (node (lf 97318121824393) (lf 7449862223) (lf 2023635) (lf 126458065109076))) (node (node (lf 11342585993) (lf 12148170899) (lf 16711885015) (lf 3293443)) (node (lf 1237127) (lf 1581247) (lf 9371954918371161194702) (lf 3211601)) (node (lf 55528894308389) (lf 14564253833) (lf 2056427) (lf 105565196386356)) (node (lf 876591) (lf 14027448465) (lf 16577781975) (lf 15033262176))))) (node (node (node (node (node (lf 155653) (lf 126459138850916) (lf 155653) (lf 155653)) (lf 1925295) (lf 1712333) (lf 140754200477880)) (node (lf 11611021453) (lf 3557179428) (lf 1117015867454570708) (lf 3211529)) (node (lf 1543675913) (lf 1564859) (lf 53332622934096) (lf 3195219)) (node (lf 88253503491431971867082756) (lf 114362498449544) (lf 15906676941) (lf 123157382692916))) (node (node (node (lf 1409392645) (lf 17047576702) (lf 1409392645) (lf 1409392645)) (lf 1433647) (lf 14430150867) (lf 141304224653533)) (node (lf 97316511015049) (lf 1107989974287171734) (lf 123709890978005) (lf 3309861)) (node (lf 1269901) (lf 9445602264933327044768) (lf 1876069) (lf 3162479)) (node (lf 56627600613383) (lf 1695939) (lf 16040911023) (lf 15772155968))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 121510599237781) (lf 9445881518900173848766)) (node (lf 10134659219) (lf 1532083) (lf 1826911) (lf 3326257)) (node (lf 14966841487) (lf 14295867589) (lf 56631493189671) (lf 123154966773776)) (node (lf 26940786647049) (lf 15906513101) (lf 140753461969072) (lf 1597547))) (node (node (lf 1122313) (lf 12953460909) (lf 9076798002144061571270) (lf 17249018081)) (node (lf 12147925125) (lf 16980025517) (lf 15101321431) (lf 3211591)) (node (lf 15101075617) (lf 15503843527) (lf 66527500754985) (lf 13087604776)) (node (lf 6789194545579406164104) (lf 14966972615) (lf 1859795) (lf 139652204838996)))) (node (node (node (node (lf 286739) (lf 16913301604) (lf 286739) (lf 286739)) (lf 3288703013) (lf 14027432081) (lf 2056315)) (node (lf 9731956871) (lf 12416622757) (lf 8255152219) (lf 3178773)) (node (lf 2147663892) (lf 17114325167) (lf 123710025113761) (lf 3293533)) (node (lf 125905692598437) (lf 647245) (lf 15906480301) (lf 15772057652))) (node (node (lf 4630814725) (lf 4228243495) (lf 14430134419) (lf 69827243663423)) (node (lf 7674566190327676371080) (lf 16711622837) (lf 14832853205) (lf 3227943)) (node (lf 14832377997) (lf 680003) (lf 486445941139456036) (lf 3309935)) (node (lf 127005338443943) (lf 1925339) (lf 140203773452495) (lf 14227767363))) (node (node (lf 2617434119) (lf 35737416605737) (lf 990909030104334484) (lf 141304359002337)) (node (lf 1220629) (lf 1581243) (lf 69825498701911) (lf 3277107)) (node (lf 999903581619568782) (lf 14295801989) (lf 468430992672604198) (lf 15771762704)) (node (lf 468396903785332744) (lf 8707854109071898083468) (lf 1007667) (lf 2064451))) (node (node (lf 2751537157) (lf 12953460881) (lf 9076798002144061472918) (lf 9482770506747171569856)) (node (lf 1237015) (lf 69823350956091) (lf 140202699612375) (lf 3162443)) (node (lf 303139) (lf 15503777927) (lf 893035) (lf 125355600674856)) (node (lf 828759099802173576) (lf 16040714383) (lf 17114800375) (lf 14362173526)))) (node (node (node (node (lf 1597573) (lf 136354877866086) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 15101206673) (lf 16980599003)) (node (lf 13892706439) (lf 12416606375) (lf 14967087323) (lf 3277079)) (node (lf 155035032051730) (lf 35738356162593) (lf 9445746397716005126304) (lf 3318163)) (node (lf 125906229502117) (lf 745551) (lf 9298226494919463764140) (lf 12885450816))) (node (node (lf 11074117765) (lf 12819243183) (lf 51132995510293) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 15101305045) (lf 3162411)) (node (lf 990879889287708812) (lf 1728707) (lf 129757741859012) (lf 3219847)) (node (lf 11745419399) (lf 6241787981) (lf 17248936173) (lf 15033172035))) (node (node (lf 10134560903) (lf 11215908654132681342992) (lf 47834326425623) (lf 17249067201)) (node (lf 3556941829) (lf 2072763) (lf 12913153249393756520526) (lf 3326271)) (node (lf 6509830161) (lf 125908377182341) (lf 131407143297191) (lf 12080021539)) (node (lf 101716168335525) (lf 7449747535) (lf 67076786634802) (lf 117661971955796))) (node (node (lf 11342520455) (lf 3557187603) (lf 136903762043093) (lf 3227907)) (node (lf 1237139) (lf 12953575611) (lf 14967038159) (lf 3293515)) (node (lf 1351717) (lf 8486466157489704943750) (lf 1941739) (lf 136350717116456)) (node (lf 876589) (lf 1513254010252525584) (lf 17114783975) (lf 139652339056726)))) (node (node (node (node (lf 1089541) (lf 16644923512) (lf 1089541) (lf 1089541)) (lf 1417381) (lf 5704933395) (lf 16846119099)) (node (lf 44533509398537) (lf 855785096216887446) (lf 53332555817045) (lf 3244315)) (node (lf 1532059) (lf 35738289045536) (lf 6913040483) (lf 3178861)) (node (lf 1026919682362613892) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 123158187999296))) (node (node (lf 13221798021) (lf 11745419407) (lf 50583239688212) (lf 9445881521099734106334)) (node (lf 5570207763) (lf 4228341787) (lf 139103053717709) (lf 3309867)) (node (lf 14966546583) (lf 46734412128261) (lf 129757741613220) (lf 9664225296)) (node (lf 1384489) (lf 7315628109) (lf 140753462198480) (lf 15435874371))) (node (node (lf 11208417415) (lf 12953460911) (lf 47834259308566) (lf 141304224751809)) (node (lf 10182981059645083369476) (lf 1581229) (lf 140202833862875) (lf 3227973)) (node (lf 1581217) (lf 56630687883271) (lf 1108016365720617126) (lf 17046683683)) (node (lf 101716168335497) (lf 7449731087) (lf 2023603) (lf 14227955796))) (node (node (lf 756683911430455428) (lf 1532083) (lf 15101272277) (lf 3318163)) (node (lf 14429642887) (lf 17114341567) (lf 1843297) (lf 3244369)) (node (lf 55528088969221) (lf 14564335813) (lf 1941613) (lf 12080144436)) (node (lf 876603) (lf 15101206735) (lf 2023655) (lf 15772418144))))) (node (node (node (node (node (lf 286725) (lf 15301697636) (lf 286725) (lf 286725)) (lf 1925307) (lf 14027432081) (lf 1153058410315055288)) (node (lf 13758505101) (lf 3557179412) (lf 1794139) (lf 3293449)) (node (lf 2214780937) (lf 17114325179) (lf 53332622934048) (lf 3178845)) (node (lf 88255274414894044026257412) (lf 118760544960648) (lf 15906676909) (lf 125356405981236))) (node (node (node (lf 4630618117) (lf 16913465464) (lf 4630618117) (lf 4630618117)) (lf 3288719399) (lf 14698586323) (lf 1153060609606910172)) (node (lf 114910844559501) (lf 1107989973884518550) (lf 139103322218715) (lf 3326245)) (node (lf 14832328845) (lf 1597507) (lf 57731139018789) (lf 3211631)) (node (lf 10846892702916925472774) (lf 1794255) (lf 17114718415) (lf 136352327729216))) (node (node (lf 4764803079) (lf 1450033) (lf 990910679573217476) (lf 9408965512754617893054)) (node (lf 10403094675) (lf 1532059) (lf 53332690034775) (lf 3162419)) (node (lf 855771900466610318) (lf 15369609413) (lf 61029808136231) (lf 125353990062096)) (node (lf 57727649128457) (lf 14832738501) (lf 140753327751344) (lf 1925315))) (node (node (lf 1140924423) (lf 11879686289) (lf 8191327264458147414166) (lf 17249018049)) (node (lf 14295408773) (lf 2072757) (lf 140202833862863) (lf 3227975)) (node (lf 12953329809) (lf 13893165191) (lf 66527500738601) (lf 116559507521576)) (node (lf 828759099802173604) (lf 16040714439) (lf 1859763) (lf 123159664394326)))) (node (node (node (node (lf 548883) (lf 139653278580836) (lf 548883) (lf 548883)) (lf 7315267629) (lf 1843409) (lf 8523833435)) (node (lf 11745239183) (lf 12416622741) (lf 6376087635) (lf 3195157)) (node (lf 1476558856) (lf 2089151) (lf 9445746397716005191888) (lf 3342685)) (node (lf 99517145063557) (lf 630851) (lf 139104127590605) (lf 136351522422836))) (node (node (lf 10000343173) (lf 7449468967) (lf 14698569875) (lf 69827243532351)) (node (lf 7674638247921714299016) (lf 12953526441) (lf 16980353243) (lf 3260711)) (node (lf 1810593) (lf 811075) (lf 468429893160960036) (lf 3342703)) (node (lf 11342766215) (lf 1053962173398220994) (lf 140203773452463) (lf 14228676692))) (node (node (lf 4764917767) (lf 26941055115281) (lf 990910679573102740) (lf 141304359002305)) (node (lf 3556941843) (lf 16980123835) (lf 69825498701903) (lf 3309875)) (node (lf 999903581619536014) (lf 15369543813) (lf 495453140528185382) (lf 136349106503696)) (node (lf 468400752277372936) (lf 1695823) (lf 811091) (lf 2064579))) (node (node (lf 2751602697) (lf 7084346957107568115856) (lf 9076798001593970114710) (lf 3162371)) (node (lf 5838659603) (lf 69823350956079) (lf 14967070935) (lf 3195211)) (node (lf 319523) (lf 127008023109831) (lf 909419) (lf 126455112319016)) (node (lf 828759099802157192) (lf 8781650092566125265038) (lf 16712130791) (lf 15772336214)))) (node (node (node (node (lf 1597575) (lf 16913317990) (lf 1597575) (lf 1597575)) (lf 1450157) (lf 1728595) (lf 16980598971)) (node (lf 13892968591) (lf 12819308711) (lf 16846135515) (lf 3293463)) (node (lf 155037179535378) (lf 35738289045536) (lf 9445746397715736690848) (lf 3342687)) (node (lf 125906229436549) (lf 876623) (lf 1957999) (lf 13087801408))) (node (node (lf 13221601413) (lf 11879702671) (lf 50583239802948) (lf 69827176415294)) (node (lf 1204243) (lf 136901614280873) (lf 139103322218701) (lf 3195179)) (node (lf 10805764239) (lf 1859779) (lf 129757741858980) (lf 92368640737296)) (node (lf 15503581351) (lf 7315529805) (lf 17248936145) (lf 15033983072))) (node (node (lf 11208302727) (lf 106114751783081) (lf 52232641372183) (lf 141304358772929)) (node (lf 5704425477) (lf 12953493677) (lf 12913288357932669026382) (lf 3350935)) (node (lf 6510092321) (lf 8412670172895966150788) (lf 1108016365720846534) (lf 548899)) (node (lf 92919941079177) (lf 6375989319) (lf 2056439) (lf 123159530176596))) (node (node (lf 9731907717) (lf 11289668610479358230546) (lf 15101272279) (lf 3252619)) (node (lf 14429642899) (lf 140200686117051) (lf 17114587351) (lf 3342667)) (node (lf 29140078370853) (lf 14564253893) (lf 1958123) (lf 16912810024)) (node (lf 385059) (lf 15101206735) (lf 17114783959) (lf 125359358771296)))) (node (node (node (node (lf 1409359877) (lf 2064491) (lf 1409359877) (lf 1409359877)) (lf 11611185293) (lf 6107619411) (lf 9372081034554964132026)) (node (lf 2951623176328392572936) (lf 1107989974287270054) (lf 53332555767885) (lf 3326235)) (node (lf 1794203) (lf 4362469408) (lf 106993846205060452603936802) (lf 3195245)) (node (lf 1026919682631049348) (lf 1695949) (lf 13503584176538449985582) (lf 125357211287616))) (node (node (lf 7231862348606289805445) (lf 16040452263) (lf 121510599237843) (lf 9445881521099734106302)) (node (lf 3422740499) (lf 8254906427) (lf 14832804045) (lf 3326251)) (node (lf 14966546575) (lf 55531042021381) (lf 1892455) (lf 13087408144)) (node (lf 26940786663461) (lf 6241755149) (lf 140753462198448) (lf 15436636262))) (node (node (lf 13355901063) (lf 11879702673) (lf 51682885550102) (lf 17249050849)) (node (lf 12147925139) (lf 16980123821) (lf 15101321435) (lf 3260741)) (node (lf 1843361) (lf 12027664488512300269574) (lf 9076870067985174806694) (lf 98967321215016)) (node (lf 101716705222821) (lf 14027448519) (lf 2056419) (lf 15772319828))) (node (node (lf 1207006484530044932) (lf 1466515) (lf 136904298930389) (lf 3326211)) (node (lf 1761431) (lf 12953575599) (lf 53332690051153) (lf 3260753)) (node (lf 29140078338053) (lf 14564237449) (lf 1639370194860933196) (lf 13087703092)) (node (lf 10994736881380318609442) (lf 123709085573265) (lf 2023639) (lf 136354475212896))))) (node (node (node (node (node (lf 548869) (lf 15772450916) (lf 548869) (lf 548869)) (lf 128655344124076) (lf 15101206733) (lf 136905708208312)) (node (lf 13758472325) (lf 29140413874196) (lf 6376104027) (lf 3326217)) (node (lf 2214764553) (lf 17114325179) (lf 53332622835744) (lf 3195229)) (node (lf 99517413531813) (lf 118761216065672) (lf 16980484301) (lf 126455917625396))) (node (node (node (lf 2483200005) (lf 139654620758136) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 14295916691) (lf 2089087)) (node (lf 97317584773257) (lf 12953526453) (lf 15101305051) (lf 3162407)) (node (lf 1810587) (lf 565315) (lf 59930162274341) (lf 3244399)) (node (lf 10847144907794593103878) (lf 1925327) (lf 17114718383) (lf 16913006656))) (node (node (lf 1543626759) (lf 35737416622121) (lf 990910679573217428) (lf 141304359002361)) (node (lf 14161207443) (lf 2056379) (lf 69825498701915) (lf 3195187)) (node (lf 999887088542466190) (lf 13758931077) (lf 495453140528414790) (lf 126453501706256)) (node (lf 216195324652584968) (lf 15906480325) (lf 1007715) (lf 16643981379))) (node (node (lf 2751537159) (lf 12953460905) (lf 9076798002144061571222) (lf 141303956119745)) (node (lf 14295670933) (lf 2072749) (lf 15101321423) (lf 3293511)) (node (lf 15100813457) (lf 15503909063) (lf 1621361843598311464) (lf 117659019165736)) (node (lf 792726454291169416) (lf 13893165199) (lf 1728691) (lf 125358687682646)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435915366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 15101206673) (lf 8523833403)) (node (lf 13892722831) (lf 12148056213) (lf 8255168603) (lf 3277077)) (node (lf 2147663880) (lf 17114325167) (lf 8302034753247350751392) (lf 3211615)) (node (lf 125906229469349) (lf 745549) (lf 139104127590573) (lf 16912908340))) (node (node (lf 11074084997) (lf 7449600047) (lf 1744981) (lf 69826438225983)) (node (lf 7674638256168252850316) (lf 16711688377) (lf 123709890928845) (lf 3309863)) (node (lf 1220749) (lf 1614019) (lf 486445941139210276) (lf 3252619)) (node (lf 15503532199) (lf 1679437) (lf 140203773255855) (lf 14362001475))) (node (node (lf 4765048839) (lf 35737416605713) (lf 1761367) (lf 17249067257)) (node (lf 5704425491) (lf 1532085) (lf 69825364451415) (lf 3211583)) (node (lf 1318945) (lf 125908377247941) (lf 495452590436827174) (lf 16912613392)) (node (lf 468400752277356552) (lf 5436465223) (lf 811059) (lf 17046683715))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 123709622509781) (lf 3187075)) (node (lf 5838659591) (lf 1432179870104240174) (lf 17114587355) (lf 3244363)) (node (lf 417827) (lf 118211393151111) (lf 876643) (lf 11275165736)) (node (lf 385069) (lf 1712209) (lf 16712130775) (lf 136353804124246)))) (node (node (node (node (lf 1597587) (lf 139653412798566) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 5839167571) (lf 17114816731)) (node (lf 927837190414786694) (lf 12416508055) (lf 9224371956933029675162) (lf 3326231)) (node (lf 155037179789339) (lf 4362584112) (lf 9445746396616225063072) (lf 3342691)) (node (lf 810742502202318980) (lf 745539) (lf 69826438291535) (lf 116561118134336))) (node (node (lf 11074183301) (lf 16040468655) (lf 50583239802900) (lf 69826371108926)) (node (lf 1543675923) (lf 1116998273120764072) (lf 15101305037) (lf 3244331)) (node (lf 14966595735) (lf 1613893) (lf 125909249589412) (lf 98965710602256)) (node (lf 15503515783) (lf 6241755205) (lf 16040730801) (lf 15301640259))) (node (node (lf 13355786375) (lf 97318524493969) (lf 51682885648454) (lf 17249050873)) (node (lf 5704687637) (lf 1581237) (lf 12913288357382577635406) (lf 3178821)) (node (lf 53330676293649) (lf 1630279) (lf 1108016365720846502) (lf 15301640227)) (node (lf 101716705222823) (lf 7449731143) (lf 2023651) (lf 125358553464916))) (node (node (lf 11342520453) (lf 1482931) (lf 136904298930391) (lf 3260675)) (node (lf 14429642899) (lf 12953575599) (lf 17114587343) (lf 3178833)) (node (lf 55528357437477) (lf 14564335815) (lf 1925347) (lf 139649252048936)) (node (lf 483375) (lf 1712335) (lf 2089207) (lf 126458870415456)))) (node (node (node (node (lf 2483101701) (lf 2064619) (lf 2483101701) (lf 2483101701)) (lf 15906218149) (lf 5839151123) (lf 141304224768237)) (node (lf 2951695242168969052168) (lf 1107989974287270038) (lf 1567305453124927564) (lf 3227941)) (node (lf 14698111123) (lf 12953526449) (lf 15504023779) (lf 3309933)) (node (lf 1368103) (lf 1679555) (lf 17114718439) (lf 126456722931776))) (node (node (lf 1105927) (lf 12819226767) (lf 119311307530389) (lf 9445881521099733975230)) (node (lf 5570224147) (lf 549473243359494170) (lf 16980353237) (lf 3178801)) (node (lf 12819030159) (lf 11953868503918561476612) (lf 61029942616135) (lf 116557896908816)) (node (lf 22542605918217) (lf 14027432133) (lf 130857723101360) (lf 876611))) (node (node (lf 13356032135) (lf 106114751766697) (lf 119311441748167) (lf 17249050817)) (node (lf 14295408787) (lf 2072769) (lf 123710025162959) (lf 3293509)) (node (lf 12953329809) (lf 12027736546106338197510) (lf 66527500755045) (lf 105564391079976)) (node (lf 97318121808009) (lf 14966989007) (lf 2056403) (lf 136353669906516))) (node (node (lf 9731940485) (lf 1482805) (lf 16711885013) (lf 3350935)) (node (lf 14429642887) (lf 140200686117039) (lf 53332690051105) (lf 3293521)) (node (lf 55528894341157) (lf 118761216065732) (lf 1639370194860736556) (lf 116560312827956)) (node (lf 1433773) (lf 14027448465) (lf 2039929) (lf 16913268832))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa6e14d85db0545 0xa7a151c0d70215 0x105c22c482b84ee 0xbd417f8206905b) (w 0xbfe2e4863485eb 0x139c0a6805d07d9 0xa12417c233046e 0x13c4231483181ae)) (q (w 0x17942ab48338bea 0x177c31d48358bb6 0x13741d648378bb2 0x174422c483989ce) (w 0xe406f80189077 0x111a41ec445088e 0x2106312883f8bbe 0x10da421c6110c49))) (q (q (w 0x17d42334845882e 0x11942ec846a908f 0x11ae26f836108cb 0x1ab2424c34b0891) (w 0x16043c246ad8e52 0x16043eb484b8f1e 0x1754312484d8fc2 0x1ffc0b187a6909f)) (q (w 0xbcc17e820690a3 0x214e28d854685e7 0x21563c6847f0efd 0x143242bc7330dd9) (w 0x191c3004859881a 0x21761b4806090b7 0x6bc42fc30d0535 0x17dc186829e90c3)))) (q (q (q (w 0x21962c0853290c7 0x17f414f48678692 0x21ae43187a890d3 0x18c2436c36708d1) (w 0xd0c222486f8b92 0x21ce13b886290e3 0x61c0c78807040d 0x21d61b48464830f)) (q (w 0x1a6243bc55f0fe9 0x97c10346998e66 0x21e61a1844c84bf 0x1bca33dc67b0d29) (w 0x7f41cd86bb0e26 0x15d42d382068d2b 0x21f60d682a090f7 0x1af243fc3690031))) (q (q (w 0xa7a35ec1fd0cfe 0x173c29648818bee 0x221625f84469107 0x221e25584bd0759) (w 0x81a34bc67f0d2d 0x1f2400c48898426 0x222e1b484688f93 0xd0c25e80df0899)) (q (w 0x223e2658506911b 0xa6a448c5fb0ab5 0xc1410348938352 0x21fe198887e860b) (w 0x18d244ac4170871 0x179c15048978c1a 0x12d428648998bb2 0x22762e884389137))))) (q (q (q (q (w 0x16c235dc6bb03f9 0xf1c2dd489f87ca 0x10b408f84969143 0x228e13081ec823f) (w 0x1712452c2670645 0x1162453c58904c2 0x17f415048a985fe 0x20f6443883c9157)) (q (w 0x17a2443c1790511 0x39422648ad892a 0xeb400c84bd0686 0x20f641e8425084e) (w 0xe22457c4bd10f1 0x14da458c3ef00c6 0x186c2f448b38692 0x22de0658288916b))) (q (q (w 0xd0c45cc4030711 0x22f62e882849177 0x180245fc4cb08ad 0x215c39248c18cae) (w 0x230e176859b0736 0x18ea462c64f0c01 0x8c42e148c78c22 0x232e39786729193)) (q (w 0x81a466c00f0d6e 0x126422548cf85c6 0x233e16888ce91a3 0xe6c00788cb0ddd) (w 0x234e0ac814c9197 0xa4246ac72f0ddd 0x105c45f48d784ee 0x474256849691b3)))) (q (q (q (w 0x23762c6853291b7 0x237e16982e7040d 0x19f2470c1790a59 0x1cc4375467d8cfe) (w 0x1f603e839b0d12 0x19fe21a85cd0a51 0xa44181821b040d 0x17a2344c2771056)) (q (w 0xcdc29948e384f6 0x5e40e448e5886a 0x23a613d820691cf 0x1412475c357117d) (w 0x35c21b48ed82aa 0xf742c583ac91df 0xf7619885c30b7a 0x8662e182190b75))) (q (q (w 0x164a478c4730c01 0x81a479c5bb0432 0x11fc3e948f58c32 0x23e6276846691ef) (w 0x23ee19182db05e5 0xb2c10348fd82b6 0x2406075810e91ff 0x3a481c3ef0a11)) (q (w 0x10da339c6750ce6 0xa7a33ac2870ba2 0x554088490585f2 0x170c1e18592920f) (w 0x46c0a445938b7a 0x2426036810e8237 0x22d2485c2ab0f21 0x1af4396490d8852)))))) (q (q (q (q (q (w 0x2446075810a921f 0x244e0da88e9053d 0x18ca48ac2770f15 0x23340fe491785d2) (w 0x246615588d6919b 0x7f248dc5cb0509 0x53c08846b78d6e 0x1bbe377839a923b)) (q (w 0x81a164c2c9040d 0x208a167c2e1059e 0x195c414491f8c9e 0x185447149218c9e) (w 0x170c10c8231040e 0x248e08e849691c7 0x14d2492c61709de 0x227414349278b02))) (q (q (w 0x24ae0ac80b29253 0x14d2496c0d7050d 0xcdc21c492f8b1e 0x24ce32b86029263) (w 0x10d249ac5cb0c69 0x19b40074937893a 0x35c088466d8cde 0x20a449086428cdf)) (q (w 0xd5c22b88bf0986 0x20a418685530bda 0x1fc41ab8417117e 0x35c422493986ce) (w 0x24f6075845c9277 0x130c49fc30d0c89 0x23d62bc88f49283 0x42a4a1c4ef0c89)))) (q (q (q (w 0x195c49c49458196 0x2526308863c928f 0x6d42dd857311bd 0x251c30083770aa6) (w 0x116a49cc5ed1272 0xabc3cc4947882e 0x166c175890e9297 0x243e3188635045e)) (q (w 0x1f8c4718415117d 0xd5c23f83770fba 0x252430089390aa2 0x17b42a98603052a) (w 0xa541b388f6852b 0xa562f686011272 0xa521bbc47f0c0d 0x132c28242958cae))) (q (q (w 0x23de069811091c7 0xa5614a89390fc1 0x17c198847f1079 0x24e62e888be907b) (w 0x20f24a6c265015d 0x113241ec29506c6 0x9142df494f86a6 0x1d9c265877692a3)) (q (w 0x109c13e85e892a7 0x255e08c80c892ab 0x109c13e895981be 0x2576183864492b7) (w 0x18024afc1af0ebd 0x22fc48f496188fe 0x15e43f685e9082a 0x25842a88357107a))))) (q (q (q (q (w 0x11fc303829306ce 0x1f82149c2950bda 0x3140a342958cae 0x20f621184668aa3) (w 0x1c3a48fc2510639 0x135e26b839b10ae 0x25a42bc61912b9 0xb54164495d8476)) (q (w 0x258e15586028593 0x25960bc80d70511 0x18024b3c1730511 0x138c28749698902) (w 0x25b619b844c92d7 0x14aa4b7c4230891 0x25ce14389718b9e 0x25d62e183c30b79))) (q (q (w 0x2c24bbc25b0645 0x13642314979811a 0x10ac234497b8852 0xb224bec5fd01ee) (w 0x81a4bfc2d9103e 0x18fa165c2cb05b6 0x1ccc36c498189d2 0x21ae075886a8db3)) (q (w 0x260e2cb85990d29 0x18224c2c40d0711 0x96c47f49878902 0xb2247dc8fb04c6) (w 0x100428b48ff84b6 0x20e24c5c4b51313 0x145241cc77d0f16 0x15724c6c3fb09be)))) (q (q (q (w 0x90a4c7c59506ae 0x3ac14f4991811a 0x26560da829c9327 0x265e2fb82fb0539) (w 0x14b241ec46f1079 0x8cc4444999866e 0x266e2ee863c9113 0x18ea4cec2f512ed)) (q (w 0x19f4007499f8b3e 0x268627084648cfb 0xb224d1c5f90ab1 0x269e19189a585ee) (w 0x2c24d4c08d0299 0xc2c18249ab8116 0x26b620685c4860b 0xa724d7c1950521))) (q (q (w 0xc2c31e89b1847a 0xa824d9c5f70c22 0x26d613b882b0472 0x20aa4dbc51b0a91) (w 0x86c14849b98bf6 0x211e27088469377 0x26f60cf82e90535 0x152a4dfc65d0f4d)) (q (w 0x26d434449c18a36 0xbec2fb882a8d13 0x271604783ec9387 0x26ce13b89b3119d) (w 0xe1a4e3c8f50c79 0x12c422349c9881a 0x81c17b89769397 0x14ca4bbc2dd059a))))))) (q (q (q (q (q (q (w 0x81a4e6c583068a 0x18f24e7c2dd059a 0x147c2aa49d18bc2 0x27561b589c893a7) (w 0x190c31f85a711e9 0xe6c46a86da93af 0x23fc4d348d58682 0x18942ee853891ff)) (q (w 0x81c183863e8a73 0x1754321430791ea 0x1644ae46418c82 0x18762bc861c8c87) (w 0xdca2d8c5750b61 0xcd429043738662 0xd5619783548a43 0x227a235c47508d5))) (q (q (w 0x17bc478489f8aea 0x25762f8896291e3 0x261a4b1c2a71385 0x15ac2be49878cc6) (w 0x15fe2b5857e8afb 0x69a0d2c16d0349 0x5bc13a41a782da 0x1086195842084eb)) (q (w 0xd721a0c3270681 0xca41af435d8652 0x60e0b5818286bf 0xcfa2cec56d0b39) (w 0x15b42cd433f864e 0x14762b7851c8b37 0x244a0c2c16b0309 0x8041ee49138bf6)))) (q (q (q (w 0x260e2b6898287bb 0x3a11ac235105d 0x19c400746798cf2 0x3e33b800e8ce3) (w 0x7f233bc6b303f9 0x1ae40fe46b38d6a 0x1ad6364827483fb 0x9d235cc6cb04e9)) (q (w 0x1b3413a46c78d8e 0x9d636282748d93 0xe6a362c6eb0735 0x1bc41cd46cb8dda) (w 0x1bae379839a8d9b 0x10821cdc6f50735 0x1c0421046ed8e06 0x147638b851c8843))) (q (q (w 0x1a9a348c7310d21 0x1cc439146a78e62 0x19de39886768de3 0x1b1213ac73104e9) (w 0x1cc421046c58e62 0x1a36399868c8843 0x1c72379c7330e0d 0x1ccc33846f58e66)) (q (w 0x1ace39986b28ce3 0x1b2a363c7330d8d 0x1ccc37646cb8e66 0x1a7e397869e8ddb) (w 0x1b6a355c72f0d55 0x1cbc37246db8e5e 0x1ad639786b48dcb 0x1b72350c7290d41))))) (q (q (q (q (w 0x1ca437e46dd8e52 0x3e394800e8dfb 0x1b320fec72903f9 0x1c4c34246cd8e52) (w 0x1b7e38986de8d0b 0x1bfa373c7130dcd 0x1c4c38546ff8e26 0x19e638986788e03)) (q (w 0x1b4a375c7130dd5 0x1b5435246d38daa 0x1a7636a869c8d4b 0x1a1a358c6d50d61) (w 0x1b5436146878daa 0x1b563e280188d87 0x621d1c3a30031 0xcbc00c43338666))) (q (q (w 0x1c0e3e18018865f 0x62192c3250031 0xcd400c43318662 0xe7e1cf8018866b) (w 0x621d4c3a90031 0x1ee400c47078ec6 0x1c4e3d680188e17 0x6238bc7950031)) (q (w 0x1f4400c471d8f9a 0x1ca63d880188e47 0x62397c7bd0031 0x1df400c47318f6a) (w 0x6639e80188e67 0xeb200bc0170759 0x541d640138026 0xeb60b8851c802b)))) (q (q (q (w 0xa1a28ec9130535 0x5e44b9473d8b9e 0x5400983328ec7 0x109c41b85a50efb) (w 0x5e444182828f2b 0x1e54272877c8f5b 0x109c21285730b0e 0x1df625884471082)) (q (w 0x1e5613982711199 0x4c00a80170f91 0x17ec2ac47b19036 0xc1444047b5835e) (w 0x8341dc86948f73 0x1ef6295852d0ad6 0x9dc3e1c18d0521 0x22640d683328f8b))) (q (q (w 0x1f461fd850c8f9b 0x167c41a482f89ca 0x220e0d785569083 0x112a44cc2f70645) (w 0x10644654913866e 0x5cc29649738836 0x270e44e8284934f 0x23360d081a31199)) (q (w 0x225a4ecc6110c7d 0x10a446d4897898e 0x32246dc61309da 0x46413c842b01ea) (w 0x3c349427981ba 0x3f448249db81e2 0x24162fe8277054e 0x14124eec14f1221)))))) (q (q (q (q (q (w 0x27624efc49b098e 0x27624f0c5f509ea 0x13d418089e38bea 0x5ec19f49e58c9a) (w 0x1ce24f3c5290a56 0x11c422349e982b2 0x384074832493d7 0x20ce1b0883293db)) (q (w 0x1ec2438c4bb10e1 0x119c4f7c4f309da 0x11c443885fd01fa 0x5c38b49f18846) (w 0x1c8a4f9c013002a 0x27d64118013002a 0x27de03f80750165 0x26aa4fcc64d13b1))) (q (q (w 0x126421b49ab80e2 0x1b4c30782ee93f7 0x4c1fc80b293fb 0xa7a4ffc07f00ea) (w 0x24143ce4a01854e 0x101404080b29407 0x10a419980750026 0x6e42a9846d0856)) (q (w 0x1914045808f0476 0x13d418682a5029a 0x1d5a040c5f501fa 0x1d5e0b581710a56) (w 0x21d2502c0ff0e45 0x214c40a487581f6 0x222a503c35706ce 0x26ac3e4488b81f6)))) (q (q (q (w 0x3ec3e44a0993ee 0x8a43194a0b81ea 0xc9c21a4a0d844e 0x8a431b4a0f8656) (w 0x26ac38b4a11844e 0x1ce420889f704f2 0x5540a78245120a 0x12c3364a1382a6)) (q (w 0x149c08781cb02da 0x10d403680d5019e 0x1bfc20c83f3086e 0x15fc38d871f0d8a) (w 0x142428283b507a2 0x1c72293c56b141e 0x9e420889f71356 0x284c2934a158e9e))) (q (q (w 0x15b43194527841a 0x32c0884a178ae2 0x43c02581ca9433 0xc344f14a1b80ce) (w 0x53c0a98a14943b 0x11b42ef8080942b 0x17f413b80fd02b2 0x277c2ce8829140e)) (q (w 0x1be437b86cb0de2 0x944123874f07e6 0x130c1e889050f4e 0x207c50a85090a0a) (w 0x19fc19c82e5103a 0x283c12281bb0a4e 0x15fc37a86c08103 0x8341da852784a6))))) (q (q (q (q (w 0x1b1438d857e940f 0x287e03581ca942b 0x83450ac56b1429 0x146c2cd86309443) (w 0x7c410587bd0b8e 0x1b2c360872504a6 0x94c33b86be9447 0x2896014852e8cef)) (q (w 0x289e1f986c50ded 0x1b64365832d13cd 0x15fa514c3f30df2 0x19f43704a2b841a) (w 0x28b61938029067e 0x1a2e336868b01b5 0x28ac514856f13cd 0xfcc37c86d90dea))) (q (q (w 0x108c23884669453 0x26461848990945f 0x1f6410385a3036a 0x17f4517873f0fba) (w 0x3ac17182d11463 0x14bc28d81c3021e 0x28a41d883b50a52 0x17f45174a29848a)) (q (w 0x944087879701d6 0x130c2638a2900da 0x19244634a2987a2 0x28d618689d89467) (w 0x28bc3f18a378c92 0x28e626185fd01fa 0x28e251dc0290221 0x142404089051452)))) (q (q (q (w 0x36a514ca130a0a 0x1a5c1cd4a398d1e 0x286c29580f10ade 0x28f60da88ce8d2f) (w 0x278a51fc56f0a55 0x1ad435b4a418c92 0x28f440b4a438572 0x8f44674a3d9046)) (q (w 0x166c3194a458aea 0x17f407e8a2e948f 0x275a524c7e10986 0x292e32982fb05aa) (w 0x293607f80f70e39 0x284c2828a291491 0x146c2e940818102 0x5ac0e54a138b36))) (q (q (w 0x1bfc1f9416d82da 0x292636385d29453 0x293e40b85f9145d 0x26da528c04d0a95) (w 0x442529c229044a 0x14aa52ac06b01aa 0xce44b94a578a36 0x296650784370876)) (q (w 0xf5452dc3d90a8d 0x28ee0358a3a94bb 0x44408780b70cf9 0x1f8a52fc1c302f6) (w 0x12c5284a4f949e 0x17d427a863e8097 0x1e9c3d48611061a 0x29861d8833e94a3)))))))) (q (q (q (q (q (q (q (w 0x1d5a531c4f51051 0x268a0fac1f5140e 0x170a4d1c81706ce 0x146c2944a658b3e) (w 0x28960bd8a2494cf 0x1c843368a5f143d 0x1e8c4674a1f8e36 0x1e8252fc97f0f4e)) (q (w 0xfca534c81d05b2 0x2522535c393071e 0x29be2d38a6d8616 0x1a34365849d01b5) (w 0x88c05b82530d82 0x29a452f810f0222 0x9fc10581c302f6 0x7c41dd8a1494e3))) (q (q (w 0x14ba3dec7bd0a56 0x1282539c3b70776 0x19cc3848a75819e 0x18ca53bc6ef0d9a) (w 0x94c2cd81f105de 0x1b44361872b141a 0x1b341cd86eb0b8e 0x288452b852b0ade)) (q (w 0x121c27f8a7114e6 0x197c3c946c3899a 0xef403e4a718f96 0x29a44ed8047013a) (w 0x1a5a023c0b702f6 0x2dc0238a731442 0x934087811102da 0x121c26686c300da)))) (q (q (q (w 0x1082023c4ff09fa 0x1f621884890176 0x128402880cf0cd9 0xe2c1c983db07ae) (w 0x1f42e9851b0b36 0x1e9a028c6f1021a 0x2ee153809d85ca 0xae402880eb1056)) (q (w 0x1bcc31a863105d2 0x19dc36086bf0c1e 0x6f40bd8a6904a6 0x17f40b5820b0386) (w 0x83429340519422 0x93607e82a482db 0x108613b83db8bfa 0x1b0415d80c10ce1))) (q (q (w 0x45a15dc2530cee 0x19c419f80c10936 0xbbc36786990db2 0x4143ab82bb03e2) (w 0x72c0358067020e 0x18d41748421033e 0x173c2e385cd0ade 0x29cc0b6852b0a5e)) (q (w 0x146508815300a2 0x18c452183d31425 0x2dc378807d0c6a 0x43c08886bf0c1e) (w 0x70c53482530cee 0x1f6508827f0416 0x1c9424d86d914c1 0x18c41e9859b1446))))) (q (q (q (q (w 0x14bc2e3856f1476 0x7d403e8a570a56 0x141c1d98a11140e 0x30621189ea80fb) (w 0x17f452f80bb1369 0x1f4036810f01d6 0x11e040804700a2 0x128438486dd067d)) (q (w 0x279c219852880a3 0x1c6c34880f080fb 0x1f2c16c87928177 0x2882023c047022f) (w 0x10cc518416d8776 0x127451c41f5848a 0x14a42b7869503fa 0x18bc17589b703ea))) (q (q (w 0x2dc17182d10632 0x5ec087811101d6 0x55413f81c3037a 0x130c125824704a2) (w 0x291a0fac4cd090e 0x1a5436582eb0e4a 0x14ac52b85c70ade 0x1d5c0fa825394e6)) (q (w 0x20424384cd02da 0x7d6023824b048e 0x15ac51586bd0e41 0x15c42b686308577) (w 0x36e24d80da8843 0xf4c03e85c70c61 0x1a3c37080db0d2a 0xbac15d81fd0d7a)))) (q (q (q (w 0x43c08880b70632 0x9fc0b581c302f6 0x141c1d9824b048e 0x225a218c42102aa) (w 0x149e15d816d05d6 0x14ac52b85c7121d 0x14aa293c4210a4e 0x18c417585c70576)) (q (w 0xecc29383d30c6e 0x10cc078810a8a4f 0x1c7c34886df067e 0x1d5c2968a2b0e36) (w 0x149c002800b02e2 0x141c1d984311436 0x91c0aa808103ea 0x1f2002c0470496))) (q (q (w 0x183c319859b0a36 0x1a5439286db05d6 0x1f82005c6cb0dde 0x2c24e81718182) (w 0x94c0e181110196 0x126424384cd02da 0x2074125824702aa 0x183c31a400b8eb2)) (q (w 0x10c429341f585d6 0x143ac800b0a0e 0x92c12381550102 0x2ec0874005808e) (w 0x14b429481c31456 0x34193832d071a 0x11c0aa80050012 0x192432f87a8800b)))))) (q (q (q (q (q (w 0x11e24384d68017 0x20a205dc4331459 0x94e00587a70ca6 0xe36129890514a1) (w 0x1902218c3bb0a51 0x205453184d78b3e 0x10cc02845279052 0xe36002838c80a3)) (q (w 0x20542cf84110b7d 0xb94347c8290e9e 0x1552348c2450af6 0x1a662cf869786ce) (w 0x14a441488150a32 0x293a35fc43305ca 0x1a4435f81710c92 0x5c606584990bfa))) (q (q (w 0x149a348c51b0095 0x1f2293c829061a 0x36c51586cb0ade 0x1be434686d90dea) (w 0x192451e407d87e6 0xba42fe8277054a 0x29144a440db8632 0xc6417482a5147a)) (q (w 0x1a442fe852704ee 0x5c2346c0eb13b6 0x276c34880db14c6 0x20434680b701d6) (w 0x2dc0bd8251000a 0x5540e1810f0222 0x15bc3de40db871a 0x11e5398487008e)))) (q (q (q (w 0x1bd419f8a2b0a5d 0xfcc06786f90db2 0x29cc023850700fa 0x1f6087806b0216) (w 0x1c7c50f870114e9 0xe4c028852f1456 0x42c03581c100fa 0x1465398a1b021e)) (q (w 0x29842b7849b0d95 0x1bd4515852f0a56 0x29cc1f986f90db2 0x28ac52b81a680fb) (w 0x19f433887210d52 0x5c60e58111016e 0x11e023807d0a0d 0x1d441b384110705))) (q (q (w 0xcdc324807d902e 0x1c042508439067f 0x14ba346ca2b0e3e 0xcfe539868d067e) (w 0x15ec2aa85190a55 0x2054347859f06ce 0x9142fe833f1052 0x184451e89a2867f)) (q (w 0xc62346c6250bba 0x1f44f1868f85d2 0x1a342bd852f066e 0x2fc4e0833f0a4e) (w 0x126426183d513b6 0x291415246bf8726 0x1f418c82e91292 0x1a342bd852f066e))))) (q (q (q (q (w 0x17f413b833f0a4e 0xf3c4e089db017e 0x11c1c986bf0a0e 0x5c403181c10206) (w 0x3ac5398a1b0932 0x554128824700a2 0x1a9c0d3404784fe 0x14b4515851b0e36)) (q (w 0x1ac51d81cb0a5e 0x36c50d8a73008e 0x91c0aa80050102 0x15ec3124047871a) (w 0x1d5c028c6490c22 0x14a203ec7590eb6 0xcb43e587cf00a2 0x1403e8047064e))) (q (q (w 0x18c2002c0810932 0x11e266850707a6 0x2802028c56b147d 0x2dc345407d84ee) (w 0x36e01d832e8103 0x140b8c2e51015 0x70601381ca800b 0xcfe06780bf086d)) (q (w 0x4c00b80150e15 0x149e2cf8644871b 0x1a360bd806b039d 0x1a9e211847110d9) (w 0x1f2002c0050639 0xb5c04e46bf8bfa 0x112a002c0050d83 0xd541c146c381ce)))) (q (q (q (w 0x1b760aa809c8db3 0x1b72378c2e90c69 0x27ca002c00505ae 0xed433f46dd8f46) (w 0x183c319467f8762 0x1d5e2d288c68deb 0x1d6e04783ff015d 0xfb23dec595122d)) (q (w 0x23c1ff85a106da 0x5c198490589e6 0x268e0aa831c921f 0x1c2a4f3c72d0b35) (w 0x27ae20889f71356 0x27ce3a2827904d6 0x9e44f5c15913d5 0x159412282510e8a))) (q (q (w 0x142b2879d063a 0x28041888a029403 0x1e72500c0050aca 0x53c0aa815313e6) (w 0x1600285651402 0x27ce123824b0d75 0xc6a500c2e50fe1 0x6d42ab4a0385da)) (q (w 0x145004a078b46 0x280618289d8800b 0x1ca2509c5f71495 0x1fb400b8013002a) (w 0x28260ac8a089437 0x191250fc6d105e1 0x17f44454a238bba 0xb8c182863e9117))))))) (q (q (q (q (q (q (w 0x1282518c6110c92 0x1a5251cc6c50e0a 0x106421a4a3b83ea 0x28f618182068833) (w 0x1451fc2e51049 0x194c17a89d6800b 0x96c17a89c6948f 0x14b2131c65304c6)) (q (w 0x1cac2cd49c78a36 0x293e2ca86309497 0x2b605981350159 0x1ec209ac367070d) (w 0x2ba52fc3f70806 0x5640554a6980fe 0x141253ac08f07fe 0x168c2ad4a7987a2))) (q (q (w 0x133426386ea94f7 0x133426386ee94fb 0x16841b1855a94ff 0x2a0e24c85089503) (w 0x27d6411801713e9 0x111a542c5e308d9 0x1b72543c42308e6 0x218a544c4ed09e6)) (q (w 0x178c2ac4a8b81fa 0x9ac3a54a8d88da 0xd841b4890e951f 0x2a4612e80ae921f) (w 0x118a549c3470711 0x1254ac36109e6 0x15dc2904a978556 0xe1c018837e8a43)))) (q (q (q (w 0x2a6e1aa837e9533 0x181a070c0e10891 0x1423c85ef152e 0x2a7613b8a8a952f) (w 0x2a7e2c384bb1085 0x2a8612e808d015d 0x2a8e2d3830f0c79 0x1fc24cac3091329)) (q (w 0x195c4ae4a97952e 0x160028a97154b 0xc6a462c5eb1189 0x29742834a9794a6) (w 0x2a9e027835c94bb 0x79a53cca790a11 0xf3c2a34aa980c6 0x167252eca5d07a6))) (q (q (w 0x93c18e4aab8e4a 0x2abe2758462955b 0x10ea34cc5f50d31 0x662558c33d01aa) (w 0xfd428a41998692 0x8fc04b4ab389ce 0xdca04bc149028e 0x17dc4a4423f87c6)) (q (w 0x2ade32e8624956b 0x184c55cc5810c49 0x17cc2cf82629577 0x2af62c185c484c7) (w 0x2afe4a485a7139d 0x6e2560c1b30535 0x154e02f823d0aa6 0x25da561c64d1291))))) (q (q (q (q (w 0x197c3af49778cbe 0x6661a58198958b 0xd02563c3ef0705 0x112a36bc66d0dae) (w 0x64c29a4ac9884a 0x17b43014acb8b0a 0x15541498556959b 0x2b4628f8534959f)) (q (w 0x2a2569c64f0c05 0x26c256ac08d0462 0x3e438349b18482 0x108c2344ad781e6) (w 0x6660cc844c95b3 0x285256dc05b0371 0x24ca56ec52d041e 0xdfa427c581109e))) (q (q (w 0x111256fc47906ce 0x11e43034ae18846 0x190411b82ca95c7 0x111247ec8fd0602) (w 0x662572c47b0692 0x26ba0ccc29108f6 0x3fc56c49af81c6 0x4dc09d813295b3)) (q (w 0x11d420685148277 0x121c246843695cf 0x2ba606b8438891b 0x1f2a575c3270656) (w 0x2bb6575877b05b2 0x5a4573c4e315cd 0x147c2f44aef8cd2 0x111401c844695e3)))) (q (q (q (w 0x2bd62d3864095e7 0x2bde20684750a19 0x2be6072834b0899 0x197457dc4130a25) (w 0x149e2f9852695fb 0x14b257fc3630aa9 0x17cc4cf4b018aca 0xcac19488be933f)) (q (w 0x2c162fc86969607 0x2c1e195832908b5 0x2c262d284e50c81 0xcb419381791601) (w 0x2c2e10f81969603 0x21b2586c45b0f5d 0xd24224486d8bf2 0x2c462748640961f))) (q (q (w 0x2c4e2d284f70c81 0x161c54dca991535 0x2c564d6840d08ea 0x1eaa58bc6511301) (w 0x11cc2334b1995d6 0x17b43004b1b8bde 0x2c7e128831a963b 0x2c86231805d08cd)) (q (w 0x2c8e20383fb0029 0xdbe07d836f08c9 0x17bc21184731641 0x23062f788c09643) (w 0x17bc23b86630c01 0x2c9e1458534964b 0x14ca594c4c30a19 0x11c44384b2b8692)))))) (q (q (q (q (q (w 0x2bb43d54b2d8846 0x2cc61fb8388965f 0x2cce271847510e9 0x144a59ac4010a1d) (w 0x99c2e24b37881a 0x2cee11b85ba9673 0x111a59ec06d0221 0xd242264b3f9432)) (q (w 0x2d0e21384469683 0x143a5a2c2330b81 0x177c3124b4789ce 0xefe1df83c3088a) (w 0xf0e2fc83670ab5 0x2d2625b815d0a1d 0x2ca5a5c4a7092d 0x170a059c40b010a))) (q (q (w 0x19245374b4d87ee 0x147c2994a6f8bea 0x4444588508969f 0xfdc1a4837e9163) (w 0x16a42de4b5186c2 0x2b861a48ae096a7 0x119a47cc42911f1 0x2c2c2994b558852)) (q (w 0x1472585c5e30a6e 0x14ea5abc7c1060a 0x17f41524b598b0a 0x174c3d7826f16b7) (w 0xba4317862b08ae 0x2d76196832b0652 0x18442c086490c49 0x2d86116859c96bf)))) (q (q (q (w 0x184449fc5f7127d 0x1f2c3e784c30b2a 0xca445f84570a8e 0x18125b1c32d0656) (w 0x67c42f46058c8e 0x116c4e087cf01d6 0x157c1958329117e 0x1eec0d7876096cb)) (q (w 0x11125b3c55f0aca 0x6bc1504b698962 0x2db62f282a096d7 0x1d5a51bc5f7146d) (w 0x8740cb475789ca 0xdac13e8324843b 0x74c3da8191054a 0x14cc10f8b57056e))) (q (q (w 0xc962fb851f0a6e 0xada5abc26f0505 0x2d5c44082a503a6 0x9fc188853702e6) (w 0x153a5abc7cf0bee 0x19141528595033e 0xcb419485dd0bca 0x1eec5ab8b6f8bee)) (q (w 0x1f3c1a4830d064a 0x3ac13f8311117e 0xcac22d84570986 0x14d2192c7af0652) (w 0x11ec3d94b578b0a 0x1eac2ff832516e3 0x2104152432595d6 0x1ecc45f87cf061a))))) (q (q (q (q (w 0x1eac2fd81af08f6 0xcac22d80eb15d6 0x210658087610652 0x174c08082bd0631) (w 0x1aa43598271050a 0x14b4116817f034a 0x1eec2af89c10a8e 0xc943db8b011082)) (q (w 0x1d54195832908b6 0xcb419380090f7e 0x24fc3e742bd8f5e 0x1654261860b0c52) (w 0x1d545218318864b 0xbc2314c00d0f7e 0x694125831b16ba 0x1ae436386ad0d9e))) (q (q (w 0x34004862903e2 0x1eaa004c22d033e 0x4043d9843908f6 0xc942e9800902aa) (w 0xcac19485470a96 0x26075832d064e 0x10e42658b710f55 0x235c43180cb0f9e)) (q (w 0x1d843db82a9031e 0x3ac00485630abe 0xcac194845b08ae 0x1dec13b87af064e) (w 0xc341524009857a 0xb84103400d8bee 0x1f0415283090606 0x17ec15e877b04ee)))) (q (q (q (w 0xc9607580090f76 0xc940da87c1059d 0x243dd82bd0ef6 0x1ebc195832908b6) (w 0x63c46b400988e2 0xb943e542bd8552 0x1eac575877b064b 0x2dbc3dd40098012)) (q (w 0x87c52346298a3e 0xd243e088b30a66 0x1f3c17c86290bee 0x115c45f80eb0986) (w 0x11ec3d787b308b6 0x1e4c195832908e2 0x243c98b2f0012 0xcb4193852c8c53))) (q (q (w 0x17ec4d2829c8eab 0x1f042af8b670f76 0x2c32420c2a704ee 0x6cc14d80eb01fe) (w 0xa4416489ed05ee 0xa9c420875502e6 0xcac3e0832904ee 0x6ce57687ab0f6e)) (q (w 0x1eec07588610f9d 0x1ecc5b2845b117e 0xab4238847b0f5e 0x6cc3bd8b010ec2) (w 0x18a43db8aed0f56 0xcac19480090f26 0x4c00b87128013 0xb3a0d9c7dd002a))))))))) (q (q (q (q (q (q (q (q (w 0xd6446c462984ba 0x97e12a825e8eab 0x237c2d182590b79 0x21862fd829c9083) (w 0xe241f2805706e5 0x17cc2aa405786fe 0xeec243839a927f 0x1a9e2fc86a6934b)) (q (w 0x156e2cf85f30ab5 0x86c4f6c03b032d 0x1774576c5350a66 0x2c3632b85810c4a) (w 0x151c2a5822d0349 0x2d7628f87b4965f 0x141a4e2c3f91389 0x36433e4b65820a))) (q (q (w 0x30c2a84b6781a2 0x2dbe18488ce8aa3 0x28f255ac3051569 0xa1251ec6250442) (w 0x10a455747958f2a 0xf3c1af4aaf8bea 0x2dce265882c96e3 0x1f0a3acc2e50eb1)) (q (w 0x3fc43e47c381d2 0x2dd6184829a90fb 0x17ec4ca4b778352 0x14ae2bd852a932b) (w 0x141a437c86f08b1 0x1bfc3954ac7958e 0x18c4023859b07e6 0x55428385050766)))) (q (q (q (w 0x147c34c46ff8996 0x108c2388b0e8d33 0x167c2f9894896f3 0x1a5e28f869696f7) (w 0xb220d5c1ab14f5 0x112a164c2d5133a 0x16945a6499d8692 0x2d3623f88c494f7)) (q (w 0x181a5bec27b0539 0x25b25bfc5f10562 0x95c4bc496d8196 0x2e061ef851684af) (w 0x12825c1c60d0ba5 0x132c4764b858766 0x5bc0b58282970f 0x145a0b5c7590ea6))) (q (q (w 0x58c0b7c40d08f6 0xf3c2e488be8ea7 0x263c4374759808e 0xa7407585e508ba) (w 0x263e26585fb0536 0x2e262c384070b89 0x2e2e211846f1395 0x2c6a1d6c32d0759)) (q (w 0x19245bd4b1b8846 0x18162f5860496f7 0x1f12570c47115c1 0x19444174b8d8552) (w 0x2e3e2af89c0905f 0x1a425c8c55f136d 0x17b456746918abe 0x2e4e2f68ae2959f))))) (q (q (q (q (w 0x2b621dfc3c1077d 0x195c4274ad98bfa 0x21f62fe887c909f 0x26925a8c47116a1) (w 0x157c52b49a58ad6 0x23fe15388fe972b 0x28c23bec6510ef9 0x194c1644a318bee)) (q (w 0x2e5e0a88b1e8593 0x66255fc64d157d 0x197458a41999376 0x19fe1d9867e962b) (w 0x2e662b185651005 0x2e6e3b980790e99 0x2e7624d849d0735 0x157c470c51b11c1))) (q (q (w 0x2e860c08286973f 0x2e8e0d180670395 0x231a36bc16b0dad 0x194457d4ba58c96) (w 0x17c4158860295f7 0x2ea613285c4974f 0x27ec3124bab8b12 0x2ebe2078516975b)) (q (w 0x28d248ec0631239 0x201c1c64a358bee 0x2ec62fb85e8871b 0x12d41c64bb38c22) (w 0x28f44eb4bb5894a 0x136c46385a70442 0x2ed43128587071a 0x2ed630888070eae)))) (q (q (q (w 0x2ede206847b0a19 0x28b25dcc0430349 0x5ac088810f016e 0x2ef607684589777) (w 0x232a5dfc5650eed 0x20b422b80ed06b2 0x1c3c26a48cb82d6 0xdd42234bc18d96)) (q (w 0x2f1610581849787 0x15fa5e3c5a31121 0x83e2968529041e 0x5c00c457f8b9a) (w 0x2f263a580150026 0x144a5c0cb810a21 0x2da25e5c407096e 0x6bc4cb446f88de))) (q (q (w 0x35c3b14997855a 0x2ab60a88aac96d3 0x25ee2fc836712f5 0x2f3630684cf0c61) (w 0x20c25e7c6e906bd 0xff40094bd184e2 0x192c51a4bd38812 0x2f5e2f1844a97ab)) (q (w 0xece28383b30a09 0x23324c1c16b1305 0x5ac33648cd82d6 0x3e0b5800e8cdb) (w 0x25ca338c16b0ce1 0x5ac33e497382d6 0x19ce0b586728cfb 0x1aea33cc16b0cf1)))))) (q (q (q (q (q (w 0x5ac35e46bb82d6 0x1ade0b586b68d7b 0x7f2359c16b0d65 0x5ac52c41fd82d6) (w 0x276e0b589da94b3 0x1a5251dc16b1475 0x5ac521469582d6 0x27ce0b589f29487)) (q (w 0x2ea33bc16b0ced 0x5ac53b40bb82d6 0x1a2e0b5868a94ef 0x28b2040c16b0101) (w 0x5ac15d4a2d82d6 0x1e560b587948577 0x1c1a0b5c16b16cd 0x195c5d34b6781be))) (q (q (w 0x2e14366870897b3 0x2f7633c86ba97b7 0x2f7e513824f0d29 0x1a9c1b382971121) (w 0x1f9c0bc8766852f 0xa5e14b8b9297c3 0x2e4e10f82130b7d 0x1a06037866d0d01)) (q (w 0x2f8e35b86ab0349 0x2dfa5f2c4d10c6d 0x126c2824be788f2 0x543984be9898a) (w 0x2fae3fd80170026 0x2fb62c384030b75 0x17f45f7c0f708cd 0x16042e24bf18856)))) (q (q (q (w 0x2fd60bc828697e7 0x2fde0f5802f03c9 0x287a5fcc5e10c49 0x5fc14141fd83fa) (w 0x132426286ee943f 0x2ff6114859a97f7 0xa7c474c1a911d1 0x2ffe15885f10536)) (q (w 0x1ee614d88e90f71 0x2daa474c3050c89 0xaa43e14b6b8bf6 0x300613387708f87) (w 0x300233ac1790ce9 0x10342dd4c018aca 0x2caa601c5730aea 0x27b2595c5770ae6))) (q (q (w 0x80429a853304ce 0x300440385770ae6 0x220e2fd8882980b 0x301e37786e506bd) (w 0x27b2547c06d151d 0x804299853505ae 0x207a604c5770ae6 0x35c0864c0b8cbe)) (q (w 0x303e0cf829c981b 0x201a571c5ef15c5 0x2a3c3b84c099812 0xa7456d829e9823) (w 0x91460881ce95b7 0x1dc460481790ac2 0x302613382d70f16 0x2182304c2af0c11))))) (q (q (q (q (w 0x73c0cf8179122a 0x12043044915839a 0x15d456787fb0cce 0x182660488110aee) (w 0xe32333c5f30c79 0x2cac3c58c0511ce 0x236407587dd00fa 0x6bc1ab877108ba)) (q (w 0x17ec2ab8555033e 0xeac1d383a1048a 0x208c26586091036 0x1fb42bc82f90cce) (w 0x20442ba8577160a 0xeac6018beb1812 0x2f3a601c3a1074e 0x107c3454bcf8cfa))) (q (q (w 0x279e35e89e6980b 0x24f615283571279 0x304660485fb1021 0x9bc49681730a69) (w 0x3ac03e829f0f16 0x15cc59587dd128e 0x15541ab8b050fda 0x245203ec5770aea)) (q (w 0x1f41c68c01151e 0xc8412287711822 0x302440882f91806 0xe9c1d586091036) (w 0x14ca03ec2670742 0x2b0a190c53513da 0x104c2dd46098be6 0x15d456787fb0cc6)))) (q (q (q (w 0x17a248ac5770ae6 0x27b62bb8579082a 0x1552547c3670fd9 0x2b0e2ba85770bf6) (w 0x104c2dd865d103d 0x9b42b985751803 0x300e03e82030402 0x172417f82ed0dfd)) (q (w 0xd5c3f684cb117e 0x26429e882306ce 0x8041368c030ff6 0x1bfe101807d0f46) (w 0x25062ba85791281 0x27b63c5827713d9 0xe601c80c50661 0x27b2062c6ff1585))) (q (q (w 0x201c2b281c902f2 0x115c20b87dd1656 0xd5c48a881b1282 0x15dc2f98557033e) (w 0x2b0c0628a8f0aea 0x8041368771048a 0x14d2062c20300fa 0x8141018807030e)) (q (w 0x220a0c3c5770ae6 0xc6a102c5770aea 0x108c23746ff82aa 0x31610280c488df) (w 0x1e8c13481510e95 0x1e8c122831d00fa 0x2664225420580fa 0x245624c84349107))))))) (q (q (q (q (q (q (w 0x250607582e90549 0x179c4ccc47508cd 0x2a3e13b829c93db 0x2b0e2af8b2b100d) (w 0x207a601c1550545 0x15d420885bb0cae 0x1f4100826d0ae6 0x1192604c2050406)) (q (w 0x14d41aa4c1181fa 0xd562bb85730742 0x15cc2ba8c010ff5 0x814101820104da) (w 0x107c4664c0180fa 0x1f042b488bf171e 0x22c07c80609827 0x166435b4c1580e2))) (q (q (w 0x2d44668673136e 0xd5c60a835b0daa 0x14b40bb817b1826 0x2cac1a588070a36) (w 0x80413687c10ad2 0x158c26581f50406 0x81406288110ee2 0x1e8c6008c091036)) (q (w 0x1e2a466c33700fa 0xd6c5ce816b05ca 0x23643aa8895086a 0xcdc46687dd082e) (w 0x16ec33587c10ad2 0x80c100826d0822 0x189c27d85750ae6 0x302410280c51022)))) (q (q (q (w 0x23423aac07d1802 0x1b545c384270aa2 0x28c05380750906 0x10441c18c1506fe) (w 0x13e4101820104da 0x13ec1d583a70c4e 0x1e8c6008c09040a 0x28e3f6875500fa)) (q (w 0xbfc053c2e911a5 0xdcc02e88bf0116 0x13e426580a306ae 0x9b41d583a70fda) (w 0x81431382030402 0x300427d807d018a 0xa6c13b82b68147 0xba407e8b5b0aa3))) (q (q (w 0x91405181550636 0x1f43d18c09040a 0x3ac15240a39802 0x1d56324881e8dab) (w 0x15cc2ba84110b76 0x81413680a31046 0x28e101820100fa 0x23362fb830d1301)) (q (w 0x6e2468c14f0635 0x2b620ecc05503b2 0x14d2469c1b900be 0x28c2bb857303a2) (w 0x234e23888d29303 0x9b420881d9070d 0x80c0dc805f0402 0x2b66062807d0146))))) (q (q (q (q (w 0x13e40aa80a70635 0x189c56c847b0ff6 0x9b412283ab074e 0x16c03e87a30402) (w 0x28c46981b900b2 0x18f2053c0c50406 0x15d42bc830d0eaa 0x29e05388230bee)) (q (w 0x1f43d182451345 0x1fec23d89c8874f 0x201c5c78357074e 0x7640cf80a71302) (w 0x31440882030146 0xe9e0e8853a814f 0x7441d3834d06a9 0x158c2af8771100e))) (q (q (w 0x28c06288110ae6 0x148c36c43ab814e 0x764209805f014e 0x8041d0807d04da) (w 0x80c10281b90022 0x14ea0ecc0c50146 0x15cc0ec880706aa 0x80c0dc8011014e)) (q (w 0x1dc40e48173018a 0x81412280a3033e 0x1e8c0aa87fb0756 0x1e8c122831d00fa) (w 0x302440d407d80fa 0x17c41bb407d80fa 0x15cc2ba85bc8147 0x31632b80a780fa)))) (q (q (q (w 0x2cbc0ecc6790d5d 0x31440f420181da 0x80e0bc8282818b 0x270a102c4cb0a05) (w 0x67c5c8426d81ae 0xe8660587a286ab 0x18c21d5c0d31741 0x29a27cc4cd0b2e)) (q (w 0x19e44f943a18742 0x5dc12581ce8af3 0x9f407989588db3 0x33c0864755884e) (w 0xcf429647a381da 0xd6c5c748d382f6 0xe6a4c0c1a312b3 0x15d42df4ad989a2))) (q (q (w 0x29da600c07d0ae6 0x4440248023077a 0x1b404f80a1039a 0x1d2c24384cd04a2) (w 0xfbc20885090a0e 0x1dc43e085691802 0xe840aa86491046 0x8e40f865d0ff6)) (q (w 0xfbc582888f0fd9 0x8c2b185bf1022 0x1f42bb85730aea 0x55432488230ee2) (w 0x207c32e87fb0742 0x8e05380c51036 0x1e2c53b8691030d 0x1f042b480d701aa)))))) (q (q (q (q (q (w 0x1f7424e80c51036 0x43c08880cb0182 0x15dc58288110932 0x10e43ee40498aea) (w 0x146c2fe8341145e 0xd7405f80eb165e 0x1b6c37286730216 0x15a453f8a770d56)) (q (w 0x133426184870f82 0x201a04fc4cb0fda 0xeec3ee8b2b14ce 0x19404f849d076e) (w 0x2c14408804900d2 0x121c26684cb0fda 0x104428485070e96 0x15cc2ba85bf07de))) (q (q (w 0x208c0dd807d0aee 0x19743fd81550c92 0x235421c409f903e 0x12745ce897302d6) (w 0x2b0c0c387dd0f16 0x1a403288110abe 0x10440248b050e96 0x206c3e085770ad2)) (q (w 0x15d403e85bf018a 0x133426587ed0ae6 0xfbc2848507090e 0x1fec0aa809f0b7e) (w 0x15d4324865d1046 0x16f440f807d0ae6 0x15cc2ba83a10046 0x11d44b5402380fa)))) (q (q (q (w 0x1f619f89da8093 0x73204fc40f0a1d 0x40442240a18456 0x3bc33e40a7905a) (w 0xab419140c581da 0xbb417586ba830f 0x61e17c8186867f 0x253a1d0c3d70735)) (q (w 0x171c2a443bb81ca 0x8ac1178548877b 0x15ce13e89568ad3 0x2c7a2bac3ef0701) (w 0x3bc086457782ae 0x13c0e646db80ce 0x1dc61af874b808a 0xc723c5c4e917a9))) (q (q (w 0x41c18e47c18202 0xd6c22d47dd839a 0x10623f6c0c50cfa 0x1b841cd8341090e) (w 0x73402089468833 0x6e20d1c1a306b6 0xc340a680590476 0xc5a11dc15d001a)) (q (w 0x14a23fdc6c90572 0x1bbc19c8435134a 0x20b422d83d5091e 0x174c2b884170f82) (w 0x1fb433c86730ff6 0x68c06780d5082e 0x1f0458341a38a36 0x10c421a41a38346))))) (q (q (q (q (w 0x28c43ff44318672 0x1ae42e948079002 0x167235cc57103f6 0x6f44db8b8f07ae) (w 0x1c843968a2b172a 0x133c0fa481194a6 0x15b42cb86bb0736 0x28ac5ca81bd136e)) (q (w 0x1fb433c87211022 0x20464c082470496 0x10c406780d5064a 0x174a40dc4170a36) (w 0x1fec24f881f8916 0x208e3f686790e1a 0x15b402881bf136d 0xf5424f87050d8a))) (q (q (w 0x1e8c416845b091a 0xc9c13f882301da 0x10e419e8437076e 0x6fe4c0851b082e) (w 0x208e465835914b5 0x205211dc4e90475 0x544037488f85ca 0x255e1728774929f)) (q (w 0x12341ea8a211729 0x1e8c416845b0386 0xedc193881101da 0x105c21c833d086e) (w 0x1ae441186ee8f47 0x208e20b800f0ce6 0x1c263668709093d 0x15e20dfc1bf111d)))) (q (q (q (w 0x205c07680ef03ea 0x203c26184e9105a 0xf9c04583728af3 0x20524b5c3830162) (w 0x1fdc0b0857915fa 0x6fc12887a30e8e 0xcf421b83270932 0x127a0dfc4170872)) (q (w 0x115c062848d0e1a 0x10e41db832708b6 0x120a2bcc417086e 0x26961c28383081a) (w 0xd7a515c393093d 0x1c3452dc49f0726 0x43407780c50dd2 0x113c1ab89a500c6))) (q (q (w 0x10bc2ff85791587 0x10dc1db8327066e 0x14f420b8439067a 0x2dc422b41bf837e) (w 0x1445fd8507160b 0xedc4d187a30386 0x1ba43398111086e 0x3bc19380ed018a)) (q (w 0x10e419e81550216 0x255c0df87a3882e 0x2bee2748afa837f 0x206c13f81a3037d) (w 0x1d2c22d481b837e 0x1dc23a5c0c50cfa 0x105c416845b07aa 0x105c3a586e90f82)))))))) (q (q (q (q (q (q (q (w 0x143a58fc0cf01aa 0x130c0ae8b2b8012 0x1ecc22b8499081a 0x2c7c20b8329141e) (w 0xc34328864097ab 0x20a4600c59f09d2 0x302e1868b7a9813 0x302644782e51811)) (q (w 0x1ffc4008c0b0fed 0xe5435b81f51812 0x304e20b845706be 0x134460bcbfd0de9) (w 0x30244034c19867e 0x306435b48078046 0x1ae62b786b89813 0x130c35c8c09100d))) (q (q (w 0x3c374872d1826 0x105c33e86730cf2 0x92c06780d504fe 0x305c35b4c09848e) (w 0x171c3194c138e4e 0x1cb41cd8bfd0862 0x173c21886ca97fb 0x183c2cd82bf0e4a)) (q (w 0x1a7435e81150dea 0x201c2678a1717fa 0x43c26183d50626 0x3bc033882d08b6) (w 0x92c06784171812 0x2caa08acbd5048e 0x126420681670986 0x283c3d9873b08ae)))) (q (q (q (w 0x2f5412881150652 0x4560df881b082e 0x146c0d184311021 0x33c06a841716c6) (w 0xf3c24d86ee8347 0x141c22b83b30a0a 0x19fc28442bf882e 0xafc2648bfb173a)) (q (w 0x314339800f0d72 0x19fe0aa841701de 0x43c2648067179d 0x105c33f882d08b6) (w 0x4540d1832502aa 0x6fc06780d504fe 0xf545e7411592ae 0x1b020d1c0cf01aa))) (q (q (w 0x28440504115822a 0x141c30782ef020a 0x1e6c3c587a88143 0x6fe0da8bc6820b) (w 0x72c0e78225034d 0x1c141ea86c48d3b 0xedc246849f0af2 0x1cee20b84370872)) (q (w 0x42c403c0c51739 0x105c21b84ff0992 0x19f4033810c9023 0x13c0e5481b818a) (w 0x285e077806708b6 0x5a433084b9166d 0x1e845e687089657 0x18c44fe863696c7))))) (q (q (q (q (w 0x343d48b63173a 0x72c0cf81a10a8a 0xd6436b80210056 0xca407780ed01d6) (w 0x10dc21c83b708ae 0x27f641687a1082e 0xca407780ed0dad 0x2f1e1db845716c7)) (q (w 0xac0e5819f0ab1 0x17ec28f8bc70042 0x105c22b83570f3e 0x9dc4fe4bd58f3a) (w 0x105c21b843917aa 0x92c35b49fd905a 0x1a740e782250d56 0x2f1c010802b0396))) (q (q (w 0x1aae077842103ea 0x1abc37986e714b5 0x295434e81550d52 0x1bce5e380210056) (w 0x20a452dc2770019 0x1514189863717ab 0x29540e581cf033e 0xca436b80210056)) (q (w 0x27f417286f3076e 0x115c21b8439076e 0x3bc07680eb082e 0x27cc3e046f3905a) (w 0x3b4077867903ea 0x7bc178831493fb 0x7be5e2818503e2 0x72c0cf82e517a9)))) (q (q (q (w 0x1ae404e89fd03de 0x19e400786cf0d46 0x35408081030ce2 0x3ac08a827f0de6) (w 0xca441680ef01da 0x7be16b841708ae 0x3b40f8c3270dad 0x1c242688bd4862b)) (q (w 0x13fc07582e5103a 0xac0e58327033e 0xedc18a8a550042 0x45421c848d0db6) (w 0x1bce0f78417086e 0xe0a52dca5b0f51 0x23543fc8749081e 0x18c035806d09fe))) (q (q (w 0x434085835707aa 0xc9c1db86f308b6 0x10dc21c848d066e 0x1bce0f78115082e) (w 0x1c143398bfb093d 0x105c00786b90cda 0x9fc07780d5019e 0xbac18c466d890e)) (q (w 0x2743e0870593e6 0xe2c24e8bd589aa 0x4040f784870cda 0x105c00786b90e1e) (w 0x35406786710cf2 0x19b613f80ef0de6 0x2f525fec0ef0629 0x3c35c870f0202)))))) (q (q (q (q (q (w 0x9fc07786710cf2 0xe2c1c783b10a12 0x105c336843517fa 0x33c06a81ef022a) (w 0x1422336c6f30202 0x1c3e5ce84350762 0xc9619282d70cd9 0x1d2c33e8bc5142d)) (q (w 0x61450b466d8d4a 0x7cc35c86a1001e 0x183c2a28632801f 0x2f144f983130396) (w 0x18b418b41858d46 0x7343fd85430ba6 0xf5433c8bcf030a 0xc4c34f8c12830b))) (q (q (w 0x1dc41058247178a 0x43c0c2835b142e 0x19b4374845b07aa 0xcfc18c4185801e) (w 0x18b42a185d28c1f 0x1c1418d87dd0ff6 0x19c0838679179e 0x135404e8543830a)) (q (w 0x2c1c336800f0e2a 0x9fc08a80d5019e 0x105c192845b07aa 0x2e7437981ef090e) (w 0x7bc22d83d5001e 0x33c1928b070cda 0x9fc08a86f301aa 0xe3c20c46a3882e)))) (q (q (q (w 0xf542a1438f89aa 0x33c583800f08b6 0x3c1c7841701aa 0x19b438a845b07aa) (w 0x105c06a80cf160e 0x1bcc19281ef013a 0x28c2007c27f022a 0x130c3d3809d8046)) (q (w 0x3c0f784cb0f52 0x14241d8834083df 0x1b8400781ef02aa 0x33c1928b070cda) (w 0x9fc08a86f301aa 0x3e20b86a3086a 0x4560e58bc50399 0x1b5a007c2d7001d))) (q (q (w 0x3c4ab41ef876e 0xc9601086d6801f 0x4341ea802111a9 0x84088438f88b6) (w 0x10dc40884ff0833 0xe3a26ac4170872 0x10e41db882d091a 0x1dd22a1c417086e)) (q (w 0x1c3c1cd46a38f16 0x1bce44387788d4b 0x1b245e6854511cd 0x1c3e1cc81f513e6) (w 0x221c3b8c8630f21 0x174c13786f30e1e 0xe4c2458bcf0a36 0x3ac1948679093e))))) (q (q (q (q (w 0x10dc21c83b701de 0x115c194881b0e1a 0x2f1c41680ed082e 0x105c21b8439105a) (w 0x1e0c3c587908de7 0xa243bc470f8f1e 0x1aac2a286368fbb 0x115c18982890e1e)) (q (w 0x10e421b882d0fba 0x29540e581cf082e 0x1bcc19e80210056 0x2c5a355c4170872) (w 0x1e442ed85e1061a 0x1de43c189fd0ee2 0x1aac06b80d50f12 0xca441680eb056e))) (q (q (w 0x17fc007841708ae 0x1bce16f878e8d57 0x10e44168bc7110e 0x1bca3b8c417086e) (w 0x127a3b8c77101ae 0xa2437947dd8732 0x1dc406a84390056 0x1aae00784170d56)) (q (w 0x10e419387890e75 0x15ac39d4771882e 0x105c21c832716d2 0xc541c747718ee2) (w 0xc5619386db0f12 0x174a2bcc4550af1 0xc942b8856f04e6 0xc542bc810d0a86)))) (q (q (q (w 0xc9c24686db0ee2 0x105c21b8439076e 0x1c3a18ac00f0d56 0xc963c480c515b2) (w 0x10c4123851b1825 0x134419f83250f82 0x19cc38786d9099e 0x105c07781030cf2)) (q (w 0x35c3c4877b019e 0x15e6267870e864b 0x92c4f98c190e1d 0x1bac3f6874b0e4a) (w 0x1e243bd839b0d96 0x53c57e45798af2 0x19c128810f0e6e 0x10c428d81a3163e))) (q (q (w 0xc9422d83d50af2 0x130c20b878f0972 0x35c3c1877b019e 0xc9633c86c88347) (w 0x1e3a2bcc2db13ad 0x130c0d187791656 0x1cda0d1c0d70f06 0x1f0412886c995fa)) (q (w 0x1e0c3c784b902ba 0x61403686c88e97 0x1dec0d1870f02ba 0x1d2c3c1878f0972) (w 0x105c06b80cf0986 0x35c00786ab0ef2 0xc5406b86f3062a 0x13443844185801e))))))) (q (q (q (q (q (q (w 0xadc42f87910347 0x123400386f30f12 0x3ac21b83b70d56 0xac0e5819f021a) (w 0x3c20b80d50872 0xa240c2806b0bfe 0x61406a84390056 0x2845f24007882e)) (q (w 0x2dec3c840a18c62 0xf5c3bc82f90142 0x1b3c3d1878716e2 0x2f1c46586e9173a) (w 0x3bc07680c50ce2 0x20b43c484570652 0x1e3c24e849b0872 0x1de2050c417086e))) (q (q (w 0x29540aa818585be 0xafa050c78f0142 0x35433987890202 0xca407680ef0142) (w 0x286416841708ae 0x1a7218ac339126d 0x1aa446583cf16ca 0x314338856b173a)) (q (w 0x3b419e8b6902f2 0x115c194882d01de 0x10dc24e849b0872 0xa2234ec41701ae) (w 0x1b265b186ab8056 0x10dc21c849d0d3a 0x20b422b80a101ae 0x27e43c740a1882e)))) (q (q (q (w 0x17cc0aa877905f2 0x1fb40338787021e 0x2fec1cd8673018a 0x131426484c3082e) (w 0x33c06a84cb0f22 0x1dec050878909aa 0x142218ac417062a 0x193451a469d82aa)) (q (w 0x1a743bc878f0e97 0xe6c5ce84350762 0x35406783150cda 0x1dec3c4879109aa) (w 0x132c26484c3082e 0x1c00780a1098a 0x9bc15b8862862b 0x42c2e9874b01d6))) (q (q (w 0x15c42b7881d1042 0x35c21b84d509fe 0x130c265831515d6 0x3c20b80070142) (w 0x5fc14440078bfe 0x18dc24583a08143 0x31433c833f0c6a 0xedc06b833d0142)) (q (w 0x2d8a18ac0ef01da 0x1ddc18a86ab076e 0x1dbc3b0875f0d46 0x1d7406b84370872) (w 0x3c416841708ae 0xb7c3ba43a1800e 0x1da400383a10cdb 0x1144a743a1800e))))) (q (q (q (q (w 0x31422d810d0216 0x68c3bb46878d0e 0xedc3b787610d46 0x1da420b84370872) (w 0x1d7406b83a1091a 0xafa0d1c00f000e 0x246c31842bf82aa 0xe845bd87768743)) (q (w 0xf5c15f875f05f2 0x19cc4658b9d0eda 0x10e41db833d018a 0x10dc3ba84570936) (w 0x20b407780ed082e 0x1d7406b81a309aa 0x1c00787610ede 0x135441684570d92))) (q (q (w 0x10dc21c83b70346 0x1d743b0876f01ae 0x3e20b800f000e 0x68e2f985ad14d9) (w 0xdfa15fc651166d 0x13a446343a1881a 0x174a246c5f30b3e 0x122c5e6835f0a82)) (q (w 0x184455c46a38726 0x1dc61eb8c068d93 0xa7a3d1c1b70ab1 0x1bc62ea860b0de2) (w 0x73a0e0c01d0381 0xa22013c01d004e 0x18341cd47fb82ea 0x204631b863507ae)))) (q (q (q (w 0x18dc30683d70e11 0x22c030481b8c6a 0x253e1e78506926f 0x1f724abc78b1019) (w 0x8c55a47dd8722 0xc16011830493f3 0x28aa4fec5810a75 0x7bc21c438b8716)) (q (w 0x1b243ce41ef886e 0x156c3cf46c98f4e 0x9c44f94a2b8f52 0x14e64b3853894db) (w 0x14e255ac5810cba 0x175c5004b078b02 0x16044fe85330436 0x57459b4a018046))) (q (q (w 0x197432f879a962f 0x2cae51a8800963f 0x2002019c0330439 0x192c3cd421d8cc2) (w 0x8743d4464d8c9a 0x167c333421d8c9a 0x2b662678ad88c9b 0x2d8e2fb82fb0c7d)) (q (w 0x2002518ca311041 0x1e0a5b2c6490cba 0xcfc37a4b698cba 0x28c60118a308deb) (w 0x1e425e2c5dd0a65 0x8c17a4bc7946e 0x81e011820685eb 0x1472179c02305e5)))))) (q (q (q (q (q (w 0x8c344451d8046 0x164e01185928d13 0xb3a46fc02311bd 0x8c16542cf8046) (w 0x23ce01188f28597 0x222247fc02311fd 0x8c4e748898046 0x233e01188ce939f)) (q (w 0x26ca183c023060d 0x8c00949b38046 0x5601180148027 0x27fa00bc023002d) (w 0x8c52349ff8046 0x2afe0118abe948f 0x98a164c0230591 0x8c4bb42638046))) (q (q (w 0x23ee01188fa92ef 0x23f2487c023121d 0x8c5b748fd8046 0x28f60118a3c96df) (w 0x210212fc02304bd 0x8c31448418046 0x2c8e0118b228c53 0x2ffa5e9c02317a5)) (q (w 0x8c4744bd58046 0x8e01187b891d3 0x20023dcc66911fd 0x4c39948ff9426) (w 0x2ff607c829a97cb 0x23fe3c188ff0f35 0x6d412e85a31321 0x2ffe00b871c9323)))) (q (q (q (w 0x302620083f513e9 0x4c00b80150e5d 0x1e0dd80069827 0x33c19c87ed0735) (w 0x2ac421b8435141e 0x284c3cf4c17882e 0x265e13b89969427 0x28aa4f4c15b13d1)) (q (w 0xd5c509899712be 0xce41cd80c508b6 0x45c5588435182e 0x13242618007082e) (w 0x265e414800f098a 0x2f041ea83d910a5 0x105c21a8a0f0672 0xb5c4af8a5a87b3))) (q (q (w 0x28ae00380eb1426 0x218226bc2f909ad 0x116a60cc277061a 0xce45e083d51456) (w 0x105c1ec8117086a 0x7dc0d241178986 0xd6c33c83250d5e 0xf6628d88530a92)) (q (w 0x7dc11689590649 0x1fb439683d90b3a 0x174c55884370172 0x7de28d8007082e) (w 0x7da0c3c267030d 0x195426b41f784fe 0x257c1548c1887b3 0x9fc47f8a1307b2))))) (q (q (q (q (w 0xe4c1cb848f03ee 0x45e2618007022e 0x1ea40fbc1630f71 0x265c00781171002) (w 0xe4e32988a4822f 0xe4a1cbc35708b5 0x13521c9c15b055a 0xbe41c943d98f96)) (q (w 0x35c1ec4393801e 0xe4e08b83930ef2 0x1e0c156865511f9 0x3c20b843701ae) (w 0xe4e1c981170986 0x1e421ecc8ef0ef1 0xf641c9848f91de 0xbd208bc417022e))) (q (q (w 0x25fa16ac32305aa 0x194c0ad82d504aa 0x956414800f0566 0x194c32085a70595) (w 0x123c26182b38602 0x2f9212ac255082e 0x2d5a16ac017002a 0x62c5ac43238316)) (q (w 0x1d7c06582bc8727 0x1e7420b83d9000e 0x105c21b811704aa 0x95618289d6822f) (w 0x1d2c08b44d78bee 0xb6424746558986 0x195608b84170caa 0x1ee600980170e0d)))) (q (q (q (w 0xb344e7825f1131 0x105c17283d884bf 0xc1a08bc1170caa 0xc3c57a42cd9546) (w 0xf660258b2e860f 0x116a32ac07f0079 0x314087867d008a 0x226620b8155019e)) (q (w 0x283c26284c90736 0x229620b84350052 0x10d445283b10d39 0x3a34ec845082e) (w 0x1e41c148a58552 0x4c00a8bfe91fb 0x256606b878e91ff 0xb3a4bfc0d70f05))) (q (q (w 0x17dc186829d0352 0x1c3ba899784ee 0x1e3a4ebc8a51052 0x275e20b89d711de) (w 0x275a507c65d0a25 0x19245004a1385ca 0x192c2618b169403 0x1e12515c97f0972)) (q (w 0x1a745154af581ae 0x45c5098437091e 0x226208bc9d7082e 0x265c007448f81aa) (w 0xafa44cc8a50d3b 0xafe24c84c302ba 0x13524cbc26903d5 0x28dc3c749d7891e)))))))))) (w 0x44cc8990986 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(3,544992735355641897),(4,14563614787),(5,141304223744064),(6,140199679279254),(7,756671264831758421),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(17,9408695262687685582998),(19,468400752277233669),(25,98967322140813),(28,896324638145159302),(35,572024229395554336),(36,1013430876867526816),(37,468430992672219143),(40,58830852235300),(43,8818579613909079687364),(62,27808467073959402814881796),(64,25389877416324768745963524),(75,67102983767830900373586054),(78,140204712902837),(79,8302034753247350358161),(80,55528894341140),(81,16711852216),(83,423388948346871841),(86,7674638251220450508936),(89,923334691372802184),(93,3431436709216217350150),(96,120960709206164),(98,1842020080779714564),(109,108312969494662),(112,7969952822025031950483),(130,1139516267297505344),(138,722988418703555085364703068164),(139,311997463817137342027762688085),(141,999903583431557270),(143,1126021967399051411),(154,1040450275608494216),(157,1004423673317326988),(181,15089819494550180372486),(182,4021809092317285990449),(183,1153045214430666912),(184,15302303844),(193,10773132750418941878276),(194,139100301033524),(195,140750441750688),(204,557139516457641665558668968084),(209,1153061709319823535),(210,1324083581899038726),(211,1324114368627269638),(213,1108012515215138985),(217,981901280825409620),(223,15503769775),(224,468396903785209861),(236,1328598175166021636),(247,247613700556306142509884555268),(248,3689691126247949647876),(250,69825297129531),(251,15101075637),(254,4649056922773817245740),(256,17282053276055626889155740301824933892),(257,55528894382121),(258,572010485164728400),(259,12483674284),(263,13429698115553714602052),(268,140753461969069),(270,1157564200911634496),(282,68009752131199995640807559),(285,9408875429213171417238),(287,1035950524204638342),(294,1108003718585270438),(297,17248010304),(298,1153061708849987756),(299,7674633757517434462344),(303,9445872482560236658848),(305,140203236270257),(310,5704810549),(314,1751932144374407186),(316,14429888659),(329,1121523314164293729),(330,141303956013140),(331,1121527164602867925),(333,104465954029718),(337,46732801212438),(345,17114579137),(349,4021732513529488326700),(350,125906229469332),(351,140202832814173),(356,1148524020201070752),(357,1581230),(358,9445881521099733975212),(359,1482926),(362,981897982156111924),(377,12953575596),(378,140200686117036),(383,69825297276990),(386,17114325164),(387,140754602934447),(394,11601851323299260587757382152198328815997503840279),(400,8707894651362471149736),(401,125909249401001),(402,19949416080169151068422148),(407,108311694327940),(408,109411205955716),(409,116008275722372),(410,124804368744580),(415,14905541226988472623148),(416,1459221259950268420),(426,752167665607172197),(430,1468220762757849094),(431,1468229558850871302),(439,999917878962151559),(441,1035945575865442438),(443,136905708183736),(453,191321466445903),(454,1026940575633997924),(455,144296340851476987808024374821576117501972),(457,125907236135081),(459,109407246106646),(461,15053020595190753755202),(463,112709740839044),(464,123709555261636),(465,113809252466820),(467,8707894634869595381927),(468,120406322233476),(469,55528894382085),(470,224307217989731),(473,53332622811168),(477,1031445275444158597),(478,554003234286264358),(479,9445872495206566863053),(481,130857387614374),(492,88859885128367218314510359),(493,118210252128422),(494,9445804942310728138925),(524,37935298805765),(528,8523702366),(536,3837377684775725842509),(562,999917878962077846),(565,123709488226454),(567,1139534415213011140),(582,1153061709319823585),(583,123616244115806034021851157),(618,32040113316027771843526676),(619,140754602934444),(636,572024229798355023),(654,1040435979876663446),(656,15436906723),(659,1148555359436914878),(661,1067410293070250020),(668,633901773380099974108660801556),(673,32040223960462316294815764),(680,74960485221613660066332822),(681,131404995559591),(685,140203236311206),(692,468430992672546863),(697,115458788458643),(698,972886384317628497),(699,436884902143926289),(700,9445881518899099869374),(702,200118431940684),(703,13429698115552707969092),(713,9445868003702573760684),(717,1648378493358686254),(718,1648386740299874350),(728,1144045712428351662),(770,1148557009912266936),(772,9408979019154983493822),(775,14905541226988472467488),(782,1144052860663316666),(788,12148154513),(800,1153061708313116862),(801,113260906021007),(806,1153061709118496958),(810,7231862348606625349765),(819,9445881521099197178046),(822,12953387048),(823,46732801212424),(824,1769950938648330244),(825,1787965337157812228),(826,3726656680787848798228),(827,32038895664264827462058000),(828,1823994134176776196),(829,3318039),(830,1842008532686258180),(831,141574248110166344176815864337631686049796),(832,19948751844240868136501252),(834,3318025),(835,1012661249297580984452618813444),(836,1107986675550830740),(837,25389877416323669033009156),(838,468429889805295621),(839,12818325536),(840,544992186538844167),(842,262470492037476332793191841836),(843,1108016365720871127),(844,140203236565207),(846,77075810217469794990088277),(847,3252517),(848,3285285),(849,6612379995671306050116424070217734),(850,8275485590897981956027835883208736),(851,127008023158934),(853,37936708091909),(854,3285287),(856,3350823),(857,1769972931565568044),(858,1787960941393371154),(859,1783483730447679532),(860,1801498680323637266),(861,1819512527466643500),(862,1842030525603495980),(863,968380035508904086),(864,1482816),(865,990909030104334517),(866,14352044320389790793794),(867,1769946542883889170),(868,9445881504603434680384),(869,14499618272979467206722),(870,14794766178158820032578),(873,3350847),(874,1107989973884518423),(875,30225949706249592599789572),(876,3837377666631099293704),(877,47831507435527),(878,981897982156210240),(879,3318085),(882,3252551),(883,3318087),(885,14942340130748496445506),(886,14499546213186808733714),(887,14610298737421724516418),(888,9261094285200233324638),(889,12953485364),(890,122106193749526506361020460),(894,3285329),(895,53330676531248),(896,3318109),(897,80273342496875),(898,122106193731489566789279776),(899,756685010740740136),(900,32040076413534073967444034),(901,1026900988382969956),(903,98964503003188),(905,954843394345042004),(907,864771401797632064),(910,138548264091780),(913,1143994578694602878),(916,963850593599782998),(919,1035908187637710950),(920,1008886589873487968),(921,810728206269186100),(925,262472306053444603284876853252),(926,54429382639636),(933,140204712902849),(937,1153045214430666945),(938,1745043),(939,9445881522749001441487),(940,4685909891720273322016),(941,932341890627543180),(945,3984965149811403989012),(952,274854729019115365490154291206),(958,9408979012007151444116),(965,17114833121),(970,262463237560086321246666539012),(977,1108012517094375559),(982,468429891147571241),(984,1117012568181407864),(986,127008761233577),(988,8043708269822064246824),(990,131404458352762),(992,35737349316629),(993,959366238378991749),(994,828761848581095557),(996,1116972980930379896),(998,7785354754355667026052),(1000,9445746397716005191887),(1006,191322204667997),(1014,123616465476733269268643844),(1021,29140078370836),(1027,2150175606465433851069546549665796),(1032,1010197459362776192571587182654),(1037,2576128491969778721973088668893246),(1039,441403896880578610),(1041,1159778962943632410663611667451112498042814468),(1045,1107989974287294614),(1046,51682885672982),(1047,1148541614803321039),(1048,5704687666),(1049,1148536666665402575),(1050,130857387319462),(1051,1153061708313116883),(1052,1013432525396541492),(1053,51682885394454),(1054,9076811516241478590614),(1055,1130524467246309524),(1056,1153060608667345065),(1057,1153061709319864540),(1058,50583374045204),(1059,9408852906269715611798),(1060,972894631594459269),(1061,130304208306228),(1062,130306355789908),(1063,1139547610292125880),(1064,138549270413376),(1065,495453140528439366),(1066,977380083239649332),(1067,1148553160883421371),(1068,1153045214564942040),(1069,1148557009912512728),(1070,7932847631706153353351),(1071,140200081932438),(1072,1040435979876712614),(1073,140200082030742),(1074,139103590695108),(1075,139103590695125),(1076,968378385838784662),(1077,7084378484500895105047),(1078,1040450275608510614),(1079,572017632124526614),(1080,1139529467276443853),(1081,140200082055318),(1082,122060287959175),(1083,8412724170455587283040),(1084,990910679573176468),(1085,140203773083820),(1086,968375086901174407),(1087,118210855846020),(1088,1148522370933604502),(1089,544758000333760900843413717028),(1090,1139529467276443796),(1091,55528894308372),(1092,105015844151461),(1093,118761685926023),(1094,118761551667347),(1095,15436521574),(1096,130857387475110),(1097,855785096015585430),(1098,47834460618772),(1099,69825498669118),(1100,77073485580925041487028276),(1101,77380587521269540660576461),(1102,46733808001044),(1103,1144045712428294318),(1104,1153052360450875589),(1105,828757450534715528),(1106,6826110525332521672789),(1107,1153060606787821737),(1108,572008835561537558),(1109,968375086901149846),(1110,9076816019291618558130),(1111,118761551667348),(1112,7969876198701979140116),(1113,125909249728676),(1114,9076816018191502762162),(1115,9999654948),(1116,118761014722696),(1117,118761551667336),(1118,5570469908),(1119,572010484829143110),(1120,139104932790487),(1121,21103746043025664075431042373938323519),(1122,17114800344),(1123,9445881522749001547998),(1124,1153052360450629799),(1125,144296839291692997547935750815164783443972),(1126,140754603163873),(1127,16980025518),(1128,88515048620080),(1129,3837377684775725506565),(1130,262473514794756239832709087236),(1131,101167217803412),(1132,572010484829167686),(1133,16980336855),(1134,1139536614974398660),(1135,2072750),(1136,3837386693623106936873),(1137,572010485164728352),(1138,8707894651356564856914),(1139,3837377660034230853670),(1140,9408965512754617893036),(1141,896286151345365074),(1142,53332622934081),(1143,50583239802933),(1144,140754200223957),(1145,9445868003702574022860),(1146,140204578291884),(1147,29139205685253),(1148,1108005919353659542),(1149,140750441873568),(1150,936857587298934929),(1151,138553096519884),(1152,10133700616),(1153,114905475416096),(1154,127008023109777),(1155,53330676187144),(1156,22542136033297),(1157,1144051206965936180),(1158,9076816018191838306482),(1159,981902929958592644),(1160,10133700628),(1161,990909030103941189),(1162,121501739794500),(1163,105011884277870),(1164,136901345706132),(1165,8254824468),(1166,10805649428),(1167,35736879628305),(1168,17249017982),(1169,1126021967399051474),(1170,140202498285778),(1171,139103590695076),(1172,382843355278901268),(1173,936845489248239752),(1174,46732801359908),(1175,1139536614974136484),(1176,108307600261140),(1177,139104933036216),(1178,69825297104947),(1179,7305658333200229924999),(1180,572010484829044787),(1181,50583374045237),(1182,74356280566222827522080855),(1183,1148548762367180998),(1184,1107983376008601623),(1185,9408965512754617868478),(1186,9999482902),(1187,47834460635158),(1188,9445881522749001547966),(1189,1121513967375269952),(1190,7674624745369370738828),(1191,436900846203625504),(1192,130857723101233),(1193,9371909852130196578344),(1194,1126035161941188755),(1195,1139536065150828644),(1196,138550545391637),(1197,14295416979),(1198,17181909173),(1199,1040437078246555688),(1200,140754200477909),(1201,140200686035094),(1202,55531041890345),(1203,11073396756),(1204,140754200477921),(1205,569517103277352646072343863432),(1206,990910679572062229),(1207,972895731307806868),(1208,486445941139071012),(1209,262468981064678267941168398340),(1210,140753461944496),(1211,139101174431904),(1212,7674638264415596716168),(1213,1040455223679320279),(1214,118761685827731),(1215,1008905279020638229),(1216,4464575992130506661895),(1217,314470321470415540720478142508),(1218,123709555245192),(1219,16711950520),(1220,9445746396616225038496),(1221,9445872500154570481824),(1222,9445746394417134690464),(1223,69822476674246443893792855),(1224,15503581329),(1225,1107989974287269911),(1226,127005942497455),(1227,828755251309977736),(1228,9076811516241478566038),(1229,9445881518900173889726),(1230,1031445275242807444),(1231,1153061709118496990),(1232,9408852906269715513494),(1233,6510092336),(1234,9150548947441716592776),(1235,743151119899574340),(1236,8191210148874247389329),(1237,936845490254913671),(1238,140753327890608),(1239,1031425481885761669),(1240,1108016912322150575),(1241,1153061709319438517),(1242,1107986675551035542),(1243,495453140528439334),(1244,1040435979876737174),(1245,828761849185280148),(1246,101165136601127),(1247,141302345236544),(1248,468430992873930790),(1249,46733808017428),(1250,1071978770998018193),(1251,468430992873914404),(1252,123709555261576),(1253,9335065929974743187604),(1254,15369781453),(1255,16980123822),(1256,9445881518900173586611),(1257,1108016365720871110),(1258,1040455223477338247),(1259,1012666992248757092639327141953),(1260,9445881522749001416894),(1261,3173137230899041058820),(1262,10805764116),(1263,572010485097603104),(1264,1153061709319692478),(1265,9445881522747390746814),(1266,140204712845505),(1267,33551602663459632861003820),(1268,10805051408),(1269,1026917481862799460),(1270,9076811516241478312086),(1271,1117015317564457080),(1272,1139547059596730488),(1273,14905446628855839596585),(1274,1144034165945630846),(1275,936845490254913669),(1276,1153061709319880876),(1277,121501739794452),(1278,139103590449316),(1279,8043699247229109936261),(1280,1148557008570138820),(1281,571992890025566240),(1282,9371914346387263750270),(1283,135255434215599),(1284,9150521906049252991096),(1285,1117010915222388856),(1286,69827176046639),(1287,9335065933273747816608),(1288,69825296998447),(1290,4021795574921199894572),(1291,3837314625581896466439),(1292,9999482888),(1293,981902380337037398),(1294,1153061709319749847),(1295,55528894382125),(1296,4021795574921199894577),(1297,9408947493957323702462),(1298,3984965149810598518789),(1299,32039854998555396720312336),(1300,1824002384541089808),(1302,3099395315889445421062),(1303,1108007568553975958),(1304,1139532763663155307),(1305,1148557009711120606),(1306,140754603188446),(1307,17114833118),(1308,32039965719555534293139522),(1309,21103644601263457654040081686669410348),(1310,9445872513898734149806),(1311,16644481144),(1312,1148557008100319422),(1313,32038858743756181790359570),(1314,139104261415079),(1315,1148553159809441964),(1316,118781463224089148897263634),(1317,1819515279198765102),(1318,138552894742660),(1319,131400163344478),(1320,1153039714992767040),(1321,468430992873758767),(1322,46731995906053),(1323,486445941273698340),(1324,262473817100029646078455365636),(1325,7084364967106554347584),(1326,3837386691975785865248),(1327,136354073288824),(1328,1459212464192790532),(1329,138553432137854),(1330,1153061707843240112),(1331,486445941273698372),(1332,7674638256168252850309),(1333,184724061036560),(1334,122105418783584289330438185),(1335,140204712845487),(1336,17247526976),(1337,468429892825489444),(1338,113809185407112),(1339,2150165702038093121384051967574020),(1340,53332488609824),(1341,140754602811568),(1342,122408425186410819356295234),(1343,119688342092277903713206338),(1344,135255434059942),(1345,121502545084448),(1346,9076820523440733208726),(1347,1121517267924459668),(1348,1004420928095387712),(1349,140202162454706),(1350,74357461301979076122427542),(1351,1107989974287294630),(1352,7674633752568625479820),(1353,972891882479747205),(1354,1108004270019068111),(1355,31435871794158843363450912),(1356,118761216065669),(1357,8412688191693260423366),(1358,140202162454709),(1359,1153061709319676109),(1360,936844940499099788),(1361,1153061709118619823),(1362,16980582581),(1363,1468220762757849127),(1364,792726454291169289),(1365,1765480330611507246),(1366,4362444817),(1367,1148538315999994054),(1368,55531511914501),(1369,1153045214162182304),(1370,76473007712841929865994260),(1371,1139548160517742812),(1372,1153060609606852828),(1373,1153060608197492955),(1374,1153047412648550576),(1375,1148557009710751934),(1376,855785096015429767),(1377,2765580996633101165590055642176848905862545412),(1378,1157564203729944616),(1379,7305793433489248075808),(1380,990912328840544404),(1381,125909249466541),(1382,140754200355000),(1383,1121527164602957921),(1384,129757876101284),(1385,140204444663992),(1386,6457112614906776092808),(1387,92369111253032),(1388,123315119551120691188826178),(1389,74357424264358696855126184),(1390,2211040168855196347782115659120706),(1391,1121523315238371524),(1392,125908847091925),(1393,16711868600),(1394,1031448024491663570),(1395,140752589611168),(1396,46734747664437),(1397,5704802357),(1398,1062975421308895400),(1399,15101255873),(1400,9224480049372071608498),(1401,990910679573217413),(1402,1026919677798555669),(1403,1153045214564942039),(1404,120960776315013),(1405,1148541614802862225),(1406,9335065933273747423377),(1407,1108016365720846543),(1408,544991084745760809),(1409,69825498636355),(1410,98531217857769513719308294),(1411,77380587539282838314983444),(1412,1153061707440578750),(1413,8449559153044570308740),(1414,9335174023513095176360),(1415,1031443076219551892),(1416,1153061708313141438),(1417,140754602811582),(1418,76472970819351034742751408),(1419,140752589668572),(1420,14227628085),(1421,1121518367436087446),(1422,140754200355032),(1423,141304223498304),(1424,1121518367436087431),(1425,123709689569415),(1426,16711950551),(1427,1062975421308936373),(1428,9445746396616225063007),(1429,9445872499605216673888),(1430,139102651064525),(1431,88859885128367218314510342),(1432,118761148940424),(1433,15101255815),(1434,8302034753247350726816),(1435,1153045214564941984),(1436,1153051260939149481),(1437,1153051260939018415),(1438,22542136016913),(1439,8117540287063796219912),(1440,1031445275444158612),(1441,990910679572709523),(1442,9445804952206936891567),(1443,8302025743848535875744),(1444,1013431976446263501),(1445,9224385468831423414426),(1446,17114800341),(1447,129757876101316),(1448,125908511531215),(1449,1153051260871901359),(1450,9076798003793396162710),(1453,968378385436033174),(1454,127008962560169),(1455,140204712960220),(1456,1648386740299874343),(1457,1153061709118423233),(1458,141304223744096),(1459,7859069662060277170216),(1460,1157564204535513140),(1461,1040432680939102358),(1462,1108010315252285590),(1463,16980107445),(1464,1468229559052197894),(1465,572010484829167638),(1466,101166815166614),(1467,101166815191190),(1468,125908511531156),(1469,140204712976574),(1470,1107989974488645798),(1471,16711876777),(1472,9445746396616225054880),(1473,572011034853392434),(1474,1567303803656110161),(1475,572010485164728385),(1476,1153060607928934576),(1477,1139534415213011092),(1478,99517144924293),(1479,544992186539229222),(1480,544996034964398118),(1481,130855843766437),(1482,544994935452770340),(1483,35738288988177),(1484,1035953266741813289),(1485,1116968032187777040),(1486,123314344747336099095494722),(1487,4464575992129231691817),(1488,454892702778163205),(1489,468430988847120391),(1490,9408979023553500029150),(1491,17181909161),(1492,1153051260938985617),(1493,1153060606787821713),(1494,77380587633867219133939732),(1495,9445746396616224669841),(1496,1148555359101272242),(1497,1148557008368713906),(1498,77380661434359820010135652),(1499,1153045214564942037),(1500,1324083581899038729),(1501,3099395315890183536646),(1502,51682885648403),(1503,9371702663459204046949),(1505,8117526774614909821076),(1506,138004548853956),(1507,1139532763596046388),(1508,981897982155816976),(1509,1153045214564819104),(1510,69826371084375),(1511,30830486412040401280090116),(1512,5704736821),(1513,1013429776952729733),(1514,1121500772364001430),(1515,1022438075987951764),(1516,16980582569),(1517,262471399174598938578800705602),(1518,262463237744553761983627837444),(1519,17614096561584327188230061121174118446),(1520,8412679160296561352741),(1521,32038674249289998237229062),(1523,16711868585),(1524,436899197473169440),(1525,1008926177124515936),(1526,140754468847821),(1527,9076798002144061571219),(1528,122060287959187),(1529,1153060608197394608),(1530,454892702778335252),(1531,828759099802173573),(1532,1153060608667254963),(1533,119687567288493311217205314),(1534,104465954029703),(1536,17114652897),(1537,436895897461628950),(1538,215426957340324857445020123140),(1539,262474119257666047147430658054),(1540,1144038015041675390),(1541,17114833127),(1542,46732801130504),(1543,1107989974287269927),(1544,122060287959238),(1545,1035947774888738918),(1546,108862792409223),(1547,262474421895012378518772949070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751197,get4 s2751197 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751197 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81a509c065021d 0x1352515c25904c2 0x226644c8aeb01ae 0x1ffc26186491655) (w 0xafe08b82bf1132 0x22661848303040d 0x146c5974b2b85c2 0x20a416c879096af)) (q (w 0x5a412f4b598f52 0x5a25e0c2ad02d3 0x35c26a8801043a 0x1ddc3d482ad16b2) (w 0xafc41487cf000e 0x13244eb8b9c82d3 0x13561728828843b 0x2ad440649d7857e))) (q (q (w 0x20a424c873b067a 0x45c3e7821d1002 0x35c21c8337057e 0x5a44eb8791082e) (w 0x29c2824117857e 0x5a63798778814f 0xab43bc421d8d3a 0x876007821d114a)) (q (w 0x123c06284190871 0xf3c5ce42bf882e 0x554247c2bf0a0e 0x87441684570652) (w 0x29e08b8417014e 0x8e17c82db0045 0x24b43cf802b1195 0x21ac42f826f035e)))) (q (q (q (w 0x3bc57584390046 0x105c06b882d01d6 0x24ec24e849b001e 0x15d2011c117014e) (w 0x876088850700c6 0x1e408881530e71 0xd5c156838500c6 0x35c21c8457066e)) (q (w 0x3c08b84170046 0x10bc2ff844f0906 0x23ba011c0a709f6 0x2bac22b8155091e) (w 0x105c0538023105a 0x12b436e4023822e 0x123e2c48842814f 0x15d627784f70db9))) (q (q (w 0x21ca34ec2190609 0x1bce08b882d01d6 0x126432884e9162d 0x8c379870e8e77) (w 0x21ae20788fc8de7 0x8c37988a50e1d 0x13bc27b8bea8de7 0x21ce20685c28e1f)) (q (w 0xab4431826f0509 0x275e00387690f36 0x1e408881510e85 0x10e419b838500c6) (w 0x1fdc5ae87f4956b 0xd5c55a89d6962f 0x25fc41680eb08ae 0x105c227842f0906))))) (q (q (q (q (w 0x1bcc13f81170bfe 0x8e01180070ed2 0x35c20b873b086d 0x16f2011c6f30046) (w 0x267a379c59f04c2 0x543dc473b89d2 0x8c16f88288f73 0x1ed24ebc0230f52)) (q (w 0x2d665b58ab58bca 0x55428282bf1739 0x8c26a8790857f 0x120c0aa821c89ab) (w 0x17fc227842f1002 0x10e419b845706ae 0xc5a5f2c41701ae 0x28435d8a530ad2))) (q (q (w 0x9c42e781ef0cf2 0x3bc07680d7050a 0x8c26a87cf105a 0x294e08b841713ae) (w 0x4440a888fd0ea1 0x302452983370042 0xedc1ab8709090a 0x1c3bb843909f6)) (q (w 0x2f9422b835901ae 0x135420b88ef0f9e 0x23f608b802313ae 0x2d74406833d1585) (w 0x2f9427d88fd102e 0x23bc21c83b7066e 0x115c1ab84d501ae 0x45c2ff8417085e)))) (q (q (q (w 0x8c3e780070eee 0x9dc5b5402393ae 0x3141e7839a822f 0x35428389df0766) (w 0x135619484cb0202 0x1cba0b4c6c102d1 0x6b45fe46c18f6a 0x23f651581ea8e5f)) (q (w 0x16f2330c6611781 0x3e439849d79096 0xcf43434a5381e6 0x2f0600384170866) (w 0x2f9606780d50cf9 0x1b021c7cbc1071d 0x45c44746c1866a 0xfc36080f31783))) (q (q (w 0x105c5f287ed0d83 0xd7a5ffc7c5019e 0xe6c218851b0d82 0x5c406a8bff0dd2) (w 0x134426784170f8a 0x22941ab83290046 0xe3c1cd435f857a 0x133c21c8845076e)) (q (w 0x8c22d832909a2 0x82c18e438f882e 0xe3c1af800e8d83 0xd7e0b4841708b6) (w 0xc621c7c3b70e11 0x5c444788530c5e 0xe3a5ffc4550202 0x2ffc4228439064e)))))) (q (q (q (q (q (w 0x3ac45282bd022e 0x3c0b4841706be 0x8c26884cf0996 0xedc265870886bf) (w 0x1344267884517ff 0x105c0658439064e 0x78a1afc35f0046 0x166a0f1c8cf0466)) (q (w 0x6944db4c09845e 0x14a260cc2ed0c56 0x1f0428d86a302da 0xc940b886e906b2) (w 0x45c06a8be5111e 0xca407581f5057a 0x32c21a8457009a 0x20b420b8439016e))) (q (q (w 0x10c628d843082db 0x8c00788a502d9 0x305a0b6c16906be 0x5c41ac851b1706) (w 0x3ac20b82bd1782 0x306424841718196 0x10cc45281708923 0x8c416841708ae)) (q (w 0x3c05b8029064a 0x115c026832903ea 0x8c0b4882d082e 0x8420b8c35f02da) (w 0x9d4521871b0afa 0x18345e685410ba6 0x206c38482ed0626 0x945e083590222)))) (q (q (q (w 0x105c010833d0056 0x961db832903ea 0x1ba438686a3093d 0xca40fa867d064a) (w 0x84620b8457009a 0x105c22b8025001d 0x21141db821101d6 0x5a41af882d02e2)) (q (w 0x3b4452816d0046 0x7ba012c35f105a 0x241a13ac4170cfe 0x9407682750042) (w 0x134194816d02e2 0xd7c416841708ae 0x2da459b402582d2 0x21ac39b416d8f06))) (q (q (w 0x12e40ae816c82e3 0x8c26587830986 0x5b213ac0250f1e 0x232c0b6c3af1072) (w 0x5741c58bcf0d46 0x1e0c19286e90e1a 0x1e3c26a80d517ca 0x10e421a80b70932)) (q (w 0x1340fa80250ef6 0x9d4416841708ae 0x5c2189c02302d2 0x844010811102a2) (w 0x115c19b83570f06 0x10cc076875d082e 0x5544a74171876e 0x84620b8457057e))))) (q (q (q (q (w 0x1aa45e784910735 0x2ad415242bf8ce2 0xd643c385fb035e 0xce440882e9057e) (w 0x44c5f2835701d6 0x13401486730d36 0x1dec1088171086e 0x1c189875d08ae)) (q (w 0x20b401280ed082e 0x8c0b4827503ea 0x44c0b683408227 0x2f9425c815d0dc2) (w 0x1e0c0b884370052 0x134189878f0422 0x105c13a882d08ae 0x943bd802302d2))) (q (q (w 0x105c5744025800e 0x9ec47e4113804a 0x6bc5ac8b6b06f2 0x19741fd851282d3) (w 0x5c633488fa82db 0x46e44c811b040d 0x5c2108c669137d 0x133c5ff417182ba)) (q (w 0x44c193802309a2 0x9d620b802511de 0xafe55c85811789 0x3b4189c6ab03dd) (w 0x10cc1938417062a 0x940118315809a 0x9d4416841708ae 0x2e2411b8bec86bf)))) (q (q (q (w 0x139c36e849191be 0x8440ae8b3709ba 0x84447d45298f4e 0x126429482ad02ba) (w 0x792108c11306be 0x1fda0cecbf7033a 0x25dc5ac814f0a0e 0x105c18a845686bf)) (q (w 0x224c4e74315905a 0x1ffc3cd82ad05f2 0xf3c1af452981d6 0xd5c603879f102a) (w 0x54c03c873886bf 0x113c217821d134a 0x115c1ab83370bfe 0x15a4177421d882e))) (q (q (w 0x24b42e78271126a 0x2e7436988cb0056 0xc9c5ac835f06b2 0x14a424d804d01d6) (w 0x20b420b845706ae 0xedc1088023062a 0xab401282750226 0x113c2418433043a)) (q (w 0xc54294842f0bfe 0x844012882d0226 0x9449d802304ea 0x45c407400f801e) (w 0x694381854901e6 0x1ae419286ad0036 0x15bc2b681f903f6 0x8e3c4876f0f7e))))))) (q (q (q (q (q (q (w 0x2d438180e30f89 0x20145ae880e804b 0x116c028835706b6 0x1a8400080ef0306) (w 0x1dbc0f986b90046 0x18cc174872f004a 0x15b42b884170ba6 0x2294003876f0ade)) (q (w 0x203a011c00f0f12 0x15b40cf81af0a92 0xc3414e40258ade 0x1c3b780250227) (w 0x9dc01188210bee 0x8e0078789114a 0x20b407580250541 0x60e003800f0ede))) (q (q (w 0x7620f9c0d70045 0xd6c0868bb90042 0x203c07585470a92 0x18cc17488610536) (w 0x7e42b8878b1042 0x943df856f0ada 0x17dc08941d98ede 0x1fe2089c4cb1042)) (q (w 0x7cc21c811303b2 0x1dbc012881d04e6 0x15c42e9826f000e 0x3c20b80230ade) (w 0x60c2fb88208227 0x9bc2b681130c62 0x15bc20b85710ba6 0x1c343ee4113801e)))) (q (q (q (w 0x1efc08680210d0e 0x151c2fd880e8307 0x60c0758455054a 0x1e2c410863305d2) (w 0x94137856d0ff2 0x207406b843911de 0x174c08982ad0f42 0x1c3b7856f082e)) (q (w 0x44e00785710046 0x208408580eb0019 0x9bc08984cb09fe 0x35c3b788ef004a) (w 0x105c2b885d3000e 0x8e00780230ade 0x18c4075800d1041 0x9bc0128023105a))) (q (q (w 0x15b42b884170ba6 0x1c007876f0ade 0x3e407987c8800f 0x1e345ec878e801f) (w 0x20b426a84568047 0x1c51f4113882e 0x76614781e28307 0xb3c0d48b2b0539)) (q (w 0x60e0c185f104ee 0x181a0f1c4991089 0x8a0b4c5f102d2 0x2e9a011c183000e) (w 0x62c49741838cca 0xac4154878c83e7 0x265a011c0070046 0x544087421180f2))))) (q (q (q (q (w 0x9d62d18556843b 0x1ec218ac65d175d 0x139c0b6435f89ce 0x135627787b08867) (w 0x2b4a27fc65d1571 0xcf421c45298bd6 0x38c06e871c8afb 0x15f62be88ca8cff)) (q (w 0x105c5f484cb093a 0x12dc00b468782aa 0x16bc322469b894e 0xd6426884568d43) (w 0x16ac2f98ba48d47 0x160c1a2853a8d57 0x135627b84d48d5b 0x237c51585a713ad))) (q (q (w 0x12d416a46b985a6 0xd5c22b4709894a 0xdf4451472f870a 0x14ea3e0c3930316) (w 0x20923e2c191069a 0x22645ea47c9800e 0x204601589c28fbb 0x14da40dc6630f91)) (q (w 0x35c48848458bae 0x1ffc0aa802310d7 0x3bc343488f9036 0x8c06b86878216) (w 0x2054451c50502aa 0x1f2c41481690996 0x206c3ff81551016 0x193c44787c90562)))) (q (q (q (w 0x1f043ee488f8f92 0x1c723e0cb7f0562 0x1f02452c0f301f2 0x223c011815510d6) (w 0x1f0640d87ff0f92 0x1e9a40dc2610b7d 0x1f063e486650f82 0xa92435cb050a05)) (q (w 0x544085488f8612 0x23f620185c49197 0x228e0aa84cb1145 0x1f063e487c1174d) (w 0x1c3e0865d0ff9 0x24be32488268f93 0x10e249dc65f0f49 0xae14381ef0056))) (q (q (w 0xc4a7c49d11a9 0x25de0158439086e 0x24ba4a7c001129d 0x1c3e487c10996) (w 0x10e41c78436925f 0x265e33c833e871f 0x24d24d2c8310045 0x17ec0d782a505d2)) (q (w 0x269413788a31026 0x1924413810b01d6 0x1f240aa87c70f82 0x1c01180d7125e) (w 0x24be00387c11276 0xa9249dcc031275 0x237c2eb85e50352 0xcdc1c985331132)))))) (q (q (q (q (q (w 0x35c20b85810872 0x24ee49d80eb1012 0x1f0401187c9125e 0x2fb426a47c9800e) (w 0x24be308899f0b3e 0xb4c46f8a2b16a5 0x12b43d8858105a7 0x12443d849a58982)) (q (w 0x12e42198b3709ba 0x1f243e0849182ba 0x23da4dfc0070ffa 0x9d410349d780d2) (w 0xa942f2827b04eb 0x210251fc5fb1132 0x204c0d78a3f0b12 0x1f0408580eb1146))) (q (q (w 0x8c06b87c90f8e 0x228e00389bf02aa 0x26fe26085871085 0x228c4138a3509aa) (w 0x228e00387c90f82 0xafa189c3131385 0x202406b84171262 0x228c498c809134a)) (q (w 0x8c3e487c1000e 0x5a615881688047 0x237a3e0c07912d5 0x130405347c98356) (w 0x18f41f489d8814f 0x2a943bc48a38c22 0x26960a98b3c92d7 0x180a484c1531211)))) (q (q (q (w 0x2afa32dc65b055e 0x35c0f149c385f6 0x27e255ac27f161a 0x2afe46f82e70b4e) (w 0x22420f1c1e31619 0x6d451f4ad38b42 0x1d7a582c8df15d3 0x2ad43ce4b2b92ca)) (q (w 0x195c5d3865b1656 0x95e03c8256956b 0x17c432d8ab512d5 0xd340ca85368cb7) (w 0x21ac0b586e892d7 0x1fd20b5c417086e 0x2032435c7690aca 0x16b43044ab5977e))) (q (q (w 0x1e142b2875c8b5b 0xb7417a85ac8c13 0x10345f942f5939e 0x2bac13981ee8b5b) (w 0x126c3b886309657 0x10dc2e588bf0676 0x2bac44a802b03de 0x106436b41ef882e)) (q (w 0x1034453433b912a 0xab40d4819c8833 0xcdc4fd82be833b 0x2c5a36bc417112a) (w 0x172c318853f03de 0x3bc07683570056 0x105c41684570842 0x2bb2015caeb000e))))) (q (q (q (q (w 0x1dc62c081ef8a3e 0x15942b1879d0f3e 0x250449a49fb8376 0x1494496882d04de) (w 0x35c00384cb112a 0x2b4e1b18ad29283 0x2c5e25284b50db9 0x1b7259ec0eb147d)) (q (w 0x18941628587092e 0x6ac2ee85e3040e 0x20b41ab84c30f6a 0x2c5c4538b3d08b6) (w 0x2b4c4a0879b081a 0x157c3cf895f0bf6 0x27ec3af8779082e 0xb7c32d87a5000e))) (q (q (w 0x1e7406b86d6962f 0x1b5e16f8779162e 0x267c2cf8bed0ae9 0xb7c36b87a90c22) (w 0x160416980a6962f 0x1e7c2af879d0d92 0x1ea44fd875f162e 0x196c3d280070dae)) (q (w 0x162437940a785be 0x1b261a288dc85a7 0x2502053c2e5014d 0x1e7c2b2895f0bf6) (w 0x94c58f80070abe 0x1de4053865b0f4a 0xb9c19046d785be 0x6ec2b1879f0a3e)))) (q (q (q (w 0x160432d87a5000e 0x1bce16f86d70f3a 0x196c3d280d70055 0x132c36b865d0ef2) (w 0x1d7c0538253163e 0x16fa015c2df0de6 0x3ac4a340a784b2 0xae172802a8cb7)) (q (w 0x1b5e3c8859f13f1 0x1b5a379c49911dd 0x2c1236bc2e712ca 0xac0aa810b01d6) (w 0x23be265811291bb 0x1e2447782e711b9 0x25fc44348dd92ca 0x25a436b88dd0f06))) (q (q (w 0x23ac44846d78bda 0x237646f85a3036a 0x23ae2c482150b79 0x1e32477c25d12f1) (w 0x2ba236bc6d712ca 0x42c07588df05ce 0x25a457a87f502aa 0xac36b88090bda)) (q (w 0x1e344b288088daf 0x2bfa36bc6d70cae 0x120440049418b42 0xa9411e88c892bf) (w 0x295a464c2071132 0xfdc16a49798ac2 0x3bc076831293f7 0x295e0aa810b0627)))))))) (q (q (q (q (q (q (q (w 0x105c4b287b715ea 0x2ed43fa4aff8056 0x195c4af80d7110e 0x17c432b8aff0c02) (w 0x2bfe2d485ba92bf 0x1edc57a831316e5 0x1fd2582c41712ca 0x2c1430089650902)) (q (w 0x257e32b85f112be 0x3b424e88d31045 0x42c5f4850501de 0x132c089851b0ac2) (w 0x1e0c0aa8abf0f22 0xac2f886010902 0x1e1c3bd87890cae 0x1b5e36b895f0f0a))) (q (q (w 0xa1a411c4d51469 0x221c404495f84e6 0x35c36b878d160b 0x171236bc6d70f1a) (w 0xc8429a837b0426 0x16042eb8aec86f7 0xdee1bd8532962f 0x78e06b81e30dad)) (q (w 0x126455f88e30f21 0x25a4015878302aa 0x195c5868b1703c6 0x84c29a41e38dae) (w 0x2bfc3d848e38642 0x2ae426084ad14be 0xb9c46f83210bba 0x2bfe0f186d70b02)))) (q (q (q (w 0x55408582b71325 0x175c2f288990622 0xac2c082e70642 0x16fa4c9c65d0ffa) (w 0x35c4c94b178462 0x1b5c0f18aff0f1a 0x1ee42c38bac83c7 0x184451a84ef09ee)) (q (w 0x1b5e32b80d7082e 0x23b406b81550d0d 0x2ba43b646878056 0x1dbc2c488df0d0e) (w 0x55408580eb0ec2 0x1db24c9c02b01ae 0x177446f8a070d0e 0x23b424c89930c4a))) (q (q (w 0x17c436b877712a6 0x1d843b7802b089e 0x1a1e3b5875d0cae 0x120436bc5f10c01) (w 0x2c324c9c6570903 0x264c3b486870de6 0x105c0f187730eba 0x1854503820683c7)) (q (w 0x22640a646878bba 0xfe61fc80aa8de7 0x25a24c9c15d0a2d 0x139c2864aff8bda) (w 0x226428e4b3d87ea 0x2d760a8811096b3 0x1c3c51a4b6b80da 0x10dc4a784388e1f))))) (q (q (q (q (w 0x13bc3dc494f92ee 0x18942ee832092ef 0x2e0e033810e8643 0x1a525d6c4ef1825) (w 0x6d44474baf84e2 0x101404283ca911f 0x16362c683450982 0x25ea447c5fb111d)) (q (w 0x9dc3e1497b88ea 0x1a5e2fc86968f87 0x2ea08bc2a9022d 0x192c3ab40bb876e) (w 0x23862b088e08eaf 0x2bea5c4c65d1711 0x19742d64afb82c2 0x281e2fd8a068b5b))) (q (q (w 0xaea4b9c32b12e5 0x17dc47442bb841a 0x2a362fc8a8c91d3 0x97a5dac329179d) (w 0x192455f425f855a 0x1c3e3c5870e9773 0x301a193c32711a9 0x16b458a48d58652)) (q (w 0x1bc62f086f0962b 0x7622bcc3010af1 0x192435c41d9851a 0x15e63298578851b) (w 0x2bfa146c2e50519 0x2a940f146b98cb2 0x1374252850c954b 0x2a965ec8aa495ff)))) (q (q (q (w 0x2efe1fb85a90b85 0x23b424e8be90af9 0x55408580ef082e 0xd941c1457d8996) (w 0x2f0602b85ba91db 0x161c02b83c50c49 0xc3441189490806 0x17dc3088649125e)) (q (w 0x204a02bcaa5089e 0x7fc0d48a3f0afa 0x20643e3893111be 0x159a1e2c02b154a) (w 0xcf406287190afa 0x3ac21c83c51276 0x105c02b88270216 0x206401181bb0f8e))) (q (q (w 0x120c0158155154a 0x2a94227842f0ffa 0x2a9432e84908047 0x2a943c681e30046) (w 0x15e26e835e8047 0x46a011c2e50045 0x52208dc8991352 0x1541c141e3823a)) (q (w 0x876036821c86bf 0xe0a1e2c1550631 0xc3c350449180c6 0x23c1fc456789ee) (w 0x15f60ae851287f3 0x1a860ae80570a25 0x95a38cc0d70f21 0x195c58e42578822)))))) (q (q (q (q (q (w 0x216e2f5885a9047 0x2a943c680d70045 0x157c3b6402385ca 0x1fda497cb990ed6) (w 0x44a498c7690ac6 0xada49dc4cb0842 0x17fc015831105ca 0x1b544a349498046)) (q (w 0x22442e183570466 0x1b562fd81b50b46 0x26a63bb8563102d 0xf5c31880d71235) (w 0x246e20b84cb117e 0x5ac24e849b11a9 0x5ae20b8459009a 0x105c26588bf1236))) (q (q (w 0x2a9657f838c91ab 0x18c42e580d7129d 0x22fc48d853f179a 0x246e00384170996) (w 0x253e265842111a9 0x14125a3c3f5168d 0x28f424c84370202 0x115c1ab855b0472)) (q (w 0x130c5bd841708b2 0x24bc3088649133e 0x1ee25e2c023000e 0x1d5c26d838d0aca) (w 0x17cc5f68bc510d6 0x1844324859f133e 0x2f160118007125e 0xca446a82e50c11)))) (q (q (q (w 0x21ac26588bf0842 0x1c497853d082e 0x2eac3a24bcf8046 0xedc19d8b5902a2) (w 0x225421b80ed01d6 0x2bd440286db0a86 0x24bc4a484170aca 0x2bac5e7840d0cba)) (q (w 0x1c5e28ab50c12 0xa225eac0230056 0x35c5fbc8950a4a 0x1c3048bd50ed6) (w 0xb8c1034bd58046 0x2f5416882770daa 0x2f3c206865d125e 0x8c0038bc5156a))) (q (q (w 0x233a3b8c77105a3 0x1dc25e2c51f140e 0xec40f8477185ca 0x115c28180b7009a) (w 0xcdc50084c308b2 0x126421b84350052 0x1dc449889a916be 0x148c0118007082e)) (q (w 0x86c56841f185a2 0x5ac3c34a018b02 0xca400383d70a7e 0x175c2f2829e82d7) (w 0xba42c08aed07af 0xb444a4816b0c6e 0x11640758421117e 0x1c3b889310996))))) (q (q (q (q (w 0xb94011841703e2 0x304c2b187b882d7 0x16ec25284b50b4a 0x16044d4840d16be) (w 0x8c00387710cba 0x52a0f8c16b05a2 0xba40a78771858a 0xc5c18e820707d2)) (q (w 0x85411b85b107d6 0x10342d685bb048a 0x189c32e858103de 0x103459d85ac83df) (w 0x19740f881ef119e 0xac168858102d6 0x7be575894e82d7 0x6bc51f80eb1805))) (q (q (w 0x5ac015879105ce 0x7c660588011816 0x19245bd82d30609 0x3ac1ab8946846f) (w 0xb460d78a3f0f6a 0x20343c8871917ed 0x19742468023000e 0x157c40b41f183e2)) (q (w 0x157c3c342d3901a 0x2ee416943178f0a 0x7c6011800703e2 0x2b62246c8770fed) (w 0x2b0c4a38457018a 0x10dc19b83b7067a 0x105c21780d7112a 0x1fe438ccaeb0bfe)))) (q (q (q (w 0x18da0f7c53d03de 0x17942ca82a505d2 0xd5c07585591122 0x132c2fd88bf08b2) (w 0x6bc20b878310ef 0x7bc43b87f4929f 0x5ac20b81af129e 0x196a0f7c02303e2)) (q (w 0xcdc19e8a3f1586 0x1c6444a84370722 0x17fc20b842f01ae 0x10344538aeb0a7a) (w 0x5ac0d7865d09f6 0xb1424b465b8046 0x161c10388390026 0x178c3998ab70daa))) (q (q (w 0x1a1c07980f90bca 0x229c3848a3f05a2 0x6bc32d840d15a6 0x19740f8816b0bf6) (w 0x3ac2a142c583de 0x10344538af5147e 0x20143db81ef0cba 0x7be0b581af058a)) (q (w 0x1fda162c1610629 0x2bac2af880f11aa 0x7c400381ef062e 0x246c3fa42d18046) (w 0xb445758803100a 0x7c400381ef062e 0x203c38c42d18046 0x7bc18b81f10abe))))))) (q (q (q (q (q (q (w 0xb4427d8023000e 0xb46189854283e3 0x105c0f8880515ea 0x1c0f7831715d6) (w 0x35c52b40238046 0xac5758523082e 0x7bc5dc880083df 0x240c2e241f18046)) (q (w 0x1e42189c31d048a 0x8c29181f1051a 0x35c16841f182d6 0xa365758523082e) (w 0xa32168c53f08ad 0x7be01181ef0ff2 0x24ec07683b30675 0x116445f804d02aa))) (q (q (w 0x1e0c3bd84170996 0x7bc01581f10a46 0x3e4391402b8046 0x16b412c88de83df) (w 0xb940b580230056 0x5c00983348047 0x24844b0402b802a 0x7c6413816b8fc6)) (q (w 0x1f54146c65712c1 0x2fd440443158ffa 0x1d9219dc78d0ee6 0x215423f87d717ea) (w 0x23740f845438c02 0x8c2fd81f19816 0x1a1e2d188de8cb7 0x1ae43c68b050ee5)))) (q (q (q (w 0x17442a1833a8dab 0x150e01185fb0cb6 0x17ec2a186d50629 0x7c418a45438046) (w 0x150c01185fb0cba 0x7c42e8833a83e3 0x230a0f8c5430cae 0x11e17f8631008e)) (q (w 0xc563a1899111bd 0x1e5219dc0ed0215 0x150e05082890302 0x1bac5b8848908ad) (w 0x3bc22c465b8dce 0x1b56375865b0912 0x1c663ef86b90fa9 0x18920d3c043034d))) (q (q (w 0x16041bd48038c26 0x7c428f88230cae 0x1f7c28f886686f7 0x179c4ca48558046) (w 0x7c41bd885490cf 0x37c213888483e3 0x6dc1b58c1486f7 0x273c2d185c290ab)) (q (w 0xdc22648c384d6 0x237616f87a491ab 0xa2248dcc0b0fc5 0x1bc249dc31d0386) (w 0x24ec088494f8996 0x10445d58b589277 0x2694085873701d6 0x130c51a493b9276))))) (q (q (q (q (w 0x26465c385050eee 0x1ddc4a782210c49 0x2d644c88499091e 0xadc49d810b01d6) (w 0x24ee0f885ff0622 0x221c3ce8a0116b1 0x1de415b810b01d6 0x1044461494f8bfe)) (q (w 0x264617c8b7b0ea2 0xa142e185cb149d 0xb7428e49a9863e 0x147626582f91352) (w 0xfbc28e88c30e6d 0x3ac4c884cb0a0e 0x24ec4a789a50216 0x2ba44e7451d83e2))) (q (q (w 0x1d7c08580eb05ba 0x1ea228ec93b0a3a 0x6d40d18309131e 0x5542ff82b711be) (w 0xb7c3af48c385be 0x7c4461851c9277 0x230e0ff88de8a3b 0x263e075894f96b2)) (q (w 0x17fc15b89918216 0x147432f89a983e2 0x17fc15b894e9403 0x237c433844a949f) (w 0x1c5c433c0e50696 0x12fc52780f901e6 0x17fc01182b70f2e 0x9bc1524a5782aa)))) (q (q (q (w 0x7c432f8a569587 0x2b0a28eca010a3a 0x273c14282f3036a 0x280a500c5fb05ba) (w 0x15943b14a03848e 0x2b0e0da88de94af 0x293e0f880eb149d 0x219a568c99511bd)) (q (w 0x2ed2433ca53097e 0x9cc41d845b07aa 0x1ac36d82850ba2 0x1b6e29e8a4f021a) (w 0x20e422c841510e1 0x11ec207850f0986 0x1dfc3c187370962 0x293c086806d0db6))) (q (q (w 0x26a40a780230a3a 0x4e45e980aa8db7 0x3940318133023a 0x3ac56b810d00fe) (w 0x5442588735129e 0x1b6c3b2875f0ed2 0x17fc15b80230a3a 0x7c64d4814f03e2)) (q (w 0x139c28ec08f0299 0x129425a81b28db7 0x293e28f88b29353 0x23c0a683df0161) (w 0x28060758a0095af 0x81a0f8c2df03e1 0x106451f42338466 0x4dc5db4419835e)))))) (q (q (q (q (q (w 0x22f443b4ad982de 0x4441228aa895d3 0x54418a4aa9863a 0xa240b98aa902aa) (w 0x244451f4aed835e 0x132c28383ef114e 0x2bb43c1879102aa 0x1ea2488c237035e)) (q (w 0x24443bc879b15d2 0xb5211bc1af046e 0x259c554491189de 0x172420e804692cf) (w 0x55426583b310ee 0x1e243bd87830f22 0x6bc29e864915da 0x24f2023c1f1046e))) (q (q (w 0xba42ca8891106a 0x21dc2e482ff0c62 0x2c2e4c5fb0996 0x8dc023879b035e) (w 0x6bc4b3400b83e2 0x6cc26e8b36808f 0x21de2ee8a3c846f 0x1654319816f0fc5)) (q (w 0x223c17488770aae 0x21de0d785fb054a 0x79c28985b71121 0x116c03184c306ae) (w 0x16de2e8810d1076 0x5cc2db80eb10ed 0xa14144826f0b96 0x21de01181af0972)))) (q (q (q (w 0x24f619a83310f69 0x11c0a7865d10ed 0x197420c40478f16 0x1dfc258865d15b2) (w 0x23aa023c023008e 0x17ec51f82a50f7a 0x42c0a785b68833 0x172c0b9841901d6)) (q (w 0x1974142828904de 0x12c427d8105035e 0x11c3bc80230f2e 0x8da005c00b03e2) (w 0x26a432e88410b0e 0x5fc3ca404782ba 0x280408541058512 0x97e32f825f029e))) (q (q (w 0x97c3c185c90f21 0x2c17a8661035e 0x84296400b83e2 0x21c42ef8ab683e3) (w 0x6bc2e4425f8b0e 0x1066138828485eb 0xba42ae85e510c1 0x21bc17f83570b2a)) (q (w 0xbfe2fd845908ba 0x2d022aec6c10511 0xe5c3da45b788f6 0x2f0c5eb4397882a) (w 0x237c50386618bc6 0x1b0625f85fb0f92 0x1e56258815d02dd 0x1ed600580cb0d81))))) (q (q (q (q (w 0xd3c00a8017065d 0x24045ac434f86a6 0xc540ff806d02a2 0x1e543b4879b11be) (w 0x11a18ac7b5056e 0x11e011815d0866 0x8dc2c38bf915a1 0x57402382b70866)) (q (w 0x8c18a87d50972 0xbfa11bc2f5008f 0xadc2658ac3131e 0x24f2023c047046e) (w 0xcac22b423781e6 0xb9c51f42ff8652 0x2f5c1cb4315835e 0x3ac529834b0896))) (q (q (w 0x8c3ea84bf062a 0xcae433894e862b 0xd4e12881510639 0x1f5418a82b70655) (w 0x2c06580230cba 0x1145da4047808e 0xcae56185c8862b 0x5740b64047808e)) (q (w 0x11e16f8046872f 0x26f23dac41508b1 0x3bc5c147bd81d6 0x184c21289229083) (w 0x11fc4114861897e 0x1c62433c0471047 0x17fc433832b0046 0x1c1418e4047808e)))) (q (q (q (w 0x68e0d188de8e0b 0x11c5b287951002 0x136c4df81b28e33 0x18442f9899f0eae) (w 0x2d9438c87e30faa 0xc5238cc0470046 0xc5622c845b0992 0x112c46f8375037d)) (q (w 0x43c18a8415110a 0x5544c784bf0a7a 0x33406987a9056e 0x2c06587190d82) (w 0x246c16f80471816 0x208c005c0470046 0x1f8c32381a2837f 0x2c0238023037e))) (q (q (w 0x68e25d82d48017 0x2a8c51e84ef09ee 0x18443248b7b133e 0x1e44011877f0be6) (w 0x68a005c00b008e 0x107422c41a38952 0x22c05541bf899e 0x12ee213844a8157)) (q (w 0x80a1e4c3c90895 0x15ec0bc864792e2 0x1b0655c86250fea 0x221c3d680cb1225) (w 0x1eb44b682888e33 0x9cc516475782f2 0x109422248238512 0x15d451a48678952))))))))) (q (q (q (q (q (q (q (q (w 0x220a437c2df153e 0x1e4243bc4150b9a 0x8542e0488385ca 0xd3a2c4c3df0b12) (w 0xafe55c82bf0c26 0x1b0638c85df0d81 0x177c2e7852b156d 0x5e425887190406)) (q (w 0x2c1a38cc5650a57 0x1c3a442c44b0196 0x1624463470f953e 0x16262d285f713f2) (w 0x231e3bb84db10c1 0x231e463852b12ad 0x24bc475c4db133d 0x188631088c7156a))) (q (q (w 0x1c661c687190f71 0x20be258847b105d 0x203455a852b0eed 0x188438c882f118f) (w 0x210c46346218b0e 0x2512310c6210962 0x11ec0b789cb029e 0xc04589482f8962)) (q (w 0x28ac5a982068603 0x16042ee861503e6 0x4a6094877c83e7 0x1b7230acaff13e9) (w 0x11ec2068aff04be 0x139c1cb477d8962 0x7cc15f43978962 0x231e3da844a83e7)))) (q (q (q (w 0x2c9a480c1a9139d 0x2ae44278b0d0bba 0x14ac3bc484f8b02 0x246e00a83329227) (w 0xfb2355c4e50d55 0x208c101493d8126 0x255e1728782928b 0x2e7c5ca83b91289)) (q (w 0x251601181791302 0x2eb24b3c2e50eb9 0x2a7c3c3809d09ee 0xb8e17189f892db) (w 0x2f8a4b8c2df0f51 0x26f62e889a9943e 0x1da443584bf0d81 0x2a8e17287849403))) (q (q (w 0x191a554c2df0f3d 0x191e0bc88430af6 0x2aa45bd859f0d39 0x191c24c850307de) (w 0x1eb234ec565128a 0x116450b80b7145a 0x126444380cb10ee 0x159401183b30a0a)) (q (w 0x1a744b8494582f2 0x130c51a89708d3b 0x1a7649d81850d3a 0x2a7c16c85750139) (w 0x116204ec69d12e2 0x221c06588770202 0x251425f81790aca 0xb943bc45758996))))) (q (q (q (q (w 0x15d455ac2df0d3b 0x1e7204ec09d1276 0x27604e857585be 0x255c04e8a010fe9) (w 0x2c4c4bb409d813a 0x1ddc54f830d146a 0x25e41dc86ee9277 0x205c50b8673173e)) (q (w 0x2c43b80d3019a 0x12fc32388870196 0x2c0413f84c9098a 0x1462b2817900a2) (w 0x144323c1551289 0x28d2028c09d1276 0xb8a2c4c5891222 0x25e40de89b70b2a))) (q (q (w 0xc741748b7b12da 0x210c2bd85650632 0x12fc0aa8a9f0b12 0x274028893b1106) (w 0xaec1408b9480a3 0x1340dec31d0a86 0x183445f84590ba6 0x146c52e8bdb083a)) (q (w 0x7d42108b030046 0x132c1d985050a0e 0x88c195892f0eda 0x132c323815511be) (w 0xb8e03586d88503 0xc940bb81f10db1 0x146c2e980bd1486 0x134172832b0f0e)))) (q (q (q (w 0x225c45f845905da 0x1d645ed841d0c1a 0x8c28385050766 0x132c0fa84211606) (w 0x55414089670aca 0x1d12028c09d00a2 0x8c44f5831d04a2 0x3ac4ad82b70536)) (q (w 0x107444b845905d2 0xecc3ac8bdb11be 0x8c13f85050a0e 0x1edc40283110bfe) (w 0x2a8c26581550ed6 0x2740288abf101a 0x1da4360895680a3 0x12fc02887f510d6))) (q (q (w 0x177c1a4888480a3 0xb74190409d9572 0x27434e858105b2 0x170205ec051097e) (w 0x141c18e83ef048a 0xa06318859502aa 0xa0216ccb5f1105 0x132c55c860b0b02)) (q (w 0x2f425f809d05b2 0x97410340bd80a2 0x255c04e80508503 0xa92028c4bf017a) (w 0x20ea04ec2e914a6 0x5e410182890202 0xcfc3ac8a28817b 0x94418c85070766)))))) (q (q (q (q (q (w 0xb66265831d0496 0xb7627d8ac500a1 0xc8613780eb1101 0x299a192c9d714d5) (w 0x11c081876d1776 0x1d84011827f0a86 0xaec4b381550ede 0x225c17681f5063a)) (q (w 0x107422c88bf009a 0xecc283875917b6 0xb745c3876f02aa 0x254c01187610eee) (w 0x113c27d80510c92 0x196c52540478ed6 0xbb402680470abe 0x225c5e688bf08b2))) (q (q (w 0x141c3ac8bdb083a 0x254c0aa8b870766 0x8c22786490eee 0x1dbc3b084fb00a2) (w 0x28e2023c2dd0ed6 0x2ec14442bb94e6 0x3b455a81790f5a 0x107445f8459009a)) (q (w 0x141428387591472 0x159426580230766 0x29c412987a10f3a 0x13ec028865f008e) (w 0x2ec05e8ab48177 0x197c129879d0996 0x2ee02384fb00a2 0x5e410188230f59)))) (q (q (q (w 0x43c0338a76817b 0x23da16ec0c50216 0x54c513432b80d6 0xbfc51c85050a06) (w 0x182e3ac85068b13 0xe6a323c4211041 0x24241f942dd85ba 0xb7437b80c50a12)) (q (w 0x162216ec6c50736 0x14432486470046 0x8c05e458989f6 0x1b54525465b9106) (w 0x159416c865a8d3b 0x115c22c804d0c8e 0x1443248589083a 0x55402380bb09f6))) (q (q (w 0x3bc32d45898176 0x141c3ac83cf08ba 0x14432480470aca 0x2ec0aa858909f6) (w 0x16240aa83b28b13 0x288451245898176 0xb74035868d0222 0x5e4441406b8aca)) (q (w 0xed41d8852e85bb 0x1ac16e82bb0a12 0x13143e7882102aa 0x19242c484cb0992) (w 0x2ec27d80510046 0x182a035c0470aca 0x55416c42bb8996 0x13ec0288649101a))))) (q (q (q (q (w 0x1ac02380bb100a 0x146172800a808f 0xa0a035cc090c61 0xb9c0cb40bb94da) (w 0x14cc5eb80e501ce 0x160425f834913fa 0x2dec4074047808e 0x197c59c42d99042)) (q (w 0xf8454182be85bb 0x99c16e85bd07de 0xc4a15fc5810cbe 0x16045af86490932) (w 0x189c129886e8627 0x34c066867c876b 0x273c453819c87c3 0x67615f865f04ce))) (q (q (w 0x151a15fc3490705 0x1a02297c5cd08a2 0x42c087841f01a6 0x11741ad82ff08b2) (w 0x10740698a768b13 0x141417f84590216 0x1bf419245bd8766 0xbbc36786d10ce2)) (q (w 0x3bc07685d304e2 0x116422b822f0a82 0x10742458897179a 0xecc4b8860b17b6) (w 0xbfc32385070a0a 0x672117c3b50046 0x1de4023850707de 0x6743cf422f845e)))) (q (q (q (w 0x2c28383ef008e 0x4c48d419d845e 0xb0c27785e9045f 0x18f445185a7040e) (w 0xf144aa82e913b2 0x2a7c5af848f0a42 0x17dc308800b0c92 0xfc402285bc864b)) (q (w 0x141c2c4810f08ba 0x107452e8bda876b 0x1264192448f8b9a 0x3012192c19d0a0a) (w 0x116422e801d008a 0x7617f810f0216 0x60647b818103e1 0x1b843908a61041d))) (q (q (w 0x7c628d81810cfa 0xcfc107c8f70cf1 0x27ac3a28aad0136 0x225c4ad831d048a) (w 0x191c28382ff101a 0x7542eb8b6c8137 0xafc29d853303c2 0xfbc04d85810692)) (q (w 0xd5c07781f101d6 0x6ec1da80ed17b6 0xecc32382ff008e 0x8c1ac85050a0e) (w 0xbfc011848f08ae 0x191c28285070766 0x1bec5568a6a8137 0x7562e986b51486))))))) (q (q (q (q (q (q (w 0x29e42580a711bd 0x29c20e851b03a9 0x225c5e682ed0b2a 0x141c1f78bdb0916) (w 0x3b40fa82bb0a0a 0xbfc1d98023003a 0xc94323809b0f22 0x166a00ec19d008e)) (q (w 0x2f6c44b8bcd05da 0x205c15d86d50e56 0xecc00e880f064a 0x67417f85070a0a) (w 0xf6200ec00b0046 0x1154062801f0e7a 0x26e358810b0222 0x26c06980cd0fd9))) (q (q (w 0x29e3a587a08137 0x67600e84c3146d 0x11442978b610a95 0xe6c392809b0b9a) (w 0x25412141d58d96 0x6a412c83090b52 0x11c43089f511be 0xebc00e84cb0986)) (q (w 0x67441087cf03aa 0x132426580470376 0x130c5e3801d098a 0x205a0cec01d0996) (w 0x130c265819d146e 0x76172800b003a 0x95a0cec0f303dd 0xb7c39c88df029e)))) (q (q (q (w 0x740a98155008e 0x2f3429f88be803b 0x157c3ce41d5883a 0x7be00e82df0f3e) (w 0xab417989010539 0xc9625f8b5e83e3 0xb4620e82d11799 0xd6628283b31471)) (q (w 0x237a1dac4cb0c16 0x53c0a9873904ae 0x1ea426582d1076a 0x1e4c3d0879f064a) (w 0x14cc2eb85e503e2 0x7bc2c083490726 0x7be00e80470046 0x1f0c08b80f9046d))) (q (q (w 0x7be02381ef0016 0x1a720f8c0130665 0x225c5e682d105da 0x2e1c28383b3076a) (w 0x132c15d84211606 0x5540118bb905a6 0xa9200ec1ef003a 0x17942eb83d703a6)) (q (w 0x95e45b8bd683df 0x3e419a43b5897e 0x226406f81ef07b3 0x27f429984bf17ae) (w 0x16041a487c50726 0xb940058047003a 0x11e0b98256803b 0x20ba22ac9130f39))))) (q (q (q (q (w 0x12c45db84c30f6a 0x25e41dc80bc8917 0x5e44708981091f 0x5cc1da453f8046) (w 0x16041a489fd0a66 0x1da43c1853f0fea 0x1fdc49882e5003a 0x14ac3a243b5803a)) (q (w 0x58c3af452b8e6e 0x14fc0b184548a7f 0x12c432e816f125e 0xd245e04455876a) (w 0xb9422a453f8b02 0x197423d840d0a7e 0x188222ac44f076a 0x1c622a0c75d0cba))) (q (q (w 0x2cf457f8ab70b0e 0xadc24580eb0de2 0x11ec2ff875d0a82 0x19745db84c3081a) (w 0x14aa2a0c3110962 0x150418e825102c2 0x12c432e816f029e 0x11ec258825e8a57)) (q (w 0x1154172852a84bf 0x11ec206853f125e 0xed622783b50cba 0x1df222ac4251249) (w 0x14ae00e8b1f072e 0x7429fc2df0f35 0x19c2295c2df0a56 0x6942e986a904e6)))) (q (q (q (w 0x20022a0c5690c5a 0x162600e8b650e1e 0xcfc2088aad0e85 0x3b41ab86790706) (w 0x1ecc22c84570d22 0xd6c2a0459b8ff2 0x166c31789b710a6 0x112a2dec51b0f66)) (q (w 0xd2c2de841501ca 0x16f60dd801b00ee 0x18c41ad85cb1351 0xbb417589b710a6) (w 0x115c34889bc8c17 0xcea310c54508ba 0x60433c833b819a 0x6b449b874302a2))) (q (q (w 0x294c3d9895b0e62 0x14b419b859a8cb7 0x287c0bf80d30ba2 0x1ecc32d833f0a86) (w 0x18842a5835b06ae 0x1fe417582ed0c16 0x1cc22cdc51b0376 0xdf6039837d0976)) (q (w 0x15045f180d30141 0x26dc429852f06b6 0xbb4175851b0c5e 0x1d0c0658b5c8977) (w 0x166c031807906fa 0x1fe43d985bd0976 0x224c467437d8376 0xaa43e18a530a5f)))))) (q (q (q (q (q (w 0x109c0a88b3e8a83 0x1cc03c87310e86 0x16f41be859b00c6 0x6ec3d987f90976) (w 0xba42a08783097e 0x3b45ee437d803a 0x22a42cc8a1f0d22 0x12ee31b81f5126a)) (q (w 0x166e1fb84030025 0xd5c22d86910401 0x1054212859b0706 0x112c1a5801b0a36) (w 0x6ec03b834b01ca 0x24d41d584ba8037 0x26c1d7839a8403 0x1d0c0498151002a))) (q (q (w 0xd5c228893700c2 0x24f204dc7f90f66 0xebc5f5836507ee 0x2cbc2ca86a90d96) (w 0x133c430809b10a6 0x6b410084c309a2 0x256c398803f00e6 0x1ecc0dd801b14a6)) (q (w 0xdf400e851b0ff2 0x26e5b785408037 0x26c3c184bf0035 0x6e00e87f50b12) (w 0x10340b781290c29 0xe5c258847b04be 0xed4295801b0cba 0x107c50f89968137)))) (q (q (q (w 0x6f2094c4591076 0x4042968b950772 0x174c19f854302fe 0x4a407684530cf2) (w 0x18ac310854b06b6 0xbac28d84210c16 0x2ca417f410185da 0x402094c40d0012)) (q (w 0x130c0a782ff0302 0x40628d8bb702de 0x2f220bfc4210401 0x5b4289840710c2) (w 0xc640a7815115fa 0x1974258817f0986 0x12c432e81290202 0x20e4154852e8203))) (q (q (w 0x122c12f8bb701d6 0x4a6174865d0962 0xc6c2ca824510e5 0x5bc261814f0c6e) (w 0x6ec0808129176e 0xed400d865d0962 0x2a9204dc52b0136 0x11ec12f840d167a)) (q (w 0x26c080c65d0962 0x6e29583b50036 0x6c246855f0201 0xd6c22e401b803a) (w 0x107c5de409b81de 0x27e0b3809e8203 0x197425881f309fd 0x14ec52981ee8253))))) (q (q (q (q (w 0xc242c087c50a66 0x4a400e834911be 0x150a00dc3b50036 0x1e52094c2ed01de) (w 0x6c00e87f70cba 0x7626e8c128037 0x5be1f183e70295 0x2a3a00dc0510035)) (q (w 0x1460d782a90bf6 0x43a0bfc27f0015 0x11d4231418182aa 0xf7410341bd89c2) (w 0x185c30c8a070aaa 0x167c13186670bba 0x20720f9c2fb0ca6 0x806410830d05b2))) (q (q (w 0x2582131c2ab15c5 0x3f442342d98c9e 0xbfc2f38a8a85ff 0x3f43f542ff88ea) (w 0x20844e187a086b7 0xdf40aa831286fb 0xdf641085fd103a 0x5e43b7802510bd)) (q (w 0xe5e2af856b172a 0x1e2413b83550541 0xd6c1be8805072e 0xbfc3fc85fd0ada) (w 0xbfe3f588210402 0x208423c86051039 0xbfe3f582ff1032 0x5400980170e05)))) (q (q (q (w 0x207423c885a86ab 0x1bb40698a4886b7 0x269405b8be50ce2 0xe640fd85711212) (w 0xada1bec7bf0ade 0x141c261874b1462 0x6940dd837d07e6 0x1ba437286b10df6)) (q (w 0x1524027835d0dc6 0xe440fc83950a8e 0xd6c40e856f0ada 0xbfc10087eb1042) (w 0xab418987a086fb 0x158c2af876f100a 0xd6c40c881d06fa 0xbfc10087eb1042))) (q (q (w 0x55427a80a68403 0x1fac410881d0402 0x540098702814f 0x2fc45aa8a3d096a) (w 0x13844f186110bfa 0xbfe23a87f88403 0x278c1f2830b0401 0x13842fe8ba50c96)) (q (w 0x158c2a342019342 0xbfc100881c86b7 0x1fac05380fd0ff2 0x55c48f40a79042) (w 0x15b42b185488403 0x2e2c3ed42ff8ade 0x274a1bec0cb01ae 0x3f423543918b42)))))))) (q (q (q (q (q (q (w 0x2d6a1d5c7eb072f 0xd9c40743b5922e 0xf9e07e883c87bb 0x134c17786d30e29) (w 0xe640fc81fb072a 0xbbe23a8bf083f7 0xb40d481d90539 0xbbc3818b8d119e)) (q (w 0x9dc2fe82a910fa 0x129425a835483b3 0xa940da88ce85df 0x15b42b8863305d2) (w 0xed21aac2770bfa 0xd5440782ff033e 0x3f413b856d0ae2 0xa7a0ecc1d90ede))) (q (q (w 0xadc32e858117f2 0x15ac0dd8a57100a 0xd5618887890bfe 0x1fac2fe80fd13d9) (w 0xd5c23a89c8872b 0x67c0d7880f0a9e 0xe5414f82a503b6 0xba40fd83550ede)) (q (w 0xdf407e86330c8e 0x15b42b881d90f12 0x13ec31385fd0ade 0x207417787eb014e) (w 0x196430041d98756 0x20740ec881908ee 0x1fac27187eb0bfa 0xba407e829e83b3)))) (q (q (q (w 0x17f42b685710c66 0xbfc5e2880e83b7 0x3f440e82a5033e 0xaa4174876f000a) (w 0x15b42b881db0c66 0x7ee13b87eb0bfa 0x2062131c2630fd5 0x7ee3fc826303f6)) (q (w 0x67c23682ff07b9 0x17f40ed829b0bce 0x15b42b8863305d2 0x189c32380fd0986) (w 0x53404689ce84c7 0x207413182b702be 0x17fc3b789a50e92 0x15b42b8863305d2))) (q (q (w 0x17f451787db01ae 0x189c32380fd0986 0x2a1449342638f12 0x157c2a7880506ae) (w 0x6bc01281d3101e 0x17f42b7856d033e 0x7c20d89da804b 0x2d6c13782870ba6)) (q (w 0x44440e8041004a 0xab43d081550216 0x18cc17487bf0ade 0x1f6c06b856d0ae2) (w 0x3f426185fd145e 0x98c3c486270c8e 0x29c0ec87f903f6 0xd5c2a740258fd6))))) (q (q (q (q (w 0x67c0d7846d101e 0x940ed829b0bce 0xba42fe856f04c6 0x130c2b685710c66) (w 0x189c0fd864701fa 0x1fac0ec87f9014e 0x29e45e8436804b 0x17f430086571039)) (q (w 0x1fac012881908f2 0x76633187fe804b 0x15240b985190a69 0x99410341db8392) (w 0x61e334818683f7 0x1e62131c4a510b1 0x224a137c7970036 0x10408842ef855a))) (q (q (w 0x17e02f82a485ff 0xd563bf80230f01 0x118a1bec4db16c5 0x137c3e8439586c2) (w 0xeae1de86328733 0xe5626f84750729 0x160413683370a71 0xf7623a898c876b)) (q (w 0x4c197890f0741 0xfce23a8015002e 0x107e50d80230365 0x98a228c40705a9) (w 0x17d40de445389b2 0xf744ee846a837b 0x1156255845488b3 0x116e2d5836d127d)))) (q (q (q (w 0x117607f80f7065d 0x3f45ad81d7053d 0x29620ebc5fd1132 0x2ac408581110082) (w 0x122e17c886888ef 0xe462fc83630721 0x10dc020802112e5 0x12ee08581110876)) (q (w 0x43c02180450a95 0x92451344d18d22 0xcc4199846289bf 0x14b600387988a57) (w 0x1f520c3c163030d 0xd52297c0230036 0x72229cc7810036 0x8360bb8979041a))) (q (q (w 0x6f627088370379 0x10da2a0c4b71669 0x34606885438836 0x151a2a7c4af1311) (w 0x4322b5c549154e 0x3f408d456f8086 0x162613b8bb28ae3 0x16ae06780d50cf1)) (q (w 0x2ec22dec4990d85 0x10141c1460584ee 0x185606686708c17 0x15a628d8569152d) (w 0xdda310c47f16fd 0x242c051462b8bda 0x66a323c7e3104e 0x58c559465b8692)))))) (q (q (q (q (q (w 0x19c625f88288ccf 0x196e2228af30cb5 0x2c2a33ec03b11a9 0x19f40cd865b0692) (w 0x209c23f827f0ce2 0x196e2cd83888337 0x66a338c0f51409 0x1f8c41386470c42)) (q (w 0x222c06f87228337 0x2de401b84710846 0x12ac00946218fc6 0xb4c4e34647897a) (w 0x108c0b9886d102e 0xec3388337101a 0x1f8c0cd862108e2 0x188625f84448077))) (q (q (w 0x1f8c01d84231052 0x20a201dc7e308e2 0xec3f9867d8036 0x38201dc19b0fc6) (w 0x128c56440e1884e 0x143e23d850e8337 0xd3a26cc4d916a9 0xd9c1d0434f89da)) (q (w 0x1ad625584468d3b 0x2302287c4b30a1d 0x82c14446c188f2 0x1b0e3288a648417) (w 0x1e02368c58b11f9 0x4a369c3670016 0x81a36ac90f06c2 0x1b041aa46d98482)))) (q (q (q (w 0x11a21aac78f085e 0x2cb451784ed0daa 0xa32234c0fd0846 0x1dfc3c786e18be2) (w 0x102c550435586aa 0x5642d482d5010a 0x11461fd84508b53 0x17142e182210db1)) (q (w 0x17f41f342218582 0x17ac4cd8ace87cf 0x15e627a85788db3 0x164a374c4791189) (w 0xb6e16582db0b46 0x2af22bcc5f50af1 0x96c4e745938806 0x1bb62c18b4e84b7))) (q (q (w 0x11b237bc1530221 0x52237dc0fd0bfa 0x240a37ec0fd02b6 0x1cda381c7830932) (w 0x1e0c38181530822 0x1c0c25384508e07 0x1c0e2fb8a4688a3 0x17bc239842308c5)) (q (w 0x1c562c28b4e8e1f 0x140c3bf846f0f05 0x14e41db83b10672 0xcdc3c783550f1a) (w 0x1e3446d853888df 0x130c491471986aa 0x17e43e447218a0e 0x14e418b83670c12))))) (q (q (q (q (w 0xb5218bc3550f1a 0x2aec16a460991b6 0x164c2e2845107ee 0xb52395c3170b02) (w 0x100c1fb873d8e32 0x74c0f0885c8e93 0x10ac3e689270e66 0x1f1407e86fb0bc6)) (q (w 0xd543c685390b02 0x1e1c2b1875d062e 0xb541f4839107d6 0x1d242df87190daa) (w 0x1e3429c83170b02 0x90412641e186aa 0x179428f85b1047a 0x7841ce86c90bae))) (q (q (w 0x1cac32487490b7e 0x1e3429c83170b02 0x147c3c341e186aa 0x8f63ae88e30ac6) (w 0x1e0c5b4847508a5 0x9061aa878d0a72 0x28ac0ebc27b03ad 0x16040f0823d04c2)) (q (w 0xd543c68539062e 0x2b845a881a283c3 0x68e1aa878d0a72 0x1e443178c0f03b5) (w 0x1bfc189850505d2 0x1c220edc58102aa 0x12640ed8783072a 0xadc3ae82450a72)))) (q (q (q (w 0x1e1c2f185e50bae 0x1de42c088e30a3e 0xd543c681e104b6 0x13fc4d1878283b7) (w 0x160447185dd03b6 0x76e12d8779048a 0xd543c681d70a71 0x75e0ed8a2b04c2)) (q (w 0x75c2d681550f05 0x1cdc2c6860883b7 0x28445ef83cd07e2 0x1dec0fa83b30a0e) (w 0x277c18e85390f12 0x1e0c0ed83130f22 0x68c3bf81d70b5a 0x1bea11ec3550f1a))) (q (q (w 0xa4193425b882a 0xa621a84370762 0x130c3c484fd04b6 0x16a446f425b899a) (w 0xd543c6853911b6 0x92437a8694862f 0xc5c2df4395849e 0x1dec1ca87370822)) (q (w 0x100c4fd43178f12 0x236c18b85950b7e 0x96c284849d14fa 0x277c29c87890ef6) (w 0x96e26683550f1a 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026920227353051177),(3,66527433515093),(4,14563614787),(5,139103724535895),(6,140199679279254),(7,136349576364152),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(13,139102516093015),(14,8486515706431924699238),(17,16979255381),(18,876630),(19,468400752277233669),(20,262473514868597264271750602830),(21,124809201172684),(25,98967322140813),(28,896324638145159302),(29,139649050722388),(35,8375812718493300990005),(36,1013430876867526816),(37,468430992672219143),(40,127006345175209),(43,1117016417612955768),(47,9076694405056497369223),(53,110621398517228527652814911),(62,27808467073959402814881796),(64,25389877416324768745963524),(75,67102983767830900373586054),(77,56631157776391),(78,74357202849376718119764031),(79,1013431976714764433),(80,55528894341140),(81,16711852216),(83,50583239565332),(85,7674566190327542120583),(86,7674638251220450508936),(89,923334691372802184),(93,122105418783584289196154916),(94,31435797930627401569869830),(96,120960709206164),(98,1842020080779714564),(104,50583239565331),(109,108312969494662),(112,972894630655205523),(128,6308945939),(130,262473816140654821465296781316),(137,38387305919408949462474773),(138,722988418703555085364703068164),(139,127005741097110),(141,999893686014886033),(143,1126021967399051411),(148,21103644618593711066899295548372869140),(154,1040450275608494216),(157,1004423673317326988),(180,136904701190294),(181,1144051211059576916),(182,9335065933273747808416),(183,932354537024651418),(184,15101075640),(191,139103723774005),(192,53330676203528),(193,16711688361),(194,139100301033524),(195,15101075625),(204,557139516457641665558668968084),(205,1013430326977396884),(206,139648111247486),(209,1139536614101778484),(210,1324083581899038726),(211,1324114368627269641),(213,1108012515215138985),(217,981901280825409620),(222,9445881514501254865094),(223,69825095983126),(224,468396903785209861),(234,4685945929314459148375),(235,1139536611887161396),(236,141304157642848),(237,9335083924572109963297),(240,139100301369396),(241,999919526551486614),(247,1022421580360491158),(248,8043730788922128744582),(249,140204243214529),(250,69825297129531),(251,15101075637),(253,102266461077649),(254,4649056922773817245740),(256,53330676359185),(257,55528894382121),(258,572010485164728400),(259,12483674284),(261,29140346839060),(262,3837386693621563334694),(263,122406174444907307244519430),(264,101166412513425),(268,140753461969069),(270,35736879546385),(272,140751448563888),(279,981900731069595794),(281,105015844151468),(282,68009752131199995640807559),(283,1040424432789667972),(285,9408875429213171417238),(286,9335083924574056226868),(287,1035950524204638342),(288,1139531114328358964),(294,1108003718585270438),(297,17248010304),(298,1153061708849987756),(299,8375812718493300072484),(301,189338635450465278434782810452889520611751540247896096),(303,139103322153165),(305,9445872500154973249752),(310,5704810549),(311,9335016377178527531072),(314,9076838540036319576230),(316,14429888659),(320,102266461061265),(326,139104933036245),(329,1121523314164293729),(330,141303956013140),(331,1121527164602867925),(333,104465954029718),(337,46732801212438),(345,17114579137),(349,572010484829118496),(350,125906229469332),(351,1031441426616467592),(354,1139534415548579985),(356,1148524020201070752),(357,1581230),(358,9445881521099733975212),(359,1482926),(360,4685945929314257821783),(361,9371981942711529709673),(362,981897982156111924),(364,140204444664021),(365,9445867999854283202736),(366,1139540462057037993),(369,3837377666631099293701),(375,869299193432580246),(377,12953575596),(378,1040424431178752087),(383,17593729712135),(384,140754602811585),(386,17114325164),(387,140754602934447),(393,9408979014198187532320),(394,252569087675446006927650267140),(400,1148522370932563991),(401,125909249401001),(402,140204712960213),(403,32040223973969267557703684),(405,29139809861637),(407,108311694327940),(408,109411205955716),(409,116008275722372),(410,124804368744580),(413,47832312840211),(415,14905541226988472623148),(416,1459221259950268420),(423,8449613206687674122437),(425,4362412049),(426,16711581748),(428,262472608248019529044683407392),(429,4464607518428148318249),(430,1468220762757849094),(431,936857587298918535),(439,999917878962151559),(441,1035945575865442438),(443,136905708183736),(445,139102718173331),(446,9445881521098324664513),(453,191321466445903),(454,1026940575633997924),(455,262472305868968153700064837652),(456,127008962699471),(457,125907236135081),(459,15101255887),(460,9445746396616225120463),(461,15053020595190753755202),(463,112709740839044),(464,123709555261636),(465,113809252466820),(467,8707894634869595381927),(468,120406322233476),(469,4685968447862754230310),(470,224307217989731),(473,53332622811168),(474,77380587539282830865899540),(477,1031445275444158597),(478,554003234286264358),(479,9445872495206566863053),(481,130857387614374),(482,6510092350),(484,8117526774615312072845),(491,124807321944214),(492,124804704387204),(493,118210252128422),(494,1153045214095073440),(496,1842008535035191302),(499,123709958054101),(505,1013429777355882700),(508,932333093527847048),(524,3959857172),(527,9335034403677772824780),(528,8523702366),(536,3837386693624248025165),(537,1139534415548506272),(552,121510062096436),(553,9445872500154771898583),(554,17114554581),(556,1153045214095073300),(557,1148544913740849359),(558,118210721669252),(562,999917878962077846),(564,1139545960152228053),(565,123709488226454),(567,6641282781780017455156),(571,32040260876468462656159764),(576,17181909217),(581,968380035106226326),(582,8486529217774857560160),(583,2109625644956342821478427317796870),(584,114362498449417),(605,32039928803546090067722260),(616,36573843430036157654892551),(618,1148554259388268664),(619,140754602934444),(620,9076811514592278274198),(623,2150158271677774314969489882882095),(636,572024229798355023),(647,1013431976244936864),(654,8191286718314249896081),(656,15436906723),(659,1148555359436914878),(660,17114800312),(661,74357129233564148096352388),(662,7896071221203576725568),(663,1139533859148005463),(668,1139528365549494324),(671,139103254085696),(672,1013431976446238880),(673,50583239294995),(679,9445746394417000456352),(680,74960485221613660066332822),(681,131404995559591),(685,140203236311206),(686,292763115857379348),(691,1148555360443424943),(692,3837386693622905561120),(693,98531513050719486512644174),(695,21441953300487),(696,999917326320271505),(697,115458788458643),(698,139103522553920),(699,436884902143926289),(700,17114521793),(702,1153045214564942032),(703,13429698115552707969092),(708,1148557008368713909),(710,139103590523025),(713,140752857964720),(717,14631444613),(718,1648386740299874350),(725,1824004582758588422),(726,139103590686896),(728,1144045712428351662),(731,1031448024491663508),(734,959382182505652317),(740,1040422781911310423),(770,1148555359101272245),(773,923346788416626824),(775,14905541226988472467488),(778,14499438108649581494276),(782,1144052860663316666),(784,1139529467276443844),(788,12148154513),(789,136904701550776),(800,1153061708313116862),(801,113260906021007),(803,121510330744965),(806,1153061709118496958),(810,7231862348606625349765),(813,981903479177019525),(816,1022438075987976340),(819,1153045214162182337),(822,12953387048),(823,46732801212424),(824,1144032512986611838),(825,1787965337157812228),(826,3726656680787848798228),(827,32038895664264827462058000),(828,1823994134176776196),(829,3318039),(830,1144031411797172311),(831,138550613024902),(832,19948751844240868136501252),(834,3318025),(835,16980500711),(836,1107986675550830740),(837,25389877416323669033009156),(838,468429889805295621),(839,12818325536),(840,544992186538844167),(843,130857387729111),(844,140203236565207),(845,123709890871443),(846,1040455223477985476),(847,3252517),(848,77380403053827703516528760),(849,572013783364026447),(850,8275485590897981956027835883208736),(851,127008023158934),(853,1148557008704381135),(854,15369609380),(856,3350823),(857,1769972931565568044),(858,986407079945846932),(859,1783483730447679532),(860,139104932913377),(861,1819512527466643500),(862,1842030525603495980),(863,968380035508904086),(864,16980582615),(865,1148544913673683120),(866,14352044320389790793794),(867,1769946542883889170),(868,139103590695117),(869,14499618272979467206722),(870,14794766178158820032578),(872,140751247114413),(873,1139537712673882164),(874,119861197504711),(875,17181909208),(876,77380661416341023655182433),(877,8301967182756507205777),(878,981897982156210240),(879,3318085),(880,16980582613),(882,3252551),(883,3318087),(884,17114800343),(885,14942340130748496445506),(886,127008962617540),(887,14610298737421724516418),(888,1130504671607119966),(889,999893686014886030),(891,53327656263688),(893,122060220809414),(894,999917327729803418),(895,53330676531248),(896,3318109),(897,140202632290476),(898,14905541226988472442912),(899,756685010740740136),(900,9335065932723052249140),(901,1026900988382969956),(903,1121518367436087494),(905,954843394345042004),(906,127008962543789),(907,864771401797632064),(910,138548264091780),(912,75565981279710529247117344),(913,1143994578694602878),(916,963850593599782998),(919,7969876220142590550098),(920,1008886589873487968),(921,810728206269186100),(925,1153061709118496993),(926,1139523969114079284),(937,1153045214430666945),(938,1745043),(939,66498890031568349148127273),(941,932341890627543180),(945,3984965149811403989012),(952,999903583431557262),(965,17114833121),(977,1108012517094375559),(984,1117012568181407864),(988,981897982156013608),(990,101159297933335),(992,569517103277352646072947966097),(1006,136900741767318),(1014,123616465476733269268643844),(1021,29140078370836),(1025,1153060608667255003),(1027,2150175606465433851069546549665796),(1032,382835107867820037),(1037,1071986467646316713),(1039,441403896880578610),(1045,1107989974287294614),(1046,51682885672982),(1048,5704687666),(1049,1148536666665402575),(1050,130857387319462),(1055,1130524467246309524),(1056,47831507533831),(1058,135805055565988),(1060,972894631594459269),(1062,130306355789908),(1063,9445872513349582553256),(1064,138549270413376),(1065,495453140528439366),(1066,15503335559),(1067,1148553160883421371),(1073,140200082030742),(1074,139103590695108),(1075,1139531116745236676),(1077,8412724196295184293984),(1078,1040450275608510614),(1080,1139529467276443853),(1082,122060287959175),(1084,990910679573176468),(1085,140203773083820),(1087,118210855846020),(1091,55528894308372),(1092,105015844151461),(1093,118761685926023),(1094,118761551667347),(1095,127005539819670),(1096,130857387475110),(1098,47834460618772),(1099,69825498669118),(1100,1564844),(1101,77380587521269540660576461),(1102,46733808001044),(1103,1144045712428294318),(1104,1153052360450875589),(1105,9445881522749001294014),(1106,16912670852),(1109,968375086901149846),(1110,9076816019291618558130),(1111,118761551667348),(1112,7969876198701979140116),(1113,125909249728676),(1114,9076816018191502762162),(1116,118761014722696),(1117,118761551667336),(1119,572010484829143110),(1121,2072749),(1123,66498779274566902011846678),(1124,77380329190271521301823638),(1125,35735604461585),(1126,140754603163873),(1127,16980025518),(1128,88515048620080),(1129,3837377684775725506565),(1131,101167217803412),(1132,572010484829167686),(1133,16980336855),(1134,139104864895040),(1135,2072750),(1136,463926291520200745),(1138,8707894651356564856914),(1139,3837377660034230853670),(1140,1148555359906676908),(1141,9445881521098727366875),(1142,936862535100989575),(1143,936844940499099784),(1144,140754200223957),(1145,9445868003702574022860),(1146,140204578291884),(1148,1108005919353659542),(1149,140750441873568),(1151,138553096519884),(1154,127008023109777),(1155,53330676187144),(1156,53329065590801),(1158,9076816018191838306482),(1162,121501739794500),(1164,136901345706132),(1166,10805649428),(1168,17249017982),(1171,139103590695076),(1172,382843355278901268),(1173,936845489248239752),(1174,46732801359908),(1175,1035953269896061033),(1177,139104933036216),(1178,69825297104947),(1180,572010484829044787),(1184,135255434215631),(1185,9408965512754617868478),(1187,47834460635158),(1188,1139512421825306709),(1189,1121513967375269952),(1190,7674624745369370738828),(1191,139103724568726),(1192,130857723101233),(1193,9371909852130196578344),(1194,1126035161941188755),(1196,138550545391637),(1198,17181909173),(1199,29139474219027),(1200,140754200477909),(1201,140200686035094),(1202,55531041890345),(1204,140754200477921),(1205,125909249466501),(1207,972895731307806868),(1208,139654956302400),(1210,140753461944496),(1211,9408843893572164190248),(1212,486445391383175204),(1213,127008694296791),(1214,118761685827731),(1215,1008905279020638229),(1217,314470321470415540720478142508),(1218,123709555245192),(1219,16711950520),(1221,9445872500154570481824),(1223,139103724568599),(1224,1139537711666036756),(1225,1153045214430691536),(1226,127005942497455),(1228,9076811516241478566038),(1230,1031445275242807444),(1231,1153061709118496990),(1233,6510092336),(1234,53329065574417),(1235,743151119899574340),(1237,936845490254913671),(1238,140753327890608),(1239,1031425481885761669),(1240,1108016912322150575),(1241,1153061709319438517),(1242,1107986675551035542),(1244,1040435979876737174),(1245,828761849185280148),(1247,140754603188429),(1248,468430992873930790),(1250,1071978770998018193),(1252,123709555261576),(1253,9335065929974743187604),(1254,15369781453),(1255,16980123822),(1256,9445881518900173586611),(1258,1040455223477338247),(1261,3173137230899041058820),(1263,572010485097603104),(1264,1153061709319692478),(1266,140204712845505),(1267,33551602663459632861003820),(1268,10805051408),(1269,1026917481862799460),(1270,9076811516241478312086),(1271,1117015317564457080),(1272,1139547059596730488),(1273,14905446628855839596585),(1274,1144034165945630846),(1275,936845490254913669),(1276,1153061709319880876),(1278,139103590449316),(1279,8043699247229109936261),(1281,571992889958408224),(1283,15503999151),(1284,9150521906049252991096),(1285,1117010915222388856),(1286,69827176046639),(1287,9335065933273747816608),(1289,17593662578695),(1290,4021795574921199894572),(1291,3837314625581896466439),(1292,9999482888),(1293,981902380337037398),(1294,1153061709319749847),(1297,9408947493957323702462),(1299,32039854998555396720312336),(1301,12483698857),(1302,3099395315889445421062),(1305,1148557009711120606),(1307,17114833118),(1309,21103644601263457654040081686669410348),(1311,127005137092758),(1312,1148557008100319422),(1313,32038858743756181790359570),(1314,139104261415079),(1318,138552894742660),(1319,127008962683044),(1320,1153039714992767040),(1321,123155436830816),(1322,46731995906053),(1325,7084364967106554347584),(1326,3837386691975785865248),(1327,136354073288824),(1329,138553432137854),(1331,486445941273698372),(1332,7674638256168252850309),(1333,184724061036560),(1335,140204712845487),(1338,113809185407112),(1339,2150165702038093121384051967574020),(1340,53332488609824),(1341,140754602811568),(1342,122408425186410819356295234),(1343,119688342092277903713206338),(1344,135255434059942),(1347,1121517267924459668),(1348,1004420928095387712),(1350,8523395679381877997718),(1352,7674633752568625479820),(1353,972891882479747205),(1354,1108004270019068111),(1356,118761216065669),(1357,8412688191693260423366),(1358,140202162454709),(1359,1153061709319676109),(1360,936844940499099788),(1364,139103656788032),(1365,1765480330611507246),(1366,4362444817),(1367,1148538315999994054),(1369,1153045214162182304),(1372,1153060609606852828),(1376,855785096015429767),(1377,16980435111),(1379,7305793433489248075808),(1380,990912328840544404),(1381,125909249466541),(1382,140754200355000),(1383,1121527164602957921),(1385,15503843494),(1386,6457112614906776092808),(1387,62568921720526574835605640),(1389,74357424264358696855126184),(1390,2211040168855196347782115659120706),(1391,1121523315238371524),(1393,16711868600),(1394,1031448024491663570),(1395,140752589611168),(1397,5704802357),(1399,15101255873),(1400,9224480049372071608498),(1401,990910679573217413),(1403,1153045214564942039),(1404,120960776315013),(1405,140202833838225),(1409,69825498636355),(1412,1153061707440578750),(1413,8449559153044570308740),(1415,1031443076219551892),(1416,1153061708313141438),(1417,140754602811582),(1418,9335065929424920166576),(1419,1071986467646333095),(1420,14227628085),(1421,1121518367436087446),(1422,140754200355032),(1423,141304223498304),(1424,1121518367436087431),(1425,123709689569415),(1426,16711950551),(1429,247613700556247612757293187076),(1430,139102651064525),(1431,88859885128367218314510342),(1432,118761148940424),(1433,15101255815),(1441,990910679572709523),(1442,9445804952206936891567),(1443,1013430876934627488),(1444,1013431976446263501),(1445,9224385468831423414426),(1446,17114800341),(1447,129757876101316),(1450,9076798003793396162710),(1451,88859885128368867581952006),(1452,127005942448278),(1453,968378385436033174),(1455,140204712960220),(1458,141304223744096),(1459,7859069662060277170216),(1460,1157564204535513140),(1461,35736879530001),(1465,572010484829167638),(1466,101166815166614),(1467,101166815191190),(1469,140204712976574),(1470,1107989974488645798),(1472,9445746396616225054880),(1474,1567303803656110161),(1475,572010485164728385),(1476,139103322087600),(1477,1139534415213011092),(1478,99517144924293),(1479,544992186539229222),(1480,544996034964398118),(1481,130855843766437),(1482,544994935452770340),(1483,35738288988177),(1484,1035953266741813289),(1485,1116968032187777040),(1486,123314344747336099095494722),(1488,454892702778163205),(1489,468430988847120391),(1491,17181909161),(1492,1153051260938985617),(1495,2150158270771006118239079124811820),(1500,2089213),(1503,140751381332143),(1507,1139532763596046388),(1508,981897982155816976),(1509,1153045214564819104),(1510,69826371084375),(1512,5704736821),(1515,1022438075987951764),(1516,16980582569),(1519,17614096561584327188230061121174118446),(1520,8412679160296561352741),(1521,32038674249289998237229062),(1522,1842018981268070406),(1523,16711868585),(1524,436899197473169440),(1525,1008926177124515936),(1526,140754468847821),(1527,9076798002144061571219),(1528,122060287959187),(1529,1153060608197394608),(1530,454892702778335252),(1533,119687567288493311217205314),(1534,104465954029703),(1536,17114652897),(1541,17114833127),(1542,46732801130504),(1544,122060287959238),(1545,1035947774888738918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751197 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc28c85950ad5 0x236c36a84030d92 0x1dec24e8a7f0dca 0x133429c844f0f12) (w 0x8f412d86d30f0e 0xc740f083130f22 0x75c2d6878303b6 0x68c3bf83550f1a)) (q (w 0x239218bc5230b02 0x16542a385cd0a32 0xc5c28483ef0b7e 0x96c1ab86d30f0e) (w 0xc741898791047a 0x160429181e103b6 0x1dfc0eb85ad0f06 0x114440141a38346))) (q (q (w 0x164c2e28bbf05aa 0x68c3bc865f139e 0xf2a0d1c58103ae 0x76e1a381d7810e) (w 0x126c0fa8bdf0639 0x13d428285070f22 0x152c11680970986 0x1e0c0ab885314ba)) (q (w 0x7843c4877b0092 0x1e1c28d836106ae 0x1cdc0d1878506ce 0x1de4596877f075e) (w 0x1ccc08c80f505be 0x100c2c384c103b6 0x14e41b488db0daa 0x2aaa04bc3550f1a)))) (q (q (q (w 0x141424d86cb1476 0x8b62fa8a3282af 0x2854339833d14cd 0x8b43c889df14fe) (w 0x165455681570986 0x13444298a5d0ad2 0x25c0a7815d0f06 0x1de40ed8733016a)) (q (w 0x2cb416f84c10efe 0x1b541d784030b0e 0x7843c4877b11b6 0x1e1c28d836906ae) (w 0xd543c6853906ce 0x25e39b81a30f0a 0x103423a87090a19 0x1e3429c878316d2))) (q (q (w 0x3f45aa40b586aa 0x197c13585c282af 0x214c2ca80970822 0x7841ab81a30f0a) (w 0x1e3429c83670f0e 0x55c36a423d86aa 0x1e3429c85fd0b0e 0x9ec126415786aa)) (q (w 0x97413282070606 0x10442e1824d8bfa 0x146c2a5819f012e 0x68c3c288530b2a) (w 0xd9c3c381e106ae 0x96e1aa878d0a72 0xce40aa8a270e41 0x11c422f84850efe))))) (q (q (q (q (w 0x188c0ab8a670daa 0x1dec2bd85870c3e 0x165c04b80990f12 0x1e4411e877904b6) (w 0x2d44298595045a 0xd5c0d1878506c2 0x14e41b3878703c2 0x9342df83550f1a)) (q (w 0x152c0cf80970822 0x1e1442985950a36 0x1e1c0f083570346 0xd543c6853906ce) (w 0x9a44d381e68133 0x67c4e0415780f2 0xe2419b851b02ae 0x68c3c281e100f2))) (q (q (w 0x10441b3878706ae 0x14e404c8461012e 0x9320abc3550f1a 0xd9c1b4825d0372) (w 0x25c1aa878d0a72 0x12144c1423d82ae 0x299c36a817708de 0x16fc2bd8587172a)) (q (w 0x1e441ad81f50b2a 0x96c32f86490ef2 0xd5c0f0877b047a 0x14e41b387870a36) (w 0x68c3c283550f1a 0x26426180970822 0x2d204bc1570eba 0x14e43c1839d09c6)))) (q (q (q (w 0x1e0a04cc3550f1a 0x26416a83990972 0x1e0c23a8b690482 0x2661aa878d0a72) (w 0x14e43c884f5178d 0x237a05ac3550f1a 0x2140ac81579542 0x26420182010e6e)) (q (w 0x15fc21c41778eba 0x1cc5f28383066e 0x10ac37d423d807e 0xe6c11e87330483) (w 0x29f426384cd0e3e 0x14e43c4877b0986 0x78404c80970f0a 0x9361aa878d0346))) (q (q (w 0x289c18e824917bd 0x24aa124c50703ea 0x1cdc1348079010a 0x277c283824907e2) (w 0xebc3c4877b02aa 0x13040ed824d0806 0x161c596877f02ee 0x1e3429c83af0806)) (q (w 0x1cf405a809906aa 0x146c2b540b5830a 0x271448285950f0e 0x8b20bbc3cd089e) (w 0x25c37d41858b4a 0x9261aa878d0a72 0x1e3405a84f30a71 0x13cc124424d86aa)))))) (q (q (q (q (q (w 0x2d41aa878d0a72 0xcdc56e8a668493 0x8f439980770706 0x1dec362839b0e36) (w 0x29aa11ec51b0f12 0xae405c86c70df2 0x174c281843702a6 0x126c263889713be)) (q (w 0x2dc07840b98c1a 0x54c48489a509a2 0x1b943ae81770e6e 0x1b34377823d0d26) (w 0x6143c884310172 0x113c3c4877b049a 0xfdc1e6809703c2 0x108c3bf842b082a))) (q (q (w 0xd543c680990a72 0x178c4a087870a36 0x1e1412485d9016a 0x13c411640978346) (w 0x1ac31a40998b4a 0x2d60ac857080d7 0x17f413e80f70541 0x1cc1b282be8173)) (q (w 0x2c6c061833082ef 0x1e3a0c2c70f1642 0xe424b4097812e 0x2a840fd4039888a) (w 0x2ba0d1c07f14d2 0x192454f41e18816 0x2bcc0c28a8683f7 0x23a20c2c42308e6)))) (q (q (q (w 0x1174353422d90f6 0x34c30a423d8696 0x18ec30c8a2a8493 0x854119424d8b86) (w 0x137447f42158582 0x6c3d54233968e 0xdac3d1425b8f96 0x10b4456425d8bf6)) (q (w 0xb5628f8aca8573 0x23fc103842d1169 0x160c2fd8941140e 0x9744b5871d04ee) (w 0x5a181c2d50a3e 0x14dc29a83c71282 0x147c2fd89b90516 0x31e160842d018e))) (q (q (w 0x17ec06382c70bd1 0x81a063c2770a3e 0x31c28f81b51596 0xb0456582748583) (w 0x31e28f85fb018e 0x1ca212ec51f04b9 0x31c12e87131292 0x265446742758552)) (q (w 0x25ac13a42c184ee 0x1c7213ac51f0582 0x25ac13a80c704ba 0x1604181425d8a3e) (w 0x147c12e83490a66 0x9d607e86a684bb 0xb062fd83710f45 0xcbc1a885a10025))))) (q (q (q (q (w 0x6542c0871c8607 0x243418185370a66 0x15540da82d5040e 0x31c13b85fb0ab2) (w 0xd9c28f825d0582 0x8c3b341b584ba 0x8c3f7425d8eca 0xcc1e542d58fbe)) (q (w 0xc4e2a882a48607 0x112218bc27b1111 0x1ec0168acf0bc6 0xdfc1c284110b6a) (w 0xd2438a407b88fe 0xc06329830086a3 0xbba1adc4e307cd 0x58436d42ef85ee))) (q (q (w 0xdc630b837c85ef 0x1a721bec0fd0915 0x17dc0f9439588ea 0x88610a822083e7) (w 0x279a1ccc2f90df9 0x56408d439b8ada 0x8362b0820c8237 0x137a1e3c0cd12bd)) (q (w 0x13420fccbdf03f2 0x157c40543e78abe 0xc0c35643e9902a 0x5cc29b43038b06) (w 0x105c21c83370512 0x8c0da878f12b2 0xd1437643eb8a3e 0x129c26e857c885b)))) (q (q (q (w 0x194430b88ea8863 0x11260118828886b 0xc6c0a789150a25 0x1e7c2b1875e88a3) (w 0x84c29d833708a2 0x16144d6824504c2 0x161440d4451860a 0x117e18488990b62)) (q (w 0x1c7403b834d0705 0x52407c80f306e6 0x13740ae811d08be 0x113c40a85630eea) (w 0xfac20680070046 0xba42284149874a 0xdc430b84db0c7e 0x105c0a486510bee))) (q (q (w 0x5261f5840d000e 0x23fc1a2839304a9 0x9362fb824d0b4a 0x7740e8830516f9) (w 0x1ab42c983931456 0x93427288ff068a 0x74620686510bee 0x2562126c4cf05a1)) (q (w 0xe3a12ac0cb057a 0x20a412682550d46 0x52420b84fb03a2 0x158c3ba87cb103a) (w 0x8c00383eb102a 0x43419b84908293 0x7464a38357112a 0x1c011814907d1))))))) (q (q (q (q (q (q (w 0x202c2b28774849b 0xb4645088f284ab 0x9340a4802305b5 0x1c12a866904ce) (w 0x9521b8c1490046 0xe3e0a480070046 0x3145f2833d1129 0x6ac16743eb81de)) (q (w 0x24d20d5c9590bf6 0x127c496833f090e 0x19e4386878f0412 0x3bc1f58117147e) (w 0x149419c80eb01da 0x22540e88437067a 0x6bc3e5881d082e 0x8da0e8c023000e))) (q (q (w 0x6ac5c6811706d6 0x1e9c0e880cb12b2 0x934206802309f6 0x8c405838f06e2) (w 0x8c42ab41178292 0x5262f985dd11ea 0x167c32886c30e76 0x8c414824d081a)) (q (w 0x45c22441ab822e 0x167c3288218822f 0x103412681ab022e 0x25ec1a283f2822f) (w 0x1fda0d5c3950722 0x1f5a0e8c7f511c2 0x9363f382378046 0x226044858b0795)))) (q (q (q (w 0x2d0a17ec2fd0595 0xabc47d433981be 0xdc62098a90855f 0xe3e011801b0fb1) (w 0x12e45c0801d0a21 0xe3c409865908fa 0x763f480230fb2 0x142c13183fb1825)) (q (w 0x11f432c83bf003a 0x8c3ec838f1026 0x12e432c89930fd2 0x1f641c7881308fa) (w 0x304a00ec7e90046 0x236c25c840702da 0x197425c8513003a 0x7600e815d09c6))) (q (q (w 0x179413d8323040d 0x46410a814a82db 0x1dd400d876484c7 0x13ec0ec84808647) (w 0xefe2598af8872b 0x2d2a1f5c5410da9 0x128c57243fb823a 0x16cc3224449884a)) (q (w 0x117e0a9874e88a3 0x2092230c2b10a51 0x44a237c395022e 0x11bc3ff84cb103a) (w 0x19cc5fd872e8227 0x3bc0318021093a 0x42c088843701da 0x1f2c40e8895066e))))) (q (q (q (q (w 0x113c2178483082e 0x29da23ec46f0ffe 0x141402683cf0936 0x115c1d98507105a) (w 0x1ffc20b87cb103a 0x43a1e7c0d508de 0x105c06287ed062a 0xf3c26484c50d4a)) (q (w 0x207423e80d5019e 0x11bc3ff84170f96 0x25d427788fe818b 0xc0416585a7060e) (w 0x1e9c0a9874f04d6 0x11bc3ff80c502aa 0x3140aa862704a6 0xdfa067c46f0ffe))) (q (q (w 0xcdc46c83570822 0x113c2178483112a 0x1ffc06281530e9e 0x33c414811308de) (w 0x33e0c881ec818b 0x44e23782bb0ffd 0x182a0f6c995059d 0x19941574307868a)) (q (w 0x3143d382af82b6 0xf3e4ae8354862b 0x26d4167447d818a 0x17c41aa82ab01d6) (w 0x2484265882d018a 0x31423787ff08fa 0x193c2cf86d888fb 0x100c10c88c8890f)))) (q (q (q (w 0x13bc2f0861911fe 0xc3458986410c7a 0x185c277863e8917 0x154c1af81b88923) (w 0x81c13286d086bf 0x1d3c1af82a504f6 0x1dd421c8b6b066e 0x169c24888ff0806)) (q (w 0xc3458984870916 0x201a1afc5f10c9e 0x20a4282832b0226 0x55408580eb06be) (w 0x105c3e5881d12b2 0x11f413f846f0ffe 0x121e0628775062a 0x10dc1a384990795))) (q (q (w 0x1b442c588a5042e 0x2c4c47f835f0806 0xc3426b849112b2 0x130c26588291242) (w 0x11bc3ff8417090e 0x11f413f80c50be2 0xaac3034217862a 0x824375860e86bf)) (q (w 0x3ac24e87dd0226 0x132c5f4810b0a0a 0x20740aa84611052 0x31423787ff0f96) (w 0x44e18a80d7042e 0xad415081ad0cfd 0xd5413b85f1042e 0x229218ac0c50226)))))) (q (q (q (q (q (w 0x44c1aa831501c6 0x2e344524315818a 0x17c415a83150d12 0x85c062811306aa) (w 0x1d40da81968227 0x205412a8351149e 0x267215ac7750ac6 0x6d40cb80370956)) (q (w 0xe0c1b188ff084a 0xd241a8842d056a 0x158c40a8255149e 0x1bea15ac7750822) (w 0xc1c47f842909da 0x1e9a183c39106ce 0x256408881550596 0x1c403a871d018e))) (q (q (w 0x168c3ff830700c6 0x3143f886970356 0x20542ff82b50fc2 0x31612a87750ac6) (w 0x9ec30d842515e1 0x281c4a0820711fe 0x10b41a8851f0bf6 0x205408987e1018f)) (q (w 0xad612a87750ac6 0x1f840da89591349 0x1fc40d587ff018e 0x2054062874f056a) (w 0x3163ba82550ac6 0x22aa063c59b0701 0x26c456d41ab84ee 0x996132828084ab)))) (q (q (q (w 0x22ca140c0771525 0xad62f18b0b005e 0x1d4a183c5851751 0x20d415243158cd2) (w 0xd8e041894c86ab 0xefa1c8c15d0a1d 0x1e415f43bf88f6 0x10444d542bf8822)) (q (w 0x5b414f441784d6 0x1dc067416d85de 0xbbe2748390819f 0x17021c8c47507d5) (w 0x286c2858587042a 0x10d42cf86ab133e 0x286a1f5c61116f6 0x1a2a214c4db09ca))) (q (q (w 0x48c55041c18382 0x118604681590296 0x8da237c65d1135 0xb0c06442378036) (w 0xe34103870b084a 0x514047808d0116 0x1d5407c870a8193 0x20c03f812f0192)) (q (w 0x326042812302b2 0x4be26e84e70719 0xb0e27984ed0719 0x32604188990191) (w 0x8d61fe82350161 0x16bc12180a507d9 0x8c40540a5901a 0x1f5c04282c30fce))))) (q (q (q (q (w 0x4c408f42438192 0xe34103870b0c36 0x20c047808d0116 0xb0e121807f010a) (w 0x8d43fa8b730149 0x14c02e805b0fce 0x3ac1c6870b01f6 0x53408e8119040e)) (q (w 0x564161814b0ee2 0x1f5c03f80850106 0x20c44c82430192 0x23446f880a80b7) (w 0xf041ef838c814b 0x4cc10a8493015e 0x1fd4204812e8193 0x2a40578063120e))) (q (q (w 0x32c17e82150f3a 0x56405281470192 0x1a6a064c11900b6 0x6043ce40fb87fa) (w 0x18c07d87f505fa 0x98c09980a9015e 0x3ac09f81410186 0x46402d81590192)) (q (w 0x3cc052814480b7 0x16e02d811902b2 0x29620585870795 0x14aa004c0090f8d) (w 0x25f41c0887500ea 0x17e41b3840f08ea 0x32611e8384815f 0x3ee3f881130fc1)))) (q (q (q (w 0x44a08cc0e51091 0x82c33b41138046 0x4fe18f82da825f 0x21fa0a0c4dd07f5) (w 0x47e30b84eb023e 0xdfa0a3c4af10f1 0x29e423b418186ca 0x8d623884688417)) (q (w 0x25a121c4f30df5 0xd9c54c4263854e 0x2e5409f87d8854f 0xb0e3b287d702f2) (w 0x35c3b387630fcd 0xb0e33482c3022e 0x15ec161813f125d 0xab425b81db0606))) (q (q (w 0x2bbc1a3840d0cd2 0x4fe0b8827f05be 0x4fe09f81f7012d 0x4fc0b8c4af0629) (w 0x11340168984827f 0xd2c23d80130946 0x3ec334847b0cce 0x4fe16f8aef027e)) (q (w 0xe820fbc2df01f5 0x5400b832f0662 0x19a455942c388f6 0x14c14d42db88f6) (w 0x58c16d42fd80aa 0xc520b1c1f70586 0x4fc0fb81630946 0x1174198837e827f)))))))) (q (q (q (q (q (q (q (w 0xdfa0b1c0ff01ee 0x1b5400a8017065e 0x11d41cb816309b2 0x2bbc09f41638bfa) (w 0x51e23d8146827f 0xb0e3f481170fb1 0x4fc577817103ed 0x5c616b8096827f)) (q (w 0x1fa20fbc6d508d9 0x14bc3f242d7871e 0x8d62fe823485b7 0x28b211bc2370fcd) (w 0x55433743158772 0xe0633c8704863f 0x78a1c2c47901f5 0xe543ff41e389de))) (q (q (w 0x160028096871b 0x2b7a1c7c6c10719 0x23c411e82970b6a 0x258414681d8852f) (w 0x8c0dd821683b3 0x7641c787e50faa 0x25fc46541d98bda 0x8443ea874304fe)) (q (w 0x3ac15881af0c56 0x5a60ec876902d2 0x1da40b481830f35 0x9dc0f6416983b2) (w 0x5a404b81838556 0x12dc253801282d3 0x5a435c839483b3 0x2b0c2d1835482d3)))) (q (q (q (w 0xa8c07588df0442 0xc7c03687410822 0x9743e9894b02aa 0x258423c80fb0016) (w 0x257404b81690bda 0x2e5668b1d174e 0x7b62d0836d1121 0x1722108c34715bd)) (q (w 0x195c3d34217836e 0x1d3a110c00b0cca 0x18c03681350822 0x195c0b48775063e) (w 0x25c5f384790016 0xcca0c1c2210306 0xb040d985b50422 0x11942f184f3159e))) (q (q (w 0x60c07e886d11f2 0x3ec23c836712fa 0x2c32b81690bda 0x2c32b87f08307) (w 0x85c108c183052e 0x1724108421782d2 0x1d54197421182d2 0x85c158807b0696)) (q (w 0xa4c00585ed06ee 0x24840c181690422 0x1c4391400b8016 0x11cc222407b80ea) (w 0x109435a41698846 0x234187814a8307 0x10041fa86dc8297 0xfd459181f08423))))) (q (q (q (q (w 0x8c3cc42178802 0xb3c04b42218f2e 0x11fc23c87d28527 0xb0623f8384852f) (w 0x1f9a167c4ed17d5 0x10ac5f7430f89c6 0xe242138216863f 0x85e1a4844915ca)) (q (w 0x111a1a3c4bf15f1 0xe630984a90072 0x1ee2163c2c70c39 0xd5626084ad0132) (w 0x25da1b6c5bd012d 0x13dc28e437789ee 0xc8e0898322870b 0xd7212ec25d0ee9))) (q (q (w 0x39c04b4389879a 0xe56203846e81cf 0xe862d38b450c79 0x1ee21dcc1130ecd) (w 0x2ebc14243df89e6 0xc6418e82270aba 0x207400d87da87eb 0xff65e581b287f7)) (q (w 0x10c40d9808502ad 0x584209865d0866 0xb8404b41578972 0x6ce148809682c3) (w 0x25a148c82b012d 0x38c04b42ab8556 0x37606e809681c7 0x25a074c0e9012d)))) (q (q (q (w 0xaa404b418d831a 0x9de13b80968553 0x25a0c7c18f012d 0x65404b41938326) (w 0xade13f82b6832b 0x25a0cbc27f032d 0xa3c04b428b8516 0xb861728096851f)) (q (w 0x25a172c689012d 0x258c04b44019232 0x111e4dd80968813 0x25a224c8cf012d) (w 0x26d404b444d9366 0x9e613c809688bb 0x25a234c6bf012d 0xb2404b446f948a))) (q (q (w 0x11ce54e80968593 0x25a0ccc199012d 0x9fc585447d935e 0xaf615e8096890f) (w 0x25a245c8d7012d 0x296c04b44938c52 0x12b64dc8096893f 0x25a257c96b012d)) (q (w 0x181404b405180a2 0x3860708096898b 0x25a019c27f0065 0x6d404b44c98b12) (w 0xc0e13f8302836b 0xad20d5c1ab012d 0x2e3404b427f84fe 0x25e1af8096856b)))))) (q (q (q (q (q (w 0xcf619e889d1741 0x86010801f1251 0xd7e3ef800b0fb1 0x133e06c88110511) (w 0x134607c80f30e51 0xd7e1af80230fd1 0xa4a09ac4750269 0x11c4419414b8296)) (q (w 0x5745e544df8846 0x10c427483fc89e3 0xb7c13743fd8ca2 0xd6c3f844ff889e) (w 0x9ba281c7e10ffe 0x14fc16f879706b6 0x61c062426f8a06 0x61e09f87fe818b))) (q (q (w 0x9be13784ff0f4e 0x17f415689ed06f9 0x26621bec4e301fa 0x2ba281c0fb09c6) (w 0x1b43a78439066e 0x35c02c81cd0372 0x140c2f3841516b6 0x534062837d0eea)) (q (w 0x17f407e846909c6 0x3ec3ff87a710a2 0x9bc16f8059885e 0x2d6c14081b8815f) (w 0x8440f883670bce 0x2d5423284670666 0x11d4599846b17e2 0x1e6c27185fd01fa)))) (q (q (q (w 0x10bc02c80af0442 0xbb4113822b04de 0x6ca02cc2e90446 0x87c0cb40af8bb6) (w 0x5360c7853a818b 0x7fc2d389f90fe1 0x8463cc86530596 0x2c3a10fc4b105b5)) (q (w 0xd2403b802d04fe 0xe7421683728443 0x1cc59880148447 0x10942438333139a) (w 0x11141dd83390bc6 0xfdc0bb426f8692 0x109c11784870666 0xfdc0c041778692))) (q (q (w 0x54c4584181802a 0x1cc41bf84110032 0x2c3c06580df0662 0x604259849902ee) (w 0xd2413784bd0956 0x9fc110865a84ff 0x8861a4826f0956 0x8bc0c084af0745)) (q (w 0x22bc58781830bc6 0xd2411080e101ce 0x1154102875081c3 0x14240a987411792) (w 0x39c564418188e2 0x886208845e840b 0x26943a084cb0ea1 0x32c283845512a6))))) (q (q (q (q (w 0x88424c8425133a 0x100c1fb84110302 0x886070847107de 0xac45980c50a65) (w 0x100c1a482210b36 0xccc1b640c587ee 0x100c2cd8015002e 0x1264062820507ee)) (q (w 0xfbc07083490302 0x3161fb84030822 0x12a40a98a191339 0x286c3a085e300da) (w 0x160400d85330ece 0x3842388349018a 0x3161fb84030822 0x117c00d81530e81))) (q (q (w 0x53402385328303 0x5361a4858113fa 0x23fc26584551051 0x141c24c814d0fe2) (w 0xfdc20183ef0a12 0x11c42088181018a 0x109411740c581c2 0xb6c3ff414d884e)) (q (w 0x11ec23880c5040b 0x11c410240c581c2 0x8be03988ec8443 0x194c2c9426f8746) (w 0x11ec110427f84ce 0x16cc4a1422181c2 0x14c15242818922 0x81a029c38300aa)))) (q (q (q (w 0x13dc1f68857012a 0x17402f40558b4a 0x16140c9853a80bb 0x2564a0814c80bf) (w 0xddc18284510599 0x175c51142cd8eee 0x5de212817686db 0x14140a787c108bd)) (q (w 0x99c3f884cb05ea 0x33c0ce816c86e7 0xec17982ad108a 0x384238842f06e6) (w 0xd241c98221018a 0x12ac47f40cf84ce 0x194c13f8a7b02db 0x33e1338499019e))) (q (q (w 0x314067858105b9 0x96444f8382819f 0x19ac2e285bb03be 0xe9c0ee829c83bf) (w 0x169425e802a83bb 0xc1425581dd0b7e 0x14ec2eb85e503be 0x31423d8533169e)) (q (w 0x33c25f83490726 0x1c720eec0e108fe 0x125447f822f0eaa 0x2554137816c83bf) (w 0x160c0c881df0a62 0xd2406284bf03ba 0x1fc45c387a682db 0x5b42fb803b0323))))))) (q (q (q (q (q (q (w 0x38424c8471085e 0x33e0678221097e 0xe0c092812b02dd 0x1d5419a8077007a) (w 0x12ac0154125845e 0x22cc2218899024a 0xe4c0ee8583019e 0x33e06280e10692)) (q (w 0xac2d284f711d1 0x27fc19a41258956 0x9ac20b84ab0eaa 0x14143d3814f08be) (w 0x4ae24c84cb170e 0x1fc409581251051 0x14ec2c285dd08e2 0xd2435689fd1166))) (q (q (w 0x1412092c0e10442 0x1fc42658a750302 0x11c40cb802f0066 0x49401d8499019e) (w 0x191c0708221085e 0x4ae0678125032e 0x2b43ba89090e9d 0x14cc14f85b901d6)) (q (w 0x19141b682b70bc2 0xf941f1870309ae 0xc142fb84ab0026 0xbc1c182230256) (w 0x11c41a481970022 0x38423f8221018a 0xce06781250066 0x194c31c82b715b5)))) (q (q (q (w 0x49410d8032815b 0x12640c84033897e 0x16544a840cf9052 0xc4c0cf85490392) (w 0x14642b184d11132 0x5cc0ca87670bae 0x27f400d82d70a66 0x5c415e80cf0b02)) (q (w 0x31423f8471036a 0x17c07084430442 0x1c72067c3490066 0x23fc3aa805500ba) (w 0x10f426284af092a 0x17c182827701c2 0xc9401985f70692 0x4962c180c5019e))) (q (q (w 0x1414261812d0295 0x49c100874f02aa 0x189c09285dd059a 0x110c15e805f0bee) (w 0x126401980cf064a 0x160c1a480e10442 0x33c19281710f4e 0x159c01541258066)) (q (w 0x177414984bd0956 0x17dc1a481250a66 0x2b5a019c0cf0066 0xadc015826b02be) (w 0x17741eb82810e9e 0x1dd4459853b134a 0x38423f8349032e 0x229418685f70442))))) (q (q (q (q (w 0x9bc47f40cf864a 0xd24067875508aa 0xde406580c5064a 0x48411640cf81c2) (w 0x48630b84ef092e 0xc94067805511fd 0x38421f8121018a 0xf6202ac5f70066)) (q (w 0x1ab418181ef0186 0x3141a48055139a 0xdb202ac30d0066 0xe0c009823f0b4a) (w 0xb452786ad1166 0x48402a8011006e 0xcc06284710692 0x15618680e1087e))) (q (q (w 0x84c5c980ad0b89 0x1614299853b0bca 0xd240ff839306a2 0x17dc06280e108fe) (w 0x174029405580aa 0x17637b801880a7 0x172056c939050d 0xcc41c182bf00c6)) (q (w 0x88406580c501be 0xd242998585032e 0x1fc202ec8b3006e 0x1cc1c18357015a) (w 0x16042c2819700ba 0x14cc0b980370076 0x3141a4842f1166 0x11c402a80cb0442)))) (q (q (q (w 0xd24023403781c2 0x14a023c0370066 0x37c19a80539132 0x161407285e50bae) (w 0xd2401b80470a76 0x22fc3f84037818a 0x8fc1f288e90076 0x44017838306ae)) (q (w 0x5dc2c085851282 0x17642ef8415029a 0x26744598533139a 0xd24217803717ae) (w 0x88406280e108e2 0x14c19940118066 0x267425785d9084e 0x17c01980c517ae))) (q (q (w 0x39c00882770692 0xa3c4ce40118022 0x27f429985e3097e 0x441a488250b02) (w 0x2092019c0e108fe 0x38423f8011097e 0x160412b8532806f 0x11fc0088349104a)) (q (w 0x5cc01b803301c2 0x444fe88248067 0xd2401980e108fe 0xce206850e8023) (w 0x1944584403782ba 0x124c03f875a8077 0x14e27683de808f 0x2d9a02ac4bf0ee9)))))) (q (q (q (q (q (w 0x304579805310ea 0x1dd4238887100aa 0x14e19187670846 0x14c3b9828d0ee9) (w 0x14e02987730be2 0x2f8a02ac5f1012d 0x195c427404f809e 0x17e029825c80bb)) (q (w 0x237a04bc4e315ed 0xfbc2c08595162e 0x3f418981550a0e 0xc4402f85fd05d2) (w 0xb82056c77500ba 0x30e31885cb1062 0x55406180ad0631 0x2b602987650eea))) (q (q (w 0x1da404bc65d012d 0x2b602f8775015a 0x2b4061c66d0ebd 0x1ddc5af8774815b) (w 0xfd2056c0ad018b 0x24a2067c2e101ae 0x14cc29a833702e6 0x1743ba40e181ae)) (q (w 0x283411283bc8243 0x49e32e8af6824b 0xec4189826d08dd 0x16fc2fe80fd03f2) (w 0xc6412282e905d6 0xfbc1e88501063a 0x1d7c2ff87610ede 0x14c3b284c70cda)))) (q (q (q (w 0x93c05a87348257 0xbac35e412d8412 0xc645ce812d05da 0x13340aa8509063a) (w 0x1d7c09387690256 0x1d843b7866d0b02 0x14c3b280ad0986 0x4843b940ad8eea)) (q (w 0x17e02f80c5015a 0xf2049c09300c1 0x15cc38381950262 0x14c3b280cb01ae) (w 0xec425d403d80be 0xde401e40ad8876 0x1bec233837506d2 0x105405685fd01fa))) (q (q (w 0x1d9c26184cd0052 0x2e1c28489df0a0a 0x17c24c85230ede 0xa6029876502aa) (w 0x1ddc02f83550ee9 0x14c3b283b90052 0x198c24040298186 0x14c3b281170ee6)) (q (w 0x58a01ec0290ed2 0x10341cb81d9096e 0x1d9c014876900be 0x7e437f4029807a) (w 0xb843ba403d867e 0x1dbc10580d700bf 0x1d7c0aa80290ed6 0x2b602987650cda))))) (q (q (q (q (w 0xcfa01ec6eb0079 0xfc431b806f0d0a 0xcf4020803d07a6 0x35c15181110142) (w 0x1dbc27e81f500be 0x277c014876b0ec2 0x1d9424e875f02aa 0x1334067402980a6)) (q (w 0x12743ba80290a0e 0x1d843b789df015a 0x1d94336875f02aa 0x29bc46f402980a6) (w 0xa43bb8775007b 0x17e25c80968053 0x12425383911821 0x25e23a84e302ba))) (q (q (w 0xa43b480ad881a 0x30e06c833c8053 0x14c3b280290771 0xf744c589f48053) (w 0x1cfa029c47508a6 0xcac1c040c582ae 0xaa45bb8292819f 0x3c07182b481b3)) (q (w 0xb44b740d981b2 0x1f8c01187f2805b 0x1cfc01187408243 0x4b65d180ce8257) (w 0x195c36b80d7052d 0x1f4a0abc2890263 0x14ec24c8441014e 0x5cc5f0858100ba)))) (q (q (q (w 0x195c36b813102ae 0x17632b83cf0376 0xa2098c9cd1435 0x4c202ec05d17b2) (w 0x2ae42ee86130866 0x4c60ae865d0972 0xa20abc2670051 0x23bc1494163831e)) (q (w 0x5be0f4802882db 0x1b520bbc4f3059d 0xda42118b2d0072 0xbac12586bc8073) (w 0x6065018319063a 0x63e0aa88cd0fc9 0x9dc14e81a90525 0x8c40f041918552))) (q (q (w 0x2a20e4c293011a 0x2a6046807f00ea 0x4ee27b86470275 0x218a0ecc2770475) (w 0x76613b81d90552 0xe145f580850391 0x1d0c186800d03c6 0x5440a7827703b2)) (q (w 0x124c05441c982aa 0x2a63a18a530526 0x76618685f70321 0x124c08b82ab1411) (w 0x2c4425983fd04aa 0x194401d8afb0826 0x17dc13b80190e52 0x4a0ecc1d9061a))))))))) (q (q (q (q (q (q (q (q (w 0x194401d84f10922 0x3e407981d909d2 0x2a42fb830d01fa 0x53c0a881550392) (w 0x2faa0e4cc010153 0x4e402381a30816 0x4ec293814b0c32 0x38c00387d508aa)) (q (w 0x1f94529807f10d6 0x5440aa87430ffa 0x3f40da800b029e 0x2a40e4830d00a2) (w 0x9dc4478292808f 0x1cfa023c0a9008e 0x1463a0874d022e 0xc2406d80f91581))) (q (q (w 0xa4c3aa844b015e 0x2a62ec84b301ce 0x17f405482e101f5 0x1fc55082928153) (w 0x3e40798713015f 0x3ce0b088990522 0x134409dc45d0525 0x104c0798117015e)) (q (w 0x2a42ff814f00a2 0x6440cc40af82a2 0x12cc07382930612 0x2be0548277015e) (w 0x4ea079c1611131 0x2a4057814b81fa 0x2be0aa87428153 0x8120a5c5fd0295)))) (q (q (q (w 0x2a6054814b02aa 0x5543fe85f10275 0x2b5414e413b8152 0x1fc44c8293005e) (w 0x17c407184470366 0x4ec0aa87fd14a6 0x53c13b8151015e 0x1fc1b8402f8152)) (q (w 0x261c007407f811a 0x2a4017829300fe 0x261c3a6413b829e 0x2a409d814b82a2) (w 0x2a40a5413b805e 0x261c017414b805e 0x15c04280aa8323 0xd8c44c811b05fa))) (q (q (w 0x1ec2055c4130116 0x6e40a08aa1010a 0xbdc06c85d50bb2 0x104c14884ad0536) (w 0x52c0c880f30156 0x53c054802f0276 0x23e40f88466805f 0x2ccc23584750a82)) (q (w 0xcc437d40a989c6 0x3f413c80a88157 0x17a2054c14f0bfa 0x51400b83330532) (w 0x21400a802b058e 0x1fc27384dd0246 0x2264230808d06e2 0x104c13b81610526))))) (q (q (q (q (w 0x11c0a7802f05c2 0x11e27380328057 0x21c01a819b1791 0x3e409c80190266) (w 0xd63aa80e70966 0xa9409985d90791 0x13740a1813d1792 0x9dc32180350066)) (q (w 0x51201ac0e70966 0x51c5e4407f81e6 0x39c0a7807f023a 0xefc00c407f82a2) (w 0x11c01a807f01f2 0x53c01580510eaa 0x2a40a8802f0556 0x6417087fe8033))) (q (q (w 0xbd4014401982aa 0x6c37087b08057 0x1c741cf83a90746 0x32c25f844a805f) (w 0x1ca42388620806b 0xccc38e832f005e 0x7dc2618ac6805f 0x42c08880eb00c6)) (q (w 0xcc416f871702aa 0x1c4c06b832f0666 0xea4017841f0bfa 0x11e1d1839f0e3a) (w 0x107c02383f30e61 0xe7c1d1871d005e 0x44c12d40478752 0x1fe08983fa80a3)))) (q (q (q (w 0xdba043c4e10851 0x3f4268408d89e6 0x36616b835e8153 0x2ba079c4e302ed) (w 0x57c20b40af82a2 0x48e23d854e8237 0x2c5202dc05b13d5 0x192c1f5413386b6)) (q (w 0x49611481248273 0xf9a010c0d50041 0x98401440d58a36 0x4f60c480288277) (w 0xa20a1c2b10051 0x9a40144145855a 0x57e12c80288297 0xa203cc0790051))) (q (q (w 0x634014407380e6 0x626154802882ef 0xa20c6c1a90051 0x6bc01441918362) (w 0x62e0c580288333 0xa203bc0770051 0x6b4014419b83a6 0x6a60f280288347)) (q (w 0xa20d6c1eb0051 0x6ec0dc402983ce 0x65e0dd8196835f 0x107a0d8c1bb056d) (w 0xbc1d183a90156 0x2ae38e8333073e 0x2a400281890de1 0x8c05584c301e6)))))) (q (q (q (q (q (w 0x107c2fe85e90e26 0xe7c01783a30752 0xcd4264872304ee 0x219438e80470666) (w 0xbe38e832f066a 0xa72023c1990ab1 0x11a055c5f713a2 0x63416540478bf6)) (q (w 0x51407e82f90536 0x2f42e88a168373 0x50c05140bd8506 0x6ee42080ce8147) (w 0xa1a0e4cb911015 0x74e069810d003e 0x2caa0ecc1990051 0xedc1a041dd8ba2))) (q (q (w 0x7860ee828483bf 0x44408580210082 0x7963aa802e83c7 0x303209ac40d0269) (w 0x19e2021c6910086 0x119a0f3c5ab0a86 0x27bc0f4c46d06ea 0x14ec29a83450bae)) (q (w 0x7ae29d834d1416 0x9cc020801f13b5 0xa8c14482850222 0x8c170801f81ae) (w 0x1e9c36087988047 0x19244df41ef855e 0x5fc00d80d883e3 0x37c01740d9889e)))) (q (q (q (w 0x13408640df81ca 0x191c57c4045808a 0x2abc255811e809b 0x2242072c4df009a) (w 0x32208fc36b0322 0xf541ae40c986ce 0x7de1a288b88323 0xb20fcc1430c0d)) (q (w 0x8e40d7402d8062 0x9f407b80b9053e 0xa8418b81ac8063 0x58c24540b98536) (w 0x6be0cc81ac81ef 0x24ca0ffc56511cd 0x2e40b742018be2 0xba05cc1a300e6))) (q (q (w 0x132c04d4205809a 0x826008848c8137 0x189422483c10741 0x2872105c6110b0e) (w 0x2faa109c2db09d6 0xb6c04c821303e2 0x4f401442138ffe 0x4f62cd8a928053)) (q (w 0x202a08fc59f023d 0x15e407d421b8022 0x6340554221885e 0x441f440ab8b4e) (w 0x12d425283f28447 0x8a616f8796844b 0x6f2116c0d70769 0x129c47f86d50b4a))))) (q (q (q (q (w 0x6f62708af7096e 0x52636182190291 0x5401742198b3e 0x185c009c013002e) (w 0x17d4270803b0c7e 0x128c26d8512802b 0x14542728012802f 0x11ec091840d002e)) (q (w 0x163c0c58534802f 0x68c07f81aa8247 0x14b43cb40ff8312 0x19240c4844c8357) (w 0x8c60c48472845f 0x84a11cc489103d 0x2052109c7ff0c92 0x1244009401d803a))) (q (q (w 0x8fe328803b0477 0xa12127c08f0025 0x55400f425584e6 0x966575844f04af) (w 0x96e313825314a1 0x12212cc21304b2 0x2641124049881a 0x13843288af7037a)) (q (w 0x1f8212cc259037b 0x3ea12cc259007a 0x96612c825d9772 0x1952130c78b01f5) (w 0x2c4c11d4267869a 0x8ee186864903e2 0x2cba134c4310025 0x9be28d80d506ba)))) (q (q (q (w 0x3ea118c2590461 0x8be12c8231045e 0x59c1c384a70721 0x11d42078079013e) (w 0x8c62758012813f 0x96614283210215 0xbec0a280ab0595 0x8be11780ab8ca6)) (q (w 0x3ea13fc4ef0025 0x101c00942819816 0x267c2ee821908b6 0x86621a865109c2) (w 0xbc120837917e1 0x1b22120c07500e2 0x1d413342838a3e 0x12741a04195832a))) (q (q (w 0x10e2133c43917ea 0x268c10942878682 0x44c12d8210851f 0xa4611087a684b7) (w 0x94c52889e50441 0x189c089828f0422 0xa3e4e680128443 0x15943fb81b50fe9)) (q (w 0x1a643ce42998ac6 0x8ac0d342a583e6 0x69e0bc88e7039e 0x159415285790f3d) (w 0x44c10841cf8ac6 0x26410582308457 0x2662fa86491482 0x18fc30b84f10025))))))) (q (q (q (q (q (q (w 0xec32885f509c2 0x8c6278823e8417 0x88432882e909d2 0x52432642218bee) (w 0x52620686510b3e 0xa3a11fc13f0f4d 0x18fc5cc85dd0c2e 0x8bc2fa84e10432)) (q (w 0xb0a01dc03b0ca2 0x8bc2b1803b0292 0x88437f82128077 0x94c4f082908293) (w 0x94e0a482198c4e 0x94a12dc2f904b5 0x1bfc3f24253861a 0x1c11082530422))) (q (q (w 0x86612d821884a7 0x194400a88d11795 0x94c110830d09c2 0x18440c7831a802b) (w 0x1c110801501f6 0x84200ac2530ca2 0x94c00a80070416 0x302c4054015861a)) (q (w 0x63e11785650d32 0x73e11581cf045d 0xea0a4c0150292 0x560a48015061a) (w 0x943138bd103f9 0x84c1e2824b048e 0xee1178015000e 0xd8c4fb808b005d)))) (q (q (q (w 0x104413c8159016a 0x189c04c874f14c6 0xec00a8251048a 0x97410c830d045e) (w 0x20543248bf28077 0x73c12887470822 0x8bc01d85631732 0xa0200ac015048a)) (q (w 0x5601d8015031e 0x5600a8261037a 0xee00a8a370fc1 0x17dc45181f104fd) (w 0xc3400a87e10c92 0x5e405e40158076 0x194418682308077 0x76c0cb408b8bee))) (q (q (w 0x2d61e680128133 0x39443f888d0da9 0x118c26f8471009a 0x5421185f508e2) (w 0x93c05840bd89ea 0x52c058c1590166 0x5261ff801281cb 0x2ce0a580b30162)) (q (w 0x23c1b184f30de5 0x23e0ac80fd07fe 0x52e2fe80310e45 0x2ca0c7c1811739) (w 0x1f1c01140b382b2 0x1d32011c6c102aa 0x39652f8b9b01ca 0x65e01189f10fbd))))) (q (q (q (q (w 0x113c32b82970c01 0x20940cb85ef0046 0x81c13d829e8047 0x17bc0fc41979132) (w 0x4a011c02308f2 0x22404c41bd89da 0x266279834e8113 0x3820e7c9f11049)) (q (w 0x1ab2070c51f0b02 0x63a044c3450112 0x160404487b1079a 0x55424c89651012) (w 0xf441388db14be 0x73c3ef88190f8e 0x24a2044c023104a 0x163405a418f866e))) (q (q (w 0x2a1c36087e0816b 0x22444384990196 0x2640b441db8046 0x12643f0880b030a) (w 0x2660ed80890d82 0x18c04781f70025 0x23e44d281110e9e 0x35c2f782c101fa)) (q (w 0x259436081551016 0x8e01180890132 0x6340cb4089871e 0x2661eb829b0246) (w 0x1ff424c815d0091 0x7bc011c0890046 0x13cc0094089889e 0x8c04488dc8247)))) (q (q (q (w 0x4a011c089104a 0xa2044c4bd0956 0xd84063402980ee 0x13403b834b074a) (w 0x29619b80a4809b 0x444032806900f9 0x113c46d80e50546 0x35c0aa87c70046)) (q (w 0x1e940e787df104a 0x812032c1b90ffa 0x17f43aa888b152a 0x7aa03ec4710846) (w 0x174420a892d02e6 0x160406b8023086e 0x209406b86751012 0x19403e87df0046))) (q (q (w 0x11ac26c801280cb 0x17c03240e588ea 0x1b540994065904a 0x11d432e84531712) (w 0x3f444c80988267 0x23604683a28133 0x223413e82b90da9 0x464017897d0672)) (q (w 0x4421185211116 0x5a623c85ef0016 0x616032844f03dd 0xbc36a80630279) (w 0x21d418f84650222 0x141407584c311f2 0x17bc3f080d70216 0x5a4360815508f2)))))) (q (q (q (q (q (w 0x1b040118185071a 0xdc3fe402380ca 0xbba01bc4c30996 0x10445044065881a) (w 0x5a60a98a12827b 0x209209ec13d0e99 0x28da0c2c7a505be 0x28fa0cbc1fb09aa)) (q (w 0x28dc41341cf8332 0x1fbc41282d5006e 0xc6201bc0230986 0x20643e3810b0252) (w 0x55416a80111012 0x8c3f78825030a 0x1a603486788253 0x76e0bc85610259))) (q (q (w 0x20940948bb9104d 0x197412f86a08253 0x12fc09487fd081a 0x4a6011882505aa) (w 0x22a0f2c3bf03c9 0xd94049408b89d2 0x18404888de8127 0x24c3d8818306ea)) (q (w 0xd2c197800f0346 0x18c46387550686 0x5540658037021e 0x4a406b87df097e) (w 0xde0c280230fde 0x18618c8aad067d 0xc7403082450279 0x1f1c01b80ef0cf2)))) (q (q (q (w 0x55406680d31032 0x209c01187ef0eaa 0x4a406b87df030a 0x55406681da806f) (w 0x1f1c0bf8813006e 0x1f7c00888091032 0x1fbc413812901ae 0xde41281850046)) (q (w 0x51c0ae80570a1d 0x32c01b87fd081a 0xde09480d70fbe 0x4a406b81970fbd) (w 0x155a01bc825006e 0x167c0cc855b0cc2 0x1743f840578bee 0x1dc039802e80bb))) (q (q (w 0x1de07c802e80e7 0x172048c0110fcd 0x8ea049c0370046 0x50c30141298bd6) (w 0x3ea09ec0370be2 0x4f432b80230146 0xf1c096413d806e 0x60e0bc8561025b)) (q (w 0x17c4005828d1029 0xa343d3400b806e 0x61601b82af0be2 0x202a0cbc6e1006d) (w 0x4f40cb80110306 0x10840c281550016 0x2e04984cb1606 0xdc00581970719))))) (q (q (q (q (w 0x2c08987968017 0x60e01b82af0126 0xcec3d587db019d 0x55400581131082) (w 0x4f6049813d0306 0x17c43ea866312d1 0x44c09e800b006e 0xdc2f8816b0126)) (q (w 0xdc2f882d90017 0xdc094800a827b 0x2e09e802301f6 0x2e00581130125) (w 0x2052011c4dd0025 0xb7c3cc403785ae 0x4a611487e08127 0x13e2a3804f0a91))) (q (q (w 0x1fc209ec18d0539 0x2e2c3f1416b8126 0x2ff20c1c0cb01ae 0x2f43f44185836e) (w 0x4ec0e74197902e 0x276c1e3817303b2 0x2f43f841b781d6 0xac01b41d99052)) (q (w 0x1fda015c00b089e 0x29fc035401d803a 0x2f43cc406b8e4e 0x2f440041db8f52) (w 0xbb437f41ef8fca 0x4c411b41f1824a 0x84c40041f78fca 0x2f441041f98016)))) (q (q (q (w 0x2f43e741fd8fd6 0x2ee43f942058f5e 0x2c05e8182840f 0x82e29787fe8307) (w 0x7e2108c01b0189 0x60e00581d90306 0x302109c2ff0215 0x10ac03940c1897e)) (q (w 0x10342718463070e 0x8661b385f908ea 0x88640680bd0fcd 0x24a115caa91029) (w 0x8c6114822b04ea 0x1fc411dc1b90f4d 0x2ca118c231049f 0x2a34276807980f2))) (q (q (w 0xb7c0cc80fd0e72 0x24c1b3801f02a6 0x2ce1158231049e 0x8ac10c81b90f35) (w 0x76a059c0b302d6 0x7c3ec41b985be 0x2c0aa803700fa 0x3f417381ce83b7)) (q (w 0x4ec36881bc8433 0x3f40e781ed151a 0xd9c10c866b0332 0x6f627d800b0bfe) (w 0x5342cd858703ad 0x42c1a58035084a 0x230c51f80eb0152 0x6da01ac199097e)))))))) (q (q (q (q (q (q (w 0x42c10980630042 0xd43e980d70222 0x1fc40cc85fb1502 0xc440aa81db037a) (w 0x27431b40358c4e 0xa42ca84c309c6 0xf0c54685e50276 0x66402380fd039e)) (q (w 0x2fb2014c3670bf2 0x9a4023c65d0d0e 0x17ec206865d1502 0xa43f887e50332) (w 0xa60598035003a 0xd60058219032d 0x1fcc5bd82e90789 0xd60058197006a))) (q (q (w 0x60c09a891d00a5 0x7645b281f9017a 0x4e400b40538016 0x2d9402987f3002a) (w 0x65c0ec803503f2 0x5e00580b30052 0x2bac03980c90f55 0x243d7836712fa)) (q (w 0x2600585ff0f76 0x1341bd808d0025 0xa646d8b2d08e2 0x1e2004c009002d) (w 0xd6057801791b6 0x1fca026c07313a9 0x1340f240539816 0xac105847b0eaa)))) (q (q (q (w 0x2c227803701f6 0x22406f80568057 0x20a40cc8ad3023e 0x36401b80fb0056) (w 0x260058009089e 0x32c06b80c10fb1 0x1360a880c48057 0x99a02bc89907b5)) (q (w 0x3c40f38273017e 0x1f6433d86df0082 0x1c14195810b0222 0x8ac00e8155046a) (w 0x9400487bb0056 0x10140a4401d889e 0x2a2412083f88057 0x5e40c740898026))) (q (q (w 0x13042c8879d0796 0xac04180890506 0x3f446d89e916b2 0x1e5c06b89a50e72) (w 0x2c2ff82df0362 0x10341ca8a9a8057 0x1e6c271847501c2 0x9d4015812905be)) (q (w 0xa1c5c2402b86ce 0x18b428383b30a0a 0xeb437f85d30c1a 0xf1c05f8bf50386) (w 0x44402080cf04e6 0x1b7c0c0832b0216 0x20e0aa87050e02 0xc440d880fd129d))))) (q (q (q (q (w 0x74004802b0bfe 0x12e4162401d8016 0x2c05e89708057 0xb443380c68113) (w 0x1a9c238823d0ce2 0xb61b3800b017a 0x1f8c06b81551321 0x113c05e8197005a)) (q (w 0x1ec4e4408d8016 0x234400847512fa 0x1f8c06b8b6b0ea2 0x22418881b1005a) (w 0x17fc00e819706ce 0x113c00580bd0012 0x9f444782ca803b 0x27dc5268855005e))) (q (q (w 0x1d3c0b2826b0822 0x9d43f080d7134a 0x205400581870f4e 0xb600e87a70012) (w 0x25f41538855005d 0x1ffc3a78475081e 0x35c016808316d6 0x7641b382750fc2)) (q (w 0x743e5881d102a 0x76004800b089e 0x7401b817f0125 0x263c087402d8016) (w 0xcac066867900ce 0xdc0aa80830e0a 0x1ee00587af0fd6 0x11ec5b5802b0e81)))) (q (q (q (w 0x51c2f180948057 0x11ec01580cb1396 0x11c011402b8bf6 0x103c0b38a0f0866) (w 0x1f4c06b8b6b0e82 0x1ec3f284b90056 0x17fc01683110362 0x7401b817f0012)) (q (w 0x5fc02940238016 0x2c00e80370046 0x24d4113812e8047 0x67c5fa81ff04e2) (w 0x269400885c91016 0x132c00580fb103a 0x1c34250402b8fe2 0xf840df85050766))) (q (q (w 0x72c0338103020e 0x202c0cf81790aca 0x132c01580110b92 0x3ec3e580370012) (w 0x2c00e87f10226 0x4fc105402b8046 0x8c3f887a70056 0x6ea015c00b003a)) (q (w 0xb626581550202 0x6143a782e9172d 0xb410581e510aa 0x17fc01583110362) (w 0x20743e580370012 0x7401187f101f6 0x7cc01b402b8016 0xac414800b003a)))))) (q (q (q (q (q (w 0x69a01bc0230f4e 0x19e435783190176 0x202c0bc8565078e 0x554420832b0022) (w 0x3ec40e87cb0012 0x2c00e80230fe2 0x1941054009806e 0x3ec01588290012)) (q (w 0x2c00e80230fe2 0x126c26783268013 0x13e421c8437076e 0x35c41885cb0ba2) (w 0x1ac4371826e803b 0x11dc24e8b9d0d96 0x146c01289df14ba 0xae46d80b08047))) (q (q (w 0x5e0a980170e71 0x9400580230039 0x157c0f0402381ae 0x44401080410046) (w 0x35c16f80170546 0x240148b190452 0x24c00581b90016 0x5c08984fe802f)) (q (w 0x2e8c24740178016 0x15d4010c17911c2 0x5c21785630022 0x72011c00b0012) (w 0x9411480d7110e 0x2400b8023089e 0xde03f8024803b 0x2c227801d0371)))) (q (q (q (w 0x7416f81aa803b 0x2c00b85630046 0x95407840178012 0x42c10986bb0cf6) (w 0x760aa84190aba 0x1b5406d842b0485 0x14cc4e689270026 0xfc0b4804b0a32)) (q (w 0x21340aa80610cf2 0x18433c80d50fae 0x33446d80790e7e 0x7c400e80d701a6) (w 0x8d458c844f02aa 0x2400b800b006e 0x4c36a82428047 0x10649386ad0bc6))) (q (q (w 0x14cc4e6812303d1 0x66c02b85e50bce 0x236c020818b0132 0x1f5c42685fd01fa) (w 0x2c64011855f04ae 0x2400b844f046a 0x7c3f140238016 0x2f401182050052)) (q (w 0x5c0aa800b089e 0x43c030806e8047 0x9244ed86790d06 0x33400887e701aa) (w 0x5540f8801d01a6 0xa6005801b0f5e 0x6c014855f0121 0x35c00e40298016))))) (q (q (q (q (w 0x83c030401d8fa6 0x1e41c3812b00c6 0x121420e88bf06ae 0x404283835907de) (w 0x44c265809b0576 0x2c640aa81f1003a 0x95c3e9401d8052 0x7541ac40479632)) (q (w 0x11c08984cb0576 0xa458c8483003a 0x5c0aa84fb0bfe 0xdc00580230012) (w 0x1fc3f5401d8016 0x2c00d82068053 0x14e00a8120808f 0x8c00e8047808e))) (q (q (w 0x158c096401d8016 0x99402d40238016 0xf5c13d89270e8a 0x70c18d82e9053e) (w 0x2dac085811101d6 0x17f40bc817302aa 0x1f5c46d804080b7 0x5e411a805b01ae)) (q (w 0xc440d8802302e6 0x2401b81550bfe 0x106005801d002e 0x10602082351631) (w 0x27f43e9833704d9 0x5cc0bc82370022 0xdc0aa802d0046 0x1443d7405b8016)))) (q (q (q (w 0x24005804100b6 0x52a020c01d002e 0x108c23881191116 0x88405a832680b7) (w 0x2fd421c849d0936 0x9cc05f80d111b6 0x2dac10989db0ea2 0x16c3f180d70546)) (q (w 0x14f422780bd03fa 0x11c00581550656 0x14410240478016 0x740d88041008e) (w 0x2c2ff80170622 0xd1c01740178012 0xe443a846501ea 0x76596847101e6))) (w 0xb7c58f8ae70f35 0x1140218b8e8073 0x20c00b01ae 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1026874047126208553),(3,66527433515093),(4,835637),(5,983093),(6,140199679279254),(7,136349576364152),(8,1876181),(9,14631420108),(10,17114497145),(11,16979337269),(12,4362502177),(13,139102516093015),(14,139102651064416),(15,387356301627662368),(16,3837386693624180678697),(17,2576128494084365762517126026133536),(18,876630),(19,468400752277233669),(20,14362288235),(21,9335020889577939411080),(22,314468810091766577252987740201),(23,9798992004),(24,74357424376948685458685993),(25,123709958037664),(26,9335061425815426498593),(27,991339),(28,1139528913962926144),(29,31435797944142600042094633),(30,17114833111),(32,463926292661051399),(34,4764893191),(36,123709823836320),(37,468430992672219143),(38,9335065927767061700641),(39,2231327531125884027896671372673064),(40,8120885315),(41,1139528367697019001),(42,16711876660),(43,118209446772902),(44,572023679572500527),(46,16711860310),(47,16980386007),(48,14905541226988472369169),(50,17114603733),(52,14942159947176888836102),(53,8032148676692188641883245681147970),(57,9799016488),(59,10134634628),(60,14630920232),(62,1761493),(64,25389877416324768745963524),(67,1148541615004549206),(69,2089185),(71,14430101649),(75,15101255888),(77,572013784035155975),(79,1013431976378638376),(80,55528894341140),(81,16711852072),(82,9335043405924728406085),(83,50583239565332),(84,10134519894),(85,17114341416),(86,1843415),(88,981899079788404872),(92,1107986673470332968),(94,17114521721),(97,55531041890309),(98,1139534415010627600),(106,544992186538917895),(110,10000425012),(111,14295408774),(113,10000310324),(114,1108009217821343894),(115,14295408692),(116,117107988668468),(123,1031425479670136872),(125,16913187028),(127,118206560108584),(128,6308945939),(130,262473816140654821465296781316),(137,712789),(138,722988418703555085364703068164),(139,123703179010133),(140,118761551708293),(141,12953198727),(144,1144053407936053374),(146,572014334193311791),(147,1139534415682830551),(148,14227767360),(152,1139536614907363414),(153,139103322169520),(158,9076653869361316356136),(160,137454054760658),(161,16711622696),(162,12953526312),(163,123709353992340),(166,117112150016204),(171,12953460776),(175,11879702568),(176,1417268),(177,125905154768936),(181,14362001472),(182,936836693155184692),(183,828753601908244520),(184,1581108),(187,90718635196456),(196,12415565864),(198,11745419304),(200,1468225711097044998),(201,125905692565556),(202,1031405688260173876),(204,15503515688),(206,139648111247486),(209,11208286248),(210,1324083581899038726),(212,828759099600830504),(214,828759099600601128),(215,1040432680804614184),(216,1116998273119723561),(217,828760198978109492),(218,15504023604),(221,2576128489248662484058609327276050),(224,2109578592655568337670221215186950),(228,9298185900392490786854),(232,69521647351997886754103337),(233,29140413759493),(236,138546921807958),(238,30226281675577079130800132),(239,1459221261091119108),(241,450406695538262036),(243,14942277077604128309252),(245,74962108710752326002180216),(247,1008875593884500054),(250,69825297129531),(251,9335016338144455557206),(253,140204712829133),(254,69277353599062),(256,16980582584),(257,55528894382121),(260,8486511197329034125408),(261,123153423269975),(262,463926289976598566),(264,9335065877739484119056),(265,2147647495),(266,1564849),(267,8449622216635909316744),(269,16913178724),(270,35736879546385),(271,9335047914476721348704),(273,1135033564229738601),(274,1139534415615680718),(278,9445872502353861189685),(279,140201960611880),(281,76170628674978484984578208),(283,1139536064412590180),(284,53882311630898),(285,138552894029864),(287,138553565585472),(288,122060220276873),(292,1769950940997263366),(294,1139536064413335652),(299,3579055706601280774197),(300,9408695262679698505748),(305,12953526324),(310,5704810549),(315,1466420),(316,14429610036),(323,97926681120450758465191940),(325,12416491572),(329,1425460),(330,141303956013140),(332,8264686338307594289193),(333,104465954029718),(337,46732801212438),(341,16711622708),(345,17114579137),(349,572010484829118496),(354,1139534415548579985),(356,1148524020200898612),(357,1581230),(360,9445868003702574022853),(361,9371981942711529709673),(362,1139547059529613432),(365,1139533865389334624),(368,2072628),(369,3837377666631099293701),(370,1107986673470439476),(382,104465953792135),(384,17114456257),(387,1153047412648288401),(391,1026944425064693846),(394,4021768548371941965830),(425,4362412049),(428,262472608248019529044683407392),(429,15101255893),(430,1468220762757849094),(445,139102718173331),(452,1468287283748200454),(453,191321466445903),(460,122060220670106),(461,4095636594410358423596),(469,4685968447862754230310),(473,53332622811168),(478,554003234286264358),(479,15101239429),(482,6510092350),(483,3557064723),(487,17181909044),(493,118210252128422),(512,136900204724276),(516,140200685781044),(524,3959857172),(554,17114554581),(556,1153045214095073300),(574,1031425481684066356),(591,7084297404314439647284),(615,5704687621),(636,572024229798355023),(639,1139477232017375296),(660,17114800312),(686,292763115857379348),(692,3837386693622905561120),(693,98531513050719486512644174),(695,21441953300487),(699,436884902143926289),(710,139103590523025),(718,1648386740299874350),(725,1824004582758588422),(726,139103590686896),(731,1031448024491663508),(825,1787965337157812228),(828,1823994134176776196),(829,3318039),(830,1144031411797172311),(832,19948751844240868136501252),(838,468429889805295621),(839,12818325536),(847,3252517),(857,1769972931565568044),(859,1783483730447679532),(861,1819512527466643500),(862,1842030525603495980),(879,3318085),(880,16980582613),(882,3252551),(883,3318087),(884,17114800343),(895,53330676531248),(896,3318109),(898,14905541226988472442912),(938,1745043),(939,66498890031568349148127273),(990,101159297933335),(1021,29140078370836),(1055,1130524467246309524),(1056,47831507533831),(1093,118761685926023),(1099,69825498669118),(1100,1564844),(1106,16912670852),(1111,118761551667348),(1117,118761551667336),(1119,572010484829143110),(1121,2072749),(1129,3837377684775725506565),(1133,16980336855),(1135,2072750),(1136,463926291520200745),(1156,53329065590801),(1171,139103590695076),(1174,46732801359908),(1212,486445391383175204),(1233,6510092336),(1234,53329065574417),(1253,9335065929974743187604),(1261,3173137230899041058820),(1273,14905446628855839596585),(1275,936845490254913669),(1281,571992889958408224),(1289,17593662578695),(1313,32038858743756181790359570),(1322,46731995906053),(1326,3837386691975785865248),(1393,16711868600),(1397,5704802357),(1399,15101255873),(1426,16711950551),(1431,88859885128367218314510342),(1443,1013430876934627488),(1444,1013431976446263501),(1446,17114800341),(1451,88859885128368867581952006),(1461,35736879530001),(1466,101166815166614),(1475,572010485164728385),(1486,123314344747336099095494722),(1489,468430988847120391),(1510,69826371084375),(1512,5704736821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751197 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x113c00f814f0071 0x13fa00fc01d0252 0xe616d816b022e 0x7400f8aeb0251) (w 0x77a00fc00b0072 0x1aec053826d0dbe 0x774496403981ae 0x2c06b85631746)) (q (w 0x68402c83aa8087 0xd72023c5630b32 0x1660278b2f0b2e 0x407881d30b9e) (w 0x1aec373867b0006 0x9420c86b30d52 0x12c2b7854a8003 0x9cc33c8003808a))) (q (q (w 0x1aec00082850b9e 0x432000c419004a 0x5f400189db0d02 0xa1414485cf04e6) (w 0x6000855d02a2 0x1aa435d86e700b1 0x743ea40038d66 0x1c4200ec01700be)) (q (w 0xf542b584d30dca 0x18dc2e3860d0a8e 0x1162cc82ed0c66 0x2001c0a10005) (w 0x113c022801d01ae 0x760048017003e 0xa025c47b042d 0x2d5a001c51b0832)))) (q (q (q (w 0x1aa4371814d0712 0x32c12489cb115e 0xfc02587e70006 0xdec1df8073005e) (w 0xa43e984b908f6 0x1a2001c00b05b6 0x42c088821301da 0x19e40778a128097)) (q (w 0x18402580d3019a 0xc00d80c5009a 0x2c16d8029003e 0xc6c00d804c8007) (w 0xc09282ed008a 0xe00582db003e 0x606b80450001 0x7416d8003022e))) (q (q (w 0x2400b801f0016 0x7610487d48007 0x4cc014c15f11bd 0xc00b853d003a) (w 0x78a00ec0090016 0x89428b404581ae 0x11d432e840d08b2 0x35c022814f006a)) (q (w 0x157c00b801f003a 0x76004800b0006 0xb6c11b80290b59 0x2c001855f003a) (w 0x1eaa001c009002e 0x2bac3d987af06b6 0xba00ec00b00a2 0x17f444581190062))))) (q (q (q (q (w 0x14f43ea84710846 0x23c009402980be 0x21405281d08063 0x236c01884c10b1a) (w 0x8b418740318e86 0x197422c8225024e 0x35c5b58031089e 0xc629e801f0052)) (q (w 0x234c02083c70cf1 0xc401ac1790a36 0x35c5e887fb0d76 0xdc023801d0052) (w 0x4c2014c00b0ac6 0xc611b82db0422 0x4240e687bd0635 0xc4036815104a2))) (q (q (w 0x2c00f85630052 0x1f4c02681ba8063 0xc406580cd0b6e 0x7401b84b9046e) (w 0x2c01482db003e 0x8600585630042 0x1fec35d803503ed 0x8408b80d717a2)) (q (w 0x11c01b802905b6 0x17fc00185630362 0x5c00e801f0622 0x1f8a001c00b0012) (w 0x8605e880106b6 0x103428681fb010d 0x87c23d87f30c96 0x8402982db0036)))) (q (q (q (w 0x53c02440218016 0xe2c2ce40298972 0x13c0f387010e5a 0x1042b486bb0d7a) (w 0x15742af851b0186 0x4844008029008a 0x7f400e842f045e 0x35c00584190226)) (q (w 0xb1200ec01f0042 0x200425c875108ea 0x7400a812116d6 0xc010842f01ae) (w 0x2c0048017003e 0xc03e87e08007 0x1cc0c681ac802f 0x1e9c0a287550596))) (q (q (w 0x1f843d381570006 0xb441c1401d8006 0x165403983570022 0x10745e68755117e) (w 0xaec283835907de 0x7418881550cd6 0x189c40e87cb0bfe 0x1fc426587e109f6)) (q (w 0x760058003002e 0x46c20889f7005d 0x56c4d2874f04d6 0x1f2c40e802d0f4e) (w 0x238418a8978803f 0x7c008880b02f2 0x26c080801d0eaa 0x1f8400b87f10996)))))) (q (q (q (q (q (w 0x3ea00bc0090006 0xc00b842f0476 0x44c00187cb04ae 0x474058401d802e) (w 0x3ec26182410732 0x7e208826b085e 0x16640d083bd0c61 0x10c0ba80388043)) (q (w 0xa402081048053 0x133c00f8bd10042 0x1f2c40e85630f4e 0x2c06b89a50e9e) (w 0x127405f8286803f 0x1b7c0f3867902f2 0x295438280230426 0x7400f81550546))) (q (q (w 0x1f2c004801701ae 0x8ca00bc003103a 0x1d5403980331176 0x1ffc23d84b302ba) (w 0x443ab880a803b 0x11ec111801d0966 0x2c004853d0fc2 0x7600180170ffe)) (q (w 0x1e9c2178aef01f5 0x138c04f401f8ffe 0x157c02281510e9e 0x1ffc3e5801f0002) (w 0x2c21780fb0226 0x7e11f800a8003 0x138c07e8b4901c9 0x7c5b5874f081e)))) (q (q (q (w 0x3ec23a80010bfa 0x1ffc00e842f01ae 0x60018009002e 0x441480ab0f4d) (w 0x12c35d40178006 0x1e4405874f0ad2 0x88c20c855d0022 0x76422a81550a7a)) (q (w 0x2c00a881d0f96 0x16740e4401d9052 0x9243548725034a 0x146c06a856914ba) (w 0x55400e80111016 0x5411187cb002e 0xc000853d1052 0x1ffa00bc00b0012))) (q (q (w 0x5400b801d80ca 0x2c00180011052 0x4c1d7803a802f 0x44c00883011016) (w 0x1e9c005801508aa 0x20a429e80150446 0x40ec8009002e 0x86a004c0030016)) (q (w 0x5417882710406 0x268a00fc00b1052 0x1b3c18c801f048e 0x6c442082590492) (w 0xc34004831102aa 0x5c41487cb0bfe 0xc005800103b2 0x44148015003a))))) (q (q (q (q (w 0x1f8a000c00b0006 0x5040094003802a 0x51c5a3883f029a 0x260ae84b308f6) (w 0x2e3f2807d0fa9 0xbf2009c0010381 0x6240d4816f042a 0x4a00bc0010346)) (q (w 0x5640b64013833e 0x178c0f5401d8002 0x65200fc581124e 0x44c02e40218002) (w 0x1c403a802e8047 0xb600081b28053 0x98a018c00102c1 0x407340338002))) (q (q (w 0xde00080e8806b 0x64a01cc00104ed 0x4145403b8002 0x10e00082e08083) (w 0xa4a022c00105c9 0x420040478002 0x12e00083ce8093 0x9e2026c0010811)) (q (w 0x4521404f8002 0x166000817080a7 0x1202dc0010101 0x416440058002) (w 0x17e000847c80bb 0x127a030c0010229 0x40da40658002 0x156000805480d3)))) (q (q (q (w 0xaaa037c00101b9 0x407140718002 0x1d6000816280e7 0x6203cc00102ed) (w 0x40c440198002 0x1f600080f680f7 0xa6203fc00101fd 0x1cc01740018002)) (q (w 0xe00187de80e7 0x1fca040c1ef0ff9 0xba041c7ef002a 0x1f401c805f00de) (w 0x5e03a801700f6 0x17e00880430fc1 0xef2038c07115c5 0x165402b8633033e))) (q (q (w 0x1d3c20885c3060e 0xe437f8577048a 0x2e7202bc0170ac6 0x16540f383bd09f2) (w 0x104403085c300ce 0x1af435b874f0d3e 0x914125825113e6 0x113c01280170a46)) (q (w 0x67c18e87cb00be 0x15c17482eb07b6 0x17c52a8a030072 0x19ac00b85630032) (w 0x15e31383110ffe 0xa1a03ac0190631 0x79c33c849d0836 0x152a03ec6df0b56))))))) (q (q (q (q (q (q (w 0x182042c329065a 0x1adc03e869f00ce 0x5c291824b13e6 0xc7402f844f004a) (w 0xf6c0cf8085010f 0x280c01c82e905d6 0x158c00c805f14aa 0x18c2042c075002e)) (q (w 0x16541de854d0322 0x104403085bf00ce 0x1adc3a186e70d3e 0x914125825113e6) (w 0xc7401280170a46 0xba417583db033e 0x280c22780390632 0x158c00c805f14aa))) (q (q (w 0x15c0428581002e 0xf6c0cf808680af 0xe41e282e905d6 0x5c02f8a551406) (w 0x18603487bb0032 0xfc010804f005d 0x1d1c088807d0196 0x148c12881c513e6)) (q (w 0x5c52a844f004a 0x1a43dd801900be 0x18403a82eb063a 0x15c03487f70032) (w 0x2264020829e8043 0xe407e801f0076 0x7e01088250bfa 0x104402780290055)))) (q (q (q (w 0x91412887510043 0xc7400b8011002a 0x113c00f81d90032 0x209401e8826802f) (w 0x5e056801f002e 0x5a00fc0311131 0x10c07d401780e2 0x460088017004b)) (q (w 0x16400880430f4d 0x1fc06f80448023 0x3f42fe800500f6 0x1ec347829e802f) (w 0x6401c80fd000a 0xb2015c0110bfa 0x237a016c03700f2 0x230c44c829b031a))) (q (q (w 0x2a43f8802f80f6 0x1f4c002807b005a 0x2c00880390056 0x1e6c00b87988017) (w 0x2e008800b0f2e 0xe407e801f053d 0x1400bc07b0bfa 0x82015c011003f)) (q (w 0xd4c18e8743048a 0xac00b80190ffe 0x8400f879a8043 0x2c21780250022) (w 0x7e03780728017 0x2dd2005c0590015 0x11c010c07b031a 0xe400d802d114a))))) (q (q (q (q (w 0xae227802500f6 0xe4016800f005d 0x2c22782d500f6 0x3e005802b104a) (w 0x80407d402b8146 0x50c005844f0056 0x834029400f801e 0x2f3411c84570a8a)) (q (w 0x146c265841d112e 0x55408983588057 0xe6c1718672805f 0x18345e6802b00d6) (w 0x2e1c1d9802f0057 0x210408081f50576 0x20743e585651406 0x55426588251016))) (q (q (w 0xbe00580430022 0xbc3d2801b0f4d 0xd62017c00f0016 0x280c15d83b30056) (w 0x5544208101170e 0x1f6c3d5856503ea 0x3ec12687df0f2e 0x132c2278113005e)) (q (w 0x3e008800b001e 0x3c015c47f00a9 0x8c14a804a805f 0xbc007800b089e) (w 0x8dc405400f80b2 0x1ff2017c0111012 0x1ffc005820b0dc2 0x44c3ea4031801e)))) (q (q (q (w 0x2e007800b0062 0x82004c0350011 0xb4023875500ee 0x25c005400f8072) (w 0x1fc2010c00b081a 0x6ba010c0210086 0x43c18d8063048a 0xba415080eb0032)) (q (w 0x1ec2fd8199053a 0x24005402d8072 0x2e010844f004a 0x1ec01c830b0279) (w 0x1ec00740218bee 0x1c00b87f2801f 0x3c001801505a6 0x3e008800b0a7a))) (q (q (w 0x209c00ac021008d 0x205a007c00b001e 0x3c016800b002a 0x11405c801e801f) (w 0x5e00785f10286 0x67400f80790091 0x2c007801701f2 0x3e00781430a52)) (q (w 0x2c00780590f51 0xa400e400f802a 0x19f400240158822 0x5e008800f0016) (w 0x2c00b802b104d 0x5c0048800802f 0x9c02d40178016 0x3c4d2890904a2)))))) (q (q (q (q (w 0x7e10e800e803b 0x1d3a010cb4d0ff9 0x15943aa801d002a 0x210405e85ff005e) (w 0x3c002801b02aa 0x1402880170022 0x19200dc011001e 0x2dc07580ef0026)) (q (w 0x5439c89a51212 0x2c00787930eaa 0x16400d879d0aca 0x4e008800f000a) (w 0x94400f868d00b5 0x1d5400a874316d6 0x1fd400088410f66 0x7bc02c879b0032))) (q (q (w 0x44005800f0026 0x5ec0cf81c68003 0x2694075805b001a 0x202401c88411212) (w 0x543a6806d0f8e 0x440078b4d0eaa 0x1d5400a874d04a2 0x5c5a6800502aa)) (q (w 0x360008011001e 0x134159813700b9 0x4e5a687a50066 0x4009800d0041) (w 0x12a000c009002e 0x400187e30c9e 0x113c00240018016 0x2c00280808007)))) (q (q (w 0x2002c00f0022 0x1c0024009885e 0x4413880d0aca 0x2b4008800f0016) (w 0x209c2b280070106 0x24000800f101a 0x12003c0110016 0x1c04580010226)) (q (w 0x44001800e800b 0xc59288008007 0x12001c0050016 0x1401180030dd2) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s2751197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u100 Z2048 100),(R (R Z3099 u116 116) u122 122)⟩,⟨Z286,Z1296,(R u100 Z2266 100),Z3351⟩,⟨(R u12 Z566 12),(R u79 Z1589 79),Z2444,Z3697⟩,⟨Z903,(R u100 Z1866 100),(R u120 Z2790 120),Z4040⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u94 (R u85 Z1111 85) 94),Z2086,(R u94 Z3193 94)⟩,⟨(R Z379 u136 136),(R u91 Z1391 91),(R (R Z2354 u14 14) u62 62),Z3493⟩,⟨(R u79 Z660 79),Z1650,(R Z2537 u81 81),Z3817⟩,⟨Z943,(R u101 Z1892 101),(R u120 Z2838 120),Z4073⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),Z2154,Z3261⟩,⟨(R Z429 u137 137),(R u94 (R u85 Z1475 85) 94),(R u78 Z2375 78),Z3546⟩,⟨(R u79 Z769 79),(R Z1735 u36 36),Z2606,Z3908⟩,⟨Z995,(R u101 Z1933 101),(R u120 Z2909 120),Z4092⟩⟩,⟨⟨Z139,(R u120 Z1221 120),Z2201,Z3306⟩,⟨Z495,(R u94 (R u78 Z1543 78) 94),Z2414,Z3641⟩,⟨(R u79 Z812 79),(R u100 Z1796 100),Z2651,Z4020⟩,⟨Z1029,(R u101 Z1987 101),(R u121 Z2941 121),(R Z4122 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4145,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,Z2052,(R (R Z3104 u116 116) u122 122)⟩,⟨(R u78 Z293 78),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3372⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u91 (R u79 Z1596 79) 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3746⟩,⟨Z921,(R (R u100 Z1870 100) u116 116),(R u120 Z2794 120),Z4044⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4167 u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u121 Z2102 121),Z3225⟩,⟨Z400,(R u91 Z1422 91),Z2361,Z3500⟩,⟨(R u94 (R u78 Z709 78) 94),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),(R u120 Z2842 120),Z4078⟩⟩,⟨⟨(R u1 Z100 1),Z1190,(R Z2167 u122 122),(R u120 Z3292 120)⟩,⟨Z455,(R u94 Z1527 94),Z2387,Z3557⟩,⟨(R u79 Z773 79),(R u100 Z1752 100),(R (R Z2616 u59 59) u179 179),Z3912⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1938 101),(R u57 Z2924 57),Z4098⟩⟩,⟨⟨(R u12 Z152 12),(R u120 Z1227 120),Z2220,(R u120 Z3310 120)⟩,⟨Z505,Z1553,(R u79 Z2418 79),Z3651⟩,⟨(R u78 Z819 78),(R u100 Z1800 100),Z2700,Z4025⟩,⟨(R Z1039 u116 116),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4149,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1102 u30 30) u150 150),(R u120 (R u100 Z2056 100) 120),(R u121 Z3132 121)⟩,⟨(R u79 Z343 79),(R Z1338 u122 122),(R Z2299 u173 173),Z3422⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1606,Z2484,Z3753⟩,⟨Z925,(R u37 Z1876 37),Z2799,Z4049⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1156 85),Z2124,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u91 Z1429 91),Z2367,Z3506⟩,⟨(R u94 (R u78 Z717 78) 94),(R u101 (R u65 Z1698 65) 101),Z2574,Z3866⟩,⟨Z972,(R u37 Z1906 37),Z2858,Z4084⟩⟩,⟨⟨(R Z113 u131 131),Z1199,Z2181,(R u120 Z3298 120)⟩,⟨Z469,(R u94 Z1533 94),Z2399,Z3610⟩,⟨(R u12 Z794 12),Z1757,Z2636,Z3917⟩,⟨Z1016,(R u37 Z1960 37),(R u57 Z2928 57),Z4102⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1242 57),(R u100 Z2251 100),Z3319⟩,⟨(R (R Z538 u15 15) u27 27),(R (R Z1579 u15 15) u27 27),Z2425,Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,(R u37 (R u21 Z2720 21) 37),Z4029⟩,⟨(R u21 Z1046 21),Z2020,(R u121 (R u91 Z3029 91) 121),(R Z4131 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4156,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1106 85),(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨Z353,(R u91 Z1377 91),Z2329,Z3443⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2488,Z3800⟩,⟨(R Z932 u81 81),(R u37 Z1885 37),Z2824,Z4069⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1166 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3246⟩,⟨(R u1 Z414 1),(R u21 Z1458 21),(R u78 Z2371 78),Z3522⟩,⟨(R u79 Z761 79),Z1729,(R Z2592 u122 122),Z3903⟩,⟨(R Z985 u81 81),(R u37 Z1911 37),(R u120 Z2900 120),Z4088⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1215 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3302⟩,⟨Z479,(R u94 Z1539 94),Z2409,Z3633⟩,⟨(R u79 (R u78 Z805 78) 79),Z1782,(R Z2644 u116 116),(R Z4013 u62 62)⟩,⟨Z1021,(R u37 Z1972 37),(R u121 Z2937 121),Z4117⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1271 121),(R u100 Z2257 100),Z3325⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z1585 79) 91),Z2429,Z3690⟩,⟨Z898,(R u100 Z1853 100),(R u101 (R u85 Z2746 85) 101),Z4035⟩,⟨(R u21 Z1052 21),(R u100 Z2044 100),(R u121 Z3039 121),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4141,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1068 85),(R u120 (R u100 Z2049 100) 120),(R (R Z3100 u116 116) u122 122)⟩,⟨(R u78 Z287 78),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z2272 u76 76),Z3352⟩,⟨(R u12 Z567 12),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3699⟩,⟨Z904,(R (R u100 Z1867 100) u116 116),(R u120 Z2791 120),Z4041⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4161,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1129,(R u121 Z2093 121),Z3198⟩,⟨Z385,(R u91 Z1392 91),Z2356,Z3495⟩,⟨(R u94 (R u78 Z705 78) 94),Z1657,Z2541,Z3818⟩,⟨Z946,(R u101 Z1894 101),(R u120 Z2839 120),Z4074⟩⟩,⟨⟨(R u1 Z91 1),Z1180,Z2156,Z3262⟩,⟨(R u65 Z434 65),(R u94 (R u85 Z1478 85) 94),Z2382,Z3551⟩,⟨(R u79 Z770 79),(R u100 Z1749 100),Z2610,Z3909⟩,⟨Z1001,(R u101 Z1934 101),(R u120 (R Z2910 u116 116) 120),Z4093⟩⟩,⟨⟨Z141,(R u120 Z1223 120),Z2217,(R u120 Z3307 120)⟩,⟨(R u78 Z502 78),(R u94 Z1544 94),(R u79 Z2415 79),Z3644⟩,⟨(R u79 Z813 79),(R u100 Z1797 100),Z2656,Z4021⟩,⟨Z1036,(R u101 Z1995 101),(R u121 Z2942 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4146 u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),(R u120 Z2053 120),Z3105⟩,⟨(R u79 Z331 79),(R u94 Z1325 94),(R u37 Z2284 37),Z3412⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u91 Z1597 91),Z2470,Z3747⟩,⟨Z922,(R u37 Z1873 37),(R u120 Z2795 120),Z4045⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1140 21),(R u121 Z2106 121),Z3226⟩,⟨Z401,(R u91 Z1424 91),(R u78 Z2362 78),Z3501⟩,⟨(R u78 Z712 78),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨Z969,(R u101 Z1901 101),Z2849,Z4081⟩⟩,⟨⟨(R u1 Z102 1),Z1193,(R Z2168 u122 122),Z3293⟩,⟨Z459,(R u94 (R u78 Z1529 78) 94),Z2388,Z3559⟩,⟨(R u79 Z774 79),(R u100 Z1753 100),(R (R Z2618 u59 59) u179 179),Z3913⟩,⟨(R (R Z1013 u28 28) u148 148),Z1957,(R u57 Z2925 57),(R Z4099 u62 62)⟩⟩,⟨⟨(R u12 Z155 12),(R u120 Z1228 120),Z2221,Z3313⟩,⟨Z512,Z1557,Z2420,Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1801 100),(R u37 (R u21 Z2710 21) 37),Z4026⟩,⟨(R Z1040 u116 116),(R u101 Z2000 101),(R u121 Z3026 121),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4151,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1103 85),(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨(R u79 Z344 79),(R u91 Z1369 91),(R u101 Z2304 101),Z3427⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1614,Z2485,Z3756⟩,⟨Z927,(R u37 Z1879 37),Z2804,Z4065⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1157 85),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z405,Z1431,(R u78 Z2368 78),Z3517⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1703 65) 101),(R (R Z2588 u116 116) u122 122),Z3868⟩,⟨(R u91 Z979 91),(R u37 Z1907 37),(R u120 Z2887 120),Z4085⟩⟩,⟨⟨(R u65 Z116 65),(R Z1206 u56 56),Z2185,(R u120 Z3299 120)⟩,⟨(R u12 Z473 12),(R u94 (R u78 Z1536 78) 94),(R Z2404 u15 15),Z3612⟩,⟨(R u12 Z795 12),Z1758,Z2639,Z3983⟩,⟨Z1017,(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4114⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1245 57),Z2252,Z3321⟩,⟨(R u91 (R u79 Z550 79) 91),(R u79 Z1582 79),(R u79 Z2426 79),Z3668⟩,⟨Z883,Z1817,(R u101 (R u85 Z2736 85) 101),Z4031⟩,⟨(R u21 Z1048 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3036 121),Z4132⟩⟩⟩,⟨⟨⟨⟨Z35,Z4157,Z35,Z35⟩,(R u94 (R u85 Z1107 85) 94),(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨Z372,(R u91 Z1388 91),Z2330,Z3445⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3810⟩,⟨(R Z933 u81 81),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56),Z4070⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3258⟩,⟨(R u1 Z415 1),(R u21 Z1461 21),Z2372,Z3524⟩,⟨(R u79 Z763 79),Z1730,(R (R Z2593 u116 116) u122 122),Z3904⟩,⟨Z989,(R u37 Z1913 37),(R u120 (R Z2906 u116 116) 120),Z4089⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1217 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3303⟩,⟨(R Z484 u14 14),(R u94 (R u78 Z1540 78) 94),Z2411,Z3635⟩,⟨(R u79 (R u78 Z806 78) 79),Z1785,(R Z2645 u116 116),Z4015⟩,⟨Z1023,(R u37 Z1974 37),(R u121 Z2938 121),Z4118⟩⟩,⟨⟨(R Z188 u76 76),(R u121 (R u91 Z1274 91) 121),(R u100 Z2260 100),Z3326⟩,⟨(R u79 Z556 79),(R u91 Z1586 91),Z2435,Z3691⟩,⟨Z899,(R u100 Z1855 100),Z2753,Z4036⟩,⟨(R u21 Z1057 21),(R u120 Z2045 120),(R u121 (R u91 Z3040 91) 121),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4142,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1073 85),(R u100 Z2050 100),(R Z3101 u122 122)⟩,⟨(R u78 Z288 78),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2276,Z3357⟩,⟨(R u12 Z570 12),(R u91 Z1592 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3742⟩,⟨Z908,(R (R u100 Z1868 100) u116 116),(R u120 Z2792 120),Z4042⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4165 u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1130 21),(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨Z395,(R u91 Z1393 91),Z2358,Z3496⟩,⟨(R u78 Z706 78),Z1659,Z2557,Z3820⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),(R u120 Z2840 120),Z4076⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R Z2164 u122 122),Z3263⟩,⟨(R u65 Z437 65),(R u94 (R u85 Z1481 85) 94),Z2383,Z3553⟩,⟨(R u79 Z771 79),(R u100 Z1750 100),Z2613,Z3910⟩,⟨Z1008,(R u101 Z1936 101),(R u120 (R Z2911 u116 116) 120),Z4094⟩⟩,⟨⟨(R u12 Z146 12),(R u120 Z1224 120),Z2218,(R u120 Z3308 120)⟩,⟨(R u78 Z503 78),(R u94 (R u78 Z1545 78) 94),Z2416,Z3645⟩,⟨(R u78 Z817 78),(R u100 Z1798 100),Z2662,Z4023⟩,⟨(R Z1037 u116 116),(R u101 Z1996 101),(R u121 Z2943 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4147,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1080 21),(R u120 (R u100 Z2054 100) 120),(R u57 Z3117 57)⟩,⟨(R u79 Z334 79),(R u94 Z1326 94),(R u37 Z2287 37),Z3413⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1598 79) 91),Z2482,Z3749⟩,⟨Z923,(R u37 Z1874 37),Z2796,Z4047⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1142 21),(R u121 Z2109 121),Z3227⟩,⟨Z402,(R u91 Z1425 91),(R u78 Z2365 78),Z3503⟩,⟨(R u94 (R u78 Z713 78) 94),(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),Z2850,Z4082⟩⟩,⟨⟨(R u1 Z103 1),Z1194,(R Z2169 u122 122),Z3294⟩,⟨(R u12 Z462 12),(R u94 Z1530 94),Z2390,Z3560⟩,⟨(R u79 Z775 79),(R u100 Z1754 100),(R (R Z2619 u59 59) u179 179),Z3915⟩,⟨(R (R Z1014 u28 28) u148 148),Z1958,(R u57 Z2926 57),(R Z4100 u62 62)⟩⟩,⟨⟨(R u12 Z158 12),Z1229,Z2222,Z3317⟩,⟨(R u12 Z516 12),Z1562,(R u79 Z2421 79),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u37 (R u21 Z2716 21) 37),Z4027⟩,⟨(R Z1041 u116 116),Z2009,(R u121 Z3027 121),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4152 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u94 (R u85 Z1104 85) 94),Z2064,(R u121 Z3138 121)⟩,⟨(R u79 Z346 79),(R u91 Z1372 91),(R u101 Z2310 101),Z3428⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2486,Z3757⟩,⟨Z929,(R u37 Z1880 37),Z2806,Z4066⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1158 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z406,Z1435,Z2369,Z3519⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2589 u116 116) u122 122),Z3900⟩,⟨(R u91 Z980 91),(R u37 Z1908 37),(R u120 Z2893 120),Z4086⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2188,Z3300⟩,⟨(R u12 Z474 12),(R u94 Z1537 94),(R Z2406 u15 15),Z3613⟩,⟨(R u12 Z796 12),Z1763,(R Z2641 u116 116),Z3989⟩,⟨Z1018,(R u37 Z1969 37),(R u121 Z2935 121),Z4115⟩⟩,⟨⟨(R u100 Z180 100),(R Z1256 u27 27),(R u100 Z2254 100),Z3322⟩,⟨(R u79 Z551 79),Z1583,(R u79 Z2427 79),Z3670⟩,⟨Z894,(R u100 Z1846 100),(R u101 (R u85 Z2742 85) 101),(R Z4032 u62 62)⟩,⟨(R u21 Z1049 21),(R u100 Z2042 100),(R u121 Z3037 121),Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4158 u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1108 85),(R u57 Z2076 57),Z3155⟩,⟨(R Z375 u136 136),(R u91 Z1389 91),Z2340,Z3449⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2511,Z3811⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R Z2830 u56 56),Z4071⟩⟩,⟨⟨Z87,(R u85 Z1168 85),Z2144,Z3259⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),(R u78 Z2373 78),Z3525⟩,⟨(R u79 Z765 79),Z1732,Z2594,Z3905⟩,⟨Z990,(R u37 Z1914 37),(R u120 (R Z2907 u116 116) 120),Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1218 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3304 120)⟩,⟨(R u78 Z491 78),(R u94 Z1541 94),(R u79 Z2412 79),Z3637⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1787 u36 36),Z2646,Z4017⟩,⟨Z1026,(R u101 Z1985 101),(R u121 Z2939 121),Z4119⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 (R u91 Z1277 91) 121),Z2261,Z3327⟩,⟨(R u91 (R u79 Z557 79) 91),(R u79 Z1587 79),Z2437,Z3692⟩,⟨Z900,(R u100 Z1859 100),(R (R Z2774 u56 56) u62 62),Z4037⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2046,(R u121 (R u91 Z3041 91) 121),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4143,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2051 120),(R (R Z3102 u116 116) u122 122)⟩,⟨(R u78 Z291 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3359⟩,⟨(R u12 Z576 12),(R u79 Z1595 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3743⟩,⟨Z920,(R (R u100 Z1869 100) u116 116),(R u120 Z2793 120),Z4043⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4166,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u121 Z2100 121),Z3211⟩,⟨Z396,(R u91 Z1421 91),(R u78 Z2359 78),Z3498⟩,⟨(R u94 (R u78 Z707 78) 94),(R u37 (R u1 Z1666 1) 37),Z2560,Z3821⟩,⟨(R Z962 u27 27),(R u101 Z1896 101),(R u120 Z2841 120),(R Z4077 u62 62)⟩⟩,⟨⟨(R u1 Z99 1),Z1187,(R Z2166 u122 122),Z3291⟩,⟨(R u65 Z447 65),(R u94 (R u85 Z1482 85) 94),Z2385,Z3555⟩,⟨(R u79 Z772 79),(R u100 Z1751 100),(R (R Z2615 u59 59) u179 179),Z3911⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1937 101),(R u57 Z2923 57),Z4097⟩⟩,⟨⟨(R u12 Z149 12),(R u120 Z1226 120),Z2219,Z3309⟩,⟨(R u78 Z504 78),(R u94 (R u78 Z1546 78) 94),(R u79 Z2417 79),Z3649⟩,⟨(R u78 Z818 78),(R u100 Z1799 100),(R (R Z2672 u36 36) u56 56),Z4024⟩,⟨(R Z1038 u116 116),(R u101 Z1997 101),(R u121 Z2944 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R u100 Z2055 100),(R u57 Z3118 57)⟩,⟨(R u79 Z335 79),(R u94 Z1331 94),(R u37 Z2290 37),Z3417⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2483,Z3752⟩,⟨Z924,(R u37 Z1875 37),Z2797,(R Z4048 u62 62)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1144 21),Z2117,Z3231⟩,⟨Z403,(R u91 Z1427 91),Z2366,Z3505⟩,⟨(R u94 (R u78 Z714 78) 94),(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨(R u91 Z971 91),Z1905,Z2852,Z4083⟩⟩,⟨⟨(R u1 Z104 1),Z1196,Z2170,(R u120 Z3295 120)⟩,⟨(R u12 Z463 12),(R u94 (R u78 Z1532 78) 94),Z2394,Z3608⟩,⟨Z777,Z1755,(R (R Z2620 u59 59) u179 179),(R Z3916 u62 62)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1959 37),(R u57 Z2927 57),Z4101⟩⟩,⟨⟨(R Z164 u36 36),Z1235,Z2250,Z3318⟩,⟨(R u12 Z521 12),(R (R Z1574 u15 15) u27 27),(R u79 Z2424 79),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u37 (R u21 Z2719 21) 37),Z4028⟩,⟨(R u21 Z1044 21),Z2011,(R u121 Z3028 121),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨(R Z349 u69 69),(R u91 Z1375 91),Z2325,Z3430⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2487,Z3774⟩,⟨(R Z930 u81 81),(R u37 Z1882 37),Z2823,Z4068⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1159 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),(R Z1446 u76 76),(R u78 Z2370 78),Z3521⟩,⟨(R u79 Z757 79),Z1712,(R (R Z2591 u116 116) u122 122),Z3901⟩,⟨(R u91 Z982 91),(R u37 Z1910 37),(R u120 Z2895 120),Z4087⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3301 120)⟩,⟨(R u12 Z475 12),(R u94 (R u78 Z1538 78) 94),(R Z2408 u15 15),Z3632⟩,⟨Z797,Z1765,(R Z2642 u116 116),Z4001⟩,⟨Z1020,(R u37 Z1970 37),(R u121 Z2936 121),Z4116⟩⟩,⟨⟨(R u100 Z183 100),(R u121 (R u91 Z1265 91) 121),Z2255,Z3323⟩,⟨(R u91 Z554 91),(R u91 Z1584 91),(R u79 Z2428 79),Z3689⟩,⟨Z896,(R u100 Z1849 100),(R u101 (R u85 Z2745 85) 101),Z4033⟩,⟨(R u21 Z1050 21),(R u120 (R u100 Z2043 100) 120),(R u121 (R u91 Z3038 91) 121),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4159 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1109 85),(R u57 Z2080 57),Z3186⟩,⟨(R Z378 u136 136),(R u91 Z1390 91),(R (R Z2353 u14 14) u62 62),Z3491⟩,⟨(R u78 Z651 78),(R u94 Z1643 94),(R u121 Z2516 121),Z3816⟩,⟨Z936,(R u101 Z1890 101),(R u120 Z2837 120),Z4072⟩⟩,⟨⟨Z88,(R u85 Z1169 85),Z2147,Z3260⟩,⟨(R u1 Z421 1),(R (R Z1470 u30 30) u157 157),(R u78 Z2374 78),Z3545⟩,⟨(R u79 Z767 79),(R Z1734 u36 36),Z2600,Z3907⟩,⟨Z992,(R u101 Z1932 101),(R u120 (R Z2908 u116 116) 120),Z4091⟩⟩,⟨⟨(R u65 Z130 65),Z1219,Z2198,(R u120 Z3305 120)⟩,⟨(R u78 Z492 78),(R u94 (R u78 Z1542 78) 94),Z2413,Z3639⟩,⟨(R u79 Z811 79),(R Z1788 u36 36),Z2649,Z4019⟩,⟨Z1027,(R u101 Z1986 101),(R u121 Z2940 121),Z4121⟩⟩,⟨⟨(R u78 Z284 78),Z1288,(R u100 Z2263 100),Z3328⟩,⟨(R u91 Z558 91),Z1588,Z2439,Z3694⟩,⟨Z901,(R (R u100 Z1865 100) u116 116),(R (R Z2777 u56 56) u62 62),Z4039⟩,⟨(R u85 Z1060 85),(R u120 Z2047 120),Z3052,(R Z4139 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
