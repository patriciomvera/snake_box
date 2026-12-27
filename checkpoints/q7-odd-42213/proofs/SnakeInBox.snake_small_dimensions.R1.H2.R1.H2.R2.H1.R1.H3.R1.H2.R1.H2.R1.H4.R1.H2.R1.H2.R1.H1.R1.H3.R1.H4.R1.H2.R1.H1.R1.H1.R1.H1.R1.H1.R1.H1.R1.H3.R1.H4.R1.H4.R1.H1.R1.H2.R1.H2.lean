import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2652720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138555109113976) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 5436465223) (lf 141304224768221)) (node (lf 10268844169) (lf 106114751766697) (lf 119311441748119) (lf 3309875)) (node (lf 117110136283269) (lf 68723570810925) (lf 55531981545509) (lf 10939990040)) (node (lf 53330676293649) (lf 12027736550504854511682) (lf 7449927727) (lf 138550545711156))) (node (node (lf 873787397950718084) (lf 1053944579064430754) (lf 1712209) (lf 17249042624)) (node (lf 1187857) (lf 33538661720085) (lf 16711884953) (lf 3293509)) (node (lf 1237139) (lf 1564735) (lf 60480052543558) (lf 11275624488)) (node (lf 1368227) (lf 14564253833) (lf 7248412720) (lf 786499))) (node (node (lf 7231862348606289805445) (lf 8707709976289488437388) (lf 5839151123) (lf 3227925)) (node (lf 5570224147) (lf 1581225) (lf 53332555767885) (lf 3178845)) (node (lf 10268876937) (lf 35738154827808) (lf 136904835915945) (lf 15435874339)) (node (lf 125905424130181) (lf 745549) (lf 1859763) (lf 125358553464916))) (node (node (lf 13356032135) (lf 1450033) (lf 119311307530437) (lf 3211559)) (node (lf 10182836929063844724740) (lf 4094124083) (lf 14967038159) (lf 83572547584016)) (node (lf 990895282853200012) (lf 1613893) (lf 8389501029) (lf 126455112319016)) (node (lf 11745419399) (lf 5436448837) (lf 8389615675) (lf 1925216)))) (node (node (node (lf 286727) (lf 483375) (lf 7449731087) (lf 1153060609606910172)) (node (lf 9731940485) (lf 864788446912544936) (lf 8191327264458147414166) (lf 3309885)) (node (lf 47830433718279) (lf 12953559227) (lf 55531914428452) (lf 10201096216)) (node (lf 1581217) (lf 15503843527) (lf 7449927727) (lf 117660629778496))) (node (node (lf 4630585349) (lf 7315267629) (lf 6510223437) (lf 3195139)) (node (lf 97316511015049) (lf 32988905898004) (lf 549489738181656602) (lf 3227975)) (node (lf 14429642887) (lf 12953575611) (lf 131407277777063) (lf 12886237248)) (node (lf 29140078370853) (lf 14564237449) (lf 811091) (lf 15435874371))) (node (node (lf 4764803079) (lf 7449485359) (lf 14698602707) (lf 3211543)) (node (lf 14161191059) (lf 2039977) (lf 12839366271999406669900) (lf 3342685)) (node (lf 1269907) (lf 17248559281) (lf 16712016041) (lf 1925283)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 16712130775) (lf 136353669906516))) (node (node (lf 13745036271621) (lf 35737416605737) (lf 990910679573217476) (lf 3326247)) (node (lf 117108257235091) (lf 3959840795) (lf 53332488618016) (lf 105562780467216)) (node (lf 12819062927) (lf 11953940561512599404548) (lf 8389500973) (lf 138549740404776)) (node (lf 8486285992611741450374) (lf 7315497029) (lf 16980598971) (lf 15301697636)))) (node (node (node (lf 1106053) (lf 10994736881380318609442) (lf 16040730831) (lf 1153060608667254972)) (node (lf 918828891648401540) (lf 11289668610479358230546) (lf 9076798001593970114710) (lf 3244351)) (node (lf 10268893331) (lf 16980091067) (lf 1062977070778040516) (lf 10201333784)) (node (lf 12953329817) (lf 15503777927) (lf 7449976913) (lf 12885778496))) (node (node (lf 10000343173) (lf 11879686309) (lf 14027448465) (lf 3293443)) (node (lf 7674638256168252850316) (lf 1466535) (lf 16846151899) (lf 3195211)) (node (lf 18143619768341) (lf 1564847) (lf 9076870068535266394278) (lf 14227767331)) (node (lf 55528088969221) (lf 1044953874766020804) (lf 2056439) (lf 1597547))) (node (node (lf 2582715319200744800263) (lf 7449600047) (lf 1744981) (lf 3277083)) (node (lf 1220629) (lf 12148088985) (lf 14832853205) (lf 3178861)) (node (lf 12550627475) (lf 565315) (lf 909419) (lf 98967321215016)) (node (lf 1368103) (lf 1925325) (lf 2023639) (lf 126458199326806))) (node (node (lf 9740061023700435124228) (lf 35737416572945) (lf 990910679573102740) (lf 3260715)) (node (lf 10268876933) (lf 9224227824150620029082) (lf 1859683) (lf 117657408552976)) (node (lf 999903581619568790) (lf 15369674949) (lf 139104127590605) (lf 116560312827956)) (node (lf 26391030841380) (lf 15906513101) (lf 68727731888189) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 1925293) (lf 16040845519) (lf 999486)) (node (lf 11745239183) (lf 1532083) (lf 16711885015) (lf 3350935)) (node (lf 14429659287) (lf 16980123837) (lf 1062977070777794724) (lf 15771828248)) (node (lf 319523) (lf 14027382981) (lf 7382859856) (lf 14227767363))) (node (node (lf 13221601413) (lf 11611185293) (lf 5839167571) (lf 3178761)) (node (lf 1543675923) (lf 1581237) (lf 1810525) (lf 3342667)) (node (lf 17593863946260) (lf 35738356162593) (lf 136904835916005) (lf 786467)) (node (lf 88255274378863047984037892) (lf 1044953874766020744) (lf 2056419) (lf 16912449603))) (node (node (lf 11208351879) (lf 16040452263) (lf 50583239802948) (lf 3227941)) (node (lf 29138736029701) (lf 16711491737) (lf 16980353237) (lf 3285391)) (node (lf 12684894357) (lf 1614019) (lf 1958123) (lf 116559507521576)) (node (lf 10847144907794593103878) (lf 1794243) (lf 1153058410315186392) (lf 138552827412566))) (node (node (lf 84122371432581) (lf 91880723694654925561987088) (lf 47834259308566) (lf 3211569)) (node (lf 117110136316053) (lf 68723570860085) (lf 8634112179769926238370) (lf 15771762704)) (node (lf 1318945) (lf 8412670172895966150788) (lf 1135037413930401964) (lf 126455917625396)) (node (lf 11342766245) (lf 15906611405) (lf 68727664771132) (lf 16643981419))))) (node (node (node (node (lf 155653) (lf 385069) (lf 7449747535) (lf 139105067180221)) (node (lf 11342585993) (lf 97318390276241) (lf 122609976631447) (lf 3178813)) (node (lf 7822230218758660702340) (lf 11658630518499585720364) (lf 59930162274341) (lf 92369177608216)) (node (lf 1297089473536073744) (lf 12027664488512300269574) (lf 909391) (lf 12885450816))) (node (node (lf 1089541) (lf 1417261) (lf 6510223439) (lf 17249009856)) (node (lf 44533509398537) (lf 32988906012708) (lf 1794139) (lf 3342661)) (node (lf 14429642899) (lf 4362592315) (lf 60480052543526) (lf 12080021539)) (node (lf 1466531) (lf 14564335813) (lf 1007715) (lf 1597536))) (node (node (lf 1105927) (lf 1433647) (lf 14430150867) (lf 3277077)) (node (lf 10134659219) (lf 1581209) (lf 68725987057749) (lf 3244381)) (node (lf 14563877013) (lf 12953575601) (lf 15638257833) (lf 15436374118)) (node (lf 99517413499013) (lf 745551) (lf 1728691) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 121510330785941) (lf 3227943)) (node (lf 10182981044251920580612) (lf 8254890043) (lf 122610177982670) (lf 10939924496)) (node (lf 990895282450497676) (lf 55531042086981) (lf 7315693645) (lf 11275165736)) (node (lf 15503581351) (lf 6241787981) (lf 1007707) (lf 16643981408)))) (node (node (node (lf 548871) (lf 876591) (lf 495439944778039310) (lf 1153060609606910140)) (node (lf 11611021453) (lf 1466419) (lf 9076798002144061571222) (lf 3326269)) (node (lf 1252013892092182534) (lf 139101174472891) (lf 59380406452260) (lf 13087473688)) (node (lf 10805780625) (lf 13893165191) (lf 131407143362735) (lf 12885688384))) (node (node (lf 2483200005) (lf 4094009381) (lf 53331750395921) (lf 3227907)) (node (lf 6493974569610265067656) (lf 12685058213) (lf 14967087323) (lf 3293511)) (node (lf 1761431) (lf 1581247) (lf 128108608413863) (lf 548899)) (node (lf 55528357437477) (lf 15638143185) (lf 811059) (lf 15436636262))) (node (node (lf 2617434119) (lf 4228243495) (lf 14430134419) (lf 3277079)) (node (lf 14161207443) (lf 2039961) (lf 12839492374438441861196) (lf 3318163)) (node (lf 1532059) (lf 17248559265) (lf 1117020816129425576) (lf 16644333688)) (node (lf 6641602578041397330052) (lf 1695949) (lf 2040055) (lf 138552693194836))) (node (node (lf 22541666164741) (lf 3288703017) (lf 990910679573217428) (lf 3162411)) (node (lf 12147925139) (lf 12819341499) (lf 6510313504) (lf 9664225296)) (node (lf 14966546575) (lf 14295867589) (lf 68726792429645) (lf 105565196386356)) (node (lf 1384489) (lf 7315628109) (lf 1135045110511911098) (lf 15772450916)))) (node (node (node (lf 1204357) (lf 1433773) (lf 14966972615) (lf 8255299647)) (node (lf 9731956871) (lf 1482931) (lf 14564384981) (lf 3277119)) (node (lf 118207768879251) (lf 12953559221) (lf 1062977070778040484) (lf 125354526933016)) (node (lf 12953329809) (lf 118211393151111) (lf 7449976881) (lf 15772155968))) (node (node (lf 11074084997) (lf 11879686285) (lf 14027432081) (lf 3318163)) (node (lf 7674638256168252850312) (lf 1564839) (lf 14967070875) (lf 3244363)) (node (lf 13745439023113) (lf 1581121) (lf 9076843046387410583718) (lf 14228414548)) (node (lf 29140078338053) (lf 972891882010476680) (lf 2023651) (lf 1925315))) (node (node (lf 10134560903) (lf 11879702695) (lf 51132995624981) (lf 3178785)) (node (lf 29138736029715) (lf 12953395353) (lf 16980353243) (lf 3260781)) (node (lf 14832328853) (lf 581699) (lf 876643) (lf 105564391079976)) (node (lf 56628003282983) (lf 1695939) (lf 2039929) (lf 14362173526))) (node (node (lf 9731907719) (lf 4362477609) (lf 1761367) (lf 3309867)) (node (lf 12147957909) (lf 1548349) (lf 6913040483) (lf 9664462864)) (node (lf 999903581619568782) (lf 14295801989) (lf 139104127590573) (lf 117659824472116)) (node (lf 22542538801160) (lf 14832738501) (lf 68726792364093) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 1433763) (lf 14966972559) (lf 901182)) (node (lf 13892722831) (lf 1466515) (lf 14564384921) (lf 3178821)) (node (lf 10268893319) (lf 12685058221) (lf 1892455) (lf 136349643374616)) (node (lf 417827) (lf 14564253893) (lf 7382859824) (lf 14228676692))) (node (node (lf 11074183301) (lf 15906218149) (lf 6107603027) (lf 3293449)) (node (lf 1812111379) (lf 1482921) (lf 53332555817045) (lf 3178833)) (node (lf 13745371906056) (lf 35738289143856) (lf 15638257893) (lf 1335392)) (node (lf 88255274414894044026257412) (lf 1044953874766004360) (lf 2056403) (lf 16913031292))) (node (node (lf 13355835527) (lf 16040583343) (lf 50583239802900) (lf 3309861)) (node (lf 46730922074117) (lf 1116998272785121432) (lf 16980353229) (lf 3252619)) (node (lf 846764701211852940) (lf 1630403) (lf 1925347) (lf 117659019165736)) (node (lf 96218610196615) (lf 1925339) (lf 2056315) (lf 15301640288))) (node (node (lf 9731907717) (lf 106114751783081) (lf 5839044630) (lf 3326257)) (node (lf 12147925125) (lf 35738221977645) (lf 1876069) (lf 136349106503696)) (node (lf 35736342700049) (lf 1630279) (lf 1957999) (lf 12080472116)) (node (lf 15637749927) (lf 15906480269) (lf 563017030879117372) (lf 16644923512))))) (node (node (node (node (lf 286725) (lf 368675) (lf 7449731143) (lf 141304224653533)) (node (lf 11342651529) (lf 106114751766673) (lf 118211661586583) (lf 3244349)) (node (lf 1237015) (lf 11658900736126696767532) (lf 59380406698052) (lf 98966247473176)) (node (lf 1319065) (lf 12027736546106338197510) (lf 909359) (lf 13087801408))) (node (node (lf 1409359877) (lf 3288703013) (lf 53331750412305) (lf 3162371)) (node (lf 2951695242168969035784) (lf 32988906012692) (lf 6241869907) (lf 3162439)) (node (lf 14429642899) (lf 4362592303) (lf 56631426072614) (lf 12080930868)) (node (lf 1859747) (lf 14027366537) (lf 1007699) (lf 15301640259))) (node (node (lf 1543577607) (lf 3288719399) (lf 14698586323) (lf 3326229)) (node (lf 10403094675) (lf 2040001) (lf 68725987057741) (lf 3277149)) (node (lf 7969714099905612644488) (lf 17248559295) (lf 16712016101) (lf 876579)) (node (lf 125906229502117) (lf 745539) (lf 1126035161941164210) (lf 14227955796))) (node (node (lf 1122313) (lf 3288719401) (lf 117112149942421) (lf 3260711)) (node (lf 10182981059645083369476) (lf 4228341811) (lf 53332555735073) (lf 92368640737296)) (node (lf 990895282853150860) (lf 55531042021381) (lf 7315693613) (lf 15771959336)) (node (lf 127005338427527) (lf 7315529805) (lf 1007675) (lf 16912449632)))) (node (node (node (lf 286739) (lf 483363) (lf 14027448519) (lf 1153060609606779068)) (node (lf 13758505101) (lf 3959857203) (lf 9076770979996205891734) (lf 3162431)) (node (lf 1252047976952643590) (lf 12685107381) (lf 128108474179749) (lf 116558433779736)) (node (lf 12953329809) (lf 15503909063) (lf 131407344877774) (lf 125357211287616))) (node (node (lf 4630683653) (lf 7315234853) (lf 6510223377) (lf 3252619)) (node (lf 7674566190327676371080) (lf 12148056213) (lf 14832853147) (lf 3342663)) (node (lf 14429642887) (lf 12953575599) (lf 127008828350631) (lf 1335363)) (node (lf 29139809902597) (lf 14564335753) (lf 679987) (lf 876611))) (node (node (lf 4764917767) (lf 7449468967) (lf 14698569875) (lf 3293463)) (node (lf 14161240211) (lf 12953493673) (lf 12839492372788973043788) (lf 3309923)) (node (lf 1794203) (lf 9445602264933595480224) (lf 1925227) (lf 16912449571)) (node (lf 8412490009117514285188) (lf 1679555) (lf 16577781975) (lf 14362083414))) (node (node (lf 22541666230281) (lf 35737416605713) (lf 972894631594852500) (lf 3195179)) (node (lf 14295408787) (lf 12550824091) (lf 6510215200) (lf 13087408144)) (node (lf 855771900466610318) (lf 15369609413) (lf 68726792429613) (lf 12080144436)) (node (lf 26940786663461) (lf 14027432133) (lf 2072701) (lf 136354743648356)))) (node (node (node (lf 1335429) (lf 1417379) (lf 16040714439) (lf 999534)) (node (lf 96216999387271) (lf 12550840499) (lf 136903762043093) (lf 3309887)) (node (lf 10268893319) (lf 12953559213) (lf 1044961022799544484) (lf 126454038577176)) (node (lf 106113677861009) (lf 127008023044231) (lf 7449747505) (lf 136352327729216))) (node (node (lf 13221568645) (lf 15906250925) (lf 114912791199888) (lf 3326211)) (node (lf 7674638256168252833928) (lf 1368215) (lf 14698569883) (lf 3260747)) (node (lf 18143619768329) (lf 35738356260913) (lf 9076870068535266164902) (lf 14362001443)) (node (lf 55528894341157) (lf 1044949476048404616) (lf 2023635) (lf 16643981379))) (node (node (lf 11208302727) (lf 11879702671) (lf 46734814781461) (lf 3211553)) (node (lf 46730922074131) (lf 16711688361) (lf 139103053717709) (lf 3309933)) (node (lf 12684845197) (lf 680003) (lf 1007723) (lf 11274838056)) (node (lf 56627600613383) (lf 1794255) (lf 17249018089) (lf 15772336214))) (node (node (lf 10268778631) (lf 3288670225) (lf 5839142982) (lf 3326251)) (node (lf 14295441557) (lf 35738222026805) (lf 106993846205060452603936802) (lf 125353990062096)) (node (lf 999903581619536014) (lf 15369543813) (lf 139104127393965) (lf 12080382004)) (node (lf 26391030841352) (lf 15906480325) (lf 68727664902236) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 1532079) (lf 16040714383) (lf 141304224751809)) (node (lf 11745222791) (lf 1482805) (lf 16711885013) (lf 3227973)) (node (lf 118207768879239) (lf 16980091061) (lf 61029808365639) (lf 138548666662936)) (node (lf 811043) (lf 13356277897) (lf 60480387940400) (lf 14362001475))) (node (node (lf 13221666949) (lf 15906349229) (lf 5704933395) (lf 3326217)) (node (lf 3422724115) (lf 1482905) (lf 68725987057755) (lf 3211601)) (node (lf 17593863946248) (lf 35738289143840) (lf 128108608659625) (lf 15301640227)) (node (lf 125905692598437) (lf 647245) (lf 2056371) (lf 117661971955796))) (node (node (lf 11208417415) (lf 16040452239) (lf 46734747664404) (lf 3326245)) (node (lf 46732801155093) (lf 1531963) (lf 1135028616763703500) (lf 3187075)) (node (lf 990879889287708812) (lf 1728707) (lf 2056427) (lf 11275075624)) (node (lf 11342766215) (lf 1053962173398220994) (lf 1024123) (lf 15435874400))) (node (node (lf 10268778629) (lf 97318524493969) (lf 122610110882003) (lf 3227955)) (node (lf 14295408773) (lf 68723839311925) (lf 59930162520133) (lf 138548129792016)) (node (lf 53328528744465) (lf 56630687948871) (lf 909415) (lf 15772057652)) (node (lf 11879653541) (lf 8707854109071898083468) (lf 68726725247036) (lf 16912449643))))) (node (node (node (node (lf 155655) (lf 385059) (lf 5302181903) (lf 139104127525053)) (node (lf 1155085) (lf 106114751733905) (lf 9076798002144061571270) (lf 3277117)) (node (lf 47830433718291) (lf 11658900734477227950124) (lf 59380406698020) (lf 105563317338136)) (node (lf 1319057) (lf 14430101703) (lf 7449927759) (lf 116561118134336))) (node (node (lf 2483101701) (lf 4094042157) (lf 5436465169) (lf 3187075)) (node (lf 97316511015053) (lf 29140413874196) (lf 8255152219) (lf 3211591)) (node (lf 1237127) (lf 1432179870104240174) (lf 60480052314150) (lf 12885426211)) (node (lf 1351717) (lf 15638143173) (lf 1007667) (lf 15302418532))) (node (node (lf 2617319431) (lf 4228259887) (lf 14295916691) (lf 3162391)) (node (lf 12013707411) (lf 1384601) (lf 68725718556749) (lf 3293533)) (node (lf 155035032051730) (lf 12953559217) (lf 15638241449) (lf 1335403)) (node (lf 125905692565637) (lf 876635) (lf 16712130791) (lf 15772319828))) (node (node (lf 22541666164743) (lf 4362477615) (lf 121510599237781) (lf 3309863)) (node (lf 10268876947) (lf 8254906427) (lf 6510313552) (lf 98965710602256)) (node (lf 10403111055) (lf 11953868503918561476612) (lf 8389501005) (lf 136350717116456)) (node (lf 15503515783) (lf 6241755205) (lf 16980599003) (lf 126459138850916)))) (node (node (node (lf 9518817198302440767492) (lf 876603) (lf 14966989007) (lf 1139548160517701820)) (node (lf 13758472325) (lf 3557187603) (lf 9076798002144061472918) (lf 3211583)) (node (lf 10268893331) (lf 139100906021045) (lf 130307497435301) (lf 117657945423896)) (node (lf 10805780625) (lf 14430036103) (lf 131407344681134) (lf 126456722931776))) (node (node (lf 4630814725) (lf 7315365933) (lf 12396644407632502292496) (lf 3260675)) (node (lf 7674638247921714299016) (lf 846776247694688404) (lf 14967070931) (lf 3162443)) (node (lf 1253401) (lf 1564859) (lf 9076870068535266394310) (lf 1597603)) (node (lf 55528894308389) (lf 15638143113) (lf 67076786634802) (lf 1925187))) (node (node (lf 4765048839) (lf 4228243471) (lf 8043744303020015894674) (lf 3326231)) (node (lf 7748434236364146507923) (lf 12953493657) (lf 139103053766869) (lf 3342691)) (node (lf 14698111123) (lf 1597507) (lf 893035) (lf 16912769148)) (node (lf 8412526037914533249156) (lf 1794253) (lf 2023655) (lf 125358687682646))) (node (node (lf 9739988966106397196292) (lf 4362477613) (lf 990909030104334484) (lf 3244331)) (node (lf 117110136283283) (lf 16845856923) (lf 53332488618016) (lf 116557896908816)) (node (lf 999887088542466190) (lf 13758931077) (lf 110016824868412175078228012) (lf 13087703092)) (node (lf 26940786647049) (lf 14832771277) (lf 68727732019293) (lf 138553766936676)))) (node (node (node (lf 1597573) (lf 1532077) (lf 13893165199) (lf 8188182590)) (node (lf 113809185431687) (lf 12148170899) (lf 119311441764505) (lf 3326271)) (node (lf 1253527) (lf 139101174472877) (lf 1062975421309026468) (lf 10201423896)) (node (lf 303139) (lf 8486466157489704943750) (lf 7315529777) (lf 138551351017536))) (node (node (lf 11074117765) (lf 12684992677) (lf 1728595) (lf 3350935)) (node (lf 1204243) (lf 1107989973884518550) (lf 9224371956933029675162) (lf 3293515)) (node (lf 18143619751945) (lf 35738356260897) (lf 9076870067985174806694) (lf 14362632278)) (node (lf 55528894275589) (lf 1044953874094915720) (lf 2023603) (lf 16644595832))) (node (node (lf 13355786375) (lf 16040468655) (lf 51132995510293) (lf 3178789)) (node (lf 46732801122323) (lf 16711688345) (lf 14832804045) (lf 3342701)) (node (lf 14832328845) (lf 811075) (lf 1941739) (lf 13087604776)) (node (lf 10846892702916925472774) (lf 1925327) (lf 17249018073) (lf 136353804124246))) (node (node (lf 11342520455) (lf 4362477585) (lf 5839142934) (lf 3178801)) (node (lf 117108257235077) (lf 68723839311931) (lf 15504023779) (lf 126453501706256)) (node (lf 999903581216882830) (lf 125908377182341) (lf 1067481769849749676) (lf 125356405981236)) (node (lf 26391030824968) (lf 13758931085) (lf 68727664902204) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 1925295) (lf 8781650092566125265038) (lf 17249042680)) (node (lf 13892968591) (lf 29140480991253) (lf 14564368537) (lf 3260741)) (node (lf 14429659287) (lf 16980091053) (lf 61029808136231) (lf 11274616867)) (node (lf 1351843) (lf 14564335815) (lf 7382630448) (lf 14362894422))) (node (node (lf 13221798021) (lf 15906218125) (lf 6107619411) (lf 3178773)) (node (lf 3422740499) (lf 2039989) (lf 68725718605909) (lf 3293521)) (node (lf 17593863929864) (lf 35738289045536) (lf 16712016103) (lf 15302156388)) (node (lf 125906229469349) (lf 630851) (lf 1859795) (lf 14227865684))) (node (node (lf 13355901063) (lf 8781505959783715618958) (lf 50583239688212) (lf 3162407)) (node (lf 46732801122309) (lf 4228358203) (lf 14967070935) (lf 3219847)) (node (lf 990895282853200020) (lf 1859779) (lf 1941613) (lf 125355600674856)) (node (lf 15503532199) (lf 1679437) (lf 8389615707) (lf 876640))) (node (node (lf 11342520453) (lf 106114751783057) (lf 119311441748167) (lf 3277107)) (node (lf 14295670933) (lf 68723839311917) (lf 59930162520101) (lf 10200834072)) (node (lf 53330676293657) (lf 56630687883271) (lf 7449927759) (lf 136351522422836)) (node (lf 15637815465) (lf 1695823) (lf 141304224768237) (lf 16913358972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a401c37d08e9 0x177430c480589b2 0x202621c8476900f 0x202e2fa85a508b1) (w 0xed2406c5a50c31 0xfdc048480f8a86 0x204606e82a487ef 0x204e033806b001d)) (q (w 0x20562db85c10a61 0x11da40bc57d0c2d 0x3b401048198b5a 0x206e234846b007a) (w 0x182440ec5bb08d5 0x208621c845a903f 0x43e08781150041 0x122624485b5091d))) (q (q (w 0x123e080837308d9 0x1d4a332c6d90cc9 0x1e2a16cc79505b2 0x1d4a411c7e50c3a) (w 0x882168c2d1059e 0x1482412c329065a 0x12743b8482789e6 0x12743c348298efe)) (q (w 0x127c3e4482b8f2a 0x1274386482d8942 0x1dc2417c82d0e36 0xb5c16c4831893e) (w 0xb5c169876685af 0x1b6436942d785b2 0x1b4e24f87be85b3 0x20ce3a985470f19)))) (q (q (q (w 0x144241ac49f0f0d 0xb1c3a948378a8e 0xb0438348398586 0x14ca41dc8390e06) (w 0x1e3c1c685cd03be 0x14ca41ec7890ea6 0x150c3c7483f871a 0x123241ec753107a)) (q (w 0xb5438d4841871a 0xb5616b87030e0e 0x185216bc5dd0c29 0x211623a88438b4a) (w 0x1172423c36b08d1 0x177430b48498872 0x21361c784889097 0x882427c6490215))) (q (q (w 0x12843bf42818502 0x214e1b5847090a3 0x193242ac5a70c29 0xb4c3a846338c66) (w 0x1dda168c2d10ed6 0x15f42cf464d86e2 0x19cc36586b690af 0x211242cc2110792)) (q (w 0x82203c4070812 0x18dc33a4409871e 0x3d40a246758422 0x21762d5850890b7) (w 0x11d242fc31d0c19 0x17a4110486186f6 0x21960c2814490c7 0x21a63b8886781ea))))) (q (q (q (q (w 0x21ae07980f50ee1 0x11aa436c57d0c35 0x135c1ee486f89b2 0xb1c3a8487189a2) (w 0x18dc3274873857a 0x1d2c3db80208c9f 0x21d61c7848c8f6f 0x77c43bc5cf0a69)) (q (w 0x21ee261871c90f3 0x1232204c35b0811 0x157c308487d8b86 0x22062f1861890ff) (w 0xf72441c5a70c31 0x16b422e488589a6 0x19ce3398210910f 0x53e226814f096d))) (q (q (w 0x43a226c80d08ed 0x43e08c87370f3e 0xaa240dc8711035 0x3f42384871835e) (w 0x8426b836b1113 0x206c222844707ba 0x222e26b88529037 0x17e2446c0810289)) (q (w 0x1941dd488f8bba 0x17742fb48918842 0xa8a44ac55f1127 0x12cc2714897835e) (w 0x5d40b684131133 0x22761b885149137 0x227e0d381af0e26 0x206a450c5ad0549)))) (q (q (q (w 0x6841ad8389093a 0x229638c88a380c2 0x19bc453c6db0c55 0x8ec2bc48a9801e) (w 0x7c2455c5110a2a 0x229c35948ad835e 0x1aca453c3c9001e 0x168c28348af8db6)) (q (w 0x53426984b69163 0x22d62b885109167 0xc46188831f0441 0xff2442c4db1109) (w 0x8840108575007a 0x5340a580c507ba 0x2214188816502c2 0x842f3814e916f))) (q (q (w 0x22dc046808907ba 0x14220a7c187110a 0x18dc31a48b9835e 0x18de14b80ce8c6b) (w 0x22ee22c85a90a09 0x11d245ec2990b89 0xe3438788bf8872 0x22961bd88a50e1a)) (q (w 0x2ee22d80bb028d 0x17120a3c5dd0be9 0x138c25788c18bce 0xf742ba8220895f) (w 0x184430685e70bd2 0x78c442c8850622 0x231621c88609187 0xd02463c1af0a15)))))) (q (q (q (q (q (w 0x12743ac48c985fa 0x20a417e834104e6 0x15a42fb48cb8ba6 0x20ac0bf88ca919b) (w 0x176416282bf0ba6 0x20ae0ef852b0b8e 0x2292465c2731191 0x10b4276482b9056)) (q (w 0x144c2af85f4919f 0x18b4315800e91a3 0x23562d6845a91a7 0x130c22d48d78986) (w 0x6bc46887ce91b3 0xe3446b82a7034e 0x1774410852d0a56 0x235415348d18986))) (q (q (w 0x229406e88d091ab 0xe343ad48d19056 0x130c06e882111a2 0x2346452882b03be) (w 0x1dca46bc14b02e1 0xdec1c688db917e 0x20ae41588d1057e 0x17e2468c06d0279)) (q (w 0x41409c48dd85fa 0x23861f485f491bf 0x842471c14b02c1 0x37446a48a99152) (w 0x69c1b0851491cb 0x239e06e88e508be 0x374474c5a70549 0x1d4446ec8dd05fa)))) (q (q (q (w 0x19bc10848eb8ea6 0x116c2d285f48cdf 0x23be2d385f491db 0xf22478c5a30a09) (w 0xc3411048f38d66 0x16942fc430d8636 0x16f415748f588b2 0x22b247cc85f11ef)) (q (w 0x221c15348fb84e6 0x23fe0c380b491fb 0x592480c0dd054d 0xa2c15749038112) (w 0x241e2b98512920b 0x3a484c36108b9 0x1f62312c6270c4a 0x1e5a313c38d118a))) (q (q (w 0x374410490b858a 0x11ea487c4c3121b 0x15842fa4911820a 0x240248ac5dd1227) (w 0x1e2248bc1970336 0x130c46e8919858a 0x246e452838d118a 0x231448d82bf0ee5)) (q (w 0x1162313c38d0c4e 0x1a3c193491b86c2 0xf2435886df123b 0xe344628788923f) (w 0x1f3a490c6270c3a 0x37447388d5035e 0x14b429581df0eb6 0xf72473c0dd1042))))) (q (q (q (q (w 0x22dc0b08433029a 0x840448311030e 0x13b245bc7d5016e 0x1acc1e489238846) (w 0x22dc409862b0c5a 0x1f4c1ad806d0de2 0x4fc0bf879d0e6a 0x77c0f1875b0712)) (q (w 0x12e426084bb118a 0x1840d080dd11ce 0xdec46d462b82fe 0x189c490862b057e) (w 0x13aa315c8a5071a 0x1574304862d8972 0xd6c0f188850aae 0x189c31583890342))) (q (q (w 0x230a359c8a502fe 0xd6c16281a10f26 0x189c31583890d66 0x12743e388848c4f) (w 0x6842ec835b0712 0x78c313852b0b8e 0x18ae24e85d88a57 0x53a359c42109d9)) (q (w 0x10b437787c706b6 0xe2425786b309da 0x171c0f182b1071a 0x5fc29680610342) (w 0x189c295861d0f0e 0xe2440d414f914a 0x1840d0835b0faa 0x1ace24e814e895f)))) (q (q (q (w 0x179c300884707b9 0x10dc2e2855d0b8a 0xe341c484af08ea 0xdec1ad86b30562) (w 0x14ac0a7852d0b8e 0x12be1bb8514829f 0x20ac295c2c50c41 0x53e313814f0f96)) (q (w 0x1b421682750149 0xb143c340a582fa 0x189e06c813e8c03 0x53a359c14902bd) (w 0x22c05848139146 0x20ae2d385f89037 0x1e4c4094885854a 0xa6c2e248a3858a))) (q (q (w 0x52406748b7888e 0xa6c462c0ed1187 0x77c3a948db888e 0x17ee2ee85fa91cf) (w 0x12e444449218abe 0x22dc010837309d6 0x228c0bf88130aba 0x2294296835b0342)) (q (w 0x53c2e3849d00c2 0x1e603c80ac80c3 0x1820a7c0c502dd 0x6140ba40618596) (w 0x204e221848a8a5b 0xbb617782ed0b89 0xbbe2b483010bed 0xd0203cc08900f1))))))) (q (q (q (q (q (q (w 0xc54110488984e2 0x161430a43158612 0x229603686f29147 0x166a492c36108e1) (w 0x5440bb49278abe 0x141a0bbc32f0242 0x24ae15389298b56 0x11e4496c5a90a41)) (q (w 0x24c604c80b2925f 0x14ca499c57d0c29 0x24d62e3853909ee 0x49449bc44b0919) (w 0x168c2fa49398ba2 0x148a49ec5051277 0x10542c7493f89e6 0x161c2c488589283))) (q (q (w 0x251627b85309287 0x148a4a3c57d127d 0x15f429049498afa 0x25362be859a9297) (w 0x17da4a7c5a30a41 0x12e423849518ac2 0x97e04c825e92a7 0x57a4aac14b05e1)) (q (w 0x182c3ff49578296 0x256e2be87c292b3 0x14da4aec0570a65 0x18d4007495f8b9a) (w 0x258604c81748c6b 0xee24b1c0930165 0xdc0b249658722 0x25a6279852492cf)))) (q (q (q (w 0x25ae2af85db0c1d 0x1b824b6c2310511 0x26c20f496f84ea 0x25ce13a86ee92e3) (w 0xc2e18b830b0441 0x1a724bac2750dd1 0x22be1b483c9115e 0x25de30485b90a2d)) (q (w 0x25e601b82390399 0x25e21fbc03907ed 0x15742f54979833e 0x16362ac858c8bd7) (w 0x13e21cbc35b072d 0xd7422744f986be 0xde61ac8378889f 0x163a0f4c1a103d1))) (q (q (w 0x155c2bb458f8ab2 0x15e62ab85788aef 0x72a0e6c19f0399 0x67c0e741cb833e) (w 0x25062ac8940839f 0x75a2b7c54f0add 0x6640ec41d78332 0xa460cd829083b3)) (q (w 0xe0a1b4c35106d1 0xd4c1c0438386a6 0xe161a983848703 0x13d21b3c35106cd) (w 0x65c0dc44f58aa6 0x6ee0cb81ba8373 0x250a03cc18f00f1 0x18c400749438aa2))))) (q (q (q (q (w 0x18a6314800e8c63 0x842007c62f001d 0x19b4108462f8cd6 0x84633882108cd7) (w 0xa42336c67d0521 0x1a0414846718cfe 0x19f635783c88523 0xf2233fc6b10791)) (q (w 0x1adc1e446818d6a 0xf2635c83c88d5f 0x13d2358c6cf09e9 0x1b7434644f58d9a) (w 0x191e36e86468d1b 0x1a9232fc6dd0cbd 0x1b7431746a58dba 0x19f636e867c8c5f))) (q (q (w 0x19aa314c6df0c51 0x1b7c33f466b8dbe 0x190636d86408cff 0x198a32cc6db0cb1) (w 0x1b6c34e46638db6 0x1aa636d86a88d3b 0x1a7a336c6db0cd9 0x1b64007469f8db2)) (q (w 0x84636c8210801f 0x18ea340c6d90d01 0x1b2c350463b8d96 0x1aae36586aa8d43) (w 0x1b1a35ac6cb0d7d 0x1b2c31846b78d96 0x1abe36586ae8c63 0x197234bc6990d2d)))) (q (q (q (w 0x1a64334465d8d32 0x18f634c863c8cd3 0x1a2a322c6990c89 0x1a6433d468b8d32) (w 0x1a663d980208cf7 0x821e9c3d30041 0xd64010435d86ba 0x1ae63d8802086b3)) (q (w 0x821a7c34f0041 0xd7c010435b86b6 0xf361e6802086bf 0x821ecc3d90041) (w 0x1e9c01046bf8eae 0x1b2e3cd80208d8f 0x82366c7850041 0x1e7c01046cf8f76))) (q (q (w 0x1b6e3d580208db3 0x8236ec70b0041 0x1dbc01046df8f46 0x8637680208e17) (w 0xf7200fc01f07b9 0x5c1ee46ed8e5e 0x6e00d83dc802f 0x1a621eec7490dd9)) (q (w 0x69427c46998e92 0x1ae63a386b889f3 0xd7a1a7c72d069d 0x674358435f834a) (w 0x13d60ce84f48d63 0x1b1a35fc7210d7d 0x1ccc36546c78e7e 0x1b3639486cc8d97)))))) (q (q (q (q (q (w 0x1b62367c74f0d9d 0x1d0c36d46d98e6e 0x1b7638086dc8db7 0x1c2a36fc73b0dbd) (w 0x1b8c01046ed8e4a 0x1b8e0d7892a8043 0x17f4385c55f0a2d 0x11b425c85bf0e5f)) (q (w 0x2174151474988e2 0xdcc1ae4757835e 0xa3c14688a88edf 0xaa415281ad0f0b) (w 0x6c00f87b68f37 0xd623cfc7fb002e 0xa8a3d1c11b0222 0x173c29947a79252))) (q (q (w 0x18323d8c1df0f57 0x16ec3d9c577047a 0x207c235847107ea 0x3a407b86be8f77) (w 0x8a41f48858903f 0x217628385090a9e 0xcfa495c57d0ef1 0x1ecc304497b84ee)) (q (w 0x46c08886be8f67 0x25fe0ef853092fb 0x9d44c0c06d03ed 0x26161b0846e9307) (w 0x25444c3c5a7112d 0x6c434d83669313 0x262e28385050cfa 0x5924c6c2730681)))) (q (q (q (w 0x24ec283498f92f2 0x10f421d88a69277 0x264e21484ee9323 0x116a4cac23b0aed) (w 0x221c15249979322 0x183411a88629333 0x75445448638c22 0x7440f848a983a6)) (q (w 0x188a4cec1a71337 0x9fc110499f8666 0x10a41e449a1850a 0x178c30a49a38846) (w 0x183a4d3c9a3134b 0x23415785770b7a 0x26a60b289790116 0x12324d5c5630b31))) (q (q (w 0xa544aa49ad8b76 0x12e42ed860c935f 0xc1a4d8c4e70c32 0x6ac4d9c62f0d06) (w 0x4ac15b81d103e2 0x1cc42f6829d064a 0xc8414985d10f8a 0x5fc19f834105be)) (q (w 0x1f0415c878704e6 0x10a44cb49b58f7a 0x12a24cbc4e50846 0x268c21d85e30176) (w 0x2ee10886750ca2 0x1ac0338137132d 0x153c2a8859a8ca3 0x6640cb81f0932f))))) (q (q (q (q (w 0x34425c89a8936f 0xd44375845d08b2 0x112445949b986aa 0x33a459c5e709be) (w 0x52414b844b0246 0x1cc3db49bb81d6 0x1fec4d086fa937b 0x3c32547fb8e96)) (q (w 0x35402589bf821a 0x4fc09e81f501b6 0x1b542b749c1936e 0x268c27649c38d5e) (w 0x36c0d58368938b 0x11642c2869d0176 0x23cc0fb85e508b6 0x194430c880d0c36))) (q (q (w 0x220427284230852 0x13f627e85ae8177 0x13aa4e3c4bb08b1 0x7640f849c98976) (w 0x15f44e6c5011397 0x176c2cd88a30b5e 0xda4308860d0abe 0x116c22e80bf0972)) (q (w 0x264446980d50272 0x270434e806b00ce 0x108c4e288f30cd2 0x21fa4e7c9c90852) (w 0x13bc2d089d18972 0x275628085ae93a7 0xa4c06881a7055d 0xd5c3d2845d0a12)))) (q (q (q (w 0x11724ebc35506a2 0x158c28185831322 0x4dc32885a10b3e 0x7c40fa802700ce) (w 0xc8405d89b08ca3 0x4ac32881d1056e 0x1e243c685d10526 0x5e40bf817d1372)) (q (w 0x273c4e940bb83d6 0x265c31180bb13ae 0x2ee15c89b5136e 0x1832328c06503ed) (w 0x13044c949b18bd2 0x26a411f83f69327 0x3fc307816508de 0x5e40f585bd09b2))) (q (q (w 0x25e415743f78886 0xfdc26c80ff02ca 0x26a21fbc17903d6 0x26d637884d901fe) (w 0x7ac0bc817d07ee 0x190e007864287ef 0x3fc4dcc49308d5 0x275e22184d9139f)) (q (w 0x276633e86c10999 0x1ba24ebc9d70175 0x61c37849db830e 0x274c21689b513bb) (w 0x275c15c81eb0c46 0xeca05dc0bb07ee 0x3fc23543f78716 0x135442349b589b2)))))))) (q (q (q (q (q (q (q (w 0x138426f879e93a7 0x277e279894a93af 0x5c00d801f0d99 0x2ee18e80ba93c3) (w 0x16644b5c96b0c29 0x1794260885893c7 0x186c30c84e70b06 0x5ac05849e59102)) (q (w 0x22403d80b493cf 0x258e039896293d3 0x183c4f5c4b908b5 0x27be2af859893db) (w 0x1a5c4f8c5e5064d 0x5c21880b493e7 0x26a24fac08900f6 0x26a607d89f509b6))) (q (q (w 0x1b340f389470f1d 0xae437487931352 0x174414982b703a2 0x251e4dd88b30256) (w 0x24c4fbc08b0155 0xcbc366822100e6 0x1ca43c989a90662 0x26ec4a3832b0dd2)) (q (w 0xae43c649479166 0x9d413081eb128e 0x9d44ed494784e6 0x251e4a382b904e6) (w 0x65c0ce85070e79 0x251e4a380ba9353 0x251c13982b90f11 0x122a05dc31d0176)))) (q (q (q (w 0x21324a3c4430926 0x130c0a3484d8252 0x27ee2b0850493f3 0xd441ab87a50f72) (w 0x27fe2ee895093fb 0x1e1c500c56113f1 0xae4501c7970f1a 0x1a0c1814a0584e6)) (q (w 0x2826171862f140f 0x177c17186751345 0x282e2fe85f509de 0x28362b084c31275) (w 0x2812507c3f90481 0x19f45034a058176 0x108c21485df05c6 0x6ac2d085fd0bea))) (q (q (w 0x130c4cb8a0d0ac2 0x28464cb89c485c7 0x262e2d185df1315 0x762509c2df100d) (w 0x6ac0f8850709e6 0xc1c03382030aca 0x2844334868b1382 0xb7c14e84eb0976)) (q (w 0x1e5c0bf8341067e 0x1e32183c9fd0fde 0x282a4e0c17f05c6 0x6ac2cd833f04a2) (w 0x265c506856105c6 0x27042754a158986 0x27f414e83070986 0x282c25e8a10860f))))) (q (q (q (q (w 0xbdc17f82510cea 0x5fc1a0833f0b36 0x1f2c3e087870ac2 0x26dc4cb82b9060e) (w 0xc1e05d89fd140a 0x9cc4e0c2b90f2d 0x17d42aa8a08940b 0x110c4e74a098bfa)) (q (w 0x2824505c4b9139f 0x99413585611352 0x285e502829d04e6 0x139a50cc2df0c2d) (w 0x99414e8a090b2e 0x282c139873d04d6 0xc1c05d8a05142e 0x21d60948874940b))) (q (q (w 0x26ec23683730d9e 0x1744249844301fe 0x142c03583669417 0x284c33a4a1783ee) (w 0x94419f83029427 0x285c0d58a130412 0x284433e868b0d36 0x25442fa84bd09ca)) (q (w 0x166c21184291316 0x265c4db85610b42 0x284627084889317 0x1b1c094838f0036) (w 0x11b426884d706e6 0x1fac221849308d6 0x17e2509c0ff1376 0x262c5094a178bc2)))) (q (q (q (w 0xc1c2288a051416 0xc1e14e80bb13fa 0xe8c1d480950165 0x11ac23782210db2) (w 0xabc2e18295052e 0x5944bc80890116 0x1ef407f83130326 0x1e2450484b90986)) (q (w 0x9cc132826b0de2 0x7ac14e826104ea 0x158439a87370faa 0x5fc17140958f9e) (w 0x1f6404a898b142a 0x27f418387350f9e 0x1eda04ac0bb053a 0x148a05dc9e912c6))) (q (q (w 0x1eda14ac58103a6 0x185a14bc1230252 0x1162171c2470492 0x186a183c35506a2) (w 0xaba1d1c2470492 0x19f435d45818526 0x17341c684868d77 0xd9c31a86a29317)) (q (w 0x97a502c351005a 0x282e0f1825f8662 0x17f2482c1a71209 0xd8c45d4a13844e) (w 0xbdc50b4a158ad6 0x15ac1f0893c9437 0x190e32180e48ad7 0x24fa49ec04d0a49)))))) (q (q (q (q (q (w 0x4fa50ec249048a 0x141a50fc06b01b6 0x12c49e4a2189e6 0x288e1f08366927b) (w 0x142a512c4f30a09 0x185a513c3e707d6 0x4ac15b4a29864e 0x26e2516c5d11457)) (q (w 0xc742c049b98886 0x15542a88614945f 0xc8c2f286189463 0x28d622b8a049467) (w 0x14ba51bc3eb0a09 0x13cc49e4a39871a 0x28f62af86089477 0x28fe27684030c29))) (q (q (w 0x29062b682270bed 0x16ba521c3230679 0x23c42fb44ff89fe 0x291601f835891e3) (w 0x2902523c4f30b5d 0xada520c56d1162 0xac0f94a4983c6 0x354060845a9497)) (q (w 0x7c00d86c6949b 0x8a45094a4f802e 0x6c403581f69427 0x110c249884094a3) (w 0x29560d381f694a7 0x160252bc0ff08dd 0xc8430c498f931e 0x29160cf8a4494b3)))) (q (q (q (w 0x22ea4f0c79313c1 0x185a52dc3e107ca 0x7c1ad4a5d8bca 0xf841f2880a94bf) (w 0x29862f489549017 0x19ca521c2f71485 0x28ba531c26304d2 0x13643ec4a6581fe)) (q (w 0x5c00d86d894cf 0x2ca534c7d5003e 0x61c05d4a6b8326 0x29b62e888748177) (w 0x29be26d84d30f3d 0xd32538c5e90c1d 0x110c4c54a73831a 0x15ec30a498b8926))) (q (q (w 0x29de04480b094eb 0x11b253cc4b910bd 0x16e42974a7b81fe 0x271e21d89c694fb) (w 0x29fe221849508d5 0x2a0626f84e113c1 0x2b2541c1d103e9 0x130c275416782ce)) (q (w 0x10ae21584ee950b 0x2a1e24885bf0a65 0x22ee26185611175 0x297e1c3838f14bd) (w 0xd6a544c3e10a09 0x110c2474a8b81de 0x10cc1b783ba891f 0x2a3e2ef85f4951b))))) (q (q (q (q (w 0x2a461c384e1090d 0xd6c0d188c107b9 0x1ec54648c186be 0x13e62ad84f8951b) (w 0x2a4e1dc80350761 0x25254ac3790761 0x3bc2364095857e 0xfc41f7860e952f)) (q (w 0xdbc21983b29533 0x177440b436f80f6 0x24fc0f6859a9537 0x7b6279857d0a0e) (w 0x1d7a54ec4110b1d 0x3fc1574a9f8576 0x2a8e02783829543 0x2a961b486a10da9))) (q (q (w 0x1482553c38f06b9 0x2aa627684030802 0x2d404980890d99 0x5540584aab8166) (w 0x9b61368340955b 0x732557c2fd0bed 0x192c08541cd86e2 0x15f416b4ab1801e)) (q (w 0x2ad62b0859a9567 0x257255bc38d1271 0x10b42d0405580aa 0x2ae603a835c92bb) (w 0x73255dc42d09dd 0x1a6c1b441cd86e6 0x15cc3074abd8c4a 0x16142f28858957f)))) (q (q (q (w 0x11d430d8619080a 0x2b0e222846e9583 0x18629780610a61 0x2b1629c84f70a21) (w 0x2b1e09081270d7d 0x1afa564c4430919 0x7342384acb81d6 0x3bc35f41cd893a)) (q (w 0x13dc03040ef8202 0x116a566c5c70a72 0x160c30a4acf81ba 0x101e203840a95a3) (w 0x2b2a205c44308d1 0x284c1a04acb81f6 0x4cc23c4a1385fe 0xd441aa83531092))) (q (q (w 0x2b5606e845c95a7 0x171256bc35106aa 0xbf44c44ad989ee 0x2b762ee85ae95b7) (w 0x2b7e234803d08d5 0x2b72570c4c3060d 0x11c256ec35706aa 0x1412571c0fd06e6)) (q (w 0x1baa572c35706a2 0xd4c23a4ae78102 0x173451c4ae986aa 0x11e2576c4f715d7) (w 0xd3a577c35506a6 0x512578c01f002e 0x17342464af380fa 0xd5c1a888b895eb))))))) (q (q (q (q (q (q (w 0x2be61b8846c95ef 0x1d2257dc23b0395 0xc64308474986e2 0x21062e6884095fb) (w 0xaba57fc50f08dd 0xe341db4b018626 0x2a565498a949607 0x5a582c6590371)) (q (w 0xeec1db840d1532 0x122c209848c9533 0x172424a848a960f 0x2c2e0c5888c9613) (w 0x14fc586c5c70bb1 0x11ac1f9846c961f 0x2c4e138833e9623 0x2c3258acaf70ea9))) (q (q (w 0x17c2454b0d8a72 0xe4c244405f890e 0x125402f4b178252 0x163a02fc5c90886) (w 0x4a42484b198832 0xd5c1a9894a9637 0x2c7e1b88510963b 0x2c86221849313a5)) (q (w 0x1242591c17d119d 0x3d44374b258726 0x2ca62218497164f 0x2132595c5bb0c19) (w 0xdc42384b2d89c2 0x11aa598c0f9165f 0x6c5784b33888e 0x8fc2bc4af18f5e)))) (q (q (q (w 0x2cde2238af8966b 0x51259cc4f70a29 0x1f41d94b3b80ca 0x17341c68534967b) (w 0x233617f88cc8a6b 0x210259fc2730b3d 0x19043424b418896 0x4fc44884ee8c83)) (q (w 0x22461b883b08d0b 0xeca5a1c3890771 0x1d41e94b45881e 0x2cc624f8b30968f) (w 0xeda205c3710815 0x297c5788939168e 0x33a5a3c7af0e5a 0x12cc1a7829b01ce))) (q (q (w 0x2d1c224848b14da 0xada5a3c11f0ba2 0x84c4bd81e90642 0xb1c3c181cb0302) (w 0xd3c14d82c3057a 0xe3437587a10a32 0xedc21983f1071e 0x2d1c2e8811f0776)) (q (w 0xc8454182b6968f 0x1e841388181067e 0xd3c14d82c30f06 0x20403a87550dd6) (w 0x47c5a38065010a 0x6044bd4a838ba2 0x122a5a3ca8d0dd6 0x17445a4c44909be))))) (q (q (q (q (w 0x16f454c87b89697 0xd0415b82f305fa 0x1bac13983210302 0x2d2c5788a8d168e) (w 0x1db43aa852503a2 0xb0c15e82c70f06 0x17441ab87af06a6 0x10343d0838d0f52)) (q (w 0x47c03e83bb076e 0x2bec2884a839506 0x1e72546c5bf0a2a 0x2a0e5418a9995d2) (w 0x1ea2578c0e9166d 0x2a0e541853b163a 0x1e7257dc1810681 0x2a0c5a3cae90936))) (q (q (w 0x2d2e2e882b69507 0xaf41638b150ed9 0xdc454187a5162b 0x2a0c2f689fc9507) (w 0x204e2e888129507 0xd4c23a8b290f39 0x2a0e54187b906aa 0xcea594c4b90c1d)) (q (w 0xa8431785af05ce 0x7640f881a9053e 0xd5c00587ad0e56 0xb1c3aa82c30f06) (w 0xaf43b6835108ba 0x197c1aa8a830f32 0x16142b7859a969b 0xefc58e8b4d0406)))) (q (q (q (w 0xb1c3aa8273162a 0x1b1416c82c30f06 0xf141df84cb0d82 0x1e641aa835108b2) (w 0x198c0ec42d99506 0x233433781f1162b 0xc941918b1d053e 0x9cc19d8add0bba)) (q (w 0x1d5400587ad0e56 0x1e641a8845d058e 0xb6417e83551506 0xb0c3c182bd0eda) (w 0x60457381448017 0x344161878302f2 0x1e7408f835108ba 0x2c1aa835308ea))) (q (q (w 0x2cea005ca830f32 0xd0415081f7030a 0x1d5416187830016 0xd4422e80d1058e) (w 0xaf43b68a830f32 0xd4c23a879d023e 0x8e40e5400b86aa 0x1e7424d800a853f)) (q (w 0x2e1aa835308ea 0x1bac0c78b471119 0x1e7408f800b04e2 0xd4c22e80d108ea) (w 0xb0c3c1835106aa 0x2a0c3cc82c70eaa 0x5460a882f08017 0x1e8216cc4931531)))))) (q (q (q (q (q (w 0x69c51787b915c2 0x2b5c3b683570a12 0xd541a8845d01a2 0xb643cc800b0e12) (w 0xd3c2f481508dd7 0xacc0e281c90442 0x79c3dc830d145e 0x1e842998ae103c6)) (q (w 0x1e9427b853b071a 0x34458e87a90dd6 0x2b5c3b6829308ba 0x2a642e882d90f32) (w 0xd441aa87af0e5a 0xcf20a8c00b0e12 0x1ec1d942d985fa 0x5c00f86ca861b))) (q (q (w 0x1b2a375c7c70036 0x163a541c0e701e2 0x9ec1404a9984ae 0xa0621c847884f7) (w 0x22f2529c5cd14a5 0xfc0e548bd8b9e 0x149412681d695bb 0x13dc3d84ae18a42)) (q (w 0x25c621889708f63 0x29c2573c13509d9 0x1b72538c2210622 0x1c6400b801b003e) (w 0x53e061814e9677 0x21923c2c7850549 0xc042fc4115822a 0xa3c0178ab090cb)))) (q (q (q (w 0x2ac622b82a50552 0x17f23d8c53d0f61 0x2d1e18082a3045a 0xcfa5a6c4010709) (w 0x9cc4db4b4f84e6 0x1cf42b089a8936f 0x14ec4a4874096a3 0x25265a8819d0332)) (q (w 0x123a5a9c4b9111d 0x26dc38f448f8926 0x26de4db872696ab 0x25125abc065027d) (w 0xaec5aa494583c6 0x11da393c2b90e4e 0x18b43074b559086 0x2d6e036813e96b3))) (q (q (w 0x2be25aec5770c15 0x22725afc4430926 0x18f40374b618b7e 0x157c179860e96c7) (w 0x13bc2d083410972 0x2d9613b842d0302 0x16ba51cc4f71471 0x2d9e0ce819b0872)) (q (w 0x2d9a5b4c4c31041 0x7cc38f4b678bba 0x148c2c884e696d7 0xdc428884f70e82) (w 0x1ce42af85610e7a 0x6740cc84b90bea 0x2db61b8846e8e83 0x10dc4a4874116a2))))) (q (q (q (q (w 0xa9c068819d0b5e 0x1c8c0cb819b0e62 0x14423a0c5dd0e4e 0x1a5c1e4494987e2) (w 0x1d065b3874096a3 0x2d9e39389170e45 0x21fa48dc4b91235 0x8fc2bb487f85e6)) (q (w 0xb0c4db4b6f87f6 0xb1c38f8b670dfe 0xa9a38fcb670dfe 0x1c9c39181970336) (w 0xda434f8686936f 0x1364306469f860a 0x2dce2dd846e96e3 0x24c2492c0d11249))) (q (q (w 0x127c593493184fa 0x19040714b278b76 0x8140068005060a 0x190638f8741041a) (w 0x10fc5bac5e30b5d 0x11320cec19d0336 0x13b45bbc3370216 0x13325bcc00d0012)) (q (w 0x2ddc2754b7b87c6 0x1b240ce8b7916f6 0x38c31f86450c8e 0x1ce44db82a30c82) (w 0x3400480050336 0x1c8c38f8741032e 0x5fc27540058e4e 0x3600287390013)))) (q (q (q (w 0x11dc34683271019 0x13ac18281310d06 0x3439c89b70546 0x81c10281970336) (w 0x1c9c3918741041a 0xc9c226400d800a 0x1adc5bd84ed0262 0xc1434186890d1a)) (q (w 0x1d041068207040a 0x169423a40e38e3e 0x19f4102ca3f0802 0x13b45bd83e30d82) (w 0x67415180e302fe 0x1cac0cb819b136e 0x1c8c38f87410e8a 0x1600680050e4e))) (q (q (w 0x1ce2006c5cf1289 0xa644aa4005800a 0x6760bf834081c7 0x2212103c4c30bf1) (w 0x44c5a0420d8986 0x1941638b6a8c83 0x26dc0688199028a 0x126c08b8185032e)) (q (w 0x1cc20ccc0050e6a 0x126c4204647922e 0x1c7e26c89b88d1b 0x126c24986470dfd) (w 0x1c9c39180050e6a 0x26a42b0874c8c8f 0x110c57c886f0e7a 0x66437f8b670e62))))))))) (q (q (q (q (q (q (q (q (w 0x65c0cd82a701a2 0x1c8c32380050e6a 0x2c38440058e4e 0x65e1ab84f48017) (w 0x2cd20ccc3570d61 0x110c584419b87f6 0x191e56b800a89eb 0x2bc2205c4930815)) (q (w 0x126c32046b1893e 0x1862e380608c83 0x2b6237fcad30015 0x131c50a47098b8e) (w 0x1c9e2a789c28e47 0x2aaa395c2251481 0xf8c52d4731830e 0x15ae1f1856a8e6b))) (q (q (w 0x24da39cc4c71015 0x13041e4473d8186 0x13cc45c47418976 0x23e42dd8afe8e8b) (w 0xc7426c860d0c22 0xfd42bb474d81fe 0x18442dd823b08de 0x3fc18e885f11f2)) (q (w 0x2dbc0b2480b89b2 0xa9a48bc6111173 0x19c0f94937836e 0x1455e494583aa) (w 0x179c269885e9353 0x270e1fa8610936f 0x2856220810708f1 0x185431885850ce5)))) (q (q (q (w 0xa9c2d3828f051a 0x290600285650a06 0x2812527c7eb149d 0x1409f813d0172) (w 0x2aae083847694b7 0x11d4083837d114d 0x2a2a453c0051012 0x12fc22c41018202)) (q (w 0x1431a89a90792 0x131c47084589517 0x189431f80e0957b 0x8940dd40e1800a) (w 0x158445889508c7f 0x2b4e25284e69163 0x2b5e122824d0b3d 0x1b8a56cc5a515a1))) (q (q (w 0x8a43934af181ba 0x9b257fc5990b3e 0xdcc186426d82f6 0x2c263568384861b) (w 0x11ba408c28d1021 0xf8c2754b358b7e 0x144a14b4189da 0x279600289e49287)) (q (w 0x22a23cdc0050f35 0x1442e48a9800a 0x1896002862490bb 0x18a2007c005001d) (w 0x144c84629800a 0x18d600286349323 0x18c2469c00511a5 0x143394631800a))))) (q (q (q (q (w 0x19d600286748ce7 0x18ba337c0050cdd 0x14335462f800a 0x84600282108cd7) (w 0x26fa504c0051411 0x1442c49bf800a 0x298e0028a6290b3 0x28d24d9c0051365)) (q (w 0x143214a35800a 0x28160028a048c87 0x2ac2560c0051581 0x143c24ab1800a) (w 0x1e1607686be800b 0x1eda5b3c2fd111d 0x1b125b5c0e701e2 0x28e25bbcb7b0d02))) (q (q (w 0x18c43394a398a76 0x77c29e853096f3 0x6bc3ad4b7d89ee 0x189431c4b7f8f9e) (w 0x196a5c0c0710c73 0x75a5c1c1b90c62 0x1b7a5c2c66f0cc6 0x1f8400f80170036)) (q (w 0x2e2631a83c8970f 0x2e2e26d84d31675 0x17445c6c1250915 0x183c38e4b8f8896) (w 0x270a5c8c4b90986 0x6bc15349c387e6 0x8fc11e81649727 0x204e08f8812972b)))) (q (q (q (w 0xa8c152802b1705 0x8f411a834c9707 0x213e314884e972f 0x382446c49b1119) (w 0x127c23840e18172 0x2e6e1b980f71733 0x2e762dc85c105e1 0x182a5cfc1df0a6d)) (q (w 0x2df25d0c5570aba 0x18443ff4b7d8b9e 0x2e8e2ab84b90986 0x156c2ab853b163d) (w 0x934317869a963f 0x166c01484571446 0x7dc371850b0b42 0xc0417c893b115a))) (q (q (w 0x2e960d785611312 0x2e9e47986a90709 0x4ea5d4c1af11a9 0xd8422f4bab81ba) (w 0x1aee35d842e975b 0x2e825d7c57d16a9 0x2acc3ff4bb18632 0x21625d8c3491762)) (q (w 0xdec4ef4bb38ad2 0xc6430e8ba0976b 0x2ee6216859e976f 0x2c7c3be88ad149d) (w 0x1d9445f87c70572 0x14bc0e881df06f6 0xf4413085cf0a62 0x2bac3ea83db07ae)))))) (q (q (q (q (q (w 0x2ec43f985590ab6 0x2c2631a8b08917f 0x182c3be8ba50ffd 0x153413083470572) (w 0x24421a3c55d0aae 0x14dc488c2b706f6 0xd1c5274ba58b9e 0xf442a1853b0eca)) (q (w 0x2ec43f983db07ae 0x2521a3c349117e 0x183c5c384b91042 0xf6c1eb83d10aba) (w 0x20143ff43d18aae 0x15642ad897e917f 0x14425d8c5cf12ff 0x8645ddc51315ba))) (q (q (w 0x16ba5dec55b0aae 0x12e42774bbf8882 0x8642a182889783 0xa225e1c347043e) (w 0x2f1610f83470432 0xf601e80c506b5 0x2f1e2ab855d0c11 0x2f0e5e28bc31761)) (q (w 0x156c2ac85cf173d 0x2b5621c8ad49793 0x2f2e5e1886d0fe5 0x2f365e18baf0fe5) (w 0x22fa5e7c2bb0ef9 0x155c2ae82f305fa 0x155c0fe8512917f 0x108427341fd8ab6)))) (q (q (q (w 0x1c6424d80850776 0x12e445f87c701ba 0xbf43ff87e10c1e 0x1e4c2ae82f30aae) (w 0x16825e8c361068e 0x1a125e9c2610842 0xeec042871902fe 0x2aa451d89908d0b)) (q (w 0x126c38c817f0272 0x23542818bd30d0a 0xd941b18bd108b6 0x13cc3d7854d06c2) (w 0x22fc3e38bc30fe6 0x1ffc3f0860f0972 0x1574179855705fa 0x117a342c3470f26))) (q (q (w 0x12e434285090542 0x13cc2ab855d0c1e 0xbcc5e187f30fd6 0x22fc3e382fd0ffe) (w 0x1a160fe83470f26 0x1f840bf82c70e31 0x1e4c13086850682 0x15945c24685868e)) (q (w 0x15f44a68109127e 0xc941638719179a 0x7ac130854d0646 0x2f0c3f983470f26) (w 0x1fac34287d51796 0x141a0fecbcf03fa 0x2162342c22b045e 0xbec33a499184a2))))) (q (q (q (q (w 0x2041dc4bc385ea 0xa3414788a89797 0x2f3e0bf88c8979b 0xa2246ec4c311b9) (w 0x87c1a3821903fa 0x24c093806283fb 0x126c5e5421980e6 0xd1e31c806e843f)) (q (w 0x19ba31cc17f067d 0x12fc2fa4bcb8cb2 0xbf44ac4bd18bbe 0x25662ab855d05e6) (w 0x2f4e15280d11119 0x7f60fe81ff1789 0x213a0ffc8a903e1 0x17cc4d94bc581ae))) (q (q (w 0x2f5e083880897ab 0xd025ecc4c316cd 0x3744384bdb8542 0x17644ac849d0f8e) (w 0xafc3be82c50f26 0xb243b282cb0e32 0x2ef43f549598b96 0x256615f82c912b2)) (q (w 0x1845eecab30fe5 0x1ffc3f0855b0ab2 0x25664ac861d17bf 0x2632484c9090a21) (w 0xb243be8765117e 0xb2c38c817f057e 0x2f863f089590f26 0x1fac43882f316b1)))) (q (q (q (w 0x1df43b28bbd01ba 0x2f843e382bf0592 0x1f84165871902fe 0x25643c985570aba) (w 0x2ef6318866692b3 0x250a4acc95917bd 0x69c1544bdf897a 0x2f7429f895897c3)) (q (w 0x1faa5dbcbb70ffe 0x158c42c4bdd8a8a 0x67438c4be38aca 0x25642ea8ba105e6) (w 0x1e4c164876504e6 0x1df25d0c7e1176e 0x2edc3c98adb057e 0xb243b28ba10ffe))) (q (q (w 0x2566165895917ba 0x72a5d0c1a70a2d 0x36449b4bb78076 0x2dc049869897bb) (w 0x2f9614682a2816f 0x7ca5f3c5870c29 0x9a40fb4be98a3e 0x2dc31a4beb8356)) (q (w 0x19403580670166 0x231205bc1fd0f5e 0x2316223829b0242 0x2fb608380d50275) (w 0x2fbe0d883650a11 0x2fc60ea837f12d1 0x29725f9c0dd1331 0x13c1404bf58646))))))) (q (q (q (q (q (q (w 0x234c05b810903ea 0x1ebc2a688f30792 0x100456c847497ef 0x2fdc05b8bec97f3) (w 0x2fb63d7854d0792 0x7da5fbc5cd1471 0x69c4248bfb826e 0x144428987d506c2)) (q (w 0x155c2ac853b15d6 0x19ac48e455b8ab6 0x2476036842e9093 0x1faa5fec5830b3d) (w 0x2c7e3f98561163e 0xc9427786751345 0xbcc1178ba30646 0xd04311833f1392))) (q (q (w 0x1ebc2a6833302fe 0x139a5d1c9590e32 0x155c2ae85911652 0x116c2818bfa9653) (w 0x185427285a508b2 0x1c6418c8b290b3e 0x22ba594cba30f26 0x178c22c845b01b6)) (q (w 0x108c2c886150b4a 0x1ebc2a684e70852 0x183c25c8bfb8e32 0x155c2ae83191652) (w 0x7d2594cba30f26 0xc643074bff8496 0x13ac601c4b91803 0x1ffc59485570aba)))) (q (q (q (w 0x2ea2594cba30f26 0x17944244ba381ba 0x1ebc2a689e50c2a 0x9ac2c985970fc2) (w 0x1f84594827304ca 0xc6440245978eca 0x155c2ae817f0f26 0x183c18c86229653)) (q (w 0x157427584b9178e 0x2ca659489590aae 0x102a5e3c7190ffe 0x2f1c3e34c0589b2) (w 0x20222cbc7e10b2e 0x1df404a83d10262 0x1e4c18c84fb15e2 0x1faa1e8c7ff02fe))) (q (q (w 0x4321e8c3d10ab6 0x4fc0fa80b90096 0x27a45f680b7027a 0x287c4d1864f030e) (w 0x1ebc2a683d11392 0x160c4a687f303fa 0x1be421484210b36 0x2de38c85a1085a)) (q (w 0x18542f185e510b1 0x153421484230b2a 0x300c27343d18f5e 0x1ffc2ab855d07a2) (w 0x9cc3c9826b04ca 0x2ca43e340b7816e 0x165c38c87ff016e 0x2fea05bc7650fc2))))) (q (q (q (q (w 0x2c7a1e8c5610986 0xf443e385dd1266 0xd340c986f887a3 0xbfc11587931306) (w 0x228c19082df10b2 0x7f43d7854d100e 0x12f456885ed0c3e 0x17d42fb82f3098a)) (q (w 0x25642ee871907a2 0x2de3b287e1016e 0x268a1e8c2730675 0x156e27584ed097a) (w 0x165e08381090c69 0x17da58fc06b11a5 0x2162594c5e105f2 0x150c5d84bc7898a))) (q (q (w 0x2fb62be87f31763 0x11d43f9837b1791 0x2dc2f1843f1266 0x2fee25c86089793) (w 0x1842601c3e50add 0x186a603c4b905e6 0x25fa5f6c0b717da 0x2da4bfc0b70a86)) (q (w 0x5fc4e24bb19762 0xb040eb87930cd2 0x2d5429181090496 0x1fcc499857d0b46) (w 0x1ebc2a68bc91762 0x1f8438c80b703d6 0x167c11485988e33 0x2e140eb86691346)))) (q (q (q (w 0x148c290824b009e 0x15f42d185e30bca 0x17444bf87f31266 0x1ebc2a687190faa) (w 0x2de3f080b703d6 0x2fb238cc4c110b1 0x5fc16c40b7816e 0x1a0436284ca85b3)) (q (w 0x6e24bfc3e70d8b 0x25442fb802f0ad2 0xf8c2cc4bb18552 0x2f262b385f507c7) (w 0x2fb619283230ce5 0x2af2604c94f102d 0x3c405b4abd8872 0x30362e782b69817))) (q (q (w 0x2da607c4050791 0x2fec2734c11857a 0x24c34c89e90842 0x15740c086f90292) (w 0x7f63f081fd0aae 0x155c2758c070681 0x7f40b84bfb8fc2 0x10a44f241fd82ea)) (q (w 0x22fc17d87c71582 0x186c440833b0b0a 0x1f843d7854d101a 0x7f60fe8bfa93cb) (w 0x12f41778583178d 0x177417e82d7111e 0xc8419281fd0ffe 0x1534139862313ca)))))) (q (q (q (q (q (w 0xf6c1eb84e30f5e 0xccc608877d08e6 0x1d943f089591466 0x2da0fec0b7022e) (w 0x148a0fec1fd030a 0x15f449983d78b46 0x7f416380b687b7 0x153616180b683fb)) (q (w 0x1ebe31786830609 0x7f60fe854d0f25 0x256612582510a45 0x7f43ea8bd3016d) (w 0x23ec51c87ea93cb 0xadc49981d10fe6 0x15644f2828b0b4e 0x1f542e880b7023e))) (q (q (w 0x1be40bc832103fa 0x1f8413983410302 0x1d922accc110efa 0x1e4c05b8559058e) (w 0x47c4418bd28ab3 0x5e40fe87d5016e 0x1f8419e81810df2 0x1e4c608877d0ab2)) (q (w 0x223437c45598a9a 0x1f8405b81790302 0x1d96608877c8df3 0x155c2ae843713d9) (w 0x2dc24d8a6c8efb 0x302c07386990efa 0x2de3e380b701a2 0x155c2ae86f916b1)))) (q (q (q (w 0x1ffc17981fd0faa 0x1d943f0855905fa 0xbcc0fe87d5016e 0x156445f82fd0ffe) (w 0x7f43ea812b0eca 0x230a05bc54d0f26 0x60458941fd8536 0x155e202859e8a9b)) (q (w 0x18a43538b4d070a 0x202423a81070212 0x42409d45598872 0x13c0fa455d80ce) (w 0x1be61c280490d33 0x15623b2c17b12f5 0x156621c847506a6 0x3823bec2f3055d))) (q (q (w 0x10e44048475009a 0x16144e647938016 0x2fc2f189a50b5e 0x1ab4314867f0cd2) (w 0x1341a886f90d4e 0x1be45fc85568df3 0x7da2abc475132e 0x18c45f646f9805e)) (q (w 0x1f5611586728f8f 0x7dc318824b05be 0x42419f834103ea 0x11e23f0c1310266) (w 0x1fae2cb863506fe 0xdfc0fa80450501 0x2fb430d428183aa 0xcea3f9c3690d42))))) (q (q (q (q (w 0xb8614882e505c2 0x35406d87e11011 0x18c417085af0aaa 0xa0406a80db0872) (w 0xb7c5ea428189e6 0x2fac0e9833f0682 0x1bfc57289690262 0xd4c3d6830715de)) (q (w 0xba425442818502 0xd8c51b845885d3 0x83c33885ae860f 0x129c2d7420f8aaa) (w 0x18c436482e10996 0xd4414e8bd70fd6 0x11741b2845b07ce 0x12a65f884f30872))) (q (q (w 0xb842d78555114d 0x250a170c4390c62 0x19c649f81f10356 0x13cc25f8bd705c1) (w 0xd4414e84a917e2 0x11741b2845b07ce 0x101416b42e18872 0x3c10788a68953)) (q (w 0xb842ac47ff8872 0x9cc21c845d06ca 0x223636484ca85c3 0x11d245fc3c30995) (w 0x2736276897b969a 0x15644f2c8030e81 0x4e42cb8273132e 0xd941a8845b02fe)))) (q (q (q (w 0xb842acc43908ba 0x27b631e807085c3 0x273251bc2e10eb9 0x165c35683c91006) (w 0x5fc25d81390212 0xd941708763146e 0x116c22e835107ce 0x9cc14042e18872)) (q (w 0x1f82140c2e1053a 0x18a433081d90416 0x2024099810903ea 0x83a105c0d501b6) (w 0x28cc53149cd8aa6 0x9cc10547e18fc2 0x26ca105c2e10502 0xcfc1a0824b05be))) (q (q (w 0x9cc4fd8beb03ea 0xd5c57786ff0262 0xa7410587ad06a2 0x12ec479420b85c2) (w 0x11d45a084eb0802 0x2734140c43909da 0x10e408488d3001e 0x15b42fb46ff82fe)) (q (w 0x1eb6105875c8adb 0x1d543d686ff1011 0xb8406d80d50416 0xb94441420b853a) (w 0x116c25385af0522 0x13cc4048107053a 0x24142d742e18872 0x34422b84a70a12)))))))) (q (q (q (q (q (q (q (w 0x169c17482908dff 0xc7437f8b750523 0x16ba174c439053a 0x270425f85df0522) (w 0x18c43ff82e105d2 0x10e42798bef060e 0x424083820b053a 0xe8c5ff42919012)) (q (w 0x13b42f28327026a 0x132c170c6150c36 0x116c1f3820b0bda 0x18a434785970d92) (w 0x2c2420284010786 0x41c084845d06ca 0x10e423a82911012 0xba416b89c085d3))) (q (q (w 0x11741b28b09080a 0x41c21c84750416 0xba614888090212 0x7cc0fb824503b1) (w 0x69c0688a2e8dff 0x36c31486610dfe 0xa441748133020e 0x2c223d6c8090212)) (q (w 0x36c3d689c10952 0x41c084829105d2 0x82c21c880908ea 0xba62cb87408523) (w 0x1e0a3d6c04f03e5 0xa4610582910572 0x82c3ffc2b90ea5 0x2694362420b8522)))) (q (q (q (w 0x1cc2148c5ed0f22 0x186a398c6cd00e6 0xa443a0861513e6 0xbc0f981d30a3e) (w 0x41c1be89a90052 0xf9c23a83530212 0x1e4421c845b08ba 0x41c4d449059012)) (q (w 0x11d44e0c3530212 0x7442994a3787ce 0xa401781f30a76 0x1e3c2e784f7146e) (w 0x1e3421c847506f6 0x116c22e89051473 0x1852482c8090872 0x2bbe3078ae58bb6))) (q (q (w 0x147c48282d70f2d 0x26a4014802f03e6 0x202408481071472 0x11741f3847506a6) (w 0x17da482c43908b6 0x9cc0fb4a398bc2 0x241451b8029005e 0x202421c845b08ba)) (q (w 0x157c1f18290920b 0xd4c25c874115de 0x1e2a148c43908ea 0x11644d483e109d2) (w 0x1bfc28f837d0522 0x28bc18e81a703e6 0x3c4e686290cc2 0x10e414e847506a6))))) (q (q (q (q (w 0x11641f481468523 0xd4c1be8a8b098e 0x7621f1c43908ea 0x18fc0dd81f50406) (w 0xf8c3cb44e98dfe 0x13a400789cd0522 0x18a433086310cb6 0xa7421c847506a6)) (q (w 0x42431887e08523 0x3c4e68291020e 0x36c09881330b2e 0x82c14e890501a2) (w 0xd4c4048109020e 0xa4615c843908ea 0x26a21f1c3511351 0x233442c463f87ce))) (q (q (w 0x1f86148875c8cb7 0x1f82482c0291351 0x424482813f02fe 0x1d541058809020e) (w 0x10e422d845d07ce 0xa409f420b8522 0x27360a5816c8fc3 0x82e148820b0ffd)) (q (w 0x4c446982810eb9 0x36c3b187550212 0x2024148820b01aa 0xa462f982a88417) (w 0xf223ffcaf1035e 0x1ffc3bd8a2f8952 0x155455787908fff 0x82c16d4a8b8a9e)))) (q (q (q (w 0x2532589c5d3025e 0xa341824b5984c2 0x6bc48082a9045e 0x1a24199877515e2) (w 0x11d41a981070c62 0x28dc21c88090212 0x10e422d845d1012 0xf9c1a987fe96eb)) (q (w 0xf9c5ba89a9097e 0x424083845b08ba 0x11d41a988090b2e 0x12fc51747ff8872) (w 0xc9a517c77b06a6 0x3743ba4b7584a2 0x132a3ffc7ff178f 0x1a2431786b7078e))) (q (q (w 0xa3411383050d06 0xccc3ba89010552 0x2f4e28f86fe878f 0x11d4517866905ae) (w 0x2162517c1f30872 0xd4c16b8a31080a 0x2fbe1be885897ab 0xaa4146830117a9)) (q (w 0xf1c25f8a2f1202 0xbc0f981f7048a 0x1ac22d845d07ce 0x42458987ff01b6) (w 0x82c21c880908ea 0x2d3420282e0878f 0x1ab43a0868f0ab2 0x165c3148a37114e)))))) (q (q (q (q (q (w 0x11d41a98109020e 0x12ec22e88090ef6 0xb8621c845b0982 0xf2457f866917a5) (w 0x278a2acc1f306a6 0x1dac18c8559080a 0xd94017817f09ca 0x1e04170806b143e)) (q (w 0x12e425d84c10986 0x10e423a845b08ba 0xb86404877b0212 0x234c3bd81310501) (w 0x41c08482e101b6 0x202421c847506a6 0x100457386fe85c3 0x153c3a08661114e))) (q (q (w 0x2bc40d785970c52 0x2024084810706ca 0x12ec22e847506a6 0x10e406e845b0982) (w 0x89c12287ae8ab3 0xaa40f981f7051a 0x28c44e0802f1202 0x1564482813f02fe)) (q (w 0x116c22e84c10986 0x4241a982e101ba 0x10e44048475020e 0xaa2170c20b078e) (w 0x303a1e3c2fb036a 0x2fb430c861b094e 0x165c334c6310ab3 0xf9c06e8365078e)))) (q (q (q (w 0x2f523ffc109020e 0x229e16b880704a2 0x1d72517c4bf0602 0x5fc1404a3785c2) (w 0x2b9e10183048503 0x169c2f28327054a 0x101414086150c36 0x234c3a0868f0d12)) (q (w 0xd942cb86290c62 0x116c261847508ba 0x202408481070872 0x1d8c3a880dd146e) (w 0xa06170820b0eaa 0x220c2028251123d 0x24042d3828d0c2a 0x270409f802f02fe))) (q (q (w 0x41c0848281120a 0x28dc25d880908ea 0x37422d845d07ce 0xb843a887550ec6) (w 0x155a105c4390416 0x13cc1c286ab14c6 0x28cc42780bf0b5e 0xf0c23a804d0016)) (q (w 0x82c21c84a70f16 0xa061b283e71012 0x19f4531837d0aad 0x2c26586c10d6e) (w 0x202422d847507ce 0x28cc21c845d06ca 0x15b617f856c85c3 0x28cc17085dd114e))))) (q (q (q (q (w 0x11741f384750e0e 0x1b12170c43908b6 0x6ac0f8491f8016 0x156453189c183b2) (w 0x155a2acca330cce 0x291c1c2455784e6 0x23cc31a86a9017e 0xb5c2ee84050792)) (q (w 0xdf42ab4a37809a 0x28dc15e876b123e 0x82c005828105c2 0x202423a845b07ce) (w 0xa0621c845d06ca 0x1c44170c2cf0ee9 0x83a140c2810416 0x154c2d780bf001e))) (q (q (w 0x2c1b282810aaa 0x11d4026845d0416 0x16ba007c8090872 0x129c4d283850a3a) (w 0x1b0c265820f8786 0x2fc34d869d0d4a 0xf9c00589a906d2 0x202421c8475009a)) (q (w 0xbc5f48ba68503 0xb5c20288af0052 0xaf43b544a7897e 0x7641078bee8997) (w 0x19ac330866f0cda 0x28cc1348a630d56 0x7dc0f982450996 0xa040018029005e)))) (q (q (q (w 0x11d402683e70016 0x2c25388090872 0x10e423a804d07ce 0x6ec0f8420f9012) (w 0x129e17b8a388503 0x10e422d820f08b9 0x3e105800f0e22 0x1a8c32f865d09d1)) (q (w 0x3a107c3690d36 0x3e105871105c2 0x3a170c273132d 0x18d4334400f9462) (w 0x12e4311885e89d3 0x19c22a9c4c30e3a 0x1abc5d38a630a3e 0x154c2ed8615080a))) (q (q (w 0x12ec00585d31466 0x13410587050e0e 0x19a6404843908ea 0x101427683390c35) (w 0x28cc13188590802 0xdf40e988588d87 0x28de58a866e923f 0x1ba361c2690d85)) (q (w 0x247c31e868515f6 0x13cc1be86710e82 0x1562338c4bb0016 0xc94037863d0c76) (w 0x1014276861b0302 0x1be3388ba70802 0x2fac0fa891f0aad 0x1bc519847507ce))))))) (q (q (q (q (q (q (w 0xaf43b58a330d86 0x11d402683e70016 0xd9425d88090872 0x1be1f3820b0cd2) (w 0x22bc32780030215 0x185420285578e82 0xf9c00585530bb6 0x1c142e984bb009a)) (q (w 0x154e404843908ea 0x12ec1f3800b0aad 0x83c5b186a28aaf 0xa437c420f86d2) (w 0x10042768181041e 0x13436185571006 0x10e423a83e70976 0x154c265800b1012))) (q (q (w 0x1c12037c20b00de 0x1bc10582c30572 0x1c5c15e877a80df 0x116c22e800f00de) (w 0x14ca007c20b0872 0x132c383406f83ce 0x94525420f8416 0x9401581f68997)) (q (w 0x155e15e871c8aa7 0x154c53186330215 0x28cc070804d0172 0x82c005820f1462) (w 0x10e423a804d001e 0xa7415c80e19012 0x10042028598841f 0x6a417d82a88ab3)))) (q (q (q (w 0x7dc19a88828c7b 0xa401782a70552 0x19a606f8bc48c9f 0x193c27446718016) (w 0x13a622e863d07ce 0x193e0d482270551 0x213a361c22903ed 0x11d402686f98016)) (q (w 0x1452523c8090872 0x292e1b084f70a76 0xdf42be89a5115d 0x2bc4525878e95e3) (w 0x10143624a4b8f1a 0x2bc630c861b0bc6 0x2bc45f686a106d1 0x6bc0d48a4b15f7))) (q (q (w 0x291c14782a7034e 0x28c42f684750016 0x10e422d845d07ce 0x2c4e49986fe9497) (w 0x89c122866f0cc6 0x7dc0f985a7051a 0x6b401482a70552 0x11d4026845d1496)) (q (w 0x19c451888090872 0x11d4026820b01c2 0x1dd2070c8090872 0x161430d420f841e) (w 0x13406f884e9497 0xa9c1478a46962b 0x10e422e81af06ca 0x384161871096c7))))) (q (q (q (q (w 0x2bec3cb40e18416 0x116c22e83e708ea 0x229a57dca310872 0x2bec453c4bf05f2) (w 0x6a4523828f054a 0x11d400581ad035e 0x10e422d845d07ce 0x13a4517879695f7)) (q (w 0xa9c154828f051a 0x1340058a3115f6 0x11741f3880908ea 0x1ff2517c43908b6) (w 0xc1257dc55105ae 0x1a0c37f851f05ae 0x193c337862f0cc6 0x7cc0fb828d048a))) (q (q (w 0x6b401482a70552 0x11744048475009a 0x229c3f2451f8872 0xa3c15382a50352) (w 0x28bc199851f148e 0x11d422d845d07ce 0x2c3348afb0872 0x202421c8475009a)) (q (w 0x229e04980628c9f 0x82c070864f041d 0x199440186fe81c3 0x42c324864b0cfe) (w 0xac22c89c70982 0x2c3c98025005a 0x10e423a804d1462 0x82c00788090172)))) (q (q (q (w 0x200c457400f81c2 0x179416f86188217 0x12ec5188ba6841f 0x1fcc34f464b8982) (w 0x42c107864b080a 0x6a4523828f054a 0x11d4026800b035a 0x130425d845d1012)) (q (w 0x10e422d84c316c6 0x147c523410b9462 0x42c153828f09d2 0x134518800b08b6) (w 0x19a4404843908ea 0x10e423a804d0016 0x384105800f1012 0x38620084ec801f))) (q (q (w 0x9940fa824d0b39 0x9ac132866e8217 0x147e1f5856e89d3 0x167626384bf11e5) (w 0x7fe17d82f503fd 0x22fa325c2f917c9 0x18fc22e464f877a 0x1243d6463f88b6)) (q (w 0x12c02281f28cd3 0xa7a334c66908f2 0x46c367429f806e 0x1a7e2dc85108237) (w 0x8823c9c5730395 0x2dc4124221816e 0xc4605b83108f5b 0xc523f9c0b71155)))))) (q (q (q (q (q (w 0x2dc1854315816e 0x5e05b80168617 0x2682412c0b710c5 0x2dc00d4863816e) (w 0x7e05b801e8037 0x297a455c0b713e9 0x2dc13d48bf816e 0x2de05b8a7084f7)) (q (w 0x272a007c1eb001d 0x2e442749a18456 0x5c37640b98016 0x272e13985a0909f) (w 0x212a05ec0bd0b5d 0x13f24fac24d0496 0x18bc50344fd8bde 0xfec5ca85768bdf))) (q (q (w 0x7c3674a078c1e 0x281e5038164945f 0x291e007820b0e05 0x213a4edc18913b5) (w 0x1cba427c01f0036 0x7c35f472f86c2 0x2240204a5f802e 0x17f617e85fc94e3)) (q (w 0x4f431a804908f1 0x10e40bf80d50b2e 0x2bee2d382a288f3 0x2d8e15e82bb148d) (w 0x28ba29ec53d1671 0x19ca517c0170036 0x1c4259cc2f505f6 0x2bec2fc4b95978e)))) (q (q (q (w 0x2f1e2798508978b 0x2f4e3bb80dd0e25 0x183c045808d0aed 0x36c23c4bd582ca) (w 0x2f9603e86be88f3 0x2aa5f4c5610a15 0x3c436f4beb8132 0x52c1104bef81ce)) (q (w 0xc440b2815f0116 0xcc4197822097f7 0x2d8c160876a865f 0x165c3f0845c97ff) (w 0x278223cc43908f2 0xaf43a847e189a6 0x76c04e8062980f 0x11d4026867080c7))) (q (q (w 0x302e11b861083b7 0x303e07580fb0db9 0xa8a608c02f0c7d 0x297a609c2fb036a) (w 0x11e43a04a5f8036 0x88223cc17f09d6 0x291a4abc31112ae 0xf22168c00f05a2)) (q (w 0x27245a085970802 0xd4c09880db09da 0xb465ff82d0982b 0x65a5ffc32102e9) (w 0xb9427e85af0a3a 0x177430a820f1472 0x48409386de832f 0x35406d863489fb))))) (q (q (q (q (w 0x305e2c286168a3b 0x4fa60cc5e31265 0x3c4394c1b82fe 0x11e40bf80e090e7) (w 0x1dd4070c43908ea 0x2d8c43987050eda 0xa8a168c2d11012 0x164c19d4479845a)) (q (w 0xbbc5f688738c2e 0x2d8e2ee82fd0bee 0x235e19788d70441 0x2ec260ec2e30675) (w 0x16142cd4bb185fa 0x1672610c2e3183f 0x116406b80df11a6 0x2ec41934c2388ba))) (q (q (w 0x1abc32c868f032e 0x115c25f859d0cfe 0x308c12885dd157a 0x11d402682d7080a) (w 0x2de20cbc4390c8e 0x219410780d701be 0x9440cb888f08b6 0x202423a82d7009a)) (q (w 0x10e42ee88070c8e 0x2c520cbc2d1001e 0x117423a80dd01ae 0xb4421c86471012) (w 0xbc19b82a88b3b 0x41c482863f027e 0x115c1a884390ffe 0x2c223ffc04d07ce)))) (q (q (q (w 0x1e341b28a410ab2 0x1c1c083878f0f62 0x1341bd835105a2 0x2196404843908ea) (w 0x24cc1e4824b13e5 0x2194436837d07b6 0x16741f3845706a2 0x186a432c43908ea)) (q (w 0x2ac24f9cbed1286 0xd4435789f305f6 0x27ce026837d07ce 0xd4438887ff15e1) (w 0xcdc55847ff87ce 0x100420284ed0c36 0x384200c9f3174e 0xd4451987ff0976))) (w 0x10e423a804d07ce 0xe19012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,53332488495129),(5,548888),(6,1071984270167023791),(7,66526292647977),(11,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(30,7342691439533838475398),(42,9076843046387410083975),(47,1121518367436087431),(48,9187550532977523703905),(49,7305698876042572267655),(55,9076843046387410583687),(60,936832844864536709),(74,8412530502476195242009),(82,436871705521168396),(91,9335115471767049961634),(92,108099036849946628),(93,9150521906049252991096),(94,549493036112060435),(112,3083233300924762384793441741054005),(113,137451705696443),(119,7859128219301800099880),(128,7859209291242790887558),(133,486432743375577096),(135,84122774044758),(138,972861642084778119),(141,9297848146915528573052),(163,8389492828),(167,999887088206897294),(168,1777731),(179,62870046276205269243494536),(187,122058341245070),(203,563016480989044821),(204,224307217989731),(205,16913375373),(206,436884902009765913),(220,10773348923201055662084),(221,10773348927599370608644),(229,810742502202318980),(230,75263749797764388233715860),(231,1026919682362613892),(235,1324083581899038726),(236,1324114368627269638),(237,26297272892435023286951957),(244,1035923583082487942),(246,59380540940329),(254,115458788458643),(255,144296838723723623784526137673458947080196),(258,436896998047211552),(259,563017030140862524),(261,756671263690891289),(262,4612122914324513988628),(263,499771),(264,1806001728584532012),(268,108862792409223),(271,8560257638483614703761),(272,102266259734690),(303,1071953480082833553),(310,292766964148019217),(317,869296994543542434),(320,722987208006830026910370938884),(328,4612176961917619044372),(330,56631425884201),(331,1117010915222388856),(335,98967322140813),(360,544993834867269684),(362,65974992961560),(363,1024110),(364,4612122903329531928601),(368,7181180969),(369,8187682863),(372,17614238568164834107961725334996574212),(374,1108009767241474203),(375,68727664451629),(387,454917444139106381),(389,1139516821281816738),(390,7969952820925654245509),(392,139100905914530),(394,106115557081250),(407,12819202210),(419,19948161548430509430849540),(423,80273342496835),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(435,1459212463857246212),(436,1459221259950268420),(439,972890232742617221),(444,1026937276964839556),(448,1468229559387799623),(449,1468220762757849094),(450,1468229558850871302),(459,1035945575865442438),(465,401455),(483,454899300049461268),(484,15053020595190753755202),(486,923326993851793540),(488,35738289143849),(489,932334193106534532),(491,67627347927078),(492,986377388634980484),(493,843814),(494,119860593524899),(497,3689691126247949647876),(507,7969930302377627287687),(512,5323576949476845132666176921569595791237052000692028058034182),(515,495443793135919174),(516,968383332164452484),(517,125908847091925),(533,436899746557460497),(550,5838979094),(551,981902380739747986),(572,490925348289396781),(580,999917878962077846),(583,118211795656837),(595,68726725025851),(596,8389255239),(599,8560320698775009263749),(613,22542538678277),(628,1783483730447704105),(634,1121518367436087446),(636,15436906723),(638,10134519904),(639,4501496501875354517541),(654,15089819494548301324294),(655,13429788191944442880044),(661,17249042681),(662,999903581149773966),(666,1071984270166909094),(670,1040457421158686884),(678,436884902143926289),(681,26391030702085),(683,138550612819992),(684,7248404551),(685,15053106172381041803296),(686,391835709247488007),(693,68726255394893),(694,563017030409134125),(695,13429788191944442740780),(699,130307430383788),(700,138554371571884),(704,103366241058964),(710,16040902862),(711,16040706222),(715,15089828501747556081668),(718,544993834867269700),(757,138555311210682),(759,32038895677780574549164076),(765,68726725247036),(766,563009333223759925),(768,136903425425472),(786,1751936540138848260),(787,238708374114467845),(788,1769950938648330244),(789,1153058410315186389),(790,14831853600),(791,1751958533056086060),(792,1823994134176776196),(793,3318039),(794,1842008532686258180),(795,7748447747163028619411),(796,436884902143983641),(797,3318025),(798,292763115857453076),(799,247613700556306142509884555268),(800,127008022667411),(801,25389877416323669033009156),(802,3350805),(803,5704802357),(805,68723436593188),(806,959375034605666356),(807,1567320846489067599),(808,75319768064036),(812,3252517),(813,20771662150581448055390039675198980142),(814,3350821),(815,3186983),(817,3252519),(818,3285287),(820,391858250309730311),(821,1769972931565568044),(822,1787960941393371154),(823,1783483730447679532),(824,3136185196506557620230),(825,1819512527466643500),(826,1842030525603495980),(829,3350833),(830,14352044320389790793794),(831,14499618272979467206722),(832,14794766178158820032578),(834,55531914371117),(837,3350845),(838,1040449725516685462),(843,3350847),(844,319781964573900807),(846,3252549),(847,1130533264413204676),(848,3318085),(850,3187015),(852,3252551),(853,3318087),(855,14942340130748496445506),(856,125908376821907),(857,990895282853150867),(858,3318097),(859,3318109),(860,80273342496875),(861,262472305868950137102397882384),(863,756685010740740136),(865,490917101146767368),(866,307041169819187842248950251586),(867,1026900988382969956),(869,954843394345042004),(870,864771401797632064),(871,1134987379439861884),(873,119307280056404),(876,963850593599782998),(877,1035908187637710950),(878,684627416702812184),(879,80273342496864),(881,486444288650321940),(885,981901280825409620),(886,810728206269186100),(892,108099036648620036),(895,10847144905045612494854),(900,9224493560170953719986),(901,1031448572636463213),(908,17614238568165740802326436309092384812),(911,139102651064468),(913,68726255427661),(915,307042076661112988414421516332),(917,68726255132717),(919,69219341839917901509337148),(920,62871226962398830050443328),(922,55531042119757),(924,68725181653069),(926,9076770979995400183955),(928,123314344747336099095494722),(930,463926291520200745),(932,69218973125734253294755900),(934,1153060608197435573),(939,454900949786730537),(946,35738288857105),(951,7859263343234412331142),(958,815249400095998013),(962,7859069662060277170216),(969,76473302878739515617616004),(973,2150098844208105591415721020260358),(975,1117012568181407864),(977,887298197302730884),(979,486444289120182308),(981,1044962122311188646),(982,106115691282594),(983,37480611406061045989883948),(984,127008962560169),(985,9445872513899271258316),(987,1116972980930379896),(989,77380587534779240031101076),(995,262463238002884740209226858500),(1002,14905446626656816316453),(1008,9335047910078071439424),(1013,1012666085185398941849200246788),(1017,9298203974172413624516),(1021,9150454357554480742416),(1025,56630687973455),(1026,1139548160517644476),(1027,1024062),(1028,5839167510),(1029,1153060608130326709),(1030,679998),(1031,8523332619641111781512),(1032,382838957635182617),(1033,999917878962200729),(1034,1071984270166614182),(1035,8188125246),(1036,5838888982),(1037,7674638263316085088398),(1038,1130524467246309524),(1039,7859069664260307075112),(1040,50583374045204),(1041,1157562001754161216),(1042,77380587498732848208527522),(1043,60480052568134),(1044,977380083239649332),(1045,68725651243059),(1046,119307280253012),(1047,119305065365528),(1048,977380085454241844),(1049,1049444273005002792),(1050,977386682524008512),(1051,1062975421309026473),(1052,10268180520),(1053,4295295000),(1054,8338793068526037368872),(1055,9076843046387410722982),(1056,1040450275608510614),(1057,901203),(1058,7382687814),(1059,990910679573217485),(1060,3910998008641085620268),(1061,8389509182),(1062,122060287959175),(1063,981897982156111924),(1064,977380085454536756),(1065,990910679573176468),(1066,901171),(1067,6912868400),(1068,262470492037476332793191841836),(1069,7969952794534355320968),(1070,2048766033420227578026672261546020),(1071,1153060609606779061),(1072,13355376722),(1073,869296994543485073),(1074,31904900002431343941920590509697048640),(1075,972894627769270408),(1076,65288635776189726359978036),(1077,84122639433780),(1078,843838),(1079,1139529467276443796),(1080,454896551270359060),(1081,549499082285498428),(1082,1108004270019068039),(1083,1071984270166769830),(1084,1071984270166769833),(1085,9297843613625530097688),(1086,9076770979995400429718),(1087,1153060607592603709),(1088,745534),(1089,507955),(1090,563000534983155732),(1091,46733808001044),(1092,292766963879641105),(1093,118761551667348),(1094,15053101663283588055116),(1095,8389361724),(1096,8560320693277451485382),(1097,8389492796),(1098,15905824828),(1099,454896551270432809),(1100,122609909481627),(1101,7896102784337878106254),(1102,1044961022799683748),(1103,574472490396222225785003745304),(1104,45633759518740),(1105,999471),(1106,648571125651152905),(1107,7305658333200229924999),(1108,2150190453584585897409895756611588),(1109,8043699247229109936261),(1110,454892702644117542),(1111,262473514794756239832709087236),(1112,68726255222820),(1113,16980336855),(1114,9335097462319832735940),(1115,1126035161941188755),(1116,8744783632612264771732),(1117,563005485268770884),(1118,1126026915603955899),(1119,8043748802220791185540),(1120,5132058759699407531524040141357188),(1121,945853788350218387),(1122,1745043),(1123,486444289657053225),(1124,562985691106377760),(1125,562985691106320416),(1126,68727664549933),(1127,6509821969),(1128,184665178586136593),(1129,1787965337157812228),(1130,414377898519330836),(1131,8191138089631076319382),(1132,563003285440184340),(1133,14295416979),(1134,4612122914324849532953),(1135,83015275585556),(1136,563017029805252677),(1137,990895284665188492),(1138,414377898519330841),(1139,1040437078246555688),(1140,67623992074260),(1141,475423382946137693177195593753),(1142,563009333223923732),(1143,68726725247027),(1144,563009333827764284),(1145,14610298737421724516418),(1146,563000536661000252),(1147,1130506872711053460),(1148,77380587498732848476881044),(1149,454899300049428518),(1150,382843355278901268),(1151,936845489248239752),(1152,382835108740366361),(1153,8117414157133011886213),(1154,30225949706249592599814150),(1155,9335097462319832473764),(1156,71335183677961887726321684),(1157,138555176222784),(1158,414379000178581529),(1159,4612122915425703338009),(1160,9076694405056497500247),(1161,68727664844892),(1162,8389435484),(1163,77380587534779238151618708),(1164,136903559659584),(1165,121509256011858),(1166,831924723608170158328480210953),(1167,144296839210555928168030771995941166981159),(1168,130300517253180),(1169,6510207008),(1170,990910679572062229),(1171,15905701936),(1172,59380406312996),(1173,126455917699124),(1174,60480052420678),(1175,495452589698629654),(1176,7674633757517434462344),(1177,999527),(1178,1121523316177813670),(1179,454892702778163205),(1180,118761685827731),(1181,563009333827960868),(1182,56631425687559),(1183,60480052568102),(1184,16040648878),(1185,33551491928950896100589612),(1186,463893304023654407),(1187,1108007568553975958),(1188,8560320698774741164228),(1189,6913015878),(1190,7248601136),(1191,67627347927110),(1192,68727664844860),(1193,972894630654935133),(1194,1126004373065261234),(1195,76472675441738631538278548),(1196,56631426015279),(1197,126458065182804),(1198,59380137852945),(1199,8781690634858913120422),(1200,8191210148874247389329),(1201,936845490254913671),(1202,8560329700476370092167),(1203,8117414159882596286597),(1204,56631627399206),(1205,1139531664621158509),(1206,864788446912512165),(1207,684626311486185496),(1208,1071978770998018193),(1209,954842291477291049),(1210,864770297587703849),(1211,77380587570812985120686244),(1212,125355601207437),(1213,12027736551054878842886),(1214,756688860172288040),(1215,307041169819187842248950194242),(1216,216195324518277137),(1217,22542404493329),(1218,990909030103941189),(1219,553998283530739753),(1220,563005482785480745),(1221,127008492937429),(1222,35738154770464),(1223,68916889132202542184530068),(1224,2251609936497372893390938420232236),(1225,53332018831392),(1226,130307430383781),(1227,876592),(1228,382843355748802580),(1229,91812442480676),(1230,91820294275113),(1231,17249009729),(1232,727939572958922749751106805766),(1233,15053020599039849799746),(1234,901211),(1235,15053038618386631368770),(1236,30225949706249592599789572),(1237,60479918178381),(1238,9261373529272213880982),(1239,1126004373065261237),(1240,1153060607593251003),(1241,37480611392548597437677612),(1242,1139529467276443829),(1243,140754468692149),(1244,120960709206164),(1245,14429888659),(1246,9150242665829321703544),(1247,3173137230899041058820),(1248,727939574434662275647870935046),(1249,1153060606586691772),(1250,15053020599039849676832),(1251,53332421550148),(1252,53332421550112),(1253,59378997141545),(1254,855786744276238478),(1255,120960709206197),(1256,1153060605445120093),(1257,1139529467276443853),(1258,4501460462632102674469),(1259,1117015317564457080),(1260,307041169708493863709275947074),(1261,10805051408),(1262,117658549403664),(1263,6913040454),(1264,981897982156210240),(1265,1139531664621158480),(1266,8275485592711628975898357846917186),(1267,67405289081771745413832844),(1268,936845490254913669),(1269,121501739794452),(1270,15089616805076205092868),(1271,15905701968),(1272,1432212305764409390),(1274,8388993063),(1275,6494033124651959435400),(1276,68726725288021),(1277,68726255534148),(1278,16913301571),(1279,8389435452),(1280,68726255525973),(1281,9298185950425772728384),(1282,3099395315889445421062),(1283,76473782489603824013279380),(1284,37782916774043436552929324),(1285,1071983716719779985),(1286,563005485268770852),(1287,66800715545551981398753420),(1288,972895730905170070),(1289,563000535318634528),(1290,47833453633555),(1291,68725651243067),(1292,67077591769147),(1293,68725651284027),(1294,56631627227183),(1295,382828510462550021),(1296,59380540940324),(1297,1459212464192790532),(1298,59380540940356),(1299,55531578957860),(1300,11732678730511248998446),(1301,1108003718585270438),(1302,118210252128422),(1303,1135026966690889852),(1304,107),(1305,532539),(1306,3431436709216217350150),(1307,32040297616812779986280454),(1308,68726724984891),(1309,56631627014151),(1310,1153060609606778989),(1311,67076719501344),(1313,68723839295520),(1314,108312969494662),(1315,756688308402839637),(1316,9076838520244573429910),(1317,507951),(1318,414377896640176147),(1319,1026940575633997924),(1320,454889953395154949),(1321,127008023158934),(1322,90712930852872),(1323,990909030104334517),(1324,1564794),(1325,25390246427772384673071110),(1326,7382483003),(1327,981897982156013608),(1328,1139515171947372722),(1329,14905446628855839596585),(1330,139102516584612),(1331,995413179688255574),(1332,981902380337037398),(1333,7674714826158011170952),(1334,118761685926023),(1335,1139547059999326328),(1336,7231862348606625349765),(1337,9445602264933595480209),(1338,1958010),(1339,7674638256168252850309),(1340,1153060609606459485),(1341,972894631594852533),(1342,9261373541367982907590),(1343,1121517267924459668),(1344,1004420928095387712),(1345,954847243642388564),(1346,68725986992160),(1347,609136625549340423124380074134),(1348,486444291670548557),(1349,105561505751093),(1350,70126147096801536703266948),(1351,68726725247067),(1352,1108004270019068111),(1353,1044953874766020741),(1354,70126110225840185393381574),(1355,7969952822025031950483),(1356,16040706225),(1357,8389451838),(1358,16040730798),(1359,125356473090088),(1360,959370086871089316),(1361,1468220762757849127),(1362,1643868844672458756),(1363,7933050320628762165380),(1364,463924644199129120),(1365,47834258939923),(1366,62871116281942085045723278),(1367,563017030878896181),(1369,1024103),(1370,68726859538480),(1371,127008090284179),(1372,7785255666367503343748),(1373,53332488224785),(1375,9335178527112722612397),(1376,262470492369544753215823134764),(1377,990912328840544404),(1378,1121526065091354820),(1379,92369111253032),(1380,9076770979996407218326),(1381,815243901531111464),(1382,1121527164602982497),(1383,414377900465627161),(1384,999503),(1385,53332421533776),(1386,391859901389250585),(1387,5369094183),(1388,680015),(1389,563005483121025065),(1390,887308094182588581),(1391,990910679573217413),(1392,10847149439983603220486),(1393,120960776315013),(1394,2056302),(1395,11658900736126696767535),(1396,712771),(1397,1071984270166999255),(1398,1071984270167023831),(1399,1139540462862303342),(1401,7969714099905612644485),(1402,8523368657784919343254),(1403,55529833930793),(1404,1031443076219551892),(1405,67623992074276),(1406,1153060608667254977),(1407,307042378892567893171361120322),(1408,869294245831540884),(1409,8560329700476840345736),(1410,14647165178680061501444),(1411,9076770979996205965462),(1412,30830486412040401280090116),(1413,972861642219094161),(1414,1153058409308528856),(1415,140754200355032),(1416,972894631594926228),(1417,10847234977038159904774),(1419,999917878962151559),(1420,16040845486),(1421,9076798001593970114695),(1422,843843),(1423,119988322751631005075972102),(1424,139102651064525),(1425,6509764625),(1426,74357129229057803783684231),(1427,139105066983577),(1428,68726724976693),(1429,1153060607593439420),(1430,118761685901447),(1431,1031445275444158612),(1432,1031445275242569881),(1433,990910679572709523),(1434,1022438075987951764),(1435,1031443076219043987),(1436,14905446628856040955950),(1437,981897982155882520),(1438,7969930297429825101957),(1439,60478508769321),(1440,6510190624),(1441,8560329700476370673800),(1442,8228220748206714683528),(1443,563000534513369133),(1444,1108005919353659542),(1445,968378385436033174),(1446,1468229559052197894),(1447,35738288988192),(1448,11769500150070453567554),(1449,14832083004),(1450,7382687766),(1451,75318694191124),(1452,11879153767),(1453,184665178586120209),(1454,77380587633862829074251948),(1455,125908511531156),(1456,1044961021927252132),(1457,1819522976048488501),(1458,1139548151188299793),(1459,68725651284021),(1460,563003285574426644),(1461,1116976830227726456),(1462,1031445275242807444),(1463,15906668685),(1464,1153060609606721724),(1465,1130524467044843668),(1466,1432205708694642746),(1467,2515281262251981731508037960171586),(1468,262463237744553761983627837444),(1469,12839492372788973043793),(1470,130857387729065),(1471,8412679160296561352741),(1472,19948751844240868136501252),(1473,2028404386586195586886435954900998),(1474,32038674249289998237229062),(1475,119860593524832),(1476,262470492037476332790507159556),(1477,1139532215585275928),(1478,9076798002144061571219),(1479,122060287959187),(1480,619041353202707772761577267224),(1481,454892702778335252),(1482,810731502253547541),(1483,9445800424966601416864),(1484,990909029164458132),(1485,120960574496901),(1486,1022421581635739802),(1487,9076870067985174806697),(1488,1062975421309026341),(1489,3726656680787848798233),(1490,71939609680750471044972631),(1491,262474119257666047147430658054),(1492,3726656680787848798228),(1493,382835107062530056),(1494,108308070047764),(1495,6912925718),(1497,2535571103424878000936832075251758),(1498,13355507813),(1499,810742502202318997),(1500,60479649480721),(1501,71335183677961894102401192),(1502,1328598175166021636),(1503,549493036447842323),(1504,121502545084448),(1505,15089914069593136472110),(1506,563000534983155748),(1507,56631627382820),(1508,68727664918605),(1509,1319612968828518444),(1510,2150190453584401461496005454520324),(1511,4612122903328927907865),(1512,68726725238869),(1513,8412526029114077519893),(1514,626473226154834526316784681105),(1515,47834460266515),(1516,563003285440045109),(1517,2398315446753254703125),(1518,454892702778204165),(1519,2535576054278599099717986134999084),(1520,90713736257556),(1521,269902968825080357342314709038),(1522,6198795139782940868648),(1523,8188125263),(1524,68726255288356),(1525,6494042131851214160008),(1526,1819512527936544812),(1527,84122639843424),(1528,463926292795170823),(1529,382843355748802585),(1530,7382507579),(1531,130857387729111),(1532,5839134799),(1533,76472675441733133845823633),(1534,5369356336),(1535,999887088273965119),(1536,1139548160517701825),(1537,13429788191944442781740),(1538,139103590605013),(1539,92369244815400),(1540,60480052314174),(1541,9445872506202152607909),(1542,1040435979473961110),(1543,815235105438089240),(1544,2028451434957370807081445693210630),(1545,454899300049502253),(1546,262472607989742586864230129685),(1547,8187789359),(1548,843867),(1549,436884899660726280),(1550,549474892828344367),(1551,7248150575),(1552,8188166191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2652720,get4 s2652720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2652720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21923ffc2c10f15 0x3843ff84bb0582 0x167416382d1032e 0xd44519840081c3) (w 0x65e02684bb07ce 0x116c56781db1011 0x38616880e10872 0x20e20edc67108b5)) (q (w 0x291c105859d032e 0x10e43ae880908ea 0x76c00780e105a2 0x11d4026820b05a2) (w 0x28c407088090872 0x49c09087b6801f 0x65e4a0853081c3 0x1020edc3610769))) (q (q (w 0x305423a420b8336 0x17ba168c4391012 0x2a12200c251045e 0x6f4483459d82fe) (w 0xb2415d877e837b 0xd8c36247ff801e 0x1b162be894e86c7 0x166a41cc5730441)) (q (w 0x159c5d94865844a 0x27ce18c876a929f 0x29062d084030b35 0x307a523c3251839) (w 0x10341cb4ab184ce 0x14621cbc3b70776 0x2af62a381c106ea 0x82e0e083750416)))) (q (q (q (w 0x2e12578c02f1331 0x16cc28a4b15864a 0x2ece20b83b29763 0x305626384bf10b1) (w 0xb52280c50108b9 0x24cc38a42d583d6 0x2aea611c5dd183b 0x3c3f14abb82fa)) (q (w 0x25ee4bd84e6984b 0x20043ca8bd91849 0x2aba613c7ff001e 0xcc415b4c298abe) (w 0x3c19982d49857 0x2da43f142d5984e 0x20043ff82d501ba 0x5340ae42d5801e))) (q (q (w 0xb5616482d482bb 0x2e261bf837d1711 0xa9c31f802f08b9 0x30b604d80b2984f) (w 0xa9415382fb0371 0x11741b1845a985f 0x19d44e489c486c7 0x6e2618c2fb066e)) (q (w 0x25fc22d4bcb9796 0xd94174497f88ba 0xba621c845d08b6 0x116c1b285971119) (w 0xef406e843908ba 0x17b406e880906c6 0x223621c87ff05aa 0x18c41e38bed0c31))))) (q (q (q (q (w 0x37421c845d06ca 0x30ce2f18109020e 0x30d63398bed1495 0x1ffc4048c331119) (w 0x30de49987f4911b 0x5fc49180dd05d1 0x3740bf81389873 0x42408389049877)) (q (w 0x30f63da813f120b 0x257261fc2c10f29 0x10e44f2495d84ee 0x3c163871a93cb) (w 0x310e08481389883 0x3c62087b51119 0x5fc61c8138911b 0x1ffc3da8c3981ba))) (q (q (w 0x2236620800f111a 0x30464cc8c110551 0x15c41b6869f0c11 0x11742608c3c8d3f) (w 0x5fc06e843908b6 0x3c4468c251876 0x1eba446c7ff1882 0x30ee16f8c258456)) (q (w 0x30f6007888d187d 0x30f2620c1d10a45 0x6044674c458592 0x16de2db80ce988f) (w 0x24be084837f125d 0x1f82624c26f1709 0x29d403047e189b6 0x3136260845a9897)))) (q (q (q (w 0x313e12e889b1269 0x202423a837f0ce1 0x314e2d3893298a3 0xb1462ac2cb0e0d) (w 0x23460be88d098af 0x12e4572cae50c19 0x316e21c8acf18b3 0x18fa5adc17d16b5)) (q (w 0x317606e8439143e 0x1bfc0fb866309d1 0x240414684e898bf 0xbcc1544c6183ee) (w 0xba42c18c5a98c7 0x318c06e88090f06 0x3741648753035e 0x27aa62dc2c518ae))) (q (q (w 0x319606e89eb8872 0x103c0a48a770e61 0x94c4ed817502da 0x2c8c15b809f0dd2) (w 0x15c4197822113c2 0x17a463286110ae6 0x41439485bd0bce 0x27ac306409f9012)) (q (w 0x1e3462b80dd013e 0x2ab204fc2c518b6 0x5b412984e3081e 0x202408282b702ea) (w 0x276c18883310132 0x16f42f38b230dd2 0x1e3a556c72908e6 0x103c56680b116b2)))))) (q (q (q (q (q (w 0x5540a689e10832 0x2024082817502da 0x1ba44ed83110132 0x15cc2b88b23065e) (w 0x2ab463286090abe 0x1ca462d878d013e 0x18204fc2c518ae 0x18542ea878f0af6)) (q (w 0x5562dc85db1266 0xba42c184230b31 0x183a556c80901ba 0x12e4556855f18c6) (w 0x1e0c0d78155159e 0x37416484390ea6 0x2c4a0aac2c518ae 0x318448086630b4e))) (q (q (w 0x2c4c0d689a89627 0x116c22e84c1120a 0x2024083810901ba 0x27c0aa87830872) (w 0xb141648c570ea6 0xaa443f86e2813f 0xb1404f878a82ab 0x21fe21883b4813f)) (q (w 0xb1404f82bf0ed5 0xb143c8409f8b96 0x2554110409f813e 0x26a620c88d6920b) (w 0x163a589c1e3189d 0x26a61978b131352 0x226a589c2370395 0xb0c38d4b5984ba)))) (q (q (q (w 0x1452627c09f001e 0x1eda3c9c5110f26 0x72428a4c5b80ea 0x70429e4c6186ea) (w 0x30f43b34c6586ea 0x31a62f480e298cf 0x31ae19581890699 0x1f8c5918c690ff5)) (q (w 0x116c4e886e298db 0x31ac1a18c6c93a3 0x321a1c09f189e 0x65c2994c6b84ae) (w 0x31b63fc8c3c832f 0xd0a637c09b0159 0x31b43b343438632 0x2bbc2c182e898db))) (q (q (w 0x2b3c25c8aad0abe 0x1ed43fc87ed1012 0xba621c80dd013e 0x173c15b81e31209) (w 0x8845ac8532920b 0x2ab614c82b1102a 0x173c5dd85ff120a 0x15cc4844acf89ee)) (q (w 0x13dc4048105159e 0x1d2c23982e90a76 0x37421c87f503d6 0xba604f87e30efe) (w 0x2ea484c03b039d 0x524046879f0862 0x2d660af8165029a 0xd141a582b905d1))))) (q (q (q (q (w 0x26ba174c343189e 0x27c63643438652 0xd1418c82e8868b 0xd9431a89e485d3) (w 0xd1627981af0a12 0x309a4d7c5a31265 0x424083834510aa 0x1fe421c88211012)) (q (w 0x1dfc06e857d0f6a 0x27c17487e3189e 0xae404f87f918ce 0xdb445a42e9801e) (w 0xba40078794868b 0xcbc482409f813e 0x22d603e8c5a85d3 0x2c2a071c0e30441))) (q (q (w 0xa3c153490581a2 0x274621c89d093cb 0x309e5dd82310a25 0x22b2627c63d0f35) (w 0x9cc23a8b09009e 0x45c5854c5b8016 0x31b6165871498cf 0x2922638c4310159)) (q (w 0x318c4e84a49865e 0x176c62549d1835e 0x108c5fe4c4b8b72 0xa225fec27318b6) (w 0x95605a80ad04aa 0x8842c7808b18dd 0x2ab262dc187153a 0x2da556c32f0b82)))) (q (q (q (w 0xba415b85ff03c6 0x10942764c63955a 0xd441ab8508884b 0xd5e0d78a311872) (w 0x3140a688ab0205 0x15d411a823f02c2 0x2ab41744c6f830e 0x61c5ea860f18de)) (q (w 0xd5c3d28c5c98e7 0x5fc09c81070212 0x59c0b04357813e 0xf341fd83f10062) (w 0x31bc09381210aee 0x11445c88bd518e6 0x312c0c387010972 0x21c41798c470dc2))) (q (q (w 0x171c04f882108e6 0xc61ab82cb0a7e 0x31b40d78c53054d 0x1c4a018c3570062) (w 0xc61ab80310596 0xd5e036817b027d 0x1b243278c3306c5 0x17b440485971042)) (q (w 0x9cc52887df0f42 0x1c421b1c439013e 0xc43ed83630596 0x10e433884768063) (w 0x31445fe436381ba 0x37406b80df0872 0xfec1658b9487f7 0x319c37a464f813e))))))) (q (q (q (q (q (q (w 0x1f6c5e984a1188e 0x27c01880d10c9e 0x1d543b18c388063 0x193e04f875d0ebe) (w 0x193c338c2cb0e05 0x17a441c40318062 0x15cc19780e28c9f 0x2b3438a40e38c1e)) (q (w 0x11d2364c57b0afa 0x287c3e34821809a 0x20223e3c273067e 0x1e8460848098212) (w 0x11d241cc4fb0872 0x208423b4b9186fe 0x2ff621c836317a7 0x41c17d8a310f8d))) (q (q (w 0x5fc40481390682 0x30c23e3c2730c8e 0x27c17a8647064a 0x1b26364861a9863) (w 0x1c5c3648325189d 0x30c45e986470f8e 0x10e416587170d92 0xa92364c09f0f8e)) (q (w 0x2b06560888305f6 0x41c5608c311821 0x272409c84c10212 0x27c21c817f0012) (w 0x1b243b186710c8e 0x8c3c946c989f6 0x10e422e863f06c2 0x2b0640487a109f6)))) (q (q (q (w 0xcc42be8c41056d 0x8c07187dd09fa 0x170427884f70972 0x2b0422d863f0b72) (w 0x202439d843905e6 0x20e427d87a117ae 0xb2c388880917ae 0x1c9a278c5450b96)) (q (w 0x1b24278463f87ca 0x4f2018c03117fa 0x160c3a044f180ce 0x294425c859715ca) (w 0xd04179813909d6 0x1b2604f827302fe 0x18442b981871351 0x11cc56684eb0972))) (q (q (w 0x316427548098e4a 0x1b243bb88091256 0x1b9c082834105e6 0x1dec0bf8b230272) (w 0x202604f82730eda 0x202441cc2cb0e09 0x202416888389013 0xc43a887750ef6)) (q (w 0x61c1118c629013 0x1c942f684b91366 0x14fc27582f30ef6 0x26a62e5877508e6) (w 0x26cc560c22f0b35 0xc8c19289a91256 0x41419f83410642 0x5fc59181390dce))))) (q (q (q (q (w 0x27c139877b0bda 0x1b9a4d4c8390eea 0x1c144288c4718ce 0x1dec4d480d105a2) (w 0x1d444048775013e 0x2ef40ec40318062 0x183432786109013 0x78c615464f8622)) (q (w 0x15cc605890690a3 0x2f4e1338b389353 0x136c219808d07f9 0xa8a5ebc57106da) (w 0xa840ff4bfd8352 0x193c5568a4883ff 0x26a62e784f71352 0x11cc0c2811713d6))) (q (q (w 0x27c19986230e96 0x1fb43e3871b0a76 0x27c199862313a2 0xc946188c4e8f8f) (w 0x1f1c3fa8b9110da 0x27c3da87f90872 0xc43bf87670fc6 0x240e07889028f8f)) (q (w 0x5940b081490205 0xc7c48381c70472 0x27ae19b84ea93a3 0x106420e82b302e9) (w 0x29bc1c485330a5e 0x1d2c2e781171352 0x11cc0c2853b09ee 0xccc31180dd0e36)))) (q (q (q (w 0x1d9c3e383fb0fda 0xfee018809f0efe 0xfec3fa8b9106c5 0xc43bf87c70872) (w 0x21421b1c0310fc6 0x12d422743fb8b9e 0xa6445e82f1019a 0x12d607a8a8285e3)) (q (w 0x28d23e3c4971025 0x1734543481387ce 0xd1e005834690a3 0x82a45ec3531611) (w 0xd44457420b80fe 0x26a61a98ba6915f 0x2f8a4a7c54f129d 0xd4c5c44a358a9e))) (q (q (w 0xd4e1a9891e9493 0x7fa48fc18716b1 0x1d3440541ff8aa6 0x38e18880e28e9b) (w 0x1c0a018c2bf0061 0x28c4622480b980e 0x17a40de82209507 0xc20dec0e30b72)) (q (w 0xd4c4ef4a839506 0x16c42de82b6950f 0x27c44683629613 0x13aa5acca830ff2) (w 0x8841298b0914f2 0x5b40a4814b0176 0x2f5c3cf84310136 0x88c4db81870e96)))))) (q (q (q (q (q (w 0xc8416f83251366 0xcfc1a086fb0fda 0x188c1398b230d92 0x1c6c0bf8139020a) (w 0xccc3da87f90bda 0x2a0c3f18b59053a 0xaf45ac46c9813e 0x1b244468766936f)) (q (w 0x2a0c04f87f9136e 0x160c2be88bc813f 0xcbc4b088d68d93 0x1f5631887d4911b) (w 0xa9a4b0c391114d 0x15141db49b7835a 0xb4438d4a7986ea 0xd8a04fc7f9013e))) (q (q (w 0xc43f1809f057a 0x27e04d8c708063 0x2a0c3fc8c3d0061 0xb4651882d08063) (w 0x14ca1b1c33711d1 0x3c01848e990c2 0x2a0e1c8835a8063 0x15ec15b83210c35)) (q (w 0x41429988770b82 0x173c23a847706f6 0xc744d8822096b3 0x2e262dc860c9363) (w 0x5525c8c3110c1d 0x1d643168155835e 0x5fc01887c10ee2 0x1dfc26c8154974f)))) (q (q (q (w 0x2e9c31587670fda 0xfec62d4ba78b9e 0x16e42de85e900c2 0x18b446f85cf18e6) (w 0xbcc03286ef08e6 0x1d64438813f06ae 0xc43e087c90ee2 0x2fb431c48df82fe)) (q (w 0x2f8e17a82fb14c6 0xefc1e284cd09d5 0x19c03586b70c62 0x21c4518813f17c6) (w 0xc42f681af13ca 0x18f45f643bf82fe 0x279431c8631078b 0x4e25f1c06b00ce))) (q (q (w 0xbd419d4c07820e 0x6a43188bed186a 0x9cc033806b17c6 0x30d25f1c17f180e) (w 0x4fa605c2f505f6 0x1e943f48be397c6 0x230a608c17f077e 0x79c35f80ed088e)) (q (w 0x230e56385cf056e 0x18410989410a65 0x230c2e08aad0562 0x1b941908187158e) (w 0x173c01180690c72 0x1d8c3aa8c0b0c62 0x18c444189369187 0x230c13383351672))))) (q (q (q (q (w 0x310c60387630eaa 0x12461c17f08e6 0xc941e382a9036e 0x5fc62188c3067a) (w 0x11d2002c7630eaa 0x1aac3578b4d094a 0x2ab608484769187 0x129635788c3094a)) (q (w 0x30443af8005027d 0x16199862302fe 0x18e419289c117d9 0x19c03586310cce) (w 0x9cc3b6877b0a36 0x129621184a49383 0x5fc60389c1027d 0x237c00287510eee))) (q (q (w 0x30443924005974e 0xcfa002c0050e42 0x1e8431888df97da 0x21c417d82730fbe) (w 0x279409f806700d6 0x161451b49c1835e 0xbec19b88fb0c36 0x11043644ac785ea)) (q (w 0xaa25d3cb55169b 0x7dc0d78067158e 0x146c3ef81af04e6 0x1d743ba87db1382) (w 0xefc3f64005800a 0x14fc3b343bf8a7e 0x14fc3bf43bf877e 0x14fc3f143bf877e)))) (q (q (q (w 0x762002c005077e 0x27060fb83bf808e 0xc94335866111f6 0x21c417a82fb067e) (w 0xefa563c273035e 0x186c126866b0cc2 0xbd417d833711f6 0x21c40fb87170a36)) (q (w 0x6bc38b851b158e 0x1c14381871304e6 0xec0e64005800a 0x14443c9823b0c0a) (w 0x7361b8889d0c56 0x7343cc87c517c5 0x14e42e384f70062 0x5fc5f14ac782fe))) (q (q (w 0x13dc0e687be9823 0xc456385390b8e 0x1fe46084ac7800a 0x2b1e56387e30f6a) (w 0x30ae26784d514bd 0x30c62e385390399 0xc456387670eb2 0x1dc2563c00509ee)) (q (w 0xc4563877f1862 0x1c32563c00509ee 0x13dc563871b1862 0x2782002c031000a) (w 0xeec251838906d6 0x13b421089a30772 0x194033806b0c6a 0x27943c88783027e)))))))) (q (q (q (q (q (q (q (w 0x128e24e853f035e 0x1b344f085e7116d 0xe441c4837306d6 0x108432883b90776) (w 0x18740d7849d0b3e 0x1842bd85c70c56 0xe4446047838a7e 0x111429988b715be)) (q (w 0x2a744f081e30bce 0x187424e84110866 0x2b1e2e3853f0c56 0x30c6076844710dd) (w 0x2b1c13089e90e61 0x2c8c37480610f06 0x187461884d902f2 0x12742e3853f0c56))) (q (q (w 0x1e0e03988a68e63 0x8660f383910431 0x1cc42df8adf0d9a 0x127425184d91862) (w 0x18ac30e8b230dd2 0x171c29f80310c02 0x18ac30e878d0ed6 0x14018853f0c02)) (q (w 0x18ac3df44a38b8e 0x1b2a398c5c70a7e 0x208c3984ac78032 0x1401885ed0946) (w 0x1cc616287528947 0x13dc29c81cd0c01 0x1401887310946 0x136457e44a38b8e)))) (q (q (q (w 0x208e16287068e63 0x1fea251c0050946 0x10fc23a4afd8bd2 0x18d445e89a31867) (w 0x108c603806700d6 0x1ed43fc84ed027e 0x128c38d87670a36 0x1edc0f38960986b)) (q (w 0x38607e80ed01c2 0x1bec5ea8afd123d 0x26f4070491f8632 0x1bec48f80fd01da) (w 0x38601887c909b2 0x22743c9803b12cd 0x13dc26c853b06e2 0x258601d8470923f))) (q (q (w 0x5e418c891f01c1 0xc43e48b23186a 0x128c00287950e36 0xd3413f8824800b) (w 0x3824dec31901c3 0x143f14afd85e6 0x298c46f40058946 0x174c19982da8947)) (q (w 0x18d44d148df800a 0x22f423a8355087e 0xd5651884ed0846 0x4fc09c806b020e) (w 0xaa261ac51b0aba 0x1b94013818d15fa 0x11425c842d06aa 0x4fc09c84eb09da))))) (q (q (q (q (w 0x1d443a9832b180e 0x237c28d8c350e42 0x2bf62e982da91bf 0x5400c84d90d95) (w 0x31a44314c39803a 0xcac3778319069a 0xc461c84d91883 0x31063998c409887)) (q (w 0x95c0f185bd1749 0x2e241a688250c1a 0x247c39f4c458632 0x311439281550632) (w 0x310c018832b1882 0x31060be817915fa 0x1b9419584d91379 0x310439087590ea6))) (q (q (w 0x5f40bf81790062 0x188a46fc00511be 0x1446f89bd8ba6 0x310e10284ec9883) (w 0x169c4418b750c29 0x1a5415482a7041e 0x108c1aa88c3004e 0x13ac5a084ed008a)) (q (w 0x1d44603813f0272 0xccc61a87550ec6 0x2c25bac51b1882 0x52c0ab8c3590c6) (w 0x26c273816d0842 0x136c26986ef0dd6 0xc425c84d91872 0xdd400e8ac682af)))) (q (q (q (w 0x14ec4e88515159e 0x69c0d787c109ee 0x83c62f49d18ee2 0x1dc44e88ac78552) (w 0xc642ae84730f8a 0xcac0828157026a 0x237c4de80310a36 0x145ba817902fa)) (q (w 0x25ec21f89a293a3 0x83c3cd497b89ce 0x147c2d0810b09d2 0x1a9c368897b09ca) (w 0x18a4312863511a6 0x6bc574810b9462 0x28c456381a9035a 0x1e0a28fc51b0bda))) (q (q (w 0x13323c1c1e70722 0x16a421f850507ce 0x17b42cc86c908ea 0x1b246194acf8062) (w 0x157c2b18aef099a 0x1b044bd84e5159e 0x18a431286350d4e 0x25ee01180310bda)) (q (w 0x247c3c187770dda 0x147c3bd876d0dce 0x147e46d851b02f2 0x2742145c28b056d) (w 0x41c09a81570a3e 0x15740be8179020a 0x2dd44de83190656 0x11ea0abc00511be)))))) (q (q (q (q (q (w 0x22f228fc477174e 0x11ec5aa8441080a 0x2d5246fc51b08ee 0x237a4e8c47b0d92) (w 0x15740ab813b00d6 0x6b40d7810a82af 0x41c09a8ac70352 0x1ac5a6410b8bda)) (q (w 0x4ec23b847b16aa 0x25ec35f410b8216 0x146c48f87830ebe 0x13643b1875502f2) (w 0x424018875911b6 0x5f43728105020e 0x237e0bf87530632 0x161416f80270fa9))) (q (q (w 0x110440682a7054a 0x11ec40c8b550092 0x1d4446f813b08ee 0x2dd40ab87550ec6) (w 0x2034202899082af 0x11dc23d8b55087e 0xa2a3eaca331682 0xc2c15287ad03c6)) (q (w 0xa2e2e782f3062e 0xc2e2af859115dd 0x16b4147866906a9 0x227c3c982a70046) (w 0x1c4c27b83710a76 0x13b425c830b0dc6 0x2bf4145870d09d6 0x1c04018851b0e06)))) (q (q (q (w 0x136438643178e0a 0x944317489f8062 0xc144418aef0d06 0xa9c2af8565041e) (w 0x17b40d786e30552 0x237c48f871291bf 0xc438687170e06 0x1c04082828b0666)) (q (w 0xc5c44f81790e0a 0x55c0028afd020a 0x15ec29d852e862f 0x6bc38984f716aa) (w 0x11ec40c837b054e 0x1c1438185cf062e 0x2f4c19f415782ae 0x1218bcbed067a))) (q (q (w 0x157c371400595fa 0x25ee21089ca913f 0x197c37fc1ad0dfd 0x194e32a86530c52) (w 0x59232ac0310f7d 0x5d232fc08901fa 0x136407049918136 0x1422567c32b0e76)) (q (w 0xa9c2b185ab06ce 0x5a57ec1af0dc6 0xd2422280ab0136 0xd1401d803716da) (w 0xdc429d8793113a 0x136457e87db09ee 0x1bcc2cb86a3159e 0x4fc032806d00d6))))) (q (q (q (q (w 0x41414587a10eba 0xde3ba873b0062 0x1b627b853b1139 0x26c0ba840f0165) (w 0x146c32981828517 0x1dd43d0875d0666 0x76412180e28307 0x1f6c0e886611612)) (q (w 0x6b40d781f50c52 0x60c26c8ac704ea 0x41c1958037026a 0x1f7c0028655020a) (w 0x1d742ae873b0f42 0xde0ab87750a36 0x69c0d7806d0fb5 0x4d640c82a701c7))) (q (q (w 0x5e40c688a5027d 0x1d743ba8135006e 0x160ab80050caa 0x1c4201bc1e30c9d) (w 0x1e7a002c00502ae 0x24c209ac4cf09aa 0x9bc5f64157830e 0x13dc0e084ae8307)) (q (w 0x21dc40a89108487 0x203430a83210af6 0x194e2e78b590b4a 0xd0240ac0491179) (w 0x194a452c33d0306 0x142a1891183be 0x2b1e0148508800b 0xc5c45282031671)))) (q (q (q (w 0x230a567c631062f 0xa9257ec3170846 0x3b43764b4d851a 0x1ace07686b296b3) (w 0xd025bac0ed0f6d 0x2e9e17d82a9044a 0x18ae2e3853f0c55 0x1eea5e9c06d0e25)) (q (w 0x29d45d247bb89b2 0x29d62dc85bd0bb6 0x211252cc5db14b2 0x1ec45be837b0af6) (w 0x150c21b88e88f63 0x1ecc1fa846f166a 0x29643d884d90c12 0x1406885cf03be))) (q (q (w 0x1e9e0d787a68f63 0x36409b8067159d 0x38c0fb484581a6 0x1e843ae8273108a) (w 0x143d8878b0fbe 0xc5a071c0310f7e 0x5fc5a08a31094a 0x12960bf800909da)) (q (w 0xb6a422c17f0679 0x12943c348e98f62 0xc407188e90f32 0x4c456740e38a36) (w 0x2b3e06980d90212 0x2052071c62301c5 0x4cc23d8b55080a 0x22f240ac0d301b2))))))) (q (q (q (q (q (q (w 0x2d54202813d00ce 0x4c41aa440588f6 0xd5606980d90212 0xe6c5c3806f07a5) (w 0x21bc1b58039074e 0x183c2dc85bb08de 0x5940a6891f1172 0x1cec0c486b302be)) (q (w 0xb0426c83190b9e 0x1406880310f7e 0x29f4307403981c6 0x21bc5b688b9074e) (w 0xdec2bd817908de 0x11ec5aa813d086e 0x146c1aa881508ee 0xc642e784d901a2))) (q (q (w 0x2240a486ca94fb 0x12e45bec15f02ca 0x5e40fa859509ce 0x4f4021804f0dde) (w 0x147c468847b16aa 0xb043ac8355102a 0xc401c8a7d0632 0x1406c80d10a36)) (q (w 0x1ec43b8403981c6 0x38e16d80390062 0x38a278c10909e1 0x78c53a40e38c46) (w 0x22c1958bd512ae 0x5f40b2891f0dce 0x1dd426c831902f2 0x147e01887710e4a)))) (q (q (q (w 0x2dc3d8c1e314b1 0x247c04588b917aa 0x233c373819302ca 0x136416087750a3e) (w 0x1dc400280d10632 0x38c01c80310e4a 0x30c43b784708073 0x150448840b790de)) (q (w 0x2f6c0fb40e38072 0x3640bf84048a3f 0x136405b440581a6 0x127432981a103ce) (w 0xd6a05bc0d10a7e 0xdac223844507ba 0x11ac1c4839106e6 0x14fc24e83b90776))) (q (q (w 0x1540d0835c8a83 0xe742df84470a66 0x15042358471006a 0xd62e3853f093a) (w 0x2de01c80b70009 0x146c32a8acf0809 0xc43ac87c50f32 0xe401880b70c02)) (q (w 0x213a05bc0e3000a 0x11141b580610822 0x11c429f80350b7e 0x1dd42e9882910de) (w 0x344018877109b2 0xe64037835c81c7 0xd41b985bf088e 0x14fc2e3847108d6))))) (q (q (q (q (w 0xe40718004806b 0xc8c5314039816e 0x11ba05bc341067a 0x127401a40e386d6) (w 0xe6621f8476806b 0x1c321cec9ef0c11 0x188c01c803111d2 0xdcc36e44058666)) (q (w 0x16ec52c846f03ce 0x1acc48f88b9100a 0x13640c483190582 0xe4386800501a2) (w 0x2e44e845418062 0x69c0d78bd28173 0x10142a087068cab 0x61c5fd44058072))) (q (q (w 0x1c0426c80348a83 0x344018870d080a 0x3d401ac039000a 0x9cc13b86e4880b) (w 0x205644d88a68edf 0x188c26c8b2f0f75 0xc419984050da6 0xb0c3c54405806a)) (q (w 0x101601a84050f77 0x6a474c0930159 0x26121f6c3ed0822 0x5543ab891181a2) (w 0x1d5c49282a8930b 0xb2c2024925835e 0xc43df8405806a 0x3d426c891693a3)))) (q (q (q (w 0x29640d0803693df 0x2e201bc4d90c1a 0x7c41478553008e 0x9cc15182a903ee) (w 0xaa41478a048173 0x133c222846894b3 0x244648888c694c7 0xa2c0b6889902e9)) (q (w 0x19405748998132 0xf7422285c4815f 0x2dc253ac1a3034a 0xd844634a7d8632) (w 0x145c5db846e959f 0x133c26a8b86965f 0x2ede24f89d296e3 0xd725e9c35908d1))) (q (q (w 0x16c0ba4bdb87ba 0x98e131833e80b7 0x11ac0a284471571 0x11c25fdc49f1736) (w 0x2e6c24f8bfb0f46 0x30e63a6876a8f47 0x1e8a620c0f50f45 0x1d34392870510d6)) (q (w 0x312e26c87a2988b 0x5fc3898c4f81ea 0x2fea628c73f02f2 0x98a62cc18501ea) (w 0x1cc43a94263864a 0x317618c875298b7 0x1e9c62fc3190f19 0xefc0f84c6385e6)))))) (q (q (q (q (q (w 0x318c4f943bf83ee 0xd262ec55f18ba 0x24cc3b08c63976e 0x261462f4c6794be) (w 0x318c4954c5f85e6 0x18546338c5f109e 0x18242dd85db0bce 0x1daa62ec31d18ba)) (q (w 0x16ec62d8c5f0e62 0xc741e587b30c06 0x19a437c460398ba 0xa3c40c8131005a) (w 0x6bc44b82a90b5a 0x136430146f98eae 0x6560ca80e08c07 0x1b94467817913dd))) (q (q (w 0xd23d9c721032a 0x1d843d988198e9a 0x176c30c89330642 0x1ece3a984d90c1a) (w 0xd2488c91102a9 0x233c3f386f5032a 0x18342ed873f1266 0xd40ca86e698b7)) (q (w 0x2444392892b119e 0x16ec308855f18b6 0x176c30c83210c2a 0x24cc3f341958c1a) (w 0x50c002892b1222 0x270c237846901a2 0x6540bc8b970aee 0x157c30c86150642)))) (q (q (q (w 0x18342ed85bb0c22 0x136430187b30e9a 0x16ec4888c38800b 0x1e34308860d0abe) (w 0x180c3d9800509b2 0x10dc43083b2800b 0x50e5db849f0102 0x16540cac9a50d5d)) (q (w 0x8142bbc341114a 0x28c457484ed1682 0x1c8462787028c07 0x21860bf81790f67) (w 0x1be462849c38c06 0x5fc0bc8031188a 0xbcc4e186030df3 0x20824e1c00509b2))) (q (q (w 0x2fb442c88c3087e 0x78c11082230faa 0xc842bd8761174a 0x17a430c86151266) (w 0x2e2455885bd0bb6 0x12e418582050c1a 0x1d5427584ed1682 0x16f651987630e42)) (q (w 0x5e40bf89ef0e05 0x199c4d047d58b7a 0x13457e88c31366 0x208621f847508ee) (w 0x186419a893316ee 0x12e4102860d0bb6 0x98c27584ed1682 0x1f5401885ed0c06))))) (q (q (q (q (w 0x8165198a3115d2 0x176c30c83370df1 0x1f5410284d90c1a 0x27ca002c0051386) (w 0x27c44994205863a 0x176c51e460390da 0x1f5614e82da8df3 0x136462c49a18ba6)) (q (w 0x26844e1c1170e52 0x11a24d0c2050632 0x16ec4f7c371093e 0x63407049f18c1a) (w 0x27c440c86f70e86 0x176c49986190642 0x13ac46784b90c1a 0x1bda40cc9a1000a))) (q (q (w 0x1d0c190817d01c2 0x176c49986190e2a 0x180a4f8c1790c1a 0x27c24f9c9a30d2e) (w 0xb0c3a6803509b2 0x1e3a40cc8191342 0x17a449982210f62 0x184430685730bb6)) (q (w 0x268440c84d90e52 0xe2c52f47b1800a 0x50c53186bf0766 0x127c3588b9b0102) (w 0x13b425c842106e2 0xd043b7814389d6 0x2e1240cc2f3131a 0x99c13783db0646)))) (q (q (q (w 0xd042be833d125e 0x1d8c3aa8751094a 0x20643a6898d0e06 0x99e17987b1000a) (w 0x15f44a68c030b3d 0x1b43a187a29033 0x1b5c40c84d901ea 0x2e40d381a90cea)) (q (w 0x28cc4cb84fb0bda 0x9cc19d8005064a 0x99c0bc817f0f66 0x312a05cc7b105e6) (w 0xc405c872510d6 0x2e63a6826702f2 0x174c05c874d05b5 0x2be205cc7b10666))) (q (q (w 0x1d3448f4267893e 0x16f643085bc8677 0xc2c5bb894d1041 0x2d0427684b90846) (w 0x17b44c6826309d6 0x28cc57482730062 0x1d0c62047a39462 0x1c5201bc179006e)) (q (w 0x2b942be80370676 0x13643d1817f02f2 0x143d880b90b7a 0x24cc37c894c800b) (w 0x16ec1b88b2e806f 0x25342af86090b72 0x1e9c2dd8a3c8173 0x2e43ee433b930a))))))))) (q (q (q (q (q (q (q (q (w 0x1dd419d87db080a 0x9cc179874d063e 0x143ae83190f16 0x16f620287dc8677) (w 0x1bca19dc4d90675 0x98413a832114e6 0x1f742be80b90c2e 0x18342b985db080a)) (q (w 0xcec002875d0c22 0x1dd42dd89110fb6 0x1cc43a68a7d0abe 0x143ae878b09b2) (w 0x157c4a685bc8173 0x18443ae80b904e6 0xcec00284d90e9a 0x22e45938804800b))) (q (q (w 0xc6426c80f50322 0x75c33286928173 0x21b41bf824b0c06 0xcee2be89df127e) (w 0x22e44bc88f71009 0xd2e07f834b02ca 0x2e419d8761006a 0x143a984d90632)) (q (w 0x258c35f44058ebe 0x22aa2dec18713d2 0x267c20246f98866 0x2762202c0050ba6) (w 0x29643ab4731944e 0x188a3abc1af112e 0x1e8e00285d30172 0x189a3d3c06b0b2d)))) (q (q (q (w 0xdf441347b180d6 0x13641a547b38afe 0x25ac0f6434b8632 0xd2c01a87150afa) (w 0x288a40cc4d90632 0x1de446f88c701b2 0x136418c830b03da 0xd2c5188031006a)) (q (w 0x276433e84e70d36 0x28c457480310bda 0x1420287a31032 0x179431786c08617) (w 0x1854266826504d6 0x108c2c184e70b3e 0x101401885ed0616 0xd5446f430b9462))) (q (q (w 0xd449584d90632 0x10fc23b89a51462 0x20641a585e31266 0xd5600284050f46) (w 0x11dc02681070d91 0x6c428285a908ea 0x139c2cc873107ce 0xc2c1de84290ac6)) (q (w 0x17b4518881906aa 0x1420287a30062 0x142e9862315d2 0x278c0e989f28617) (w 0x1f9c2be83db134a 0x136418c834b006a 0x2ba418587e90f1a 0xc2e00284050f46))))) (q (q (q (q (w 0x263a1aac2711301 0x101626c80ff063a 0x142e9899f0615 0x21b412586028617) (w 0xae401a44cd87b6 0x50c2f189330ec2 0x13ac27686e516ee 0xc42f68c43119e)) (q (w 0x1d4c3b187550616 0x1344d441439682 0x11c234dc47508ee 0xdc4360c49f01ea) (w 0x69c32883b48d93 0x19461b8806d0a76 0x165c0ec806b03e9 0x1ab436486510e2a))) (q (q (w 0x165446183850cce 0x9441bd804d1266 0x22044d2847508ee 0x310c5bb843f0bc6) (w 0x13b425c84211462 0xc42f68ae909d6 0x25c20a1c30b0286 0x2d040a141d984ae)) (q (w 0x10cc2188a5e8287 0x26945a884cc84af 0x1b22328c57d1006 0x1b26185866789b2) (w 0x194649985a50ca1 0x15f4328842913c5 0x6c082828a8e63 0x1114196827f08ee)))) (q (q (q (w 0x13642378541086e 0xc840828814865b 0xf6c4368b5503a2 0x3fc01a87610afa) (w 0x1afc0398093065a 0x1b943598bd70cbe 0x1c84381817d0632 0x1e8e1b8817908e6)) (q (w 0xe440f285b50a65 0x3fc36e895708de 0x14ec01a81c9038a 0x1c5435984f700da) (w 0x42a0f2c3710e02 0x10c039832d01a2 0x2f5c32f86b30db6 0xd43a186f70ef2))) (q (q (w 0x5f45188ae906e2 0xae40bc831903ca 0x2ba43d183190e62 0x50c364830b1462) (w 0x142e9862309b2 0x50e0c28c4e8217 0x42c19989bd0009 0x7961b88b988217)) (q (w 0xeea185c2c70215 0xdc424f80850a8e 0x1b262188b42865b 0x1cc606c80d30c69) (w 0x20ea3d1c4311859 0x65240ac10b03d6 0x2d0462183170afa 0x2c14e80350e2a)))))) (q (q (q (q (q (w 0x65640a830b0e2e 0x65438282bb0215 0xce401b41958616 0xd438a862310da) (w 0x65426c83330ba6 0x42c15d830b102a 0x1a3c4d2867e832b 0x2d0421184cd0afa)) (q (w 0xce65748a3109da 0xce440ac2c10f1d 0xce618580350216 0x189e31381b7158d) (w 0x21b43118335006d 0x174c5188c430aee 0x2d042768ae90666 0x15de19c84eb0972))) (q (q (w 0x2ba42bb84a50ef1 0xc2c01a81950672 0x227219cc10b0576 0xa428544a58a8e) (w 0x19940eb4577804e 0x2d541d186930096 0x15f401b84cd07b6 0x174c160862309b2)) (q (w 0x5fc085803783d6 0xd440a81950672 0xce40bf830b0216 0x12e08582bb032a) (w 0x1ac41b88a83076d 0x67c121849f010a 0x7e415b408580da 0xd2085c5c10b66)))) (q (q (q (w 0x2160368085037e 0x10ba0cac4b3170d 0x19fc5f686bd0eca 0x167c2b285630d5e) (w 0x12c3ae41d78b36 0x297416f875683f3 0x158c15c83530eea 0x277c49f89a50aca)) (q (w 0xc43c5857d03da 0x7e40258bf10fbe 0x174c02587db133e 0x1c443338243800a) (w 0x24740fb430b8096 0x1c9c33f822d0d7a 0x25342cf83e517f2 0x5b219cc57d134a))) (q (q (w 0x24c1458175032a 0x197c27e86df00e6 0xcac18c86b317ae 0x12c3c5818d04c2) (w 0x17b419c82750de6 0x13ec02587df0f42 0x136400285d3133e 0x6560fc830b0486)) (q (w 0x7e61dd80570761 0x1f72121c127056d 0x1e2a0cac04b032a 0x12c388804b05a6) (w 0x12c19d87da8517 0x50a169c19503d6 0xce6025830b8e76 0xc2e025830b0e21))))) (q (q (q (q (w 0x2e1451a826f1299 0x1ecc49f89a506fe 0xc94191857d13be 0x28ec0838b788677) (w 0x220c22685891826 0x220c5ee861b1466 0xdfc23d43539462 0x1104555444d8212)) (q (w 0xd4c518833a8967 0x1dea1a9cb1d03d6 0x2c740f5833b0576 0x75c50e8c488677) (w 0x24fc52e837f0aaa 0x1ecc4ef8817134a 0x12c1a9833b0afa 0x1f6a0ebcb1d03d6))) (q (q (w 0xb4c0ca81d70096 0x13f408541d78616 0x151c55e85110a32 0x1bcc04181568217) (w 0x25342cc82770842 0xcc4085855f0afa 0x13641b88547037a 0x75c01b804b0e76)) (q (w 0x11e44a64037832a 0x50a085c26f05f6 0xdc3ee41578e86 0x2e438840378096) (w 0xd2c01c40b98096 0xdc00280b9025e 0xa2c05cc04b0f16 0x4bc1668038832b)))) (q (q (q (w 0xdc3c580b9032a 0x274401b40b98096 0xd5437941958096 0x10145328187034e) (w 0x1d7419c8711006a 0x2e605c804b006e 0x2e605c82bb0329 0x6f63078995055d)) (q (w 0xaba0ebc1e70485 0xddc28b42438a1e 0xe4443f428b8392 0x11141ae8055170e) (w 0x2db2166c5b5088e 0x260c37982cd01fe 0x143ae87110c0a 0x2140d3819f0096))) (q (q (w 0x14ec1b88511068a 0x1b40ca81c909ee 0x1619c80b9006e 0x6f201bc62f0ced) (w 0x16ec2e1880507ea 0xc742eb89b508e2 0x1a32025c4d901fe 0x6044444085823e)) (q (w 0x65609584888173 0x4e20dec8a108b5 0x14fc29742cd81ba 0xc2e08f82b685a7) (w 0xce60f88bcd0545 0xcee3c380050f11 0xd2e0d181a50b89 0xd4e3b880310ee5))))))) (q (q (q (q (q (q (w 0xd5600280310d95 0xdde28982391775 0x1baa1bfca9306b9 0x167a202ca690062) (w 0x26b223cc57d04ea 0x143e30484fd8b62 0xd622aac5830c35 0x4e2092c12d024a)) (q (w 0x1842012c13d004a 0xc045fe45d78c46 0x199e25e83c88ccb 0x177451f80091682) (w 0x149233bc17f0cea 0x28ec09e80470092 0x1b7e44480208d7b 0x15ba3b2c00f0f11))) (q (q (w 0x26aa36bc6750dae 0x14e428a48158852 0x169c6148518902f 0xbf415482a5034e) (w 0xc400287be9033 0x16fc5d082a89043 0x157c0f289ef01a2 0xdc42fc85f70972)) (q (w 0x6840d28532904f 0x20ee39b85cd071a 0x21863b9800506a5 0x8941c186a90cdd) (w 0x21fe510894d0ab2 0x22260d281a112bd 0x1d2e38082cb0e95 0xaba1a5c4430695)))) (q (q (q (w 0xbcc17e872510d6 0x3032450c19f0346 0x6840d18321022e 0x1222461c7431096) (w 0x163c20c88df823e 0xd5436c849b071a 0x86c2bd88c30e9e 0x1d0c00c8015003a)) (q (w 0x22261c688889187 0x1b447bc9510d8d 0x67c00786cb1142 0xd543a785dd0e86) (w 0x1cdc00a801d0032 0x17ea488c7431112 0x244248ec4710972 0x5400e86cd1186))) (q (q (w 0x209c47b48c38032 0x3e437682a50b4e 0x6400a801d01a2 0x3e43a488f681f3) (w 0x3c36588a1093e 0xd543a785dd033e 0x1b3400a801d0032 0x1c0400a801d0032)) (q (w 0x140c48e40f98e96 0xe1c460474986c2 0x209e00c8015003a 0x228638082bd0e49) (w 0xc2c19082fd07a1 0x1afc0d181a10ba2 0x7400c8015058e 0xdb42b885169183))))) (q (q (q (q (w 0xf7247bc1a5033e 0x23dc1c388270892 0x244627083dc904f 0x209c24684890892) (w 0xe1c508482791ee 0x22046098942923b 0x1cb44418a330c36 0x6400a801d0d9a)) (q (w 0x1d3c41386c70642 0x126c36688c31182 0x68c0d0830b023e 0x6400a86d90ba2) (w 0xf72185c3df003a 0x126c48e830b1692 0x5436c811f0ba2 0x3e44508019003a))) (q (q (w 0x116a07cc7010e96 0x1a2c182430b887a 0x2442413c7410e97 0xb0c38048a189be) (w 0x43c24448c181f2 0x24462b085a09187 0xc840d081a31455 0x92401b8278923b)) (q (w 0x158417c85a10b32 0x2ca45508724806f 0x17d417984c510b2 0x1cb40cf81a30bee) (w 0x174424345f78e8e 0x124c59083871142 0x541aa86d90886 0xd2a450c019003a)))) (q (q (q (w 0x22841ee85e70ba2 0x1edc1aa86d91642 0xd2e00c801d002a 0x541aa88b30db1) (w 0x1332450c019003a 0x19ac554868f02fe 0x1cb443f8565146a 0x17942f188c10e8e)) (q (w 0x1484027886d12b2 0xf6c2be86150b46 0x23cc28e8c4c90ff 0xffc1c186a90d5a) (w 0x21fc39f88f707ba 0x16942f18521009e 0x1cb430a83db0b46 0x7400c83550e8e))) (q (q (w 0x22842be88c1002a 0x148c551852087bb 0x6bc42a89008a3b 0x22242bd80950dda) (w 0x1b1c2a186bf0db2 0x1d0c1aa883b0a76 0x6400a801d07ba 0x163c20c88c28d5b)) (q (w 0x222435687010936 0x1ccc1ee8743071a 0x86c1aa86d90696 0x6400e80150f6e) (w 0x67c0d18b008697 0xd9a356c0d107bb 0x130c26286750d46 0x9bc01685fb1472)))))) (q (q (q (q (q (w 0x21141a088f1048e 0x1d1c35686cd02fe 0x6400e80151182 0x1df41a5874f0ac2) (w 0x3440cf81a30e4a 0x1cdc2cb84768d5b 0x11c41b384930d46 0x12e426283610b52)) (q (w 0x1cb449d850b0a0e 0x6400e80150d96 0x124c55687368a17 0x17ec3a485a51026) (w 0x142c15088f112a2 0x37406c80d30d96 0xd2c3a785610d5a 0x34400c801d002a))) (q (q (w 0x12f4547450b9182 0x200c3f583c90b2f 0xf7c1fc8b6d086e 0x1b6c28b855f0af2) (w 0x2d7c03683710e6e 0x37406c80d30d96 0x6400a801d042a 0x1d1c39681a5033e)) (q (w 0x145a356c0d10e9e 0x1d3c0d28371112a 0x67c0d182af05e6 0x130c39788f48e03) (w 0xabc17987010e66 0x142c39f86ad0e4a 0x67c0d180d11182 0x142e1a5874f034a)))) (q (q (q (w 0x16941b0870b0be9 0x67c261845b08be 0x3fc38046ad834a 0xd2c3a786ad0d96) (w 0x142c00c801d002a 0x169c2f882a48d5b 0x108c13285f68e03 0xbbc4a185990b36)) (q (w 0x2ca40a384bd0e02 0x145c2af857907be 0x12941b886db0d7e 0x6940cf821500da) (w 0x142c1a5874f0e5a 0x7400a86ad0dda 0x108c27341a58032 0x117c21d802f115e))) (q (q (w 0x159c3a388d508b6 0x69439984c311da 0x142c39f86ad0dda 0x1d3c00c801d002a) (w 0x130c47641a58696 0x1b2c07f83dc8bef 0x7400a8095001e 0x94433b43dd8032)) (q (w 0xcfc55a82f705fe 0x1b340bf8273131a 0x1afc371872507ba 0x230427d87470e5a) (w 0x1d3c28581a50ac2 0x7400a87b70696 0xc8416c43dd8032 0x1b6415d8b4b0dda))))) (q (q (q (q (w 0x15dc4ae8b81020e 0x4e409f8105008a 0x1cb40d081a302fe 0x142c0d285611182) (w 0x7400a834b0e9e 0x6961ee81eb0032 0x69439482c107b9 0x6dc4948936834b)) (q (w 0xf7616281a48697 0x142e17e82bf0e49 0x142c4c682c90e41 0x740d2874f0d9a) (w 0x82285c019002a 0x98413b82010106 0x67c00c8015003a 0x5fc285419f8342))) (q (q (w 0x5400e83dd0d9a 0x15240cf42018032 0x18e40d282730e42 0x6400a801d0d9a) (w 0x16ec53a419f87ba 0x2cc437808d0136 0x10840328187016a 0x34409e849d0042)) (q (w 0x30443658c4709da 0xa2448e87370062 0xb2408286ed0d7e 0x67c19082b7057e) (w 0x1b340bf82010b96 0x68c00e821507ba 0x86c0d08019002a 0x23040d287470e5a)))) (q (q (q (w 0x10fc55640158e76 0x37406984c90c62 0x4ea00cc6b701b2 0xcac15b419f808e) (w 0x22320d0c5d10256 0x126c24641a38256 0x5fc24d8b3a834b 0xf64095848d170e)) (q (w 0xd741e683d306b6 0x1232100c5d1002a 0x541ae835b0926 0x4ac24c848c842b) (w 0x172400a835d06b6 0x1b6c2bd8b9e8437 0xd6c1af886d0c36 0xcfc13986bf002a))) (q (q (w 0x25341fd86da87bb 0x1bb411782931362 0x88c1378317114a 0x108c25c88590d5e) (w 0x13b427589c90d9e 0x8543658a851326 0xc8c0958b870c46 0xd3c35c83dd064a)) (q (w 0x541e683d307b2 0x174410d82010666 0xd6c2e8848c8403 0x126c08c801506ba) (w 0x35406d8630842b 0x14bc12c858e81ab 0x19c58f40db8a66 0x7cc147828d09d2)))))))) (q (q (q (q (q (q (w 0x86e0d78b93115a 0x27841eec2b90dd9 0xf4c1e683d90402 0x4ac52944e9802a) (w 0x86c06e86cb0a17 0x1b741a786b909d2 0x36c29d86c7042a 0x541ad83d30ba2)) (q (w 0x77c35f81d106be 0xeac1d78a6a8437 0x13a4095848c89d3 0x1afc0d789830042) (w 0xf6410089e106ba 0x2a6410a86dd079a 0x86c29b858f04ba 0x174406d853b0d8e))) (q (q (w 0xd7c00a835b07a6 0xf6410089e10582 0xf7400a83d3079a 0xf641e9820113c2) (w 0x278210ac015079a 0xf341e982010572 0x147210dc01507b2 0x167a1eec8f30d52)) (q (w 0x1afc33589a304d6 0x180c160868f0d2e 0x8044f0834f0d72 0x541e683d907a6) (w 0xb9c49985e30afa 0x2e1c1ed89330496 0x541e683d307b2 0x1c62100c2150db6)))) (q (q (q (w 0x161448082a50456 0x186c44185e508b6 0x1ae406e8619101a 0x155410d86ed069e) (w 0xf341e98b871102 0x856100801507b2 0xd741ad811f0349 0xf6410a8b3b002a)) (q (w 0x174400a83cd07a6 0x21b428586da834b 0x69610081a50d96 0x85636584b515f1) (w 0x1b8c49d80d112a5 0x8543638561035e 0xd741ac800f0d96 0xf341e981a514d2))) (q (q (w 0x1fca10ac01507b2 0x2364367421b8a8a 0x101436e843901ba 0x29a424e84a10d96) (w 0xf341e98b87034a 0x2832173c01507b2 0x1b3c10d86c7035e 0xd641af86cb080a)) (q (w 0xf341e98b87034a 0x2e4a25ac01507b2 0x86c363856111de 0x3441e6835f0bda) (w 0xd7423484b908da 0xb9c25a801506b2 0x13a426c86ce89d3 0xd6417384b508d2))))) (q (q (q (q (w 0x852173c01506ba 0x1b2c1aa86cf093e 0x29a417387b7001e 0xf641e683d3034a) (w 0x15843714215802a 0x1b2c1ae8bd2896b 0xf4c0d28a69001e 0x13a600a83d9079a)) (q (w 0x29a41aa81470d9d 0xf641e683d3034a 0xbf43284603802a 0x159c28b81a70552) (w 0x14ec36d86030abe 0x34425a8a4f0fe6 0x1b3c1a786b906be 0x13a425c835906aa))) (q (q (w 0x69453482e70f6e 0x541ec83cd07a6 0x15840d7893a8c07 0x12e43018af90d8e) (w 0xd54367835d09d2 0x694534800f0d96 0x541ec83cd07a6 0x1b6a274c2e70f6e)) (q (w 0x234c29d866f052a 0x36406986690fe6 0xa9c2d185a5149e 0x23bc2fa893b168e) (w 0xd3c35c835f0972 0x2ca410a86dd06b2 0x69453483550d9e 0x541ec83cd07a6)))) (q (q (q (w 0x2812301c2e70f6e 0xf9c06985a90cd2 0x2fa425a893b0a0e 0xd743018b6d0d8e) (w 0x3c36583550d9e 0xb9c3db81a514d2 0xf4c1ec82150dba 0x82301c015079a)) (q (w 0x66c11a8abb11fe 0x12e41d583af0af2 0x293c5b6889d0a2e 0xd641af81a7035e) (w 0x1b2c5c3835506ba 0xf4c0d28a69001e 0x1edc00a83d9079a 0x13a410a86dd05ce))) (q (q (w 0xeac1d788fe8ca3 0x1fcc0e582390462 0x157c2b08a4f0a2e 0x19444c186030042) (w 0x7ac14e835906be 0x69453483550d9e 0x85436e82e70f6e 0xf341e983d909d2)) (q (w 0x8c447f4239802a 0x180e59785170116 0x15e40cd823511fd 0x1fcc1d583af0c06) (w 0x2d6c25a8021149e 0x13a411c80d108ce 0x1b3c36582150dba 0xb9c3db8355001e)))))) (q (q (q (q (w 0xd641af81eb170e 0xf640d28a6906ba 0xa7400a83cd07a6 0x5f45ab83b4842b) (w 0x9e211cc021086a 0x92433586790cee 0x10842cc85a10e56 0x8e40508083076a)) (q (w 0xd6c1ac834f0d72 0x15845948b870d7e 0x69453483550d9e 0x541ec83cd07a6) (w 0x1af40838b808473 0xb9e279813f0272 0x22c3d6861f0699 0x24c41438315016a))) (q (q (w 0xb9c0bc817f13c2 0xd2c5c3834f0142 0x1afc11c85430db6 0xd543678561042a) (w 0xf341e981a514d2 0x8e63db801507b2 0x296c5c080d305cd 0x13cc51286bd0c4e)) (q (w 0x1084214880f0db6 0x84041835b06b2 0xd5436785611646 0xf641a781a514d2) (w 0x1afc00a83cd07a6 0x2bea173c4ed042a 0xd2e1778301036a 0x13942d580370545)))) (q (q (w 0xd2c2b0893b0a0e 0x1c040988476869f 0x15844a885fb0b4a 0x8e6210823889d3) (w 0xd3c27480370542 0x20c173817f0696 0xd543678b230042 0x127c3db8b870dba)) (w 0x69453486b9093a 0x541e683d307b2 0xa8622882150d7e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(4,53332488495129),(5,548888),(6,1071984270167023791),(7,8120885333),(10,163),(11,119860593524869),(12,8214613602077204696530230297436181),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,17593863946245),(24,16979255381),(26,1139537711398584407),(27,20771337619645366404684021990737379344),(28,9335092931777203462169),(30,7342691439533838475398),(37,9482766001496934490293),(42,9076843046387410083975),(45,8191250689517230932103),(47,1121518367436087431),(48,9187550532977523703905),(49,7305698876042572267655),(54,127008962683044),(55,9076843046387410583687),(60,936832844864536709),(66,127008023134361),(74,8412530502476195242009),(79,932333093527847048),(82,436871705521168396),(87,7674638247921714298889),(91,14905446628855973748768),(92,436884902009708561),(93,9150521906049252991096),(94,549493036112060435),(106,14942245541958624911366),(109,9076843046387410649286),(112,5192923322692747408753945948192913),(113,990909030104408212),(119,7859128219301800099880),(124,12886237208),(128,7859209291242790887558),(133,463906499304243245),(135,84122774044758),(138,972861642084778119),(141,9297848146915528573052),(146,968382232652865668),(154,9335169515514951745656),(161,139102516428953),(163,8389492828),(167,999887088206897294),(168,1777731),(170,77380587498685011130130452),(171,1139537163857371238),(174,990912325283381388),(179,62870046276205269243494536),(187,122058341245070),(193,1819512527936544817),(202,122060287959238),(203,9076843046387410387110),(204,224307217989731),(205,16913375373),(206,436884902009765913),(207,175654130839355399),(208,118210453455014),(209,8191322737215798509713),(210,118207298977924),(220,10773348923201055662084),(221,10773348927599370608644),(222,414377898989232148),(229,810742502202318980),(230,5132066198220934963634023593050280),(231,1026919682362613892),(235,1108012514678292615),(236,8191286722713437462673),(237,1044949476047913029),(242,1031445275242340500),(244,1035923583082487942),(246,59380540940329),(252,1044953874766004359),(254,115458788458643),(255,17614360195767043919009538290217033746),(256,968354193227153471),(258,139100905013300),(259,563017030140862524),(261,1135033011521355909),(262,4612122914324513988628),(263,499771),(264,1806001728584532012),(266,657599221733957673),(268,15503335559),(269,9298280535366078922948),(271,8560257638483614703761),(272,102266259734690),(284,337584369337780183194411292391920996917268),(289,71637304308265030409142420),(298,515041091128496350622567727240),(299,981899629007347752),(303,1071953480082833553),(305,35737282355232),(307,1031441426750316692),(310,292766964148019217),(317,869296994543542434),(320,722987208006830026910370938884),(325,8707894651364685815941),(328,4612176961917619044372),(330,56631425884201),(331,1117010915222388856),(335,98967322140813),(336,65592084684668254731149365),(358,382835107532316694),(360,436896998315204629),(361,9187586565073077551302),(362,138549807210581),(363,1024110),(364,4612122903329531928601),(368,7181180969),(369,8187682863),(371,24261129092814348108394221123922034713),(372,75566386968450975256559766),(374,1108009767241474203),(375,68727664451629),(376,619039843447665090482360778939),(387,454917444139106381),(389,50583239294995),(390,7969952820925654245509),(392,139100905914530),(394,106115557081250),(395,1819512527936462880),(406,1031441426616230041),(407,12819202210),(412,17614360195765532466564594627235840004),(413,9335016377178527531072),(417,1126006022332702901),(418,1139538264443338957),(419,885524789128048197636),(421,68726255165485),(425,1139528367697461300),(426,9334710100518767632471),(427,292756517445337105),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(433,4538191810746502094868),(435,1459212463857246212),(436,1459221259950268420),(439,972890232742617221),(443,71335183677961894102368397),(444,1026937276964839556),(447,574469468008138494219075600518),(448,1468229559387799623),(449,1468220762757849094),(450,1468229558850871302),(459,70126184012817578937352326),(460,6107619350),(462,9445872513898733486160),(465,401455),(479,10847144908894574551076),(482,122105418783589787022729236),(483,454899300049461268),(484,15053020595190753755202),(486,923326993851793540),(488,35738289143849),(489,932334193106534532),(491,67627347927078),(492,986377388634980484),(493,843814),(494,2231327530823468069538875275051074),(497,3689691126247949647876),(502,1076480171736342663),(507,7969930302377627287687),(509,127005539819670),(512,274855635860936928313903366196),(514,9335034403677772824780),(515,495443793135919174),(516,968383332164452484),(517,125908847091925),(530,53331615809553),(533,436899746557460497),(550,56630687506439),(551,981902380739747986),(572,56630217875473),(580,999917878962077846),(583,118211795656837),(593,122105418783587037639680032),(594,1031448573777354916),(595,68726725025851),(596,8389255239),(599,8560320698775009263749),(601,5838675987),(602,563005482315620372),(613,22542538678277),(614,21341462592),(628,37782658497106207526101017),(632,391835709717291015),(634,1121518367436087446),(636,15436906723),(638,1130522268155822230),(639,4501496501875354517541),(640,3726688205987186515988),(645,15503909077),(647,633901773380059439514267467926),(654,12027772588649064611918),(655,19647000139804861551255560),(661,17249042681),(662,999903581149773966),(666,1071984270166909094),(670,1040457421158686884),(672,9335043388883439091857),(678,436884902143926289),(681,26391030702085),(682,647230),(683,138550612819992),(684,7248404551),(685,15053106172381041803296),(686,391835709247488007),(693,68726255394893),(694,563017030409134125),(695,13429788191944442740780),(699,59380405968901),(700,138554371571884),(704,103366241058964),(710,16040902862),(711,16040706222),(715,68726725288027),(718,563003285440045081),(731,9113637413006729183379),(734,7674638260566366494760),(747,9335169523761758601404),(757,138555311210682),(759,32038895677780574549164076),(763,563009333559468052),(765,68726725247036),(766,563009333223759925),(768,136903425425472),(786,1751936540138848260),(787,3726683684792017559557),(788,1769950938648330244),(789,140754200355029),(790,14831853600),(791,1751958533056086060),(792,1823994134176776196),(793,3318039),(794,1842008532686258180),(795,7748447747163028619411),(796,436884902143983641),(797,3318025),(798,292763115857453076),(799,307042076661112990063823175724),(800,127008022667411),(801,25389877416323669033009156),(802,3350805),(803,5704802357),(805,68723436593188),(806,959375034605666356),(807,9445872502353861918882),(809,127558852329559),(810,69823325080296518278488088),(812,3252517),(813,20771662150581448055390039675198980142),(814,3350821),(815,8117526762517664243845),(817,3252519),(818,562979093835259945),(819,1010196854899879905402200621122),(820,391858250309730311),(821,1769972931565568044),(822,1787960941393371154),(823,1783483730447679532),(824,136900472274968),(825,1819512527466643500),(826,1842030525603495980),(827,2535563673063673692250036876181529),(829,3350833),(830,14352044320389790793794),(831,14499618272979467206722),(832,14794766178158820032578),(834,55531914371117),(837,3350845),(838,1040449725516685462),(844,319781964573900807),(845,32040297760950510600962124),(846,3252549),(847,9445872504003733717197),(848,3318085),(850,3187015),(852,3252551),(853,3318087),(855,14942340130748496445506),(856,125908376821907),(857,990909028627644563),(858,3318097),(859,3318109),(860,80273342496875),(861,262472305868950137102397882384),(862,3800484196624749502471),(863,756685010740740136),(864,120960574849177),(865,490917101146767368),(866,8255234118),(867,1026900988382969956),(868,8560329700476303057032),(869,954843394345042004),(870,864771401797632064),(871,1134987379439861884),(873,119307280056404),(875,307042076882518952194490089516),(876,963850593599782998),(878,684627416702812184),(879,361522017745159089563961204768),(881,486444288650321940),(885,981901280825409620),(886,810728206269186100),(892,8043721765227246788741),(895,88859811116179601865359365),(900,9224493560170953719986),(911,139102651064468),(913,68726255427661),(915,307042076661112988414421516332),(920,15089733919008555704326),(922,55531042119757),(924,68725181653069),(926,9076770979995400183955),(928,123314344747336099095494722),(930,463926291520200745),(932,534854477731978009061391564837),(933,15089995133836673368108),(934,140754468642997),(939,30528476340580330452099078),(946,963875881494421568),(951,92368640942129),(961,127003660525703),(962,7859069662060277170216),(969,626467786025566774630070681732),(973,2150098844208105591415721020260358),(975,1117012568181407864),(977,932341890627543176),(979,123615875086324775648419849),(981,1044962122311188646),(982,106115691282594),(983,37480611406061045989883948),(984,238713322386694149),(985,56631627538511),(987,1116972980930379896),(989,10268442688),(995,122060220833945),(1002,1116998271979683893),(1008,1139532215585603648),(1017,9298203974172413624516),(1021,9150454357554480742416),(1023,92914571714612),(1026,1139548160517644476),(1027,1024062),(1028,30830043577577798159613956),(1029,92362466721816),(1030,679998),(1032,382838957635182617),(1034,60479918317645),(1035,9187519006130528878756),(1036,70126147029208501911461908),(1037,7674638263316085088398),(1038,1130524467246309524),(1039,7859069664260307075112),(1040,139096341872727),(1041,136899398729752),(1042,77380587498732848208527522),(1043,168797668231353642107220548742852884512812),(1044,977380083239649332),(1045,68725651243059),(1046,119307280253012),(1047,119305065365528),(1048,977380085454241844),(1049,1049444273005002792),(1050,977386682524008512),(1051,1062975421309026473),(1052,136901277679640),(1054,8338793068526037368872),(1055,9076843046387410722982),(1056,1040450275608510614),(1057,901203),(1059,990910679573217485),(1060,3910998008641085620268),(1061,8389509182),(1062,122060287959175),(1063,981897982156111924),(1064,70126220933327874010955926),(1065,990910679573176468),(1066,901171),(1067,6912868400),(1068,262470492037476332793191841836),(1069,7969952794534355320968),(1070,2048766033420227578026672261546020),(1071,1153060609606779061),(1072,1139528365549494324),(1073,869296994543485073),(1074,60480387653669),(1075,972894627769270408),(1076,65288635776189726359978036),(1077,84122639433780),(1078,843838),(1079,1139529467276443796),(1080,454896551270359060),(1081,549499082285498428),(1082,1108004270019068039),(1083,1071984270166769830),(1084,1071984270166769833),(1085,9297843613625530097688),(1086,9076770979995400429718),(1088,745534),(1090,563000534983155732),(1091,46733808001044),(1093,118761551667348),(1094,8191129076934129139857),(1095,8389361724),(1096,8560320693277451485382),(1097,8389492796),(1099,454896551270432809),(1100,529895767284616584394173456520),(1101,7896102784337878106254),(1102,1044961022799683748),(1103,1067408640581115924),(1105,999471),(1106,1819512527936520224),(1107,7305658333200229924999),(1108,2150190453584585897409895756611588),(1109,8043699247229109936261),(1110,454892702644117542),(1111,32040223973969267557703684),(1112,68726255222820),(1113,16980336855),(1114,1116976830026424440),(1115,1126035161941188755),(1116,8744783632612264771732),(1117,563005485268770884),(1118,3763487110841554223108),(1119,8043748802220791185540),(1122,1745043),(1123,486444289657053225),(1124,562985691106377760),(1125,562985691106320416),(1126,68727664549933),(1127,6509821969),(1128,436871705521209361),(1129,1787965337157812228),(1131,8191138089631076319382),(1132,563003285440184340),(1133,14295416979),(1134,4612122914324849532953),(1135,999917878962077849),(1136,563017029805252677),(1137,990895284665188492),(1138,414377898519330841),(1139,1040437078246555688),(1140,7674566190327542120583),(1141,475423382946137693177195593753),(1144,563009333827764284),(1145,14610298737421724516418),(1148,77380587498732848476881044),(1149,454899300049428518),(1150,382843355278901268),(1152,382835108740366361),(1153,8117414157133347430533),(1154,972861642219069461),(1155,9335097462319832473764),(1156,1026919682362613909),(1157,138555176222784),(1158,414379000178581529),(1159,4612122915425703338009),(1160,68726255386672),(1161,68727664844892),(1162,8389435484),(1163,77380587534779238151618708),(1164,136903559659584),(1165,121509256011858),(1168,130300517253180),(1169,6510207008),(1170,66498890031566697129222185),(1171,15905701936),(1173,126455917699124),(1174,60480052420678),(1177,999527),(1178,1121523316177813670),(1179,454892702778163205),(1180,118761685827731),(1181,563009333827960868),(1182,56631425687559),(1183,60480052568102),(1184,16040648878),(1186,463893304023654407),(1187,1108007568553975958),(1188,8560320698774741164228),(1189,6913015878),(1190,7248601136),(1191,37782953658532082238308398),(1192,68727664844860),(1194,1126004373065261234),(1196,56631426015279),(1197,126458065182804),(1198,59380137992209),(1200,8117540287062857785477),(1202,8560329700476370092167),(1203,8117414159882596286597),(1204,56631627399206),(1206,864788446912512165),(1207,684626311486185496),(1208,1071978770998018193),(1209,954842291477291049),(1210,864770297587703849),(1211,77380587570812985120686244),(1213,114906213392425),(1214,756688860172288040),(1215,2515281263158676100723159224303636),(1217,22542404493329),(1219,553998283530739753),(1220,563005482785480745),(1221,127008492937429),(1222,35738154770464),(1224,8191286718314249896081),(1225,53332018831392),(1228,382843355748802580),(1229,91812442480676),(1230,91820294275113),(1233,15053020599039849799746),(1234,901211),(1235,15053038618386631368770),(1236,32040297760945562395926534),(1239,843875),(1241,37480611392548597437677612),(1243,238718270792957957),(1244,120960709206164),(1245,14429888659),(1247,3173137230899041058820),(1248,88859811093664354722439204),(1249,1139527816599248960),(1250,15053020599039849676832),(1251,53332421550148),(1252,53332421550112),(1253,59378997141545),(1254,855786744276238478),(1255,120960709206197),(1257,1139529467276443853),(1258,4501460462632102674469),(1259,1117015317564457080),(1260,307041169708493863709275947074),(1261,10805051408),(1262,117658549403664),(1263,6913040454),(1265,1139531664621158480),(1266,29139474219027),(1267,67405289081771745413832844),(1268,936845490254913669),(1269,436899745752408125),(1270,15089616805076205092868),(1274,8388993063),(1275,6494033124651959435400),(1276,68726725288021),(1277,68726255534148),(1278,16913301571),(1279,8389435452),(1280,68726255525973),(1281,9298185950425772728384),(1282,3099395315889445421062),(1283,76473782489603824013279380),(1284,37782916774043436552929324),(1285,1071983716719779985),(1287,66800715545551981398753420),(1288,972895730905170070),(1289,563000535318634528),(1290,47833453633555),(1291,68725651243067),(1292,67077591769147),(1293,68725651284027),(1295,382828510462550021),(1296,59380540940324),(1299,55531578957860),(1300,11732678730511248998446),(1301,1108003718585270438),(1302,118210252128422),(1303,1135026966690889852),(1304,107),(1305,532539),(1306,32946955232168386186657838),(1307,32040297616812779986280454),(1308,68726724984891),(1309,56631627014151),(1311,67076719501344),(1312,7248404528),(1313,68723839295520),(1314,108312969494662),(1315,67074571862063),(1316,262474421489161483201370275844),(1317,507951),(1318,414377896640176147),(1319,1026940575633997924),(1320,454889953395154949),(1321,127008023158934),(1322,90712930852872),(1323,990909030104334517),(1325,25390246427772384673071110),(1326,7382483003),(1327,981897982156013608),(1328,1139515171947372722),(1329,1139531116745236676),(1331,995413179688255574),(1332,981902380337037398),(1334,118761685926023),(1335,1139547059999326328),(1336,7231862348606625349765),(1339,7674638256168252850309),(1340,9187509991782569017477),(1341,972894631594852533),(1343,1121517267924459668),(1344,1004420928095387712),(1346,68725986992160),(1347,17614360282430403414693029087583477799),(1348,486444291670548557),(1349,105561505751093),(1350,70126147096801536703266948),(1352,1108004270019068111),(1353,1044953874766020741),(1354,70126110225840185393381574),(1355,7969952822025031950483),(1357,8389451838),(1358,16040730798),(1359,125356473090088),(1361,1468220762757849127),(1362,1643868844672458756),(1363,7933050320628762165380),(1364,463924644199129120),(1367,563017030878896181),(1368,7248289839),(1369,1024103),(1370,68726859538480),(1371,127008090284179),(1372,7785255666367503343748),(1373,53332488167441),(1375,9335178527112722612397),(1376,60477233561645),(1377,990912328840544404),(1378,1121526065091354820),(1380,9076770979996407218326),(1381,815243901531111464),(1382,1121527164602982497),(1383,887268506998317097),(1384,999503),(1385,53332421533776),(1386,391859901389250585),(1387,5369094183),(1388,680015),(1389,563005483121025065),(1390,887308094182588581),(1391,990910679573217413),(1392,10847149439983603220486),(1393,120960776315013),(1394,1153060607593250926),(1395,11658900736126696767535),(1396,712771),(1397,1071984270166999255),(1398,1071984270167023831),(1399,1139540462862303342),(1400,3136216737647807332357),(1401,7969714099905612644485),(1402,8523368657784919343254),(1403,55529833930793),(1404,1031443076219551892),(1405,67623992074276),(1407,307042378892567893171361120322),(1409,8560329700476840345736),(1410,14647165178680061501444),(1411,9076770979996205965462),(1412,138001461330070),(1413,972861642219094161),(1414,1153058409308528856),(1415,140754200355032),(1416,972894631594926228),(1417,851279296895164548),(1418,262462935697620342260434788358),(1419,999917878962151559),(1420,16040845486),(1421,9076798001593970114695),(1422,843843),(1424,139102651064525),(1425,6509764625),(1426,74357129229057803783684231),(1428,68726724976693),(1429,1153060607593439420),(1430,118761685901447),(1432,1031445275242569881),(1433,990910679572709523),(1434,1022438075987951764),(1435,1031443076219043987),(1436,14905446628856040955950),(1437,981897982155882520),(1438,7969930297429825101957),(1439,60478508769321),(1440,6510190624),(1442,8228220748206714683528),(1444,1108005919353659542),(1445,968378385436033174),(1446,32989308690452),(1447,35738288988192),(1449,14832083004),(1452,7859123705255805616180),(1453,436871705521192977),(1454,77380587633862829074251948),(1455,125908511531156),(1456,1044961021927252132),(1457,1819522976048488501),(1458,1139548151188299793),(1459,68725651284021),(1460,563003285574426644),(1461,1116976830227726456),(1462,1031445275242807444),(1463,15906668685),(1464,1139532216055480416),(1465,1130524467044843668),(1466,9150544409203177455736),(1469,12839492372788973043793),(1470,544757697290703325330637111380),(1471,8412679160296561352741),(1472,19948751844240868136501252),(1473,2028404386586195586886435954900998),(1474,32038674249289998237229062),(1475,119860593524832),(1476,1153060608063275196),(1477,1139532215585275928),(1478,9076798002144061571219),(1479,122060287959187),(1480,9335178530961013194914),(1481,454892702778335252),(1482,810731502253547541),(1485,120960574496901),(1486,1022421581635739802),(1489,3726656680787848798233),(1491,292763115857379348),(1492,3726656680787848798228),(1493,382835107062530056),(1494,108308070047764),(1495,6912925718),(1496,1112516666678870180),(1497,7969930302377627345032),(1498,13355507813),(1500,60479649480721),(1501,71335183677961894102401192),(1502,1328598175166021636),(1503,549493036447842323),(1504,121502545084448),(1505,15089914069593136472110),(1506,563000534983155748),(1507,56631627382820),(1508,68727664918605),(1509,262473513614020486333089488900),(1510,2150190453584401461496005454520324),(1511,4612122903328927907865),(1512,68726725238869),(1514,626473226154834526316784681105),(1515,139103590523025),(1516,563003285440045109),(1517,65894242622850078675615876),(1519,2535576054278599099717986134999084),(1520,90713736257556),(1521,17614238553303206038001818550547980308),(1522,6198795139782940868648),(1523,8188125263),(1524,68726255288356),(1525,6494042131851214160008),(1526,1819512527936544812),(1527,84122639843424),(1529,382843355748802585),(1530,7382507579),(1531,130857387729111),(1532,5839134799),(1533,66498779121451115710955668),(1535,999887088273965119),(1536,1139548160517701825),(1538,139103590605013),(1539,391830761445163027),(1540,60480052314174),(1541,1819512527936528437),(1543,815235105438089240),(1546,2535563671855448907461402672087084),(1547,8187789359),(1548,843867),(1549,436884899660726280),(1550,126454038741016),(1551,7248150575),(1552,8188166191),(1553,126454038765592),(1554,37480611406061045989883941),(1555,71335183677961894102442152),(1557,9335047913926496157736),(1559,722987208486467894123423760388),(1560,139102718173331),(1561,6107619398),(1562,515041393876433066745964642444),(1563,136354877882488),(1565,37480611406062145702838309),(1566,1116985623434682453),(1567,136350784225344),(1569,53332153065504),(1571,6510092305),(1577,843827),(1578,136902083084312),(1579,16710631448),(1584,1044961022799421573),(1586,127008962322565),(1589,1044962122512343215),(1590,136904633532440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2652720 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8401b80830471 0x1afc35c8b871646 0xf341e9834b042a 0x13a417e801507b2) (w 0x29a45c385d305ce 0xf641e683d3034a 0x20c21a4037802a 0x1b1a11cc3b1076e)) (q (w 0x3d436e8547006e 0x15243db83550d9e 0x29a41ad83590472 0xf341e983d9034a) (w 0x114410a86bf002a 0xd741ac846d01a2 0x151c3f94037802a 0xa843db8a4f06aa))) (q (q (w 0xd641af8037093a 0xf4c1ec81a514d2 0x85435f8015079a 0x293c10d8c3c806f) (w 0x1afc1ac86b906be 0x101453486cb042a 0xf341ec81a5006e 0x2e1a10ac01507a6)) (q (w 0x1b2c10a856113f2 0x69401b84050d9e 0x541e983cd07b2 0x85625c8a56806f) (w 0x1b2c1ae835914f5 0x243664239801e 0x127c5c386dd0572 0x541e683d307b2)))) (q (q (q (w 0x1bb411c80370dda 0x29a400786cb006e 0xf641e683d3034a 0xafc3cf4239802a) (w 0xf341e983d90472 0x8e601b86ed002a 0x1bb2150c49d08d1 0x1b2a173c037057e)) (q (w 0xb9c3db800f042a 0x29a41ae83590472 0xf341e983d9034a 0xde01b86ed002a) (w 0xed20d2c9490fe5 0xfc40e582158066 0x8e63f985110476 0x23a2173c58305ad))) (q (q (w 0xe2454a434f80e6 0x20ac44b43558a7e 0xfc28681ce86bf 0x2b7c1b881ce87b3) (w 0x2424238440588d2 0x25821ecc3d90a8a 0xdc4546403f807e 0x73c20283d909d3)) (q (w 0x13a457c403f807e 0x10165a2848887b3 0x17342978419090d 0x105420c848889d3) (w 0x135c26880168a1b 0x8bc11483408a93 0x19462238a968c07 0x1a5e1c880730769))))) (q (q (q (q (w 0x1452356c4f7102d 0xdc42a28af90b7e 0x94c45346b9893a 0x94e049889b1132) (w 0x1b1e11382250551 0x5a365c5451121 0xdfa366c8bf070e 0x13a4208805d0196)) (q (w 0x13dc49a80db0a1a 0xe3424c85c9159a 0xf2c208835486ff 0x13b2169c2d301b6) (w 0x3c4579435582fe 0x47408986ec89d3 0x10c45d980788227 0x1c940a1411d80fa))) (q (q (w 0x1a9c60c867e8d9f 0xdec43e82b68cff 0x1b6e291852103a2 0xcfc19085c9135e) (w 0x1e041a982730932 0xd4c09587791256 0xb4a380c78108a2 0xe34420837f0b7e)) (q (w 0x1c9409587010a7e 0x11441a984990b92 0x2aa41ee437f8f02 0xb243a843dd9326) (w 0x20e21bfc37f0e03 0x1daa1bfc37f02fe 0xdfe3ba837f058a 0x2b94385c2f31319)))) (q (q (q (w 0xdfc3b8878109b2 0xc34373471982fe 0xd54623837b0842 0x4843b9803708f6) (w 0x1ca6082812b024e 0x441b9807b072d 0x1cb62ed89328e57 0x24c1dc81871135)) (q (w 0x1b9c39586ed00e6 0x1c141aa8c470842 0x1b34246472b8eea 0x110c590894709be) (w 0x1cb445b872a8e5f 0x1754397861b0642 0x13e43ba87290e32 0x20a43b887810e4a))) (q (q (w 0x172c38285d306fe 0x1de43a8876b1256 0x16fc26c82a08bab 0x17542a28371039a) (w 0x172c1bf87710f02 0x1c66095872e8bab 0x1c942ea80390ee6 0x172c38285d31052)) (q (w 0x172e3c0837f0ee2 0x1e041bf86cf0ee1 0xdfe16482c50b96 0xb5a0f6c56103d9) (w 0x89451045cb8af6 0xc52112c565129a 0x277c3bc45d59416 0x1dfa367c37b071a)))))) (q (q (q (q (q (w 0x19fc28e4729858a 0x1cb63ff87508e57 0x1712397c14b02b5 0x30c063848b0962) (w 0x11be076846e818f 0x1242258c4d708d1 0x11c2399c12b0ba2 0x126c46f43a5874a)) (q (w 0x1dd239bc17d0e0a 0x1cfe25c842109ce 0x172424a8443090d 0xf5420684dd090f) (w 0x15f4604474387de 0x15542c28a348e8f 0xfcc1da474f8a0a 0x137c270884e8efb))) (q (q (w 0x1ffe09186ec8fd7 0x22ba401c4370e65 0x814307480f805a 0x205e39f85e71027) (w 0x130425d892b15fd 0x1b9c3ba873709de 0x103c208843117ee 0x1db442786cd07fe)) (q (w 0x1dc421084fb0e4a 0x1dfc430873f0816 0x204a277c5ed06fe 0x205c27783450b72) (w 0x2fdc49548138e7e 0x22cc43048178af6 0x20ae2f6837f0efe 0x13be40983f109de)))) (q (q (q (w 0x1cdc4c989c915fd 0x13ec3b6842d0fd6 0xdfc3bf8861102e 0x4a452248138bda) (w 0x124428885130246 0x183c2d885b90b76 0x414032813c9077 0x1eb413081750166)) (q (w 0x20ec2af85730b36 0x1fac0c6809b0632 0xdfc3bf88610e4a 0x87c38288170bda) (w 0x1dd41ff88130dce 0x218420587710ed6 0x13bc2f6837f0efe 0x48c0948200908b))) (q (q (w 0x9840ba861b14ee 0x157c2b9859b0f5a 0xc643f5809b1076 0x204c373884502f2) (w 0x213c36683ff102e 0x1dc43ba84ef0e4a 0xdfc3bf88610816 0x3002100c76b0bda)) (q (w 0x20ee2b883450b72 0x1dac41d882b0401 0xec2415c4d30403 0x124c59083710d9a) (w 0x211609180369077 0x5240a785c1019d 0xdc54687930246 0xea403d808300e6))))) (q (q (q (q (w 0x1164407845a819f 0x10a421185a50bc6 0x1dec40b84e70c2a 0x20ec3b884b909f6) (w 0xdfc3bf872510c2 0x804277882b0bda 0x4ac36d414f8eea 0x186c2d183210ba2)) (q (w 0xdfc3bf88611266 0x46458542018bda 0x14ec10087788753 0x218440b814f0403) (w 0x13be2f6837f0efe 0x145c407c5c10341 0x264049829f03d2 0x1b9c0c680b3016a))) (q (q (w 0x166413082750abe 0x1852415c7510b3e 0x19fc28e887d8b46 0xebc41584290846) (w 0x205c27783ab074e 0x14ec2a387790eea 0x1dec3b6876b029e 0xdfc3bf886108e6)) (q (w 0x21f41ee414f8bda 0x76c22c43a79392 0x193c0c384b9019e 0x107440988030dce) (w 0x9641ff84e10822 0x14ec29980db068a 0x17341c68bf709ee 0x1db431183a70ef2)))) (q (q (q (w 0xccc23987250ef6 0x53c24d870502fe 0x21843ba84930ee2 0x205c2f6837f0efe) (w 0x17b41bf877f10c2 0x1dfc40b8860819f 0x14ca0edc5ed06fe 0xe3427b853b04b2)) (q (w 0xe9e2c6858f0b9a 0x87a1d5c0750765 0x218462386e70402 0x53c2f6837f0efe) (w 0x1482067c1db019e 0xdec1c68779135e 0xdfc3bf81db10c2 0x179c1ce42018bda))) (q (q (w 0x1b9c2188433109e 0x33c62384210e7e 0x53c199862303b6 0x1dd410085ed06fe) (w 0x1abc17988a4819f 0x12e42ed85e30c1a 0x10a421184eb0c2a 0x33c382817f09da)) (q (w 0x1dec3b687750c46 0xdfc0ed814f0666 0x65443040cf8bda 0x53e2f6837f0efe) (w 0x33c3bb86cf10c1 0x6562f6837f0efe 0x79c373836f006d 0x1de42e18a2b188e))))))) (q (q (q (q (q (q (w 0x1b6c24687750fd6 0x174424d814f1272 0x4ac30a85a30642 0x1dfc43081950c36) (w 0xb6a0a7c5ed06fe 0x1a1445241db83f6 0x268c21186750d5e 0xc1c3ba817f09da)) (q (w 0x1dec3b68a530ee2 0x168c1928a330eee 0x4ac30a85e30b4a 0x1dfc43080cf0c36) (w 0x53c38285ed06fe 0x2e140f582da83f7 0x24fc2908225009e 0x168c0a781fb0ef2))) (q (q (w 0x186c30a8a33064a 0xccc06787770ef6 0x14da0a7c5ed06fe 0xbcc5c48aeb03b6) (w 0x272435784b9114a 0x188c0bf899309d6 0xccc3bd876d0eea 0xe342e685830af6)) (q (w 0x24ac52987710e0a 0xdfc3bf8861029e 0x241437341db8bda 0x1dd43a08c4708b6) (w 0x7440f881ab0cea 0x16fc3a8853704e6 0x126c04282c7086e 0x1db4529877103b6)))) (q (q (q (w 0x16142bd87770ef6 0xe3451985cd0b06 0x33c430814f1256 0x4ac2f6837f0efe) (w 0x17b41bf877f10c2 0x76e03e8ab8829f 0x12241d983f10fd5 0xd84102860f0d9e)) (q (w 0x34422d845d0972 0x1ddc39281db028a 0x10dc2dd814f019e 0x218422187710896) (w 0x5e42f6837f0efe 0xdbc1a7835c83f7 0x12243f5808d0866 0x1c140be86e70d9e))) (q (q (w 0x33c3bb872503f6 0xdfc3bf88610896 0x27a20fdc1790bda 0x2f540a5810310c6) (w 0x23426d843302c2 0x1eb4431881a8403 0x26c0b781750296 0x814100884f0862)) (q (w 0x11fc23e87370dce 0x33c39281fb0936 0x112c2dd814f0ed6 0x1dfc43084430892) (w 0x7ee0bc85ed06fe 0x213c03d8089013d 0x8140948201006e 0x53c3b580cf0e4a))))) (q (q (q (q (w 0x110c224844b0b76 0x120c39b86e702f2 0x1dfc43081fb090a 0x240a10fc5ed06fe) (w 0x213c102811d1236 0x1b9c10f811306de 0x120424284830e6e 0x10dc0a7817903f6)) (q (w 0x218422187710892 0x7ee2f6837f0efe 0x22ac142834916b9 0xc6421883b306f2) (w 0x2f04503421f8322 0x101216dc5bb019e 0xb6c07883790226 0x1b3410f86e7085a))) (q (q (w 0x11242dd80cf109e 0x76c24d81fb0886 0xdfc3bf88610896 0x64418c87250bda) (w 0xeca089c14f0ed6 0xfd41f880f1154e 0x44c26d860f1172 0x1dac06783190322)) (q (w 0x76c24d85bb029e 0xdfc3bf88610896 0x13aa089c7250bda 0xd244f4421f83f6) (w 0x10840c98bd50206 0x183446784ed0dce 0x44c18c821f0972 0x53c3b580cf03f6)))) (q (q (q (w 0x2184221844b0b76 0x1dd42f6837f0efe 0x7ee4e483dc8227 0x278a10fc50d12e1) (w 0x1cac211831909b6 0x1de449583df09e6 0x1db424488410fd6 0x44c43084730ef6)) (q (w 0x33c3bb8775032a 0xdfc3bf814f0ed6 0x1dfc430812b0bda 0x13320cac5ed06fe) (w 0x2b5c2f2866b0d1e 0x2054395842317ce 0x1db449582250a46 0x21840a784730ef6))) (q (q (w 0x1ddc3ba877909e6 0x17b41bf877f019e 0x5ac0a58c3485b7 0x81426d808d02c2) (w 0x2c8c373818d0866 0x126c38287250fd6 0x1dd40a7876b10c2 0x6542f6837f0efe)) (q (w 0x80404d884e82d7 0x1eb42f4814b02e6 0x33c392828510c6 0x124409184930ed6) (w 0x44c16d85cd02d6 0x1b9c0a7820502f2 0x1c143ba88b302fa 0x1dfc43081950936)))))) (q (q (q (q (q (w 0x27a2067c5ed06fe 0x1b9c45980cf0df2 0x1c143ba817902fa 0x48c01b81950936) (w 0x17340b584910252 0x1dfc430811305b6 0x59a067c5ed06fe 0x2240b2815b0e7e)) (q (w 0x59c46786e682cf 0x19406882050312 0xdc067813d0272 0x124408281290246) (w 0x44c0a7876b02d6 0x65424d87050eea 0x1dfc43082db0b9a 0xb6c1c685ed06fe))) (q (q (w 0x17b41bf877f10c2 0x122442687fe819f 0x4f622587328227 0xb5a0a7c1870345) (w 0x223c16f85f50802 0x2bd20b3c5dd100e 0x5fc0b3416b872a 0xdc4223846e832b)) (q (w 0x1fac1b584b08347 0x110c249838f0912 0x135c36642018252 0x26e43e389390956) (w 0x80403e86ed01d2 0x46443384970e4a 0x3f45ac42db892e 0xd6a1b7c201060f)))) (q (q (q (w 0x121c02f84f50186 0xde626b87ea80bf 0x1faa1cec1290ffd 0x16da1bcc37910a6) (w 0xe74366848b095a 0x8041b986ed0226 0x11ac1bc84430e4a 0x2c44221846d0886)) (q (w 0x65427541138886 0x216417f8326832b 0x186416b8251041e 0x80635786950bba) (w 0x12da089c36f0225 0x57201ec469007a 0x24c058415d89a2 0x218c18a88e286df))) (q (q (w 0x124c089437984fe 0x2b7c02f8a7e8227 0x163a02fc443092a 0x494529439d84b6) (w 0x10cc1a7412586e6 0x218c19489cc875f 0xa41b34329830e 0x116c1f383e28053)) (q (w 0x143cc43dd88ba 0xe4403743df8f72 0xe7429843e38b9e 0x10062e782f10566) (w 0xada202c2b50c6d 0x173c0f1800d04b6 0x1054175840088b3 0x13dc2e787ab056e))))) (q (q (q (q (w 0x112c22385bb0526 0xfd42bc40cb8196 0xaac175c5150a26 0x85c27b82f1061e) (w 0xaae22584470b76 0xaac15980cb0a61 0x65a065c4f70b9e 0x65e10e85cf09ee)) (q (w 0x65c20282ad05d5 0x32c2e282ed0bd2 0xa4c27b85cf042e 0x8f407582ae8197) (w 0x78c11081c50a26 0x32c00e829309ee 0x30c1ce82b6832f 0x14c43d584150526))) (q (q (w 0x30e2e784f7032e 0x714289823d055d 0x8840908458832f 0x7406580c3032e) (w 0xf8a00ec29309ee 0xf4c06d40c389ee 0x13dc2e780c306b6 0x5427b8c61003a)) (q (w 0x14542578358803b 0x30c0e480368187 0x173c1ca806e8187 0x32e07d804080df) (w 0xe7200ec53b0039 0xf542c741978832 0x135430742ab8bd6 0x75e2e781d6855b)))) (q (q (q (w 0xace07580fb006d 0xbae38680310e1d 0xbb63ac80310eb5 0x1dca178c27312e9) (w 0xc3e3b8877f001e 0xe563e480310fad 0x8764a0821d0bd5 0xbf42ee8873155d)) (q (w 0x3a407b83d2873b 0x51446d8be481d3 0xf4e40f849f030a 0x15843a882fd11e1) (w 0xd841b8875f057a 0x14ec488875e8803 0x10041d983b70842 0x1e0c03a849f0ede))) (q (q (w 0x1d6c00287690722 0xf4c165876714a6 0x216a1e9c7030eb2 0x1d424f898d02f2) (w 0x101617e88688803 0x100624f80750802 0x514585807d0041 0x8624f80f511b6)) (q (w 0x101446d807d0dd9 0xda202c49f05fa 0x3d446d814500fa 0x2e6a03ec179093e) (w 0x45c46d441596a6 0x116420a86de88b3 0xaf4200840500fa 0x8203ec11708a2)))))))) (q (q (q (q (q (q (q (w 0x100403e80a10316 0x8608b8451057a 0x114401082c707a5 0x1e02010c12f022e) (w 0x138a03ec77713f6 0xb5a050c3cb079e 0x5ca0c5c80704a2 0xde405a41738296)) (q (w 0x100624e86ca87a7 0xfa202c54f0dad 0x103c3a1403f893a 0x11660c3888c882b) (w 0x27921bcc19306f1 0x61c5be446f81a6 0xb4e2e382d288fb 0x80223fc5d10db5))) (q (q (w 0x3743c042019462 0xdd41da44818e3a 0x121600b80368907 0xec2246c14d0292) (w 0x1841c4858b153a 0x1d943c344ad8a7e 0x1452258c795095f 0x20fa271c53b06ea)) (q (w 0x13be2e684f70a76 0x2cca1d7c08d075d 0x143e1454f81da 0x100c16b458b8062) (w 0x16de0968b4a8b1b 0x18de3b480050eb1 0x1a5612582510a4d 0x113a365cbcd1159)))) (q (q (q (w 0x2a3410d8013079e 0xea2009c5450b7e 0x3c400421b8936 0x42450f83dc8753) (w 0x10e40bf8139180e 0xf7638e87e50902 0x130434d8c430fc9 0x1ff40bf84eb1392)) (q (w 0xea2227c7e50872 0x18d2240c797058a 0x1b2c5c946cf835a 0x1b2e0d78a210aca) (w 0x1b2c06b81ff0671 0xd940d78a210aca 0xf720ffc2730e8a 0xafc3b484fb0596))) (q (q (w 0x1fba19cc3a90902 0x1ee43fe833903fe 0x120415f87810ed2 0x113c38e41ff8752) (w 0xea416581ff0902 0x137c39941ff85aa 0xdc411c42d58892 0x128a11cc4f700da)) (q (w 0x1dec50984f101aa 0x10e422d817f0eda 0xd4c3b881ff1436 0x1e9c09f43398ee6) (w 0xbfc1a043538272 0x12f40b343a984d2 0x10e659186e687bb 0x157c29d84f7184d))))) (q (q (q (q (w 0x98455a859b0eee 0x1b44ce85308893 0x1572227c53b09ee 0x268c31a864501ca) (w 0x15842cb8a510b42 0x18d2072c76d0ef6 0x268c27883530aa6 0x65425985a109ca)) (q (w 0x16142c183dd129e 0x10e414387510892 0xccc3b6877b05ba 0x1ca443087810ee6) (w 0x190a0cac70504c2 0x2d6c08481070aa6 0x1d4437388d1001e 0x1c140ca827b10c6))) (q (q (w 0x1ca43b9876d0e4a 0xd8403e419584c2 0x1a6c36081e50b52 0x1dec25c84bd10d6) (w 0x1f621184290f02 0x17d42d285df0d35 0x1684214842300fa 0x1f600787810ef6)) (q (w 0x1e0213dc5dd1199 0x12f43ba42dd819e 0x272c60f856b10b2 0x9ec2538ad1122a) (w 0x15843b6877b0bba 0x18aa13dc27305ba 0x130c19c43dd8c42 0x130c3ba433988a2)))) (q (q (q (w 0x2ad420185a08873 0x17bc34182650cfa 0x17ec0d585e10606 0x2f4421c893b1226) (w 0x15843b6877b0e46 0x4fa181c2dd04f6 0x7be0d881ef0c86 0x296c1a986a30051)) (q (w 0x11d2201c4f1140a 0x285420185050b52 0xef42ac81130ee6 0xb743b885610eda) (w 0x15ac0f785a08893 0x285461986350792 0xc0c2b0876d0ef6 0x7be16e84f10362))) (q (q (w 0x13c40f784b31179 0x7be0d883030892 0x2fa451384b30805 0x15843b681ef1276) (w 0x1dc4089877305ba 0x86401b41ef8606 0x100e17986b30cbe 0x21642d2855908e9)) (q (w 0x13142018a3912a2 0x9941358a090972 0x165c3bc876d0ef6 0x5f437382dd0ac2) (w 0x7bc0bc81130ee6 0x7be13d83030ee2 0x1dcc0f784b301c9 0xb7418187710226)))))) (q (q (q (q (q (w 0x1dd2072c7050eea 0x17b4239830f00fa 0x1dac39485d30ac2 0x1f607282dd04f6) (w 0x1dcc16d84390ee1 0x245416e80e500fa 0x245416e407d85ba 0x141c418874883df)) (q (w 0x1dc42d185f10a0a 0xb740f7886b0ac2 0x17ba072c0e50606 0x1dec0728951041e) (w 0x9ec03e826b04ca 0x7b416e407d85ba 0x165c4d1407d80fa 0x1f43bb40e58ac2))) (q (q (w 0x78411041ed8a8a 0x9ee1f8851883df 0x1dd4165859d0e09 0x1dc42e987290ed6) (w 0x1372181c37f0226 0x2d82187c3cb07aa 0x227201fc2a1007e 0x100e2df8a8d0066)) (q (w 0x15c201830708d9 0xfc39f84010776 0x1dc40f5807d0eee 0x174c394876b0672) (w 0x7b43ba837f0606 0x7b4326877083db 0x1dac1bf833900fa 0xc0c3ba85d30e52)))) (q (q (q (w 0x188458641ed8e02 0x7b60f688388607 0x128438283390e59 0x1dd41bf87290ed6) (w 0x12643b985d31052 0x180c44941ed83da 0x2d0433b84bd0402 0x290c0c58a3f09d6)) (q (w 0x224a183c5dd02fe 0x12f416b82010b22 0x1db42768a3f098a 0x4bc01a87810bba) (w 0x17541a6433989d6 0x7b439281950c3e 0xb5c2bd832b08e6 0x5f437380350f02))) (q (q (w 0xc1c3b5833902f2 0xd43c0876d0ef6 0x21e20cac775025e 0xe342a187810b96) (w 0xc1e0ca8773019e 0x7cc11880af0dcd 0x69c14f8add1306 0x99460a40af8ea2)) (q (w 0x17d42cd822305be 0xf2c2af85791126 0x7ce2ee85ed07fe 0x7cc3f980af0a25) (w 0x1db43bd85ed1096 0xf2c08987710ea2 0x163c54e841d05ba 0x13dc0e881e30a52))))) (q (q (q (q (w 0x6543b983070af6 0x1ddc0ca877309de 0x6543b9877717ee 0x1f6183875100fa) (w 0x201a010c0210ed5 0x1dc4261820713d6 0x2be16e87750bba 0x33c3c084c302cd)) (q (w 0x2bc3b887750ef6 0x1f41618704815f 0xb6c43087810042 0x1c140f6877f015e) (w 0x2acc16e402180fa 0x17d2010c0210ef2 0x1f626284e707ca 0x2382057c53b0471))) (q (q (w 0x132c32140cf87ce 0x1c4d48a148227 0x1400787c0800f 0xc541bc8bea82cf) (w 0x7b60c383ae832b 0x218c14287ad02e5 0x49609283b682e7 0x24ca0b5c16b006d)) (q (w 0x7fc3e541f38d8a 0x15142ec42398fb2 0xc45b481fe85b7 0x3f4076803685bb) (w 0x83606e820c860f 0x12e42f98acf08e1 0xe341d580368673 0xda1bfc49b0c82)))) (q (q (q (w 0xeae274814500ea 0x10061f783f10a1d 0x1eb400d84df02e9 0x2ac059808b0862) (w 0x1cc04983af0652 0x1ec53844038252 0x100c01b83750392 0x1c6221cc9bb002a)) (q (w 0x2240ca44498926 0x106c0b6419580f6 0xae4010441b82e2 0x128e1478bbe8903) (w 0xaa2253c12d1089 0x132e1808893045a 0x82168c2d116d1 0x1b3424842cf859e))) (q (q (w 0x14a65a089d88923 0x1f322b5c58b0fa1 0x43409d458b9042 0x11262e884488bab) (w 0x1f3a2efc84308b5 0xfa4014416782ce 0x2f7a1f4ca21178e 0x24845dd45e1898a)) (q (w 0x20422f7c02105fa 0x2ce405b45f185ea 0x126411c40b784c6 0x17d624c8ab68be7) (w 0x1c322fdc1870155 0x34c5c146038596 0xccc181462b854a 0x190e2bc8bba8607))))))) (q (q (q (q (q (q (w 0x8f60cd823d02c5 0x144c1bb823702c5 0xdb426e8643047a 0x13dc06680130192) (w 0xb24181849d0a72 0xf2c3214013803a 0x17ac10e821701b6 0x742e380130b8a)) (q (w 0xa6c29c84f700c2 0xe6c3f940138592 0x4c1ea83cf01b6 0x13dc2e383e3006e) (w 0xc0c24c83030a72 0x33626185ee8027 0x1d640b1c273179d 0x8e40e380cd0e1a))) (q (q (w 0x1274632849909c6 0x13dc18180130942 0x4e00e80210a72 0x17ea066c4991605) (w 0x12b421a8c6b04ba 0x1841dd83b71282 0x14e427b8013068a 0x3741ab89dc843b)) (q (w 0x1bc4199839f04aa 0x8de3de80dd06ae 0xed40f184310b1d 0xd5c37882370a66) (w 0xbac3de80dd043a 0x71c01980cd05da 0x171c1ba84e3053e 0x4c29c803500c2)))) (q (q (q (w 0x87600e802109ee 0x1bc2058c1870161 0xa7c11880b106ae 0x10740bb8221120e) (w 0xfec2c78a9d0832 0xbac3de80dd0242 0xd400a84f705da 0x17d414d801d0042)) (q (w 0x4c030821d006e 0xb2427b853907c6 0xe9c15a850c8163 0xb2c058417789de) (w 0x2c416481cc8163 0x14e427b801d0b8e 0x112c38440138026 0x13dc0378a450536))) (q (q (w 0xd41ee40b18a72 0x1e1a0e6c01d025e 0xd43cb81cd121e 0x315400e8021025e) (w 0x73424c8788839b 0x1e2427b806102ee 0xb140098539039a 0x72c01980cc8027)) (q (w 0x1ab400e8ac50476 0x14e457640618a72 0x84c4a084fc819b 0x13dc2898bbb0162) (w 0x2e1a058c01d0a72 0x143405883f51692 0x18409580cd0932 0x1882030c0130b8e))))) (q (q (q (q (w 0xb2c58687cd006a 0x2aba058c01d058a 0xd43e640cd8b4e 0x232c0bc88d682ef) (w 0x1ab43f9823b0142 0x1e2c15a839b158a 0xb1405880150eba 0x14bc006801d0042)) (q (w 0x13dc2e385390a62 0xe8412a86f2801b 0xfc4464817902f6 0x84c5dd86430336) (w 0x8429c84f71282 0x1f943c5875d04e6 0x1efc23085c48143 0xd8410b8ad50556))) (q (q (w 0xac41e587f30c86 0x28429980db03c6 0x13dc2e3800d0e22 0xb143f280b10a72) (w 0x4c030801d0042 0xb2c00980610f9a 0x341658176801b 0xb24009801d00c2)) (q (w 0x197c3598036801b 0x1b8c06883388027 0x2162030c1af1276 0x153c01b40a19146) (w 0xbfc33a40b195c6 0x33606682a482ef 0x1862b080611311 0x66e49284b906bd)))) (q (q (q (w 0x30c456f84a702d5 0x1254221816b89b2 0x78e2df83e2839b 0x1c3c56d80350e39) (w 0x1d6210ec71318ae 0xe43b488dd07ba 0xb2438187530eb6 0xafc01082c50596)) (q (w 0xe41ee8238846f 0x11aa11ec02115b6 0x136424e80b103c6 0x2b6c11e87d90f7a) (w 0x34429f82c50596 0x78e15f802101ba 0x1f3c01c88cb0fdd 0x840bf82cb03c6))) (q (q (w 0xe43dc41e3857e 0x843d2879d15b6 0x135c3648a2e847b 0x19410c80b109a2) (w 0x12741ab8c1b0dfa 0xb2c01c853f0472 0xd4c2ad4255857e 0x84465825484bb)) (q (w 0x26fa12ac2bf02fe 0x1ac0bf813913ca 0x9545bf8c1b00ce 0xb24006823d03c6) (w 0x8dc15f80210596 0xe425a879683c7 0x343c682cb1232 0xb1411b82bf0042)))))) (q (q (q (q (q (w 0xf743c3423d83c6 0x246401c823d01ba 0x8416282cb03c6 0x3411b821d057e) (w 0x78e15f80210596 0xb4a10ec4d914fd 0x8de29f8499071a 0x16fc24c812b1081)) (q (w 0x78c0068237846e 0x2c3a11ec1e3039a 0x8f431081e30932 0x25401041e3858a) (w 0xa3417a8896812b 0x1f340e68236847b 0x1f9416582bf006a 0xb14010878b15b6))) (q (q (w 0x78c3ed875d057e 0x1baa006c00d0592 0x2ad20e6c4d309b6 0x1ce442c41e384e6) (w 0x110c24a8468846f 0x21dc1f683b884ab 0x3f401b42ab876e 0x284210ec21d1862)) (q (w 0x1d2445842b18232 0x259215ac56111e2 0x3d43ac42d380aa 0x158407289ca8607) (w 0xe4402a83b681cb 0xce600b8bda80ab 0x14e029805d0555 0x1762e184650485)))) (q (q (q (w 0x7e00f801b0909 0x90e3c380310f11 0x253a00dc01b0671 0x12643ad42ab8b06) (w 0x127424c87bc8673 0xdde24e85f286bf 0xe4626984db003d 0xe6e26784d5003d)) (q (w 0x2b7c25b80c506b1 0xf842d040c588d2 0x2acc3c74359918e 0xee62258b8c873f) (w 0xf3e2b281b51441 0x87e36684e1043d 0x11aa1eec4d915c5 0xf62f384cf007a))) (q (q (w 0x341f0cab30ec1 0xc4e189834288c3 0x297c35f81490835 0x51444584e900ea) (w 0x16f21a1c0f5093e 0x126c158441b8842 0xe1c1584465870e 0x122409186be8563)) (q (w 0x1216249848f109a 0x1d9c247c00f0eb5 0x12b6281845e8943 0x2e6c07a897d17f5) (w 0x213406244b78e42 0x26e452f85e709be 0x1d6c22184931642 0x1c843b486371856))))) (q (q (q (q (w 0x134425b40c58eb2 0x3d4445819114be 0x45c1a144cf893e 0x133c1ea88070642) (w 0x26c2a441918322 0x57412b83d3015a 0x1afc03d80fd0112 0x1d844ed88c50432)) (q (w 0x1c0c5918ab30dca 0x1d7419987210322 0x1d9c22880c5015b 0x124c59640c5858a) (w 0x1d9c05686370eb6 0x3140588451058a 0x2b431b875b0926 0x136422882c50ece))) (q (q (w 0x1afa056c0ad0ed2 0x1c8425384910896 0x1ec59186e4818b 0x169450c83048323) (w 0x2fcc22e88fd0456 0xae4343802101ba 0x1d7c45d88150d02 0xed41b08375138e)) (q (w 0x2a4c24d87030322 0x106420880c50eba 0xf2c1ea83ff0af6 0x1d5406d852f00de) (w 0x2b43ac83330ec6 0xf4a037c38d0ba2 0x137c52f82570efa 0x1b940c9808909c2)))) (q (q (q (w 0x1ccc39081911646 0xe343ae85bf0e06 0x31603785bf010a 0xba40b08285141d) (w 0xfec52f8315011a 0x73c39084e10292 0x64c2e085b9053a 0x1d743998b230dca)) (q (w 0x1c0c27b838d094e 0x120426f85bf010a 0x16fc39980c50d7e 0x21da042c38d00de) (w 0x2140f385b7032e 0x1bc2e085bf0e66 0x1404480406f871a 0x21606e85ab0b52))) (q (q (w 0x3162b288650a0d 0x115406dc0ad0eb1 0x139c56989d88323 0x139a0cbc7630eaa) (w 0x158c2c8819708a6 0x8415281910a0a 0xb942d782b90eba 0x1794107861913fe)) (q (w 0x139c25d8a350b06 0x18542c285830b22 0x184c3a741918eaa 0x1afa0cbc5e50bc6) (w 0x10c2468149011e 0x216433983ff0c62 0x57c0cb859f0746 0x6dc06880d702ca))))))))) (q (q (q (q (q (q (q (q (w 0x1d5415182a50a06 0x169c2b285630ec6 0x64418c85e50bc6 0x5e427384b90ed2) (w 0xe8c2cf408f89da 0x1d8c04787af0b0a 0x6442f285650666 0x37410d8702811f)) (q (w 0x1a2c18282a501a2 0x23c21689a30dca 0x6442d385e30bca 0x159419987630eaa) (w 0x1d743b4845105da 0x1d62047c56101b6 0x3c31b40db891e 0x268c21689ec8323))) (q (q (w 0xfe422380e2832f 0x1a5c28886bf01de 0x13dc1b88c610fe6 0xac5f440e38a76) (w 0x234c2bb813f14b6 0x15842cb88f3000e 0xbf457d8aae800f 0x14440d380210abe)) (q (w 0x13dc1b8806d01c6 0x1d64003875f0a76 0x10b421186e5001e 0x1d8c3aa817f0852) (w 0x1d9c28d84210bda 0x273c0104007801a 0x1b607f80208057 0x1b4071c49d1115)))) (q (q (q (w 0x2340c388e881df 0x13b421080a30dca 0xbf40bf834100ca 0x1afc09f82c50ea6) (w 0x38c06880fd01da 0x28e162875302fe 0x28c38180f501c5 0x23aa051c76901de)) (q (w 0xb141658703057e 0x28c3ac87690986 0x38e16e875a8147 0x84077c2fd1109) (w 0x1d4c3b484c301e6 0x3ce18180d1058a 0x2b2a07fc1291595 0x297c27084890726))) (q (q (w 0x237401080ff1692 0x3cc38180a30ed2 0x3fe2e482c50ea6 0x13d458384df14bd) (w 0x1d6409584430b92 0x82051c0a301fe 0x178416b40ff857e 0xb642758323174e)) (q (w 0x1d54071875900da 0x5fc068800d0ec2 0x28a071c2c50ea6 0x1c0c07184730672) (w 0x2842051c76901e6 0x1c845a48a5f0d9a 0x3ce2708a5e81c7 0xad43af41b78956))))) (q (q (q (q (w 0x28c24e847106e2 0x1da426187590972 0x1d4c17e80fe8147 0x28e3b480a3058a) (w 0xb143a9817f0ce1 0x167a051c0a309d6 0x18aa0e7c58505c6 0xbbc17c828d13fe)) (q (w 0x8b44a6421b8bba 0xae618d8020856b 0x820e1c1c30041 0xa7408142af855e) (w 0x3ee07d80208207 0x82075c0eb0041 0xaf401042bb8576 0xa4e1498020857b))) (q (q (w 0x820dfc1bf0041 0x72401041c5838a 0x72e14e81ca8393 0x8215fc31d0041) (w 0x26ec01042d990be 0xb962c0802085bb 0x82181c8f90041 0x2cc40104315953e)) (q (w 0xc7656580208637 0x8219cc29d1519 0x40401043438e9a 0xe4e14e8b948203) (w 0x1e4a1dacc0f0041 0xa7401c43d5853a 0xa2e14580208073 0x8201ac29d0069)))) (q (q (q (w 0xa74589404b8096 0x1156328802088a7 0x8214fc29d053d 0x30c01040cb8196) (w 0xace15980208187 0x2ba00ec01d0041 0xa7401f40af853a 0x123e2ab8020807f)) (q (w 0xf6221cc4390041 0x174010429d853a 0xc4e189802080bb 0x24da010c4850041) (w 0x24021ecc365110e 0x1f0a242c45d0b5a 0x138a248c7c9001a 0x14ec1ea84a789ee))) (q (q (w 0x14721eac53d09ee 0xaa2255c4f30afa 0x1b62267c0df15e2 0x7a269c1270242) (w 0x26da26ac4d109ae 0xccc48c44dd81b2 0x124401887d089c7 0x1cc18687b689eb)) (q (w 0x30c2df8af88a03 0xec41dd80570202 0xbdc0bb405788aa 0xe3459e837e8187) (w 0x5de5718b748203 0x16fc07b84530a2d 0xf3207bc46908e2 0xda17bcae301da)))))) (q (q (q (q (q (w 0x2d04479437f8292 0x114e06c813111a6 0x1cec3e684490f7d 0x2fe431f44558fca) (w 0x22b44d2859b0b3e 0x1e5c1ef86370902 0x1e5c16084551042 0x7fa22ac4551042)) (q (w 0x10f431241ff8062 0x1c441c9806708ba 0x1b5435083690586 0x6b41f2856f0da2) (w 0x7d40f8859b0b3e 0x1e843ae8481115a 0x9443c584550582 0x80c19282470496))) (q (q (w 0x14361d38bf688ab 0x85c37d87fb13ed 0x14be0d486c2842f 0xf3607880e70799) (w 0x11b401d823b0395 0x16cc2da8bb10a22 0x14c617e8a668077 0x146430288850fb1)) (q (w 0x14c425c83710a8a 0x17640688be10f7a 0xfc298835f0076 0xee3de854506e2) (w 0x1ae40088033072d 0xd7c006803b053a 0x463de83710a8a 0x216201dc2fd0335)))) (q (q (q (w 0x19c0fb419b947e 0xe5e16587d6853b 0x99a29cc6070af1 0x8fc020426781ea) (w 0x642020c1c70a2e 0x71e3ad875316ce 0xa8c3fb85ab1295 0x15e428b81a7178a)) (q (w 0x42c202423f800a 0x16ac4a6832507ca 0xf444478b3f17ea 0x1e242be852104e6) (w 0x8fe27d823f0fa2 0x8fc23a85310f11 0x71e25c81c70972 0x2a6c19081170a59))) (q (q (w 0x71c3fa84d91002 0x105c1e5837b086e 0xd6c2df804103ca 0x14ec1c5841301d2) (w 0xdc41d983bb0a8a 0x110c35881db065a 0x71e1618015093e 0x7241458539055d)) (q (w 0xd6c0f28041038e 0x170c1e5838b01d2 0x76c24f83b30b7e 0x3a61b886b1002a) (w 0x111407484d70035 0x3a61b886c10d62 0x215a00bc40d002d 0x20cc3c781c785e2))))) (q (q (q (q (w 0x69c5e282fd0586 0x79427387e483cb 0x13ec02085790a2e 0x118c25c842103b6) (w 0x16fc3f98431002a 0x6c20680af06e2 0x3a4358844507de 0x10408a835c8083)) (q (w 0x540ed849f08c6 0x1061b886c10d62 0xedc1f8840d0035 0x127c1b88547106e) (w 0x540ed84450b7e 0x5a057c0e90d62 0x16fc1db8339068a 0xfc407b82ac802f))) (q (q (w 0x11142dd801b0736 0x136407b860e822b 0x9d42d040f78b76 0x143ad86f103cb) (w 0x1d9c0f286fa847f 0x10c407b855f047e 0x10400b8545022a 0x76c221849f06e2)) (q (w 0x111400a80e90842 0x1f7200bc0af0d62 0xb3c273875d038e 0xedc29d84b90842) (w 0xfbc00d8431081a 0x3a405780170636 0xdc400a844503b6 0xfda00bc49f0d62)))) (q (q (q (w 0x5c13340418862 0x2be0ac8b6c802f 0x6e22384450035 0x332074c07d0401) (w 0x5fc3f140cd85fa 0x3de00b871b0f2a 0x2cda08ac5dd186d 0x1cc02040ed81da)) (q (w 0x104c28083b28083 0x10c404d80bb02e6 0x2c41d7801a82b3 0x3b40ac84d508d2) (w 0x3dc0bc8371002a 0x1c6c3f1817d0df6 0x49c0b640ed802e 0x7c10b814d0f5a))) (q (q (w 0x5404983af00e6 0x5f437d80f702f2 0x56600b871b0fc6 0x5ce01b81950025) (w 0x10c405d81270651 0x540b9809302b2 0x5f437d80f702f2 0x56600b871b0fc6)) (q (w 0x145c0ad829f0901 0x15e4184814b173a 0xa1443182870f5a 0x135c26c84310176) (w 0x540ac84d508ce 0x1bec07b817906e2 0x5c38d87e302fa 0xda076c8c501da))))))) (q (q (q (q (q (q (w 0x1ec03980f7918a 0x10b407684ec82b3 0x5660ac87e30df6 0x2d7a0adc0b90df5) (w 0x13ac3f1417380da 0x11da0cac0ed0972 0x2db420587d7086e 0x7ba0e3c19500da)) (q (w 0x41419782b712aa 0x7240e287b7038e 0x170c22385bb055e 0x6540368b6d0b6a) (w 0x12043ca870b002a 0x12920e2c76701da 0x1b459a81c5037e 0x1cc20dfc19506e2))) (q (q (w 0x7162ad835309e2 0x200407687f90f6a 0x1f8c0ca840b0fae 0x6fc00b87670e36) (w 0xdf44968474838f 0x206461f41db8afe 0x71c2a381bf1002 0x6541b88b3501a2)) (q (w 0x7960e381a7094a 0x1eda0f7c2c1038d 0xaa406881a30416 0x6fc0f7879505fa) (w 0x7940e381951002 0xcf40c188c8832b 0xbf415480d90c62 0x65402182c10f2a)))) (q (q (q (w 0x11bc0e387f90f6a 0x20040f280170e36 0x18320c1c0ed037e 0x226c584801b015e) (w 0x18c04e83310716 0x54311869f0c9e 0x151c0c184d902b2 0x11cc08282c103ba)) (q (w 0x5c38d80ed004a 0x60c26c81a30f6e 0x1ac09f401b8046 0x3b400d87670047) (w 0x5c38d81bf01b2 0x6c60287d68037 0x11e437d401b8306 0x108421887f50ece))) (q (q (w 0xedc1d9853b0a8e 0x102c2498135070e 0x960c1815906e2 0x3b43fc83170f29) (w 0x1ed400d84b30c62 0x6fc01c87f5089a 0x1c6c01287d70306 0xccc2664063802e)) (q (w 0x12cc469869100c6 0x1fd400d87b5089a 0x1c6c0c181bf0072 0x6e01287d7002e) (w 0x962be82d70321 0x2451984bd0cb5 0x1d8c25480ad0ea6 0x1d7403e818b0eaa))))) (q (q (q (q (w 0x1d8201cc1910bba 0x5fc01284ed000e 0x2b43a940078322 0x11ec0848007004b) (w 0x202c003c75d0072 0x223c25c84b68073 0x6440c2802505fa 0x1e00387030072)) (q (w 0x12f41148a430335 0x5fc5238341098a 0x177417e888f155e 0x1d543ae80250073) (w 0x137c07940638ec6 0x110c25c846a813b 0x18c381849701ea 0x92031c0070eb6))) (q (q (w 0x177403185f905fa 0x1d6c26b802a804b 0x1b340104063800e 0x1d6c3908063013a) (w 0xaa010c025000e 0x1c3ad802109a2 0x13643b44021804a 0x21343c240258042)) (q (w 0x944dc8adf013a 0x843b4849313a6 0x1e003875b0886 0xdc407f84d9007d) (w 0x8600387670a8a 0xf6c30d8bf51629 0x2c4021857d079e 0xb143a9876309b2)))) (q (q (q (w 0x1d7c24e800d0ec2 0x3fc00387670042 0x1da2010c0070ece 0x1c3b3802108c2) (w 0x8633f8382800f 0x15f42cc85590852 0x942af8c00804b 0x7cc2ed804f0eba)) (q (w 0x1d543b183db1266 0x2e140858292804b 0x169c190804f145a 0x186c0f981d10496) (w 0x1d8c1ed8a331266 0x18e3ad803f8afa 0x9bc151822d0b35 0x7fc031409d85f6))) (q (q (w 0x2e12031c0070eb2 0xbd45a6404f809e 0x940318752815b 0x1c3ac81ff0ed2) (w 0x46407140259566 0xc9452540638936 0x22407d8164815f 0x1c2ce875881db)) (q (w 0x14ec03782ec81e7 0x172c5fb406f800e 0x1d9c06d806f0ed2 0x1282037c007001a) (w 0x42e0038759001a 0x1c84327800d0c45 0x42c2778bf704b2 0x4d6012876100de)))))) (q (q (q (q (q (w 0x1044019827b0869 0xdd454983b704ae 0x1541f682d28067 0x13dc49c80330d7e) (w 0xe345fb85cd0a76 0x3cc09a87688067 0x1d4c019849b0e06 0x1d84037810b0eba)) (q (w 0x42c1c682d5004a 0x2392012c0250ec2 0x1212019c0dd0522 0x14442898361034e) (w 0x2b5c1eb405581ba 0x1cca037c57d039e 0x2a8c1eb40f38d9a 0x19ac30b87470d4e))) (q (q (w 0x9141eb410b94ba 0x18b4012413585c6 0xbf415e415982fe 0x38c26d8769111e) (w 0x9425c849b0ba2 0xb2c3b380db022e 0x38e0ac8703000e 0x1c84201831d0871)) (q (w 0x12e455d86e5031a 0x5660718753004a 0x15f45f386a50a39 0xf540dc87610cae) (w 0xbc2d285a906c2 0x117c0de81a70456 0x56406e88e508b6 0x1d6401284b909f6)))) (q (q (q (w 0xe420acc75b000e 0x1c0c24d81918562 0x5663ad802502b2 0xc3c1d38bf707c1) (w 0x943ad81590ed2 0xb143b3800f000e 0x1c3ac80e30ea6 0xfc460040258eba)) (q (w 0xd845b281010ea6 0x3441d7845d0dca 0x13f41d586bf086e 0x46403184e90d1a) (w 0x19041c685cd0936 0x18e00387590eba 0x18c071ca010ed1 0x1d643ae80250ebe))) (q (q (w 0x23c1674063800e 0x1cac2ac803f0ea6 0x1d8c2be89df102a 0x1d7c27984730eaa) (w 0x1d7401280630ec2 0x15842fe403f830a 0x24540c8876880c7 0x12e424d80250ebe)) (q (w 0x65c1aa403f807e 0x4fc27580450976 0x37404282cd0c4e 0x943af87550ec6) (w 0x4060bf80070eb2 0x15dc25d819709d9 0x4e409f84eb008a 0x6dc36681d882b3))))) (q (q (q (q (w 0xb9426d839112da 0xb7415f89170b7a 0x34406e8257030e 0x1c844ae81590dca) (w 0x174c31180250ebe 0x22cc01f87030666 0x1d8c3aa80070eb2 0x16ec0db80f28323)) (q (w 0xafc308860b09b6 0xccc2e986230e42 0x4040c8855f1166 0x1d64071803f0e06) (w 0x38e012875f000e 0x1d643aa876303f5 0x943af84f3000e 0x1d9c00687610afa))) (q (q (w 0x1202071c47301c6 0x21641d1859b011e 0x13b430a84230bca 0x264c4e487550ec6) (w 0x1d64012875f018a 0x3160718753000e 0x1644282845702b1 0x1d8c06284eb09da)) (q (w 0x1d64012875f0eaa 0x31601f8703000e 0x1d4c06280850901 0x1d7c01f870301c6) (w 0x3160038759004a 0x98404782dd0b79 0x22cc12b859f0b32 0x943af82d70ed2)))) (q (q (q (w 0x18542d1817d0dca 0x1c0c062817f0ea6 0x37424040e3807e 0x1d6407184e50bbe) (w 0x3140bf8753000e 0xc4a071c03f0e06 0xb7420d88630bd2 0x83c61240f38e42)) (q (w 0x3cc06e88e5037a 0x13942c881470ed2 0x1d640be86e50ec6 0x3140bf8753000e) (w 0x38c2c2803f0e06 0x16840da827881e7 0x1d7c042808f0a0e 0x1d4c0038759004a))) (q (q (w 0xb7407686be804b 0x1da433d8319004a 0x139c25c84c30e82 0x100c3aa876301e6) (w 0x5e4390817d0dca 0x5fc3a980070eb2 0x160c01f8703018a 0x963ae80e30b0a)) (q (w 0x1d9a01fc0df07b1 0xbb43ae80a301b6 0x582003c007004a 0x18c405b402596de) (w 0x394388408f8f62 0x2ac406182bb000e 0x74389856113fe 0x1c5c0058ab30e2a)))))))) (q (q (q (q (q (q (w 0x161c20340a38e0e 0x28c38e40c58b1a 0x28c00282ea8147 0xcc45a540a388e6) (w 0x1a06dc12d03c2 0x25bc5dc40df8576 0x130c24840e38dc2 0x39628d800d1002)) (q (w 0xc637780310de1 0x186a079c945011d 0x2cfc21186af078a 0x3742be84c10976) (w 0xe5c004870e8203 0x2627187890ba6 0x1a9c096c38313bd 0x22b41e781d50cd6))) (q (q (w 0xc9421180110f9e 0x9cc30d84ed0646 0x1c080857d02fe 0x1f442e983970e1e) (w 0x243e9879d001a 0x1f3407f84e30f12 0x43400180708013 0x2616480088023)) (q (w 0x1c61fa83f10765 0x1a120a3c2df14b9 0x30943d782a70b56 0x5f62d38a2882b3) (w 0x64627084df170d 0x110c590803d0d99 0x9a433a403d871e 0x2f0c19e83410646)))) (q (q (q (w 0x115460b419584c6 0x66e1f28404832f 0x6d60d789c11159 0x1bca051c0a30e1d) (w 0x1c420dbc6e102fe 0x32a0dec17b0302 0xfe41f982410152 0x1b7459d81650386)) (q (w 0x53415c808b076a 0x5c40a780590136 0xa4c5a582dd02ea 0xcdc40340598256) (w 0x177425c85f90153 0x1c3405482068197 0x1c44065802b0bba 0xaf407f871b0146))) (q (q (w 0xebc36e402b8666 0x13845c58b3b01da 0x32e45982bf05ba 0x157c11a897b1035) (w 0x1c0b081690bae 0x5a604582bf0666 0x206c05583ad162d 0xb940e182310dba)) (q (w 0x2e2c04d816f02a6 0x53c02c808b02d2 0x5e40de81b70196 0xb7409580f90576) (w 0xac24782bf0146 0x3fc15e871b0666 0x166045834e8057 0x28e0a480eb02bd))))) (q (q (q (q (w 0xe440c883890e65 0x182c2eb85bb09b6 0x15843f282bf0b16 0x15f43ee801d0fb6) (w 0x2ae2af80ff0fc6 0x185c0c8809b17fd 0x4ac2ed84db0722 0xafc2c5860b0bae)) (q (w 0xb5c3f240cb8fc6 0x5e42af80ab0196 0x188c15e817b036e 0xac0bf80ff0666) (w 0x2a605489fe8157 0x34409b8a5505c9 0xacc2a040cb800e 0x116c19084b903ae))) (q (q (w 0xa4c2f1843b0c32 0xfec39a80cb0d76 0x162c1a1812b0f7e 0x1f6c05487e5057e) (w 0x16844a687dd003a 0x188c13980ab1482 0xaec00383330526 0x1e8415e817b036e)) (q (w 0x3fc3f187df0e76 0x2d2a015c02b02fe 0x13640e640a983a2 0x32e16480068157) (w 0x134a075c1ff07bd 0x15ac27a40f98256 0x57e0de81b682a7 0xd0a090c12103f9)))) (q (q (q (w 0x125410e404b8096 0x31e06480c682d3 0x4a064c0151075 0x92409a4013830e) (w 0x5be2c282aa826b 0x291a0b8c18d07a5 0xdf406241798bba 0x6de16881fe818b)) (q (w 0x1af20dec56306b1 0xa0c00341c389e6 0x7362a18006838f 0x1a0e7c2c1000d) (w 0x20c00341d984fa 0x1de03b80068107 0x1a0eec2c7000d 0x70400341df83be))) (q (q (w 0x1e03f80068383 0x72a03fc1eb03d1 0x7ac14441cb83d6 0x7960f5854a83c3) (w 0x224a0f4c1eb0fa9 0x72a0f5c3010a5e 0x7be28885150476 0x7ee2e781df0a65)) (q (w 0x7f60d780330dc5 0xa8c3ab85ad0cd1 0x82e2658848840f 0xa9a107c4f1011d) (w 0x9e06c813b004e 0x85e51d80471755 0x87606a830b0c61 0x124c4378a6d02ed)))))) (q (q (q (q (w 0x145a0bbc44309b2 0x143864229966a 0x11243f2422d8e3a 0x5f2030c73b00c2) (w 0x1a4c199829d0b26 0x19cc10886230c62 0x1f9417981970c22 0xa3425c86850abe)) (q (w 0x12d415485a7051e 0x2394042803f0dc6 0x1f7c3d080dd1202 0x182042c1af0ba6) (w 0x18604287bf0926 0x308451380190ce5 0x24544ff82f9096a 0x1f942ee85610696))) (q (q (w 0x1e8403087cd0b16 0x4ea030c1af0fbe 0x2b8a024c049009a 0x2d7c3df404d8a92) (w 0x2b22042c0d101ba 0xe34092417d8812 0x16fc0f74125839a 0x1f6c01d82bc83df)) (q (w 0x3c3df86d3002e 0xb2c3f1858b0fca 0xee3dd81dd08e6 0x99455a824d1159) (w 0x8c617c8b4c8423 0x159c32586cf0791 0x7bc1504235929e 0x1b320f7c54506e2)))) (q (q (q (w 0x29fc01b873d018e 0x1cec22188751642 0x31e00684f9093a 0x1f3211dc4b91721) (w 0x2a2c3fe403b8076 0x4862258120847f 0x2cc0468097003d 0x9dc5dc409786de)) (q (w 0x70c1c18ae08483 0x8dc2d041c389e6 0x1c4211bcbd11482 0x3742fb42458076) (w 0x22c0e380b48493 0xe845c740b5830e 0x1ec0398037027a 0x936520842e838f))) (w 0x1c9c2b78aa5138d 0x167c2cd8423045e 0xdc2048b1a845f 0x4af))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139102516093015),(3,9195003944),(4,16711860310),(5,548888),(6,2040039),(7,8120885333),(8,688374454119786135678038908934),(9,990909028627521670),(10,163),(11,15369674905),(12,8214613602077204696530230297436181),(13,136354811519096),(14,15504023604),(15,14631420108),(16,262474421341546998215047921670),(17,184665178586120197),(18,8744783632612264771738),(19,238718269719232517),(20,1459212463857246217),(21,4362502177),(24,1139528367697166352),(25,4612176957519572533273),(26,1139537709519003701),(27,9798992004),(28,37782843009586240235675673),(29,14362550368),(30,76472749417889753648914594),(31,55531041890309),(32,972891332120027271),(36,39034340671495),(37,1139547610224959540),(38,118761551675525),(39,32039153918680209994088487),(41,70126220915314025257164935),(42,71335183677961887726084121),(43,574473397201542205998965735476),(44,936843840987472007),(45,8191250689517230932103),(46,71637304380335269904613428),(47,9187478468785342161058),(48,4464566982180191150105),(49,563005484933062709),(54,14295408692),(55,6912868399),(56,1067471872701546632),(59,9195020328),(60,936832844864536709),(62,68727664812109),(63,1035923583015108649),(65,9731907624),(66,8449577112458974404629),(71,2150098845719262843409411208265734),(74,8412152194057900466201),(75,65894131807253458274287751),(78,495431696695836717),(79,932333093527847048),(80,302089409440617830573041729580),(81,990895282853142580),(82,436871705521168396),(84,968378385435901991),(85,139103053660244),(86,35738087759892),(87,532527),(88,120960776315014),(90,936843839980765224),(91,14905446628855503986720),(92,436884902009708561),(93,9150521906049252991096),(94,549493036112060435),(97,15089999660526313381934),(98,68726389661775),(99,5132066198220787349142989955956832),(100,76473118411319672397537488),(101,2039848),(102,563009331411722260),(103,68727664648261),(106,14942245541958624911366),(109,118209446797447),(111,426024),(112,5192923322692747408753945948192913),(113,5608458777233694466072),(114,9298199461219823001693),(116,37783433305409793953382461),(117,68177841807427),(118,8117414157132810461236),(119,563000535318700052),(121,17614360195767043623807583317662048274),(123,14295285892),(124,10134519894),(125,10000310324),(127,2039860),(128,17614360272527789720942689418054279193),(129,7822104116319625445429),(133,272378848977420079788173148204),(135,84122774044758),(137,207993875794613579707081441286),(138,136354877907064),(141,9297848146915528573052),(142,7969925792727800356997),(144,14429618323),(146,69823436044575706111344680),(150,12027741062351356018694),(154,6912614447),(158,122060220711059),(161,139102516428953),(163,7382474811),(167,999917326320287889),(168,1777731),(169,1139537163924963430),(170,77380587498685011130130452),(171,1139537163857371238),(172,2515281264668874036450025921691668),(173,74958714018885523143622697),(174,986405427121127564),(175,83572547919905),(177,4612122903328927850521),(179,1139536064412590180),(180,1139547609352544390),(181,9335092951572641652946),(183,4612185977915450081338),(184,66498594793623066038599816),(185,125908511531060),(187,1139547059596730488),(188,68723839303727),(190,609131789255725592712049737860),(193,1135043460908884088),(197,1024047),(200,122609976574048),(202,15089914069592599502880),(203,558513432124194863),(204,224307217989731),(205,37480722248666069948809260),(206,436884902009765913),(207,175654130839355399),(208,118210453455014),(209,125908847075475),(210,9298203974172413665476),(218,88859811332358983733592105),(219,53332153114649),(220,10773348923201055662084),(221,10773348927599370608644),(222,454905897119252521),(223,1117018615964434484),(224,125905155432488),(225,6612793470667110846540486774358041),(226,2535563673064448460001983190007833),(227,122060220276873),(228,125905155432500),(229,774709854475821097),(230,15638257704),(231,1581096),(235,127006345150599),(236,97318524297256),(237,6912925775),(238,1253416),(239,15503515688),(240,864788446912544809),(241,563010433339367465),(242,1117020816129425449),(244,1116998270905131049),(245,562979093499682824),(246,13758505095),(247,75264081870705449968771113),(249,843846),(252,1044953874766004359),(253,1044962122311188520),(254,37782658488095159175290900),(255,8322211925),(256,4612091385279905546301),(258,139100905013300),(259,250090185171618744657963720740),(261,309517048717031856498652069908),(262,4612122914324513988633),(263,2150150839503587060190527094988818),(264,563005482315669545),(266,8560226107788530851973),(267,31133566480214698580189191),(268,15503335559),(269,37781367098916409127936006),(270,122407133819733020384477188),(271,539807147055717298810484080785),(272,102266259734690),(274,6913040429),(276,71335072956957909446852756),(278,5608368711287790272536),(279,20605265247339925158246155759579955204),(280,68723436593172),(282,170159296342070071981092742894041241370630),(283,2535568627544614908682452840333356),(284,138552828133500),(285,9335178530957926088797),(286,454899300452180009),(287,138551350878261),(288,60479649619985),(289,1139528367697559616),(290,14362083352),(292,4612172460519162552345),(294,101553753776738871487627280),(297,529895767247655536754450038919),(298,1121517267924459716),(299,74357129229057800763752580),(302,2535563673064448459995385516204052),(303,1071953480082833553),(305,35737282355232),(310,292766964148019217),(320,722987208006830026910370938884),(329,1466420),(330,56631425884201),(331,1117010915222388856),(334,216195324518277127),(343,846774597487591476),(346,56628070424613),(350,1253428),(351,16980090932),(358,382835107532316694),(363,1024110),(364,1153060609606778932),(365,1153058410315161816),(366,14429610036),(368,7181180969),(369,8187682863),(371,1024079),(372,75566386968450975256559766),(373,1139528367697231896),(375,68727664451629),(376,105562780344361),(379,66498890031623878579757190),(385,77380587498732847335899188),(387,14295408774),(390,7969952820925654245509),(392,139100905914530),(394,125351036878888),(395,1819512527936462880),(404,7121240438656440869006),(407,12819202210),(413,9335016377178527531072),(417,140754468642868),(418,1139538264443338957),(419,885524789128048197636),(426,53331683188761),(427,292756517445337105),(431,136903760986196),(433,4538191810746502094868),(435,1459212463857246212),(436,1459221259950268420),(443,138555176984700),(444,8117436684477937098892),(447,10402971780),(448,1468229559387799623),(449,1468220762757849094),(450,1468229558850871302),(456,16980353230),(457,684599925623136277),(458,1139547059529613432),(460,6107619350),(461,139103053717710),(462,68723839320117),(463,126456723120192),(466,8117540287063730061449),(468,562985690569449504),(469,7969714099905612644498),(476,1108007568621101203),(479,10847144908894574551076),(483,454899300049461268),(484,15053020595190753755202),(486,923326994321678470),(487,56631627259949),(490,9335092958718191763509),(491,67627347927078),(493,843814),(494,139102718173317),(497,127558852821127),(500,11953954086056383250441),(509,127005539819670),(512,633901772642167154718786764950),(514,37480722248663321169739820),(516,968383332164452484),(517,125908847091925),(522,9298280530967294255311),(530,53331615809553),(533,436899746557460497),(548,139102651064482),(550,56630687506439),(551,74357719596936202289545257),(553,144295842289536803537440140805643572494342),(554,558512880690389039),(556,999893686149103761),(562,14430101657),(567,29139474259987),(574,66498742345049960996716628),(575,65289927214908070496624738),(576,1581108),(577,8560320688878397751429),(579,1121518367436087494),(580,999917878962077846),(582,113263389139078),(583,138546787024920),(584,116556286443604),(593,549493036447866899),(595,127008962281605),(597,1468230110150312014),(598,4021845122214286106644),(599,963886881375723584),(600,1117010369560707136),(601,5838675987),(602,563005482315620372),(613,68723033874452),(615,46733271146501),(618,14832804046),(622,238718270792998917),(628,972865490711134341),(631,127008962699430),(632,391835709717291015),(638,1130522268155822230),(639,4501496501875354517541),(645,15503909077),(646,127008962699470),(647,633901773380059439514267467926),(655,19647000139804861551255560),(660,2515281263461018258610356423770144),(661,17249042681),(666,1071984270166909094),(672,9335043388883439091857),(678,436884902143926289),(681,26391030702085),(682,647230),(685,15053106172381041803296),(686,391835709247488007),(693,1139537163924217958),(694,563017030409134125),(709,139102583201888),(711,16040706222),(715,68726725288027),(746,84023517415798392693522438),(747,9335169523761758601404),(760,382841706414252057),(763,563009333559468052),(768,136903425425472),(769,136903425425432),(788,1769950938648330244),(791,1751958533056086060),(792,1823994134176776196),(793,3318039),(794,1842008532686258180),(796,436884902143983641),(797,3318025),(798,292763115857453076),(803,5704802357),(805,68723436593188),(807,9445872502353861918882),(809,127558852329559),(810,69823325080296518278488088),(812,3252517),(814,3350821),(817,3252519),(818,562979093835259945),(819,1010196854899879905402200621122),(821,1769972931565568044),(822,1787960941393371154),(823,1783483730447679532),(825,1819512527466643500),(826,1842030525603495980),(831,12064648062396631973954),(832,14794766178158820032578),(842,56629546967087),(844,319781964573900807),(846,3252549),(848,3318085),(852,3252551),(853,3318087),(855,14942340130748496445506),(858,3318097),(859,3318109),(867,29140346839060),(870,981902929958592674),(881,486444288650321940),(895,88859811116179601865359365),(911,139102651064468),(919,846779545021481100),(920,15089733919008555704326),(921,122060220809414),(926,9076770979995400183955),(930,463926291520200745),(933,15089995133836673368108),(973,2150098844208105591415721020260358),(975,1117012568181407864),(977,932341890627543176),(981,1044962122311188646),(983,37480611406061045989883948),(984,238713322386694149),(985,56631627538511),(987,1116972980930379896),(1008,1139532215585603648),(1021,9150454357554480742416),(1026,1139548160517644476),(1027,1024062),(1028,30830043577577798159613956),(1030,679998),(1031,124808999739558),(1032,382838957635182617),(1034,60479918317645),(1038,1130524467246309524),(1040,139096341872727),(1041,136899398729752),(1042,77380587498732848208527522),(1043,168797668231353642107220548742852884512812),(1046,119307280253012),(1047,119305065365528),(1050,977386682524008512),(1054,8338793068526037368872),(1058,118207634522244),(1059,990910679573217485),(1060,3910998008641085620268),(1062,122060287959175),(1064,70126220933327874010955926),(1066,901171),(1068,262470492037476332793191841836),(1070,2048766033420227578026672261546020),(1073,869296994543485073),(1078,843838),(1079,1139529467276443796),(1080,454896551270359060),(1083,1071984270166769830),(1085,9297843613625530097688),(1088,745534),(1091,46733808001044),(1095,8389361724),(1097,8389492796),(1099,454896551270432809),(1103,1067408640581115924),(1108,2150190453584585897409895756611588),(1110,454892702644117542),(1111,32040223973969267557703684),(1113,16980336855),(1114,1116976830026424440),(1122,1745043),(1127,6509821969),(1129,1787965337157812228),(1132,563003285440184340),(1134,4612122914324849532953),(1138,414377898519330841),(1139,1040437078246555688),(1145,14610298737421724516418),(1149,454899300049428518),(1155,9335097462319832473764),(1157,138555176222784),(1158,414379000178581529),(1161,68727664844892),(1162,8389435484),(1169,6510207008),(1170,66498890031566697129222185),(1171,15905701936),(1177,999527),(1180,118761685827731),(1182,56631425687559),(1186,463893304023654407),(1190,7248601136),(1191,37782953658532082238308398),(1196,56631426015279),(1197,126458065182804),(1203,8117414159882596286597),(1204,56631627399206),(1207,684626311486185496),(1209,954842291477291049),(1211,77380587570812985120686244),(1215,2515281263158676100723159224303636),(1217,22542404493329),(1219,553998283530739753),(1220,563005482785480745),(1221,127008492937429),(1222,35738154770464),(1224,8191286718314249896081),(1225,53332018831392),(1228,382843355748802580),(1229,91812442480676),(1233,15053020599039849799746),(1234,901211),(1235,15053038618386631368770),(1239,843875),(1241,37480611392548597437677612),(1247,3173137230899041058820),(1249,1139527816599248960),(1250,15053020599039849676832),(1252,53332421550112),(1257,1139529467276443853),(1258,4501460462632102674469),(1259,1117015317564457080),(1260,307041169708493863709275947074),(1263,6913040454),(1267,67405289081771745413832844),(1268,936845490254913669),(1274,8388993063),(1278,16913301571),(1279,8389435452),(1281,9298185950425772728384),(1291,68725651243067),(1295,382828510462550021),(1296,59380540940324),(1302,118210252128422),(1304,107),(1305,532539),(1306,32946955232168386186657838),(1307,32040297616812779986280454),(1313,68723839295520),(1316,262474421489161483201370275844),(1317,507951),(1318,414377896640176147),(1320,454889953395154949),(1321,127008023158934),(1328,1139515171947372722),(1329,1139531116745236676),(1334,118761685926023),(1335,1139547059999326328),(1340,9187509991782569017477),(1343,1121517267924459668),(1344,1004420928095387712),(1346,68725986992160),(1347,17614360282430403414693029087583477799),(1348,486444291670548557),(1349,105561505751093),(1352,1108004270019068111),(1357,8389451838),(1364,463924644199129120),(1369,1024103),(1373,53332488167441),(1375,9335178527112722612397),(1376,60477233561645),(1377,990912328840544404),(1384,999503),(1388,680015),(1389,563005483121025065),(1391,990910679573217413),(1392,10847149439983603220486),(1393,120960776315013),(1395,11658900736126696767535),(1396,712771),(1399,1139540462862303342),(1403,55529833930793),(1410,14647165178680061501444),(1420,16040845486),(1422,843843),(1424,139102651064525),(1425,6509764625),(1426,74357129229057803783684231),(1428,68726724976693),(1429,1153060607593439420),(1439,60478508769321),(1440,6510190624),(1444,1108005919353659542),(1445,968378385436033174),(1447,35738288988192),(1453,436871705521192977),(1455,125908511531156),(1457,1819522976048488501),(1459,68725651284021),(1461,1116976830227726456),(1462,1031445275242807444),(1464,1139532216055480416),(1465,1130524467044843668),(1469,12839492372788973043793),(1472,19948751844240868136501252),(1481,454892702778335252),(1489,3726656680787848798233),(1491,292763115857379348),(1492,3726656680787848798228),(1494,108308070047764),(1495,6912925718),(1498,13355507813),(1500,60479649480721),(1502,1328598175166021636),(1508,68727664918605),(1509,262473513614020486333089488900),(1510,2150190453584401461496005454520324),(1515,139103590523025),(1516,563003285440045109),(1521,17614238553303206038001818550547980308),(1525,6494042131851214160008),(1526,1819512527936544812),(1527,84122639843424),(1529,382843355748802585),(1530,7382507579),(1531,130857387729111),(1538,139103590605013),(1541,1819512527936528437),(1546,2535563671855448907461402672087084),(1547,8187789359),(1548,843867),(1549,436884899660726280),(1550,126454038741016),(1553,126454038765592),(1559,722987208486467894123423760388),(1565,37480611406062145702838309),(1569,53332153065504),(1571,6510092305),(1577,843827),(1590,136904633532440)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2652720 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96607d8967055d 0xa0212bc01504ad 0x154c128824b03c6 0x97417f865d0186) (w 0x18e40bf819d0ab6 0x13041b440c384e6 0x11720f1c45d1726 0x12b42fb425186d2)) (q (w 0xbe450b425d8986 0x81e0d7820684c3 0x7a094c1291649 0xbdc1d2426787fe) (w 0xedc1d8805307de 0xdac249838d14a6 0xd8c30d4053802a 0x13840a7426f8c2a))) (q (q (w 0x15c42b988b3003e 0x51c3d7427b802a 0xa9461d82a684fb 0xa0e35783168503) (w 0xd543da8a310846 0x130425d80cb050b 0x77438d428782fe 0xa0a143c2870196)) (q (w 0x1f22141c4c10976 0xa1e065828702ee 0x16fc0e088450915 0xdb42b883450a32) (w 0x29e20e0c84d0b92 0x29b407b4289800e 0x110c25c849315c6 0xa1c40084c30f92)))) (q (q (q (w 0x23140be40f78196 0x124c57182970ba2 0x7a0bec0150f92 0x9541b58a9109be) (w 0x12642e4844300be 0xb6c3e0405f802a 0x17b4199862115b6 0x5f42e4849900be)) (q (w 0x5f625c80f70986 0x9560be81771001 0x130425d817f0509 0xeaa12ac2550f92) (w 0xa160c281190242 0x95438d849b01a2 0x84c0e58976850f 0x1fb4327836d0ae2))) (q (q (w 0x188c274801f02aa 0x22cc0c2811908ca 0xccc25c849b050e 0x1c6c0be880101ee) (w 0x5a20aac01504aa 0x5a6221849914da 0x72e00680dd18d9 0x19c23786351389)) (q (w 0x5fc0d78a1f1836 0xa0c5eb826684ab 0x1f9c0bf8b230dee 0x1fc43d484bb04aa) (w 0x72c636800d1166 0x1fdc07b81690922 0x72e0aa800d02fa 0x8f41e788a91159))))) (q (q (q (q (w 0x87c00f425584e6 0x87e00a88b317ae 0x1f0410f82410ddd 0x36406982550483) (w 0x12642be86030256 0x34453f87990f8a 0x12e40688a7f0f96 0x72c0aa817d01ee)) (q (w 0xa0e02f87ca84cf 0x13f202fc4b900bd 0xbcc2af860f176a 0x90425c88710dc6) (w 0x17c4ad812b06be 0x3425c84730506 0x5540be80f704ce 0x268c59f405f8396))) (q (q (w 0x9041a885088483 0xf3c45681d30cea 0x15f40d784f3047a 0xb2c38e424184e6) (w 0x99e51887b90202 0x4ac24c821f01c5 0x12ec120857d0e26 0xb2c518810104ce)) (q (w 0x126410f4101963a 0x3dc080805e843f 0x17e0e5815502fa 0x31a07bc8871725) (w 0x110c56f85c90816 0x17c25c87bf092a 0x40655987dc818f 0x31c3f28155801a)))) (q (q (q (w 0x126416d40c780be 0xc7c2dd8abe82fb 0x54095814f0916 0x87c1ab86f28397) (w 0x1f6c133c7110256 0x2f345c942838726 0x3dc1e788ad06ca 0x1f7c00687dd0506)) (q (w 0xa0e13983930f42 0x70401b86cd0511 0xa0c06541c1909a 0x31e02f80c70596) (w 0x1724199862102f9 0x32c3f28adb0fb6 0x40a063c05f018e 0x17c3f141038292))) (q (q (w 0x23400f405f818e 0x1ba45eb8a80818f 0x2d6c374417d9646 0x3742e481cb0507) (w 0x22cc0e041cb8e0e 0x15140be81cb0772 0x5f600a87070b92 0x234219889f07f9)) (q (w 0xa0c07b83611502 0x3de3c680cb01ba 0x1b342dd85750475 0x53c244848b0426) (w 0xa0c00a88b30256 0x5f407b80cb01ba 0x1e2c38385c90972 0x7645f540f78f0e)))))) (q (q (q (q (q (w 0xb1424c80f6829f 0x1e5a07bc05f02d2 0x5f6006805f073e 0x5f20e0c87b0e19) (w 0x183a07bc0f7058a 0x962f4814b004a 0x4ac4eb89910f3d 0x52e0c988b30656)) (q (w 0x1c6c59186fb17ae 0x52405d417d8fc6 0x9404687fb02c2 0x1bec0c983190296) (w 0x5f40a584330177 0x1e5425c8b230df6 0x3dc3f1871b00be 0x16e02d873282fb))) (q (q (w 0x16a0e5c49315c5 0x72c14b80370656 0x130c3e481890886 0x16e25c805f0f2a) (w 0x16c4eb8493108d 0x200426187c90886 0x3dc25c87e302fa 0x200426187c9118a)) (q (w 0x16e07b87e302fa 0xb2c02f87950586 0x18c3f6405b80b6 0x16c0bb801b1002) (w 0x2934086405f8f2a 0xb3418b80450c66 0x1f2406e817f027e 0x1fe402d847300be)))) (q (q (q (w 0x1f8c38d81cf0f2a 0x26c26a837880bf 0x18e00a8329014e 0x6c3f6805b1229) (w 0x2ea053c1771002 0x52c26d843317ae 0x1f2406e8b5b0df6 0x17c3ca80a70fc6)) (q (w 0x2ea43f640bb8e36 0x6845fb807e81ef 0xa6404d80930b1e 0xd34431832904fe) (w 0x540c9812b0656 0x187c10682f301ee 0x2d6c37d80bb1002 0x1f8c02d87c901ba))) (q (q (w 0x1c6c02f8795014e 0x22c12d81e080ff 0x107c04f81750166 0x275c366809b0862) (w 0x22e00a81870f3e 0x22a04dcbd701ed 0x414032809b1166 0x200419982cd027e)) (q (w 0x3745ad86fb11ba 0x17c02d87e302fe 0x1fc38d80a70f92 0x2a44026803680bf) (w 0x110c2e888c514da 0x2d2400f40658926 0x22e00a822080ff 0x209204dc0150621))))) (q (q (q (q (w 0x5443140a7802a 0x2ee00a86cc8167 0x193a07bc015065d 0x5422c414b802a) (w 0x5f600a82e882ef 0x3820d0c0150a81 0x540a140e1802a 0x72e00a83788287)) (q (w 0x11220b8c01502e1 0x5402b420d802a 0x88600a83cc80af 0xf212dc0150811) (w 0x54092403d802a 0x5600a823a824b 0x1e5211dc11900bd 0xa1e02f827f8586))) (q (q (w 0x39c12d80710a1d 0x5142748a6f0f3e 0x61408c84651166 0x77402f42898936) (w 0x50409087b68517 0x7b40ad412180ea 0x5144008b6b05fa 0x13a43cf81210512)) (q (w 0x17440c284651692 0xccc311828b0476 0x17c24d87e3050e 0x26c397808a80bf) (w 0x4d40fa4121829e 0x103c243414f83a6 0x298c1cd80c90176 0x110c4e983710816)))) (q (q (q (w 0x32c02f40c98932 0x8ee5b387e482b7 0x1354183841503f1 0x34162878e83f3) (w 0xa26162878c850f 0x87a145c1691215 0xb6c30e82830256 0x1e1a141c5c90932)) (q (w 0x242c30e828301ba 0xa0e24c85c905b6 0xa241628ba90f0d 0xa4406e86008523) (w 0x7e2141c28b0506 0xdc45af85450932 0xa220fcc5ed0816 0x7e60fc85dd1226))) (q (q (w 0x12642e4852b05b5 0xb1450142898bda 0xa0c0fc85ed0512 0xb143c541f99046) (w 0x56c02f805b03f2 0xb34082821e83f3 0x5fc06e8b5b0dee 0x41600687150f86)) (q (w 0x11fa0afc21f02bd 0xcfc190857d0b46 0x57c499821f84e6 0x188406481050256) (w 0x12642e482db0a8a 0x2e8c3e140c98666 0x1f9c5b387f702d2 0x1852082c00d0e2a))))))) (q (q (q (q (q (q (w 0x12640bf812b043e 0xf0c096415f8afa 0x75433586a70482 0x8f41e788ad03a6) (w 0x324082815f0e26 0x16c2398a3104e6 0x3260fc805f02b6 0x21611d808504cd)) (q (w 0x954016806b0ba9 0x19242378af70e8a 0x22b40e981d50cd6 0x1f6c0d7823d079e) (w 0x11cc518800d0fba 0x7e4064808504e6 0x1c4402d805f02b6 0xbc45dc402d8192))) (q (q (w 0xb2c016405b8dd2 0x1314050402d80be 0x141202fc5dd097a 0x1ed44ec83eb07ce) (w 0xb43eb81ff0ff2 0x1f5c3d98c1909e6 0xe5400d87ed005a 0xd43fa802d1002)) (q (w 0x21601687d71002 0x1f8a050c1cf0f29 0x3262f6818301ca 0xbe4180805f0fc5) (w 0xb9c3da87f91312 0x28408a80c90fda 0x27fc3f6405f810a 0x32617e85ed0306)))) (q (q (q (w 0x1c6c3e480dd0199 0x15a45f6880681cb 0x131c25f86af01ca 0x1fe43da80c90f92) (w 0x214173805f010a 0x24cc4c380a080bf 0x51c5738326810b 0x1a4c343857d10da)) (q (w 0x1ecc3fc87b50d02 0xe5400d87ed010a 0x306401687d71002 0x1f8c00d87ed102a) (w 0xd43fa857d072a 0x21601687d71002 0x1ed43578bed10d9 0x6c3f683cf0ff2))) (q (q (w 0x1fb43d9802d072a 0xb43eb83950036 0x1fb440a87e28143 0x15f41ca80a10036) (w 0xb43eb80350fea 0x1fd460c80851002 0xb43eb8801006a 0x60c48987ec8037)) (q (w 0x1f22042c5dd0bda 0x1f5c38d8085121a 0x6e00d805f005a 0x17e403818b1091) (w 0x194a042c2190025 0x15cc04840a183be 0x9fc00d40918ae2 0x39626c81a08193))))) (q (q (q (q (w 0x231407a88b50289 0x61408b87c9105a 0x4145ec81fe820b 0x32400d802d0fae) (w 0x5c3f7401b8fc6 0x1ac60d40c98e3a 0x298c020801e820b 0x32e065801a8083)) (q (w 0x292208ac2c50035 0x24cc2d3881509ba 0x15f423789df1832 0x1e2c00481af0f22) (w 0x1e34016800d0f1e 0x6c24e83dd03de 0x4543cb84d90196 0x4b44e18706825b))) (q (q (w 0x7fc30081150f2e 0x456016801b0012 0x29e0ec809b014d 0x7a096c5e30d5d) (w 0x36408241478862 0x11bc4928c0b0c62 0x7bc02187e7035e 0x1fc424e83dd0162)) (q (w 0x2ebc26c800d0f52 0x2f8c099851e8163 0x28c4574827302fe 0xb400480b1020b) (w 0x2c608a80cb0036 0x240068baf0fed 0x7ba099c01b005a 0x414099415b95c6)))) (q (q (q (w 0xb400d80090162 0x28d2058c1150196 0x22b451081d31832 0x1f6c0d7823d0f66) (w 0x1e84139849d02b6 0xb400687dd0012 0x2c400d87e509b2 0x55a058c1150196)) (q (w 0x6c0068715001a 0x7dc01487448267 0x74c2b1866f0d3a 0x8f41e788ad1442) (w 0x28c40a18713035e 0x20bc26c827302b6 0x45406581330036 0xb400d800903fe))) (q (q (w 0xb2c00d40298162 0xa605880290e3a 0x54a058c52909d5 0xa43e5800d175e) (w 0xb400d800903fe 0x1efc08a80cb020a 0x6c00481ff0052 0xb2c1754105805a)) (q (w 0x7fc01487cb020a 0x26016801b0012 0xda014c46f01e5 0xa1a003c00700ee) (w 0x240658ab302c6 0x6c00481550036 0x2acc0068c6c805b 0x26004802d0036)))))) (q (q (q (q (q (w 0x225a006c1790f35 0x2b44357401b979a 0x245433984c5097a 0x2b02016c5dd05f2) (w 0x13840944077844e 0x3ce2b587f68197 0xaa2082c6470f31 0xaa208ac6c7056a)) (q (w 0x148a094c8111796 0xa34099c521009e 0x54e13e82a50b56 0x1e6a08ac0770229) (w 0x15f408a415584fa 0x198c37f88d2822b 0x17c084821a82af 0x56e2ee82ef0732))) (q (q (w 0x224c5f683eb0031 0xbf41ce888f03d6 0x57e007822c8033 0x2423980a101e5) (w 0x5a60e7878e82c7 0x177417189f503e9 0x6862a882d68307 0x4d609a83250c71)) (q (w 0x1420eac8210fc9 0x1682028c1370262 0x16820ecc405049a 0x2aea0f5ca351346) (w 0x7ac282827907ce 0x19e433a8859146a 0xc9c44041eb8cd6 0x1a3c15285ab03d6)))) (q (q (q (w 0xa34568866b0f5e 0x4fa0f5c2a50b4e 0x13fc15341ef808a 0x7be0f7813883f3) (w 0x1f3410dc1cd0a69 0x1f742bd821f83be 0x1a2418282a4844f 0x305c44086af0b4e)) (q (w 0x268a116c2090aaa 0x169c2f182a50e96 0x8b4123859f0c2a 0x8262c288150412) (w 0x1aa41c080510161 0x3741e488f30e62 0x91c2cf8423134a 0x824525824b049e))) (q (q (w 0x1662028c585102a 0x186a104c5631512 0x13dc41e423b88aa 0x9f2120c78f047b) (w 0x239c0f588770af6 0xe340e682410f1a 0x1e1a0f5c7890f1e 0x7ac06880dd0e3e)) (q (w 0x1e320f5c7970f12 0x1e2c0f58051047a 0x42028c1cf0f1e 0x4609c813f03de) (w 0x16620f5c5e31345 0x2fd433a8405134e 0x3cc032895a847b 0x394053825e8483))))) (q (q (q (q (w 0x1ef43ec86f109b2 0x15ec12081df0436 0x18540f584ec814f 0x3740538bf50cea) (w 0x18cc467801101a2 0x5fc31183170c76 0x29e00483330ba6 0x158c0fc84270259)) (q (w 0x3042cd859f185e 0x43413b8069051e 0x4e4319863b0022 0x4b632c81ef027e) (w 0x7ae3df898b0f99 0x19bc113826f0259 0x4b605380ad0ce6 0x7e6053821f0fb9))) (q (q (w 0xbcc19a892715dd 0x188c304421b8c36 0x8241b385050abe 0x168c10d82a30372) (w 0x18545b888550bb6 0x1f940f587bf0832 0x15ec00483330ba6 0x19d433786a30cb2)) (q (w 0x3640fc857b17ea 0x29c3ee812d01ba 0x2c62028c051015e 0x21dc42885c107f6) (w 0xe340ef87ab0256 0x109442c40a7839a 0x1465188050825b 0x191c00381250f31)))) (q (q (q (w 0x5443ce838d1272 0x248c35741258f52 0xa020a8c9c91326 0x14c00f41b98b4e) (w 0x14e4c584e109be 0x58a028c12500a1 0x2423980f3039a 0x1f0a028c05102c7)) (q (w 0x7ae06880dd0e3e 0x5a417d819d0fb9 0x6763fb81eb0d8e 0x17040fcc0f71459) (w 0x73411181df03f6 0x676028819d071a 0x4820efc1cf0f11 0x231401b808901fa))) (q (q (w 0x69c1ea40fd830e 0xf1c15483610f9e 0x3f43de80dd1332 0x9b437880830432) (w 0xd40ef82fb0446 0x240ce80f300a2 0x1440b187d880a3 0x13844c84051833a)) (q (w 0x72c4f381c682c7 0x10cc046817102c2 0x22cc0b18391003e 0x62418c812b0656) (w 0x1e3c3ee8b5b0dee 0x78a0cec1eb00a2 0x43410e828f0182 0x1f0c31986a1008a)))))))) (q (q (q (q (q (q (q (w 0x2dc3d88139027e 0x6743ee817f041a 0x28c402887a903d6 0x124c0b5419d88e6) (w 0x10cc0a3416b8886 0xa345688826828f 0x2ea40f1c2a90b4e 0x5d20f5c1af1726)) (q (w 0x2fdc286841d09c2 0x1bbc0f586f482eb 0x27a41bf41fb820a 0x9404680b302c2) (w 0x58c0a38391003e 0x6240ba81fb0432 0xc64095832b1166 0x58c1c8402596b6))) (q (q (w 0x260c377821908fa 0x6240ba87c1035e 0x37418c812b0656 0x174c0f4802501a2) (w 0x129a012c0091462 0x4f401b8375042a 0x14341f184110832 0x1f6c27b8bf70a76)) (q (w 0x941c6800900c2 0x9445bd402582d6 0x178c2768b4109d6 0x3045c981990b5e) (w 0x4fc022808f051e 0x1a840ca87b10272 0x1160bf80b70d6e 0x23c03382730a3d)))) (q (q (q (w 0x23e0bf804501a6 0x940b581051462 0x7ba059c19d00a2 0x203415288d3066e) (w 0xf044bf85ad087a 0xefc0ec81ad077a 0x19bc35a8663036a 0x28c413980af0ce6)) (q (w 0x1efc0cac0ad06ae 0x1efa0dac16b020a 0x5ac05981b501ba 0x96028819d004a) (w 0xefc14e806b1779 0x6a4101826b03ee 0x6a4237816b020a 0x960128051033a))) (q (q (w 0x11bc03580671011 0x80c13581f703e2 0x7ac3f740b38352 0x1ff4095832b02ea) (w 0x1bf43cb87b90326 0x142c3e580dd16b6 0x9402887f70fca 0x9402887b90166)) (q (w 0x11431e819482d7 0x142c3e580dd02d6 0x943dc87fd0fee 0x1364042402580a2) (w 0x1ef45ad86f10632 0x59404380a4808b 0x136404281890de2 0x1ef402280d10632))))) (q (q (q (q (w 0x3cc01a87cd0f12 0x11602880250012 0xdc2ff829b02f9 0x15448380e101f2) (w 0x1f3c27b853b094e 0x62419581a7035e 0x239202ac2190632 0x21606e82a703c6)) (q (w 0x1f3c25c8bad07a9 0x2140d381af00aa 0x11406e8b5b0de2 0x1443c487cd0166) (w 0x3cc01a87d30f3a 0x23a022c009004a 0x1143e6879d0fa6 0x94079803500a2))) (q (q (w 0x13540b840358012 0x1ec0ae809f028e 0x231418380370112 0x1bf4022c219031a) (w 0x9407982391646 0x75401a87970012 0xd400480250fb2 0x5fc259820e80ab)) (q (w 0x14402a81d500f7 0xd43ec87fd0f72 0x54a012c009004a 0xe0a01ac57d022a) (w 0x8b433f86950092 0xd403784290846 0x1e1a028ca31022a 0x14406e8055839e)))) (q (q (q (w 0x77c1068025020a 0x7fc0e7833a80a3 0x146004805108e6 0x1e8c0b6814d003d) (w 0x49c039809300c6 0x624195801303da 0x1bc413a8bb88027 0x15f426c83190026)) (q (w 0x94002820d0f12 0x40a009c0510012 0x5940e5816113d2 0x58c1c8801f011a) (w 0x6244598319028e 0x1bbc4b98bb880c7 0x1e1c095832b00c6 0x9402880130afa))) (q (q (w 0x1bc214822e810f 0x1be2be827d04ca 0x6b40378c530549 0x37408a8085035e) (w 0x28c4082808700df 0x21601280510026 0x21e082806f0f79 0x114c49981d30371)) (q (w 0x76c60c861b0966 0x21c22683db175e 0x28c4042857d020a 0x4e01280510026) (w 0x30bc2798aa90385 0x440868069051e 0x18cc35586590cc6 0x7bc339866f0c76)))))) (q (q (q (q (q (w 0x2b45d38139027e 0x34438f401182fe 0x28c423981350022 0x31a028c0250026) (w 0x2d407b812102c6 0x22cc0418187028e 0x4437780d10256 0xc5c0578151119e)) (q (w 0x144082847302fe 0x14601280131462 0x10c072821301f9 0xc5c46786310de2) (w 0x34c00480050f3a 0x4d400880d101b2 0x14462800702fe 0x37400840078012))) (q (q (w 0x306405840698f7a 0x1a40ff80839886 0x1c082817f026a 0x28c402880250026) (w 0x108c255823c800f 0x26342cf82fb0852 0x2dc35582730afa 0x28c40bf826300a3)) (q (w 0x11cc0038013004a 0x1a4106810480d3 0x98c03d805080d3 0x1e72028ca3102fe) (w 0x24034805101d6 0x1e0038013004a 0x122409183dd006d 0x124c0c8803d109a)))) (q (q (q (w 0x8ec01a40139642 0x25a201ac0090afa 0xf606e8049042e 0x4c3df80dd0069) (w 0xd6004858b1462 0x240308c050fb5 0x42c1de836880a3 0x1a633988490d42)) (q (w 0x2160e983d7032d 0x4035814f02a9 0x2fca043c1150afa 0x1a6518827d00d2) (w 0x1a2042c57d0109 0x21c042827d1022 0x28c406e857d022a 0x11cc01a80510f7e))) (q (q (w 0x562034c0090b16 0x6bc5c982a9051a 0x1efc06e8a3100d2 0xd4042858b00a2) (w 0xe0a01acb1d0012 0x1460998ae10b0e 0x408680270b56 0x19cc35586330006)) (q (w 0x28c4056866b0cc2 0x24f40cf85248003 0xa3c31880038092 0x195c0008c2f0b56) (w 0x2b451886730c5e 0x26fc5c0813a8003 0x16ac14781b30006 0xbec0bd82a50552))))) (q (q (q (q (w 0x142000c001174e 0x19ac33086730d56 0x1c00987be8007 0x1624192861a8027) (w 0xf41e38002804f 0x3742f8800109e6 0x11cc51880270026 0x60128007006a)) (q (w 0x1c000858b0011 0xd419985d303d2 0x2401280070f42 0x403287ca8003) (w 0x256408a804e8007 0x7cc4d784530bca 0x76c60c893310da 0x1ff43dc83db175e))) (q (q (w 0xc3ec84b3089a 0xa02003c0250002 0x21c08a81d3179a 0x1ff403d83db10da) (w 0x306422940138f72 0x12cc2268baf03b6 0xc3ec80070026 0x9400087fd0f72)) (q (w 0x40e787968007 0x1c09a8010800f 0x6dc06e80010ffa 0x1ba003c0250006) (w 0x942008c7b90ffa 0x18c40d784c10182 0xa40f786a1043a 0x5fc1668a1f016e)))) (q (q (q (w 0xc06e80070022 0x43fe87b9004a 0x25a000c0010fca 0xe4f4803700e6) (w 0x5a40e6805303bd 0x132c118805e800f 0x2b6445740119462 0x117c12e80cf005e)) (q (w 0x130c12480330876 0x28c4003805511b2 0x152009c0010bba 0x1e00980dd000e) (w 0x192a009c2310415 0x212447989ff160a 0xbbc568815b0402 0x3642ee807d15d2))) (q (q (w 0x6840c588070026 0x492003c001000e 0xccc545803915d2 0x45598001000e) (w 0x414032879c800f 0x961998a8b0072 0x1e2a013c4c50ccd 0xe12014c007039e)) (q (w 0x10fc1cc84750212 0x133c094402f8786 0x1adc01784c901ba 0x2d8c17785670d56) (w 0x5e444789ff1126 0xccc54582fd0bba 0x400380291566 0x1f3403287be8067))))))) (q (q (q (q (q (q (w 0xcc00380dd006b 0x140c0bc8128807b 0x28c406689990552 0xd417e84cf0996) (w 0xcc0008029000e 0xb9c60a4007807a 0x132c51880ad02f2 0xbf406e864701de)) (q (w 0x9403287cc8053 0x2f240108526804b 0x161412587d100ce 0x1bc442480450306) (w 0x1e245ad8ad1100e 0x942ee879d0f9a 0x19411884cb1462 0x2624108802c8043))) (q (q (w 0x201a016c5dd05de 0x157c11440339092 0x192c59484b9034e 0xd61b8805f04c2) (w 0x1e743e6802d0f9e 0x1942ee82ef1462 0x86012802101a2 0x1f72012c0dd03f9)) (q (w 0x943ed8ab302ea 0xa43c581890656 0x843e687bf0256 0xa655987c2804b) (w 0x624095832b02ea 0x3743de87870f82 0x9401c802d0022 0x1c01081051462)))) (q (q (q (w 0xbf400640118002 0x18c40358156801b 0x19bc54d81990946 0x8c400986730cea) (w 0x1774177855d001a 0x62010c4b50316 0x6617e898d026e 0xbbc03080350fb5)) (q (w 0x34400787bf0bba 0x2457481a10032 0x6657481a10042 0x11ec11a85930d31) (w 0x4c409b8b290732 0x201c00980330966 0x7140c582d700f6 0x177417781a10032))) (q (q (w 0x40088ae905ce 0x169c1774001800e 0x51c00140078cca 0x460eb80368007) (w 0x2bc2d3809d009d 0x2fd41ed81f31266 0x1c1c05387150afa 0x43878717039e)) (q (w 0x6600087108027 0x308c00981cd0141 0x4009815f0002 0x120c01b40138012) (w 0x1064071813d038e 0x14342bd841103ce 0xe3429d8bf709de 0x8600980010032))))) (q (q (q (q (w 0xb438985dd183a 0x6400987170016 0xccc0f440258002 0xce00980090ba6) (w 0x15ec0e8880f0a6d 0x18c4b780e3115a 0x4c1c685d10256 0x83401987070656)) (q (w 0x400c80250e3a 0x298c0a383b0806b 0x9f400d40398926 0xe43868033007e) (w 0x148c1b0837b01c6 0x1d144ef857d052a 0x1c540f284f3044a 0x2c2e98713006a))) (q (q (w 0x4c00480190e2e 0x6e00080250e3a 0x1cf40a3830d006d 0xdc453180410176) (w 0xd62498b2116be 0xcc383832b00c5 0x15f407180350256 0x4c00c80210e2a)) (q (w 0x9438e85d10036 0x6e000870f0002 0x9c227859509cd 0xb5c38986750af6) (w 0x2c01682e70316 0x192c00380190e2e 0x4c007870d0caa 0x24000801b02be)))) (q (q (q (w 0x240af8c230b9e 0x774000c0010036 0x464232807e800f 0xb0c00040138936) (w 0xbec09640198f12 0x8614280008037 0x1f2c04d80ab0c1d 0x60420086fc804b)) (q (w 0xecc21084ed0c46 0x36c012845d06c2 0x1c400685c3086e 0x1d453681ed09fa) (w 0x3c4110825b0086 0x4bc00585d301ce 0x1194518811f0012 0x18f400085d10026))) (q (q (w 0x194010800701a2 0x116c00a8796804b 0x170c21b80db11b2 0x1d453684fd00e2) (w 0x39c078822104b6 0x42e88013023e 0x943c3802101a2 0x26c307401580ca)) (q (w 0x170c3f280db09b6 0x29b427e8071001a 0x2fbc0a0825b0086 0x4bc00580e701e2) (w 0x17440098a31023e 0x1c068863d0002 0x3600a878b0042 0x32009c3210151)))))) (q (q (q (q (q (w 0x416180010936 0xc8c25e816e801b 0x201c16b888f1126 0xbf4000812f0016) (w 0x40a187d8802b 0x8600687bd001a 0xbd400d84c10855 0x60405c89c904c6)) (q (w 0xec003812f0016 0xda00dc00d0002 0x12340a4840f00f2 0x264129817702da) (w 0x45c00682130662 0x8cc0f040258002 0x52c1c887a3013e 0x45eb8081004a))) (q (q (w 0x242e98623000e 0x6140188333004b 0x8422887d30036 0x9e000800d0fb2) (w 0xd1c14780d7054d 0xfc47d81f7008e 0x6c0138167035e 0x1f4c000812f04e6)) (q (w 0x2401080070fb2 0xb0c121401b801a 0x8422887d90036 0x1a00dc001001a) (w 0x8600d82fd0172 0x9e1b9811d0099 0x127c0408145021e 0x84378818f01ea)))) (q (q (q (w 0x1ef2010c00d0002 0x6c006802117b2 0x4006803b0032 0x1427d80c88033) (w 0x409780090032 0x28dc34e83e88037 0xbd412580470cde 0x153445681f705f6)) (q (w 0x8fc00782710172 0x6bc00480190666 0x9c08d4021800e 0x127c04081450222) (w 0x8437e818f01ea 0x1401d801b0fde 0x4004800d0032 0x400a803a8037))) (q (q (w 0x6e00d8015801a 0x20d408b88c50755 0x4161818501ea 0x6c0048019001e) (w 0x28dc60c8a868037 0x7dc023820705f6 0x1f040d788fb037a 0x2bc5198031004a)) (q (w 0x401d8c47030a 0x1f2c19987c5001a 0x2400c800f0036 0x1e00a800704e6) (w 0x1c00082c3095d 0x600680090036 0x1e00086230685 0x2600082bf1009))))) (q (q (q (q (w 0x1f62003c5d3000d 0x3ca006c00102e6 0x1ee4228801d0106 0x5c38e817f0ffa) (w 0x1f94000800d08e6 0x342408796801b 0x964048400d8002 0x59400480030b86)) (q (w 0x2b0c5b9834916da 0x1b41a181a30312 0x418c837109b2 0xd0a001c00d000e) (w 0xc0df40078002 0x17423840038002 0x1b415f886f0012 0x1b440e800109b2))) (q (q (w 0x11b2004c00109b2 0x15c0d285bf00da 0xc1bb83710a8a 0x1274004400d8002) (w 0x44a001c00d0006 0xaf438740098002 0x5c611400d8002 0x560008003003a)) (q (w 0x1f4200bc00101bd 0x740018b5f1566 0x30a00cc00100da 0x6400182e115d2) (w 0x4040008015002e 0xe7c0008003003a 0x4001801d0902 0x7c27082568007)))) (q (q (q (w 0xc0c2d8857101f6 0xafc16c85d71656 0x188c00082dd1166 0x95a00ac0030486) (w 0x72416e85b11502 0x543068b2b0ae2 0xc12186230bae 0x120200ac001040a)) (q (w 0x415740198002 0x7e00082928037 0x722010c0010375 0x415f40258002) (w 0xb600080fe804f 0x19b2018c00105b9 0x44d940338002 0xe60008094806b))) (q (q (w 0xaf201dc0010629 0x4025403d8002 0x76000801c807f 0x3ea020c001091d) (w 0x407640438002 0x11e00080a2808b 0x962015c0010055 0x406140498002)) (q (w 0x253403b819a8003 0x26341318bf50b3e 0x5c139802b09f6 0xc3e1804b8afa) (w 0xc014404d803a 0xd2014c04d003a 0x22a026c3231462 0xc401b80db14c2))))))))) (q (q (q (q (q (w 0x8ac026404f803e 0xc8451681d103e2 0x7c1a08263067e 0x13600b82730056) (w 0x253c01e89c90e21 0x2c13982e7046e 0x98c52183a91462 0x14600b802b0052)) (q (w 0x87421e84c704a1 0x1f744a280d50c62 0x5c00e84fb0f42 0x14450f8021150a) (w 0x19bc33986590d3a 0x13ec1d48a4304c6 0x5c0148a310056 0x10c00d4021809a))) (q (q (w 0x12a00dc01f004a 0x743e8857d05ae 0x2acc0ff40218042 0x84014800f0fea) (w 0x1c1a010c02d003a 0x3dc0274025807a 0x16ec0654029804e 0x6c30587e1006e)) (q (w 0xc4013827b002a 0x5631185d10042 0x16c00a8ab30f2d 0x1e3c3c4878b0afa) (w 0x6400b801d0042 0x8400184b0802b 0xb400c801508e6 0x5601c80168007)))) (q (q (q (w 0x1943df803d0e1a 0x54006401b8006 0xc00d800d8f9a 0x2d2c0d5899a8037) (w 0x153405c8321006a 0xda00ec01f04e2 0x61c022802900b2 0x9c018801d0dc2)) (q (w 0x130c0e084210e26 0x13ac276803d0972 0x98c09584511466 0x5400b80030056) (w 0x76001801b1462 0x7e2010c03d0e21 0x88c13481ab1336 0xd44c64027803e))) (q (q (w 0x275422e40298056 0x234c09c843d017e 0x7d40f8806701aa 0xa41918b4e8063) (w 0xc2014c02b04c6 0x19bc139833f0026 0xa42ee8a430ce6 0x28c400f812b004e)) (q (w 0x98c50f87a10fb6 0x74010802b002e 0x92009c0030036 0xc009878b002a) (w 0x3600c8003001a 0x4e0bf81ff0161 0x163ca80050f2d 0x1fba00ac15f0e35))))) (q (q (q (q (w 0x6e00187ed02ce 0x5600a81430081 0x4c3538c19005d 0x29442598c430c52) (w 0x11cc00d87b909e2 0x5400382731462 0x188c002802b002e 0x1240084005801a)) (q (w 0xc844ad8187008e 0x263419f82f30436 0x1bbc25c801704e6 0x8e40158c4709d6) (w 0x7fc00f80050f0e 0x3a2002c00d08e6 0x1e56889ff0b2e 0x2e2b0800b0bba))) (q (q (w 0x1a008c0030075 0x15842ee85ed13fa 0x1400880078006 0xc01e87128023) (w 0x43c6400b8016 0x1c00187a50fd2 0x1400680110016 0x1f92000c019005a)) (q (w 0x340ea87e3007e 0x2172002c0030002 0x6c452885af087e 0x4e2003c6310066) (w 0x1c0838441017a 0x13c43d084f3018a 0x19bc3398473048a 0x1f6c2ee856d04c6)))) (q (q (w 0x1e2c0158a430fbe 0x1e001800d0002 0x12cc31880090045 0x13c43398007146e) (w 0xac521801704c6 0x11cc12287db0ada 0x177422887df0f42 0x34000878b000a)) (q (w 0x1f8a001c0190006 0xc3df800f005a 0x1001a 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  intro h14 h15 h28 h44 h47 h52 h56 h58 h59 h63 h64 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2652720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4165,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1959 37),Z3187⟩,⟨(R u100 Z185 100),Z1219,Z2200,Z3560⟩,⟨Z505,Z1518,Z2551,Z3921⟩,⟨Z797,(R Z1786 u36 36),(R u56 Z2813 56),Z4048⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R Z1075 u69 69) 85),Z2011,(R (R (R Z3314 u112 112) u120 120) u127 127)⟩,⟨Z353,Z1305,(R u100 Z2269 100),Z3639⟩,⟨(R u91 (R u79 Z550 79) 91),Z1553,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1853 100),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R Z4085 u112 112)⟩⟩,⟨⟨Z87,Z1128,(R u57 Z2080 57),Z3415⟩,⟨(R u1 Z421 1),(R u92 (R u91 Z1425 91) 92),Z2340,Z3742⟩,⟨(R u92 Z605 92),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2682,Z4003⟩,⟨Z925,(R u37 Z1875 37),(R u121 Z2943 121),Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2145,Z3500⟩,⟨(R Z480 u14 14),(R u21 Z1452 21),(R u79 Z2426 79),Z3895⟩,⟨(R u78 Z721 78),Z1712,(R u56 Z2764 56),Z4027⟩,⟨(R u91 Z979 91),(R u37 Z1906 37),(R u57 Z3112 57),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u21 Z1050 21),(R u37 Z1974 37),(R Z3205 u122 122)⟩,⟨(R u78 Z284 78),(R Z1230 u120 120),Z2218,Z3603⟩,⟨Z521,(R u78 Z1529 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3926⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z1797 100),(R u63 Z2824 63),Z4069⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1080 21),(R u56 Z2025 56),Z3319⟩,⟨Z385,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2299 u47 47) u173 173),Z3645⟩,⟨(R u79 Z556 79),(R u79 Z1582 79),Z2627,Z3988⟩,⟨Z894,(R u100 Z1859 100),(R u57 Z2926 57),Z4089⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),(R u121 Z2102 121),Z3424⟩,⟨(R u65 Z441 65),(R u92 (R u91 Z1429 91) 92),(R Z2351 u14 14),Z3749⟩,⟨(R u79 (R u78 Z645 78) 79),(R u92 Z1650 92),(R u100 Z2693 100),Z4008⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z3028 121),Z4121⟩⟩,⟨⟨Z152,Z1193,(R Z2164 u122 122),Z3506⟩,⟨Z489,(R u21 Z1464 21),(R (R (R Z2457 u44 44) u47 47) u176 176),Z3903⟩,⟨(R u79 Z764 79),(R Z1735 u36 36),(R u56 Z2768 56),Z4032⟩,⟨Z985,(R u37 Z1911 37),(R u121 Z3138 121),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),(R Z3210 u122 122)⟩,⟨(R Z296 u69 69),(R Z1256 u27 27),Z2222,Z3609⟩,⟨(R u91 Z541 91),(R u78 Z1536 78),(R Z2588 u122 122),(R Z3931 u112 112)⟩,⟨(R u78 Z815 78),(R u100 Z1801 100),(R u56 Z2862 56),Z4073⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1103 85),(R u100 Z2044 100),Z3325⟩,⟨Z403,(R u92 (R u91 Z1369 91) 92),(R u101 Z2316 101),Z3663⟩,⟨Z566,(R u91 (R u79 Z1596 79) 91),Z2642,Z3995⟩,⟨Z899,(R u100 Z1865 100),(R u121 Z2935 121),Z4093⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1144 21),Z2117,Z3446⟩,⟨Z459,(R u92 Z1434 92),(R u78 Z2362 78),Z3810⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z936,(R u101 Z1892 101),(R u121 (R u91 Z3041 91) 121),Z4126⟩⟩,⟨⟨(R Z164 u36 36),Z1199,(R Z2169 u122 122),Z3522⟩,⟨(R u78 Z496 78),Z1496,Z2488,Z3908⟩,⟨(R u79 Z773 79),(R u100 Z1752 100),Z2796,Z4039⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z3168,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1064 85),(R u101 Z1998 101),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z334 79),(R u121 (R u91 Z1274 91) 121),(R u100 Z2257 100),Z3613⟩,⟨(R u79 Z545 79),(R u78 Z1542 78),(R Z2593 u122 122),Z3935⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1845 100),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4081⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),(R u57 Z2067 57),Z3351⟩,⟨(R u1 Z408 1),(R u92 (R u91 Z1421 91) 92),Z2329,Z3670⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1614,Z2675,(R Z3999 u112 112)⟩,⟨Z906,(R u100 Z1869 100),(R u121 Z2939 121),Z4099⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1168 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3491⟩,⟨Z473,(R u92 Z1440 92),(R u78 Z2374 78),Z3823⟩,⟨(R u78 Z709 78),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),(R Z3099 u122 122),Z4131⟩⟩,⟨⟨Z178,Z1203,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3546⟩,⟨Z501,Z1507,Z2537,Z3913⟩,⟨Z777,Z1763,(R Z2803 u120 120),Z4043⟩,⟨(R u92 Z1017 92),(R u101 Z1939 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1044 21),(R u37 Z1961 37),Z3193⟩,⟨(R u100 Z186 100),Z1220,Z2209,Z3598⟩,⟨Z509,(R Z1521 u14 14),Z2560,Z3922⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1787 u36 36),(R u63 (R u56 Z2814 56) 63),Z4065⟩⟩,⟨⟨Z35,Z1076,(R u56 Z2019 56),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩,⟨Z372,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3641⟩,⟨(R u79 Z551 79),(R u63 Z1557 63),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3983⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1855 100),(R u57 Z2923 57),(R Z4086 u112 112)⟩⟩,⟨⟨Z88,Z1129,(R u121 Z2093 121),Z3417⟩,⟨(R u65 Z434 65),(R u92 (R u91 Z1426 91) 92),Z2341,Z3745⟩,⟨(R u92 Z607 92),(R u92 Z1637 92),(R u100 Z2683 100),Z4004⟩,⟨Z926,(R u37 Z1879 37),(R u121 Z2944 121),Z4117⟩⟩,⟨⟨Z139,Z1187,Z2150,Z3501⟩,⟨(R Z481 u14 14),(R u21 Z1456 21),(R (R Z2429 u112 112) u127 127),Z3899⟩,⟨(R u78 Z722 78),Z1729,(R u56 Z2765 56),Z4028⟩,⟨(R u91 Z980 91),(R u37 Z1907 37),(R u63 (R u57 Z3117 57) 63),(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u21 Z1052 21),(R (R Z1983 u47 47) u167 167),(R Z3206 u122 122)⟩,⟨(R u78 Z287 78),Z1235,Z2219,Z3604⟩,⟨(R (R Z533 u15 15) u27 27),Z1530,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3927⟩,⟨(R u79 Z808 79),(R u100 Z1798 100),Z2851,(R Z4070 u112 112)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1081 21),Z2026,Z3321⟩,⟨Z400,(R u92 Z1325 92),(R u101 Z2304 101),Z3649⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z1585 79) 91),Z2630,Z3989⟩,⟨Z896,(R u100 Z1861 100),(R u57 Z2927 57),Z4090⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),(R u121 Z2106 121),Z3427⟩,⟨(R u65 Z447 65),(R u92 (R u91 Z1430 91) 92),(R Z2353 u14 14),Z3756⟩,⟨(R u79 (R u78 Z647 78) 79),(R u92 Z1651 92),(R Z2695 u120 120),Z4012⟩,⟨Z930,(R u101 Z1889 101),(R u121 (R u91 Z3029 91) 121),Z4122⟩⟩,⟨⟨Z155,(R u56 Z1195 56),(R Z2166 u122 122),Z3517⟩,⟨(R u78 Z491 78),(R u85 Z1475 85),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3904⟩,⟨(R u79 Z765 79),(R u100 Z1749 100),Z2770,Z4035⟩,⟨Z989,(R u37 Z1913 37),(R Z3155 u127 127),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1060 85),(R u101 Z1995 101),(R u63 Z3226 63)⟩,⟨(R u79 Z331 79),(R u121 (R u91 Z1265 91) 121),(R u100 Z2251 100),Z3610⟩,⟨Z542,(R u78 Z1538 78),(R Z2589 u122 122),Z3932⟩,⟨(R u78 Z817 78),Z1809,(R u56 Z2863 56),Z4074⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1105 85),(R u100 Z2050 100),Z3326⟩,⟨Z404,(R u92 (R u91 Z1372 91) 92),(R u101 Z2317 101),Z3665⟩,⟨Z567,Z1606,Z2644,Z3996⟩,⟨Z900,(R u100 Z1866 100),(R u121 Z2936 121),Z4094⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1156 85),Z2124,Z3469⟩,⟨Z462,(R u92 Z1437 92),(R u78 Z2365 78),Z3814⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z4019⟩,⟨Z943,(R u101 Z1894 101),Z3052,Z4127⟩⟩,⟨⟨(R u100 Z174 100),(R u56 Z1200 56),Z2170,Z3524⟩,⟨(R u78 Z497 78),Z1500,(R u57 Z2490 57),(R Z3909 u112 112)⟩,⟨(R u79 Z774 79),(R u100 Z1753 100),Z2797,Z4040⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z3178,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1065 85),(R u101 Z1999 101),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z335 79),(R u121 (R u91 Z1277 91) 121),(R u100 Z2258 100),Z3632⟩,⟨(R u91 Z546 91),(R u78 Z1543 78),Z2594,Z3937⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1846 100),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1109 85),(R u57 Z2070 57),Z3357⟩,⟨(R u1 Z411 1),(R u92 (R u91 Z1422 91) 92),Z2330,Z3689⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2676 100),(R Z4000 u112 112)⟩,⟨Z908,(R u100 Z1870 100),(R u121 Z2940 121),Z4100⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1170 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3495⟩,⟨Z474,(R u92 Z1446 92),(R u78 Z2375 78),Z3854⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨Z968,(R u101 Z1901 101),Z3105,(R Z4133 u112 112)⟩⟩,⟨⟨(R u100 Z180 100),Z1213,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3551⟩,⟨(R u78 Z502 78),Z1511,Z2541,Z3915⟩,⟨Z794,Z1765,Z2806,Z4044⟩,⟨(R u92 Z1024 92),(R u101 Z1941 101),(R (R Z3182 u64 64) u190 190),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1045 21),(R u37 Z1970 37),Z3198⟩,⟨(R u100 Z187 100),Z1222,Z2211,Z3601⟩,⟨Z512,(R Z1524 u14 14),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3923⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1788 u36 36),(R u63 (R u56 Z2815 56) 63),Z4066⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1077 21),Z2020,Z3317⟩,⟨(R Z379 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3642⟩,⟨(R u91 Z554 91),(R u63 Z1562 63),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3984⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1857 100),(R u57 Z2924 57),Z4087⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1130 21),(R u121 Z2096 121),Z3420⟩,⟨(R u65 Z437 65),(R u92 (R u91 Z1427 91) 92),Z2343,Z3746⟩,⟨Z613,(R u92 Z1639 92),(R u100 Z2687 100),Z4005⟩,⟨Z927,(R u37 Z1882 37),(R (R u121 Z2945 121) u122 122),Z4118⟩⟩,⟨⟨Z141,(R u56 Z1189 56),Z2152,Z3503⟩,⟨(R Z484 u14 14),(R u21 Z1458 21),Z2450,Z3900⟩,⟨(R u78 Z723 78),Z1732,(R u56 Z2766 56),Z4029⟩,⟨Z981,(R u37 Z1908 37),(R u63 (R u57 Z3118 57) 63),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1053 21),(R u101 Z1985 101),(R Z3207 u122 122)⟩,⟨(R u78 Z288 78),(R u57 Z1242 57),Z2220,Z3606⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1532 78),Z2583,Z3929⟩,⟨(R u79 Z811 79),(R u100 Z1799 100),(R (R Z2853 u120 120) u127 127),Z4071⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1083 21),(R u56 Z2031 56),Z3322⟩,⟨Z401,(R u92 Z1328 92),(R u101 Z2311 101),Z3651⟩,⟨(R u91 Z558 91),(R u79 Z1587 79),Z2636,Z3991⟩,⟨Z897,(R u100 Z1862 100),(R u57 Z2928 57),Z4091⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),(R u121 Z2109 121),Z3428⟩,⟨(R u65 Z450 65),(R u92 Z1431 92),(R Z2354 u14 14),Z3773⟩,⟨(R u79 (R u78 Z648 78) 79),Z1656,Z2700,Z4013⟩,⟨Z932,(R u101 Z1890 101),(R u121 Z3039 121),(R Z4124 u112 112)⟩⟩,⟨⟨Z158,Z1196,(R Z2167 u122 122),Z3519⟩,⟨(R u78 Z492 78),(R u85 Z1490 85),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3905⟩,⟨(R u79 Z771 79),(R u100 Z1750 100),Z2771,Z4036⟩,⟨Z990,(R u101 Z1932 101),Z3158,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1061 85),(R u101 Z1996 101),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z332,(R u121 Z1268 121),Z2252,Z3611⟩,⟨(R u79 Z543 79),(R u78 Z1540 78),(R Z2591 u122 122),Z3933⟩,⟨Z820,Z1811,(R u56 Z2869 56),Z4076⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1106 85),(R (R Z2061 u112 112) u120 120),Z3327⟩,⟨Z405,(R u92 (R u91 Z1375 91) 92),(R u101 Z2320 101),Z3666⟩,⟨Z570,Z1608,Z2645,Z3997⟩,⟨Z901,(R u100 Z1867 100),(R u121 Z2937 121),Z4097⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1158 85),Z2126,Z3470⟩,⟨Z463,(R u92 Z1438 92),Z2372,Z3816⟩,⟨(R u78 Z705 78),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z4020⟩,⟨Z946,(R u101 Z1895 101),(R u92 Z3096 92),Z4128⟩⟩,⟨⟨(R u100 Z176 100),(R u56 Z1201 56),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3525⟩,⟨(R u78 Z498 78),Z1501,Z2511,Z3910⟩,⟨(R u79 Z775 79),(R u100 Z1754 100),Z2799,(R Z4041 u112 112)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1066 85),(R u101 Z2000 101),Z3303⟩,⟨(R u79 Z343 79),Z1288,(R u100 Z2263 100),Z3635⟩,⟨Z547,(R u78 Z1545 78),Z2606,Z3938⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1848 100),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4083⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),(R u57 Z2074 57),Z3359⟩,⟨(R u1 Z414 1),(R u92 (R u91 Z1423 91) 92),Z2332,Z3690⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2677,Z4001⟩,⟨Z922,(R u37 Z1873 37),(R u121 Z2941 121),Z4114⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1171 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3496⟩,⟨Z475,Z1447,(R Z2376 u112 112),Z3866⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),(R Z4025 u112 112)⟩,⟨(R u91 Z970 91),(R u101 (R Z1904 u69 69) 101),(R u63 (R u57 Z3106 57) 63),(R Z4134 u112 112)⟩⟩,⟨⟨(R u100 Z182 100),Z1214,Z2197,Z3557⟩,⟨(R u78 Z503 78),Z1513,Z2547,Z3916⟩,⟨Z795,Z1782,(R u63 (R u56 Z2811 56) 63),Z4045⟩,⟨(R u92 Z1026 92),Z1957,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1049 21),(R u37 Z1971 37),Z3204⟩,⟨Z247,Z1225,Z2217,Z3602⟩,⟨Z516,(R Z1525 u14 14),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3925⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1796 100),(R u63 Z2823 63),Z4068⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1078 21),(R u56 Z2021 56),Z3318⟩,⟨Z382,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3644⟩,⟨(R u91 (R u79 Z555 79) 91),(R (R Z1574 u15 15) u27 27),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3987⟩,⟨Z883,(R u100 Z1858 100),(R u57 Z2925 57),Z4088⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1131 21),(R u121 Z2100 121),Z3422⟩,⟨(R u65 Z440 65),(R u92 (R u91 Z1428 91) 92),Z2346,Z3747⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u92 Z1643 92),(R u100 Z2689 100),Z4007⟩,⟨Z928,(R u37 Z1885 37),(R u121 Z3027 121),Z4119⟩⟩,⟨⟨Z149,(R u56 Z1191 56),Z2156,Z3505⟩,⟨(R u78 Z486 78),(R u21 Z1462 21),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3901⟩,⟨(R u79 Z761 79),(R Z1734 u36 36),(R u56 Z2767 56),Z4031⟩,⟨(R u91 Z982 91),(R u37 Z1910 37),(R u121 Z3137 121),Z4141⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1057 21),(R u101 Z1986 101),(R Z3209 u122 122)⟩,⟨(R u78 Z291 78),(R u57 Z1245 57),Z2221,Z3608⟩,⟨(R u79 Z539 79),Z1533,Z2586,Z3930⟩,⟨(R u78 Z814 78),(R u100 Z1800 100),(R (R Z2856 u120 120) u127 127),Z4072⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1085 21),(R Z2033 u36 36),Z3323⟩,⟨Z402,(R Z1339 u122 122),(R u101 Z2313 101),Z3661⟩,⟨Z565,(R u91 (R u79 Z1591 79) 91),Z2641,Z3992⟩,⟨Z898,(R u100 Z1864 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4092⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1143 21),Z2112,Z3430⟩,⟨Z455,(R u92 Z1432 92),Z2361,Z3774⟩,⟨(R u78 Z651 78),Z1659,(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨Z933,(R u101 Z1891 101),(R u121 (R u91 Z3040 91) 121),Z4125⟩⟩,⟨⟨(R Z163 u36 36),(R u56 Z1197 56),(R Z2168 u122 122),Z3521⟩,⟨Z495,(R u85 Z1493 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨(R u79 Z772 79),(R u100 Z1751 100),Z2778,Z4037⟩,⟨Z1001,(R u101 Z1933 101),Z3166,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1062 85),(R u101 Z1997 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z333,(R u121 Z1271 121),Z2253,Z3612⟩,⟨(R u91 (R u79 Z544 79) 91),Z1541,(R Z2592 u122 122),Z3934⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,(R u56 Z2875 56),Z4077⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),Z2064,Z3328⟩,⟨Z406,(R u91 Z1393 91),Z2325,Z3668⟩,⟨Z576,Z1609,Z2646,Z3998⟩,⟨Z903,(R u100 Z1868 100),(R u121 Z2938 121),Z4098⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),Z2135,Z3488⟩,⟨Z469,(R u92 Z1439 92),(R u78 Z2373 78),Z3817⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z4021⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),(R u92 Z3097 92),Z4130⟩⟩,⟨⟨(R u100 Z177 100),(R u56 Z1202 56),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3545⟩,⟨Z500,Z1504,(R u121 Z2516 121),Z3911⟩,⟨(R u79 Z776 79),Z1758,(R Z2802 u120 120),Z4042⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1068 85),Z2009,(R (R (R Z3311 u112 112) u120 120) u127 127)⟩,⟨(R u79 Z346 79),Z1296,(R u100 Z2264 100),Z3637⟩,⟨(R u91 Z548 91),(R u78 Z1546 78),Z2613,Z3981⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1849 100),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R u57 Z2076 57),Z3412⟩,⟨(R u1 Z420 1),(R u92 (R u91 Z1424 91) 92),Z2335,Z3694⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u100 Z2681 100),Z4002⟩,⟨Z924,(R u37 Z1874 37),(R u121 Z2942 121),(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z129 65),Z1180,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3498⟩,⟨Z479,(R u21 Z1449 21),(R u79 Z2421 79),Z3868⟩,⟨(R u78 Z720 78),(R u101 (R u65 Z1704 65) 101),Z2753,Z4026⟩,⟨(R u91 Z971 91),Z1905,(R u57 Z3111 57),(R Z4135 u112 112)⟩⟩,⟨⟨(R u100 Z183 100),Z1216,Z2198,Z3559⟩,⟨(R u78 Z504 78),Z1515,Z2548,Z3920⟩,⟨Z796,Z1785,(R u56 Z2812 56),Z4047⟩,⟨(R u92 Z1033 92),Z1958,Z3186,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
