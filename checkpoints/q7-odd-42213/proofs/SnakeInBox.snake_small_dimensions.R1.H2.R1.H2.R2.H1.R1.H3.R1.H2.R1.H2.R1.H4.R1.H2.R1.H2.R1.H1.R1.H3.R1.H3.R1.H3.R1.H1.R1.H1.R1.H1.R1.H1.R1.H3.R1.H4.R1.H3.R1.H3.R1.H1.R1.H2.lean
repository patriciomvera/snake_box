import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2506472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16108052592) (lf 57349) (lf 57349)) (lf 4228243471) (lf 136903762043093) (lf 141303956250849)) (node (lf 13892722831) (lf 8254906427) (lf 486445941139210276) (lf 3277139)) (node (lf 1777813) (lf 97926681115943859833552900) (lf 139104396091621) (lf 1597603)) (node (lf 125905424130181) (lf 7449731143) (lf 2056371) (lf 139650191573046))) (node (node (lf 873787397950718084) (lf 7583703085) (lf 15101288661) (lf 3211529)) (node (lf 1812111379) (lf 139100906021021) (lf 131407277777095) (lf 3252619)) (node (lf 144131132739452940) (lf 56630687883271) (lf 110620845065368920025317422) (lf 16107462768)) (node (lf 11342766245) (lf 62128917192781) (lf 16712130775) (lf 16107724912))) (node (node (lf 2617319431) (lf 12550856883) (lf 1135030266031079580) (lf 3195163)) (node (lf 46732801122309) (lf 17114325179) (lf 8121032807) (lf 123154966773776)) (node (lf 1318945) (lf 630851) (lf 1974385) (lf 1376363)) (node (lf 1433763) (lf 5839151123) (lf 16980598971) (lf 139652204838996))) (node (node (lf 9731907719) (lf 34088551858214) (lf 53332622835744) (lf 3244331)) (node (lf 1252030384766599174) (lf 581699) (lf 1925227) (lf 123155772080156)) (node (lf 417827) (lf 5436448837) (lf 1007699) (lf 131953475846196)) (node (lf 11879686285) (lf 1761367) (lf 69827176415294) (lf 16913268832)))) (node (node (node (node (lf 548871) (lf 2064619) (lf 548871) (lf 548871)) (lf 12819243183) (lf 16711885015) (lf 1157563659344281824)) (node (lf 927837190414786694) (lf 12819325083) (lf 9003056068993060733092) (lf 3342687)) (node (lf 1270064574820999186) (lf 125908377182341) (lf 132507057627309) (lf 14362632278)) (node (lf 1368103) (lf 14027448463) (lf 9224480056518695862450) (lf 14362894422))) (node (node (lf 4630585349) (lf 132503030849705) (lf 14698586269) (lf 3293453)) (node (lf 5570224147) (lf 139100905906333) (lf 9076870068535266394310) (lf 3277179)) (node (lf 12684861595) (lf 127007486173319) (lf 132507192058063) (lf 2064547)) (node (lf 11879653541) (lf 62128917192721) (lf 16577781975) (lf 2064579))) (node (node (lf 4765048839) (lf 1482805) (lf 53332690001999) (lf 3211553)) (node (lf 10537312403) (lf 17114325167) (lf 8121098345) (lf 136349106503696)) (node (lf 1297089471455658000) (lf 12175328519692063703106) (lf 508967238281003056) (lf 2064552)) (node (lf 1925307) (lf 14295916691) (lf 17249050875) (lf 14362173526))) (node (node (lf 11342585993) (lf 12819292327) (lf 17248821409) (lf 3211569)) (node (lf 1237127) (lf 1630403) (lf 1007723) (lf 131951865233436)) (node (lf 1466531) (lf 1712333) (lf 679987) (lf 12214362166)) (node (lf 15906218149) (lf 51682885648406) (lf 1153061709118619838) (lf 15772450916)))) (node (node (node (node (lf 1204357) (lf 16913399920) (lf 1204357) (lf 1204357)) (lf 16040452263) (lf 1117015867454570708) (lf 3227907)) (node (lf 6493974569610265067656) (lf 1548349) (lf 57731273252903) (lf 3244397)) (node (lf 14698127515) (lf 1026937276495052932) (lf 9298240007368015970476) (lf 15302156388)) (node (lf 10847144907794593103878) (lf 1071971074416623758) (lf 16980549861) (lf 15302418532))) (node (node (lf 9463472261) (lf 132503030800529) (lf 15101239453) (lf 3293461)) (node (lf 7748434236364146507923) (lf 8523341883) (lf 9076870068535266164902) (lf 10939924496)) (node (lf 12819112087) (lf 5436399685) (lf 132507191861423) (lf 12215189558)) (node (lf 8560081976655523119240) (lf 132506252353741) (lf 9445854497302812360920) (lf 123159530176596))) (node (node (lf 13355835527) (lf 29140413874196) (lf 69825364418639) (lf 3227941)) (node (lf 10537312389) (lf 4228259873) (lf 136905372803303) (lf 10940022812)) (node (lf 1843361) (lf 1925325) (lf 132507192107185) (lf 13087703092)) (node (lf 4094042157) (lf 8043744303020015894674) (lf 16980484285) (lf 16913186902))) (node (node (lf 86321394720901) (lf 1499305) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 14429905047) (lf 5704884293) (lf 2056427) (lf 1376291)) (node (lf 55528894341157) (lf 15906480325) (lf 2007267) (lf 123157516910646)) (node (lf 8707709976289488437388) (lf 135804250415303) (lf 141304359002361) (lf 139653278580836)))) (node (node (node (node (lf 1335431) (lf 17047715966) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 6376087579) (lf 3318163)) (node (lf 7674638256168252850312) (lf 4094074909) (lf 495453140528414758) (lf 3244399)) (node (lf 18143888236565) (lf 6912925767) (lf 62129856897071) (lf 1925155)) (node (lf 127005875364007) (lf 5436465169) (lf 16443547829) (lf 1925187))) (node (node (lf 13221798021) (lf 3959873587) (lf 16980287693) (lf 3227927)) (node (lf 46732801122323) (lf 69823216705591) (lf 66527500755045) (lf 9664225296)) (node (lf 104464343318678) (lf 57179302821896) (lf 140203773255855) (lf 14362673238)) (node (lf 1433773) (lf 5839167571) (lf 8255135803) (lf 15772319828))) (node (node (lf 7305658333200028598407) (lf 34638307680295) (lf 1843297) (lf 3309863)) (node (lf 14295670933) (lf 4161142816) (lf 1080992019110461608) (lf 10469531676)) (node (lf 15100813457) (lf 1794243) (lf 9445818464107209818288) (lf 125356405981236)) (node (lf 7315234853) (lf 46734747664404) (lf 69827243532351) (lf 15033262176))) (node (node (lf 112710479093893) (lf 2039977) (lf 57731139018789) (lf 3244363)) (node (lf 14429905047) (lf 6778560517) (lf 13429734148749317144652) (lf 12214255651)) (node (lf 99517413531813) (lf 5436465223) (lf 2023635) (lf 15772074038)) (node (lf 7449485359) (lf 1108004270019068054) (lf 141304358904033) (lf 136354877866086))))) (node (node (node (node (node (lf 155653) (lf 16643981419) (lf 155653) (lf 155653)) (lf 7449600047) (lf 14564384981) (lf 1157564759124410592)) (node (lf 11745222791) (lf 4501284810151336230938) (lf 9003074085041039229124) (lf 3211615)) (node (lf 1777825) (lf 125908377247941) (lf 132507057823949) (lf 14227767331)) (node (lf 125906229502117) (lf 7449862223) (lf 1859795) (lf 14227767363))) (node (node (lf 1089541) (lf 7583703057) (lf 16980386011) (lf 3227913)) (node (lf 3422724115) (lf 103915996946589) (lf 128108608413863) (lf 3162491)) (node (lf 270233571774644236) (lf 98531217821735768159698950) (lf 110621361578709332567638062) (lf 16643981347)) (node (lf 11879653543) (lf 7584096337) (lf 17114783975) (lf 16643981379))) (node (node (lf 4764803079) (lf 12282388627) (lf 1135026967093543068) (lf 3244315)) (node (lf 10182836931262867980292) (lf 12819292335) (lf 66528037642341) (lf 125353990062096)) (node (lf 2214830097) (lf 745549) (lf 62129856946257) (lf 1925288)) (node (lf 1532079) (lf 102157552558725185994768402) (lf 17114816731) (lf 123159664394326))) (node (node (lf 11342520455) (lf 34088551858198) (lf 6510215200) (lf 3260715)) (node (lf 1252047976952643590) (lf 680003) (lf 893035) (lf 125354795368476)) (node (lf 811043) (lf 7315529805) (lf 1007667) (lf 136351522422836)) (node (lf 15906250925) (lf 52232641470487) (lf 69826371108926) (lf 139653010145376)))) (node (node (node (node (lf 548883) (lf 17046683755) (lf 548883) (lf 548883)) (lf 11879702671) (lf 15101272277) (lf 3162371)) (node (lf 26940249612297) (lf 12550824091) (lf 9003074083391570215076) (lf 3309923)) (node (lf 1270064576834265106) (lf 1026937276964839618) (lf 139104127590605) (lf 15033172003)) (node (lf 56628540203047) (lf 16040714439) (lf 16980582645) (lf 15033172035))) (node (node (lf 2483200005) (lf 132503030849681) (lf 16980336797) (lf 3178773)) (node (lf 12013723795) (lf 851282596235411612) (lf 9076870068535266394278) (lf 3309947)) (node (lf 10537312397) (lf 127008023044231) (lf 132507192058031) (lf 17046683683)) (node (lf 15637749925) (lf 132506252353743) (lf 16577781943) (lf 17046683715))) (node (node (lf 10134560903) (lf 33538661720085) (lf 69825498701911) (lf 3244321)) (node (lf 12147925139) (lf 1144019321196298414) (lf 132506789404901) (lf 16912613392)) (node (lf 1319069) (lf 1695949) (lf 508967238012370992) (lf 17047027838)) (node (lf 1053944579064430754) (lf 14698602707) (lf 17249050869) (lf 15772336214))) (node (node (lf 24740957921293) (lf 16577388711) (lf 1153045214162190496) (lf 3244337)) (node (lf 1499287) (lf 1728707) (lf 1941739) (lf 136349911810076)) (node (lf 1859747) (lf 15906513101) (lf 67076786634802) (lf 13087719478)) (node (lf 12684992653) (lf 47834259308566) (lf 1153061709118554302) (lf 131956697071716)))) (node (node (node (node (lf 1335429) (lf 139654083887216) (lf 1335429) (lf 1335429)) (lf 12819226767) (lf 1794139) (lf 3252619)) (node (lf 7674566190327676371080) (lf 4094124085) (lf 56631493189671) (lf 3309933)) (node (lf 102814874558611) (lf 1630279) (lf 1957999) (lf 15435874339)) (node (lf 127005338443943) (lf 1712209) (lf 16980549845) (lf 15435874371))) (node (node (lf 11074084997) (lf 1466419) (lf 16980385997) (lf 3326229)) (node (lf 1220629) (lf 4228309039) (lf 9076870067985174806694) (lf 11275468816)) (node (lf 12819062927) (lf 7047012421) (lf 140203773452495) (lf 1376323)) (node (lf 385069) (lf 132505178579089) (lf 2056315) (lf 125358553464916))) (node (node (lf 11208417415) (lf 32988905898004) (lf 12913153249393756520526) (lf 3309861)) (node (lf 12147990677) (lf 4094042145) (lf 132506789404841) (lf 11275567132)) (node (lf 15100813457) (lf 1695939) (lf 9445818464107210014928) (lf 116560312827956)) (node (lf 3288702989) (lf 1744981) (lf 9445872513900345131196) (lf 139652339056726))) (node (node (lf 95118293082253) (lf 2039991) (lf 15504023779) (lf 3342663)) (node (lf 12282159251) (lf 6778626117) (lf 1941613) (lf 1376419)) (node (lf 55528894275589) (lf 13758931085) (lf 2007251) (lf 125356540198966)) (node (lf 1433647) (lf 118211661586583) (lf 141304359002353) (lf 15435915366)))) (node (node (node (lf 1597575) (lf 1450033) (lf 2056411) (lf 3326211)) (node (lf 7674638256168252833928) (lf 4094009373) (lf 468430992672604198) (lf 3285391)) (node (lf 18143888187405) (lf 5839052807) (lf 69826572574799) (lf 1335403)) (node (lf 6715398561535624495238) (lf 62128917192783) (lf 16443416757) (lf 1597547))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 14295867549) (lf 3277079)) (node (lf 29139004465157) (lf 69823216672815) (lf 7047274597) (lf 13087408144)) (node (lf 104464343318670) (lf 57179973926920) (lf 8855513644349823500462) (lf 15033761888)) (node (lf 1417379) (lf 6107603027) (lf 13946306040904549089338) (lf 131955623329876))) (node (node (lf 1122313) (lf 34638307680279) (lf 53332689952801) (lf 3326247)) (node (lf 1237015) (lf 4026925088) (lf 1117020816129425576) (lf 13087506460)) (node (lf 1335331) (lf 1925339) (lf 9445818464106941382832) (lf 126455917625396)) (node (lf 7315365933) (lf 5704810516) (lf 69826438225983) (lf 15772418144))) (node (node (lf 918828892453707908) (lf 136351657132200) (lf 486445941139456068) (lf 3260747)) (node (lf 1319063) (lf 55531042086981) (lf 13429734148749317144620) (lf 12215148598)) (node (lf 95119098552453) (lf 6376005711) (lf 2023603) (lf 131953610063926)) (node (lf 4228243495) (lf 9076770979996205891734) (lf 141304224751857) (lf 16913317990))))) (node (node (node (node (node (lf 548869) (lf 16644923512) (lf 548869) (lf 548869)) (lf 4058562945784431820814) (lf 136904298930391) (lf 1157564759124345056)) (node (lf 13892706439) (lf 12819341499) (lf 9003074085041039229092) (lf 3293535)) (node (lf 972865490509791368) (lf 117111747289221) (lf 132507057823917) (lf 14228414548)) (node (lf 125905692565637) (lf 14027448519) (lf 1859763) (lf 14228676692))) (node (node (lf 1409359877) (lf 11216124826914795126800) (lf 15101288605) (lf 3326217)) (node (lf 5570207763) (lf 139100905971885) (lf 127008828350631) (lf 3187075)) (node (lf 10537361557) (lf 127008023109831) (lf 110621361574202983892762670) (lf 16644333688)) (node (lf 11342766217) (lf 6510223377) (lf 17114783959) (lf 16644595832))) (node (node (lf 2617434119) (lf 12550824083) (lf 53332690034775) (lf 3277083)) (node (lf 10182981046450943836164) (lf 140200551833775) (lf 7584161893) (lf 15771762704)) (node (lf 6509830173) (lf 745551) (lf 62129856716849) (lf 16107503728)) (node (lf 1925295) (lf 14430150867) (lf 17114816699) (lf 125358687682646))) (node (node (lf 9731907717) (lf 30239925518358) (lf 17248821465) (lf 3309867)) (node (lf 1237139) (lf 811075) (lf 909419) (lf 126454307012636)) (node (lf 1351843) (lf 7315497029) (lf 811091) (lf 16912908340)) (node (lf 12684992677) (lf 52232641372183) (lf 1153061709118619886) (lf 126459138850916)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047576702) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040468655) (lf 16711885013) (lf 3187075)) (node (lf 114908697043081) (lf 16845856923) (lf 9003074085041038983332) (lf 3342691)) (node (lf 10537361555) (lf 954875284410613892) (lf 139104127590573) (lf 15033720928)) (node (lf 56628540137479) (lf 13893165199) (lf 16712114405) (lf 15033983072))) (node (node (lf 4630683653) (lf 97318390276241) (lf 15101239501) (lf 3227925)) (node (lf 12013756563) (lf 1564735) (lf 8781695141208057757862) (lf 3342715)) (node (lf 12684861581) (lf 963883583311200390) (lf 140203907735759) (lf 17046986878)) (node (lf 15637815465) (lf 123709085573265) (lf 16577650871) (lf 17047249022))) (node (node (lf 13355786375) (lf 32988906012708) (lf 69825498701903) (lf 3178789)) (node (lf 14295408787) (lf 4228358193) (lf 136904835916005) (lf 139647641436176)) (node (lf 10805813393) (lf 1679555) (lf 508966138500743216) (lf 100067638165556)) (node (lf 1417261) (lf 14430134419) (lf 17249050861) (lf 131955757547606))) (node (node (lf 9887652997286160605188) (lf 9076653868811560468630) (lf 1859683) (lf 3350935)) (node (lf 1761431) (lf 1859779) (lf 1958123) (lf 16912711708)) (node (lf 1351717) (lf 14027432077) (lf 2023669) (lf 116560447045686)) (node (lf 15906349229) (lf 51682885550102) (lf 1153061708850118846) (lf 136354743648356)))) (node (node (node (node (lf 1597573) (lf 16913465464) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 6376087635) (lf 3260675)) (node (lf 7674638247921714299016) (lf 4094124061) (lf 61029808136231) (lf 3342701)) (node (lf 981886983818403986) (lf 5839118407) (lf 69826572574823) (lf 15436374118)) (node (lf 127005875314855) (lf 6510223439) (lf 16980549813) (lf 15436636262))) (node (node (lf 13221568645) (lf 3691421747) (lf 15101173917) (lf 3162391)) (node (lf 29139004465171) (lf 8523341879) (lf 1908841) (lf 98965710602256)) (node (lf 12819030159) (lf 7047094343) (lf 140203773452463) (lf 1597608)) (node (lf 483363) (lf 1080987069898670284) (lf 8523833435) (lf 126458065109076))) (node (node (lf 13355901063) (lf 9002857884217955877012) (lf 12913288357932669026382) (lf 3211559)) (node (lf 14295474325) (lf 4161241136) (lf 136905372803301) (lf 98966515908636)) (node (lf 10805813393) (lf 1794255) (lf 9445818464107210014896) (lf 117659824472116)) (node (lf 7315267629) (lf 5704925252) (lf 2089087) (lf 125359358771296))) (node (node (lf 112710479126669) (lf 1482921) (lf 1876069) (lf 3162443)) (node (lf 14429642899) (lf 6778691653) (lf 62129722662989) (lf 12080021539)) (node (lf 10773132750418740527108) (lf 1941709) (lf 2056439) (lf 126456051843126)) (node (lf 3288719399) (lf 1108004270019068102) (lf 141304359002337) (lf 15772467302)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 1794203) (lf 3350935)) (node (lf 1204243) (lf 103916399665309) (lf 495453140528185382) (lf 3309935)) (node (lf 33537319477269) (lf 6912794631) (lf 69826572574767) (lf 1925283)) (node (lf 8486322024707295297670) (lf 6510223437) (lf 17114800375) (lf 1925315))) (node (node (lf 1105927) (lf 12550840499) (lf 16980287645) (lf 3293463)) (node (lf 46731190509573) (lf 12819325111) (lf 66528037642343) (lf 116557896908816)) (node (lf 104464343285902) (lf 57179973910536) (lf 9372026984762365821102) (lf 15302197348)) (node (lf 1532077) (lf 5704933395) (lf 17114833147) (lf 136353669906516))) (node (node (lf 1140924423) (lf 30239992635415) (lf 6510329936) (lf 3162411)) (node (lf 47832446984211) (lf 1597507) (lf 1117024664621465768) (lf 116558702215196)) (node (lf 303139) (lf 1053962173398220994) (lf 9445818463007429755056) (lf 12080472116)) (node (lf 11879686309) (lf 14564368581) (lf 69827176546398) (lf 131956428636256))) (node (node (lf 9731956871) (lf 1531963) (lf 486445941139456036) (lf 3293515)) (node (lf 1777815) (lf 46734412128261) (lf 13429734148749316948012) (lf 548899)) (node (lf 125905692598437) (lf 7449747535) (lf 2056419) (lf 136351656640566)) (node (lf 3154436111) (lf 1108004270018969750) (lf 141304224751841) (lf 139653412798566))))) (node (node (node (node (node (lf 155655) (lf 2064491) (lf 155655) (lf 155655)) (lf 11879702695) (lf 15101272279) (lf 1157564758855909600)) (node (lf 13892968591) (lf 12819325107) (lf 8707908163813707907236) (lf 3318163)) (node (lf 1269787) (lf 125907840311429) (lf 139104396091565) (lf 14362001443)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 1728691) (lf 14362001475))) (node (node (lf 2483101701) (lf 97318524493969) (lf 16980336853) (lf 3178765)) (node (lf 1812127763) (lf 139100905971869) (lf 131407143297191) (lf 3219847)) (node (lf 10537361549) (lf 118211393151111) (lf 140203907735783) (lf 2064419)) (node (lf 15637749927) (lf 7583965201) (lf 17114783927) (lf 2064451))) (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 69825498701915) (lf 3178785)) (node (lf 10182981059645083369476) (lf 17114325175) (lf 8121032805) (lf 131951059927056)) (node (lf 6509830161) (lf 745539) (lf 508967238281003088) (lf 16644374648)) (node (lf 1532067) (lf 14698586323) (lf 16846119099) (lf 126458199326806))) (node (node (lf 11342520453) (lf 34088551759894) (lf 15101272225) (lf 3326251)) (node (lf 14429642899) (lf 1614019) (lf 876643) (lf 15771861020)) (node (lf 1368227) (lf 486432745389064204) (lf 811059) (lf 139650057355316)) (node (lf 11611185293) (lf 51682885648454) (lf 9445881521099734106302) (lf 15301697636)))) (node (node (node (node (lf 1106053) (lf 136355548954736) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 16711950553) (lf 3195139)) (node (lf 114910844559501) (lf 9224227824150620029082) (lf 1892455) (lf 3178861)) (node (lf 12550643867) (lf 1026932878448541828) (lf 130307497500845) (lf 15301640227)) (node (lf 10846928735012479320070) (lf 16040714383) (lf 16712114389) (lf 15301640259))) (node (node (lf 4630814725) (lf 132503030833321) (lf 16980386005) (lf 3277077)) (node (lf 14161240211) (lf 4228341815) (lf 9076843046387410583718) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 1035941177349128326) (lf 140203907735727) (lf 12080971828)) (node (lf 15637749897) (lf 132505178595473) (lf 2039929) (lf 117661971955796))) (node (node (lf 11208351879) (lf 32988906012692) (lf 69825364451415) (lf 3195173)) (node (lf 99516339626131) (lf 4228358177) (lf 128108608659625) (lf 10469269532)) (node (lf 1319057) (lf 1794253) (lf 141303419363565) (lf 12080144436)) (node (lf 3288703013) (lf 14698569875) (lf 17249050813) (lf 136353804124246))) (node (node (lf 9887797121270329483268) (lf 1499317) (lf 6913040483) (lf 3178821)) (node (lf 14429642887) (lf 1613893) (lf 1925347) (lf 139648446742556)) (node (lf 29140078338053) (lf 1679557) (lf 2056437) (lf 117659958689846)) (node (lf 15906218125) (lf 119311441748167) (lf 1148555360443678910) (lf 16913301604)))) (node (node (node (node (lf 1204359) (lf 139654620758136) (lf 1204359) (lf 1204359)) (lf 16040452239) (lf 8255168603) (lf 3293443)) (node (lf 7674638256168252850316) (lf 4094074925) (lf 495453140528414790) (lf 3211631)) (node (lf 1286173) (lf 6912860231) (lf 62129856897103) (lf 876579)) (node (lf 127004935774343) (lf 7583965263) (lf 16443547861) (lf 876611))) (node (node (lf 13221601413) (lf 3959857203) (lf 16980385949) (lf 3211543)) (node (lf 46731190509587) (lf 8523341871) (lf 62129454243941) (lf 100065222246416)) (node (lf 87971266216078) (lf 57179973926980) (lf 131407143362735) (lf 14228455508)) (node (lf 10994736881380318609442) (lf 1728595) (lf 8523833403) (lf 14227955796))) (node (node (lf 13356032135) (lf 1499191) (lf 12913288357382577635406) (lf 3227943)) (node (lf 14295408773) (lf 4161241120) (lf 132506789388457) (lf 100066027552796)) (node (lf 15100813469) (lf 1925327) (lf 8892402629997261095088) (lf 123157382692916)) (node (lf 4094009381) (lf 5704925204) (lf 69827243663455) (lf 126458870415456))) (node (node (lf 95118293049477) (lf 2039989) (lf 55531981545509) (lf 3195211)) (node (lf 14429642887) (lf 5704818693) (lf 62129722662957) (lf 12080930868)) (node (lf 10773348923200854310916) (lf 1695823) (lf 2023651) (lf 12214689846)) (node (lf 4228259887) (lf 972895731106496662) (lf 141304358969569) (lf 131956831289446)))) (node (node (node (lf 1597587) (lf 3288702993) (lf 14698569883) (lf 3178761)) (node (lf 1543675923) (lf 139100906021045) (lf 135805726957799) (lf 3342703)) (node (lf 2213753419977885646860) (lf 56630687948871) (lf 69826438291503) (lf 16107044899)) (node (lf 97318121824421) (lf 7583965261) (lf 16712130791) (lf 16107044931))) (node (node (lf 1543577607) (lf 12148170899) (lf 16980222109) (lf 3326231)) (node (lf 46732801187861) (lf 140200551866551) (lf 7584161895) (lf 117657408552976)) (node (lf 104463940632718) (lf 647245) (lf 9372022478413690945710) (lf 15436415078)) (node (lf 1925293) (lf 6107619411) (lf 16980599003) (lf 16913170516))) (node (node (lf 1188959098322862084) (lf 34638307581975) (lf 6510329888) (lf 3195179)) (node (lf 47832446984199) (lf 565315) (lf 1117024664621449384) (lf 117658213859356)) (node (lf 319523) (lf 1679437) (lf 1007715) (lf 15772057652)) (node (lf 12685025453) (lf 9002984002601856041108) (lf 69827176546366) (lf 136354475212896))) (node (node (lf 11745239183) (lf 8254890043) (lf 468429893160960036) (lf 3342667)) (node (lf 14563844233) (lf 55531042021381) (lf 13429720636300764741676) (lf 1335363)) (node (lf 125906229469349) (lf 6375989319) (lf 2056403) (lf 16912924726)) (node (lf 7449468967) (lf 1108003719927611542) (lf 141304224686305) (lf 16107044971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9a2ddc4e90b75 0x11241f3481b8632 0xee41f4481d863e 0x7940f3812e903f) (w 0x20862b085e083cf 0x83409e80550721 0x16941fa420d8412 0x121c2b8848c9047)) (q (w 0x18343268176890f 0x177a246c00d0c16 0x15fc2f248258a2a 0x158c13148278af2) (w 0xfa2415c5e11053 0x8d4131482d8ad2 0x20c61dc83d6905f 0x3b4419c5a507f1))) (q (q (w 0x3940748020906b 0xfdc2bc83fc906f 0x83c134819c87ef 0x1d94280875884d3) (w 0x11bc24b43fd8ec2 0x20ee35386769073 0x16c241ec3b907cd 0x163c2d8483f8b16)) (q (w 0x9d413b87469083 0x211616481ca9087 0x152a423c5f10b61 0x15941f34849897a) (w 0x21362b2847e9097 0xf62427c5010905 0x9e43b148518772 0x174a429c8430e5e)))) (q (q (q (w 0x1fa40e548558b7a 0x5e60b2817902fe 0x1f5242bc2b50bc1 0x1a9c32048598972) (w 0x216e31b80e08c83 0x217637582790da5 0x94242fc63701c5 0x7f41304861846a)) (q (w 0x52c09b41fd8402 0x218e15682d88403 0x1ef230cc6190c79 0x19f231ec58b0b26) (w 0x6dc1a486650d0e 0x6dc30e866690cb 0x219e41083e68ccf 0x412434c56708fd))) (q (q (w 0x1a8431c486b8296 0x1cbc138874c8c73 0x9d4137873090db 0x9c436b486f90da) (w 0x187431f48718da6 0x1c943d280208c7f 0x1d0413887768f4b 0x9c413c877c90e7)) (q (w 0x90c08680b090eb 0xafe15f81ca8487 0x1d2a43bc1570209 0x16d42f0487984f2) (w 0x21f62b483d890f7 0x11aa332c665036d 0x9e43ef487f82a2 0x1e2441b48818e76))))) (q (q (q (q (w 0xfe241bc0ed0e12 0x15fc2f74883878a 0x91c2e48588910b 0x17261e2888301ce) (w 0x982443c2b505b1 0x171c2c44889856a 0x22362b4824e9117 0x1a5a447c3a308c1)) (q (w 0x1484448c3491076 0x22242b188569127 0x8d413048958896 0x22662de85e4912f) (w 0x198444dc6a10c21 0x7a4288489d801a 0x72a0f4c4830912 0x19e214fc29f054a))) (q (q (w 0x226e1a4800d1136 0x93244fc30903d1 0x112c1f348a1846a 0x229617a83d49147) (w 0x225a453c50b0909 0x159c13048a9856a 0xa8415481ca9157 0x4dc14482ca915b)) (q (w 0x187430d48af827a 0x6860d084848c37 0x18761ea856508f5 0x120a120c2410b11) (w 0x1172458c3d505de 0x16fc2c448b38746 0x22de05f83d6916b 0x118a196c2e90659)))) (q (q (q (w 0x14241ae48b98746 0xba42ad8555070a 0x156c0f185529177 0x81c0d1819a917b) (w 0x23062e281ca917f 0x992461c21b05b5 0xbd41ed48c5846a 0x23261c98462918f)) (q (w 0x184630986110019 0xf5a309c58d0905 0x4e2465c2510ad2 0x225439c48cd821e) (w 0x233e01c8186912b 0x1dca468c2f50eb1 0x2cc1ed48d385ea 0x235e0c981ca91ab))) (q (q (w 0x1d1244ec89d036d 0xe9423148d98746 0x5b4177848891b7 0x237e1d1833691bb) (w 0xd22330c661036d 0xa740e546798cf2 0x131419b429d8546 0x23861d182a385ea)) (q (w 0x1cf2471c50f0909 0x91a472c74511c2 0x43c14740ad815a 0x239e2868484851f) (w 0x32474c5630bc1 0x2302305c60d0c16 0x16f42f3460d89e2 0x22fe0b388be9183)))))) (q (q (q (q (q (w 0x1222475c56904c9 0x15a41f548ed8612 0x23c615682d691df 0x23ce39c844b0e95) (w 0xed247ac2c10bdd 0x554048809900ea 0x23e62d7885291ef 0x24a47dc1451171)) (q (w 0x43410048fd80ca 0x229c467848291ff 0xc3424448cf8a16 0x16241238011030e) (w 0x2406467835d0b7e 0x233c48083cb06b9 0x233c4728736919f 0x6e40e181c50b92))) (q (q (w 0x16c413c85fb0336 0x167c0b38409064a 0x128c02b82e90626 0x9cc47c8249094a) (w 0x129644a87308947 0x12922e4c0690131 0x128c139818904f2 0x12962f888788947)) (q (w 0x128c252889910f1 0x1d22251c4a70b3e 0x128e25184a584f2 0x129244ac3b9116d) (w 0xcea251c4a30b16 0x9e40cd48cf80b6 0xa34145858891cb 0xd2441d8682851b)))) (q (q (q (w 0x23f2480c4571077 0x171447a48fd80e2 0x240e06d83ea91eb 0x1cc2482c10d026d) (w 0x1722483c27304f2 0x103442045c98462 0x83c13988e49083 0x15c0b388790bda)) (q (w 0xf7a253c59f094e 0x16bc44048e5878a 0x21e42fb84a31103 0xdac2aa44a7894e) (w 0x159424b49098ab6 0x1fc04c490b87d6 0x243e28a85dc921b 0xfd2488c5350395))) (q (q (w 0xe2c29e49138796 0x245e2b2849a922b 0x125a48cc4730955 0xcc41ea491b8abe) (w 0x247e1d5846a923b 0x248628983130965 0xfb2491c91707d5 0xc4c24d49258632)) (q (w 0x24a628085d2924f 0xfaa495c5d31011 0x3641ef492d8632 0x24be2d184ae81b3) (w 0x12ca498c3a70679 0xf1406c49338b52 0x186c00649358b36 0x132c2d484ae8c37))))) (q (q (q (q (w 0x11cc499493788e6 0x78e0f1848a9273 0xafa49dc07f0279 0x14542a442bf858a) (w 0x24f61d3854c858b 0x24fe18c846f0935 0xf7a4a0c4730951 0x14bc3064943806a)) (q (w 0x122a4a2c5ed0bd2 0xb042f449478afa 0x17b24a4c60d0396 0x1fba2f5c5eb0aea) (w 0x5a412345ed85ea 0x14fe276853e848f 0xcba29dc4ed0a75 0xb9c185432f85d2))) (q (q (w 0xf4617583d08617 0xc3a186c2e70619 0xb9c188430f85ce 0x66e0b3819a8623) (w 0x14f20cec1670339 0x13ac288453d89da 0x61e0b281868a23 0x2b2134c16704d1)) (q (w 0x100c49a40ad8516 0x245627689148517 0x13fa27cc4e309f1 0x138c27e44ff89c6) (w 0x13ee27184fa89fb 0x6420c7c15f031d 0xb8c1e1419182be 0xc0616f83008787)))) (q (q (q (w 0x5d2191c2e10645 0x1394291417582ba 0x149627285248a47 0x11c2290c4e50a41) (w 0x5740bb447189ce 0x229e2c888a682ef 0x23f2473c59111cd 0x165c47648fd82aa)) (q (w 0x3662cd80d891db 0x22ea2cdc4bb127d 0x165c44f48bb837e 0x82e105820c913f) (w 0x32106c15d0919 0x183c006448d8c2e 0x3630a800c8c1f 0x6da30ac65d036d))) (q (q (w 0x198c0db46178cbe 0x197633a8348836f 0xd2232fc6770691 0x19f41a446638cf6) (w 0xd2633f83488ceb 0x11c21e1c6810785 0x1a2c23846778d1a 0x19ee35485ba88e3)) (q (w 0x16ea33ec6ad0b75 0x1a8c2dd467f8d56 0x18d635286348b77 0x197230ac6a50c29) (w 0x1a942dd465d8d4a 0x193e353864e8b77 0x185a307c6a70c1d 0x1a9c32f46178d4e))))))) (q (q (q (q (q (q (w 0x188e35086228cbf 0x1942316c6a10c59 0x1a8432b46518d42 0x3634d800c8caf) (w 0x198a0dbc69b036d 0x1a1c31446638d36 0x18c634386308c53 0x1232340c6870d09)) (q (w 0x1a1c33a448d8d0e 0x196e336865a8ceb 0x18ca312c66d0c49 0x1e7401046338cda) (w 0xd4e1a980208cdb 0x82175c2eb0041 0x1e6c01042e785ce 0xb7616e80208d0b))) (q (q (w 0x82174c2e90041 0xd3401042ed85da 0xd661ac8020869b 0x82343c7350041) (w 0x1e14010468b8f22 0x1a6e3d480208d1b 0x82350c7ad0041 0x1e2401046a38f42)) (q (w 0x1a9e3b580208d4b 0x82354c7950041 0x1d4401046ab8f1a 0x1aee35d80208d5b) (w 0xd72010c6db0041 0x1c041ae401f803e 0x5600a835c8db7 0x1b6a00dc01b06b9)))) (q (q (q (w 0x1c74336435d8e3a 0x2b60b480ac8cdb 0xb72342c71b0d09 0x5ac17642dd8dfe) (w 0x19de0b1867685db 0x1a1a238c16308e1 0x1c4434546878de6 0x1a36382868c8d17)) (q (w 0x1a8234dc7290d35 0x1c8435146a18e5a 0x1a9638486a48d47 0x1aa2353c6fb0d4d) (w 0x1c3435546a98e2a 0x1ab637b86ac8d57 0x82358c6b10d75 0x21a412640218da2))) (q (q (w 0x1b6e14c86ec8d77 0x5400d801f0f49 0x16ac2574701900a 0x154a3a8c1950e6b) (w 0x93a3b5c5030762 0xa6416d4785846a 0x1e3618c875a8f13 0x1e4626985270aa9)) (q (w 0xfb41e0831b0c21 0x14543ad479587d2 0xbd43f8479b8ec2 0x1e8611182d88f3b) (w 0x1dca3d4c4c70fe1 0x131c3d947ad898e 0x1fbc261881090d3 0x1ecc26187ba926b))))) (q (q (q (q (w 0x252e2638758927f 0x24f24a6c4c70fdd 0x654255493d8992 0x12cc28985de929f) (w 0x2424a8c57d0b66 0x226a109c2090426 0xcf244dc3bd0776 0x21f412749538746)) (q (w 0x255e2de85e892ab 0xd2243dc44710f5 0x151a1cdc39b0742 0x8f4147495989ea) (w 0xf3407a80b0847b 0x33c086823f12b7 0x19d434984fe819f 0x257e11d826292bb))) (q (q (w 0x255a4b0c44708bd 0x11dc2b549638b4a 0x25962b4826288ef 0x1a824b3c56304c1) (w 0x25a640680150036 0x2424b5c4f30a8d 0xe84231496d80e6 0x138c272854692df)) (q (w 0x25ce11c856a92e3 0x25d60fb81f90bbd 0x25de17182df07a9 0x138c32e868f09f9) (w 0x7d44b3897492f3 0x75427e496783ee 0x25ee2f9889892eb 0x258a4bec2c712ad)))) (q (q (q (w 0x11bc2b5497f8be6 0x260e17d861c9303 0x226a4c2c0470935 0x25dc1eb83db05f6) (w 0xdfc1c18496930f 0x261602289849313 0x16f416385a50bd1 0x156e293855a9317)) (q (w 0x1a524c6c46f08f5 0x25d627189750cce 0x263e15885b70bc1 0xb9a4c8c46f1309) (w 0x190408449938072 0x7c00d868a8c83 0x149c3044995802a 0x264a4cbc5e90bde))) (q (q (w 0x3e4136499382ca 0x266e06d83f69333 0x26761b083630c39 0x11ea4cfc31307ed) (w 0x177a4d0c4e309ce 0x42c09149a38b6e 0x48e29688988217 0xa944d2c50710a9)) (q (w 0x10f436549a78b2a 0x6c35249a98d5e 0x26ae3e5801f002a 0xf524d6c57d0bdd) (w 0x10ac38049af8776 0xdbc18749b1887e 0x17042e949b387be 0x226410a8948936b)))))) (q (q (q (q (q (w 0x174a4d3c9a712c6 0x26de0e5829f0a0e 0x26e61ef82ef0671 0x12aa187c015061d) (w 0xffa4ddc5e50afa 0x111c33a4927924e 0x111c33c49bd889a 0x7c4b449bf889a)) (q (w 0x17c442a4969901a 0x270e1c283b49383 0x12ba4e2c3a508c1 0x20aa4e3c3ff0b06) (w 0x8440cd482b856a 0x14ea0cdc4af0952 0x8464b18899042a 0x179a4e4c3cd05d5))) (q (q (w 0x2424e5c52f0592 0xdfc23049cd80fa 0x1e0a4e7c395066e 0xb7c19b49d192ee) (w 0xdfc19b49d385c2 0x26264c4846093ab 0x6c218bc317066d 0x62c13049d7833a)) (q (w 0x63413249d98566 0xdf41bc849693b7 0xcda4c4c98906fb 0x1a5c29149dd8626) (w 0x134c293855693bf 0x278e0ec817493c3 0x12a4253c4a70955 0xcba4f2c59d0baa)))) (q (q (q (w 0x1ea4f3c4a10716 0xc604b80990062 0xf7a4f4c14508bd 0x169c460458f8b1e) (w 0x394074868693d7 0x27be17a833893db 0x101c4f8c0ed07f1 0x27d607883f893e7)) (q (w 0x130e39e84c30e89 0x15324fbc0610d0d 0xf341fc49f98752 0x130439f49fb8b42) (w 0x245e48b881a93fb 0x1d124ffc51311e9 0x3443434a018992 0x128c2554a038192))) (q (q (w 0x11cc24244a38952 0x13342398612940b 0x28261d1854c940f 0x167c26684730945) (w 0x282e0ec89788947 0x255a506c6510cf1 0xbd423f4a0f8b3a 0x284e17a83d89423)) (q (w 0x11f623784b708f9 0xf5a50ac44508bd 0x5841304a17882a 0x11cc2c44a1982be) (w 0x9e43994a1b8b1a 0x287e11a856a943b 0x27a2510c2e505c6 0x14bc2f54a238896))))) (q (q (q (q (w 0x289e10b813c944b 0x228c3d54a298bd6 0xb8426488de9457 0x6dc33d4a2d85be) (w 0xad415781cf145f 0xb5c12682db0566 0x1e5c37e8299028a 0x11ea518c235068e)) (q (w 0x13cc280878f098e 0x1cca519c2e505be 0x28b43cf4a3584ea 0xb8c1708902946f) (w 0x1ac14d811e9207 0x19ec31581b7018e 0x96c2b58a310b76 0x1bf417182e107d6))) (q (q (w 0xb9400580050f2e 0xad41598107068e 0x1e9c21e86d9055e 0x10e400f406b8f06) (w 0x10e400a411f8f32 0x4f4040811f05ba 0x1e6403586b9029e 0x1e0c3d38903055a)) (q (w 0x1e9c21e86d9028a 0x10f436c406b8f06 0x25dc035411f828a 0x96e51a874e80d7) (w 0xb5c21e86d90532 0x168c29385e48b77 0x1ac2dd89d09207 0x1da420e89d1023e)))) (q (q (q (w 0x7d4517406b8f4e 0x8d444b82930ad6 0xb8c2ea8a350e9e 0xd1c17287970dfa) (w 0xd1e16c82d703a2 0xa4c07186390cc1 0x243cb86fd105e 0x7444b3825b0016)) (q (w 0x25ca12dc2d705b2 0x9fe17282e304fe 0x10761e284031069 0x96e12d83470f55) (w 0x194082840313a1 0x1ae408682dd01a2 0x5040a281470db2 0x25fc51b434781da))) (q (q (w 0xab415a87ab0f4e 0x1e1c3c5834704b6 0x1ae3b4878b00d6 0x96e17182e107d5) (w 0xb721a3c52d0bd5 0x1e9a2ddc01f002a 0x1ae0358835885e 0x2fc4b9c299049d)) (q (w 0x274251ac235145f 0x16a41fd406b80d6 0x28e6516878a946f 0x1ae0358a1d0f45) (w 0xfe251dc3ad08d5 0x283a200c5a10802 0x167c2d84a0f8be2 0x28fe15a82d6947b)))))))) (q (q (q (q (q (q (q (w 0x16c2520c513092d 0x28f2521c59f09a2 0x1541fc4a3d899a 0xc9c1fb4a4587ea) (w 0x18042d84a4781ee 0x1212300c5a1080a 0x143c0c34a498a02 0x2936059824e9497)) (q (w 0x2640f082891089 0x53c03e8093027a 0xe4c1d2805b0d72 0x1bfc17089d30672) (w 0x246235cc2df0f32 0x1e3c2d18527032e 0x130426387330f26 0x96c06d86b9096a))) (q (q (w 0xb845158a2d0f3e 0xe9403746b985c6 0xa6406384630242 0x6dc332862f0c52) (w 0xb5c4b3827f03a2 0x143cb86fd05b2 0xad408383410016 0x25dc3c1843d0db2)) (q (w 0x1eaa005c7a7023e 0x1da44e8800b083a 0x2c35c87868017 0x2e50e87a300d6) (w 0x2744005842f0f15 0x1ae10580988017 0x1be2ba857f1489 0x2cc063c2990f09)))) (q (q (q (w 0x3bc12d8786820f 0x2c3d3411f81b6 0x48626b87328017 0x32c11f83cd0161) (w 0x6c2dd40cb81ce 0x82e28089b483a3 0x15620e8c79903a1 0x11cc244423f8412)) (q (w 0x9fe02d810484b7 0x16ee16f82e10671 0xb52314c5911251 0xe1c2f5462f856a) (w 0x1e5e41a89d08d73 0x8d441ac2b504c5 0x88c1d3854a908b 0x26d61e58a449253))) (q (q (w 0x274617182e107cd 0x28ae1d980750135 0x29162de82a70c51 0x293e2ae83870aa9) (w 0x28e24d3c5f3134d 0x28e650e87a30f2e 0x2184090816d090d 0xa2c1ef874f0166)) (q (w 0x29461e284030ed2 0x2882529c5310aa9 0x1da43cb878b1462 0xd4c08f83f68ed3) (w 0x1bfc3b4874f0196 0x5143c4411f8016 0x155c065821b0e9e 0xc9c1c5838505ba))))) (q (q (q (q (w 0x29441848121023e 0x1e5c3c5800b0a02 0x100c21e86d90b26 0x109c0e88a390f3e) (w 0x189402f400b8872 0x7641d284fd0d2a 0x11ec2dd847f13a6 0xb7c0048005098e)) (q (w 0x1e5c3c5834105ca 0x2c3c78a1d0f46 0xa4446140059472 0xe4c22d85d30ab2) (w 0x274c2f985bd0a5a 0x228c1f384f30f56 0x12d4090878f08f6 0xb9416f82e305c2))) (q (q (w 0x154a004c7970f16 0x1eac1c985f30a5a 0x28cc005c8a3066e 0xb7c17182e1098e) (w 0x28743d187970f16 0xb8c170800a8197 0x14043cb878b05be 0x1d3a005c0cb0f1e)) (q (w 0x11cc242817f0ed2 0x2c26087330f26 0x1e8c065878f0a02 0x164c3cf8009143a) (w 0x2e0a282d68013 0x143c38a2d0011 0x28743d187970f16 0x1b6421c842703a2)))) (q (q (q (w 0x412002c7a7087a 0xf543c1400981da 0x1616f82e3000a 0x1cca065c3cb07f1) (w 0x1644427411f84e2 0x7462d688828243 0xb862d385131181 0x99208fc11f0009)) (q (w 0x7c3464341905a 0x16ee3dc801b002a 0x272211ec2c10479 0x16a41fb83f90656) (w 0xabc04f889c8c4b 0x1b6613089d904ca 0x12a23b4c3b907d5 0x16a419647878b46))) (q (q (w 0x9023c7c4ab095a 0x168c25842418b56 0xaec43247938a4e 0xe40c347978572) (w 0x20b623987508f3f 0x213e05c80c10c35 0x17a2441c2890229 0x13243fb489d8bea)) (q (w 0xafc4f548c38982 0x244e2d289129393 0x4da435c0e910d5 0x3341ef48839106) (w 0xf9c198845c93a7 0x3c420383f693d7 0x20b6267882c943b 0x14ea510c4170cf9)))))) (q (q (q (q (q (w 0xfaa10bc217071e 0x14ee06f82650092 0xfb2516c2790de1 0xc6424d4a318626) (w 0x362519c16302be 0x3c41fd40d9881a 0x28e628a849887f7 0x29460b1815d1421)) (q (w 0x246252ac5131391 0xee41ea49198332 0x296613a86f094af 0x258a52dc4cf0de1) (w 0x168c4604a5d855a 0x57c4444a5f8a4e 0x51c2314a6182c2 0x1be2532c3a914c7))) (q (q (w 0xdc41864a6794c2 0x17bc2bf83fe86e3 0x58c0af8a3894d3 0x224644885229473) (w 0x12ac535c38b0659 0x9c437847518ea2 0x29462638a5094db 0x10dc1eb80bf0d9d)) (q (w 0x1be2537ca590dea 0x29bc3934a6d94da 0x25bc3314a6f8772 0x117c22484450cf6) (w 0x6d638b86fd036a 0x1c4c38784b91465 0x1c7c2f98a5f0c52 0xab4167872b036a)))) (q (q (q (w 0x9c437c8a191152 0x57c12682910de2 0x15ac2d9872702ba 0x29bc385816302c2) (w 0xee452c86f50e46 0x5740b08250836b 0x6d237eca590dea 0x10dc36741b5945a)) (q (w 0x5740b08251017e 0x1b3a38bca590dea 0x296437a8299087a 0x1c0c393815d049a) (w 0x58452c86f5036a 0x28ce2da856a836b 0x246251cc4bd1471 0x9c45334a6f8b56))) (q (q (w 0x28b4528872294cf 0x28b451c872294e3 0x3c413286f89473 0x1c1c0b0815f01b6) (w 0x1c5c3814a73836a 0xc4c4674717885e 0x118c0a083f7020a 0x2cc38b870b0746)) (q (w 0x5740b08a7304a2 0x296437a81b50e0e 0x1c5e51687230992 0x286453648cf8e3e) (w 0x1cac15a8a6c94e7 0x1c1c53982ad12fe 0x151a467c8cf036a 0x2154279850d14aa))))) (q (q (q (q (w 0x25fe2c8871902b6 0x10fc52ac0390619 0x29b62c884850906 0xfbc0e585c10481) (w 0x151c28984a91232 0x11cc53684f30a1a 0x25fc3958a390e26 0x164438c815b0b5a)) (q (w 0x1c2c1d18a510e1e 0x1b3c1268291080e 0x1c8c2648251017e 0x1c0c0ae8161145a) (w 0x6d438388cf0806 0x29b20adca590dea 0x13cc2e983ef8afa 0x1be450c82cd0a9a))) (q (q (w 0x2fc14886cf02b6 0x5740b08251049a 0x1c0c528870f0b22 0x101c38583a30806) (w 0x233c0da87070992 0x296437a8a2d0e46 0xfbc314415b8e3e 0x2fc367824d0522)) (q (w 0x1c3c0ad85010dfa 0x233c201870314a2 0x6d4383815d02c2 0x296437a8a2d0e46) (w 0x294452d870e82b7 0x1c1c38b84030e06 0x1c7c5168723036a 0x144c2f242cd82b6)))) (q (q (q (w 0x12d40b1815f0932 0x6d438385a502b6 0x1c4c51c872b0b7a 0x1caa166c71f059a) (w 0x57c530889714ba 0x296437a81b50e0e 0x1c1c2d686f907df 0x249c38946cf836a)) (q (w 0x1c3c31484cb0afe 0x3c41268a710522 0x5840af83ef0df2 0x296437a816302ba) (w 0x1b3c166815b096a 0x6d438384030e06 0x118a0adc727119e 0x9c437c8897059e))) (q (q (w 0x1c7c1d1824d0de2 0x1bd40ae816102be 0x1c9a0aec70b14b2 0x5720afc15b0bea) (w 0x56c0af87270be6 0x56e3788a670e56 0x19da0aec2e508e1 0x162c4e0415f85ca)) (q (w 0x58e1e2840082c3 0x26420dac5f314bd 0x164410542cd8972 0xb962cf8a1a8417) (w 0x25721f7c5f31489 0x1694108440189c6 0x11c62ba89508423 0x265a33bc595136d))))))) (q (q (q (q (q (q (w 0x15dc25846cf8b46 0x112c40d44ad895a 0x1bc62d289a68963 0x15bc2b685330bc9) (w 0x1be60b982508deb 0x295237ec5f51131 0x169c4be470386de 0x7dc45584988e0f)) (q (w 0xc6424b470b83f2 0x2652389c46f0e1f 0x15941eb47178fd2 0x63e020818e8e33) (w 0x1a0e32f868308a9 0x159417984f508f5 0x16941e583fe8e3f 0x4fc0a581148e47))) (q (q (w 0x8ec1324115827a 0x7fc292413f81ba 0x182c31580c28e4f 0xdec19d472b82b6) (w 0x233e18a883d1157 0x246626484c70fd5 0x249e1d183a50d8d 0x24424a8c5350bdd)) (q (w 0x24462d184b309da 0x11fc23d81d909f9 0x17c444c495d8aca 0x37406f872a92fb) (w 0x7d40ff854a92ff 0x152c0ea8400932b 0x10541e149978a8e 0x98402280e28787)))) (q (q (q (w 0x1341fb441584c6 0x3d431249a78096 0x270600e8011136f 0xcda50cc8290bbd) (w 0x17d43834a1b898e 0x16842fd883e945b 0x182e0ad860a907f 0x183a006c15b0019)) (q (w 0x56c44d460f82b6 0x186e0ad861a9137 0x1232308c15b0c21 0x56c332448d82b6) (w 0x199e0ad86668ccb 0x1852330c15b0cc1 0x56c30b461582b6 0x6de0ad81b68c2f))) (q (q (w 0x261a3cac15b0f29 0x56c432498782b6 0x25d60ad897490cb 0x1e5a36cc15b0db1) (w 0x56c427479782b6 0x32406887a482b7 0x123432c8190909f 0x2916138877e9473)) (q (w 0x5da528c48d0cc9 0xe943654a598c9a 0x297e246865294b7 0x152a530c59d12f9) (w 0x167c3fe4a678746 0x6c3554a6d8b3a 0x29c63ed801f002a 0x235a539c61b0691))))) (q (q (q (q (w 0x3c40e848d782ce 0x93c015820c81e3 0xc541f341d1849a 0x56c0af420d88a2) (w 0x216a53ac3190636 0x70c155485b8c1e 0x5c41264a778372 0x65c19584ae94f3)) (q (w 0x27c3954a7b8b52 0x1124222867894fb 0x2a061788a7294ff 0x29562418a550909) (w 0x253a4eec2ef13b9 0x132c255494f8b56 0x12ac02b84a89507 0x2292542c4ef09da))) (q (q (w 0x10f43734a878772 0x1e7c2414a899012 0x3741f4479f890a 0x2a360d687429517) (w 0x5c02a80510229 0x15402888ae951f 0x2a16542832c9523 0x7143f481790909)) (q (w 0x5e627784eb0392 0x253e27784ed129d 0x1d0a474c8e904c1 0x2a443c741a38346) (w 0x203415a82d90282 0x68c25584ad0b46 0x13bc1ab81c509da 0x17ba0d1c2570436)))) (q (q (q (w 0xab415a880d0b46 0x68a548c4ed09e2 0x253a0d1c743035a 0x1d0c0d18779035a) (w 0x29e614b8a788347 0x1b1411886071255 0x13ac27887db028e 0x2192495c5d50b5e)) (q (w 0xd8c0ed837d13b2 0x268c2b1855f0b6a 0x145441282c50a96 0x86c3cc84e1097a) (w 0xd8e15a81a30fea 0x50c37384371011 0xd8c40082310d8a 0x18bc16c82911256))) (q (q (w 0xd8e2b6821b056a 0x1454412855f0e1d 0x2a4e13887789257 0xa64544436386c6) (w 0x15ac20b867a9513 0x63430883c107d2 0x1984237879904ca 0x1b6254ac4e1036e)) (q (w 0x5cc54a80df04be 0x93412782af02e2 0x86c3cc84e105aa 0x68c3fa823513b2) (w 0xb405c8610952b 0xee429d883107aa 0xa4c54486610f72 0x1e642708a95052e)))))) (q (q (q (q (q (w 0x68c3fa823513b2 0x2a2452b87b8952b 0x120c0b682ef049a 0x8d454a87e9090a) (w 0x1f2c3bc82750ebe 0xd8c40685a50b4e 0xd8e27784eb0ada 0x164454ac3b91161)) (q (w 0x13ac54488090f72 0x16444044a9789de 0x13bc27581a9090a 0x11fc12583da8353) (w 0x68c3fa846f0972 0x1ee417a8a890f72 0x68e0d487e91512 0x6a615a85ef1019))) (q (q (w 0x13b427882710ef2 0x86c0d182d5055a 0x9d43af41a386c6 0x16640bc41a38346) (w 0xab40d441798fd2 0x20320d4c4ed09e2 0x6a60d482b50b4a 0x199a1b1c5a50bc9)) (q (w 0x206a54cc293052e 0x9e44024a9b9042 0x186c33941a38346 0x217e307885e953b) (w 0x248a48bc319122d 0x1d0a190c32101be 0x3b41fb41a38346 0x68e54681a29247)))) (q (q (q (w 0x932546c6670d3d 0x5e43a14a9f82da 0x2a8613c874282f3 0x1c3a551c2f510a1) (w 0x1102387c81b0aca 0x982220c58f01aa 0x13d4432458f8466 0x1441974aa589ee)) (q (w 0x11fc4f1847a80a3 0xb36166848c93c7 0x19a2553c39d08c5 0xac44d14aa98c1e) (w 0x2ab621b86e69557 0xb52557c9250fe9 0x23843f44ab18442 0x2ace179833691c3))) (q (q (w 0x2ad60488127026d 0x13bc27585910915 0x2ae630b8654956f 0x6424eac37b13a9) (w 0xac43324ab99572 0x246c4124abb856e 0x2af613a87429237 0x2ab255fc2710e85)) (q (w 0x8d421787b9145e 0x1d7c4048abf0ef2 0x5e23edc7db157a 0x12d45508805098e) (w 0x2ab60e7824c82f3 0x183c14b816f0499 0x12540c886550c2e 0x20842f188a303fe))))) (q (q (q (q (w 0x22a415a80dd01be 0x1e6427082351056 0x5be3ed844b131e 0x1d7c40687431526) (w 0x2a142544a93957a 0x97c5188910950b 0x72438e81bf0312 0x2af43af4a3189de)) (q (w 0x2b0e06f86109583 0x19821a0c13f0682 0x15b42e94ac5855e 0x2aba563c5f30bca) (w 0x1de4549825f1462 0x7645044a31957e 0xd043308a098442 0x138415782b31462))) (q (q (w 0x93c126802b0f32 0x2afc3bc82350fb6 0xbec1b343419582 0x16e433c839b09ea) (w 0x11bc1dc856b103a 0x19940c8806d018a 0x184432a86270c56 0x183c305861b091a)) (q (w 0x51406f80dd03a2 0x98c1108223043a 0xd0416a82d7112e 0x934015879909c2) (w 0x1de411a87db049e 0x2a12036cac1157e 0xd5c27684d30b46 0x51c112434189de)))) (q (q (q (w 0xb5416b8669039e 0x249406e825f0c1e 0x1fd44ec8917031a 0xac03688010682) (w 0xf843cc824f049a 0x2afc3bc82351526 0x1b63ed87431582 0x199424680c107ad)) (q (w 0x8d43cc84e113b2 0x69c3c3439b8772 0x3741cd87f51222 0x20f440f853b0626) (w 0xa5c14987b90772 0x13b40df806d1512 0x2a4c27781c90e3a 0x2b0455f8779046a))) (q (q (w 0x26040bb406d8e86 0x1234328867b0782 0x13843328661036e 0x116c2a641bf8f32) (w 0x16e611081d905b6 0x6fc190c18d0641 0xabc1598a910fea 0xac2228a930baa)) (q (w 0x93440085b9049e 0x1de4560806d046a 0x3120dfc7db157e 0x29fc31584f51306) (w 0x374308860b03a2 0xb5c131814501be 0x138440085b9037e 0x934015806d0f32))))))))) (q (q (q (q (q (q (q (q (w 0x1de411a87db049e 0x20220dfcac1157e 0x13b415685eb0be6 0x37455482248b73) (w 0x7d40e7814701be 0xb5416b889704c6 0xac0df85410b72 0x2a4c3cc824f049a)) (q (w 0x2b0455f8779046a 0x25bc43241bf8fb6 0x1e6427082b3059e 0x133c47045b98fb6) (w 0xe6c3fa85a30956 0x98c0c480dd07ca 0x13bc27685b9112e 0x1f6c2228449046a))) (q (q (w 0x2a243dc8293052e 0xe6c56388008737 0x20243dc83b90a76 0x13c40df82911512) (w 0x8d454984eb09da 0x1d0c5608abf0ef2 0x3431d406d80da 0x27c01581bf882a)) (q (w 0x20bc44b824d008a 0x9d43af82350f0a 0x1b43e581a90f32 0x2adc46387e88737) (w 0x9c43bc886102da 0xd4405980d1061a 0x1ee414c86e71012 0xbdc1ed45b99512)))) (q (q (q (w 0x38c31b860f0182 0x1792313c09d0f32 0xfc445786698be6 0x1b1403e805911ee) (w 0x71427684f1028e 0x1f6c22c81a306ae 0x19ee17a884c87e3 0x1c765178569116d)) (q (w 0x135c0c085910909 0x11fa3ccc4ef09d6 0x229446385650496 0x1e643f482f5103b) (w 0xd44038809b076a 0x1f6c22c81a306ae 0x169433441a380ce 0x51c3d088af1002))) (q (q (w 0x19b40d186c50112 0xd5c0e284ed09e2 0x225c02286271012 0x1f2c0d4882f0296) (w 0x1f6c55f87790736 0x1b455e875f0e86 0x218417a81768347 0xc05480b907b2)) (q (w 0x185431b864d082a 0xfc416c81f50c2e 0x52c0d1806310d6 0x20bc44b88090312) (w 0x8d414b82930b72 0x2afc3bc839b0352 0x1f2c2708abd0ebe 0x1d7a054c74300da))))) (q (q (q (q (w 0x1b9c0d1cabd0e3a 0x62444b40a98152 0xe6e1ab832e86a3 0x16a41cd82cb151d) (w 0x3c41fb83f91066 0x2a43dc83c50806 0x1f2c1ad81c9038a 0x1b43e580ed00da)) (q (w 0x11e454b87e880db 0x1d7c11a8861049e 0x12d405980d307b2 0x1fd2054c3b900da) (w 0x13b419684c10f0e 0x1b425a84ef06ae 0x9d43af816f101a 0x201455f87790f96))) (q (q (w 0x21aa0e2c7431542 0x2a40e280630822 0x1f2c3a183d308b2 0x1f6c5508abf0ef2) (w 0x71606086108153 0x13043fa8a7b0f1d 0x2af43af88970312 0x68c37380a90352)) (q (w 0x13b43a18abf0ef2 0x1b425a84ef06ae 0x2182054caa1100a 0x5bc40641a382da) (w 0x5e4400875f0682 0x1d0c4a787790992 0x1b425a84c10fea 0x5be55088050f96)))) (q (q (q (w 0x131c3f485970341 0x1d0c0b78a7b0f1e 0x2a43dc84c10fea 0x2a84402806d096a) (w 0x13b41ab84eb09de 0xe0c1bd854a80db 0xb6408e82d48153 0x5be2fa8956823b)) (q (w 0x1ffa0bcc2fb07a9 0xad42ef41a18a8e 0x72633f856a8353 0x118a1a0c2230a99) (w 0x7c356435786c2 0x29ca1adc0150036 0x24ba1b0c2f7062a 0xbc41a4439b88e6))) (q (q (w 0x11e62da834887e3 0xbc41b08a751465 0x138605c83b905ea 0x162275c51d0bc5) (w 0x11cc3c344ed80fa 0x9b2277c4cb0a4e 0x10dc37144f18b4e 0x174424545b98faa)) (q (w 0xfc41ea46278b22 0x17d42f987dc87e3 0xbc418d83608cd3 0x19b606e83ea86c3) (w 0x57c2b582810cf9 0x1b1611a8897093a 0x2a0a373c5910911 0x1d0e2d184730a4e)))))) (q (q (q (q (q (w 0x18ec1bf80e107d5 0xee40ad800d0692 0x3605c80c1023e 0x108c219812306b5) (w 0x1d5c3b385f50ec2 0x15dc24140e180da 0x1dc42ff877a86b7 0x1d7e26584828c77)) (q (w 0xcf23bcc0dd12bd 0x14340c3478f804a 0x1d7e239875e8f33 0x1d6c1fe87610b22) (w 0x1b40e547b98eb2 0x1f2e036889e8397 0xa723edc06d1159 0x1b40f4429d80da))) (q (q (w 0xafe03682be83d3 0x252214fc06d053d 0x1b400a47e980da 0x6e036801a802b) (w 0x1bc200fc06d003d 0x1b433b46f180da 0xc3e036830e8cef 0x235a3fac06d1391)) (q (w 0xd5c1a4406d80da 0x47c395861b028a 0x27c42d4357805a 0x27c0614801823e) (w 0x47c1a48633125a 0x543564633805a 0x20261598664900b 0x1a9a406c7970d05)))) (q (q (q (w 0x1a6a426c015003e 0x6c354485b803e 0x14ea435c015003e 0x22b60ad889f846a) (w 0x201600f801b1009 0x135c0be85050909 0x5f4282848691af 0x146424e48e189ae)) (q (w 0x23de53a815d0316 0xcfe19f834308a9 0x1a1a1a1c36107d5 0x1fa21b0c015003e) (w 0xb2451244559396 0x72a497c29f1223 0x220c09e49498592 0x22b61dc88ac9107))) (q (q (w 0x4fc15986330321 0x195c06180070ef2 0x11142248a7f0c5a 0x1d92319c145005a) (w 0x20c44bb877f115a 0x257e13a8748929f 0x1114224894f0691 0x25dc4af874904e2)) (q (w 0xd0e06d8342929f 0xee41ea82f1129d 0x25de1388748929f 0x216a12dc4cf04b5) (w 0xb5242dc0150036 0x260612681d1039e 0x19842b5818b02b9 0x260414982970cfe))))) (q (q (q (q (w 0x17b423a86c504be 0x1a0c1bf838307d6 0xcfc24686110772 0x6421c1c689046a) (w 0x98c13282b30926 0x24f4291449387ca 0x97c16d849d0292 0x7444c081cf03b2)) (q (w 0x19920e8c235049a 0x74433fc293052e 0x17b423a815d13b2 0x105c2b5849307d6) (w 0x192c32c8383068a 0x8d434f8611091a 0x2fc05c88ad113e 0x144a7877f0eca))) (q (q (w 0x257c1eb83d5005a 0x29143a443458772 0xd164bb83448707 0x192e26b8501090d) (w 0xfac24982af0391 0x25fc00380a30ef2 0xd5a051c11f0186 0xb443bc82670092)) (q (w 0x116c31983650a9a 0xfbc1f587451172 0x9241a286d312fe 0xb42228449023e) (w 0x1d2c41883b907aa 0xc6c1f540c38e7a 0x2dc1ab81c981be 0x112412487310186)))) (q (q (q (w 0x20c41dc83d5088a 0x23ec36b40c3950e 0x30e13a80c286cb 0x13fa319c46f08fd) (w 0x144c2a3854b0442 0x1cfc34885a30dfa 0xcc418d83190c22 0x17ac10b813c8d23)) (q (w 0x1fa40e585a30582 0x24f61648a288d8b 0xa7c362850d0ba5 0x16f42ca8151127a) (w 0xfac06d894f8bea 0x47c1dc87450d22 0x1a46178873d0de6 0x2dc348892f0c51))) (q (q (w 0x16f42fa84370da6 0x1bcc3a5873b0e7a 0xf5c1ea8275005a 0xd141dc80c3150e) (w 0xb244a840c384de 0xd0c08246918b46 0xee41f083d30822 0x1adc03480050b5e)) (q (w 0xf5c1ea80b314ca 0x1cc422284590772 0x15dc22a43438296 0x135c470848302ca) (w 0x1dec2f985010c96 0xbd43b985910686 0x1d3438e80b90dae 0xf5417783d70e62))))))) (q (q (q (q (q (q (w 0x28a1a1c5bd0772 0xd243168657115a 0x11241dc8a7f0cea 0x45c051c2f1088a) (w 0xf5c1ea802d000a 0xd1406183430772 0xd2445688d08c5b 0xf5c1ea800505f6)) (q (w 0x111422483b90186 0x1d6438e86e2925f 0x30c1a1862d125e 0x37c496492f868a) (w 0x2dc45c83570f72 0xbbc1dc86d5028a 0xd5c38e80a286af 0xd0c49784750c5a))) (q (q (w 0x141a28449088a 0x30c1eb83d5005a 0x10dc36b43438772 0x1dc4316c0bf06af) (w 0xee406183d70e9a 0x16e2497c343068a 0xd0c1a28117150e 0x2fc45286e292a3)) (q (w 0xf5c1ea895111a2 0x1d5a4a8c3b90186 0x257e061834302a2 0xff42bb84d70905) (w 0x164423a80e10ec2 0x233c111805e81c3 0x144c2f548cf8152 0x151c10e85249307)))) (q (q (q (w 0x24b419889c98a9a 0x24f43624a2587d6 0x143451280db1453 0x1fa2518c54109e6) (w 0x1e3427f85a3039a 0x289637b83eb144a 0x11b43ad8a410df9 0x121c31384cf0aee)) (q (w 0x36c1f286c503ca 0x28c442a8a77144a 0x187c347869d119e 0xbbc1dc860b091a) (w 0x15042fa872f08ea 0x72417885910dee 0x1b5405b895f01c2 0xd143978757086e))) (q (q (w 0xf5401682ef000a 0xd0c1dc80c307ae 0x1b82070c951125e 0x1b4a313c14b02a2) (w 0x1b1639d869d886e 0x135c470835b08a9 0x16f433487dd0a02 0x19821adc70d0b22)) (q (w 0xfac0e88293052e 0x15ac249815d11ee 0x2fc4678683082e 0x1a2419f86110d3e) (w 0x191c30f8235115a 0x227c24686590c16 0x2a7a0e8c0b90772 0x1ba4314864b0522))))) (q (q (q (q (w 0x744334835b086e 0x38411a80bf0d8a 0xd0c497895108ea 0xbbc00283450b7a) (w 0xee41eb83d5005a 0xb400280a281c3 0x1d9c05f878107aa 0x3841dc80c307ae)) (q (w 0x28c21b87e28147 0x3843b380bf0dde 0x30c1a283b907ae 0x30e12b886e8147) (w 0x1c1c2f982710e89 0x52c0a786ae81c3 0x50423183a903a3 0x1a1c21f80148687))) (q (q (w 0x321adc38f04e2 0xd6c01e801b06be 0xe3c12b810d0222 0x4e409e85ef10e2) (w 0x16f412b80eb058e 0xd0c05f84450b4e 0x20c407080c3017e 0x10fc2158a70801b)) (q (w 0xd0e138873a81c3 0x55c0ac87a10d5d 0x28b41a1435b8282 0x360518345001a) (w 0x28c00682710e95 0x28e0a586d2801b 0x96a1a2c2750e75 0x24222ac59902fe)))) (q (q (q (w 0x9c4397449380fe 0x8a411781ca8c3f 0x191e13887708453 0xaf40e546838e76) (w 0x20b43fe42bd8586 0x1b1613a874a8587 0x1d2c416c2710f01 0x23de13a8766919f)) (q (w 0xf52400c0c11001 0x82497c3b913d6 0x254600a801f0036 0x20024afc2750da9) (w 0x28961f389eb808e 0x344974a318772 0x218e10d8862925f 0x229439e8501129d))) (q (q (w 0x54449e829f10aa 0x1bcc3a485950bea 0x17d42fc8810929f 0x36c13a894e9483) (w 0x24bc1dc8345103e 0x1e341f34345801a 0x1644286848b08e6 0xf5417788d102fa)) (q (w 0x1fa43b2872f0772 0x54449e878d0b46 0x17d440f80db07ce 0xd1437b87570eca) (w 0xd16006892f0772 0x24a23c6c92f0d05 0x1e4c25687dd0a26 0x1a40d287d70d82)))))) (q (q (q (q (q (w 0x10440828319035e 0x16bc1f083d30166 0x28bc31383130e76 0xf9c3c683d7046a) (w 0x341dc881f01b6 0x1d223c6c345125e 0xacc44b494f8d3a 0x412393c5250e4e)) (q (w 0x24a4365806908ca 0x5f412d44659482 0x216c17785ed0dea 0x1fa4212843507aa) (w 0x168c3948465127a 0xc6418a87fb0e4e 0x225a232c0db0772 0x17b60c88665055e))) (q (q (w 0x56c34f843708c9 0x2cc4a7811f008e 0xee41f389eb0c4e 0x2fc006881f0f1a) (w 0xb62232c92f068a 0x225c2f6814903ea 0x1ba415681cd1252 0x168c48185e90fd2)) (q (w 0xc5449e86e50e4e 0x1b442de85f50632 0x27ac31384650dda 0x123434f86490caa) (w 0x2fc060815b0c1e 0x11c06d811f0172 0x3440f83b907ce 0x52649783450f1a)))) (q (q (q (w 0x21321a2c01b06c1 0x5241eb43618036 0xb0c3ce41498772 0x1b12161c3130632) (w 0x151c40944658292 0x11cc24184f30a02 0xcc43ce8591099e 0x87416c45ed85de)) (q (w 0x17b41ea46278566 0xc543fe87271032 0x56c34f874b0632 0x207c1dc83e7008e) (w 0x11943b387ab001a 0x1d9c40f8a310292 0x17b6006814908ca 0x21840b686e71031))) (q (q (w 0x1ff43c084cf08e6 0xbbc18c82c30f3a 0x1d9c1f385ed07b2 0x340a4874b08ca) (w 0x7ec0c8400d8772 0xfc20a4c13f0ef2 0x2f405b82c38c36 0xff426b8554816f)) (q (w 0xf5205ec7610eb2 0x195432f860f05fa 0x12540ff80490322 0xee41f58a1904ce) (w 0x1144227873308cb 0x17b600682b50ef2 0xbdc1ec80250671 0x1b1617b8a808c93))))) (q (q (q (q (w 0x1ccc373c3b907aa 0x37c0068451089e 0x21bc15a87790bda 0xe7c3c745ed801a) (w 0x1a7c17e852107b2 0x195432d865f0c1e 0xe0424a81ff0322 0x3742f188e90b6a)) (q (w 0xf9c02382b510ae 0xbf6006881f0772 0x17b639985ed10de 0xf6237ac1cf05b5) (w 0xb7c36247278d8a 0x114422784648f1b 0x3415a8779023e 0x147628e85de88cb))) (q (q (w 0x25fa2f6c2750bd9 0x1b1432483d9016e 0x3415a87790772 0x2de23283e501be) (w 0x21b2232c15f1465 0x114405b46498bda 0x1d3c32482fd089e 0x72a05bc00d0bda)) (q (w 0x2da17ec2bd119a 0x1dc43bf88310c5a 0x17b6138800d0896 0x1d241eb80bf0d39) (w 0xee422585ed0e76 0x15322f6c0b7001a 0x289440f462d83b2 0x2dc1dc83d70bda)))) (q (q (q (w 0x1b1430d84648bdb 0x1b12232c2f705ea 0xf54006844f08a2 0x2e412b8005113e) (w 0x2dc2f683b907ae 0x1924270883c8c93 0x227c11a83d507ae 0x3412b80050772)) (q (w 0x1d72006c5ed016e 0x2de006874104ea 0x13a42b5823510e5 0x3405b84e70772) (w 0x2de48a84aa801b 0x12aa270c17d11cd 0x109438044e78a56 0x72c306823c8a57))) (q (q (w 0x17b60a388da847b 0x72a324c44b103d 0x82409e469d841e 0x8f614e823c8f1f) (w 0x1e7603380630d35 0x12123d5c0e50d15 0x144c255437186e2 0x62c24c484d8bbe)) (q (w 0x10d400f44998a32 0x265451c4519884a 0x21b6006885290af 0xc32473c5390bdd) (w 0x11441f3492f8302 0x168c37e4451863e 0x10d4295493d8a66 0x8a429780bc8a57)))))))) (q (q (q (q (q (q (q (w 0x150437b82a10fb6 0x108c2198804817b 0x25fe06f8a38929f 0xcb24f5c5130959) (w 0x85c2f74a258a66 0x15dc2444a31827a 0x6241324a338ada 0x233616088cc94e7)) (q (w 0x29d613c800d1029 0x294253bc65714fd 0xc4c4f54a81831a 0x27160a389c493d7) (w 0x1b1422785b5121d 0x24b406f80dd07b2 0x1e82228c3b908a2 0x10dc53a47a1828e))) (q (q (w 0x1baa487c00d0fbe 0x21d411a890f145e 0x1b22487c00d10da 0x207a53ac069138a) (w 0x2a0e53a810501b6 0x2e422284490dcd 0x1b9e43683b90392 0x24b453f86570291)) (q (w 0x72442882f10d8a 0x112400687a30772 0x37439346c5888a 0x111437386c501be) (w 0x341dc87a30892 0x36c53a81048d8b 0x52c0598a828dcf 0xee443688b70dd6)))) (q (q (q (w 0xa5c0bb4727801a 0x193453ac24f04a2 0x37442882f70c16 0x1b14393881f01be) (w 0x243c22c8411150e 0x8d41f087a307a6 0xbde436800d10ea 0x1b1611682270395)) (q (w 0x1baa393c64f0c41 0x2942436c0bf086e 0x27e2487c2af0566 0xabc40449f98446) (w 0x294628688549013 0xa843ed822914a5 0x82c1148a4e8543 0x82e26b85010542))) (q (q (w 0x22ba150c27905ed 0x289a29bc537071e 0x1cc2513c53d042a 0x14dc5134a4f84e6) (w 0x289e535819a8a6f 0xb2414f8a510fd1 0x20c0e54a5192ae 0x120c3cc848894d7)) (q (w 0x14c25747998b22 0x29262c88a489507 0x22c2542c5350955 0x164428086290afa) (w 0x2de05b84ae9513 0x168c0e5806d1509 0x2a16263800c80db 0x1552548c2c10395))))) (q (q (q (q (w 0x2432549c50703be 0x14bc3fa490d8456 0x1212154c7db0552 0x15dc314879f03ca) (w 0x17ec28085910aea 0x272c3ed41e589aa 0x14042c885bd10aa 0x272e00781868feb)) (q (w 0x252254bc18913d5 0x1c0c24249498582 0x162c314857d0c26 0x184e26a85010bf6) (w 0x1bec3c087f50dad 0xd1404381368feb 0x4a421f842b0fb6 0x40c07e88b70da6))) (q (q (w 0x13540f286130b62 0x1cbc3798a870e7a 0xee41e9858b0bf6 0x184e2658a0483cb) (w 0x4ba0f2c1e50e8d 0x123433f41ef83de 0x14de29b84a2940b 0x1cf254fc23710c9)) (q (w 0x1f6c0b0850d150e 0x25f450782150fd2 0x1d2c2ce88950da6 0xa1415541618de6) (w 0x25f618687988557 0x9cc07e81030a6d 0x2a8c07ec73d147a 0x1cf2081c5d50e76)))) (q (q (q (w 0x40c2078a3d1546 0x293a081c1610b16 0x1d04081873f08a2 0x40e0b087450e66) (w 0x175439d8a8701f9 0x2fc369858b086e 0x12c421b873a81fb 0x2fc36980fd0e7e)) (q (w 0x3f61dc81610206 0x9cc29b80db0c91 0x40e39d874b0146 0x1cfa0b0c21d0cfd) (w 0x2a1c258873d0206 0x17c43a5873b1446 0x1cbc1dc80fd0bfa 0x14d453740fd83ca))) (q (q (w 0x2bc20f83d08207 0x3c620180f0815f 0x48a0f2c58d1479 0x131438f41238bea) (w 0xb8e171889a87a3 0x1caa207c1d512e9 0x12f4162441f823e 0x11462d489c6858b)) (q (w 0xaa2258c11f14f9 0x138c55242a98be6 0x17f60c5870a8a6f 0x268a0a4c0070291) (w 0x17cc05e470b8572 0xb7e16f8464817b 0x2f2232c4bb0e25 0xb0433b40bd854e)))))) (q (q (q (q (q (w 0x16f438887138592 0x1cae52f81748e3f 0x9e407ec27701f9 0x23d429989b09137) (w 0x11cc2d184e100da 0x82c4d849758e4a 0xbf24e3c7250be6 0x215249dc2bd1276)) (q (w 0x2a342924a2386ea 0x28f608881388a4b 0x294207ec0fd0e8d 0x293e2f8859d0b2a) (w 0x1d0a473c2c911cd 0x1940824a51841e 0x133429989e494bf 0x2fc36b4a6f88e6))) (q (q (w 0x2a1e05f86e494fb 0x290a3c7c78f115d 0x16744234a438bf6 0x1b9c32448478b16) (w 0x240c3fc46e78896 0x17cc4e387ed0976 0x52c37388170b7a 0x200c07e82f70166)) (q (w 0xf4c1f084110fbe 0x226c41880bf0dd6 0x1b9c40b49c790a6 0x12d4059814b12ea) (w 0xf4c1f084110fbe 0x12fc3fc84c50fda 0x3f417b89c7101e 0x1d8c05f86eb1006)))) (q (q (q (w 0x3f6421889b1062 0x3f444d886d1061 0x3f6421889b0ec6 0x3417bc4c70e79) (w 0x2a5c2f146e781fa 0x1fb622588a311d2 0x1644421c4731529 0x3425a86e70a02)) (q (w 0x12d442146e781fa 0x14042c880fd001a 0x3437389fc9087 0x237412946e781fa) (w 0x2fc14c885110db 0x22c244dc00d096a 0x2802458c5910b9a 0x1b9e07e800d0dce))) (q (q (w 0x1cc246ec2b50fd9 0x1ea40064975856a 0x8a445d806c938f 0x16f42f989029177) (w 0x271e07e89c7151b 0x1f9254aca8501f9 0x2a8654a8a978982 0x271e07e800d138e)) (q (w 0x178a42cc8590fad 0x1614289826d055a 0xc4c06d84af095a 0x112c2d588a307d2) (w 0xee40ca8a850faa 0x1dca136c00d096a 0xee454287d511ba 0x1b9c136800d096a))))) (q (q (q (q (w 0x1b9a136c0fd138e 0x28bc2dc44ad84e2 0x1d642568773046a 0x2a841368459152a) (w 0x210c136c0fd001a 0x1d0c0cf87908b0b 0x14042c886130be6 0x16e626087d6833f)) (q (w 0x93405c80c11409 0x8d4430889f13b2 0xee440587fd0f02 0x22843fa4791800a) (w 0x1e442f988550522 0x192c241816d0aee 0x12d444a8a5705de 0x14042c886e7001a))) (q (q (w 0x12b407e858504da 0x86c464855c8c97 0x1b540a2879185b6 0x17cc42a80bd0522) (w 0x12d432587670eae 0x164423a80fd001a 0x2f6373826d0a02 0x11c400833307b1)) (q (w 0xee422588a307d2 0x16e43fac0fd001a 0x16e607e800d04ae 0x178c24881ff1471) (w 0x20ac02382b51152 0xee422588a30fea 0x1fd607e811f001a 0x227c0c58a051301)))) (q (q (q (w 0x1dc415a88a9046a 0x16e43fa87d70fb2 0x47c41880b90182 0x161413684750772) (w 0x13043ad40bd817a 0x3f400685850b73 0x227c4c040bd817a 0x1dd23fac2b5046a)) (q (w 0x9c43fa88018982 0x20c405c8a890522 0x12d41dc864b023e 0x11d437380fd001a) (w 0x2f42ff858504da 0x3f400685850b72 0x9b626387d4817b 0x2f42c2c2750dcd))) (q (q (w 0x192e2638a96817b 0x323fac1470d85 0x20c605e80fd1232 0x1d6a421c4c90fb9) (w 0x1dea44ac761097a 0x13243b048c98992 0x3405e88c8938f 0x22c44ab4a0581fa)) (q (w 0x204c2d1806d0582 0x132423984e10e42 0x12d41dc8a0511ba 0x12b441886e7001a) (w 0x3442180fd017a 0x3446180fd017a 0x1ba2256c0bd01fa 0x226c25680bd086e))))))) (q (q (q (q (q (q (w 0x3f441884730b22 0x271c07e800d0992 0x12b607e80bd001a 0x230a373c0db1089) (w 0x3f405e800d095a 0x10e41a240bd8b0a 0x17cc3f140fd884e 0x58416c44ad8bfe)) (q (w 0x4f20b0cabb05ae 0x10cc2dd45858102 0x73c2a648318846 0x10e4380484383b2) (w 0x8240e5489b884e 0x6542d587509163 0x109c21c89508b57 0x23761108aba8ea3))) (q (q (w 0x2816239818111d9 0x10bc52bc4370db9 0xa5414d8664950b 0xb5c46e82da852b) (w 0xbcc1cf83668537 0xf4433c436789ea 0x23761f48795077e 0x58414d81b30cfd)) (q (w 0x6ce11b824e82c3 0x8de14b86f504a5 0x94e22588210fd9 0x15d42be85b31099) (w 0x16ce26485468537 0xd7400d801f05cd 0x1b8237ac3090606 0x14cc53047ed887a)))) (q (q (q (w 0x109c21c8804909b 0x37c10e8a389513 0xfa61df83e8952b 0x31408e89670321) (w 0x182c307862b0caa 0x47645482b5023e 0x47c305862b0189 0x2a2e1e08a8a952f)) (q (w 0x178c0c489eb1145 0xad422588891042 0x27ae0a284609147 0x162550c2230d65) (w 0xca619484b3071e 0x1fb2551c07d0125 0xac08e4aa58532 0x47611a8785049a))) (q (q (w 0x21143bc80df154a 0x1dc424780bd056a 0xd0e21787e30686 0xd0e1a1842f0ead) (w 0x2f41a182710e6d 0x2a1614c8a849553 0x21143bc80df023a 0x123c554876d056a)) (q (w 0xd0c3e087b10ea6 0x1644309411d817a 0x2abe21e88709553 0x94a55bc2710ef5) (w 0x2afe3bd8abd856a 0x1622160c2c1068d 0xa6436b4ac1878e 0x29862968a60958f))))) (q (q (q (q (w 0x206a539ca73095d 0x148c2324ac9877e 0x6340c5860f0d2e 0xab448188970fae) (w 0x1e1405d80b5068e 0xddc2de878b0a82 0x1c1c3b882990fc6 0x29c413a87e30eae)) (q (w 0x1f5421e84270dc2 0x10e45384acb8872 0x294c0e54acd884e 0x15f42e084e10452) (w 0x13622e0c4d70a02 0x167413c8841109a 0x1c341058acc909b 0x14fe29f85588417))) (q (q (w 0x294e3a284bf0e7d 0x10f407e82ab0d71 0x92454985d10aa6 0xd1c4888a908aa7) (w 0x215428380fd0ba3 0x1bcc23285130aa6 0x16bc26d873d0b26 0xb842324507891e)) (q (w 0x240c39f42e1858e 0x1b8a283c5070b7a 0x11145644553828a 0x2a9c29186970cbe) (w 0x62c36981451312 0x1d042cd8465087a 0x148e2378257000a 0x148a34bc7130bd5)))) (q (q (q (w 0x148e2ea85410972 0x109c33b82c110d5 0x16f438a875b1222 0x19de48182c18872) (w 0x1c5a291c5bd0a46 0x1d6438f8347084e 0x1d32291c4390a46 0x16f434b42e185c2)) (q (w 0x1a5c28984648d2f 0x1a5c38386fa8d2f 0x141c39d852305c2 0xb8628385bd0cee) (w 0xb843b9826f0eb1 0x9be283873b0a46 0x249440d825f1041 0x10f436942e1922e))) (q (q (w 0x1d2c22589e90a0f 0xc2137c73b04de 0x1ab2115c1b90456 0x27a4369452380c2) (w 0xc234bc8f30cef 0xd1a018c09703d6 0x3f4369814511e2 0x25e148843d0e96)) (q (w 0x164c04b88550e95 0x112c33b40978a02 0x1cec137843d012e 0x7ae2bf85d2812f) (w 0x1b4a04bc0970e89 0x25c21e826f91f6 0x51444740978e76 0xb5c11088088cef)))))) (q (q (q (q (q (w 0x17cc46c46b985b6 0xf8422f846311e6 0x25e0a28459012e 0x141a032c06513ed) (w 0xc7c41c4097812e 0x10f4377431f8a2e 0x8ae03f822a8a2f 0x14821f5c3c107d5)) (q (w 0x72a290c5dd0406 0x13cc286854713fe 0x1bee2de86910b46 0x1722389c0bb018d) (w 0x1d4435785c98102 0x11741c983a5028a 0x117c0a08097087a 0x1c7e0a285168d5f))) (q (q (w 0xa52410c2750ec1 0x236633a86b90c4e 0x1ba218ac31511b9 0x51445988dd887a) (w 0x1d9a357c45f0d5e 0x37456148f1957a 0x19d440482d69223 0x1fca48bcaa70532)) (q (w 0x17223f9c4e508ca 0x10f44d4875103a2 0xd1c3f987168b93 0x202c2de85f31206) (w 0xacc15781cf10ca 0xa6416b824d055a 0xe741d285c90f12 0x109c21c84630726)))) (q (q (q (w 0x1124225811f012e 0x172611a86af088a 0x99415982af1571 0x13940d04751905e) (w 0x245c46e41a189c6 0xe8c3f587ff14f2 0x1114224811f08c6 0x17262e482350d5e)) (q (w 0x277a492c8b91025 0x11942cd865f03fe 0x9d43ac47f38fe6 0xe7416087f31353) (w 0x16f42f9890308c6 0x25c47b8541023e 0x1abc22284490896 0x22e441048f78b92))) (q (q (w 0x25c2e488f713bf 0x18a414887908b93 0x14042de85f30f23 0xa64556891691ef) (w 0x145c48bc2350f12 0x25c26b88f71016 0x1114224844b023e 0x23724fbc5c90d5e)) (q (w 0xe8c48bc7ff122e 0x1114224811f08c6 0x1d9a4fbc6af13ee 0x277c26b827511ee) (w 0x112c04b85c913ee 0x2a9c3f945c98d5e 0x240c38387730eea 0x1c1e2de85410be6))))) (q (q (q (q (w 0x1c1c4efc8b9156d 0x1124225811f012e 0x20b42e486af088a 0x1724357844b012e) (w 0x27de26b88f68e0f 0x25c2e4870713be 0x1c1c225882c8e0f 0x172635780970b92)) (q (w 0x1c1e18c8ab30fe5 0x514416c43d0dc9 0x154e21e855293bf 0x17cc48189df0e0e) (w 0x1124225811f0a82 0x1abc2e4845b088a 0x24441f549ff8b7a 0xbe41798a7f0c22))) (q (q (w 0xfae18c8321066e 0x195428989590cbd 0x7ec15681910bde 0xf9418d826504c6) (w 0x20244174a9192e2 0xbcc53f86751222 0x168c548833705f2 0x23744b883eb105a)) (q (w 0x112408f814514f2 0x1abc2e4845b088a 0x154c4ff82350b7a 0x1c1c16042f38b92) (w 0x16f42a085f31206 0xcf4013847e8583 0x2a44308856705f2 0x154e32b81490636)))) (q (q (w 0x24440e4804111d5 0xcdc19d82f900be 0xbe608f86230aa6 0x1a6453f84f51391) (w 0xfac41685a305f2 0x47c160882112e2 0x116c22284490896 0x51c04b86af0b7a)) (q (w 0x26a417985c9028a 0x19b2160c09705e6 0xc8454b82f38782 0xbcc30742f98632) (w 0x179c05f0c42 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,972895727750643848),(5,53330475188253),(6,66527433515093),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(24,515044718533180521813973803150),(40,126457663250575),(50,92368775815305),(53,515045624710964332880672653447),(54,631419546256495266526410383522),(55,138003206561927),(75,9335011860384760733783),(81,11275608092),(84,508963938873499696),(86,100067639189659),(87,117661972979867),(91,628947897750361596845895303334),(94,16979255381),(97,1499188),(99,30240126771220),(101,1108005919353659542),(103,118209647976595),(108,1121513419298078901),(112,1139533864852758624),(120,14430150839),(126,139102516789416),(129,9408884439714383716527),(131,81917307691037),(133,698225385201766319417202982924),(138,8043636202331213807758),(142,9372085527155850346583),(143,67),(144,9335137996365948010692),(145,9408979023553701355727),(159,47832447107091),(164,1324114371378864147),(173,15089819494550180372486),(174,222108194734179),(175,224307217989731),(176,14905541230839514701856),(177,136903627808918),(183,1148557009711014078),(186,1315079681447600132),(187,1315106069726666756),(188,55531042127949),(195,810742502202318980),(199,1324087980348203017),(200,1324114368627269638),(205,609136625549358428175966994566),(206,1035927981531652230),(207,9408979020804251230377),(208,131948576833616),(209,90713400713236),(212,69827176546359),(217,32989308690452),(218,1148557009375518910),(219,1806001728584532012),(223,212945636320753039272520499204),(226,119989023840511190087385094),(228,47834259185671),(229,102266259734690),(232,10804756496),(241,73752924623199418436657316),(242,1153058409308528856),(243,6383316631413488566420),(244,623995533130310267332200071364),(245,9445872510601273172156),(247,71635791567149200395419796),(254,30239925592079),(256,86321998774414),(261,5192923329040936280440187898798176),(262,69824827506767),(264,77380661434356521609388238),(265,7047444454062500708488),(267,131957436235919),(276,1085469776657326242),(277,72845455396146612939227281),(283,29140078297108),(286,9408654724793481052317),(287,77380144857966262831538351),(288,75566866777478066511241399),(289,7748456756011550802067),(291,837769598330101906),(297,70126220505421030774784055),(301,9003051565391419875492),(308,126456656355462),(310,1026943868463816800),(311,92369446641761),(319,972865490509791241),(325,118211795779765),(326,9076897086833086128283),(327,9224227824150620029085),(330,1819512527667970077),(333,9261310487120478986302),(334,851279847053607069),(335,1139514621721690274),(336,761166618121920597),(337,508962288934977606),(340,77078356138405333248000157),(341,860291444757594268),(350,105015642783906),(351,1148522920622260386),(352,5172640915507684936527647288778807),(353,2150158272886847717543904834273284),(354,4686017992406793510960),(358,1002768005627685544232784904196),(366,80273342496835),(367,21103644621068987272914609235778748422),(368,4685941425714630418487),(369,32039670540121858879045636),(370,9224493560170953719986),(371,887298196832829572),(372,896305396087570564),(373,950348591616016516),(374,124804368744580),(377,215422725472717348348868214788),(379,125355600846953),(380,257522661221325975312876609540),(382,55314776489015142755049622),(384,11953940565911115702276),(389,125358554316997),(390,116561924366468),(391,1026940575633998021),(392,125358554259588),(394,2292174759029812583531766740074500),(395,468430991464718404),(399,4169432591651232735311),(400,468430991934283783),(401,12027736550504854511622),(404,609136323133350497794323972231),(406,117661570228358),(407,126457663250566),(415,1576329145255452749),(416,508966138500743185),(417,76776124638478873618284631),(418,119860593524904),(419,1153061708514320574),(420,15053020595190753755202),(422,923326993851793540),(424,91813382119477),(425,932334193106534532),(427,1139534412997115932),(428,986377388634980484),(429,1013398434428207132),(430,119860593524899),(432,981897982156128310),(433,1153061709118554327),(434,819740901672493110),(435,62129185595404),(440,604184865318429938479120285828),(446,468430992672694351),(449,2064438),(461,9408884439714383839398),(481,14757823148216879308818),(488,62129185644621),(500,51683154124822),(503,9408979020804116619421),(504,123314344715806503456063554),(507,118761685827734),(509,9076770979996205891767),(510,1067452075250319412),(512,32946918338680239438708780),(519,4132561606655657517102),(522,10256777048639016419346),(526,17114521813),(527,1918587496001439842308),(544,5111783781967674717941609830908100),(552,8560329699925943435414),(554,1040457421158785193),(562,60480052568151),(568,9261305965378909757502),(571,4501460462632102674469),(572,123315119627687931564097602),(574,508966138433806372),(579,1062977070777794724),(582,1823994134176776196),(585,6494042131851214160008),(588,4169432591651031146543),(593,1121527164602982497),(594,2064633),(595,616568497283720817802066059390),(598,1157564208629399648),(600,1918587497101152796676),(609,1080989266169765993),(624,9335097462319832473769),(627,74357830281905344559308966),(629,572019281391763503),(630,7305658333200229924999),(631,1148550411634647238),(632,9408695262138332397718),(636,1639371844329701452),(637,1639371844329701420),(638,1639371844329504812),(639,1639370194458083372),(643,139102516477980),(648,1135039063399170220),(651,1144053407868239900),(652,123708883837075),(654,572024230469156911),(656,906210496653181138927253831743),(657,6641485471804822683700),(658,311994441502579288907440308268),(661,1117016416471720056),(667,279807395833728110513388732462),(669,391858251249369095),(670,1144046262788145326),(671,5192925804921273132636621099106478),(685,77380661380308928101482672),(706,932349587208978577),(711,98410451886118),(717,56631627538470),(725,70126220951341721758015622),(729,544997684701659216),(732,1035926878462746676),(733,981901280825409620),(736,633901773933556344464017268898),(740,9335011834544626786336),(744,9445881516149313994914),(757,140754603065534),(758,794641),(766,468430989786751023),(768,9187577559523157352663),(773,1751936540138848260),(774,1148555905367113890),(775,1769950938648330244),(776,1787965337157812228),(777,9003096605238333579428),(778,1751958533056086060),(779,1769972931565568044),(780,3318039),(781,1842008532686258180),(782,486445941139349572),(783,12282396724),(786,8523368657781697724548),(787,62126098341920),(788,9445872513900143747260),(790,4169432579003291901989),(791,69823015346224),(792,3318037),(793,468430992873914404),(794,3186967),(796,3252503),(797,9482765964655509372982),(798,139104663568468),(799,3350807),(800,1769964133459124242),(803,123156644495414),(804,572010484829167638),(805,126459139006569),(807,3219749),(808,3252517),(813,3350823),(814,14352044320389790793794),(815,14499618272979467206722),(816,1783483730447679532),(817,14794766178158820032578),(818,1819512527466643500),(819,1842030525603495980),(820,1157565308946219104),(826,14942340130748496445506),(827,62128917299229),(828,14610298737421724516418),(829,468429892288667684),(830,1837537925454839866),(831,1819512527668027438),(832,3318111),(833,15033172022),(834,80273342496875),(835,92368775725188),(837,1026900988382969956),(838,954843394345042004),(840,140204511649967),(843,1144031964371845217),(845,138548264091780),(846,860289794953240738),(848,1143994578694602878),(849,1080944183911415920),(850,963850593599782998),(851,819735405523927094),(852,1035908187637710950),(853,1008886589873487968),(854,810728206269186100),(855,9335011834544626843735),(856,657604719426961424),(860,14905478176593353826336),(861,3837377668281373466660),(866,837766848812695697),(871,77078319285482021289984190),(876,17614360195764021198591594200123359236),(877,138548934582325),(883,83021651173429),(888,9408979020803177095330),(890,1031444175731146949),(892,454892702778163205),(893,5172640918228432599867863142826064),(894,1148557009711120609),(896,1117012568181407864),(897,14228693157),(901,69826370822199),(903,495453140528382039),(905,30240126771205),(907,1026940575633997924),(908,6644473876),(910,5704687645),(911,9372085517256621826081),(913,1148538315932745878),(915,2400521),(917,19949194683203772953444356),(922,8560329705973257527462),(929,1148550411634647206),(936,262474117966281357701614321670),(943,9003096605238333579460),(948,47834460635158),(949,77380144857964065217847501),(956,47832917008403),(962,32989040254996),(963,9408911461862038323398),(964,29140279623709),(966,32039855016569794759639046),(967,9371765741894151356558),(968,5192923331761462150484517486075936),(969,9408924972660920205478),(970,14647138180723541983236),(971,2576128490155799620174094440783916),(972,626467786025566774630070681732),(973,8855473082259450224692),(974,138549807693961),(975,604186074354943536044875022504),(976,62128917037073),(978,1116972980930379896),(980,1144039658134380649),(981,1026903737162039396),(982,1026920778719633462),(988,76471790025011701868167220),(997,623994323909329235074650570885),(1005,1139514621251829917),(1012,9445881518895878471842),(1014,1139533865322020892),(1017,38217860739756093822885803305158148162),(1018,1026899886589354017),(1024,1035927977974374454),(1026,981897982156111924),(1028,1819512527802261548),(1030,17614218290707897049534109230584750124),(1037,56631157776466),(1038,3837377677627759239221),(1039,51682885672982),(1041,1148536666665402566),(1042,572024230469492798),(1043,140754603065555),(1044,67624126308374),(1045,69825297047574),(1046,1139537163856953372),(1047,34088551882774),(1048,1139534415011627092),(1049,1148536666665402518),(1050,69822679760918),(1051,10134519894),(1052,495453140528439366),(1053,12950091770787864870978),(1054,51682885673030),(1055,9335174030110970544343),(1056,1153058410315186389),(1057,508963937866588197),(1058,69822679785494),(1059,1148557009912398040),(1060,4464621033075656753200),(1061,54432134520902),(1062,633902378470289162919185391823),(1063,1116979029250982008),(1064,47834460618772),(1065,983092),(1066,9445881522748867313852),(1067,2292169807571370293487072987627524),(1068,8486529217774857560160),(1069,138553096519884),(1070,10469965852),(1071,3173137230899041058820),(1072,30240126828564),(1073,12819243040),(1074,262470492037476332793191841836),(1075,572008835561603134),(1076,1026937271394050132),(1077,1035947774888738918),(1078,604184865318429859854844076052),(1079,442420),(1080,10469425180),(1081,876598),(1082,11342381110),(1083,8302007697010540576904),(1084,17047691390),(1085,69825498669118),(1086,46733808001044),(1087,140752589619408),(1088,16711942240),(1089,8043501077849718276238),(1090,1148553160883331262),(1091,69822679744544),(1092,69822679760934),(1093,74357940935341590908985522),(1094,45633759518740),(1095,62128917299232),(1096,2555860942180513008015369606545454),(1097,2271904730338006202848682145497134),(1098,8855473082259047522356),(1099,34088551882790),(1100,1153061709319946478),(1101,1139547059462455416),(1102,9408979025753060155582),(1103,391858251249393671),(1104,32989040255012),(1105,70126220505421030774726706),(1106,6778691666),(1107,9335097462319832735908),(1108,69822679785510),(1109,468426593351024648),(1110,123615875171906914477318165),(1111,9371765740244883914894),(1112,860289795288826018),(1113,7584096350),(1114,76473634987712128990462130),(1115,46734747541533),(1116,7584096288),(1117,2854842513474000280329566383196065650500247714),(1118,9445818464106941382829),(1119,100067437764742),(1120,9445881522749001547966),(1121,131956831363177),(1122,30240126844950),(1123,6778691604),(1124,1080963974248079414),(1125,46732801245204),(1126,1148520720055378070),(1127,17046683702),(1128,1026919676791791668),(1129,1026920776303419446),(1130,9999917124),(1131,9003096601389706879145),(1132,2292174755704676234238832385720349),(1133,6509821969),(1134,1139542661415174172),(1135,508963939007643716),(1136,1085493417432424617),(1137,73753035317191154129543332),(1138,9002984003701568995476),(1139,1148555360443424943),(1140,572008833883758630),(1142,8560320698775009263749),(1143,47833453846550),(1144,628943666177717291459780468788),(1145,1144031964371361887),(1146,140204243271867),(1147,77078356138428975834472480),(1148,2039860),(1149,7584096285),(1150,936835043887792261),(1151,86321730314382),(1152,311992929939422362203222278210),(1153,1153061709118578919),(1154,720662262109593742),(1155,2039862),(1156,9445818464106941358256),(1157,4058752127208035762198),(1158,8892267488468502978696),(1159,262463237929061735117369688068),(1160,14647106643980540108804),(1161,1148538315999994054),(1162,1144046262788087982),(1163,344405636484293845967499833320183484031008),(1164,131956697145449),(1165,38387564232378275183771710),(1166,46734747770951),(1167,9445818456959042052256),(1168,9076838540034976899143),(1169,14497276102),(1170,1144046255203950624),(1171,131951059804241),(1172,62129789796369),(1173,4685981958661636546622),(1174,56630687973398),(1175,8449563661043385049253),(1176,508963937061052424),(1177,8781690634858913120422),(1178,1135039062794510441),(1179,8892371100950437871782),(1180,8781690636508180562086),(1181,55314702657001751930126481),(1182,1148557008704381135),(1183,8855464092651978825812),(1184,9076870068535266418886),(1185,73752444949314401467441285),(1186,77380661402831871288901794),(1187,9261364533069014925476),(1188,140200551743650),(1189,1026919679208005684),(1190,138553766912105),(1191,1139534414608760884),(1192,981897982155915292),(1193,508963939007627272),(1194,382843355748802580),(1195,1153061709319946430),(1196,4169459613798752714829),(1197,968371786755506323),(1198,110016382124033657992216644),(1199,92919201955868),(1200,69825498669088),(1201,1153061709319692478),(1202,45633893752854),(1203,69822679752751),(1204,1144034165945630846),(1205,1067415241476603984),(1206,53199119357155448965939336),(1207,62128917159968),(1209,29140413816852),(1210,100066833457215),(1211,2064567),(1212,33853944744784538091667500),(1213,1148557009711145198),(1214,5132024103121443089840328007811204),(1215,2069021201088611412086966391554052),(1216,247607957420766206619247853574),(1217,140754602672239),(1218,468430992672219143),(1219,32040260844939413081341956),(1220,3837386691975785865248),(1221,1153061709319692471),(1222,486445941273698372),(1223,8523595835),(1224,468430992873545735),(1225,108312969494662),(1226,508963937866604583),(1227,2292184663457042605729569818902594),(1228,9076766462650871070886),(1229,118761685827607),(1230,468429892288651341),(1231,118761685434439),(1232,58830852235332),(1233,69826370846779),(1234,77380661434358721370620077),(1235,118761685328007),(1237,981902380337037398),(1238,1148553160883462334),(1239,6107603012),(1240,1139547058992291960),(1241,73752887684684622807072900),(1242,1108005919353659527),(1243,8523368657781697699972),(1244,604180029024783576819063898120),(1245,77380661402830224840515750),(1246,122408425186410819356295234),(1247,119688342092277903713206338),(1248,127008090284179),(1249,1080987069898653895),(1250,6510329873),(1251,1080962874736451636),(1253,810742502202318983),(1254,6493974569610130817159),(1255,468427692862636064),(1256,6308945987),(1257,9002984002601856041107),(1258,57180980633668),(1259,4706088535477877643381044008779910),(1260,56628540227631),(1261,463901001544548359),(1262,109414628261968),(1263,9335088446316162588705),(1264,77077913394052657503928489),(1265,88255422209552704338296836),(1266,9408961004756541432034),(1267,131407277514886),(1268,6510329885),(1269,53332622835741),(1270,11275526276),(1271,468429892288561160),(1272,135254427492562),(1273,135255031472338),(1274,1108004270019068087),(1275,77078356138427322540498976),(1276,508966138500882449),(1277,1121515068900688019),(1278,126455112474729),(1280,131952670613609),(1281,92369514045574),(1282,8560329707623531487365),(1283,1121526065091354820),(1284,508963939007438885),(1285,33853944744784538091667493),(1286,10810269458237556883522),(1287,140204713124030),(1288,468429893161099300),(1289,55531042127892),(1290,53332421566496),(1291,52232909922324),(1292,572017629976780822),(1293,544991085618315332),(1294,123709488152759),(1295,549493036112338997),(1296,1837537925454880826),(1297,9445881522748867059900),(1298,9408915964910768808070),(1299,4990064567963310287404147288637574),(1300,77380661375772338494374038),(1301,72845344589573134576918664),(1302,140204712927415),(1303,46732801359901),(1304,631424986976148929154229993622),(1305,1112516666678870180),(1306,46732935602205),(1307,8523368657784919343254),(1308,30830043577577798159613956),(1309,9445746394416597434513),(1310,986392782737481878),(1311,69823015346208),(1312,141304358772848),(1313,9335174031760842088664),(1314,16912818230),(1315,118761685901447),(1316,9335137996365948010660),(1317,71637304344289428509073540),(1318,81917643235378),(1319,9408979025202163130530),(1320,9408924972111030116527),(1321,131956831748201),(1322,73753182904656193365115084),(1323,1139534415010627612),(1324,1747451633954234372),(1325,138548129570897),(1326,1153061709319692351),(1327,7969714098256210960517),(1328,1148557009912471759),(1329,6510215185),(1330,7584096273),(1331,508967238012510256),(1332,77078097870491797090189462),(1333,837764099563708551),(1334,136905774579814),(1335,1148554809681158351),(1336,1008926177124515936),(1337,609136625549358428167443202070),(1338,10773348928149528936452),(1339,89162190343223924555874370),(1340,55528894382125),(1341,8560329705974398263431),(1342,6715317451105015078933),(1343,119687567288493311217205314),(1344,17614360195764928077432756408097587204),(1345,74357498236005667501695111),(1346,1139534406420504629),(1347,8486204891529061244949),(1348,1139527817538994228),(1349,51682885427219),(1350,140204713058535),(1351,981894132925939847),(1353,77380587593335931865112749),(1354,18777414461663025316191872491733532676),(1355,3099179116718851145732),(1356,1842030525804879918),(1357,572013783833829438),(1358,1472713363241877508),(1359,2150158270771006118239079124811820),(1360,92368641335345),(1361,7674566190327542120583),(1362,9335061424717995417653),(1363,6510190624),(1364,9335137998565105508516),(1365,8523726907),(1367,139102515544092),(1368,62126568210477),(1370,53198639728294885344788616),(1372,32040297616812779986280454),(1373,1819524075560099884),(1374,8560329651540653170743),(1375,594281345077735667456212213847),(1376,75566940623001157109457074),(1378,14610298722576773791788),(1379,819740898182479925),(1381,42540427911503047777911115607580606551),(1382,1139533865322922080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506472,get4 s2506472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9618983e514e5 0xbe402f872714e9 0xc8419b833b0052 0x277a17cc2350632) (w 0xfae2de85f31206 0x120c0b286fb11b9 0xf9419b82ef04b6 0x20b423984cf0b46)) (q (w 0x5140a382f907d6 0x25c2c980bd046a 0x11d435785c908b6 0xa4179425b8582) (w 0xc6419083370676 0x10f44af4029823e 0x172404b825b028a 0x96c38f85c884b7))) (q (q (w 0x2aba12dc6af0896 0x96e12d85c9028a 0x6a160ca9f049d 0x130412d42f3884e) (w 0xf96264881285f3 0x154e2de85010f21 0x96c25a88f70c95 0x159e2de85f31206)) (q (w 0x1dea2e4c8c304b5 0x11142648005122e 0x271c12d845f0892 0x1ea22b3c25b0ace) (w 0x96c25a82351146 0x159c12d864b0f5a 0x118419a88668c47 0x1dd43fe844b056a)))) (q (q (q (w 0x93414c8516866b 0x96c25a82351146 0x1e04225845e8a2f 0xcd4309816d0a2e) (w 0x96c2c986230a02 0x1d6a19ac2f90ace 0xcd43a68767157a 0xbe42b3825b096a)) (q (w 0x132455f881285f3 0x17242b3825b096a 0x15dc4ab42f985f2 0xbe413a8096866b) (w 0x514260882c85f3 0x1ea22b3c25b05f2 0x252c11a88a307d6 0xfae247825b096a))) (q (q (w 0x184c0b6851711e1 0x164c1f5819f0a02 0x67e12d84b5012e 0x5140cf843d0dad) (w 0x25c13a856705f2 0xfae26486e8833f 0x67c17c8145087a 0x13043fe419f84b6)) (q (w 0x67c138809684b7 0x25c217873a812f 0xbe604b873a833f 0x2a6c2eb83e30ad5) (w 0x8d41f1c46f08ca 0x25c32382b5108a 0x159e4b2892c8a2f 0x166c2b3825d07c5))))) (q (q (q (q (w 0x9d43ab425d856a 0x2b2c04b851707c7 0x12b228bc0970faa 0x1f54323809704ba) (w 0xa212ec0970a2e 0x151611185178a8a 0x199c1df83d10691 0x172612f82af125a)) (q (w 0x15142e48aa505a9 0x1f6408f84650b36 0x11bc3ee8499063e 0x25c3ea823514f2) (w 0x191c04b83e304ba 0x9760cf809710b2 0x1984246891113b5 0x97218fc2af1012))) (q (q (w 0xd1c566425d885e 0xaaa2a2c4ad0fc6 0x151442a852d1526 0x10bc3f1820b159a) (w 0x164c26b8501095a 0xc0419c420b8492 0x50c02f8319073e 0x188433786b90a9a)) (q (w 0x182c246822103b2 0x93405a831f0c1e 0x11d414c87130f0a 0x8d415987d9023e) (w 0x25c05e87ed0642 0x2602155c0970c8e 0x8d43bc8321154a 0x191c04b830188ea)))) (q (q (q (w 0x82c08f87dd0556 0x10bc0cf825d012e 0x67c04b820b1186 0x97c24e420b84ba) (w 0xad432342ab9216 0x191c04b8301012e 0x47c12e819f012e 0x13041f1842f0416)) (q (w 0x67e2178097033e 0x67c04b842f0fad 0x82e1568956833f 0x225c16a8a9504c5) (w 0x123c56587dd0416 0x1f8c2d182f90f16 0x25c3ab8235033e 0x2a41df880c8417))) (q (q (w 0xd9c4888795113e 0x202408d8661091a 0xb5416d82af0566 0x2d411a8a790e26) (w 0x219208dc2990f0a 0xefc1e880411156 0x227c18d879504ca 0xabc246866101be)) (q (w 0x8d453c82d70d72 0x225c4bf826284bb 0x46c10e825d05a2 0x67c247820b0cd2) (w 0x1f8c3ea87d90f16 0x1e1405a8713046a 0x191c04b87570532 0x25c3f6809705f2)))))) (q (q (q (q (q (w 0x82e18a83ec8237 0x67c08d85d50239 0x9d417c411b812e 0x25c3ea84c70236) (w 0x168c44e411b885e 0x1844e6425d8b7a 0xc5604f8a968603 0x164c24285cd0fd1)) (q (w 0x70c2d1870d08e6 0x5b4552824c8637 0x46c0cf82350636 0xd0c0368647012e) (w 0x138404b870d0eae 0x67c08d8473099e 0x1b621782f904ea 0x1d1a04bc40d108d))) (q (q (w 0x1a5c39d411b80da 0x1d1c04b843d07c2 0x29841a2409780da 0x136c26c84270872) (w 0xad454d419f812e 0x1cec39f88f30e96 0x9cc398819f07c2 0x25e217809709b6)) (q (w 0x25c268859f1081 0x3f204bc11b0bf6 0x1d2c08d8097109a 0x1d1433b86d281fb) (w 0x3f42258097087a 0x25d43a540fd8e76 0xf8447989ea833f 0x17c428387450746)))) (q (q (q (w 0x46c07e80970e76 0xae42f04097885e 0xa4c12640fd8b6e 0x28e432a81730c2e) (w 0x98c06f8a790322 0x46e11a88970ef2 0x6863ff83a30341 0x250217cc2f51341)) (q (w 0xedc1ff431b8a52 0xd9e44683d68687 0xf461be837b1095 0x2632108c5f50421) (w 0x1ce21f1c2f50976 0x85416543ed84e2 0x5a40b58588842b 0x1d4c05e8754895b))) (q (q (w 0x1366036873689a3 0x136e03680bd0d19 0x1ce2270c2f51319 0xfea294c737017a) (w 0x2f42dd43fb8b5a 0x160c25945459356 0x1bf22cdc5a907ea 0x6c19745c98b4a)) (q (w 0x146c2f145f1870a 0xc943c3451b889a 0x16940b746138a66 0x11cc26684a882df) (w 0x15c3a146238b3e 0xbac1fa464789de 0x177c350465785d2 0x1a1a334c5130a4e))))) (q (q (q (q (w 0x180c2ae466d84f2 0x1db2337c4d313c2 0x13fa33bc76f017a 0x256227fc6670d2a) (w 0x133424443a18742 0x2f403687b08d2f 0x1d5403684d08d33 0x1abe212835c89a3)) (q (w 0x1ae60b581671265 0x64009801d0cd9 0x140455446fb8e4a 0x4c00e86868dfb) (w 0x164c25647078032 0x229438244ad878a 0xa6c3348561095a 0x1c1c13886a7056a))) (q (q (w 0x1cb448a86fd0d16 0x12ac25781c102ca 0x1ca426d86a50b52 0x5ac00c801d0026) (w 0x10dc368429b82ce 0x299c11a8a2f0e1a 0x6c413a821b0d5a 0x59413880690d4e)) (q (w 0x132449486b102ce 0x1a1c00c8013003a 0x1c1400c801d0026 0x149c2de8721095a) (w 0x16a425585130536 0x59c39484db0d4a 0x7400c801302d6 0x5ae21a86ae82cb)))) (q (q (q (w 0x1a1a0b2c1650e29 0x64009801d099e 0x1a8c26986868537 0x1abe26d87288cd3) (w 0x6400987078e12 0x20dc1fc4713803a 0x1a3420183c507c2 0x1c7e00c801d0026)) (q (w 0x19a2392c5bd0959 0x1a2c17a83370746 0x64009801d0536 0x10cc1ae429b896a) (w 0xa6c38684070196 0xc9418985a90e52 0x114e41d84528cd3 0x1c9e37b82750d0d))) (q (q (w 0x1c7c1f088370cd1 0x1c4c38a85a90d72 0x1a9a334c01302ca 0x1ae615682b51332) (w 0x36c389c2b51431 0x101c50e83f70d4e 0x1c7e00c8013003a 0xd74338835f0cbd)) (q (w 0x454023838f0646 0x70435382cb1052 0x7438d86ff038e 0x1a1a023c0190026) (w 0xf2c02381c184e2 0x1c1441b829b07fe 0x178c43d84ad089a 0xf840b384710bbe))))))) (q (q (q (q (q (q (w 0x1ca4396871f0e1a 0x5944f38715093e 0x4c00e86690a26 0x7435c40478032) (w 0x59c00c801302d2 0x1c5424f872d008e 0xd72023c66902ca 0x564211846b06d2)) (q (w 0x24020acc5f5080e 0x1c6c37f88b313aa 0x1a2c27a85d507c2 0x1bcc2a38715099e) (w 0x4c00c84b50746 0x1a2c17a89af003a 0x56438686f3099e 0x1c8438289290d62))) (q (q (w 0x11c29385330e4a 0x12d400e80130e52 0x19a424f80190a26 0x74383871502ca) (w 0x1aba023c0190026 0x1bec00c8013003a 0x5961be831682b3 0x1cb40b3c145147d)) (q (w 0xa64217841d0e1a 0x1a9c394843d0042 0x74009868d01e2 0x4c00e86a50032) (w 0x4c00e87270032 0x4c39341698032 0x18a214dc01d0032 0x702165c5bd0be6)))) (q (q (q (w 0x70600c8013003a 0x8d405c80c1037d 0x1b4421f8728862f 0x1a9c11a8169145e) (w 0x740ac829b0382 0xc5a1bec0190026 0x29a2238c897031a 0x127e2d2838d071e)) (q (w 0x641ae832f0e45 0xd5424f8114895b 0xab415a86a1095a 0x71c00c8013003a) (w 0x71e24f813c822b 0x5a437f84710f09 0x1a9c1be8837022a 0x564352829b0382))) (q (q (w 0x7437d8047091e 0xd72238c0190026 0xef420a435d8856 0x71605c81c4893f) (w 0x1ca414c835d0da1 0xd761be829b08e2 0xc5c001898714e9 0x186444b818d082a)) (q (w 0x1bfc33086510cfe 0x27641ae83770e36 0x70402386a7046a 0xa6c2388293052e) (w 0x7437d815902d2 0x4520b4c0190026 0x1a9c1be8169106e 0x123c0ac86a50382))))) (q (q (q (q (w 0x4c00e86fb008e 0xc7424e40138032 0xef41eb4019831a 0xf144f9401d8172) (w 0x45607c893a808f 0x5662d0840507e9 0xba40b4c4071245 0xffa14dc0130383)) (q (w 0xd7600982eb05d2 0xf5401683170961 0x157c2b0898507ae 0x10f434688251432) (w 0x1a8425e85150d36 0x169435387a50d52 0xd742d685a10b52 0x29c40a28951106e))) (q (q (w 0xd4c1ac82dd0536 0xa6e1f08013069a 0x169435382b50d41 0x20dc1ff435d8b5a) (w 0xa6c1ae83e106fb 0xa6e00982eb05d2 0xf8417582e906f9 0x12b600985a508e3)) (q (w 0x12c628a899b1431 0xa6c203888f14e1 0x4c1ac8353069a 0x36c41586a68cbf) (w 0x197c1fa83f70b5a 0x1a8400982eb05d2 0x25bc53843f5895a 0x8841fb8865080e)))) (q (q (q (w 0x125c16c80db06fe 0x157c20b89d904c6 0x145441289a30ac6 0xba416e8685097a) (w 0xd641a9834d0536 0x12b435083f50026 0xa6c2d087008537 0x16b42d486a70d52)) (q (w 0xd641a9834d08e2 0xd741be429b8026 0x4c17582e90536 0xe5c229429b87c2) (w 0x1584509435d873e 0x78e0ee81e286fb 0x1a6a1cfc40d0881 0x26ac33687a509b6))) (q (q (w 0xd641a9834d0536 0x22ec3c343f58026 0x134c2be85c30b8a 0x105e2fc89030a4e) (w 0x21f2220c5c31581 0x2a2a229ca2f017e 0xf52256c14914ee 0x112433a44bd8cf6)) (q (w 0xc6e192831a89b7 0x158e04d83890121 0x66a32fc38b07ed 0x51423146699506) (w 0x76c0ea82da8cf7 0x1abe23987348d0b 0x164437e892f0ebd 0x163423986968d63)))))) (q (q (q (q (q (w 0x1bbc21e88188d2f 0x129c31146b98532 0x156a253c47314da 0x344082455b8bf2) (w 0x3bc07386ac8c47 0x197c098846a8da3 0x1bee04088ae8263 0x189407b80f50cad)) (q (w 0x195e48f894e81eb 0x15fc03789e702b1 0xb140e7847c80df 0x3b41ff415989ee) (w 0xdcc01a809a858b 0x2012185c30b0622 0x15c45f43118766 0x4ba02bc4a90956))) (q (q (w 0x91405843b3821e 0x1894055858888fb 0x16a42cb83c50836 0x16a418d40ab88e6) (w 0x106e281875e8637 0xc6c40286ff8dea 0x29ec50286ad0156 0x1324239872f0ec2)) (q (w 0x165c25a86f70b72 0x1ee43b247059296 0x132426084c707ba 0x26d419747058e0a) (w 0x16b41ff47079226 0xcc291471581f2 0x23440f1848b0122 0xedc2c183d505de)))) (q (q (q (w 0x1d4c0e5810d024e 0x23d4473813707fe 0x1ad436a80ed083a 0x1d8415687a1028a) (w 0x17cc2e585cd0bde 0x50437b88990b7a 0xce1c48385070e 0x1e6c286869d0965)) (q (w 0x13241ea854711a2 0x13cc3a986f70ec2 0xebc0a386b483c7 0xedc2c185d303c6) (w 0x4a4144857f0ae6 0x3b409b813d07fe 0xe141c381410726 0x16a44a041e38712))) (q (q (w 0xa2625a85b91296 0xce26885a50065 0x16a42e9879b12d5 0x4a40f1856d0aea) (w 0x10f409b87610c0e 0x1ad436a80ed075e 0x16bc1c98147028a 0x11641c282890712)) (q (w 0x1d9c0a084d1070e 0xce1c984630066 0xe1401981690ead 0xe4c33d403389a2) (w 0xda4402842b0daa 0xce019894f0eae 0x1cba094c5ad13e9 0x16e44a585010d62))))) (q (q (q (q (w 0xa2607680ca83c7 0x1d32291c8271045 0xcc3b24575856a 0xe14291403390a6) (w 0x10241444523870e 0x145448d42898b42 0x19ee4c289da8b97 0x25ea34ec0811009)) (q (w 0x10ac40246b18b4a 0x14b4358471b887e 0x1c8617883d48e3f 0x199a18dc4cb0635) (w 0x178c2ee85b7056e 0xe5434a83370702 0x1d3c4bc84fd089a 0x1caa1c0c5410eba))) (q (q (w 0xcf419b802b0086 0x5e44ce83bd07b6 0x284423d81d90702 0x1d8c26389af0e9e) (w 0x14842f0417991f2 0x5e42b288a48703 0x2a8a0bcc75911a2 0x26bc505447b80c2)) (q (w 0xe7430e84bd0a43 0xdee22f846306f6 0x234438d86d5028a 0x253c3ab8a890ea6) (w 0x1d8c3ac84c70e9e 0xc8a2b2c54111f2 0xc8e19b833d0086 0x117208ac14d0229)))) (q (q (q (w 0x11aa2f0c44d072a 0x1c2c43246958066 0x11bc0ac84990742 0xcac51b41598a2a) (w 0x1c9606b89428933 0x1b4636880670e5d 0x1c9417789d30d59 0xfe4189856d0672)) (q (w 0x100c1e28923134e 0x1c16368870500b6 0x1b4438281630ec5 0x1d5c46d86b48da3) (w 0x4142178141029e 0x1ab45238a888e0b 0x1d9438280d7019a 0x1ab607684030da2))) (q (q (w 0x1a52368c0d510ed 0x16a41fc469582a2 0x146c0ac89968e0b 0x1d3c3b0879b0746) (w 0x56643d875b0eba 0xde01b83730619 0x22c21b9c37907a1 0x1fca0efc28503be)) (q (w 0x343e84285891e 0xf3c44543798f7e 0x146e1fa86a287a3 0x952351c3cb1169) (w 0x60e2cc8183054a 0xa9629984410035 0x25604083ad0129 0x1d1a220c6f50905)))))))) (q (q (q (q (q (q (q (w 0x165c22047259402 0x1ef405e87ce8883 0x110452586968e4f 0x1cae26684730dea) (w 0x1bf2396c2f50c39 0x1c0e280875f0e06 0x4ea253c4cd094d 0x162c5214735821e)) (q (w 0x1e1e21788308ebf 0x129a3c5c42f1599 0x17cc4d244a7891e 0x1b4620586d08f23) (w 0x27ba2e0c0130b81 0x138c27f47ad898e 0x3d62d480f489c7 0x24ea27fc0131451))) (q (q (w 0x12fc49547f3829a 0x12f617a84bc901b 0x82a3cac9d10f29 0x47c18b420b93a2) (w 0x208626087fa862f 0x208e3fd84b90fdd 0x6c00a82e909dd 0x240a277c969003e)) (q (w 0x2512413c5f90b86 0xafa2d3c5a7057e 0x81c25542bf8026 0x81e2d1857d0c1a) (w 0xec427784c70e2d 0x149c41388bd0756 0x6ec2fc85d5096a 0x9a413585e88377)))) (q (q (q (w 0xd42e181b1033a 0xec4186800f002a 0x23840be855d0756 0x27f4325822f0a0a) (w 0x17e425a81b90376 0x17e400985a6833b 0x6ee1e9800d033a 0x17ac17b8a510c19)) (q (w 0x4c29384171206 0x1304435422f8bf2 0x4c4a485ea84d3 0x341e9819d0bf2) (w 0x13be26086e484d7 0x6742aec0131291 0x13ba2d3c00d07a6 0x16e42128861017e))) (q (q (w 0x192c4fe816d02fe 0x14b413481bb1002 0xf4c0ce822f04d6 0x3c4eb4269801a) (w 0x121418680350aa2 0x15b42bb82691466 0x4c25a85a7128a 0x192c4fe81bb0bf2)) (q (w 0x341e9819d045e 0x2182134c26b0a5e 0x5b40bf85b9017e 0x10d41b784ef090e) (w 0x192c40082690a06 0x6740dd822f13fa 0x67600684b507a6 0x146a0ddc4c91021))))) (q (q (q (q (w 0x6740dd422f802a 0xdc20cec00d017a 0x11cc2cc845502fe 0x3405e81ba84d3) (w 0xdc605e8a4484d7 0x22b40a482df10a1 0x95c00282350cb6 0xfc20a4c3b9041a)) (q (w 0x5240af8a1f0b6a 0x11d401e83b9041a 0x2f44038257000a 0x2f440c8371091e) (w 0xf4c1348765033a 0x3c00684b5017a 0x25320afc0bd0e92 0x57c16fc00d017a))) (q (q (w 0xd24227838082bf 0x52439084790d3e 0xf842d5877f0392 0x834403815f08e6) (w 0x150424788190772 0xb7c3a482750eca 0x3425a819d04d6 0x20820a4c0bd0f4e)) (q (w 0x5260068149017a 0xba417583fb0d4d 0x67605e87b282bf 0x11aa0e4c4d50c01) (w 0x1b43da420d86d2 0x13643a4426b817a 0xdc60a58a3c85bf 0x2a3c00683f70fa1)))) (q (q (q (w 0x34406a869b0f7e 0xe0609c810d020a 0x1f841f8ca5b14c5 0x113e365816907f7) (w 0xa843df86d107f5 0x2a3c365844f0fa2 0x43c09e880700fa 0xea1fdc13906e2)) (q (w 0x1efc03b817b07ba 0x216a1eec8070542 0xf740e580870876 0x1ca440382a10f7e) (w 0xdc40878381027a 0x4e408683fb0d36 0xf761f886ca8543 0x1b1404d43f180fe))) (q (q (w 0x1e41b483f10112 0x71c203885b0fc2 0xfec34d82a10fa2 0xe04086813d0e52) (w 0x1e61b88139021e 0xc1c04486c50615 0x3c1a5830506d2 0x72c03b817b0076)) (q (w 0x216c04083dc8077 0xde203bc7290076 0x1dc3f0840b080e 0x4140878371027a) (w 0x4343ce8279102a 0x14142ab40778272 0x12d40dd894d0452 0x216c1c7838900ee)))))) (q (q (q (q (q (w 0x20541b8813d0076 0x72c086879d04f2 0xee09c810f0e52 0x216c21a83f10fc1) (w 0xdc409e803b010e 0x1e8421a87e08077 0x19bc29f40779022 0x5243e840878c06)) (q (w 0x22620584070f7e 0x1dc2848229010d 0xad41b487290396 0x6c52280791032) (w 0x43c0418371010a 0x41413c88150112 0x1a6c03e86cb0f3a 0x4f409c810d0076))) (q (q (w 0x1424220841080ef 0x6ec4a68473126e 0x1dc25a88151042 0x13c00d81cb0112) (w 0x1a6c54780850106 0x41413c88150076 0x43c1b8813d0e52 0xee09c810d0f3a)) (q (w 0x6ec11481a30361 0xe0203bc729096a 0x2cc3ce80770202 0x43c09e8371009e) (w 0x34434d82710efe 0x34c3b28139021a 0x129440a403b8076 0x148c235403b8076)))) (q (q (q (w 0x1de1408a20809f 0x1e625281491029 0x23a43fd84911079 0x25dc3bf82b5157a) (w 0x2064225800d096a 0x20e03c87e1102a 0x21e006833310a1 0x8d44c082ad0075)) (q (w 0xee3d3814b0eca 0x208c40483510f25 0x201c23a8a79126a 0xea044c235096a) (w 0xe6a01dc7650496 0x276444b87fb0312 0x228414b867f1012 0x123404487ef0076))) (q (q (w 0xc4c06d80870182 0x201c1f3881f1516 0x20c00684b50f4e 0x28bc37683b9113e) (w 0x9d43b28235102a 0x27640ae403b948a 0x19841ea82fb143e 0x184424683490cfa)) (q (w 0x3040ad8293052e 0x201c43088a10172 0xb0a043c2350f4e 0x112422287a7100e) (w 0x9d43b2889f0076 0xee403c87e1148a 0x30401788508113 0x124439084ac8203))))) (q (q (q (q (w 0xee406e813f0ed2 0x21c0808089001a 0x227c01d8449088a 0x201c52282750eca) (w 0x1e43f083b90f4e 0x1d2404185d5102a 0x1e6196819a8077 0x17a2041c9d9063d)) (q (w 0x129401d40878b86 0x3bc073869a8077 0x4063ca86608113 0xf5c1dd83bd0f19) (w 0xf34419415d87b6 0x2632073c40701ce 0x18fc20a419b8972 0xeec1de83490f2e))) (q (q (w 0x23bc13141b18ad2 0x7262c681c88453 0x2b605780ad0b11 0x1124057c39508c1) (w 0x72c30682408543 0xb0e2de86088483 0x127217dc0d114bd 0x18520fcc1f503f2)) (q (w 0x15a424f43058566 0x12a44ee84828617 0x144c3cd85a908e6 0x177c2b08720863f) (w 0x164418f8997065b 0x1ab43a9874f08ea 0x1d841d1876510f6 0x229427b81b0863f)))) (q (q (q (w 0x1d3c3ae875909ea 0x1d4c1f0861f0e9a 0x6c635687610bc2 0x133c3cd832d02b1) (w 0x1d344e381b1063e 0x17843a9872f0c3e 0x1d5c47c87630d5a 0x18d4185415989e6)) (q (w 0x18ba0d8c4fb0d1e 0xf840d881d503b6 0x5640bc84750a82 0x1ab43a9861f0e9a) (w 0x1a3c27c41b18eae 0x11d40d887210cba 0x1d740ac854102f2 0x21ec2f087530e9e))) (q (q (w 0x1e320acc7570d5a 0x1e320bcc09f130a 0x99c131818d0476 0x120c260846d02f2) (w 0xbbc26b85910f72 0xf5c1ea875907fa 0x187c3a6875d114a 0x23e43b187530e5e)) (q (w 0xb8a0bcc5410eca 0xcdc19c839d004a 0x125449b875a8363 0x224a11dc1890626) (w 0x1d740f184c106be 0x150447c87630e9e 0x6c411d875883c7 0x1e340ae81e30e5a))))))) (q (q (q (q (q (q (w 0x98c2ef81ff008a 0x15a42b083bd04c2 0x17843a9875d02f2 0x1d343ab86ad10f6) (w 0x5e60ac87650c3e 0x201413082330d45 0x12ac28583250312 0x133c2c8831f0952)) (q (w 0x1e6c3ac85a908e6 0xe8c2d9872d0a26 0x5640bc8761138e 0x1cbc30f874d0eca) (w 0x1d8c35685e10ea6 0x15d20acc75711f2 0xc420acc1590c3e 0x13443b24179875e))) (q (q (w 0x23e43b181590363 0x1d8c1f081b082b3 0x1d434e41b191f2 0x8c4034809b0132) (w 0x15920bcc1790296 0x1d9c397871f13ee 0x1d5c0d8875502b2 0x284c189834283c7)) (q (w 0x22e43ab42338546 0x78c3b2423b8ec2 0xcc04d41e38476 0x182427f803380e6) (w 0x2334362806911f2 0x1b540d8875501da 0x5643b38141028a 0x78c3ab81470d6a)))) (q (q (q (w 0x1b5438d872f0dee 0x8ee3ab81e3028a 0x71c04880731291 0x2334362823b0102) (w 0x1ad436a806901da 0x1d5c37b8147028a 0x1d540ac87670e5e 0x8ee0f181410362)) (q (w 0x3b41b880331291 0x1b54034823102f2 0x8ec0a381450d6a 0x6c43aa81e30282) (w 0x1d5c39781590ece 0x5660a880338dee 0x13442ff84070cad 0x1d9401988f90ec6))) (q (q (w 0x5243aa415982b2 0x1d8c20584070ea6 0x1a540bcc03311f2 0x9ec03386228363) (w 0x6c207ac0ed01ea 0x1d9c01987650bea 0x36c0bc83f68363 0x23e43b1876509a2)) (q (w 0x99c0c4859a83c7 0x1c4c15a85130f36 0x1d340d884d102f2 0x56447c87630c3e) (w 0x220bcc76503c6 0xc944a7400982a2 0x1d8c019876509a2 0x6a2019c17911f2))))) (q (q (q (q (w 0x1e6c44a84970abe 0x5e418980330eb6 0x187c3a681590362 0x142019c8f90ec6) (w 0x131c3e24051871a 0x108c21989aa82b3 0x21e2d1808682f3 0x16dc11c82b90505)) (q (w 0x176433380768363 0x1a413d40778502 0xacc56241e3820a 0x194431880c50ef2) (w 0x8e601581770ca6 0x1eaa0cec06d0339 0xa0609b823b81d2 0x1fba046c08d0721))) (q (q (w 0xeb40354283887a 0x864047839080d7 0x232047c7f10a72 0x4b4147404d809a) (w 0x72c34585c7048a 0x20403f807d0e2e 0x1c403a80730e22 0x1f54324808e811b)) (q (w 0x15402987c500d6 0x1c5c34580f70096 0x44408681cb01b6 0x23409d8735027a) (w 0x1d4039814d0e22 0x12e14187b300e2 0x2641c2823b00b1 0x8541078209009a)))) (q (q (q (w 0x1c444a482bd0396 0x70c11d88ae809b 0x1c444a482bd009a 0x1c5c0888280809b) (w 0x1c403a814d009a 0xa02026c0730096 0x534026868b021a 0x4ac058404d80e2)) (q (w 0x72c34583cf050e 0x1fc03e81330e2e 0x12c02681350102 0x1c44039807500e2) (w 0x13613c873c8097 0x32409787db0fdd 0x12c0a6871100fe 0x4340a68137021a))) (q (q (w 0x24842a540538476 0x3bc24c4055866e 0x1f4401d87be80d7 0x129a046c52900fb) (w 0x17f4102408f8a4e 0xaec0fe851f0316 0x3de4b382048163 0xaec0fe851f0316)) (q (w 0x1b405e87ba8223 0x9940fd8a808257 0x1f02096c235105e 0x1b72099c7d30292) (w 0x1ed209ac6df0292 0x1f1a0c5c7c70292 0x1a643e141fb84d6 0x8260ce87c4840b)))))) (q (q (q (q (q (w 0x1a5c24283030a21 0x61c26684730b1a 0x12140f681ee830f 0x19a424c41e783ce) (w 0x6e43cf41ed8656 0xf4400f41b98a7a 0xc241ba8a0683df 0x83e26684730f96)) (q (w 0x58210ac3870769 0xdb410a4161937a 0x1b7405e86de842b 0x10d421280148477) (w 0x10ac21f85ba84d7 0xbec03082ea8503 0x11141f44283820a 0xa3e040896c850f))) (q (q (w 0x123215cc1f50235 0x29e440480df0056 0x99409f824d049e 0x8d412b8005112e) (w 0x9960228316827f 0xad442288a904a2 0x99413042bd846a 0x1142132c23504c6)) (q (w 0x211445480db0312 0xc46077851a85f7 0xc7e15a82b30a49 0xcb63d98a2f0dc5) (w 0x2172199c0bf0f09 0x16bc39b8a35086e 0xd0e48388f9085e 0x6c00f829b0a89)))) (q (q (q (w 0xa6e219842f002a 0x1292188c3110c49 0xd0e44082790686 0x272a0dec1bd048d) (w 0x7a403c82770a1e 0x13345378a070d2e 0x95c2cf858d08e6 0x26dc1884351920e)) (q (w 0xdb619289228623 0x25f21bcc2790e89 0x53c23d4381802a 0x6f60de82a4870f) (w 0x95c2cf8a2713c9 0x7d416a42a5920e 0xc460098310871f 0x13426688470949))) (q (q (w 0x5c0de439b8812 0xd4415281870606 0x9dc423807d041e 0x9e448382570b3e) (w 0x128c26684730b1a 0x23e2ea808f0686 0x9dc4be836f0f31 0x1034152807d001e)) (q (w 0x9e423984cd011e 0x2f404b87b2811f 0xe6c04787ef0f8a 0x1024491408f84f2) (w 0x21e415a85e311e6 0x241c2898343011e 0x1cf20c3c2790716 0xd0c13c81870946))))) (q (q (q (q (w 0x17341ba839e830f 0x116437a8441078a 0x79426684730686 0x1d7c0dc41bd8812) (w 0x16ec3df850b0373 0x9e42048277037a 0x11cc2c68187011e 0xd0c02684a3099a)) (q (w 0x83e13c808c837b 0x6c10782770e55 0x167c0de8079001e 0x61c13c890704ae) (w 0x6f602684cd08e6 0x11cc2c682770371 0xf4c10741b9899a 0x142c0dc420f837a))) (q (q (w 0xc1c0448624854b 0x9e415286050836 0x1634047801308b2 0x10240f283430946) (w 0x2241c0885a8113 0x6f41e9820f04ee 0x61c0268473099a 0x91c172408984f2)) (q (w 0x25f429e83c70386 0x241c12b875f0b7e 0x1334239834f06aa 0x128c04782770e92) (w 0x1e400780170686 0xd540268473099a 0x241c12b82790112 0x1034046400f8b3e)))) (q (q (q (w 0x3e13c800f002f 0xd5404785cd0371 0x9e41a184a30112 0x134007840903ca) (w 0x264c055830c80f3 0x153c2428a070072 0x7940f680790c0a 0x128c00784090796)) (q (w 0x1342c68473099a 0x167c0478089069e 0x116413c890704ae 0x1cda007c0130686) (w 0x1d7c1bc404d85ea 0x13419e4079894a 0x9e41a183a3098a 0x41402d8079001e))) (q (q (w 0x9ba044c0ed0296 0xd0c044807904f2 0x109c1b6830e80f3 0x11d403c88e50872) (w 0x1e6252858b001e 0x9e439b804d07b5 0x22603c80b3001e 0x35c066806b0a35)) (q (w 0x1d7c03c8089078a 0x25c39c4079894a 0x9e403c852908ea 0x1b7a007c4a5001e) (w 0x102400b4079887a 0x4ea007c279001e 0x8f200bc07f0592 0x22600b812f00e6))))))))) (q (q (q (q (q (q (q (q (w 0x23e135851905d1 0x26404981e100f5 0x7c00d822e80f7 0x4be29988988157) (w 0x2ae40fa81ff14cd 0x10ac21f80aa830f 0x6f61498ab88373 0x62455c81f3016d)) (q (w 0x9140f740b7891e 0x17a403785ea8387 0x1be20285f70b3a 0x8442e485230261) (w 0x11ac0ab84428263 0xc120f0c3550696 0x2f425241e5855e 0x7be378803283db))) (q (q (w 0x178422e8447132d 0x10743a541f38746 0x83e215834483eb 0x8be4fe831b05ed) (w 0x2c16c81f90529 0x1cfc007874683f3 0x91e2178748848b 0x9ae48f84330689)) (q (w 0x8fe297823f0bcd 0xd12069c0d30065 0xa0c1fc4277948e 0x1acc076840913f6) (w 0x5040a281470da6 0x1c1a141c5a10de6 0x3b40b142a586aa 0x7dc11b82c082c7)))) (q (q (q (w 0x251a160c2d705b6 0x165c37f42e58ade 0x201c03687b68607 0x95612a8032860b) (w 0xca187c5950065 0x5fc019427584ea 0x9ee124827a82ff 0xca153c2a70065)) (q (w 0xa2c019429d853a 0xa7e14f80328517 0xca067c0cf0065 0x1154019434387de) (w 0x8f611e8032869f 0x4721a8ca4f0065 0x364019411d8492 0x9a6134803281b3))) (q (q (w 0x2b20c1c1830065 0x92407a40ad8492 0x78e12481e281eb 0x1be2019c0890065) (w 0xa92044c2ff10fa 0xb0c2f54249880e 0xe3a152c5a30bde 0xd32161c13f1012)) (q (w 0x5c14e42ff821a 0x9743e040178066 0x1792019c2ad056a 0xea12ec5a50b86) (w 0x3c07a403b817a 0x3241a640f5880e 0x1e43e840c981a2 0x10dc3e840798532))))) (q (q (q (q (w 0x2962068c2990dbe 0x994450829d83ca 0x88c533436d8182 0x23040ef855486df) (w 0x7fc101889683bf 0xd2c1d6807a83ff 0x1b6c21887e080f7 0xd2e21782048407)) (q (w 0x25a1bac5771359 0xab416b829906a2 0x25e0a286f3141e 0xb7a1a8c7f30d65) (w 0xc0c1a242df8076 0xc0e4fe82f7045e 0x163a1bcc0430c35 0x77427682550312))) (q (q (w 0x16140488385055a 0x1a1c4f68061070e 0xb1c13d41dd8102 0xc0e1818a00858f) (w 0x23921c0c1ff0bbd 0x15b402d833905de 0x1ce21c3c1050626 0x1d22181c2df0606)) (q (w 0x7e439f438b887a 0x3c42d48313033e 0x273c1fc89230cea 0x100c1e2828b05de) (w 0x5144b085d5154e 0x1d04076838b0da6 0x1ce439982470e76 0x4a40cf40f185be)))) (q (q (q (w 0x1754078829905ae 0xb7c39c8403078a 0x1cec1c586d3028a 0xb7c39c81f5048e) (w 0x1d24213830281e3 0xf144f840f181e2 0x3c40b187468253 0x1d1c04b874882c7)) (q (w 0x1cec0b1873901e2 0x23cc4f44097848e 0x91c39d8163012e 0x152204bc7490a0e) (w 0xa5c110824d03b2 0x58e14981b281e3 0x22820d9c2b709d5 0xd7c52a41f5839e))) (q (q (w 0x13e42648a6683f3 0x1974200868f03aa 0x121401c830d06be 0xe623a84f30906) (w 0x13b2123c3a30b65 0x17a030c06101de 0xf6c4a980250116 0x185c55382f10c42)) (q (w 0x91c53381d5132e 0x1ccc3a087470032 0xe8c39f8515097e 0x280a00cc0970e6e) (w 0x1b4c204828904ee 0xd7c45c8283028a 0x884533408b89c6 0x151c28a84bf0116)))))) (q (q (q (q (q (w 0x145425f87310032 0x6613983a30e7e 0x145425f821d14cd 0xbc41ce83368117) (w 0x75605f836681df 0x91e04b803b0e6d 0x5a41e680511105 0x168414489f301da)) (q (w 0x9de00782470e72 0x7240f6c1ed0e71 0x54c49486b28393 0x54e007873f0a2a) (w 0x54c3a5813100dd 0x11a42d085b10e92 0x3c529874508ce 0x72404b873703da))) (q (q (w 0x25c39b858d04ee 0x504203804e80df 0x5bc2fa82ad05ae 0x25c39b81490e72) (w 0x17fc2e587448263 0x1acc0b48a3b0626 0x1ce420382d70286 0x54e04b87370292)) (q (w 0x28740e4c0510279 0x54c156819f01d6 0x52439c873f13fa 0x1cdc1a281310e96) (w 0xc940b440eb812e 0x1d1c0a487390263 0xd1404b873700de 0x54e3a484330846)))) (q (q (q (w 0x108c0a9815101d5 0x1bc3a387490866 0x3ec02740eb8da6 0x101c2e485f50cbe) (w 0x28740cf82d881f7 0x1acc1c28aa10286 0x9ac51d846b0e8a 0x10cc211834502a2)) (q (w 0x1cdc0a48739080e 0x62449c4153812e 0x1c4c133873f0a26 0x1cc40cf80db0962) (w 0x1ce42038a1d07ee 0x25c39b874b0292 0x172c061819e83db 0x7b418983250e7e))) (q (q (w 0x54c2ff87450e4a 0x3ac14c80fb0e96 0x1d242198423068a 0x1bc3a381490e72) (w 0x1be04b87370da6 0x1be03784370e91 0x5dc1dd82f11419 0x11441740eb805e)) (q (w 0x270c1624153912e 0x7740c188fd0b0e 0x239c00b823d024e 0x1acc3988081019e) (w 0x5040a380d30186 0x16f42c886f308c6 0x10fc1a282a70b4a 0x1cdc01d87390856))))) (q (q (q (q (w 0xd0c3a283a3012e 0x5e037873b0e92 0x18a4280823f053d 0xe4c1d187450be6) (w 0x5c369814508c6 0x16f4037873b0de6 0xec39c85a50e92 0x1cda00bc0970e6e)) (q (w 0xb1a069c0970e3a 0x4f410081250506 0x1acc0a0808101da 0x1d141d185ed08c6) (w 0x10ac21f83450e3e 0x1cec00b80d30da6 0xec39c874900de 0x6200bc0970e6e))) (q (q (w 0x1cfc28a808b1556 0x111c01d8739001e 0x10fc1a2837708ba 0xe8c23a87490856) (w 0x1bc39d80970e6e 0xb1200cc0170e96 0x3bc2bb85830626 0x14542d981f30072)) (q (w 0x1ccc3a0873f09ba 0x1d242c8803b0e72 0xe8c23a845d088e 0x150439280170e96) (w 0x1cdc037873b0e8e 0x30454e4039812e 0x254c19183bd0086 0xbc439080ef07b6)))) (q (q (q (w 0x14340f5408b8746 0xbf438a86070fb6 0x225c39880f90332 0x144c2ed84b30312) (w 0xc942d4808b03e6 0x1c9401c848f08e6 0x117423181410032 0x1ccc37985410746)) (q (w 0x1ce4037873b08ea 0x164404b87370076 0xd141bb80170e96 0x663a4842b087e) (w 0xcec0c2805d06a1 0xf418e873105d6 0xbbc0e282650916 0xedc1e683d507ae))) (q (q (w 0x164439986f307fe 0x8bc18d873f0a02 0xec39c80190e8a 0x1d24215843f068a) (w 0xe604b87370e8e 0x1acc465805d0389 0x49c245809302da 0xcec10082ef00b6)) (q (w 0xc4c1c2838d066e 0x14042c887330072 0x1d142318141045e 0x10ac21f83450032) (w 0x1d1c01d87390e92 0x1bc39d80970e6e 0x63c1858a1e8073 0xffc189833b0936))))))) (q (q (q (q (q (q (w 0x1cfc01c858308da 0x643a2822f0636 0x10fc1a2803b0e72 0x26f432c87490856) (w 0x11743a089bf0c72 0x1ccc04b87370e8e 0x1bc39d80170e96 0x1760e2815c8073)) (q (w 0x1cc42d680f90071 0x1d044df805d02a6 0x10fc1a283770e66 0xec39c87490856) (w 0x1cec04b873708ba 0xe600b874b00de 0x125438a88970e61 0x1c8407783b70626))) (q (q (w 0x11742ed85d70072 0x1bc39d8747045e 0x1cfc00b874b0a3e 0xd1400c87450636) (w 0x1ce43a4842b087e 0xe604b87370076 0x23f407688ff0d0d 0x174040803d0117)) (q (w 0x1cdc3998741137e 0xe741c98377012e 0x22a049c3a50d66 0x1acc0408391064e) (w 0x144c01c8393074a 0x10fc1a2803b0e72 0x1bc39d87490856 0x125a01cc0970e6e)))) (q (q (q (w 0x17742af8561123a 0x22e04b87370126 0x1c841db871504f5 0xc4c18e805d137e) (w 0xd141bb87330e82 0x1cdc22e842b087e 0x10402e4093812e 0x3bc19d849d137e)) (q (w 0xe4045845d0126 0x1ccc3a08747045e 0x1cfc1bb806f0e76 0xd1400c87450636) (w 0x1ce43a4842b087e 0x1d2c04b87370076 0x102441f4039802e 0x643a2803909aa))) (q (q (w 0x25c39b803b0e72 0x178407540198e92 0xd9c0eb88b707b6 0x6436980bf1196) (w 0x1cec23a87330e82 0x1d2c04b873700de 0x2aec0054019802e 0x1b4c0a28aa68073)) (q (w 0xa52045c06f0e76 0x59c4de82d912ce 0x22c0a289e9056a 0x1ccc3a086d310de) (w 0x1d2c037873b0032 0x194109408b802e 0x4f410088af024e 0x1acc06780ed0102))))) (q (q (q (q (w 0x1ce408b85ed0146 0x1bc39d80190076 0xd1400b80970e6e 0x1d24045842b087e) (w 0x95200bc0190186 0x12dc122401991aa 0x1d1400b873d0986 0x8744d7853680cb)) (q (w 0x1be55585470a96 0x231c4f180b90c35 0x193c2368a11004e 0x16a433886730952) (w 0x144c28a873f0646 0xcdc021831300de 0x25c39b8733067a 0x5c39e84c507c2))) (q (q (w 0xac1de841e80df 0x229425e83370086 0x1cec1d18953118e 0x13408b8737086e) (w 0x5c39e84c5012e 0x27544e2805e8117 0x71430786790c42 0x13144d788c70172)) (q (w 0xe8c19b804309ea 0x304044405f898a 0x1cec4a9805f0113 0x1d043a4808b086e) (w 0x25c39b804d0e66 0x1cb400b873d098a 0x1cf426280970e6e 0x10fc107408b802e)))) (q (q (q (w 0x1d2404587450e3e 0xcf4021860a8127 0x5d44ce80ef0c9a 0x28e01583bd12f2) (w 0x178425e88a503b6 0x20741ed89af0c3a 0x1cc40d8812c8187 0x1c54084832301c6)) (q (w 0x183c32186730c6e 0xc4c02181c502b6 0xedc4ce80ef067a 0x18742f088a512f2) (w 0x255405c86bb02e2 0xf8439987410112 0x1cdc00b873d135e 0x28c45240cf812e))) (q (q (w 0x26bc30e85e107b6 0x1cb425e81d90147 0x1ccc17b80c3019e 0x5c39e804d022e) (w 0x1d2c04b87370116 0x13423f40cf8126 0x1cf425d846f012e 0x1d1c007873f002e)) (q (w 0x160400c40d3819e 0xa9c27084f30ba6 0x17ec04b8737009a 0x1d242c5808b0e8a) (w 0x1cfc00b873d0976 0x5b40678747001e 0x276407e86148033 0x13f43478693137a)))))) (q (q (q (q (q (w 0xc4c49140eb846a 0x9cc39880eb01de 0x1cdc39987410812 0x5c39e84bb012e) (w 0x13843a5800f0e7e 0x1cdc069801902e2 0x1cf425d808b012e 0x1d1c007873f002e)) (q (w 0x9aa00cc093019e 0x55c20380938846 0x912067c7490bfe 0x5c39e82f70976) (w 0x22c067874481a7 0x25c04680190e76 0x22e05f88f88033 0x9cc47c80c70e61))) (q (q (w 0x1cdc04580190da6 0x22e00c86d3012e 0x1d2420381510125 0xdea046c2470e72) (w 0x1cf4399804d01a6 0x51404b8737002e 0x1504049c0190da6 0x234049873a819f)) (q (w 0x33c39d408d8a82 0x2342ff87488127 0x64137408d8126 0xa6a049c08d0e8a) (w 0x1d243a2842301f6 0x1ce4049873b011a 0x6a443740cf848e 0xf5439685610a86)))) (q (q (q (w 0x137c3a2837700de 0x234032804d08a6 0x5c39e80190da6 0x91c39c80970e6e) (w 0x5e04580cf0e96 0x1d2400b84230535 0x2343a280930e76 0x6617c87e6802f)) (q (w 0x1c9a026c39905c5 0x1eba032c42f04f2 0x10dc36f406f885e 0x54c55c408b946a) (w 0x24e0a98a38811b 0x8d4003809f0ea1 0x9d4045806e800f 0x97c1e0892c80df))) (q (q (w 0x20e12b80050106 0x19ac0a185170449 0xb543bc8911152e 0x1194041822905ae) (w 0x144ec83210632 0x1234161408b84ae 0x1c01981530236 0x4fc0b9808b03f6)) (q (w 0x95c00287851142 0x1b4263823514f2 0x2f454280bd060a 0x9d4032820900de) (w 0x24f43c34033802e 0x19408e827480cb 0x1e1a037c0bd08b2 0x22e2ff86290b82))))) (q (q (q (q (w 0x17d442a850d09fd 0x1eec2e580978266 0x159c14880db0116 0x7ec18c859105aa) (w 0x2f4019801700de 0x17d42f540cf80da 0xad415581330a26 0xc6406780d3855a)) (q (w 0x5c036806f03f6 0x7ec381812a819f 0x1b42c884c10992 0x108c04a854481d7) (w 0x9a44538037006a 0x19408e817f069e 0x1c0c3dd82230d7a 0x164422c8473099e))) (q (q (w 0xd610d80bd00da 0x95c00282351301 0xd40fd832104ea 0xb443bc82d308ea) (w 0x5c0758141019e 0x1b406940358066 0x1eec4068096806f 0xa4406d808b02a2)) (q (w 0xc6401b82d70ace 0x3ac01a806f03f6 0xcc2c8806d002e 0x21d400b4035817a) (w 0x1961388016806f 0x95c01b406f8efa 0x22e15d8380806f 0x5a04ac17d002d)))) (q (q (q (w 0x25e239859711ae 0x5a067c4d7002d 0x105c00b40d3832a 0xcdc012837881d7) (w 0x4344ad40f9867a 0x3f61f984f081f7 0x4263e080bd0fa5 0x4962558a25095d)) (q (w 0x1dc43b681490edd 0x56e0ab80f4824f 0x1afa034c069002d 0xd020bac6bd017a) (w 0x14c414f417d874e 0xb6c10d85590e3a 0x10dc0bc86df0756 0xa442ff85010e12))) (q (q (w 0xa7a0bfc42f0f5e 0x50c35f822b03aa 0x10cc0bc86df0756 0x5fc21787af086e) (w 0x5fe0a882910e12 0x18a40bc85c1002d 0x5a0bcc5ff02fe 0xfb43b7417f89a6)) (q (w 0x5e40c7c0330307 0x6660a78584832b 0x5a031c063002d 0x64c00b4197832e) (w 0x2a9c480845e8327 0x75613c8016833f 0x75e40b825b0019 0x24220edc2b9112d)))))))) (q (q (q (q (q (q (w 0xd8a0eec5e710c6 0xadc28e41eb8b7a 0x7ce015831483db 0x1fe2104c82f02a6) (w 0x19da107c4bf0992 0xd82112c76f00da 0x572114c43f0856 0xa02115c26502a6)) (q (w 0x135c090422f887a 0x8f600982e68243 0x57c47281070041 0x4c11e8403087a) (w 0x1c02083c69b0b26 0x1a94036823f83aa 0xd341ac8353020e 0x1e92083c69b0026))) (q (q (w 0xa2c06c86a500da 0xbac34d823d020e 0x48400b40d98026 0x41e11e82ed0a36) (w 0x131c00b81210d15 0x48611e82ed0a36 0xc5a083c1070d35 0xcf402186a7056a)) (q (w 0x14844ce80ef04e2 0x1cb435d89550bc2 0xbd41fa80c30076 0xb7400b81070d16) (w 0x1a6c09080d90d1a 0xb5c12583d88187 0x1a4c404848112ba 0x2a9c4e7867512f2)))) (q (q (q (w 0x8d453c82f5135e 0x41e2d282c481df 0xbac17480c30d42 0xd6434d80d90a8a) (w 0x30e0098353069a 0x57c51a84370041 0x1a3406186ab080e 0x1a6c1ac80d90a8a)) (q (w 0x8fc0098353069a 0x4c1a9834d06b2 0x30e01d83048043 0x1da079c0f30485) (w 0x44029407789d2 0x14e2d1812e8023 0x1c0a047c16b011d 0x1694124412f8b22))) (q (q (w 0x5ae00786ce82bf 0xc7a11fc4c70e59 0x3c152424389ca 0x4962d18124801f) (w 0x77a122c5791109 0x47c42f41df8be6 0x8b61168016848f 0x5a0bdc17b002d)) (q (w 0x8c400b4249899e 0x89e11380168463 0x5a0d6c1ad002d 0x6bc00b406780ce) (w 0x6ae0d58016835f 0x5a0d3c1a7002d 0x69400b41818302 0x5e13a8016834b))))) (q (q (q (q (w 0x1512051c2f50145 0xd341a983590382 0x70634d80d90026 0x18cc0ec80a314e1) (w 0x1cb423885a90d52 0x4840e081ef0d42 0x146c1fa82dd05ea 0xd4c1ac85450042)) (q (w 0x1a2c34d8013069a 0x19b43d280d90d1a 0x140406784828147 0x146c11e82ed0146) (w 0x8634d8021061e 0x149c00982e90951 0x5fc35082ed0a36 0x28e35085a30a36))) (q (q (w 0x3661f080350409 0x4861648535001d 0x38c326800302ed 0xa4c14b86190c2a) (w 0x63412782510cfe 0x8d4130826504c6 0x15fc02882c48007 0x3b42d28a31027a)) (q (w 0xac0bb40e38296 0x8f614b8ab08383 0x39607480e50041 0x11f2079c3cd01e5) (w 0x60447641138226 0xfda0c0c24908e6 0x267c2e541c98392 0x43c53580208497)))) (q (q (q (w 0x4f609c813d021a 0x1de44ec81db1301 0xacc11a815305aa 0xbc016886083b7) (w 0xbe12c8082805b 0x1f7c1f082050fc1 0x384370408383aa 0x3863f082050e3e)) (q (w 0x114a128c71f0f15 0x1ec43ea80e105ea 0x3863f0820504a2 0x77c370852f0fb5) (w 0x1404165871d019e 0x1ec42d2870d01c2 0x3863f0820504a2 0xf8c31981651415))) (q (q (w 0x64c273416588de 0x7c01041df82fe 0x108c00ac0150036 0x7e029801b8866) (w 0x216a0f0c3ab03c1 0x101c0f086ed086a 0x81603e87bf017e 0x81a128c4cb0ed5)) (q (w 0x81e293855b117a 0x14d40e5809511c5 0x17ac2b785c50156 0x11cc00985e9010e) (w 0x61418382e4810f 0x85404841858a1e 0x85c424821b0132 0x8b40f842158a26)))))) (q (q (q (q (q (w 0x173c2e6809500e6 0x1b5c35b80e31292 0x1db43bd871d14ca 0x16bc30480130ee2) (w 0x1dc41b2877a842f 0x22402f833c84ab 0x234c1d187730336 0x1dc43b6877b042e)) (q (w 0x12120cdc8731186 0x85e2c8850d012a 0x96603180670041 0x19408f819b0ee9) (w 0x98603282248337 0x5c2d786090336 0x1adc03482148337 0x7ac0a582ad0f42))) (q (q (w 0x1dd41d1825512c6 0x1a0c032819b0ef6 0x1f0a0cdc38304c2 0x343b742158106) (w 0x125415142558eda 0xb3c53388970006 0x8d44ec83a305a6 0x38c156800284cf)) (q (w 0x22e437480ef04d3 0x8d412b800513b2 0x230c38e81a107c2 0x54c0de82d684d7) (w 0x38c156823d112e 0x9ac3fb86e50c4e 0x6f6461871d0342 0x2764135c8c70005)))) (q (q (q (w 0x1fda137c265046a 0x1e14149826f030e 0x225c0a98265039a 0x50451882ad1292) (w 0xf8400980ed037a 0x16f446181a10b4a 0x9c645c87ba830f 0x8b40398563045d)) (q (w 0x1b744a4806904e7 0x51c0a28a310d7a 0x61c07682710282 0x66c2de85a50026) (w 0x1e141568264830f 0x1fec376826701c6 0x1c740d083e11022 0x61c3df81bd1186))) (q (q (w 0xb41ed41878336 0xab413740c18182 0xf84138c0e3037b 0x28bc37087d70fb2) (w 0x66c0c387b1046a 0xb44316812c830f 0x99405c80db055e 0x5d4450878503c6)) (q (w 0x5040a38267149a 0x1f445c80c10746 0x16bc00687c70f9a 0x68411a8257000a) (w 0x17b401440c19186 0x1eec3d783a302eb 0x85446180c10f6a 0x66c2d781870822))))) (w 0xc1802e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150190463861488566461502144815150),(2,1491011),(3,32040297603305829394718739),(4,1013428677843779720),(5,53330475188253),(6,66527433515093),(7,9408920472359827931326),(8,1026907036569444452),(9,163),(10,14631420108),(11,52),(12,125351507066965),(13,16980385998),(14,5704687635),(15,1153061709319823585),(16,9798992004),(20,3837386685927330865168),(22,37936842579973),(23,262474421378372920821372215300),(24,515044718533180521813973803150),(25,1139536065151549495),(26,9335065928869056536631),(27,1499256),(28,122106193731507159713546269),(29,712789),(35,135255031472341),(37,1026907036435193956),(38,262468981064691778736762175492),(39,77380661308242536896782496),(40,15436669071),(41,1153061709319823567),(42,4990044759106894406200985020563504),(43,74357719601440902302056625),(46,119989798689344425724125190),(47,153825742729892266158813727112644022837252),(48,968382782677065863),(49,1122439),(50,183),(51,1122437),(52,1187977),(53,1040450275608510599),(54,139102516093015),(55,16643981366),(59,553994985197125676),(60,963887424017506357),(61,557135585493246925617446846596),(62,16913187028),(65,15033172055),(67,5192928282312656560887892224360638),(68,55531041890309),(69,572024226576769071),(70,2150187976495581556580910224474151),(71,1013423179211972742),(73,2068969206398035638029838209662980),(74,15369347237),(75,1085494519158972589),(81,1040411787265081470),(84,508963938873499696),(85,131956026753228),(86,5071211541165059901782640269942837),(87,53332622827552),(88,4685941425712012869679),(91,345767763420896643920314199892274473918470),(94,16979255381),(96,9408920467961311559801),(97,8121049175),(99,30240126771220),(100,923326994590113926),(101,1108005919353659542),(103,16175145189),(104,1013427569674395701),(105,15503646887),(108,1139477232621379639),(112,9408924968255490883637),(113,9408920467960707399837),(114,1237124),(115,140202833797267),(117,1148550411634614434),(119,18611342133928866425073796373794955296),(120,4169459613795531243565),(121,968374535735902355),(122,571996308160118705792941793333),(123,38387453335714109019439118),(124,123616502338688522714783762),(125,968371786956832915),(126,631414407583770546413858341030),(128,262471701295256264959789809668),(129,9408884439714383716527),(131,140202162667718),(132,1144053407936053374),(133,698225385201766319417202982924),(136,572013781216280623),(137,7748474770410060284051),(138,7932924204995788906641),(141,2150187988283678258524364139307054),(142,9372085527150213128245),(143,67),(144,1148549861878792367),(145,9408979023553701355727),(146,77077581330138584218648710),(147,7896161326732369723446),(148,135254427492565),(149,1139542655241158743),(150,17614360195764928077464281604348329988),(151,1139543212379906260),(152,127008694264015),(153,9371959417022582866041),(154,8301998720048258031644),(158,57430322841327352985862276),(159,32040260853936719080628262),(164,123703179010133),(169,34088551882759),(172,1026938370905677910),(173,69823768085951990453215285),(174,477428294980108294),(175,1148544363917959383),(176,2576145826152753955805151369797664),(177,3959857172),(178,2271887398270724949329562548338754),(179,572010483016982557),(180,15101255878),(181,9408974522152426143934),(183,1148557008301646014),(186,3837386691425358970935),(187,1315106069726666756),(188,9335137994716412035158),(189,11611185285),(190,62129655578641),(191,16175145191),(192,127008962683013),(193,14362001462),(194,1130529414310109317),(197,8486515701484524347494),(199,1139536065151549526),(200,1324114368627269638),(201,15503581351),(202,1139543211977130070),(203,15503515783),(204,113812205387921),(206,1139536058171293783),(207,311992930013209338498060402720),(208,131948576833633),(209,90713400713236),(210,1368201),(211,1908903),(212,69827176546359),(213,1908901),(214,1908913),(215,1908873),(216,571990141984759834),(217,69826572435503),(218,1148557009375518910),(219,1806001728584532012),(220,139104328728733),(221,138554572218473),(222,57730119060260215841022005),(223,212945636320753039272520499204),(224,1315106069726666773),(225,74357940935334443680751763),(226,14647097636781151133702),(227,9408807865323961450646),(228,8486475169636157751446),(229,102266259734690),(232,10804756496),(234,249),(235,9372063008604333727829),(237,32039744250527063038402607),(238,5192928283521803781967651052036128),(239,1108018014988288175),(240,77380550699840636546875599),(241,614083548195143307569361199157),(242,1751958533391704108),(243,4949482416688577880360226479358100),(244,623995533130310267332200071364),(245,1153061709319880919),(246,69827176570927),(247,9408979020803176939572),(249,3099219652964123844614),(250,270246217769164845),(252,73753182904656193365114957),(253,1139537163924217958),(254,30239925592079),(255,61026586763311),(256,86321998774414),(257,1135024210528673845),(258,633901471333094495691515273237),(259,5192928283823850728894325843427490),(260,25389729855899471700000789),(261,34156065568772145859969028),(262,1153045214162165920),(263,136354877808745),(264,77078356133924276428005582),(265,7047444454062500708488),(266,15034138720),(267,1139538264443338925),(274,1139528365683712054),(275,11879702673),(276,1139523967637495862),(277,32039707442617204613767221),(278,11879686289),(279,139102046625876),(280,16174686353),(281,609131484625743565970310037524),(283,29140078297108),(284,2150183032292170018338127460139029),(285,1139528367697264668),(286,62126568153133),(287,66527702065237),(288,5172618633494152180603390147264674),(289,33551454981412405790564396),(290,140203706179774),(291,387322213545590788),(292,15638257893),(293,534855082268683806469490794558),(296,77380144857963515462033613),(297,70126220505421030774784055),(298,7896161326732369788982),(300,1196169),(301,1144040757646008425),(302,1153061708313092311),(304,139102583201846),(306,3173222820734921252885),(308,23295358747480592687899099503167755506860046065710),(309,2150190459630211200735512759746580),(310,1026943868463816800),(311,32040334636423158656589877),(312,347127895764717350719855718354154261241909),(313,76470941384737060578984020),(319,972865490509791241),(322,2555860939762476901350322098241602),(323,53332421566486),(326,9076897086833086128283),(327,62568405198181712555810952),(334,32040223852359431087235076),(336,53332153065504),(337,508962288934977606),(340,77078356138405333248000157),(341,33249297426088228964261943),(350,4685860351023115575332),(351,140200551833772),(352,2150158270771006118242927549612052),(354,135254360342726),(357,1148557009375502524),(358,1002768005627685544232784904196),(368,4685941425714630418487),(377,1139527817539190919),(381,70126220901793326004887605),(383,7563894739682615935108),(384,792721505079361671),(392,1080990918659203204),(395,25995041347460474903633926),(397,1085494519158989007),(400,468430991934283783),(404,609136323133350497794323972231),(406,8412670146501176369202),(407,126457663250566),(409,382838957366747165),(410,1153061709319790782),(415,1576329145255452749),(419,1153061708514320574),(420,15053020595190753755202),(421,1139528367764086880),(427,1139534412997115932),(429,1013398434428207132),(430,279806488954918483400961171522),(435,46733271146516),(438,2150183031989975479446664110243861),(439,508967238012510225),(440,120409275211926),(441,468430991934496847),(442,140203706310846),(446,67626743799828),(449,2064438),(451,5010290027186555892559742743249000),(464,4169459613798752854093),(473,6936818032816577216652),(481,14757823148216879308818),(494,16912613473),(497,59380540940373),(498,1144046255204147305),(501,1080949680596918300),(519,4132561606655657517102),(522,10256777048639016419346),(526,17114521813),(553,46733808017437),(571,4501460462632102674469),(582,1823994134176776196),(585,6494042131851214160008),(621,1002763471934474052089535889474),(625,4021840609816753848364),(630,7305658333200229924999),(656,277331515164807495309979041829),(657,9445881502405955821775),(661,1117016416471720056),(669,391858251249369095),(681,633902378470253129724186075168),(686,17114325164),(689,7637744768020833730696),(706,932349587208978577),(744,9445881516149313994914),(752,8523620431),(758,794641),(760,1035947775090065607),(774,1148555905367113890),(775,1769950938648330244),(777,9408884439714182652111),(778,1751958533056086060),(780,3318039),(791,69823015346224),(797,9482765964655509372982),(798,139104663568468),(800,1769964133459124242),(803,1148550411634647175),(805,126459139006569),(808,3252517),(817,14794766178158820032578),(818,1819512527466643500),(826,14942340130748496445506),(829,3837386691972967055367),(831,1819512527668027438),(832,3318111),(834,7315234848),(840,140204511649967),(855,8560329707622524969126),(856,1148557009375576279),(860,1144031411796680757),(876,17614360195764021198591594200123359236),(877,138548934582325),(883,83021651173429),(893,76774427317326268779905169),(894,1139543212379906212),(896,1117012568181407864),(898,1040450275608510614),(901,69826370822199),(903,495453140528382039),(906,118211594469559),(908,6644473876),(910,5704687645),(911,1148557009375387855),(912,5704925261),(913,1148538315932745878),(915,1139547059529613432),(929,1148550411634647206),(956,47832917008403),(962,32989040254996),(964,29140279623709),(967,9371765741894151356558),(968,9408979022454189424813),(976,62128917037073),(978,1116972980930379896),(980,1144039658134380649),(982,544991085953859592),(1005,1139514621251829917),(1012,9445881518895878471842),(1014,1139533865322020892),(1017,6752283039184582787217),(1018,1026899886589354017),(1024,1035927977974374454),(1028,1819512527802261548),(1037,56631157776466),(1040,138553901129833),(1042,572024230469492798),(1043,1148550411634614491),(1047,34088551882774),(1050,69822679760918),(1052,495453140528439366),(1057,508963937866588197),(1058,69822679785494),(1063,1116979029250982008),(1067,2292169807571370293487072987627524),(1069,138553096519884),(1072,30240126828564),(1074,262470492037476332793191841836),(1076,1026937271394050132),(1078,604184865318429859854844076052),(1080,10469425180),(1081,876598),(1085,69825498669118),(1087,140752589619408),(1091,69822679744544),(1092,69822679760934),(1095,62128917299232),(1096,2555860942180513008015369606545454),(1099,34088551882790),(1101,1139547059462455416),(1104,32989040255012),(1106,6778691666),(1108,69822679785510),(1111,9371765740244883914894),(1113,7584096350),(1116,7584096288),(1121,131956831363177),(1122,30240126844950),(1123,6778691604),(1124,1080963974248079414),(1125,46732801245204),(1126,1148520720055378070),(1127,17046683702),(1129,1026920776303419446),(1132,2292174755704676234238832385720349),(1135,508963939007643716),(1140,572008833883758630),(1149,7584096285),(1152,311992929939422362203222278210),(1153,1153061709118578919),(1154,720662262109593742),(1158,8892267488468502978696),(1159,262463237929061735117369688068),(1164,131956697145449),(1170,1144046255203950624),(1171,131951059804241),(1176,508963937061052424),(1183,8855464092651978825812),(1188,140200551743650),(1190,138553766912105),(1193,508963939007627272),(1195,1153061709319946430),(1200,69825498669088),(1201,1153061709319692478),(1207,62128917159968),(1209,29140413816852),(1213,1148557009711145198),(1216,247607957420766206619247853574),(1217,140754602672239),(1220,3837386691975785865248),(1221,1153061709319692471),(1222,486445941273698372),(1223,8523595835),(1224,468430992873545735),(1226,508963937866604583),(1230,468429892288651341),(1239,6107603012),(1240,1139547058992291960),(1241,73752887684684622807072900),(1244,604180029024783576819063898120),(1245,77380661402830224840515750),(1246,122408425186410819356295234),(1247,119688342092277903713206338),(1248,127008090284179),(1250,6510329873),(1260,56628540227631),(1273,135255031472338),(1276,508966138500882449),(1284,508963939007438885),(1288,468429893161099300),(1289,55531042127892),(1290,53332421566496),(1291,52232909922324),(1293,544991085618315332),(1297,9445881522748867059900),(1301,72845344589573134576918664),(1302,140204712927415),(1303,46732801359901),(1306,46732935602205),(1310,986392782737481878),(1312,141304358772848),(1315,118761685901447),(1316,9335137996365948010660),(1323,1139534415010627612),(1325,138548129570897),(1326,1153061709319692351),(1330,7584096273),(1331,508967238012510256),(1338,10773348928149528936452),(1340,55528894382125),(1342,6715317451105015078933),(1343,119687567288493311217205314),(1346,1139534406420504629),(1347,8486204891529061244949),(1350,140204713058535),(1356,1842030525804879918),(1357,572013783833829438),(1363,6510190624),(1370,53198639728294885344788616),(1372,32040297616812779986280454),(1373,1819524075560099884),(1378,14610298722576773791788),(1379,819740898182479925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5920c3c01303dd 0x8a436b4165935e 0x7be38f80650337 0xbd450889890a41) (w 0xb2c3e2846f07c6 0x1f1c11d8aa70552 0x4c2a081ef044a 0xe0c38e800d023e)) (q (w 0x66a0f7c0c1002e 0x17cc0a2871f1316 0x7bc1c1822984c2 0x19440041ef8182) (w 0x28ac00a41ef83de 0x8c4034815504cf 0x3bc37186c30856 0x1c7c08f85410032))) (q (q (w 0x17cc067855284eb 0x33c2f68274819f 0x3bc3e24275946a 0x3408f854104ea) (w 0x59213ac0cf0032 0x1f1c3e28aa705ea 0x15040678275030e 0x99a0b2c00d023e)) (q (w 0x71c133c23100d2 0x296c15680ed147a 0x118c2f681d10006 0x1fec37680ef13b2) (w 0x8d451a880700fa 0x5c006811f0a82 0x5960f780c102ca 0x1f944ec8a5d0005)))) (q (q (q (w 0x29741324275846a 0xb2c148878504ef 0x9dc46342798be6 0x3413c85f304ea) (w 0x9d600682790032 0xab421583470029 0xe3e485f30006 0x231c13781c51589)) (q (w 0xc53c846f0cf6 0x276411880691456 0x1f1c3e4823b0d7e 0x3408f80c104ea) (w 0x5940a281470282 0x99a001c1ef046a 0xc00b41c58856 0x71c51e80148007))) (q (q (w 0x3b451581bd038f 0x1bb4365823100d2 0x201c03e800d0ff6 0x51c0a081ef0182) (w 0x5c0018165028a 0x292415683348007 0x22843c2816d04ca 0xa442f980bd096a)) (q (w 0x208400b864b0596 0xe06081ef0006 0x263205ec0650ed9 0xb641988293081e) (w 0x144c156883905ae 0x2a9c23186b112ae 0x16942a080cf0f66 0x130411a89d90be6))))) (q (q (q (q (w 0x1af40e286dc82cb 0x5940a08147028a 0x3040c3871f017a 0xc3df80030f6a) (w 0x2a9c50a828482cb 0x175406782a1033a 0x20411740cf8a82 0x1a41c98099030f)) (q (w 0x1af401486dd0462 0x33c0a08147028a 0x1ebc260878304c2 0x1ed406081650f7e) (w 0xb3409640038006 0x33e1578809053a 0x30400180e1002d 0x844291887e8007))) (q (q (w 0x101c1c180c18bea 0x49c516807c81c3 0x596001845901c2 0x13c156835b0dd1) (w 0x17d4108816f086e 0x9a4376404f880e 0x52423a804f100e 0x13e11a89d9146a)) (q (w 0x1bb2060c4070181 0x13c00c80c104e2 0x13e51a81491186 0x30603e84370269) (w 0xc0b28a35009e 0x2a1c06380e0809f 0x1fec21b818b0dca 0x13e00b8003009e)))) (q (q (q (w 0x1db43c280b30011 0x39c203825900ca 0xa6452b87be8013 0xc02780170012) (w 0xd4516876c8013 0x2400187bf0f5e 0x10cc00a4009809e 0x16943bf812302be)) (q (w 0x814091801a809f 0x1e142d285f902be 0xc0048065009e 0x13c0ca807c809f) (w 0x13e00181490012 0x52063c71f0035 0x101c0af81e1086a 0x13c06386db0bf2))) (q (q (w 0x13c06880030012 0x49a027c0030292 0x13c00b40d180ca 0x3860408014809f) (w 0x1efa019c1790065 0x13c0018009018e 0x1ebc01a87be8013 0xab44c182aa806b)) (q (w 0x2401a80bc818f 0x2182001c003009e 0xb44a98027004a 0xdc42c280148013) (w 0x51450a4025829e 0xd602f823e804f 0x1dcc469808912a6 0x143bb877b0ee2)))))) (q (q (q (q (q (w 0x1b1c0a380ee809f 0xdac1da405f8fd6 0x1cc04d856303e2 0x39e3fa8462817b) (w 0x10c05c890f04c9 0xbd4151823312a6 0x90a05cc3e10012 0x39a091c0a9055e)) (q (w 0x17c073c0190172 0x72c0e680bd124e 0x640a587db119a 0x29e405c412781da) (w 0x1ba437183a3026b 0x1c740768691024e 0x16f400c82350b46 0x57e2c18106824f))) (q (q (w 0x88c15180550626 0x72c05e86c1074e 0x3b434888cd0fb6 0x28d417a86e10296) (w 0x6bc09387d50fba 0x18242de81ab034e 0x92425a85a30b5e 0x2ac1488a2280ab)) (q (w 0x41c39187850ae6 0x7ac15684a104ca 0x3b41f0805312c6 0x1fbc1d180b880a7) (w 0x73402988110032 0x168c07681210fd2 0x1f82055c4b50492 0x14e02a80ab00a6)))) (q (q (q (w 0xe8c17a80350679 0x6b402940358012 0x1425a8249009e 0x1c740cd877e80a7) (w 0x232402784730c26 0x1c8410e84e2809f 0xedc0788a670a8e 0x3c13e828d0a26)) (q (w 0x25240e581410272 0x168c2c882171172 0x4842398475046a 0xa4405e40558746) (w 0x994365878500d2 0x52c15680950f42 0x182437680870fd2 0x15409085a30b5e))) (q (q (w 0x144c02b4055946a 0xc23985a314ce 0xf8407680550436 0x14c2398613009e) (w 0x204202ac0030026 0x184c51a86e90372 0x14c027805508e6 0x6ea02ac0030026)) (q (w 0x15451a83eb0372 0x14c02784730c26 0x28a02ac0030026 0x12c180812702f6) (w 0x2e407380690022 0x52c46681cb039a 0x175409080ed0b46 0x461d189190032))))) (q (q (q (q (w 0x12e1d182350269 0x39c3f7822d0021 0x52c46681cb039a 0x4c1d1804b065a) (w 0x48407682350b46 0x4648c80190006 0x8b403985630371 0x17c46680690396)) (q (w 0x44374814b1022 0x6438e80ed0242 0x13c00280551232 0x46001801300a6) (w 0x6e4309832502bd 0x4451a86e10fc2 0xc0098053009e 0x12e46482548023))) (q (q (w 0x252400785330371 0x1b7c1248473042e 0x28d4009803b00fa 0x13e00880030096) (w 0x343e680350f89 0x1402789190032 0x19400882150096 0x9042c380fc801b)) (q (w 0x11cc2c88217057e 0x34c12486af0206 0x662fa801e8023 0xe0c51a815b0dd9) (w 0x3400180130032 0x12c51a80c0803f 0x36032801f001a 0x5409c818505fd)))) (q (q (q (w 0x5ac1b8814b0c1a 0x28d406d82ad0dda 0x4c3bf88c5112e 0x11cc0ef831b0c8e) (w 0x1d0c06981890b46 0x7e001800d025e 0x17cc12e81dd0029 0x1dfc11485bd0e3e)) (q (w 0x5fc29385a30ee2 0x99446340358006 0x8c45158025055a 0x51c36580ed00d2) (w 0x201c37680ef0282 0x1ac43f787e1129a 0x15040328035146a 0x47c1f080030a4e))) (q (q (w 0x1f200fc00d003e 0xc29385a312f6 0x5200fc01f001a 0x15f410386130762) (w 0x9641385f91206 0x149c2d180d31375 0x1f4201ac5f902fe 0x4c01281490066)) (q (w 0x940a480350ede 0xc006817f003e 0xe8c42b400d8026 0x1612b80050012) (w 0x26a006c00d002d 0x7e0a68073045a 0x96195819700c1 0x87427981f909c5))))))) (q (q (q (q (q (q (w 0x144c0788a670a8e 0x25240e5800f04fa 0x8d41d184c90242 0x442c882170eda) (w 0x4c23a84730492 0x1efc3dd87b10006 0x48c1b7400f801a 0x4611187a1138a)) (q (w 0x72a019c22d051d 0x3b403488cd04e6 0x1b740a6800d0026 0x48400886bd11f6) (w 0x1943b6823514f2 0x1eec3d88003091e 0x3c49f87b30f7e 0x794315400f801a))) (q (q (w 0xd601580c50412 0x61c09d404b800e 0x85c4a4804f829e 0x14e009824908e6) (w 0x9c55382a111b1 0x14c35e4027828a 0x11cc2c880ad14ca 0x9c36e85bd0b46)) (q (w 0x1ebc00180650eda 0x1e0c3d887bb001e 0x13a029c00d0f6e 0x4c4a481cb021e) (w 0x1a40a582730242 0x1ecc53c80110d7a 0x132401386dd00a6 0x1db411a87830f6e)))) (q (q (q (w 0x1eec001848f00ca 0x3400787b10f5e 0xabc3428242809f 0x27e41b784610152) (w 0x51c11183a90f42 0x3c027807c80a7 0xc54687be801f 0xa007c00d001e)) (q (w 0x343df800f0032 0x89c10c400d802e 0x14d40c982c900fe 0x6601f8246801f) (w 0x17e441382510029 0x1074006403f8a4e 0x1562018310809f 0x5ac1ba81df0c19))) (q (q (w 0x3aa02bc0130a4e 0x35c010405f8026 0x1fe0aa8a2a80c3 0x21e14c87ed0fc1) (w 0x10ac40c896f02c1 0x204204ac04f111e 0x2560d080950856 0x28e3e0871d0ddd)) (q (w 0xcbc0c687150ef5 0x1c64198803d0936 0x118c2f083db02ba 0x204c3fb86e9017e) (w 0x6841e583550f76 0x122201ec8b9009e 0x11cc2c8877b0346 0xbbc3f580650492))))) (q (q (q (q (w 0x2fc40883db118e 0xf445c87bb0dd2 0x26201ec11f012a 0x7c04087f30f1e) (w 0x118c1c9892700d2 0x4c027814b01da 0x2ae0278924812b 0x2b63dd871d0dd1)) (q (w 0xf400a80951172 0x454443877a807b 0x1d404d801f0436 0x118c1c9892700d2) (w 0x4c02788130296 0x223a03ac03d1172 0x684056811f02c2 0x1d401e835f0156))) (q (q (w 0x2042098014807b 0x8c403f8099033e 0xe54366806902aa 0xf842318393074a) (w 0x47c01e804f1016 0x13940d4887280eb 0x5dc465409589d2 0x66a055c8c7046e)) (q (w 0x1adc076890d0df6 0x8aa056c1d10efe 0x19405640b9856a 0x96407986b6815b) (w 0x2cc05c80ad00d2 0x45c02783e10156 0x432883a50726 0x113455389bf00ba)))) (q (q (q (w 0xf404a811f08c6 0x29d2000c45f00ea 0x38404c405d813e 0x1a4118807580fe) (w 0x118c2f683930d7a 0x40a587bf0856 0x53403a4001807a 0x1d60348231007b)) (q (w 0x21c204fc04f0145 0xf8405c80ab8e3a 0x254000809f089a 0x27e22f8001013e) (w 0x2aec05a81d30215 0x1e2416b82c10562 0x113433186450532 0x2a9c3c187b7137a))) (q (q (w 0x1b7402787c112c2 0x6000809f08be 0x153445081d906d9 0x1e0411582d1059e) (w 0xeec50b88a500ca 0x13c22d880b07c2 0x1a2407c83da813f 0x27c480845705e2)) (q (w 0x13c405811f07c2 0x233a04fc01d08b6 0x884151836706da 0x27c054837f05a6) (w 0x116c027880b07c2 0x5204fc04f1026 0x2064156842b0332 0xf8403287810456)))))) (q (q (q (q (q (w 0x2a602780ed1016 0xddc00a842b1031 0x1a4118807f0152 0x13c04f81470d9a) (w 0xf41d7801480ff 0x204a01ec2311456 0x2064215803d1166 0x5040a386cd00d2)) (q (w 0x2ad203fc07f009e 0x66c03480810f1e 0x3b408b877f0d6e 0xf8405c809f80ca) (w 0x17840a38141009e 0x1fe000807f012a 0x2a615d81ff0bc5 0x18dc1ed802d0c1d))) (q (q (w 0x47c0a9841504ca 0x1200ec01d046a 0xa4c0d88825014e 0x22a402282b50b6e) (w 0x172016c235106a 0x1454246864d0742 0x2ae4332861510ca 0x2411e8995005a)) (q (w 0x10ac01e87bb0746 0x11443d80690f7e 0x20d445482b50d7a 0x1e0c3db8141028e) (w 0x13c3e085e1046a 0x1fc00080650eda 0xb40a28870805b 0xad400e40458002)))) (q (q (q (w 0x13c1f080a300bb 0x1b72022c045005a 0x40168045028a 0x13c2f6809e8003) (w 0x2062016c0ab0296 0x96c1f287a9025e 0xf8402e8001009e 0x4bc3df402d805a)) (q (w 0x132426087b50f76 0x6000802d10d2 0x1c403989490279 0x53401e402d8026) (w 0x1a4215803c808b 0xf60a081470d92 0xe4c1d280750d91 0x1ce21b87d680bb))) (q (q (w 0x1d615a86e70495 0x3da03fc2270925 0x27e15d81fd132a 0x1ef2051c71f1135) (w 0x4c0e540a7946a 0x2b600987da8157 0x32205cc0130fd1 0x4c07a40bf8026)) (q (w 0x31600985d08183 0x1f7a009c013040d 0x326375880f11f6 0x203a069c29902cd) (w 0x1d6064840700ea 0x1d440b841d014d 0x203c10787f90dd6 0x16a4023407580de))))) (q (q (q (q (w 0x11c19987bc808f 0x1d4032877d0532 0x6fa03ac6eb0192 0x2ee11a80b50176) (w 0x1d40518167102d 0x29c40a86eb0532 0x10bc40a40758dd6 0x1f7c37580a70147)) (q (w 0x1c0203ac06f00ea 0x26c02883690e46 0x144100409b8122 0x3b41e6810d07fe) (w 0xe1427687a4814f 0x434109809900e2 0x66409b88af0f1e 0x26c4076814b0102))) (q (q (w 0x20540c486c900d2 0x1df415a88a90f42 0x203c0328075102e 0x158c04d40998fbe) (w 0x1e84364802d045a 0xab42ae80a704b2 0x1d40a580e301da 0x1f7c04c85a5101e)) (q (w 0x10ac02e84628133 0xf640a8075007a 0x213a02ec7df0132 0x3b42958105148e) (w 0x26603a8157080e 0x264028890504b1 0x1d40ab80ed02d2 0x65c194405180ba)))) (q (q (q (w 0x16404281b880bb 0x3fc427832b032e 0x2b41d980aa80b3 0x5ec05e408580fe) (w 0x1fc04280ad045a 0xc94162407180e2 0x1c43d283cd0372 0xad43d086c9004a)) (q (w 0x1f7c2d480650efa 0xad43d04071901e 0x1a403286c90efa 0x14402c807080ff) (w 0x205c03f80750296 0x16640a87df101e 0xad43d080250d91 0xdc082877d109e))) (q (q (w 0x205c02c814b00fe 0x1f7c407805100ea 0xde0a58074804b 0x8b404883890371) (w 0x2334055802d003e 0xb621f81c6803f 0x1e843648069003d 0x1d4090802d055a)) (q (w 0x9440787df00a2 0x7e0768815006e 0x7e00f803d0fbd 0x1d40b483250a55) (w 0x17c200fc01f00a2 0x5440b4846b041a 0x7e0ea801e804b 0xb60b881730201)))))))) (q (q (q (q (q (q (q (w 0x205401bc43d0e4d 0x205c00f80d30dd6 0x334030403d80de 0x11140a288d880a3) (w 0x200c3d18aa70892 0x7c3e7877d028a 0xc43c84059901e 0x226c06283af0102)) (q (w 0x16411885f30872 0x53c08b803d0c7a 0xec3de85ed0d92 0x117c40a801f0f9e) (w 0xda018c065028a 0x205401886eb003e 0xde03480448063 0x1ef401880a30fbd))) (q (q (w 0x7e00f87cf0076 0xc622284490509 0x231200fc1d5003d 0x237c02180050032) (w 0x27a00cc0b512a6 0x1fea01dc23503fe 0x1b436f403d83f6 0x16d41ae40438dda)) (q (w 0xee0f6803b0152 0xf84099806d1031 0x28420c864080b3 0x19543c282d70232) (w 0x64414981b1131e 0x8f40a9803b1572 0xee11a8889056a 0x7c3d880010f5d)))) (q (q (q (w 0x1ff402787c680c3 0x1dbc027878080df 0x206402787d080e3 0x1f0c02787e280eb) (w 0x1f24027880a80ff 0x246112877e810b 0x25844de80af0ce9 0xa6401c8145154e)) (q (w 0xa5c0fa862e8073 0x22840e087848133 0x1fec03986e48137 0x24e049889680e7) (w 0x23615a808d1151 0x27e3f8804f0f89 0x2863e6804f1025 0x1b7a051c0c30f91))) (q (q (w 0x1f02053c6ef009e 0x132400f40a9801a 0x8540ca87d0815b 0x6e098801a815f) (w 0x9b400f8159129a 0x2f600f864b003e 0x4e1d580131205 0x70a057c0af0f99)) (q (w 0x2ac0358021085a 0x165c0c08097078a 0x11cc0ef831b080e 0x55c060406b8b52) (w 0x270412c81048183 0x31620380ed02a2 0x152064c0c1014d 0x23c37640558302))))) (q (q (q (q (w 0x8d417d832b145e 0x4bc03a877f0f7e 0x1ae00f831b00d6 0x2dc25585130e15) (w 0x26445481530312 0x2843bd808f856a 0x13c239806b0ffe 0x4ba035c5a9003e)) (q (w 0x1bf40b688a1010e 0x1ac3ee87710fc2 0x2f403284b5015e 0x962118024816f) (w 0x1fdc20387fb0bfe 0x132405b87d70f8e 0x114c1ab40b7803e 0x1dcc3bf876d05ea))) (q (q (w 0x2ec4b940bd80ca 0xad40a98235023e 0x55c05f827e8177 0x1fbc3df86ed0f5a) (w 0x32c00a80bb0866 0x36c18983250656 0x11c05e884505f6 0x7c0bf85a9080e)) (q (w 0x11c00d8074808f 0x304374401b803e 0x284032877b0176 0x6e057801b003e) (w 0x1943ba80bb00e5 0x6c023c01f00de 0xf6402686c08037 0x1f64132842b008a)))) (q (q (q (w 0x22402d899d02a6 0x18417a83391436 0x1f843708313087a 0x5fc15a80bb05f6) (w 0x1943b880b700fe 0x1f743ea801f0fae 0x1f4200dc0af0036 0x1db2022c215031e)) (q (w 0xedc1e280b31426 0x1dcc2d489f3018a 0x136022804700ca 0x254039c11f0075) (w 0x13600d804d016e 0x1f04044ca350191 0x1940388075085e 0x13400f804f00de))) (q (q (w 0xec3b84045808a 0x1f6400d811f00ca 0x2dc00f804500fe 0x924032806a8037) (w 0x11600d80af008e 0x1dbc05b87c900e5 0x1f42026c04500ca 0x1343e9800d085e)) (q (w 0x21b4229404d803e 0x10dc36b8ac714fa 0x9243b6877f0b22 0x23c02a847300ca) (w 0x92400f804f012a 0x150402684730b52 0x11e023801b008a 0x7c032808900e1)))))) (q (q (q (q (q (w 0x11c03780550f82 0x1142a0804d009e 0x4ba022c01b003e 0xec37087dd087a) (w 0x1f6408f80bb0fc2 0x1943b880b700fe 0x7c022801b0fae 0x6c03683828037)) (q (w 0x6c1f080d1003e 0x80c0ed403b803e 0xad43f780c30236 0x6c00f806d023e) (w 0x47403e40458076 0x175400d83e1008f 0x17c02c4045808a 0x7c00d8083008a))) (q (q (w 0x114054806d1022 0x7c00d80830292 0x7c1f08090809b 0x15c40d2812480ab) (w 0x19c06683c91366 0x1e1202fc25900c6 0x18e05980d50db6 0x1042b885831371)) (q (w 0x62455c81250092 0x20bc46282af0566 0x17c08280db01d2 0xefc1cb867480bf) (w 0x124020853b0676 0x82c55c8681067e 0x8c15782b31012 0x36c072882f118a)))) (q (q (q (w 0x29e402f81af020a 0x47c0a888190fde 0x18c403823507c2 0x1340328055015a) (w 0x114054806d0816 0x7c00d80830292 0x1de410189808047 0x15411a82b502a6)) (q (w 0x1b423a811f00ca 0x10600f80230036 0x16c36582ef1261 0x10b408281e303d2) (w 0x6ec031815101ca 0x17e4009803e808b 0x4e00f824900b2 0xf840328091003d))) (q (q (w 0x7c0368810807f 0x19401d80450026 0x11cc12485af0026 0x6042cb801f00da) (w 0x6c041840b0046 0x3402340138082 0x6c1f0801f0026 0x6c1f0801f007a)) (q (w 0x1adc0a781e28027 0x16a420181288047 0x2aa020c1830077 0x4340c9811303ce) (w 0x165c01081250792 0x8612484730302 0x24201fc03f0081 0x210c11c404180ca))))) (q (q (q (q (w 0x6ec40883a3004e 0x93c1268807023e 0x15a022c01f046a 0x11e2d180970aba) (w 0x1a4010805d0029 0x1b2c0e8843b0852 0x14c03180270db6 0x11c0dd8811008a)) (q (w 0x11cc40c85a301ca 0x116408f84750302 0x201c01f83e107a6 0x7c036848f0026) (w 0x51455384da8043 0xabc01a8287005a 0x46c003825f1012 0x76c126824f027e))) (q (q (w 0x4c11a8a79023e 0x5401980b8804f 0x1b2c034800f0876 0x16bc30488110022) (w 0x7c247801308b2 0x10a40a5803f0b46 0x3c01b83dc801f 0x29e401386db0852)) (q (w 0x8440c894d0fde 0x123c009806d100e 0xfc11a801f07a6 0x210c00c804a801f) (w 0xbbc05084c90746 0x5b401584890dfa 0x21411a824d049e 0x11cc00f848f0026)))) (q (q (q (w 0x10f405340118492 0xf4c00880158532 0x3c03a8597007e 0xf0c23b4011803e) (w 0x8d4447801900ee 0xac00f84c70026 0x6d401d87d28033 0xabc0db80190142)) (q (w 0x1e2400581f7055a 0x93c0038035028a 0x8d453c8075049a 0xf4c01f80850026) (w 0x1d400a801f091e 0x7c0078011013e 0x9340f9824e800f 0x7c21e8042801f))) (q (q (w 0x100c1e287048023 0x5400887d0802b 0x4c41780db01a6 0x1c01f82b5091e) (w 0x5fc00288108023 0x37406f88e9096a 0x1b4422844b04a6 0x4c00382b50022)) (q (w 0x1601f801f091e 0x1f12003c429006d 0x23437e808b06fa 0xc5c15e816302da) (w 0x264129815300c2 0x1f40518109056a 0x4c22c800d02fe 0x4600f8005091e))))))) (q (q (q (q (q (q (w 0x132400481b30125 0x47c095844b0ef2 0x2615a801f0026 0xad4004801d00c1) (w 0x34008807d0212 0x14247801308b2 0x123c0098001003e 0x7c020801f000a)) (q (w 0x123c00980050002 0x73c04d4005803e 0x194454c88a105b6 0xe740188a7f0692) (w 0x276408f83a308b6 0x5d42228449046a 0xe8c1ce88908013 0x27141df802906e6))) (q (q (w 0x2764004881b0e1e 0x47c4038821007a 0x7c0368235000a 0x50c0f186ca8013) (w 0x98c16b80db03e6 0x8d412782570b5e 0x1b62006c01f1142 0xc2403d4011805e)) (q (w 0x216c03484310102 0x10b4365842107be 0x7643f7817d0b2e 0x144c122801102e2) (w 0xab406382ab1482 0x93c450802b001a 0xc8418c81510406 0x201c410881900c6)))) (q (q (q (w 0x8d41e98005023e 0x102c009801f00da 0x282004c009042a 0x271445986bf000e) (w 0x294237856b00ee 0x10c1048035053a 0xac4ec87c907a6 0x1e411a824f1142)) (q (w 0x2400f800500de 0x2c05a80ce8023 0x93c450802b0022 0x1f2411a811f00f2) (w 0x2400f800500de 0x1c50480a08023 0x5140a380430d7e 0xa5c45081cf05b6))) (q (q (w 0x2403784c10022 0x1f42003c01f000a 0x24003801f0696 0x32003c01f0082) (w 0x85420581510406 0x2a6c44b844b031a 0xf40488063056a 0x1b400383d3000a)) (q (w 0x112c1704009803e 0x260328008801b 0x10c004843d0fa1 0x7c00480070176) (w 0x1f02003c01f0082 0x1304006400983ae 0x1f401e809101b2 0xc2d78009003e))))) (q (q (q (q (w 0x19400f8005000e 0xad400e87ae8013 0x1c00180090fa6 0x7c020801f000a) (w 0xa744c8848c8007 0xabc0e78665025a 0x51400580b505b6 0x47c03a843d014e)) (q (w 0x1ff411a89d91016 0x1ae445087850056 0xf840388005009e 0x27ca003c01f0006) (w 0x5a40768151070e 0x1e14059800700fe 0x1c41e284030d72 0x7c001804f07c2))) (q (q (w 0x9642bd80fa800f 0x1bb40a5810507f2 0x2ec1e2840300c6 0xc42280db07c2) (w 0x17b40e84009800e 0x291c179400b820a 0x964201800b00a2 0x19fc30c8415013a)) (q (w 0x10f421c86e50222 0x54c06d800f0012 0x8d415a80bb108a 0x1c002809507a6) (w 0x8a004c00307c2 0x16bc11b821f0166 0x51416d8039003e 0x10f407686d7158e)))) (q (q (q (w 0x47c04a80090efe 0x2600380030806 0x3c043842f0405 0xad405d884502a6) (w 0xc1f083d3046a 0x1dfc21787708017 0x1e00380090016 0x1c00f80010005)) (q (w 0x1ec4542800e8013 0x994135400b846a 0x3600183e10f7e 0x54c006801d0015) (w 0xad405d88450162 0x2400d8007046a 0x2e00183e1012a 0xab4125863b0049))) (q (q (w 0x101c07681510392 0x14005877f0ee2 0xc1f080090036 0x28d421b80a68017) (w 0x1f04038807500fe 0x1c00f804f0016 0x1e00183e10012 0x2004c4c1003d)) (q (w 0x243fd86e5087a 0x7c001800501a6 0x130400d4001800e 0xc1f0801f0002) (w 0x1400f8801000e 0x14003825b000e 0x19400f8003009e 0x2e)))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h20 h28 h32 h36 h44 h58 h59 h62 h64 h76 h79 h92 h100 h110 h111 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4155,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1143 21),Z2252,Z3307⟩,⟨(R u79 Z335 79),(R u21 Z1462 21),(R (R Z2567 u58 58) u178 178),Z3703⟩,⟨(R u92 (R u76 Z607 76) 92),Z1737,Z2790,Z3992⟩,⟨Z925,(R u37 Z1970 37),(R u121 Z2941 121),Z4064⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1197 32),(R u110 Z2356 110),Z3352⟩,⟨(R u1 Z411 1),Z1536,Z2626,Z3854⟩,⟨(R (R Z693 u46 46) u142 142),Z1785,Z2829,Z4010⟩,⟨(R u92 Z1017 92),Z2025,(R u121 Z3028 121),Z4096⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1274 121),(R u110 Z2379 110),Z3443⟩,⟨Z479,(R u79 Z1595 79),(R u36 Z2655 36),Z3909⟩,⟨Z777,(R u37 Z1874 37),Z2859,(R Z4028 u20 20)⟩,⟨(R u85 Z1065 85),(R u57 Z2080 57),(R u121 Z3138 121),Z4123⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 (R u1 Z1672 1) 37),Z2700,Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u57 Z2924 57),Z4046⟩,⟨(R u85 Z1105 85),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z4139 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4159 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1157 85),(R u76 Z2259 76),(R Z3316 u96 96)⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),Z2591,Z3757⟩,⟨(R (R Z640 u5 5) u15 15),Z1758,Z2795,Z3998⟩,⟨Z936,(R u101 Z1988 101),(R u121 Z2945 121),Z4084⟩⟩,⟨⟨(R u1 Z39 1),Z1215,(R u110 Z2362 110),Z3378⟩,⟨(R u1 Z421 1),Z1546,Z2641,Z3870⟩,⟨(R u110 Z707 110),Z1810,Z2838,(R Z4014 u62 62)⟩,⟨(R u92 Z1026 92),Z2031,(R u121 Z3039 121),(R Z4100 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2387,Z3470⟩,⟨(R u76 Z486 76),(R u79 Z1599 79),(R u36 Z2664 36),Z3915⟩,⟨(R (R Z799 u12 12) u15 15),(R u37 (R Z1888 u5 5) 37),(R (R Z2881 u64 64) u184 184),(R (R Z4032 u20 20) u62 62)⟩,⟨(R u85 Z1073 85),(R u121 Z2100 121),(R u110 Z3187 110),Z4127⟩⟩,⟨⟨(R u76 Z184 76),(R u92 Z1372 92),(R u110 Z2477 110),Z3546⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2720 21) 37),Z3957⟩,⟨(R u85 (R u65 Z873 65) 85),(R u110 (R u101 Z1933 101) 110),(R u57 Z2928 57),Z4051⟩,⟨(R u85 Z1109 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3260 u111 111),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4163 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1168 85),(R Z2270 u100 100),Z3321⟩,⟨Z400,Z1500,Z2604,Z3813⟩,⟨(R u79 Z648 79),(R Z1762 u100 100),Z2803,Z4002⟩,⟨(R Z959 u20 20),(R Z2009 u111 111),(R u121 Z2977 121),Z4088⟩⟩,⟨⟨(R u65 Z62 65),Z1227,(R u110 Z2368 110),Z3418⟩,⟨Z455,(R u32 Z1557 32),Z2645,Z3899⟩,⟨(R u79 Z756 79),(R u36 Z1819 36),Z2842,(R Z4018 u20 20)⟩,⟨Z1038,Z2051,Z3099,Z4115⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2399,Z3491⟩,⟨(R u76 Z496 76),(R u32 Z1614 32),Z2678,Z3942⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1892 101),Z2889,Z4037⟩,⟨(R u21 Z1078 21),Z2112,(R u110 Z3204 110),(R Z4131 u62 62)⟩⟩,⟨⟨Z284,(R u92 (R u76 Z1428 76) 92),Z2511,Z3644⟩,⟨(R u76 Z548 76),(R u36 Z1723 36),(R u101 (R u85 Z2746 85) 101),(R Z3981 u20 20)⟩,⟨Z901,(R u101 Z1937 101),(R u121 Z2932 121),Z4056⟩,⟨Z1128,Z2204,Z3291,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4167 u62 62),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,(R u37 Z2291 37),Z3326⟩,⟨Z404,(R u32 Z1512 32),(R (R Z2616 u59 59) u179 179),Z3821⟩,⟨Z672,(R u36 Z1773 36),Z2813,Z4006⟩,⟨Z980,(R u36 Z2018 36),(R u121 Z2981 121),Z4092⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),(R u110 Z2372 110),Z3425⟩,⟨Z469,Z1566,Z2649,Z3904⟩,⟨(R (R u79 Z773 79) u111 111),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2852,(R Z4024 u20 20)⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u57 Z3124 57),Z4119⟩⟩,⟨⟨Z139,Z1352,Z2435,Z3505⟩,⟨(R u76 Z501 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2696 u100 100),Z3947⟩,⟨(R u76 Z821 76),(R u101 Z1898 101),Z2909,Z4042⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227,Z4135⟩⟩,⟨⟨Z291,(R u92 (R u76 Z1440 76) 92),Z2557,Z3665⟩,⟨(R u79 Z557 79),(R u36 Z1728 36),(R Z2774 u62 62),Z3985⟩,⟨Z920,(R u37 Z1959 37),(R u121 Z2937 121),Z4060⟩,⟨(R u21 Z1133 21),(R Z2219 u111 111),Z3298,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4156,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),(R u76 Z2253 76),(R Z3313 u96 96)⟩,⟨(R u79 Z343 79),(R Z1470 u157 157),Z2588,Z3752⟩,⟨(R u92 (R u76 Z610 76) 92),Z1755,Z2791,Z3995⟩,⟨Z927,(R u37 Z1972 37),(R u121 Z2942 121),Z4081⟩⟩,⟨⟨Z35,(R u32 Z1202 32),(R u110 Z2358 110),Z3353⟩,⟨(R u1 Z414 1),Z1543,Z2630,Z3865⟩,⟨(R (R Z695 u46 46) u142 142),Z1791,Z2830,Z4011⟩,⟨(R u92 Z1020 92),(R u36 Z2028 36),(R u121 Z3036 121),Z4097⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),(R u110 Z2380 110),Z3445⟩,⟨(R Z480 u12 12),(R u79 Z1596 79),Z2658,Z3910⟩,⟨(R u32 Z791 32),(R u37 Z1875 37),Z2862,(R Z4029 u20 20)⟩,⟨(R u85 Z1066 85),Z2086,(R u121 Z3143 121),Z4124⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3522⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2710 21) 37),Z3953⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1908 37),(R u57 Z2925 57),Z4047⟩,⟨(R u85 Z1106 85),Z2183,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4160,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1158 85),(R u76 Z2262 76),Z3317⟩,⟨Z370,(R u85 Z1490 85),Z2592,Z3773⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1759 u100 100),Z2796,Z3999⟩,⟨Z954,(R u101 Z1996 101),(R u121 Z2973 121),Z4085⟩⟩,⟨⟨(R u1 Z43 1),Z1218,(R u110 Z2365 110),Z3412⟩,⟨(R u65 Z446 65),(R Z1547 u96 96),Z2642,Z3871⟩,⟨(R u110 Z715 110),Z1811,Z2839,Z4015⟩,⟨(R u92 Z1030 92),Z2045,(R u121 Z3040 121),Z4101⟩⟩,⟨⟨(R u65 Z116 65),Z1305,Z2388,Z3471⟩,⟨(R u76 Z488 76),(R Z1601 u96 96),Z2674,(R Z3916 u62 62)⟩,⟨(R u79 (R u76 Z804 76) 79),(R u101 Z1889 101),(R (R Z2884 u64 64) u184 184),(R Z4033 u20 20)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),(R u110 Z3196 110),Z4128⟩⟩,⟨⟨Z261,(R u92 Z1376 92),(R Z2486 u111 111),Z3547⟩,⟨(R u79 (R u76 Z544 76) 79),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2736 85) 101),Z3958⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4052⟩,⟨(R u85 Z1110 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3261 u111 111),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4164,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1169 85),Z2276,Z3322⟩,⟨Z401,(R u32 Z1501 32),Z2610,Z3816⟩,⟨Z650,Z1765,Z2806,Z4003⟩,⟨Z969,Z2011,(R u121 Z2978 121),Z4089⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R u110 Z2369 110),Z3420⟩,⟨Z459,(R u32 Z1558 32),Z2646,(R Z3900 u20 20)⟩,⟨(R u79 Z764 79),(R u36 Z1821 36),Z2849,(R Z4020 u20 20)⟩,⟨(R u21 Z1044 21),Z2053,Z3105,Z4116⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3495⟩,⟨(R u76 Z497 76),(R u32 Z1620 32),Z2680,(R Z3943 u20 20)⟩,⟨(R u79 Z812 79),(R u101 Z1894 101),Z2906,Z4039⟩,⟨(R u21 Z1079 21),Z2117,Z3206,Z4132⟩⟩,⟨⟨Z287,(R u92 (R u76 Z1430 76) 92),(R u121 Z2516 121),Z3651⟩,⟨(R u79 Z550 79),(R u36 Z1724 36),Z2753,(R Z3982 u20 20)⟩,⟨Z903,(R u101 Z1938 101),(R u121 Z2933 121),Z4057⟩,⟨Z1129,Z2211,Z3292,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R u110 (R u101 Z2310 101) 110),Z3327⟩,⟨Z405,(R u32 Z1514 32),(R (R Z2618 u59 59) u179 179),Z3823⟩,⟨Z682,(R u36 Z1774 36),Z2814,Z4007⟩,⟨Z983,Z2019,(R u121 Z2982 121),Z4093⟩⟩,⟨⟨Z87,(R u57 Z1251 57),(R u110 Z2373 110),Z3427⟩,⟨Z476,Z1571,(R u36 Z2650 36),Z3905⟩,⟨(R (R u79 Z774 79) u111 111),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2855,(R Z4025 u20 20)⟩,⟨(R u85 Z1061 85),(R u57 Z2070 57),(R Z3129 u62 62),Z4120⟩⟩,⟨⟨Z141,Z1353,Z2444,Z3506⟩,⟨Z512,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2697 u100 100),Z3948⟩,⟨Z830,(R u101 Z1901 101),Z2910,Z4043⟩,⟨(R u21 Z1085 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3231,Z4136⟩⟩,⟨⟨(R Z298 u69 69),(R (R u92 Z1442 92) u96 96),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨(R u92 (R u76 Z597 76) 92),Z1729,(R Z2775 u62 62),Z3986⟩,⟨Z921,(R u37 Z1960 37),(R u121 Z2938 121),Z4061⟩,⟨(R u21 Z1140 21),Z2220,Z3301,(R Z4152 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4157,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1154 u151 151),Z2255,(R Z3314 u96 96)⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),Z2589,Z3755⟩,⟨(R u76 Z613 76),Z1756,Z2792,Z3996⟩,⟨Z928,(R u101 Z1985 101),(R u121 Z2943 121),Z4082⟩⟩,⟨⟨(R u1 Z37 1),(R Z1205 u20 20),(R u110 Z2359 110),Z3359⟩,⟨(R u1 Z415 1),Z1544,Z2636,Z3866⟩,⟨(R u110 Z704 110),Z1808,Z2832,Z4012⟩,⟨(R u92 Z1023 92),(R u36 Z2029 36),(R u121 Z3037 121),Z4098⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1280 121),Z2383,Z3446⟩,⟨(R Z481 u12 12),Z1597,(R u36 Z2659 36),Z3913⟩,⟨(R u32 Z793 32),(R u37 Z1879 37),Z2869,(R Z4030 u20 20)⟩,⟨(R u85 Z1068 85),(R u121 Z2093 121),(R u121 Z3144 121),Z4125⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u110 Z2473 110),Z3524⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2716 21) 37),Z3954⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),(R u57 Z2926 57),(R Z4048 u62 62)⟩,⟨(R u85 Z1107 85),Z2188,(R Z3258 u111 111),Z4141⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4161,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1159 85),(R u76 Z2265 76),Z3318⟩,⟨Z392,(R u85 Z1493 85),Z2593,Z3774⟩,⟨(R u79 Z645 79),(R Z1760 u100 100),Z2797,Z4000⟩,⟨Z956,(R u101 Z1997 101),(R u121 Z2974 121),Z4086⟩⟩,⟨⟨(R u1 Z44 1),Z1220,(R u110 Z2366 110),Z3415⟩,⟨(R u65 Z449 65),Z1553,Z2643,Z3872⟩,⟨(R u110 Z717 110),(R Z1813 u100 100),Z2840,Z4016⟩,⟨(R u92 Z1033 92),Z2046,(R u121 Z3041 121),Z4102⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2390,Z3488⟩,⟨(R u76 Z489 76),(R u32 Z1608 32),Z2675,Z3917⟩,⟨(R u79 Z805 79),(R u101 Z1890 101),(R (R Z2885 u64 64) u184 184),Z4034⟩,⟨Z1076,(R u121 Z2106 121),(R u110 Z3198 110),Z4129⟩⟩,⟨⟨(R Z268 u5 5),Z1393,Z2488,Z3613⟩,⟨(R u79 (R u76 Z545 76) 79),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2742 85) 101),(R Z3959 u62 62)⟩,⟨Z883,(R u101 Z1935 101),(R u121 Z2930 121),Z4054⟩,⟨(R u85 Z1111 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3262 u111 111),Z4145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4165 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),(R u37 Z2287 37),Z3323⟩,⟨Z402,(R u32 Z1503 32),Z2613,Z3817⟩,⟨(R Z669 u69 69),(R u36 Z1770 36),Z2811,Z4004⟩,⟨Z971,(R u36 Z2016 36),(R u121 Z2979 121),Z4090⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1239 57),(R u110 Z2370 110),Z3422⟩,⟨Z465,(R u32 Z1560 32),Z2647,Z3901⟩,⟨(R u79 Z767 79),(R u36 Z1824 36),Z2850,(R Z4021 u20 20)⟩,⟨(R u21 Z1053 21),(R Z2058 u100 100),(R u57 Z3117 57),Z4117⟩⟩,⟨⟨(R u65 Z129 65),Z1339,(R Z2406 u15 15),Z3500⟩,⟨(R u76 Z498 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2684,Z3944⟩,⟨(R u76 Z814 76),(R u101 Z1895 101),Z2907,Z4040⟩,⟨(R u21 Z1080 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3211,Z4133⟩⟩,⟨⟨Z288,(R u92 (R u76 Z1434 76) 92),Z2541,Z3661⟩,⟨(R u79 Z551 79),(R u36 Z1726 36),Z2765,Z3983⟩,⟨(R Z904 u20 20),(R u110 (R u101 Z1939 101) 110),(R u121 Z2935 121),Z4058⟩,⟨(R u21 Z1130 21),(R Z2217 u111 111),Z3293,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),(R u110 (R u101 Z2311 101) 110),Z3328⟩,⟨Z406,Z1532,(R (R Z2619 u59 59) u179 179),Z3824⟩,⟨Z683,(R u36 Z1775 36),Z2815,Z4008⟩,⟨Z988,(R u36 Z2022 36),(R u121 Z3026 121),Z4094⟩⟩,⟨⟨Z88,(R u121 Z1268 121),(R u110 Z2374 110),Z3428⟩,⟨Z477,(R u79 Z1591 79),Z2652,Z3907⟩,⟨(R (R u79 Z775 79) u111 111),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2856,(R Z4026 u20 20)⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),(R u121 Z3132 121),Z4121⟩⟩,⟨⟨(R u36 Z148 36),Z1355,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3517⟩,⟨Z528,Z1659,(R Z2698 u100 100),Z3950⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z2911,Z4044⟩,⟨(R u85 Z1103 85),(R u110 Z2154 110),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4137⟩⟩,⟨⟨(R u79 Z331 79),Z1447,(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R u92 (R u76 Z601 76) 92),Z1730,(R Z2777 u62 62),Z3989⟩,⟨Z922,(R u37 Z1961 37),(R u121 Z2939 121),Z4062⟩,⟨(R u21 Z1141 21),(R Z2221 u111 111),Z3302,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4158 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1156 85),(R u76 Z2256 76),(R Z3315 u96 96)⟩,⟨(R u79 Z346 79),(R u85 Z1484 85),Z2590,Z3756⟩,⟨Z618,Z1757,Z2794,Z3997⟩,⟨Z930,(R u101 Z1987 101),(R u121 Z2944 121),Z4083⟩⟩,⟨⟨(R u1 Z38 1),Z1214,(R u110 Z2361 110),Z3372⟩,⟨(R u1 Z417 1),Z1545,Z2639,Z3868⟩,⟨(R u110 Z706 110),Z1809,Z2837,(R Z4013 u62 62)⟩,⟨(R u92 Z1024 92),(R u36 Z2030 36),(R u121 Z3038 121),(R Z4099 u62 62)⟩⟩,⟨⟨(R u1 Z103 1),Z1282,Z2385,Z3469⟩,⟨(R Z483 u12 12),(R u79 Z1598 79),(R u36 Z2661 36),Z3914⟩,⟨(R u32 Z797 32),(R u37 Z1882 37),(R (R Z2880 u64 64) u184 184),(R Z4031 u20 20)⟩,⟨(R u85 Z1069 85),(R u121 Z2096 121),(R u121 Z3150 121),Z4126⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u110 Z2474 110),Z3525⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2719 21) 37),Z3956⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1931 u46 46) u166 166),(R u57 Z2927 57),Z4049⟩,⟨(R u85 Z1108 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4162,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u76 Z2268 76),Z3319⟩,⟨Z395,Z1496,Z2594,Z3810⟩,⟨(R u79 Z647 79),(R Z1761 u100 100),Z2798,Z4001⟩,⟨(R Z957 u20 20),(R u101 Z2000 101),(R u121 Z2975 121),Z4087⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u110 Z2367 110),Z3417⟩,⟨(R u65 Z450 65),(R u32 Z1554 32),Z2644,Z3896⟩,⟨Z718,(R Z1814 u100 100),Z2841,(R Z4017 u20 20)⟩,⟨(R u92 Z1035 92),Z2047,Z3052,Z4114⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2394,Z3489⟩,⟨Z491,(R u32 Z1609 32),Z2677,Z3941⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 Z1891 101),Z2887,Z4036⟩,⟨(R u21 Z1077 21),(R u121 Z2109 121),(R u110 Z3200 110),Z4130⟩⟩,⟨⟨(R Z270 u5 5),(R u92 (R u76 Z1423 76) 92),(R u57 Z2490 57),Z3632⟩,⟨(R u76 Z547 76),Z1712,(R u101 (R u85 Z2745 85) 101),Z3960⟩,⟨Z900,(R u110 (R u101 Z1936 101) 110),(R u121 Z2931 121),Z4055⟩,⟨(R u85 Z1112 85),Z2198,(R Z3263 u111 111),(R Z4146 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4166,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1171 85),(R u37 Z2290 37),Z3325⟩,⟨Z403,(R u32 Z1511 32),(R (R Z2615 u59 59) u179 179),Z3820⟩,⟨Z671,(R u36 Z1771 36),Z2812,Z4005⟩,⟨Z972,(R u36 Z2017 36),(R u121 Z2980 121),Z4091⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R u110 Z2371 110),Z3424⟩,⟨Z466,(R u32 Z1562 32),Z2648,Z3902⟩,⟨(R (R u79 Z772 79) u111 111),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2851,(R Z4023 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2064,(R u57 Z3118 57),Z4118⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R Z2408 u15 15),Z3501⟩,⟨(R u76 Z500 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2686,Z3945⟩,⟨(R u76 Z816 76),(R u101 Z1896 101),Z2908,Z4041⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3225,Z4134⟩⟩,⟨⟨Z290,(R u92 (R u76 Z1436 76) 92),Z2551,Z3663⟩,⟨(R u79 Z556 79),(R u36 Z1727 36),Z2766,Z3984⟩,⟨(R Z906 u20 20),Z1958,(R u121 Z2936 121),Z4059⟩,⟨(R u21 Z1131 21),(R Z2218 u111 111),Z3296,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1196 32),(R u101 Z2320 101),Z3351⟩,⟨(R u1 Z408 1),Z1533,Z2625,Z3825⟩,⟨(R Z692 u142 142),Z1782,Z2824,Z4009⟩,⟨Z1016,(R u36 Z2023 36),(R u121 Z3027 121),Z4095⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1271 121),(R u110 Z2375 110),Z3430⟩,⟨Z478,Z1592,(R u36 Z2653 36),Z3908⟩,⟨(R (R u79 Z776 79) u111 111),(R u37 Z1873 37),Z2858,(R Z4027 u20 20)⟩,⟨(R u85 Z1064 85),(R u57 Z2076 57),(R u121 Z3137 121),(R Z4122 u62 62)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1358,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3519⟩,⟨Z532,(R u37 (R u1 Z1666 1) 37),(R Z2699 u100 100),Z3951⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u57 Z2923 57),Z4045⟩,⟨(R u85 Z1104 85),Z2167,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4138⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1456 21),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R u76 Z606 76),Z1732,(R Z2778 u62 62),Z3991⟩,⟨Z924,(R u37 Z1969 37),(R u121 Z2940 121),(R Z4063 u62 62)⟩,⟨(R u21 Z1142 21),(R Z2222 u111 111),Z3304,Z4154⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
