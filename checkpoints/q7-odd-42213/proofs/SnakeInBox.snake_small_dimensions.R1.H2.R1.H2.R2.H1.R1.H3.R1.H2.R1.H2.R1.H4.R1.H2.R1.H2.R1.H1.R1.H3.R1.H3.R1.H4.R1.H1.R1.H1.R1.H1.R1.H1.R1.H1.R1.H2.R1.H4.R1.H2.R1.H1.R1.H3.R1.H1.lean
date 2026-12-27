import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2743026 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302156388) (lf 57349) (lf 57349)) (lf 8560118009301034123428) (lf 7315497029) (lf 1925347)) (node (node (lf 79174032212100) (lf 136353804124246) (lf 79174032212100) (lf 79174032212100)) (lf 11215841098488869093392) (lf 1728659) (lf 132506789224625)) (node (lf 188435) (lf 16711622825) (lf 123709890977949) (lf 140204511707326)) (node (lf 319523) (lf 104466222612640) (lf 106993846205060452603936802) (lf 3293533))) (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 1925293) (lf 7449747535) (lf 139104396091597)) (node (node (lf 918828892453707908) (lf 138553766936676) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855234388183685070992) (lf 1761367) (lf 2056371)) (node (lf 2147663892) (lf 1548349) (lf 69825498701915) (lf 3277077)) (node (lf 88255274378863047984037892) (lf 6778560517) (lf 130307766132901) (lf 3252619))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 16040714383) (lf 69826438291535)) (node (node (lf 7674638256168252850312) (lf 136355548954736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988906012692) (lf 999917878962077846) (lf 8523833403)) (node (lf 86322065875085) (lf 12685058221) (lf 140202833862875) (lf 3211569)) (node (lf 1368103) (lf 118211393151111) (lf 60480052314150) (lf 131951059927056))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 123709085573265) (lf 9372026984762365821102)) (node (lf 1946329107) (lf 12013854871) (lf 16846151899) (lf 139104127525053)) (node (lf 270365) (lf 1564847) (lf 53332622934048) (lf 3162439)) (node (lf 1384489) (lf 12175328519692063703106) (lf 136905372803301) (lf 131951865233436)))) (node (node (node (node (lf 1204357) (lf 1335403) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 15906513101) (lf 62129722662989)) (node (node (lf 9887797121271134789636) (lf 126458870415456) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702673) (lf 14832836819) (lf 1085498367919390896)) (node (lf 5838659591) (lf 4228341811) (lf 16980386013) (lf 3162371)) (node (lf 1368227) (lf 1597507) (lf 59930162520101) (lf 3309923))) (node (node (node (lf 4630814725) (lf 11275165736) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 7449862223) (lf 139104127590573)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 11289668610479358230546) (lf 51682885648454) (lf 137454121795762)) (node (lf 6107144219) (lf 33538661785629) (lf 6510338135) (lf 3326245)) (node (lf 125905692598437) (lf 15369543813) (lf 1062977070778040484) (lf 9663963152))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 62128917192783) (lf 110621361574202983892762670)) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (lf 99517816152213) (lf 136904298930391) (lf 17114816731)) (node (lf 8117414157133615939732) (lf 16980091053) (lf 140202699612375) (lf 3227955)) (node (lf 10846892702916925472774) (lf 1035941177349128326) (lf 131407143297191) (lf 10469269532))) (node (node (node (lf 2751537159) (lf 16643981379) (lf 2751537159) (lf 2751537159)) (lf 11745419407) (lf 132505178579089) (lf 62129856946225)) (node (lf 3557007381) (lf 101167016493206) (lf 1810525) (lf 1139548160517701820)) (node (lf 6509830161) (lf 17114325167) (lf 123710025179345) (lf 3162443)) (node (lf 26940786647049) (lf 1925325) (lf 1117024664621465828) (lf 11274616867)))) (node (node (node (node (lf 1335431) (lf 16644333688) (lf 1335431) (lf 1335431)) (lf 385059) (lf 13758931085) (lf 62129722466349)) (node (node (lf 112710479126669) (lf 136354475212896) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 14832836757) (lf 1007699)) (node (lf 14429642887) (lf 12685107379) (lf 139103322218653) (lf 3252619)) (node (lf 29140078370853) (lf 811075) (lf 55531914428452) (lf 3309933))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 3288703013) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 16107044971) (lf 1187857) (lf 1187857)) (lf 1532083) (lf 119311441748119) (lf 16712007864)) (node (lf 102265051635858) (lf 11658617006051033448476) (lf 69825364451415) (lf 3326247)) (node (lf 125906229502117) (lf 6912860231) (lf 1892455) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 15033172035) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 62128917192781) (lf 140203907735759)) (node (lf 10134659219) (lf 103915996881045) (lf 6376104027) (lf 2072701)) (node (lf 6375612443) (lf 139100905971869) (lf 1144036915530088654) (lf 3277117)) (node (lf 11342766215) (lf 5436399625) (lf 1071984270166769830) (lf 10469531676))) (node (node (node (lf 73733) (lf 17046683715) (lf 73733) (lf 73733)) (lf 16040452239) (lf 1080987069898670224) (lf 62129789829168)) (node (lf 10537312403) (lf 12416622761) (lf 68725987057741) (lf 69827176546398)) (node (lf 6509830161) (lf 12819308721) (lf 1013431976714764496) (lf 3293515)) (node (lf 26391030824968) (lf 1794243) (lf 1117024664621449384) (lf 1597475)))) (node (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 110016824881924623630434348)) (node (node (lf 112711552835717) (lf 15301697636) (lf 112711552835717) (lf 112711552835717)) (lf 11879653521) (lf 120960776290452) (lf 679987)) (node (lf 2214780937) (lf 16845889723) (lf 139103053652125) (lf 3350935)) (node (lf 55528088969221) (lf 1859779) (lf 128108474425509) (lf 3244399))) (node (node (node (lf 11074183301) (lf 117659824472116) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 16040714439) (lf 62129856897103)) (node (node (lf 6493974569610265067656) (lf 16912449643) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661834773) (lf 122609976533143) (lf 8523849851)) (node (lf 33537319477269) (lf 16980091067) (lf 6376054863) (lf 3260715)) (node (lf 8412526040113757855906) (lf 56630687948871) (lf 60480052543558) (lf 125353990062096))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 7583965201) (lf 140203773452463)) (node (lf 10403111059) (lf 846776247694688404) (lf 4501428942933745877018) (lf 68727664902204)) (node (lf 6375858199) (lf 8523341883) (lf 53332689952801) (lf 3178821)) (node (lf 15503581351) (lf 5369282568) (lf 128108608659625) (lf 125354795368476))) (node (node (node (lf 2751602697) (lf 126458199326806) (lf 2751602697) (lf 2751602697)) (lf 62125695688745) (lf 5839151123) (lf 132507192107241)) (node (lf 12147990677) (lf 16711622825) (lf 12839366271999406604316) (lf 140204578824415)) (node (lf 15100813457) (lf 12685025441) (lf 1013431976446263456) (lf 3162451)) (node (lf 128104984289445) (lf 5436448837) (lf 876643) (lf 14362632278))))) (node (node (node (node (node (lf 548871) (lf 15435874339) (lf 548871) (lf 548871)) (lf 8560081976655523119240) (lf 7315628109) (lf 2056427)) (node (node (lf 92368171745412) (lf 138552827412566) (lf 92368171745412) (lf 92368171745412)) (lf 11216124826914795126800) (lf 14698602707) (lf 1085498367919587536)) (node (lf 5838659603) (lf 1531963) (lf 16980353243) (lf 140204511576254)) (node (lf 417827) (lf 104466222547104) (lf 15504023779) (lf 3342685))) (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (lf 1433763) (lf 6375989319) (lf 139104396091565)) (node (node (lf 1171471) (lf 139653278580836) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 52232641470535) (lf 1859795)) (node (lf 1476558856) (lf 33539064504349) (lf 6510338139) (lf 3178789)) (node (lf 88255274414894044026257412) (lf 11953940561512599404548) (lf 128108474179749) (lf 3187075))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 1712209) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 138554572243056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 29140413874196) (lf 999917328870719638) (lf 17114833147)) (node (lf 103914386137229) (lf 12685058205) (lf 123710025162959) (lf 3244337)) (node (lf 25841275035655) (lf 127007486173319) (lf 131407277777095) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 1925315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702671) (lf 132505178595473) (lf 9372022478413690945710)) (node (lf 3556941843) (lf 12819161239) (lf 14967070875) (lf 139105000063196)) (node (lf 6509830173) (lf 2089151) (lf 53332622835744) (lf 3211591)) (node (lf 26940786663461) (lf 1695949) (lf 132506789388457) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 1925283) (lf 1335429) (lf 1335429)) (lf 368675) (lf 14027432077) (lf 62129722662957)) (node (node (lf 86321394720901) (lf 15033262176) (lf 86321394720901) (lf 86321394720901)) (lf 16174686383) (lf 14564352149) (lf 1085498367650955440)) (node (lf 5838659603) (lf 8254906427) (lf 15101304989) (lf 3187075)) (node (lf 1466531) (lf 565315) (lf 59930162274341) (lf 3342691))) (node (node (node (lf 9463472261) (lf 15771959336) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 7449731087) (lf 130307497500845)) (node (node (lf 113811198713999) (lf 136354877866086) (lf 113811198713999) (lf 113811198713999)) (lf 1482931) (lf 51682885648406) (lf 2039929)) (node (lf 102814874558611) (lf 68723570810925) (lf 69825498701903) (lf 3211559)) (node (lf 99517145063557) (lf 1026932878448541828) (lf 1044961022799544484) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 53331750412305) (lf 140203907735783)) (node (node (lf 3422724115) (lf 139654889193596) (lf 3422724115) (lf 3422724115)) (lf 103916265447589) (lf 16711950553) (lf 17114816699)) (node (lf 8117414157133615939724) (lf 16980091037) (lf 140202699579599) (lf 3277107)) (node (lf 10847144907794593103878) (lf 1035945575395639430) (lf 1071984270166999238) (lf 10940022812))) (node (node (node (lf 73735) (lf 16644595832) (lf 73735) (lf 73735)) (lf 16040452263) (lf 132506252353681) (lf 62129856716849)) (node (lf 3556941829) (lf 104465954029718) (lf 68725987057755) (lf 139104060407996)) (node (lf 2214830097) (lf 12819341497) (lf 123710025179297) (lf 3195211)) (node (lf 26391030841380) (lf 1695939) (lf 1080992019110461608) (lf 11275624488)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (lf 483375) (lf 15906611405) (lf 68726792429645)) (node (node (lf 112711552868493) (lf 138553498501216) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833321) (lf 14564237461) (lf 1007667)) (node (lf 117657878806662) (lf 12685107355) (lf 16980353229) (lf 3260675)) (node (lf 55528357437477) (lf 1614019) (lf 486444291670442020) (lf 3342701))) (node (node (node (lf 10000375941) (lf 139649252048936) (lf 10000375941) (lf 10000375941)) (lf 4094042157) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 44531361898505) (lf 16108052592) (lf 44531361898505) (lf 44531361898505)) (lf 1466515) (lf 122610110881943) (lf 16711876792)) (node (lf 119859250954395) (lf 11658900734477227884572) (lf 6376087639) (lf 3162411)) (node (lf 125905692565637) (lf 6912925767) (lf 61029808365639) (lf 13087408144))) (node (node (node (lf 11208302727) (lf 15033983072) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 53331750395921) (lf 140203907735727)) (node (lf 10403094675) (lf 846777897163571364) (lf 6241869907) (lf 68727732019293)) (node (lf 4228128791) (lf 139100905906333) (lf 1843297) (lf 3309885)) (node (lf 15503532199) (lf 5436383241) (lf 1071983720075411622) (lf 13087506460))) (node (node (node (lf 2751537157) (lf 17047249022) (lf 2751537157) (lf 2751537157)) (lf 8781505959783715618958) (lf 1080987069898653840) (lf 508967238280806448)) (node (lf 12147925139) (lf 16711622837) (lf 53332555702301) (lf 69827176546366)) (node (lf 10805813393) (lf 12819243169) (lf 8302034753247350751392) (lf 3342667)) (node (lf 97318121824421) (lf 1925339) (lf 1925227) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 1695823) (lf 139104396091621)) (node (node (lf 112711552966797) (lf 15772450916) (lf 112711552966797) (lf 112711552966797)) (lf 16174686377) (lf 118761350267028) (lf 67076786634802)) (node (lf 2214764553) (lf 12550824091) (lf 9298167940976811278492) (lf 3260685)) (node (lf 55528894341157) (lf 1613893) (lf 130307497681093) (lf 3285391))) (node (node (node (lf 13221666949) (lf 123157382692916) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 13893165199) (lf 62129856897071)) (node (node (lf 7674566190327676371080) (lf 16913358972) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 29140480991253) (lf 999917878962176198) (lf 8389615707)) (node (lf 51131384602653) (lf 103916399665309) (lf 8523604055) (lf 3309867)) (node (lf 8412490009117514285188) (lf 56630687883271) (lf 60480052543526) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 15436636262) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 62128917192721) (lf 131407143362735)) (node (lf 12013723795) (lf 846777897163456660) (lf 14967087323) (lf 68727664771132)) (node (lf 423355958903881742) (lf 8523341871) (lf 53332555735073) (lf 3227973)) (node (lf 127005338427527) (lf 5369266184) (lf 136905372803303) (lf 126454307012636))) (node (node (node (lf 335881) (lf 14362173526) (lf 335881) (lf 335881)) (lf 26941055115281) (lf 12470404365078690807826) (lf 132507192107185)) (node (lf 12147925125) (lf 12416622761) (lf 12839492372788972978204) (lf 140204578824383)) (node (lf 123156108116112) (lf 12416589985) (lf 1013430876934635680) (lf 3277139)) (node (lf 101716168319113) (lf 6241787981) (lf 1007723) (lf 15033172003))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15436374118) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 14027432133) (lf 1941613)) (node (node (lf 92368641532038) (lf 139652339056726) (lf 92368641532038) (lf 92368641532038)) (lf 11879702697) (lf 14430134419) (lf 1085498367919587504)) (node (lf 188423) (lf 4228358203) (lf 14832853149) (lf 140203706269886)) (node (lf 811043) (lf 104465954111648) (lf 8634112179769926238370) (lf 3318163))) (node (node (node (lf 2483200005) (lf 125355600674856) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 7449731143) (lf 132507057627309)) (node (node (lf 5301739535) (lf 15435915366) (lf 5301739535) (lf 5301739535)) (lf 3959857203) (lf 52232641470487) (lf 1859763)) (node (lf 2147663880) (lf 68723570860085) (lf 53332690001999) (lf 3227941)) (node (lf 99517413531813) (lf 15369609413) (lf 130307497435301) (lf 3219847))) (node (node (node (lf 4764803079) (lf 131953475846196) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 6510223439) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 32988905898004) (lf 15101272279) (lf 16980599003)) (node (lf 6936696433977169445004) (lf 16980091061) (lf 140202833862871) (lf 3260721)) (node (lf 56628003282983) (lf 127008023044231) (lf 131407277777063) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 16107044931) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 132506252353741) (lf 1974385)) (node (lf 29139004465171) (lf 104465954128038) (lf 16846119067) (lf 139105000063164)) (node (lf 270353) (lf 17114325167) (lf 53332488618016) (lf 3227975)) (node (lf 22542605918217) (lf 1679555) (lf 136904835899561) (lf 138548935098396)))) (node (node (node (node (lf 1597573) (lf 16107044899) (lf 1597573) (lf 1597573)) (lf 483373) (lf 14832738501) (lf 68727060930637)) (node (node (lf 112709673787525) (lf 15772418144) (lf 112709673787525) (lf 112709673787525)) (lf 132503030849681) (lf 14161584277) (lf 1085497268139327664)) (node (lf 5838659591) (lf 4501284810151336230938) (lf 139103322218701) (lf 3195139)) (node (lf 1859747) (lf 581699) (lf 59380406698052) (lf 3178861))) (node (node (node (lf 10000343173) (lf 131952670539816) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430754) (lf 4058707078566841466894) (lf 9298240007368016167084)) (node (node (lf 113261375783055) (lf 138553901154406) (lf 113261375783055) (lf 113261375783055)) (lf 12550840499) (lf 47834259308566) (lf 136904835801273)) (node (lf 120407060603027) (lf 68723570810909) (lf 6510338127) (lf 3227943)) (node (lf 125906229469349) (lf 1630279) (lf 1062975421309026468) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 6510223437) (lf 132507192058063)) (node (lf 5570207763) (lf 103916265447573) (lf 136354476007638) (lf 16846119099)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 1008928926708973774) (lf 3309875)) (node (lf 11745435815) (lf 5436399685) (lf 1071984270166999206) (lf 92369446043676))) (node (node (node (lf 2751537159) (lf 16912449603) (lf 2751537159) (lf 2751537159)) (lf 12819226767) (lf 1080987069898670284) (lf 62129722499121)) (node (lf 29139004465157) (lf 104465551376534) (lf 53332555816989) (lf 2089087)) (node (lf 6509830173) (lf 12819341489) (lf 123709890961617) (lf 3244363)) (node (lf 22542538801160) (lf 1794255) (lf 1117020816129425576) (lf 12080021539)))) (node (node (node (node (lf 1335443) (lf 16912769148) (lf 1335443) (lf 1335443)) (lf 876591) (lf 14832738445) (lf 68726792429613)) (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 11879686289) (lf 14832672917) (lf 811091)) (node (lf 2214780949) (lf 16845873339) (lf 14832738461) (lf 3293443)) (node (lf 29139809902597) (lf 1630403) (lf 59380406452260) (lf 3162479))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 14027448463) (lf 1957999)) (node (node (lf 2951623176328392572936) (lf 16643981419) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12550824083) (lf 119311441649815) (lf 136904768684216)) (node (lf 119859250946194) (lf 12685107381) (lf 8523604059) (lf 3195179)) (node (lf 125906229436549) (lf 5839052807) (lf 56631493189671) (lf 117657408552976))) (node (node (node (lf 13355786375) (lf 15301640259) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 7584096337) (lf 132507191861423)) (node (lf 12013707411) (lf 846777897163571348) (lf 8255152219) (lf 68726792364093)) (node (lf 6375612439) (lf 9298010295745849426076) (lf 53332690051153) (lf 3326269)) (node (lf 127004935774343) (lf 5369282628) (lf 132506789404901) (lf 117658213859356))) (node (node (node (lf 2751602697) (lf 123159664394326) (lf 2751602697) (lf 2751602697)) (lf 1450033) (lf 1728595) (lf 62129789599792)) (node (lf 99516339626117) (lf 1515689) (lf 68725987057693) (lf 69827176415294)) (node (lf 123705863938193) (lf 12685090993) (lf 1013431976714764448) (lf 3178833)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 893035) (lf 1597603)))) (node (node (node (node (lf 1409359877) (lf 11274838056) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 5436465223) (lf 132507057823949)) (node (node (lf 774704907479523460) (lf 131956697071716) (lf 774704907479523460) (lf 774704907479523460)) (lf 132503030800529) (lf 120960373522580) (lf 2056419)) (node (lf 17593662603272) (lf 16845856923) (lf 1826911) (lf 3178773)) (node (lf 55528894275589) (lf 6778626117) (lf 125909316706469) (lf 3309935))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 16040845519) (lf 69826572574799)) (node (node (lf 7674638247921714299016) (lf 17046683755) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661720085) (lf 999917878962176150) (lf 8389615675)) (node (lf 51131384569877) (lf 139100906021045) (lf 8523604047) (lf 3326251)) (node (lf 8412526037914533249156) (lf 98531217821735768159698950) (lf 495452590436827174) (lf 9664552976))) (node (node (node (lf 11208417415) (lf 876611) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 101553901350691461298487312) (lf 140203773255855)) (node (lf 7748434236364146507923) (lf 12416508055) (lf 16846135515) (lf 68726725247036)) (node (lf 423372451980951566) (lf 1564859) (lf 53332622934096) (lf 3293509)) (node (lf 15503515783) (lf 647235) (lf 132506789404841) (lf 10469859356))) (node (node (node (lf 92918464454791) (lf 15772336214) (lf 92918464454791) (lf 92918464454791)) (lf 62125695672361) (lf 1761491) (lf 132507192074417)) (node (lf 810733704834072708) (lf 16711622837) (lf 15101305051) (lf 140203773386943)) (node (lf 1335331) (lf 855787295642878112) (lf 1859683) (lf 3178845)) (node (lf 128105521160357) (lf 7315529805) (lf 1941739) (lf 15033720928))))) (node (node (node (node (node (lf 1106053) (lf 1925155) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 14832771277) (lf 68727060930661)) (node (node (lf 92368641532036) (lf 125359358771296) (lf 92368641532036) (lf 92368641532036)) (lf 132503030849705) (lf 14698569875) (lf 8892402629997261095088)) (node (lf 712727) (lf 8254890043) (lf 15101305037) (lf 1148555359906676926)) (node (lf 1351843) (lf 103366442483872) (lf 1876069) (lf 3228003))) (node (node (node (lf 4630683653) (lf 126455112319016) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 5302181903) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 15772467302) (lf 96216999387271) (lf 96216999387271)) (lf 3557187603) (lf 52232641372183) (lf 1728691)) (node (lf 2147647496) (lf 68723570860061) (lf 69825498701911) (lf 3309861)) (node (lf 95119098552453) (lf 13758931077) (lf 1062977070778040516) (lf 85771570872336))) (node (node (node (lf 1543626759) (lf 136351522422836) (lf 1543626759) (lf 1543626759)) (lf 15906218149) (lf 7583965263) (lf 110621361578709332567638062)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 103915996995749) (lf 16711885015) (lf 16980598971)) (node (lf 8117288054694580748428) (lf 12684992669) (lf 140202833862863) (lf 3326257)) (node (lf 56627600613383) (lf 963883583311200390) (lf 128108608413863) (lf 139647641436176))) (node (node (node (lf 1140924423) (lf 16107724912) (lf 1140924423) (lf 1140924423)) (lf 12819226791) (lf 123709085556881) (lf 62129856946257)) (node (lf 1946329093) (lf 104465954128022) (lf 9224371956933029675162) (lf 139104999932092)) (node (lf 794657) (lf 17114325179) (lf 123710025212065) (lf 3342663)) (node (lf 26940786663433) (lf 1794253) (lf 136905372803241) (lf 139648446742556)))) (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 876589) (lf 15906480325) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 14832836805) (lf 1007715)) (node (lf 14429642899) (lf 12819341499) (lf 123709890863261) (lf 3227907)) (node (lf 1351717) (lf 680003) (lf 59380406698020) (lf 3195245))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 1417261) (lf 14027448519) (lf 8855504637150434525356)) (node (node (lf 113261375774854) (lf 139653412798566) (lf 113261375774854) (lf 113261375774854)) (lf 12148170899) (lf 51682885550102) (lf 16712007896)) (node (lf 120409073885339) (lf 68723570745373) (lf 8523620447) (lf 3309863)) (node (lf 125905424130181) (lf 5839118407) (lf 1062977070777794724) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 14362894422) (lf 9597689991) (lf 9597689991)) (lf 8707709976289488437388) (lf 7583965261) (lf 132507192058031)) (node (lf 5570224147) (lf 101716973625493) (lf 1794139) (lf 9372081034554964132026)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 1144037465621479630) (lf 3178813)) (node (lf 127005338443943) (lf 4765294601) (lf 1044962122311188646) (lf 98966515908636))) (node (node (node (lf 2751537157) (lf 16913031292) (lf 2751537157) (lf 2751537157)) (lf 16040583343) (lf 1008921229322190992) (lf 62129789829200)) (node (lf 10182836931262867980292) (lf 1515701) (lf 68725718605853) (lf 69826438225983)) (node (lf 53328528777233) (lf 12819341473) (lf 123709622460577) (lf 3260747)) (node (lf 26391030841352) (lf 1925327) (lf 1117024664621465768) (lf 12080930868)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 483363) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 16174686381) (lf 120960776290500) (lf 811059)) (node (lf 1543675913) (lf 12819325083) (lf 16980353181) (lf 3326211)) (node (lf 55528894308389) (lf 1728707) (lf 128108474425541) (lf 3211631))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 14966972615) (lf 69826572574823)) (node (node (lf 114909770817677) (lf 16644923512) (lf 114909770817677) (lf 114909770817677)) (lf 1482805) (lf 118211661586583) (lf 2056315)) (node (lf 1286173) (lf 12685107357) (lf 69825364418639) (lf 3244331)) (node (lf 6641602578041397330052) (lf 6912794631) (lf 61029808136231) (lf 123154966773776))) (node (node (node (lf 10134610055) (lf 15302418532) (lf 10134610055) (lf 10134610055)) (lf 7449485359) (lf 6510223377) (lf 140203773452495)) (node (lf 14161191059) (lf 828761849185206420) (lf 6376087635) (lf 68727664902236)) (node (lf 6375858209) (lf 1564735) (lf 53332690051105) (lf 3350935)) (node (lf 11745419399) (lf 4698177544) (lf 136904835916005) (lf 123155772080156))) (node (node (node (lf 139273) (lf 125358687682646) (lf 139273) (lf 139273)) (lf 26941189333009) (lf 6107619411) (lf 62129655382064)) (node (lf 10537312389) (lf 2039993) (lf 68725718491165) (lf 69826371108926)) (node (lf 15100813469) (lf 12685090977) (lf 1013431976714698912) (lf 3293521)) (node (lf 128104984289447) (lf 1679437) (lf 909419) (lf 14362001443)))) (node (node (node (node (lf 2483101701) (lf 13087604776) (lf 2483101701) (lf 2483101701)) (lf 1532077) (lf 6376005711) (lf 132507057823917)) (node (node (lf 918828891648401540) (lf 136354743648356) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686353) (lf 120960776175764) (lf 2056403)) (node (lf 17593662603272) (lf 9224227824150620029082) (lf 53332690034775) (lf 3227925)) (node (lf 88253503491431971867082756) (lf 5167947781) (lf 130307766132933) (lf 3342703))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 14966972559) (lf 69826572574767)) (node (node (lf 7674638256168252850316) (lf 17047576702) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32988906012708) (lf 972895731106496662) (lf 8523833435)) (node (lf 88521223397525) (lf 139100906021021) (lf 123710025195735) (lf 3178801)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 56631426072614) (lf 15771762704))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 132506252353743) (lf 8855513644349823500462)) (node (lf 1220629) (lf 12819259543) (lf 14832853147) (lf 139105067180221)) (node (lf 1318945) (lf 17114325179) (lf 436900847076114464) (lf 3342661)) (node (lf 8486285992611741450374) (lf 876635) (lf 136904835915945) (lf 15771861020))) (node (node (node (lf 92918464454789) (lf 131955757547606) (lf 92918464454789) (lf 92918464454789)) (lf 62125695639569) (lf 1794259) (lf 132507057856721)) (node (lf 1237015) (lf 136901614280873) (lf 139103322218715) (lf 140204511707358)) (node (lf 303139) (lf 104466222612656) (lf 6913040483) (lf 3277149)) (node (lf 6789194545579406164104) (lf 6241755205) (lf 1958123) (lf 15301640227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9a466c3b30951 0x1ae437a48cf8556 0x90c122814491a3 0xd7c1b2822c91a7) (w 0x235e34886f491ab 0x12ba46cc411013d 0x152c25d48db8a52 0x237e1d984ae91bb)) (q (w 0x2386208840d0299 0x1bca471c6a50b99 0x2a405e48e58c6e 0x1bfa473c3f50142) (w 0xec1d548e98d3e 0x1b8c24b84990c36 0x4c2475c47f0d8a 0x4d2098c13f01a6))) (q (q (w 0x4fe0a3814f0626 0x12aa476c0770249 0x1a7c24c48ef8d32 0x1b0c37148f18dc6) (w 0x23d635c86da91e7 0x20f246dc10711b5 0x23de42288490c36 0x1b9a47cc57f0b71)) (q (w 0x1e943b548fb8d86 0x23fe1a288fa91fb 0x12a4480c6910de1 0x241636186e49207) (w 0x8b2483c1a50459 0xa6c1c34909851e 0x243630d86ea9217 0x1dc2487c6a10dc9)))) (q (q (q (w 0x8641f0873b0f0a 0x244e0e882e89223 0x245607982af05a9 0x240a48bc0f30031) (w 0x1b9a213c4270856 0x1c6439e442b868a 0x11f424c473d8432 0x246615982e69207)) (q (w 0x1b9a48dc6970b21 0x1b1c116491d86a2 0x248628b8498923f 0x62491c23d0459) (w 0x1baa435c81110d6 0xbaa492c5190c42 0x6241024927839a 0x18143754929830e))) (q (q (w 0x24b635f86f49257 0x862497c6a705d1 0x18dc37b473b8e76 0x24ce21c86629263) (w 0x24d6243812d09cd 0xba249bc29b0709 0x1b6a49cc1890316 0x245a49dc4f5065a)) (q (w 0x13a436d491781f6 0x24fe23e84bc927b 0xafa4a0c6b70db5 0xcb415f4943832e) (w 0x251e34986da928b 0x158a4a4c5270951 0x2536293894b88aa 0x19141f088fd0f2d))))) (q (q (q (q (w 0x253e36186fe91fb 0x1439b87a10e1d 0x16ac123863092a3 0xd3c11649538b4e) (w 0x255e274849c92ab 0x1b624aac33d12a9 0x241c16b49598c0a 0x256e1d48952920f)) (q (w 0xf524aec6070ced 0x1a3c2c7495f88aa 0x258e19086d892c3 0x2ea4b2c2ab05ad) (w 0xd4c11649678122 0x65c2c8433f867e 0x25ae297856292d3 0x37238bc7190e2d))) (q (q (w 0xac43544719855e 0x25be33386f092db 0xe024b8c2b10459 0xc841c1497386ba) (w 0x25de22a856492eb 0x1a14217862507e9 0x1a0a4bcc3950d16 0x1aba4bdc68b0482)) (q (w 0x1b2c116497d898e 0x260622a83d892ff 0x1ec1ec498380f6 0x261e0838124930b) (w 0x3fc092498980f6 0x263622d85629317 0x171c4c7c2f70d61 0x1c4438780049323)))) (q (q (q (w 0x99c12f837e8e1f 0x99c12f83828e23 0x2656221868a9327 0xf5a4cbc0750249) (w 0x3fc090499980f6 0x267620086d69337 0x6240ec897105cd 0x268615582d2933f)) (q (w 0x30a0e7c1cf0459 0xa641be49a38532 0x25464a88218934b 0x15924d3c2f312c9) (w 0xe6c2d549a988ae 0xad435449ab831e 0x1cdc10c49ad8d96 0x26be347858c8e6f))) (q (q (w 0x8b23b6c76d07c1 0xcec11649b1866a 0x181c36e433b869a 0x1a8418a8906869b) (w 0xe416a49078c06 0x26d612182d49367 0x1eb24dbc2f31341 0x233a4dcc07b00ee)) (q (w 0x18a42d449bb85e6 0x26fe34986f4937b 0x1c2638587090009 0x1c02385c16d0ac1) (w 0x3fc25749c186c6 0x25fe301897e9387 0x7b24e2c51d0ac1 0x59c4c349c7832a)))))) (q (q (q (q (q (w 0x272e158831e9393 0x1c024e6c0df0241 0xe541e349cf8d86 0x27460758126878f) (w 0x12624e9c071024d 0xeb446d49d589d2 0x27661d485aa93af 0x7b24edc07b0249)) (q (w 0xe6c4af49dd832e 0x278604780be93bf 0xb024f1c9470581 0x279e35489e58546) (w 0xb02134c269015d 0x15724f4c0e9065a 0x38c09049eb8a4e 0x27be35c893a93db))) (q (q (w 0x127a4f8c0e9024d 0x27c43f249f38752 0x1ec09349f180f6 0x27de29788d093eb) (w 0x27e616080df0939 0x20ca4fdc07b13b9 0x1aa24fec8210a4e 0x158a4ffc4810566)) (q (w 0x102c2364a0182be 0x2482501c0c10172 0x181c36b4a058902 0xc7418d86a8940f) (w 0x183c19586d88637 0x26c61a089b09413 0x18fc3784a0b85aa 0x283e17986b0941b)))) (q (q (q (w 0x7ba508c4cb0d5d 0x103c2d44a1380f6 0xe6c24f4a158b56 0x286623e849a942f) (w 0xb0c50dc6970b1d 0x1a2c2048684943b 0x1ad626386b4943f 0x44a510c4cb0d65)) (q (w 0x30a511c0150022 0x14ec2574a2582be 0x1a542dc4a278766 0x26c2515c4ad1453) (w 0x28b61c283810512 0xe041c3829511a9 0x28c626486b2945f 0x1b94350823d05a5))) (q (q (w 0x11641ec4a338482 0x28de31b86f0946b 0x175c51cc5830b9d 0x2400381129477) (w 0x28fe047814e947b 0xa82520c6590459 0xe141c08265047e 0x29162a184ba9487)) (q (w 0x26409a83470299 0x5dc1aa4099843e 0x26cc4db4a47870a 0x131450c49b38556) (w 0x120c29f84ba9493 0x43c24284be9497 0x293e23e84be949b 0x47a528c10f10d5))))) (q (q (q (q (w 0x15143814a5381fe 0x22ec4d84a5586c6 0xd1c1164a57868a 0xe6c2d64a59866e) (w 0x29762bf85ba94b7 0x87c15681bb05a5 0x17c03082e894bf 0x298e21c866094c3)) (q (w 0x299632086431221 0x245a533c6950b7d 0x160c2e64917872a 0x29ae0e085ba94d3) (w 0x16ea536c63714b9 0xd8452c4a6f8c6e 0x25ca538c385070e 0xa5c145822d14b2))) (q (q (w 0x1a3c2dc497394e2 0x29d635c86f094e7 0x29de22f85430af1 0x29e629f85010ae9) (w 0x174a53dc6070db1 0xd5c4684a7d875a 0x1c042e282e494ff 0x14ec4654a8186c6)) (q (w 0x171c1744a839106 0x3fc1744a85897e 0x11641ed4a878382 0xe12545c0791513) (w 0x1a8416a4a8d84be 0xd8414b822c951f 0x2a461c0838706ba 0x1baa549c35d0459)))) (q (q (q (w 0xd8c1724a958a12 0x2a66262893e952f 0xb6a54dc39b0b21 0x1b9254ec02d005e) (w 0x1b9445d4a9f8c36 0x2a8e29d88d09543 0x248a552c3b310fd 0x1542e7492384c2)) (q (w 0xb6c1568922954f 0x29d2554c38705aa 0x1a743804aab8c6e 0xe6c1ed4aad8ba6) (w 0x1c5e38b8004955f 0x1302558c6b90dad 0x17542e74ab38a8a 0x9042d64ab58b06))) (q (q (w 0x2ae603c83da956f 0xb9255dc28b1361 0xba2546c361151a 0xd844d84abd83ba) (w 0x1f1a55fc387070a 0x12b2560c8c504fe 0xecc2e04ac38766 0x2b1e0da82d6958b)) (q (w 0x1c04564c26b05c9 0xba2565c6c306d2 0x2b3615588cf04ce 0x19d2567c6c7045a) (w 0x1a22568c4590c6e 0x26d416b4ad38c0a 0x2b562a284bc936b 0x2b5e0e0835705d5))))))) (q (q (q (q (q (q (w 0xb9256cc6370ce1 0x116433b4adb86ae 0x2b7e01a814e95bb 0xecc570c57f0b7d) (w 0x2b9635b86e895c7 0x233a573c2470dd5 0x2b2c4aa4ae986c6 0x25fc3804aeb8556)) (q (w 0x14c02c80b895db 0x2bc602e82e495df 0x8b2579c5090931 0xd5257ac3490672) (w 0x273a57bc21b044a 0x1c0257ccaf504ca 0x160c2e54afb8d42 0x2bfe35c86f295fb))) (q (q (w 0x1c14381865312fd 0x2afc55d8a909603 0x2afe34e85ac9577 0x17f43724b038dc6) (w 0xe0416a8aa90d42 0x9140dd4aa9868a 0xdc46c4b05806a 0x16602c826891b3)) (q (w 0x1b3a134c1871609 0x17fc33146cf8c06 0x197e2ff865e8cc7 0x16121e4c3950791) (w 0xe4c1d545858732 0x77e0c481de8757 0x19821e5c3950795 0x17f431746618bfe)))) (q (q (q (w 0x18c62fe86308c5f 0x18ca316c5fd0c59 0x61c0dd46338bfa 0x6de0c381b68377) (w 0x6fa0dec1870379 0x61c0dc41bf830e 0x24ce2ff89328373 0x248a574c2ef15d1)) (q (w 0x17fc5314923830e 0x18662fa861894c7 0x72230bc5f50c2d 0x6040e541c98302) (w 0xaa60c182a88397 0xe8a23dc38f08f5 0xe341de43a38716 0x67e0bf819e877b))) (q (q (w 0x1922323c5f70c8d 0x17dc32246498bee 0x16062fc85808c8b 0x68a0d0c17f0341) (w 0xbcc4d941a382fe 0x2c1617e86b29367 0x28ca513c107144d 0x8844bc4a33869e)) (q (w 0x297e1148a5e92f3 0x109a475c3f111d5 0x13d438544278a6e 0x2661f38098960f) (w 0x239a532c5f714c9 0x1c5400248e78026 0x1c3638680048e2b 0x862002c7130009))))) (q (q (q (q (w 0x1cd410c47138e66 0x86639c82188e67 0xaa239ac7490551 0x1d3415447398e96) (w 0x1d263b483e08553 0xf823a5c76b07c1 0x1dc41f0474d8ede 0xf863b983e08ed3)) (q (w 0x11ea3b5c77b08f5 0x1e1c2c0447b8ef2 0x1dc63c585808edf 0x1d822c0c7890b01) (w 0x1e8c3ca47618f46 0x1c4e3d187128ee7 0x11ea3a4c7a30e91 0x1e943c7447b8f46))) (q (q (w 0x1c363d2870c8ef3 0x1d2a399c7a50e65 0x1e8438f474b8f4a 0x1c963d087248e3f) (w 0x1d6a396c7a10e59 0x1e843b2475b8f42 0x1cd63d087348ecb 0x1c6a3b7c7a10edd)) (q (w 0x1e6c3a2471b8f36 0x163cd80048e8b 0x1d3210cc79b0431 0x1e143ae474d8f36) (w 0x1dde3c287768ebb 0x1c523bdc7850f01 0x1e143b447158f0a 0x1ca63ab87288ed3)))) (q (q (q (w 0x1d52398c7570e61 0x1d5c3a347558eae 0x1d5e43180188e8f 0x621f5c3eb0031) (w 0xe4c00c4397872e 0x1e063f880188727 0x623c2c8610031 0xe5400c43898712)) (q (w 0xe661cc8018872b 0x621f2c3e50031 0x207c00c43f187e2 0x1e2642b80188f0f) (w 0x623c5c86f0031 0x219c00c478f90e6 0x1e6e42780188f2b 0x623d0c85b0031))) (q (q (w 0x20dc00c47a390a6 0x1ece3d980188f4b 0xfd200cc7d30031 0x1fd41fa4017802e) (w 0x3600683f48fa7 0x1f4a009c01307e9 0x202c3ab43f59016 0x16160c685848eaf)) (q (w 0x1e123c0c17d0f01 0x1fcc1c447859012 0xe660c683988713 0x16023b8c1850ee1) (w 0x6143b74581830a 0x1e1e3f587868edf 0x1e2a3c4c8010f11 0x20643c7478b902a)))))) (q (q (q (q (q (w 0x1e5640787948f1f 0x1e823cdc7f90f35 0x1ff43d147a1900a 0x1e963f787a48f47) (w 0x623d5c7ab0f65 0x267c17540198f96 0x1f4e1f388ea8f67 0x2be204cc0090131)) (q (w 0x1c47347f186da 0x207e0cb8a1c8feb 0xafa41bc1970b29 0x2542427c1971236) (w 0x654429c2a7054a 0x21aa42bc2c50582 0x22dc0068013002e 0x218650d82be90b7))) (q (q (w 0x4a431c1d30b9d 0x1b9a433c5410a8e 0x21ce317886f8496 0x126424f840f0d3e) (w 0xb9a473c50911e2 0xe6c24d48eb91aa 0x286e3038adc933f 0x1a1250ec3b3107d)) (q (w 0x1c3a57cc5dd0c96 0x12ac2578479076a 0x14e429987689613 0x211431b883e9617) (w 0x2c3e0d582d6961b 0x15c2439c8730dc5 0x103c4394b1188be 0xd9c4914b13892e)))) (q (q (q (w 0x238c103820505ca 0xd9e0e9864b0bba 0x7c258ac1d30b99 0x2c6613f8b1780ea) (w 0x2bd43f883650709 0xa2414a8a928fe3 0xe1258dc3870702 0x2bd41448b1d86c2)) (q (w 0xe6c24e4b1f9636 0x1fc63f883809643 0x2c8e53d86931285 0x2c960888aef05d1) (w 0xab4593c03905a5 0x9841168a5f94be 0x2aa41c383811466 0x163c34786d69553))) (q (q (w 0x2cae22a83da9653 0x130a596c2470c5d 0x90448f4b2f8a3a 0x1aca48fc6eb0dce) (w 0x71c4a84b31898e 0x1b0c3814951838a 0x2aa61a28aa89667 0xb5401c82470375)) (q (w 0x1bac37386a105a6 0xab452f82d4966b 0xa54144822c94bf 0x24b6290892c966f) (w 0x2ce6224845107c1 0x19ba59dc6bf0de1 0x148459d4b3d8c12 0x1cf259dc66b1672))))) (q (q (q (q (w 0x19ac59c86f30d82 0x39c0934b3f925a 0x2d0e29185609683 0x2d162fa85f70ce1) (w 0x2d1e0c0817f03d5 0x204445b8b370f85 0x2d262908560916f 0x2a1e0f58a870241)) (q (w 0x18ba5a5c2ef1341 0x152442d4b4d8826 0x2d4636386e6969f 0x2d225a9c0050e41) (w 0x10440504b4989da 0x2d5e1cd859496ab 0xb540c780df150d 0x2a1e15582ef1342))) (q (q (w 0xe225acc03d0755 0x7c25adc0f301f6 0x26840c78b5d80f6 0x104c3734b5f85de) (w 0x104c281885a96c3 0x2d8e36189050dce 0x1c525b2c0fb0931 0x18dc2dc4b6781c2)) (q (w 0x162c33b4b698afe 0x1ec22a83db03e2 0x2d7e1a28b5e96d7 0x1e3a5b6c08b0185) (w 0x2dbe45f800d0026 0x1bd25b8c6050cdd 0x4140924b7386b2 0x17d42fb866e96eb)))) (q (q (q (w 0x6142c787fe96ef 0xc2c39e4b7982fe 0x19ac59d8b3f0de2 0x37c4ab430b8ac6) (w 0x49c2b2839b1677 0x2cfe03d845507b6 0x1e3a185c52f0615 0xd8c3814b7b8222)) (q (w 0x2dfe23e8b3e96fb 0x25da5c0c3631665 0xc2c44288fb09d2 0x2dfc3fb884d10f6) (w 0x2d7c13e827902ce 0x181c2c6430b868a 0xe2c1c8885510da 0x17ec36c88b896bf))) (q (q (w 0x1ae453d4b7f8bea 0x2e163a783309707 0x2ce25c3c3070e26 0x159435d83070e7a) (w 0x1262183c6dd0dae 0x17ec5c34b8981be 0xeaa5c3c6dd0dae 0x12742088b8b806e)) (q (w 0x1b5a5c6c0f9029e 0xc1e1838b8f8bf6 0x2cfe23e8167167d 0xc1e183866d0ac9) (w 0xc9c5c8c6bd0db5 0xc1c0b68b869727 0xb643538b8c860f 0xd0c0b9814f04d2)))))))) (q (q (q (q (q (q (q (w 0x13a427a87d501f2 0x9e413e87b5060e 0x1fdc0f082b704fe 0x220c5b588770c0e) (w 0xc2c5af8b3f10ee 0x18ec0e285ba860f 0x29460888a508617 0x2dae12a82570de5)) (q (w 0x2e1e12a82570ded 0x83e10782150505 0x7b25cac0df024d 0x2e5e03481250092) (w 0xa0c30c87790e81 0x18623bcc23507fa 0x2e662fa87490f1a 0x1cfa5cdc6450de1))) (q (q (w 0x16525cec2830e26 0x1d243ba4b9f804e 0x2e8611a86188eeb 0x2e8e15582ef05a9) (w 0x27d25d2c027024d 0x2e9e1a28ba301be 0x2ea61c6838b1331 0x1cda5d5c5f90b1d)) (q (w 0x2e9a5d6c3090e6a 0xd045804ba782ce 0x2ebe177836306fe 0x1e2a5d8c81504ea) (w 0x232a5d9c111021e 0x2e9c461852f1762 0xc1c0b385610a3a 0x2ec63a383e0974f)))) (q (q (q (w 0x1a6a5c7c5f5171d 0x7b25dac6450afe 0x1b725dbc18102fe 0x1d2a5dcc6150466) (w 0x1b5c3098ba90a46 0xa0c5ce87410d7a 0x159420f8bb9171e 0x4140cc870e9773)) (q (w 0x1ec09281ed0202 0x192c3444bbb8eda 0x16f42c688590c0a 0xe2c1c8886510e2) (w 0x148c5dd45bd871a 0x110c2de841f171e 0x26bc36b45bd8aca 0x16f25ddc61307f2))) (q (q (w 0x9d45dc825704a6 0x16f60b385651776 0x16f45dbc07b176d 0x2ee62c4869a8b7b) (w 0x16f25a9cb5301dd 0x59c2b2852f08ae 0x15822decba7060e 0x16f62de8ba782ce)) (q (w 0x163a5dec04b0b7d 0x10a42dc4bbf8afe 0x1bc5d24bc18846 0x2f0e1a28ba2974b) (w 0x2de25dec0491779 0x1a2a5e2c2110ef2 0x15fc2c64bc78c96 0x2f2e03d81ec9793))))) (q (q (q (q (w 0x6645cf4bcd8396 0x2f3e222876c973f 0x2f4617783451341 0x2ba44654bd39172) (w 0xbbc1744bd597a2 0xd8c1bf4bd78556 0xffc201859497b3 0x1dfc07084fa97b7)) (q (w 0x2f763b6874d0e1e 0x33626980cd08f5 0xb92467c2ef119d 0x10845da4bdf85de) (w 0x33437a86f1175a 0x1cfc36080c70ee6 0xa0c5ce8125024e 0x63c11881e917a6))) (q (q (w 0x2f325d6cb87056e 0x1084322879f0e62 0x2efc2c7868f0de2 0x1de45e28bad172e) (w 0x1b9a5d6c563170e 0xd145dac2d90d42 0x158c22b8bac978b 0x59c2de83070a5e)) (q (w 0x17ec2fb86f0975b 0x2f4e201858c979b 0x1c125f0c98b17a9 0x7a45f04be38c96) (w 0x7045e54be1831e 0x276c07f8bd717cb 0x2eb65d6816717c2 0x12725f0c57f1779)))) (q (q (q (w 0x33c0914be788fa 0x162434d847b019a 0x2e7418483050db2 0xa0c4688bcd0e7e) (w 0x2dac27581710aae 0x2e6a066c2310d72 0xa0c05a85550896 0x1dcc38d87450112)) (q (w 0x11c5f0871d0e42 0x49c0638b5301de 0x7a40cc80cd024a 0x2dac27a84f10462) (w 0xd6446840cd8d72 0x1cac3a587330a56 0x17d411a857f0396 0x2d4c5d28b9f0b22))) (q (q (w 0x7b40928127018e 0x33e5cb86b916d6 0x14ac2b184210de1 0x16262fa8baa88f7) (w 0x1cce30a82330db1 0x1cfc1418075019d 0x16240b3847b0e92 0x13ac27882b7019a)) (q (w 0x1ae43998b6b09ea 0x11f407c8b20819b 0x5fc0c287c90b22 0x1d2457488bc819f) (w 0x2ee23b9c0b50896 0x26bc36c46d38da6 0x1d2422283d8935f 0x1d140448773041e)))))) (q (q (q (q (q (w 0x1c8402580470e36 0x31c0778b530e3a 0x59c092812701fe 0x33427584f1056e) (w 0x13a427a8ba9019e 0x11e0cc81e90462 0xe4a044c0c716a5 0x2244fa40cd807a)) (q (w 0x1d0a107c0cf056e 0x8d40e582830e5a 0x16442ca82530afe 0x83c0378ba503da) (w 0x112c05280b4841f 0x15fc0e5872b0e96 0x2d4c0118ba50b22 0x9dc0f68127018e))) (q (q (w 0x33c15b820f00ea 0x59c5cb89db0b12 0x29622b83da8047 0x2d630a89610e65) (w 0x13d45d480470045 0x13a45d684f109d6 0x1a32011c3070b7a 0xeac2d8840f0bda)) (q (w 0x2243b2801b077a 0x494093876d0096 0xf5c221855b088a 0x2f9c1cd807b07b6) (w 0x13ac27a87d901f2 0x9d40f082b709e2 0x227442a87ff1132 0x11e27483070046)))) (q (q (q (w 0x6ea067c1d905d9 0x2f0c01c86eb0c46 0x784107c34517a2 0x227402388a109d2) (w 0x276a023c3070046 0x940f645bd81fe 0x2ba429788a28e37 0x1e2238ec5bd0ac2)) (q (w 0x1cce00680170026 0x8c02381670e39 0x11e30b86d68047 0x1c760cc806f03e1) (w 0x49409380490111 0x2ea403d8b4703de 0x1d0e15b84f50e3a 0x7ba3a2c0fb0f15))) (q (q (w 0xaac17687738382 0x63c0f84b979316 0x2e7e5ca8ba29737 0x295e1a2881514ad) (w 0x1ec5cb8361173e 0x14bc37a47438e86 0x1d0e0118742972f 0x12725cfc51d11a1)) (q (w 0x1d0a5d2c47d01f2 0xd5c37a474382ce 0x3360c380cc9757 0x16525d6c51d0981) (w 0xeb45d64bb9831e 0x2fa63cc8644975b 0x2fae3e3829f1189 0x2fb62fa85f90b19))))) (q (q (q (q (w 0xf825f7c6c10de5 0x2f525f8cb8f0a46 0x63c38b8bf10a5e 0x7bc07f8049018e) (w 0x1134092812703e2 0x158420f807b1752 0x8c5a3871d0aca 0x103428d47438e86)) (q (w 0x19444a74bd58936 0x2fce311890497e3 0x2ba23a1c1670e85 0xd0c5434bf58b7a) (w 0x14bc2b04bf78fb2 0x2fde5fb84f517f3 0x2fee3b487910c2d 0x2fd65fa8bf71145))) (q (q (w 0x2a1a5fbc79f0c89 0x59c5fa88a1068a 0x130a011c0230e86 0x17323a1c70705c6) (w 0x2e8a543c64f03b2 0x1f545fac34301f2 0x23fc4418bfd89ea 0xa5c5804bff89d2)) (q (w 0x14745d7c363175e 0x1fe45ff8c018ac2 0x4c3cd4bff90fe 0x300e43e8017001a) (w 0x2ffc4428bfd17f1 0x30160118bfd860e 0xbbc603c36106fd 0x1b1c116828b1813)))) (q (q (q (w 0x13a437586e70c46 0x2fe41a287f910fa 0x2ffc4428c051106 0x59c011830710fe) (w 0xc1e22285628047 0xe6c5ffc07b07b5 0x302e34e8706980b 0x130a606ca510979)) (q (w 0x7040f64c0f88fa 0x304e1cd83d69823 0x2bb2580c8d51601 0x2bb614b828b11aa) (w 0x125a60ac3bf0ba5 0xe841eb4c178d3e 0x306e2bf85909833 0x216a608c18f1821))) (q (q (w 0x18d43784c1d8a26 0x30861d684c0983f 0xdfa611c98b0981 0x22c05f4c2586ae) (w 0x126c20683aa984f 0x240798c298932 0x30b636386e49857 0xbcc4d089b30375)) (q (w 0x255431186e4985f 0x13a42b04c31845a 0x30d600980cc9867 0xeaa61bc4f50ac1) (w 0x126c2068c39801a 0x14843b44c3b8932 0x14843b64c3d8a56 0x5c5b74c3f8a56))))))) (q (q (q (q (q (q (w 0x131c24c4b6f917e 0x5640924c4188fa 0x311607d89a69887 0x1154623c51d0ac5) (w 0x114e22985649893 0x312e14b828b0459 0x22fa626c4570ac5 0x31463018c4f8dfe)) (q (w 0x314e0c5818705a5 0xb5a628c5ff18a1 0xbf45984c558d42 0x1d8c1de4c578046) (w 0x316e1d684c298b3 0x30fc3784c5d81fe 0x3e407d801898bf 0x1f2c1a18c5298c3))) (q (q (w 0x5c009879498c7 0x1aec36b4c659166 0x31860798c6098cf 0x19da2c2c6010b09) (w 0x2c9c16a4c6988b6 0x31ae137865e964f 0x19c25b0cb611209 0x31b62c78a5d03c6)) (q (w 0x53a637c485072d 0x194c3804c718122 0x188428988f298e7 0x31de1cd8c1a98eb) (w 0xcee07c833b05a9 0x26ea24ac49505b1 0xd5c4fb4c799316 0x30044428c7918f7)))) (q (q (q (w 0x1fe417e8abb02be 0x2fd43ea84f510fa 0x31e662b802300f6 0xbf45e184910d65) (w 0x31e44418345166a 0x8c17e8c5703c2 0x15fc31b8c6c98f3 0x59c62b8bfc98db)) (q (w 0x31f64bb887e97fb 0xd140b38b3509d2 0xbf463c8bfd1106 0x2ff60f0802318ae) (w 0x158a052c0770149 0x11141ea8c578846 0x31fe07c82d898f3 0x32061ce86130b19))) (q (q (w 0xf52641c40f0755 0x2f042b14c858762 0x108420e85b8990f 0x1632643cc871913) (w 0x1a6a645c38b0722 0x1e5c3234c8d8546 0x32462968562991f 0x1b6a649c1cd05c9)) (q (w 0x10e41e44c958d22 0x10dc25c83c6992f 0x36409a4c9980be 0x327629485609937) (w 0x127264fc1711899 0xac0504ca18b4a 0xbaa015c0bf0182 0x18dc3374ca381fe))))) (q (q (q (q (w 0x329e02b80ae994b 0x181c3384ca9887e 0x32b6284849e9957 0x1fc2657c61b0dc5) (w 0x312c58e47f186c6 0x2a46548833915ea 0x24f2658c64b15d9 0x1541e4493d8642)) (q (w 0x32ce25e84bf0a86 0x2412553c053154d 0x194c57a837f0cf6 0x14bc5834cb5939e) (w 0x32e61d7876c996f 0x159265dc92f097d 0x10dc1e44cbd88b6 0x121465fc4bf097a))) (q (q (w 0x18e41d885b89983 0xf42d181ba9987 0x331e1d685ca998b 0x332616b89b50375) (w 0x704533ca671199 0x237c1ab80ff05d6 0x33361d988d11997 0x333e30f81b10b51)) (q (w 0x2ac2668c4430181 0x176c3584cd38c0e 0x172c4c885cc99ab 0x335e29485629323) (w 0x1ac266cc5830b51 0x9bc5644cdb8bc2 0x3ec07987869593 0xaac57889ba99bb)))) (q (q (q (w 0x171421e865e99bf 0x273c65a8b331596 0x1a2265aca9706c6 0x2cc44104ce18886) (w 0x339657d8a9699c7 0x77a673c1d90cb2 0x7041754ce980ba 0xd2c28b88fa99d7)) (q (w 0x34402e878699db 0x2642677c2e705ca 0x1bc2678c5d70b06 0x42438b4cf38c7a) (w 0x1db41f08b090206 0x33de120837e99eb 0xebc213c4270859 0x2a7405e442d8c7a))) (q (q (w 0xa02136c26d0376 0xecc1ec4a9d9762 0x33e629788329763 0x2a2267dc4c51205) (w 0xd744914a8980ee 0x33fe12f81de99fb 0x2c1267eccfd1341 0x1dc51a4d018996)) (q (w 0x2c7e0bc8b1e9a07 0x25da682c111149d 0x30245494d0789e2 0xbec4854d0986fe) (w 0xe0418b89229217 0xec24c4317870e 0x5b42b2403b892e 0x81c14c87b09a17)))))) (q (q (q (q (q (w 0x3323d8c06500ee 0x343616d82d5055e 0x5b4687c0e90241 0x3436686849c9a23) (w 0x33c2689c0f90686 0x194c3824cf18c6a 0xe2c1c6895e9a2b 0x346635c869a9a2f)) (q (w 0x252268dc64b0dfd 0x15ca68ec38f071a 0x25c09f4d1f8886 0xe3c1c684ac9a43) (w 0x34960f985cc9a47 0x1944693c5470e09 0x34ae0cb8c1a9a53 0x34b61c5838d07ad))) (q (q (w 0x25a61c8838b12d1 0x174a697c34b0dd5 0xd2c3734d318cae 0x34d66508a949a67) (w 0x34de1c8838b0b21 0x1ba269ac5091a69 0xd243724d398a2e 0x34f631486c31a77)) (q (w 0x15e269fc4c51099 0x10dc25f4d4188c2 0xbf416a4d43897a 0x1264206849a9a8b) (w 0x2f565ea84989a8f 0x16e2059c0b30249 0x142c2ba4d498c6a 0x35362ed86ae9a97)))) (q (q (q (w 0x15da6a7c5d70d5d 0x141c24f4d5182ee 0x12ec02f84bc9aa7 0x355e27181349aab) (w 0x80a6acc3c10981 0x16a26adc065053a 0x17425f4d5d8c36 0xe3c1c684a89abf)) (q (w 0xb2e16585a89ac3 0x23c4656859f0d5d 0x358e22183d4995b 0x31ae37f8c6b0e05) (w 0x21626b2c1711319 0x19443824d678b7e 0x35ae26285749ad3 0x12626b6c69f1aa9))) (q (q (w 0x11942b94d6f8a16 0x35ce28585769ae3 0x30b26bac29b0d19 0x9343184c2d8c36) (w 0x35e62c185aa9aef 0x35ee21884330e09 0x34626becd550729 0x1b8a68cc391071e)) (q (w 0x102424b8d7f8d3e 0x116433a4d81880a 0x361612586309b07 0x18dc1c8838d0b71) (w 0x36062038d809b0f 0x15926c4cd1d10a1 0x2440614d8b89d2 0x363e0b68bf89b1b))))) (q (q (q (q (w 0x1a126c8c4330d09 0x7842f64d938caa 0x365e1e484ba9b2b 0x12f26ccc29f0185) (w 0x74c1024d9b8906 0x367e0e085be9b3b 0x191a6d0c6c3195d 0xd8c1754da384b6)) (q (w 0x369e35382e69b4b 0x23ca6d4c509092d 0x74c1744dab8a12 0x27964f282e69b5b) (w 0x213267bccf71209 0x151437f4daf895a 0x2fc62a38bf09b63 0x6da6d9c72d0395))) (q (q (w 0x4b406e4db5848a 0x74c6b3412d890e 0x121e1c8838d0382 0xe3c1c681070959) (w 0x178c3d88d2c9acf 0x13144288d1710ca 0xbd46b38487109a 0x36ba3d8cba9103a)) (q (w 0x75c17580ff0222 0xb5c4d88b5b06c2 0xbbc69b818f1342 0x217c3f9838d0556) (w 0x34b25adc855071e 0xbd414d81ff00ca 0x359c69f88509b5f 0x63c6d74d3f9a2e)))) (q (q (q (w 0x34fc43284871a6e 0x2d6c41a8969103a 0x31ba243c7b110aa 0x1ec626084bd078a) (w 0xb4a132c2650cc1 0x24225adc1ad055a 0x13441f04909850a 0x192c2e84c6f8806)) (q (w 0x34fe01e81b69a6f 0x16a46b3c5a70486 0x186c48686e30d3a 0x16fc12d81c89b5f) (w 0x160c4314db78b72 0x1b5c1ff83d49b73 0xb5a6ddc60d089e 0x36f615582f301f2))) (q (q (w 0x36fe24080f30e31 0x8b26e0c8d5139d 0x1b9c371824b061e 0x3a428b87e09b87) (w 0x22cc0068c649b8b 0x371e0b08d0e98cb 0x1b64012871718dd 0x372615f86db0582)) (q (w 0x372e01c802d03fd 0x1b6a429c8530581 0x5a42b14dcd8656 0x374631585ac9b9f) (w 0x1b726dcc5d91b71 0x110432f4dd38472 0x374c15f4dd584e2 0x1a845464dd38656))))))))) (q (q (q (q (q (q (q (q (w 0x37661d985be9baf 0x1b1c1238c090459 0x1b9c3758b3503f2 0x283c5e886b30922) (w 0x201c0be8bc3068a 0x18145bc4ddb85e6 0x1ffc57188029bbb 0x81c3fb85e50bbe)) (q (w 0x377e0c080510222 0xb4c6ed81b11525 0x201c0be836112aa 0x1e02549c2f30556) (w 0x26ec66f80d101f6 0x2a4e5e182f31526 0x17417981f91bbd 0x377e03d89c89bb7))) (q (q (w 0x81a6f0cd010ff5 0x14402e8ddb19fa 0xb4c068878119be 0xaac40389b305aa) (w 0xd846494ddb85e6 0x1fa46ed89b11927 0xaac403817d176e 0x181c5bc4ddb85e6)) (q (w 0xd5c5cb8de09bc7 0x204c57488170d72 0x2a4e6ed89bb1526 0x2e5e0c281811bb1) (w 0x29ba6eccde30ffd 0x200a6edc1850302 0x37644064a6f94de 0x178c537880c9bc3)))) (q (q (q (w 0x6045db87e90bb2 0x3ec5874a6f830a 0x2b3448382d4961f 0xbc4155810f01e6) (w 0x244e0888912920f 0x1aa458789070f02 0x200c2c28b970fee 0x1fa440682f10bba)) (q (w 0x2edc5bc84750c0e 0x1ae4537869b0ffe 0xaac0c2817d0306 0x7d446a82e4920f) (w 0x201c0be82d7136a 0x2a5a566c2f10556 0x2b34079878103a2 0x241c40b82ab05e2))) (q (q (w 0x2a5c02e8ae89bc7 0x1aa26f3c2ab1bcb 0x12742cc84e91282 0x26d41908cc50376) (w 0x3cc24082d505ae 0x205c1558de70f02 0x16661778de3120e 0x2b346f1cbb70fd1)) (q (w 0x241c40b859901f6 0x6940fc8d088b33 0x201c0be834517a2 0x241e17885991026) (w 0xaac403817d1969 0x2b3617785991026 0x199454887791401 0x204c108880702fa))))) (q (q (q (q (w 0x1bc42748ae48423 0x203433686690aba 0x181417783450422 0x7b42c7852700ea) (w 0x29bc3ff8023168e 0x241c3f48acd102e 0x2a4c0c2817f0302 0x7b2011c5991026)) (q (w 0x5fc0c0821180ea 0x201c0be8b1f0f52 0x204c17789070fd2 0x8e01187fb0b32) (w 0x3cc2cccb0f0f01 0xbc415582e903a2 0x6ac01682048ef3 0x81c1688cfc920f))) (q (q (w 0x241c3c08051040a 0xbc4011880705c6 0x181c594402381a2 0xb9402e859885a3) (w 0xaac3bc80d10046 0x2a6c24e402385e2 0x74406c81128b33 0x2c3a3bcc2e5063e)) (q (w 0x282a483c2f10556 0xbc4155880702fa 0xaac1788c930046 0x280628e84aa8047) (w 0xb92505c1d914d1 0x163a534c1d906c2 0x24042554a938c0a 0x2a6e2dd88029203)))) (q (q (q (w 0x49a011c0231bc5 0x14243714acd80ea 0x143431786e495cb 0x4c00b87808a1b) (w 0x192c4e74781801a 0x2d1e20083d4961f 0x2aca65ac74d0ed5 0x179c3584ab3875a)) (q (w 0x1ae42938a369a13 0x28dc67888029bcf 0x149c3784cf18de2 0x13d42b24de98d72) (w 0xbec19a8b5a9bd7 0x37b60b5812696b7 0xf1a49bc363126d 0x19ba6f7c5cd0872))) (q (q (w 0x33c45bc4df18c6a 0x1154293855d0daa 0x14a464f4b79902e 0x2de2678c1730f52) (w 0x25cc1c0880d06c6 0xc84403817d19e2 0x1f2435984cb0ff6 0x5fc16182bf01d2)) (q (w 0x2de60c180230fda 0x201c28a85050f01 0x52418b820499e3 0x13341eb817700ca) (w 0x127424c83ad0736 0x218a18bc1d31b72 0x16643ff4df39bde 0x6140bf8807062e)))))) (q (q (q (q (q (w 0x17742ec8de0862f 0x1ffc4cf85908b33 0x17324cfc18502fe 0x267c2c18db90872) (w 0xc5c2858cf1099a 0x1fa440181d30b32 0x11d42508bb7172e 0xc8406f81850d36)) (q (w 0xb0c07487c9057e 0x1fb40bf818316f2 0xbd46f143178046 0x59c64e4317862e) (w 0x12ac28e87028b33 0x1a4435b810706c6 0xc5e18b86b9102e 0x24224cfc2b105c9))) (q (q (w 0xc844954b798d96 0x105c126862e9257 0x5fc0c182c2972f 0x12726f0c0230fda) (w 0x37c50b4de38d3e 0x37de19082be9beb 0x194c57a4df98706 0x37f6218857a9bf7)) (q (w 0x1a6a6ffc5270ac1 0x6140c184770d7e 0x380e1fd84fa9c03 0x53c34f8b8b0939) (w 0x1f24373890d124a 0xafc06f80e90642 0x1fb40bf81830586 0xc5c40985090046)))) (q (q (q (w 0x200c53785ca9717 0x18dc34e84170c5e 0x1bac12683ad0c6a 0x53c25789010dce) (w 0x37c07487c90696 0x1fb45c5880d1bc2 0xc5c40985090046 0x1f22537c1070a76)) (q (w 0x41c53781771b8e 0x2e9a537c0230fda 0x2e2e53787fb0a4e 0x380c702c1670ac5) (w 0x82c19987530ef6 0x3a42938317042e 0x2522105c0230fda 0x85e23d841d0d22))) (q (q (w 0x3784700820b057d 0x8c3f6817f0306 0x29bc3fd420b9716 0x33b43e4420b8416) (w 0x82c40b82c301d2 0xc5c409817f0306 0x273a105c0230fda 0x201c3c0431786c6)) (q (w 0x1a3421986628f03 0x10143c04a6f8d0a 0xa1c342868d0caa 0x16a42d3803d036e) (w 0x1a743628353067e 0x5f430d8caf121a 0x37da5c5c023100e 0x8c3f6817f0306))))) (q (q (q (q (w 0xefc32d85ca9bef 0x18a4313822d0f02 0x376c4018df70dd6 0x1b0c36386c5102e) (w 0x1fdc403817d0d3a 0x145c5c5880d0416 0x2e2c6fb86e69717 0xe6c2c94b8b8a2e)) (q (w 0x378406f847d093a 0x82c3fb818502fe 0x1ffc6fb86eb0c0a 0x37822c9c5171716) (w 0x1fb42c987c901d2 0x17643ff45938046 0xe6c5db87e90b22 0x3a43e4851717ce))) (q (q (w 0x6140bf8de101be 0x8c3f6820b0fee 0x152c3c045938b26 0x241437f84130a92) (w 0x16ec19086350dce 0x5fc0c18181057e 0x1fdc01187ed030a 0x376c40b86c30416)) (q (w 0x164e40685931006 0x2bca3c0c46b0af1 0x37723ffc47d098a 0x1f2428b86eb121a) (w 0xb0c15f80e90642 0x1fb42c9817f0306 0xd2c49245938046 0x164e2c98812924b)))) (q (q (q (w 0x1fdc28584c50931 0xafc19687c90416 0x1fb42c9818302fe 0x10441d548138046) (w 0x234417a8c249717 0x2edc3f4829b0a5e 0x1fec0bf82bf0642 0x1fb434d84751026)) (q (w 0x164c35c81850046 0x204e6f080df0306 0x60c3658c4b1bf1 0x1fb40bf880702fa) (w 0x204c40b83630046 0x18d43258a9a984b 0xd8c6128a9b8e02 0x204c40b81850302))) (q (q (w 0x6140c08a9a984b 0x1fa254dc813102e 0xc841bf82f50422 0x5fc0c18181057e) (w 0x5cc3d480230fda 0x1b2c62589450f92 0x205c61283631536 0x201c0be81831026)) (q (w 0x164c01187ed02fe 0x33c44ef8be68423 0x1fdc6dc83ad077e 0x2de438047a98416) (w 0x18d440b836306fe 0x1ea440185bb1bb6 0x201c0be818105ea 0x1fa407487c9030a))))))) (q (q (q (q (q (q (w 0x37646f080df176e 0x84440682bf0642 0x8c3f6817f0b26 0x104c318417d8306) (w 0x606285890282ff 0x378406f80e90f92 0x5f43fd820b0fee 0x1fec26280230fda)) (q (w 0x8e10587f702fa 0x16020bec16712ed 0xe443b741838722 0x82e1c88770830b) (w 0x337a108c4171aed 0x17d4637458185e6 0x1dbe28187d28b27 0x2d823b8c00f1981))) (q (q (w 0xbbc55d47a98d86 0x2d611880b48f93 0x21a216c5370859 0x11c2042c085000e) (w 0x30aa043c47307c6 0xda467344718902 0x1f4e2f08dae88e7 0x10b23f4c3fb1775)) (q (w 0x6945e8442d888e 0x8c0738b668fdb 0x2ed434f8ca08fef 0x145c3fdc6e70dd6) (w 0x30d2401c0f906a2 0xf46414807802e 0x2ed4375869f093a 0x145c07c8351123a)))) (q (q (q (w 0x1bac5cb814e901b 0x1cdc30586469027 0x205e01187990bee 0x7b248ec19d0585) (w 0x1ac24a2c1c700d2 0x2409a49df85f2 0x103c3754a9b829a 0x2d8631a89949577)) (q (w 0x2d9e23c81030959 0x179c4ef4b798766 0xf42d183aa976f 0x30961d985b89777) (w 0x226c3994c2b8afe 0x30d636186a88e67 0x31be311834f0dd5 0x12aa650c0430391))) (q (q (w 0x18242c64cc18206 0x130a304c695073a 0x96c3244cdf8906 0x33c611881a299cf) (w 0x13d422b816f0ac9 0x36be29488de9aef 0x22126ecc1631295 0x12aa6edc52f0a52)) (q (w 0x376c2b04ddd8d2a 0x181c4b08a7a9bc3 0x37de303859492c3 0x5a60b181690f4d) (w 0x29062e985ff1481 0x5fe247817f0b4d 0x4c00680170f55 0x37f42ba4df98f7e))))) (q (q (q (q (w 0x119428785769bfb 0x94c12d86749c03 0x33ce3488cf29c0f 0x2a5a704c4c51b51) (w 0x1daa705c2f503a6 0x15426044d789ae 0x182c4884e0d80a2 0x8c2c8858f0802)) (q (w 0x1afc29886f09c1f 0x41c29d89009c23 0x41c29984aa9c27 0x14c429b89109c2b) (w 0x1a8c24e4e178046 0x158c1fd85609c33 0x29960118a649c37 0x254242bc02310ad))) (q (q (w 0x8c38449518046 0x1601180048e13 0x1c5a386c0230e19 0x8c38747178046) (w 0x1c5601187148e1f 0x1cf239dc0230e75 0x8c39b473d8046 0x1c4e01187128e6f)) (q (w 0x2c2210cc0230431 0x8c4884b098046 0x2e760118b9c9223 0x2d4a5eec02317b9) (w 0x8c0444b538046 0x33d60118cf48113 0x3722429c02310a5 0x111448840238046)))) (q (q (q (w 0x38764be88209b93 0x1dfa70fc0f10f0d 0x380e7018e218e9a 0x16fa711c7150e75) (w 0x1c3c3cc4e25876e 0x74c2ec85cc9c4f 0x65c4104e298b06 0x115c3e24e2b90ee)) (q (w 0x38be22080bc9c5b 0xd4718c1350299 0x1a1a719c0090072 0x1c9a71ac247047a) (w 0x1cb40e44e378e2a 0x115433a4e398e6e 0x3400987a29c77 0xf8271ec88d002e))) (q (q (w 0xebc1ea4e3f8e2e 0x5cc1c14e41888a 0x121408784bc9c87 0x10362068aba9c8b) (w 0x273a55dc1970585 0xbc1004dfb9bf6 0x92c0a74e47840e 0x6240e74e49849a)) (q (w 0x1d243be84f8839f 0x1ec41e484c09c97 0x393e0d985ae9c9b 0x1a4c35c82c11095) (w 0x107c3374e518db6 0x2682729c63d0de2 0xf142e74e5585e2 0x147c3b641d583aa)))))) (q (q (q (q (q (w 0x7344b84e578a4a 0x1c1a4b8c2eb11d6 0x1a9418f4e5991aa 0x1ae44724e5b8d3a) (w 0x397e0e08a7c9cbb 0x12aa730cbfd1c79 0x399629d8e63820e 0x174a733c19703e1)) (q (w 0x180c3724e6983a6 0x7042e94e6b8bfa 0x39be1b188be9cdb 0xd5c1b18aa3117d) (w 0x39ce02a83c69ce3 0xb7c45f8b9f0979 0x300c23e86a906c6 0xfbc1f486031ce2))) (q (q (w 0x22ec1ab860107e6 0x2c5216fc36d1cd6 0x1cca58ac6010bfe 0x9d458a85d91436) (w 0xfcc1f782991bf2 0x2a8414d88b307d2 0x286e1b685fd0c06 0x22fa738c36d1cd5)) (q (w 0x22345208577173e 0xf5c2218455075a 0x16b41cd848f07b6 0x7c40c781971136) (w 0x884509807b0382 0x18042fe822b1016 0x17542e6480b86ae 0x65c0e0889b1ceb)))) (q (q (q (w 0x18042ff81f103de 0x22cc14f8df900f2 0x20ac73888bb1016 0xfa413a82df1436) (w 0xb7e1b983f307de 0xaac5d1848b0d51 0xb7c42186010c06 0x7e4692480b86da)) (q (w 0x172a50dc6010bfe 0x286c66285cd00c2 0x1a9c157849b019a 0x17fc11082db05aa) (w 0x29842e94a1b8c02 0x3cc3ab82ab03ba 0x17fc4058a1b01f6 0x210c1b683710c02))) (q (q (w 0x153462842df85be 0x22321b8c3f307de 0x2a8c2978c03098a 0xfa473588bb11a2) (w 0x49a405c3f307de 0x202c45f4a1b82ca 0x202e1b6835706c6 0x15e4628c52f1c79)) (q (w 0x2344459851d0d02 0xfcc1b983571cba 0xb7c45383e907de 0x2a841b188bf1016) (w 0x1a061b685fd0c06 0x1d40f785b707b1 0x1a0c6fc882b0886 0x1bcc459829f0536))))) (q (q (q (q (w 0xd8c45f86b91cba 0xd5c2fe85ff04ea 0x229c1f483ef07e6 0x39c445d868105be) (w 0x1a06733884285bf 0x1bcc468853514c9 0x202e0c78a5a8d07 0x18042fe81f107b6)) (q (w 0x2a8603c845714b7 0x2c5a662c1650249 0x17f413a85ad031e 0xfbc14f8df90c02) (w 0x1d5a58bc3e907e6 0x300c2628d05149a 0xfa41eb83ad0766 0x223403c83f307de))) (q (q (w 0x2c5c1cd8aa10752 0xa7c6fc882b04ea 0x1d5e1f483f307de 0x20aa550c1c105c9) (w 0x14bc53a4b1780f6 0x16a2738c6371a4b 0x39de30085fd0bde 0x39e62ff86030e01)) (q (w 0x1a4c228870f18bd 0xafc33a81c701ca 0x6c71e81eb058a 0x1f7c42181b70a12) (w 0xd2c1a286e30642 0xfa430182211cd6 0x17f42f983f307de 0x18dc0c7882b10be)))) (q (q (q (w 0x15dc2f7817e81cb 0x19d428e84430af2 0x180411081790de2 0x5fe45d86b91166) (w 0x22ec0bf8e711c79 0x39e445f863701ca 0xfbc1f482751cee 0xa842d882df07e6)) (q (w 0x1d5c45982270442 0x37a443e40e59136 0x183c488417f9662 0x39417b817e98bf) (w 0x226c3ab88b30c6e 0x39de17b8a2082ff 0x396072817f111a 0x5fe30185fd15c9))) (q (q (w 0xfbc1f48e3b1c79 0x22ec31b817f07e6 0x1d5c459827501ca 0x1c0445f40e59136) (w 0xb7c2ff860301ca 0x17fc16f870081cb 0xaac55047578c06 0x7c40f781971086)) (q (w 0xb7c13a8b171543 0x210a572c0e51056 0x7c473cc19705de 0x3944158275162e) (w 0x33a417340e595ca 0x295c7354ae585ca 0xb9258bc2271176 0x33a615588cf19d2)))))))) (q (q (q (q (q (q (q (w 0x1f7a73dca211119 0x1aa273ec2c101d2 0x39fe300860308fa 0x9d46c14e818556) (w 0xfcc1f782991bf2 0xa6c459863707d2 0x3963ab88bf01ca 0x1a023abc4e91be9)) (q (w 0x1ccc359827505fa 0xfbc1f483f30bae 0x229c2ef882b00f6 0x5e42bd468181ca) (w 0x3a1607482c49d07 0x1ccc16f82751541 0xfbc1f483f30bae 0x229c2ef882b00f6))) (q (q (w 0x1a0634086ad01ca 0x492743c32114f5 0x1a044c84e8982be 0x39445386010bfe) (w 0x1dc14c87be8d03 0x3a2e4c283d91056 0x74c746ca131055 0x18042ff85cd0382)) (q (w 0x39445382751d1f 0x7040fb8e8c9d23 0x7c440583d69d1b 0x37e2405c5f100f6) (w 0x57c0bc812500ee 0x3a4e1f983ef07d2 0x270a74ac07b14b5 0x174c74bc2ed075a)))) (q (q (q (w 0x3a3613a8e8c9d33 0xeb42fe82751015 0x229c3008e8d0ba6 0x20ac34085ff01ca) (w 0x7c473c8aa08d03 0x1a042ea873300f6 0x229c16f82751056 0xfa41f783f301ca)) (q (w 0x116474542df9d22 0xa6414d8df91166 0x3a342e983ad05be 0xfa41f783f31d22) (w 0x39445386010bfe 0x18042fe880a81cb 0x34fc2d342df9056 0x161c2f843f38b52))) (q (q (w 0x202e1d485ac8d03 0xea550c47d1c11 0x39a269fc50908fa 0x1c1a6fcc6010bfe) (w 0x38262ff86030a8a 0x163a734c2ab05c9 0x36c273cc2370476 0x25da745c5ff0c06)) (q (w 0x235c466495792ae 0xa9415389509d1b 0x3a6e263887c9d23 0x2ea533c3b314cd) (w 0xd5c6514e9d8116 0x357e0308d5e9947 0xf2274fc73d0f3d 0x18ec4884ea180c2))))) (q (q (q (q (w 0x3a960cb8bbe9d47 0x1ae436c4ea78c0e 0x11541d989849d53 0x3ab638a872e9d57) (w 0x13ac5324eaf9b6e 0x180c24489e69d63 0x1acc3ef80e90c02 0xd2c1a288430642)) (q (w 0x180c2fe86e31cd6 0x279e0c782c48913 0x2da2759c16d024d 0x2fd43ef4eb58766) (w 0xdc4293855d09ea 0x154c2c38bfd0942 0x122445d85df1056 0x263c2ed88b308aa))) (q (q (w 0xe1c0b987de9d6f 0x2c64190832d0f7e 0x3adc42181971646 0x22cc2ef882b01ca) (w 0x122445d898f0bb6 0x3ae61d584969d6f 0xecc41584431309 0x17fc45985e70d12)) (q (w 0x28dc4c780e50bfa 0x12841b886b90a4e 0xd0c3ef4ebb8aa6 0x1acc75d8e9a9d7b) (w 0x3adc45384891176 0x884523837e9d6f 0x39ea115c0e50456 0x379c1b84a479d6e)))) (q (q (q (w 0x154c2eb88a70942 0x291c44d85e11166 0xdc624488bb131e 0x57c0b68ebd070d) (w 0xdc474d448981ca 0x30921b8ce7b0d66 0x28da523c8cd0d2a 0xc144884de78a5e)) (q (w 0x27ae22a89ea9cf7 0x3a6e0cc83a10b21 0x31aa75bc52f117d 0x262c1754ebb8a9a) (w 0x3afe22786769d7b 0xb0c41b87571651 0xdc23abc1970c0e 0x5b44bb437185ee))) (q (q (w 0x3b0e02d83c89d83 0x39f6190834b1cf9 0x1f7c0b98343070d 0x11bc244856509ea) (w 0x3941f783e9111a 0x1dc1ec44898886 0x17fc30189c09d8b 0x2c5c17784889383)) (q (w 0x1ae44b18b4a9d8f 0x63c2c58843162e 0x174c0e081ed13ba 0x1ec4c283db075a) (w 0x17542ee889b1056 0x1a144e088bf0c02 0x22cc2ff86890886 0x12224b1c0e50bfa)))))) (q (q (q (q (q (w 0x25aa244cb1705f6 0x39ac1a587df02da 0x31ec1c2496b911a 0x22ec4f787df02e6) (w 0x122417a884312d6 0x22fc446846f0886 0x17fc34483ef1382 0x12261f480e50bfa)) (q (w 0x39ac73e82a31cfd 0x17fc3448ec71086 0x185a4b5c0e50bfa 0x1d243c68a5b046a) (w 0x23d436c84eb07fe 0x5cc63d83830642 0x22ec35c89ef0fbe 0x21f4763884312d6))) (q (q (w 0x161c1ed83b30762 0x20ac2f6807b130a 0xfa4446846f0912 0x22fc42f85f307de) (w 0x110c34283711382 0x17f445985ff0d12 0x21f21f4c8a701ca 0x110c1ec83b31d02)) (q (w 0x1a2423587bf00ee 0x22cc07285fd0bfe 0x12ec1ab8b9e88df 0x131423e88bb0456) (w 0x8ae1cd82f51542 0x126c244c039036d 0x884262847d0b5a 0x8ac2f686010bfa)))) (q (q (q (w 0xeb41d9839b10fa 0x1dc23783d907b6 0x229c1f4846b0f7e 0x1a14344844312c6) (w 0x22fc07285fd0bfe 0x8861b888b31382 0x1ec115c3ad07b1 0x17fc58a882b0b96)) (q (w 0x149c66643e98c02 0x22ce1778ce888df 0xafa4b1c0e31c7d 0x1904378496b854a) (w 0x9c0444a5b8a56 0x1c5c3af83a2962b 0x2e7e05a8e22962f 0x31ee23b85310951))) (q (q (w 0x1dd422e4ccd8766 0x71c1dd8ae08eeb 0xf6c1ff85649cd7 0x2f4c2b24ec7889a) (w 0x3a3a5e9c44d073a 0xdc411086650d02 0x3a3e5fa88428d03 0xfa2764c4d11c95)) (q (w 0x1994378866b0be2 0x5fc45d86b90b0e 0x8843408371111a 0x217c2f98e4a87d3) (w 0xffc41b8e8e8d03 0x4ec3ef8e530d02 0x181c36b84d114f6 0x22340bf88bb0d72))))) (q (q (q (q (w 0xfa641583e90442 0x78e52e81e3177d 0x181c1f48c6d114d 0x884446817f1176) (w 0x29f416f43e99056 0x7040f8818f0b52 0x17fc4538a1300f6 0xdc433286010bfa)) (q (w 0xfa444d882b0442 0x28dc0ab8e5c85bf 0x22ec35c82df06e3 0xb7e110888d02fe) (w 0x7b2340c4231309 0x16b40c78e6d9cda 0x26141ed83ad0736 0x17f42ff88a700f6))) (q (q (w 0x1ae41b8889b0c02 0xfa4446817f1176 0x3b221b8c2211056 0x1b5c36c813b07f6) (w 0x19ac33686f11ca6 0x217c2f982df06e2 0x22340bf88bb0d72 0x18f433a42df8442)) (q (w 0x3a5444d4371883e 0xfa611086070cce 0x9409e82bd0111 0x49409381f10092) (w 0x1b5c36c8a1300f6 0x1ae442f86f107d2 0x226415817f1176 0x7c401280e90345)))) (q (q (q (w 0x392c394807b024e 0x217c2f984d10b26 0x68e29a8910804b 0x284a300c85f0be6) (w 0x23d4182860104b2 0x18341f48aff004a 0x5fc45d86070c1e 0x223416f808906e2)) (q (w 0x2442012c2211056 0xfec7258327065e 0x19c433b84d10c7e 0xdc401286d70db2) (w 0x1ae442f85f30112 0x884446817f1176 0xd64488402585be 0x217c2f988f509a2))) (q (q (w 0x2bfc306827d04f2 0x1ae401286690de2 0x20ac446817f1176 0xc140d140898442) (w 0x9e442f85f30112 0x1ae4378860d04fa 0x22ec012866915fe 0x20ac110888d02fe)) (q (w 0x19a433686f10d02 0x22340bf88bb0d72 0x22641580250442 0x68e40f82b90ead) (w 0x68c0c28c8d1cfd 0xcc470a887d098a 0x1cdc36b84d309de 0x1b6418287130e9e))))))) (q (q (q (q (q (q (w 0x8840bf88bb0d72 0x2ffa0d1c5f31056 0x1cec0d1876907fe 0x28dc37883050cd6) (w 0x9e442f85f311a2 0x1b6436b8e5304fa 0x8840bf88bb0d72 0xc9c72541a39056)) (q (w 0x217c2f982df9222 0xffc1fd8bfe8663 0x1b640d184d10662 0x9f40448e530dae) (w 0x22ec35c802504f2 0x2234110882b02fe 0x22612c81ee804b 0x5b43ef834b1a71))) (q (q (w 0x1cf20d1c5fd0c06 0x2ce41628a0d0322 0x2d240748693054a 0xd2c42187df1cfa) (w 0x13a4374832114ae 0x89c30185610ac6 0x88442f85fd0be6 0x9429788bb0346)) (q (w 0x19a41f441a39056 0x14bc35c82210de2 0xe0c0b987be844f 0xc1448882371632) (w 0x17cc4688a0d06ae 0x13ac72980e510be 0x1f7c36c832109e2 0x88411386d709ea)))) (q (q (q (w 0x940d1852f0d72 0x270445f40259056 0x1b5a012c0250347 0x2ce2113c6bb09a2) (w 0xdc62b0856309d6 0x1c5a1f4c1671295 0x12622fec1030212 0xc9436c4601899a)) (q (w 0x1a0648886698d7a 0x5fe45d817f1119 0x2442394c63f0e6d 0x17c1e3474f8466) (w 0x74c6fc82eb0eaf 0x2aac0d143ef87de 0x9417a83ef114e 0x68e250822102fe))) (q (q (w 0x234473743ef86ae 0x68e1f7817f0346 0xbac1be80ff1d25 0x226c53d832105ea) (w 0x28dc45381d31c52 0x88401280e50bfe 0xd5c70488bf0d72 0x5fc0d1887d111a)) (q (w 0x234452a88be81cb 0x21f40bf888d0c06 0x19ba072c0e50346 0x3920d1c675046a) (w 0x1c3a072c22107d2 0x14ec45f43ef876a 0x3944e08eb68f7f 0x41c090417f82fe))))) (q (q (q (q (w 0x1efa415c0df0fbf 0x1efe43e80e51382 0x183436b83fb0cdd 0x22ee74087be90fb) (w 0xd6c1ac887d1221 0x88442f85f30dde 0x14d429e817f0d72 0xcc436b45f381ca)) (q (w 0x226c3038a7b1b76 0x397431f88a71c52 0x14f429a85f30de6 0x942ff84bb075a) (w 0x1ae411080e50a3a 0x11f444684c502fe 0x8840bf86b91412 0x9645d88430f7e))) (q (q (w 0x1efc0128e8b117d 0x14bc0724025911a 0x17fc3018c4f004a 0x215a012c0e50a3a) (w 0x34ba072c2c50322 0x3dc4f9417f8a22 0xcc601b814e8443 0x16ea2f9c46b0d11)) (q (w 0x18dc51b85ff8d1e 0x1bbe0b485628c07 0x16ea229c4f108a5 0x174a3dfc25904ba) (w 0x11542ae48438972 0x1a4084812290bf 0x10a420f8674911b 0x1c5c1dd84ac9137)))) (q (q (q (w 0x135434d48a78bfa 0x7960f28a5c89ab 0x72a45dc42514e9 0x22fe0f681f104a6) (w 0x2cd24e0c04d03d9 0x1af436c49f3868a 0x313e33788b0941b 0x32360f68cf103dd)) (q (w 0x1d42678cbc31141 0xaa210cc3330432 0x264c17642a98e2a 0x1d460128383123e) (w 0xe1a2d9c5b30d35 0x36cc39b4d39868a 0x180c56b89309b67 0x2b3e0128ace95af))) (q (q (w 0xb9a6fcc1dd0b9d 0x8b2704c6b71756 0xba41ae83610312 0x2ee2737c02505ce) (w 0x2ed63758bb50c0a 0x1a6a38dc01d0e35 0x22fa5dcc5fb0bf2 0x10943374e7d8e56)) (q (w 0x9dc39b4e7f883a 0x17d455888b884ef 0x2dce3608b729d03 0x174a745c23503e1) (w 0xc1437a4e8f8c9e 0x96c3394e938d82 0x2bf2339c27903de 0x60a74ac5d50c96)))))) (q (q (q (q (q (w 0x9e439b41838ed2 0xd8c1764eb784fa 0x9de13d82769d93 0x22724b5c32512d5) (w 0x9441e88010f92 0x3b3634986d69d97 0x3b3e4658bc31095 0x243419089e71605)) (q (w 0x1b145b749e78c36 0x270602289c09607 0x12b4024804103d9 0xd46da49c19382) (w 0xb92768c5ad1b6b 0xb12769c18b0312 0x1c5a76ac1910652 0x192c3804ed7854e))) (q (q (w 0x160c3258e749db3 0xed403683d69ceb 0x3b7611c81f09db7 0x169a76fc69d0b4d) (w 0x39d44224ee18baa 0x3b8e41e884b107e 0x3b82772c629036d 0x23dc4228ee18b06)) (q (w 0x2352773c83d107e 0x9411648d5804a 0x1fd601287f4845b 0x1eca4adc02512b5) (w 0x9419f47b3804a 0x254e0128952867f 0x29624d8c0251361 0x945384a59804a)))) (q (q (q (w 0x1f2601287c894e3 0x2bd2491c0251245 0x944aa4af5804a 0x2bae0128aea92ab) (w 0x23aa516c0251459 0x941b348eb804a 0x36012800c86cf 0x2c6a554c0251551)) (q (w 0x945174b1b804a 0x247e012891e945f 0x4a59bc025166d 0x9400b4013804a) (w 0x219e0128866802f 0x30c2576c02515d9 0x9461d4c31804a 0x2c060128b009877))) (q (q (w 0xcea61cc0251871 0x94625433b804a 0x32c60128cb09897 0x1fc2548c0251521) (w 0x944b947f1804a 0x2c7e0128b1e92e7 0x370a67ec02519f9 0x946e04dc3804a)) (q (w 0x242601289089b83 0x3962403c025100d 0x940e74e59804a 0x37ee0128dfa839f) (w 0x1922012c02512e1 0x25c6337867704ae 0x2b925c7cb8f1171 0x3ba61558363151a))))) (q (q (q (q (w 0xdf2675cceb03d9 0x343d24eeb84ea 0x96c12c8afe9ddb 0x2e163898b849ddf) (w 0x1ba420b8e490c5d 0x3bce00b878a9de3 0x1e82778cef1029d 0x3bd600680170026)) (q (w 0x23523c0c1790f01 0xe141c38ef78682 0x26c446a83809df3 0x3be677c8285051e) (w 0x3bb277dc3430fcd 0x235277ec0170026 0x3bfe1c08387051e 0x3c060d4861f0b51))) (q (q (w 0xf62781c61f0b5d 0x5c3c34f058082 0x24241c24f07801a 0x1b1c2864f0991aa) (w 0x28cc484891f16b6 0xd1469c890b050a 0xe041ae89088a1b 0x242458e4a33870e)) (q (w 0x2c76519833915ea 0x9411682b10ef1 0x1de65de8db6804b 0x35e25adc693057d) (w 0x4c7794d398bb2 0x2d6c36d4d79801a 0x3c2e0d68d389de7 0x3c360c48a2305d1)))) (q (q (q (w 0x3bfc19b83471e11 0xa1c149822c9dff 0x3c260838dc6850f 0x3c3e08381610241) (w 0x3952788cb811061 0x15fc6db4f13835a 0x5dc1a58a329e2b 0xa3c0124f1785ea)) (q (w 0x961b1837f050a 0x153278ac72b1e29 0x3c6659989cf087a 0x6278dc6530d11) (w 0x3c7600680170026 0x2ba278fc2430dd5 0x1aec26c4f2181fe 0x192c149868489b3))) (q (q (w 0x4c7834f238bba 0x3c961ae822c9e0f 0x218a793c63b0ce9 0xb92794cdad0d4a) (w 0x3443d24f2b83a6 0x3cbe5e188929e5b 0x3cc60c38bd11029 0x2a3e1a28a8f0855)) (q (w 0x1432792c3611e49 0x178c0df450d98a6 0x1bca799c1ff040e 0x1041eb4f358c7e) (w 0xf6a79bc3b5095a 0x298c7144f3987f6 0x15f42e94f3b9b72 0x3cfe11c82be9e7b)))))))))) (q (q (q (q (q (q (w 0x19c27a0c45f0aed 0x2bd41c04f438c7e 0x3ca62ee8f289e8b 0x178c76fc61b1dbd) (w 0x6fc1004f47995e 0x1cb43b64f499c8e 0xfee1fd83d49e97 0x29627a6cc4b0705)) (q (w 0x28ce5198a71050a 0x17326f7cdef0b9d 0xda46e14f4f94c6 0x32867568ca09ea3) (w 0x3ab615589b51cdd 0x9747a9c23b1709 0x3d5e64989b09eab 0xb947acc3571545))) (q (q (w 0x3d7679289269eb7 0x81a7abc2ab1ead 0x177c3584e739ce6 0x3d860d489bc9ebf) (w 0x3d8e230846710b5 0x29ca7b2c6550d11 0x178c2d44a738c6e 0x18a41164f678c36)) (q (w 0x3dae0b9837c9ed3 0x395a7b6c51d1199 0x331c1eb4f6f8e1e 0x2dac7a14cc78c6a) (w 0xab40d2822c9e87 0x317a156c2d505b6 0x143c00b4c5f8c1a 0x10843384f718a02)))) (q (q (q (w 0x5dc5194f738cee 0x3dde03b87ae9eeb 0x238c21c82871ce5 0x74c6d68f290562) (w 0x4240358122850f 0x3de631a85d09ce7 0x38fa7bdc657078d 0x29841ca4f7d876a)) (q (w 0x36762ec8d9c9eff 0x36927c0c43b10b5 0x5c465e4da585ea 0x3e0e232857a997b) (w 0x3dd27c2c1650f85 0x17944ef4f7585ea 0x3e262f286b09f0f 0x38fa77fc1771dfd))) (q (q (w 0x3de27c5c3bb0772 0x2e044644f79875a 0x8627c6c51d0a76 0xdfa11bc305046e) (w 0xa6c3118f8f9e4a 0x1b0c0124f9185ea 0x115c1ec402585ea 0x3e5619f86e69f27)) (q (w 0x3e5e0c38f67101d 0x15da7ccc261123d 0x2b5a7cdc437085e 0x23527cec4ab01fe) (w 0x3e7e3818d3d9a7a 0x2bb27d0c34b11f5 0x10f4599467d8cfa 0x3ada7d1c6c30e02))))) (q (q (q (q (w 0x5c44cb4fa58e1e 0x2b360b88acc932f 0x22fc0f8872d1d6d 0x3d167698f449f4f) (w 0x3ea6172871115c9 0x215a7d5c26b05d5 0x24ac40f4fad9daa 0x9ac32f492b858a)) (q (w 0x3ec631188d49f5f 0x2b6e1518adb137d 0x6da7d9cfb1161d 0x3ec44824fb58486) (w 0x16aa7dbcb0f1f63 0xdfa772c5a71dca 0x24241034fb9850a 0x19644e749299252))) (q (q (w 0x3ef632c85cc9f77 0xb927a7cf4f0b9d 0x74c3f68fbf9e4a 0x3eea7e0c2fb0556) (w 0x2bd41a48fbb91aa 0xd8c5658ce89f87 0x3c92674c2ef0556 0x1440404fc58fda)) (q (w 0x3f260af83829f8f 0x3d2617a81cd1e91 0x3eb27e5c2f5152d 0x30b46254fcd84a2) (w 0x8b40e78fbc9f9f 0x3f46310868c9f7b 0x193c32683f50459 0x1a7436286c71322)))) (q (q (q (w 0x2dba4c8c6210c46 0x8b27e9c64b0c9a 0x2a1c3758fd58c46 0x3f5e373869d0d8e) (w 0x3f66311823f0d09 0x3de233cc6791b81 0x188c33c4f798382 0x33662ea8cd88cf3)) (q (w 0x3da27edc65f139d 0x14643714f698d8e 0x1a741f945198c4e 0x1a40924fdd8dc6) (w 0x3f8620488729fbf 0xcfc3738f690dd5 0x3f6e7d18fda9ed3 0x26f27f0cfe10dc5))) (q (q (w 0x3da24dec6291e3e 0x18e47514f1f8a22 0x1b603681ee9d47 0x337a5aac03716a9) (w 0x131469f4cdf8a92 0x3e5e0c68f969a7f 0x38521b6c36d19f9 0x1b447734cfd88ee)) (q (w 0x3b9e0c58f0c9c2b 0x3be2786c2fb1ead 0xbec2864ef985f6 0x3d5e0bb89728a1b) (w 0x2c72519c2f51465 0x314c1564b1d85ea 0x176e2ed8990855b 0x317a4c8c2ef1dd1)))))) (q (q (q (q (q (w 0xe347c54c5f8bea 0x3a8e2fb8ea29dd3 0xa1a704c6a11c11 0x162470742878bba) (w 0x34340038c829c1f 0x1ba4353849d0b4a 0xb6c28b82d50d42 0x20321a8c35101f2)) (q (w 0xbbc1b648039006 0x14361a2850c86db 0x3f52406c2f5126d 0x24de37386eb0d8e) (w 0x1dc093433f867e 0x20fc66a88449a1b 0x3f5635082ec9f17 0x36e414384390ead))) (q (q (w 0x8ec33842879c52 0x192674f86488eaf 0x297a74fc1950585 0xa34060433d867a) (w 0x219c00b8eec94bf 0x1b92433c5470a82 0x192c46a86231fb2 0x3362776c6c3161e)) (q (w 0x1bda6b3c5831ace 0x18d41768fd986ae 0x3fc2e785d10d4a 0x149c4a484ab075a) (w 0x25545a8822c9fc7 0x3f9634e86e696a3 0xb9435282b11f79 0x3cea7f3c1d311aa)))) (q (q (q (w 0xf442b14f3b84de 0x49c03d881a9fd3 0x24ae0cb892a9fd7 0x12aa7f6c2a70585) (w 0x10c0e54fef8212 0x3fce36288729fe3 0x175430d8d671219 0x140c2898f069feb)) (q (w 0x28160788a049fef 0x1aca7fcc16713e9 0xd8c7d14ffb85ee 0x3ffe73b888e9ffb) (w 0x20ea800c9c11f4d 0x59c66b50039cee 0x175c4c74cd788aa 0x401e28b8d2ea00b))) (q (q (w 0x23ea804c17314e1 0x193c345500b9f86 0x403e0b387dea01b 0x247a808c039093d) (w 0xd84809c3830512 0x1b0c43788f2a02b 0x3f367e68af490df 0xe0a80bc5170f95)) (q (w 0x40661a5833f0516 0x158a072c25101c9 0xa94161501b842e 0xa8c1764fa79f4e) (w 0x407e0ec822ca03b 0x53a810c195117d 0x302811c08b01ee 0xe942d650258862))))) (q (q (q (w 0x1ec09150278c4e 0x208c815c1072053 0xd5c809500fa01e 0x1f34255834b11ae) (w 0x5940b0853b0f5a 0x402c41981070242 0x40b6284902b0fd6 0x40b4817c15f0fbd)) (q (w 0x3e641c3500fa01e 0x177c4ef4f998702 0x30762818c1c93bf 0x1b9a130c2610459) (w 0x74c6f945db8bb6 0x40b667e8cf49be7 0xa1c1a48f4915e9 0x142417a8fd70536))) (w 0x50f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,170161456337575601869779096912309474443270),(18,9408979005957958082722),(21,515044718053547161499015979150),(29,120960776290437),(35,901258132033129809413424119852),(44,13825794191),(54,26391030841351),(66,11275468937),(67,131956429430928),(68,283753167957860360),(76,8117490725474106769541),(82,6510116881),(89,364809163479588879),(90,68726255132717),(102,108312969494662),(103,1040435979474034838),(114,433311052719343346734935998470),(150,8080475631340185878675),(152,102265387180181),(159,66498963579883003948712076),(180,85771571437601),(190,7584096348),(191,139104060448925),(192,1013428677843853460),(193,262474119626695511910847709250),(194,218259904036963),(207,10773132750418941878276),(208,10773348923201055662084),(209,62129789599789),(219,810742502202318980),(220,1026919682631073957),(221,1026915284316102788),(222,1026919682362613892),(223,1026919682631049348),(228,1324083581899038726),(229,1324114368627269638),(231,1040433780048076967),(234,8560329705974398263431),(239,1035923583082487942),(241,4058770141607484596265),(242,4058747622505809485833),(261,224307217989731),(263,9335137994166320406696),(264,138554573168781),(267,4685909891720273322016),(268,37480611392548597035008028),(272,1031445275443699845),(275,68726725271643),(277,13355319304),(278,102266259734690),(283,37480611401557445557133340),(304,860289795288826018),(306,1144046262788145329),(308,125355601207437),(310,20828717869472982687118714755260691850276870693004),(315,14610298719827592028177),(323,5132046386949029117389277882556578),(340,19949416080169151068422148),(342,6936804533563708219540),(357,71335183677961894706487477),(360,563012082607030308),(367,170158797678754987868579696304014959689772),(387,53332622827552),(389,508963389318750249),(395,17114833134),(397,124258908332187),(408,66498188942734347585355909),(413,6789217068525882196125),(414,9335079424828760301736),(415,9335137989765186732189),(422,563012082607030332),(424,139100570427549),(435,9408924972108010037384),(438,12819275953),(440,1010196855158174857030877593632),(452,80273342496835),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459221259950268420),(469,125358017388676),(478,12027736550504854511622),(483,117661570228358),(484,126457663250566),(485,126458200121478),(496,15053020595190753755202),(498,923326993851793540),(500,7584096350),(501,932334193106534532),(503,14647106646730057334788),(504,986377388634980484),(505,71335183677961894102401192),(506,119860593524899),(509,51132458647620),(518,139101979844796),(531,38387453479846891496267846),(533,139104999932085),(534,69826572378191),(553,563003284902903825),(567,6788973845004180791383),(568,125358822563987),(569,140203236196527),(573,572024229395554336),(579,1777731),(580,810742502202318997),(586,8154348193072454975652),(618,441403896880578610),(619,1801492083522560018),(620,4612109407376003186714),(646,1139534412930949280),(652,1139548160047816861),(704,136901949825159),(706,15436906723),(708,7181475876),(713,15053034108739421585474),(716,6510313559),(729,4501505510174121058354),(734,10133774368),(749,76473745654671820485001404),(761,8892402629996791070865),(766,1842020080779714564),(767,67627347927078),(768,9150593987837110665364),(769,572019281996005414),(772,62129185644621),(779,13429734148748914294828),(780,13429788193594314162220),(790,1135039063399366828),(791,1080994217999302828),(792,1135039063399170220),(793,1135037413527748780),(802,13503521126143398363182),(803,13503584177088541343790),(804,311994441502579288907440308268),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(820,68726724976693),(825,4169450593401734242312),(828,9408979020804653916322),(830,1148550411768438946),(832,20771378196846996932004104412875571244),(833,2576175541549621358745259415650348),(858,136904768676024),(871,1144052860663316666),(873,37782953708079925550268453),(887,702640713217327184),(900,1751936540138848260),(901,53332622934045),(902,1769950938648330244),(903,1787965337157812228),(904,103366442475687),(905,1751958533056086060),(906,1823994134176776196),(907,1842008532686258180),(908,7748447747163028619411),(909,22542538678277),(910,55528558764037),(911,3252501),(914,3252517),(916,119688342123810798424244268),(918,3252519),(920,3350823),(921,1026940575633997924),(922,1787960941393371154),(923,1783483730447679532),(924,1801471740275482642),(925,1819512527466643500),(926,1842030525603495980),(929,631424986680919950936589779111),(930,9297974246605583335548),(931,3350833),(932,14352044320389790793794),(933,14499618272979467206722),(934,14794766178158820032578),(935,2150158270771006118243477641109550),(936,626464157809090746310548783254),(938,3350845),(939,508967235126427693),(941,3252549),(942,3318085),(944,3187015),(946,3252551),(948,14942340130748496445506),(949,1801489334743490578),(950,14610298737421724516418),(951,139104395944152),(952,1035946675980648595),(953,91812442480648),(954,2271892347914856037619194541916176),(955,3318097),(956,10847149439983603220503),(957,3318109),(960,1085491220154351761),(962,80273342496875),(963,756685010740740136),(964,1026900988382969956),(965,1134987379439861884),(967,1143994578694602878),(970,1080944183911415920),(973,963850593599782998),(976,1035908187637710950),(977,1008886589873487968),(978,810728206269186100),(980,140204712763580),(981,657604719426961424),(984,69823657410009289765077124),(985,1040435979876663446),(991,56631426015279),(996,132503299178656),(1001,76473745654667421699965096),(1007,5838733332),(1012,68726255394893),(1014,139100369035433),(1016,1148557005549748384),(1018,4422080338314117699579800034803847),(1019,1823994134915096582),(1021,9335083946570597965972),(1023,139103322169492),(1025,16980025501),(1027,981897982156251301),(1029,1062975421308764293),(1030,140203907162272),(1033,626470203840285489743847989396),(1035,980486596373007170792585642030),(1039,486444288650321940),(1045,9999933472),(1051,486444289657053225),(1057,71939609680768615469858967),(1063,454900949786730537),(1065,2150098844208105591415719610859524),(1067,2150098844208105591415721020260358),(1069,1117012568181407864),(1071,62128917299292),(1072,486444289120182308),(1073,1044962122311188649),(1075,9408852910117267865652),(1077,1116972980930379896),(1079,140204712886445),(1081,9335178533160573698252),(1086,563017031214809165),(1094,47831507435527),(1101,62128782958640),(1107,123616465476733269268643844),(1113,1035932380047982760),(1115,1116994974048518160),(1117,572025878461669447),(1119,10847144905045612494854),(1126,56631157776466),(1127,12752167062),(1128,69827377741886),(1129,6383316631413488566420),(1130,140200551743650),(1131,69825297276990),(1132,108313439240333),(1133,6510272582),(1134,9408812373322977894598),(1135,56631157776406),(1136,7564052382712138514580),(1137,1071984270166614182),(1138,572024230469492798),(1139,9335133490567028867220),(1140,140203706269907),(1141,9408668237791386419350),(1142,2147663889),(1143,51682885394454),(1144,1139540462862532756),(1145,140204713017564),(1146,69827377725500),(1147,8744567407048492089396),(1148,60480052568134),(1149,140204712886460),(1150,2271904730338006202848682145497134),(1151,140204712886453),(1152,572017632124526614),(1153,120960776331412),(1154,140204713017532),(1155,12148088965),(1156,102266461036706),(1157,1085470876437389472),(1158,1139543212245614780),(1159,139104060145843),(1160,262470492037476332793191841836),(1161,968375086901174407),(1162,103366442524819),(1163,896315842521899142),(1164,104465953898643),(1165,55529901023268),(1166,454892702778163205),(1167,9335043396581027332258),(1168,1139529467074683028),(1169,105015844151461),(1170,139104395829405),(1171,855785096015585430),(1172,8560127020898335375496),(1173,9335043348743948935188),(1174,69825498669118),(1175,116010826121366),(1176,572019281996005438),(1177,1144045712428294318),(1178,9224371956933029240979),(1179,9335137989766126354594),(1180,12349366422),(1181,563017030140600349),(1182,121508719468666),(1183,122060287959190),(1184,137997098647612),(1185,454896551270432809),(1186,56627600588807),(1187,68725651243059),(1188,572010484829143110),(1189,62128917299232),(1190,572019281593294880),(1191,140204713033950),(1192,2150190453584585897409895756611588),(1193,76171182117838041390874820),(1194,1139514621721690274),(1195,7748515297856420847648),(1196,130300517498940),(1197,76171182117838041390874757),(1198,563012082606932016),(1199,62128917102660),(1200,563012082606768164),(1201,2150158270771006118239077111218180),(1202,101167217803412),(1203,62871706505693199774892168),(1204,55529833930793),(1205,68723436593188),(1206,137454121795771),(1207,4686022496006487916625),(1208,110621361583211282659147854),(1209,1085468676138991773),(1210,104465417109565),(1211,62128917282848),(1212,72846562326915467196104877),(1213,1085498367650955437),(1214,16712007895),(1215,1148555905367113890),(1216,62128917102600),(1217,62128917102633),(1218,5369282601),(1219,5838733320),(1220,5838807072),(1221,10133700616),(1222,508960090515308561),(1223,2040040),(1224,1148544360964751520),(1225,103365838430368),(1226,1085498367650693201),(1227,53329065590801),(1228,4698177577),(1229,10133700628),(1230,563017029805252677),(1231,104466155503782),(1232,103366442524836),(1233,7674606730970861240456),(1234,7010609525905987731601),(1235,136901345706132),(1236,53332488224785),(1237,1044961022798503973),(1238,1148542163887808659),(1239,563009333827764284),(1240,103915996954786),(1241,136901815607429),(1242,828761849185280148),(1243,136901815607460),(1244,11275468809),(1245,136901949825174),(1246,9335097462319832858797),(1247,69825297104947),(1248,391858250309730311),(1249,83019436843078),(1250,122602056810528),(1251,238713322789208069),(1252,6510272520),(1253,1126004373065261210),(1254,9999482902),(1255,140204713033918),(1256,29139205685253),(1257,2147647493),(1258,118761349873757),(1259,13355458647),(1260,1044961022799282309),(1261,2751725590),(1262,454892702174330888),(1263,16711999657),(1264,62870636653085369849487502),(1265,563000534983155732),(1266,7010591492808464834580),(1267,76473450452714097404715028),(1268,68723033915421),(1269,572019281593335895),(1270,29139205799955),(1271,572025878662783005),(1272,9297861642864761839648),(1273,9335079442970702160040),(1274,2751725588),(1275,69827377766462),(1276,8117513256110117003314),(1277,55528894308390),(1278,9371909852130196578344),(1279,16779067539),(1280,122601385639958),(1281,594278926303732231058777817224),(1282,139102717714579),(1283,563017031214735452),(1284,563017031214342189),(1285,1071984270167023791),(1286,68726724984891),(1287,16712007861),(1288,16712007905),(1289,3221561382),(1290,1044961022799618212),(1291,120960775782469),(1292,118761685811348),(1293,1342316552),(1294,1035926876180766772),(1295,1085498367650930864),(1296,16711950520),(1297,14362632343),(1298,7674638247921580048417),(1299,8523669591),(1300,60480052420678),(1301,495452589698629654),(1302,7010591509857741045905),(1303,9408686255487759679633),(1304,136904298913976),(1305,92919605493917),(1306,62127104729096),(1307,572024230469492830),(1308,1044962122512515238),(1309,1121523316177813670),(1310,14362534021),(1311,66497856833787026402869393),(1312,631419243840446821342454792354),(1313,72544367576330079193792656),(1314,8302007728900404797638),(1315,60480052510807),(1316,123709488136340),(1317,1013430327178879174),(1318,118761685827731),(1319,118761685827734),(1320,1117010915222388856),(1321,83015275544584),(1322,140204511600855),(1323,103915996954748),(1324,103915527094429),(1325,572024229798355023),(1326,60480052568102),(1327,72845455265533976401526920),(1328,109413756452999),(1329,1144046262788087982),(1330,314470321470415540720478142508),(1331,56631157776422),(1332,127005942497455),(1333,91816603738210),(1334,572019281996062758),(1335,76775681939149551442460846),(1336,828759099332362397),(1337,572024780225306694),(1338,69827377872990),(1339,8892344072205848141984),(1340,8302021240249377882269),(1341,563017031214735420),(1342,1071983720075149383),(1343,105011884302430),(1344,9408965505607322239154),(1345,1144052858179518559),(1346,576949881743031782161312530582),(1347,1085495069049110703),(1348,7583858705),(1349,62126970707985),(1350,101167016566944),(1351,1139531664353304724),(1352,1139543209225240736),(1353,130298906689572),(1354,139104060448956),(1355,140200082030758),(1356,123709958054038),(1357,544759510679549845812714504325),(1358,17614096554156082120596519043035627536),(1359,1139548160853319868),(1360,139103322169540),(1361,69827377684542),(1362,1080981565830127687),(1363,1044962122310688903),(1364,76472970634684755369803936),(1365,572025879736934494),(1366,9408911461310067622054),(1367,13221101576),(1368,69827377856604),(1369,9408852906269715120199),(1370,1085494519158849702),(1371,8449626707038779580580),(1372,43985028849681),(1373,454892702778335252),(1374,1040432680938946695),(1375,1130533264211607716),(1376,9372026932528314458153),(1377,56630687973398),(1378,60480052453414),(1379,8449437547608159715461),(1380,131403989008559),(1381,1148557005549879471),(1382,53329065574417),(1383,76473819184912146277613718),(1384,572019281995628561),(1385,1085498366040080493),(1386,9408852906269715611798),(1387,6789077428895793078366),(1388,572019282331623472),(1389,828753599424872499),(1390,62129655119889),(1391,66497856797758229383905413),(1392,56631627399206),(1393,56631627538470),(1394,8486358059002610696360),(1395,1139531664621674661),(1396,17114243222),(1397,9408978992213794398370),(1398,1148550412103983266),(1399,6494006103054195196039),(1400,855785096216764551),(1401,1139534415280095380),(1402,139100905914530),(1403,1135011022027219100),(1404,9408924974859943280809),(1405,140203706007731),(1406,1071984270167023814),(1407,69827377872958),(1408,1148550411030200482),(1409,9372085538152712339582),(1410,16711876789),(1411,68725987065885),(1412,14647138180723541983236),(1413,14942340133497879494722),(1414,8855473082259450224692),(1415,1148557009375518910),(1416,8892344075504718643407),(1417,626473226597632967273738862802),(1418,20856405592772658254225414),(1419,30225949706249592599789572),(1420,62125158727697),(1421,846777895888355473),(1422,139099563638944),(1423,1139534413132218513),(1424,120960373129285),(1425,4612194980714644938793),(1426,532369834048249402894339637383),(1427,846777897163571333),(1428,563009333827960868),(1429,62128917086216),(1430,1080994217999302821),(1431,968389381894357087),(1432,16711868600),(1433,140204712902846),(1434,76472970796818191319736488),(1435,102266460979345),(1436,123314603042287727034376258),(1437,115461875015701),(1438,508967237811044429),(1439,118205084082217),(1440,17594132267013),(1441,53332488708128),(1442,7584178224),(1443,59928753053766),(1444,572010485097168925),(1445,12617949348),(1446,1080994217999442092),(1447,77078171589914098054824056),(1448,9335043392732535292066),(1449,19949194611137382822494212),(1450,108313439338637),(1451,108309143920676),(1452,125358017388709),(1453,67623992074276),(1454,3221561380),(1455,138553766846531),(1456,1085495065357181009),(1457,9408979024650863870072),(1458,990910679371653253),(1459,5839044627),(1460,572019281996062790),(1461,69827176046639),(1462,62870636594536924620849285),(1463,1144034165945630846),(1464,130299712094288),(1465,8523595835),(1466,2147549191),(1467,7584178256),(1468,6912925715),(1469,9371914346387263750270),(1470,17114808542),(1471,16912310332),(1472,17114833118),(1473,572025879736918076),(1474,32038784983802034472189980),(1475,69825296998447),(1476,120960776290325),(1477,125357547167876),(1478,68916889231285583149793437),(1479,16912310364),(1480,68725651243067),(1481,68725651234845),(1482,9999482888),(1483,131957302001805),(1484,307042983687519092713074475052),(1485,90712930852872),(1486,33853833920188962826453008),(1487,20771337619641134942900394858547036164),(1488,13429788193594314162225),(1489,12617949332),(1490,990910128676315293),(1491,6510329948),(1492,548905),(1493,105011884277854),(1494,972895727079120967),(1495,1148550411030274210),(1496,56630687957000),(1497,1135025313731870844),(1498,76472675504793973183782980),(1499,16712081577),(1500,7181320242),(1501,128106796458149),(1502,56631425687559),(1503,59380540940324),(1504,56631426277455),(1505,16980025492),(1506,1139531664151838868),(1507,9408924972660920287408),(1508,59380540940356),(1509,2751774756),(1510,8523702366),(1511,119687567288490562035482690),(1512,16980025508),(1513,454917444944371744),(1514,76170591758970140002320532),(1515,12148064406),(1516,140200350515376),(1517,55531578957860),(1518,20605184100368234123130393486312914948),(1519,104465752801446),(1520,56631627014151),(1521,1148550411634589886),(1522,11207516196),(1523,120960709066900),(1524,14610325770565971460142),(1525,1144011620587798544),(1526,7181475908),(1527,69826370846779),(1528,1148557009375469775),(1529,1148557009375166637),(1530,1482909),(1531,15053047628335000698926),(1532,69825498677280),(1533,2271899778577775274351287710793772),(1534,1026920227353051177),(1535,5369266217),(1536,77077913146316737397620768),(1537,981902380337037398),(1538,13221101609),(1539,103366442483887),(1540,103366241157295),(1541,1148548762098712766),(1542,74961592143371466978656376),(1543,122060220711062),(1544,91820294217736),(1545,13221019656),(1546,8781690634858913194150),(1547,138003475005636),(1548,55530034888709),(1549,56631627382820),(1550,1139547059999326328),(1551,131400163344478),(1552,999917878961684551),(1553,8191327264457340747784),(1554,60480052543575),(1555,62870636594536924620898437),(1556,1026939476390346884),(1557,60480052568151),(1558,1139543212245352635),(1559,9187505472788638302376),(1560,76473782548131927001776290),(1561,121502545199136),(1562,1148557008368713906),(1563,563003286043754525),(1564,1026940575633998021),(1565,8412697201091672653972),(1566,122408425186410819356295234),(1567,119688342092277903713206338),(1568,136903963369620),(1569,52231030439944),(1570,136901345706117),(1571,122602056712224),(1572,122603130593312),(1573,132503634845858),(1574,53332622442513),(1575,1080924390957080656),(1576,8265123243004034801759),(1577,103366442524835),(1578,1130504673687797908),(1579,436893149622231072),(1580,14462706768234515324934),(1581,999917328870326343),(1582,999917328869679127),(1583,309519165997544756919495245870),(1584,99515802632220),(1585,101167217795100),(1586,1080983771162443888),(1587,68726725247067),(1588,508966138030718993),(1589,9408965509455546138830),(1590,4685981960860659916841),(1591,1139543211641315501),(1592,66498484090639526938181777),(1593,1148555360107741359),(1594,140204713058509),(1595,108308808376356),(1596,53331616104480),(1597,69825095983174),(1598,8855400979033330728992),(1599,846776247694688413),(1600,68726255534157),(1601,130307430326404),(1602,56630218186820),(1603,463924644199129120),(1604,56631426162767),(1605,7248584771),(1606,88255274414892394825711620),(1607,14462814868921438027822),(1608,53331683303456),(1609,101167016566953),(1610,68725651431484),(1611,131407076188294),(1612,14966907031),(1613,119859250946199),(1614,53332488675360),(1615,6510329873),(1616,163421989308510940700633776132),(1617,101166210342935),(1618,572019282331623504),(1619,113261375840399),(1620,122607224676495),(1621,563012083211083824),(1622,76473745600622027148558484),(1623,1139548160853319900),(1624,1148550411634221218),(1625,69521536635570077949935753),(1626,262470492332655769768214151186),(1627,69827377766429),(1628,119687567256963715040862274),(1629,7969961822626411495574),(1630,62128917282833),(1631,8486475169637499846790),(1632,51682885648403),(1633,62129319985231),(1634,1476534280),(1635,8560329705967418114056),(1636,68915560935102388437680260),(1637,6788865741569619705919),(1638,69825901322327),(1639,8892375604550803300525),(1640,6493974569610265034833),(1641,572025879736918108),(1642,136905372786872),(1643,7584096343),(1644,1085497268072390820),(1645,136905372770488),(1646,815243901531111464),(1647,1148538315932745878),(1648,1085498367919128657),(1649,1121497473560002600),(1650,1148548759615373478),(1651,13503584176538181550119),(1652,1148557008636911784),(1653,7010591492807189626888),(1654,17114833053),(1655,57430765635247113562521640),(1656,1026920230775914596),(1657,572019281391935567),(1658,262471701406067351385574752260),(1659,9408978992763818672301),(1660,1144006670839177256),(1661,123709823836308),(1662,745559),(1663,1035925232349929606),(1664,16711950517),(1665,7583875089),(1666,118761685827719),(1667,563012082338471968),(1668,136905372401833),(1669,53332488618013),(1670,2147647505),(1671,29139205857302),(1672,53329870954518),(1673,8117513249521168261254),(1674,1148550411030347951),(1675,7584096323),(1676,69827377520690),(1677,1148555360108077278),(1678,69825498636355),(1679,8302034753247350358097),(1680,544759511306622050728527675525),(1681,5839020054),(1682,69827377872993),(1683,1148548761964372158),(1684,1148550411231813822),(1685,463926291520200745),(1686,548872),(1687,139104060407965),(1688,9408879933364501004454),(1689,139104999932061),(1690,76473007712836431771902100),(1691,9408924972660920205478),(1692,1040457421158686884),(1693,139105000063149),(1694,1148557008569884834),(1695,139103322169477),(1696,8302034751047723122833),(1697,972895731106570390),(1698,1121499673456427156),(1699,118761350340756),(1700,131398552535110),(1701,1013431976445870237),(1702,136905372786904),(1703,136904701681880),(1704,1013431976714698909),(1705,1013428677173084308),(1706,999917878962176135),(1707,122608030015634),(1708,8191327264457945694343),(1709,72846340682231216505757705),(1710,9335137996365948010660),(1711,972895731106242695),(1712,6308945987),(1713,14026326084),(1714,62128917299217),(1715,596758434119240263244606505128),(1716,1148550411030487230),(1717,1013431976714756256),(1718,1130525566757953671),(1719,1013428677508309140),(1720,72846082666534655126773920),(1721,1013431975908999325),(1722,1085497268139327657),(1723,68725986533393),(1724,1135026966690889852),(1725,140201759989950),(1726,549710667370013849059780083844),(1727,139104060408019),(1728,139102718140621),(1729,62129789337617),(1730,1135039063399170237),(1731,69826572509251),(1732,123153825849411),(1733,121502545084448),(1734,62871706577752443885592712),(1735,69825498677277),(1736,8892393620597439586480),(1737,8892393620597305114799),(1738,1117020816129425449),(1739,69521425955105635693084806),(1740,8892267480221159096456),(1741,999919528296767638),(1742,8523427187534893187208),(1743,91816133935174),(1744,1148557009375502556),(1745,13503584177088541343783),(1746,140199075299478),(1747,116011228922006),(1748,1139534415280095428),(1749,140204713017569),(1750,1040432680939102358),(1751,56631359102998),(1752,1148555359906701527),(1753,32040297616812779986280454),(1754,98967322140813),(1755,10847149439983603220486),(1756,127008962560169),(1757,563017031214538822),(1758,136901345706141),(1759,99516138307731),(1760,1148557009173708962),(1761,9335178522162974015650),(1762,9335133486711153532949),(1763,3557007382),(1764,2150175605558518084890695901233196),(1765,6789194545579406041221),(1766,563017029805056045),(1767,53332622835729),(1768,8449626711987856973988),(1769,563000534513369133),(1770,131957436235919),(1771,138001058750624),(1772,62128917299229),(1773,139652338819167),(1774,54432134520854),(1775,6510272553),(1776,1144031959606591520),(1777,138003474841748),(1778,1148519072197394567),(1779,572024230469492833),(1780,572025879535558743),(1781,563003285104230429),(1782,15944260919304),(1783,8560329705974331129990),(1784,131399223705680),(1785,8560329705974331154566),(1786,120960775135253),(1787,563012082606833700),(1788,1044962122311188615),(1789,9408979020801499439266),(1790,1013430876934627488),(1791,572010485164728352),(1792,8892344075503711551645),(1793,2515281262251981717995589676318748),(1794,6510329936),(1795,62127776063527),(1796,1130504671607119966),(1797,140203236147369),(1798,999917878961578119),(1799,2292162378722577750530310229311524),(1800,69826371084375),(1801,8523726935),(1802,76471790025011701868167220),(1803,2576128491667288936085707345477676),(1804,124809335308436),(1805,53332622811168),(1806,1121523861839069224),(1807,6198813155830516449320),(1808,12876304794493026664514),(1809,262463237744553761983627837444),(1810,56631425810439),(1811,1652857348336697348),(1812,130857387729065),(1813,8412679160296561352741),(1814,1134986279256858705),(1815,72240992499850645983035528),(1816,544759510679549845812714553484),(1817,66498963705999737574629509),(1818,8892402627796626940069),(1819,1319590975911280644),(1820,32038674249289998237229062),(1821,62129789739056),(1822,1008926177124515936),(1823,262470492037476332790507159556),(1824,53332153065540),(1825,855787295105851537),(1826,122060287959187),(1827,8560118009301034123397),(1828,8744747577974843482260),(1829,262472305979671133941301526556),(1830,549710667369995814319500083332),(1831,8707908163811694452869),(1832,9371756706103030153236),(1833,572024230469533775),(1834,103366241099940),(1835,119687567288493311217205314),(1836,9408965508355497230498),(1837,1022421581635739802),(1838,572025879736934462),(1839,1071983720074371111),(1840,564568365803740094410720460841),(1841,6308946002),(1842,8523538514),(1843,454892702644117512),(1844,104465954152614),(1845,463926292795170823),(1846,71939609680754859896504328),(1847,101167016542358),(1848,572025879736934497),(1849,5838635015),(1850,1148550411634647206),(1851,2040033),(1852,55531914371117),(1853,2150158270771006118244577354039340),(1854,14462706743492684611590),(1855,62129655373895),(1856,138546988802140),(1857,1013430876934635665),(1858,32988905898013),(1859,851249057237966949),(1860,10804707336),(1861,490917101146767368),(1862,572013783833829438),(1863,8892371099300029391014),(1864,2150190453584401461496005454520324),(1865,69825297096763),(1866,1148550411634647238),(1867,7342659923133277651031),(1868,589329282504707858800415850583),(1869,55531914207237),(1870,62870046285209169761992837),(1871,238718270792957957),(1872,126457663250599),(1873,279808000370424893023302664236),(1874,486445391383273513),(1875,4612194981816908029993),(1876,69827377856572),(1877,508963389251969065),(1878,101167217688724),(1879,255045269358210324930184134660),(1880,21104030009139818081447655068085469228),(1881,53328260268040),(1882,572019281996062807),(1883,14610330271413866733609),(1884,8412706208290927378564),(1885,631424986754742960976786276558),(1886,855785095410483208),(1887,62129655357488),(1888,62128917282845),(1889,126457663250575),(1890,5369282577),(1891,53331481591816),(1892,140199679279254),(1893,1026908683487707188),(1894,68726725247027),(1895,1143995677669294132),(1896,71335072983970160288530573),(1897,12752191651),(1898,238715522013962260),(1899,15089733919010300411908),(1900,1148555360108077246),(1901,47833319546887),(1902,490918750682685448),(1903,9335183037310225391812),(1904,1085497268072390852),(1905,54407786769205916978675764),(1906,626467786025566774630070681732),(1907,14362804387),(1908,262474421489161483201370275844),(1909,855787295642746929),(1910,9408979020804318355618),(1911,69827377356839),(1912,5132068672287477190466749028606100),(1913,563000534983155748),(1914,1035947774888738918),(1915,1148522921024987298),(1916,1148517422124515488),(1917,1144018221348667420),(1918,981897982156111924),(1919,9408852888674442166429),(1920,8892375604550803234985),(1921,8892375604548789969060),(1922,43985162919943),(1923,981897982156013608),(1924,5838905373),(1925,1040457421158785193),(1926,103915996913826),(1927,5838708756),(1928,1148539962045464616),(1929,125906699329705),(1930,14462711280079942778886),(1931,1139534412125585565),(1932,9408979011457529856190),(1933,9408924974858399776943),(1934,981897982155915292),(1935,9335083949318437355677),(1936,17114243095),(1937,9408924974859943256233),(1938,12819202210),(1939,508963388110798895),(1940,8892371083905927028886),(1941,1040435979876712617),(1942,6641507992001781465140),(1943,1008905832266432608),(1944,12148039804),(1945,4888516330822665503396764843049092),(1946,572024230469156911),(1947,47834259292167),(1948,51132458631176),(1949,76775645059171653082669225),(1950,1071983718196101219),(1951,490925348289396781),(1952,8892344075504718569632),(1953,572024230469533743),(1954,1139515171678830752),(1955,9335137994716076343465),(1956,70126110063690805383889065),(1957,10884056434532395089986),(1958,8892186430823780860064),(1959,76775645027646455489609894),(1960,9408979025751315046562),(1961,32947139568993738032529436),(1962,274855635860932423614562992156),(1963,1085491217603772573),(1964,105011884302423),(1965,6789203551126775898199),(1966,6789190043629247545494),(1967,136904701313193),(1968,9335097462319832473769),(1969,9150598490336890331256),(1970,8892393607403165581487),(1971,9335137994716478775460),(1972,9335083946569658286237),(1973,7010609525906457469073),(1974,122602459422802),(1975,2150175607069896720337864199553028),(1976,1013431426018943123),(1977,62129655373872),(1978,123706400850077),(1979,98965710602249),(1980,1044962114592628775),(1981,9408915964910768808070),(1982,2150158273491163044394182490865668),(1983,7342632901535245418628),(1984,9150566957442246238328),(1985,8892344074404938490016),(1986,136349106503713),(1987,16711983273),(1988,136904567095465),(1989,9187307310002356404276),(1990,1139547053220421719),(1991,846777896827977890),(1992,9335137999111975149730),(1993,53331011706888),(1994,9335178522161833066653),(1995,1139536611148849264),(1996,9335043396581496996000),(1997,1013430876330582176),(1998,55615273684231053313237074),(1999,9408979025751919280290),(2000,140204712886429),(2001,140204712779966),(2002,2292174748450383325177172637827076),(2003,2292174759330531198236552450867206),(2004,8486358061202036637864),(2005,1076464776895651990),(2006,2150098844208105591414070947512326),(2007,1080995317645164711),(2008,9408979020801566539938),(2009,9408979020804653899938),(2010,851279296895164548),(2011,9408979020804250894498),(2012,855787295642869929),(2013,9408979015302934528162),(2014,631419546256495266526410383522),(2015,828760199515127970),(2016,1139537711465832610),(2017,1148557008704086178),(2018,1139515721233277090),(2019,83022792695940),(2020,104466222546977),(2021,140199679303846),(2022,344397161621402962691821436104030589976582),(2023,9335137994713928704162),(2024,9335137996364538552496),(2025,8892407130847169839230),(2026,138001461330070),(2028,105011884179550),(2029,9408979020254427988142),(2030,626468995062080377694524375208),(2031,22542136033287),(2032,9335178533160573698257),(2033,70126220681077909587943506),(2034,139103456428220),(2035,77077581330115491655917730),(2036,436900845666435081),(2037,810740295393345556),(2038,29139474219027),(2039,51682885648391),(2040,1324114368627269641),(2041,9335133490566693347532),(2042,76473450461726246073434280),(2043,1139532215585407016),(2044,6509895700),(2045,2040024),(2046,17114833103),(2047,136905304703072),(2048,2292174759331785761493245459988488),(2049,136901278040116),(2050,16711999717),(2051,16980476061),(2052,828759099332337809),(2053,1148557008704340130),(2054,8892375605649106927791),(2055,1139537710592745492),(2056,990910678431998085),(2057,76472675513805021669228689),(2058,76472675504790675588907153),(2059,139103053307932),(2060,76473450412165205803139229),(2061,4685909895568966672416),(2062,104464745938995),(2063,1040433780048060578),(2064,88859811116179601865359365),(2065,8117414157133615865989),(2066,67405252188283597323616392),(2067,1139536614974398628),(2068,2751643668),(2069,5838807060),(2070,32040002599529584160948228),(2071,10805239828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743026,get4 s2743026 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743026 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f5e28185131e39 0x149c61950318a2e 0x160c0d789d89867 0x17444718e96a067) (w 0x235c37883570c6a 0x3a5e2938fe30d22 0x218a553caa71be5 0x38a2431c399072a)) (q (w 0xca439d4df39e76 0xe8448d4e298646 0x1db248dc19d123a 0x12ac58484770c12) (w 0x247620283aa8c13 0xbd4773902f1639 0x164279dd00f0942 0xa9416045918042))) (q (q (w 0x174c35282e49fc7 0x235c1d6863506ae 0x403e25584af1202 0x3c43d2502f8a76) (w 0x40de0b38120a06b 0x3f7281cc5092015 0x145c7ca49bd937a 0x3f7632d85d29f2b)) (q (w 0x1a8435b8c1f1d31 0x1dc1ed4c1f8d3a 0x1adc5d58c1ea077 0x11845ff8f069757) (w 0x15dc0a78443013e 0x27e2848a950c52 0x1a7c3628c390939 0x21860cb8860983f)))) (q (q (q (w 0xe4a81ec0ff201d 0xe941fa8013002e 0xe5c24e503f8752 0x4c0068c39002e) (w 0x76419f4c3987ea 0x410e0e98e96a083 0x181430d88370fb1 0x133424f88f10736)) (q (w 0x41060c4904091e3 0x3df2821c5dd2085 0x3df61ed83d9073a 0x34b669681171a45) (w 0x2404584842517d1 0x59c0924be9895e 0x40be083902ea08b 0x3012823c1d305ea))) (q (q (w 0x11dc3b6849d089e 0x30162558b0908ea 0x1424216853b020e 0x1f743f087d12093) (w 0x172a825c7cd0fae 0x167c04f8437087a 0x5dc409903f0752 0x24841cd840d099a)) (q (w 0x3f9434f86c5093a 0xd2c28b90070dce 0x27e82384a12096 0x27a825c1771f31) (w 0x3cec07580e901be 0x39f63868e7c813f 0x94c29d8be90212 0x1ec0cb89dd03e2))))) (q (q (q (q (w 0x1f442848ff50fb2 0x19942d887cd0fae 0x13340bb8f409feb 0x1a7c5d589210a3a) (w 0x249448686e7183e 0x3fd41a585172082 0x411c07180eb0942 0x3cec06f80e9013e)) (q (w 0x307e083900e813f 0x3fd629381d305ea 0x1b9c34f84cd1241 0x13a4602504d8a2e) (w 0x252c21689eb022a 0x1f442938bcd01be 0x3ac07487cd0fc2 0x30161a5904c93d7))) (q (q (w 0x154c06f84a113d6 0x27ae79d809f1fea 0x23c62a984a111e1 0x23c4826c4e90b31) (w 0x27ac6028ff50f9a 0x37c250809f0aa6 0x404a04fcf3b01d2 0x392446c88f19e4a)) (q (w 0xf6a46cc34b029e 0x1d641d149eb8236 0x2cac2668a16980b 0xfe41eb4a1780f6) (w 0x3f7e0848fde9c93 0x211441a88412091 0x14a46ec4ff59036 0x411c7fa883b2093)))) (q (q (q (w 0x211479d80df01ce 0x59c41d4ff5813e 0x1b9c46c8de2a09f 0x145c1a5817702fe) (w 0x236450b883a91b3 0x1f3c28b90471036 0x37c25088451fea 0x285e04f87ef1e76)) (q (w 0x177414390431075 0x235a143c7ef0942 0x2fa448084ab04ba 0x39c29d810717d3) (w 0x20d406f88d90f9e 0x3fd62d886650fde 0xa1c40d816d1311 0x1b9c8208baa850f))) (q (q (w 0xa1c3e7834b0a2e 0x285c7fa883b0a52 0x412a04fcf3b013e 0x277c04f42878696) (w 0x132c6a788e6942f 0x1edc1cd8a8a91cf 0x3e6434f8173093a 0xbdc1a585170dce)) (q (w 0x3ffc3eb87fd1046 0x276c3e64a8b91ce 0xdfc0af891f0a2e 0x403c0ec8af51e8a) (w 0xd5c25082f71dce 0x2a2c29384ab11ae 0x247e06f80e9020e 0x33522edc5db1a5d)))))) (q (q (q (q (q (w 0x27c48f8a8b85ee 0x176a48fca171e76 0x239a2edc5170696 0x2532473c4cb1a9a) (w 0x37c473883b02ce 0x16c417b8f8a942f 0x247c79d809f142e 0x247e159878e813f)) (q (w 0x1f9c3e590390fad 0x225440c88d8942f 0x27c06f8a1719da 0x3e525d5cf3b01d2) (w 0x1b0c28b886f1f76 0x1e5c2c9897099ab 0x1c3438b84ab12ee 0x390479b81170236))) (q (q (w 0x127c23a839b1656 0x128422a84cd1242 0x154c07180eb01be 0x21c43f388c50a2e) (w 0x3cec074809f0b62 0x1f2c80549719756 0x2eac676904d01d2 0x2f724b8c9711e76)) (q (w 0x158c70d8045083a 0x236c67e8599024a 0x21c46ed810702ce 0x2c3a79bc4a1117a) (w 0x27c3688f3706c6 0x25c45d58f3b01d6 0x1b4479b889492e3 0x25c447380eb013e)))) (q (q (q (w 0x33525d5cf3b01be 0x276a66ac7d70ffa 0x377c3e64f3782ce 0x277c66a80e919da) (w 0x239e06f88e701d2 0x33561f183e70a99 0x25c479d88e71755 0x212c3f7903891cf)) (q (w 0x402a4b8c8e7013e 0x239c04f884b0fde 0x239c4b8883b209a 0x25c64ed881a813f) (w 0x2eae29884770955 0x19dc33a86110e51 0x18463b68eb7089e 0x436387810d1611))) (q (q (w 0x386c2b18b49179d 0x221c30288608e53 0x2c825e7ccaf0dc6 0x24ac4278eb781be) (w 0x213c6fa82c49e77 0x1cf45fb4df5832e 0x3d1679287b297ef 0x3c927c5c3ab1b51)) (q (w 0x3e561bf868d0c46 0x1f827ddc3b311b5 0x3eda7facced1e12 0x41c6884fb79f86) (w 0x410e78487daa073 0x3b22823cf090f95 0x62c0c48a239446 0x37ee46a8dfaa097))))) (q (q (q (q (w 0x235478c50518692 0x23ec48285030c46 0x412c2a984a120a2 0x10dc1e3504b8942) (w 0x440c4818d0ba6 0x192c3618d1b1f6e 0x125c01d8c829f6f 0x1b9c486869f20a7)) (q (w 0x1f8a82ac5171a5e 0x41661a590579e12 0x359e30d85d51acd 0x415682c905520ad) (w 0xb9282bc1071a1d 0x1a5425450598d4e 0x41764cd8926a0b7 0x417e07481091f59))) (q (q (w 0x1f82830c0e90242 0x418e67690392096 0x4182832c4570f75 0x2bd43f3825102da) (w 0x22f440c83210696 0x3adc41b506190e2 0x154c25084cc9d6f 0xd243f78dfaa0cf)) (q (w 0xd8c78c4dfb868a 0x12846fd88fb0a06 0xbec1bf4dfb8aa6 0x3a3c5a84f198536) (w 0x3a3e1a28c6f1fca 0x41a617d81a505a5 0x1f0a24ac4950b59 0x17b47ca506b80ee)))) (q (q (q (w 0x31bc0d88c1d08c6 0x5ec14f837f1e4a 0x16c41778bd10f92 0x3e561a288031022) (w 0x188c231864d0d11 0xdfc7478f25183a 0x21ac14f81dd14c2 0x1f2407980fb02f6)) (q (w 0x22ac1778bc30556 0x200c40885531f2a 0x1f43fa4f95868a 0xfd423f86a88feb) (w 0x3ec2836c18b031a 0x320c24e4fb1a0a2 0x41c61588c34a0df 0x1a22839c0091905))) (q (q (w 0x41d62188623047e 0x127283bc45b0f71 0x34009839701fa 0x189c81f83f5002e) (w 0x41ee6418496a0f3 0x492829d0530dc5 0x1f3283ec07b02da 0x704571507f9e12)) (q (w 0x3c243f3508185ca 0x42166ef907ea107 0x3b9c843cf251f51 0x1b9c31186a105ee) (w 0x145c2ed834b1a5e 0x336a2edc4a1210a 0x94c5ce508585ee 0x34ce28b8d32a113))))))) (q (q (q (q (q (q (w 0x32bc7a386c5207d 0x2cb659686e49e8f 0x188c33f826d02f5 0x1a8413486e51862) (w 0x12441bf8d4505b6 0xcf459a8a0f1896 0x314c58288031552 0xbf466d834505fa)) (q (w 0xb6c3508b2c84db 0x2cd428984911a8a 0xcf6582834505fa 0x208c4438ea51111) (w 0x23643f34b2d9076 0x3f2618c0df01d2 0x22347d6508b802e 0x2f3a846c25101d2))) (q (q (w 0x20da5e7cf3b0d3e 0x181424e88378736 0x1b9c375908f8d3e 0x24ac06f8bcf0642) (w 0x39ce7398852979f 0x5dc19f83612031 0x1fac2848f090f9a 0x1a5c54986e2a123)) (q (w 0x142479d89430d3e 0x423c3735093832e 0x37c8498321152a 0x1f62847c5091256) (w 0xc841a58af5211a 0x424e42a88011132 0x5dc09380e90fb1 0x3c94625838302be)))) (q (q (q (w 0x2a5437386230d8e 0x423c400807b2126 0x3484550958a12 0x37f43b784651872) (w 0x14241a583770af6 0x30ac5b089849873 0x206c2f6883f143a 0x3c243ec4b61907a)) (q (w 0x425e1a5908f2117 0x401c84ccf090fad 0x222284dc83b0c36 0x37c4f3509d9762) (w 0x10f434449e7893a 0x428622f8f41213f 0x12262d684890939 0x1a2432a904715e9))) (q (q (w 0x411c62550a388be 0x3d92823c3392146 0x428e19c8af51896 0x19446e09075129d) (w 0x42962a08d1aa0eb 0x33a62508fb719d1 0x2f441778b270375 0x20aa853c3450556)) (q (w 0x42ae5e190a982c2 0x1a242ea84432139 0x1ff411686550d0a 0x38f403d84950362) (w 0x1a7435086c50a26 0x2a7c7e78c2d121a 0x427630d87fd068a 0x1a7c1a28b211769))))) (q (q (q (q (w 0x2bd449b4b218856 0x1a7c6999098926f 0x2ed641d84a10c02 0xbd4792816120b9) (w 0x41763fe89370436 0x1f5c1a58f911a5d 0x1ff45da80df20ba 0x118c3fa87a2976b)) (q (w 0x188407980fb1c7a 0x1bac54786c502f6 0xd1417d842b1216 0x24dc10d8bb51006) (w 0x38f23fac29b0ffa 0x3d1c485c5030a26 0xa6c6c98af4951f 0x364e1b28d26976b))) (q (q (w 0x39ca82ec16b11d9 0x39ce162819b1236 0x249c51e8fc71e65 0xbd458f8f25039a) (w 0x3b9a7e3c21b0536 0xbec16950ad85ea 0x42be0c3818b068a 0x3e2e284803b1f15)) (q (w 0xc5c28e8635148d 0x1ff480588891702 0x22547fe88951216 0x41fc7529092a163) (w 0x3c2450b87da9d4b 0x36ac30286ed1d4a 0x285e2848ced11f6 0x58431a81e50249)))) (q (q (q (w 0x20fc5df8317020e 0x206c41e87cf2016 0x36ac3028a170fde 0x79628488ff19da) (w 0x285e83c85411701 0x142447f8ced1b56 0x2c0e58188729d4b 0x20642848c311255)) (q (w 0x1f848468844a167 0x34cc215832115ea 0x20b428486c50dce 0x42d640788b110ca) (w 0xd1434e869f0911 0x189c54a86e30692 0x142485a8c65207e 0x1f9c846884aa16b))) (q (q (w 0x34cc215832115ea 0x21c445e85090dce 0x19746c9508d9032 0x1f8478488449b27) (w 0x42e61a58345216f 0x48c0af80ff0ea1 0x23643f04751824e 0x3c943a880df01d2)) (q (w 0x2a54314880f108a 0x1424373807b0d42 0x34d45e250bb905a 0x34d628486e70d3e) (w 0x196c0ed83c30ba5 0x76c177908683b7 0x34d407d80f307d6 0x1a84363822d2176)))))) (q (q (q (q (q (w 0x2a543738fe50c52 0x76e284880f2172 0x944074905f0245 0xd1457a87e71096) (w 0x21c445e83210696 0x30c43a84d359032 0x1a8440c884b1e4a 0x1ec69a8a950c52)) (q (w 0x1d464198509211a 0x23fc43785e91e91 0x23ec19c890915ea 0x3f2a618c5092016) (w 0x30c469ac18b0312 0x33b447f8a171863 0x420a50bc5091b56 0x2bc41f24f499eea))) (q (q (w 0x1fb44838acf01e6 0xbec21582ab1f8a 0x1b44581884b1d9e 0x6b435082d29607) (w 0x3b3e1a282fb0856 0x23ec6c98d3515e9 0x34407e4d938a12 0x417e2ec8fbc9f97)) (q (w 0xd14834862f1529 0x21ce28488730d42 0x24aa841c2ef13e5 0xd2c3eb908781d2) (w 0x86c17b8f2506fe 0x208c3fe89370516 0x1f4c34e82caa11b 0x186c6578cdb121a)))) (q (q (q (w 0x58409342cb8bc2 0x1a7c7c547d381d2 0x2a5437386212173 0x15ea61cc5091872) (w 0x1b9c7f090bb86ee 0x360485d840c9fc3 0x3f8434f8f8b092e 0x36a261cc5091872)) (q (w 0x198c3444f8b8d3e 0x132c61c8a209fc3 0x42f651082fd2177 0x32b285fc5e11421) (w 0x3e2a656c4cb0a12 0x142454a86e70b3e 0x41e46bf8da89f17 0xe5a6bfc509207e))) (q (q (w 0x146400990c187ea 0x36a450282210d3e 0x1466284903f1afe 0x28162658f8b1421) (w 0x2e625ecc2f517b1 0x250c5df839d1cf2 0x2e662bf81971a56 0x35fe14d905117b1)) (q (w 0x208a7c5cc6f16a1 0x412c44450c3a096 0x205a7dbc4a11f6e 0x2b8c466825b1782) (w 0xa94013870f1856 0x250c16286990196 0x163c30289050642 0x15fc0cb8e6b1a56))))) (q (q (q (q (w 0x221a40bc6ed12d2 0x430c7db88172096 0x37ec674883a92d3 0x289c419496992d2) (w 0x11dc3208b9899d3 0x37ee4668c2b0d32 0x209a7dbcddf19d1 0xadc6ef90c3813e)) (q (w 0x3b5c5cc4fb79f6e 0x10041d0853107c2 0x2cb46958e6b1bf6 0x225404f841b1112) (w 0x222c4118bcf1216 0x19943688fb710a2 0x422a596c2b712d2 0x235c1ab8fd51a66))) (q (q (w 0x237c46681c101fe 0x225a46bc52714ce 0x228c46b8b99813e 0xadc4b48b2d110e) (w 0x429c8268c6e91af 0x3ec83d4b2d9096 0x10ac59086eb0d3e 0x5b43ed4b21868a)) (q (w 0xa7c04f8b60979f 0x2c826fdcc9f0f5e 0x2e52590c59909d2 0x13345904ed782da) (w 0x149c35584a11bf6 0x25a64b488d7165a 0x27d2590c1610249 0x37ee06f8b2d82be)))) (q (q (q (w 0x208c41d8f2f0f92 0x235c36889690ffa 0x13ce279856492d3 0x37ec6784fb7889a) (w 0x20f441286d11d96 0x235e33288d712d2 0x358a4b4c16d0f95 0xe6c81f90a30766)) (q (w 0xd146b38489115e 0x1a7434f86c50692 0x3684657890d1032 0x13a464e4cf18c36) (w 0x58c3f34dfb99e2 0x33c428b904b1d97 0xdd47694cf19bf6 0x1bba6fdd0a30d12))) (q (q (w 0x401c6fd844308c6 0x1a7c30d89e7207e 0x1bc431a890d0d8a 0x32bc35b86f506ae) (w 0x358a377ccf10a4e 0x312c1cd8689143a 0xd246b387ef0912 0x1a74486861b068a)) (q (w 0x1bbc65786c70d3e 0x32bc35b86f10c6a 0x3f5a377ccf10a4e 0x25a428b90a302da) (w 0x5bc3d549e78a2e 0x5400580110f96 0x18d4344829f1f9e 0x279c54f86b70de2)))))))) (q (q (q (q (q (q (q (w 0x1f2e28b85270c36 0xd143f790a31df9 0x157422187ca93cf 0x149c37784e90ac2) (w 0x426a377c8d719e2 0x1bbc41188d7213a 0x1f2e146822c8ddf 0x20b44198c491e21)) (q (w 0x218484948d78da2 0x358e3028cf18642 0x19c26b3c3171095 0x20fc6b3863503c6) (w 0x20f43f7884b2016 0x181446b8d63108a 0x359e0b187cc91af 0x58c3e74dfb8696))) (q (q (w 0x37ec6b18f118696 0xd2c83f48d791ae 0x3fc40f54d639036 0x64c13e8bbf03e2) (w 0x1cbc5e68b730e7a 0x9445a4876907c2 0x1fbc1a58af50f9e 0x358c6788845107a)) (q (w 0xfdc3028563042e 0x2f3468e824b0c5e 0x1f620f5c8d70a4e 0xc84430834b02c6) (w 0x18140f58dfb1e22 0x20cc79d884a83d7 0x28dc86148d79146 0x27c5864cf1905a)))) (q (q (q (w 0xc8479d90929ac7 0x149c3788cf11ac6 0x1b8c34f86b711ae 0xd1419081eb11e6) (w 0x147438541eb8dde 0x19761b2865d0e0a 0xae59b80ab0055 0x57c0b784430f5a)) (q (w 0x19744fe85610aba 0x1f3419c834915ea 0x13a425087eb1fee 0x3bd2055c5130a2e) (w 0x3bf45b788171f86 0x383a0b7c73307ea 0x2bd434b82a504a2 0x212c46281971286))) (q (q (w 0x3ff4451881910e2 0x149428f832102de 0x4184425465d8a4e 0x25ba0b7c16f1ffa) (w 0x3bf44a188610d26 0x23ba40bc73318ca 0x65c4a182c5022a 0xce40158af491af)) (q (w 0x1ebc3f7802b8692 0x116e221884508b6 0x200444e802b20ed 0x5bc40b845b11ae) (w 0x15842ae815f0886 0x2ac1a283210cba 0x13a428b85030a26 0x3272015c6ef03d6))))) (q (q (q (q (w 0x23ec3e684e902c6 0xbbc59a40ab99da 0x28dc413809f02df 0x20cc41686e70d6e) (w 0x7ae25080ab13fa 0x13a428b8d670ac1 0x128405589fd03d6 0x116e75b892a83d7)) (q (w 0x1a7c22d816f1095 0x1bac37388a30c0a 0x5be0f5904d11f6 0x149c44e8a371731) (w 0x358a32ec6e70d6e 0x1bac302865d08b6 0x1adc29386f10d3e 0x404c0b4445b8dce))) (q (q (w 0x37c3ef815f12d2 0x200c37a83570c02 0x1b9c34f86b708b6 0x149c0f586ab0942) (w 0xae377802b02de 0x2f3c31b816d0fc1 0x4134015416f813e 0xd147fa88448057)) (q (w 0x252a0f5c6ef118a 0x19760f5845b8a52 0x18d4337855b0b31 0x1f7e4798605062e) (w 0x1f7e3ef834b1d95 0x145c0b18ffd1fad 0x19743ef85171d96 0x2ac41941eb83d6)))) (q (q (q (w 0x1b0c82686e68157 0x31a43e3465d83d6 0x23123efc8c51582 0x23c43ef481788b6) (w 0x206437586050c52 0x1f7c28b8eca8fbf 0x2ac32e881702be 0xae01586ef03d6)) (q (w 0x2ae7848cfd1c05 0x15845e68d1d0da2 0x149c2b182171c36 0x27c5868e1283d7) (w 0xb020f5c34503d6 0x1bc44808693022a 0xd2c190852702de 0x7ac1a28f11068a))) (q (q (w 0x3e720b7c6ef0056 0x23320f5ca370d22 0x180210bca370d22 0x13a4373869f1056) (w 0x149c35584a10ac2 0x169a015c16f0056 0x774172416f8c0a 0x197660b86e68c03)) (q (w 0x20ea015c1670055 0xd2c3eb83451e12 0x3ff448547df8056 0x1f7c44a86c30dce) (w 0x42ac41d48178056 0x28da46bc02b1e12 0x1adc04f88890a76 0x1bbc015888f0dce)))))) (q (q (q (q (q (w 0x145c40188170fbe 0xae01588d70fae 0xb9a377c6371c25 0x13ca3efc2a301fe) (w 0x42c08644f388a2 0x388427d410b9612 0x13ee28b8ef0821b 0x2d0240bc06f0bf9)) (q (w 0x1bc4e848d780de 0x18e41dc88f880df 0x24065e688bc91e3 0x18144b7c0df103d) (w 0x1bc412e86449583 0x2d062a9802a9613 0x16b42d785830bdd 0x7c41cd8605031e))) (q (q (w 0x9fc03c8ab90cee 0x2dcc08586109573 0x2f3e38487589733 0xecc34a8779095d) (w 0x13b42b04c17919a 0xf842fe812498cb 0xaac5788ace98d3 0x2bc614c81fe959f)) (q (w 0x158c2b084ed1671 0x3b6076891a993b 0x1db2678c35b0ded 0x1a4423b872d14b6) (w 0x34765e688cd182e 0x2292304c3af0c11 0x313a6b1c5f71856 0x323a627c5f50bee)))) (q (q (q (w 0x30ac571874b04b6 0x841d14c8f9ac6 0x1c5a010c3d907aa 0x16e26b1c0eb01c6) (w 0x418a6b3c6950946 0x252c4224dfb9296 0x2d046fd87ef1afe 0x236c1dc8e029aff)) (q (w 0x158470d8f0919fa 0x1b446b089010ac6 0x386c68e4dfb9afe 0x212c41a8b4103c2) (w 0x410a68ecd7f1bf6 0x406c0554d7f99da 0x158470d8d7f115e 0x229441f88590ac6))) (q (q (w 0x2ae04f86d11a3a 0x16464e8819d0b21 0x3c62055c5290155 0x3cc468ec3451f8a) (w 0x2d040558d7f8da2 0x2b3c54986e89bf7 0x63c44e87950afe 0x3f145e88f1301e6)) (q (w 0x37ec1a28bc30fda 0x241c178856109d2 0x2ac3688f311682 0x2f42549c5291296) (w 0x34744544dfb835a 0x2a4c7e086d11e62 0x2ac3688f311682 0x2ae0b385291296))))) (q (q (q (q (w 0x2a4e20484050b4d 0x169a5a0c4e90dcd 0x40fc00680130732 0x1dbc6c08433002e) (w 0x186c14d8d750d0a 0x383e1d989989b03 0x2d82710d0911035 0x425c5b0c7ef1896)) (q (w 0x42545b043398672 0x1aac19c86e70d8e 0xce60158e210a12 0x40fc22f904713cd) (w 0x401c1a48489074a 0x1a7c34e890d0c36 0xce42848caf0d8a 0x142410743398056))) (q (q (w 0x2432107c02b0672 0x142419c820f068a 0x33b483f420f8056 0xce6413881b19d2) (w 0x289c42590b31145 0x1f6a0f2c0ab03ca 0x24ac06f80e911b2 0x794402883f112e)) (q (w 0x79619c802b0a12 0x42d24f3cffd1d49 0x279c3a886ef03b6 0x48c0758b9883b7) (w 0x1d4603d810719fa 0x1d425b0c0e91f59 0x279c457842d0a76 0x216445288a9107e)))) (q (q (q (w 0xac10781e503b6 0x142484141db8672 0x3e6219cc02b03cb 0x57c2d58187059e) (w 0x3f9470789f50736 0x1fec67480df068a 0x23fc35585ef0672 0xac0ed8509068a)) (q (w 0x3c94467420f841e 0x18a406f812301fe 0x201403d83390ff6 0xd1454a820f104e) (w 0x76e0ed802b0a12 0x113c0e38029162d 0x383c4c28a1303e2 0x83e1d98b7900f6))) (q (q (w 0x1f4a19cc43b0181 0xc8c1948e3900d6 0x21440f080e91ce6 0x1ff468e43299116) (w 0x2b8c12d83288ea3 0x1d4441d857f184a 0x221c3fa85170fae 0xca605581db0d56)) (q (w 0x24da3a8c8191e91 0x142425087f59f8e 0x23fe25090ad056e 0x212a4f3d0af0fdd) (w 0x34747e34b999a3a 0x23fc4f389370942 0xca6194850903b6 0x223c1d98b692161))))))) (q (q (q (q (q (q (w 0x42da47fc0ab110e 0xadc7a48f171d6a 0x203c75a881899d3 0x2112674cce91c43) (w 0xf8c4394e739d6a 0x2c0e284884b1606 0x10ac0798acf07c9 0x3f1448387ed10e6)) (q (w 0x2c0c73982ef1786 0x30c42848e2119d2 0x228a483c6ab11fe 0x30c4483889d0dde) (w 0xca40ed86ab11fe 0x23fe0388c188653 0x241e08483bb095d 0x3aba567c4791981))) (q (q (w 0x2192581c3b316f2 0x2ed47a34c199b0e 0x186c2f18509121a 0x285a5dac6651f2e) (w 0x30c63558a179b26 0x2a3a660c6ef111d 0x186c14d8d751b22 0x2ac8584a8f8bc6)) (q (w 0x2ac547888f0dde 0x1d445da8c30951f 0x212a3a8ca27151e 0x14243558a171d9e) (w 0xca43a88a8f176a 0x1bbc4224a1783b6 0x2a3c5da85091d9e 0x76c1948a170ea2)))) (q (q (q (w 0x201478b90428653 0x2424604822c8ea3 0x10ac35086c720d2 0x76c3a8883f068a) (w 0x2ac4448509100a 0x41c59041db8652 0x272a50bc07b0ea3 0x3f0404f435d86ba)) (q (w 0x2ac3fe81db0056 0x2ae30484ae8057 0x1272304c09f03b5 0x91c34f862f081a) (w 0xd145e2842b0dd6 0x2b9c5a849cb8a12 0xac0f28608951f 0x2a3e4aa8a8e95cf))) (q (q (w 0x1fde3fb89d30e29 0x3e2a0e5c25b0395 0x2024e9c229044a 0x3a3c0bc8e4700aa) (w 0xbec286829b1252 0x31bc4e981cf13ce 0xac28481db0bba 0x73e5738609056e)) (q (w 0x14344e5815f1055 0x73c57386090056 0x74c1788e68839f 0x14363fb873a83b7) (w 0x1fea415c16113e9 0xac3048509068a 0xd8454747fb839e 0xaac5e882ef19de))))) (q (q (q (q (w 0x274e08381229397 0x3ec06f902b1395 0xac30485090ff6 0x1fee30486d11e62) (w 0x1822405c1b51015 0xac28487fb1d9e 0x176c2f5402b839e 0x208c41782f70d62)) (q (w 0x176e6ef81cf8056 0x1f5a304c527042d 0x17ac84685170fa6 0x224417b807b0d62) (w 0x73c01585db110e 0x20ec6ef881a839f 0x1c4c39f41cf839e 0x17f463283e08bb7))) (q (q (w 0x227a3e9c12701ce 0x42ec41747fba11e 0xac3fd49cb8056 0x1fee0e789cb217a) (w 0x73c3fd90bb108d 0x1f4c09241cf8056 0x14a42b18445089a 0x20bc3f1807b02da)) (q (w 0xac4488869116a 0x73c13681cf1006 0x230482487e28fa7 0x283c401802b1122) (w 0x7940e787d30bd6 0x419c82a41cf839e 0x3e520f2c02b108e 0x27a0f2c1e50056)))) (q (q (q (w 0x376446047d39006 0x149c01587d30fc6 0x3f0c7fe8b628fa7 0x73c0f287d31192) (w 0x79601588111122 0x252a3e9cd4716b1 0x9b404f47fb93fa 0x9b419e809e84db)) (q (w 0x1f8a0f2c1cf03ca 0x1034317426d9e1e 0x73c841809e867b 0x197a0f2c1e50a12) (w 0x9ac2e489cb8872 0x1c1434f8fd50986 0x25e41164a8f8e06 0x1b243658a870b96))) (q (q (w 0x192c65887010d3a 0xc845bf497986c6 0x15140bc8b810706 0x115422c888b0f7a) (w 0x2d14627827506c6 0x2b9e43d88bd1162 0x15da5a2c2f10401 0x26c41bf4b5982ea)) (q (w 0x2b9c1778cb108e6 0x22f4452880906c6 0x22640cb858896c7 0x2b9c4bc85d516ff) (w 0x2ed645e88a51012 0x313a5e2c5451531 0x2b1a618c8b108aa 0x4443c28c6581f6)))))) (q (q (q (q (q (w 0x25e2637c2ab021e 0x22f44048ae70bba 0x2b9e5da8829114a 0x2b9e5738b631081) (w 0x2d8e2fc85f70b71 0x11f42a284bb075a 0x328603d8ca0976b 0x32825dac4c51769)) (q (w 0x48409283b701c6 0x344c42085b90b76 0x2e3c27484f50fba 0x17dc10a8b811172) (w 0x12c407f885d0bf2 0x2ed444581670966 0x43c08887850036 0x85643d88bd15ce))) (q (q (w 0x17dc1b18a6b05d5 0x2b9c10a88bd0bf2 0xeb40e08cba842b 0x17e42fb85b90b76) (w 0x24842748b8e8963 0x37c3ee822108fa 0x29ae0b381211b8e 0x3fc5358c6f1081)) (q (w 0x29ae08781110f0a 0x4945f683cf11f1 0x3fc0b38a6b1132 0x2ed444582150962) (w 0x2b9c45e887b0bee 0x91c33c862e842b 0x26dc48287a90b42 0x3fe2258ca0f15d6)))) (q (q (q (w 0x1dac34d45a1857a 0x274407182b9000a 0x7c413a8fc9024e 0xbd4414807b0b42) (w 0xc8442e83df06c6 0xedc2fa85fb0db2 0x22e42fc85f70b72 0xf7e5738215117a)) (q (w 0x8541ef82ef1081 0x14745a0856087bf 0xf7c36183211702 0x414454f45a1917a) (w 0x252c43088b11132 0xbd428e88411052 0x20242fa8b8105de 0xf7c2d088bd0d86))) (q (q (w 0x12ea10ac167042a 0x222a1efc47d098a 0x22f443d8215176a 0x369c25e421595ce) (w 0x17e63268afc8b43 0x2f32317c2f71461 0xbd441489db02ae 0x19e42fb8afe8cf3)) (q (w 0x19e645c8a9901fe 0x3dc0bb8331093d 0x2d94420832d0fba 0x44425b87850642) (w 0x1bcc1ab85a109d2 0x17ec2fa86d91d02 0x19e472288b90bee 0x564090433187be))))) (q (q (q (q (w 0x131419844b782ae 0xdfa198c87b042a 0x34fc3c241f383e6 0x21ec54c8111021e) (w 0x14745e643318662 0x2402198c2150662 0xcc444586ed0a5e 0x107c82d4215842a)) (q (w 0x38a442945a19912 0x139c18981308bf7 0x13fc362847f15e6 0x13fc2ba86c50dce) (w 0x49462e83d88263 0x40408287168627 0x21764e8867987c2 0x1aa2430c2f5124d))) (q (q (w 0xbb2535c18b031a 0x33c1164ae780c2 0xd2437540cf9e4a 0x13140984aeb8c46) (w 0x15045be4afd8a7e 0x1ed40748d0c9683 0x13fc21588390faa 0x5e40af86c515fa)) (q (w 0x2ed651087e296cb 0x2ed482b9003108d 0x1b1427f842b0aa6 0x2d940158b6502be) (w 0x2ed601587f896cb 0x13fc5b283770dcd 0xc847e64b658d8a 0x1fe409380690dce)))) (q (q (q (w 0x10ac41c80e9109a 0x1b1419884ff02c2 0x2bf43fc8b1d1042 0x1a65b28afd0faa) (w 0x2304198c27515a1 0x2c7c54883850f86 0x204445588c91e4a 0x3e3410b4ad19442)) (q (w 0x73c65788c115fb 0x2b4417b88ab1192 0x1b9c1a48b651682 0x1b1427f842b013e) (w 0x20ba215c1e100d2 0x10ac73b8811163a 0x34cc034802b16ca 0xbbc55440698d8a))) (q (q (w 0x27c0e7442b963a 0x10ae58e81cf8856 0xd140d88f250701 0x232227fcbd105de) (w 0x132c45588c115fa 0x1b8c83c8ffd1bfa 0xac2848d33195e 0x1a421584ff013e)) (q (w 0x40fc85085ee8857 0x12244de82f706ea 0xd2457a86df151a 0x1a8434e8b1d00d2) (w 0x122634f850909fe 0x404c1c183310f85 0x22ac46488c11e4a 0x1bac502890d0c52))))))))) (q (q (q (q (q (q (q (q (w 0x1b0c01585090912 0x73c21584ff013e 0x39dc40841cf963a 0x34743fa43318056) (w 0x41743e1442b8a12 0x41c0bb87e302f2 0xdfa244ce770056 0x12240e744ff9212)) (q (w 0x1c4417241cf8662 0x3c941bf8fcf0542 0x2f4415583450362 0x1b4479882ef163e) (w 0xcc428489f28663 0x320c54a433185de 0x43c73783491542 0x1f52244c2b30012))) (q (q (w 0x142414386dfa10e 0x122441c882110ee 0x2bca244c331039e 0x11f42628d3f01fa) (w 0x208436f88768feb 0x142414387f51072 0x122619881cf0912 0x5dc2068dfd07e9)) (q (w 0x2a843fa85090696 0x1b7e00a87f9098a 0x1f524dec4c51871 0x236606f80e911b2) (w 0x20e441088771256 0x7c2495c509137a 0x65c03d89dd04a6 0x1b7c4958488937b)))) (q (q (q (w 0x122603481cf0662 0x150c1ef8e451af9 0x11f42628d3f0a32 0xd2c80a8f1e9257) (w 0x5840b287d50f6a 0x57c09349f3824e 0x20e446c850913e6 0x208403d80691256)) (q (w 0x1b7c24480691256 0xcc60e780690662 0x249c244c0ff1a1d 0xbd446cc36f15ea) (w 0x2c740af8f750faa 0x13fa4f9cdfb1072 0x1b9c31486c71e4a 0x1b7c49589f3152a))) (q (q (w 0xbd40e780691bf6 0x36b227fc5090662 0x1bcc31b88790912 0x1b1c484837f06ae) (w 0x1b9c44286a10d6e 0x1f5428482f5004a 0x21fc58e815f1eea 0x73c19887f90856)) (q (w 0x1f5417a883911b2 0x1fe458e815f1eea 0x2d42012c1cf0662 0xd143f68fc51f72) (w 0xbd40e787f9004a 0x21ca012c5090662 0x3cc41a28d1d081a 0x103400b442b8da2))))) (q (q (q (q (w 0x3914173854306de 0x2c743fa82b3021e 0x2a8421586df1eea 0x1a427f8025098a) (w 0x9619882f5039e 0x4d2034c4390d11 0x407a0e7c14b01a6 0xcc62c185d30312)) (q (w 0x3312215c35b1e69 0x150c6a0448980ea 0x4c629f813089ff 0x172a36fc4b50795) (w 0xe4a3f6c657077e 0x482439c111021e 0x30246cc125003a 0x18473a492b82f2))) (q (q (w 0x141c24b49f39d2a 0x351a554d03f151b 0x13ac1f04ad18d4e 0x10c02285be95fb) (w 0x33ea021cbe1024a 0x43c06e4b1f81f2 0x12ea5a8c4850566 0x625b2c395072e)) (q (w 0x2e9627484f5174a 0x2cf255cc4591571 0xc44540445188a2 0xe0411f822d12fe) (w 0xc461b18473070a 0x2a0635e86bb18bd 0xab259ec0d10225 0x173a156c2fb1362)))) (q (q (q (w 0x3bf25e6c189031a 0x20e25f0c54b0a92 0x11f45354bed8056 0x186c66c4c5d8d86) (w 0x6240088dee98df 0xffc1fd4ca1831a 0x32ee2018e4a87f7 0x1b72674c6c920d9)) (q (w 0x16a2677c49f09d2 0x33ba67dc18d030e 0x32122c5c39b0b16 0x1adc5354c859912) (w 0x344e3618a9e99df 0x6340c3861b0b59 0x350621189109a3b 0xf7a6bac4551bd5))) (q (q (w 0xf242614d7d8792 0x1c1434f86511b0f 0x10bc1e44d918e06 0x39746518a2a9b27) (w 0xc8464a4ca38c6e 0x6340c38a149b4f 0x1e1a50ac5a90c62 0x3b4c07f82f51e6e)) (q (w 0x2c0c5801505da 0xfa26f5c1890022 0xd8c40c8def8a5e 0xebc2574deb9bd6) (w 0x38866f885d29bf7 0x6340c3821d1429 0x46c5578be6942b 0xd0c63f4aaf81be)))))) (q (q (q (q (q (w 0x176e2ed828098ff 0x1592723c0fd0935 0x40fc2d64e6982ce 0x39ce33786570c0a) (w 0x33a61f683e719d1 0x6340c386351ce5 0x319e2758c669ce7 0x3a066f58e770ff9)) (q (w 0x142454a833d0cb9 0x40fc5968dfc867b 0x1424550833d0262 0x1e1c16c80df098a) (w 0x87433290af14ae 0x1ff411181870316 0xac3cd86d11bd6 0x540058e8110d6))) (q (q (w 0x20ac3c3433d8022 0x29ec4008a150bb2 0x1b6c274849901be 0x131419088150032) (w 0x2c19e8deb0ffa 0x1adc3328011002a 0x15d250ac47d14d6 0x35f252bc53f09fa)) (q (w 0x1b3a54ac3ed0a7e 0x6240c58a95152e 0x446f587fd0452 0x1b6c16689d4965b) (w 0x285453586b7165a 0x37ac3fe84c508fa 0xcf619e8321102a 0xb5c06f8f0f0031)))) (q (q (q (w 0x1fe40c3818b05de 0x54008800b067a 0x285485482d8942b 0x2c00c81870316) (w 0x6250ac011002a 0xbbc6294b2d82c2 0x2c50a879b067a 0x2bc219ec011002a)) (q (w 0x2c7a50ac189030e 0x62c63f4af18a16 0x3fba19ec33d030e 0x13e438a84770a62) (w 0x1dec07580e901c6 0x3d6408982ec963f 0x206425081890316 0x3a04435802b102a))) (q (q (w 0x314e00880150016 0x83c4c2866b1455 0x3b243c380ff1d4e 0x6240c583b31a6a) (w 0x205419e87a50fe6 0x44740886b0056 0x83e629800b002a 0x39ca63fcf9b078d)) (q (w 0x19bc303880119d2 0x3a04435802b102a 0x142c63f85d30c6a 0x5dc10788050942) (w 0x440058deb0ffa 0x6240c68c53002a 0x392c6d3814a9003 0x41c67e80910956))))) (q (q (q (q (w 0x14742a08d5707ea 0x111c22c8d730f56 0x195c4008443089e 0x83c4028c7f0ba6) (w 0x62409b81770a16 0x20243f98229031a 0x21ac01588150942 0x4400a800b1d02)) (q (w 0x6366f587fd18a6 0x83e28384fd07e9 0x6343f9cf090031 0x54005833d0f4a) (w 0xd8c382418d8022 0x20062a283c90872 0x15d40bb8dc70031 0x1e9440083bf041e))) (q (q (w 0x3fc1ef84c5067a 0x6343cd85451532 0x1ff400880150016 0x347c1ea48099bd6) (w 0xeb407e839b02ee 0x13f41ef8499092e 0x11f453586cf0a7e 0x8a40058015098a)) (q (w 0x1fac17a89388453 0x314e09089f501fe 0x9419e88090451 0x6343cd8deb0ffa) (w 0x63600580150022 0xe5c1ca8c490985 0x183436b4229831a 0x20261558c34867b)))) (q (q (q (w 0x38f2431c5df10c5 0x1d841de4ce9898a 0xe8c30287591cfe 0x3e9c0c780290b5a) (w 0x8a42ae811507fe 0x130c467851d0f4a 0x1e141cc80ff0096 0x12841cb83950726)) (q (w 0x115403d8587031a 0xd5c4c18b2b208a 0x131424d422980f6 0x27d268fc0df0ec3) (w 0x38f468f812302a6 0x17643c3807b0452 0xfc41f583970726 0x8a62d8818d07ca))) (q (q (w 0x173c2e5826b0cc1 0x347c11485f09a3f 0x6341ca83eb0dda 0x34d60e986650732) (w 0x35126bec4c70935 0xdfa6a2c2ab1362 0x26c461782d3047a 0x1e926d3c2f70556)) (q (w 0x34d403d8da713ba 0x7040ec81d30f0e 0x347c114878906ae 0x6341ca83eb0dda) (w 0x2cc24eec6650732 0x8a42f88d3585ee 0xe541f586ed1a3e 0x369e3328399031a))))))) (q (q (q (q (q (q (w 0x194092815f0709 0xbd449381ff01fe 0x6fc13283571b4e 0x86c68f8229056e) (w 0xe544ee85d30cc2 0x6341f586ed0732 0x28c473049dd8cca 0x12842ef82fd0f0e)) (q (w 0x27740ed87a48bbf 0x1e942ef85f106ae 0x199468f822913ba 0xfc41f583950732) (w 0x8a6376818d07ca 0x3c3417281f31ca9 0x1e820f9c2fb0556 0xf7a2efc2291ce2))) (q (q (w 0x177c53a8e3d0a3a 0xf941f883eb072a 0x8a43d08637031a 0x177c012878a8bbf) (w 0xf941f58c5113bb 0x2f72628c18d07e2 0x158470d8c8711b2 0x16e402681670242)) (q (w 0x180c51b868f0d7e 0x1e1426180ff18a2 0x18dc1cb83950712 0x38f42ef82290f42) (w 0xfc41f283eb13ba 0xfc44ee854f031a 0x8a6376818d07d6 0x1e2a2efc4c5092d)))) (q (q (q (w 0x1474468854f1542 0x1bb41f883eb0726 0x38f2114c18d0452 0xfc411483df1bde) (w 0x6341f283eb072a 0x38f428e83e88453 0xfc4114878f0a8a 0x8a60c683e507d6)) (q (w 0x6341cb839312ad 0x130c07f812101be 0x6341cb83950452 0xf9425d8ce902ce) (w 0xe5411483f107d6 0xb9a114c18d072e 0xd8c17b8b7d0d42 0x180e285849687d3))) (q (q (w 0x2824195819b16b5 0x13d4630849c92af 0xaac35449dd89d2 0x314617f8f5e96b7) (w 0x3c72674c5e512a5 0x27744bb816d17ea 0x18243c78c350f16 0xe5c62887a10732)) (q (w 0xfac1148c030726 0xaac0c683f107ca 0x31460e08a6c986b 0xbfc61a8a211c79) (w 0x6341f883e507d6 0x2b2419881ba986b 0x36f419d89b5044a 0xaac1798f1d18c2))))) (q (q (q (q (w 0x5b44ee89768677 0x20242eb8d1e93bb 0x27743c5480983ca 0xe64332833b1012) (w 0xe4c1cb8c35072a 0x340471e82291806 0x6341f883e507d6 0xcec5d887a08677)) (q (w 0x1ec6808e3d08aa 0xf941f582291806 0x30d43c3818d07e2 0x202611e8ab68677) (w 0x2b0a4eec18d10c5 0x27743d08ab7820e 0xfc41f582291806 0x36a24eec18d07ca))) (q (q (w 0x391a5d8ce3d0996 0x3df261ac4cb0c06 0x149472b870f00d6 0xe841ce847708f2) (w 0x181c46f86950b1a 0x12942b14d0188aa 0x1e140b38d01094b 0x11541148c030712)) (q (w 0x33a43c48c351c7a 0x27743c586650732 0xfac1c983970676 0x30d60c683f107ca) (w 0x63461a88630f41 0x59c25288de90c7 0x1e3c3618c6b0a3a 0x277433284550c12)))) (q (q (q (w 0xcec431809f0f42 0xf941f582291806 0x218c5d8818d07e2 0xf941f5839307e2) (w 0x391a252c18d072e 0xe5c26586030676 0x2c6a431c18d0726 0x27d43d5832102be)) (q (w 0x1ab406f8b191646 0x15742748497093a 0x1e240f281970f16 0x149c3d08d1f0bae) (w 0xe64332878f0c12 0x1e941cb83950726 0x300c25287870676 0x218c71e84550452))) (q (q (w 0x6341f883e507d6 0xcec4b787a48d5b 0x2ca24b7c4a50f0e 0xe4c4b7849d09d2) (w 0x1e940cb818d072e 0x181c25287870676 0x175c75587a092df 0x1b444b7873312a6)) (q (w 0x38f41c983990cca 0x1e1c1148c0310c6 0xfc41f583e5094a 0x175c75d4733831a) (w 0x1e2c0f286c31dca 0x129443186ad0e66 0xe4c1cc86650676 0xf941f582291806)))))) (q (q (q (q (q (w 0x125a19dc18d07e2 0xe4c71e84cd209a 0xfac1148c03072e 0xcec0c683f107ca) (w 0xcb407489e2894b 0x13a428580190baf 0x1cce7ba87868d5b 0x1cca431c6371849)) (q (w 0x1ab424e80fd031a 0x1e2c1cb8393056e 0xfac1148c030056 0x21ac0c683f107ca) (w 0xbaa356c4a50676 0x3fc0e0835705e2 0x359c56185c11cba 0x1ae41d98637146e))) (q (q (w 0xcec435802b0f16 0xf941f582291806 0x2442178c18d07e2 0x13bc193832f1e86) (w 0x1274630873389ee 0x281c3038a7b09d2 0xbc43d08f0b0f12 0xe243c286b9085a)) (q (w 0xac3c583970726 0xf941f582291806 0xcec435818d07e2 0x1e3c0898ae885e3) (w 0x1e1c35687a505e2 0x4e436d42f18452 0x127406f89d28273 0x300c1cb83930a16)))) (q (q (q (w 0xfc41f283eb0452 0x6219dc07b031a 0x129419d86ad8ea2 0x8a460182f100f6) (w 0x6341f883e507d6 0x172c0e985f08453 0x89c25442f18ba6 0x14fc6aa433b88ee)) (q (w 0x25be34884ac894b 0xefc35484e5002d 0x2c5409349d38b06 0xbbc56349dd824a) (w 0x120418d4ac78556 0xcbc36c4b159b7e 0x3a0a5d8c73d18be 0x3b7436c4c3588d6))) (q (q (w 0x379213dc32f04f6 0x29ea674c2ab05de 0x1ae45588e530e66 0x38c38647338c0e) (w 0x347e2bf80431a03 0x2eee6a38bbb0935 0x126a6b3c4390d0d 0x35d44654da798ee)) (q (w 0x1c40358b029aeb 0x36f64a588c49b53 0x15926f2c16d1df5 0x391e2268deb89e2) (w 0x221444a8ddf1065 0x17e272ac4cb098e 0x91c53745f9877e 0xb12537c21b047a))))) (q (q (q (q (w 0x2322730c0e9065a 0x3a47594e739ff6 0x232c28b87e71cff 0x3a0e01e90109d03) (w 0x12740a6847f0269 0x30c21a80b89d1f 0x1a12752c173086b 0x91c11e8a6f1fa6)) (q (w 0x39fe03d8e7e94df 0x2962755c61d0b4d 0x39547394eaf8512 0x11f46be4e559192) (w 0xf401c8d7c9ce7 0x7f44be4d7d88fa 0x36bc44a4eb79662 0x221445781071442))) (q (q (w 0x23241808eb713be 0xac41164e559caa 0x7d41744eb79cde 0x144c28186a114de) (w 0xd847c889370dca 0xcb41bf88cb1e4a 0xbd414d88190642 0x40fc5468b6e83eb)) (q (w 0x29be23e85430a7e 0x74c116831905d9 0x43c54382b313fe 0x57c13a8386951b) (w 0x1f9a75dc12703e2 0x3e44198ecb9056 0x3602767c0df035a 0x10dc7224d818bc6)))) (q (q (q (w 0x145c5b780fd149a 0x391624885130a06 0x1e3c5b783c11a09 0x1f9c07885150a0a) (w 0x124472288cb065a 0x13845b74e459096 0x16741d283c10d52 0x11f424b8d551a0a)) (q (w 0x37c7fc88329dbb 0x3b9417a89129dcb 0x1e3c76e84c5112a 0xcb43f380f11dbb) (w 0x3b72772c84b0072 0xb0c15180391c8a 0x63c06f884b058a 0x6a417a8e6e9dbb))) (q (q (w 0x22540b689f51066 0x34407887e7004a 0x391477288cb1dba 0x212c16182c50546) (w 0xe406f818f1d9e 0x136c21b903e9c8b 0x1ec623e87b1097e 0x3b3e2e5843d0975)) (q (w 0xf476ec81910e5 0x3b96722847d0936 0x3bc63328beb0d0d 0x3bee21c843d0981) (w 0x3c2e3e384631de1 0x2eb61ea8bad0ab9 0x39340508e0d0179 0x136c10d828d04e2)))))))) (q (q (q (q (q (q (w 0x3bec40386630a0a 0x110c22a88c51de2 0x351c05287c7175a 0x2eec27485a50736) (w 0x126401e8ee50f62 0x2064722847d0936 0x22545378a98851b 0x38fa146cee5051a)) (q (w 0x111422684cf018a 0x201c3c7806b00e2 0xefc1e283d707aa 0x21c445e84c3075a) (w 0xf5a537c03d0736 0x11f41cd8bad98b6 0x7242678f4a9777 0x24cc2e0880704a2))) (q (q (w 0xa7434386350872 0x111422a844d118a 0x130c1d683d50886 0x22bc1cd8871117a) (w 0x2eec03d806b1066 0xe6c05287c70b4a 0x131444a83a514de 0x1f9a537c47d051a)) (q (w 0xd141a5884b1d0a 0xafc4254bbb8642 0xb1e35482a3058e 0x1f2a5ddc18f1775) (w 0x59c6de86871c6a 0x1b1481f843d0862 0x20645dd86e90d8e 0x123c2d284c5112a)))) (q (q (q (w 0x3c2a3e5c28d0a3a 0x5cc0a44bbb887a 0x59c2b084f50fce 0x22545dd880709c6) (w 0x3836465851d0f8e 0x169470681671b79 0x225428e839b014a 0x3794162884a9c1b)) (q (w 0x23146de8b2b0236 0x13841634de58642 0xc846f28bbb100e 0x29bc28e87cb1c1a) (w 0x11f40c780a50f8e 0xe6c26288951c8a 0x123c2d283a50b3a 0x2e8c42542c7851a))) (q (q (w 0x3b1a2cec321065a 0x94c119891102ce 0x169603d81ed16ba 0x1f2e387806b16e9) (w 0x159422688078eda 0x106c43888bd02ce 0x212c16180e301d6 0x106c2d28833035a)) (q (w 0x16743f3850516de 0x3b3436e86bb0d7a 0x181430d88cb0dae 0x13a40c78871117a) (w 0x22541638e4517ce 0x4922cec28d098a 0x36dc2d2c06b0092 0x96c323879f0e62))))) (q (q (q (q (w 0x130c1d685bf0b72 0x59c2b0851d1782 0x1994274847d03c2 0x1a1c137893294df) (w 0x159428e84430986 0x70413a82ed0ac2 0x11f40c781ed16ba 0x20cc03d86a509d2)) (q (w 0x15f477088af14de 0xb1c5f3859d0b4e 0x391414684c5112a 0xa34262889502ce) (w 0x147462d85b88b3b 0x115c77885610c6a 0x5b42be88af0aca 0x101c3f385a71dc2))) (q (q (w 0x11f42ce85150826 0xb1c7228be709d2 0x167614684c5112a 0x13a42ce817d1189) (w 0x225472282c717ce 0x22520bec28d098a 0xb1e14684c502ce 0x49401380c7162d)) (q (w 0x1ec4fa894507ae 0x178c2618833075a 0x158422688c50a3a 0x63c438856512ee) (w 0x131444a858708fa 0x168c5f384e9051a 0x16761638e4502fa 0x14742d1c07b0625)))) (q (q (q (w 0x23146de883308aa 0x22ba499c5d50bb2 0x5f416389330b3a 0xa34262889508fa) (w 0x5f40b385bc82fb 0xa3614684c5112a 0x6bc163c10f16f5 0x5f60be828d1066)) (q (w 0x32146c0390935 0x2e22cec5150a0a 0x3cdc419493382be 0xefc5224a6f81fe) (w 0x141c27e800c948b 0x37c8144b179d06 0x131407f847d1a8e 0x2dbc27e8eb896eb))) (q (q (w 0x13145228b1716ea 0x20cc23e8a6f112a 0x11f463b849696eb 0x369a5bdc4c51146) (w 0x142c3f38161139a 0x228c23e818f16f6 0x13145ba88af01fe 0x2dd62508bfc939b)) (q (w 0x27364e68a6f1129 0x22ba537cbfd0379 0x12845374b7b9836 0x26a2537c17d1066) (w 0xc945ce89a982e2 0x3bcc5ae89bd0c0e 0x3a0427488bd1652 0x6e4117807b17ce)))))) (q (q (q (q (q (w 0xf401c8b751096 0x20cc451818f14de 0x11f414641b982fa 0x150c6ac428d898a) (w 0x13f40798b6f0f1e 0x6f424b849b0a0e 0xa36262847d051a 0x20cc06f80f91d95)) (q (w 0x2254146803d037a 0x30a40be89cd0372 0x2254262828d007a 0x5f423e89cd0372) (w 0x11f427e84988373 0xf9c2a784bc851b 0x11f43e949cd87c6 0x29be17a8dac8fa7))) (q (q (w 0x130c1e2878f0566 0xf9c76e8b7b0a9e 0x1f4c26283ab07c6 0xe6c451847d031e) (w 0x35453747d3807a 0x11f425f83c50f1e 0x2dec3e98493007a 0x6e41cd88a3031e)) (q (w 0x2dec451449382fa 0xf443984928fa7 0xb4446544939032 0x115468587e685a3) (w 0x23145508517112a 0x13a446282d109d2 0xb4623e818f092e 0xbd4537c9130f1d)))) (q (q (q (w 0xcb415187e701e2 0x2dd606f82c50586 0x3cc16782c914dd 0x63c01c8b751096) (w 0x124c23e849b0372 0x29be2838f828593 0x7d25bac8191731 0x63c5ba82c5058e)) (q (w 0x1f9c0dc803901be 0x232c24d84970a2e 0x124c168847d0592 0x247a0fac17d1146) (w 0xb267948dad078a 0x1e3c6de83c5165d 0x196c5b742c98592 0x145428285d3045a))) (q (q (w 0x1f9c35282b117ce 0x212c7928dc705ca 0xb1c0d58039034e 0xbd440c80ff096a) (w 0x59c16442d183a6 0x36b47a282b3034e 0x225423e881905a2 0x1592164c2f5098a)) (q (w 0x1cac2748db7079a 0xb0c06f8d1f17ce 0x21c415182ab1096 0xb462bf80430742) (w 0x157c4a584eb0c31 0x130c3b687910a3a 0xf341d887150e1e 0x8bc2df80c5075a))))) (q (q (w 0x244c73781c10f1e 0x22f402182d105d2 0xbd40f0847d10e2 0xe841ce8bbf0afe) (w 0x12d6451818f02ce 0x3c9415889270459 0x206425a81a71cde 0xf3c6cf44b585ea)) (q (w 0x59c168812505ca 0x3fc16381a71e4a 0x22bc3e9857f096a 0x63c40c82f50592) (w 0x228c262889503c2 0x58f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,1459221260218761286),(17,170161456337575601869779096912309474443270),(18,2072801),(21,16979533911),(29,120960776290437),(33,463926293533294599),(35,901258132033129809413424119852),(44,13825794191),(52,8892393607403165769904),(54,26391030841351),(55,29139809861637),(66,11275468937),(67,131956429430928),(68,283753167957860360),(76,8117490725474106769541),(79,139103724535895),(82,6510116881),(85,279806489139381418887819214852),(89,364809163479588879),(90,68726255132717),(102,108312969494662),(103,8523233529452582682774),(114,433311052719343346734935998470),(118,55528894210053),(133,1787980734951604228),(134,307041169708493860410606764060),(150,8080475631340185878675),(152,1139534415481471191),(156,4612235508161676812309),(159,66498963579883003948712076),(180,85771571437601),(183,1044961022799544429),(190,1144040213863243902),(191,139104060448925),(192,1013428677843853460),(193,262474119626695511910847709250),(194,218259904036963),(198,1335409),(207,10773132750418941878276),(208,10773348923201055662084),(209,62129789599789),(219,810742502202318980),(220,1144032514127732862),(221,1026915284316102788),(222,1026919682362613892),(223,1026919682631049348),(228,1324083581899038726),(229,1324119320187691014),(231,544759510679549847462585999500),(234,8560329705974398263431),(237,127006345175209),(239,1035923583082487942),(241,4058770141607484596265),(242,139103523110999),(245,6788973838407111000151),(249,104465752727714),(250,1144033067037663358),(261,224307217989731),(263,123709890871459),(264,138554573168781),(266,876630),(267,572019281996005463),(268,37480611392548597035008028),(272,1031445275443699845),(275,68726725271643),(276,80273342496881),(277,13355319304),(278,102266259734690),(283,37480611401557445557133340),(304,860289795288826018),(306,1144046262788145329),(308,125355601207437),(310,1116978477548625940),(315,14610298719827592028177),(317,37783433071195672006500360),(323,9335065932171819892893),(326,1013430327178879124),(340,19949416080169151068422148),(342,815247201408401556),(355,628942456735546523185025687678),(357,9335174030110769250472),(367,170158797678754987868579696304014959689772),(376,74962256325246109626417350),(387,53332622827552),(389,508963389318750249),(392,9408888943310991016096),(393,8191322758101015461896),(395,17114833134),(397,124258908332187),(404,1139537157682946135),(408,8781690636507039613100),(412,62871780468320326447669384),(413,563009333156831302),(414,563017031214661709),(415,9335137989765186732189),(422,563012082607030332),(424,139100570427549),(430,137451571470490),(435,9408924972108010037384),(438,12819275953),(440,1010196855158174857030877593632),(452,80273342496835),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(465,1459221259950268420),(469,125358017388676),(478,12027736550504854511622),(483,117661570228358),(484,126457663250566),(485,126458200121478),(495,123709958054086),(496,15053020595190753755202),(498,923326993851793540),(500,140204444467350),(501,932334193106534532),(503,14647106646730057334788),(504,986377388634980484),(505,71335183677961894102401192),(506,119860593524899),(509,6241755206),(518,139101979844796),(531,38387453479846891496267846),(533,69827176570927),(534,69826572378191),(538,7637744768020833730696),(552,508967237811183693),(553,563003284902903825),(557,62128917241888),(567,6788973845004180791383),(568,125358822563987),(569,140203236196527),(573,572024229395554336),(579,1777731),(580,2751643665),(585,1144032516073889918),(586,584376917884796147473245946020),(594,8302021240249378291847),(600,9408979025199143231650),(603,6375858196),(618,441403896880578610),(619,1801492083522560018),(620,4612109407376003186714),(633,508960089374457885),(637,626473226597592412882832957588),(639,8302007728900203085969),(646,2150098843603384418177577369354246),(652,76473007712840831697797300),(704,136901949825159),(706,15436906723),(708,7181475876),(709,65287455058441276850929701),(712,454917441991213061),(713,15053034108739421585474),(716,6510313559),(718,121509860581509),(720,463918595811434566),(721,8191322758101015535648),(722,2617507847),(729,4501505510174121058354),(734,10133774368),(747,68725651185693),(749,32038674262801896899411984),(751,1013430876867543236),(761,8892402629996791070865),(764,8892375605650516533455),(765,67128163885980343808785914185186852868),(766,1842020080779714564),(767,67627347927078),(768,1040435979876712583),(769,1013428677508628637),(772,572019281996030039),(776,8032148673972105493696688343695401),(779,13429734148748914294828),(780,13429788193594314162220),(790,1135039063399366828),(791,16711950551),(792,1135039063399170220),(793,1135037413527748780),(802,13503521126143398363182),(803,13503584177088541343790),(804,311994441502579288907440308268),(814,1139531666500911292),(815,1080995317645164718),(816,1144046262788145326),(817,1144045712428351662),(820,68726724976693),(825,4169450593401734242312),(828,32039854985043497655132164),(830,1148550411768438946),(832,20771378196846996932004104412875571244),(833,2576175541549621358745259415650348),(854,5756041750219114340360),(858,136904768676024),(871,1144052860663316666),(873,37782953708079925550268453),(879,1035947224662728838),(887,69826572509271),(900,1751936540138848260),(901,53332622934045),(902,1769950938648330244),(903,1787965337157812228),(904,103366442475687),(905,1751958533056086060),(906,1823994134176776196),(907,1842008532686258180),(908,7748447747163028619411),(909,22542538678277),(910,55528558764037),(911,3252501),(914,3252517),(916,980486898419940586668159139869),(918,3252519),(920,3350823),(921,38388006967747942472499229),(922,1787960941393371154),(923,1783483730447679532),(924,1801471740275482642),(925,1819512527466643500),(926,1842030525603495980),(929,631424986680919950936589779111),(930,9297974246605583335548),(931,3350833),(932,14352044320389790793794),(933,14499618272979467206722),(934,14794766178158820032578),(935,2150158270771006118243477641109550),(936,5838708744),(938,3350845),(939,508967235126427693),(941,3252549),(942,3318085),(944,1013428127752814740),(946,3252551),(948,14942340130748496445506),(949,1801489334743490578),(950,14610298737421724516418),(951,139104395944152),(952,1035946675980648595),(953,91812442480648),(954,2271892347914856037619194541916176),(955,3318097),(956,10847149439983603220503),(957,3318109),(960,1085491220154351761),(962,80273342496875),(963,756685010740740136),(964,1026900988382969956),(965,1134987379439861884),(967,1143994578694602878),(970,1080944183911415920),(973,963850593599782998),(976,1035908187637710950),(977,1008886589873487968),(978,810728206269186100),(980,140204712763580),(981,657604719426961424),(984,4685803661782650067628055927636100),(985,1040435979876663446),(991,56631426015279),(996,132503299178656),(997,1787965338097434628),(1007,104465953087511),(1012,68726255394893),(1014,9408884439714182652111),(1016,1148557005549748384),(1017,5756041750219114340405),(1018,9335065929422772338834),(1019,14942159954874275610630),(1021,76774685508659366597034016),(1023,139103322169492),(1024,9408875429215654699142),(1025,16980025501),(1027,262470492037476332791446781956),(1028,1031448572636569773),(1029,1062975421308903557),(1030,140203907162272),(1033,626470203840285489743847989396),(1035,15089828501748629823497),(1039,486444288650321940),(1045,2751701012),(1051,887268506998317097),(1057,71939609680768615469858967),(1063,454900949786730537),(1065,2150098844208105591415719610859524),(1067,2150098844208105591415721020260358),(1069,1117012568181407864),(1070,2150158270771006118239077849554952),(1071,62128917299292),(1072,104465350074518),(1073,572019281996038231),(1075,9408852910117267865652),(1077,1116972980930379896),(1079,140204712886445),(1081,968382232652865668),(1086,563017031214809165),(1094,47831507435527),(1101,62128782958640),(1107,123616465476733269268643844),(1113,1035932380047982760),(1115,1116994974048518160),(1117,572025878461669447),(1119,10847144905045612494854),(1126,56631157776466),(1127,12752167062),(1128,69827377741886),(1129,6383316631413488566420),(1130,140200551743650),(1131,22542136090629),(1132,2147663877),(1133,6510272582),(1134,9408812373322977894598),(1135,56631157776406),(1136,7564052382712138514580),(1137,1071984270166614182),(1138,572024230469492798),(1139,1139537711398051893),(1140,140203706269907),(1141,9408668237791386419350),(1142,2147663889),(1143,51682885394454),(1144,508963389520404559),(1145,140204713017564),(1146,69827377725500),(1147,8744567407048492089396),(1148,60480052568134),(1149,140204712886460),(1150,2271904730338006202848682145497134),(1151,6778568709),(1152,17046528094),(1153,120960776331412),(1154,140204713017532),(1155,56631157776391),(1156,102266461036706),(1157,1139533865859792992),(1158,1139543212245614780),(1159,139104060145843),(1160,262470492037476332793191841836),(1162,103366442524819),(1163,896315842521899142),(1164,104465953898643),(1165,55528894136325),(1166,125358352932996),(1168,1139529467074683028),(1169,105015844151461),(1170,139104395829405),(1171,855785096015585430),(1172,8560127020898335375496),(1173,8301971678658546483336),(1174,69825498669118),(1175,116010826121366),(1176,572019281996005438),(1177,6493907013966452817953),(1178,9224371956933029240979),(1179,1139543211641258146),(1180,12349366422),(1181,563017030140600349),(1182,121508719468666),(1183,122060287959190),(1184,137997098647612),(1185,454896551270432809),(1186,56627600588807),(1187,68725651243059),(1188,572010484829143110),(1189,62128917299232),(1190,572019281593294880),(1191,140204713033950),(1192,2150190453584585897409895756611588),(1193,76171182117838041390874820),(1194,1139514621721690274),(1195,563012082606710829),(1196,130300517498940),(1197,76171182117838041390874757),(1198,563012082606932016),(1199,62128917102660),(1200,563012082606768164),(1201,2150158270771006118239077111218180),(1202,101167217803412),(1203,62871706505693199774892168),(1204,89620667441185),(1205,68723436593188),(1206,137454121795771),(1207,67625804152854),(1208,810740295393345558),(1209,1085468676138991773),(1210,104465417109565),(1211,62128917282848),(1212,1148550411701772450),(1213,1085498367650955437),(1214,16712007895),(1215,1148555905367113890),(1216,62128917102600),(1217,62128917102633),(1218,5369282601),(1219,5838733320),(1220,5838807072),(1221,10133700616),(1222,508960090515308561),(1223,2040040),(1224,1148544360964751520),(1225,103365838430368),(1226,1085498367650693201),(1227,53329065590801),(1228,4698177577),(1229,10133700628),(1230,563017029805252677),(1231,104466155503782),(1232,103366442524836),(1233,7674606730970861240456),(1234,7010609525905987731601),(1235,136901345706132),(1236,6510313489),(1237,1044961022798503973),(1238,1148542163887808659),(1239,563009333827764284),(1240,103915996954786),(1241,136901815607429),(1242,828761849185280148),(1243,136901815607460),(1244,11275468809),(1245,136901949825174),(1246,55528894357545),(1247,69825297104947),(1248,391858250309730311),(1249,83019436843078),(1250,122602056810528),(1251,238713322789208069),(1252,6510272520),(1253,1080995317645107374),(1254,76775054659769705579520150),(1255,140204713033918),(1256,29139205685253),(1257,4685803659969039927738732335292563),(1258,118761349873757),(1259,13355458647),(1260,1044961022799282309),(1261,2751725590),(1262,20856405592774857612918790),(1263,16711999657),(1264,62870636653085369849487502),(1265,563000534983155732),(1266,7010591492808464834580),(1267,139099563647028),(1268,68723033915421),(1269,43985028784149),(1270,29139205799955),(1271,572025878662783005),(1272,9297861642864761839648),(1273,1148550411634647175),(1274,2751725588),(1275,69827377766462),(1276,8117513256110117003314),(1277,55528894308390),(1278,9371909852130196578344),(1279,16779067539),(1280,122601385639958),(1281,594278926303732231058777817224),(1282,1139547610292166844),(1283,563017031214735452),(1284,563017031214342189),(1285,1071984270167023791),(1286,68726724984891),(1287,16712007861),(1288,16712007905),(1289,3221561382),(1290,828755251108651144),(1291,5838807069),(1292,118761685811348),(1293,1342316552),(1294,1035926876180766772),(1295,1085498367650930864),(1296,16711950520),(1297,1148535564670386339),(1298,7674638247921580048417),(1299,8523669591),(1300,60480052420678),(1301,495452589698629654),(1302,7010591509857741045905),(1303,9408686255487759679633),(1304,136904298913976),(1305,92919605493917),(1306,62127104729096),(1307,572024230469492830),(1308,1044962122512515238),(1309,1121523316177813670),(1310,14362534021),(1311,66497856833787026402869393),(1312,631419243840446821342454792354),(1313,72544367576330079193792656),(1314,8523409190731657134287),(1315,60480052510807),(1316,123709488136340),(1317,1013430327178879174),(1318,118761685827731),(1319,118761685827734),(1320,1117010915222388856),(1321,83015275544584),(1322,140204511600855),(1323,1013430327178879136),(1324,103915527094429),(1325,572024229798355023),(1326,60480052568102),(1327,72845455265533976401526920),(1328,109413756452999),(1329,1144046262788087982),(1330,314470321470415540720478142508),(1331,56631157776422),(1332,127005942497455),(1333,16778936483),(1334,572019281996062758),(1335,1085491219751608480),(1336,828759099332362397),(1337,572024780225306694),(1338,69827377872990),(1339,8892344072205848141984),(1340,8302021240249377882269),(1341,563017031214735420),(1342,1071983720075149383),(1343,105011884302430),(1344,37783470270965980770877486),(1345,1144052858179518559),(1346,576949881743031782161312530582),(1347,1085495069049110703),(1348,7583858705),(1349,16712081639),(1350,4888635188482085968053481537552531),(1351,9408920463562660888726),(1352,1139543209225240736),(1353,1044961022799651021),(1354,1035951624051941510),(1355,140200082030758),(1356,123709958054038),(1357,544759510679549845812714504325),(1358,17614096554156082120596519043035627536),(1359,1139548160853319868),(1360,139103322169540),(1361,69827377684542),(1362,1080981565830127687),(1363,8560329705974331154569),(1364,69219305189674169667272909),(1365,572025879736934494),(1366,9408911461310067622054),(1367,990910120890474517),(1368,69827377856604),(1369,9408852906269715120199),(1370,1085494519158849702),(1371,6912925778),(1372,74962256284679070644772881),(1373,454892702778335252),(1374,1040432680938946695),(1375,1130533264211607716),(1376,1067435032081506345),(1377,56630687973398),(1378,60480052453414),(1379,125906229297285),(1380,131403989008559),(1381,1148557005549879471),(1382,53329065574417),(1383,6308945939),(1384,118761014583444),(1385,1085498366040080493),(1386,9408852906269715611798),(1387,6789077428895793078366),(1388,572019282331623472),(1389,828753599424872499),(1390,62129655119889),(1391,66497856797758229383905413),(1392,56631627399206),(1393,56631627538470),(1394,8486358059002610696360),(1395,896320791397974151),(1396,17114243222),(1397,139104395952301),(1398,1148550412103983266),(1399,6494006103054195196039),(1400,123709488013469),(1401,1139534415280095380),(1402,139100905914530),(1403,1135011022027219100),(1404,9408924974859943280809),(1405,140203706007731),(1406,1010196854899879905402200621122),(1407,69827377872958),(1408,1148550411030200482),(1409,31133455808764602470154244),(1410,16711876789),(1411,68725987065885),(1412,906210496653181138927253831743),(1413,14942340133497879494722),(1414,8855473082259450224692),(1415,1148557009375518910),(1416,8892344075504718643407),(1417,626473226597632967273738862802),(1418,1017916332270862483),(1419,1013428677239939205),(1420,62125158727697),(1421,846777895888355473),(1422,139099563638944),(1423,8214690355266556165292224770646037),(1424,1946337288),(1425,4612194980714644938793),(1426,532369834048249402894339637383),(1427,846777897163571333),(1428,563009333827960868),(1429,62128917086216),(1430,702641815212294177),(1432,16711868600),(1433,140204712902846),(1434,76472970796818191319736488),(1435,102266460979345),(1436,123314603042287727034376258),(1437,115461875015701),(1438,117657878831238),(1439,118205084082217),(1440,140204511600859),(1441,53332488708128),(1442,8560104498502152011940),(1443,59928753053766),(1444,572010485097168925),(1445,12617949348),(1446,1080994217999442092),(1447,77078171589914098054824056),(1448,118207835963539),(1449,19949194611137382822494212),(1450,108313439338637),(1451,108309143920676),(1452,8302034753246813462673),(1453,137454121795765),(1454,3221561380),(1455,138553766846531),(1456,262463237818372264576912957446),(1457,7181492294),(1458,67103352950414751847989380),(1459,5839044627),(1460,572019281996062790),(1461,69827176046639),(1462,62870636594536924620849285),(1464,130299712094288),(1465,8523595835),(1467,7584178256),(1468,6912925715),(1470,17114808542),(1471,125351506649129),(1472,17114833118),(1473,572025879736918076),(1474,32038784983802034472189980),(1475,69825296998447),(1476,120960776290325),(1477,125357547167876),(1478,68916889231285583149793437),(1479,16912310364),(1480,68725651243067),(1481,68725651234845),(1482,9999482888),(1483,131957302001805),(1485,90712930852872),(1486,33853833920188962826453008),(1487,20771337619641134942900394858547036164),(1488,13429788193594314162225),(1489,12617949332),(1490,4361203391989789400602839052197981),(1491,6510329948),(1492,548905),(1493,69825095983126),(1494,8191322758105713377288),(1495,1148550411030274210),(1496,556722723944823243670832252445381093605405),(1497,1135025313731870844),(1498,139102583545977),(1499,16712081577),(1500,7181320242),(1502,56631425687559),(1503,59380540940324),(1505,16980025492),(1506,140202833797270),(1507,9408924972660920287408),(1508,59380540940356),(1509,2751774756),(1510,127558852591779),(1511,1463706163987136516),(1512,16980025508),(1513,454917444944371744),(1514,76170591758970140002320532),(1515,12148064406),(1516,140200350449833),(1517,55531578957860),(1518,20605184100368234123130393486312914948),(1519,104465752801446),(1520,9408843898519966613556),(1521,1148550411634589886),(1522,11207516196),(1523,120960709066900),(1524,314470623664994976676175855620),(1525,1144011620587798544),(1526,1139528365549494324),(1527,69826370846779),(1528,1148557009375469775),(1529,1148557009375166637),(1530,1482909),(1531,277332120402588641210264829996),(1532,69825498677280),(1533,2271899778577775274351287710793772),(1534,1026920227353051177),(1535,5369266217),(1536,77077913146316737397620768),(1537,981902380337037398),(1538,1747451636101980164),(1539,103366442483887),(1540,103366241157295),(1541,1148548762098712766),(1542,74961592143371466978656376),(1543,122060220711062),(1544,91820294217736),(1545,13221019656),(1546,8781690634858913194150),(1547,1324114921604702248),(1548,131949919002691),(1550,1139547059999326328),(1551,8523224515653237719127),(1552,999917878961684551),(1553,8191327264457340747784),(1554,60480052543575),(1555,62870636594536924620898437),(1556,1026939476390346884),(1557,60480052568151),(1558,1139543212245352635),(1559,9187505472788638302376),(1560,16107004001),(1561,995365343147515936),(1562,1085491220020134033),(1563,563003286043754525),(1564,9335079445721628745908),(1565,8412697201091672653972),(1566,122408425186410819356295234),(1567,119688342092277903713206338),(1568,136903963369620),(1569,52231030439944),(1570,136901345706117),(1571,122602056712224),(1572,122603130593312),(1573,132503634845858),(1574,53332622442513),(1575,16107003984),(1576,752170964343382117),(1577,10939006996),(1578,1130504673687797908),(1579,436893149622231072),(1580,14462706768234515324934),(1582,140204712845475),(1583,309519165997544756919495245870),(1584,99515802632220),(1585,101167217795100),(1586,1031425481885761669),(1587,68726725288027),(1588,2150158273491163044391431430012932),(1589,9408965509455546138830),(1590,4685981960860659916841),(1591,1139543212379906212),(1592,66498484090639526938181777),(1593,1148555360107741359),(1594,140204713058509),(1596,53331616104480),(1597,69825095983174),(1598,8855400979033330728992),(1599,8302025742748419883142),(1600,68726255534157),(1601,130307430326404),(1602,56631426146372),(1603,463924644199129120),(1604,56631426162767),(1605,7248584771),(1606,88255274414892394825711620),(1607,38217860739756093822885803305158148162),(1608,53331683303456),(1609,101167016566953),(1610,68725651431484),(1611,131407076188294),(1612,14966907031),(1613,119859250946199),(1614,1010193228122421062063626649629),(1615,6510329873),(1616,127558852722851),(1617,455612109564569955078595338310),(1618,572019282331623504),(1619,113261375840399),(1620,122607224676495),(1621,563012083211083824),(1622,1139547610292166804),(1623,1139548160853319900),(1624,1148550411634221218),(1625,69521536635570077949935753),(1626,262470492332655769768214151186),(1627,69827377766429),(1628,119687567256963715040862274),(1629,269902968640626434001976442908),(1630,62128917282833),(1631,8486475169637499846790),(1632,8855446031523017130071),(1633,62129319985231),(1634,1476534280),(1635,8560329705967418114056),(1636,68915560935102388437680260),(1637,6788865741569619705919),(1638,69825901322327),(1639,8892375604550803300525),(1640,6493974569610265034833),(1641,572025879736918108),(1642,123160269340877),(1643,7584096343),(1644,1085497268072390820),(1645,136905372770488),(1646,815243901531111464),(1647,1148538315932745878),(1648,1085498367919128657),(1649,1121497473560002600),(1650,1148548759615373478),(1651,13503584176538181550119),(1652,17114243207),(1653,7010591492807189626888),(1654,17114833053),(1655,14094196859),(1656,69826371108911),(1657,572019281391935567),(1658,262471701406067351385574752260),(1659,9408978992763818672301),(1660,1144006670839177256),(1661,129757943210147),(1662,745559),(1663,1035925232349929606),(1664,14499438108649581494276),(1665,7583875089),(1666,118761685827719),(1667,563012082338471968),(1668,136905372401833),(1669,53332488618013),(1670,2147647505),(1671,29139205857302),(1672,53329870954518),(1673,1148557009375502524),(1674,1148550411030347951),(1675,7584096323),(1676,69827377520690),(1677,1148555360108077278),(1678,1139543212245418147),(1680,544759511306622050728527675525),(1681,5839020054),(1682,69827377872993),(1683,1148548761964372158),(1684,1148550411231813822),(1685,463926291520200745),(1686,5839020053),(1687,139104060407965),(1688,9408879933364501004454),(1689,16980590749),(1690,2040023),(1691,9408924972660920205478),(1692,1040457421158686884),(1693,139105000063149),(1694,1148557008569884834),(1695,139103322169477),(1696,2150170653798176453410861072367660),(1697,972895731106570390),(1698,1121495824695836820),(1699,118761350340756),(1700,131398552535110),(1701,1013431976445870237),(1702,136905372786904),(1703,136904701681880),(1704,1013431976714698909),(1705,1013428677173084308),(1706,999917878962176135),(1707,122608030015634),(1709,72846340682231216505757705),(1710,9335137996365948010660),(1711,972895731106242695),(1712,6308945987),(1713,1842008535035191302),(1714,62128917299217),(1715,72846488539933675336818864),(1716,1148550411030487230),(1717,1013431976714756256),(1718,1130525566757953671),(1719,1013428677508309140),(1720,72846082666534655126773920),(1721,1013431975908999325),(1722,76776087272057784173330461),(1723,68725986533393),(1724,1135026966690889852),(1725,140201759989950),(1726,136903627415685),(1727,139104395632809),(1728,1139543212245581993),(1729,62129789337617),(1730,1135039063399170237),(1731,69521425950599287017750662),(1732,123153825849411),(1733,121502545084448),(1734,62871706577752443885592712),(1735,69825498677277),(1736,631422266302677912840251293830),(1737,126457864577158),(1738,1117020816129425449),(1739,69521425955105635693084806),(1740,8892267480221159096456),(1741,999919528296767638),(1742,8523427187534893187208),(1744,1148557009375502556),(1745,13503584177088541343783),(1746,140199075299478),(1748,3800470679780835262473),(1749,140204713017569),(1751,56631359102998),(1752,1148555359906701527),(1753,32040297616812779986280454),(1754,98967322140813),(1755,10847149439983603220486),(1756,127008962560169),(1757,563017031214538822),(1759,99516138307731),(1760,1148557009173708962),(1761,9335178522162974015650),(1762,9335133486711153532949),(1763,3557007382),(1764,2150175605558518084890695901233196),(1765,6789194545579406041221),(1766,563017029805056045),(1767,53332622835729),(1768,8449626711987856973988),(1769,563000534513369133),(1770,131957436235919),(1771,138001058750624),(1772,62128917299229),(1773,139652338819167),(1774,54432134520854),(1775,6510272553),(1776,1144031959606591520),(1777,138003474841748),(1779,572024230469492833),(1780,572025879535558743),(1781,563003285104599072),(1782,15944260919304),(1783,8523751521),(1784,131399223705680),(1785,9372026980363983642793),(1786,8117540225481078906921),(1787,563012082606833700),(1788,1044962122311188615),(1789,51682885623830),(1790,1013430876934627488),(1791,572010485164728352),(1792,8892344075503711551645),(1793,2515281262251981717995589676318748),(1794,6510329936),(1795,62127776063527),(1796,1130504671607119966),(1797,140203236147369),(1799,56630687858729),(1800,69826371084375),(1801,8523726935),(1802,76471790025011701868167220),(1803,2576128491667288936085707345477676),(1804,124809335308436),(1805,53332622811168),(1806,1121523861839069224),(1807,6198813155830516449320),(1808,69823804902870144825262160),(1809,262463237744553761983627837444),(1810,56631425810439),(1811,1652857348336697348),(1812,14905446626656480772125),(1813,8412679160296561352741),(1814,1134986279256858705),(1815,72240992499850645983035528),(1816,544759510679549845812714553484),(1817,66498963705999737574629509),(1819,1319590975911280644),(1820,32038674249289998237229062),(1821,62129789739056),(1822,1008926177124515936),(1823,262470492037476332790507159556),(1824,53332153065540),(1825,855787295105851537),(1827,68725986926624),(1828,44535388880904),(1829,262472305979671133941301526556),(1830,549710667369995814319500083332),(1831,8707908163811694452869),(1832,9371756706103030153236),(1833,572024230469533775),(1834,139649050722424),(1835,119687567288493311217205314),(1836,9408965508355497230498),(1837,1022421581635739802),(1838,572025879736934462),(1839,1071983720074371111),(1840,68723033800733),(1841,6308946002),(1842,8523538514),(1843,454892702644117512),(1844,6510313552),(1845,463926292795170823),(1846,71939609680754859896504328),(1847,101167016542358),(1848,572025879736934497),(1849,136903627669652),(1850,1148550411634647206),(1851,2040033),(1852,55531914371117),(1853,2150158270771006118244577354039340),(1854,252559716803036370987714134020),(1855,53329871052829),(1859,851249057237966949),(1860,10804707336),(1861,490917101146767368),(1862,572013783833829438),(1863,544752861587541965352253669516),(1864,2150190453584401461496005454520324),(1865,69825297096763),(1866,1148550411634647238),(1867,8560329672983143260247),(1868,589329282504707858800415850583),(1869,55531914207237),(1870,62870046285209169761992837),(1871,238718270792957957),(1872,126457663250599),(1873,279808000370424893023302664236),(1874,7637744766371566289032),(1875,4612194981816908029993),(1876,69827377856572),(1877,8892375604550803497156),(1878,101167217688724),(1879,851277647225004177),(1880,21104030009139818081447655068085469228),(1881,53328260268040),(1882,572019281996062807),(1883,828758000491839638),(1885,6936804456588632031240),(1886,855785095410483208),(1887,62129655357488),(1888,62128917282845),(1889,126457663250575),(1890,5369282577),(1891,53331481591816),(1892,140199679279254),(1895,574474002033400409435856822470),(1896,71335072983970160288530573),(1897,12752191651),(1898,238715522013962260),(1899,81920126066696),(1900,1148555360108077246),(1901,47833319546887),(1903,9335183037310225391812),(1904,1085497268072390852),(1905,54407786769205916978675764),(1907,14362804387),(1908,262474421489161483201370275844),(1909,855787295642746929),(1910,9408979020804318355618),(1911,69827377356839),(1913,563000534983155748),(1914,1035947774888738918),(1915,1148522921024987298),(1916,1148517422124515488),(1918,981897982156111924),(1919,9408852888674442166429),(1920,8892375604550803234985),(1921,8892375604548789969060),(1922,43985162919943),(1923,981897982156013608),(1924,5838905373),(1926,103915996913826),(1927,5838708756),(1929,125906699329705),(1930,14462711280079942778886),(1932,1085471976418877609),(1933,9408924974858399776943),(1936,17114243095),(1937,9408924974859943256233),(1938,12819202210),(1939,508963388110798895),(1941,1040435979876712617),(1942,6641507992001781465140),(1943,1008905832266432608),(1945,4888516330822665503396764843049092),(1946,572024230469156911),(1947,6509895702),(1948,51132458631176),(1950,1071983718196101219),(1951,490925348289396781),(1952,8892344075504718569632),(1953,572024230469533743),(1954,1040432680536391830),(1958,8892186430823780860064),(1959,76775645027646455489609894),(1960,9408979025751315046562),(1961,32947139568993738032529436),(1962,274855635860932423614562992156),(1963,1085491217603772573),(1964,105011884302423),(1965,6789203551126775898199),(1966,6789190043629247545494),(1967,136904701313193),(1968,9335097462319832473769),(1969,9150598490336890331256),(1970,8892393607403165581487),(1971,9335137994716478775460),(1972,9335083946569658286237),(1973,7010609525906457469073),(1974,122602459422802),(1975,2150175607069896720337864199553028),(1976,1013431426018943123),(1977,62129655373872),(1978,123706400850077),(1979,98965710602249),(1980,1044962114592628775),(1981,9408915964910768808070),(1982,17614319690375608294463698737041571844),(1983,7342632901535245418628),(1984,9150566957442246238328),(1986,136349106503713),(1987,16711983273),(1988,136904567095465),(1991,846777896827977890),(1993,53331011706888),(1996,9335043396581496996000),(1999,9408979025751919280290),(2000,140204712886429),(2001,140204712779966),(2002,2292174748450383325177172637827076),(2004,8486358061202036637864),(2005,1076464776895651990),(2006,2150098844208105591414070947512326),(2007,1080995317645164711),(2008,1148557009375191202),(2009,9408979020804653899938),(2010,851279296895164548),(2011,53331481591837),(2013,6913007703),(2014,631419546256495266526410383522),(2015,828760199515127970),(2017,1148557008704086178),(2020,104466222546977),(2021,810733704968315012),(2023,9335137994713928704162),(2024,9335137996364538552496),(2026,138001461330070),(2028,105011884179550),(2029,9408979020254427988142),(2030,8523413689382341042342),(2031,47831507533831),(2032,628946386445504106124769886382),(2033,32989308690452),(2034,139103456428220),(2035,77077581330115491655917730),(2036,436900845666435081),(2037,810740295393345556),(2038,29139474219027),(2041,9335133490566693347532),(2043,1139532215585407016),(2044,6509895700),(2045,2040024),(2046,17114833103),(2047,136905304703072),(2048,2292174759331785761493245459988488),(2050,16711999717),(2051,16980476061),(2052,828759099332337809),(2054,8892375605649106927791),(2055,69822255232231323395088406),(2059,139103053307932),(2060,76473450412165205803139229),(2062,104464745938995),(2064,88859811116179601865359365),(2065,8117414157133615865989),(2066,67405252188283597323616392),(2067,1139536614974398628),(2068,2751643668),(2069,5838807060),(2070,32040002599529584160948228),(2071,1040432680133451863),(2072,139103053660188),(2073,1044962122512277637),(2074,6641535013599545688116),(2075,6509740052),(2076,53332152852509),(2077,5369266193),(2078,69822255232244519749271639),(2079,125908712800453),(2080,9335137995815587733661),(2084,62128917241885),(2087,123157382332449),(2088,1148557009375174818),(2089,9335178526562967027922),(2091,47832312840221),(2092,116011228922022),(2094,1946337297),(2095,631419243951253386574278500514),(2098,1035907085978312785),(2100,846776247694762153),(2101,136349106503689),(2103,8744783632613741068420),(2104,1148557008368713915),(2105,130307430326419),(2106,9408979020802640289954),(2110,53329065648150),(2112,7010591508204513697879),(2114,16712081637),(2116,33853833920188962692194320),(2124,1008892084881121333),(2127,8892393615649570152624),(2129,76473450484232698465853602),(2130,9408965510005369086171),(2132,9999933469),(2140,9335183030162929942732),(2141,1139547610225057972),(2143,136905372770529),(2144,65894242622850078675615876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743026 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3c1e68c470625 0x124c16381f48593 0x1e3a0bec17d0372 0x4920dcc91503a2) (w 0x22bc0b0857f1b52 0x6944518f2503b6 0x21c440c81e1035a 0x76e5fa87e701fe)) (q (w 0x20cc5fa8a170fcd 0x5f444281db03eb 0x24a41588f2a83b7 0x1e3a163c2f503a6) (w 0x3c9402f8f2b01b6 0x20640d482f51b72 0x34406c814485a3 0x14402b80b881b3))) (q (q (w 0x1f1c0b980d90f1e 0x6dc244823d048a 0x3c243f382d11066 0x329a1e7c84b01fe) (w 0x8f412280b91d4a 0xbd44d244938436 0x1f1c2498f25036e 0x57c0328a3d02ca)) (q (w 0x3fc40c81210246 0x232c4258e610fce 0x124e0c788850056 0x1f1c2298ee911b5) (w 0x57c0bb8173112a 0x6dc1e788af1466 0x1f9c45e8819037e 0x63c01588cb1cc2)))) (q (q (q (w 0x1db21e7c84b19fa 0x236c3878563083a 0x1f1c0338ddb08a6 0x5dc0b98125112a) (w 0x33f443888bd02be 0x137c09a4067910a 0x36426fc14f096b 0x87c122806711a6)) (q (w 0x39843f380ff079e 0x63c442802b1196 0x124c07580e301be 0x2c0a033ca3d1096) (w 0xbd479588af0776 0xa8c00d887103c2 0x3660c782bf0d2e 0xeee77985930db1))) (q (q (w 0x36441989c10e2e 0xa9c47784ad0846 0x21c415f86930d32 0x221401588cb031e) (w 0x3c94190884b01fe 0x39540ed80670486 0x3660be801b1032 0x12b445384230775)) (q (w 0x1a6415388ef01d6 0xeee15f82c50d26 0x6fc0db82d1115e 0x19c190824301b2) (w 0x21c407f81db1096 0x221401588cb031e 0x572033ce5502fa 0x1f1c08385630166))))) (q (q (q (q (w 0x40240af8ddb06ae 0xa6c4428a3306fe 0xbd440c8f57112a 0x376c4c687c68167) (w 0x2064519815f02e6 0x3dd444a40d9918a 0x1f9c40c80b301b2 0xac465884b1cc2)) (q (w 0x2962059c18f110a 0xbd405982431eba 0x212c73087e71032 0x63c442802b1196) (w 0x7b408b83ba8167 0xbb406781c1115e 0xafc1628f250546 0x20641908243066e))) (q (q (w 0x212c73087e710e2 0x20cc0c7802b1196 0x1f1c0838488819f 0x166444a40d982e6) (w 0x3640a784e90a16 0xac4658e610fce 0x37c81540d9831e 0x20cc6da80cf01b2)) (q (w 0x2ce442884b0166 0x33e05981f51109 0x249c17589b10371 0x33c0d281ab1e4a) (w 0x206403380b305de 0x1b72033c17d1caa 0xe8a059c32f0c1e 0x146461c40cf87f2)))) (q (q (q (w 0x14240bb81311bfa 0x11f45798d3f1f96 0x57629f8d9a81b3 0x5f617d829b0401) (w 0x297a0dcc5e10d5d 0x8c416241bf814e 0x19476b41db8466 0x10c42038efc83eb)) (q (w 0xe946a942d189b6 0xf3e27e8efc8777 0x124e23384611df9 0x157e1f3850f1a41) (w 0x1c02138c271015d 0x141c77e46af9486 0x19ba469c5430fa7 0x144c24b49138c0e))) (q (q (w 0x3e8c2a4903f1dfa 0x11f426388491666 0x247e42487ef1a7a 0x3bf446e83bf0bd5) (w 0xdac43787a90a06 0x1fbc1808fb111aa 0x131c4248b3112fa 0x414a1b5c91f08fa)) (q (w 0x3e8c2a48efd0a26 0x11f448f836b1666 0xdae42486c3098e 0x13a428485991075) (w 0x247e69e8fa28f53 0x1474493c10711bd 0x1ea443788d51666 0xdac41c809f107e)))))) (q (q (q (q (q (w 0x28da1b5c8490fde 0x27c41f47a98d7e 0x336c42286091253 0x2636424836b1096) (w 0x20fc3048d091089 0x21241b5884b013e 0x26944c681e4934b 0x1c2c3e7498d9092)) (q (w 0xb2c2748517134b 0x212c2938609108a 0x24a442481e506d6 0x24a64c683011092) (w 0x20e426383010d65 0x11a47e843019252 0x131c11584ba931b 0x211422a8c4708fa))) (q (q (w 0x20e4180881b00f6 0x1c07e422b9252 0x1dc41e48c3b1487 0x11f426384bf1a86) (w 0x35340dc876f0b7a 0x21240b684c70456 0xc0440d89291072 0x320c80341b98f9e)) (q (w 0x11f428b84970076 0x167c803422b898e 0x11f428b849712fa 0x24a441c8849098e) (w 0x20e40dc822b0372 0x3bf20dcc8491252 0x20ea115c45f08ca 0x161c42481b92176)))) (q (q (q (w 0x28c42648c388603 0x14741bb85748b3f 0x42fc5028845042e 0x20e426585091442) (w 0x20ec424836b1096 0xdae180883d0372 0x11f428c80d91a85 0xdac2648a310262)) (q (w 0x20ec4248301107a 0x353c2cf40d98372 0x20fc04f88390992 0x21240dc883b01b2) (w 0x15ec29f822a81b3 0x29dc3e941318aea 0x4c609884fd0262 0x11642bc81790f5d))) (q (q (w 0x14ec55541b98886 0xdae3038c6c8603 0x29d21bbca27107d 0x13e436b45198c6a) (w 0xd6c1ac8bb118be 0x167e1f0874d0efe 0x1314098476f8d72 0x1dc61db83d68263)) (q (w 0xde41bd82b11f51 0x8c45df437386e6 0x34121bcc60b15b2 0x2884423437b878a) (w 0x20fc7af881a8c17 0x59c0838daf13b6 0x20e4305883b108e 0x1dfe52c83828c17))))) (q (q (q (q (w 0x182a494cd7b0af1 0x211c69a884705ee 0x28c635d8cf48c17 0x19da52fc4550cdd) (w 0x3abc58d4b0384fa 0x13943674b2f94e2 0x29d2367c31b0d52 0x3f3a0accaff02b2)) (q (w 0x3725b7c28b15ea 0x2aa477e40dd856a 0x12f427086a8856b 0x1aa206ac0d101aa) (w 0x126c26e87b101b6 0x160c23e80d50932 0x40fc30e8ee081ab 0x12f64d68fbc81b7))) (q (q (w 0x129424c803b1e59 0x291415a84fd02ba 0x2406a44e188fa 0x1ec60b68fea81ab) (w 0x37c01c87cf1a72 0xea401d849b0a0a 0x1fbc06a837b0f4a 0x26b6270883b08fa)) (q (w 0x1f3c2d385d90f61 0x125c06f85150826 0x26b477e903f1a8e 0x138441d858308fa) (w 0x176479b881a8f63 0x350c1df80ff1d9e 0x11f4270883b0f62 0x59c16444e18b06)))) (q (q (q (w 0x206c03d89831656 0x1384262883b08fa 0x1b244ff42c9908a 0x6a42d5903f0f63) (w 0x12f62ec8583097a 0x212c4d6c52f1295 0x12f25bac167108a 0x17642c1847d0fda)) (q (w 0x131441d87ef16ea 0x13840ea90330f4a 0xb2616485d90b06 0x7548198a8d0f49) (w 0x160c16485d51e02 0x331c53a41d58fde 0x1ec262883b0a5e 0x16ac77e839b01aa))) (q (q (w 0xfcc0db861d11ee 0x19942c185870fde 0x206c16485d50bf2 0x24421f9c00903aa) (w 0x3b1c0f88b73170e 0x20ec0b3852f18f2 0x133c06a807b098a 0x33641cd903f031e)) (q (w 0xfcc117861f0b4e 0x160c3f78841106a 0x206c16485d50bf2 0x26ac1eb40d583aa) (w 0x7041d6807b03da 0x161c4258ee31d2a 0x175433285830b62 0x13a401c849c87e7))))))) (q (q (q (q (q (q (w 0x181430f8ab1036e 0x385477085ab1092 0x19942c185b10b0e 0x77455a44bd8baa) (w 0xea43d284e1878a 0xfcc06a847d097a 0x35616481d51036 0x388a0eac7ef10e5)) (q (w 0x7bc38d8231170e 0x75426042c983da 0x1ec1cd83d7075a 0x9c6220827083ab) (w 0x1c41f9c06b0e1d 0x3a544f983c68883 0x110c734883a897b 0x261c41c44c189d2))) (q (q (w 0x1ebc03b81651846 0x15b4168842f08c2 0x101c26083cf0982 0xf3e6a4870685a3) (w 0x3812260c8e911b9 0xb84261456d8a5e 0xa7c72142e18d4e 0x17e62ea85f88e37)) (q (w 0x157246ecb090de9 0x29d2295c52b088a 0x23d418286d71eaa 0x2db2474c6b911a2) (w 0x924050498780fe 0x15e416885749357 0x182c35584cc951b 0x2d545f34b098aa6)))) (q (q (q (w 0x6fc05e817301fa 0x13a449b821b014e 0x3c2b185610886 0x41445f940a7800e) (w 0x14bc42541bf9602 0x4446d24b6d837e 0x2dd6584852f1096 0x36941758a7f1095)) (q (w 0x2c245ba82f50222 0x20d44ee80a496f7 0x2e1e6bb8077007e 0x1fbc64f851d16d9) (w 0x1f45ba80a696db 0xa6c3f78b6d0f5e 0x29e5bd88491612 0x23542078be11665))) (q (q (w 0x1fbc43788f317ce 0x3f46c5860b17da 0x26b44224b0999da 0x26b4584884a935b) (w 0x2114003800f08aa 0x1c0c139897e935b 0x23c23688d50866 0x5cc06080b90816)) (q (w 0x16c02b84c284e7 0x1ebc14c807d04e6 0x147427a8b870f9e 0x212422a894b0aca) (w 0x154c3f789ad08fa 0x12fa053c0a7108a 0x36044224273878a 0x2c263878728935b))))) (q (q (q (q (w 0xe841e98bdd024d 0x1a2430288f70b1a 0x1bd437b868f0c6a 0x110c420883511a2) (w 0x16cc1de458d908a 0x380c1eb86b914ea 0x1ce438b80e7004e 0x49c09280c70ed6)) (q (w 0x1db43b2874d07c2 0x74417a8f328e73 0x1ce4032807b1036 0x16341ad8911045e) (w 0x1c4228841106a 0x40622c6cb73007e 0x1f3c424835702e6 0x163427684eb125a))) (q (q (w 0x13a429781670fde 0x11544228445053e 0x1ebc0b38e1b0ac2 0x12842b6852f193e) (w 0xacc08782e889db 0x7fc0668be68b1b 0x16343d2807f1b96 0x24dc424476589d2)) (q (w 0x1dae27487ef09ea 0x327a2f9c29f0be5 0x151454648f78a3a 0x2dd6291891096db) (w 0x182a5bdc52f1bb1 0x3dc81a4b998d56 0x13a428a89a49777 0x2f0628e8ba6934b)))) (q (q (q (w 0x234c41d4bdd89d2 0x11f424c84db17ba 0x342c22a89ac89b7 0x13a442485170f9e) (w 0x1a1c31a8d2491a7 0x26b641d829d0bc6 0x183429082551cf5 0x2c345558e3b1cba)) (q (w 0x181411d89ad108a 0x1ebc46988f51562 0x754052852b1036 0x20d406a83a9107e) (w 0xb44274839b1082 0x57c5fc41d59076 0x1ebc01880371b32 0x21141cd80a50756))) (q (q (w 0x95641e86b9140e 0x212428b8d8f0f9d 0x13a416881d504aa 0x75648184db1076) (w 0x2e9a12ac16d11d1 0x23a627488d38a5e 0x75641d81d5093e 0x1d841d488731531)) (q (w 0x136e23e84db0fde 0x24443b0c7bf0de5 0x20f42bf861314ca 0x1ae4420883509b6) (w 0x136e23e8af31092 0x1a2414d83731895 0x29d431a8b0d0262 0x2ac430284db0a6a)))))) (q (q (q (q (q (w 0x1fbc47a8327065e 0x106c3e78af31092 0x3bf423e8a45107e 0x13a4168850b09fa) (w 0x351c23e849903aa 0x14bc4d2413188fa 0x15820eac5071076 0x11f44e6425584aa)) (q (w 0x5e44d142d18dda 0x1ec40d80770f5e 0x10440b0812700ca 0x4c424b80df080a) (w 0xdce23e82d103aa 0xb44550840f02fd 0x2c320bfc3730f9e 0x234457f851d1ae2))) (q (q (w 0x330c268876e89b7 0x29bc4228aab140e 0x210441a817709b6 0x15fc2a981d507ee) (w 0x1ae441e8273107e 0xb4415a817f1092 0x2eec1f3847d07c6 0x5fe09883730f9e)) (q (w 0x5943d7849312cd 0x14402b812102be 0x3fc1f380df1776 0x1ccc537884483ab) (w 0x1f3c41e8841106a 0xad40ea87f51092 0x3441f3847d07c6 0x4820eac13102fe)))) (q (q (q (w 0x3fc06f81d502be 0x9520eac13102fe 0x40dc41d425589ea 0x37c0bf80ff03aa) (w 0x13b45dd417f8262 0x3c52141d58262 0x48407f893e856b 0x1f3c0b6813101be)) (q (w 0x1c458442d183aa 0x104168851d0202 0x1f3c0b68121024e 0x37c420883503aa) (w 0x150c77e41d58262 0x3fc54c42d18a7e 0x584249c12106e7 0x20ec168813101be))) (q (q (w 0x2eea26dc17f03aa 0xb4426d87cf1aaa 0x4c40bf81d51076 0x15b441d413188fa) (w 0xce20bfc131098a 0x1f3c0e98ea102e6 0xbd439484c30eca 0x19403882990e1e)) (q (w 0x206c07f80410202 0x234c4fa8121024e 0x1ebc297816709da 0x20d40bf844308ae) (w 0x131441d847d1082 0x5cc4c340418262 0x1e940e6876b0f9e 0xa7417a810f0eca))))) (q (q (q (q (w 0x110c42287af1036 0x234c4a58c9f13b6 0x14bc0b384ed0ada 0xfcc3b6417f81fe) (w 0xb460b888ec83ab 0x4c4262817f1075 0x110c0518e9c82ff 0x13b42b6815b0f4a)) (q (w 0x3143e780650a5e 0x1ac41a8b530192 0x1ebc0b388d9024a 0x4c4262883b05a2) (w 0x1ebc3e781730082 0x4c4262883b05a2 0x1c3c61f87288147 0x1ac05180e11f6e))) (q (q (w 0x20d40b388d9024a 0x131441d80411082 0x14bc41d40a38262 0x2f9a064c131098a) (w 0x1c3c025815b9826 0x20d42b0872909d2 0x4c4262883b1082 0x31c06f80e70192)) (q (w 0x1040518115022e 0x4144ee8bac8193 0x28c08b81150192 0x11f441a804102fe) (w 0x28e52c837c8083 0x24b4468876b1c05 0x210441a835706c2 0xf4c5ca8be68193)))) (q (q (q (w 0x41439c40e78736 0x3f54699417f824a 0xb245a481c10f9e 0x276c08280c70e72) (w 0x218440d807b13ea 0x13a45b987ef126e 0x211441a88410192 0x59c70d84451296)) (q (w 0x1e92064c56d11a6 0x110406180c50116 0x1db40bf817300ca 0x212412a84eb0f9e) (w 0x110c4698b730192 0x386c2b68445053e 0x327c3d788351082 0x13b40b3894b108a))) (q (q (w 0x10428e84b30942 0x10609884c51076 0x10442584c516d9 0x4c60af904f0193) (w 0x211446a8c491665 0x212447d90510692 0x10442587ef09ea 0x5fe3e784e90262)) (q (w 0x1ebc22183ad1d89 0xf7c546857102f2 0x10442584c50a8a 0xce66f887068593) (w 0x212a1e9c3a917cd 0x5321f9c04116fa 0xf4c41e8c9b1d0e 0x211226dcbbb0f4a)))))))) (q (q (q (q (q (q (q (w 0xd8c01b84db1ad2 0x1adc67688490f4a 0x212c3648efd0d96 0x2eec1f98be70082) (w 0x314220812489b7 0x3bf420d876d09b6 0x20d407f83f30d92 0x10442581311082)) (q (w 0x1db4220815a87e7 0xeb442088350836 0x3bf4364893482b7 0x130c5dd80c502b6) (w 0x11f4020884b07e6 0xf640b98f76818b 0x23541a38095029e 0x211422a86070672))) (q (q (w 0xfb436483c91a36 0x212c67688490fde 0xeb4164883b0082 0x2565dd83d3107a) (w 0x163c33b8231033d 0x191c22a86071306 0x15fc47c8ae104b6 0x1da441f87230f3a)) (q (w 0x3bf420d83bf0e92 0x6c1e9883d012a 0x130c1d680c50f4a 0x210441a8bbb07e6) (w 0x212c676884908fa 0x256164883b0082 0x3fc02e80a712e1 0x302062c0411096)))) (q (q (q (w 0x1ebc2218173166e 0x1ec5c3812f0626 0x3bf440d86c909ce 0x16c1e08055014e) (w 0x355406284c300c2 0x4c423e87ef012a 0x1044258ced1092 0x259a04ac2c91076)) (q (w 0xc4c3d7844302e6 0x29c40d807b170e 0x130c030805b00aa 0x212423e8d55018a) (w 0x29e020884b19da 0x4c44c280e71331 0x2c043128f22818b 0x2d42148a9c81cf))) (q (q (w 0x19dc337807704ae 0x1154303894b07b2 0x31440d80e7108a 0x212c3f78841106a) (w 0xb2441d81310082 0xeb41e480d5107a 0x21c20c40c587c6 0x4fc580862d02e6)) (q (w 0x25c1d383d30132 0x314261810f0f4a 0x2541f380a71776 0x2124098847d0fde) (w 0x20ec020884b19da 0x2409f40958592 0x30c0278bbb0106 0x24414f880d017e))))) (q (q (q (q (w 0x327c22187af02e6 0x4c44a588450ac6 0x2f8428e82c91076 0x254020884b0a92) (w 0x33b442484f109d6 0x212c164883b02fe 0x253a04ac4e90082 0x1b0c3818dc304de)) (q (w 0x29e0ba8572812f 0x1db4062c4451921 0x404082870f01cf 0x5fe220876c82b7) (w 0xb240cfc4fd0fa5 0xb2613786608463 0xce62c185d91ec1 0xb921e0c0eb1a01))) (q (q (w 0x16821f9c7070d42 0x8fc13044db883a 0x160c2f84261861e 0x7bc0e085d10ba6) (w 0x2ffc1eb866b075a 0x1062187c07b03c2 0x26e409144e79da2 0x168607487d489db)) (q (w 0xcec3a4462d9072 0x16bc06786050eb2 0x19861cd818f0052 0x2ac4754833b05bd) (w 0x1ce62d88c8e85bf 0x1d961d3808d0831 0x1dae08081050e1d 0x1c623e9c02b10d9)))) (q (q (q (w 0xb7615582d505ba 0x764505826f05d9 0x1fd608783c68e33 0x173c2e682ed0872) (w 0x12043548319001e 0xb72476c5830556 0xc6c18a88ed01e6 0xaac2c184810d52)) (q (w 0x92c07982d885bb 0x76411681b10b52 0xb7400a82ab0b06 0x16a430f82c8862b) (w 0x1aa411682cf0df6 0x35c38c82ed05d2 0xb7400a82ab01a2 0xc542e685cf0872))) (q (q (w 0x92c16c40d18b06 0x1c6206bc1b10b52 0x34406b822d0fea 0xc542e785cd0872) (w 0x160c007801505ba 0x31bc40740d18556 0xb2640a8187031a 0x11fc81f8eab0025)) (q (w 0x17c17683190d52 0x8b415585c9078e 0x32842c18a87199e 0x2f2c3c342cf8c9a) (w 0x7740e0818f036a 0x16ac4ec839285bb 0xc546dc82dc862b 0x34416785cf03ba)))))) (q (q (q (q (q (w 0xc52167cca10b06 0x172c0ee8395036a 0x328406885830b9a 0xc66114879485bb) (w 0x16aa2e4c315036a 0x1aa40d880d7091a 0xbb453186fb11aa 0x7742e7805f0e32)) (q (w 0x34415585830b92 0xb7416782dd1942 0xe545f28ab481af 0x63c0d681b50f0e) (w 0x160c06883150b92 0x26645a28786859f 0x173433d83ad0736 0x203c67d8bcd0b56))) (q (q (w 0x2c0c38189031a 0x3462c180d1059e 0x344167c3c51bf1 0x203a068c58301ae) (w 0x44c17440d7831a 0x63615582ef14c2 0x245417283611361 0x63615582ef031a)) (q (w 0xe8c0008029117d 0x1d2c3a4872b0eb2 0x35c2e3818c85bb 0x320c6c0d10baa) (w 0xf4c40584dd0826 0x127428a8132862b 0x2c544e984e5074a 0xc541ca810f1b7e)))) (q (q (q (w 0xefc23e89170d52 0xaac2c1818d078a 0x4ce06885d501ae 0xcd44d88ac90661) (w 0xaac1778ba3136a 0x4cc06885d501ae 0x1b2c520418d81e6 0xcc628986e8862b)) (q (w 0x3c944d881b11695 0x175406b826f066b 0x4cc2c181dd0ba6 0x7741558bdf01a2) (w 0xc6407d8ac68267 0x63406885d50266 0x4ce0888abc81a3 0xce48138fb50661))) (q (q (w 0x3442c182ed11aa 0x63631386c303ba 0xcc2137c583204d 0x90c82f43318d86) (w 0x160c13783311f6a 0x634158862701a2 0x36ac266418d8026 0x63402f81111476)) (q (w 0x63600981dd0c4e 0x3f2c24e869f16f9 0x15bc2b48c9b0296 0x36d40db8419043e) (w 0x40fc28385ad1f6a 0x4c0688111099a 0x7742c18a3b1b72 0x21405680628487))))) (q (q (q (q (w 0x18e283841908ce 0x106415a8173010d 0x3a43eb408597ce 0x145406a82c30ac2) (w 0xe0c0af808509d2 0x1be437e86a90546 0x133423e84c30a3a 0x174c32c8a3b00c6)) (q (w 0x16b46da818f03ba 0x18e6dc80d10b06 0x21635486fb05d9 0x3ed40db880900c5) (w 0x4c068903f0b5a 0xc6412185831b72 0x13b4255862c80c7 0x14742b5813f0176))) (q (q (w 0x15c266848b16fa 0x11d407f811100a2 0xc54158896d05da 0x104c204822d11aa) (w 0x196403182110c56 0x160c6dc8a3b0ba6 0x63400981dd01a2 0x169a031c0d70632)) (q (w 0x8b43158087a07e 0x1c0415885c30cb2 0x160c1b18fd505da 0x35c0ee801300be) (w 0x139a031c31900c6 0x105420b84110816 0x125c28a82b4815b 0x3b240c6c6a715a2)))) (q (q (q (w 0x4c0ee80d1207e 0x90e18c805f00c6 0x9be0ee83c31a61 0xcc627e85071e0d) (w 0x3d4a19cc2b11245 0x5e427f43c3860a 0x13760748dec891b 0x12b41d683cd1c41)) (q (w 0x16542c786950afa 0x2b846d188f8879b 0x13fe2358b5889cf 0x15842b184eb1b91) (w 0xbd4649456f9c36 0x1adc34783ce8b8f 0x17262be8a7c879f 0x108430b83a107a9))) (q (q (w 0xe862fb8769085a 0xfec55883fd168d 0x1084782870e8c9b 0x11dc23c89110742) (w 0x1e4c53a84af0952 0x1cec39e87371c2e 0x19ee12e8a748743 0x141c42d46e991a2)) (q (w 0x347406b46f989fa 0x1bf6284890a8df7 0x1b7a194c5b10651 0xd8443046df80be) (w 0x1fd61a090688f2b 0x1292404c6c91681 0x131414644838906 0xcd61b08334851b))))))) (q (q (q (q (q (q (w 0x157a143c511050d 0x152c26044a58012 0xc5634e83148983 0x2fda1e1c5f50785) (w 0x38c7f645118bee 0x42e6b0810a8abf 0x36a2405c0771989 0x20041e5480f80f6)) (q (w 0x2ae6b080aa8797 0x2ba400c1e11571 0x98e06180bb04c6 0x218679282f51e55) (w 0x23b614d82f50401 0x1b3452c812f06b9 0xd7636490a4825f 0x267a096c2b30259))) (q (q (w 0x2ee41f046cd91aa 0x42408185fd0552 0x242e6588bc68553 0x1a744bf825f0b99) (w 0x24d600683189247 0x60e5dc81830d35 0x317c5d884f91561 0x1d243be83e10d72)) (q (w 0x24fe2f38a0e8efb 0x253e35d84d10db5 0x259e007810f1b0d 0x20a4b8c2ef1f7d) (w 0x35524c3c009001e 0xbdc4b9499f8a8a 0x11842a185729347 0x26b63628d32934b)))) (q (q (q (w 0xcf245dc4231175 0xe7c3b449cd87fe 0x12ac5f4879d08ee 0x29d21c5c38b11ba) (w 0xbb21cfc421083e 0xca43f249d38222 0x277601588308653 0x282e12c825d0b81)) (q (w 0x283e1ec80cf07ad 0x37cc1634a3b979e 0x1c4657b8710858f 0x8fc3578dd70541) (w 0x8fe1b183850702 0x3272150c6091159 0x332c74643819cae 0xba2357c3b30a4e))) (q (q (w 0xd2467b4a438556 0x48440b812694c7 0xf8459c8dea902f 0xdc61b885250a3e) (w 0x93612684170c65 0x147e30a8e791d51 0x17b253ec5270dd1 0xdfc127858703fa)) (q (w 0x1b6c36b832117f6 0x3bf431280930d1a 0x1c1435b86c90ca2 0x148c1b18be30e06) (w 0x182c35588351082 0x2114580822f053e 0x113422b87af0fde 0x1044258bc112ee))))) (q (q (q (q (w 0x15942218561083e 0x6fa2f6c0950262 0x159422a88451782 0x10442580950fde) (w 0x4c62f688490262 0x1d2c2208e4907b1 0x17b632387970f32 0x1e6653788671519)) (q (w 0x1aec3068ea31849 0x219e36d86dd0d1e 0x94543c1311075 0x212406c884717da) (w 0xf443b985d081b3 0x2f1441d4773875a 0x20e402081311096 0x1ec09280ff1312))) (q (q (w 0x4c4064883a951b 0x2a760b38a8c8193 0x12aa518ca31140d 0x1a4435d86bd0552) (w 0x7bc39781ca8553 0x12ac02581190e2a 0x4ec72584d30676 0x108451882a914f6)) (q (w 0x1c7465586770fd2 0x2a7430388351082 0x32441c80d9159e 0xe0a08cca8d02be) (w 0x1a4473141cb86c6 0xaa60e5832114f6 0x2e0c3998e931709 0x9e413e82a91096)))) (q (q (q (w 0x20d4420811904ea 0x2a340af80c91072 0x7a41ed411981b2 0x392c5ed87e9139a) (w 0x1ae455887330a6e 0x181c11388351082 0xffc58541e981b2 0x1b7450689af0e76)) (q (w 0x7a442581cb0642 0x210413a827904fa 0x32441c8607106a 0x2a7406c8a8d02be) (w 0x1dcc16f41cb8232 0x17c40c9825b19ce 0x7842c38b5d1426 0x32ac31a86ab0cca))) (q (q (w 0x1e7430386770fd2 0x19dc44d87e90ed2 0x2a7408c82270396 0x2a340af80c91072) (w 0x20fc30388351082 0x32aa064c0d90c16 0x38fa08cc60703c6 0x39ac1d98b790676)) (q (w 0x20ec35b8db08397 0x20e404a8131140e 0x20d4420839d0396 0x6641b5884b1792) (w 0x18e431a8607177e 0x25606480d90232 0x3a2206cc0411071 0x212c56a879901fe)))))) (q (q (q (q (q (w 0x466020847d098a 0x18d43258c2b107d 0x1f3c27481388397 0x4940af8d730aee) (w 0x1bfc35b81070246 0x33d434a8e9a8273 0x41c67e83f70956 0x4e428e85471dfa)) (q (w 0x20d4420835d0456 0x1ec08c88390396 0x389a0e5c095108a 0x2de473584e711fe) (w 0x212c0e5883f143a 0x1ec08c8839106a 0xf6a0e5c095108a 0x12ba0f1c39d0fd2))) (q (q (w 0x15f473641e9820e 0x72a0ccce9b0332 0x395c3b6883b0a62 0x20d442081e9083e) (w 0x1ec1ec8bed1092 0x72e2508999073a 0x5ac20f84770ee9 0x3bc25784ad02da)) (q (w 0x1c3c4468fdf0212 0xf641ce81cb0e3e 0x21045b3899911fe 0x72e03d8095106a) (w 0x2b92154c3a7093d 0x3db42bb436b9592 0x197c4bf8706873b 0x1e7422a88dc883f)))) (q (q (q (w 0x149c23d856d0ed2 0x210441a86b90b62 0x27c42484f109d6 0x1b6a210c5270ac2) (w 0xf0e35c8ab10786 0x108642581670841 0x27c42488bb03d1 0x18d470944ad8a6e)) (q (w 0x12be0e985dd11c6 0x74c25782f51eb5 0x12be422809f1092 0xe2c1e18f3911f9) (w 0x2a8c70987510dd2 0x2104083853b19fa 0x16c403d86b9106a 0x12bc04f88491036))) (q (q (w 0x2a9c163438b895a 0x1f3a163c5830bb2 0xb1c41e87331eea 0x128441a88410fde) (w 0x212441d86651096 0x212c210838b013e 0xc240658734858f 0x129c3b681830246)) (q (w 0x3844379887d0946 0xeb42e9863514ea 0x1ae42d888351082 0x20f42c1809f1092) (w 0x193463d82dc8197 0x32320c1c07b1332 0x18d418780291c6e 0x199441a8acf14ea))))) (q (q (q (q (w 0x1ec0f685b10192 0x14ec5cc809f1092 0x60c1da80cb0382 0xb1c40d807b0192) (w 0x16c441a8841085a 0x212c1c5809f1092 0x41c29d8ddc8193 0x212c06480d88197)) (q (w 0x60e23585728193 0xb1e0e98da50191 0x90404080311c9d 0x6a41008d9d0522) (w 0x36e42ec805f1fce 0x32f441d408183a6 0x127432b84e9033e 0x3241ec83ad05e2))) (q (q (w 0x20442284591732 0x1a9c35287ef058e 0x8042ee80c91c16 0xc401687af051e) (w 0x67e0e9806500fe 0x9060e9828f03fd 0xb763d282b3152d 0x74c1208051033e)) (q (w 0xb720cfc0c9058e 0x181c424424180a2 0x211c41c8bed079a 0xacc3d281111732) (w 0x9041b388451c16 0x74c0cf818f034e 0xb1c040883d01fe 0x1c1a040c7ef0192)))) (q (q (q (w 0x8b452086591932 0x3cac35086a50562 0x3243f7808111aa 0x20617a82c703a6) (w 0x2d4c52c8fc9024d 0x1d4441a87ef0f9e 0x174c0ec8199159e 0x1ec0e583ad076a)) (q (w 0x2f8c380851d0d3a 0x254422864b15da 0x20440d80c90fde 0x6665cc88471072) (w 0x19820cfc5d512f1 0x26640f68447089e 0xeb40e0807b130a 0x20d442085cb0b9a))) (q (q (w 0x212442285831036 0x211c0cc883d17da 0x72e0408b991072 0x1c41d88090485) (w 0xeb41e38983001e 0x67c42280811036 0x1e92120c7ef0192 0x16ac4ec903f0f62)) (q (w 0x7040ee81ed031e 0x195c03d82411472 0x67c2c1881b0396 0x66441e87ef0192) (w 0x2b449941cb8102 0x2cdc77e8125015e 0x21436586c901fe 0x20c159848113fe))))))))) (q (q (q (q (q (q (q (q (w 0x1ec2c187ef0f4a 0x195c32c80811036 0xeec41d40858192 0x494091816701be) (w 0x3bf40c682ed01fe 0x3c0648063207e 0x29642828a3e80c7 0x48c3e7815f01be)) (q (w 0x1fbc0838751024a 0x1b244b6822d015b 0x195c042806308fe 0x1ec2c185c50cb2) (w 0x21140e588010f5e 0x1fbc064819f1072 0x206c0cc883d1732 0x374477e40638102))) (q (q (w 0x4f44fa4085a07e 0x1b6475287cf0276 0x212430282110dae 0x20ec2a381388277) (w 0xe6c5ff8b2b0886 0x25fc042813b0b5a 0x9d44ff86b70d92 0x284c3d28083031e)) (q (w 0x7040ec81dd03da 0x1ec2c180630ba6 0x212442288010f5e 0x67c41c884717da) (w 0x20f45cc87ef0192 0x18e040881b0332 0x13a40168e8f0f9d 0x283436b813b064e)))) (q (q (q (w 0x8446c283030d7a 0x1c8c2d687130c0a 0x63c13a827904fa 0x7040f68a13191a) (w 0x21041f186570ba6 0x1ec42488450b06 0x20f41d4801b0012 0x2fc1388700810b)) (q (w 0x1274266869f02f2 0x28940934139893e 0x1c09c80df005a 0x70431a8aac8273) (w 0x4e413a8a130ce2 0x2e6430284130812 0x11d4800413980f6 0xc54520896d0606))) (q (q (w 0x63c0d981ed0382 0x342a09dc5830b62 0x2b20c6c45509ea 0x4e477e86310436) (w 0x21409d85ad0422 0x160c42080630752 0x211440087af00f6 0x67c41c884717da)) (q (w 0x20f45cc87ef0192 0x18e040881b0332 0x170c12084370e09 0x66441e81cb00c6) (w 0x25fc4b640638192 0x4645434085845a 0x20f404a884500f6 0x18c040881b01aa))))) (q (q (q (q (w 0x20e2031c0c906c6 0x2061d68a1d07be 0x1b5a04ac8d91dd1 0x2b6278855d07fa) (w 0x236c0838acf0129 0x13c4275852902ce 0x18c41f88410b32 0x211c2508bed1092)) (q (w 0x4c441c40959732 0xe8416f4095812a 0x2a8c28f864106b2 0x15fc612825b1902) (w 0xd8c67240c995c6 0x18d40e080c91096 0x20f42bf8c2515c6 0x20d442085e3143a))) (q (q (w 0x944248063107e 0x32604a883b05ea 0x1b6458086911401 0x1a3408386050496) (w 0x20245ec822b0642 0xa6c06483771096 0x9442480630fde 0x1dd2064c0951076)) (q (w 0xfe40838cfd0912 0x28744c2899909b6 0x20fc33288351082 0x32440d809500c6) (w 0x8c206ac0d90193 0xd8c2a287050ca2 0x32441c80d51096 0x6e2064c0951076)))) (q (q (q (w 0x2b0c4c28839098a 0xbb417a80ff1036 0x170434a81c1152e 0x20431a86a10b72) (w 0x21141b1870516fa 0x20ec031883f0192 0x384c41c4081812a 0x18c0648041161a)) (q (w 0x20e450e81e88083 0x212c040851d0a8a 0x18c04a883b0082 0x3bfc597823e8083) (w 0x2063078b0280c7 0x25614d85dd178d 0x176a053c50b014d 0x3263378675046a))) (q (q (w 0x2cd206ac43b1d85 0x151c7a040d9921a 0x4c64d880408233 0x10209ccde31a65) (w 0xffc4ce413b868a 0x15042a38c028333 0xab448a87448367 0x6e617d88151362)) (q (w 0xbac07f8a8311bd 0xaac54b87f51e4a 0x22b417d88150942 0x1fd443041cb8056) (w 0x8ae01588150556 0x72c0e681d10371 0x2e8a0dcc02b0456 0x1f9440a89b12152)))))) (q (q (q (q (q (w 0x5844ed41cb97ea 0x1f9417782eb01fe 0x63c5e5422b97ea 0x8ac0e080df05ae) (w 0x20c41b082ef0556 0x3cc3a241cb8396 0x1f940e58f0e8457 0x292444941cb97ea)) (q (w 0x319416b8bfd007a 0xaac0888bb30456 0x131444942319106 0xcd41158bfd1abe) (w 0x8c446782e91d5a 0xaac0e5888308fa 0x72e418881505de 0x1c0a115c4c514ad))) (q (q (w 0x152c5a742318d92 0x9061398318846b 0xaa2121ca73146d 0x40241aa42738a0e) (w 0x97c4e7821b044a 0xb941b58fa915ca 0x2f212fc3631da6 0x3354050805108da)) (q (w 0xbac2598a3d0226 0x197c804821b04d6 0x1acc59b843d1baa 0xacc15887030e02) (w 0xd8c769825f0d42 0x197c1358ebc8143 0x1a843818701087a 0x97e0af85b106c6)))) (q (q (q (w 0x97c135c98b05cd 0x2844dc823f02be 0x2862a983630b62 0x57c4dc836304d5) (w 0x171475e425f847e 0x8fc0af89b906c6 0x41942b1426b8d62 0x1c0c380851d04d6)) (q (w 0x8fc0af825f0d42 0xc62050c0a106c6 0x398211fc0f701e2 0xc945c8425f832e) (w 0xab60bb8d4a84d7 0x13a436a8837093d 0xb760708f6e858f 0x8b41b1897f063d))) (q (q (w 0xcb427a894685bf 0xac461430993d2 0xc561778040861f 0xc7e088810f0631) (w 0x3ada1aac5451601 0x3c9446782eb0e22 0xdae3e4804086cf 0x14e029805105d5)) (q (w 0x24aa1bbcbaf0081 0xf2c25d438b853e 0xd1c26f81448743 0xf365fa80408797) (w 0xbbc6bf834501b1 0x320c01b8a9a81b3 0x4e436386c50c36 0x12748398e30868b))))) (q (q (q (q (w 0x53434f84e5063a 0xc764cd8794829b 0x3aa4209c2390589 0x6e40e544218656) (w 0x32c467f41b99106 0x21e20e5c37f1e32 0xac43a443b8056 0x21dc7158bbe8947)) (q (w 0x12b60c881ec894f 0x258a257c4f11d61 0x10cc23644df81d6 0x14c673b889289cb) (w 0xb1a118c5410461 0x65c594881f01be 0x139620584e4858f 0x1302163c2c71645))) (q (q (w 0x15ea260c657077e 0x2e0c419455d88ce 0x17060bb80628ae7 0x3512163c607058d) (w 0x2ba46748473167a 0x7044fd45c385e6 0x223a2e5ca970b8b 0x277c4168e771bbe)) (q (w 0x90618f82408ba7 0xacc54245db8076 0x21fa305c31f0482 0x174e17b85d31662) (w 0x183e16086930db1 0x27d21b8c81706e1 0x774497466181d2 0x298a33bc2410452)))) (q (q (q (w 0x2ff4020469186c6 0x1c466be8c448d67 0xaac4d98a691361 0x94c0268db28e3b) (w 0x1ec1ec89fb03e2 0x21da38fc19708aa 0x1cbe8028d351bbe 0x2c8c192832b0e3d)) (q (w 0x174c22a85b1189e 0x401c5cb814c8e3f 0x18b41a585171a66 0x220c81480df029b) (w 0x34d4397871f1bbe 0x220a316d005056e 0x377c0a6c0df029a 0xd2475d4735856e))) (q (q (w 0x1cd46ef88831e8a 0xbdc06b862d01fe 0x1cbc38f807b032e 0x2cba1a4d0051a6a) (w 0xc44358462d82e6 0x1c7e04f88208623 0x1fec18881730141 0x1b7427a87cd0143)) (q (w 0x15ca397c60701ae 0x35c397815f0622 0x1f340b380a08623 0x20c406b8311065a) (w 0xbdc69a82b70e3e 0x40141a488250ba6 0x335c41040a193be 0x15c05c81688623))))))) (q (q (q (q (q (q (w 0x9a411e8abd00a2 0x3cc61789b70452 0x29a45fa8cc91362 0x1460af82ab0e3a) (w 0x1ec1148a531579 0x1c7466480df01e6 0xc4415580d700a2 0xbdc69a80a10082)) (q (w 0x1462e989df200a 0x8a202bc0d70b85 0x3d642c040a181e6 0x29a46a2871d0142) (w 0x15c44a80d70556 0x794449405790ea 0x182a02bc87500ae 0x131c23e86b50e22))) (q (q (w 0x12d40a2405780ae 0x225429d80aa8143 0x1a9c44581070b96 0x65c6fb839b093a) (w 0x208c16384c710ea 0x207c27480eb01be 0x10441181971652 0x174c30389df00ae)) (q (w 0x39dc8028051110e 0x27c5988874847b 0x174c02b823d1126 0x277c73b8051200a) (w 0x39f2028ca8b05ee 0x109428840578b4a 0x8f61258632813f 0x9a623e84c7092d)))) (q (q (q (w 0xaa21a4cdfb19e9 0x1a02154c00d0b3a 0x1c3462c44259412 0x144632b8d26896b) (w 0x15ce5178ef71459 0x181c4d7858b12c1 0x158c268810c8b17 0x170e00690c08b4b)) (q (w 0x14042e5c0131269 0x172a2e9c50f1ee2 0x5d42ae45cb802e 0x9f40c98b5c8abb) (w 0x5b427a8dfe8327 0x1f62340c7e10c17 0x115c3e0460b8c16 0x3e607c80408d6b))) (q (q (w 0x172a2e1c0130b85 0x3012386c5030a26 0x15042e547118e92 0x5e42bd857508ce) (w 0xcac79f86d88e3b 0xbfe17f80408e3f 0x1b9a287c50f0ab9 0x1a84840455d9fee)) (q (w 0x1cbe1b182f70e02 0x15fc39786351849 0x338c397c051104e 0x1cd62f0882505ee) (w 0x38721a1c3430081 0x209239ac7350942 0x1cd441090850e5e 0x1cd623190a28e5f))))) (q (q (q (q (w 0x13d439789fd0e15 0xbf449d80408e17 0x20cc35c870b1662 0xbf63e688230e5e) (w 0x20c40f28d351041 0x10cc7fb470b8b0e 0x186c5b7868d0d0a 0x1c2c41285e10596)) (q (w 0x2722165c7eb1062 0x20844b981731372 0x208c3f582f71662 0xb2e73b82cb05fa) (w 0x3fca17ed03f092d 0x202c3d6470b87ce 0x208c26383108e5f 0xb2e165882d1cee))) (q (q (w 0xc460d8834105a5 0x3fea385c5030e15 0xd3441642cb8596 0xa7c6c6434d904a) (w 0x9c405c474582e6 0x1c5c3b589ec8e93 0x1dce29683e10eda 0x11f4189807100d6)) (q (w 0x2fd402085291042 0x20c427a84f10f9a 0x15542ab84d11702 0x1556414881d0a3a) (w 0x1c0430286b70db1 0xc8452c86530d12 0x1fac27a87cd0e36 0x41442ae4557853e)))) (q (q (q (w 0x20c43618ffd0abb 0x158c41684430aae 0x327c3d681671296 0x15563f5855506c6) (w 0x155e36187eb0ab9 0x2c043d683470e35 0x158441684570a3a 0x1fac0b389770aca)) (q (w 0x20b22aec55506c6 0x14740b185571296 0xd322abcffd1702 0x2c9c63283211802) (w 0x33a4155810f0f0e 0xc2402082ef119e 0x155c41883630fd6 0x15542ae87cd02c6))) (q (q (w 0xd36593804082c7 0x208224dc69f0935 0x20cc2aa81630b32 0x4fc240849c82c7) (w 0x5944dc812701be 0x119c202840b0f5a 0x20246bd85d31e0e 0x208c0bb883306c6)) (q (w 0x3ac091455582c6 0x33f41a4855780e2 0x3c1c41083f7020e 0x207428e85470a8a) (w 0x58c41188331052 0xbbc02085551ae6 0x20cc3f580631012 0x58c41181770cca)))))) (q (q (q (q (q (w 0x1514262857880c7 0x155641981631046 0x3094412857d12a5 0x19c441385ef0c0e) (w 0x141c198848f0a22 0x1b4433285790aee 0xd22247c82f13ba 0x33f408383f711b2)) (q (w 0x15042a38f0702c2 0x20cc414881d0a3a 0x219a1a4c1631046 0x123c413827512ea) (w 0x18d40598b930a22 0x15dc38284e90662 0x1f34419881d0692 0x155441089dd00c6))) (q (q (w 0xb2c41781631046 0xd262a383308167 0x2ce41983630165 0x2df40c7903f157d) (w 0xbbc0208e611012 0x18143038385104a 0x18d433a866f04ea 0x1f344198d7b0e0a)) (q (w 0x2cc2b4844300c6 0x20bc262882113ba 0xd8c0b188230596 0x41c40542ef9066) (w 0x15563d6848f9042 0xcc42ba871d0a8a 0x58c41183631af6 0x20cc17780b30cca)))) (q (q (q (w 0x3fc55988208167 0x116482e875107b2 0x18c3e688331372 0x208c05981790f5a) (w 0x1314247406382c6 0x5e43d6806305df 0x18e0b188230166 0x58c3d682ef1045)) (q (w 0x5143a887cc8167 0x23541af824b026a 0xcc46f141358fd6 0xc409a8d290e02) (w 0x261c0278083005a 0x93406180bf00ca 0x192c48585f30baa 0x5e4235802b06ba))) (q (q (w 0x18c41680b3053e 0x131441087eb1066 0xb2c41781631046 0x15dc28e81e8826b) (w 0xecc1b18d290662 0x11ac0bc8135104e 0x208c26288210166 0x18c416883302c6)) (q (w 0x30d41a485788167 0x58c411846b02f2 0x18e031882d1066 0x202a09ac0b30aaa) (w 0x1eb409a8bc501fe 0x58c41180b300c6 0x397441340639066 0x18a059c82d00c6))))) (q (q (q (q (w 0x1546c941359bde 0x35404789e10172 0x58e07b8e1e828b 0x102126c0df17cd) (w 0x11044e842ef95e2 0xc1e29283068693 0x1021afc9bb0081 0x13ac2b042af855e)) (q (w 0x1eb44dc84dc891f 0x155619887cd186a 0x157631f8b6b0ce9 0x2b622b4c02b1171) (w 0x113c1ed42398472 0x69402045798332 0xb4e1698040834b 0x10216bc2d70081))) (q (q (w 0xbcc02042d585aa 0xd061a0804085e7 0x10216cc2d90081 0xadc07e42db85b6) (w 0x3d607a804081fb 0x102079c0f30081 0x3ec02042cd859a 0xbee17d804081f7)) (q (w 0x1020d5c1ab0081 0x6b402042ab8556 0x6c60d88040835b 0x6da0dac1b50081) (w 0xadc0de41b7856e 0xd3e1a78040837b 0x1022e9c9a10081 0x269c020463f936e)))) (q (q (q (w 0x1e5657480408e3b 0x1023ccc9b50081 0xadc57b479d92aa 0x1ebe46780408f4b) (w 0x1023d8cbc30081 0x302402047c997a2 0x1fa65a580408f9f 0x1023f7cb8d0081)) (q (w 0x3374020447188e2 0x206e63080408ff7 0x1022c0c5810081 0x2594020436d86da) (w 0x200e4018040903f 0x10241ac9170081 0xadc72848379166 0x20ee75680409073))) (q (q (w 0x10241ecf2f0081 0x3c34020483f9322 0x211679080409083 0x102423cf130081) (w 0xd4402048499df2 0x212e582804086a3 0x102430c2b711cd 0x1fd40204495892a)) (q (w 0x12c625880408feb 0x102433cba50081 0xadc7e5488d98c6 0x22ce5ad80409137) (w 0x1020f9c1f30081 0x2454020417d82fa 0x237615b8db4919f 0x102471cce90081)))))))) (q (q (q (q (q (q (w 0xcd402040d181a2 0x239e49f8040866b 0x10215ac2b70569 0x25c4020490b98ca) (w 0x245e5218040922b 0x532495cc550081 0x6e4020414d856e 0x72e0e580408373)) (q (w 0x10206cc0d90081 0x15cc02042b797ae 0x10618880408ae7 0xc461cf88bb07b1) (w 0x24be33286ab1001 0x24ce0f78e5f07b1 0x296249ac1910589 0x1ed438d832101ca))) (q (q (w 0x27d40918165020a 0x1ec42687f910f6 0x29641ba8f1a81cb 0x2d742d78e2a9277) (w 0x24ec1c182750cfa 0x1fe4208841711ba 0x1874837467d9042 0x53c09f893b0902)) (q (w 0x39406f84a50cfa 0x202408c8c0308ca 0x28cc410850b06c6 0x3963fc8f5702ee) (w 0xc841ba8ad31d51 0xf9c2a88e0086eb 0x283a33ec17707c6 0x1d7c3cf86450b6e)))) (q (q (q (w 0x644601873d0836 0x399c181812f032a 0x312c1458b5d03de 0x18d41ba838304ea) (w 0x234453a835704ba 0x220c43d8d510a3a 0x208403d850b004a 0x19f444281771466)) (q (w 0x21fc3fc8f5701ca 0x2fec4de8910825f 0x2ac436d8dcd064a 0x22ec0cc84cf1c96) (w 0x117c4c28bff1806 0x1ae433e812f0886 0x28cc41080e5110a 0x21ec2a9813702ee))) (q (q (w 0x220c43f884d0ff2 0x1dc26e40e5804a 0xdd623587b5025f 0x6cc2f985191109) (w 0x5e42bb86050a3a 0x1a4c3da84e90db2 0x16844f4812f13c6 0x220c3ea832d06ea)) (q (w 0x20ac4104375804a 0x18d453a8885101a 0x18142bb85f30a3a 0x1a4c3da86d902f2) (w 0xcb42d089e9025e 0x119401288830faa 0x21fc07283750a0e 0x63c07f8cea81cb))))) (q (q (q (q (w 0x1e6416b905d1e4a 0xc5415589f501be 0x3c940f9437580ee 0x1ed41ba88210fea) (w 0xdac3ea815f02f2 0x1fe407283cd0556 0x14542e540e590fe 0x3b7c54f41f38a0a)) (q (w 0x3ac74f43758bc2 0x191613a8a128a33 0x19f62a383631251 0x89c1828b6b0e9d) (w 0x2bfc7548e530ce2 0x1d3e35c887d14ea 0x1dbe29a853d0edd 0x1a7435187430ba1))) (q (q (w 0xefc2a587ed0cae 0x1a8e19089608ba3 0xbf6262847d05f9 0x13fa3a1c5430df1) (w 0x1a0a280c5410a02 0x152437f45418d72 0x386c3b646838d92 0x1bfe07581150e1e)) (q (w 0x408a3fac0d10d65 0x87c1e5480d8642 0x23760c88e8a8797 0x24a6410819716b9) (w 0x1e4a49fc29b17b1 0x186630c83330eaa 0x1d56355880110fd 0xdfa4a3c4030c2d)))) (q (q (q (w 0x27bc3ea49538516 0x25866ed8fd892ab 0x25ac3348197128d 0x110c7024947841a) (w 0xe8c05249638a3a 0x114c08287170ebe 0x38c52c8d131106 0x2b344cb89d10b42)) (q (w 0x21343fc807502e2 0xc243ea49658b0e 0x344c38d89719106 0x2bd452c897092e7) (w 0x25cc3da49718ff2 0x1dca4b2c97112ca 0x115c64f856509a2 0x1644426887b0f6a))) (q (q (w 0x34ac25384010afe 0x24a2253c82110ee 0x1c6c2d0812703ce 0x15fc52e8043094e) (w 0xe0c0af896510ee 0x192c43c883712e2 0x79e41083630c6a 0x265a253c9d10ed5)) (q (w 0x112c275807510ba 0x2b42b185610f6a 0xe0c3ea815f0e36 0x21ec41b89710612) (w 0x112e4108363109a 0x1c6c2c8cc9f0f69 0x1fd44b883090faa 0x147444186b70896)))))) (q (q (q (q (w 0x79c38289cf0e02 0x15320f3c82106c6 0x19444b882df09c6 0x2bb415888371602) (w 0x79c6258cb1052e 0x79e43a83630ff2 0x402419089591275 0xd8c3fc871b12c6)) (q (w 0x164428e8b070faa 0x345428e828b10ea 0x79c32987010d6e 0x220c1b1887f01ca) (w 0x21fc0f38653062e 0x2bec2e341e781ca 0x24fc42089710ca6 0x3941b1887503ce))) (q (q (w 0x214a0f3c87f0ff2 0x6440ca86970616 0x3c9a16fc2c50582 0x13743db430b84f2) (w 0x5a43db444b8fae 0x11fc2e1416982ca 0x17c573447f8902 0x170e0f3888489c7)) (q (w 0x22023b9c8d50e01 0x5843f148378a52 0x21764f788c69083 0x7aa494c31f0f5d) (w 0x14a444841eb8a4e 0x205c7ef8d629277 0xee451484a8902f 0x386a254c5250c72)))) (q (q (q (w 0x1b0c7a845258a52 0x12c617984b0927f 0x484276815f0305 0x131423e81839712) (w 0x3dc2aa44ed81fe 0x43c3c3827301f6 0x13142a18f070222 0x417424687ac8aab)) (q (w 0x29c397448d898a 0x3fc22f848d0f9a 0xcc4276448d898a 0x60a246c555091a) (w 0x3fc24684fd0a7e 0x2a640c1c4c508fa 0xf5c61a89b8891b 0x13b41d684be89db))) (q (q (w 0x150c19884970736 0x131423e8183091a 0x3dc6e387cc8307 0x293c3fd878701fe) (w 0x1cea246cd05149a 0x20c435c84210856 0x4040388715004a 0x5846e38127020a)) (q (w 0xf1441a81630f9a 0x12341d68243104e 0x20743f5882916e6 0x37c0c1882d098a) (w 0x487 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(16,1459221260218761286),(17,170161456337575601869779096912309474443270),(18,2072801),(21,16979533911),(29,120960776290437),(32,1031425481684394036),(33,463926293533294599),(35,901258132033129809413424119852),(40,2040039),(41,104465953792135),(43,2068969200050584712673784680742916),(44,13825794191),(49,11275321384),(51,17047003262),(52,8892393607403165769904),(54,26391030841351),(55,29139809861637),(64,563012081197359145),(66,9408857406568056324258),(67,8707908163813708087502),(68,283753167957860360),(74,1148550411634475177),(75,1148557008100360354),(76,8117490725474106769541),(79,33854018585800178959499308),(80,547226323740569426758552666252),(81,57430765626243213715308701),(82,6510116881),(83,8302034751047790207121),(85,34156065568772145859969028),(86,563017030140936269),(89,8855473075662245838888),(90,68726255132717),(98,6510207008),(100,279807698249605407915045617680),(101,8523636823),(102,108312969494662),(103,1459221260285812740),(104,15504023604),(106,15436669071),(107,1966243),(108,139104395952180),(109,8892371100950639263949),(110,7748474768760792842387),(114,123709420339286),(115,119687567288490561699856416),(118,55528894210053),(121,10000425012),(122,86321663090740),(124,10537312308),(125,10000310324),(126,702643465285042229),(133,218259367059460),(134,307041169708493860410606764060),(140,9408924968811891384480),(150,986374640124461203),(151,3557007377),(152,103915527094324),(153,1040449723772059783),(154,92366560829480),(156,1139531665158414484),(157,16980090932),(159,66498963579883003948712076),(162,69520577224711166858862737),(166,72543961856013857787912213),(172,69827377872919),(173,262472608100382516161531797508),(174,1013430327178879126),(177,756691059061342248),(180,123155772473377),(183,1044961022799544429),(190,8892375571561427796020),(191,32039854985043497655091209),(192,1013428677843853460),(193,1085491219684196392),(194,218259904036963),(198,68727060832285),(201,62129185333289),(204,68727664648261),(207,1148550411634647202),(208,10773348923201055662084),(209,62129789599789),(210,95119098552372),(213,92919806599220),(214,125905424130100),(216,125905692565556),(217,9408852910117939150934),(218,125905155432500),(219,774711505958502453),(220,1135024762164027444),(221,1026915284316102788),(222,1026913085091250229),(223,1148557009375445154),(228,1324083581899038726),(229,5172611193461024747619802575585332),(231,544759510679549847462585999500),(234,262470492037476332790507184132),(237,29140346839060),(239,1035923583082487942),(241,68726255362056),(242,139103523110999),(243,140202094755926),(244,6308945990),(245,6788973838407111024727),(249,131956228079773),(250,81922810978333),(261,224307217989731),(263,123709890871459),(264,138554573168781),(266,876630),(267,572019281996005463),(268,37480611392548597035008028),(272,1031445275443699845),(275,68726725271643),(276,80273342496881),(277,123709756727456),(278,102266259734690),(280,140202833830078),(282,9408956492909435781240),(283,37480611401557445557133340),(284,4685981958108189401125),(286,1135037413527748797),(287,131951932645510),(288,72544072545535535401287812),(289,68010010209961245722525736),(294,120960709066773),(298,38388006936217796808704029),(303,563005482315620381),(304,105016045478050),(305,62871743399174749788635270),(306,1144046262788145329),(308,136903963369668),(309,68725651234869),(310,1116978477548625940),(311,1148544913740783751),(312,16040190086),(313,1013428677172691077),(315,14610298719827592028177),(317,37783433071195672006500360),(323,1139534413132218525),(326,123709756727444),(336,76170812710020874381303895),(340,8043753306917111496837),(341,1466420),(342,123709958062237),(343,12013690932),(346,85771907293237),(347,11141300276),(355,7969556451925133008937),(356,127008962273404),(357,16711483432),(358,103916265185332),(359,1044962122311327879),(360,6509740049),(361,846777896962129972),(362,846777896961998900),(363,828760198978109492),(364,846774597487591476),(365,846777896022474804),(366,17614238573116593933007789571059007492),(367,2292174759633242354063866371145734),(368,999917328065257639),(375,123709487816756),(376,74962256325246109626417350),(377,16711622708),(381,12416524340),(382,8449622216636043550926),(383,136901614182452),(384,572025879736934487),(387,53332153065504),(388,68725986730013),(389,508963388110790697),(391,1080932088410931287),(392,69827377618952),(393,8191322758101015461896),(394,1515572),(395,17114833134),(396,131951194325124),(397,124258908332187),(398,96218609090580),(399,131955824976004),(404,5755942663878540451868),(408,1013431426019033128),(410,125906900500532),(412,105015374389413),(413,563009333156831302),(414,563017031214661709),(415,9335137989765186732189),(416,12684992564),(417,12684861492),(418,626473528865981354678257164436),(420,14647012061239996203013),(422,846777896961876020),(423,139100905906228),(424,139100570230836),(426,9408924968811555553442),(430,1148550411634614491),(431,136901949571124),(435,9297987770049923088534),(437,132502024093748),(438,12819243060),(440,2535581006945450578922960612229140),(441,123709958053911),(442,9335174030110769053884),(443,1148550411030118452),(444,572019281996062765),(445,127008090284167),(448,67798659899040244571357978239244173341),(452,80273342496835),(453,8892344067803103477896),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(462,68010194857552013616144466),(463,69827377635407),(464,631418941572206532424359362694),(465,1459221259950268420),(469,125358017388676),(477,1031448024223162516),(478,12027736550504854511622),(480,1769950940997263366),(481,38388006873148707509223452),(483,117661570228358),(484,126457663250566),(485,6383294111765480226956),(486,1286196),(487,9408839381171007447110),(489,1031445275376517253),(495,123709958054086),(496,15053020595190753755202),(498,923326993851793540),(500,140204444467350),(501,932334193106534532),(503,14647106646730057334788),(504,986377388634980484),(505,9408911456361728376998),(506,119860593524899),(509,6241755206),(518,139101979844796),(521,490925348289355796),(527,5172608729671458850694393765396642),(528,572025875709927444),(530,170161456479584663999728471862468642512942),(531,38387453479846891496267846),(533,69827176570927),(534,69826572378191),(538,7637744768020833730696),(541,1139537163924217958),(544,218257487446025),(549,8264843985735029006344),(552,508967237811183693),(553,563003284902903825),(557,62128917241888),(567,6788973845004180791383),(568,125358822285364),(569,140203236196527),(573,572024229395554336),(575,14161658060),(577,1013430327178879111),(579,1777731),(580,2751643665),(583,563003286044237856),(585,1013431976377712660),(586,584376917884796147473044504628),(589,138003206406292),(593,1139533865389334624),(594,8301958159064376705157),(595,14647012061239996243976),(596,508963389251969103),(598,238715522014035976),(599,2576175538225075449395465035399212),(600,1148557009911824436),(602,252565762797351157964002607108),(603,6375858196),(606,9408924972111030304974),(608,1148544913069760719),(618,441403896880578610),(619,1801492083522560018),(620,4612109407376003186714),(621,56630687965263),(622,29139004432392),(623,262470492037476332792856092678),(624,1085494519158988935),(625,109414159106183),(626,1080995317242536077),(627,110621361578704934185582662),(633,508960089374457885),(637,626473226597592412882832957588),(639,8892344075504718160017),(640,9408924968811823866001),(646,2150098843603384418177577369354246),(647,1013428677172764817),(648,1148544913673674942),(652,29140413915141),(655,572025878931587117),(658,53332153049120),(661,69825498677327),(664,138555176222816),(672,314474552710721136029979852844),(683,3556950021),(686,572024230469304367),(687,3557064723),(692,68177841971287),(694,8523620432),(695,2535563673064706714421764238442528),(697,9408668228994487951412),(700,563017031214538760),(704,136901949448244),(706,15436906723),(708,7181475876),(709,7969660041314437996604),(710,118209849376915),(712,963849491604815958),(713,15053034108739421585474),(716,6510313559),(718,121509860581509),(719,172884214058004656884367110241024872038463),(720,963856087936049173),(721,8191322758101015535648),(722,20605184110272661205574135652058136604),(729,4501505510174121058354),(734,10133774368),(736,9408920465209847726237),(737,117656200806486),(738,91815999348777),(739,11946811561),(740,1071983716048068679),(741,131956026753228),(744,1148545463832207567),(745,103366442385460),(747,68725651185693),(749,72544072563550484002652306),(751,1013430876867543236),(758,20937612838342762561661904518285475858),(761,1085498367919530129),(764,1085494519158989007),(765,67128163885980343808785914185186852868),(766,1842020080779714564),(767,67627347927078),(768,1040435979876712583),(769,1013428677508628637),(772,572019281996030039),(773,68914527674210739202826327),(775,563009331076177940),(776,8032148673972105493696688343695401),(779,13429734148748914294828),(780,307042983687456032971234312220),(790,101165942677649),(791,16711950551),(792,1135039063399170220),(793,1135037413527748780),(799,136901815468084),(802,11878604838),(803,13503584177088541343790),(804,311994441502579288907440308268),(806,69827377602630),(814,1139531666500911292),(815,1080995317645164718),(816,29139809861661),(817,1144045712428351662),(820,68726724976693),(825,4169450593401734242312),(827,4868350298464477935320818852593777),(828,32039854985043497655132164),(829,572025878461538351),(830,1148541614534811808),(832,72541305133054627532251223),(833,140203706245335),(840,140204712591533),(849,851249056633888804),(854,5756041750219114340360),(855,828732157337542743),(857,1026874047126208553),(858,1080943082923106385),(870,9408681751888803446946),(871,9372081020809457844379),(873,37782953708079925550268453),(879,126458401448087),(884,69827377741871),(887,69826572509271),(892,1117016417478754424),(893,139103590449315),(894,139103053660256),(895,144295842370696156140246871918623695454214),(900,1751936540138848260),(901,139104328909019),(902,139104328851662),(903,1787965337157812228),(904,262473514794756239832709087236),(905,1751958533056086060),(906,1823994134176776196),(907,1842008532686258180),(908,8560329707621182726294),(909,1085471976418680977),(910,136900204724276),(911,563017027187785773),(914,3252517),(916,980486898419940586668159139869),(918,3252519),(920,3350823),(921,38388006967747942472499229),(922,76473450484232147501858961),(923,1783483730447679532),(924,2555860939762476901350322098241602),(925,1819512527466643500),(926,1842030525603495980),(929,9150598493086475280504),(930,8892267504960976068744),(931,3350833),(932,72239811696543703319511174),(933,14499618272979467206722),(934,14794766178158820032578),(935,38388006967750141965844546),(936,5838708744),(938,72543998749500355939475473),(939,508967235126427693),(941,3252549),(942,3318085),(944,4686022494356817854511),(946,8707854109071897665669),(948,14942340130748496445506),(949,218257487486980),(950,14610298737421724516418),(951,2576175538829649035164722435473471),(952,56629412298759),(953,1148555359906267298),(954,2271892347914856037619194541916176),(955,3318097),(956,10847149439983603220503),(957,3318109),(958,172884213875445636268416117091897860112430),(959,7010555477212431384733),(960,1085491220154351761),(962,80273342496875),(964,1026900988382969956),(965,1134987379439861884),(967,1143994578694602878),(970,17113989172),(972,828760199582089268),(973,963850593599782998),(974,1139514621251829812),(976,1035908187637710950),(977,1008886589873487968),(978,1135011021691519029),(980,572019281996005467),(981,657604719426961424),(983,12751913012),(984,16979755060),(985,1040435979876663446),(991,56631426015279),(996,16979886132),(997,1787965338097434628),(999,103365905604660),(1001,68177841807427),(1007,104465953087511),(1012,12617809972),(1014,9408884439714182652111),(1015,68916889231285581740482612),(1016,1148557005549748384),(1017,5756041750219114340405),(1018,1040384846008320041),(1019,14942159954874275610630),(1023,139103322169492),(1024,9150666050372171538449),(1025,16979828788),(1027,262470492037476332791446781956),(1028,17114603739),(1029,180241),(1030,8117288054693976645693),(1031,463924643527933961),(1033,626470203840285489743847989396),(1035,15089828501749435277344),(1037,81922609283100),(1039,101166076821556),(1045,2751701012),(1050,896305396288897076),(1051,1117010363385913439),(1052,9371508989979435376660),(1053,101165137297460),(1054,1008887688713732148),(1055,1148544360092270644),(1056,136349911810081),(1057,71939609680768615469858967),(1058,17113186327),(1059,125906699231284),(1060,1148510824584970292),(1061,16711876660),(1063,454900949786730537),(1065,2150098844208105591415719610859524),(1067,2150098844208105591415721020260358),(1069,1117012568181407864),(1070,76171476792805327827804189),(1071,62128917299292),(1072,139103723774005),(1073,572019281996038231),(1075,4361203381411245748106015319760948),(1077,1116972980930379896),(1079,140204712886445),(1081,968382232652865668),(1086,563017031214809165),(1094,101166008926236),(1101,702644564997996597),(1107,123616465476733269268643844),(1113,137454121795636),(1115,1116994974048518160),(1117,69827377619015),(1119,10847144905045612494854),(1126,56631157776466),(1127,103366442246196),(1128,69827377741886),(1129,8523620444),(1130,140200551743650),(1131,22542136090629),(1132,2147663877),(1133,6510272582),(1134,490921499461754888),(1135,56631157776406),(1136,7564052382712138514580),(1137,17113866292),(1138,572024230469492798),(1139,136905372278836),(1140,14832099425),(1141,9408668237791386419350),(1142,1085495064887869604),(1143,51682885394454),(1144,508963389520404559),(1145,140204713017564),(1146,69827377725500),(1147,14966071313),(1148,60480052568134),(1149,140204712886460),(1150,2271904730338006202848682145497134),(1151,6778568709),(1152,17046528094),(1153,120960776331412),(1154,140204713017532),(1155,56631157776391),(1156,102266461036706),(1157,1031425481684066356),(1158,1139543212245614780),(1159,139104060145843),(1160,262470492037476332793191841836),(1161,563012083211083856),(1162,801735302813335604),(1163,101166211055668),(1164,104465953898643),(1165,55528894136325),(1166,125358352932996),(1167,1148557008570015906),(1168,1139529467074683028),(1169,631425288912419899384035377314),(1170,139104395829405),(1171,6912983127),(1172,1080982120820670516),(1173,1130504672546816052),(1174,69825498669118),(1175,1031390842704961553),(1176,572019281996005438),(1177,71939609680689989180268552),(1178,270245117720600596),(1179,1139543211641258146),(1180,12349366422),(1181,1117015860944035927),(1182,121508719468666),(1183,1148557007965905058),(1184,137997098647612),(1185,454896551270432809),(1186,56627600588807),(1187,110016861775403971802210345),(1188,572010484829143110),(1189,62128917299232),(1190,572019281593294880),(1191,68725852823612),(1192,2150190453584585897409895756611588),(1193,1085471976418902191),(1194,64683287305559536889937973),(1195,563012082606710829),(1197,76171182117838041390874757),(1198,563012082606932016),(1199,62128917102660),(1200,9371909864776593686625),(1203,8486502191235264528531),(1204,89620667441185),(1205,68723436593188),(1206,137454121795771),(1207,67625804152854),(1211,62128917282848),(1212,1148550411701772450),(1213,1085498367650955437),(1214,16712007895),(1215,1148555905367113890),(1216,62128917102600),(1217,62128917102633),(1218,5369282601),(1220,5838807072),(1221,10133700616),(1222,9335137996364336988305),(1223,2040040),(1225,103365838430368),(1226,1085498367650693201),(1228,4698177577),(1229,10133700628),(1231,9408852906269715611783),(1233,1121528809239347357),(1234,68010194893611054184792209),(1236,6510313489),(1237,918838238302544004),(1238,16980336797),(1246,55528894357545),(1247,69825297104947),(1248,391858250309730311),(1249,83019436843078),(1250,122602056810528),(1251,238713322789208069),(1253,1080995317645107374),(1255,140204713033918),(1257,968378385436033159),(1258,118761349873757),(1259,13355458647),(1260,1044961022799282309),(1261,2751725590),(1262,756672915240050728),(1265,563000534983155732),(1266,7010591492808464834580),(1267,139099563647028),(1268,68723033915421),(1269,43985028784149),(1270,29139205799955),(1271,572025878662783005),(1272,9297861642864761839648),(1273,1148550411634647175),(1274,2751725588),(1275,69827377766462),(1276,8117513256110117003314),(1277,55528894308390),(1279,16779067539),(1281,594278926303732231058777817224),(1282,1139547610292166844),(1283,563017031214735452),(1284,563017031214342189),(1285,56629546967087),(1286,68726724984891),(1287,1459221259547115524),(1288,16712007905),(1289,3221561382),(1290,828755251108651144),(1291,5838807069),(1292,118761685811348),(1293,1342316552),(1295,1085498367650930864),(1296,16711950520),(1297,1148535564670386339),(1299,8523669591),(1301,495452589698629654),(1306,62127104729096),(1308,1044962122512515238),(1309,30225728331783520252903428),(1310,14362534021),(1312,631419243840446821342454792354),(1314,8523409190731657134287),(1315,60480052510807),(1316,123709488136340),(1317,1013430327178879174),(1319,118761685827734),(1320,1117010915222388856),(1322,140204511600855),(1324,103915527094429),(1325,572024229798355023),(1327,62129789829217),(1328,109413756452999),(1330,314470321470415540720478142508),(1331,56631157776422),(1332,127005942497455),(1333,16778936483),(1334,572019281996062758),(1335,1085491219751608480),(1336,828759099332362397),(1338,69827377872990),(1339,8892344072205848141984),(1340,8302021240249377882269),(1341,563017031214735420),(1342,572025878663061551),(1343,105011884302430),(1344,37783470270965980770877486),(1345,1144052858179518559),(1348,7583858705),(1351,9408920463562660888726),(1352,1139543209225240736),(1353,1044961022799651021),(1354,1035951624051941510),(1355,140200082030758),(1356,123709958054038),(1359,1139548160853319868),(1360,139103322169540),(1361,69827377684542),(1362,1080981565830127687),(1364,69219305189674169667272909),(1365,572025879736934494),(1366,9408911461310067622054),(1367,990910120890474517),(1368,69827377856604),(1370,1085494519158849702),(1371,6912925778),(1373,454892702778335252),(1374,1040432680938946695),(1376,1067435032081506345),(1377,56630687973398),(1378,60480052453414),(1380,131403989008559),(1381,1148557005549879471),(1384,118761014583444),(1387,6789077428895793078366),(1389,828753599424872499),(1390,62129655119889),(1391,66497856797758229383905413),(1397,139104395952301),(1399,6494006103054195196039),(1401,1139534415280095380),(1402,139100905914530),(1404,9408924974859943280809),(1406,1010196854899879905402200621122),(1407,69827377872958),(1408,1148550411030200482),(1411,68725987065885),(1415,1148557009375518910),(1416,8892344075504718643407),(1417,626473226597632967273738862802),(1419,1013428677239939205),(1420,62125158727697),(1421,846777895888355473),(1422,139099563638944),(1423,8214690355266556165292224770646037),(1424,1946337288),(1425,4612194980714644938793),(1426,532369834048249402894339637383),(1428,563009333827960868),(1430,702641815212294177),(1432,16711868600),(1435,102266460979345),(1436,123314603042287727034376258),(1437,115461875015701),(1438,117657878831238),(1439,118205084082217),(1441,53332488708128),(1444,572010485097168925),(1446,1080994217999442092),(1448,118207835963539),(1450,108313439338637),(1451,108309143920676),(1454,3221561380),(1455,138553766846531),(1456,262463237818372264576912957446),(1457,7181492294),(1458,67103352950414751847989380),(1460,572019281996062790),(1461,69827176046639),(1463,1139543212245262498),(1464,130299712094288),(1465,8523595835),(1466,2150175607069564678944540112306220),(1467,7584178256),(1468,6912925715),(1469,69826572460061),(1470,17114808542),(1471,125351506649129),(1472,17114833118),(1473,572025879736918076),(1477,125357547167876),(1479,16912310364),(1481,68725651234845),(1483,131957302001805),(1485,90712930852872),(1486,33853833920188962826453008),(1487,20771337619641134942900394858547036164),(1488,13429788193594314162225),(1492,548905),(1493,69825095983126),(1497,1135025313731870844),(1498,139102583545977),(1499,16712081577),(1502,56631425687559),(1503,59380540940324),(1506,140202833797270),(1507,9408924972660920287408),(1508,59380540940356),(1513,454917444944371744),(1514,76170591758970140002320532),(1517,55531578957860),(1521,1148550411634589886),(1523,120960709066900),(1524,314470623664994976676175855620),(1525,1144011620587798544),(1527,69826370846779),(1528,1148557009375469775),(1529,1148557009375166637),(1532,69825498677280),(1533,2271899778577775274351287710793772),(1535,5369266217),(1539,103366442483887),(1541,1148548762098712766),(1542,74961592143371466978656376),(1543,122060220711062),(1544,91820294217736),(1546,8781690634858913194150),(1547,1324114921604702248),(1548,131949919002691),(1550,1139547059999326328),(1551,8523224515653237719127),(1552,999917878961684551),(1554,60480052543575),(1555,62870636594536924620898437),(1556,1026939476390346884),(1558,1139543212245352635),(1560,16107004001),(1561,995365343147515936),(1562,1085491220020134033),(1563,563003286043754525),(1566,122408425186410819356295234),(1568,136903963369620),(1569,52231030439944),(1573,132503634845858),(1574,53332622442513),(1576,752170964343382117),(1577,10939006996),(1579,436893149622231072),(1582,140204712845475),(1587,68726725288027),(1588,2150158273491163044391431430012932),(1589,9408965509455546138830),(1590,4685981960860659916841),(1591,1139543212379906212),(1592,66498484090639526938181777),(1593,1148555360107741359),(1594,140204713058509),(1596,53331616104480),(1598,8855400979033330728992),(1599,8302025742748419883142),(1600,68726255534157),(1601,130307430326404),(1602,56631426146372),(1603,463924644199129120),(1604,56631426162767),(1605,7248584771),(1608,53331683303456),(1610,68725651431484),(1611,131407076188294),(1612,14966907031),(1615,6510329873),(1616,127558852722851),(1617,455612109564569955078595338310),(1618,572019282331623504),(1620,122607224676495),(1622,1139547610292166804),(1623,1139548160853319900),(1624,1148550411634221218),(1625,69521536635570077949935753),(1626,262470492332655769768214151186),(1627,69827377766429),(1628,119687567256963715040862274),(1629,269902968640626434001976442908),(1631,8486475169637499846790),(1632,8855446031523017130071),(1638,69825901322327),(1640,6493974569610265034833),(1641,572025879736918108),(1643,7584096343),(1647,1148538315932745878),(1648,1085498367919128657),(1650,1148548759615373478),(1654,17114833053),(1655,14094196859),(1656,69826371108911),(1657,572019281391935567),(1658,262471701406067351385574752260),(1660,1144006670839177256),(1661,129757943210147),(1662,745559),(1665,7583875089),(1666,118761685827719),(1667,563012082338471968),(1670,2147647505),(1671,29139205857302),(1672,53329870954518),(1673,1148557009375502524),(1674,1148550411030347951),(1675,7584096323),(1676,69827377520690),(1677,1148555360108077278),(1681,5839020054),(1684,1148550411231813822),(1685,463926291520200745),(1686,5839020053),(1687,139104060407965),(1689,16980590749),(1690,2040023),(1691,9408924972660920205478),(1693,139105000063149),(1696,2150170653798176453410861072367660),(1697,972895731106570390),(1699,118761350340756),(1704,1013431976714698909),(1706,999917878962176135),(1707,122608030015634),(1709,72846340682231216505757705),(1710,9335137996365948010660),(1712,6308945987),(1713,1842008535035191302),(1714,62128917299217),(1715,72846488539933675336818864),(1717,1013431976714756256),(1718,1130525566757953671),(1719,1013428677508309140),(1721,1013431975908999325),(1722,76776087272057784173330461),(1724,1135026966690889852),(1725,140201759989950),(1729,62129789337617),(1732,123153825849411),(1736,631422266302677912840251293830),(1737,126457864577158),(1738,1117020816129425449),(1739,69521425955105635693084806),(1744,1148557009375502556),(1753,32040297616812779986280454),(1755,10847149439983603220486),(1757,563017031214538822),(1760,1148557009173708962),(1762,9335133486711153532949),(1763,3557007382),(1766,563017029805056045),(1767,53332622835729),(1769,563000534513369133),(1770,131957436235919),(1773,139652338819167),(1775,6510272553),(1776,1144031959606591520),(1777,138003474841748),(1779,572024230469492833),(1780,572025879535558743),(1782,15944260919304),(1783,8523751521),(1786,8117540225481078906921),(1790,1013430876934627488),(1794,6510329936),(1795,62127776063527),(1796,1130504671607119966),(1799,56630687858729),(1801,8523726935),(1803,2576128491667288936085707345477676),(1804,124809335308436),(1805,53332622811168),(1809,262463237744553761983627837444),(1810,56631425810439),(1812,14905446626656480772125),(1814,1134986279256858705),(1815,72240992499850645983035528),(1817,66498963705999737574629509),(1820,32038674249289998237229062),(1822,1008926177124515936),(1824,53332153065540),(1827,68725986926624),(1829,262472305979671133941301526556),(1830,549710667369995814319500083332),(1833,572024230469533775),(1836,9408965508355497230498),(1837,1022421581635739802),(1838,572025879736934462),(1840,68723033800733),(1842,8523538514),(1843,454892702644117512),(1847,101167016542358),(1848,572025879736934497),(1849,136903627669652),(1850,1148550411634647206),(1851,2040033),(1854,252559716803036370987714134020),(1855,53329871052829),(1860,10804707336),(1862,572013783833829438),(1864,2150190453584401461496005454520324),(1865,69825297096763),(1866,1148550411634647238),(1867,8560329672983143260247),(1868,589329282504707858800415850583),(1874,7637744766371566289032),(1875,4612194981816908029993),(1876,69827377856572),(1881,53328260268040),(1882,572019281996062807),(1883,828758000491839638),(1887,62129655357488),(1888,62128917282845),(1891,53331481591816),(1892,140199679279254),(1897,12752191651),(1898,238715522013962260),(1900,1148555360108077246),(1901,47833319546887),(1904,1085497268072390852),(1907,14362804387),(1909,855787295642746929),(1910,9408979020804318355618),(1911,69827377356839),(1913,563000534983155748),(1914,1035947774888738918),(1921,8892375604548789969060),(1924,5838905373),(1930,14462711280079942778886),(1938,12819202210),(1946,572024230469156911),(1947,6509895702),(1948,51132458631176),(1950,1071983718196101219),(1953,572024230469533743),(1958,8892186430823780860064),(1959,76775645027646455489609894),(1963,1085491217603772573),(1964,105011884302423),(1969,9150598490336890331256),(1970,8892393607403165581487),(1971,9335137994716478775460),(1972,9335083946569658286237),(1973,7010609525906457469073),(1977,62129655373872),(1980,1044962114592628775),(1981,9408915964910768808070),(1982,17614319690375608294463698737041571844),(1983,7342632901535245418628),(1984,9150566957442246238328),(1986,136349106503713),(1987,16711983273),(1988,136904567095465),(1991,846777896827977890),(1993,53331011706888),(1996,9335043396581496996000),(1999,9408979025751919280290),(2000,140204712886429),(2001,140204712779966),(2002,2292174748450383325177172637827076),(2005,1076464776895651990),(2006,2150098844208105591414070947512326),(2007,1080995317645164711),(2009,9408979020804653899938),(2011,53331481591837),(2013,6913007703),(2017,1148557008704086178),(2026,138001461330070),(2029,9408979020254427988142),(2030,8523413689382341042342),(2031,47831507533831),(2032,628946386445504106124769886382),(2033,32989308690452),(2034,139103456428220),(2036,436900845666435081),(2043,1139532215585407016),(2044,6509895700),(2045,2040024),(2046,17114833103),(2047,136905304703072),(2051,16980476061),(2054,8892375605649106927791),(2055,69822255232231323395088406),(2059,139103053307932),(2060,76473450412165205803139229),(2062,104464745938995),(2064,88859811116179601865359365),(2065,8117414157133615865989),(2066,67405252188283597323616392),(2068,2751643668),(2069,5838807060),(2070,32040002599529584160948228),(2071,1040432680133451863),(2072,139103053660188),(2075,6509740052),(2076,53332152852509),(2077,5369266193),(2078,69822255232244519749271639),(2079,125908712800453),(2080,9335137995815587733661),(2084,62128917241885),(2088,1148557009375174818),(2091,47832312840221),(2092,116011228922022),(2094,1946337297),(2098,1035907085978312785),(2101,136349106503689),(2104,1148557008368713915),(2106,9408979020802640289954),(2110,53329065648150),(2112,7010591508204513697879),(2114,16712081637),(2116,33853833920188962692194320),(2124,1008892084881121333),(2127,8892393615649570152624),(2140,9335183030162929942732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743026 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc090815f0ae9 0x37c26282430a3a 0xcc424c833100c6 0x1dba121c4c508fa) (w 0x1ae431b8aab10fa 0x207441480630166 0x20c4413882d0aa6 0x90c522818315e6)) (q (w 0x2aaa198c47d098a 0x20b403180b3096e 0x29140c180df104e 0xcc4121847d098a) (w 0x26940af84928167 0x14241cd8a890f5a 0x37c05988311542 0x20b412185430662))) (q (q (w 0x1432059c4c50306 0x388a0c1c32f02c2 0x1f341e6832b0aae 0x11e40f483b50306) (w 0x399429d835b06b2 0x20744148aa3020e 0x18c059882113ba 0xebc3be88fc8307)) (q (w 0x14ec1ad835903d2 0x2a8c67e8a271c26 0x1ae436d84030487 0x277403181831d52) (w 0x2084414881d0aa6 0x37bc41140b38166 0x33f447e41838166 0x207441483b30306)))) (q (q (q (w 0x1ae40568a7d1bd2 0x208c4ee88bb0a4e 0x2cc41188db0166 0x11438b432f80c6) (w 0xdce2c98a0c8663 0xf8439e835b13ed 0x1ae423d84f108f3 0x123641484eb103a)) (q (w 0x124e07580e30f95 0x13ac3b6848d0842 0x20a440e86db09e2 0x2cc41186b908f6) (w 0x20a423c448d80c6 0x208c35c847b103a 0x123a23cc32b0166 0x391c23c447b8a42))) (q (q (w 0x208c031848d08f6 0x19ec49644798166 0x1e445fd8713187a 0x1b5430b852b0f1a) (w 0x208c0b3847888f7 0x14bc5b944798166 0x2cc4118063091b 0x33e4583447988f2)) (q (w 0x31c2276c0630dda 0xf343e6450d8a2a 0x11e4059882309da 0x11e4676883088f3) (w 0xd2c0b9902289db 0x2943d6852b8a2e 0x11f407b849d0736 0x20c428b80b31046))))) (q (q (q (q (w 0x1556197882108f2 0x60e27681831065 0x58c1ab81d713a5 0x1adc29781390dea) (w 0x24346998c830d42 0x60c41689371a5e 0x13b441985550696 0x2cc41187eb0a2e)) (q (w 0x11e4418832f1042 0x60e076876a82c7 0x13a43b680d91a22 0x2dec46980c5105a) (w 0x2d247db881d1052 0x20c4412806302da 0x208c0b187cd08f2 0x3d94116432f8166))) (q (q (w 0x3fdc2b281b10886 0x1a7435084e9092a 0x2dbc54f8c2d121a 0x208c3f5882d0c36) (w 0x11e4418813b0166 0x2cc09a882288f3 0x3edc5a4815a826b 0x3a4093812100e2)) (q (w 0x18c197813508f2 0x1f340b6881d1052 0x18e059882302c6 0x18e03182cb105d) (w 0x17fa059c04d1c71 0x4d631b855d1c0e 0x56e29a853d07c1 0x58e5b582530bfd)))) (q (q (q (w 0x130a0dac1b505b1 0x3bd2129c485021e 0x216a165c85b00a2 0x189c2e5432f8a7e) (w 0x13b634f892088f3 0x1974373840d2171 0x2d3437345558a12 0x14dc213455d8dca)) (q (w 0x18a213c39f0c82 0x3145ba4575908e 0x2544712456f8ade 0xa94153819505be) (w 0xb7e16082c50d2e 0xf6c1ea801d0661 0x17347bd85ce803b 0x15541908df48663))) (q (q (w 0x2884265850905e6 0x18c50885e110ee 0xbdc7c74555976e 0x1fe449b828b15d6) (w 0x185e4fa80628b27 0x16843ea816d176e 0x21d42c9813b0696 0x168430b45938aaa)) (q (w 0x212c24887b08c2f 0x21d43ea816d0c2e 0x145c5db85930aaa 0x1adc6f345558b26) (w 0x23ec37388850b27 0xa1c43a85170c2f 0x14443c87f90696 0xa1e17b855510fe)))))) (q (q (q (q (q (w 0x21fc028861710f1 0x5b44fa46178aaa 0x21d430b813b0b42 0x185e14387d500c6) (w 0x21d40b6855518f9 0x185c27482870faa 0x1c2c2a64287804a 0xa1c2aa80251f0e)) (q (w 0x15540288ffd18d6 0x2dc447946178d86 0x1f5232ec70d0c6a 0x28841a888751d82) (w 0xa1c17f855510fe 0x297c43a467b89d2 0x19ec37186051442 0x21fc30b88850c6e))) (q (q (w 0xbfc02888790aaa 0x2394442467b850e 0x21e42aa887f0c2e 0x19ec35b835700a2) (w 0x2424363855c8cf7 0x4ec7c4837f051e 0xbfc2aa87f90cf6 0x2cf41af455d850e)) (q (w 0xc74143435f8b02 0x15742d087f915ea 0xc761a587d502da 0xc7618e802510e9) (w 0x18dc628896105d5 0xa644b0837e8b03 0x3fc08f80770f6a 0x57c43b814d0b02)))) (q (q (q (w 0x1fe43688b1d1f0e 0x185c4428637050e 0x21e417b831d0aba 0x21fc012887500a2) (w 0x18d418b414d8aaa 0x3eb434b81c70b76 0xc84426887b0582 0xd2c3ea8af504a2)) (q (w 0x16843fc8fc30876 0x3ff438642878696 0xa1c0f3866511f6 0x8261048062850f) (w 0x24a218ec34305b5 0x6b40314555866a 0x157622a86b4835b 0x12aa2c0cf250f5d))) (q (q (w 0x1b7464a8a810a72 0x181c44346178db6 0x19ee13f892f15ba 0x1b8a35ac849107d) (w 0x2aa416546e39626 0x81610280628597 0x12f4658842f0d15 0x12f62ea8e950c96)) (q (w 0x17e42ea8a1f1c79 0x1fb434e8d1a8dcb 0x102471e86e78a96 0x32c457c80950bba) (w 0x25632586830ffa 0x152c385c36317c5 0xdfc53481308e5f 0xd1c225477d862a))))) (q (q (q (q (w 0x6f4719817a8897 0x1e42258383049e 0x101c20584690f6e 0x1e603186250d12) (w 0x2140ec884305d9 0x1a84365877d00f2 0x1b94380869d0d3e 0x2543978e3d1962)) (q (w 0x1c2c3fe864b0d06 0x1ff425e407986c6 0x35ec71e409580f2 0x1ff46588a1f178e) (w 0x192c1b187010d92 0x7044fd877c880f 0x1ff46588437155a 0xd8c38086a117c6))) (q (q (w 0x25403188870c96 0x1c043648be30a9a 0x177403c864b06c6 0xc145f74079880e) (w 0x2f9c28683aa812b 0xc1628b852b02e6 0x48c74880491b65 0x3b407483231576)) (q (w 0x64c4de83050fae 0x214444589fb00f6 0x1edc19084a30b0e 0x93a076c1971632) (w 0x188c69d4193852e 0x11fc838822c860b 0x2c3c31086530b0a 0x10de3068ca4880f)))) (q (q (q (w 0x288205dc02f0175 0xac3ea444b85e6 0x184c0cc8bc88c43 0x1b9607c814e8c27) (w 0xfd629f854307e9 0x83a385cd2b0d65 0x17cc3c08c35087a 0x1eac221903a841f)) (q (w 0x1b5c2748c350ae2 0xfd42628cfb0c0a 0xc6435c83930736 0xe8236bc78f074a) (w 0xe862a2847d098a 0xc646ae86d70f15 0xe8236bc0cd0732 0xe4c0c483191cea))) (q (q (w 0xeb41ef46d78dae 0xe6c1d283f51332 0xe4c36b85e300c6 0xc5476943f58632) (w 0x1e3c46884dd06ae 0x14742a2801900ee 0x83c2b881770f56 0x141c262831914de)) (q (w 0x24741d58c830726 0x9440a420f87ea 0x2042107c393041e 0xfd601581e5176e) (w 0x18a121c5530485 0x90a2b8c7a11c1e 0x1e2c1fb83890f0a 0x83c3cd83a507ea))))))) (q (q (q (q (q (q (w 0x2062121c3190726 0x6240c582431446 0x15c2121c20f0726 0xe6c18c85e30baa) (w 0xecc51c880487eb 0xe6c0318999075a 0x1e6c1fa83930312 0x62406688ed041e)) (q (w 0x1e6c1fa83190726 0x83e12183ab041e 0x3f82121c29b0631 0x90c1d5891d07c6) (w 0x2f2430282230632 0x1e241cd83930f42 0xe6c3d0870b00c6 0x1e8c3cd8c5d0f12))) (q (q (w 0x90e1c98815041e 0x4ec2ee884f00c5 0xa7c206898d0642 0xeac05287ab0736) (w 0x1e241cd83190486 0xe4c40a820f0f46 0x18c6ad83d68487 0x2941d687ab1332)) (q (w 0xe6c1cc83190b9e 0x1e8c1c98189019a 0x8ec5ce43f5841e 0x2d742ca896b137a) (w 0x1acc0528197109e 0xc641fa85dd00c6 0x1e241cd87850452 0x103610787a30486)))) (q (q (q (w 0x223450a81f51255 0x2fa0fac2fb14d6 0xc2400c8173015e 0xe4c11180cd03ea) (w 0x104410787a308fa 0x7d618c829d07c6 0x7d2208c94f091d 0x2943d583ab123a)) (q (w 0x18c10787a30736 0x90c20687a10e16 0x1e2410787a30736 0x236467a41f58f36) (w 0x59c083852919fa 0x39041c487850487 0x83c3d1839b07ee 0xc620fac1f50756))) (q (q (w 0xfd21d5c1f5210a 0xfd60fa83190baa 0x3ac22087710e2d 0xf843b682d901c6) (w 0x3aa427884eb0642 0x37c35c8a5b1562 0xc841b1871a881b 0x2ef409245718632)) (q (w 0x7438b84410ab6 0x13c427583e10eda 0x1b6434786dd190a 0x3a407580190ae2) (w 0x206405287ab01c6 0xfd43d08605081a 0x3340c5820f0f46 0xe4c3c283890736))))) (q (q (q (q (w 0x13d41a18018803b 0xb6419086dd081b 0x37c0c58605003a 0x3341c9820f0f46) (w 0x83c20687a2803b 0x103467786da881b 0x62c06682d90642 0x11a0c5c47d0726)) (q (w 0xf8427586bb1b9a 0x38c07587170f26 0xec41db844d0316 0x383c4cc8bff0f36) (w 0x7467d85e300c6 0xc6406f83f50f42 0xe6c1c487850452 0x7d42c3820f0f46))) (q (q (w 0x2ffc031401d8726 0x11ec67d83fd0bc6 0xc943c78ab10c0a 0xc644f1832b0ae2) (w 0x161c1c487850452 0x7d41c980a50f56 0x1e8c18480190736 0x156c4fa4047841e)) (q (w 0x156c1ed43fd97fe 0xa741018065024e 0x11c1fe80630bc6 0x1eac0c480cd0632) (w 0xe6c0fa8393014a 0x18a023c20f0f46 0x178c0be420385f6 0x206c0c5417d8312)))) (q (q (q (w 0x383c4fa879b02da 0x1e84023817d00c6 0x3341cd831907ea 0x83c3d181f50726) (w 0x38bc331401d803a 0xa7c803868916aa 0x2945ff87ab0886 0x2ed40318c5d0106)) (q (w 0x20541648f670c36 0xe6c1cc8319003a 0xe4c111821d019a 0x21ac10787a303ea) (w 0x624476401d8756 0x432023c319030e 0x2f4c64385650a42 0x5c40978457193e))) (q (q (w 0xbd41c340a58afe 0x33614d834b02e6 0x64074896918a5 0x1e8405287ab019a) (w 0xc644f380470bba 0x1bec3c483890f0a 0x1e2c01287a3003a 0x1acc3308062808f)) (q (w 0x18c00e86fb03ca 0x29601287a302da 0x200c8038ac10271 0x1e240528019202e) (w 0x336031801d0df6 0x33209cc5170271 0x292023c78b008e 0x2ed400c8811176e)))))) (q (q (q (q (q (w 0x11c40c8c5d19da 0x2412023c78b0632 0x41444e78d13080e 0xfac361830511aa) (w 0x2963c58319008e 0x7407e88e90939 0x12445b240cd872e 0x3342a787b101b2)) (q (w 0x11c1f883eb0632 0x2943c780250f46 0x3363c5802b0f36 0x37c0b3899b0985) (w 0x1e6c06681390a9e 0xe5c1ca801d0056 0x1e8c02383f107d6 0x296052878b004a))) (q (q (w 0x1a843cd85c703c9 0x34cc49b890d04d2 0xc6400e85170696 0xfac1f880a510b6) (w 0x3363c5804707ca 0x1e6c8428bb703c9 0x216c00e83191ce6 0xf941f583f1014a)) (q (w 0x79209cc78b008e 0xdd4598879b11ce 0x4e407e813b05ee 0x74052885b019a) (w 0x11c1f283f107d6 0x1272052c3190f16 0x33606f80e92062 0x6ca023c015008d)))) (q (q (q (w 0x3dc15441398a8a 0x62e235838a82fb 0x1d1206dc3e301b5 0xd944a941b388d2) (w 0x7d61b28c7283cb 0x2452107c6c31f3d 0x12144b3421d8556 0xaa649c8eb68447)) (q (w 0x219a164c5f70c91 0x14417842fb803a 0xc162fb88fc85e3 0x58a1b2c5f517f5) (w 0x8ec30c416384ae 0x95618482548477 0x14921bac31f0ced 0xee4213438b82ce))) (q (q (w 0x72e0c481ca8727 0x18a021c57f0085 0xa3c03143ab8bce 0xa461488062851f) (w 0x18a149c29300c5 0x69403141a7834e 0xa161428062834b 0x18a14cc29900c5)) (q (w 0x1794031429b8536 0xfd62f180628773 0x18a1fec5d900c5 0xbe403144078bba) (w 0xbd617a806285f3 0x18a14ec29d00c5 0x7dc03141f983f2 0x1fe03f806283ef))))) (q (q (q (q (w 0x18a03ec07d00c5 0x7f403141ab8356 0x7360e6806283fb 0x18a0e9c1d300c5) (w 0x6bc03141a98352 0x7ee0fd8062835f 0x18a0e8c1d100c5 0x80403142ff85fe)) (q (w 0x7fe0ff80628403 0x77a031c20700c5 0x7840dd41df83c2 0x6de0f081b68377) (w 0x17c20dec1e10379 0x7842f7420783c2 0x109e0f085ea881b 0x2002041c1e10105))) (q (q (w 0x17dc2f641e18cca 0x121619a87ae88f7 0x64292c0ff1641 0x156e03d83cd090a) (w 0x3f22b8c31907ea 0x3f652484c50c06 0x165619588dd1d51 0x1db42e3c4eb1685)) (q (w 0x49476380c50ed6 0x38f40b385d980de 0x1e1403d857101fa 0xf941cb801d0712) (w 0x2941fa83eb07e2 0x6b42d545718632 0x16ac12381b68bbb 0xe642ad85a78b4e)))) (q (q (q (w 0x173a2adc571003a 0xe643d085cf83a6 0x1e8a2f1c571072a 0xe5c378852f01fa) (w 0x742b885dd0d72 0x17962ad80a50732 0x2ac471e832b095d 0x21c30280fd1d52)) (q (w 0xf941cb838906b2 0x15c42ee83eb07e2 0x178c0528399003a 0xf7a1f2c5e50ab6) (w 0x23443d1851d072a 0xf9605283e513ee 0x1102257c29b00c5 0x49c09085e38202))) (q (q (w 0x13ac3b6849d01be 0x3142b08e1b09d2 0x741c4878502ce 0x2c022f2c397014a) (w 0x179428e80870c3e 0xfc418c83e50f1e 0xfae1cc857107d6 0x1e3c1aa81a91e05)) (q (w 0x15c418c801d07ca 0xd561f587a30ab6 0x16aa1f2c6430ec1 0x3c9405143eb87ea) (w 0x3bcc59d82c48147 0x13a434989f887e3 0x16b430286dd0db2 0x17721f8c3f1031e)))))))) (q (q (q (q (q (q (q (w 0xeac4be455b87ea 0x1245cf45718632 0x27ec4de8e6712d6 0x1e822eec07b032e) (w 0xaf42ea81ed12a2 0xfc42d3832b064a 0x276c07185dd0f12 0x1e141c4807b13ea)) (q (w 0x11f41cc801d0632 0xbaa2f2c0a500de 0x19e22f3c1d305ea 0xf622f5c7850712) (w 0x10442f5844518ae 0x49c0928ec7057a 0x39a2f6c19d014a 0x38c15e84410822))) (q (q (w 0x39e05287850712 0x17aa208c5230bd5 0x484208856109d6 0x39c0628411814a) (w 0x163a073c5ed033a 0xb0c16286970daa 0x1594274824d033b 0x29472380e7003a)) (q (w 0x11042f58124849b 0x17ae3b680eb01c6 0x1e141c484eb033a 0x11140528e4701ce) (w 0xe242f540e7849a 0x246c20845eb8f0a 0x39c2b085230bd6 0x294723824d088a)))) (q (q (q (w 0xfac0c3835481cf 0xc642f280e70f12 0x4222073c399003a 0x2d60f881ed016a) (w 0x39a0f8c1cd14b1 0x11f407e40e782ce 0x39e07387a3003a 0x18ca07ec2f50709)) (q (w 0x23c345868907ea 0x11ac0c580c304e2 0x1ec3d581b30536 0x640af816500ca) (w 0x41c78481210246 0x1e6c05286d10632 0x320467a418b81ce 0x12ac0f48695075e))) (q (q (w 0x202c3d584ff0a3a 0x1e141c4810719fa 0x39c3cd80a50632 0x3a400c80eb0f12) (w 0xe743d0424d8316 0x16ac2d68ab50cfe 0x11d41cb81870312 0x5dc63f824d093a)) (q (w 0x1e6c1cc801d0632 0x3a400c80df01ce 0x142c3f940198316 0x66073879b0032) (w 0x1e8c07385990f35 0x59c06241898032 0x624278818b8486 0x1e6c05287850712))))) (q (q (q (q (w 0x6600c87a301ce 0xbcc5108ddf0f45 0xc6400c898f0756 0x15c43cd40e790d6) (w 0x16aa0c4c86b01ce 0xc641aa85e1030e 0x1e6c4358399003a 0x18bc3d1418781ce)) (q (w 0x1e6c0c381890d66 0x39e00c886b01ce 0x1ae437a83570f5d 0x6428e85450f1e) (w 0x49407f8a99014a 0x10541a189aa830f 0x5e42bb83870186 0x11ac03280190406))) (q (q (w 0x1ec03b87ab053a 0xdaa0c4c319030e 0xd5c1018ed302f2 0x14742a2878f11a2) (w 0x1ec03b87ab0312 0x61c00c8319014a 0x61c1778b2c830f 0x250445941878032)) (q (w 0x1e8c17d847d0732 0x6260528019030e 0xd8c0e5c1cb152d 0x62419082ab062a) (w 0xbec18c88d30f1e 0x29400c81870f46 0x173c6508394830f 0xc6420381870732)))) (q (q (q (w 0x11dc453879e8313 0x2de41d9873909ce 0x48c82e80ee849b 0x1d341f087210bfa) (w 0x9343578ccd0eea 0x203c10183d91912 0xecc5bc8c8111fe 0x6411487850712)) (q (w 0x2940c487a10afe 0x20ea052c1870f36 0x49406f80ff062a 0x29403d801913ea) (w 0xc54773836a814b 0x61c18c80a502be 0x1ab2052c7890032 0x2942ad807b079a))) (q (q (w 0xc6400e83990032 0x231a00ec1870f36 0xb0a052c5310372 0x7e0758123003e) (w 0xbc0fd858d030d 0x3be17a84ae805f 0xdfa0c3c9c11cf9 0x249c44041fb8406)) (q (w 0xa762a1832e8453 0x11f41d380f70939 0x74c17a8a9685f7 0xd5623e85de865f) (w 0x1eca1c4c2f505c9 0x3c9417a83c700be 0xfd434643958b9e 0x18d43b943978536)))))) (q (q (q (q (q (w 0x20444318c251192 0x15f434e88810733 0xf1e37788c8873b 0xfae3e1906b1469) (w 0x1a742be81a90731 0xf9c1f180870b5e 0xe941aa88811156 0x102c1cb88c10a0e)) (q (w 0x37b21ccc4cb082e 0x24c3f187c320d6 0x386406f839d0136 0x230428383a506aa) (w 0x132c20b840b072e 0xe1446a8550873b 0x6a41f581790aee 0xe742d681fd03f2))) (q (q (w 0xecc40883e707c6 0xe941aa88811156 0x102c1cb88c10a0e 0x7e61cc84cb082e) (w 0x127406f80f104d9 0x1fc03e801d0902 0x5e414c84670186 0x141c1d283551102)) (q (w 0x235438241fd8996 0x28ac464851d0c6a 0x20440838a2703d2 0xecc1f5426d8766) (w 0x18741cb43999156 0x7e420c439788ca 0xe620fcc3a50a0e 0x22041f381f91ec6)))) (q (q (q (w 0x230428383a506aa 0xe620fcc4cb072e 0x7e4313821103fa 0xd5444083971182) (w 0x7e62658507074a 0x22ac40886b5078d 0x98a0fec1790996 0x9b444043998106)) (q (w 0x18ac26588ab06aa 0x2721cec507074a 0xf1e01a81b7079a 0x50c0a08e5b1e99) (w 0x3864019809d02ee 0xce79283c70b5a 0x9243f1812f0fd1 0x1064019809b048a))) (q (q (w 0x1f0c1f588c108ca 0x22ac0fc83b31022 0x141c1d283551102 0x77a019c39d0996) (w 0xe0c15a82ed0f4a 0x386414f836b1136 0x16bc2d6840d0d4a 0x2760bc80250996)) (q (w 0x6dc1b581fd1181 0x2440498f25013a 0x5e423387650832 0x20440fc839d0066) (w 0x141c1d283551102 0x1d7c50740338996 0x1d7c22380208127 0x1ac22087170eda))))) (q (q (q (q (w 0x13c05f409d80e2 0x262444041418186 0x132c28383a506aa 0x21c31583948287) (w 0xf8c0a1808787fa 0x141c1d283551022 0xcc2c183e70996 0x20441f180868287)) (q (w 0x52a043c58307ce 0x50445b831b066e 0x5843f180f1003a 0x2c40af84cb0916) (w 0x7e609f88408163 0x7f60af8de313fe 0x160c0fe80b11f09 0x141c1d2814307ce))) (q (q (w 0x6da058c0330996 0x2c420b85ad048a 0x132c01980870b06 0x2c628383a506aa) (w 0x5843f180f70949 0x132c0a1815f0162 0x16b413f8b9a8163 0x2c47b184090f86)) (q (w 0xf9c06d88c10b06 0xe941aa808700f6 0x21e26580330a0e 0x10641228035036d) (w 0x3e442040358b5a 0x127424081f88163 0x36c31382110162 0x21c0a1815f07ce)))) (q (q (q (w 0x141c1d284cb0066 0x50c0488f848067 0x141c01984190996 0x132c0a18841074a) (w 0x1f8c1a186e48067 0x3d8c20587c302d6 0x50c0af80870066 0xce265850707ce)) (q (w 0xd2043c0f90639 0x3afa01ac4650c3a 0x1cfc27c82810c1a 0x2c639e87130f06) (w 0x1c3c22784470ed9 0x127c1cd8edb07b6 0x1ec09180df01c6 0x23c05141438aae))) (q (q (w 0xa640ff80c3039a 0x6de0478f248147 0x774116812b0039 0x33cc30841f983b2) (w 0x24045b9810b17d2 0x7f65d5853b1cca 0x2a0c44182171159 0x11dc34d42119186)) (q (w 0x23bc00f810a842f 0x28243748737020e 0x2dcc37689010d72 0x74c81742818a76) (w 0x8440fe82f5063b 0x23bc31b801f0056 0x358414081071c26 0x128433286ed0a76))))))) (q (q (q (q (q (q (w 0x7f60e98c1e803f 0x42c00080732041 0x6bc10040738e5a 0xa060d381fe8423) (w 0x1dba1cec4fd0b95 0x3974555887d042a 0xbaa1e3c6b90c6e 0x39f21edc1d10222)) (q (w 0x48c1538e910092 0x1ec0cb8abb1236 0x1344c243eb93f6 0x163c73e866d0817) (w 0x27ec03d86971d22 0x9f41f580eb01c6 0x2342208c19716ba 0x394c2128357044e))) (q (q (w 0x1ae430385790706 0x250c19080ed1126 0x3a43eb81730822 0x9d413e83eb01be) (w 0x214403d89bd16ba 0x223c58c87b71116 0x12c09140ed832e 0xd8c07e4045808a)) (q (w 0x37609580dc81fb 0x2f2095c18f0d45 0x6bc4ec422788d2 0x24a20d7c3fd0b06) (w 0x2c8c443427d86c6 0x105601d889a8823 0x105e24c893d05a9 0x10667bf8d0501cd)))) (q (q (q (w 0x77a212c47d197d 0x43c2c682e704ce 0xce403144758566 0x8b219cc2eb05d2) (w 0x235415882eb039a 0xfe43ba448191d6 0x12ae66088888917 0x18a257c1ad103d)) (q (w 0x3f8a265c1d3080e 0xb2433744fd864a 0xff451c40818102 0x1bbc44a42c983a6) (w 0x81619c82048aa3 0xce617282610401 0x35022adcb790881 0x1bcc47c8a750f7e))) (q (q (w 0x15c635c857f14ca 0x66e30a819b0b1d 0x40722d5c527120d 0x10bc03445df81fe) (w 0x10be84f84c280d3 0x1bf4231c06908c6 0x284a2f0caeb0c46 0x16ec022885704ae)) (q (w 0xbd40e081910b7e 0xa8c34b82e705da 0x222c42882c1058a 0x1161b180791112) (w 0x14545f383a51b29 0x152c0e68e3d143e 0x194c68a86c91faa 0x1f5c52c828b03ea))))) (q (q (q (q (w 0x1ff402280df01d2 0xa2e1b1832100f2 0x1b242a584b302f9 0x1f5c52c81f51a2a) (w 0x43c08887a31b8e 0x1ff4355828b01fe 0x276c0e6428b86c6 0x4c410e815f01fe)) (q (w 0xa2c1a0836b0f2a 0x238c0e5428b8ffa 0x72e1b183150556 0x1b34154805d03bd) (w 0x79414d8c4b052e 0x1eda02ec36306fe 0x343c24487d70e36 0x179681f8be68553))) (q (q (w 0x65c44385eb8a2a 0x1d409381ed01be 0x17b671e871b0f6e 0x17b43eb832d16c1) (w 0x152c0af82a9020a 0x7d468a89930d92 0x21440e081df04a2 0x27a20efc0791116)) (q (w 0x2622efcd0f0bbe 0x152c00e8e3d0b3a 0xacc158822d0a92 0x3f5417681f516fa) (w 0x122204cc7fd06c6 0x49c06f809901fe 0x1f5c38d87b700ea 0x17417a81df0bbe)))) (q (q (q (w 0xd8c3fe80790396 0xa7c0b287b68133 0x9da0efc15f0706 0x75c0f7822d0606) (w 0x7d411642778382 0x9dc4e98fd50562 0x2f9a13bc11106c6 0x355c71e88e10a2a)) (q (w 0x3f545be85490a96 0xc0e088800f06c6 0x303c66f854b0bd9 0x87c18181c100c2) (w 0x49c3eb80df04ee 0x444445807509ba 0x77c03782a90ed6 0x72c02e82f506c6))) (q (q (w 0x1863fe807910a2 0x11619680e90089 0x1f5c38d80610f6d 0x77c04c8111008a) (w 0x224c14583630396 0x4c40e6821c808b 0x4402340618682 0xbd402e40478016)) (q (w 0x2661e48c0e80eb 0x72e1b182f507b5 0x1a74364826f0a99 0x192c1b1870117c6) (w 0x7044fd86b283bf 0x2ab210fc4a11142 0x77c1e2821f06c6 0x79a0efc9f30c96)))))) (q (q (q (q (q (w 0x17ac009421f9bbe 0xeb466f8c0f0a96 0x1c5c3f2875f141e 0x31c07580e901fe) (w 0x21b44fa812501be 0x238c03d88a1007e 0x2e82063c21f02ce 0x157c38b8b5d0f26)) (q (w 0x65c5df840100de 0x128435981671a56 0x87e2c3803f10da 0x9be2a484b317a9) (w 0xe6c1d28d2b1141 0x1f946bc851517ce 0x3644074854b0a92 0x49c07f80df0f2a))) (q (q (w 0xd8c45681671e6e 0x17147ea427780f6 0x11c0cf88a10f2a 0xa2e32583630e02) (w 0x12e455685c50fe9 0x67c5f188a10516 0x192c250804706c6 0x279213bc277008f)) (q (w 0xa2e68880e901fe 0xaa632981cd19c9 0x792145c28b0fc9 0x145c1a241e58f4a) (w 0x1f9c699834b200e 0x1f1a181c0df01d2 0x10ba1a2c7e7025e 0x11e4479406980d2)))) (q (q (q (w 0x247c107870d0a92 0x1c3425986e2841f 0x3ff45c086910902 0xbd4107847d0d86) (w 0x11e62a18b10885f 0x12ce003807f0e91 0x12e62a2899f1b2d 0x932067c75f019d)) (q (w 0x320447f83d909b6 0x9362bf83b3101e 0x248a260c4c50981 0x15363258bc712f6) (w 0x12e22b9c1790ae5 0x13141ef87050872 0xe7225cc54508fa 0x267c41a84991a8e))) (q (q (w 0x11f426283df0982 0x172a1cec0d70a8a 0x2b42118c5110462 0x44c1c282b50ad6) (w 0x8b43818a55051e 0xbac35082b30562 0x74c19784730b82 0xd8c11880d705ea)) (q (w 0x15ae0bb877e81af 0x722cec80b0f75 0x3600b8013001a 0xa6c5e38a1f08be) (w 0x4e325835d080e 0x5e23286250d11 0x1a7428383a50069 0x3201aca1f1b2a))))) (q (q (q (q (w 0x131453b822b14de 0x11dc28c8cf48457 0x7fa22fc8cd0d32 0x19f42e545c580a6) (w 0x139405c45df9012 0x375433a82750182 0xa4412740b98c6a 0x174a148c1a9011e)) (q (w 0x1f40ff44e5834a 0xeb41fd45d383a2 0x74408889168bd7 0xd3c27245ed8406) (w 0x325c25d434f8406 0x1c0c382869f1ada 0x135626984d489cb 0x30404880a90b95))) (q (q (w 0x11842e540a98282 0x36da054c0a908ce 0x70456245cb8722 0x17c612d8e388bdf) (w 0xd8c03a82a914b1 0x170617a85c08beb 0x3242301c06100e9 0x2b2c7ed44498892)) (q (w 0xa4631482908c33 0x18a30ec2991ed5 0x15d20f8c61d03e2 0x1f7c090462980c2) (w 0x5b4279462b8582 0x93c204846c8c5f 0x30e04780c3086a 0x15343f684650019)))) (q (q (q (w 0xd742a28d1b0d3a 0xcbc35285ce8813 0x1a943488084886b 0x74c197847320b2) (w 0xcc2236c36305ea 0xd8c175843500be 0xcbc35282f503a6 0x1a0c373800c886b)) (q (w 0x1a8452a44738c96 0x287c239454d865e 0x11ce14d864b080e 0xfec5e986350b91) (w 0x17c102445188a2 0xff451c833100aa 0x33d2102c1d30b06 0x3eac72c43318a3a))) (q (q (w 0xb821b4c21b06d2 0xbac17387071396 0x1b60e3806c85c3 0x71e350836905c1) (w 0xb62170c2b11d91 0x3207ac0f515be 0x81c7bc4369948a 0x24bc50989850cea)) (q (w 0x1726355827f08b2 0x6d22b7ce470add 0xaac088831f1036 0x2063398080836b) (w 0x177a0c5c38b0315 0x1baa1c5c1770a1e 0x1424006801704c2 0x2fc45878fb31b82))))))))) (q (q (q (q (q (q (q (q (w 0x176200bc35d0c96 0x1db2130c16700f6 0x3fc3b584c30bd6 0xf444c58c0e8a13) (w 0x1fc18c450f875a 0x4400e45d980fa 0xfca005c0150016 0x3dc28d4011839a)) (q (w 0x1b7c18f84970936 0x1c1c1cd86a105ce 0x11f41d6843912be 0x107a00ac3ed07c6) (w 0x2c147828506c6 0x1841a6827c87c7 0x5cc50143ed8556 0x10e603b8f92883f))) (q (q (w 0x49468380e303a9 0x59c81b85c70892 0x1c428441d58aae 0x7542e389770626) (w 0x125e22a847d02ce 0x107c05c805907e5 0x1f143f2806502e6 0x11541688dc7024a)) (q (w 0x2e041b1889302ce 0x17a42ec81f08173 0x3dc40583d30f6e 0x7546e387d703e6) (w 0x128410a82f50d56 0x3fc24380b90016 0xf2404c83190976 0xd8c23e822307c6)))) (q (q (q (w 0x3a9204cc1cb05ea 0x19414c80b98116 0x344409287c50fca 0xc6407f816705a2) (w 0x224c00a82530986 0x72c17a836308fa 0x2e200ac0991702 0x125a05cc2990bb2)) (q (w 0x106c25082151a2e 0xb9a00ac0150132 0x1eda0e3c00b038e 0x371c40587d70172) (w 0xc7c07f8099002a 0xd8c17a81c7021e 0x494723817e802b 0x59c07185c7018a))) (q (q (w 0x219444788c3206e 0x128410a8b81002a 0xd8c17a81c701fe 0xfb200ac1cb0742) (w 0x5404cc00b0406 0x2e668887e4802b 0x71e7258dd31221 0xbb41e282b30311)) (q (w 0x6260e9831f0986 0x7c64bb84490a11 0x7fa111c44107ad 0x16942b242d180ca) (w 0x7cc0b481248633 0x1764016803117ce 0xa3c0d381ff00ca 0x195c32c80ff010a))))) (q (q (q (q (w 0x16341f982eb0d4a 0xd8c17a832f0312 0x2c00a81d308fa 0x110200ac0150a9a) (w 0x130c18980ff13da 0xf4a016c3ad0a1e 0x15f42dc403181ee 0xd1c07f80b882d3)) (q (w 0x2c040e580751b22 0x2c00a81bf06c6 0x8341b286688313 0xa3e34b871e841b) (w 0xa3a189c3cf0b72 0xedc0e485bb0bfe 0x15bc32383630626 0x1e5c3b6872d0dda))) (q (q (w 0x171c72380c50e96 0xb623e802c8393 0x1aa40b4c63502d1 0x8b44bf82b11cb2) (w 0x5a42d4428f8016 0xa4c30f81a90d0e 0xb40108443051e 0x1d6c10681c904a2)) (q (w 0x11f406285c70eda 0x161c25082150cca 0x86723801507ea 0xd8c17a834706fd) (w 0x1f640b4c29b1602 0x1bb4010802d09ce 0x1db418480150cca 0x854062874b0f2e)))) (q (q (q (w 0x59c2e38e470942 0x5a43ed40218016 0xd8c272402d8016 0xc240168021090e) (w 0x6fc02280150312 0x54239800b002a 0x86005801506ee 0xb600584070811)) (q (w 0x12e20b4c07f0179 0x84016c02d06c6 0x59c2d14015802a 0x8600a847d08aa) (w 0x860108b811185 0x860108b811125 0x2820c4c58307e1 0xfc40428321044a))) (q (q (w 0x11f42c183d30752 0x2ea413040858016 0x128410a80150143 0xd8c54741c98042) (w 0x375421980ba844b 0x256c3188c0b0b5e 0x22c0f985150796 0x2f9c1d48dc70fae)) (q (w 0x48c1d4815f01be 0x3fc18f810f024a 0x221c3db8363044a 0x10344448ea70cf6) (w 0x223c01086d10d56 0x2ee0e4801500f6 0x38c08285dd1475 0x1ec4fa806f024a)))))) (q (q (q (q (q (w 0x8fc0f98be6844b 0x130c1df83c5051f 0x624443429388fa 0xa4c3eb832d1646) (w 0x130c1d689990736 0x54447802108fa 0x20320c4c0bb0392 0x221c2e88b2303e6)) (q (w 0x22c1e58085040e 0x37c07487b70fae 0x494091815f02ca 0x62407f831f021e) (w 0x84355807b0176 0x860e48015111e 0x216456821f018d 0x199400a804704ee))) (q (q (w 0x2840058021037e 0x1142508215002a 0x860058021037e 0xc541bb890b04f9) (w 0xaac00a84a10d66 0x1f5a023c00b0042 0x11e0238021079a 0x1ec02385250f29)) (q (w 0x2922010c0150042 0x1ec1cd812301be 0x2f1407f80151332 0x5601083df075a) (w 0x31d4010c00b085d 0x542a58549001a 0xc8452c828a808f 0x230c23982a900ba)))) (q (q (q (w 0xd8c17a81671296 0x151428e80471126 0x180a023c00b002a 0x11c04c80a188e6) (w 0x151402240478016 0x163412040bb802a 0x4fc02c858c818f 0xa640488173017e)) (q (w 0x327c2b187c10886 0x252c3f081f3047e 0x152c2a4800d0a3a 0x59c0e582f5002a) (w 0x6202cc0470612 0x18aa00cc31f1232 0x62619680e902c2 0x641d3828f0fae))) (q (q (w 0x16417a81cb06c6 0x152c2a4800d0a8a 0x1bfa02cc047002a 0x49c09280e3020a) (w 0x38c3b6844102ce 0xc243e8862b018a 0x57c1908a59091e 0x3f41bf80bb0552)) (q (w 0x16417a83630536 0xfdc28e84a1042a 0x542a58549001a 0x11e00580470da2) (w 0x2c02380a10132 0x230c67687e0808f 0x59c4fa894b01d2 0x14745d48c3104c2))))) (q (q (q (q (w 0x143202cc047002a 0x179204cc0f90686 0x27d42b080df09d2 0x542a4854b0a3a) (w 0x11c02c84a10d66 0x77c042405982ce 0x31d4332854504ee 0x542a58549001a)) (q (w 0x21410a8260810b 0x11c5d480590942 0x13a42f286b280b3 0x27d42b0805901be) (w 0x152c28e84a102ce 0x16602380150a92 0x224c695839b0199 0x221c0cb85dd117e))) (q (q (w 0xf0428a872b0bca 0x3a407181050fae 0x27d4092806f01be 0x152c2a4800d08fa) (w 0x11c03d88511116 0x21600a854500b2 0x2860e0864515dd 0xb046ab83210295)) (q (w 0x2844e982a30562 0x37c11f80f106c6 0x152400680910a2a 0xc8420840a18a96) (w 0x223c050850d0bca 0x33b428a8893008a 0x5840b287d70f6e 0x1524006808502be)))) (q (q (q (w 0x151402c80470a96 0x21140924045802a 0x216022804700f6 0x5943eb80990f6d) (w 0x114042815f02c2 0x1524006854500b2 0x34da00ac0150a96 0x73457a404583a6)) (q (w 0x21604a821880b3 0x2565328cf11221 0x26616082370585 0x1a7432a8a930019) (w 0x8d2050c68d0d0a 0x25e005809718ea 0x1d8a05dcc4d0f85 0x2302066c3bd0782))) (q (q (w 0xad421241bf9bde 0xee435841c99136 0x17e406d885a83bf 0x310401d81c881b7) (w 0x726028847d098e 0x11d2103c3530521 0x3210fc051001e 0x72211bc46108ce)) (q (w 0x8fc24c41c989d2 0x9de20a84988483 0x2f1213ec7191e9d 0xa2e23e84c504ee) (w 0x282147c1711a19 0x204a050ccaf0c36 0x73e3758b97039e 0x53a148c32b1269))))))) (q (q (q (q (q (q (w 0x23c2ec814b01a6 0x187479281a90186 0x30e00581730532 0xbac3508faf0e01) (w 0xedc26f40d385ce 0x164c699414b8762 0x3f720d4c8911182 0x6a445583bf03b2)) (q (w 0x24347b4862710b6 0xd2c7f29007135a 0x30520d4c00b09d2 0x19545df88ab2082) (w 0x26b449b892510b6 0x401c302834b1fca 0x73a149c00b113e 0x230458c87c302e6))) (q (q (w 0x6a444f81970526 0xd2c4d68d330d8e 0x39fc3f141a989d2 0x6a669a88910352) (w 0x73e14282f5180d 0x18b40af852f0175 0x2c1a582f51f32 0x282149c89109d2)) (q (w 0xa41d140a18d8a 0x6fe0df88908553 0x266c17542b19a6a 0x5b417a8f25039a) (w 0xa4c3f180e91122 0xac449b8aeb0352 0x6a60058d3509d2 0x5b407489f50041)))) (q (q (q (w 0x23247d080970fc6 0x34d444884e90352 0x25e0b380ba8043 0x309a0d4c63505e1) (w 0x3546c980bb02e6 0xbd43164007800e 0x66c2b840d58016 0x25a0cdc57f16e6)) (q (w 0x1f8c297889101aa 0xa4e44888c709ea 0x158c0b9829f19a1 0x15602d80550176) (w 0x165c2cd8d931acd 0x1b3c62580db0bca 0x2d4406e812d17ce 0x15407380f10566))) (q (q (w 0x11f40188a510986 0x193c670405b8016 0x296426180070ac6 0xf9c11e85bd0016) (w 0xa7c811808b027e 0x13a464f87c302e6 0x3dc004816708fa 0x1e46384f50fc6)) (q (w 0x4b40d98f810181 0x5cc14f844301e2 0x2ec2b180e70106 0x1c52884c300aa) (w 0x13d43f184e900b6 0xa4c29786ed08fa 0x231c44881670562 0x49a003cd350042))))) (q (q (q (q (w 0x1ae452d83e11ac6 0x22aa02ac07b02ce 0x22d401f805509c2 0x10c4343405b90d2) (w 0x17942cb859b087a 0x4b45f386cf1896 0x3c41598b5101ba 0xc4528805b01ce)) (q (w 0x2c46386ed08fa 0xcdc6ab814680b7 0x240b990230116 0x25e04b800981ee) (w 0x49c07580e31cf9 0x21a445a803f00aa 0xfe03d819702ce 0x4b42a7843f2049))) (q (q (w 0xfc073808301e2 0x327c3e18173053e 0x25c4488a510dda 0x13a4003805b113e) (w 0x13d43f184eb09e2 0x231c15882930a5e 0x1e69a88910042 0x22c52c84b30021)) (q (w 0x1f0c0b982992046 0x2c17a83631016 0x1474296876d0ed6 0x158c00d8869116a) (w 0x232427584f102ce 0x1f8c4608455000e 0x224401088c709ea 0xb0a008c4e91a6a)))) (q (q (q (w 0x6e1d182a901d6 0xbd40e583630031 0x34d400388c90022 0x661a380748023) (w 0xfe00584731602 0x1f8c01f82fb0469 0x224401088c709ea 0x1c464801109d2)) (q (w 0x11cc00c403f9a6a 0x294424040198016 0x1f8c01f801905ea 0x224401088c709ea) (w 0x34d400388c90022 0x2cfc46040118016 0x1a842718d908033 0x29445be819f181e))) (q (q (w 0xfe005803106c6 0x189417d81bd0325 0x1b24328885b0136 0xfc1b18b7d0e0a) (w 0xfe0058b01068e 0x24405f804f0105 0x5cc14f80090366 0x381422184570f86)) (q (w 0x6401f851d046a 0x232427a87e30022 0x224401088c7000e 0x3032003cd3509d2) (w 0x131423e84e90076 0xbf200cc0070023 0x227a010c53f0a86 0x1ae4274802114f6)))))) (q (q (q (q (q (w 0x6401288c7065a 0xfe46080070fc6 0x131423e80311819 0x22ac0e980c6809f) (w 0x294425f83ad16d2 0x840be889f05ea 0x131400885430a7e 0x4646084e908fa)) (q (w 0xbd41ed81b70281 0x84202ac00b0532 0x17341df801d04ca 0x74c2e782cf0b1a) (w 0x74c659405b8b06 0x4401f40758b1a 0x16a008c0071192 0x13a4145405b87fa))) (q (q (w 0x2c2e04083800e 0x20c0bb8d6a8117 0x13a400880838a8a 0x9fc6c14011800e) (w 0x26e03d8a1a812f 0x232401f84e9009d 0x1c2748021000e 0x230426282c6807f)) (q (w 0x90205dc025118e 0x2ec44f40c186f6 0x20c0088007007e 0x3932008c00709d2) (w 0xec24c8277056a 0x3d5a01dc00b08fa 0x8aa01fc00b05ea 0x22d40cd408382ee)))) (q (q (q (w 0x13bc1fb851d10d2 0x232401288c70fc6 0xa741cb889f1156 0x2ee00880070032) (w 0x101c346840f06a9 0x119414d84e90176 0x1c0088019053a 0xb400380110106)) (q (w 0x227a00cc011000e 0x231c01d802104be 0x131423c87e3004a 0x1c008801909d2) (w 0x4600380110106 0x101413440198392 0x37f42bd8a79001a 0x44264801902ee))) (q (q (w 0x4fa003c00709d2 0x1c4bb400f801e 0x4644881671182 0xbd4175805906fd) (w 0x118c60e40198016 0x647928aeb0c46 0xee005847d0536 0x2f9c60e86e10e69)) (q (w 0x7340ff8039007a 0x1fc17a829b15ea 0xe6005803b14a2 0xdfc79282e30501) (w 0xec528807f0072 0x5ec00582f50536 0xe600582f51522 0x39c23480af02d1))))) (q (q (q (q (w 0xacc12482350a96 0x2c17384811b22 0x11a404680bc8077 0x216a01ec2351952) (w 0x9243288271044e 0x2df458087050d92 0xec528807f007a 0x72c1b181e502f6)) (q (w 0x32dc46480fd00ba 0xe446382f50536 0x2c00887e31122 0x5ec03e802e8073) (w 0x74c2658a910402 0x2c203829b05ea 0x232442e80110072 0x22443f1803908e6))) (q (q (w 0x141400640398022 0xcac39b403b8a2a 0x11cc2fa403d864a 0x2fe202cc00b05ea) (w 0x1644648167000e 0x27d444880110072 0x1f8c074889102da 0x1665ce81ee8073)) (q (w 0x1c6c52c89c51a29 0x23241b189a90f86 0x2c003816711a6 0x4600880391122) (w 0x232201cc5230295 0x231c196800711ea 0xe8202ec011004a 0x267c13b86f90982)))) (q (q (q (w 0x11f43f1805d178a 0x1d202ec011098a 0x131423e85d9021e 0x13e010804e80eb) (w 0x1c0278cd3113d 0x142c4608025118e 0xab2027c05d0022 0x131402788c90a8a)) (q (w 0x472027c05d0022 0x2c116405d81d2 0x2be005897e80ff 0x296205dc00b0261) (w 0x2c53840bd8016 0x36e005836a818f 0x2bd206ec00b11a9 0x2c3ce40e78016))) (q (q (w 0x3de0058b1a81e3 0xdda08ec00b166d 0x2c65841318016 0x51e0058a90827f) (w 0x29020b4c00b0fe1 0x2c79241938016 0x6ce005833e8337 0x40620dbc00b126d)) (q (w 0x2c83a41bd8016 0x72e00584b08393 0x21ca0f2c00b12f1 0x2c31642118016) (w 0x8b60058334844f 0x268a11ac00b16dd 0x2c10e423d8016 0x9960058366843b)))))))) (q (q (q (q (q (q (w 0x24fa134c00b0ee5 0x2c2c042778016 0xa06005848484ff 0x67a145c00b0979) (w 0x2c1ca419f8016 0x83e005820e8527 0x155214ec00b0c51 0x2c05142b18016)) (q (w 0xad60058eec8147 0x15aa171c00b0831 0x2c0fc42f18016 0xbee005846c83f3) (w 0x18217ec00b0ae5 0x2c19c40618016 0x2e00580168627 0x23d200bc02d1191))) (q (q (w 0x94463832d000e 0x13c01f87e30022 0x9c42f940078022 0x9241258141017e) (w 0x5e407b83850336 0x1c00b402d88d6 0x82003c04f0022 0x17407f8a990e86)) (q (w 0x1f8c0af800700f6 0x44027822b02ee 0x5dc3f1825f113e 0x13c01288c70456) (w 0x7fa003c0070022 0x281c44f40118532 0x7140b181ee802f 0x17617c81de809f)))) (q (q (q (w 0x1a05fc4c7000d 0x10da003c0bf1ff6 0x2fe2908c3d1672 0x328a07bc2f503f9) (w 0x5061d986370bde 0x398415382a90445 0x13dc3b6875b13d2 0x86c32d829282c7)) (q (w 0xff40e98f4f0b9a 0x1bbc45541c58b06 0x23240038881038a 0xc7444041df9182) (w 0x7f617a88c9000e 0x1f0c835816b023d 0x3ad40fe88aa823f 0x232446081df113e))) (q (q (w 0x22420b5c0071102 0x218401288ab0c12 0x22020efc0071102 0x26a0fec0071bbe) (w 0x5e43f187c301d2 0x40a210dc89102ee 0x654730424981d2 0x13dc1f082490bfa)) (q (w 0x14ec039419589de 0x9261ff8f3880e7 0x92472584d31cc9 0x220403d842d032a) (w 0x232443488b5000e 0x77c46381fd1182 0x5ae0b588c11192 0x77e31e853714e9))))) (q (q (q (q (w 0x7f6165803310b5 0x5ac01285991121 0x9260038881118e 0x92e0b588c911ea) (w 0x1c464853b1101 0x10b4374891084bf 0x220445a886904be 0xc9400388c11192)) (q (w 0xcf412582490656 0x232435c88c102d6 0x1c4408cfd0492 0x1f8c81c888082d7) (w 0x94448800719da 0x20da124c16b118e 0x17c0d4424b800e 0x126444f823f1226))) (q (q (w 0x1a9435383fd05d6 0x74c197843505ea 0x1f8c6ef83631182 0x154c22a84f5099a) (w 0x13a446080071102 0x26c3e1405f82d6 0x15ec1dd823701be 0x2c8c44f80330436)) (q (w 0x2244404823101ae 0x13a412488c100be 0x1f0a02fc16b06c6 0xd8c17a861d1b9e) (w 0x220422a824b1bbe 0xc84003816b1182 0x392a04dc32d0fc6 0xe0c1fb82751ee6)))) (q (q (q (w 0x26c448823102ee 0xc8419686d50fc6 0x22d4434836300be 0x5ac45582491182) (w 0x48c15e8b5c8137 0x9d408381a980f6 0x22c190821b8706 0x1f8c0bb836300be)) (q (w 0x26c27584ef1122 0x22ac12480071102 0x3c24440405f82d6 0xcc1c5409b800e) (w 0x65c0b2889f0f86 0x220408382c50242 0x10146f1424b800e 0x220212fcb7d1aa2))) (q (q (w 0x227a138c0071276 0x2df4591869f03fa 0x9c4404851101ae 0x5ac1b188ab1182) (w 0x1adc00b41fd8a3a 0x8c41568b7d0066 0x7f419687e304e2 0xd8c45588c10a3a)) (q (w 0x217c460401782d6 0xeec06f824a83fb 0x26c44f87e30066 0x224411880d71646) (w 0x5ac1b188c103fa 0x230442f88908067 0x22c0bb821a83fb 0xc8419687e303fa)))))) (q (q (q (q (w 0x1c44080170066 0x5e0b583631156 0x922019c2f50409 0x28aa00bc05f002e) (w 0x1c44083b3020e 0x5c1b187050c6a 0x1474114405f82d6 0x5e00b800700be)) (q (w 0x47a02fc2bd1651 0x40a417a411f81d2 0x3a408f829f005a 0x4034178416b802e) (w 0x145c0e781b283fb 0x8a445541b38696 0x81600388810a52 0x74c21a8e971191))) (q (q (w 0x22041028017080e 0x59c08389db000e 0x1f8a102c0071102 0xbd401f802d023e) (w 0x22440038881020e 0x47e00b829b040a 0x86e0038a271101 0x216c329803503e9)) (q (w 0xd8c404811905e2 0x142c00b821b1192 0x22ac0b587e302ee 0x1c4408107023e) (w 0x9b201ac2051122 0x5c4558035052e 0x47a01ac0071102 0x5ae00388811312)))) (q (q (w 0x7f4346861f0335 0xed473e41f58baa 0x38c0f481fd80f6 0x227c0cb85570246) (w 0x5943e1846b03ea 0x21a4464853b02d6 0x1c4408107002e 0x47c03d82051122)) (q (w 0x26c3f180350b62 0x3b2464c819282d7 0x1a84365834703b2 0x2f8c1c182f10d3a) (w 0x5ac32583630e02 0x1f8c0bb8035002e 0xd610288910136 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1805979735667294212),(3,14429388853),(4,1004423673719955589),(5,1148557009375518945),(6,14631420108),(7,66498963579883003948662919),(8,6789149506832943874088),(9,1148550411634614312),(10,17114521721),(11,136355548954677),(12,1139515171141763112),(13,11953940561512599298098),(14,9798992004),(15,572023680713547829),(16,1031448024693047511),(17,170161456337575601869779096912309474443270),(18,2072801),(21,16979533911),(22,1085491217603887249),(23,7932847639952155000872),(24,1031445275376590981),(25,1148544913942167592),(26,136351253987381),(28,2150190462955126202616408929902613),(29,14832746653),(30,14610384314609596538926),(31,132506251927592),(32,1031425481684394036),(33,56631627087879),(34,9408924972660920205352),(35,140202161938472),(39,572013780679335944),(40,2040039),(41,104465953792135),(42,64987437370483243087880232),(43,2068969200050584712673784680742916),(44,2271892336428437271148201213296648),(45,76775645023141755612495912),(46,16711983144),(47,37782916814591226966089749),(48,12684001320),(49,8560118009300832550952),(51,17047003262),(52,596758433491956377602642804886),(54,56628070391815),(55,29139809861637),(57,14647286807758991958057),(58,72543851180086004466917416),(60,1148550411634606176),(62,79723788034088),(63,12483674284),(64,20937876514619975096159613612529623048),(65,132506252402845),(66,314474250737655754643588087836),(67,101166076895284),(68,283753167957860360),(69,1148549861475590184),(73,1837523628246237188),(74,21103644623547587729727411729937678380),(75,62129789280273),(76,307041168601522567406644592660),(78,2292174758727433505135374113062921),(79,33854018585800178959499308),(80,626473528865958841630070276271),(81,515038672981673185738579050536),(82,1135024762163822644),(83,8302034751047790207121),(84,4868335443787030466444542472159367),(85,34156065568772145859969028),(86,563017030140936269),(87,140204578291884),(88,1393950400152230496287603991750786850968797200),(89,32039153918680209994088487),(90,2535578531065519451496867065626632),(92,9297861642867714727958),(93,12685000756),(94,12685000861),(95,67798842475394741524407004547374637122),(96,72544072563550484002652317),(97,4868345349122356918502805646483496),(98,6510207008),(99,101166882226333),(100,279807698249605407915045617680),(101,8523636823),(102,252565762797351157966351540230),(103,1837523628984934404),(104,15504023604),(105,77077876473529167217361046),(106,10537279528),(107,9408920468511133179944),(108,139104395952180),(109,16174546996),(110,17114325164),(114,123709420339286),(115,16980091054),(118,594278923388898936994281201705),(119,1085495064686297128),(120,139100905914420),(121,10000425012),(122,66497856856305024539598900),(123,1040401339219894312),(124,10537312308),(125,10000310324),(126,140199545012264),(133,218259367059460),(134,307041169708493860410606764060),(140,9408924968811891384480),(142,12483698833),(143,136347495342120),(149,851271047671849061),(150,986374640124461203),(151,3557007377),(152,140203907596340),(153,1040449723772059783),(154,572019281995890735),(156,1148541615004549206),(157,16980090932),(159,140203907670193),(160,6788973845004851929175),(161,36558151164366063999187779287060389910),(162,69520577224711166858862737),(163,139104395657376),(165,262474421489111940856354873365),(166,139104932773974),(172,69827377872919),(173,15053115179580162408514),(174,1013430327178879126),(177,20771337617173416294334271359644246045),(180,140204712591520),(183,1044961022799544429),(190,981903479848280197),(191,32039854985043497655091209),(192,1013428677843853460),(193,14647169694375189127191),(194,218259904036963),(195,2069021205924720496395456960593924),(196,855785092659191837),(197,58280626544706),(198,68727060832285),(202,2535563671855522694437697174708253),(204,68727664648261),(205,1564844),(206,4612140933120600080404),(207,140203907670245),(208,10773348923201055662084),(209,62129789599789),(210,95118829191208),(211,95118829854760),(212,274748717549297686),(213,90718635196456),(214,125905154768936),(215,127008962027560),(216,125905692565556),(217,139104395436072),(218,72543998754040793568542748),(219,139104395952302),(220,1135024762164027444),(221,1026915284114505769),(222,9335137989766260457629),(223,1117024664016642168),(226,9372026980363983831080),(227,1393940870584299983679428142381370126870364188),(228,1148557009375322301),(229,140204713123892),(230,11745419304),(231,12617900072),(232,11208286248),(233,15503515688),(234,37783101304552711313072150),(237,29140346839060),(239,572025879736803407),(240,1117018609252900881),(241,68726255362056),(242,140203907678439),(243,140202094755926),(244,6308945990),(245,6788973838407111024727),(248,302206469087765898425403519683430455631876),(249,131956228079773),(250,72846304058991485274947741),(251,128104984272936),(252,8523170473009478852740),(253,855787295104991272),(254,252566064770529112848538419204),(255,6789194543930004275240),(256,8560118009300832780328),(257,12415565864),(259,9335083920729994043432),(260,8560118009300698333224),(261,224307217989731),(262,2535578529251724983796537707946037),(263,1148557009308393687),(264,118210721669252),(266,876630),(267,549493036716580914),(268,37480611392548597035008028),(270,11544084532),(271,1121514517064474665),(272,1031445275443699845),(273,1787967539537002514),(274,37782842887989049491267616),(275,12349317265),(277,132506252402848),(278,15369494580),(280,9408920468511134417086),(282,139104396026033),(283,123709689569425),(284,4685981958108189401125),(285,37480832969660160274808860),(286,136905372205213),(287,131951932645510),(288,8855428066059956232326),(289,3911146640624270803010),(294,38085775508339036284182594),(297,122060220711059),(298,4686036002956274024477),(303,77077323035185856499654804),(304,4612163453318632742953),(305,62871743399174749788635270),(306,1135008272711123094),(308,140204511707308),(309,68725651234869),(311,5172638438419049904430585555902612),(313,1013428677172691077),(315,140204712886463),(317,37783433071195672006500360),(318,5152326320672602235073670780600470),(319,11543953460),(320,15369158708),(322,11879702568),(323,77078356016770753403199529),(325,1148550411634647254),(326,123709756727444),(327,6509723665),(328,562979093499682836),(332,11879456808),(333,16174686248),(334,15368355880),(336,76170812710020874381303895),(340,1459221259950268453),(341,1466420),(343,12013690932),(344,1080989819079786548),(346,1148557009375527143),(347,11141300276),(355,7969556451925133008937),(356,127008962560040),(358,103916265185332),(359,1044962122311327879),(360,6789194543930003488777),(361,846777896962129972),(362,846777896961998900),(363,828760198978109492),(364,846774597487591476),(365,846777896022474804),(366,17614238573116593933007789571059007492),(367,2292174759633242354063866572644372),(368,140200283259030),(369,65289927187901868311347320),(375,123709487816756),(376,1013414381575585949),(377,16711622708),(378,1515560),(380,16711622696),(381,140204712976424),(382,1148541612386820148),(383,136901613223976),(384,572025879736934487),(385,9372085532649784254485),(386,277332120254960645426268094510),(387,53332153065504),(388,68725986730013),(389,508963388110790697),(391,1080932088410931287),(392,69827377618952),(393,70124671235668553455927336),(394,1515572),(395,17114833134),(396,2515281263460538589216845594886172),(397,124258908332187),(398,1040432677515878440),(399,131955824976004),(404,5755942663878540451868),(407,140203236147240),(408,552153297376305179599493939204),(413,563009333156831302),(416,12684992564),(417,12684861492),(418,1144000076923781173),(420,14647012061239996203013),(422,846777896961876020),(423,139099831173160),(424,139100570230836),(430,1148550411634614491),(431,1121513967711330356),(436,69823768099481484590203084),(438,12819243060),(440,2535581006945450578922960612229140),(441,1010196854494033513134938357819),(442,594281042293027091713698594929),(444,572019281996062765),(445,127008090284167),(448,67798659899040244571357978239244173341),(452,104465551376424),(457,572025879065714767),(460,515045321926039550268365897769),(462,9408920468511134507060),(463,69827377635407),(464,1148544363917926534),(469,136905372803112),(476,136904835899432),(478,12027736550504854511622),(480,1769950940997263366),(481,38388006873148707509223452),(483,38388006967746292869677122),(486,1286196),(489,1031445275376517253),(495,123709958054086),(496,15053020595190753755202),(498,572024229798363183),(500,140204444467350),(501,32040260759357277876854804),(503,14647106646730057334788),(505,9408911456361728376998),(506,132506789388328),(509,6241755206),(510,128108608659496),(515,132506789404712),(517,43983216893959),(518,1117024664621465641),(521,490925348289355796),(523,534853572366017588019130744884),(528,572025875709927444),(530,1035946675980648582),(531,1080992019110461481),(533,69827176570927),(534,69826572378191),(540,6510133265),(541,1139537163924217958),(544,218257487446025),(548,62128917176352),(549,16711950388),(552,571978472740778771667424485408),(553,563003284902903825),(557,62128917241888),(559,2150190462048136699010205729857577),(567,6788973845004180791383),(568,125358822285364),(573,2555860942179922658157416654684178),(575,14161658060),(577,1013430327178879111),(580,2751643665),(581,2271892347914856037619194072154128),(582,8523620411),(585,1787965339506835477),(586,584376917884796147473044504628),(593,1139533865389334624),(594,8301958159064376705157),(595,14647012061239996243976),(596,508963389251969103),(597,8855473106448705912919),(598,238715522014035976),(599,1031425479670136872),(602,252565762797351157964002607108),(603,6375858196),(618,53882311630898),(619,1801492083522560018),(620,4612109407376003186714),(621,56630687965263),(622,29139004432392),(630,1139548708930822292),(633,508960089374457885),(637,626473226597592412882832957588),(638,68723436593172),(639,8892344075504718160017),(640,9408924968811823866001),(648,1148544913673674942),(652,29140413915141),(655,572025878931587117),(661,139098758193285),(664,138555176222816),(672,314474552710721136029979852844),(680,9371954857890303180887),(683,3556950021),(685,1787985682753929225),(686,131951059804241),(687,3557064723),(692,68177841971287),(694,8523620432),(695,309517049934530476161894809632),(696,21104029996760417836154294109888528428),(698,125906698272808),(700,563017031214538760),(706,15436906723),(708,7181475876),(709,7969660041314437996604),(710,118209849376915),(712,963849491604815958),(714,4686035973815725793288),(718,126453501706262),(719,172884214058004656884367110241024872038463),(720,963856087936049173),(723,70126147164355527891656745),(725,572013784035155975),(729,4501505510174121058354),(737,117656200806486),(738,57430765626238815802810408),(739,68725987041312),(740,8855477553422544478225),(741,10847149424590239105030),(745,6789194542829217570856),(747,68725651185693),(748,1080944184649654312),(749,72544072563550484002652306),(750,2535563674272599457812123129888772),(752,5132046381810319400077084345901152),(753,218257487486985),(754,8449599697538193670292),(755,127006344921128),(758,118206560108584),(760,33551602465282556351012870),(764,1085494519158989007),(765,67128163885980343808785914185186852868),(766,1842020080779714564),(767,67627347927078),(768,1040435979876712583),(772,572019281996030039),(773,68914527674210739202826327),(775,563009331076177940),(776,8032148673972105493696688343695401),(777,563017030543646797),(779,309519165370341941017015861270),(780,77078356133924274078941362),(782,7010609525905182302248),(784,1139528363938881564),(789,7010591443329971650580),(791,62128917159965),(799,136901815468084),(803,13503584177088541343790),(806,69827377602630),(814,77078356133929222954426448),(815,1080995317645164718),(817,1144045712428351662),(820,68726724976693),(832,72541305133054627532251223),(855,828732157337542743),(857,1026874047126208553),(873,37782953708079925550268453),(884,69827377741871),(887,69826572509271),(895,144295842370696156140246871918623695454214),(900,1751936540138848260),(903,1787965337157812228),(904,262473514794756239832709087236),(906,1823994134176776196),(907,1842008532686258180),(910,136900204724276),(911,563017027187785773),(914,3252517),(916,980486898419940586668159139869),(918,3252519),(920,3350823),(921,38388006967747942472499229),(923,1783483730447679532),(925,1819512527466643500),(926,1842030525603495980),(931,3350833),(935,38388006967750141965844546),(936,5838708744),(938,72543998749500355939475473),(939,508967235126427693),(941,3252549),(942,3318085),(948,14942340130748496445506),(949,218257487486980),(950,14610298737421724516418),(954,2271892347914856037619194541916176),(955,3318097),(956,10847149439983603220503),(957,3318109),(970,17113989172),(972,828760199582089268),(980,572019281996005467),(984,16979755060),(996,16979886132),(999,103365905604660),(1001,68177841807427),(1012,12617809972),(1015,68916889231285581740482612),(1019,14942159954874275610630),(1023,139103322169492),(1027,262470492037476332791446781956),(1028,17114603739),(1029,180241),(1031,463924643527933961),(1035,15089828501749435277344),(1045,2751701012),(1052,9371508989979435376660),(1053,101165137297460),(1054,1008887688713732148),(1058,17113186327),(1065,2150098844208105591415719610859524),(1067,2150098844208105591415721020260358),(1073,572019281996038231),(1077,1116972980930379896),(1079,140204712886445),(1107,123616465476733269268643844),(1127,103366442246196),(1128,69827377741886),(1129,8523620444),(1131,22542136090629),(1133,6510272582),(1134,490921499461754888),(1135,56631157776406),(1137,17113866292),(1143,51682885394454),(1144,508963389520404559),(1147,14966071313),(1151,6778568709),(1153,120960776331412),(1157,1031425481684066356),(1159,139104060145843),(1160,262470492037476332793191841836),(1170,139104395829405),(1171,6912983127),(1174,69825498669118),(1176,572019281996005438),(1177,71939609680689989180268552),(1185,454896551270432809),(1186,56627600588807),(1187,110016861775403971802210345),(1188,572010484829143110),(1189,62128917299232),(1190,572019281593294880),(1191,68725852823612),(1192,2150190453584585897409895756611588),(1194,64683287305559536889937973),(1195,563012082606710829),(1198,563012082606932016),(1205,68723436593188),(1206,137454121795771),(1207,67625804152854),(1211,62128917282848),(1216,62128917102600),(1217,62128917102633),(1218,5369282601),(1220,5838807072),(1221,10133700616),(1223,2040040),(1226,1085498367650693201),(1228,4698177577),(1229,10133700628),(1234,68010194893611054184792209),(1238,16980336797),(1246,55528894357545),(1247,69825297104947),(1249,83019436843078),(1251,238713322789208069),(1255,140204713033918),(1257,968378385436033159),(1258,118761349873757),(1259,13355458647),(1261,2751725590),(1268,68723033915421),(1269,43985028784149),(1271,572025878662783005),(1272,9297861642864761839648),(1274,2751725588),(1277,55528894308390),(1279,16779067539),(1282,1139547610292166844),(1284,563017031214342189),(1285,56629546967087),(1287,1459221259547115524),(1288,16712007905),(1289,3221561382),(1291,5838807069),(1292,118761685811348),(1296,16711950520),(1299,8523669591),(1301,495452589698629654),(1306,62127104729096),(1310,14362534021),(1314,8523409190731657134287),(1315,60480052510807),(1317,1013430327178879174),(1319,118761685827734),(1320,1117010915222388856),(1325,572024229798355023),(1328,109413756452999),(1330,314470321470415540720478142508),(1331,56631157776422),(1332,127005942497455),(1334,572019281996062758),(1338,69827377872990),(1341,563017031214735420),(1342,572025878663061551),(1343,105011884302430),(1345,1144052858179518559),(1348,7583858705),(1354,1035951624051941510),(1355,140200082030758),(1356,123709958054038),(1359,1139548160853319868),(1360,139103322169540),(1361,69827377684542),(1362,1080981565830127687),(1365,572025879736934494),(1367,990910120890474517),(1368,69827377856604),(1370,1085494519158849702),(1371,6912925778),(1374,1040432680938946695),(1377,56630687973398),(1380,131403989008559),(1387,6789077428895793078366),(1389,828753599424872499),(1397,139104395952301),(1406,1010196854899879905402200621122),(1407,69827377872958),(1411,68725987065885),(1415,1148557009375518910),(1419,1013428677239939205),(1423,8214690355266556165292224770646037),(1424,1946337288),(1425,4612194980714644938793),(1426,532369834048249402894339637383),(1428,563009333827960868),(1444,572010485097168925),(1451,108309143920676),(1454,3221561380),(1455,138553766846531),(1457,7181492294),(1461,69827176046639),(1465,8523595835),(1467,7584178256),(1468,6912925715),(1469,69826572460061),(1470,17114808542),(1471,125351506649129),(1472,17114833118),(1473,572025879736918076),(1477,125357547167876),(1479,16912310364),(1481,68725651234845),(1486,33853833920188962826453008),(1492,548905),(1497,1135025313731870844),(1502,56631425687559),(1503,59380540940324),(1508,59380540940356),(1517,55531578957860),(1521,1148550411634589886),(1523,120960709066900),(1524,314470623664994976676175855620),(1525,1144011620587798544),(1527,69826370846779),(1529,1148557009375166637),(1535,5369266217),(1544,91820294217736),(1546,8781690634858913194150),(1547,1324114921604702248),(1548,131949919002691),(1550,1139547059999326328),(1552,999917878961684551),(1554,60480052543575),(1556,1026939476390346884),(1558,1139543212245352635),(1560,16107004001),(1561,995365343147515936),(1563,563003286043754525),(1569,52231030439944),(1587,68726725288027),(1588,2150158273491163044391431430012932),(1590,4685981960860659916841),(1591,1139543212379906212),(1594,140204713058509),(1596,53331616104480),(1600,68726255534157),(1605,7248584771),(1610,68725651431484),(1615,6510329873),(1622,1139547610292166804),(1623,1139548160853319900),(1626,262470492332655769768214151186),(1628,119687567256963715040862274),(1629,269902968640626434001976442908),(1638,69825901322327),(1641,572025879736918108),(1643,7584096343),(1654,17114833053),(1658,262471701406067351385574752260),(1662,745559),(1665,7583875089),(1667,563012082338471968),(1670,2147647505),(1671,29139205857302),(1672,53329870954518),(1675,7584096323),(1676,69827377520690),(1681,5839020054),(1684,1148550411231813822),(1686,5839020053),(1689,16980590749),(1690,2040023),(1697,972895731106570390),(1704,1013431976714698909),(1706,999917878962176135),(1707,122608030015634),(1713,1842008535035191302),(1714,62128917299217),(1719,1013428677508309140),(1721,1013431975908999325),(1722,76776087272057784173330461),(1732,123153825849411),(1738,1117020816129425449),(1744,1148557009375502556),(1753,32040297616812779986280454),(1757,563017031214538822),(1762,9335133486711153532949),(1763,3557007382),(1766,563017029805056045),(1769,563000534513369133),(1773,139652338819167),(1775,6510272553),(1776,1144031959606591520),(1777,138003474841748),(1780,572025879535558743),(1783,8523751521),(1794,6510329936),(1796,1130504671607119966),(1799,56630687858729),(1801,8523726935),(1803,2576128491667288936085707345477676),(1804,124809335308436),(1805,53332622811168),(1812,14905446626656480772125),(1814,1134986279256858705),(1820,32038674249289998237229062),(1827,68725986926624),(1829,262472305979671133941301526556),(1833,572024230469533775),(1838,572025879736934462),(1840,68723033800733),(1842,8523538514),(1843,454892702644117512),(1847,101167016542358),(1848,572025879736934497),(1851,2040033),(1854,252559716803036370987714134020),(1855,53329871052829),(1860,10804707336),(1862,572013783833829438),(1865,69825297096763),(1867,8560329672983143260247),(1868,589329282504707858800415850583),(1875,4612194981816908029993),(1876,69827377856572),(1881,53328260268040),(1891,53331481591816),(1898,238715522013962260),(1900,1148555360108077246),(1901,47833319546887),(1904,1085497268072390852),(1909,855787295642746929),(1911,69827377356839),(1924,5838905373),(1930,14462711280079942778886),(1946,572024230469156911),(1950,1071983718196101219),(1953,572024230469533743),(1964,105011884302423),(1982,17614319690375608294463698737041571844),(2001,140204712779966),(2002,2292174748450383325177172637827076),(2013,6913007703),(2031,47831507533831),(2034,139103456428220),(2036,436900845666435081),(2044,6509895700),(2045,2040024),(2046,17114833103),(2047,136905304703072),(2051,16980476061),(2055,69822255232231323395088406),(2069,5838807060),(2070,32040002599529584160948228),(2072,139103053660188),(2078,69822255232244519749271639),(2079,125908712800453),(2080,9335137995815587733661),(2084,62128917241885),(2091,47832312840221),(2092,116011228922022),(2094,1946337297),(2098,1035907085978312785),(2101,136349106503689),(2110,53329065648150),(2112,7010591508204513697879),(2114,16712081637),(2124,1008892084881121333)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743026 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7c04dc4890f85 0x41c00b811f006a 0x80200bc0071102 0x1ca201ac2f503a6) (w 0x13ea08fc1270882 0x53c0d780371bc6 0x16144b6807e806f 0x11fc3298da110de)) (q (w 0x2c3c7d189cf183a 0x30720b5cc750d86 0x37413b8bf30392 0x4b400e40dd82d6) (w 0x14cc09484d8825b 0x5ae01288c68253 0x1f843ed86090fcd 0x7264aa88848327))) (q (q (w 0x22540ecc6ef1111 0x30dc0c94205911e 0x5c02880070392 0x7260e488828437) (w 0x149c10d82a11185 0x1c0e4801700a2 0x86c6ba88c48437 0x14400381c90326)) (q (w 0x415c0a6421b802e 0x64c0b68017000e 0x5c0288007029a 0x9266ed89268453) (w 0x1c0a682290409 0x86c102c01700a2 0x1c0e4819302da 0x64e102801700a2)))) (q (q (q (w 0x225443a805103b1 0x5c0038193111e 0x3ff432e83168327 0x34a0e4c19308aa) (w 0xbdc7fe85291386 0x2a940a6805106c6 0x64c02881c91152 0x34a0e4c007002e)) (q (w 0xd8c17b8ffd1336 0x5a2069c01700a2 0x3a417b80d302be 0x64c00b81c90fae) (w 0x21fc0c6888281a7 0xc244614169800e 0x34e06981692092 0x5a6003845b0fa9))) (q (q (w 0x5a20c6c65f04d1 0x34e06987e102ce 0x34c003909910e9 0x17f4387838081a7) (w 0x40e27981090206 0x34e0698e77002d 0x22ba0a6c14d1105 0x22b422a8ced0ada)) (q (w 0x5320b4c0511112 0x92444a41938dde 0x64e0b4814d0326 0x64c6768fbb0a61) (w 0x5c0a680d302d2 0x149c0f44169800e 0x230c1d98ced118a 0x1440b488a9111e))))) (q (q (q (q (w 0x1c00b814d01a6 0x39c40b4c0171cee 0x1c00b805110f2 0x2f40fb837e8327) (w 0x1c143508ac9152e 0x23dc0e4c36316fa 0x221411386b10f6a 0x1c17b80d30326)) (q (w 0x64e0038875002e 0x5c0288def1111 0x22220ecc1930dde 0x64a0fbc05119ae) (w 0x81622a8e050a52 0xecc0f4851d0391 0x81444a82f90d62 0x34c0c981d903ee))) (q (q (w 0x2a9446d4193802e 0x21fc00b80511152 0x64e0c9888f000e 0x1484504814b10ad) (w 0xedc22a830b0d72 0x18d404b87b48393 0x22141b18705044e 0xbdc0698d070392)) (q (w 0x213443d805110f2 0x1474003801702d2 0x22144c583e8812f 0xcac39e873b017e) (w 0x115403d830b064a 0x213443d805110f2 0x147400b800702d2 0x2fc04b8980817f)))) (q (q (q (w 0x59c22a856300f6 0x1eda04bc1931bbe 0xecc17b8227146a 0x21d4028888900f6) (w 0x5c0698007012e 0x377c43f40978326 0x64c04b888f000e 0x1b7204bc0171cee)) (q (w 0x164205fcb29057a 0xc243ea8ddb044e 0x1c17b81e7029a 0x34e00b80970cca) (w 0x34c0b4ce7710e9 0x1ac2003c017000e 0x25c069c3ab05f2 0x2846574193802e))) (q (q (w 0x1c6ef81928143 0x1c4c481928393 0x64e0b087d6800f 0x39dc003815f047a) (w 0x1e00b81c9012e 0x5e0288e771111 0x24a04bc1071d11 0x96c2df40938bfa)) (q (w 0x220c2768d328393 0x53a0ecc0df0b42 0x11f401b849d1716 0x13450740378a2e) (w 0xde01b84a283cf 0x22b20fbc2330ead 0x1c015852701ee 0x81628b8aae81ef)))))) (q (q (q (q (q (w 0x86e43c81c510ed 0x28a114c52f15b5 0x1f0422181730bb2 0x1f842978c9f0ada) (w 0xafc160818f01d2 0x3dc43f858d0452 0x28e17a88a903a6 0x1f84113855d0ad9)) (q (w 0x49a11ec2f513de 0x926161818f05a2 0xaf411d8b5717cd 0xa64124813d01be) (w 0x123470d855d09d2 0x59c297856d11a6 0x16c114889d0146 0xbd411e80f710fe))) (q (q (w 0x28e6f788a903a6 0x16e0e282f500b5 0xc643b681831b8d 0x252c4bb84510a46) (w 0x21c445e8167018a 0x15ba07bc1d308aa 0x9d412b80c702be 0x25743f386690cde)) (q (w 0x3dc18489570c0e 0x22bc02d82f51146 0x231422a8871117a 0x1ac1ec40a38146) (w 0x4040bf40c7876e 0x34445a4812701ef 0x27fa09ec0e902da 0xc7c2c2852f1c12)))) (q (q (q (w 0x14ac0618055003a 0xbd428b834b02e6 0x15409e87e080ab 0x110c22684450aba) (w 0x1abc461887f0ada 0x16c46f782f5047a 0x7c202acc191862 0x25dc038851d09a2)) (q (w 0x5b468881271296 0x11f443888c501d2 0x228c06187c682ff 0x100c1ff8bc91512) (w 0x59c06289770632 0x5fc3f3834b0a2e 0x231422a88711862 0x2212061c8cb05ea))) (q (q (w 0x1c46580c30056 0x10e401c8d0c8187 0x1f1c6b2817108a6 0x30c18487e7044e) (w 0x21c44628c3105ea 0x92201cc0a300aa 0x3fc14c82e90546 0x5846e380558f6e)) (q (w 0xbd40e980e9025e 0x48468680548147 0x1eda02ac2f503a6 0x2f9c0b9839b1512) (w 0x223c06f8517006e 0xde1a580070946 0xb0c00e82a31649 0x66c0c781a7011e))))) (q (q (q (q (w 0xa642ec861d03fe 0x1540af81650f6e 0x28c3eb834b006e 0x74c00384a30b1a) (w 0x129c405403785ea 0x89c3db807702ca 0x181c7a187d7007a 0x224c35c87331706)) (q (w 0x16c17a8887006e 0x223c44a88511116 0x2b5a01bc0391112 0x3fc200814b0a6a) (w 0x202c686866f07b2 0x18dc22c80771512 0x113c09a80c8807b 0x14f425b876d17de))) (q (q (w 0x40456b84410a6a 0x3a46e3812701fe 0x18a051c03d0c6e 0x17a412981c10bb2) (w 0x81c0a2851d0bfe 0xd5c0cd89310de6 0xd2c0b980638c3a 0x1edc14c80a30fae)) (q (w 0x222c35584a3007a 0x18dc2d8800710a2 0xf1a01ec2f5111e 0x18a051c8510282) (w 0x1f5c3db834b0532 0xf40af816102ca 0xbd405188930946 0x18dc2d880070d56)))) (q (q (q (w 0xe444a8037111e 0x1344211810c806f 0x252c4bb8ec701d2 0x260c03d8ba913ea) (w 0x2ea4130803982ce 0x33201ec0371862 0x266463c80638096 0x37c6e28be70736)) (q (w 0x21fc5d489f513b6 0x230c0b380070056 0x30c45d4803d04c2 0x30c401c40a3806e) (w 0x16dc25687368073 0x24b424686f106b6 0x52c38785230d7e 0x2f9c1cd8999076e))) (q (q (w 0x27d476380df01c6 0x59c5d4807b00de 0x30c4015887f0a2e 0x30e73f87e1000e) (w 0x30c064c2611185 0x30c4051803d118a 0x18a01ec0371752 0xe6c4cc8bff083a)) (q (w 0x3a43eb851717ce 0x2ea44fa812501be 0x1c251802b00f6 0x1842061c1930147) (w 0x18f435f85190ed6 0x1bdc37a89bf16e6 0x130a0a0c15302aa 0xbb41d682b31aae))))))) (q (q (q (q (q (q (w 0xc6c0fc819b1332 0x2f9c0a4808f0736 0x50409180df029e 0x3b418f88870b06) (w 0x2ea428b847d0a56 0x17243db888b00f6 0x57c44788890946 0x30c1a580070146)) (q (w 0xf444a80371126 0x30e074882a811f 0x358c1f0851d0f51 0xedc1d8844f0986) (w 0xe6c4cc8bff075a 0x3fc28b847d17ce 0x1ec4fa812501be 0x30c3eb8ba91116))) (q (q (w 0x1ea20a2c0070946 0xe6c4cc814b0a6a 0x37c1028be7089e 0x1ec28b81410246) (w 0x51425180c30fae 0x23c0038ba91116 0xf444788951126 0x18f4066408f806e)) (q (w 0x12840ac8225020a 0x1ec092888b13ea 0xaec10b40cd9752 0x205c73e820b07c2) (w 0x33443a842d1fbe 0x27d409280e30bba 0x1ae42bc8ba900de 0x3aa2066c88b00f6)))) (q (q (q (w 0x29d4333866b0352 0x26641d684c30a3a 0x11f45f38aaf0736 0x51603d812301be) (w 0x1d7438a81e703d9 0x9ac36d873b057a 0xc7c0a241499752 0x38c0a484e90062)) (q (w 0x50421585570246 0x1ae4504807b1752 0x33444580c30fae 0x1c44780ed110e) (w 0x9e40448f34819b 0x33400f88748113 0x2612066c007111e 0x13440a58e4b073e))) (q (q (w 0x1bc4fa80e30292 0x55c35c807b1752 0x3347538e5d1556 0x28242bc80c30112) (w 0x2254445808f0d72 0xdc03d803d111e 0x5417d843a806f 0x1c4081403d800e)) (q (w 0x345c0748d11024e 0xeb416488a0811f 0x23c18c83fb08a2 0x115468b8977060e) (w 0x22b4441816703a6 0x30c401b8015007a 0xd8c2f3403d800e 0x5443c81d501fe))))) (q (q (q (q (w 0x62c0038c311a2e 0xf46188d17006e 0x391c1838242807b 0x5443f88b110ca) (w 0x59c00388c3006e 0x5401e887f0056 0x22b201ec007006e 0x18843f240cd8876)) (q (w 0x98401c803c81db 0xe601e8c311752 0xe443f802b0191 0x5401e8ba91862) (w 0xc6201cc007006e 0xecc254808f07f6 0xf64bb84551a2e 0x147401e8b811105))) (q (q (w 0x30c401b80151296 0xf60b380070072 0x5401e830f10fd 0x1c5a01ec007006e) (w 0x4041f0876d0692 0x13ac72381d50892 0x11540638c3112ee 0x3eec43f884d02ce)) (q (w 0xe401b8015007a 0x13a402f4039800e 0x37c24c86070b16 0xd8c02a9059110e) (w 0x128c44982f50066 0x223c0e98007002a 0x2f4775403d9112 0xfcc31a86590ce2)))) (q (q (q (w 0x155c3eb80ab0a3a 0xa8c07f860713d2 0xcbc1b182eb110e 0x21d444582f50066) (w 0x1c00a84a31126 0x133401e815f03a6 0xdc00a888f0d56 0xce01c8889000e)) (q (w 0xf61d784471309 0x3e9202ac1950bad 0x1ec4c28933076a 0x1c4476d871680bf) (w 0x195c02f844f07c2 0x13a40f980e304d6 0x41c0a185570246 0x222c02a87d719fa))) (q (q (w 0x221c2c1807b10a2 0x128c4498889058e 0xcc01e86ab099a 0x223c01b801510ea) (w 0x18aa019c0070072 0x275202ac0e9065a 0x41c06f861720b2 0x2f43158251039a)) (q (w 0x1543eb861d0642 0x214444782f506c6 0x54251889310ea 0xecc68187b7000e) (w 0x1c447801510ea 0x17e34c8ab680ab 0x25bc1ec86670db1 0xb0408a811b1456)))))) (q (q (q (q (q (w 0xbd41c3832100be 0xecc68187b70532 0x5443a84a31126 0x1540af8007111e) (w 0x5401986ab099a 0x15601c8007006e 0x23e2eb84ef02c5 0x155c56184770e21)) (q (w 0x26142278107017b 0x15470782c7007a 0x128c44980330766 0x223c445885110ea) (w 0xdc00a84cd0072 0x12d2019c0070d56 0x48409280e300d6 0x9cc10840378aae))) (q (q (w 0x48428380df093e 0x293c2a180ff001a 0xe62628a4b07be 0x16341ba8b1703fd) (w 0x29140e982f50532 0xe6c55088ad0f8a 0x340c1ec83d500ca 0x11f42628039075a)) (q (w 0xdc031812680ab 0x1f9201bc44707a2 0x37c031c7ff1ade 0x13140908d0f0193) (w 0x2341ba410388fa 0x5e403a82630b1a 0x1f141e281d305ea 0x350c0068025115a)))) (q (q (q (w 0xe408180ff02ba 0x131402a844308b2 0x142c120405588fa 0xdec081c7e5011b) (w 0x131401288ad02c2 0xcc02a803308fa 0x456012888280ab 0xca02ac03300aa)) (q (w 0xeb4527411b804a 0xe6c091899901fe 0x13143ff8aa101be 0x65c067414380f6) (w 0x39f46b189851332 0xe40718105075a 0x2ea403789f5024a 0x584081403980f6))) (q (q (w 0x131423e837b0072 0xcc02a88ad1106 0xeb404e40558236 0x13dc2778a7b149e) (w 0x20e434982a701fe 0xcb44f48dc7024e 0x178c39b409d81d2 0x33e27e81270242)) (q (w 0x11f42628d6f0fb5 0x2f6c26781c68207 0xae415e8e53001a 0x181c6698273064a) (w 0x16343ec801d1706 0x74c17a805b06f6 0x291406f86b90aa6 0x5166b784c508fa))))) (q (q (q (q (w 0x282406780df0206 0x27423e86b90856 0x142c060415d898a 0x57445787e70183) (w 0x27623e84c5013a 0x27442c805b16bd 0x120c054409d8da2 0xbd411f829900ea)) (q (w 0x13143ed81030f76 0x334c0c7819c8207 0xa6403a87d903fe 0x1e9c0e982f500b6) (w 0x120c03e80a882bb 0x1314060815c80fb 0x37c0a240a988fa 0x131435c842b0152))) (q (q (w 0x1d40ff40a988fa 0x3060e982f50532 0x40c05480670f8e 0x2740af816502c2) (w 0xa8c18f827c813b 0x34640d7858307fa 0x21644388b5f03a6 0x33a04ec6d1013a)) (q (w 0xc947a187370926 0x213410d8b830c0e 0x27444286b91412 0x187429a8a7e8153) (w 0x1f540b287b50162 0x1ccc19083251e86 0xbd45c1860719a6 0x213435c8a090436)))) (q (q (q (w 0x154c04e80a9110a 0x1f6a04ec0550066 0x240c285850706d2 0x3a4262847d051a) (w 0x27540a440a981be 0x155c09180df01c6 0x28240a0847d00f6 0x1ec5d486b90112)) (q (w 0xcc26282c70072 0x1f9a058c055013a 0x22bc1bd8161011a 0xe4262847d0162) (w 0x135201cc033013a 0x13427c81ed0576 0x614387877b141e 0x2ea439b873b0eb6))) (q (q (w 0xc32026c0e300f6 0xa945b9835902a2 0x522046c6b9064a 0x1ec2bc8a09009a) (w 0x271c3b5404d81c6 0x2c608287371b66 0xe6c4cc803717fd 0x19a40c786050b5a)) (q (w 0x21dc026858312d6 0x27d409280e30bba 0x21e403d8ba900de 0x1d3c335840a806f) (w 0x27ec3038e670e1e 0x48c026873701c6 0xdc0a0808d0aae 0x1ae40618a090112)))))))) (q (q (q (q (q (q (q (w 0x2ea403d8039110a 0x1540198553013a 0x1fdc2fd4037842a 0x49c080810500e2) (w 0x214a01cc0e91b8e 0x324093806b00e2 0x131431b8039010a 0x8e4162403988fa)) (q (w 0x84053404d83b6 0x1f9445087c50a16 0x13406f80e90ffe 0xde40fb844308b2) (w 0x15626286370346 0x16e41e8814b024d 0x10ac227868f0d7e 0x15401c8637026a))) (q (q (w 0xdc60c8033022a 0x16e405985ba8073 0x2141608697054a 0x1da43a9833280ab) (w 0x113c34986bf0582 0x84c09a842b088e 0x18a02ac63700aa 0x132031c4c508fa)) (q (w 0x13631b805503ee 0x13402ac0df00c5 0x306401c8161022a 0x232a01cc0370066) (w 0xcc01c804d804a 0x21660c83c68073 0x19c26285d30849 0x3fc14c82f50113)))) (q (q (q (w 0x16c468681210f8e 0x2762628180811b 0x29e06f80e90fce 0x154c0428885011a) (w 0xc7c11085e8811b 0x131428580750412 0xa6417a80670112 0x5940b087c70fce)) (q (w 0xe40428885011a 0x1c01985530d56 0x45201cc0370b62 0x27d406f80e900c6) (w 0x45402a812280c7 0x2ea403181610282 0xe4019804d00f6 0x1565d483c6809b))) (q (q (w 0x1f9c54c850b0041 0x48c16f80ff065a 0x221445180a70522 0x1ec0268ea700aa) (w 0xcc2a980391752 0x452010c215006e 0x21e201bc007002a 0xe6003801501ae)) (q (w 0x284c08e81c105c1 0x2c4128827905e2 0x1f5407f87b506c6 0xa44415812302ca) (w 0x13f401c807b13ea 0x1c00a884d10f6 0xef42238bfe809b 0x1d7c3b382bb0036))))) (q (q (q (q (w 0x12c2ee8d631cfa 0x1ec0718225024a 0x3c1cc401b81d6 0x1ed411b8091001f) (w 0xfdc252801b02ca 0xd8c40482310a22 0xe428580df02ee 0x21e401b804d0b42)) (q (w 0x5443d884d0066 0x1f5200dc0070042 0x22c17a83630312 0xe60038037002a) (w 0xa242a380af0319 0x8dc1c18d73052a 0x1ed43ea880906c6 0xb7c3aa8321065a))) (q (q (w 0x27d4148887702be 0xcc01b80391d4e 0x8400a884d10f6 0xe6003801b0b62) (w 0x241d28e190b4d 0x202411b8d730272 0x1d543da81750a16 0x22c2068ea710ee)) (q (w 0xe406f85a1006e 0x8400a801b0b62 0x2600380330d56 0x24015801f1195) (w 0xbd4008401b800e 0x22bc3e3806503a6 0x7c405812300ce 0x468158007020e)))) (q (q (q (w 0x2b0c0918695101d 0x44513810710e2 0xcc46b940118012 0x867be8443089e) (w 0x1c443b683ef07ad 0x1a01cc579006f 0x111c1ec401f803e 0x12e0f18e4b075e)) (q (w 0x1dc0ff82990f8d 0x2fc67e804b00ca 0x16c17a88a30c0e 0x22f469680e903a6) (w 0x12e00f88af00ce 0x1af4227860d0101 0xf403d8039006e 0x38c0758cfd009b))) (q (q (w 0x7c02588bd1a5a 0x154c00480110036 0x134405540558066 0x78c1928b291222) (w 0x181c4de89570bba 0xf402a8b23032e 0x38c075804b00f6 0x6c00f88bd1a5a)) (q (w 0x4401985530012 0x1a544078038803f 0x7a4561896f0a72 0x33f41d98b63020e) (w 0x2fc19d8e4a8073 0x15fc30388f11902 0x7c01c83b316c6 0x3a4071801b1a5a)))))) (q (q (q (q (q (w 0xcc2a9801101d6 0x22c07640118012 0x40ac00384a11e12 0x6e00480110066) (w 0x1c25080d70199 0xfdc67e8036803f 0x1f4c2b483630462 0xf403d80e301d6)) (q (w 0x334019801b003e 0x1c00480110942 0x8423b81868073 0x1f140ba8039032e) (w 0x7c03d803d0b92 0x15a40158033019a 0x3b407180eb0fa6 0x24250801b01d2))) (q (q (w 0x354200fc0070022 0x110c227845f0a3a 0xecc045803d130a 0x3a4076850b003e) (w 0xcc2b487d30036 0x1c00480110942 0x1f6c09787ba8037 0x3f201cc0d7003f)) (q (w 0xe4025c1790532 0xcc04580330022 0x11643de40398022 0x17243d3405596ee) (w 0x13202dc0070fb6 0x5dc010ccfd0042 0x2ea4376805500b6 0x3a4075803d00f6)))) (q (q (q (w 0x6c01c902b01c6 0x13601980110012 0x1bb445280210fb5 0x3ac01e807b1752) (w 0x5e481580e301d2 0x1563ee902c8043 0x15404884a5001d 0xfdc28385770a3a)) (q (w 0xd8c11b82310a22 0x1340bc80211012 0x3ac06f803d1752 0x6c01c902b01d2) (w 0x3e01980090022 0x22c02f89e90f4d 0xcc00d80110096 0x2400783b31a06))) (q (q (w 0x18e46dd8e4a8023 0x28ac4b7894f192a 0xecc5b188df1586 0xe608b80928043) (w 0x18ec6dd8325038d 0x8434c84770c72 0x2d8c5618a2b12de 0x3a9c04781070766)) (q (w 0x2d8c0088ba9007a 0x2400d800f0766 0x230a004c0330aa6 0x3e0048033004a) (w 0x39843e0818f0181 0x142c2ed4011825e 0x74c2c684c508fa 0x22a400887e105ea))))) (q (q (q (q (w 0x3e0048033001e 0x48c0a9815511a1 0x5446289f50023 0x230c00dc07b000e) (w 0x2743f04021804a 0x8401ec0df01d2 0x3e0048033001e 0x35c17a831d1189)) (q (w 0x3c43f80331152 0x70c01140218012 0x2d740f782bd0576 0x1ec3748b6b0a6e) (w 0x1e42011c6b901c6 0x19a44a38403163e 0x12c03987368097 0x38c075807b0292))) (q (q (w 0x2fa2025c0230d72 0x17740f1896b1c2e 0x8c2ca804b032e 0x8e07180eb00f6) (w 0x147467a83af03d1 0x8c41fb825f19fa 0x142c01188c506c6 0x37c07580e90fc2)) (q (w 0x230c45485532056 0x219445880070056 0xcc007887f0042 0x44093400f8012) (w 0x214c32181588023 0xc7a010c32d1b8e 0x269454a842502fa 0x1f84262850b00fa)))) (q (q (q (w 0x1f040bc82990042 0x44035807100ee 0x16c445888650842 0x5446280251186) (w 0xcc43f803d000e 0x2bfa010c00f0012 0x108453289111416 0xecc1c98ccd0c9a)) (q (w 0x27a43f0402389fa 0xac461808b00be 0x374c2b8404b800e 0x392c01b869904d6) (w 0x3ac074855b114e 0x1934011876d07c2 0x2de41d98393199a 0x13402588c4809b))) (q (q (w 0x154c010802b1186 0x2445888650066 0x21fa010c007001e 0x1ec091801b020e) (w 0xf601e801b9186 0x136c1fc80390179 0x383c0268985049a 0x3ac01e887f154a)) (q (w 0x22c443285530036 0x3c010811b1186 0x21e2004c0330012 0x1f6a007c8af008e) (w 0x11348328227027a 0x51c0af856d018a 0x2224456885905ea 0xb3c35281328037))))))) (q (q (q (q (q (q (w 0xbd40778201005e 0x860e984070536 0x49a00dc0090036 0x51c032815f03b2) (w 0x101c44182f501de 0x133406681d30012 0x6e00386ab0036 0x84017c0251159)) (q (w 0x6c08a801b0012 0x220c15a88848037 0x1c00784070042 0x22bc00a8878801f) (w 0xf601088848067 0x854004801b001d 0x232c00a8882801f 0x3340e98e968037))) (q (q (w 0x1f12023c0070942 0xbd43f2802d025e 0x224c025c29b007e 0x334203802b008e) (w 0x1c00780090942 0x232c4eb8044808f 0x1c25080cd080e 0x1140098892808b)) (q (w 0xac06680471196 0x1c004800f0942 0x39fc80387da801f 0x26542b640458c36) (w 0x24940db800d0caa 0x399c13a8517135a 0x1f6c02288971b2a 0x1ec00486ab1cfe)))) (q (q (q (w 0x2222022c007001e 0x2ad2017c045005e 0x7b44cc81c1075a 0x31bc770818f0736) (w 0x3052022c07b0c36 0x3f94820800d0c9e 0x26b4492834b036e 0x15a023c7d90a2e)) (q (w 0x27ec03d8ba900de 0x66a02ac1970abe 0x145c02bc1bd15d6 0x17e0b3805480b7) (w 0x39fc0048045008e 0x3a476a83ea808f 0x16c3eb40639752 0x28c443815f00c6))) (q (q (w 0x240228b7f008e 0x15a02dc02f001e 0x21dc28b805502be 0x128c73f87d5008a) (w 0x3c004800700b6 0x50c08a402f805e 0x234a017c00f005e 0x133c20e844d021a)) (q (w 0xe6c81f899917fe 0x175401d80310b4e 0x2ea400485f90b06 0x39fc3f288ad1172) (w 0x3c01788831126 0xec02f88a08077 0xee017800f1126 0x8ac0af817713e1))))) (q (q (q (q (w 0x2401788830076 0x11c44a402f801e 0xbc00d8033002a 0x221201dc007001e) (w 0x6c007803b050e 0x221201dc007005e 0x6c01d81430016 0x24003802f0066)) (q (w 0x155c5f4400b801e 0x19940838a83005f 0x2425086ed1752 0x1c005800f0056) (w 0x27ec0e08e988077 0x228428e869d0d42 0xd8c0cf8be31db2 0x3c00488cb0c96))) (q (q (w 0xac01d84a1019a 0xc12005c0070016 0x2344275839f04ba 0x234c2b680ad14ea) (w 0x1b4a007c6b90a5e 0x1854754403b996a 0x199400740458656 0x2164010884c808f)) (q (w 0x8443a4047808e 0x2c00480471112 0x2dac77781ee808f 0x2ea400740578d72) (w 0xf4c108812c801f 0x13a416785e517ce 0x5242fc85830baa 0x16e06f86b9110e)))) (q (q (q (w 0x1544b581650169 0x38c3eb805b032e 0x21d400880eb01d2 0x85402b800f1112) (w 0x1994023807b0b2a 0x392007c00b0012 0x7a023c0090cca 0xfc17a8021005a)) (q (w 0x3c00480470536 0x11c0548010803f 0x7c03d800f0016 0x41c29d802e801f) (w 0x17dc6f4888a803f 0x39941c7801e8043 0x19a465d826a803f 0x199400f800e805f))) (q (q (w 0x79401e400f8012 0x22f4130401f880e 0x19942e1801510e2 0x1f9a01ec007003e) (w 0xf444a80c30106 0x19942e18015003e 0x3c019800b0012 0x5444a400b800e)) (q (w 0x19c01a401f90ea 0x22bc203829b115e 0x21640c588888067 0x3fa40924035914a) (w 0x41c46d852902ce 0xd603c8034807b 0xf401a803f0fb5 0x2c0078f090066)))))) (q (q (q (q (q (w 0xf401a80130012 0x2c00780090066 0x7a41fb8cb88027 0x46428e800d0216) (w 0x1674285850109fe 0x229445788890fb6 0x7f2019c10719fa 0x147445181e9032e)) (q (w 0x142c23584ff03ea 0x22543f38beb0f8e 0xf47848ba90cca 0x48c07185571016) (w 0xda02ac07b020e 0x7a44778943075e 0x3428e832107ee 0xd8c69487050706))) (q (q (w 0x155c67e8ba9027e 0x48c071812502be 0xd74325807b020e 0x15401a828b16fe) (w 0x155c092815f0066 0x247848107007a 0x1ec5d484a1001e 0x198a005c00b0026)) (q (w 0x1a3421990310142 0x3e1fa861b0d0a 0x3fc009c19b0031 0x1a6a019c1670242) (w 0x1afc269857f15b6 0x43417a81cd0fb2 0xcc07487d1001e 0x31410a86ed0b62)))) (q (q (q (w 0xa6c0b3852f1c36 0x234c27481b715d6 0x73a007c0090016 0x13a40db800f0696) (w 0x47a007c00911a6 0x2e43f2810101d2 0x354436852f02ce 0x8542b6800f1c5a)) (q (w 0x3fc2f08012801f 0xa6c09b8dc702f6 0xce23e82f5028e 0x21d401981b30fad) (w 0x3e004800f1126 0x3c00480250095 0x2dc034800c801f 0x2bac12785130a06))) (q (q (w 0x4c0a3836f0c46 0x1f1c07f82f50032 0x59c033828f0242 0x9444a847d0606) (w 0x6c2e1829b002a 0x1c0048665001e 0x171c7238094801b 0x1ae452d81670a5e)) (q (w 0x108427e8215001f 0x38e2009c00d0016 0xc1c885bf07ca 0x13f42108013071a) (w 0x2c00682150d72 0x391c0cc89ea8027 0xec1064019889a 0x25ac334826b09d6))))) (q (q (q (q (w 0x1c441114033854a 0x3734275814b0eda 0x38c0758a5b008a 0xcc00786b90032) (w 0x640718a5b042a 0x704114400f8d72 0xe4468c85bf05ea 0x34009800f071a)) (q (w 0x3e00486650016 0x15fc64083570a81 0xc842af81a106fa 0x1cdc42987150e4a) (w 0x1ac21084fd0e76 0x2bfa009c01100e2 0x33a00cc64306b6 0x64210801302be))) (q (q (w 0x19341cf845c8027 0x1dac1db80c71016 0x1cec39b87770e2a 0x14f401740338032) (w 0xbe1928b73129e 0xb9c018821117cd 0x66c151888709d2 0x8bc38f80451b9a)) (q (w 0x38c3eb802f0066 0x4c06f80eb01d2 0x3c43a885105ea 0x1ae40058665042a) (w 0x3e004829b001a 0x64067815f0455 0xe342e540138842 0x1cdc035872d0026)))) (q (q (q (w 0x13f421080190022 0x3fc1324013842a 0xbd4019880b045e 0x5e43e8802f0f4e) (w 0x3a4071822b02ee 0x11c10a801301d6 0x24332800f0aa6 0x3e00686d10016)) (q (w 0x3da009c22b1129 0x391c0908127018a 0x22f443881670b8e 0xd1200cc007002a) (w 0x6444a803f005a 0x170c00a829b05ea 0x201a00cc0070cca 0x59c2e38e47018a))) (q (q (w 0x38c3f38083112a 0x22f400c80eb01d2 0x3c2e1801510e2 0x1c0048665001a) (w 0xedc0218a0e801b 0x1cdc3ae87150882 0x1c541db8a0e801f 0x3c39d40198eba)) (q (w 0x21ec00a88bc801f 0x203c7598098805f 0x3a3434c869504b2 0x8c293894914ce) (w 0x224a018c3b316c6 0xac02540338056 0x8c01880358066 0x8e00383b316c6))))))))) (q (q (q (q (q (q (q (w 0x291c46f86410dfd 0x2d8c5bc85270b56 0x1a018cccd0766 0xc40268035806a) (w 0x8e1d98b630046 0x1c243ae806b141d 0x17c2018c7230e4e 0x30942df8ac30092)) (q (w 0x68416186970d32 0x16fa01bc3b316c6 0xcac34b8c250be2 0xf5c01482c50586) (w 0xecc5b1800100e2 0x104c307400189fa 0x401880370656 0x2de41d984fd049a))) (q (q (w 0x47dd80348003 0x11ea000c0230cca 0x1a5423b84290392 0xecc46f8ac31456) (w 0xf0478a402996f2 0x3ac01481090072 0xecc33280230002 0x1e7c21086468003)) (q (w 0x13f412d87311c72 0x34b461285bf0ef2 0xc1c887d31a46 0xecc5b1800107ba) (w 0x2c0048665001a 0x76c5ae4001800e 0x55474940038322 0x27d4415800d8432)))) (q (q (q (w 0xc1db88570246 0x2ea410a807b009e 0xb0434b8bbc8047 0xaa45ae403190ae) (w 0xc8c7148b9d0eba 0x48c0018031025e 0x26141fc8ba900f6 0xfac4fa800d1332)) (q (w 0xc10a804f0062 0x8c5d4807b0246 0x4a001c07b0022 0x57c2e180151ff2) (w 0x1c332800313ea 0xe000800b0012 0x1ec027848d001d 0x162006cba9042a))) (q (q (w 0x135c34d401392a2 0x7bc2db85b50de2 0xf0400287410506 0x4c36082a5076e) (w 0x3ac071804f042a 0x1b2011cba900f6 0x1d7c38487470506 0x3a4c4a18a0f0eb2)) (q (w 0xa9401189850ab2 0x3ac00681710026 0x85403d804f01c6 0x135c2d9400d9752) (w 0x141ac8b7317de 0x1636082a5076e 0x4145b98d6302b5 0x144c2899907f2))))) (q (q (q (q (w 0x38c0758125001e 0x2ea410a807b009e 0x1cec4fd8018800b 0x3ac03d8ba912a2) (w 0x122c4cc400f81c6 0x8c29a853d130a 0x34002816516e6 0x2ea410a800f0cca)) (q (w 0x310a002c07b009e 0x16dc37986f102ae 0xafc3af8693141e 0x7b45df82331ac6) (w 0x64446e8b5d128a 0x1ec5d480eb000a 0x54181801a800b 0x98400386650b86))) (q (q (w 0x543f38083112a 0x3a45d486650b86 0xc0038005005e 0xe000800b0012) (w 0x13740af8d730651 0x1343ba88170066 0x1994666852707c2 0x117c28e844300f6)) (q (w 0x136c5d48e0f07f2 0x1c1d98b63130a 0x140838028800b 0x400186651752) (w 0x39ba000c0090016 0x2282001c10f0566 0x45443a4005804a 0x540128894800f)))) (q (q (q (w 0x2312004c01b000e 0xe22005c87f002a 0xac003400d8336 0x4e2788afc801f) (w 0xe200cc0e510e9 0x27d41d98125004e 0x2eca00dc07b1c1e 0xaac14083151216)) (q (w 0x9e00088830047 0x401384a10371 0xa6000829c804f 0x9c017c1ad0f91) (w 0x3ec15840318002 0x6c43e7807e8067 0x243c375869d092a 0x8d409d8c2d153e))) (q (q (w 0x9c01ac0010c36 0xe600083cc806f 0xee00081b50501 0x5b44fa80df0f61) (w 0xdc000813b0076 0x20f2018c031004e 0xc401280010066 0x2b5a018c037004e)) (q (w 0x5b409080ff1bb6 0xf3418a80df0faa 0x21fc06880cd0f62 0x9c0158031006e) (w 0x1862019c0010dda 0x3441558315045a 0xac01b8033110a 0x1c0008031004e)))))) (q (q (q (q (q (w 0x9e013802b0062 0xb8a011c0010045 0x940df4031843e 0xce0138023006a) (w 0xd4019820f1191 0x8e69a8023004e 0x22446ef8001005d 0x9c4638881004a)) (q (w 0xbe02e80278046 0x14c40118ddf0299 0x2812019c02f004e 0x46568a21059a) (w 0x3c41338312806b 0xaac2ba84af06be 0x41dc82ff035a 0x42146ef84aa806f))) (q (q (w 0x8c0a68051005e 0xbe0198027006a 0x5340198ddf006d 0x2252011c0270046) (w 0xbc01a80230396 0x8e00080270066 0x9e23b84ef0251 0xbe15780f305ad)) (q (w 0xce0008203010d 0x2ac2017c001005d 0xbf201ac60d09ee 0x305c18240378002) (w 0x8400984eb0e62 0x2b42b0830714fa 0x1ae42a985271bd2 0x3f7c16e83708027)))) (q (q (q (w 0x5b4583862f11ae 0x1d3c2be816e8043 0x18dc431840d0736 0x7201dc5b11c1e) (w 0x9fc001890b0222 0x1f54001c3150082 0xa0201fc0010556 0x40b689db01fe)) (q (w 0x415580028087 0x2e4c19383728007 0x9ec39b871716e6 0x1ed43b5810501c2) (w 0x5e44fa812511ae 0x1ae418880db02be 0x21e42e18875009e 0x8c33280430006))) (q (q (w 0x45d4807b01a2 0xdc1e38884808b 0x1d5443a87b5062a 0x10c001887910fe) (w 0xe45d4803f008a 0xa40688023042a 0x9c2cf40038002 0x9e01a86b91546)) (q (w 0x36a01ac03d0005 0x1f6c3f0801b02be 0x161c3a880011752 0x401c807b01a2) (w 0xc5401b87e68037 0x1f743eb87a70076 0x19945d480d10fb6 0x6c3a8800103c2))))) (q (q (q (q (w 0xc03d80350072 0x7fa001c0290046 0x8b405d8053050a 0x40e88575035a) (w 0x80c017890b10d6 0x400182ab035a 0x39bc4858a508037 0xaac44083150082)) (q (w 0x36a011c0010006 0x1f8a01ac001012e 0x1ec01183cd0ea2 0xe00080030036) (w 0x3fc83e401ba10a 0xa41e68281007e 0x304438e40238002 0x1ec116835f05ca))) (q (q (w 0xbcc15580230942 0x8e00080290006 0xaac35584c70061 0x5a2018c00105e6) (w 0x242c01480310046 0x400182f30556 0xc473b85508063 0x8c00d8fff002e)) (q (w 0x2c843eb40178006 0x211422583cd00f6 0xc0148023002e 0xc4418240038002) (w 0x6e00082d2802f 0xb52011c00105ad 0x418a40298002 0xee00083408063)))) (q (q (q (w 0xb6a01fc00105b1 0x407c40418002 0x11600080f28087 0xaaa023c00101f5) (w 0x409d40498002 0x136000863e8097 0x1e52027c0010175 0x406d40538002)) (q (w 0x15e000879880ab 0x1f2202cc0010f61 0x43f4405b8002 0x17e00087ee80bb) (w 0x4c2031c00108e1 0x435940658002 0x1ae000834c80d3 0x20ea036c00106d9))) (q (q (w 0x40e5406f8002 0x1ce00082ee80e3 0x238a03ac001119d 0x410e407d8002) (w 0x20600083c280ff 0x362041c0010371 0x415b40858002 0x2260008350810f)) (q (w 0xd0a045c00105e5 0x40d5408d8002 0x24600081a4811f 0x7ea049c0010149) (w 0x41a740958002 0x2660008416812f 0x17b204ec0010739 0x403040a18002))))))) (q (q (q (q (q (q (w 0x600080f480c3 0x231a014c08d0051 0x7c44840a38a62 0x1d4035801c803f) (w 0x114023801c80d7 0x11c0478022808b 0x12c14d8094814b 0x1060478040812b)) (q (w 0x124050806100d5 0x11c02040a185ea 0x10c0144041803a 0x10603a80408053) (w 0x1d600180690141 0x29e06f80ff00dd 0x58403d882b024a 0x1d401c80310fae))) (q (q (w 0x376c12a40758142 0x21fa054c87b0dda 0x25c0cd809516f6 0xe43ea80a91106) (w 0x1d443a800300d2 0x256099806a80eb 0x102054c427131d 0xbd40e681d101ce)) (q (w 0x42041ab8e8c8157 0x15e02b81ba815f 0x2302041c083118d 0x57c61940b1861e) (w 0xc40418147010a 0x2ce03a84a10162 0xa404786a71851 0xc17a80330086)))) (q (q (q (w 0x2c1c3e880128067 0xcc0b380750a4e 0x2cc03a84a1099a 0x11bc03d80168027) (w 0x2b404084eb0062 0x37a453e88d1160e 0x4c35c85271b12 0x1fa009c0750166)) (q (w 0x230c00bc0ab012e 0x124402c403381a6 0x22847fd8059810a 0x2bc45640818006) (w 0x3fec02c80490a4e 0x2a404082f700a2 0x4c00180510066 0xe4305403380ea))) (q (q (w 0x91c34440598006 0xdbc0cd8443009a 0x42042b1863500da 0x12417b85271bd2) (w 0x1f6a026c05502be 0x149c01c804d160e 0x1a02026c05100b2 0x4c019804d0072)) (q (w 0x32c28f401380ea 0x319c74980ad1222 0x29d412e85f71706 0x149c5af8e5311a2) (w 0xc30386b90da2 0x1f8c0b6894c8067 0x20c01582f50112 0x13600980750942))))) (q (q (q (q (w 0x14430480171159 0x5e0098075009a 0x149c55e81dd2079 0x22aa026c0310092) (w 0xac035804d03d6 0x12401880830096 0x13600980750942 0x5c02680510151)) (q (w 0x5e00180130cca 0x4c03a803300b1 0x403c4444013802e 0x74429d8107144e) (w 0x4c03a80a5003a 0x1aa00bc0310092 0x285c00b4033809e 0xe43eb84cd00c6))) (q (q (w 0xc00980750942 0x22245138074802f 0x4e009801700a2 0x1dc40580a7024d) (w 0x1540af81790f72 0xc009889d0062 0x3fc018806e802f 0x1ec4fa812501be)) (q (w 0x136115815f0142 0xe6c2b38c211331 0x37c07f8a190932 0x8ac0af89f5024a) (w 0x16603d847d098a 0x154c00c804d0025 0x131404c40198026 0x1ec00880df08fa)))) (q (q (q (w 0x1ae402480310142 0x6443f80251186 0x3c04140118026 0x31a2007c4a10aa6) (w 0xecc666815f11fe 0x15fc0088055101e 0xe3c7324019802e 0x1b62fb8e12809b)) (q (w 0x1ae430983930031 0x4400b806d009a 0x2dcc374809e8033 0x4429d8e1303d2) (w 0x13434a851e809b 0x4400c804d9cca 0x44009800f002e 0x1b601280a28033))) (q (q (w 0xd2037c16b0025 0xbd414d802d20d6 0xb600880130032 0x4a01ac6a700bd) (w 0x9140dd4075801e 0x1a9c000c001007e 0x10c046814f00be 0x13400b403f8a16)) (q (w 0x40a740178022 0xfa000c0030086 0x8a01fc00302ee 0x26a021c00300ae) (w 0x4c083805502f2 0x39dc00c802d0022 0x3c03640198026 0x289c00b400f8aa6)))))) (q (q (q (q (q (w 0xd401440178022 0xa6001808d0a16 0x6400880170161 0x5e73b80128023) (w 0xc00240118022 0x665368010800b 0x1fc088803b00d5 0x640e080870062)) (q (w 0x4c00281150092 0x29a40998032800b 0x140128031115a 0x1600981150092) (w 0x229439980730fb5 0xdd200cc0110026 0x18c04c8897008e 0x154c1e3847d098a))) (q (q (w 0xc442a80490d72 0x1400980110cca 0x25400c40258006 0x1d3c31b80310092) (w 0x3aa419082151916 0x1400880250c0e 0x5dc17a80288033 0x9401a8000804b)) (q (w 0xc8439987d502ee 0x4c5588ea909d2 0x21dc303887b109a 0xc00280110032) (w 0x435580748003 0x1f640ef8026800b 0x154c42a88990072 0x1400080130022)))) (q (q (q (w 0x24400640138006 0x124035801b03a2 0x181c754832105ea 0x3600280110026) (w 0x7745308f3d0b1d 0xc402e806b031e 0x18d402480390fb6 0x1b445af87330e9e)) (q (w 0x2e0c190860718da 0x44002800d0026 0x63c02e400d8006 0x2e0c190800d0b12) (w 0x1600280110026 0x184020400d80de 0x3418080008027 0x3d6430040118022))) (q (q (w 0xc4534804f00d6 0x22ac000800d0092 0x600b80050022 0x74414283610b89) (w 0x174017801d009e 0x12417a8067014a 0xf42e140058002 0x3c003400d802a)) (q (w 0xbd403e8012800f 0x274c6f04005800a 0x5b427a836103ae 0x1f9c465804f008a) (w 0xe402d805d0046 0x19c44a80490062 0x1c406e400f8002 0x36000800c8023))))) (q (q (q (q (w 0x1e4049824d1111 0x170c015800d110e 0xc00080151752 0x114137400d800a) (w 0xe4029807d00ca 0x44a008c01108fa 0x1334029807d00c6 0x10a009c0030022)) (q (w 0x14c03e8a3d008a 0x4c00280490116 0x36007800d0022 0x344478ddf00d1) (w 0x2212006c003000a 0x1f9c03d80590ea2 0x340028001007e 0x151451e8042801f))) (q (q (w 0x14c03e8065008a 0x3c00280490062 0x109c508400f801a 0x46002800300a2) (w 0x2c01f8a170fc1 0x3400780111182 0x7a005c0050002 0x14001800100d2)) (q (w 0x19c03e806a801b 0xc4041805b0096 0x4024800d0942 0xc01c87d8801f) (w 0x1ac09580228023 0x1f9c03e8013808a 0x402480310072 0x82008c00b0022)))) (q (q (q (w 0x2d7c00884f5171e 0xc00286d10016 0x1f40188012802f 0x2c00b8895110e) (w 0xc0068049001e 0x154c003400d8002 0x8c06f882a800f 0x44018804900ce)) (q (w 0x1400685530012 0x41743da400f8002 0x14c00a803701fe 0x240188011001e) (w 0x26000800d0aa6 0x342508011000d 0x1ec00487510012 0x35541d04007800a))) (q (w 0x13142a2847d013a 0x1f8c50b80048013 0x23240048881007e 0x1c0058665001a) (w 0x2a2000c0050002 0x4028800b0cca 0x50006 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h15 h27 h28 h36 h44 h52 h58 h59 h64 h79 h91 h96 h100 h106 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743026 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1037,(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4130,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R Z1203 u32 32),(R u121 (R u106 Z2100 106) 121),Z2904⟩,⟨(R u15 (R u12 Z513 12) 15),(R u96 Z1438 96),Z2359,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u96 Z1655 96) u128 128),Z2511,Z3747⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1064 85),(R u37 Z1961 37),Z2793⟩,⟨⟨(R Z298 u69 69),Z4146,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1231,Z2170,(R u121 Z2941 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1500,Z2385,Z3417⟩,⟨Z906,(R u36 Z1728 36),Z2580,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u101 Z2000 101),Z2823⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2221 u123 123),(R u57 Z3118 57)⟩,⟨Z702,(R u96 Z1537 96),Z2411,Z3546⟩,⟨Z936,Z1809,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3914⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2046,Z2856⟩,⟨(R u12 Z460 12),(R u91 Z1381 91),(R u101 Z2316 101),Z3204⟩,⟨(R u15 (R u12 Z778 12) 15),(R u96 (R u91 Z1584 91) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),Z2684,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u101 Z1934 101),Z2765⟩,⟨⟨(R Z272 u5 5),Z4134,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1216 96),(R u106 Z2144 106),(R Z2909 u128 128)⟩,⟨(R u12 Z521 12),(R u21 Z1458 21),(R u106 Z2367 106),Z3317⟩,⟨(R u85 (R u65 Z868 65) 85),Z1659,Z2548,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4028,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u37 Z1972 37),Z2797⟩,⟨⟨Z333,Z4150,Z333,Z333⟩,(R Z1256 u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u15 Z622 15),Z1517,(R u15 Z2389 15),Z3496⟩,⟨Z922,(R u106 Z1758 106),(R Z2589 u122 122),Z3898⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),Z2019,Z2832⟩,⟨⟨(R u1 Z411 1),Z4166,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1322,Z2255,(R u121 Z3143 121)⟩,⟨Z720,(R u96 Z1541 96),Z2420,Z3557⟩,⟨(R Z957 u27 27),(R Z1814 u100 100),Z2639,Z3941⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4097,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1167 85),Z2053,Z2863⟩,⟨(R u12 Z471 12),(R (R u91 Z1391 91) u123 123),Z2329,(R Z3209 u122 122)⟩,⟨(R u15 Z786 15),(R u91 Z1597 91),Z2466,Z3661⟩,⟨Z1001,(R u101 Z1892 101),(R Z2694 u100 100),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4012,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1049 21),(R u101 Z1938 101),Z2769⟩,⟨⟨Z288,Z4138,Z288,Z288⟩,Z1220,(R u106 Z2156 106),(R u57 Z2924 57)⟩,⟨(R u91 Z558 91),(R u85 Z1478 85),Z2371,Z3322⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1077 21),(R u101 Z1986 101),Z2803⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,(R u121 (R u91 Z1274 91) 121),Z2200,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1521 u32 32),Z2394,Z3506⟩,⟨Z927,(R u36 Z1771 36),Z2594,Z3904⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4085,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2025,Z2840⟩,⟨(R u65 Z434 65),Z1331,(R u37 Z2278 37),Z3158⟩,⟨(R u15 Z728 15),Z1545,(R Z2434 u79 79),Z3602⟩,⟨(R u91 Z970 91),(R u36 Z1825 36),(R Z2645 u123 123),Z3947⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4101,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u85 Z1171 85),(R Z2062 u100 100),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z492 106),(R u91 Z1422 91),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u12 Z795 12),(R u96 Z1637 96),(R Z2482 u128 128),Z3668⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1898 101),(R Z2699 u100 100),Z3990⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z1957,Z2777⟩,⟨⟨Z292,Z4142,Z292,Z292⟩,(R u96 Z1225 96),(R (R u106 Z2166 106) u122 122),(R u57 Z2928 57)⟩,⟨(R u12 Z570 12),(R u85 Z1488 85),Z2375,Z3328⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),Z2571,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z2812⟩,⟨⟨Z400,Z4158,Z400,Z400⟩,Z1294,Z2214,(R u57 Z3106 57)⟩,⟨Z683,(R u96 Z1530 96),(R u15 Z2400 15),Z3522⟩,⟨Z931,Z1782,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),(R u36 Z2030 36),Z2850⟩,⟨(R u65 Z443 65),(R Z1339 u122 122),(R Z2299 u173 173),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z743 15),(R u15 Z1569 15),Z2444,Z3632⟩,⟨(R u91 Z980 91),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2677,Z3953⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4126,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1189,(R u57 Z2080 57),Z2886⟩,⟨(R u106 Z504 106),(R u91 Z1429 91),(R Z2351 u42 42),Z3251⟩,⟨(R u96 Z823 96),(R u96 Z1646 96),(R Z2486 u128 128),Z3697⟩,⟨Z1028,(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4003,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1038,(R u37 Z1913 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4131,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1206 u32 32),(R u121 Z2102 121),(R Z2906 u128 128)⟩,⟨(R u12 Z516 12),Z1447,(R u106 Z2361 106),(R (R Z3260 u123 123) u128 128)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u96 Z1656 96) u128 128),(R u121 Z2516 121),Z3749⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4025,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1065 85),(R u37 Z1969 37),Z2794⟩,⟨⟨Z300,Z4147,Z300,Z300⟩,Z1235,Z2181,(R u121 Z2942 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1506,(R u15 Z2386 15),Z3488⟩,⟨Z908,(R Z1737 u42 42),Z2583,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),Z2011,Z2824⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2222 u123 123),(R u121 Z3132 121)⟩,⟨Z714,(R u96 Z1538 96),Z2413,Z3547⟩,⟨Z942,Z1810,Z2626,Z3915⟩⟩,⟨⟨⟨Z139,Z4094,Z139,Z139⟩,(R u85 Z1158 85),Z2047,Z2858⟩,⟨(R u12 Z462 12),(R u91 Z1384 91),(R u101 Z2317 101),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u15 Z781 15),(R u96 (R u91 Z1586 91) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨Z990,(R u101 Z1889 101),Z2686,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1045 21),(R u101 Z1935 101),Z2766⟩,⟨⟨Z284,Z4135,Z284,Z284⟩,(R u96 Z1217 96),(R u106 Z2147 106),(R Z2910 u128 128)⟩,⟨(R u15 Z525 15),(R u21 Z1462 21),(R u106 Z2368 106),Z3318⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),Z2560,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u37 Z1974 37),Z2798⟩,⟨⟨Z336,Z4151,Z336,Z336⟩,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3052⟩,⟨Z650,Z1518,Z2390,Z3500⟩,⟨Z923,(R Z1761 u100 100),(R Z2591 u122 122),Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),Z2020,Z2837⟩,⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1325,(R u106 Z2261 106),(R u121 Z3144 121)⟩,⟨Z721,(R u96 Z1542 96),Z2425,Z3559⟩,⟨(R Z962 u27 27),(R Z1815 u100 100),(R Z2641 u123 123),Z3942⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4098,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u85 Z1168 85),Z2057,Z2869⟩,⟨(R u12 Z473 12),(R (R u91 Z1392 91) u123 123),Z2332,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u12 Z788 12),(R u96 Z1633 96),Z2468,Z3663⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1894 101),(R Z2696 u100 100),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4013,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1050 21),(R u101 Z1939 101),Z2770⟩,⟨⟨Z289,Z4139,Z289,Z289⟩,Z1221,(R u106 Z2158 106),(R u57 Z2925 57)⟩,⟨(R (R Z560 u76 76) u79 79),(R u85 Z1481 85),(R u106 Z2372 106),Z3323⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),(R (R Z2566 u58 58) u178 178),Z3817⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4033,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1078 21),(R u101 Z1987 101),Z2804⟩,⟨⟨Z360,Z4155,Z360,Z360⟩,(R u121 (R u91 Z1277 91) 121),Z2203,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1524 u32 32),(R u15 Z2395 15),Z3517⟩,⟨Z928,(R u36 Z1773 36),Z2606,Z3905⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4086,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),Z2026,Z2841⟩,⟨(R u65 Z437 65),(R Z1336 u122 122),(R u37 Z2281 37),Z3166⟩,⟨(R u15 Z730 15),Z1546,Z2435,Z3603⟩,⟨(R u91 Z971 91),(R u36 Z1831 36),(R Z2646 u123 123),Z3948⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4102,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1180,(R Z2063 u100 100),(R (R Z2882 u52 52) u184 184)⟩,⟨(R u106 Z495 106),(R u91 Z1424 91),Z2344,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u96 Z817 96),(R u96 Z1640 96),Z2483,Z3670⟩,⟨Z1016,(R u101 Z1901 101),Z2700,Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4017,Z35,Z35⟩,(R u85 Z1060 85),Z1958,Z2790⟩,⟨⟨Z293,Z4143,Z293,Z293⟩,(R u96 Z1226 96),(R (R u106 Z2167 106) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u12 Z576 12),(R u85 Z1490 85),Z2379,Z3376⟩,⟨Z901,Z1712,Z2573,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4041,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),(R u101 Z1997 101),Z2813⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,Z1296,(R Z2217 u123 123),(R u57 Z3111 57)⟩,⟨Z687,Z1532,(R u15 Z2401 15),Z3524⟩,⟨Z932,Z1785,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3911⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4090,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2031,Z2851⟩,⟨(R u65 Z446 65),(R Z1340 u122 122),(R u101 Z2304 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u15 Z746 15) u143 143),(R u15 Z1573 15),Z2450,Z3635⟩,⟨Z981,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2678,Z3954⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4127,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1194,(R Z2086 u42 42),Z2889⟩,⟨(R u106 Z505 106),(R u96 Z1431 96),(R Z2354 u42 42),Z3252⟩,⟨(R (R Z825 u76 76) u79 79),(R u96 Z1649 96),(R Z2487 u128 128),Z3703⟩,⟨Z1029,(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4004,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u101 Z1932 101),Z2753⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4132,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u96 Z1213 96),(R u121 Z2106 121),(R Z2907 u128 128)⟩,⟨(R u15 (R u12 Z517 12) 15),(R u21 Z1449 21),(R u106 Z2362 106),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u96 Z1657 96) u128 128),Z2537,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2795⟩,⟨⟨(R u15 Z309 15),Z4148,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u57 Z1242 57),Z2183,(R u121 Z2943 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1507,Z2387,Z3491⟩,⟨Z920,(R u106 Z1755 106),Z2586,Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4046,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u36 Z2016 36),Z2829⟩,⟨⟨Z406,Z4164,Z406,Z406⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 Z2250 106),(R u121 Z3137 121)⟩,⟨Z718,(R u96 Z1539 96),Z2414,Z3548⟩,⟨Z943,Z1811,Z2627,Z3916⟩⟩,⟨⟨⟨Z141,Z4095,Z141,Z141⟩,(R u85 Z1159 85),Z2051,Z2859⟩,⟨Z465,(R (R u91 Z1389 91) u123 123),(R u101 Z2322 101),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u15 (R u12 Z782 12) 15),(R u96 Z1588 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z992,(R u101 Z1890 101),Z2688,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),(R u101 Z1936 101),Z2767⟩,⟨⟨Z286,Z4136,Z286,Z286⟩,Z1218,(R u106 Z2152 106),(R Z2911 u128 128)⟩,⟨(R u15 Z530 15),(R Z1470 u157 157),Z2369,Z3319⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1983 u167 167),Z2801⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4152,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3098⟩,⟨Z651,Z1519,(R u15 Z2391 15),Z3501⟩,⟨Z924,Z1765,(R Z2592 u122 122),Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4083,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R u36 Z2022 36),Z2838⟩,⟨(R u1 Z415 1),Z1326,(R (R Z2274 u76 76) u100 100),(R u121 Z3150 121)⟩,⟨Z722,Z1543,(R Z2430 u79 79),Z3560⟩,⟨(R u91 Z967 91),(R u36 Z1819 36),(R Z2642 u123 123),Z3943⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4099,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1169 85),(R Z2058 u100 100),Z2875⟩,⟨Z476,(R (R u91 Z1393 91) u123 123),Z2333,Z3211⟩,⟨(R u12 Z790 12),(R u96 Z1634 96),Z2472,Z3665⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R Z2697 u100 100),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4014,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1052 21),(R u101 Z1940 101),Z2771⟩,⟨⟨Z290,Z4140,Z290,Z290⟩,(R u96 Z1222 96),(R u106 Z2161 106),(R u57 Z2926 57)⟩,⟨(R u12 Z566 12),(R u85 Z1482 85),(R u106 Z2373 106),Z3325⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u101 Z1988 101),Z2806⟩,⟨⟨(R Z375 u136 136),Z4156,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u121 Z1280 121),Z2205,(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1527 96),(R u15 Z2398 15),Z3519⟩,⟨Z929,(R u36 Z1774 36),Z2610,Z3908⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),(R u36 Z2028 36),Z2842⟩,⟨(R u65 Z440 65),(R Z1337 u122 122),(R u37 Z2284 37),Z3178⟩,⟨(R u15 Z731 15),Z1551,Z2437,Z3604⟩,⟨Z972,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2674,Z3951⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4124,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1182,Z2064,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z502,(R u96 (R u91 Z1425 91) 96),Z2345,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z818,(R u96 Z1643 96),(R Z2484 u128 128),Z3689⟩,⟨Z1019,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4020,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),(R u37 Z1959 37),Z2791⟩,⟨⟨(R Z294 u69 69),Z4144,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1227,(R (R u106 Z2168 106) u122 122),(R u121 Z2939 121)⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R u85 Z1493 85),Z2382,Z3412⟩,⟨Z903,(R u36 Z1724 36),Z2577,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z1998 101),Z2814⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,Z1305,(R Z2219 u123 123),(R u57 Z3112 57)⟩,⟨Z690,Z1533,(R u15 Z2402 15),Z3525⟩,⟨Z933,Z1791,(R (R Z2617 u52 52) u179 179),Z3912⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z2035,Z2852⟩,⟨Z455,(R u91 Z1375 91),(R u101 Z2310 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R u15 Z749 15) u143 143),(R u96 (R u91 Z1580 91) 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u91 Z982 91),(R u37 Z1878 37),Z2680,Z3955⟩⟩,⟨⟨⟨Z173,Z4128,Z173,Z173⟩,Z1195,(R u121 (R u106 Z2093 106) 121),Z2892⟩,⟨(R Z506 u76 76),(R u96 Z1433 96),(R u106 Z2356 106),Z3257⟩,⟨Z830,(R u96 Z1653 96),Z2488,Z3742⟩,⟨Z1030,(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4006,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,(R u101 Z1933 101),Z2764⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4133,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1215,(R u121 Z2109 121),Z2908⟩,⟨(R u15 (R u12 Z519 12) 15),(R u21 Z1456 21),(R u106 Z2366 106),(R Z3263 u123 123)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u96 Z1658 96) u128 128),Z2541,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4027,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u37 Z1971 37),Z2796⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,(R u57 Z1245 57),Z2188,(R u121 Z2944 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1510,Z2388,Z3495⟩,⟨Z921,(R u106 Z1756 106),(R Z2588 u122 122),Z3896⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1109 85),(R u36 Z2017 36),Z2830⟩,⟨⟨(R u1 Z408 1),Z4165,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1319,(R u106 Z2252 106),(R u121 Z3138 121)⟩,⟨Z719,(R u96 Z1540 96),Z2416,Z3551⟩,⟨Z946,(R Z1813 u100 100),Z2630,Z3917⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4096,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1166 85),Z2052,Z2862⟩,⟨(R u12 Z470 12),(R (R u91 Z1390 91) u123 123),Z2325,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u15 (R u12 Z784 12) 15),(R u91 Z1592 91),Z2465,Z3651⟩,⟨Z995,(R u101 Z1891 101),Z2691,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1048 21),(R u101 Z1937 101),Z2768⟩,⟨⟨Z287,Z4137,Z287,Z287⟩,(R u96 Z1219 96),(R u106 Z2154 106),(R u57 Z2923 57)⟩,⟨(R u91 Z554 91),(R u85 Z1475 85),Z2370,Z3321⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1076,(R u101 Z1985 101),Z2802⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4153,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨Z654,Z1520,(R u15 Z2392 15),Z3505⟩,⟨Z925,(R u36 Z1770 36),(R Z2593 u122 122),Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4084,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1128,(R u36 Z2023 36),Z2839⟩,⟨(R u1 Z421 1),Z1328,Z2276,Z3155⟩,⟨Z723,Z1544,(R Z2432 u79 79),Z3598⟩,⟨Z969,(R u36 Z1822 36),(R Z2644 u123 123),Z3944⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4100,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1170 85),(R Z2059 u100 100),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z484 u42 42),(R u96 (R u91 Z1421 91) 96),Z2339,Z3231⟩,⟨Z792,(R u96 Z1635 96),Z2479,Z3666⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1896 101),(R Z2698 u100 100),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),(R u101 Z1941 101),Z2776⟩,⟨⟨Z291,Z4141,Z291,Z291⟩,(R u96 Z1223 96),(R (R u106 Z2164 106) u122 122),(R u57 Z2927 57)⟩,⟨(R u12 Z567 12),(R u85 Z1487 85),(R u106 Z2374 106),Z3327⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),Z2570,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R u101 Z1995 101),Z2811⟩,⟨⟨Z394,Z4157,Z394,Z394⟩,Z1288,Z2211,Z3105⟩,⟨Z671,(R u96 Z1529 96),Z2399,Z3521⟩,⟨Z930,(R u36 Z1775 36),Z2613,Z3909⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1133 21),(R u36 Z2029 36),Z2849⟩,⟨(R u65 Z441 65),(R Z1338 u122 122),(R u37 Z2287 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z734 15),Z1553,Z2439,Z3613⟩,⟨(R u91 Z979 91),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2675,Z3952⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4125,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1188,(R u57 Z2076 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u106 Z503 106),(R u96 (R u91 Z1427 91) 96),Z2349,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u96 Z819 96),(R u96 Z1644 96),(R Z2485 u128 128),Z3694⟩,⟨Z1022,Z1905,(R u37 (R u21 Z2716 21) 37),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4021,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1062 85),(R u37 Z1960 37),Z2792⟩,⟨⟨(R Z296 u69 69),Z4145,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1228 96),(R (R u106 Z2169 106) u122 122),(R u121 Z2940 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1496,Z2383,Z3415⟩,⟨Z904,(R u36 Z1725 36),Z2579,Z3825⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u85 Z1104 85),(R u101 Z1999 101),Z2815⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2220 u123 123),(R u57 Z3117 57)⟩,⟨Z698,Z1536,Z2409,Z3545⟩,⟨Z934,Z1808,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3913⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2045,Z2855⟩,⟨Z459,(R u91 Z1379 91),(R u101 Z2311 101),Z3193⟩,⟨Z777,(R u96 Z1583 96),(R (R Z2457 u44 44) u176 176),Z3641⟩,⟨Z985,(R u37 Z1885 37),Z2682,Z3956⟩⟩,⟨⟨⟨Z179,Z4129,Z179,Z179⟩,Z1201,(R u121 (R u106 Z2096 106) 121),Z2897⟩,⟨Z512,Z1435,Z2358,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u96 Z1654 96) u128 128),(R u57 Z2490 57),Z3746⟩,⟨Z1036,(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101),Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
