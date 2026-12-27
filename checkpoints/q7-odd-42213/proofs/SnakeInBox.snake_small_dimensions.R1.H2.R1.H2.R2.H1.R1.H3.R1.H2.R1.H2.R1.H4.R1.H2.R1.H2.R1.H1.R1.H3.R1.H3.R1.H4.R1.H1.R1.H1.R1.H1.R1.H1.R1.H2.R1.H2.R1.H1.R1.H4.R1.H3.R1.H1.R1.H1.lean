import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2737701 : Store4 := (node (node (node (node (node (lf 57349) (lf 846776247694688404) (lf 1062975421309026468) (lf 3178845)) (node (lf 11745239183) (lf 56630687883271) (lf 8855504637150434525356) (lf 1597603)) (node (lf 15100813457) (lf 16040845519) (lf 2039929) (lf 15033983072)) (node (lf 8560118005452542083208) (lf 14832853147) (lf 3187075) (lf 8560118005452542083208))) (node (node (lf 1089541) (lf 136901614297257) (lf 9076870068535266394310) (lf 3309935)) (node (lf 14161207443) (lf 14027399365) (lf 140203773452463) (lf 16912449571)) (node (lf 55528088969221) (lf 132506252353681) (lf 9372081034554964132026) (lf 15302459492)) (node (lf 7315234853) (lf 16980386013) (lf 3277077) (lf 7315234853))) (node (node (lf 2617319431) (lf 103916332548268) (lf 132506789388489) (lf 117657408552976)) (node (lf 5838659591) (lf 1794243) (lf 1153054011731837160) (lf 138549740404776)) (node (lf 30239321546759) (lf 1810581) (lf 1153060609606779068) (lf 126458870415456)) (node (lf 925713) (lf 15101321423) (lf 3260715) (lf 925713))) (node (node (lf 2751537159) (lf 1728707) (lf 68727060930637) (lf 15301640220)) (node (lf 163848) (lf 1695823) (lf 2056419) (lf 13087719478)) (node (lf 8486285992611741450374) (lf 1761481) (lf 1153061708850118878) (lf 139653412798566)) (node (lf 6863008549520194945170) (lf 1859683) (lf 3162439) (lf 6863008549520194945170)))) (node (node (node (lf 548871) (lf 101717107957927) (lf 56631493189671) (lf 3342685)) (node (lf 5435957257) (lf 113812943986823) (lf 62129856897103) (lf 14362632278)) (node (lf 319523) (lf 53331750412305) (lf 8523849851) (lf 15436636262)) (node (lf 483373) (lf 68725987057755) (lf 3260675) (lf 483373))) (node (node (lf 4630585349) (lf 136351858458792) (lf 9076870068535266164902) (lf 3219847)) (node (lf 3556941843) (lf 8560226109437932765320) (lf 1974385) (lf 98967321215016)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 8389607532) (lf 16644636792)) (node (lf 15906349229) (lf 53332690034775) (lf 3227941) (lf 15906349229))) (node (node (lf 4765048839) (lf 483383) (lf 136905372803241) (lf 136349106503696)) (node (lf 10256777044238822162438) (lf 6241787981) (lf 1153054011597586640) (lf 13087703092)) (node (lf 10846928731713944436742) (lf 1761367) (lf 69827243663455) (lf 138553498501216)) (node (lf 3959857203) (lf 14967038159) (lf 3211569) (lf 3959857203))) (node (node (lf 9740061023700435124228) (lf 13758963909) (lf 13429734148748914294828) (lf 16643981340)) (node (lf 119859250946194) (lf 6375989319) (lf 1859763) (lf 125356540198966)) (node (lf 2751782921) (lf 1843401) (lf 141304359002337) (lf 17047576702)) (node (lf 3557179412) (lf 1876069) (lf 3162443) (lf 3557179412)))) (node (node (node (lf 1335429) (lf 828762948696850582) (lf 56631426072614) (lf 3195245)) (node (lf 1543675923) (lf 118211393151111) (lf 1648386740367253582) (lf 15302156388)) (node (lf 1368227) (lf 12396716465226540220432) (lf 8523833403) (lf 16643981379)) (node (lf 1532077) (lf 53332555702301) (lf 3178761) (lf 1532077))) (node (node (lf 10000343173) (lf 12685107379) (lf 128108608659657) (lf 9663963152)) (node (lf 10182836931262867980292) (lf 745539) (lf 62129789829200) (lf 13423149096)) (node (lf 99517145063557) (lf 1728659) (lf 141304224768221) (lf 125358687682646)) (node (lf 130853629116558) (lf 69825498701903) (lf 3211559) (lf 130853629116558))) (node (node (lf 11208351879) (lf 174830805008438) (lf 1941739) (lf 11274616860)) (node (lf 12282159239) (lf 7315628109) (lf 811091) (lf 125356405981236)) (node (lf 127005338443943) (lf 52232641372183) (lf 69827176546398) (lf 131956697071716)) (node (lf 3959840787) (lf 53332690051153) (lf 3277119) (lf 3959840787))) (node (node (lf 92918464454789) (lf 125907571875973) (lf 132507057823949) (lf 11275624488)) (node (lf 10805797007) (lf 7449731087) (lf 16712130791) (lf 136351656640566)) (node (lf 92919941079177) (lf 1794139) (lf 141304224751857) (lf 138555109113976)) (node (lf 99517816152213) (lf 55531914428452) (lf 3293515) (lf 99517816152213)))) (node (node (node (lf 1597575) (lf 1107986675685179542) (lf 128108608413863) (lf 3162479)) (node (lf 3025491222364862709779) (lf 8486430125394151096454) (lf 140203907735759) (lf 1925283)) (node (lf 29140078370853) (lf 132505178595473) (lf 16980598971) (lf 17046683715)) (node (lf 1053944579064430754) (lf 12839492372788972978204) (lf 3178765) (lf 1053944579064430754))) (node (node (lf 13221601413) (lf 16845856923) (lf 132506789404841) (lf 100065222246416)) (node (lf 1237015) (lf 1794253) (lf 141303419347177) (lf 126455112319016)) (node (lf 125906229436549) (lf 1728709) (lf 141304224522429) (lf 136353804124246)) (node (lf 7583670289) (lf 12913288357382577635406) (lf 3326247) (lf 7583670289))) (node (node (lf 13356032135) (lf 680003) (lf 1941613) (lf 1597468)) (node (lf 1543675913) (lf 15906480325) (lf 2056439) (lf 136351522422836)) (node (lf 100617059360903) (lf 51682885550102) (lf 9445881521099734106334) (lf 15772467302)) (node (lf 12148170899) (lf 6510329936) (lf 3195205) (lf 12148170899))) (node (node (lf 9887797121270329483268) (lf 15369543813) (lf 132507057627309) (lf 12215148598)) (node (lf 14966513807) (lf 16040730831) (lf 17114783927) (lf 1638595)) (node (lf 128105521160357) (lf 8255168603) (lf 1157564759124345056) (lf 128105521160357)) (node (lf 103915996881045) (lf 130307766132901) (lf 3244369) (lf 103915996881045))))) (node (node (node (node (lf 286725) (lf 846777897163456660) (lf 1062977070777794724) (lf 3244381)) (node (lf 13892722831) (lf 12027664488512300269574) (lf 9298240007368015970476) (lf 1638435)) (node (lf 15033704592) (lf 8781650092566125265038) (lf 17249018041) (lf 15301640259)) (node (lf 1044936279962468488) (lf 16846119067) (lf 3195139) (lf 1044936279962468488))) (node (node (lf 872488965) (lf 136901614280873) (lf 9076870068535266394278) (lf 3342703)) (node (lf 7748434236364146507923) (lf 15638012101) (lf 140203773255855) (lf 16912769148)) (node (lf 55528894341157) (lf 8855446076609906966728) (lf 2072701) (lf 15436677222)) (node (lf 12684992677) (lf 16980353229) (lf 3162391) (lf 12684992677))) (node (node (lf 4764803079) (lf 138551150198964) (lf 132506789388457) (lf 123154966773776)) (node (lf 5838921751) (lf 1053962173398220994) (lf 1085498367919587536) (lf 139649252048936)) (node (lf 56628540153895) (lf 1613973) (lf 1139548160517701820) (lf 15772418144)) (node (lf 1369155862324903952) (lf 17114603743) (lf 3309867) (lf 1369155862324903952))) (node (node (lf 1140924421) (lf 1859779) (lf 68727060930605) (lf 15435874332)) (node (lf 12550627475) (lf 5436465223) (lf 2056403) (lf 13423263798)) (node (lf 1384489) (lf 2040023) (lf 1148555360443678942) (lf 16108052592)) (node (lf 1482805) (lf 6913040483) (lf 3227975) (lf 1482805)))) (node (node (node (lf 548883) (lf 101717107859607) (lf 61029808136231) (lf 3211615)) (node (lf 936828446616682632) (lf 127008023060679) (lf 69826572574799) (lf 15033172003)) (node (lf 417827) (lf 62128917192781) (lf 8389615707) (lf 1925187)) (node (lf 163831125213218) (lf 53332555816989) (lf 3293443) (lf 163831125213218))) (node (node (lf 2483200005) (lf 483379) (lf 9076870067985174806694) (lf 3309947)) (node (lf 1946329093) (lf 630851) (lf 62129856946257) (lf 100066832859176)) (node (lf 99517413531813) (lf 12470404365078690807826) (lf 8389607516) (lf 16913072252)) (node (lf 11745419407) (lf 69825498701915) (lf 3309861) (lf 11745419407))) (node (node (lf 10134560903) (lf 1040443) (lf 132506789159081) (lf 138548129792016)) (node (lf 12282159251) (lf 7315529805) (lf 1007715) (lf 13423247412)) (node (lf 10847144904496058220550) (lf 52232641470535) (lf 8523833455) (lf 139653010145376)) (node (lf 3557187603) (lf 17114587351) (lf 3244337) (lf 3557187603))) (node (node (lf 92918464454791) (lf 125907840344261) (lf 13429788193594314162220) (lf 16912449564)) (node (lf 15944663597068) (lf 7449731143) (lf 1728691) (lf 126456051843126)) (node (lf 2751766537) (lf 2040033) (lf 141304358969585) (lf 136355548954736)) (node (lf 29140413874196) (lf 59930162520101) (lf 3195211) (lf 29140413874196)))) (node (node (node (lf 1597573) (lf 1107986675685277862) (lf 60480052314150) (lf 3244397)) (node (lf 3422724115) (lf 127007486173319) (lf 140203907735783) (lf 15435874339)) (node (lf 1466531) (lf 132505178595529) (lf 13946306041455445753914) (lf 16644595832)) (node (lf 1925293) (lf 68725987057693) (lf 3211529) (lf 1925293))) (node (node (lf 11074084997) (lf 12685107355) (lf 128108608659625) (lf 10939924496)) (node (lf 12147925139) (lf 1486237360290627650) (lf 132507192107241) (lf 117659019165736)) (node (lf 125906229469349) (lf 14430134419) (lf 141304224768189) (lf 126458199326806)) (node (lf 368681) (lf 69825364451415) (lf 3227943) (lf 368681))) (node (node (lf 13355835527) (lf 1597507) (lf 1958123) (lf 12080021532)) (node (lf 14429642887) (lf 14027432133) (lf 811059) (lf 126455917625396)) (node (lf 100616656707719) (lf 51682885648454) (lf 141304358985967) (lf 136354743648356)) (node (lf 92484965266054652776169490) (lf 53332622934096) (lf 3326271) (lf 92484965266054652776169490))) (node (node (lf 110512261111941) (lf 15369609413) (lf 132507057823917) (lf 12080021539)) (node (lf 10805764239) (lf 4058707078566841466894) (lf 16712130743) (lf 138550679928886)) (node (lf 128104447402149) (lf 6376104027) (lf 141304224686305) (lf 139654620758136)) (node (lf 103916265447589) (lf 59380406452260) (lf 3342667) (lf 103916265447589)))) (node (node (node (lf 1335443) (lf 1107986125593821334) (lf 131407143526599) (lf 3211631)) (node (lf 10134659219) (lf 8486466157489704943750) (lf 140203907735727) (lf 16107044899)) (node (lf 55528357437477) (lf 132505178579145) (lf 17114816731) (lf 17047249022)) (node (lf 1417261) (lf 15101305051) (lf 3244301) (lf 1417261))) (node (node (lf 11074183301) (lf 1126003273486450842) (lf 136904835915945) (lf 9664225296)) (node (lf 3691175955) (lf 1695939) (lf 132507057856721) (lf 15771959336)) (node (lf 6641602578041397330052) (lf 1728661) (lf 139104127525053) (lf 138552827412566)) (node (lf 335889) (lf 140202833862875) (lf 3162411) (lf 335889))) (node (node (lf 7305658333200028598407) (lf 811075) (lf 68727060930661) (lf 1638428)) (node (lf 180244) (lf 13758931085) (lf 2023651) (lf 138550545711156)) (node (lf 127005875364007) (lf 14430036119) (lf 1153061709118619886) (lf 131956831289446)) (node (lf 12550856883) (lf 6510313552) (lf 3227973) (lf 12550856883))) (node (node (lf 95117487743109) (lf 8412634141899923931268) (lf 139104127590605) (lf 548899)) (node (lf 87971266216078) (lf 14966972615) (lf 16577781975) (lf 14362001475)) (node (lf 828755251310133384) (lf 6376087579) (lf 1157564758855909600) (lf 828755251310133384)) (node (lf 846777897163571364) (lf 1062977070778040516) (lf 3293521) (lf 846777897163571364))))) (node (node (node (node (lf 155655) (lf 1499191) (lf 1892455) (lf 3277149)) (node (lf 11745222791) (lf 12027736546106338197510) (lf 1957999) (lf 1638563)) (node (lf 1335331) (lf 1712209) (lf 1153058410315186360) (lf 15302418532)) (node (lf 1044936279962452104) (lf 9224371956933029675162) (lf 3227907) (lf 1044936279962452104))) (node (node (lf 1409359877) (lf 136351858475188) (lf 8781695141208057757862) (lf 3252619)) (node (lf 1220629) (lf 13490495625) (lf 8855513644349823500462) (lf 17046683683)) (node (lf 55528894275589) (lf 1728595) (lf 68727732019293) (lf 1925320)) (node (lf 11611185293) (lf 1135030266232520908) (lf 3277079) (lf 11611185293))) (node (node (lf 2617434119) (lf 138551150198956) (lf 136904835899561) (lf 15771762704)) (node (lf 47832446984211) (lf 1679437) (lf 1153054011731837136) (lf 100067638165556)) (node (lf 56627600613383) (lf 14832672917) (lf 1153060608667254972) (lf 131956428636256)) (node (lf 1466419) (lf 14967070935) (lf 3326251) (lf 1466419))) (node (node (lf 2751537157) (lf 1613893) (lf 68726792429645) (lf 1925148)) (node (lf 14698111123) (lf 6376005711) (lf 2056371) (lf 117659958689846)) (node (lf 2751782949) (lf 15101255881) (lf 141304359002361) (lf 16644923512)) (node (lf 29140480991253) (lf 15504023779) (lf 3293511) (lf 29140480991253)))) (node (node (node (lf 9518817198302440767492) (lf 100617327796375) (lf 60480052543558) (lf 3318163)) (node (lf 936836693155233932) (lf 127007083520135) (lf 69826438291535) (lf 15033720928)) (node (lf 811043) (lf 53331750395921) (lf 8389615675) (lf 16107044931)) (node (lf 1433773) (lf 68725718605853) (lf 3326211) (lf 1433773))) (node (node (lf 4630683653) (lf 483355) (lf 132506789404901) (lf 3342715)) (node (lf 3557007381) (lf 647235) (lf 7584211025) (lf 11274838056)) (node (lf 95119098552453) (lf 1761491) (lf 8389492828) (lf 17047289982)) (node (lf 16040452263) (lf 53332690001999) (lf 3326245) (lf 16040452263))) (node (node (lf 11208302727) (lf 1040439) (lf 8855486620552901755048) (lf 139647641436176)) (node (lf 14429642899) (lf 6241755205) (lf 1007699) (lf 117659824472116)) (node (lf 10847144912192639614982) (lf 52232641470487) (lf 8523833439) (lf 126459138850916)) (node (lf 3959873587) (lf 17114587343) (lf 3227955) (lf 3959873587))) (node (node (lf 110510650499207) (lf 15369576645) (lf 13429788191944442740780) (lf 17046683676)) (node (lf 50579481247764) (lf 5302181903) (lf 1126035161941164210) (lf 15772074038)) (node (lf 22542538801160) (lf 2040009) (lf 141304358969569) (lf 138554572243056)) (node (lf 3557064724) (lf 59380406698052) (lf 3244363) (lf 3557064724)))) (node (node (node (lf 1204359) (lf 1107986675685277846) (lf 495452590436827174) (lf 3309933)) (node (lf 5570207763) (lf 127008023044231) (lf 132507192058063) (lf 15436374118)) (node (lf 1859747) (lf 114912858284177) (lf 17114833147) (lf 16912449603)) (node (lf 1532079) (lf 68725718491165) (lf 3227913) (lf 1532079))) (node (node (lf 13221568645) (lf 16845873339) (lf 136905372803303) (lf 92368640737296)) (node (lf 12147925125) (lf 1695949) (lf 141303419363565) (lf 123156577386536)) (node (lf 125905424130181) (lf 14698569875) (lf 141304224653533) (lf 15772336214)) (node (lf 368657) (lf 69825364418639) (lf 3260711) (lf 368657))) (node (node (lf 11208417415) (lf 565315) (lf 1925347) (lf 12214255644)) (node (lf 14429905047) (lf 14832771277) (lf 679987) (lf 15772057652)) (node (lf 127005875314855) (lf 51682885648406) (lf 141304358953199) (lf 138553766936676)) (node (lf 12282405043) (lf 6510329948) (lf 3350935) (lf 12282405043))) (node (node (lf 110512261177481) (lf 13758931077) (lf 139104396091597) (lf 12080930868)) (node (lf 14966595735) (lf 14027448519) (lf 17114783975) (lf 139650191573046)) (node (lf 128105521160359) (lf 6241869907) (lf 141303956250849) (lf 139654889193596)) (node (lf 103916265447573) (lf 128108474425509) (lf 3178833) (lf 103916265447573)))) (node (node (node (lf 1597587) (lf 101717107974313) (lf 127008828350631) (lf 3244399)) (node (lf 10403094675) (lf 13490512069) (lf 132507191861423) (lf 16107462768)) (node (lf 29139809902597) (lf 132506252353737) (lf 17114816699) (lf 14362935382)) (node (lf 368677) (lf 16980353243) (lf 3293453) (lf 368677))) (node (node (lf 13221798021) (lf 139100906021045) (lf 128108608430249) (lf 13087408144)) (node (lf 5838659603) (lf 1794255) (lf 141303419347153) (lf 131952670539816)) (node (lf 8412490009117514285188) (lf 14161584277) (lf 1153060609606910172) (lf 139652339056726)) (node (lf 925737) (lf 15101321435) (lf 3195179) (lf 925737))) (node (node (lf 1122313) (lf 1614019) (lf 62129722662989) (lf 14362001436)) (node (lf 1476558856) (lf 15906611405) (lf 2023635) (lf 139650057355316)) (node (lf 127005875298439) (lf 9076798001593970114710) (lf 1153061709118619870) (lf 136354877866086)) (node (lf 12282388627) (lf 17248821409) (lf 3293509) (lf 12282388627))) (node (node (lf 112161729912964) (lf 1630279) (lf 139104127590573) (lf 1597475)) (node (lf 122056529330318) (lf 16040714439) (lf 16577781943) (lf 14362894422)) (node (lf 1044936279962468516) (lf 14967087323) (lf 1157563659344281824) (lf 1044936279962468516)) (node (lf 846777897163571348) (lf 1062977070778040484) (lf 3342673) (lf 846777897163571348))))) (node (node (node (node (lf 286727) (lf 30239925518358) (lf 61029808365639) (lf 3293533)) (node (lf 13892968591) (lf 127007486189767) (lf 69826572574823) (lf 14362001443)) (node (lf 303139) (lf 62128917192783) (lf 2056315) (lf 15435874371)) (node (lf 368675) (lf 1810525) (lf 3252619) (lf 368675))) (node (node (lf 2483101701) (lf 136351858475176) (lf 9076843046387410583718) (lf 3187075)) (node (lf 1946329107) (lf 14027399305) (lf 9372026984762365821102) (lf 17046986878)) (node (lf 88253503491431971867082756) (lf 6107619411) (lf 68727664902236) (lf 16107765872)) (node (lf 15906218149) (lf 1826911) (lf 3178789) (lf 15906218149))) (node (node (lf 4764917767) (lf 138551150149804) (lf 128108474212521) (lf 131951059927056)) (node (lf 47832446984199) (lf 5436448837) (lf 1153054011731804368) (lf 12080144436)) (node (lf 56628540137479) (lf 120960373522580) (lf 2089087) (lf 136354475212896)) (node (lf 3691421747) (lf 17114587355) (lf 3178801) (lf 3691421747))) (node (node (lf 2751602697) (lf 1459208065340948484) (lf 68726792429613) (lf 16107044892)) (node (lf 14698373275) (lf 7449747535) (lf 1859795) (lf 123157516910646)) (node (lf 22542605918217) (lf 16711868617) (lf 141304359002353) (lf 16913358972)) (node (lf 3557179428) (lf 8634112179769926238370) (lf 3342663) (lf 3557179428)))) (node (node (node (lf 1106053) (lf 135801968320663) (lf 60480052543526) (lf 3178861)) (node (lf 936836693155217544) (lf 127008023109831) (lf 1648379043718676558) (lf 15301640227)) (node (lf 1351843) (lf 62128917192721) (lf 8523833435) (lf 16107724912)) (node (lf 1417379) (lf 68725987057741) (lf 3350935) (lf 1417379))) (node (node (lf 4630814725) (lf 1007675) (lf 136904835916005) (lf 9663905808)) (node (lf 3556941829) (lf 745551) (lf 7584194641) (lf 13087604776)) (node (lf 125905692598437) (lf 1794259) (lf 141304224768237) (lf 123159664394326)) (node (lf 16040452239) (lf 69825498701911) (lf 3162407) (lf 16040452239))) (node (node (lf 13355786375) (lf 8523309111) (lf 9150634525732254580904) (lf 1335324)) (node (lf 118209782145171) (lf 7315497029) (lf 1007667) (lf 123157382692916)) (node (lf 100617059377319) (lf 47834326425623) (lf 8523735135) (lf 15772450916)) (node (lf 3691405331) (lf 1843297) (lf 3277107) (lf 3691405331))) (node (node (lf 110512261111943) (lf 13490495621) (lf 139104396091621) (lf 11274616867)) (node (lf 50579481247756) (lf 7449862223) (lf 17114800375) (lf 131953610063926)) (node (lf 101716168335525) (lf 136354475983048) (lf 141304358904033) (lf 139654083887216)) (node (lf 101716973740181) (lf 59380406698020) (lf 3260747) (lf 101716973740181)))) (node (node (node (lf 1335431) (lf 9076626847213796245654) (lf 131407277777095) (lf 3342701)) (node (lf 1812127763) (lf 7896134315035445444742) (lf 132507192058031) (lf 1925155)) (node (lf 1351717) (lf 132506252353743) (lf 16980599003) (lf 16913031292)) (node (lf 1532067) (lf 12839366271999406604316) (lf 3326217) (lf 1532067))) (node (node (lf 11074117765) (lf 12550824091) (lf 132506789404873) (lf 98965710602256)) (node (lf 98966046916740) (lf 1679555) (lf 132507192107217) (lf 125355600674856)) (node (lf 125906229502117) (lf 1810643) (lf 141304224653501) (lf 131955757547606)) (node (lf 925741) (lf 12913288357932669026382) (lf 3309863) (lf 925741))) (node (node (lf 13355901063) (lf 581699) (lf 2056427) (lf 548892)) (node (lf 118209782145159) (lf 15906513101) (lf 67076786634802) (lf 131953475846196)) (node (lf 127004935774343) (lf 47834259308566) (lf 141304358887647) (lf 139653278580836)) (node (lf 12550840499) (lf 53332622934096) (lf 3178821) (lf 12550840499))) (node (node (lf 900812293645844612) (lf 125907840311429) (lf 139104396091565) (lf 12214255651)) (node (lf 14966595727) (lf 14966989007) (lf 17114783959) (lf 1638467)) (node (lf 101716168319113) (lf 8255152219) (lf 1157564759124410592) (lf 101716168319113)) (node (lf 101716973625493) (lf 130307497681061) (lf 3211601) (lf 101716973625493)))) (node (node (node (lf 873787397950718084) (lf 136901614297269) (lf 131407143297191) (lf 3285391)) (node (lf 10403111059) (lf 13490512009) (lf 140203773452495) (lf 16644333688)) (node (lf 55528894308389) (lf 132505178546321) (lf 16846119099) (lf 15034024032)) (node (lf 892973) (lf 15101305037) (lf 3326221) (lf 892973))) (node (node (lf 1543577607) (lf 139100905971885) (lf 136905372803301) (lf 13422952464)) (node (lf 3691175943) (lf 1925327) (lf 9445818464107210014928) (lf 136350717116456)) (node (lf 1368103) (lf 1810629) (lf 1153060609606910140) (lf 125359358771296)) (node (lf 7583637521) (lf 140202833862863) (lf 3244331) (lf 7583637521))) (node (node (lf 1140924423) (lf 1630403) (lf 62129722662957) (lf 15033171996)) (node (lf 180232) (lf 15906480269) (lf 2023603) (lf 12214362166)) (node (lf 6715398561535624495238) (lf 1843415) (lf 1153061709118554334) (lf 138553901154406)) (node (lf 12550824083) (lf 9445746397716005126304) (lf 3342661) (lf 12550824083))) (node (node (lf 9731956871) (lf 56630687948871) (lf 130307497500845) (lf 1335363)) (node (lf 122056126677134) (lf 13893165199) (lf 16577650871) (lf 15033172035)) (node (lf 1044928033423917192) (lf 16846135515) (lf 3162371) (lf 1044928033423917192)) (node (lf 828761849185206420) (lf 1044961022799544484) (lf 3277139) (lf 828761849185206420))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dde13f83ad06a5 0x84610884df0431 0xaa210cc1d50429 0x134c1034779887a) (w 0x194006477b8822 0x13a4211477d80c2 0x4ac240477f89be 0xcf416c82010266)) (q (w 0x138c2ac433d89d6 0x13541aa478189ba 0x1e1628a853c8f07 0x13543c3c0ad03d1) (w 0x7740ed80e88f13 0x16d630f85b48f17 0x14f23c6c5650f09 0xf8c206478f89b2))) (q (q (w 0x1e4e1b686ca8f23 0x11bc3c247958db2 0x1af436186c10d6e 0x1e6631485ea8f2f) (w 0x8523cdc5150a81 0x11bc1fd479d89f2 0x15423d0c26d0f3f 0x1e961a987a3899a)) (q (w 0x16a3d3c5150a7d 0x15a43cd47a982ae 0x1eb626f81fc8f57 0x9423d7c1c703d5) (w 0x1ec626781c90aa2 0x15121ebc3a707ad 0x18342f847b388de 0x1ed60c582b30b86)))) (q (q (q (w 0x1ede229849b0331 0x1ee605981d903f9 0x1e923ddc0b3003d 0x1712176c2ed05e2) (w 0xfc2178c18b0b1e 0x1c4c00f45c589a6 0xebc1ec47138d3e 0x1ef60a782108f4b)) (q (w 0x62a3dfc2230a09 0x55c0c145c38b86 0x11dc26447c1887a 0x1f1627f82168f87) (w 0x1cb23e3c3930a55 0x2d43dd47c98796 0x1f2e0e381e88f77 0x14aa3e6c37f0749))) (q (q (w 0x47c0f347cf8a12 0x1f4e13683fe8fa3 0xcbc3eac51f09d9 0x1f6605281ec8faf) (w 0xd4a3edc4cf0a55 0x1e6430d47dd875e 0x1f8624787df8566 0x16123f1c5150ab1)) (q (w 0x1f9600685bf0c4a 0xfec1ff81a70905 0x8f411f81988fcf 0x14a23f5c1fd0fd3) (w 0x13942b147ed88b2 0x1fc61c983da8fdf 0x1f9a3f9c13f040d 0x71c0f347f584f2))))) (q (q (q (q (w 0x1fe626583ee8fef 0x6623fdc1d503fd 0x11ec1fd47fd83ae 0x200608f83f08fff) (w 0x28a2c6c58f0b19 0x76c276458f83b2 0x20160ed81989007 0xb0a403c51709d9)) (q (w 0x131c26082f508f2 0xbec2b0480984be 0x97c1b1836d052e 0x202e278841f00b2) (w 0x1c72406c51d0331 0x30c1ac480f86da 0x204e1b686e29023 0x30c40ac1c7040d))) (q (q (w 0x20461d78810902f 0x1ac240cc24d1025 0x20760de881b86da 0x1c9a40fc4630a51) (w 0x106417a8287098e 0xdb414b4821883e 0x16412f88211047 0x2b40704821903a)) (q (w 0x209e1b6872c904b 0x1b72414c24d0dc5 0x206440bc6f5102e 0x203c41081550446) (w 0x203e4058363027e 0x1412410c0b901bd 0x203e20c84f1101e 0x32415c30507b5)))) (q (q (q (w 0x28a416c5870b0a 0x19c06f43838706 0x20c61788622905f 0x149a419c0b901b5) (w 0x201410a4835859e 0x7ea402c11102b6 0x76400f483783aa 0x20ee0a881989073)) (q (w 0x149a3f2c7e50315 0x16fc0c5483d88b2 0x210626583ec907f 0x20e22f6c5ed0565) (w 0x20e610181fd0262 0x7f2421c05d01c1 0x87c41b48458346 0x212610f8218908f))) (q (q (w 0x32425c47d07f9 0xd5a2bfc5810afe 0x2e41ac45818186 0x203622b880c909b) (w 0x146c427c3c70ac5 0x214e1d383d490a3 0x8ea42ac0bf01bd 0x29406d485783b6)) (q (w 0x216e28a855a90b3 0xd8c42ec25f1045 0xdb440c872c90bf 0x13c420f815b10b6) (w 0x123c125883090c3 0x2bc07048318aa2 0x1614006877d10c7 0x1a0c0c585bf0b0e)))))) (q (q (q (q (q (w 0xa1c35885858f2a 0x14640cc819b10ba 0x304276824b08ae 0xd6412c83250652) (w 0x9f428083af06a6 0x82410f8349083a 0x141402c811102be 0x216c413841909e2)) (q (w 0x1076278841f10c2 0xbec3f18829102d 0xdb41a4825f052e 0x4fc20e81550446) (w 0x13c4282841f00b2 0xd8c38e441d8832 0x10742dfc36d0b0f 0x1df61d785be883b))) (q (q (w 0x30405e824b0b09 0x16140cd88048b0b 0x1bdc15f827d06b2 0x9f442681550d62) (w 0x1c7402c825f052e 0x1404281836306da 0xafe20e877d09e2 0x20622c2c24d0dd9)) (q (w 0x30c10342bf857e 0x159415f88268efb 0x1fa441c42bf883a 0x205e08881510446) (w 0xf5241cc565104d 0x21961d78861870e 0x4440af81d50fd5 0x1fac0ad88288fd7)))) (q (q (q (w 0x1643dd836d0a06 0xafc41c825f0222 0x1c923f5c163083a 0x1fae3f5886786da) (w 0x206c0aa8585102d 0xafc3dd88390fd6 0x164088825f083a 0xd5c26a8206857f)) (q (w 0xffa2c2c0c3083b 0x1f6c3c347eb84f2 0x20e632a88178726 0x9f442648698de6) (w 0x21ae1c383da909b 0x1f72436c0ad01b5 0xebc1ea486f89aa 0x21ce0e2821490e3))) (q (q (w 0x208c15f82870e55 0x1caa411c05904be 0x208e15f88230516 0x196a42ec05910b9) (w 0x21d61b1885d050e 0x21de1e785630af1 0x1cb428487ed0985 0xa1c1e782bf0af2)) (q (w 0x208c20c841f05ea 0x141c3e388748833 0x13c420c856b10ee 0x208c17d82bf083e) (w 0x1acc1d786c2857f 0xcc40ee84ec8833 0x208e1c986528af3 0x16442f82bf101d))))) (q (q (q (q (w 0x203e0de86d6857f 0x13b242fc45b0a4d 0xd5a11bc239046e 0x1e6430542398172) (w 0x158a1dcc3b90566 0x70431c47998a3a 0x90c0c8824690eb 0x91e0de87448487)) (q (w 0x202c43bc36b0e95 0x87c282480b857e 0x21de15f887690f3 0x21dc2b682870e3d) (w 0x197a43dc2bf1016 0x21ec42e487d815a 0x2174145871e90bb 0xafc40588770ada))) (q (q (w 0x202e26983ee8adb 0x1344206485d83d6 0x154243dc35710ef 0xf94213487f890e) (w 0x103a440c4f1085e 0x18a42ec488387c6 0x85a442c5f70bb3 0x129a443c05700b2)) (q (w 0x12343da488985fa 0x223626884109117 0x108a3ddc25f0f75 0x121c207488f87ca) (w 0x224e28485509123 0x84a44ac45b0a51 0x22341ab489782b6 0x226613e8410911b)))) (q (q (q (w 0x14fa44dc26507e1 0x13c213489d88de 0x22862438892913f 0x7ea451c4e10ab5) (w 0x13d421348a589d2 0x22a627481fe914f 0x108a2c6c58d0019 0x142429348ab89ea)) (q (w 0x22be27d8426915b 0x912458c3e5085a 0x4e40ff48b3832a 0x22de0d68212916b) (w 0x22e627c85150ab6 0x86245dc4d90431 0x21140ff48bd89fa 0x22fe09f8210908b))) (q (q (w 0x191a460c4850ac5 0x23160de88c38376 0x150a463c3e30821 0x13e410c48c98a0e) (w 0x233604183029197 0x22e60ea88b90fd1 0xfea467c0550425 0x2032468c47104d6)) (q (w 0x234e2b0855d0936 0x234a46ac5070ab9 0x138420048d789ea 0x157246dc53d11b3) (w 0x13642b048dd901a 0x69409e455f8abe 0x7822b0c10f006e 0x115c29041e18226))))))) (q (q (q (q (q (q (w 0xa6e12f829a8a43 0xa62252c4530949 0x98c1f3429984be 0xa5e12f829687cf) (w 0x57a13dc25d04f5 0x4440b0415f8222 0x129e22984a682c3 0x120a240c4510901)) (q (w 0x43c09e448388a2 0x4ee087813a827b 0x21e2424c4f31091 0x114c444487989e6) (w 0x52608481489113 0x52a0a6c1090299 0x42c0e9414b8212 0xcae12c832a83a7))) (q (q (w 0xa12141c2570505 0x41c093428584ae 0x99e12a8266824f 0x1f02094c1070251) (w 0x13f440247c180de 0x64e0c98808900b 0xbb219ec4510679 0x71c3d842ed876a)) (q (w 0x162e2c5800c8f63 0x322c1c5830019 0x16ec0c5400d8b12 0x16ee2de818a8b13) (w 0x74a0c5c5c10315 0x173c0e945bd8b9a 0x17062f482b283a7 0xaca2e6c5eb0565)))) (q (q (q (w 0x17c415945cf8bde 0xace2f982b28bd3 0x144a195c5ff0655 0x18ac28945eb8c5a) (w 0x168e31385a28a27 0x17822d7c6270b5d 0x189c30c45e18c4e 0x162631385888bdf)) (q (w 0x18422e0c6270b81 0x18a42c145f18c52 0x16ee31485ba8b07 0x16522e6c6290b99) (w 0x18942d445958c4a 0x16ce31285b28b53 0x178a2edc6250bb5 0x18942de45e38c4a))) (q (q (w 0x3630f800c8b7b 0x173a0c5c61f0315 0x18342ce45cf8c3e 0x177630685dc8b3b) (w 0x17ea2f2c60d0bc9 0x183430345f38c1a 0x162e306858a8bf7 0x174a2f4c60d0bd1)) (q (w 0x17542d645d38baa 0x16e62ea85b88b5b 0x167a2cbc5d50b2d 0xaec00f459f8baa) (w 0x986130801e8577 0x7a12ec25d003d 0x94c00f45d58cfa 0x97e12f801e84a7))))) (q (q (q (q (w 0x7a131c263003d 0xb0400f42b7856e 0x17fe357801e8583 0x7a303c705003d) (w 0x1c5c00f460d8df2 0x186638d801e8c23 0x7a30fc70f003d 0x1b8400f46258dfa)) (q (w 0x18a6384801e8c4f 0x7a315c701003d 0x18f400f462d8d92 0x7e32c801e8c7b) (w 0xb0a00ec01d0585 0x4c16146598d02 0x6600c82c28027 0xf9a161c6990cb1))) (q (q (w 0x4142ea43e7822a 0x94e33f82528bab 0x17fa131c11504c5 0x1a4430345ff8ce2) (w 0x1836342860c8c0f 0x1862308c6a30c21 0x1a7430f46198d4e 0x189634486248c3f)) (q (w 0x18a2313c6790c4d 0x1a3431546298d2a 0x18b633a862c8c57 0x7a319c6330c79) (w 0x2014108401f8c9e 0x196626981ea8c7b 0x79a33ec11f10b9 0x1f922e2c11f0b8a)))) (q (q (q (w 0x474340c1cb0392 0x1c4a08ec1ed03d2 0x1d940098019003a 0x1abe40581e68d33) (w 0x554364c4fd084d 0x1be60d485408dc3 0x9140fe46fd8902 0x1476272851d108a)) (q (w 0xfc40cf82cf0f69 0x4c40ff470187de 0x1bf637e853c8e0b 0xd1a384c1550845) (w 0xec0fd470f84ca 0xfbc26585268e2f 0x1d9618583da8e37 0x7ec16e81a70901))) (q (q (w 0x136426f853f0a82 0x202628a855c8fcb 0xaca405c0bb1059 0x12c242ec3070616) (w 0x2ac07048df88ba 0x238e0a1888291c3 0x28e19980cd0145 0x336064800d0b49)) (q (w 0x16962f4861508d9 0x2022472c3ab07a9 0x2022473c4f70796 0x14642a048e989ee) (w 0x23b600685a091d7 0x1f2472c38b11c9 0x484133407d85b6 0x196a477c3ed07de)))))) (q (q (q (q (q (w 0xf413d48f186c2 0x23d61b0872c91e7 0x94a479c2d911e5 0x1bda47bc0b3016a) (w 0xb742a048f986c2 0x23f6053858a91f7 0x23fe1f184870819 0x1da400980190c31)) (q (w 0x4341f7868e9203 0xbbc2584903820e 0x202e05f880a920b 0x3b407780ab00f1) (w 0x241e0b480de81db 0x1c0c38a845b07d9 0x2252484c25504b6 0xd84395490b8a12))) (q (q (w 0x243e286852a921b 0x1972488c3610e41 0x29407049138726 0x8040ea8226922b) (w 0x1140b649178406 0x11aa48cc06101be 0xb2c48dc5c10c1e 0x1940b6491d833e)) (q (w 0x24860cf891a923f 0x17d2491c5890b8d 0x1c34492c3110b82 0x173412d88ee924f) (w 0x24a618885f70bb2 0x1622495c19f08d5 0x11ac33d860f049e 0x16342ef424f9236)))) (q (q (q (w 0x954016891b84ce 0x17c44958928925b 0x1f8a494c3110bee 0x1bd427d84930ace) (w 0x81a497c6ef0dd6 0x382498c0df02d2 0x1941f98933805a 0x2ec05f85830242)) (q (w 0x240c47784d31262 0xac42ec85f11256 0x24c618889290bee 0xa5400e80130c19) (w 0x13b43918517051e 0xfb41ae83e107c6 0xb1416384ff03aa 0x1b8c48e832d01aa))) (q (q (w 0xa3e37b87251252 0xa3a49ac15b0fd1 0xeac17283a7037a 0x124c1f3428f849a) (w 0x159c3f181d509da 0x1b8c196851509ee 0x24de39387250e5a 0x24e611585bd107d)) (q (w 0x4443b489350ec1 0x114c0d687e8926b 0x159c474493b8222 0xa3c393872d127b) (w 0xe9c0de83610376 0x1842147c3db07aa 0x243249fc0d7019e 0x4840b6428f851e))))) (q (q (q (q (w 0x250e233852c9283 0x251624984370985 0x119416388410a4d 0x25262f98310928f) (w 0xf6c4a382e50b86 0x2214188494b921e 0x41c08683f104ce 0xb944a1894b0006)) (q (w 0x135a442c3db128e 0x23b4058494d87d6 0x6f40dd888491db 0x1bca147c3d5051e) (w 0x11c2084885925e 0x253e1f183ee925f 0x254617482ef0819 0x1632499c0651265))) (q (q (w 0x48407080df0122 0x114497495382d6 0x48401683f0925f 0x172e41685ca92ab) (w 0x1dd24abc2c704cd 0xa2c45749598796 0x1dbc3968761086e 0x256e24984c6915f)) (q (w 0x247a4aec3e307d9 0x183c30b857f12a6 0xb3416883f2923f 0x257e053839892a7) (w 0x17b42e7882d0c0a 0x13fc06a821a92c3 0x804272854092c7 0x183c2d180c892cb)))) (q (q (q (w 0x168e16889208193 0x62c1c885a10161 0x384048824b0f6a 0x78c0b5812101be) (w 0x259e1d883730366 0x254c4b4c24b0f69 0xec42d1890312ce 0x6cc14781bd06e6)) (q (w 0x24ac17886168b47 0x2c61c580b092cf 0xb9c47784cb0aa1 0x16842ef80b10f6a) (w 0x92c4b3818b05e2 0x48406f80e10122 0x6cc0f1810702d6 0x259a058c3d90592))) (q (q (w 0x132c41845a18496 0x16862d083ef129e 0x92c265896707dd 0xb242d082e70aa2) (w 0x18542ee82668b43 0x43448183f11256 0xb2405885a10006 0xa3c0de85a307b2)) (q (w 0x2c42d045a38366 0x32406f40b187b2 0xfb40b5892b049e 0x96c15582b107e2) (w 0xab4004800b04aa 0x3260de81b30b46 0x157a127c3730771 0x1dd43af89590926)))))))) (q (q (q (q (q (q (q (w 0x180c1cc43b98eda 0x24b413380a70bb6 0x10dc18f84c28b43 0x1d7c39585a38926) (w 0x17763b687750c96 0x10dc301c28b0841 0xd8449b48ef8926 0xf8c497490d921a)) (q (w 0x1bd42b386ee926f 0x25b61e5856292d7 0x75410d89351276 0x245c299896b09fe) (w 0x25ae19683468a67 0x25be37a83cb1109 0x86c49a893b10b5 0x13fc1dc81d512ca))) (q (q (w 0x2e4066893712de 0x14cc4ac890c92cb 0x29405c80cd126e 0x6f40b189650122) (w 0x45c064828f070e 0x38404880a50242 0x93a299c16b01be 0x24ac1f9424f92a6)) (q (w 0x17dc2ec85f104ce 0x254c12783d90622 0x176606f8065049f 0x185448f85fb12bd) (w 0xabc2d083f31256 0x36c03281690bb2 0x16864a9891901be 0x5322ecc95707e5)))) (q (q (q (w 0x185c2d8892b129e 0x384048858d0b06 0xc7c15445f782da 0x193421b828b121b) (w 0x247e3b7872d0ec2 0x17ec03c80eb0731 0x24ac30b86150b3e 0x257e1b0872692b3)) (q (w 0xfcc132891f0ace 0xfba4b2c95312b2 0xa2c22c842107c2 0x1cac2ee8493086e) (w 0x25943b687750ebe 0x22ba2eec88509fe 0x14f42708515126a 0x23a448f48af8a8a))) (q (q (w 0x22bc22c83f304ca 0x231c44285dd0772 0xe9c17480cd012e 0x247a442c2af070e) (w 0x25641f982650796 0x86a2eec9530bba 0x14542a0885b1276 0x11641f98265123e)) (q (w 0x7542ee83b9115e 0x33404b896f09fe 0x22141ec82e3118e 0x5a406c824f055e) (w 0x6cc1c385f700ba 0x168405c89531232 0x16bc0a640978376 0xfc449583e30c1e))))) (q (q (q (q (w 0x194499816d07e6 0x14cc48c8953012e 0x25e064828f037a 0x2fc4168249107d) (w 0x5ac09080df0176 0x246c1f940bf8366 0x254c2c686171256 0xdcc49883d8819b)) (q (w 0x18542fd8399055e 0x3841f980ab1256 0x2ec06680651266 0x2fc48c89530b42) (w 0x32414781bd012e 0x116429e40978376 0x240c05fc5670a2a 0x33635086a50d36))) (q (q (w 0x1c3438c80bf07d9 0x25c12a825b0e2a 0xe1c0de80c9019a 0xb9c2a84097851e) (w 0x14a205fc3b107b2 0x14944a640c988ce 0x3664208528819b 0x23c2127c03d04b9)) (q (w 0xd8437142af8726 0xa3c15780968773 0x119c3fc80c8812f 0xabe0598606851f) (w 0x215209ec4770279 0x25c488452580c2 0x14ce015816c812f 0x4c00e80190c0d)))) (q (q (q (w 0x17760cf852c8b43 0x15742b184930af9 0x210605a86108bef 0x1f8a127c10f049d) (w 0x11dc3d348558932 0x159c3cd4885847e 0x17a430a84688f37 0x2446311848e915f)) (q (w 0x246604b83cf06dd 0x1fa448dc49b10b5 0x244c39d879b0ace 0x1242489c6890e6a) (w 0xbac14185e30c3a 0x50c47188c70c3b 0x13e439986e50a4a 0x1fa248fc54709ea))) (q (q (w 0x1e6c2b387e30936 0x6ec0d9894a9257 0x24ac39d893187aa 0x247c48983d5074e) (w 0x1a1c34487350e6e 0x24ae0d985c29227 0x2fc49ac5e90496 0x252e284838f0712)) (q (w 0x1972058c1b30161 0xec449a494d8722 0x25344a580b106e6 0x108a058c6fb0d0e) (w 0x1fa41d8c49702b6 0x1b9427e8437122e 0x3841268733014a 0x45c0b583e107c6)))))) (q (q (q (q (q (w 0x24a416383f307da 0x1f3c39d81bb123a 0xf541ed82e50756 0x58c489873d0162) (w 0x1a2439a81bd0e6e 0x246404b87310df6 0x244e34389308163 0x247c48cc5671011)) (q (w 0x6f439b89130e76 0x2c41c383d5074e 0x2212489c0970e62 0x14e426448858ace) (w 0x29421b89170a76 0x5ac1f180e10e66 0xb1c1f983ed022e 0x6ec48e871d1252))) (q (q (w 0xb9437d873702c6 0xf541d583db060a 0x1cf43e7873b070e 0x6f405883871226) (w 0x189204bc0970e62 0x1cd400e80130032 0x14b2489c3cd0163 0x1744128491d88ca)) (q (w 0xd742738420923f 0x24a621b828b0926 0xfc2498c4e10ac5 0xe8c34c493587c6) (w 0x253616585269297 0xf8c47182eb0821 0x3cc04549598286 0xc6c34c4965811e)))) (q (q (q (w 0xaf41d2496f8626 0x25ce28c853e92e3 0x24924bac363012d 0x14fa4bbc38b0722) (w 0x25e60cc87e908ee 0xf524bdc019049d 0x25fe32a897d8726 0x108a4c0c01304f5)) (q (w 0x15ac249855909c2 0x13842104983886a 0x124c15f89858ab2 0x260e2b584351306) (w 0x240244cc89906b9 0x1e9a480c769003a 0xc341ed49878aca 0x44c08781fa9313))) (q (q (w 0x263605a801e9317 0x1d8c00e80190c3d 0x2636059898c931f 0x109c21081ad02bd) (w 0xf9e22a83e682bf 0x261a38bc71703f9 0xdfc29048fb91f6 0x264e0b288829323)) (q (w 0xe8c3c2499587de 0x126c2ad499788ea 0xdb44ba871c9333 0xd141004975812e) (w 0x1c5c09e81fa868b 0x4f626c84df0a7e 0x26561f184871329 0x266e35b821d0dd1))))) (q (q (q (q (w 0xf624cec2d904f5 0xe4c32d495192a2 0x26860248282933f 0x5fa491c9230385) (w 0x51c10349a380ba 0x170c41f858b1016 0xb9c171840c9017 0x135a4a8c951134b)) (q (w 0x53c10949a7838a 0x26ae22c852c9353 0x23ba4d6c1a1024d 0x121420748ef89ee) (w 0x10842b68422935f 0x8422b6c4ef0a8e 0xbec14d49b18172 0x26d627c885a9367))) (q (q (w 0xd4a4dbc5730a79 0x11bc29e49b9874e 0x227e026889e9377 0x5824dec0590421) (w 0x26fe02c81ad083e 0x1f924e0c30f07b5 0xc14154413d827a 0x270e19783468fcb)) (q (w 0x14124e2c3a70ab9 0xafc21149c7886a 0x10fc28242bf8842 0xfea4e5c56b1393) (w 0x22024e6c42f07ca 0x233c42449cf82ba 0x2722467c1d509e6 0x1540b049c98ae2)))) (q (q (q (w 0x10bc1f282be93a3 0xbb417949d389e2 0x11bc3c789c885db 0x1e3e277880885e7) (w 0xf524e4c0d1042d 0x16024eac3890752 0x13b24ebc25904ae 0x126c2af49d987ca)) (q (w 0x27761b486f693b7 0x1bdc1b085810df5 0xf7a4efc25904ae 0x277c36f49e18642) (w 0x277e28484d68dbf 0x127c4f1c2870841 0x124c2ac49e589ea 0x95c3ee455989ea))) (q (q (w 0x13ec30149e784b2 0x12641df855e89f7 0x96c12a88008c07 0x27ae0d3813a93d3) (w 0x157a4f6c3c30abd 0x1f4a4f7c499079a 0x9b420149f187ca 0x27d60e3878693e7)) (q (w 0x1bfa3c7c5650f1d 0x125c26149f793ce 0x27ee242840c93f3 0xd724fec2d90901) (w 0x11fc09d49ff81a6 0x96412b83529403 0x28160f983fc9407 0x7a2503c26d07f5))))))) (q (q (q (q (q (q (w 0xa441ae4a09814a 0xf940ab88a68523 0x11bc4b948a7851a 0x282e1f283fe92e7) (w 0x28361dd851b0709 0x283e17b82f90abd 0x277e12d825913bd 0x284612d82570819)) (q (w 0x2842509c1a90905 0xc4c2634a11890e 0x246e2b3891a942b 0x1302491c67b1245) (w 0x58c2274a17893a 0x283e50784c4889f 0x28661ff89eb07f5 0x1c2c31e4a1b89ce))) (q (q (w 0x15cc3d94a1d8dbe 0x288627f821a943f 0x145423785670a79 0x28962b885049447) (w 0x289e1d085690f09 0x85a514c155042d 0xefc42a4a2b89d2 0x21562d9814c877f)) (q (w 0x94a0d2c1a50275 0x4d410d828d03ba 0x2874114816f0dc2 0x10c41ff83fb034e) (w 0x287636f84f907ca 0x8a2516c1c503cd 0x28b43ce821b02de 0x13e40f183ff022e)))) (q (q (q (w 0x1052517c6df0e32 0x158c10d8485027e 0x96c12b84e109d2 0x22fa20ac6df09f2) (w 0x28bc22384110452 0x9b450e8707082a 0xf3c3ee836f0e32 0x2e40f186df04b6)) (q (w 0x9641ab8353074e 0x1bfa20ac6fb04ae 0x140420a89dd93ba 0x4b6096817e882b) (w 0xa3414f819904a6 0x7743bf84270942 0x1c6410d84e903b6 0xda421e86ff0fba))) (q (q (w 0x19fc27e81550dee 0xd5c05c86df0e16 0x27a4356825704b2 0x28be11784d6943b) (w 0x5242d885bb0392 0x1c1c46383f10246 0x105438189e9143a 0x2433d825904ae)) (q (w 0x1b7c102825b04aa 0x13e42b144158df6 0x141c2a48719143b 0x152624283a70dbe) (w 0x814005867b1271 0x6cc0a44a318dbe 0x28c40c481d30b6a 0x1b7c102800b0012))))) (q (q (q (q (w 0x1034208854909ae 0xd4c12d825904ae 0x105437d825904ae 0x16d627c821a8a93) (w 0x277637d89e713b9 0x8ea3d0c3e50f41 0x664406825301c6 0x1f4c09b813903e6)) (q (w 0x1c2c33f83e50862 0x18ea518c6df03aa 0x24240dd870d0b46 0x45c22c89170fd2) (w 0x28c438183f107da 0x57435686f711ee 0x1e742da821d02b6 0x19fc05c89dd0e32))) (q (q (w 0x140412d82550e16 0x1b7c20a86c703aa 0x95c1ab85490e0e 0x7f220ac6fb04b2) (w 0x23e420a4549843a 0x87409987fa882b 0x18ee1a183fe8b47 0x4fc24287ef0b69)) (q (w 0x81a33fc411081a 0x1fc3d447ef8f06 0x5440c147a9852a 0x23e627e821291ef) (w 0x200a484c4f50841 0x13d4214480389fa 0xf409d49dd8926 0x13841fe83fb0346)))) (q (q (q (w 0x15c423787b30a7a 0x28ce0a484109463 0x233251ac3e50dc1 0x2cc2c748cd862a) (w 0x4c4c74a378662 0x1a040f4498f8ec6 0x4b6038812c8d03 0x14b251ac4331469)) (q (w 0xd5a51cc1e70342 0x28ee06382070092 0x1a0a51ec2e30509 0x3442ea4a3f86da) (w 0x290e0de866e9483 0x1a6c448c8910d25 0x43408484410862 0xc9c1414a458d06))) (q (q (w 0x103c208848d0b82 0x175c21b85e10d26 0x119422d82670d36 0x135c347890307e2) (w 0xc0858109148a 0x19ec0868107000e 0x2d438242838a12 0xa0e14186828bc3)) (q (w 0x7540ff81730425 0x27220b9c21d09f2 0x5cc05985d502a6 0x13e40ea821d0cf7) (w 0x1242382c2830d4a 0x99c13f85d70bde 0xfc423288c71106 0x10dc34789030d26)))))) (q (q (q (q (q (w 0x1a0c0de869b0882 0x43408380030212 0x1a1c1b086828007 0xa0c382866f0006) (w 0xd8400186868bdf 0x17bc05a81730cde 0xe34182830d4a 0x5ce341843d1121)) (q (w 0x85a141c44b0d05 0x4240b945ef81aa 0x19ea0b9c69b021a 0x75410e85e109f2) (w 0x19ec0b986a48cf7 0x26bc34941738506 0x1a6c2b38437136a 0x4340848683037a))) (q (q (w 0x5cc33780030d42 0x17cc4a883108507 0x11ac21b86150d26 0x4340de83d90d36) (w 0x5b40338683030e 0x23220c3c1070212 0xb3c0c345f3870e 0x25c1f883ef075e)) (q (w 0xa0c3528a450d1e 0x43408381730cde 0x131204bc003147e 0x10dc22c8693135e) (w 0x2914347868307de 0x61e08681070212 0x1a9420784851369 0x10dc2b981870d26)))) (q (q (q (w 0x6f4341869b063a 0xc350810d0212 0x1a1a001c0970d16 0x5cc337409786be) (w 0x13f444b40038006 0x61e2f085d482e7 0x75410b81530166 0xc40c04283843a)) (q (w 0x19ee52081818262 0x26c1098055030d 0x15610e81d50506 0xc04d820f0cf5) (w 0x612107c055043a 0x29400180e100ba 0x2742ea4283843a 0x664108823b02a6))) (q (q (w 0xec0fc812b0f7a 0x15426c820f0506 0x8740ea8697020a 0x83e44d834680ab) (w 0x1f3c26b8387064a 0x42c3f486a10a12 0x4340838697020a 0x8440658a408507)) (q (w 0x7fc0988283029e 0x1a3c10e81d503fa 0x61a02ac0550b46 0x1a943ce80cb01a2) (w 0x15610e81d500aa 0x61e10e81d50bc1 0x158c141c3a706a9 0x19ee0ad888e8bc3))))) (q (q (q (q (w 0x1a3c382c45907dd 0x125c18f867b0986 0x6ec341869b0c62 0x13f40868107037a) (w 0x154521488f8d26 0x104430e840e9123 0x43400381090a8e 0x9b434740079122)) (q (w 0x130c1548459129e 0x121434d8631063e 0x6f40dd805d04fa 0x4240b68411081e) (w 0x1a0c30ec10d020e 0x223c02a866f0006 0x1a3e02a866f0006 0x9ac19988070039))) (q (q (w 0x11bc1fe83fb049e 0xfec1c3883c900f 0xebc1b4868a911f 0x124c35285090aa2) (w 0x1e8c1aa4891890a 0x15442f983d48f47 0x1a2c2bb83af0fd2 0x13243478697020a)) (q (w 0x130c24986a5090a 0x5b40338631063e 0x6f434d81070212 0x19bc341861d0d26) (w 0xda451f800300aa 0x11bc35045f38d06 0x225e22c85091206 0xda4276880d0aed)))) (q (q (q (w 0x1a9244dc105064a 0xd4c28483a70f32 0x108413e889b09ae 0x6643508891098e) (w 0x240c239846f07ca 0x1a6c349831f09fa 0x17cc22c81bd0c3a 0x43434b81050216)) (q (w 0x1a0c347800303aa 0x28fc0b680670c62 0x15433781070212 0x18761f288ee8be7) (w 0x1a9430e80070d25 0x17cc3438683112e 0x1a6a003c4591206 0x1543378007037a))) (q (q (w 0x11bc29486a0800f 0x1c0de869b1206 0x1e02a866f08b2 0xd940ae88070aed) (w 0xf9447784951162 0x1a4a30ec4ff0516 0x130c242861d081e 0x6f434d831f0992)) (q (w 0x75408686970212 0x1543378003147e 0x25d41b2868a8007 0x17cc34380070006) (w 0x5b403386830c62 0x15433781070212 0x1e03380e08007 0x1560858109040d))))))))) (q (q (q (q (q (q (q (q (w 0x17ce08581090ef9 0x1876001824d0ced 0x1a2e24984f510b5 0x1a9406188e70d0d) (w 0x42c084824d040e 0x1ff2347c0030cee 0x41410181fd0256 0x27411d46a18d2e)) (q (w 0x4ac0f885d50332 0x27634b81050262 0x175420b841f0301 0x7ec27581d906ba) (w 0x1ea204ec6a1013a 0x1fa404e406b80d6 0x103c34984a100d6 0x13dc1e58563090a))) (q (q (w 0x41408480c30d0e 0x15405c810d0d2e 0x70431881bd0cde 0x159c34d80030cee) (w 0xd7204ec68f0a2a 0xcb40c0c4ed0836 0xccc2ea41ef83de 0x60610081810262)) (q (w 0x66420b841f0259 0x7640eb835d0baa 0x1fa40f7818109d6 0x103c34984a100d6) (w 0x13dc1e58563090a 0x18c404e80c30d0e 0x2e40de866f0382 0x159c28a869b00aa)))) (q (q (q (w 0x43434b81050212 0x15634780030cee 0x15602a861d0d49 0x157a035c5cf0655) (w 0x416242809d874e 0x21fa0c0c56b0a09 0x15420f7c509075e 0x1a1a0fdc509075e)) (q (w 0xc33b83630be6 0xc2f986768657 0x1a0a04bc0970667 0x1a1c1e584f71252) (w 0x42410380b90666 0x19dc12686a50216 0xa2c34144178006 0x15f42ae84e306ba))) (q (q (w 0xf2c27b8055082e 0x2e404b83330d0e 0x1a940858109040e 0xc33b832b049a) (w 0x43408489ae80ab 0x158c2718898812f 0xf2c27b810d012e 0x81c05c83330d0e)) (q (w 0x934352810b0212 0x1a4a001c0030cee 0xa5a001c00300aa 0x25e211805585fa) (w 0x1b82084c26d068d 0x126450a410d812e 0xcae06187ee8517 0xcce034859710b9))))) (q (q (q (q (w 0x79a19fc33f1399 0x42c0018673020e 0x41e16483988007 0x2fc17184cd0fb9) (w 0x105e27e867a8217 0x233a20dc56b138d 0x159c34545d5843e 0x106e27a841a8be7)) (q (w 0xafa30ec4f51305 0x15c417942bf89e2 0x18c621c88f685e7 0x23ea28ec5150a39) (w 0x13e448c466f8a2a 0xa3e0ce828e8ce7 0x17da33bc2b512e1 0x136c21445f789ea))) (q (q (w 0x13bc4e54425884a 0x19be2b2866e8853 0x251a33dc43f1461 0x1d432446838592) (w 0xf8c40046878d7e 0xc05588fc8d17 0x1a4e00e897a8d1f 0x99a34bc11f0fed)) (q (w 0x7aa34dc5ed0bb6 0x1840b646a1824a 0x15bc4f046a5828a 0x13cc11085048efb) (w 0xca405e83568f53 0x200622487a88ffb 0x172a403c4f91011 0x172e00181c31246)))) (q (q (q (w 0x13b22d0c74f0b41 0x225e28a889189f2 0x226623b823f0a89 0x38406f80911259) (w 0x2f41aa489b8006 0x15fc1d483271163 0xc13385d70b82 0x173430583b69193)) (q (w 0x239e14e8346919f 0x73c10347bb8f76 0x154c27648ef818a 0x116c4a745538aaa) (w 0x18bc1c9864a8aab 0x23ee250856291ef 0x23f622d87f91129 0xfc41f681a108d5))) (q (q (w 0x1f8a481c4d108d7 0x67c2d249198aca 0x7542a445a58962 0xb3c22f87b48a93) (w 0x248e00183f107de 0x24a628783b30aa1 0x1ed24a3c5e70509 0x25c600183b3076a)) (q (w 0xd1a4bdc569100d 0xb241ea498389ce 0xc41849af87b2 0x222e001888a9063) (w 0x1c0208ec0030239 0xc2bf47018006 0x36001800c8aff 0x16322c1c0030b05)))))) (q (q (q (q (q (w 0xc416458d8006 0x162e001858a905b 0xbc22e1c0030b85 0xc41f42f18006) (w 0x16260018588907f 0x62a2ddc0030b75 0xc4b4418b8006 0x1ed600187b492d3)) (q (w 0x24aa49cc0031271 0xc496492b8006 0x25860018960925b 0x259a476c00311d9) (w 0xc40549678006 0xe00186809017 0x2002340c3050991 0x16dc0a549c78ae2))) (q (q (w 0x173c30249c98b16 0x1cca302c1070b9f 0x272e38e873113e2 0x27862c585b70291) (w 0x1646034857f0b21 0x27c6094858b0b55 0x285641f85b30291 0x18aa48cc4ef1231)) (q (w 0x1d0c00e80130032 0x28fe2c682b29463 0x103a520c2491255 0x20ea521c20709a6) (w 0x2916212883b8222 0x79c0f4802b13e1 0x6340ca824093e3 0x247e0c5891e948f)))) (q (q (q (w 0x20da524c12303cd 0xea42f64a4b843a 0x13f45144a4d875a 0x293e05a83469453) (w 0x294627084e90475 0x1992529c1550855 0x13c14b4a558726 0x295e1b48742809f)) (q (w 0x108a384c4fd0e11 0x178c1424a59885a 0xa544ff4a5b8bda 0x11542288a0693ff) (w 0x30c0a18814940f 0x297e0a1832a94bb 0x1f92530c0a91259 0x274410a47e584fa))) (q (q (w 0x111c50349d18426 0x251e2c68946940f 0x10ac426c84d0435 0x16143764a6389fa) (w 0x108409f815504fa 0x115427d87350846 0x115c29e44fb88a6 0x3141aa4a6588a2)) (q (w 0x299e1d38562818b 0x1c22534c45308ae 0x294a384c45508a6 0x115622a845309fa) (w 0x1da2529ca491429 0x158a4b6c24d12da 0xac0934a6b8786 0x114c22b896c94db))))) (q (q (q (q (w 0x93427b876892db 0xd7c39a496d92da 0x1d0c1b4872494df 0x8440ea822894e3) (w 0xa04063888c94e7 0x29d64be8664911b 0x27b253bc5a9107d 0x112c39249ed88a6)) (q (w 0x1244178862294f3 0x29f602c829894f7 0x232253fc5090a51 0x29a41ec48c9805e) (w 0x222e1c4888a9503 0x1ed2541c11703d9 0xa62542c45f08ba 0x29541ed405380a6))) (q (q (w 0x2bc054880a94ab 0x2a1e01d813a9017 0xfb2544c0bb01b5 0x79a4d6c3f1135a) (w 0x25044764a8b8392 0x183a4a0c97d027e 0x29543a14a8d8b12 0x130c1828a8f863a)) (q (w 0x1c9422884530896 0x24dc44d868a9523 0x25042da4a9381be 0x1bb427c81d514d2) (w 0x2a4c36a89750186 0x38405c89370122 0x1b563a7870b01be 0x250628583890a55)))) (q (q (q (w 0x254436a8067124a 0x11043a783e30d06 0x114c52a83050986 0x1c943b1870b08a2) (w 0x130c1828a808dab 0x1b543ac84f5086e 0x114422983cf0aee 0x1aec39288670a46)) (q (w 0x24aa36ac7631522 0x2444aa870b0b16 0xf8c06f80e1126e 0x51414088c690cf) (w 0x1c9436a8a56828b 0xc1454787248dab 0x1d8c2288453098a 0x25dc33246d58daa))) (q (q (w 0x92c1ec886700ce 0x254438583af10e2 0x1d64220874f07c6 0x114422984c3086e) (w 0x1cd2433c7630e4a 0x1aec433895586c2 0x1d0c39285670ed2 0x1d8c36a87670ae6)) (q (w 0x19160dd864490cf 0x1d8c35d8867063e 0xc8432248678e4a 0x114c43384c50d76) (w 0x2992322c76308a2 0x19143a183db070e 0x114c43384c5060a 0x1b543b3876308a2))))))) (q (q (q (q (q (q (w 0x219e1b087248c8b 0xc141ec83af12a9 0x114c392844b0986 0x1d0c2b3876908a2) (w 0x25563b187670ae6 0x19144aa8a790981 0x114422987630daa 0x220c0b2894e88a3)) (q (w 0x384032858a8c8b 0x1d8e178885c8dab 0x20b2433c8670e69 0xe2442e49558652) (w 0x16324bbc3d507b2 0x14a252ac0bd0182 0x6f435d4a578a1a 0x9f422a46bb88a2))) (q (q (w 0xc9c43f83530eb2 0x115635d84510a1e 0x1c943ac843d0e11 0x27b62b489ec94cb) (w 0x132c0608a15081d 0x29e6243887f0f46 0x1c26384843d0e49 0x11441258a7914c9)) (q (w 0x299610286bb02c6 0x27b43b4824d0dda 0x1d9e3b38451036e 0x29ba4f6c21d0431) (w 0x29923b3c7430ece 0x93428486ed103e 0x13e45354a6588a2 0x29943b4845308ae)))) (q (q (q (w 0x20b2229c7430ece 0x20fc0248329004a 0xd641aa80df01b6 0x1bb406182490fde) (w 0x114438581b708a6 0x115e4b6873488a7 0x1d0a27dc43d09f5 0x114e229873506be)) (q (w 0x1aea3a1c4fb0e49 0x21741ec47098e12 0x103c06081490b72 0x21fc24384cb0f46) (w 0x1c2c22a87090eb2 0x114c10286bb02c6 0x1d0c35d445588a2 0x1d0e0cf84b08e13))) (q (q (w 0x28540a485b910ba 0x1444207840d0092 0x21fc24384cb0a1e 0x1cd427f87090eb2) (w 0x1aec0b1870b08aa 0x11562288453040a 0xfb420680491191 0x1c2c4a783e31106)) (q (w 0x12b42578a070e9e 0x1aec18389af0e6a 0x114c22883d90e4a 0x1c9427d875906c2) (w 0x1aec22a876909f2 0xc1c012896088ab 0x26bc06d80df064e 0xd5402483d507b2))))) (q (q (q (q (w 0x114438587ef06b2 0x1bb422b80c308a6 0x29d4229445588aa 0xda413d445388aa) (w 0x1da427c8a6884f7 0x10420e4455875e 0x1a222bc0c30086 0x58c3858a4d0b2a)) (q (w 0x13ee01284530d76 0xc2c1ed83910cc9 0x70422b84fa8a23 0x1bb406180db01be) (w 0x29c4288845308aa 0x16c2228c86708a2 0xb2425844538b76 0x52a164c4610a4e))) (q (q (w 0x92c2e1445388a6 0x21fc265840e88ab 0xea43da44fb890e 0x19961c789888a23) (w 0x79a0a3c1471119 0x30406e46bb82ca 0xf0c4bd46ed80c2 0x163414083568e13)) (q (w 0x16d4336470b94aa 0x74c26b47258caa 0x231c175849083a7 0x1d3e1bb84d68e6b) (w 0xed41a982eb1125 0x1d9e51e83528eb3 0x157a3b4c3c30ef9 0x1df624983c30ade)))) (q (q (q (w 0x5b20a6c14d02d9 0x7542da48678092 0x23263798775111b 0xeda4b6c40909ad) (w 0xba42c1860b049a 0x1b3c38486dc876f 0x7b2305c6c50db6 0x48c0f6497b823e)) (q (w 0x1b8c384872c9313 0x215642a883e940f 0x109a45fc8bf09f5 0x136410a4a6582ba) (w 0x14ce012853294d3 0x7b24eec43713b9 0x1fc02d41198232 0x124c1f2890880b7))) (q (q (w 0x1c243ab407f885a 0x100a484c6e90e7e 0x1002535c46f0882 0x133c2934a6f8a76) (w 0x15a42b3874494e3 0x11bc54188da94eb 0x68c26d88d294f3 0x110453583fb021e)) (q (w 0x2a0628a889d08de 0x5b2433c04310cd 0x219c1ab8045007e 0xde01b81a4808b) (w 0x69608981110425 0x13d41f2849314b1 0x1b3c2b986d690cf 0x2a0e03c80ea94b3)))))) (q (q (q (q (q (w 0xfea547c4e107f5 0xa40b64a91885a 0x2a4e477858d005e 0xa1223ec47d0275) (w 0xf945484a958286 0x66622881989523 0x18f23fac4510fe9 0x1144402463d88a2)) (q (w 0x1f9e22887e6900b 0x22e23f4c4510fd1 0x114400948b988a2 0x6622880188027) (w 0x25e200ec4510039 0x11444c0497988a2 0x1a4e22886929303 0x20ea522c4511489))) (q (q (w 0x4c316445188a2 0x2a5e06882109077 0x2a66009801d0c4d 0x18a254dc01d0c21) (w 0x2a76009801d0032 0x2a7e47184850abd 0x28ea550c27d06ad 0x6441d4aa3838e)) (q (w 0x11cc1fe483b803a 0x100a552c443025e 0x2a9e221812f08e6 0x2aa6009801d0bfd) (w 0x1fa246ec99911b9 0x24bc519499993b6 0x2aae26781e6925f 0x2a6a505c4331415)))) (q (q (q (w 0x181a54dc0130032 0x2aac2954aad8196 0x2a062b38a80955f 0x1e6a47dc4f511f5) (w 0xfca4ccc5671332 0x4cc5054ab188b6 0x2ad602f80de9567 0x292a55bc5a70251)) (q (w 0x126c2624a4b8266 0x14f429f82d50fd2 0x7a16ac51508ea 0x14fe009801d0032) (w 0xb544cc83c7079a 0x150216ac64f0ace 0xf345184ab98fd2 0x645544abb878e))) (q (q (w 0x2a6600c8a989553 0x23ba514c1d51451 0x10f43704abd8296 0x2b060a98a96957f) (w 0x2b0e06580d10c55 0x2afe32d8abf0cc5 0x2b162b9831707bd 0x26ec221846f151d)) (q (w 0x2b1e2d985ec951f 0x2b2606880cb0e25 0x10ec04bc097084d 0x2b3644484229597) (w 0x1ed2567c0c10b15 0x4bc4254ad18336 0x2b4e24b84229097 0x2b1256ac0c301b5))))) (q (q (q (q (w 0xb5c1ef43c18782 0x15a41e186fd0a7a 0x12742624ac58a2a 0x2b663f4853b15af) (w 0x26ea56dc3c70d31 0x110c1fe4add8ae6 0x137c4044adf88de 0xb642414ae183fe)) (q (w 0x20b45264ae387fa 0x2b9e099818495cb 0x1efe27785650f7d 0x80c0eb812b0331) (w 0x9fc1ac4ae983fa 0x158a576c3ad15d7 0x9ac2014aef8946 0xf3456d4af188e2))) (q (q (w 0x2bce242842495b7 0xaca575c3b515d5 0x5545654af594aa 0x2bde26d83fe9597) (w 0x104257cc1550421 0x3443084afb8082 0x2a342344afd8196 0x2b2e2798aca951b)) (q (w 0x2bfe02e827d0551 0x2932580c1230f69 0x2c164978b038b66 0x2c1e087811102f9) (w 0x554370829f0305 0xa0413f8a3e9613 0x2bce13e8af2947f 0x4a2453c447114d)))) (q (q (q (w 0x162c22a4a7794ee 0x2c3614b842a9617 0x216a587c2490b85 0x662588c4f50942) (w 0x86c27481db15a6 0x9c0f64b1389fa 0x304140887a962b 0xf1c1e68a98962f)) (q (w 0x43c56f869c9633 0xd5405c88be9637 0x156c1808808917f 0x1540af4b1d8a2a) (w 0x46608c811c80ab 0x131a0afc3150551 0x11f41ff4315892a 0x4e41ff447d87f6))) (q (q (w 0x1284211427184e2 0x2c8623786e8963f 0x1e2a566cacd084d 0x3ee07e80fb077a) (w 0x7400980190c19 0x6642288b1e877b 0x9ac3ff4b1f89ea 0xc5618983148fff)) (q (w 0x26d24f1c49513c5 0x6b42604b238936 0x2c9656d88068983 0x2bca259c4b31369) (w 0xec40cc4af3827e 0x216a593c4e10a32 0xe9c4034b29894a 0xf1c1e6898e9657)))))))) (q (q (q (q (q (q (q (w 0x2aec4034b2d900e 0xf1c1e683bc965f 0x2cce1e38aa89663 0x162a59ac06101bd) (w 0xf1c54e4b37817a 0x2cee0e487b49673 0x86a594cb1d1651 0x68c2004b3d82b6)) (q (w 0x105e2508416967f 0x2c3259ec4fd1679 0x2160438085035e 0x28a203ec03900f9) (w 0x11045784a29843a 0xefe2b483be95e3 0x2c6a3b4c1010ed1 0x13f41d84b0d822a))) (q (q (w 0x278e21b89e28763 0x251a4b3c19f12cd 0x88457c494784ae 0x2ba64c58ae89637) (w 0x2cba259c4b90965 0x95c52d4b2f8e12 0x2c2621e8b0894b7 0x21251fc257147d)) (q (w 0x139453440858356 0x2af60028abc94d3 0x273a1dbc257076d 0x4443f44b41910e) (w 0x2d1614482a89687 0x86a56fc13315bd 0x150a5a3c4d909ca 0x11043cf4b4989c2)))) (q (q (q (w 0x2d2e1e189988f3f 0x2d361e6849f1199 0xc5211dc0e70475 0x1341544315886e) (w 0x37c02e82a8969f 0x1fa43378b3096a3 0x13bc28a891b11ba 0x2bba442c8850aca)) (q (w 0x127c2b64aef879a 0x37a2b6c3e5085e 0x6dc1784b5388ae 0x2ba63f48ae896ab) (w 0x8525abc4d915a5 0xe125acc4db09d2 0x13a410d4b5b81ce 0xd5413e80b9084e))) (q (q (w 0x2d761d784fd0fba 0x6625afc0d10c31 0x22aa475c7e911d6 0x44408a86a70926) (w 0x18c40278a449157 0x98a318c195092e 0x291600c801d0026 0x27c25b0c4e10a81)) (q (w 0x25ec3a94b638312 0x2d961b686d90d7e 0x1b2c358897b0e41 0x154405f87e096cf) (w 0x2da61b5871e8fc3 0x2d945b34b6b8e52 0x2d9e0e581ea96cb 0x36a5b6c0bd01b5))))) (q (q (q (q (w 0x4940014b6f8182 0xd4a5b8c98903da 0x17942f48a3d06ea 0x2dce0608354947b) (w 0x2dd62f48a3d06ea 0x19ea5bbc3690e8d 0x1c9a19fc46f067e 0xdb419f8b79837a)) (q (w 0x2dae1b68b6a867f 0x1daa19fc33f16c9 0xfec2378b7b837a 0x1ca41f2843104da) (w 0x2aa219fcb65067e 0x1afa5b2c39d0746 0xcfe19f8b7d9036 0x131a02dc06d00b5))) (q (q (w 0x2cac3b7406d892e 0x2e060b581ec96ff 0x1f0c31e4b8381c2 0x36c31b80b9063e) (w 0x2e0c36b8437000e 0x2e160de8b830d96 0x2e165c28b830d89 0x21c41ea8b2b0d85)) (q (w 0x145437c87849657 0x15040d4853c8df3 0x18f4595838714d2 0x2e1435580db0172) (w 0x2cae19f85010452 0x1b725c2c49f0ac5 0x159c0f486c71616 0x2e1c0f4880e970f)))) (q (q (q (w 0x66c27e8215038a 0x1943768b2b0c7a 0x36c05c80bd01c2 0x203e19f85010452) (w 0x36c05c887303d1 0x1404114880f0d52 0xf6219fc4fd067e 0x2e04355480f8216)) (q (w 0xcfe19f80e10d8a 0x16e0ae828d00b5 0x251a439c1c50435 0xbac3da4b2b85d6) (w 0xd541ac87a3064e 0xbae1d7824b135e 0x1d2c5c0c3690e59 0x15cc2b3874a970f))) (q (q (w 0x2e2e1b486b09713 0x2e0e19f8b830d6a 0x1b3c5c6c3690d95 0x19b219fc33f1706) (w 0x251a5c1c65f0e12 0xda432d4b8f85d2 0x1f4a5c9c65f1723 0x10025cac3e50862)) (q (w 0x1ea25cbc47b04e6 0x21cc0f447a98876 0x36c05c815509fa 0x2b2c02b86e090e7) (w 0x21cc19f4acb8876 0x252e1ce894a90e7 0x7145ccc8330435 0x20cc2da4b9b83d2)))))) (q (q (q (q (q (w 0x2dae5b58746973b 0x7b23cac8730f29 0x204c3784b9f824a 0xc743e147958f2a) (w 0x22225d0c1551626 0x139421186e1167a 0x55427e854116c2 0x55427e810c9747)) (q (w 0xe741d1853e821b 0x197c438866c974b 0x268c0704ba7870e 0x5540f681171347) (w 0x1f0c4198b129753 0x1b741d783d9060a 0x5545d486750d9e 0xf1c41d47c38be6))) (q (q (w 0x6dc22a4bab879a 0x26bc1838b75175b 0xebc5d7c87107b2 0x2e725d9c4051763) (w 0xe8c37c819903b6 0x2c441e683c71076 0x1b5c5d986dd100e 0x2ea436386750d9e)) (q (w 0x1f823e1c7c302aa 0x26bc5ae84cd064e 0x1b1c36786dd075e 0x101425485671752) (w 0x45c0bf47e182aa 0x16d40aa81c503d6 0x38405c805d02aa 0xa341b74b9d81b6)))) (q (q (q (w 0x70431b812d0c5a 0x76c0ee86e1163e 0x554280834909d2 0x1faa096c6d70cea) (w 0x16d25dac3e5026a 0x15ec5ce8833025a 0x1f0c0aa85010fc2 0x2132096c33f0f2a)) (q (w 0x154424284250efe 0x13f41d78b5d099a 0xa432c83f08f2b 0x2e8436547c3804e) (w 0x1f8641985730cea 0x268c0ed81a30331 0x13f45d18a471732 0x1c241d0867502aa))) (q (q (w 0x6bc1ee80fa8347 0x13a43bf86e11112 0x68c5cc870902aa 0x55427e87e11066) (w 0x3ee096833f1752 0x4b6280834906dd 0x2b3a0d1c2930031 0x6be35080db017a)) (q (w 0xcfc21e88730d95 0x10f437140fb81f6 0x1a8601483f087bb 0x20223f0c3690dc5) (w 0x213627a85690786 0xebc5d683071479 0x2dc43d086e890e7 0x26bc37188730dde))))) (q (q (q (q (w 0x101443883af07b2 0x1e8606d80c10dbe 0x1ba40e087c30b21 0xe123e1c6ef0dbe) (w 0x2a6419880e3073a 0x1ffc4f286271632 0x2ed458f86e3114e 0x58c3e183e51096)) (q (w 0x145406080bd0cf2 0x3843d086f50be6 0xf743f086e701b6 0x3ee19f80fb0d8a) (w 0x7a219fc1db0435 0x13a447c43dd8392 0x1e8c13e84850856 0x3ea3d0c4fd06b2))) (q (q (w 0x2bcc3d140fb95aa 0x7b23e1c8110fde 0x30c3e14811833a 0xdb438f47c3875e) (w 0x229e0568b9090e7 0x239c37049a381f6 0xc9455086e091cf 0x2b44d1865e95e7)) (q (w 0x47c35749a381f6 0x6400e825c8d5f 0x2d7613c82730586 0x260400e8261068d) (w 0x260616180190026 0xebc3338657175d 0x5543ca4b99880a 0x2e6421c8655173b)))) (q (q (q (w 0x2e664d180fb015a 0x6cc4958acf05d5 0x2e6432886570496 0x3ec05480af015a) (w 0x10e45ce49a39346 0x2e6613c825c959f 0x9bc1a3898315e5 0x2e76021894695e7)) (q (w 0xd525d0c0ad0cb5 0x268c5c64ba3864a 0x1e8c0308b2a9753 0x1b5a3d1c0df06b2) (w 0x14f2595c6c71766 0xe1c31e8a6908ee 0x1aa43d188710172 0x2ac5958acf0452))) (q (q (w 0x3ec2028653014e 0x2ea436783af0d8a 0x30459a44779346 0x151c5c6857a9657) (w 0x115259ac4771346 0x30431e868f0336 0x8a435487a30172 0x101405380ab159e)) (q (w 0xebc36286c701f6 0x11dc59a84a914b2 0x9344d186531346 0x18f61b68ba088ef) (w 0x24aa4d1c0fb08ee 0x1e4c23b4a598496 0x1c2435344779346 0x268e5c186548e13))))))) (q (q (q (q (q (q (w 0x16d427484eb11cd 0x19b2473c155087a 0x2b3e07d80ad08ee 0x260c1928aa1157d) (w 0x34400f826f068e 0x101447380b90196 0x6f43284aa18cb6 0x272255fc0ad0cce)) (q (w 0x71c06f820708ae 0x58c55086550186 0x2bc0528405157e 0x2a8605686570152) (w 0x2cd624f83cd0ac5 0x2a841ce83a30a7e 0x14fe27a8515015a 0x2e72550c0810361))) (q (q (w 0x2e0e1aa8357075a 0x1b7c35584570b21 0x2ea61348346973b 0x14fe07d853f159d) (w 0x2b423b85f30cd9 0x246229fc53f01f6 0x2bcc3164919879a 0x239c05c80cb01a2)) (q (w 0x121450e443d887a 0x2b3e0de86a891cf 0x3ec05286cb087a 0x11dc36e85f30dae) (w 0xf3450e443d8a7e 0xe8c41d849f15e7 0x1b7428a843d073a 0x2e1221ec4770a7e)))) (q (q (q (w 0x2e0c06f4b8589ea 0x1b2c1348347064a 0x9bc072862c975f 0xcbc1a383850f82) (w 0x2ebc5d58b851076 0x21343678515080a 0x89456786cb0186 0x3ec05580a7014a)) (q (w 0x10f436284770dba 0x20ea072c53f0dae 0x3941ce83a3166a 0x11dc36e84f50a2a) (w 0x1b742f986530a7e 0x14fc3c9853f08ee 0x3ee193835481cb 0x18d2062c3290189))) (q (q (w 0xd1a21ec1bd0382 0x116435744778662 0x14f64dd853d0e7e 0x25ec2e280a50e1d) (w 0x1abe17889108c6b 0x1c3e0f681cb1259 0xd4a3e0c0ad15a9 0x30408c491189a2)) (q (w 0xc642624119815a 0x46406d4acf8c9a 0x1f0454c4119815a 0x12445498622966b) (w 0xc94268820e970b 0x2eae15084c6841f 0x177c2af895707ad 0x51c4718a93090a))))) (q (q (q (q (w 0x50c4a7812107da 0xf5e1f182050dbe 0x2eaa1a2c3450801 0x2a4e1a3836f0896) (w 0xb0c5d5c32f09d9 0x13b25d7c113022a 0x640cc82610462 0xf9c161801d0026)) (q (w 0x1e3c2f989ef078e 0x1504277891b0a2a 0x265c28a8a230df2 0x168421f847c9767) (w 0x98c27681c50fa2 0x64554826104ba 0x27bc161801d0026 0xe744cb84ef0a2a))) (q (q (w 0x126448c447d9766 0x11f44008b349233 0x2ecc1ce8919174a 0x145c5ae447d932e) (w 0x2212400c9bb151e 0x2da442c36d0d0a 0x138c29e4a8f803a 0x1c144db453d8c6a)) (q (w 0x18d43e884e309a6 0x2a3a31ac11f0742 0x29e2382c9810026 0x131253cc347014a) (w 0x2a1c1a34a8f8602 0x265c5974a878802 0x2cd61dd8558965f 0xdbc15082a3098d)))) (q (q (q (w 0x30c06d80a5068e 0x126c4da86e70692 0xa8426e891a8543 0x1312150c68d0fd2) (w 0x14ec518871f0626 0x1fa424d82a1073a 0x216a150c9970d1a 0x12644da8227027a)) (q (w 0xa843cd839d1462 0xf344ed413d932e 0x131418c86428543 0x2c8c47542a38376) (w 0xd1c4798ae08633 0xda44c0832f0776 0x289c4cb83a10c06 0x246e1d08b4a91e7))) (q (q (w 0x2e04113885911e5 0xc62479c2050186 0x226427c83bf175e 0xc664cb85150742) (w 0xe8418c86791695 0x2cf43b0431991e6 0xc645c043bf8172 0x71c43e81e88633)) (q (w 0x2b8659786e70d9e 0x2a4c19282830f01 0x30c1a480db014a 0x23ac24d89b50dce) (w 0x1e0634686f915c2 0x2b4549cad50dcd 0x1562570c6cf165e 0x253c263874105ee)))))) (q (q (q (q (q (w 0x1164100811702f2 0x2ba44bc87a703ae 0x36c05282a10fd2 0x26d437380c30a2a) (w 0x28c20bcc4990d1a 0x662150c39d0746 0x138428c884b142e 0x66250bc44308de)) (q (w 0xeec506823313b6 0x8cc50643bb865e 0x8ce41d8241065e 0x71c1dd8a091301) (w 0x265c3d586f90466 0x115c2c542338742 0x1eaa120c0a9015e 0x1c141d086f90776))) (q (q (w 0xeee39683a1132e 0x1c161b4891b0e59 0x37c12482410b85 0x71c0618a4901b6) (w 0xda4301872c8483 0x200650b88009237 0x20222c2c1430b09 0xd1c26e83250506)) (q (w 0xa0e06187cb014a 0xd1a4c0c3690e4d 0x87445c4a099746 0x291c252855e941b) (w 0x2c8e58888ea942f 0x1ecc33d84e11409 0x10fc23789bb05e6 0x19ee161826085e7)))) (q (q (q (w 0x23aa502ca471651 0x4f43674b4b9132 0xb3c38787d0827b 0x47c0a2868b129e) (w 0x2e8e1e385a08d17 0x1f4435c4bb3879a 0x2ecc2ac4bb78be6 0x14540e38bb70e9a)) (q (w 0x1142c5474d932e 0x7240e5802d1256 0x1f442e281ed09aa 0xf3459c4bb3823e) (w 0xe744f78a9c9673 0x1a543698b391332 0xf1c4cc4695932e 0x27bc2d0839d153b))) (q (q (w 0x2c642af4b398da2 0x76c11d4bb7936a 0x25e43f483bd0dc6 0x14545db849b0932) (w 0x71c3e886c28477 0x24dc26a8a5292f3 0x2eee1c883da9773 0x2ef647285e91255)) (q (w 0x16325dfc3d90216 0x2f06159892500c6 0x2b40708b6d16de 0xebc1ec89af11ca) (w 0x24449685c496df 0x2941078355008a 0x26bc1ea838712f6 0x27bc5b24091823e))))) (q (q (q (q (w 0xfb4132828292f7 0x1a5c4bd878508b2 0x25e64bc874d07c6 0x265c40389ef1665) (w 0x19525e1c6c30d56 0x19b41e6866d100e 0x27a45d94bc5974a 0x2a724bcc9791786)) (q (w 0x265c4f78aa916ca 0x27a633886c30d52 0x238c4ac8b8507d9 0x1a541f181450286) (w 0x11644eb84a90be6 0x1a3c06d49598f0a 0x29040618525153b 0x275c4ac866d170b))) (q (q (w 0x2a7c34a495993d2 0xf5428a83a70ab2 0x17a45204559870e 0x9f4466864d061a) (w 0x50c47188c7090a 0xea41d382e113ae 0x2a7e18a8760919b 0x24041ea83db119a)) (q (w 0xe1c1ce83a30ab2 0x25422acc9e912b2 0x12145db48cd87c6 0x1a544a781651106) (w 0x265c3c284590be6 0x201c4f78a9882cb 0xe1c1ce83d5074e 0xd620b2c99702ca)))) (q (q (q (w 0xb9c1718791077e 0x1a560dd8924877f 0xf544d7838b077e 0x1b21dfc71907b2) (w 0xc7c3228761086e 0x12440dd89210c9a 0x1c6425485cd0c36 0x1d8421b83b09243)) (q (w 0xb2c1f683e107c6 0x24841c883db058e 0x12a41df83ad0752 0xb1c16583ec877f) (w 0x2a7c490c3e30d2a 0xf6c48083ad0752 0xe1c1ce83a307aa 0x75433683bf1696))) (q (q (w 0x1c6435386f50dba 0x25e42ac8bc302ca 0x59609684a90a46 0xf8c4a789511601) (w 0x23944b380e50d72 0x78c12589e70a46 0xefe1d789af0952 0x2dc44b381e5129d)) (q (w 0x2441df865083cb 0x6d43da4091875e 0x26bc0858925077f 0x19442acc8e507b2) (w 0xebc12589e70952 0x135c0d9893892b3 0x2cf433180bd07c6 0x19543278b4b03aa)))))))))) (q (q (q (q (w 0x143c1aa80b90ca6 0x42c5de8605064e 0xf641ea89af070e 0xebc12589e70a46) (w 0x594126809112b2 0x1adc38181188123 0x59604886610122 0x1a444f78ba31331)) (q (w 0x265c0b28b388a1f 0x15620b2c0910d22 0x1c0c2acc3af0496 0x5943ab84a90cc2) (w 0x2cbc37340918122 0x140409e868b0e9a 0x4f6048873f0d6a 0x5963478b6d0da9))) (q (q (w 0x40a280c10f45 0x92c4958165000a 0x153c4c98700800b 0xed40b2c3e30496) (w 0x293a345c0050766 0x2b0c27386d584de 0x1d0421b8b3d0762 0x93437381d50d16)) (q (w 0x14f43678b4b0cbe 0x1ad434686ff025a 0x24409e874b0e7e 0xc540b287408a7b) (w 0x197c17080050766 0x1bfc096853d0542 0x4f43a5873f0d6a 0xc1426240918122)))) (q (q (q (w 0x1544242813d87b2 0x9b43968165875e 0x138c2378a2314f2 0xd1a18ac9bb0a0e) (w 0x2b3a29ec8db03f2 0x14f45ae849d0376 0x1e5c36e86a71696 0x11bc1f484a90a46)) (q (w 0x26ec28b84e31446 0x141c18a81650f66 0x1b0a0b2c46f1376 0x464336431592f6) (w 0x11041de84990e32 0xf6c18284c50992 0xe8c1ce846f062a 0xe1c4388165070e))) (q (q (w 0x1264507431582ca 0x1d3623786dd1076 0x1fa424d809d0279 0x27623789010586) (w 0x127424c86a70fd1 0x4f441584c4827b 0xe1c237874d013a 0x59418a83a3073a)) (q (w 0x12fc220872c813b 0x66424e83db060a 0x240436e8345026e 0x1e9c27084e50d4e) (w 0x11bc04e889d12e6 0x5941d1839d070e 0x5941c38871062a 0x9d8122))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2435208932700509487108),(2,38387121438453563784503325),(3,2751627281),(6,1805979735667294212),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(27,98967322140813),(34,391858250309730311),(39,963883583378350217),(41,1035941177416278159),(42,40878608940755437874414784485063458950),(45,8523301086194295775367),(53,27204004155151489599815698),(54,9445818460808339390639),(62,13221855373),(63,1148550411634647238),(66,74357461319992925010387087),(72,633901773564562913443273711703),(75,609136625549358436973267959942),(78,633901773564544868255284338775),(81,968371786755506323),(88,981902380337037398),(95,69827176439887),(98,51682885427219),(100,68727664844845),(102,37782953708079925550268453),(108,68726725320772),(114,139103724535895),(118,81001424457387480145149968),(125,51683154124822),(130,140754602025055),(131,12839492372788973019164),(132,1031445275041407124),(133,572010484829134927),(134,574474002033391393988452622470),(140,391849455022055453),(142,2435208932701918887942),(147,10773132750418941878276),(148,10773348923201055662084),(150,123158725075031),(157,810742502202318980),(162,463926292795170823),(163,56630687752199),(164,1324087979945549830),(165,1324114368224616454),(166,88859811120683203371794438),(175,70125335395027397794472072),(176,1035923583082487942),(185,1040432681274720431),(188,348491518001453015310236243121530641055831),(192,9408961009155191931064),(195,100617462030469),(197,26911129644),(201,77380144857964064479436973),(204,102266259734690),(209,1040451374381850759),(210,135252279746723),(215,122407465870133548290555924),(233,990388907281733631615105925138),(240,837769598330101906),(242,20605305819587981291032466211022987270),(247,4686036006804967399511),(253,572025879535558743),(263,990873288660639780),(264,101167352037526),(268,1107986675685302422),(281,348491518001453016519826258129851776254007),(283,1108009767241474203),(284,83018967040070),(285,5192928284428313512583805481009206),(288,454911395549863989),(289,16912982196),(291,131956428505129),(295,108312969494662),(297,80273342496835),(302,887298196832829572),(303,896305396087570564),(304,950348591616016516),(305,124804368744580),(307,178125984538628),(312,8560320698774204096645),(317,1026944423790420100),(321,633902378470158534331272192053),(322,1468229558850871302),(325,9445881516150992003273),(327,8389435437),(328,74357129229057803783684231),(331,963883583378350214),(332,1035941177416278150),(333,1035945575865442438),(336,1139533865859792992),(337,633898146676459633913128288297),(343,8412530531066719535204),(345,1837518131225526338),(347,923326993851793540),(349,932334193106534532),(351,9187550532977523703905),(352,986377388634980484),(353,119860593524899),(356,563017031214809165),(362,9408979020803512639516),(373,4685909891719266402326),(374,38387453479846891496267846),(376,27448000556),(377,77380587629366377950445736),(396,42540427928838137484448189386079584343),(405,51682885427238),(409,18777313057047181171163413843917455364),(414,72544293883936524698296489),(415,1107988324952621206),(449,75868175800576053846638739),(472,8892375605650314944687),(475,237713202851742579302571491332),(476,14429896758),(477,42540427911503047814773095603662766206),(478,119860593524936),(479,3320765255824525705233),(480,9335137992517053178016),(491,42540468146992421161056351194066640937),(494,3959857172),(499,15436906723),(522,991299),(523,9408884439714383716527),(524,9371909852130196578344),(525,1148554810352263352),(526,391851654179504150),(530,1071984270166769830),(532,1148554810352246968),(542,11275468913),(551,9150634525732254580777),(552,1040433780048076967),(553,3763397024007076503558),(554,27113021484),(555,47832446869511),(565,110016824881920225047052356),(571,120959433605267),(574,633902378470289163465718947893),(576,1080994217999302828),(577,1135039063399170220),(594,1080995317645164718),(595,1144046262788145326),(601,9408979020804653916343),(608,9445818463007429484711),(637,572019281996005414),(647,5192928284428313620681193197838436),(648,240189082819664412155597766700),(649,14905536733288342437946),(654,1148555906038276244),(656,1144052860663316666),(658,3691323399),(665,22542538678277),(670,5192923327529778987905855465693365),(671,1139537711398051893),(676,846777347407683732),(681,9482775003198496850098),(682,563012082741321764),(684,4685977451212644565021),(687,140754603065566),(688,125355601207437),(694,1148554809681158351),(700,1126035161940942995),(703,1751936540138848260),(704,47834259308599),(705,1769950938648330244),(706,463918595073040425),(707,16711745622),(708,26105823276),(709,1823994134176776196),(710,1842008532686258180),(711,7748447747163028619411),(712,19948751844240868136501252),(714,3252489),(715,3350793),(718,3318029),(719,3350797),(720,1026940575633997924),(721,1031424932129874068),(722,2515298598550835422096582739853378),(724,3252517),(726,3350821),(727,3186983),(729,3252519),(730,1148518522240155798),(732,3350823),(733,26374258732),(734,14646976032994075500562),(735,2039894),(736,1751949738305486914),(737,27112456236),(738,55529901039657),(741,277316099847803226068650868740),(742,1769964136814968898),(743,1571805753210667074),(745,3350847),(746,136901480063111),(748,11953976604054318776324),(749,3252549),(750,8389361709),(752,77078245480485820719317014),(753,3252551),(754,3318087),(756,1824007332343414850),(757,15053110685878018850874),(758,1783474935697080386),(759,9076766459352336187558),(760,3219821),(761,140204713058535),(763,77078319285482021289984222),(765,3318109),(767,756685010740740136),(769,1153061708514468047),(770,307037240588859116026885324828),(771,1026900988382969956),(773,6641395388264651079732),(774,109960961769604),(776,1134987379439861884),(780,1143994578694602878),(782,9408961006405741690977),(783,1080944183911415920),(786,963850593599782998),(787,819735405523927094),(788,1035908187637710950),(789,1008886589873487968),(790,810728206269186100),(792,40047699464041621140919992578110488745),(793,657604719426961424),(794,9335137992509065961513),(797,1044961022799282325),(798,16710541333),(802,495455339551694889),(812,54429382639636),(818,68725986926609),(823,1148557009912176828),(825,1148557009375445175),(827,138553499295951),(829,65894242622850078675615876),(830,486444288650321940),(831,631423777164628849821932601414),(832,1153054011597586513),(833,68726255394893),(835,9150490359409638965264),(837,38387195256955056014303261),(839,1823994134915096582),(841,981897982156251301),(842,33853243727977340482371625),(843,55529028624425),(844,1117012568181407864),(845,3320765255824727097348),(848,454917440850173957),(850,56627600588807),(855,4132570628149905670188),(861,29140413915175),(868,8560329705973257527462),(874,990907380232790149),(879,1491011),(880,8560329705973257527465),(886,47831507435527),(892,1153061709319733421),(894,77380587633869427754893516),(896,30528992912474685579935780),(898,9335137992514435563646),(900,1139534413065117822),(901,123616465476733269268643844),(903,2804215876718621392902),(905,1116972980930379896),(907,846777897163571333),(909,563009333827960868),(914,6567788570250572120092),(922,110621361578709332366499878),(929,62129789599789),(935,441403896880578610),(940,572025877991931983),(945,34155733477832074952392748),(946,62128917282893),(947,98531217857769513719308294),(948,1148550411231920273),(955,463924093772251215),(956,69823140833611887920095368),(957,463909248217432086),(958,140203907670241),(959,1071984270166614182),(960,42540468506038861280438029387993710679),(961,51682885394454),(962,1153061709319864540),(963,3557179421),(964,5570469917),(965,119859049816219),(966,1148557009912430812),(967,140204713124062),(968,60480052568134),(969,16711581748),(970,70126220757660545743331415),(972,1148553160883421371),(973,1148557009375428796),(974,1148519072331612310),(975,9335137994716479037636),(976,571983915489803958286568579094),(978,69825498636368),(979,1153061709319864508),(980,1153058409308151977),(981,1148557008301686972),(982,1112492474403037332),(983,30240126828564),(984,1432205160952012851),(985,9445872508951536042172),(986,3320765255824525705260),(987,9408924976506190790818),(988,103366442524819),(989,66498668616648501276983430),(990,828762948495548566),(991,9408979025202364457129),(992,47832447229981),(993,8560329651540653170743),(994,7932928714643804045462),(995,68727664812061),(996,122609976541310),(997,3691421716),(998,1135045109840847052),(999,8523849820),(1000,55528894382121),(1001,1044961022799585444),(1002,9076816018191502762162),(1003,1108009767845454002),(1004,9999654948),(1005,8389361715),(1006,572010484829143110),(1007,1652870546503336002),(1008,15100985398),(1009,9445881522749001547998),(1010,8560194581487600410695),(1011,76171182117838041390874820),(1012,1139514621721690274),(1013,1044961022799282309),(1014,15905824890),(1015,423386197419933718),(1016,68725986951197),(1017,91812912316438),(1018,76171182117838041390874757),(1019,3691421732),(1020,67627213692964),(1021,828762948898160788),(1022,5839044627),(1023,9335097462319832735945),(1024,633901773933556344464889684130),(1025,9224412492627606724791),(1026,8523224525002107052182),(1027,1153061709319749815),(1028,1153061709319946462),(1029,255035597508882017680829546517),(1030,1148555905367113890),(1031,572010485298946127),(1032,3557138452),(1033,16711598134),(1034,30240126844950),(1035,68725986730013),(1036,16711598207),(1037,16711483432),(1038,16711483505),(1039,68727664943149),(1040,1237000),(1041,810716658913746996),(1042,3557007368),(1043,17047691390),(1044,13423263871),(1046,1787965337157812228),(1047,2751643665),(1048,38387896282777701094899756),(1049,1237012),(1050,563017029805252677),(1051,846777897297813668),(1052,819723858168168501),(1054,130300517498972),(1055,26575585324),(1056,9297974246605583335548),(1057,1122324),(1058,828761849185280148),(1059,1121499673590669476),(1060,136901480063126),(1061,9335097462319832473769),(1062,140204712976609),(1063,1148555360443678939),(1064,140204243271899),(1065,14966071388),(1066,3763397029504903077894),(1067,1126003273486491802),(1068,1220630),(1069,1153061709319946478),(1070,15053052124237241393218),(1071,563017031214735452),(1072,14831853662),(1073,3556835333),(1074,121504558489687),(1075,1148550411634647206),(1076,1135007168165494837),(1077,14831853648),(1078,3557007382),(1079,572010484829044787),(1080,69825498677335),(1081,16711942240),(1082,100065222729782),(1083,60480052420678),(1084,1153058409375260853),(1085,495452589698629654),(1086,123151745196053),(1087,572024230469492830),(1088,1121523316177813670),(1089,60480052568102),(1090,1148557009912471733),(1091,9076694401758298259591),(1092,1144046262788087982),(1093,21104030009139818081447655068085469228),(1094,1148518522441482390),(1095,70126147164369276082561146),(1096,9408965501757622247602),(1097,69827377872990),(1098,68727664943205),(1099,9408979012556504359090),(1100,9445872508950931742893),(1101,41786072432646),(1102,9445872513900143747260),(1103,9076843046387410083975),(1104,572025879736934494),(1105,1153061708850118883),(1106,1022420481855627428),(1107,15099928597),(1108,1022418282630906004),(1109,1085495069048594558),(1110,69827377856604),(1111,277331515718263861816842534956),(1112,51682885648403),(1113,138551150108844),(1114,8449437547608159715461),(1115,9076874545743393079471),(1116,633902378470018916152197423266),(1117,1130504673822154902),(1118,1040432681274744982),(1119,455617247499249268558897274962),(1120,1148555360443547759),(1121,131951059927081),(1122,16107307049),(1123,56631627399206),(1124,76169005104756330836492342),(1125,1148519072331636886),(1126,56631627620431),(1127,38084705520614419095715906),(1128,8892375604550803497161),(1129,77380661402831873436385442),(1130,1153061708849987707),(1131,77380661380308377741394082),(1132,1130533264211607716),(1134,633902378359595188227398795426),(1135,508967237811044429),(1136,1946222597),(1137,495452590638030889),(1138,69825498669085),(1139,1148555358832615535),(1140,1153061709319749847),(1141,77380587498728999716487330),(1142,19949194611137382822494212),(1143,47832447107091),(1144,1761308),(1145,348491185593042022272599567450763954937911),(1146,17047412862),(1147,1134986277444886544),(1148,1040432681274720422),(1149,1148555359436914863),(1150,68727060865060),(1151,572019281996062790),(1152,1144034165945630846),(1153,110016824881920224040419396),(1154,508966137896763471),(1155,2751782934),(1156,9335079391288017813558),(1157,69827377897573),(1158,72846340826363998915141768),(1159,8389361723),(1160,54432134520902),(1161,9408843900169905340502),(1162,1220616),(1163,9150431836806961201300),(1164,1148557009912471759),(1165,1153054010859184254),(1166,68726255485005),(1167,69273125306412),(1168,277329702366427929669901238313),(1169,279804977871408416812782010404),(1170,33853243727977340482371600),(1171,72539681652918763341316112),(1172,69826371084375),(1173,27112456233),(1174,342311506240749574),(1175,88859848212345678522023959),(1176,1148553160883462366),(1177,4630847493),(1178,56631627382820),(1179,56631627014151),(1180,243222970603241490),(1181,1139542110049312935),(1182,1148557009375445207),(1183,9298127387684947132540),(1184,8389402715),(1185,68726255484973),(1186,9408924974859943542985),(1187,3763487110841554223108),(1188,14942367147398458343440),(1189,1139547059999326328),(1190,563017029805285453),(1191,59380540940324),(1192,56631426293839),(1193,55531578957860),(1194,14647106653327127003140),(1195,178126320082948),(1197,9445881516150992199888),(1198,59380540940356),(1199,16107888752),(1200,2515249074903823189015102490722308),(1201,118209782366374),(1202,936831745352892552),(1204,4685878361574743752748),(1205,120960709066900),(1206,4501469469831491633191),(1207,9150670547930928717944),(1208,38386900045993434564476972),(1210,1026920227353051177),(1211,15053106176229332729922),(1214,68725987065885),(1215,819723858168496182),(1216,16107970672),(1217,124809335308436),(1218,633902378211985201893505482950),(1219,1148557009912430780),(1220,55528894341140),(1221,103366442524835),(1222,99515802632220),(1223,1080983771162443888),(1224,1144052860663341242),(1226,4685981960860659916841),(1227,1153061709319905485),(1228,77078356138423477673042082),(1229,8412548563055132721192),(1230,1067478469435760772),(1231,109959552180317),(1232,1468220762757849127),(1233,1139479981400178716),(1234,56631426162767),(1235,98414478770258),(1236,9076626847213796319401),(1237,15905824860),(1238,88255311515560969450618884),(1239,6510329933),(1240,101167352037399),(1241,1035950524204638342),(1242,1153061709319880887),(1243,9335178533710866424028),(1244,122601385640006),(1245,9445872513900143747292),(1246,896317493198635143),(1247,131404995559591),(1248,62128917282833),(1249,120960977502356),(1250,1153061709118619743),(1251,1139547611097129129),(1252,30830043550556200395390980),(1253,8560253110688288637014),(1254,1121526065091354820),(1255,9187519006128649724039),(1256,74357424237336549335089320),(1257,1121527164602982497),(1258,68725987041367),(1259,5839020087),(1260,9224480049372071608498),(1261,1153061708514443439),(1262,9408924972109151125670),(1263,69827377520690),(1264,19949268452166768793796612),(1265,9076883578784056991945),(1266,9408884439714182586569),(1267,69825498636355),(1269,1067452079008948356),(1270,1107986125795172502),(1271,140754603090127),(1272,247607957088679772347728805894),(1273,1062977070777835684),(1274,3691421725),(1275,123153825849411),(1276,8892393620598915989679),(1277,131398552535110),(1278,1080994217999245484),(1279,9076838537839242788999),(1280,71637304344289428509073540),(1281,6308945987),(1282,633902378470275652120437301428),(1283,1139534414205665334),(1284,8117450179329336729622),(1285,1040457421158686884),(1286,633902378470018915602307293346),(1288,69826572509251),(1289,1135039063399170237),(1290,2140065531122126479366),(1291,633902377990588238712735768756),(1292,70126147164355531113824388),(1293,70126147096801536703266948),(1294,1148555359906676919),(1295,9335137994716412084412),(1296,968374537145335958),(1297,1148557009375502556),(1298,9335174032860353724600),(1299,140204713017569),(1300,1040432131384615062),(1301,9076820502547864535190),(1302,12012920868),(1303,53881573171250),(1304,1008926177124515936),(1305,88859848212345678522023942),(1306,1040457421293019305),(1307,99516138307731),(1308,563000534513369133),(1309,391858251249369095),(1310,67294236325151776657194310137004179462),(1311,31133160660864922755940356),(1312,27112431657),(1313,495452587550883862),(1314,124809201172684),(1315,12685050031),(1316,55528894382125),(1317,1031427681043259561),(1318,14610258207774461231170),(1319,990907379897245829),(1320,124807187751066),(1321,250081419352518305884013912070),(1322,1842020080779714564),(1323,8389492795),(1324,27113021481),(1325,3763541157889266212870),(1326,463918594066391081),(1327,463922444504588329),(1328,342311508388257798),(1329,589329282504676333603024257111),(1330,74357498236005667501957255),(1331,1148555360443678815),(1332,138001058816150),(1333,9335137994714801275044),(1334,10773132750418941878293),(1335,76473007717346079250292900),(1336,68726725247027),(1337,9150409317709312737430),(1338,1157565308946219104),(1339,3689610047712238280708),(1340,633901773564567414846697013301),(1341,4649083970761202810924),(1342,1035941177416278183),(1343,8523849836),(1344,77078356138427326098120900),(1345,663558832270980602470877757444),(1346,34156176249234388490403898),(1347,4787215711312213245700121644335272),(1348,3691151379),(1349,3959857188),(1350,4132561619851005083692),(1351,9445818463006825775311),(1352,1085497268072390852),(1353,1008906378532282388),(1354,98530332310453589293457414),(1355,101167352037511),(1356,981897982156128310),(1357,1135026966690889852),(1358,1823994134915104774),(1360,130853629116561),(1361,391858251249393671),(1362,1085493419445690537),(1363,1085493417432424617),(1364,981897982156013608),(1365,8254824484),(1366,8412539539365485903972),(1367,68725651185700),(1368,563012082606833700),(1369,1040457421158785193),(1370,1476534279),(1371,14315123785353289572356),(1372,77380587633858429484122274),(1373,1148541065248735328),(1374,10847144930335655264275),(1375,131952670056469),(1376,101167352062087),(1377,1008906931979452512),(1378,77078356133923176916418720),(1379,1328611373332660290),(1380,1116993323036344440),(1381,616563963369094323335022846103),(1382,628947897750361596845895303334),(1384,6382978816356022501434),(1385,74357830281905344559308966),(1386,5838921748),(1387,9445818463005819134127),(1388,5192923329040641060474117315535010),(1389,1148554259388268664),(1390,9335178533710396661980),(1391,9335137994716478873769),(1392,5192928284428313602644797207273501),(1393,623994323909329235073576566948),(1394,240189082819655399455563235332),(1395,8560320675683117637768),(1396,76471347307691621823561876),(1397,572013783364001814),(1398,463924093772226582),(1399,1148555360443424943),(1400,1085493418036633764),(1401,1148555359906554039),(1402,27204041026120538698997764),(1403,1112516666678870180),(1404,1040432681274646678),(1405,463924642386616327),(1406,1135007721545826428),(1407,8560226109437797523465),(1409,10884015904885131804738),(1410,140212620182003978624970460279140971249687),(1411,127555698237603),(1412,8523413686082866700457),(1413,4685770256488096382980),(1414,1139536611148849264),(1415,27112431660),(1416,1153061709319823535),(1417,596757225156310956348273868950),(1418,29138400387077),(1419,60480052453383),(1420,1148540514217672758),(1421,1121523313090568342),(1422,1153061709319946447),(1423,631419546256495266526410383522),(1424,9335137999111571931190),(1425,633902378470208087127621992610),(1426,77380661434360917910806648),(1427,5132071149981424160061995609325730),(1428,77380661434359820815483054),(1429,5838807047),(1430,77380661434356519864295536),(1432,140202699489480),(1433,9408843893572164190248),(1434,77380661420846272550281435),(1435,14942254549157745311748),(1437,27203708975714514242002988),(1438,1040432131183337622),(1439,8707894651363545030829),(1440,616568497025452864129841119367),(1441,1139514621721690279),(1442,70125372315538792245166215),(1443,138000991568022),(1444,1139540463332327612),(1445,77380587593326032837787810),(1446,9408879922918737887377),(1447,70125372288515545213755527),(1448,8560226109437932765206),(1449,47832446976007),(1450,27448451130),(1451,75868987556423631027691686),(1452,124806919282838),(1453,9224371956933029675195),(1454,125908712800453),(1455,9371770231199187894398),(1456,1153060608063275196),(1457,247607957310054215329660420102),(1458,1139532215585407016),(1459,29139474219027),(1460,16711745632),(1461,15033368672),(1462,5838635027),(1463,314470623480496005793886674973),(1464,454899849805070342),(1465,51682885648391),(1466,8214628457660128986473914811646018),(1467,136352931709024),(1468,16107765801),(1469,136355548954665),(1470,11275272232),(1471,77380587588802088553807967),(1472,17047494782),(1473,252569087675446006927650267140),(1474,391849455156273181),(1475,17046683744),(1476,1157564208629399648),(1477,15100870696),(1478,15100969012),(1479,3763563672035219521540),(1480,1843228),(1481,786460),(1482,127008962584740),(1483,1139536614974398628),(1484,1031432627436011654),(1485,1107986124787589140),(1486,450660952394215857195854143492),(1487,55528894136325),(1488,13422206997),(1490,139103053660188),(1491,1144037465486188572),(1492,990907380501389460),(1493,1126035161941237938),(1494,27113021553),(1495,1126035160598937763),(1496,4685981957561722265666),(1497,454911395549847593),(1498,1044962122512277637),(1500,2089338278151408523021721809510423),(1501,53331683287069),(1502,314466089307646629940010754077),(1503,2576106208444350344337101867524125),(1504,2271852729299684337513170236153862),(1506,9445872497949506191388)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2737701,get4 s2737701 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2737701 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27453c826d0e3d 0x4f604889bb09c6 0x2d740b2c49d0545 0x4f436787e90a7a) (w 0x11bc4dd84e30a2e 0x27435a868d0122 0x197c37f8118827b 0x1fa208cc6b50d9e)) (q (w 0x4f4150811902ca 0x1ad4346809108de 0x110438f4119813a 0x11bc15182f90992) (w 0x1ad408c87b30542 0x157a048c091013a 0x29841f6409d8946 0x1e4414083e316e2))) (q (q (w 0x12bc25680e50d72 0x1ab435b86bd0d52 0x1b5a08cc3d9135e 0x6f438687511766) (w 0x17a458786aa827b 0x157416284f902cb 0xeb41d482a38dfa 0x4640db8515074e)) (q (w 0x4f435686bd0d86 0x23407a85b48233 0x26d440380811276 0xb7c58786ab03aa) (w 0x1e141c586fd0bd2 0x6dc21e83070a2a 0x1af436186510fd2 0x23618286ad0ce2)))) (q (q (q (w 0x384173812112c1 0x1743228145129e 0x204588808b0eb6 0xe2c37e845905be) (w 0x199c3f485150f0a 0x1c3434e87510ede 0xc1404681bd118a 0x148c1ea83d9135e)) (q (w 0xa8a046c0910232 0x1af436181b70a2a 0x19143ad40f58d5a 0x157c5888459090a) (w 0x1d443b787e90f0a 0xea407a81bd0d3a 0x46404683a7075a 0x201c0b2408d8122))) (q (q (w 0x1af436181b70616 0x2743f440f58d5a 0x4f434e876f131e 0xeb41d480f5037a) (w 0xe8c1ea83db074e 0x2440468387073a 0x12b449485e8811b 0x2ef4333409d975a)) (q (w 0x26bc085809d0d7a 0xebc12589e707b2 0x236048808d0233 0x201c1d4830b02c9) (w 0x66c1e683d507b6 0xe1c5b2848105c2 0x14543d3854105ba 0x1f7209ec6bd0d5a))))) (q (q (q (q (w 0x1ed451e8327008e 0x6640cd82eb08aa 0x1ae43558a6302b6 0x154443f824d090a) (w 0x2d8427285070a32 0x26bc1c3810b0a82 0x19c435683d507b2 0x1b0c20c81658496)) (q (w 0x4f61a486bd027a 0x15741eb84f50eb5 0xf541d38b7f0dde 0x1e9c2a08459070e) (w 0x4f43a8876f0a2a 0x17a209ec13d037a 0xa8e4d78bad11ca 0x24404681190279))) (q (q (w 0x4660528108811b 0x29ba09ec4f50cc5 0x4c5ae801d04c6 0xb861d1839d0032) (w 0xbae43f84cd117d 0x1bba17cc98b0ce9 0x241c3f74315965a 0x1e1423d83150186)) (q (w 0x244046876f0d7a 0x29743ad431590c2 0x290a1a2c6d701ca 0x157c3ad84850286) (w 0x30c1a287e91622 0xc541d38b7f0dde 0x24435e869d0ede 0x11540858948862b)))) (q (q (q (w 0x6cc0dd83d9135e 0xf5e35e810b875e 0x281218ac091062a 0xe1c14186ab09f2) (w 0x9b435480e507aa 0x12434744198d62 0x2c3c3f78ad506b2 0x2aa224ec0c3036e)) (q (w 0xf1c1c38983172e 0x2c7440481f503e6 0x1aac27c88b907aa 0x9b420c8651093a) (w 0x106633886ad0d62 0x3d41248bbb0f69 0x201c3558651036e 0x10641d383ad0752))) (q (q (w 0x23404886ad0d86 0x92c50a408d862a 0x1d8a07ac1b709f6 0x92c1ec88e5036e) (w 0x1ab404683af0ca2 0x1eb2046c315037a 0xd1456a8809014a 0xe9c5bf86ef044e)) (q (w 0xe1c35e850107aa 0xf5c3b785150a82 0x2e7218ac091011a 0x2b5406f80ab014e) (w 0xf3440386ab0186 0x15040e08b650ca2 0x2340de86c30a2a 0xebc0b24345862a)))))) (q (q (q (q (q (w 0x23418a8345037a 0x1ad40488246811b 0x6dc587408d811a 0x159c2ac86c28123) (w 0x7a20b2c6ad0952 0x8c0754315957e 0x1762011c0ab01c2 0x8b418a8023024e)) (q (w 0x6dc25785c30456 0x17a42f685ad0bb6 0xf641c5830710ba 0x1af435689af07aa) (w 0x71405c879c868b 0xc5411486ab01b6 0x14040f18241157e 0x83c1ab43158d5a))) (q (q (w 0x37c05289610086 0x8c52a812701b6 0xacc3da85a9045a 0xea41d68391149a) (w 0x106611680ec87af 0xc2c42e87b50b3e 0x1ab418a83d707b6 0xc561d483ad0d7a)) (q (w 0xc5224ec30b1775 0x1af40e08523036e 0x594280857b068a 0x1ed218ac3cf011a) (w 0xe1c20cc1b70832 0xea4159859f062a 0x70424e8345075a 0xf3c04681650d7a)))) (q (q (q (w 0xc5632886b70d5a 0x17121a2c5cf0731 0xe6608f87d10e1e 0x2582251c06514a9) (w 0x295406d80df00c2 0x13ee03288e0895f 0x1e4228cc06510c5 0x2efa2cfc48904fe)) (q (w 0x159c33645c58496 0x12bc15945cf875e 0x185c4ab8902895f 0xd4c1ac8a550bbe) (w 0x13ec25785d985c6 0x26bc1ea83d90716 0x20bc18845db9406 0x12bc2fa8a5507b6))) (q (q (w 0x16a257c5c10566 0x186437a85f58172 0x2cc05a8ad501b6 0x27e43f44645814a) (w 0x191448b86758a6e 0x19341f98437022e 0xc3416582c70ec2 0xf6c3968921060a)) (q (w 0x2ecc36e84af0722 0xea438c86a709f6 0x159c2ed83af075a 0x23428085230952) (w 0x12ba2edc315079e 0x26bc50184fb0bb2 0xf541ec838b037a 0x13ec25745d98a46))))) (q (q (q (q (w 0x148c0de84af8e1a 0x19162ec83a9075a 0x36c30f85f50ddd 0x29405980b515aa) (w 0x23ec08b87e9122e 0xb1c3ad864707e6 0x1a7436b830d0596 0x2ecc1ed87271242)) (q (w 0x19141558391093a 0x17641d383ad0752 0x14042ed857b0a2a 0xaae18a83cf011a) (w 0x159c155810b0cd9 0xc5425483cf011a 0xb1e1d7866c8217 0x6f408582ab0ccd))) (q (q (w 0xebc2e2410b862a 0x1d5c38183150557 0x42c1e7808d0ace 0x203a2e2c10b0cc2) (w 0xebc4d745d9875e 0x2342b387570b8a 0x1d422e2c10b079e 0x171418a810b037a)) (q (w 0xc5624785508217 0xd4c1aa804714b5 0x1843858946808f 0xd5c06d80df014e) (w 0xacc030c4fb14aa 0xd3408c80da8b8b 0x8ac26b4119864a 0x72435d8412869b)))) (q (q (q (w 0x176e310892b0922 0x17d61d4838b07a9 0xaac322c5670e59 0x5944d781bd0e4e) (w 0x20ba354ca030e4e 0x1ade159892714aa 0x2d43ad805b0c3d 0x254436b86ef0166)) (q (w 0x1e2405c80c30212 0xd64323832509a2 0x1adc171830906a6 0xf642fa86bd09f6) (w 0xf541c38a03135e 0x1d844a8869480b7 0xfec15583e107ca 0x159c237844102ca))) (q (q (w 0x280c354826d00b6 0xf3c04683d9135e 0x191202dc5f50216 0x2932155c727075e) (w 0x13ec1d685c512aa 0x103431184908b8b 0x1916194834b0b1a 0x1a5613e835116a1)) (q (w 0x188c34a84910819 0xf6c182864500c2 0x1d8435285c50722 0x45c27d83e107ca) (w 0x29ac0b2871907f6 0x17d42b3846f0882 0x18615583ad075e 0x1fa42a183f9122d))))))) (q (q (q (q (q (q (w 0x1374197898f15de 0x29455f81090dae 0x9b41a8869501b6 0x15ec28a869d0216) (w 0x5961e7808d0a02 0x104c36b813f1119 0x28742c584850bb6 0x1bbc05c80c1017a)) (q (w 0x4640b2858106ae 0x145438683af074e 0xb1427d85010af6 0x12bc1c883db060a) (w 0x42c13680610d7a 0xeb41e7808d0556 0x46629185f500b6 0xcdc1fa81d5112d))) (q (q (w 0x1b5c52089170dde 0x36c0528abf0d1e 0x9b41a882810d2a 0x1c34280857b0216) (w 0xf3c04685390d7a 0x3fc3c585b482cb 0x21ec20980b9027e 0x16143778a1d090a)) (q (w 0xe744c7808302ca 0x15ec28a83a70232 0x191c18282c50a02 0x12bc1c883db061a) (w 0x148c2fa83ad0d7a 0x16c155826d00c2 0x20e1e7808d0216 0x66429a832f16b5)))) (q (q (q (w 0x279409b83fb131e 0x2e5421880e511f6 0xb14041875b07ca 0x1af434e8515095e) (w 0xaac13680610af6 0x148c02d83a7075a 0x42c1e7808d0a02 0x10c4b0405b8bea)) (q (w 0x295406d80df06b2 0x6dc3da822d0046 0x12742fa852310ba 0xf6418383d51406) (w 0x287404886aa80c3 0x145429185a5090a 0x20e24e86ad0bd2 0x12742e085990831))) (q (q (w 0x20c0b2c3d10233 0x6f41d381c10d5a 0x12a42bd8061075a 0x23428085f500b6) (w 0x16e08583e9079e 0x45c4a880650299 0x134406080c314aa 0xd4c1ac826d14d6)) (q (w 0x203c17185af0e5a 0x41c1a286010c12 0x280c4d783d90a46 0x260c02e891480c3) (w 0x9b422083fb0552 0xc9c1a9827d0cb6 0xe1c2b3846f00c2 0x199c1ec830507aa))))) (q (q (q (q (w 0x42c1e7808d0ca2 0x16c328406180b6 0x18603081bd0107 0x20c0de85cf0ccd) (w 0xf3c046805b00c2 0x13b40f8810880b7 0x20e00c826080c3 0xf641ea838b10b9)) (q (w 0x7c624389288217 0x1b8a155c5e90121 0x1a041ed43f58b46 0x11bc5118567070e) (w 0x1be40cc44198886 0xe74197838501ce 0x276c33c828b1532 0x159c4cb844b100e))) (q (q (w 0xb441a2428b8a2a 0x2a42c644af8962 0xe2c4b04539815e 0xf544d7835905c6) (w 0xc345dd45af87b2 0x164c03485af149a 0x94053882d0b06 0xd541938106861b)) (q (w 0x25b2083c3d907aa 0x704248887b0696 0xeb41d485130b22 0x162c30d8601020e) (w 0x115c4e485830afe 0x81c05780a90492 0x148c06180db01be 0x151c36f805b02c6)))) (q (q (q (w 0x41e3e081c7040a 0x3141ec80890b21 0x144e01282050dbe 0x16c0b185230619) (w 0x2e9416a459381be 0x199c2b389ef0ca6 0x37c22b86df0b26 0x81408380c301b6)) (q (w 0x102c09e85628b27 0x12bc1ed413d890a 0xd5c09e8333095f 0xc34476832911de) (w 0xeb41d485930382 0x115c0128513074e 0x148c06180db01be 0x145436f805b02c6))) (q (q (w 0x19b2083c107040a 0x17942db413d861a 0x37c22b813c8667 0x41c06180db049a) (w 0x58c29182050dbe 0x269c2da410780b6 0xaa209ec13f0812 0x2b9a289c44704da)) (q (w 0x26a43f44593888e 0x16be27c81d5043a 0xd2e268834b0819 0x37c19480af0b21) (w 0xa04501835501b6 0x2c542c845c586b2 0x25822e7c0ad01c2 0xd5406d8327015e)))))) (q (q (q (q (q (w 0x176e4d783d51406 0x2c64300c28b0dc5 0x16c3778567132e 0x4c0414609820e) (w 0x66411883c709da 0x156c58e849b175e 0x1be41f385791012 0x159c4cb879b1446)) (q (w 0x20e27c851501ca 0xd6418480430bb5 0x8c61ec85c501be 0x3844928063147d) (w 0xc2613f80ad0bea 0x18122edc0bd0cce 0x1344193878912a2 0x8c42ed83530c8b))) (q (q (w 0x26bc50186090106 0x58c1ec83d5070e 0x2dc22edc52300b6 0x1ba432a8609815a) (w 0x1e2430246478182 0x9f4340c353064e 0x18e403a86470a26 0x41c02d85230dc6)) (q (w 0xf5418289af1406 0x191e1ec83070382 0x18ba354c4ad1105 0x1aa4330851300ea) (w 0x18141bb813d0cb6 0x148c13e834f0b9e 0x704182805b02c6 0x2f406080b9060e)))) (q (q (q (w 0xc1c4d78a030d02 0xf540e085c50c8e 0x148c02d816307b2 0xca4476413d8bb6) (w 0xd640128043061a 0x280c06f80db06aa 0x16e40a48882861b 0x17161ec810b095a)) (q (w 0x1b5c50186d10ca6 0x148c0b1830d0182 0xc9c563892e8b9f 0x144c13e835309a2) (w 0x1b2c03a830d0b9e 0x1b5c0e083070c6e 0x148c09e86c50106 0x280c083805b02c6))) (q (q (w 0xe1c1ec8305135e 0x2c84261413d87aa 0x121420384d703ca 0xc9c1bb892906a6) (w 0x92c2258b6f0c0a 0x1bd437786e30bb2 0x30418289af1406 0x58c1ec83d50462)) (q (w 0x11bc26145cf8a46 0x135c0f287210886 0x92c4948485080e 0xd3c06083050e5a) (w 0x2f4184860506ee 0x26bc50181630462 0xf54291827f07b2 0x218c09286a0880f))))) (q (q (q (q (w 0x185c4ab846a8bb7 0xf8c2ed858d0bbe 0x5c426d8a2a88d7 0x144c20183fb02ee) (w 0x112c330846f04da 0x173c05c8305080e 0xc2413e80c108d6 0x58c0838231017a)) (q (w 0xf644d78a0300b6 0x2f418486670a46 0x26bc02d81630462 0x8c62918a0307b2) (w 0x12b40f485d30f61 0xc261ec80ad0216 0x18141bb887f0cd9 0x1ddc1a982310612))) (q (q (w 0x26bc50185230c8a 0x1562118c3d507b2 0x27432983779406 0x4f411886dd0bb2) (w 0x4f64d783d91406 0x20c3ad83090cc5 0x1bac1ea83871406 0x39409e86d3020e)) (q (w 0x181424789288463 0x2ec45ba8b6f0c42 0x1b4c11887610bb2 0xf641ea89af027a) (w 0x4f607285231406 0x29540138659125d 0x8c606d80e106a2 0xacc1a285b3015a)))) (q (q (q (w 0xc261d483ad149a 0xeb41ed84af093a 0x16e411844078752 0x2bc054870a8463) (w 0x217420342318462 0x101e1a582310752 0x41c02d80830c01 0x199c041c13d074e)) (q (w 0x148c1c383090722 0x4f4083805b02c6 0x22401385ca88d7 0x204411581cb0182) (w 0x7b40f480db01c2 0x12441a54089815a 0x1734159861b0462 0x159c5e280828463))) (q (q (w 0x199c09e83af020e 0x58c23583db0112 0x19cc386408380b6 0x4f41d380830dbe) (w 0x11ae1c8866c8107 0x123e09e83af07b6 0x8c424780890cd9 0x16c0b180830e32)) (q (w 0xea41d683af020e 0x287432a4083827a 0xe9c1ed83090722 0x20c20384850a2a) (w 0x16c0b18107027a 0x148c20384ad0a46 0x4f4083805b02c6 0x11ac18440898106)))))))) (q (q (q (q (q (q (q (w 0xebc0b1852307b6 0x148c0448407095a 0x4f4083805b02c6 0x145446040838106) (w 0x96c38c84f9081a 0x1692044c2570dbe 0xe1c24e81b707ae 0xea41d683db095e)) (q (w 0xf4408c86528463 0x121436b81c10462 0x201c28a85630ace 0x20c36286dd09f2) (w 0x16c0b185230112 0xeb41d783a7020e 0x7a2041c13d0752 0x2b424e81b71676))) (q (q (w 0x4643314309895e 0x1d6c0e0830907a2 0x14542b18567090a 0x1c1c3b084f9100e) (w 0xea404186eb0da6 0x4f41d383af075a 0x20e083852301ca 0xfb44a8802f15e9)) (q (w 0x17d428783e3129e 0x1e1422c82d50ace 0x20c2b389970832 0x13e44f6413d80b6) (w 0x2e409e86ef05ab 0x78c0b18523061a 0x20c1ea8387135e 0x104a09ec05b020e)))) (q (q (q (w 0x12b4289814904fa 0x42c2e285b90dd2 0x1d41ec830502c6 0x195437181c10c72) (w 0x41c18680c1027a 0x16c0b1808303c6 0xc3405c82d50a46 0x20c0f181630a46)) (q (w 0xddc32a413d80b6 0xb5609e81070dea 0x8743de8b430421 0x54c52586068613) (w 0x116425c894f0306 0x15042a1805d0af6 0x2cc08b88bb01c2 0xc242a48837014a))) (q (q (w 0xf3c280821d030e 0xb542ec809c86ef 0xe1c05c83770dea 0xf641ea89af061a) (w 0x16c0b18523027a 0x4f604181e3020e 0x159c4cb828b0475 0x19e402d8083074e)) (q (w 0xe1c1eb423b820e 0x195408c828b836e 0x78c02d81630a46 0x41c1d483ad0106) (w 0xff216ac13d0382 0x137c29b81ff02ea 0x157c0d880a509b6 0x1e424280eb0ac6))))) (q (q (q (q (w 0x8b42cc82310046 0x4643da85c107a2 0x195404081b7093a 0x78c0b185230fd2) (w 0x19e41d483ad074e 0x1ba409981c10c72 0x4f411d86ef05aa 0x16c04181070a2a)) (q (w 0x3ae22387d28103 0x19541a8849d1609 0xf8410080a501b6 0x20437180eb09d2) (w 0x1bbc16a86e90266 0x20c09e81630476 0x16ba040c05b020e 0x46610e84f9034a))) (q (q (w 0x152405288330f39 0x5d610e81d50232 0x20602d80830102 0xaea0d2c0cb16bd) (w 0x152448080b31582 0xddc184839d0746 0x1bd410e8187034a 0x4f41d780810d4e)) (q (w 0x206041810700b6 0x280c4f383a70111 0x128455040818102 0x8fc11e87e908a2) (w 0x83c01783ec8113 0x42c0238a5509a2 0xc1c4d786550bea 0x2242a1845907b2)))) (q (q (q (w 0x17cc37781c10c72 0x148c0b181e3061a 0x20c33c80810dd6 0xf541c3851500b6) (w 0xa41f94047820e 0x3842c8813d804e 0x2f40608047014a 0x18e4044854308b2)) (q (w 0xc342f986ef0382 0x1bac291816303c6 0x16c04186790102 0x41c1ea83870a2a) (w 0x1ba40998b94808f 0x16c37180470113 0x20408386eb0106 0x1bd42ac8654808f))) (q (q (w 0x26bc04e8107008e 0x11c37a85d907b2 0xa2c1ed4047820e 0x78c02d81630a46) (w 0x1bd404185f30dde 0x41c1d780810dd6 0xea41d68165008e 0x1bd42f986ef0382)) (q (w 0x11c1d780810dd6 0x1b8c32a8089020e 0x20c083805b0dd6 0x2e418640478102) (w 0x78c0b1875b1452 0x27608c879a8113 0x28a433185590ec1 0x22404e830d0172)))))) (q (q (q (q (q (w 0xe1c0f181630a46 0x29a42a0408987aa 0x15ec18680b90612 0xe1c04484a902ea) (w 0xf3c280852307aa 0x87404081e302c6 0x22602d8083008e 0x5d43b081a51451)) (q (w 0x11c0c38089075e 0x11e040808300b6 0x96438382391451 0x20402382570dbe) (w 0xfea023c05b0106 0x16e19182d705a6 0x1f8a040c26d14d5 0x136c56c849905ee))) (q (q (w 0x2c34511889d05c2 0x1454254813315be 0xcf427640838ace 0x13d458f823d03ae) (w 0x1b45a540898a2a 0x2760568b9a80db 0x2ba2083cac11559 0x8740a78153055e)) (q (w 0x5bc10d4119830e 0x59627484db16b2 0x29da0b7c7d91305 0x7a440881ed0392) (w 0x2c540704175815a 0x5d6056817503af 0x392118c11702dd 0x1c8211ccb950266)))) (q (q (q (w 0x8ee36586b10c6a 0x2962145c0470e3d 0x1bfc32f80e10d1e 0x11c0468b890d6a) (w 0x1a3c5b6858a855f 0x197c16ac24b1256 0x1ad437f82af00ca 0xabe023808d1712)) (q (w 0x1a9439f81170101 0x1ad41578047028a 0x13ec16a4081808e 0x1d04040812c828b) (w 0x8ee11d8081808e 0xf0408081bb0c7d 0xe8456e851716ba 0xabc59f8a86855f))) (q (q (w 0x2b7427084e30d62 0xe8411d846f143e 0x1a2c32d423b8102 0xc6439186f70e42) (w 0x8ec2b985010d62 0x2b5c5a542d78102 0x2d7418b82af0ce2 0x2b7427185170a7a)) (q (w 0x8ec16b846f143e 0xda404085730742 0x2de435840818102 0x1ad2157c0810477) (w 0xb5e157804706d2 0x20416b8047048d 0x91e068821a8103 0x20615783690101))))) (q (q (q (q (w 0x135c2d881cb0b05 0x285a157c54d0292 0x1eac1e186fd056a 0xb5e1d085150ad2) (w 0xa04170c1b71429 0x92c24388ff1106 0x197c0bc8ae085ef 0x2e243a587810542)) (q (w 0x5e6023873f0a02 0x115418f81b50c85 0x2f413e858b0552 0x1bfc1aa8353126e) (w 0x1e4414082ae8543 0x1bfc150854f1106 0x197a184c24d07c6 0x1cc13783090f12))) (q (q (w 0x58c096844b0042 0xa042678a5280e7 0x92c44187910aa2 0xd645dc835284df) (w 0x2a45b643098816 0xc3637f85db0b16 0x13541f882650541 0x2dc45248123015e)) (q (w 0x112c37f830d08aa 0x9bc18484110502 0xf8c0b1824d0496 0xa9423b862a8543) (w 0x2bc4c442a580de 0xd2c14082af142a 0xf8c2a788830f22 0x245415242af8496)))) (q (q (q (w 0x1cc15782a100ba 0x58c126812d0dfe 0x1ef40598ae880e7 0x2b04561862b025b) (w 0xa86346821d030e 0xa040398609174d 0xabc13783090822 0x58c12582a10d9e)) (q (w 0x1b9c2a383e30dfe 0x4a039c047049a 0x5e2152c3130636 0x1ce023873f00e6) (w 0x15cc39686850465 0xda42b9891b03c6 0x1c12119c08100e6 0xda411986cb0d0a))) (q (q (w 0x19e2119c08100e6 0xda41dd430d8e12 0x246c119830d0e0a 0x8ce04080730ae6) (w 0x1e0c1948a491615 0xb3c0f2431986aa 0x115409183f1129e 0x2f41a7858b09ae)) (q (w 0xc2420882810632 0xf8c126826f0a96 0x93415785db0496 0x148c254841507c6) (w 0x1ef4065860c83cb 0x8740c388eb1582 0x1b2c44c86e30d0a 0x58c0f283a10ae6))))))) (q (q (q (q (q (q (w 0x2040398233049a 0x796040807306d2 0x794119c3690e41 0x1782039c08100e6) (w 0x27820f2c329017a 0x9be44187910502 0x944193822f0699 0x3441685d10bda)) (q (w 0x3041408358801b 0x28c4162800c845f 0x155c1e683c703ca 0x1d2c37384f90dfe) (w 0x79619488b0801b 0x1bfc00688e704dd 0x176c37383e30e96 0xf8c2cf822f03ca))) (q (q (w 0x6ba006c6ff0482 0x9ba0d7c1cb0152 0x5242db81af0bb6 0xf8c44187910502) (w 0x158c1d3800c8293 0x13e40a4848510b6 0x145437f82410dce 0x1a3c048400d8e96)) (q (w 0x30c0a3814981b6 0x84c0a9862a835f 0x8740ea81870af2 0x197c0d786e709f2) (w 0x1bfc0b1800d0d9e 0x1d14023874b0a2a 0xde426b400d808e 0xca406281cf119e)))) (q (q (q (w 0xbc13385d70afe 0x1bf44a7895d058a 0x11c513856908b2 0x51c4eb83a107c6) (w 0x6bc33642418b3e 0x275c4c0824104a3 0x1454128876e8483 0xf9c00689d70482)) (q (w 0xb5a120c0730102 0x345c081e300e6 0x94604083e700e6 0x9be37785af0dad) (w 0x16bc562810110e9 0x1eac13785230c16 0x9be18680470742 0x2b040d2812d0c31))) (q (q (w 0x1bd436e821d030e 0x904186825104de 0x1cc04083e7001a 0x4b65608618801b) (w 0x1d5c2b482831211 0x906023873f0742 0x283433081af0dd1 0x120416c82410da2)) (q (w 0x289c2b487ab0352 0x1a443a887570742 0x11c006873f0e06 0x1c32006c0730102) (w 0x26043a242419422 0x58c02382f704a3 0x5d4330426f849a 0x20413781630503))))) (q (q (q (q (w 0x842141c073001a 0x266c0c38119020e 0x1a4437482830da2 0x1cc006824d04de) (w 0x2b72006c08102c6 0x12a458683a11002 0x5d432f40738ae6 0x41e02383e902c6)) (q (w 0x292a08cc1490cbd 0x51c08c426f8b5e 0x9bc37381198186 0x1a3437f80830e8a) (w 0x20e02381070d9e 0x9be12682a10dcd 0x41c36780830e96 0x7245b14083808e))) (q (q (w 0x1c9c0db883e820f 0x2a40578369105a 0x2b540a389d70492 0x20c03980471346) (w 0x58c00683e902ea 0x6dc4f842838102 0x41c170840f09a6 0x2a40f44107890e)) (q (w 0x58c1f481070396 0x199c2438b17049a 0x58c0ba82830482 0x34041807307d2) (w 0x1b7c0d741078102 0x1cc4c08b91040a 0xfd436542838106 0xda450342a186d2)))) (q (q (q (w 0x187a141c0830506 0x8742d180b31582 0x61e37786d7030e 0x3d2157c24b05c1) (w 0xabc20940f586a2 0x2c5c150885901ea 0xa0c1268187090e 0x20c0398163020e)) (q (w 0x1c8a006c081001a 0x343a0808186d2 0x5d43314083808e 0x41e5a9814881eb) (w 0x2343a581bd14e9 0xb520c3c0470d6a 0x45c38084d1008a 0x190c18f8675122e))) (q (q (w 0x13ec072868d0376 0x1bfc00283b3076a 0x15ec21b824b0d6a 0x2cda002c5010a8e) (w 0x1405280db0dda 0x13ec125892b0e3e 0x61c35a808d0dfe 0x197c023873f0106)) (q (w 0x3940414005808e 0x30c0838744830f 0x11c00286ff02f2 0xa0e0ea88f882f3) (w 0x5e4373821d02aa 0x61c00280470106 0x61c023800504de 0x23ca002c0470cbe)))))) (q (q (q (q (q (w 0x93400285730a02 0xc5c2634179830e 0x260c4ce800f052e 0x2c9c1d88425136e) (w 0x13f42b983a10692 0x6c2137c15b092e 0x3e60ad8b3d01f2 0xabe10d80f30361)) (q (w 0x12ec15780f907bd 0x125c27e8573136e 0x2140d840f982b6 0x3e4270815b09fa) (w 0xd245a5849704de 0x1b8c0ea80831132 0x141d0857302f2 0x5ca042c685030e))) (q (q (w 0x97a07cc1d503ea 0x145c23a842b0346 0x3e42a0854516c2 0x13f45a5849702b6) (w 0x2d40bc86e30d0a 0x20c2b980850166 0x8ec00281870742 0x3e60ae8246810b)) (q (w 0x21600283690109 0x5ce0cb81951695 0x21421c88ab0e09 0x5e600281870106) (w 0x18c402781f302fd 0x1b424b8317084a 0x5cc22884391696 0x19e2027c5731132)))) (q (q (q (w 0x1b600b8115021a 0x15045b084d90845 0x1b45a5804f092e 0x5e40b98451049a) (w 0xd2421c85731132 0x61c00283a10106 0x2604002404f810a 0x41c336404f809e)) (q (w 0x213410286df0186 0x9340028083009e 0x1b8c10e8282809f 0x1b611f823d08a2) (w 0x13c03685490dc5 0x13e04281870106 0x36c05c8a290dc5 0x20c02780a515aa))) (q (q (w 0x141b48085030e 0x11bc2608b56800b 0x15cc1f28add085a 0x1b60528ad4809f) (w 0x1ac43f4804f16f1 0x287c5bc404f8d0a 0x20c0c386b1009e 0x13e14583a1000a)) (q (w 0x1cb40f1824d0541 0x4cc1fe86850112 0x10cc425828b00e6 0xf9402781871566) (w 0x5f2042c083000a 0x292c414410d83ea 0x2cc3068157021a 0x1a14044872d010a))))) (q (q (q (q (w 0x61c0998ab307fa 0x10cc0398bb51096 0x141f2828b009e 0xa340af404f8106) (w 0xcbc130889f1462 0x2a4a039c4dd0662 0x42403080a509fa 0x14bc0df864300e6)) (q (w 0x23435a87450a6a 0x1ffc11c810f008e 0x10c413683fb08de 0x2e540c3813907ca) (w 0xda40028083009e 0x265c5924005809e 0x70c2c485c6808f 0x186412865a809f))) (q (q (w 0x2e845b381b31615 0x47c37b806100ca 0x1ca423e8b2b0e5a 0x1c843588b79000a) (w 0x1842b88b7880c3 0x1b2c00287290d62 0x141b5872880c3 0x26bc575892480e7)) (q (w 0x37c03388e507b2 0x87c27982190172 0x1cb41d7824d0dc6 0x1ac437b84a9110a) (w 0x1c7c00287290cb6 0x1e3c1d387ee8107 0x50c061824d0e5a 0x20c22688790dc6)))) (q (q (q (w 0x1c8c002872900c2 0x87c17540838d62 0x1c9c1d7824d0dc6 0x20c2b285710e5a) (w 0x1439487230e3e 0x14394406180c2 0x18603980608107 0x39443c87c30dc5)) (q (w 0x21cc2b88061086a 0x221439640738106 0x18404180e500e6 0x1ce37c8b2280c3) (w 0x1ca41b580610475 0xbf42524061800a 0x2d1c1ae81ad083e 0x13e42ae855f09c6))) (q (q (w 0x21605a88b48107 0xfe40d384b30901 0x22e442389870cde 0xb94488408990f2) (w 0x221c14b408d934a 0x109c10b849506b6 0x16410d410d8846 0x57e002868882af)) (q (w 0x13120b9c0ad0cb9 0x9406d417985fa 0x243c41f402581be 0x14542bd417d8bba) (w 0x219a0c3c5450a86 0x9120d1c07f00b2 0xaca0d8ca3701c6 0x10c20841bf8712))))))))) (q (q (q (q (q (q (q (q (w 0x10e49b80df0082 0x14b41c383d11411 0xbc430b846c83eb 0x8ee18588de8473) (w 0x100a11ec42f07fd 0x7a408b84cf0fda 0x14366424783da 0xa0e21f8a1884df)) (q (w 0x46e08d819f129d 0x25a145c38f0a4d 0x25e08a8111002e 0x1002150c51b175d) (w 0xabe08a810f08de 0x45408784410fa5 0xa6617a829885af 0x193a122c24505f1))) (q (q (w 0xae415042d98726 0xd8434242a1857a 0x4438980050c4a 0x1032170c0170036) (w 0x14b217bc40f1342 0x1a8c22d82d985b2 0x116416c42f985c2 0x1a8c08a826d0802)) (q (w 0x1a1417c8691021e 0x133c0f4410f85c2 0xdb434241158a52 0x912087c10f05b3) (w 0x16d20c7c197031e 0xecc5b9419781aa 0x2a41cb858b064e 0x9162fd80af015a)))) (q (q (q (w 0x1a34170c3690c19 0x5c00d8011021e 0xbe61b0860c821f 0x109c21081ad094d) (w 0xc2622d867c835b 0x114186c82d107d 0x7ac26680af0152 0xe1c53885271472)) (q (w 0x143088a5704a6 0xadc15d82f90162 0xdb4389810f0582 0x1344022892c862f) (w 0x1c6c1f782cd0152 0x4243038ab10612 0x143088261062e 0xdb438982f90162))) (q (q (w 0xadc15d82c1077a 0xe940844309821e 0x98408f83178b42 0xbe40588369000a) (w 0x43c16082b70576 0xc5a18cc36d0e26 0x98418c830908b6 0x2c4002861106d2)) (q (w 0xef41b6871305f2 0x43c15b82bb0582 0x164205bc1e3016e 0x38406d8043017a) (w 0xeb43da430987c6 0xf641c481b9062f 0x6e618789c10cca 0xf641c78389062d))))) (q (q (q (q (w 0x2a4184430f87b6 0x10c2ed889b0b22 0x1de431483e312ba 0x97c12e83050616) (w 0x295c0dc863300ea 0x2c4002861108b6 0xb041de825305f2 0x17fc08782b70576)) (q (w 0xa3c18741b9816e 0x116c52b82530372 0xbe405880050c22 0x43c16082b70576) (w 0x207c0918aaa8373 0x1c4c0dc8a308613 0xb041de836d06d2 0x6e608782b70576))) (q (q (w 0x168400284470fcd 0x12a41b681b90e26 0xbe4058825d04c6 0xadc15d82c1077a) (w 0x2de05b85ff021e 0xaec160836d0779 0xd1a0dcc10f056e 0xc3e1c38393131a)) (q (w 0xc5e303845b0a59 0x98418784a90fce 0x2dc31683691462 0x14308826304ba) (w 0x6e438982f90162 0xadc15d82c1077a 0x111c18b4319821e 0xda4518830f0632)))) (q (q (q (w 0x1430883bd04c2 0x2c412e81b90e26 0xb0415b82bb05f2 0x6e605b862d021e) (w 0xb041de83690749 0x148c08782b70576 0xc1c1d48af4862f 0xf6c1ea849d01b6)) (q (w 0x28c4052898d09f6 0x94c18b83690212 0x17fc05b862d04c2 0xef417c80b10372) (w 0x43c15b82bb0582 0x30c0fa83da8373 0x6e4303845b00da 0x2c41de83691462))) (q (q (w 0x97415d82b705f2 0x2242036c10f0582 0x1b431341f583aa 0x22b4283861903ea) (w 0x6e4303845b10be 0x18b4087826104c6 0xda4518406d816e 0x98412e806d061e)) (q (w 0xadc15d82c1077a 0x1b605b862d021e 0x1844002836d0d31 0xef417c80b100da) (w 0x43c15b82bb0582 0x2de266835680db 0x1f420dcc51b1755 0x2c0c06243178fb6)))))) (q (q (q (q (q (w 0x29c5b64319957a 0xd2e1c9866c867b 0xf6a1a7c8270ee5 0x9f42c24377871e) (w 0xe5e3478a4086f3 0xfea1d0c0ad03d9 0x12fa1ddc43f08e2 0x29ec3c843c18aee)) (q (w 0xf5e1748a5a87a3 0x1c6429283970cd9 0xf7e1b4874a872f 0x1cf4061839701b5) (w 0x2d4c0a5439791ea 0x92410385bb0b62 0x133c29443f38186 0x23d439e80050eea))) (q (q (w 0x119449643f5869e 0x134c0e783f507e2 0x36c36e81330eae 0xe5c36180df08ae) (w 0x1dd406181170fee 0xd3c47a873d000a 0x254c18c89c887eb 0x1ed218cc71b129e)) (q (w 0x119c23283f3119a 0xfd410382490632 0x275406f802508ae 0x4cc3ab80c30e32) (w 0x143ba87f70dba 0x45c1a788f50e7a 0x1cb41ef83970d86 0x874059812c8633)))) (q (q (q (w 0x13740d28218825b 0x134c1f88265068e 0x4b42958387043a 0x1426787750dba) (w 0x45c36e81310e7a 0x30455a81c2872f 0x170c2dd858b0b92 0x7240f680af07bf)) (q (w 0x1c6436183970396 0x15fa1cbc73d022e 0x99c2eb858903a2 0x1cf402287191266) (w 0xfc426a811711ea 0x11941cb811709a6 0x143ba845b08ce 0x1bd41a788f50e7a))) (q (q (w 0x8ac2c441d18632 0xe5e0e884690c1e 0x6f41cb82d10a55 0x23d439e80050eea) (w 0xe5e0cf834f099e 0x1b740e4819f123d 0x1d5c1cb86c30266 0x133c294831903a2)) (q (w 0x23d439e80050eea 0xb9418841d1869e 0x112188c3db07aa 0x17c42c18469041e) (w 0xf8c02e814c872f 0x83c2b084d7011e 0x1a3c30a846907d2 0x45c05283970b62))))) (q (q (q (q (w 0x536416859b1506 0x2f419480a70131 0x4041908b2b029a 0xe1c16883930e96) (w 0x243c2868a57045a 0x13ec326876f123e 0x1b0c0dd81bd0366 0x26600287750e32)) (q (w 0x69430c81b10a91 0x4ac0988ac1025a 0x1b743368099043a 0xc6437a81d103ce) (w 0x23d439e8005022e 0xf9411e4099869e 0x4b61e28b5c8203 0x1820a6c56f12b5))) (q (q (w 0x6744a741a586da 0x228c15f41b188be 0xe4c43841d189de 0x8b62388a90841f) (w 0x8f606a84ff06b9 0x2a4218cc13501d5 0xd84137432188e6 0x265a137c7930db2)) (q (w 0x33c10b434f8ace 0x144a0eec4ff03ba 0x194a10bc06f0512 0x38c051428992fa) (w 0x38e3db8a1c8147 0x232069c0d30521 0x9c3d7408d85c6 0x99a148c863015e)))) (q (q (q (w 0x1438a40298052 0x13f41468a6485c7 0xdfc4f18a9a872f 0x4dc1a382dd0906) (w 0xcc4059857907f6 0x184427e826d172a 0x10c41f2839704e2 0xcd619a87d4878b)) (q (w 0x7540fe820b0b1d 0x7446882968417 0x86c17e8889019e 0x147c00a86c90846) (w 0x75419884ed101a 0x65400d84fd07ca 0x2cc10543f18322 0x13b411b823507e2))) (q (q (w 0x7541f284fd0662 0x8de05982008417 0x66409b83fd0352 0x6c0ea83e502b6) (w 0x26c10d43f18416 0xfce27e83f103aa 0x4dc1fe81a90401 0x1ffc28b801c8353)) (q (w 0xfd44c887ba87eb 0x33c050829709da 0x6a40cc8417167a 0x1b2421182fd07e6) (w 0x5400d820b07e2 0x2860ea83e509fa 0x43c34e82d7012d 0x82e02b821a8353))))))) (q (q (q (q (q (q (w 0x13f40ea841f052e 0x4e430643f1892a 0x9721fac15d07e7 0xfd41fcc3ff0fd6) (w 0x2841f8842702ba 0xfc627e81a907ca 0x57412f813907f1 0x2841f284230842)) (q (w 0x187a1fac4fd0352 0xfe409c840180da 0x57410586c8880f 0x2840ea83e5080e) (w 0x18aa203c4fd0352 0x11bc1e2836903f6 0x2e5404c862507f6 0x124c1cb827104da))) (q (q (w 0xfd4242840707e2 0xd841cbc0a107ca 0x2841f983f8878b 0xf1434283c507ca) (w 0x13f414a8a648143 0x2861f283970142 0x1c9a087c10f0d39 0xe5e0508431085a)) (q (w 0x10cc21881bd0d61 0x802050c3970142 0x1af211fc137047e 0xaf425343979186) (w 0x13f407c42bd8a42 0xf160de873681f3 0x621f8c0050e39 0x8420dcc49f0372)))) (q (q (q (w 0x57444083f38452 0x10040688a350142 0xfe65ae83fa87eb 0x105c097833f0331) (w 0xfcc27e84331416 0x57402b80a116ba 0x10041fa810f06d6 0x4044f589cc867f)) (q (w 0xcfc1b78b1b16ba 0x15c14682950142 0x402146c40107ea 0xf945ae83f91402) (w 0xb6c4e64295885e 0x29cc10d42db85be 0xc86136832085bf 0x243c29682cb0f69))) (q (q (w 0xccc0a5433f8bba 0x2cac4164333850a 0x12443c843f389f6 0x132c4fd856287eb) (w 0x22ac08744078a0e 0xabe157810e8817 0x2aea16bc2d7021d 0x101400644138786)) (q (w 0x28e0ef80a2801b 0xcca044c5650111 0x2a45b341df8092 0x43627e810c8667) (w 0x8b20a6c31d0299 0x146c59a422d84d6 0x13e4469431d8ade 0x10660098400882f))))) (q (q (q (q (w 0x107e37180a10d95 0x14aa212c18d1165 0xfba215c50b06e6 0xe7c1de43ef833a) (w 0xf5c1aa439b8736 0x224a1cfc0c30b02 0x662173c2e705ca 0xf5e27481db154a)) (q (w 0x1dea006c00d0cd5 0x254517442d8286 0x169c2c4857f039a 0x257401581a1135a) (w 0x25b204ac3e3126a 0x5a41d4814b0bd6 0x23bc06281cf06ae 0xbc42c585b30652))) (q (q (w 0x115c12485c3107e 0x30c126802501be 0x29c33540c58e2a 0x3140d981b50b22) (w 0x36c06f802508ae 0x432062c0c30e2a 0x742086c1551612 0x15720a5c56b0926)) (q (w 0x5820b4c51b078e 0x42a0e6c9bf169e 0x20b42c681d1949a 0x7543e2443191da) (w 0x162c3478a88889b 0x382228c4fb1482 0xdda235c0db0946 0xeb41d482b310ba)))) (q (q (q (w 0x208c36d437792ee 0x29fa236c6cb04de 0x22dc4e8446788ce 0x11de23c84c288eb) (w 0xb5223cc19f14fd 0x158a23ec4fb1656 0x120627183251372 0x120e0cc880d1005)) (q (w 0x135a247c5150af9 0xcfc1ed44918126 0x9bc36d86c7092f 0xd8436683a9075a) (w 0x1b3c23686cf0d96 0x1b3c13786db0512 0xe4c24b426f8d96 0x9be5c6826e8513))) (q (q (w 0xf4a236c4f90cfd 0x4221e9c38f129a 0xbfc02944a38662 0xbfe166883480a7) (w 0x23b2252c0b31081 0xb434d44a78a66 0x13d428d855c805b 0x229431d8202895b)) (q (w 0x8d611a8198895f 0x9ba259c4150e21 0x25f432d44b98a3a 0x1306002876c8977) (w 0x1002262c3c90479 0x7b2263c0d7019e 0x136653f81a18342 0x42226fc8170cb5)))))) (q (q (q (q (q (w 0x26bc1a2450f870e 0x145e00287328a27 0x1cc228ec0050e5d 0xb3c014451f800a) (w 0x222a014c94f126a 0x2b8c08042cf871e 0x148609d842f07ca 0x1bd2297c3630dc9)) (q (w 0xf5c086453390e2 0x10bc1d88221160e 0x28b4137410d87ca 0x2d021ebc1170142) (w 0x32c10a453589e2 0xf41eb853504ba 0x12d428183fb07fa 0x10bc1f282bf09e2))) (q (q (w 0xce41c18578807b 0xb4c06586930686 0x13c41fe84c9049e 0x10bc1f282bf092a) (w 0x2e6419a801c85a7 0xb4c23984710332 0xafc24a83b109e2 0x273a169c42f07ca)) (q (w 0x13c4169815d0416 0x1f5c0cc403d807a 0xa0c1dd84730026 0xec4278803d139a) (w 0xf9415f810d092a 0x79a01ec0a1085e 0x66423983fd022e 0xec401e81c503b6)))) (q (q (q (w 0x284137842f07ca 0xf41b181a8807b 0x2c6a01ec42f09e2 0xa5400e410d9596) (w 0x15e415e851b0ada 0x6440c683e509e2 0x12b20d4c0a10a42 0xa3410883c70a06)) (q (w 0x273c14980571112 0x6340d4840102ba 0xafc050810d0a42 0xdb401e842f07ca) (w 0x140c2ae415d86c6 0x40409a843c8353 0x4d41cb815d04ee 0x57401e82770202))) (q (q (w 0x3dc0d4879c8417 0x82c047808b01e6 0x56c241880d09d6 0xd8c14b8427035a) (w 0x2734080847f0066 0xad416d827700b6 0xf3c21783e509e2 0x574007803d021e)) (q (w 0xf421783e50fea 0x1c7201ec36d02ba 0x28401e805b81ca 0xf6409836d06c6) (w 0xf4079c36b10e5 0x1b841ad810c807b 0x13c457c821309d2 0xdb421d81550442))))) (q (q (q (q (w 0x40652a837681ef 0x1c9a07bc0f71025 0x16341bb410d86da 0x5764ba826e82b7) (w 0x20720d4c1bd0219 0x25fa07bc10d01ee 0xee437241ad875e 0x18740d686f48417)) (q (w 0x6b607b80f30416 0x6b41d3897f01e5 0x18411180e4835b 0x13c421a8a25007a) (w 0x6b437980f706da 0x6b63d480e58a5e 0x21e41b1805b0e55 0xdb407280f7086a))) (q (q (w 0x3dc21a814a80b7 0x2fc357420b81e6 0x47c0fd80c91516 0x1c8213bc26f0a12) (w 0x101413b828d86da 0x16c2df84a9007a 0x10d407980e510f2 0x6b440d403d81ee)) (q (w 0xf61058827007a 0x3dc01e85710e55 0x3961d784ba80b7 0xdb402d858701e6) (w 0x3dc01e856b104e 0x16e2158288807b 0x3ea07bc1d9046d 0x10406f40fb8752)))) (q (q (q (w 0x30c10286df1392 0x81c0b180af0152 0xf420281c70186 0x10601e80c301b6) (w 0x81436f82f106ed 0x82e56a803c835b 0x9bc111841b0219 0x9240d64237836e)) (q (w 0xf7a0d6c237007a 0x9240b182050dbe 0x199c05580a7007a 0x106c1058237035a) (w 0x1caa055c26f0446 0x1efc05581ad86da 0x209c21d804104de 0x31c015858a8083))) (q (q (w 0x79c0f48a49161e 0x81436f820711de 0xae414a40ab838e 0xa1c5a640c78372) (w 0x82e3fc85288373 0x106211bc0130cf5 0x8da13bc01d0032 0x52c41342378032)) (q (w 0xdb41b1871d0f86 0x43421a80f3007a 0x12ea0a5c81d021b 0x52c02083af06da) (w 0xef20a5c5bf01e6 0x1fa455c866f073a 0xdb40308b110ada 0x209c087826f0a2a)))))))) (q (q (q (q (q (q (w 0x3cc020810d0952 0x6b441385650b7e 0x3cc2df88710296 0xa56126803c8527) (w 0xa54413856500e5 0x52c1498387035a 0x9bc08684a9021e 0xf44fa865c80e7)) (q (w 0xd8c03981e30a7e 0xe741d182768297 0xf44fa80728527 0xa5e5c78354852b) (w 0xa561b182950cb9 0xdac38f87c30081 0xdb401e843b0083 0x1a5c35842b9852a))) (q (q (w 0xdb401e80730572 0x2b3417e80c68573 0x6440f0818d1102 0x78c0a5800f0a42) (w 0x10bc02a801500e6 0xf9414a834906da 0x1fcc01e820509e2 0x58c1b5871f13a6)) (q (w 0xa540618073038e 0xdb439084a9007a 0x10435840558572 0xdb4390842f00aa) (w 0x43415c803d052a 0x71c3c3865a807b 0x156111826e8083 0x1ce22f8123129d)))) (q (q (q (w 0x20f2063c2490b11 0xc3c137410d8a0e 0x52e1e68b328247 0xdba0c8c71704dd) (w 0x1a3c2e141e19752 0xa5623c84548447 0x9ba0a6c4370299 0xb3c0fd42b99092)) (q (w 0x7660ec826e83f7 0x27ba15ec38907a9 0x2b440842bf8ad6 0x14a40ce8aaa859f) (w 0x7dc0c142d3833e 0x4ac137418382fe 0x7fe0ff826e8257 0x9ba10cc21904dd))) (q (q (w 0x87c13741fd83fa 0x806100826e843f 0x9ba101c20304dd 0x2d413740b38166) (w 0x7de0fb826e816b 0x9ba098c13104dd 0x754137421d843a 0x4ce099826e83ab)) (q (w 0x9ba09bc13704dd 0x78c11441398272 0x8960f182248453 0x90a09dc1e30275) (w 0x7cc137424383c6 0x7e60fc826e83e7 0x9ba16dc87904dd 0x1fa4137430f908a))))) (q (q (q (q (w 0xce6465826e866b 0x9ba1adc8a904dd 0x17541374383931a 0xec60f18a1a872f) (w 0x9ba1ddc5a304dd 0x1eec13743d78ff6 0x106e527826e8833 0x9ba215c1e3148d)) (q (w 0x2324137442f9176 0x10ee45e826e886b 0x9ba21ec99904dd 0x1efc137445f9496) (w 0x9c6138826e88f3 0x9ba23fc1e30a7d 0x22413744838b26 0xa0e0f182828113))) (q (q (w 0x9ba0fac1f504dd 0x78c01b44958f72 0x286050826e806f 0x9ba0f1c23f04dd) (w 0x11341374085810a 0x1136257826e847f 0x9ba07bc0f704dd 0x129413744ad8daa)) (q (w 0x60e0c1826e894b 0x32e06880cb0c49 0x13d42b1848f0abd 0x123e34187b484df) (w 0x25a21ffc35b07fd 0x1c441f944af935e 0x6d4587433d867a 0xfba25dc7fd0b16)))) (q (q (q (w 0x11041fd43ef833e 0x4ea135c26b08e2 0xb4423441a7834e 0x13c6295852908d3) (w 0x100a281c0bf0f69 0x2ada290c4470266 0x47c23440c7818e 0x11a60c48a8b14ae)) (q (w 0xf5402dc3ad00b5 0x14be35986b50ca2 0xe94522846f07f1 0x197440b873a87f3) (w 0x14de05282468a6b 0xad615a822d0535 0xec41308313042d 0x9b416b8331046e))) (q (q (w 0x2b5437842178882 0x192400386be8763 0x14fe00386c08a7b 0x19c31745458c96) (w 0x151440b865101c2 0xe1c1978109014a 0x1516182831f07b6 0x29143e981a707f5)) (q (w 0x11041368545054a 0x48a0d3c3130636 0x6400e8a9b04c2 0xa96189831b054a) (w 0x14fa003c0070ca1 0x29447b80070726 0xe1c0d382a51386 0xc1413682d707b6)))))) (q (q (q (w 0x24540844007863e 0x19042738067073a 0x141fd86b30162 0x1104136800708de) (w 0xc4c18d831f06c2 0x2abc052850e800f 0x11040d3c24700cf 0x1c099811704da)) (q (w 0x69e13681a6854b 0x1952033c06703d9 0xf6c1c9865d15aa 0x21ac1b08109014a) (w 0xb1c29a450f843a 0x21ac29b8108858f 0x110415281850a1e 0x9b400382a7060a))) (q (q (w 0x143e1ce83f8854b 0x29ac290823107f5 0x14de220826d08de 0x5d44ed84bd0a41) (w 0xe1433580e70332 0x2a6c1d787750a36 0xe1c1d385370e76 0xb5c1f483db07b2)) (q (w 0x58c189831b060a 0xa941368007154e 0xcbc11b400786c2 0x110412342378662) (w 0x14743a4826d10fa 0xc4c11b8007054b 0x14de1b483610636 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2435208932700509487108),(2,16979533911),(3,72846230186438000953466977),(6,558512881160347676),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(17,1946370053),(18,180229),(20,1459222910895161353),(22,3320765255824727097365),(27,92370050850869),(30,2040039),(32,13422223413),(33,56631627628551),(34,391858250309730311),(35,77380661434360920393834616),(39,504435047055818768),(41,126457260597391),(42,136901614182452),(45,4612122919823884173341),(48,1139536063473451095),(51,8449554652190030077988),(53,27204004155151489599815698),(54,80273342496881),(57,508963389520125997),(62,13221855373),(63,1148550411634647238),(64,15436882022),(65,77380661375799829842026646),(66,1031425481684066356),(68,77078356174431381487894580),(70,56630687965263),(72,27112906807),(74,2089338273618231851875091628597254),(75,9076843046386605293731),(76,17047003262),(78,1107986124787589149),(80,127008962437172),(81,118210050556051),(85,454911394811650086),(88,981902380337037398),(89,10000425012),(90,10000310324),(91,67625804152854),(95,69827176439887),(98,1134975282328559671),(99,3689596536913356169220),(100,68727664844845),(101,963870935705747542),(102,37782953708079925550268453),(105,9076798001593970188423),(108,68726725320772),(113,631424986791600399434116333730),(114,900789752851865687),(117,1031448572972048548),(118,81001424457387480145149968),(121,2039904),(122,1035883996099551272),(123,103365100068916),(124,127005875388551),(125,53332421566486),(128,37783101264014817108353028),(130,140754602025055),(131,4169356010113514840086),(132,1031445275041407124),(133,15053052124237509705757),(134,138004615110748),(135,1966243),(138,68726724927508),(140,67704015326503436158517303),(141,56631627194409),(142,2435208932701918887942),(145,63475837256996001871011892),(147,10773132750418941878276),(148,10773348923201055662084),(149,95119098552372),(150,1031446924644434117),(152,92919806599220),(153,125905424130100),(155,125905692565556),(156,125905155432500),(157,774711505958502453),(158,59380405968901),(162,4685864844176442761222),(163,56630687752199),(164,4169261428472281219078),(165,1148540514217558056),(166,1148550411634614473),(171,9076694401208206672007),(173,309519165554809381751292477444),(174,1026874047126208553),(175,139102583545977),(176,1035923583082487942),(178,1022417732069793942),(180,140754603131099),(183,1022438074845929508),(185,117653515968533),(186,54979138486301),(188,9445818463005819134151),(190,26576134236),(192,9408961009155191931064),(193,8560050449807723003956),(195,76473708756679523212951740),(197,26911129644),(199,138550814466100),(200,846777896961876020),(201,77380144857964064479436973),(203,1148536114761842854),(204,102266259734690),(208,59926940852244),(209,1148550411634647175),(210,1139547610224590935),(211,70126147092300682163036196),(212,16712073257),(214,16913473660),(215,4169428079253163270173),(216,62129320009773),(220,1148544912465666193),(223,123315045723610899588677698),(230,4848070368971887026478075889385639),(232,1010278759882413210262051504157),(233,990388907281733631615105925138),(234,12282388532),(235,3556933637),(236,12013690932),(238,968375087236694163),(239,459410047710330919),(240,74961665948361610571128980),(241,9335083923479846879284),(242,6308945939),(247,4686036006804967399511),(248,572019281995980887),(249,103916265316404),(250,9408965501757622247476),(251,101715899752500),(252,103914923008052),(253,2576175535807002431219625127002156),(254,846777896961998900),(255,828760198978109492),(256,846774597487591476),(257,846777896022474804),(261,68726725320740),(263,572025878663061533),(264,101167352037526),(267,596756317982457017844045479989),(268,1107986675685048372),(270,101717107875892),(271,136901614297140),(273,2435231450699250442246),(274,136351858475061),(276,136351858360373),(278,1085494519158907081),(279,56631157776391),(280,1022438074846847029),(281,15302664292),(282,1130507421997170850),(283,14161658060),(284,4575283477620034322476),(285,508967237811183693),(286,999917328870719671),(287,7932928714642998607924),(288,131949919002691),(289,16912982069),(290,8214690355266556165292224770646037),(291,8560320682276428357652),(295,108312969494662),(296,16107044960),(297,80273342496835),(302,887298196832829572),(303,896305396087570564),(304,950348591616016516),(305,124804368744580),(307,178125984538628),(309,1085493419445952713),(311,77078171666487937781727454),(312,8560320698774203703348),(315,131956026753228),(317,1026944423790420100),(320,125351036887080),(321,616566985794377865345715175477),(322,1468229558850871302),(324,4612122917074501124125),(325,563017030879158349),(326,16711975012),(327,8389435437),(328,3691421701),(329,139104328851662),(330,27113021565),(331,252566065176379990021716885508),(332,1035942826683719814),(333,1035945575865442438),(336,140204243116195),(337,38387564173825980792061981),(338,596756318203831455872805765173),(341,4169369527510876307511),(343,139103590449315),(345,1837518131225526338),(346,72846230204450200440332422),(347,923326993851793540),(348,136901479809076),(349,932334193106534532),(350,68725987065947),(351,140204444623055),(352,986377388634980484),(353,119860593524899),(355,76776087668365755154866204),(356,563017031214809165),(359,3557138461),(361,8389042221),(362,38386604803493419099930628),(363,15369576611),(364,2039971),(365,1153058409375260724),(367,9150693046684860334230),(368,123704857116804),(369,68177841807427),(371,69827377635407),(373,55617339782623201728381015),(374,38387453479846891496267846),(376,27448000556),(377,77380587629366377950445736),(379,12027772588649064611918),(380,118207298977924),(383,68727664648261),(388,563012082606710829),(390,2435231450698512121860),(391,828760199582089268),(392,12396716474023572766736),(394,110621398517234025747955790),(395,563005484932964393),(396,1031448572972048517),(398,1148550411634614491),(400,1085494519158874285),(405,51682885427238),(409,3557064723),(410,1139514621251829812),(412,1148519072331382836),(414,14647831753209508339741),(415,4612100399076565696578),(418,37480131907818066910134300),(421,1143983582974058589),(422,67076786634811),(423,140204713058509),(429,1022418281489924148),(443,15053106176229332672578),(444,896272956534480937),(449,81922609283100),(459,136901479686196),(460,454905347363381254),(461,123709890871496),(463,30830929205964564332994566),(464,3557064733),(472,1116992771199787028),(475,237713202851742579302571491332),(476,14429896758),(477,1031424931324395572),(478,119860593524936),(479,3320765255824525705233),(480,5152356036069617338078157078266064),(482,131955757334569),(488,311994743623349224523654709292),(489,563017030140936269),(491,828762947757178932),(494,3959857172),(495,277324865371733250461942300676),(499,15436906723),(503,6778798125),(504,139102583849081),(505,14647106643979600633874),(506,110621361578704934185582662),(508,596757225082708654579682754764),(511,70126147029240944149037108),(512,131951194325124),(515,9408947485154250383430),(517,127558852305022),(521,140202699489376),(522,991299),(523,77380661380303427321823394),(524,66498668616648500001685556),(525,990907379896852532),(526,391851654179504150),(527,1040457421426180148),(530,16912982191),(532,1148554810352246968),(533,12685008949),(534,463909248217456662),(535,1130504673821900852),(536,18777313049618029778230659852965822468),(538,76168451630363331237691444),(541,1040432681274490932),(542,77078356138423477672886324),(550,8560320677882342178868),(551,9150634525732254580777),(552,297267814727917574),(553,3763397024007076503558),(554,27113021484),(555,47832446869511),(559,1031427681043161140),(563,69827377799213),(564,110016861775403971802210345),(565,1842020080779862036),(566,77077212179042539022336070),(570,74357756485896009057452200),(571,8892402627796627202221),(572,9408979025202364358708),(574,572004985861382173),(575,139103723774005),(576,9408947493956248854598),(577,8449514110450488377396),(583,309515538519069105834361831468),(584,549493036112060435),(586,103366442246196),(587,4612122918174818156610),(590,62128917159965),(593,1031445274436993171),(594,1134989028707237940),(595,163423802734129352690551111686),(598,990907380232396852),(599,38386973864502624181043244),(601,2031683),(604,1148555906038005812),(605,26296719418056317004201988),(608,1080932088410931287),(610,968389382498730167),(611,1080982120351064196),(620,572025875709927444),(623,109959552180277),(632,13429792702691701194796),(637,2751700997),(641,314473645795058552066193965100),(647,626470506219354898182767755468),(648,240189082819664412155597766700),(649,307038449662306733038468874268),(651,1139537163924217958),(652,3557105669),(654,1139533865389334624),(655,1139536064412590180),(656,8707894637619649519668),(658,3691323399),(663,67707741861556244521173032),(665,9371765697909122326582),(666,1135024760351801397),(667,8892362082755126698037),(668,1842008535035191302),(670,1116985076229275668),(681,9482775003198496850098),(682,563012082741321764),(700,1126035161940942995),(704,47834259308599),(706,463918595073040425),(708,26105823276),(709,1823994134176776196),(710,1842008532686258180),(712,19948751844240868136501252),(714,3252489),(715,3350793),(718,3318029),(719,508963389520404559),(724,3252517),(726,3350821),(730,1148518522240155798),(733,26374258732),(734,14646976032994075500562),(735,2039894),(736,1751949738305486914),(737,27112456236),(748,69825498636367),(750,8389361709),(753,3252551),(754,3318087),(756,1824007332343414850),(758,1783474935697080386),(759,9076766459352336187558),(762,53332421566493),(763,77078319285482021289984222),(769,1153061708514468047),(771,1026900988382969956),(774,109960961769604),(776,1134987379439861884),(780,1143994578694602878),(786,963850593599782998),(787,819735405523927094),(788,1035908187637710950),(789,1008886589873487968),(793,657604719426961424),(798,16710541333),(818,68725986926609),(827,138553499295951),(833,68726255394893),(835,9150490359409638965264),(839,1823994134915096582),(842,70125372288514438923477063),(843,55529028624425),(844,1117012568181407864),(845,3320765255824727097348),(855,4132570628149905670188),(879,1491011),(896,30528992912474685579935780),(901,123616465476733269268643844),(905,1116972980930379896),(914,6567788570250572120092),(922,110621361578709332366499878),(929,62129789599789),(935,441403896880578610),(940,572025877991931983),(946,62128917282893),(947,98531217857769513719308294),(948,1148550411231920273),(958,140203907670241),(959,1071984270166614182),(966,1148557009912430812),(967,140204713124062),(968,60480052568134),(970,70126220757660545743331415),(972,1148553160883421371),(974,1148519072331612310),(975,9335137994716479037636),(976,571983915489803958286568579094),(978,69825498636368),(986,3320765255824525705260),(992,47832447229981),(995,68727664812061),(996,122609976541310),(997,3691421716),(998,1135045109840847052),(999,8523849820),(1001,1044961022799585444),(1006,572010484829143110),(1007,1652870546503336002),(1008,15100985398),(1010,8560194581487600410695),(1013,1044961022799282309),(1014,15905824890),(1016,68725986951197),(1019,3691421732),(1022,5839044627),(1026,8523224525002107052182),(1029,255035597508882017680829546517),(1030,1148555905367113890),(1033,16711598134),(1034,30240126844950),(1035,68725986730013),(1036,16711598207),(1039,68727664943149),(1040,1237000),(1043,17047691390),(1044,13423263871),(1046,1787965337157812228),(1047,2751643665),(1048,38387896282777701094899756),(1049,1237012),(1052,819723858168168501),(1055,26575585324),(1057,1122324),(1062,140204712976609),(1063,1148555360443678939),(1064,140204243271899),(1065,14966071388),(1066,3763397029504903077894),(1067,1126003273486491802),(1068,1220630),(1070,15053052124237241393218),(1074,121504558489687),(1075,1148550411634647206),(1076,1135007168165494837),(1077,14831853648),(1078,3557007382),(1079,572010484829044787),(1080,69825498677335),(1081,16711942240),(1083,60480052420678),(1085,495452589698629654),(1089,60480052568102),(1095,70126147164369276082561146),(1097,69827377872990),(1098,68727664943205),(1101,41786072432646),(1104,572025879736934494),(1107,15099928597),(1110,69827377856604),(1111,277331515718263861816842534956),(1123,56631627399206),(1126,56631627620431),(1129,77380661402831873436385442),(1130,1153061708849987707),(1131,77380661380308377741394082),(1132,1130533264211607716),(1134,633902378359595188227398795426),(1137,495452590638030889),(1138,69825498669085),(1139,1148555358832615535),(1140,1153061709319749847),(1142,19949194611137382822494212),(1143,47832447107091),(1144,1761308),(1148,1040432681274720422),(1150,68727060865060),(1151,572019281996062790),(1153,110016824881920224040419396),(1154,508966137896763471),(1157,69827377897573),(1158,72846340826363998915141768),(1159,8389361723),(1161,9408843900169905340502),(1164,1148557009912471759),(1166,68726255485005),(1167,69273125306412),(1169,279804977871408416812782010404),(1170,33853243727977340482371600),(1172,69826371084375),(1173,27112456233),(1176,1148553160883462366),(1178,56631627382820),(1180,243222970603241490),(1182,1148557009375445207),(1183,9298127387684947132540),(1184,8389402715),(1185,68726255484973),(1186,9408924974859943542985),(1189,1139547059999326328),(1192,56631426293839),(1198,59380540940356),(1199,16107888752),(1201,118209782366374),(1202,936831745352892552),(1204,4685878361574743752748),(1205,120960709066900),(1207,9150670547930928717944),(1208,38386900045993434564476972),(1214,68725987065885),(1216,16107970672),(1217,124809335308436),(1218,633902378211985201893505482950),(1226,4685981960860659916841),(1231,109959552180317),(1237,15905824860),(1238,88255311515560969450618884),(1239,6510329933),(1240,101167352037399),(1241,1035950524204638342),(1246,896317493198635143),(1250,1153061709118619743),(1251,1139547611097129129),(1252,30830043550556200395390980),(1253,8560253110688288637014),(1256,74357424237336549335089320),(1258,68725987041367),(1259,5839020087),(1260,9224480049372071608498),(1262,9408924972109151125670),(1263,69827377520690),(1265,9076883578784056991945),(1266,9408884439714182586569),(1267,69825498636355),(1271,140754603090127),(1273,1062977070777835684),(1275,123153825849411),(1278,1080994217999245484),(1279,9076838537839242788999),(1289,1135039063399170237),(1290,2140065531122126479366),(1294,1148555359906676919),(1296,968374537145335958),(1297,1148557009375502556),(1298,9335174032860353724600),(1302,12012920868),(1304,1008926177124515936),(1305,88859848212345678522023942),(1309,391858251249369095),(1311,31133160660864922755940356),(1312,27112431657),(1313,495452587550883862),(1314,124809201172684),(1318,14610258207774461231170),(1320,124807187751066),(1322,1842020080779714564),(1323,8389492795),(1325,3763541157889266212870),(1327,463922444504588329),(1331,1148555360443678815),(1333,9335137994714801275044),(1334,10773132750418941878293),(1342,1035941177416278183),(1343,8523849836),(1344,77078356138427326098120900),(1346,34156176249234388490403898),(1349,3959857188),(1350,4132561619851005083692),(1351,9445818463006825775311),(1354,98530332310453589293457414),(1355,101167352037511),(1358,1823994134915104774),(1360,130853629116561),(1361,391858251249393671),(1363,1085493417432424617),(1367,68725651185700),(1370,1476534279),(1377,1008906931979452512),(1380,1116993323036344440),(1384,6382978816356022501434),(1385,74357830281905344559308966),(1386,5838921748),(1389,1148554259388268664),(1394,240189082819655399455563235332),(1398,463924093772226582),(1400,1085493418036633764),(1401,1148555359906554039),(1403,1112516666678870180),(1405,463924642386616327),(1406,1135007721545826428),(1407,8560226109437797523465),(1417,596757225156310956348273868950),(1422,1153061709319946447),(1428,77380661434359820815483054),(1429,5838807047),(1432,140202699489480),(1442,70125372315538792245166215),(1443,138000991568022),(1444,1139540463332327612),(1450,27448451130),(1452,124806919282838),(1460,16711745632),(1461,15033368672),(1464,454899849805070342),(1467,136352931709024),(1468,16107765801),(1469,136355548954665),(1470,11275272232),(1473,252569087675446006927650267140),(1474,391849455156273181),(1475,17046683744),(1477,15100870696),(1480,1843228),(1481,786460),(1482,127008962584740),(1487,55528894136325),(1494,27113021553),(1504,2271852729299684337513170236153862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2737701 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9422b83b70975 0x23bc19580c301be 0x5fc10e813f0dce 0x110429b8133030a) (w 0xc7c32186ff054e 0xd8451883710e5e 0xc6c1898237000e 0x6ec32142a786d2)) (q (w 0x8dc00386b5063e 0xa9c1b4831b0626 0xda41b082a4800f 0xaa402c8182854b) (w 0x106c059862b00de 0xda4220826d0212 0x60e1c3852c80b3 0x14743a4800700b2))) (q (q (w 0x148422c836906c2 0x2d1202cc2a504da 0x612153c2bb00de 0xaa417d8a1d044a) (w 0x85c09941858932 0xcbc3e9826b0632 0x166220805909ce 0x8960b484b5109d)) (q (w 0xaa4026804b0435 0x1e6404381988097 0x13624c83cd0606 0x138428d826b1461) (w 0x104c23884c2810f 0x16d210dc4410ac6 0x86c24d81cd1042 0x17414f804d010e)))) (q (q (q (w 0x2841b4844104da 0x55a0e6c2d703aa 0x1384447405780ae 0x101c24085630832) (w 0x15c14d89b30932 0x1d040e682a904fa 0x9b416b80a103aa 0x1d2439780070882)) (q (w 0xda402c83610a3a 0x10b43a04157854a 0xb5c026827d050e 0x30c02c86b5000e) (w 0xd8439781570dce 0x121453341cd86d2 0x1d040a18a430656 0x13b210dc0c30d6a))) (q (q (w 0x9c411b825f03b2 0xf9411681a300fe 0x1b9c0e680870436 0x1cbc22082d702ae) (w 0xa9402c836906c2 0x11cc09b840280ff 0x10b457f816c810f 0x1b9c3a080c30286)) (q (w 0x2bdc27c84f5022e 0xd84397800700fe 0x21c1b480590d6a 0x1661368441054a) (w 0x1fb203fc7ed07f5 0x14743a481378a12 0xda41b080590e96 0x1c1b685770992))))) (q (q (q (q (w 0x16422083610a3a 0x2bfc208405986d2 0x2e0a0a1c14302da 0x23bc103806509aa) (w 0x14aa0abc0c302da 0x2dc4168a4d071e 0xaa413e83590ffa 0x81436f805d00ca)) (q (w 0x50606f81410186 0x9b40a1875f02ae 0x1402c80070882 0x1a543fe41438186) (w 0xa243fb88ed03ca 0x36c4a88025028e 0x3ec0a186b90d82 0x1410286df00b2))) (q (q (w 0x9b422080070186 0xe7c145875e8287 0x160410380fb0812 0x134426584d30186) (w 0xf8451d83fb08b2 0x9b40a184d309a2 0x50e00280590882 0x81c26a86950b01)) (q (w 0x158a0abc0c30656 0x1b0c0a588dd096a 0x3140ab80c30282 0x1f4c20184e108e6) (w 0x50c08b8af715e2 0x1c220826d05ae 0x316002824d00b2 0x264433813f02ad)))) (q (q (q (w 0x110413680c5172a 0x143a062c24d000e 0x159c51184bf0602 0x9b4237834f1502) (w 0x24c20a0c3690882 0x114432e414389b6 0x81436f86b30a4a 0x4ca062c0c506c2)) (q (w 0x50a0a5c1170fee 0x5b624c8157879a 0x100c27082250162 0x52c57b8af10fa6) (w 0x9341b084410e7a 0x2912058c26d018a 0x2bc4201816d044a 0x9b427084db0882))) (q (q (w 0xd520b6c0c50296 0x149c26680b70d2a 0x100c22c80c3000e 0x1dd4220826d0132) (w 0xd2c0588005049a 0x93402c816d0eea 0x85a058c0b1000a 0x52c3e9416d865e)) (q (w 0x2c605880c50882 0xe04071824310ad 0x7b2062c51b06fa 0x1408b814b82e6) (w 0x5ce1b0826d14d6 0x1bca0d1c5770991 0x17c57241cd80ce 0x941ea82e5124a)))))) (q (q (q (q (q (w 0x3ec19983db01be 0x126452282c50a6a 0x3140b284c30172 0x100c08b81a3039a) (w 0x110425482d707f6 0x2c4003836906c2 0x9b45538337070e 0xdb402c81730966)) (q (w 0xfdc51684ec80bf 0x11c419b81170f9a 0x5961b4817300be 0x22b40d1c8710e75) (w 0x7340b284f90132 0xcdc1c380b106c2 0x17c22c805902e6 0xa7c0264165822e))) (q (q (w 0xdb40628a45030a 0x205c3ba404d89c2 0x14d41ea83af058e 0x1361c38361009a) (w 0x1f4c026852d0de5 0x1164238816515ee 0xb5c553817300be 0x164003844104da)) (q (w 0x2bca026c3870162 0x17e0628a450932 0x205c456866d09c2 0x17c3ba4165870e) (w 0xd840b2873b10ca 0x1164239886909c2 0x2bc453587d30806 0x164220826d05ae)))) (q (q (q (w 0xda433b405f8162 0x824106880482cb 0x14d43ca84fd13b2 0x594009829b06fe) (w 0xad419b80590132 0x110413680330552 0x4ec0078361000e 0x192a0b2c04d00be)) (q (w 0x259429386c1105e 0xfec10a84590172 0x50c11484e50a0e 0x4c17e82fb0ac6) (w 0xad40b284f9018a 0x4ec00780330552 0xd84220826d05ae 0xdc1b68387000e))) (q (q (w 0x274201bc04d00be 0x136c062c4e90452 0x634190847307f6 0xdb4220826d006e) (w 0x140a54037809a 0x17c08b8361006e 0x1b940028868806f 0x2c402c8361006e)) (q (w 0xd8429986e4806f 0x1361c380b100b2 0xe1c45684590991 0x100a02fc3870346) (w 0x2643ba814b9356 0x17e2bb838700be 0x4fc20784850985 0x136c1f080cb05be))))) (q (q (q (q (w 0x1428b83fb0272 0xeec02f846f14d6 0xdb41b0804d0142 0xd0402c800706d2) (w 0x1361368441006e 0x121417b85e302f9 0x7d202fc3e10286 0xe9c02f83fb021a)) (q (w 0x1ccc1ed83d505ca 0x7d202fc0a10e76 0xdc19b83690f9a 0x11c4003804d0282) (w 0x138411283a4821b 0x50427c8369021a 0x436238804d000e 0xb9416583a9115d))) (q (q (w 0xe1c1ed83d50bba 0x11b20b2c4a90306 0xf5457e83a70d2a 0xf8409c81650ebe) (w 0x17c08683fb0806 0x110419b838707d2 0x12cc1b080a104da 0x1340a08059006e)) (q (w 0xcfa01bc36d000e 0xf541ed83ad0752 0x1c0a086f30dbe 0xe1c01b83610dca) (w 0xde02680590162 0x1b7c32a805b12f9 0xd8437280050de6 0x91a026c0590162)))) (q (q (q (w 0x16e052844104da 0x4ec3e9822916b1 0x13457e836d0882 0x19aa02fc0070282) (w 0xfa402f816302ea 0x16e02d80070282 0xf1c1c280e701c5 0x12640a1405f8a36)) (q (w 0x1f4c15480131366 0xec0188b9515e2 0xb5c02f805b001e 0x1c1b0844104da) (w 0xc6026833b006e 0xc8423980c507f5 0x1104136818d154e 0xc402684f906da))) (q (q (w 0x12e02b804a8063 0x9f402dc86f03d5 0x5c4108405f8a6a 0x26c02f82a902ee) (w 0x45c1b080a5000e 0x164018809908de 0x9b41fd84730276 0x110402687d30076)) (q (w 0x97c42182a880bf 0x29400382d700be 0x11043e9803b04da 0x16c0d3873a80bf) (w 0x17c03782a904fa 0x26423784730276 0x1f4c1fd81170076 0x164003844104da))))))) (q (q (q (q (q (q (w 0xd84018833b014a 0xdc13682308077 0x13640fd405b8076 0x295c3368663115a) (w 0x2f041ec405f902e 0x239407085d9135e 0x98a037c3af03ca 0x1bc335409b8096)) (q (w 0x1dd43af83af045e 0x14d2037c0a50e76 0x1164259806f00be 0xf9402d8a6b0806) (w 0x9b405280310076 0xdb41b084410952 0x29fc39d403180b2 0xbf450e80990fba))) (q (q (w 0xcc154827d1366 0x116423789e3001e 0x138c192823702da 0x1f4c1fd826b09ba) (w 0x9b401889830212 0x16400383610882 0x982018c04d006e 0x9c426e83310096)) (q (w 0x1c16b89830212 0x7541368441006e 0xaa2019c04d0062 0x2bdc02e81f7137a) (w 0x1c068804b01c2 0x2940ea826d0882 0x12940188033009a 0x2d2201dc0330062)))) (q (q (q (w 0x11bc53583fb03f2 0xc401b844104da 0x4dc04c40598066 0x16e26d84f907f6) (w 0x7dc02d88330431 0xcc052826d0882 0x16401d804d0062 0x2bdc04d87d28077)) (q (w 0xcc05980b50076 0x1c026803103aa 0x12a003c44104da 0x1f4c274826d15ee) (w 0x21641ff40318882 0xa9c11280188067 0x9343b98033044e 0x3c01886f10186))) (q (q (w 0x1c39c82d7002a 0x2bc457b836106da 0x1f4c270826d0806 0x48c0a5400f8882) (w 0xdb40038747001e 0x1f4c273826d06d2 0x21c43b9400f8882 0x156c3d28772802b)) (q (w 0x13841b0873915ee 0x100c25e84b7060a 0xda41b680070e8e 0x9b422087d3001e) (w 0xc6052853c801f 0x8dc018886b0211 0xc1418f831b0626 0xdb400383690e8e))))) (q (q (q (q (w 0x1dca018c00f0266 0xdfc33481f5041e 0xda43a38337074a 0x148c1b0836d0e72) (w 0x7dc25187128067 0x2b2427c83390096 0x1ce41ea83af0ee6 0x4e4136844106c2)) (q (w 0xdb4003874703aa 0xc4135803306d2 0x19a2019c007001e 0x1d1c019803b8726) (w 0xce003836d06d2 0x2872026c4750985 0x1d1c22083c110a6 0x1c1b684e106d2))) (q (q (w 0xb7c04f8a5080b3 0x155c24d80e302c2 0x7cc02c84c90aee 0x12c0918713009a) (w 0xda41b680070e8e 0x4e4291826d010e 0x139c27081d50142 0xc401984db07ee)) (q (w 0xb5c220800f0266 0xda401d87468063 0xaa2019c00706da 0x1d7406f805d06f2) (w 0xfea025c0c307ca 0x1afc019804b1356 0xc4378800f0266 0xd8439c826d0882)))) (q (q (q (w 0x1922019c36d000e 0x1afc019831f105e 0x1bc4061800f0266 0xdb41b087390062) (w 0x7e42a1400f800e 0x50400a40318212 0xe1c00ac94b0626 0xfec27084e70062)) (q (w 0x3c3b8846f14d6 0xda43a3844104da 0xd841b680070e72 0xda400a8746801f) (w 0xd841b680070e72 0x9b40a54015870e 0x543b883870882 0x2aba018c36d000e))) (q (q (w 0x543b88031022e 0x3c1b68007070e 0x133c273807e802b 0x110413681e700ce) (w 0x5bc1fd4031801e 0x9b4018877108de 0x3c1b680070882 0x3a018c117002a)) (q (w 0x1c5358771022a 0x294201845906da 0x110401887d31306 0x1a1a003c01504da) (w 0x6f4003876b0382 0xbaa007c0070ed6 0x29c2184015875e 0xce24e81d08063)))))) (q (q (q (q (q (w 0x1c2418b7b0d7d 0x1c5bd400f801e 0x1361b087388097 0x284c02cc3410401) (w 0x14ec02c405b85ba 0x148407584e900b6 0x166003826d0266 0x12e02c804b0d7d)) (q (w 0x1661f980a708d5 0x11ac05e83f30065 0xec410e86bf01b6 0x3c38880a50cd2) (w 0x1c3b583610e72 0x29541f981d0801f 0xce24e84fb017a 0x1274019803101b5))) (q (q (w 0x1ce438884fb1656 0x1afc003876b06c2 0x4cc07540318cd2 0x9b400789830062) (w 0x1dc2007cb770096 0x19a45bb800f102e 0x11ac59585388063 0x9fc43b83528067)) (q (w 0x56a025c3ad0912 0x38202dc22f004a 0x2bc0eb405f80ca 0x21b43344067801e) (w 0xaca03fc00f00df 0x29341ea838b0096 0x1dac3888669093a 0x11fc3ae8b77000e)))) (q (q (q (w 0x20b452a8031001e 0x3043888067017a 0xc61b0873900fe 0x19e356852f0d81) (w 0x19a03fc21f0111 0x19e1e786c10726 0x1942043c56f0c05 0x1ad4002834900ce)) (q (w 0x92c28140679716 0x14a41c78389033e 0xaf2044c5090f9e 0xb944be409b8756) (w 0x14ac28583db0512 0xd84358409f8726 0x19e5be80670d66 0xbca024c0491429))) (q (q (w 0x93c1fe40b18ae2 0x1be061806e818b 0x1454594842b0a81 0xb24125897081a3) (w 0x142440f84871142 0x12341da82ec81cf 0x56451040eb85ce 0x117c033410981ae)) (q (w 0x213c4898562821b 0x4e61b4871c826f 0x199404d85e90529 0x4ce09980668277) (w 0x10720a0c4e503f9 0x1084211827d027e 0x47c105414b8186 0xfc167800282b3))))) (q (q (q (q (w 0x56e05680e101b6 0x25720b2c0050cb9 0x1b920b6c46505fe 0x164159416f800a) (w 0xb2c1d68059949a 0x14ac285852d07aa 0x5c61c9806707b6 0x5720b9c8d90a85)) (q (w 0xd9431541778d2e 0x19c303834902ee 0x1104062879e82ef 0x98c200817708de) (w 0x9ec134860c818b 0x60e16b860c82ef 0x7a0bbc25d02ee 0xbe43124185902e))) (q (q (w 0x5c60b8801e831b 0x142405f809b12d1 0x140b886108137 0x18ac0b1818d04a6) (w 0xdb434f417182ee 0x183412e81710347 0x30c2da867882e3 0x69e08881130172)) (q (w 0x1740bf844b0c19 0x26c35381a701be 0x184406c819f08ca 0x9941298401000a) (w 0x181c12e8111049e 0x19c0c681770c56 0xb6434f409b82e2 0x183204dc25d0136)))) (q (q (q (w 0x60c12e417186da 0x13fc2f7409b8136 0x3141b386790452 0xd7c315815d0d0a) (w 0x19c08881130692 0x182062c09b055e 0xabc312815f0346 0x31630880c50136)) (q (w 0xd3c15089190585 0x93430c411189de 0x271c31381110227 0x31417c815f0d3e) (w 0x189a062c6110802 0x11244e384790226 0x10fc1fc41118802 0xdb408880610162))) (q (q (w 0xb04002869906d6 0x100406282b70576 0xa0c0d240618c22 0x30c436801e8163) (w 0x18405889c70c4e 0x98c20080050d32 0xadc16082bb0136 0xef200fc611018a)) (q (w 0xaec00f862506c2 0x7e06282b70582 0x32a030c44b00cd 0x13e40b440b181aa) (w 0x32e01e85f6818b 0xb2088c2550d35 0xf4137402d84aa 0x5de26e848082bf)))))))) (q (q (q (q (q (q (q (w 0x10a075c27f01d5 0x8d40a0404387c6 0x19a0a0c4e5061e 0x4ac03341838892) (w 0x63622280668257 0x19a0d1c44300cd 0x111c03341a58866 0x74621c8066839b)) (q (w 0x19a0f9c22100cd 0x1c4033407580ea 0x4c6098806680e3 0x19a0fac21d00cd) (w 0x544033414f829e 0x5560aa806682a3 0x19a097c12f00cd 0x54c0334135826a))) (q (q (w 0x15602a806682a7 0x19a0bdc17b00cd 0x58c0b0406782fe 0x5fe0b1822682c3) (w 0x109a03bc16300ed 0x1d4486416382aa 0x5c438941f980c2 0xdc247860682e3)) (q (w 0xa241c1834706de 0xf541ed83ad0752 0x1004129890f0bba 0x26c00f82610246) (w 0xde389862b0692 0x10820b1c4fd02c5 0x1004249840b04be 0x7a0fdc61904c6)))) (q (q (q (w 0x7440fd4185830a 0x135402241fd8802 0x18aa022c1e70732 0x6020c2c2e1030a) (w 0x11a40be418189de 0x2a42c5882d1256 0x2cac28c8617023a 0x13d40fe40338066)) (q (w 0x63c12f411d8c32 0x93431381f502c6 0x61400f852304c6 0x47608e840103a2) (w 0x13f40b1809704bd 0x10040e882f904c6 0x58e08889ac812f 0x614536802701c1))) (q (q (w 0x24d4014889a8403 0x175c0b180010402 0x94c2f485c10b56 0x5b41f18467030a) (w 0x47431480eb0a12 0x617c8625003e 0xd540f280c31271 0x419383b309ae)) (q (w 0xf8c0c2850908ce 0x189400f811d0c52 0x504276400185f2 0x36c130814f014a) (w 0x1e740c782130172 0x148c13181f509f2 0x18aa0a0c185003e 0x189c06180fb06d2))))) (q (q (q (q (w 0xc9c26b81c50282 0xbe4312801f0a16 0xb404a41418c1a 0x18cc3158ad50cca) (w 0x9f413f81f906d2 0x18340c2809b04a6 0x430c81410802 0x474314814707c6)) (q (w 0xb617c8625003e 0xbbc0b687df07e9 0xb443d80b706b2 0x50403682530186) (w 0x18a41f180010c32 0xbe4312801f023a 0x63c1b480368003 0x1834000862703ea))) (q (q (w 0x14040c2801f0a46 0x617c862502e2 0x247c192850d0699 0x250424b83ef0246) (w 0x94c1b4862b119a 0xf8c00f81850136 0x186427c81fb0c52 0xb630686070c4e)) (q (w 0x1004227877d06dd 0x40b882f90a02 0x24d204ac6190c0e 0x125c0b5838f0222) (w 0x69c07d80df004a 0x94c3158037119a 0x189400f8501030a 0xda4000817105f2)))) (q (q (q (w 0xb404a84370c52 0xb630384010c32 0x25c419381e503a5 0xf8c075816d0bd2) (w 0x2560c585c30a12 0x18ac1d785d90629 0xbc4311809506d2 0x94c306824b0192)) (q (w 0xbe4312818500da 0x181c016801f0a12 0x238c0828a5e805b 0x52c21b860c80db) (w 0x1b4314849309ea 0x189400082630802 0x63c01b406d85f2 0x1004036856f02fe))) (q (q (w 0x14040c2801f0a46 0x417c862502e2 0x181c0168113040a 0x4003860c8003) (w 0x9c0f540018802 0x19a00fc0af01ba 0x23a013c15503a2 0x56a016c07b00e2)) (q (w 0x201bc0ad03ae 0x2d64108857902a6 0xda033c1f309e6 0x12840af406d8e2a) (w 0x5544d887a080e3 0x23e015812880f7 0xf9404ac1350fd5 0x53c0cc409b834a)))))) (q (q (q (q (q (w 0x37609983d6816f 0x4161ab82e906a9 0x2892088c0b30001 0x60c0c041138306) (w 0x4d617a8178823b 0x4d609a8a8f06b9 0x5060e8815115a5 0x7400c80130001)) (q (w 0x6609783fc8027 0x8fa00ec13103fd 0x35e0fa815301ae 0x20e1e580d50105) (w 0x1e42097cb550565 0xb4411c87b505d2 0x158c24284b10e86 0xe9c10286df0492))) (q (q (w 0x16a4309414b86e6 0xdd43a741298252 0x1b6036866a82b7 0x1642094c12909e1) (w 0xf7448f4163836a 0x6440a7833482d7 0x7d43ce84c70426 0x1e20b8c4f703aa)) (q (w 0x127401180ef036e 0x2612011c0910b3a 0xeb41ec407989ea 0x17d424e82ab060e) (w 0xf7422d808e81df 0x16b41788a571516 0x114a047c37705a6 0x2ac52b84cd1546)))) (q (q (q (w 0x31c22d8309112a 0x1e2055c1c703ce 0x124c1e188d70326 0x1e62b7831d03a2) (w 0x31e25081511541 0x20a0a8c1ab02c1 0xe3c3b240838afa 0x146028815082f3)) (q (w 0x1120a8c13f0b69 0xb4c0194045823e 0xf640a583da8067 0xf541bd8022823f) (w 0x47c18382ab0716 0x148c27b865b093a 0x1c8c39385150382 0x14042be86e30dbe))) (q (q (w 0x1f2447440238e3e 0x267c1ed411f8a8e 0x52c4a0885c8297 0x1574283881f05e2) (w 0x151c3e484f70492 0x1b8c08f87270e56 0xd8438f80230dbe 0x27604e865a8047)) (q (w 0x8f450e82fd14fa 0x5c428a832d09ee 0x14040418023021e 0x197a011c3cb0046) (w 0x8a041c6ff006e 0xe74009402386c2 0x47e04f865a821f 0x6c00880170001))))) (q (q (q (q (w 0x7540fa801c8023 0xd7c0114017898e 0x8e41c86e68037 0x19520a5c4df0e55) (w 0x1040b8c6df006e 0x2720bfc3610083 0x5fc0aa836109ee 0x1740bd409d8036)) (q (w 0x3dc095819882f7 0x28e00880b30146 0xb601680f10115 0xb439381c10c7d) (w 0x27f413b8323070a 0x106c13a8039006a 0x61c05181fd0136 0x140403889ff066a))) (q (q (w 0xd8419684f70a8e 0xa4c28a809d0036 0x47c395402d8022 0xd8436f871f06c2) (w 0x127c0af402d805a 0x5a016c01b005a 0x77411f8097016a 0x5e0aa81f501ae)) (q (w 0x27400b835f0059 0x203200bc01b06c2 0x124c06581430282 0x27c32a401b8022) (w 0x47a01ac6df005b 0xd8436f872b06c2 0xd8438f8017127a 0x2d1c04a893e8073)))) (q (q (q (w 0x126c0a780e30286 0x440d1893d032a 0x154c1f0840c80e3 0x6642b181db090a) (w 0x13dc20b8071101a 0x1c60088017065a 0x2560c488af14ad 0x68c03884730031)) (q (w 0x11b41f083e30eaa 0x9f400b893d0ebe 0x6619680d5047a 0x4a41f5846d0cc5) (w 0xf742868a570056 0x27c169891f1516 0x5c25482050a8e 0x8f428084b304fa))) (q (q (w 0x1c7c00c80d5065a 0x65a00cc3610072 0x124c0e881550efe 0x5e01c80170032) (w 0x33c00080b50039 0x7540fa80d70432 0xd7c27b8039002e 0x1cac49e8b78802f)) (q (w 0x47a00bc361002e 0x5c1b080198dee 0x761b0871e802f 0x5e1e5835f002e) (w 0x8440cd81db016d 0x6941fe402b842a 0xee01d87708073 0xae008802b08a9))))))) (q (q (q (q (q (q (w 0x1ca2038c3c90259 0x144510409786c2 0x146029823d09d6 0x234a04ec0110669) (w 0x4421e40a38022 0x32e0088b12816f 0x1e203fc01100fd 0x14407e40118022)) (q (w 0xd8c04b407981aa 0xee23f803a819f 0x38e16882cd07d9 0x17b2078c27f11fd) (w 0xed444940f787e6 0xe3433440fd8916 0x7c40718968823f 0x1d4c07883e300e6))) (q (q (w 0x11fc3ae87290062 0x33c39c87110ee2 0xb4429440e38ee6 0x4ae2f48bac8253) (w 0x4aa094c5090251 0x38c3888129023e 0x38c07e876b0ee6 0x33c39c87730ed6)) (q (w 0x1cc388896881c7 0x3c43b980310ea6 0x1ce43b980310ea6 0x8ec5bb4073819e) (w 0x121c03980310ea6 0x1ce423f875d0ee6 0x1dac3b88729019e 0x1dc423f875d03e2)))) (q (q (q (w 0x33c39c87730ed6 0x1ce07187730f9e 0x2bc0548a3f06b1 0x36c054805a81c7) (w 0x2e41a8846c80b7 0x1bc2078c3a707c6 0x1be067873900de 0xe208fc0fb0689)) (q (w 0xec39c403987ca 0x116c296875d019e 0x1dc439480310ea6 0x1ce43b5875d08fe) (w 0x28fc3c8403b819e 0x1ce406d80af0152 0x8ec0188753019e 0xe9c1d48a1d090a))) (q (q (w 0xc43b885150ea6 0x33c39c876b0e52 0x21b4576811e8253 0x1c4409489af07aa) (w 0x295208fc0cf0e72 0xd1405682b3173e 0x4a41c586688253 0x12c01887530e22)) (q (w 0xf5406787390ed6 0x2b6c47384b08253 0x4a4162845d0616 0x1dc428a811f01e2) (w 0x1d4c3b580cf0e72 0x14a2078c7290062 0x13e41d3855d0a0e 0x1ce4388805b08b6))))) (q (q (q (q (w 0x15f40928101019e 0x1d4c07885230aaa 0x1dac38887290062 0xec0678739079e) (w 0x1ca2018c07300de 0xc43a3803b86d2 0x11e2b380468063 0x1c440038b710ea5)) (q (w 0x30405687290062 0x33c39c866910da 0x16e031858a8063 0x2774211829d1305) (w 0x18427c849302aa 0x1ed428687c680c3 0x6f40f9801480c7 0x1cb401e87230e4e))) (q (q (w 0x21cc01885bf0082 0x2c7414940418062 0x1594277803d01a2 0x1c7c0a580310082) (w 0x1041b680308083 0xe4c3e085328083 0x1041b5803080df 0x1ce28983d48083)) (q (w 0xc41b680cf0e39 0x13cc0f98504819f 0x30c436866c81a3 0xeb456880a281e3) (w 0x18f43e540a3874e 0x204c01841018062 0x60c06881018202 0x1bca068c0310082)))) (q (q (q (w 0x1bc32a411f849a 0x47c2b5824d0dce 0x10406885710aea 0x1bd2037c031019e) (w 0x3442b5806f01e2 0x1be06780410062 0x10406885710359 0x8403340f18062)) (q (w 0xac10a858b09ca 0xae1b687228043 0x38c06d4067807a 0xebc438838f057a) (w 0x2f4060802081c7 0xdb437b80e30172 0x1bc03381f309e6 0x21cc06780f10062))) (q (q (w 0x10401880d10aea 0xc4068856b104e 0x1c3ab40218082 0x10a4146406f8e5a) (w 0xdb432d40d180de 0x33c010847d0062 0xc2010c0cf13ce 0x8601080cf81e6)) (q (w 0x209a071c00716d1 0x52a010c0310042 0x31415f8013069e 0x404010856b06da) (w 0x8606780410062 0x19aa018c5170ebd 0x124207404182ca 0x118c0b54049881a)))))) (q (q (q (q (q (w 0x1b6002806c818b 0x116407a80390501 0x133c08b88950a52 0x1cca01cc1e903da) (w 0x1bd2067c761002e 0x1cea078c6e5002e 0x332079c775002e 0x224373406b80d6)) (q (w 0x26c56140cd8dbe 0x66c06480cb0e7e 0x1d0422a81d102aa 0x1f3c1688089048a) (w 0x93406685090a52 0x32e16984548137 0x1d2a066c0170cd9 0x198a07ac72f002e))) (q (q (w 0x71c4054101902e 0xe240358094823f 0x7245458a57121e 0x256066865c80d7) (w 0x33637d80170e31 0x1bca094c0050e91 0x68408a412b82de 0x43e1d1810e825b)) (q (w 0xfe06d803f01c1 0x5063ab80170e61 0x50e01b88f10cb9 0x52e39b80170edd) (w 0x820afc3650e4d 0x50e0a18165882a 0x55e4f2849f02ad 0x1b6010806d0285)))) (q (q (q (w 0x47a0b5c0370cb5 0x1f2c3fb819d0492 0x16a0b7c2050dbe 0x36c070803f017a) (w 0x16e1b286fa807f 0x137c40b83610cb9 0x594044417f80da 0x1cb20c0c06d02cb)) (q (w 0xf7a0c1c71d002e 0xa4412480a9011e 0x61616987cb13ae 0x8c04780610ccd) (w 0xdbc080866d0cae 0xf74052890f070e 0x247c28083cf0692 0x6040bf818505a6))) (q (q (w 0x8e0368021102e 0x1aa030c1cd13e5 0x5041f1845b12a2 0xe3c08b845900c2) (w 0x243c5458a570152 0x247c01080cd07ba 0xb4c0b781650306 0x86010802300da)) (q (w 0x6fa035c9e70111 0x2341ec4089871e 0x2bec06f408d875a 0x14e43858a5509a2) (w 0xe3c1c48089147e 0x23e04680a9015e 0x23c12c825b09ad 0x7241ee890f0a1a))))) (q (q (q (q (w 0x1ac169816f123e 0x8603680230042 0xe2011c3650cb9 0xe60418b91015a) (w 0x1ae254824101cd 0x197a047c0c50229 0x1ac04780ad114e 0x133451d40398072)) (q (w 0x71c05589c9103e 0x6dc08f406b93ae 0x205400f80a900d6 0x275c06187cb0492) (w 0x20c200fc039038e 0x7a44b884d50eb2 0x1d14125809b025a 0x29fc16885090dfe))) (q (q (w 0x17401340398f9e 0x1c1c386811701c2 0x2b401b83a102e2 0x7c12680391722) (w 0x1c640a6870c804f 0x198c00886668073 0x44393406b8cda 0x1c1a047c7230e5a)) (q (w 0x23c03580370072 0x8400f80270106 0x914065402780da 0x29fc16883690dee) (w 0x8bc00140398f9e 0x28ca001c2b10766 0xc3da8a3f0012 0x134c0e581250b62)))) (q (q (q (w 0x7a40f685bb151a 0x3ac12683dd025a 0xe3e78a7f05a2 0xc05680390cbd) (w 0xab41e84003803e 0x2e4401b817504ae 0x20c45383dd025a 0x8400f80270006)) (q (w 0x16c37b400380da 0x7e1af871c8013 0xc00480370046 0x1c7a001c0210106) (w 0xb44022400989be 0x5aa010c159062e 0xca011c3690dee 0x1c3401940278e06))) (q (q (w 0x1b40108027000e 0x1b400481430006 0xe00181bd0046 0x1972004c09f0129) (w 0xd8439d4021813e 0xa8c03940238e56 0x1db4243804b1252 0x284018872b000e)) (q (w 0x1c541d7824d0256 0x9e00180230692 0x7543ce808515f9 0x1c39540338006) (w 0x2bdc27089c4806f 0x9b40e687d300e6 0x2bb439581af01f6 0x1db401387750e2a))))))))) (q (q (q (q (q (q (q (q (w 0xf3c28080370afa 0xc09980230186 0xc45ca836e8073 0xf3c28081330072) (w 0x6f400180230692 0x7d201cc0370eda 0xe40958033037a 0x9c3ba80370eda)) (q (w 0x8e00180230692 0x8c3a483690e55 0x9e12681828047 0xce0118361000a) (w 0x35c06e80850221 0x1b8c00181d503ea 0x12c201bc3610066 0x4dc242840d0fca))) (q (q (w 0x1cf40e0864100ea 0xf840028737049a 0x1f4c22c847b09c2 0x7340308af71396) (w 0xfa41f8800704da 0x8c00280370266 0x26c406d40398006 0x37404e80a5029e)) (q (w 0xe409581f5021a 0xde0018023006e 0x1dc03e808b0205 0x1e402880570532) (w 0xcb413c8071047a 0xc0ea80d509fe 0x4d429885788073 0x3fc0ca83e101d2)))) (q (q (q (w 0x9f402981610822 0x13141e480d3060a 0xe1c1ce810f07b6 0x258c09f803912d6) (w 0x75427f832d03c6 0xe600180d508de 0x5cc2a181f7085d 0x42404e83430682)) (q (w 0xe405980b50002 0x1c8c38f846f01aa 0x107c1af86e303aa 0x8c01b803306c2) (w 0xdc1b08b790006 0x1c1f880228067 0xcc01b83c50066 0x4aa011c023000a))) (q (q (w 0x3c3944033849a 0x8e0018023001f 0xb6c4144037835a 0xc0038571087e) (w 0xdb417587268073 0x9341d78813043e 0x21cc01e802b0006 0x8c2df803906d6)) (q (w 0x11ec3c6402b806e 0x1e3c58e8b31021e 0xdb4396856509de 0x8e01180370056) (w 0x9a015c6df0011 0x257c39b4037800e 0x8a022c0370073 0x1b7c12680f50012))))) (q (q (q (q (w 0x2cc0ff4009840a 0x1c32d404b83b2 0x73457b88d480a3 0x1c9c3b7857d04da) (w 0x77c20484d700a2 0x7943fe8105074e 0x23b40e7832911de 0x36c06f802508ae)) (q (w 0x81436f8523013e 0x93406180230266 0x1c7a028c0030012 0x1460288745000e) (w 0x23b419481050555 0x5e406f802508ae 0x81436f809f01b6 0x8c00180c301f6))) (q (q (w 0x1d02029c0510012 0x81436f8b950232 0x2438f80030266 0x1cda004c05100a6) (w 0xde004803702be 0x115c2c581630b85 0x37c0128249014e 0x1c32d805181b6)) (q (w 0x260406182050dbe 0x9a01bc009006e 0x41c32d402786d2 0xda406182050dbe) (w 0x3c0048037004e 0xc02540098006 0x240de8044804f 0x1ff40828a94806f)))) (q (q (q (w 0x178c416832911de 0x20fc06182050dbe 0x9240128b2b0366 0x2401b80458186) (w 0x11841ca88ac8013 0x12e00184a6806f 0x260018009001d 0x1b9c36f802d0045)) (q (w 0x67c546400f8012 0xb63e78a7f072a 0x2600780090fc1 0xc0fa817b01c1) (w 0x40a98a96801f 0x7540fa8085004e 0x7a013c0030266 0x196c04f871f000e))) (q (q (w 0x7e01180070dee 0x9c00f81bd0071 0x1c3404f401f8012 0x1c0de80398cce) (w 0x1da2029c0230032 0xb5403780870736 0x1c7c0dd84fb0c7e 0xfa400386f70cb6)) (q (w 0x94202bc0531656 0x9c0de805700a6 0xff2004c01f0012 0xffc1ad82731426) (w 0x7e00180230a46 0x342029c5bf0011 0xc004805507d2 0x15c42c801e80af)))))) (q (q (q (q (q (w 0x113402980c3049a 0x2402a818d0266 0x241b686e30006 0xb1405183d4803f) (w 0xe4c15f81690026 0x38c4ea82490cb6 0x15ac27786df0046 0x14c12680070e5a)) (q (w 0x6a400440538012 0x1b8a029c053003e 0x1bba02bc053000e 0x7c0298057037a) (w 0x14e1b68008803f 0x1c741f480e501a1 0x7c10f800706c6 0x1e00180230012))) (q (q (w 0x1c0298b79004d 0x2b0c15c4007803e 0x87c0ea808506d6 0xc003801f0012) (w 0x2600181fe800f 0x2ca00fc0030405 0xc05a40238006 0x14e0018126804f)) (q (w 0x86202bc00303a9 0xc04e405b8006 0x1ae00184b880c3 0x24e2036c0030b79) (w 0xc476406f8006 0x1d6001815c80e3 0x64203bc003072d 0xc21a40798006)))) (q (q (q (w 0x20e001843a80fb 0x1fa042c003016d 0xc091407f8006 0x23e00184948117) (w 0x87a04dc0030959 0xc02a409d8006 0x286001813080ab 0x1042001c00303e9)) (q (w 0x12ba051c25704b6 0x2a61d785d90bea 0xee2055c42502c1 0x93437240ad849a) (w 0x7439740ad815a 0x23c03c8000803b 0x8c013800080f3 0x1d4001805a8047))) (q (q (w 0x16e00380d509fe 0x2be01380a10011 0x1e202dc05b0159 0x8440a7815300c2) (w 0x1cea059c00300ae 0x2bc05880b30042 0x16c37d80750006 0x7400380ad00ae)) (q (w 0x9c050801e803b 0x249200fc08f0002 0x1042fa80a9036a 0xd2404689af07b2) (w 0xc2010c2e3075e 0xc010802780f6 0x861d783490256 0x53c0a98061003d))))) (q (q (q (q (w 0x2b24059401f8006 0x1bc40018057015e 0x1ee47c875c80b7 0x934010805b0ee1) (w 0xe244924021803a 0x2fc43883d90276 0x741d783d313ee 0x86010805b8a12)) (q (w 0x6b408984f31031 0x7c109408f80aa 0x1bbc050c05709e6 0x93402a808f0eda) (w 0x25f433040218042 0x8602d8020811f 0xf8c0ad811b00dd 0x26bc07b80728153))) (q (q (w 0x2a40d986ae80e7 0x176443880731252 0x1d5438a81e50496 0x20fa039c007075e) (w 0x19a419e81b30496 0x93400e8073000a 0x196a02dc05b0042 0x741b686f708fa)) (q (w 0x1bc2010c05b0042 0x13043b5405b8256 0x1d4c28f875480e7 0xbac01340a9800e) (w 0x9e00183490ee2 0x7c03d80030029 0xebc0018027000a 0x93402d80570042)))) (q (q (q (w 0x840de801d0692 0x1c1d7808e802b 0x54010801d1216 0xdb405086e2802b) (w 0x5412681ad00aa 0x1c8a00fc021037a 0x7c01e836d03de 0x5600e8021002a)) (q (w 0x5400e812916d5 0x20c0758740803f 0x1f3c1ca838d0f6a 0xc0578ac30cbe) (w 0x1cfc28480c90dfe 0x5400f824b00ae 0x1c02010c007003a 0x1b409084d7064e))) (q (q (w 0x124406d40278b16 0x3ac01380bd0652 0x170c59586ff07c6 0x1cfc28480c9107e) (w 0x1c00e80150496 0x1ff40828284804f 0x1ee59580bd0652 0x162c02fc04b00bd)) (q (w 0x9c42a807b07e6 0x2cac2e1883f0bca 0x934373824b0042 0x142437f873f0192) (w 0x1c00e8015003e 0x1cc400ec35f002b 0xdac054401f800e 0x7e00a801f0692))))))) (q (q (q (q (q (q (w 0x198400f824b0059 0x4e400a401f800e 0x554109401d803a 0x15c001802189fa) (w 0xb61a48032804f 0xfc34780c11569 0x19541258455009e 0x7428480c90dbe)) (q (w 0x70a019c24d003e 0x170c2e4868f007e 0x7412583ef0b76 0x10c1f1803f803e) (w 0x9c018800d003e 0x741a482e3005a 0x79403684d6801b 0x1ed44b8883f064e))) (q (q (w 0x2854051402d8cae 0x3ac021802d007e 0x32412683e302da 0x7c00e824b0a12) (w 0x5401980270102 0xec00a400d801a 0x102006c00d0067 0x2cac1718349028a)) (q (w 0x1bc4ef403f803a 0x2cac27d82d50016 0x5b4075802c8017 0x74284801f07c6) (w 0x1ec02f882c805b 0xbc441f88550bce 0x2c01686571656 0x7c28480c90496)))) (q (q (q (w 0x3401f824d003a 0x2e00a836b0066 0x1dc10980ab00f1 0x13cc04e8057007a) (w 0x6c41258048801b 0x7e005848707c6 0xb62c485a700a5 0x2a144ca402f805e)) (q (w 0x7c2cf81f10496 0x2c28080a905c6 0x7e00e8349049a 0xc412680270255) (w 0x7e00e8349003e 0x7e00f81bd0015 0xdc3e7838d025d 0x1c0c330824b01fa))) (q (q (w 0x1c00f801d0016 0x2e00f800b1216 0x2c00a836b0075 0x1c04f86608017) (w 0x54119873e802b 0x1d5c00b80a9000e 0x2c00386df0ea6 0x2c39a8882802b)) (q (w 0x7e1b08182803b 0xf1c04240278016 0x159c4f7810f0026 0x12ac09e4031869e) (w 0x162c1ed82f701c2 0x2ec1c585e50d1e 0x52424e82ab0122 0xf8c4a880430cba))))) (q (q (q (q (w 0x147439e80310296 0x1b7c078800b004e 0x3cc01381390016 0x58c1ef40278016) (w 0x9406d866b014e 0xb2019c2490186 0x9240198923033a 0x3ec4a880df004a)) (q (w 0x30c0a3800507c6 0xb41b48128805b 0xd24002805b0e56 0x9e00a86df004e) (w 0x9c016c0970e71 0x2c01887728067 0xee0138668806f 0xec048868f15a9))) (q (q (w 0xdc03986df028e 0xcc01386f10ee2 0xae005802b004f 0x2c015836901e9) (w 0x134015c00b0306 0xefa015c02b0e52 0x177428840338712 0x2544332803307aa)) (q (w 0x5f2019c3e30492 0x1a42cb85950112 0x254406f80250066 0xce0a380c307c6) (w 0x36c12483ef0445 0x51c0198b9307c6 0xd4019c6df0186 0xd43f086e6806b)))) (q (q (q (w 0xac00a80270066 0x9e1d6897c802b 0x24741c9894300c5 0x2754019c3930057) (w 0x1ac2bc4027804e 0x3a000c0230002 0x24052802302a6 0x2c00180570132)) (q (w 0x627c80008013 0x600081530425 0xf9c057800909f2 0x540018057080a) (w 0x2bc0004009800e 0x627c800300ae 0x3e005801f0e79 0x19b200ac09f0cd9))) (q (q (w 0x3c06180510016 0x3e00586df0dea 0x241200fc00b0129 0x3b2011c2ab10ba) (w 0x42c011838b06f6 0x116412481b705e2 0x31c0878061030e 0x7042ce86410372)) (q (w 0xc40a5849d0122 0xf3c00f809f01e6 0x2c00480cf002e 0x23f401780d8803f) (w 0x8e124845b051e 0x52c011884d01e5 0x1b7c00f80f50022 0x33c00780170dca)))))) (q (q (q (q (q (w 0x1c00581410012 0x77a008c00b0306 0xca43fe88ef020a 0x37c012845700e2) (w 0x7e36f80c301b6 0x81c26a82970b01 0x9405384571392 0x7c011c0db01be)) (q (w 0x1b9a00fc6df0186 0x16c32a809f06d2 0x5c36f8009003e 0x196c007c00f0022) (w 0x1b7c00480c30046 0x3e00786e30022 0x11dc0094011805a 0x21440ab801b12de))) (q (q (w 0x19a41c983d5074e 0xc43b883cf09ea 0x243ae81d10926 0x1ca4005800f0ee6) (w 0xc1c155401b801e 0x7e1c885f507b2 0xe4400f83ad0555 0x3bc334401f8bea)) (q (w 0x1bc4008801b0ed6 0x3c5bb800f0dbe 0x1d82007c00f0e52 0x1c00583e70002) (w 0xc02b80090042 0x1cb41b68003801e 0xe9c3c740098016 0x196c2df801f07aa)))) (q (q (q (w 0x1c9c395836b0e3e 0xdb408e86df0dc6 0x3e001800900aa 0xd8c38e80270cb5) (w 0xc1b687210dbe 0xdb45b48007001e 0x4004400f8006 0x3c001803d07ce)) (q (w 0x11403a4001800e 0x2932001c0070002 0xfcc4be87f10d06 0x1dca007c0a70013) (w 0x543ba401186da 0x2c38c8075000a 0x1cb400880070002 0x460058b870016))) (q (q (w 0x16200ac1bb0001 0x25f434182e50752 0x1ba402d86550fe2 0x140436f80750006) (w 0x1c0008011002e 0x197c5c280008007 0x1b7c00186e70e5e 0x1d2001c011002e)) (q (w 0xaa00dc001000e 0x19a41c983d5075a 0x1b7c018877113aa 0x4400d836d0ea6) (w 0x2904000401f800e 0x1d6c0a38667153a 0x1dac377803d0186 0xc36f801b003e))))) (q (q (q (q (w 0x7e1b687468037 0xc32001c0030036 0x3840448065121e 0x2cac046804b08d6) (w 0x403a80bd0366 0x1a0c1ed401b800e 0xbc43da80890043 0x6cc1f184d70a1a)) (q (w 0xe3c01040238002 0x1d9a010c02314b6 0x293413383d91206 0x21440ab8013058a) (w 0x743af8493086e 0x179c30b8623027e 0x295403e83f30bbe 0x2cac27c80b9017a))) (q (q (w 0x2a403a84fb040a 0x2c0008501002e 0x59c0144023800e 0xc4200ec001003a) (w 0x4c0f082c5070e 0x124c0dc832510a2 0x177c00e875f1706 0xfcc2c686210bf2)) (q (w 0x294053868f0c96 0x8c06d80df105e 0x13e433580a909f6 0x2cac00880170a02) (w 0x40018075000a 0x9f40bb4005800e 0x9a418882a90116 0x1744288013058a)))) (q (q (q (w 0x10dc07c81b90bfa 0x198c23580e10926 0x1c9409f801b0096 0x15c10280b9017a) (w 0x18bc18f801109f2 0x1d404f8b2b002a 0x4e003800b0002 0x24c3fe81050041)) (q (w 0x3ec01280710652 0x27c330801301b6 0xc03a8b2b000a 0x247a002c001000e) (w 0x195c0d98393121e 0xc102800505c6 0x1c000800b00ea 0x1401c8072800b))) (q (q (w 0x1c000850100ea 0x2b0c0a888c6800b 0xc94194809b147e 0x25143a083e309ae) (w 0xe1c1c6839508b2 0x1434115890f14ae 0x6ec321831f123e 0x4a40d9865f09f6)) (q (w 0x1439f874501ea 0xc02b82050022 0x1600380010016 0x2e1b680470ee1) (w 0x2c3b5807f0ed9 0x1c4405e80088017 0x41b680750ea6 0x3c06d4009800e)))))))) (q (q (q (w 0x1d43a987110012 0x19a4003800106da 0x14008800b06da 0xe002801f0006) (w 0x5c1f880190e55 0x16001871f0022 0x1cac4ea80330cb5 0x1b8c2c2827f0062)) (q (w 0x1c7c03a87210dee 0x44002872900ce 0x1c00080030e4e 0x1c03f800c800f) (w 0x4400180050e52 0x161b480038002 0x6ec1cd87690c7d 0xc0028727010e))) (w 0x40de80010022 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h30 h32 h36 h44 h52 h53 h58 h59 h64 h78 h79 h96 h106 h108 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2737701 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1339 u122 122),(R Z2592 u122 122),Z3742⟩,⟨(R u79 Z334 79),Z1785,Z2802,Z3992⟩,⟨(R u79 Z812 79),(R u101 Z1998 101),Z3052,Z4086⟩,⟨Z1039,(R u101 Z2311 101),Z3318,Z1039⟩⟩,⟨⟨Z35,Z1429,Z2641,Z3824⟩,⟨(R u65 Z447 65),(R u108 Z1855 108),Z2850,Z4013⟩,⟨Z899,Z2057,Z3155,(R Z4106 u36 36)⟩,⟨(R u21 Z1083 21),(R u106 Z2367 106),Z3417,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1547 u78 78) u96 96),Z2685,Z3908⟩,⟨(R u12 Z521 12),(R u101 Z1898 101),(R Z2907 u88 88),Z4032⟩,⟨Z944,(R u108 (R u106 Z2156 106) 108),(R Z3207 u122 122),Z4134⟩,⟨(R u32 (R u24 Z1202 24) 32),(R u79 Z2417 79),Z3522,(R u32 (R u24 Z1202 24) 32)⟩⟩,⟨⟨(R u12 Z149 12),(R u101 (R u65 Z1703 65) 101),Z2767,(R Z3953 u78 78)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1958,(R u121 Z2939 121),Z4052⟩,⟨Z985,(R u108 (R u106 Z2251 106) 108),(R Z3262 u95 95),Z4153⟩,⟨Z1282,Z2488,Z3642,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1369,Z2610,Z3749⟩,⟨(R u24 Z372 24),Z1798,Z2812,Z3998⟩,⟨(R u21 (R u1 Z842 1) 21),Z2020,(R u57 Z3106 57),Z4090⟩,⟨(R u21 Z1046 21),Z2332,Z3323,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1446 u76 76) u96 96),Z2645,Z3868⟩,⟨(R u12 Z462 12),Z1867,Z2859,Z4017⟩,⟨Z906,(R u57 Z2080 57),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z4111 u36 36)⟩,⟨(R u85 Z1111 85),Z2383,Z3491,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u31 Z1554 31) 32),Z2691,Z3915⟩,⟨(R Z538 u15 15),(R u37 Z1907 37),(R Z2911 u88 88),Z4037⟩,⟨(R Z957 u23 23),Z2170,Z3225,Z4139⟩,⟨(R u57 Z1242 57),(R u79 Z2426 79),Z3546,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z164 u36 36),(R u106 Z1749 106),(R Z2776 u53 53),(R Z3958 u78 78)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1969 37),(R u121 Z2943 121),Z4057⟩,⟨(R u24 Z995 24),(R u108 (R u106 Z2260 106) 108),Z3293,Z4161⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2541,Z3661,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1388 u95 95),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3811⟩,⟨(R u1 Z408 1),Z1809,(R (R Z2830 u23 23) u53 53),Z4002⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z2034 u36 36),(R u57 Z3118 57),Z4097⟩,⟨(R u85 Z1062 85),Z2344,Z3351,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1478 85),Z2676,Z3898⟩,⟨(R Z484 u42 42),(R u37 Z1882 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4022 u36 36)⟩,⟨Z923,(R u121 (R u106 Z2100 106) 121),Z3187,Z4125⟩,⟨(R (R Z1180 u88 88) u95 95),Z2390,Z3500,(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z126 65),(R u31 (R (R Z1579 u15 15) u23 23) 31),(R u101 (R u85 Z2736 85) 101),(R Z3943 u78 78)⟩,⟨(R u79 Z555 79),(R u37 Z1913 37),(R u57 Z2926 57),Z4042⟩,⟨Z969,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4144⟩,⟨(R u57 Z1254 57),Z2437,Z3610,(R u57 Z1254 57)⟩⟩,⟨⟨Z179,Z1754,Z2791,Z3982⟩,⟨(R u79 Z752 79),(R u37 Z1974 37),(R u121 Z3027 121),Z4062⟩,⟨Z1018,Z2276,Z3301,Z4165⟩,⟨Z1322,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3668,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1392 u95 95),Z2630,Z3818⟩,⟨(R Z429 u137 137),Z1814,Z2840,Z4008⟩,⟨Z894,Z2047,(R u121 Z3138 121),Z4101⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2354 u42 42),Z3372,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1493 85),Z2680,Z3902⟩,⟨Z512,(R u101 Z1891 101),Z2896,Z4027⟩,⟨Z929,(R u108 (R u106 Z2145 106) 108),Z3200,Z4130⟩,⟨(R u24 Z1198 24),(R Z2408 u15 15),Z3506,(R u24 Z1198 24)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1677 1) 37),Z2753,(R Z3948 u78 78)⟩,⟨(R u12 Z567 12),(R u101 Z1937 101),(R u121 Z2935 121),Z4047⟩,⟨Z979,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3258,Z4149⟩,⟨(R u121 Z1271 121),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3633,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z270 u5 5),(R u106 Z1758 106),Z2795,Z3986⟩,⟨(R u79 Z768 79),(R u101 Z1987 101),(R u121 Z3038 121),(R Z4080 u36 36)⟩,⟨Z1030,(R u37 Z2290 37),(R Z3314 u96 96),Z1030⟩,⟨Z1331,Z2580,Z3691,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R Z1340 u122 122),(R Z2593 u122 122),Z3745⟩,⟨(R u79 Z335 79),(R Z1787 u36 36),Z2803,(R Z3993 u36 36)⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),Z2009,(R u108 Z3097 108),Z4087⟩,⟨(R Z1040 u88 88),(R u101 Z2322 101),Z3319,(R Z1040 u88 88)⟩⟩,⟨⟨(R u1 Z36 1),Z1435,Z2642,Z3825⟩,⟨Z455,(R u108 Z1858 108),Z2852,Z4014⟩,⟨Z901,Z2058,Z3158,(R Z4107 u36 36)⟩,⟨(R u85 Z1107 85),(R u106 Z2372 106),Z3422,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1549 u78 78) u96 96),Z2686,Z3909⟩,⟨(R u12 Z522 12),(R u101 (R Z1904 u69 69) 101),(R Z2908 u88 88),Z4033⟩,⟨Z945,(R u108 (R u106 Z2158 106) 108),(R Z3209 u122 122),Z4136⟩,⟨(R u24 (R Z1205 u23 23) 24),(R u79 Z2418 79),Z3524,(R u24 (R Z1205 u23 23) 24)⟩⟩,⟨⟨(R u12 Z152 12),(R u101 (R u65 Z1704 65) 101),Z2768,(R Z3954 u78 78)⟩,⟨(R u79 Z656 79),(R u37 Z1959 37),(R u121 Z2940 121),(R Z4053 u36 36)⟩,⟨Z989,(R u108 (R u106 Z2252 106) 108),(R Z3263 u95 95),Z4155⟩,⟨Z1288,(R u57 Z2490 57),Z3645,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1375,Z2613,Z3752⟩,⟨(R Z402 u88 88),Z1799,Z2814,Z3999⟩,⟨(R u21 (R u1 Z847 1) 21),Z2025,(R u57 Z3111 57),Z4092⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u53 53),Z2333,Z3325,(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u53 53)⟩⟩,⟨⟨(R u1 Z43 1),(R u31 (R u21 Z1458 21) 31),Z2646,Z3871⟩,⟨(R u12 Z470 12),(R u37 Z1874 37),Z2862,Z4018⟩,⟨Z920,(R Z2086 u42 42),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z4112 u36 36)⟩,⟨(R u85 Z1167 85),Z2385,Z3495,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 (R u31 Z1557 31) 32),Z2692,Z3916⟩,⟨(R u79 Z550 79),(R u37 Z1908 37),(R u57 Z2923 57),(R Z4038 u36 36)⟩,⟨(R Z959 u23 23),Z2181,(R u31 Z3226 31),Z4140⟩,⟨(R u57 Z1245 57),(R u79 Z2427 79),Z3547,(R u57 Z1245 57)⟩⟩,⟨⟨Z173,Z1750,(R Z2777 u53 53),(R Z3959 u78 78)⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R u37 Z1970 37),(R u121 Z2944 121),Z4058⟩,⟨(R u24 Z1001 24),(R u108 (R u106 Z2261 106) 108),Z3295,Z4162⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2548,Z3663,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1389 u95 95),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3813⟩,⟨(R u1 Z414 1),Z1810,Z2837,Z4003⟩,⟨(R u85 (R u65 Z873 65) 85),Z2043,(R Z3129 u53 53),Z4098⟩,⟨(R u85 Z1064 85),Z2345,Z3352,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1481 85),Z2677,Z3899⟩,⟨(R u106 Z495 106),(R (R u37 (R Z1888 u5 5) 37) u53 53),Z2886,Z4024⟩,⟨Z924,(R u121 Z2106 121),Z3188,Z4126⟩,⟨(R u32 (R u24 Z1193 24) 32),Z2394,Z3501,(R u32 (R u24 Z1193 24) 32)⟩⟩,⟨⟨(R u65 Z127 65),Z1659,(R u101 (R u85 Z2742 85) 101),(R Z3944 u78 78)⟩,⟨(R u79 Z556 79),(R u101 Z1932 101),(R u57 Z2927 57),Z4043⟩,⟨Z970,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3239,Z4145⟩,⟨Z1256,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3612,Z1256⟩⟩,⟨⟨Z183,(R u106 Z1755 106),Z2792,Z3983⟩,⟨(R u79 Z755 79),(R Z1983 u167 167),(R u121 Z3029 121),Z4063⟩,⟨Z1019,(R u37 Z2278 37),Z3304,Z4166⟩,⟨Z1325,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3670,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1393 u95 95),Z2632,Z3820⟩,⟨(R u65 Z434 65),Z1817,Z2841,Z4009⟩,⟨Z896,Z2049,(R u121 Z3143 121),Z4102⟩,⟨Z1076,(R u106 Z2356 106),Z3375,Z1076⟩⟩,⟨⟨(R u65 Z69 65),(R Z1496 u95 95),Z2682,Z3904⟩,⟨(R u12 Z515 12),(R u101 Z1894 101),Z2897,Z4029⟩,⟨Z930,(R u108 (R u106 Z2147 106) 108),Z3204,Z4131⟩,⟨(R u32 (R u24 Z1199 24) 32),Z2411,Z3517,(R u32 (R u24 Z1199 24) 32)⟩⟩,⟨⟨Z139,(R u37 (R u1 Z1678 1) 37),Z2764,(R (R Z3949 u36 36) u78 78)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u101 Z1938 101),(R u121 Z2936 121),Z4048⟩,⟨Z980,(R u108 Z2205 108),(R Z3259 u95 95),Z4150⟩,⟨(R u121 Z1274 121),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3635,(R u121 Z1274 121)⟩⟩,⟨⟨Z285,Z1761,Z2796,Z3989⟩,⟨(R (R u79 Z771 79) u95 95),(R u101 Z1995 101),(R u121 Z3039 121),Z4083⟩,⟨(R Z1036 u88 88),(R u37 Z2291 37),(R Z3315 u96 96),(R Z1036 u88 88)⟩,⟨(R Z1336 u122 122),(R Z2588 u122 122),Z3694,(R Z1336 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1341,Z2594,Z3746⟩,⟨(R u79 Z343 79),(R Z1788 u36 36),Z2806,(R Z3994 u36 36)⟩,⟨Z830,Z2011,(R Z3100 u122 122),Z4088⟩,⟨(R Z1041 u88 88),Z2325,Z3321,(R Z1041 u88 88)⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1443 u76 76) u96 96),Z2643,Z3854⟩,⟨Z459,(R u108 Z1859 108),Z2855,Z4015⟩,⟨Z903,Z2064,Z3166,(R Z4109 u36 36)⟩,⟨(R u85 Z1108 85),(R Z2379 u78 78),Z3427,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1550 u78 78) u96 96),Z2688,Z3913⟩,⟨Z528,Z1905,(R Z2909 u88 88),Z4034⟩,⟨Z946,(R u106 Z2161 106),(R Z3210 u122 122),Z4137⟩,⟨Z1235,(R u79 Z2421 79),Z3525,Z1235⟩⟩,⟨⟨(R u12 Z155 12),Z1712,Z2770,(R Z3956 u78 78)⟩,⟨(R u79 Z657 79),(R u37 Z1960 37),(R u121 Z2941 121),Z4055⟩,⟨(R u24 Z990 24),(R u108 Z2254 108),Z3291,Z4157⟩,⟨Z1296,(R u121 Z2516 121),Z3649,Z1296⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1381,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3756⟩,⟨(R Z403 u88 88),Z1801,Z2823,Z4000⟩,⟨(R u21 (R u1 Z849 1) 21),Z2026,(R u57 Z3112 57),Z4095⟩,⟨(R u85 Z1060 85),Z2339,Z3327,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u31 (R u21 Z1461 21) 31),Z2674,Z3872⟩,⟨(R u12 Z471 12),(R u37 Z1878 37),(R u24 Z2869 24),Z4020⟩,⟨Z921,(R u121 (R u106 Z2093 106) 121),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R Z4113 u36 36)⟩,⟨(R u85 Z1168 85),Z2387,Z3496,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u31 Z1560 31) 32),Z2696,Z3917⟩,⟨(R u79 Z551 79),(R u37 Z1910 37),(R u57 Z2924 57),Z4040⟩,⟨(R Z962 u23 23),Z2183,(R u31 Z3227 31),Z4141⟩,⟨(R u57 Z1248 57),(R u79 Z2428 79),Z3557,(R u57 Z1248 57)⟩⟩,⟨⟨Z174,(R u106 Z1752 106),(R Z2778 u53 53),(R Z3960 u78 78)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122),Z4060⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u108 (R u106 Z2263 106) 108),Z3296,Z4163⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3665,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1390 u95 95),(R (R Z2620 u59 59) u179 179),Z3816⟩,⟨(R u1 Z415 1),Z1811,Z2838,Z4004⟩,⟨(R u85 (R u65 Z875 65) 85),Z2044,(R u121 Z3132 121),Z4099⟩,⟨(R u85 Z1066 85),Z2349,Z3353,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1482 85),Z2678,Z3900⟩,⟨(R u106 Z505 106),(R u101 Z1889 101),Z2887,Z4025⟩,⟨Z925,(R u121 Z2109 121),Z3198,Z4128⟩,⟨(R u32 (R u24 Z1196 24) 32),Z2399,Z3503,(R u32 (R u24 Z1196 24) 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2745 85) 101),(R Z3945 u78 78)⟩,⟨(R u79 Z557 79),(R u101 Z1933 101),(R u57 Z2928 57),Z4045⟩,⟨Z971,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3242,Z4146⟩,⟨(R u121 Z1265 121),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3613,(R u121 Z1265 121)⟩⟩,⟨⟨Z186,(R u106 Z1756 106),Z2793,Z3984⟩,⟨(R u79 Z757 79),(R u101 Z1985 101),(R u121 Z3036 121),Z4064⟩,⟨Z1024,(R u37 Z2281 37),Z3307,Z4167⟩,⟨Z1326,Z2571,Z3689,Z1326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1422,Z2636,Z3821⟩,⟨(R u65 Z437 65),(R u108 Z1846 108),Z2842,Z4010⟩,⟨Z897,Z2054,(R u121 Z3144 121),(R Z4104 u36 36)⟩,⟨(R u24 (R u21 Z1077 21) 24),(R u106 Z2361 106),Z3378,(R u24 (R u21 Z1077 21) 24)⟩⟩,⟨⟨(R u65 Z71 65),Z1533,Z2683,Z3905⟩,⟨(R u12 Z516 12),(R u101 Z1895 101),Z2899,Z4030⟩,⟨Z932,(R u106 Z2152 106),(R Z3205 u122 122),Z4132⟩,⟨(R u32 (R u24 Z1200 24) 32),(R u79 Z2412 79),Z3519,(R u32 (R u24 Z1200 24) 32)⟩⟩,⟨⟨Z141,(R u101 (R u65 Z1692 65) 101),Z2765,(R Z3951 u78 78)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1939 101),(R u121 Z2937 121),Z4049⟩,⟨Z982,Z2222,(R Z3260 u95 95),Z4151⟩,⟨(R u121 Z1277 121),(R u108 Z2480 108),Z3639,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1765,Z2797,Z3990⟩,⟨(R (R u79 Z775 79) u95 95),(R u101 Z1996 101),(R u121 Z3040 121),Z4084⟩,⟨(R Z1037 u88 88),(R u101 Z2304 101),(R Z3316 u96 96),(R Z1037 u88 88)⟩,⟨(R Z1337 u122 122),(R Z2589 u122 122),Z3696,(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2606,Z3747⟩,⟨(R u79 Z346 79),Z1797,Z2811,Z3997⟩,⟨(R u21 (R u1 Z836 1) 21),Z2019,Z3105,Z4089⟩,⟨(R u21 Z1045 21),Z2329,Z3322,(R u21 Z1045 21)⟩⟩,⟨⟨(R u1 Z38 1),(R (R Z1445 u76 76) u96 96),Z2644,Z3866⟩,⟨(R u12 Z460 12),(R u108 Z1862 108),Z2856,Z4016⟩,⟨Z904,(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4110 u36 36)⟩,⟨(R u85 Z1109 85),Z2382,Z3488,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1552 u78 78) u96 96),Z2689,Z3914⟩,⟨Z532,(R u37 Z1906 37),(R Z2910 u88 88),Z4036⟩,⟨Z956,(R (R u106 Z2168 106) u122 122),Z3211,Z4138⟩,⟨(R u57 Z1239 57),(R u79 Z2424 79),Z3545,(R u57 Z1239 57)⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1734 u36 36) u42 42),Z2771,(R Z3957 u78 78)⟩,⟨(R u79 Z660 79),(R u37 Z1961 37),(R u121 Z2942 121),Z4056⟩,⟨Z992,(R u108 Z2257 108),Z3292,Z4159⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2537,Z3651,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1387,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3810⟩,⟨(R Z405 u88 88),Z1808,(R (R Z2829 u23 23) u53 53),Z4001⟩,⟨(R u85 (R u65 Z862 65) 85),Z2031,(R u57 Z3117 57),Z4096⟩,⟨(R u85 Z1061 85),Z2343,Z3328,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z45 1),(R u31 (R u21 Z1462 21) 31),Z2675,(R Z3896 u78 78)⟩,⟨(R u12 Z473 12),(R u37 Z1879 37),(R u24 Z2875 24),Z4021⟩,⟨Z922,(R u121 (R u106 Z2096 106) 121),Z3186,Z4124⟩,⟨(R u85 Z1171 85),Z2388,Z3498,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u31 Z1566 31),Z2697,(R Z3942 u78 78)⟩,⟨Z554,(R u37 Z1911 37),(R u57 Z2925 57),Z4041⟩,⟨Z967,Z2185,(R u31 Z3231 31),Z4143⟩,⟨(R u57 Z1251 57),Z2435,Z3559,(R u57 Z1251 57)⟩⟩,⟨⟨Z177,(R u106 Z1753 106),Z2790,Z3981⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),(R u37 Z1972 37),(R u121 Z3026 121),Z4061⟩,⟨Z1017,(R u108 (R Z2274 u76 76) 108),Z3298,Z4164⟩,⟨Z1317,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3666,Z1317⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1391,Z2626,Z3817⟩,⟨(R u1 Z417 1),Z1813,Z2839,Z4006⟩,⟨Z883,Z2045,(R u121 Z3137 121),Z4100⟩,⟨(R u85 Z1069 85),(R Z2351 u42 42),Z3359,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1490 85),Z2679,Z3901⟩,⟨(R (R Z506 u76 76) u78 78),(R u101 Z1890 101),Z2888,Z4026⟩,⟨Z927,(R u108 (R u106 Z2144 106) 108),Z3199,Z4129⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z2406 u15 15),Z3505,(R u32 (R u24 Z1197 24) 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2746 85) 101),(R Z3947 u78 78)⟩,⟨Z558,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4046⟩,⟨Z972,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3245,Z4147⟩,⟨(R u121 Z1268 121),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3632,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z191 u76 76),Z1757,Z2794,Z3985⟩,⟨(R u79 Z759 79),(R u101 Z1986 101),(R u121 Z3037 121),(R Z4079 u36 36)⟩,⟨Z1029,(R u37 Z2284 37),(R Z3313 u96 96),Z1029⟩,⟨Z1328,Z2574,Z3690,Z1328⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1424,Z2639,Z3823⟩,⟨(R u65 Z443 65),(R u108 Z1853 108),Z2849,Z4012⟩,⟨Z898,Z2056,(R u121 Z3150 121),(R Z4105 u36 36)⟩,⟨(R u24 (R u21 Z1080 21) 24),(R u106 Z2366 106),Z3380,(R u24 (R u21 Z1080 21) 24)⟩⟩,⟨⟨(R u1 Z90 1),Z1544,Z2684,(R Z3906 u36 36)⟩,⟨(R u12 Z520 12),(R u101 Z1896 101),Z2906,Z4031⟩,⟨Z936,(R u108 (R u106 Z2154 106) 108),(R Z3206 u122 122),Z4133⟩,⟨(R u24 Z1201 24),Z2416,Z3521,(R u24 Z1201 24)⟩⟩,⟨⟨(R u12 Z146 12),(R u101 (R u65 Z1698 65) 101),Z2766,(R Z3952 u78 78)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u101 Z1941 101),(R u121 Z2938 121),Z4051⟩,⟨Z983,(R u108 (R u106 Z2250 106) 108),(R Z3261 u95 95),Z4152⟩,⟨(R u121 Z1280 121),Z2485,Z3641,(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z331 79),Z1782,Z2798,Z3991⟩,⟨(R (R u79 Z776 79) u95 95),(R u101 Z1997 101),(R u121 Z3041 121),Z4085⟩,⟨(R Z1038 u88 88),(R u101 Z2310 101),Z3317,(R Z1038 u88 88)⟩,⟨(R Z1338 u122 122),(R Z2591 u122 122),Z3703,(R Z1338 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
