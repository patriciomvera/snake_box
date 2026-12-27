import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 1351843) (lf 127008023109831) (lf 1728691)) (node (node (lf 110510650499205) (lf 16644333688) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 13893165199) (lf 3162371)) (node (node (lf 99516339658901) (lf 15435874404) (lf 99516339658901) (lf 99516339658901)) (lf 170427993702438) (lf 53332555816989) (lf 3359031)) (node (lf 51131384602653) (lf 12819325087) (lf 131407277777095) (lf 3424613))) (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (lf 6912598055) (lf 128107132035271) (lf 3080313)) (node (node (lf 9961593105864873598982) (lf 13087719478) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12819243183) (lf 101553310987325458780586000) (lf 3211535)) (node (lf 118207768879239) (lf 136901614280857) (lf 12913153249393756454942) (lf 3178821)) (node (lf 1302559) (lf 17248542909) (lf 1007723) (lf 3441009))) (node (node (node (lf 1105927) (lf 100066161770526) (lf 1105927) (lf 1105927)) (lf 3288637449) (lf 1925325) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 819267) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686289) (lf 14430134419) (lf 3293467)) (node (lf 1261025489527668744) (lf 9224227824150620029082) (lf 8265145767599913156766) (lf 3244363)) (node (lf 18144022470681) (lf 581699) (lf 7449927727) (lf 3539321))) (node (node (node (lf 1677795335) (lf 1597475) (lf 1677795335) (lf 1677795335)) (lf 1925307) (lf 14027432077) (lf 1153058960071049438)) (node (node (lf 1220629) (lf 15772221512) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 1108007568553951430) (lf 3522857)) (node (lf 50029859676187) (lf 12685058205) (lf 1859683) (lf 3244381)) (node (lf 10805829777) (lf 918844288368394372) (lf 1007715) (lf 100065222246416)))) (node (node (node (node (lf 1106053) (lf 109961363914776) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 8486466154191170060422) (lf 16712130775)) (node (node (lf 900803497552822404) (lf 12080144436) (lf 900803497552822404) (lf 900803497552822404)) (lf 1433647) (lf 1712209) (lf 3252619)) (node (node (lf 12147957909) (lf 16912449636) (lf 12147957909) (lf 12147957909)) (lf 9076653869361651925142) (lf 68725987057693) (lf 3522871)) (node (lf 85837127663781805736280076) (lf 1564855) (lf 8781695141208057757862) (lf 3359079))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 1044945627757707400) (lf 140754200477928)) (node (node (lf 113810124972175) (lf 12214632502) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 123709085556937) (lf 3358995)) (node (lf 118209782145171) (lf 4228358203) (lf 123710025195679) (lf 3342661)) (node (lf 105014166282395) (lf 12685090977) (lf 2056427) (lf 3539313))) (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (lf 162730942431240) (lf 1053962173398220994) (lf 1711436586065690716)) (node (node (lf 1204243) (lf 1925187) (lf 1204243) (lf 1204243)) (lf 3959857203) (lf 1720468) (lf 3522847)) (node (lf 1261025489527668744) (lf 68723570860061) (lf 53332689952801) (lf 3440973)) (node (lf 53328528793617) (lf 1630403) (lf 16040911023) (lf 3391869))) (node (node (node (lf 1677795333) (lf 14362001443) (lf 1677795333) (lf 1677795333)) (lf 4094042157) (lf 1695823) (lf 1153056760510791870)) (node (node (lf 15944596496389) (lf 14362116182) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136010772) (lf 1108007568553853078) (lf 3260715)) (node (lf 102815008792731) (lf 16980091037) (lf 55531981545509) (lf 3375457)) (node (lf 10805813393) (lf 43435608825863) (lf 811059) (lf 117657408552976)))) (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 6778429477) (lf 44535120453641) (lf 2023607)) (node (node (lf 9887797121270329483268) (lf 123157382692916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228243495) (lf 53331750395977) (lf 3350935)) (node (node (lf 12147925125) (lf 138553901154406) (lf 12147925125) (lf 12147925125)) (lf 12416639157) (lf 1826911) (lf 3326269)) (node (lf 103914386186381) (lf 12819325111) (lf 136904835915977) (lf 3506535))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 745549) (lf 2056315)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 1008921229322191048) (lf 3277077)) (node (lf 118209782145159) (lf 8254906427) (lf 15101321423) (lf 3375433)) (node (lf 105014032031895) (lf 855787295642878112) (lf 7315693613) (lf 3506547))) (node (node (node (lf 10134610055) (lf 10604077086) (lf 10134610055) (lf 10134610055)) (lf 483363) (lf 7315529805) (lf 1711436585126035516)) (node (node (lf 10403094675) (lf 16644595832) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 1761367) (lf 3211559)) (node (lf 6789122479188201341064) (lf 68723570745373) (lf 12986944728738600452128) (lf 3359063)) (node (lf 53328528744465) (lf 55530505183301) (lf 7449976881) (lf 3506557))) (node (node (node (lf 40133852274697) (lf 819235) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 6375989319) (lf 2105597)) (node (node (lf 10182728842672787832836) (lf 136353804124246) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846777897163571364) (lf 6241869907) (lf 3457327)) (node (lf 837756402579759250) (lf 9298010295745849426076) (lf 1603336999258325028) (lf 3490145)) (node (lf 123705863905425) (lf 47834057990151) (lf 2023651) (lf 9664552976)))) (node (node (node (node (lf 1597587) (lf 138548666662936) (lf 1597587) (lf 1597587)) (lf 88255274414894044026257412) (lf 1477224663142154248) (lf 2039929)) (node (node (lf 112710479093893) (lf 15772057652) (lf 112710479093893) (lf 112710479093893)) (lf 7449600047) (lf 6510223433) (lf 3547567)) (node (node (lf 118207768879251) (lf 16913358972) (lf 118207768879251) (lf 118207768879251)) (lf 16711622839) (lf 53332690001951) (lf 3309887)) (node (lf 846764701413228692) (lf 12819226783) (lf 1925227) (lf 3309935))) (node (node (node (lf 11074183301) (lf 138548935098396) (lf 11074183301) (lf 11074183301)) (lf 1035923583015338118) (lf 12175328519692063703106) (lf 16980599003)) (node (node (lf 114908697043081) (lf 14362001475) (lf 114908697043081) (lf 114908697043081)) (lf 3288719377) (lf 1761491) (lf 3424537)) (node (lf 7896026205551422750854) (lf 16845873339) (lf 14967070879) (lf 3490121)) (node (lf 8191210140627843104918) (lf 1153025970560958624) (lf 68726792429613) (lf 3424633))) (node (node (node (lf 13355901063) (lf 12080021539) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 7315496973) (lf 139105000063164)) (node (node (lf 12013723795) (lf 123158724870216) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 188022327492678) (lf 3408169)) (node (lf 828750302635262088) (lf 12685107357) (lf 140752589668512) (lf 3539287)) (node (lf 10805829789) (lf 11953940561512599404548) (lf 202317522370608) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 1925155) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 14966989007) (lf 141304224751841)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 14698569883) (lf 3424565)) (node (lf 981886983952621714) (lf 1432179320012849182) (lf 1612349146651181126) (lf 3228003)) (node (lf 303139) (lf 127007486189767) (lf 2056403) (lf 85772107743256))))) (node (node (node (node (node (lf 286725) (lf 100065759117336) (lf 286725) (lf 286725)) (lf 1368227) (lf 127008023044231) (lf 1126035161941164210)) (node (node (lf 110511187370117) (lf 16912449571) (lf 110511187370117) (lf 110511187370117)) (lf 15906349229) (lf 16040845519) (lf 3187075)) (node (node (lf 10537345173) (lf 876644) (lf 10537345173) (lf 10537345173)) (lf 170428463505446) (lf 68725718605853) (lf 3408183)) (node (lf 33537050976269) (lf 1564859) (lf 131407143297191) (lf 3457381))) (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (lf 3691307015) (lf 128106595147913) (lf 3080313)) (node (node (lf 87420906365063) (lf 109963377180726) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 123709085573321) (lf 3457297)) (node (lf 118209782161559) (lf 16711622809) (lf 12913148743045081579550) (lf 3195205)) (node (lf 52231030448159) (lf 12819308721) (lf 1941739) (lf 3457393))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (lf 162730942447652) (lf 1794255) (lf 68727732019261)) (node (node (lf 7674638256168252850316) (lf 1597540) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409680) (lf 14698569875) (lf 3326235)) (node (lf 153933775577108) (lf 1548349) (lf 1843297) (lf 3260747)) (node (lf 53328528793629) (lf 680003) (lf 7449731119) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 1335363) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 15906480325) (lf 1153058960071049406)) (node (node (lf 15944596496403) (lf 136352864600136) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 999917328870719638) (lf 3162411)) (node (lf 10404369013426501156891) (lf 16980091061) (lf 6913040483) (lf 3277149)) (node (lf 15100813471) (lf 1630279) (lf 1007699) (lf 9664225296)))) (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 3557138469) (lf 8486466157489704943750) (lf 16712130743)) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (lf 3288719399) (lf 53331750412361) (lf 3260675)) (node (node (lf 99516339626117) (lf 15435915366) (lf 99516339626117) (lf 99516339626117)) (lf 9076626847213796245654) (lf 68725718491165) (lf 3178813)) (node (lf 103914654638235) (lf 12819226783) (lf 9076843046387410583718) (lf 3408231))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 1044949476249747592) (lf 140754200477880)) (node (node (lf 96217938911367) (lf 126456051843126) (lf 96217938911367) (lf 96217938911367)) (lf 16040452263) (lf 114912724066449) (lf 3490067)) (node (lf 100615985488007) (lf 4094124083) (lf 123710025162959) (lf 3211591)) (node (lf 88521357582479) (lf 17248526521) (lf 1941613) (lf 3359091))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 1679437) (lf 1711436586065690684)) (node (node (lf 3422724115) (lf 1597547) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 14094467220) (lf 3211553)) (node (lf 101715094462613) (lf 33538661785629) (lf 53332555735073) (lf 3178833)) (node (lf 18143888220177) (lf 1728707) (lf 16040714415) (lf 3416479))) (node (node (node (lf 40133852209157) (lf 14362632278) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 5436465223) (lf 1126035162746568894)) (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740181) (lf 9076798001593970114710) (lf 3309867)) (node (lf 120407194837147) (lf 103915996946589) (lf 59930162274341) (lf 3408225)) (node (lf 123705863938193) (lf 56630687899719) (lf 679987) (lf 123154966773776)))) (node (node (node (node (lf 1335431) (lf 10201423896) (lf 1335431) (lf 1335431)) (lf 6778298373) (lf 1477224663142154308) (lf 16577781975)) (node (node (lf 86321394720901) (lf 12080414772) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 5436448841) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 16643981419) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107974297) (lf 53332690034775) (lf 3211583)) (node (lf 103914386137229) (lf 12819325087) (lf 16644907238) (lf 3539303))) (node (node (node (lf 13221568645) (lf 10469859356) (lf 13221568645) (lf 13221568645)) (lf 127005875298439) (lf 876621) (lf 8389615707)) (node (node (lf 82209907429036952849072136) (lf 138550679928886) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8781505959783715618958) (lf 1728595) (lf 3326229)) (node (lf 6715326495144419672198) (lf 12819341499) (lf 123710025097375) (lf 3408201)) (node (lf 122606218076311) (lf 1153025970829459632) (lf 8389501005) (lf 3252619))) (node (node (node (lf 11208351879) (lf 15771877406) (lf 11208351879) (lf 11208351879)) (lf 10994736881380318609442) (lf 6241755205) (lf 140754468946156)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 12282405043) (lf 52232641470535) (lf 3227943)) (node (lf 828750302635278484) (lf 11658617006051033448476) (lf 1585320401457250336) (lf 3408215)) (node (lf 10625756950164884652048) (lf 55530236715013) (lf 7449747505) (lf 3539325))) (node (node (node (lf 4899086345) (lf 1335396) (lf 4899086345) (lf 4899086345)) (lf 7315234829) (lf 7449731143) (lf 17249018081)) (node (node (lf 10182836931262867980292) (lf 138552827412566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846777897163571348) (lf 6376087579) (lf 3522863)) (node (lf 981871590655615122) (lf 1564735) (lf 1603340847750348836) (lf 3514795)) (node (lf 15100813465) (lf 56630687883271) (lf 2023635) (lf 15771762704)))) (node (node (node (node (lf 873787397950718084) (lf 86871887822876) (lf 873787397950718084) (lf 873787397950718084)) (lf 94569074278532) (lf 1477224663142137864) (lf 3080313)) (node (node (lf 112711552966797) (lf 136351522422836) (lf 112711552966797) (lf 112711552966797)) (lf 7449468943) (lf 53331750363153) (lf 3383707)) (node (node (lf 87421443301511) (lf 138555109113976) (lf 87421443301511) (lf 87421443301511)) (lf 136901614297241) (lf 53332689936415) (lf 3326271)) (node (lf 846764701413228684) (lf 12819341497) (lf 893035) (lf 3342703))) (node (node (node (lf 13221666949) (lf 10603487262) (lf 13221666949) (lf 13221666949)) (lf 3288653861) (lf 1695949) (lf 16980598971)) (node (node (lf 114910844559501) (lf 14362894422) (lf 114910844559501) (lf 114910844559501)) (lf 401453) (lf 1794259) (lf 3473689)) (node (lf 1253401) (lf 12819325083) (lf 14967038159) (lf 3539273)) (node (lf 8191210140627843104910) (lf 1153024871049330848) (lf 130307833036972) (lf 3449251))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 100344827939109294114897932) (lf 140754468831420)) (node (node (lf 12013756563) (lf 13422592072) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 188022797295686) (lf 3424553)) (node (lf 1269787) (lf 16980091067) (lf 1153045214564843680) (lf 3391835)) (node (lf 123705863954589) (lf 13758963909) (lf 1657385143260282928) (lf 86871082516496))) (node (node (node (lf 110510650499207) (lf 1335403) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 16040730831) (lf 17249050873)) (node (node (lf 10537312403) (lf 15772418144) (lf 10537312403) (lf 10537312403)) (lf 1499191) (lf 16846119067) (lf 3473717)) (node (lf 1286173) (lf 1432179320012783646) (lf 1612349146651181094) (lf 3309923)) (node (lf 319523) (lf 127008023060679) (lf 2056371) (lf 86871619387416))))) (node (node (node (node (node (lf 286739) (lf 10201096216) (lf 286739) (lf 286739)) (lf 1466531) (lf 7896134315035445444742) (lf 2040055)) (node (node (lf 110511187435657) (lf 16912769148) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 16040714383) (lf 3195139)) (node (node (lf 99516071190661) (lf 1925220) (lf 99516071190661) (lf 99516071190661)) (lf 7010591510958326464662) (lf 68725987057741) (lf 3473719)) (node (lf 51131384569877) (lf 12819292335) (lf 9076870068535266394310) (lf 3506533))) (node (node (node (lf 1409392645) (lf 10469531676) (lf 1409392645) (lf 1409392645)) (lf 6912663591) (lf 1044949476249747652) (lf 136905775456441)) (node (node (lf 113809185431687) (lf 117659958689846) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 114912858284177) (lf 3490065)) (node (lf 100615985488019) (lf 1116994424628740248) (lf 123710025195735) (lf 3227973)) (node (lf 52231030431771) (lf 12819308705) (lf 1958123) (lf 3482023))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (lf 162730271342600) (lf 1925327) (lf 68727731888189)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 14161584277) (lf 3440925)) (node (lf 153933305774088) (lf 33539064504349) (lf 53332690051153) (lf 3293515)) (node (lf 18144022437905) (lf 811075) (lf 13503516619794991923246) (lf 3219847))) (node (node (node (lf 4899020807) (lf 1597603) (lf 4899020807) (lf 4899020807)) (lf 1417261) (lf 13758931085) (lf 1153058960070918334)) (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136125460) (lf 1108007568553951382) (lf 3195179)) (node (lf 10404369013426501148690) (lf 12684992669) (lf 106993846205060452603936802) (lf 3211615)) (node (lf 88521223381137) (lf 47834058006599) (lf 1007667) (lf 13087408144)))) (node (node (node (node (lf 1335429) (lf 123155503644696) (lf 1335429) (lf 1335429)) (lf 6778363941) (lf 1646665) (lf 2023655)) (node (node (lf 24740957921293) (lf 109963242962996) (lf 24740957921293) (lf 24740957921293)) (lf 4228259887) (lf 5436465225) (lf 3293443)) (node (node (lf 10537312389) (lf 15772467302) (lf 10537312389) (lf 10537312389)) (lf 9076653869361651826838) (lf 12839366271999406604316) (lf 3244349)) (node (lf 86322065875085) (lf 1564847) (lf 9076870068535266164902) (lf 3424615))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (lf 88859811120685952352403462) (lf 1044949476249731208) (lf 136905708339384)) (node (node (lf 927837190414786694) (lf 12214689846) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 123709085556881) (lf 3178773)) (node (lf 118208171532423) (lf 8254890043) (lf 15101321431) (lf 3227975)) (node (lf 122606352326807) (lf 17248526513) (lf 8389501029) (lf 3391859))) (node (node (node (lf 11208302727) (lf 10604019742) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 5436448837) (lf 1711436586065559612)) (node (node (lf 10109185075051814354963) (lf 1925315) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 3959873587) (lf 14094467220) (lf 3244321)) (node (lf 101715631349911) (lf 68723570810925) (lf 1585320401457348688) (lf 3211601)) (node (lf 53328528777241) (lf 1859779) (lf 1076488969238724782) (lf 3441021))) (node (node (node (lf 4899020805) (lf 15033172003) (lf 4899020805) (lf 4899020805)) (lf 4094009381) (lf 6376005711) (lf 17249050873)) (node (node (lf 29138736029701) (lf 14362173526) (lf 29138736029701) (lf 29138736029701)) (lf 99517816152213) (lf 1794139) (lf 3326251)) (node (lf 120407060603027) (lf 139100905971885) (lf 1603340847750594628) (lf 3440993)) (node (lf 15100813469) (lf 47833655336967) (lf 1666398938913718322) (lf 9664495632)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 55528894341157) (lf 12101424440460528091144) (lf 16577781943)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 7449468967) (lf 6510223437) (lf 3482023)) (node (node (lf 87421443301523) (lf 16644923512) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297269) (lf 53332690034719) (lf 3244351)) (node (lf 6936696433977169445004) (lf 12819292335) (lf 15638249672) (lf 3211631))) (node (node (node (lf 11074117765) (lf 15771861020) (lf 11074117765) (lf 11074117765)) (lf 819750800901554310) (lf 745551) (lf 8389615675)) (node (node (lf 82209907429036952849055752) (lf 13422362691) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1450033) (lf 6107619411) (lf 3375385)) (node (lf 7895918115861830975622) (lf 12685107379) (lf 15101321375) (lf 3424585)) (node (lf 122606218043535) (lf 1153025970829459616) (lf 8389500973) (lf 3375481))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 7315497029) (lf 1153060609606910140)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 12550840499) (lf 1540282755446358086) (lf 3326247)) (node (lf 828746454143238280) (lf 11658900734477227884572) (lf 1585320401323032608) (lf 3473751)) (node (lf 88521357631641) (lf 11953832472922519257092) (lf 7315529777) (lf 3383707))) (node (node (node (lf 4899151881) (lf 15435874339) (lf 4899151881) (lf 4899151881)) (lf 90673421238059478307602444) (lf 7449862223) (lf 2105593)) (node (node (lf 86321931657363) (lf 15033204832) (lf 86321931657363) (lf 86321931657363)) (lf 828761849185206420) (lf 104576584825608357357961242) (lf 3375413)) (node (lf 981886983952629915) (lf 34638576148511) (lf 1892455) (lf 3539297)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 2023603) (lf 136349106503696)))) (node (node (node (node (lf 1089541) (lf 10469269532) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 128106595147973) (lf 3080313)) (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 91277957943850287122137102) (lf 5436416017) (lf 3178761)) (node (lf 100615985504407) (lf 12416622745) (lf 52232909938719) (lf 3350935)) (node (lf 846763051944411276) (lf 12819341489) (lf 909419) (lf 3375473))) (node (node (node (lf 13221798021) (lf 10940039198) (lf 13221798021) (lf 13221798021)) (lf 2617548809) (lf 1679555) (lf 2056411)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 401425) (lf 1728659) (lf 3490073)) (node (lf 18143619751945) (lf 12550824091) (lf 14967038111) (lf 3162443)) (node (lf 8191210140627843072142) (lf 1597507) (lf 1957999) (lf 3473785))) (node (node (node (lf 7305658333200028598407) (lf 12214255651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1925295) (lf 14027432133) (lf 17249034463)) (node (node (lf 14161240211) (lf 126457259802696) (lf 14161240211) (lf 14161240211)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 3457321)) (node (lf 17044376608787) (lf 103916399665309) (lf 1153045214564843680) (lf 3490139)) (node (lf 88521357598865) (lf 13490495621) (lf 202317522141232) (lf 10939924496))) (node (node (node (lf 110511187370119) (lf 1925283) (lf 110511187370119) (lf 110511187370119)) (lf 12684992677) (lf 14966972615) (lf 17249050849)) (node (node (lf 12147925139) (lf 136354475212896) (lf 12147925139) (lf 12147925139)) (lf 1396149973036711974) (lf 1126021967331868826) (lf 3506485)) (node (lf 33537319477269) (lf 1432179319744348190) (lf 1612345298024710182) (lf 3375461)) (node (lf 417827) (lf 118210990497927) (lf 1859795) (lf 10200834072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087473688) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1859747) (lf 8486430125394151096454) (lf 16712130791)) (node (node (lf 900799099506311300) (lf 100067638165556) (lf 900799099506311300) (lf 900799099506311300)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 3227907)) (node (node (lf 10268876933) (lf 16643981412) (lf 10268876933) (lf 10268876933)) (lf 9076653869361651925158) (lf 53332555702301) (lf 3506487)) (node (lf 85837127663781805736280084) (lf 12819292319) (lf 9076870068535266394278) (lf 3539301))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 6912532487) (lf 936859236700815496) (lf 141303956185273)) (node (node (lf 96217938927759) (lf 123157516910646) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 123709085573265) (lf 3522833)) (node (lf 118208171532435) (lf 1531963) (lf 15101321435) (lf 3293509)) (node (lf 10551960982613844549658) (lf 17248542897) (lf 1925347) (lf 3506545))) (node (node (node (lf 4765048839) (lf 109961766567966) (lf 4765048839) (lf 4765048839)) (lf 162730942447624) (lf 1925339) (lf 68726792364093)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 1720516) (lf 3522845)) (node (lf 153933775577096) (lf 68723570860085) (lf 53332690051105) (lf 3342667)) (node (lf 53328528793625) (lf 1614019) (lf 16040911055) (lf 3375485))) (node (node (node (lf 13745036271621) (lf 13423108168) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 15906480269) (lf 1153058959534047422)) (node (node (lf 29139004465171) (lf 123159664394326) (lf 29139004465171) (lf 29139004465171)) (lf 1387137825643986964) (lf 1108003719927611542) (lf 3244331)) (node (lf 87421711769747) (lf 16980091053) (lf 1053968771877191842) (lf 3318163)) (node (lf 10805813401) (lf 56630151028807) (lf 811091) (lf 109960827043856)))) (node (node (node (node (lf 1597573) (lf 10201366552) (lf 1597573) (lf 1597573)) (lf 3557072901) (lf 40136939708425) (lf 2023639)) (node (node (lf 42333143965709) (lf 117659824472116) (lf 42333143965709) (lf 42333143965709)) (lf 7449485359) (lf 6510223439) (lf 3326211)) (node (node (lf 12147990677) (lf 136354877866086) (lf 12147990677) (lf 12147990677)) (lf 9076653868811560468630) (lf 12839492372788972978204) (lf 3277117)) (node (lf 103914386186389) (lf 1564831) (lf 9076870067985174806694) (lf 3457383))) (node (node (node (lf 10000343173) (lf 10469802012) (lf 10000343173) (lf 10000343173)) (lf 100617059360903) (lf 647245) (lf 140754200363192)) (node (node (lf 927837191354310790) (lf 15772074038) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 123709085524113) (lf 3227925)) (node (lf 118209782210711) (lf 4228341811) (lf 123710025162911) (lf 3342663)) (node (lf 87421577519247) (lf 17248493745) (lf 7315693645) (lf 3473779))) (node (node (node (lf 13355786375) (lf 126454441230366) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 6241787981) (lf 14020088513050138345532)) (node (node (lf 10134659219) (lf 16643981379) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 1605780) (lf 3309861)) (node (lf 101715631349909) (lf 68723570810909) (lf 1585320401457348640) (lf 3293521)) (node (lf 53328528777233) (lf 1613893) (lf 7449976913) (lf 3473789))) (node (node (node (lf 1677860873) (lf 15033720928) (lf 1677860873) (lf 1677860873)) (lf 7315234853) (lf 7449747535) (lf 17249050849)) (node (node (lf 29139004465157) (lf 15772336214) (lf 29139004465157) (lf 29139004465157)) (lf 103916265447573) (lf 6376104027) (lf 3391789)) (node (lf 120409073885339) (lf 139100905971869) (lf 1603340847750594596) (lf 3473761)) (node (lf 10805780625) (lf 56630687948871) (lf 2056439) (lf 126453501706256)))) (node (node (node (node (lf 1335443) (lf 136349643374616) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 1477220814650114056) (lf 16577650871)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 4228243471) (lf 5436448785) (lf 3514795)) (node (node (lf 100615582834835) (lf 16912449643) (lf 100615582834835) (lf 100615582834835)) (lf 12416639129) (lf 53332690001999) (lf 3277119)) (node (lf 720662262378037388) (lf 12819292319) (lf 16644907208) (lf 3285391))) (node (node (node (lf 13221601413) (lf 136349911810076) (lf 13221601413) (lf 13221601413)) (lf 1035927981531652258) (lf 876635) (lf 2072827)) (node (node (lf 97316511015053) (lf 13423370312) (lf 97316511015053) (lf 97316511015053)) (lf 401455) (lf 5839151123) (lf 3408153)) (node (lf 7896026202252887867526) (lf 12685107355) (lf 14967070935) (lf 3457353)) (node (lf 7010483411371519295630) (lf 1153025970829394080) (lf 68726792429645) (lf 3408249))) (node (node (node (lf 11208417415) (lf 138549069316126) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 7315628109) (lf 140754468946108)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 188022797295698) (lf 3375401)) (node (lf 828750302635278472) (lf 12685107381) (lf 140752589668560) (lf 3490135)) (node (lf 88521357631633) (lf 11953940559313576148996) (lf 202317522370640) (lf 83572547584016))) (node (node (node (lf 79791760533807327459983364) (lf 15436374118) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 14027448519) (lf 2105569)) (node (node (lf 10268876947) (lf 126458870415456) (lf 10268876947) (lf 10268876947)) (lf 846776247694688404) (lf 14967070875) (lf 3391797)) (node (lf 981886983818403986) (lf 34638307647519) (lf 61029808136231) (lf 3162467)) (node (lf 1335331) (lf 118211393167559) (lf 2056419) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 10940022812) (lf 1409359877) (lf 1409359877)) (lf 3691372583) (lf 110514274869385) (lf 3080313)) (node (node (lf 9961593097067841052678) (lf 12214362166) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 11879702695) (lf 6510223377) (lf 3326221)) (node (lf 100615582834823) (lf 16711622837) (lf 52232641437727) (lf 3547567)) (node (lf 846764701413179532) (lf 12819341473) (lf 876643) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 98966650126366) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288653833) (lf 1794253) (lf 2056379)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 14698602707) (lf 3522841)) (node (lf 1261025489527668744) (lf 16845856923) (lf 14966972575) (lf 3195211)) (node (lf 1318945) (lf 565315) (lf 7449927759) (lf 3506553))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (lf 1532067) (lf 15906513101) (lf 17248936159)) (node (node (lf 7748434236364146507923) (lf 13422649416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 122609976533143) (lf 3506473)) (node (lf 32437673631771) (lf 12685058221) (lf 140752589553824) (lf 3178845)) (node (lf 10805829785) (lf 13758931077) (lf 202317387923504) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 16643981347) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 16040714439) (lf 17249018081)) (node (node (lf 86321931657349) (lf 138553498501216) (lf 86321931657349) (lf 86321931657349)) (lf 170428463505458) (lf 68725987057755) (lf 3522869)) (node (lf 51129505521685) (lf 12819325111) (lf 1612349146650951718) (lf 3391845)) (node (lf 811043) (lf 127007083520135) (lf 1859763) (lf 10939990040))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc3248ec3eb09a9 0x1db2182c3050bea 0xc22186c6b90f76 0xe3413146b985a6) (w 0x19dc2af491f8706 0x1dfe3e5877e9243 0x1d4426d49238f3e 0x51c492c6b50d36)) (q (w 0x136a494c519124f 0xc74179492b8a32 0x14ec270492d86c2 0x1f543a8492f8c1e) (w 0x24ce26d87311263 0x1c1c2be85e90601 0x1d5c34a86970f1e 0xfac11284db0eaa))) (q (q (w 0x24d63ea87008d2f 0x50c17f89378d6a 0x1f2c3e44939858e 0x192449ec76b1277) (w 0xcdc0bc493f8a9e 0x1ad24a0c197033e 0x1c40a384d71262 0x25162f584d69287)) (q (w 0x194c4a3c5f90991 0x252e16382fe9293 0x13924a6c6370ca5 0x17cc274494f8c1e) (w 0xf7426544e389c6 0x24ec3cf49518222 0x25562eb864912a7 0x25324abc0eb05c9)))) (q (q (q (w 0x19fc47f49598ce2 0x78c42b495b8cf6 0xe2c131495d91fe 0x158c2bc438b8702) (w 0x18dc338865692bf 0x258e08484c892c3 0x259647e81e310a9 0x1b1637c87bb0d89)) (q (w 0x212a4b3c7c50e7d 0x195a4b4c1f303be 0xd8c4b0496b8c6e 0x25be3ea876892db) (w 0x1eae34d87ab0bd9 0x25c62c886070c59 0x14d44b9c6770ab1 0xdb432b497583c6))) (q (q (w 0x18a24bbc66f0c6e 0x181c2c889798cda 0x1be63dd86f892f7 0x25f625c853d129d) (w 0x246a4bfc88f107e 0x1d524c0c6750ce2 0xc124c1c78f0f4a 0xe5c1844985872e)) (q (w 0x1d424c4c611130f 0x25be26a875192de 0x23c23b8c7730ee1 0xfec273497d92fa) (w 0x26361ed84c69317 0x13a24c7c6370ca9 0x13a6307853d07fa 0x25aa4c8c3fd09c5))))) (q (q (q (q (w 0x79c40d49938cde 0x265e3ea87c6932b 0xbf24ccc1091041 0x133a149c2970526) (w 0xb1c173429787b6 0x2676302862a9337 0x10e437587670e89 0xb5c179499f84a6)) (q (w 0xff400d49a181fa 0x94c34886ec9347 0x1bdc3e587b68ddb 0x266c4d3c61f134b) (w 0x26ae25c84c89353 0xc224d6c38f0379 0x17a42b849af85b6 0xdbe1b786569363))) (q (q (w 0x26624d9c63b04c5 0x117421549998206 0x9dc13149b58852 0x26e63e586f6936f) (w 0x234644088d10035 0x133a4ddc3fd09cd 0xdba4dec3db01f6 0xe4413149bf8c6e)) (q (w 0x27062d6880e8723 0x268a4e1c1f31121 0x7cc47349a38792 0x271e2d5865a938b) (w 0x1e224e4c7bb0f71 0x27363be89cb8faa 0x273e2f986010615 0x94a4e8c63909f9)))) (q (q (q (w 0x1a543de46eb8dd6 0x13f234ac7a30c3a 0x26b20b6c4c302da 0x6a261c1e30a6a) (w 0xc2a422c83d108a 0x80c102885f0c2e 0x274e33a8628935b 0x1f3237cc6f90f99)) (q (w 0x17e433549d58f76 0x1bdc3e586d893af 0x276e07f815893b3 0x17944eec5ad0c95) (w 0x84440749df85c6 0x10e44b3879493c3 0x27963dd873493c7 0x27a620c89e78eda))) (q (q (w 0x18dc33049eb8aa6 0x27be03987d693db 0x1c37387b30d0d 0x1e843dd86da93e3) (w 0x1a4c3e4864c8db7 0x27d649e864c93e7 0xb1c17149f78aaa 0x27ee3d9874093f3)) (q (w 0xbd24fec5e10add 0xb1c17e49ff85a6 0x280e10885709403 0x1f1a347c6910d1d) (w 0x1dcc3ab46919262 0x90a502c7070eaf 0x24f42aa4a078422 0x25be4b7854e9413)))))) (q (q (q (q (q (w 0x153a505c4990aa9 0x1d442a74a0d93ea 0x28462d688e8941f 0xc02509c63f04c5) (w 0xb1c26d8a05940a 0x285e2da864a942b 0x1ce250cc93b0d6d 0x181c31447398ee6)) (q (w 0x1afe34c86be9437 0xd941c54a1d8292 0x287e0ec83bb0772 0x1a510c49f0aa5) (w 0x6e2343c6890d0e 0x16b446d468982d2 0x289603781469447 0xbc2513c075082d))) (q (q (w 0x1a643704a2985a6 0x1c2634c87088dc3 0x1d4515c4990831 0x28be0b4819a945b) (w 0x94a34cc6990dfd 0xc544ff49f193e2 0x279e4f3855493ff 0x94a518c4990825)) (q (w 0x17a417e46e78dce 0x28d62f186489467 0x10e251bc5e10ad9 0xd5c13147418e82) (w 0xdac1ae82629473 0xdae3d287a286bb 0x15542ef87a38ede 0x28f60b584fc9477)))) (q (q (q (w 0x52251fc63d0a72 0x1f2c35b4a4180be 0x29160a48a438dee 0x1cda523c27d05e5) (w 0x292635d87378f4a 0x1f9a525c0db05b9 0x1a526c499093e 0x6e2340c6830d02)) (q (w 0x1e9436e468382ce 0x153a527c6bb0dbb 0x281426c4a51839a 0x29561c4866294a7) (w 0x24a2509c5a91425 0xb641a04929838e 0x2966070814294af 0x229252dc6370cc5))) (q (q (w 0x290c1734a5d8632 0x2986163830094bf 0xc02531c0e10991 0x132a532c4d90bd6) (w 0xe5c33549d793ae 0x29a6076814894cf 0xc02535c2110489 0x66234dc69b0e02)) (q (w 0x17c062470182ce 0x29be2f2864c94db 0x1bdc3e48a7185ca 0x1d442a946938d26) (w 0x29240a346f789b6 0x292603a8a6a8f93 0x29ce07d816701bd 0xb9250eca1d0ee9))))) (q (q (q (q (w 0x1bf45384a758bca 0x11842584a718fa2 0x1b5a53bc0c5017a 0x5ac0cc4a798faa) (w 0xd3c0e18a0c94f7 0x29fe2d6864894fb 0x180a540c4b909c9 0x192a541c33f067a)) (q (w 0x1532542c5b5069a 0x259c3b24a878ea2 0x2b24b3c5230872 0xd7c51c40ad8552) (w 0x8d610182349473 0x90a544c3cf099d 0x12e42654a8b8dc2 0x2a3e2f4856e951b))) (q (q (w 0x1bfc3c08a9185ce 0x1f4c3e6871f0f76 0x18b6191862c8dff 0x4d2549c075048d) (w 0x15e254ac0170026 0x2a6626c8a978bce 0xee41da82bf1471 0xeec160891e9537)) (q (w 0x9dc1784a9d876a 0x2a7e13d86550bf6 0x267a550c49d0831 0x18aa0afc15f02c2) (w 0x2409a4aa38cfe 0x2540cf4aa58016 0x2aa62e48262954f 0xa94555c2790585)))) (q (q (q (w 0x1e02556c3b9076a 0x14942704aaf93aa 0x13042734ab1897e 0x2ad609488d09567) (w 0x9de1dd827705f1 0x185c1c4852d0cc9 0x1d403787e6956f 0xd8c48c8a389573)) (q (w 0xd641b282629577 0x2afe29a8664957b 0x192c4cbc9970f11 0x2b062b185ad0af6) (w 0x1c8e3a687c50e45 0x1d362bf898309b1 0x95c16a821b05e1 0x2b1610482f89587))) (q (q (w 0x28a4067803911a1 0x15f2563c2d305e6 0x1eec3d04ac98bce 0x15ec3c685d90f43) (w 0x56401882f48f1b 0xe1455e4acb820a 0x157a566c3b90776 0x1eec3c04acf8952)) (q (w 0x1eee2d586548f03 0x1e3a568c75509a9 0x9f410d478f8f4a 0x157213ec2f505e6) (w 0x48c4d64ad38a5e 0x2b56244855e935b 0x276a3c4ca790f11 0x1e943c149db8106))))))) (q (q (q (q (q (q (w 0x55c01781528f07 0x1cd63d0873494f3 0xe2a56bc29f0771 0x2b661da83bb0582) (w 0x1ee256dc231060d 0x275630d864d13aa 0x1ed256ecac909b1 0x186c26d8adf9262)) (q (w 0x135a571c3eb15c3 0xd02572c61b15be 0xe24183434182d2 0xb040624ae78c22) (w 0x19dc55b4ae983ea 0xdbe33e836e956f 0xb544dbc2a1136d 0x2bae1dd82f305f2))) (q (q (w 0x106a576c1090995 0x127420d4aef879e 0x2bce25c8aec95e3 0x106a347c68f000d) (w 0xdcc1da4af580e6 0x2b5c1834af78686 0xfac2bf4ad7870a 0x2bee1ca839095f3)) (q (w 0xc1a57ec5bd0cc5 0xa9c1854aff8556 0x1062580c2d30d72 0x158c2bd47358e6a) (w 0x2b6e30a8ada9607 0x1ee2523ca4705e9 0x14b44a747a18f42 0x18ac2f786568f73)))) (q (q (q (w 0x2b161a18ac4960b 0x1ae2583c5bd0cd5 0xd40cf4b0995f6 0x2c362b1857c9617) (w 0x18445844b0f87d6 0x2c4615e87d69613 0x1ae61c486110d71 0x1fda589c0a9090d)) (q (w 0xaf43f74b15857a 0x2c6615e87e6962f 0x26b258dc2bd0fd9 0x81457349ad85f6) (w 0xa945094b1d8406 0xd9c1ad8262963f 0x95412d83709643 0x2c841528a5a86e3))) (q (q (w 0xa942fd86629647 0x2b5e1c483b915ae 0x2b5c1da8aab0771 0x22c1434aab8712) (w 0x132a143c5ab0412 0x1c7c3644ad78066 0xbfc1b986648d93 0x1c92592c5e50c62)) (q (w 0x26224fdc43913f6 0x2ca61698b27823a 0x284c13183930cc9 0x17ec2d186549657) (w 0xd8c1da82f315d6 0x199c2f7866895d7 0xb4c16b81388ccf 0xd413f821a8273))))) (q (q (q (q (w 0x2b602980ac8cd3 0x8da334c2010cd1 0x81416e42378406 0x102e1e4840a85bb) (w 0x101a2e6c5a50b99 0xf342b344078792 0x10161e484048acf 0x8e21f0c3c707c1)) (q (w 0xf2420442398406 0x16ee2d185ba8813 0x18a210dc2010435 0xcf45254b2d8c12) (w 0x1ae618886b8867b 0x26da525c3131651 0x40449649b78402 0x8b60fd822c8203))) (q (q (w 0xf621ebc3bf07ad 0xf041fa43d9877e 0xf561df83d487eb 0x15922e2c59d0b89) (w 0x7e410c45658b3e 0x13a609684e88433 0x2b0a1b6c36d153d 0x78456c425f84be)) (q (w 0x29f62848a7c925b 0x1a54fc3ad1645 0x1a14003468d8d1a 0x1e34580068d0b) (w 0x332345c6a90199 0x1b8c12940cd8d56 0x1aae37282528d53 0x9d2129c6e904a5)))) (q (q (q (w 0x1bc414e42758dde 0xa76379829c8dc7 0x10e2372c73d0871 0x1d0c21c46e98e7e) (w 0x1bc63a284388ddf 0x116a21cc7470871 0x1d6c27a445b8e92 0x13d63ae84f48de7)) (q (w 0x159239ec7790ac9 0x1ddc2b2473f8ef6 0x1d0e3d685ec8acb 0x17b23a2c7b10bd9) (w 0x1f5434545ed8f5e 0x9d63e582748d17 0x1d0a379c7cb0de5 0x1e9435147438f96))) (q (q (w 0x1b8e3d286e28d47 0x1af2352c7730d49 0x1dcc06646bd8ee6 0x13d63b984f4819b) (w 0x1a9a363c71f0d8d 0x1c7c14e46a78e3e 0x1aa63e186a8853b 0x1592372c7c30dc9)) (q (w 0x1f1434245658f86 0x1aae3e286aa8d0b 0x1aba374c7c50dd1 0x1ecc36946af8f66) (w 0x1c7e3d987248da7 0x1cf2392c7b30e59 0x1e5c003472d8f66 0x94e3cb8252800f)))))) (q (q (q (q (q (w 0x1b02377c7970ddd 0x1d9c39346c18ece 0x1cf63b3874e8e4f 0x1bc2346c7670d19) (w 0x1c7438d46f18ece 0x1b0e38e86c28e37 0x1aca36ac71d0da9 0x1c7438846b38e3a)) (q (w 0x1a7e38e869e8e23 0x6a38ec8cd0035 0xf1c00d43cb8796 0x1d1e430801a878f) (w 0x6a3a4c8cb0035 0xf2400d43bd877a 0xf361e6801a8793 0x6a21ec43d0035))) (q (q (w 0x22dc00d474f9186 0x1d7646a801a8eb7 0x6a3b3c8bb0035 0x231c00d47739142) (w 0x1de6403801a8eef 0x6a3bdc8bf0035 0x1f9400d47979116 0x6e413801a8f4b)) (q (w 0x112200cc0190891 0x3c22447ad90ca 0x5600a8448801f 0x1c72224c87d0f59) (w 0x81c2b3471d90fa 0xcf6102833c8acf 0x1d223a3c1f70e8d 0x218c1de474990f6)))) (q (q (q (w 0xf3610383cc877b 0x159239fc1ff0e7d 0x7fc396456583fe 0x1d3e439874e8e5b) (w 0x1d723adc8670eb5 0x21ac3b3475d910a 0x1dce42f87728ecf 0x1de23bbc8770eed)) (q (w 0x21bc3bd47798ffe 0x1e5e42d87968ef7 0x6a3d2c7dd0f49 0xe7454f401b903e) (w 0x1ebe1088a908f5b 0xb8a3d8c2110ae5 0x27c23d9c2111362 0xb9410782cb0592))) (q (q (w 0xc410d47c385d2 0x1eca018c2f5148e 0x23423d9c9b90efe 0x245400780150032) (w 0x1f2e3bf856e8f8b 0x1f5608f8117078d 0x1e043eeca8f05c5 0x192c3e987cd0d32)) (q (w 0x523f2c2110b5a 0x195a403c5270a62 0x21862dd88278506 0x132426784630bf2) (w 0x269417248659292 0x2286163888b8c3a 0x1a1a45bc3cf0995 0x135c26d84b707da))))) (q (q (q (q (w 0x147c28e86f09177 0x21864308652917f 0x18dc461c4c708c6 0x57434548c7929a) (w 0x186c3d085de82bb 0x1b6c2ef47a1893a 0x1bc24f82490db7 0x233613c8b1e9197)) (q (w 0xee41da86650cce 0x2356307853d071e 0x15ba465c2bd1195 0xb8c2f086fb0f06) (w 0x25262d682110fca 0x2c843d6838d0771 0xafc16083908f5b 0xee21c8c3bb076a))) (q (q (w 0xe4459082bf070a 0x27c625580c69363 0x25223d6c7ad0769 0x2f23f2c7e50bca) (w 0xbc2548c2a1055a 0x97c16a8a9f8072 0xed41b682a104c6 0xf5212fcaeb0776)) (q (w 0x19a40cf436d8e42 0x17843244ac385f2 0x2b663bf893b0ade 0x106a575c4990835) (w 0x9ec4d949e793ce 0x199213dc65b0cae 0xd8c12f49b38c6e 0xe4140821a84bf)))) (q (q (q (w 0x195c2fd82f105e6 0x87412142818cb6 0xb0415f8262963f 0x163c1fd85969647) (w 0x123c24a84389653 0x2cc62d785d6965f 0x514599c23f0605 0x2cde0748148966b)) (q (w 0x153a59cc2251605 0x2cf62808b3b8a2a 0x161a59fc2d50681 0x8ec2b785611652) (w 0x184c2de85d1043a 0x166c2ce85d89653 0x7ec0fc82429683 0x2d1635f87a89687))) (q (q (w 0xb5c260812701bd 0x23425a3c0f902ce 0x2c8c3fa4b4980f6 0x1fb25a5c881122a) (w 0x208a5a6c84d03c2 0xbfa5a7c7e103d2 0x4bc4c34b51859e 0x261e30b82d30622)) (q (w 0x1ef25a9c8b110aa 0x183c4d94b558dba 0xde4127837c96af 0xe241c7884086f3) (w 0x2d661888a2886fb 0x6f25adc5eb05fd 0x1c3584b5d8146 0x1ac608784c8800f)))))))) (q (q (q (q (q (q (q (w 0x15b42b7821307a9 0x2d86071814296bf 0xef25b1c2250af9 0x24ba5b2c0fd0222) (w 0x4442644b6787ee 0x2dae071868c96d3 0x177a5b6cb450bb5 0x126420d82490ad6)) (q (w 0x88c180456b80ea 0x24c04080c696df 0x2dce33889b296e3 0xc225bac38f076d) (w 0x261c4114b778622 0x12542aa4987839a 0x166c2ce85d696f3 0x7fc2b7887096f7))) (q (q (w 0x3cc0a24b7d83f2 0x9141098301059e 0x1d40a34b7f8d5e 0x4bc29e8a809703) (w 0x3842664b838c2e 0x106c0a483cf170b 0x20c25c3c0750932 0x51a5c4c82907f6)) (q (w 0x29642644b339666 0x7643ed4b8b8972 0x4b44c84b8d83d2 0x13241ee80fd11a2) (w 0x69a4c8c4b9098e 0x16b42b641a78d92 0xf1446088d30d93 0x261c40d4b8f877e)))) (q (q (q (w 0x245a4c3c1cd038e 0x2e462cd85a10c96 0x1aa4385c70b06a5 0x1bb45974b93865a) (w 0x19242aa8633065a 0xe241d84b958ca2 0x8ec5bf86e6972f 0x178431a856f0482)) (q (w 0xdec129871696ff 0xe243354b998652 0x177423a85529737 0x2e765a08b2f0872) (w 0x178431989fb16bd 0xd4c12785c493f7 0x1ac441c4353841a 0x1afc5c584b9039a))) (q (q (w 0x2e4a5cfc6230f82 0x2e4e32886490b42 0x261e25c86b1130d 0x2cd25d0c373076d) (w 0x2cd625c84c901c2 0x2e8e232803707c1 0x2e96087819f099a 0x27740e38b991669)) (q (w 0xdac2eb859d16fe 0x2e4c2a589870f7a 0xaec2d68b7d039a 0x1afc370877f056e) (w 0x2e7c16f87c10e12 0x261e31187b71276 0x2e545bfc5a10c91 0x2d7c2b185c4972b))))) (q (q (q (q (w 0x1b9437487210f2a 0x154c2eb859d08ea 0x1ef41b587b70efe 0x12e45c385ad056e) (w 0x1dc43e086bf0e72 0x1ac25d3c6230f7e 0x19742704ba98972 0xc441c486030766)) (q (w 0x208c5c4861705a6 0xd0c2b085631752 0x27ec39089dd16be 0x16b415a84b90dca) (w 0x2ea441943b3891e 0x2e9c5c783b30cbb 0x2e5428484ff0a0a 0xaec5cf85ad16fa))) (q (q (w 0x24ec3bf8b8f056e 0x12e44c38b870f6e 0x1dc43e086bf0e72 0x20c21d9c6230f7e) (w 0x158c17e8ba91652 0x27745af82cd0652 0x1bc44fd87210dd6 0x175c2ce84750dca)) (q (w 0xdac3e087090aa6 0x142427f85050f7a 0x1dfc2d68b7d172a 0x1efc3b882b70576) (w 0x2ca631187b71276 0x1bb44ee83291669 0x1afc3848b2f13f6 0x1edc49d877f0f82)))) (q (q (q (w 0x16b415d82b70c46 0xecc594865d091e 0x2e5428284ff0a12 0x16b45be8987170e) (w 0x1ce449d87c10d7e 0x1dfc5c787bf0ee2 0xadc25c86230f6e 0x20ba1d9cb9f0576)) (q (w 0x261e0e6865d9752 0x2ca65ca85d50aa9 0x1424264810f105d 0x21c44c38b29166b) (w 0xadc15d8b9f0766 0x2e3c3df87711276 0x25b431187b70efe 0x4b44dd43b38972))) (q (q (w 0x132c1ee875d1377 0x20e442b810f168e 0x2e2c25c81cd038e 0x24242b5860f11ca) (w 0x1ce43e086e10d7e 0x188c3de836b0f7e 0x15cc03483d4968f 0x2d7c2b183530492)) (q (w 0x1ba438887210f2a 0x14242a58b9d0dca 0x27ec4ee864909fe 0x177c2ec848f092a) (w 0x24ec3bf85ad0ad6 0x1efc3b887390f6e 0xdac5a087c10dc2 0x1d3a1a9c6230f7a)))))) (q (q (q (q (q (w 0x26ac07e811109d2 0x1c4631a864c8ad7 0x15ac42649fb8692 0x2d0c3768b9d0a2a) (w 0xdac5a087c10dc2 0x16d424a854f0f7a 0x27ec3df87710aaa 0x15ae31187b71276)) (q (w 0x18410c868d0d9d 0x87c121824700d2 0x10b210ccb4316c2 0x1d3c2c9805f07ba) (w 0x4a409883fb028e 0x12e430b84e509c2 0x2e542b5865c8d9f 0x2e1c46d87b71276))) (q (q (w 0x12e43708b43130e 0x1dc43e086bf0e72 0xb7c1a986230f7e 0x247c307866a8ad7) (w 0x176432485bd0c62 0x241443982650b6a 0x197410c856a9687 0x122436788a91686)) (q (w 0x24ec2a785550a22 0x2e1c46d87bd06d6 0x1ce425c86e1130e 0x1efc3b887c10d7e) (w 0x2e3c1d98b4706a6 0x25b431187b70efe 0x2d1c1a98b3505be 0x2e3c16f84b90766)))) (q (q (q (w 0x25b431187b70efe 0x2ca40e68b928433 0xbdc30084c88767 0xd840f4819f0cd2) (w 0xecc284882b021e 0xaf415b82bb0fd2 0x23a42d6886905be 0x86447488f306a6)) (q (w 0x1dfc49d8771171e 0xb7c31187b70f7e 0x2ea441b421992da 0x86447881cd06a7) (w 0x50c1ed8b848ad7 0x259c5b384ed0f8a 0x23c425c88cf1226 0x61c012809089db))) (q (q (w 0x1a7c37683490312 0x13b428a815f165e 0x125435f86c711c6 0x15543e98499091e) (w 0x21fc16f83b30a9e 0xaf42d688cf1226 0x51a012c2bb056e 0x1dac35f8ad90482)) (q (w 0x23c41a980250eea 0x25b448d89070b5a 0xd4a012c56b0432 0x49c468415f8a12) (w 0x254442a897d09d2 0x15b21a9c8f10972 0x23442b180fd116e 0x25441fd83fd121e))))) (q (q (q (q (w 0x183c27043b38972 0x13a647884b90a22 0x132c21380e11481 0x138429b87c507b6) (w 0x13b6244860f16ce 0x246c478815f0049 0x2e4a012c96d0432 0x2b64123820d043e)) (q (w 0x1ea43cf80750dc2 0x16f44c885d911c6 0x183c1c7853d0cd6 0x21fc16f86490c62) (w 0x238a2b5c9070b5a 0xdac2ef83530932 0x21545a9856b0f9e 0x16b447881cd038e))) (q (q (w 0x25b448380251236 0x126451d43538432 0x1704110878c8ad7 0x13a42a8465d8bc2) (w 0x1e9c3bf87710766 0x13a647885df0f3e 0x132c21380fd1691 0x138429b87c507b6)) (q (w 0x1bb432e890f07f6 0x122424f8b2f0fea 0x2544467891310fe 0x13a425c8b670c1e) (w 0xcb45d4883706a2 0x23c432886490c66 0x4b4468432d8b5a 0x4c455a44cb824e)))) (q (q (q (w 0xecc27685de89d3 0x1f3c35f878106d6 0x238c19687d30f9a 0x23c425c83530ad6) (w 0x86448d89070b5a 0x246c0af802512da 0x964b6821911e2 0x2dd20afc671131d)) (q (w 0xa42b9421983b2 0xd4e372874a865b 0xece30983fb09c1 0xa41ea868f0e51) (w 0xc4417944ed877e 0xe5c4d9455185a6 0xf041df8a268ad7 0x1b3e2cf856e8cbb))) (q (q (w 0x1e9e09881290eb9 0x2dfa45bc28d05f9 0x28dc324497d8b36 0x16de2db844d130f) (w 0x1ef2003c00701e5 0x18842b7898f8f06 0xd8441c49918ac6 0xd8c2a84a4186c6)) (q (w 0x2ca635f87c0956b 0x215a59ac621028e 0x11341ea4b438a7a 0x2d262b1856c968f) (w 0x15ca196c2130659 0x188a5a9c45308ae 0x25b44414b299652 0x2dd603a841896c3))))))) (q (q (q (q (q (q (w 0x192a367c59b0d9d 0x192a5bfc5b904d2 0xb4c5bb4a37946e 0x2e1e245841896ef) (w 0x5225c4c03d078d 0x27f45bf4b8b80ea 0x1840a345b98b72 0x2e56013824496ff)) (q (w 0x3c00c80150e9d 0x84c0348248973b 0x2e9e11e8300973f 0x1d725bbc61716ed) (w 0x2d541244bab8222 0x2ebe39c87be975b 0x221455d4bb18836 0x7640bc4abb86c6))) (q (q (w 0x12e408784cc9767 0x2e261008b88976b 0x2ede2cd859f0ad9 0xf225dcc78f0f79) (w 0x18cc3264bbb8032 0x3c00a8766977b 0x19aa5dfc8ef0032 0x3f413e4bc18bee)) (q (w 0x155213ec95105ae 0x1e24123495193d2 0x1aec39b841a93d3 0xd8408785509787) (w 0xece25c83b28aa3 0x6ae06381ab0181 0x8e25e2c0fd0991 0x3c1f04bc78262)))) (q (q (q (w 0x2f2e38487929793 0x24de0a389370605 0x15f25e6c53d108d 0x27a62b1822513d2) (w 0x28b24c4c12f1311 0x293c0a34bcf8e6e 0x17625e9c24717a3 0x16b42ef4bd58b8a)) (q (w 0x2f662d4866097af 0x2f6e102820105e1 0xbd25ecc5a517b1 0xd8440f4bdd8bf6) (w 0x2f8618f862a97bf 0x5245f1c30d0aa5 0x2f9e33a862a97cb 0x44400d4be98c12))) (q (q (w 0xd845ed4beb821e 0xff45dd4bed903e 0x24ec4c34bbb87ee 0x3f41e449878efe) (w 0x2fc6319864897df 0x8d25f5c0fd17d5 0x2fce2c585850556 0x159a4f4c2bd13d1)) (q (w 0x2a7c1794bf58b4e 0x2fde15785cc953f 0x109a5fccb5713da 0xd0c3dd4bfb8096) (w 0x2ff626083ca8f77 0x25e25ffc097033d 0x19d401249798c0a 0x96012831f133a))))) (q (q (q (q (w 0x1382582c3631609 0x118c1f04c0187c6 0xefc20988b49807 0xb40614c058782) (w 0x146c2a9402d818a 0x301e29b84e08a37 0x186a604c5e313a9 0x30363b68c0b9392)) (q (w 0x11fc2034c0f8a9e 0x137c2024c118b02 0x1efa609c05908fa 0x142449f4c158ee2) (w 0x19e43154c17839a 0x306e339899c9833 0x9da60ec47d0815 0x9de33b891f06be))) (q (q (w 0x135260fc61114b5 0x18443d64c218a22 0xf410d47ad8712 0x309609181529847) (w 0x135a613c6751339 0x154a3a8c54f0ea2 0x1eb2614c61b182a 0x160c11c4c2b8ce2)) (q (w 0x296a616c05b0556 0x12646144c2f8ce2 0x30ce33d862a9863 0x273e09189cf09cd) (w 0x160623f85810b99 0x55a61ac49f0bbd 0x30de03c81dd0236 0x30e62df83e70af1)))) (q (q (q (w 0x56261dcaaf0ca1 0x1d4261ec1530096 0x86a506ca0d0bc6 0x28243284c3f87ba) (w 0xbd4523821a9413 0x2b26564891c9883 0x139a57fc2af15fd 0x30fc2674c438972)) (q (w 0x31161f584da987f 0x287a623c4990bbd 0x2582624c3591646 0x22ec3a04c4b86d2) (w 0x136c4c18578989b 0x1b262b186c8989f 0x24b2628c9830af9 0xa9455e492d9892))) (q (q (w 0x7641c783b50cce 0x18144d94a1f943e 0x199457f8a129893 0xec257fcafb0cce) (w 0x2f2629c1e11646 0x19d43324c55806a 0x30fe61f82f498af 0x2a6649889cb1531)) (q (w 0x310a4d8c1f51361 0x158c2b74c598262 0x144c25a875098b7 0x24f43284c5d89fe) (w 0x317e28285b31416 0x318626c8adf0c3d 0x186a631c3c30782 0x319e5c78c65931e)))))) (q (q (q (q (q (w 0x1562634c9350f69 0xec2644c6b8cfe 0x7342aa4c6d898e 0xbcc16b8b8898df) (w 0x5ac4214c7185f2 0x3ac0a14c73904a 0x31ca63bc1cd18eb 0x2e02639c1c7039a)) (q (w 0x3441de4c798d7e 0x13e463684c918f7 0xefc1e08a3098fb 0x6f263fc7371463) (w 0x31ea640c6670562 0x7245104c7b820e 0x32163208c669907 0x321e28c81c30ea1))) (q (q (w 0x322608683dd099d 0x322e30e898f0ad9 0x2304646c3c5077e 0x16b46464c8f8b56) (w 0x321664288ce9923 0x324e1e183c109b1 0x5da647cc8f0cb1 0x1d6264ac2d505ae)) (q (w 0x69e6498519034e 0x234a64bc0991281 0x14c43334c85990a 0x6400783bc9933) (w 0xcdc1b081769937 0x31c43008aec993b 0xc7463d8c9d05e6 0x5d40ef815295db)))) (q (q (q (w 0x36c1798101066e 0x31ec18e8aed01ae 0xefc1e0841681b7 0x5d630984e68203) (w 0x2bb61e283bf1405 0x32764608c7198ca 0x31f406d8c9f9112 0x32861b4865a81b7)) (q (w 0x2d8a4c5c6131315 0x25ca651c3c50782 0x2ebc3114ca58a5a 0x40603a8101175f) (w 0xdbc45e8c610049 0x17ec16a82d702ee 0x20141e183c105ee 0x36e1b18c7d01b6))) (q (q (w 0x23041b7cc650ae1 0x36c10483c5077e 0x329e3bf8b8e81b7 0x319a654c5350ccd) (w 0x222206dcb6501b6 0x36e46080db18e2 0x32ae068810d0779 0x12e4656cc631171)) (q (w 0xcdc32b4caf8992 0x32c631b866d02ee 0x32ac0cf80370999 0x17e431d817903b2) (w 0xda433d83bd0cae 0xde06d88cf18fa 0xb9c659c6990f0d 0x31f401b8cb0996b))))) (q (q (q (q (w 0x139201bc0db119e 0x19ec32b4cb18c12 0x32e619082f2996f 0x61e17286c5030d) (w 0x32da362c31f05e5 0x19b46244cb78c6e 0x32ee2c88a1a9893 0x132265ec6d90491)) (q (w 0xdc0688cbf81ba 0xd3c0758186806f 0x15c44604187858e 0xf2c1ee803f0412) (w 0x2e0445a84c901ba 0x1dfc1e283bf10c6 0x1afc0a3805f0ea6 0x1d6436381890116))) (q (q (w 0x22e41e083c309b2 0x61c4448b651356 0x734469850902b6 0x1b1201fc825117a) (w 0x2d9401f8343192a 0x14240ad81871112 0x209445e81cd11a6 0x234c4a488c0807f)) (q (w 0x32e444482c7069e 0x180406e8177066e 0xfc4028c7b0992 0x17b201fc8d3104a) (w 0xc8c613408b98fe 0x17b606d88cf030f 0x13643aa87370cb9 0x2bb232ec3c30782)))) (q (q (q (w 0x289c44487330efe 0xefc1e0865d004a 0x133c1ee88b51182 0x17b440283bd1956) (w 0x36c4678037007e 0x32fc45e889f18fa 0x31f444f803f1956 0xfe01b80db119e)) (q (w 0x199206dc5bd0af1 0x26722f6c33f0676 0x1d1232ec67f0646 0x7b42ad47458eae) (w 0x31ee30286289293 0x329c3a94c7d8ce6 0x31b41de4c9589b2 0x35e25c87b901ae))) (q (q (w 0x32ae57682111969 0x22e41e183c11929 0xde01b803f01ae 0xfe270805909c9) (w 0x26ec2b38a8302f1 0xfc27b80110b22 0x329c39940d78c12 0x22d403a84171377)) (q (w 0x23241e084b901ae 0x2a0a64ac037077e 0x1324081817717ea 0xfc27384f70806) (w 0x325440281210972 0x325630480370022 0xb1c30186310115 0x14bc444833d117a))))))))) (q (q (q (q (q (q (q (q (w 0x2a0c0bb81790d62 0x227c1e283c30ace 0x182401f84f70022 0xdc25c80d7116a) (w 0x118c2dd408b9192 0xcdc19f8659098e 0x139c0d9817904ae 0xfc27b808b0806)) (q (w 0x182401b80110972 0x12e401f408b992a 0x18244e940d78c12 0xcf6321856c8367) (w 0x52045c08b0365 0x139c2718479097e 0x15c304842b136a 0x4b427541b3809a))) (q (q (w 0x159e02b84e6867f 0x5dc0edc1db0ab1 0x181c33985ed0022 0x19940d48558936b) (w 0x19cc30389b509f6 0x26d60f685588353 0x442f681a902e2 0x6a63398607006e)) (q (w 0x157c25682c3076d 0x96c19b833b03da 0x201c0bc817304ae 0x4446484f70a6a) (w 0x5ce01b81a90ce6 0x6a62b689230bad 0x230445a85ad0932 0x234c2de86290b22)))) (q (q (q (w 0xf141df8c490cce 0x201e1c7833b8c0e 0x172455e83231539 0x72433088050fc6) (w 0x69c27d81bf18e6 0xdcc421817902e2 0x19d42f6833b100e 0x440ad88c910c6)) (q (w 0x181c04588b9006e 0x2b420adc173117a 0xf042c888b518fe 0x56c28889d30786) (w 0x22c45c8173117a 0x2f3c3aa415b8c0e 0x69e038814682e7 0xcee3308bf70cc9))) (q (q (w 0xc7c58245ed8c0a 0x1e443ab8c92900f 0x227c04588b91946 0xb92045c15b118a) (w 0x2ebc518415b858e 0x2d9c00a4923916a 0x2b4625c898c9507 0x187a510c1d11441)) (q (w 0x2f3e17f8b0598d2 0x13ee31d84fb02ed 0x4841fe860f09cd 0x195a491c9230972) (w 0x248c01b4bf78bf2 0x1322491c08b119e 0x248c6564c7389f2 0x92491c08b119e))))) (q (q (q (q (w 0x248c4028c9f18c6 0x1562491c08b119e 0xf043da89311842 0x318c4674c218786) (w 0x323a64ac08b18ff 0x4427d8177066e 0xcde19b899289f7 0x4b427d84f90f71)) (q (w 0x5c6008833702e2 0xcde30e8bb90af1 0xfa27dc66f1179 0x195a647c5ef0bf2) (w 0x323c27d85590316 0x22f464a88b902e2 0xdc04588cf1246 0x22e449188bd0a5a))) (q (q (w 0x7cc2ac4037992a 0x32120c5c67d02e3 0x1ee201bc08b006e 0x14d42ad408b8972) (w 0x248e25c896289f7 0x262a642c4bd0991 0x5464d4c958972 0x2ee430e4c9b9192)) (q (w 0x329e25c84c6993f 0xf046538c611171 0x19bc4324c618786 0x32d64608c9111a6) (w 0x234c541852513a1 0x13146318c911172 0x32d45b28c6107b6 0x131646080371192)))) (q (q (q (w 0x424080c1011009 0x13162628cb5116a 0x1354541c52d1171 0x144430f87b51262) (w 0x7b41e183c112e6 0x149c31e84fc96cb 0x11e423d866698c3 0x32d625d84c89923)) (q (w 0xb9464880e11936 0xa0c22f8343123e 0x2324431894d1326 0x308465288b89973) (w 0xb94075880503e6 0xb1c65c88d3069e 0x308630f87c10d32 0x30842ab8c931505))) (q (q (w 0x19dc30f87b51262 0x13144448b65104a 0x12e45b344c5913e 0x22841a1815e9507) (w 0x131c2fc865296cb 0x2742610c45d08be 0x27466108c9b0976 0x201265cc1ed0abd)) (q (w 0x32e441280eb0646 0xc7c44482c71956 0x1314467889f1182 0x181426288cf0c56) (w 0x233c33984c5119e 0x12ec6304cab898a 0x3dc1de4cb9806e 0x8742c788c4877b)))))) (q (q (q (q (q (w 0x1b844e582471946 0x1cc20a873b0e62 0x11dc45a87e3057a 0x326c25184a708f6) (w 0x227c1df83c11972 0x105265cccab0912 0x22d43f180731376 0xf0464d84a3094e)) (q (w 0x26ee3208489077e 0x32e42fb85fd09f9 0x26ee65589bb006e 0x26ec2628605119d) (w 0x163c2fb88609377 0x91c651821d118a 0x1cec39886e11396 0x1f8c15e8073082a))) (q (q (w 0x129c23d8477116a 0xefc1e08c9b0946 0x274265cc6790912 0xdc44f8cb90886) (w 0x26ec46986791956 0x233c30284c5119e 0x149c64d4037898a 0xde655803708f2)) (q (w 0x1ccc3bf8c21171d 0xefc1e08073082a 0x1f8c25488b50912 0x19cc6558037095a) (w 0x22f201bc4c5119e 0x105639b80371462 0x22d42c88ca31189 0x105644f878f082a)))) (q (q (q (w 0xc844028c930049 0x2674190c037117a 0x1e2c3bf8aed1112 0x164446288c11946) (w 0x131620a8755113e 0xc843c5c6070c55 0x131420a87550b2a 0x1e1439c8c048643)) (q (w 0xc8444488c11406 0x22d424c83c5077e 0x31ec01b88bd098a 0x1056191862e8643) (w 0x262a190c6750641 0x6cc2c544c58982 0x16441fd860917e6 0xef608383bc8367))) (q (q (w 0x2222357c6af0e19 0x16ac0708b65004a 0x22f46338c63191a 0x233c460889f006e) (w 0x32bc46740378642 0x153a01bc0370642 0xc8463f470d8a32 0x26ee63888ce913f)) (q (w 0x248c44443218642 0xdc40288c10642 0x139201bc89f1172 0x2ebc20b4321897e) (w 0x22f428c8842913f 0x1464525884293a3 0x1f40ab4843806e 0x7744e8407d823e))))) (q (q (q (q (w 0x185c18741f183e2 0x28c63058be693a3 0x2bb44444b65806e 0x1dfc49884d51086) (w 0x233c30d87b70f6a 0x23041e183c116ca 0xc6c4dd88889087 0xdc4218b658626)) (q (w 0x2d9401b48439182 0x210c54688b8971f 0x30161c48304975f 0x139c5d783bd00b6) (w 0xdc09186170972 0x230442188b9171e 0x210c60d88bc9087 0x2532421c0370636))) (q (q (w 0x210c4dd4b8f8cde 0x42417a49bb9182 0x2ebc104836e975f 0x26ec44482d30626) (w 0xefc4608843119e 0x5521b7c037078a 0x273a421c0330076 0x26ee30b804d009e)) (q (w 0x19046338c27119d 0x2a024e7c037062e 0x7bc0434c718c2e 0x5540a989bb083e) (w 0x291c58440879086 0x222416983130212 0xdc4648863193a 0x182c18d8c32883f)))) (q (q (q (w 0x234c01b841f119e 0x2d94460431b939e 0x48c656441f806e 0x1f8a421c0370636) (w 0x136c20b81f100e6 0x1df43c289310e72 0x27fc0ac888915da 0x22d420f8843119e)) (q (w 0xef401983dd1182 0x45c3ea88b91712 0xf0418d8123023e 0xdbc01b83bf10c6) (w 0xc6e018815483e3 0x8b21b7c52d0cc1 0x184453343bd8da6 0x4060f88100883f))) (q (q (w 0xc023f1c081084d 0xe4c59f4843928a 0x13942018bfc939f 0xc1a4ffc61309c6) (w 0x13bc21c4a678c2a 0x16b46454b0988ae 0x2c4e2528b12967f 0x235633b81e311a9)) (q (w 0x3c00a80190ef1 0x12a400a4b65902a 0x2bec60f4b898946 0x307e4a282fe97fb) (w 0x98a63dc931126a 0x195c32982830666 0x34c17582dc98ff 0x32360e08c7485d7))))))) (q (q (q (q (q (q (w 0x12fe30784bf180d 0x301e24d81c90aa5 0x324e3758b6f0d19 0x173264dc26f0ca1) (w 0xb8a64ec2b1090a 0x24ec4dc834d1936 0x328e23583f49937 0x50a655c5ad0add)) (q (w 0x260c26d4cad9652 0x136a4c1c3eb161e 0x33c3a34caf87c6 0x4443a34cb985e6) (w 0x254624c8950997f 0x21c218ac3151461 0x139a518c77f1956 0x2a7c65c4cc18246))) (q (q (w 0x1b743de86229973 0x3316311887e9987 0x2ee630e8bb90af5 0x2642663cad90f6d) (w 0xc1c11888750b5a 0x7e455a83851106 0x21fc169861110e2 0x8bc65f4231862a)) (q (w 0x33c1698395060e 0xc4430882311602 0x2b9c02b8cb88463 0x21e451c831105a6) (w 0x8c635c81f70462 0x52218acbc7060d 0x26ec0ab487580de 0x2f1e30082f4956b)))) (q (q (q (w 0x32e63108c690601 0x32fe0fe81fb0601 0x199a5b0c64116c1 0x332e2de8cc98a22) (w 0x333633585f909d5 0x7fc0fc8a310e05 0x8c465f885c9463 0x8c65b088831462)) (q (w 0x19923e5c7cb0db1 0x263c5be4a318c1a 0x263e43885ad0c3a 0x2df213ec4bd04f9) (w 0x10125b0c8710b5a 0x562667c58708fe 0x16f42eb4cd180be 0x2d863bf8b6099a7))) (q (q (w 0x274a66ac1c70e19 0xc646624cd78c0a 0x217266ccb610f6e 0x7f40fd8cd90602) (w 0x21fc6138b610e06 0xb6418341fb931e 0x271e1a189c6931f 0xa1623382850b75)) (q (w 0x13325b0c3eb1459 0x3845444cd98bf2 0x15bc4e382e299b7 0x337e18c8c3299bb) (w 0x338630581fb1106 0x1bd2671c7090601 0x1dfc66e4ce58d36 0x7f465f87031372))))) (q (q (q (q (w 0x8c442c81ff03f2 0x220c670885d0cda 0x220a0ffc87103f6 0x3312438c1fb0ce2) (w 0x2fdc2644cc583fe 0x24d43da8cc497ef 0x1abc0784cbf997e 0x934002800306aa)) (q (w 0x77c3d6400384a2 0x5f42a785191076 0x7dc18b8003030a 0x7ec44187fd10f2) (w 0x1a643b882e305ce 0x7f466287c10f7e 0x2174118885903f2 0x11e42af4003997e))) (q (q (w 0x540f9818b000b 0x18e43a384c708c6 0x195c08380f70bf2 0x21e41a18bf70cb6) (w 0x7de31c88608317 0x1e0c4a685ab16f9 0x21b40c582e30df6 0x220c0fc81fd0006)) (q (w 0x1ff4118885903f6 0x269c43f400390e2 0x312c40e418b83fe 0xc0c582e701d6) (w 0x7ec44181f903fa 0x30ba001c23110b2 0x309a0fdc6110712 0xc8c61941ff8632)))) (q (q (q (w 0x94608c84c4849b 0x7e40fe818b05cd 0x26aa0c5c23110b2 0xc434818b01c2) (w 0x67c5d184ce8007 0x7e629684e08317 0x1cfa0f8c1f11009 0xf1439641fd878a)) (q (w 0x11e61e285648463 0x30ca262c4b91961 0x181462b45658c0a 0x1cb630b8c588d5f) (w 0x9f239fc59b1611 0x19bc463427d802e 0x1eb63078bf88e8f 0x16e23fec67d1361))) (q (q (w 0x184457f45b984ce 0x20765238c3e900b 0x1632043c317010d 0x2f122c4c5890be2) (w 0x113c2db458d897a 0x21e09180868b6f 0x26a241dc0cf1565 0x158c50148598422)) (q (w 0xc0748b6a90bb 0x21b661184cc90d3 0x21c655c89ef1011 0xa1632d8285033d) (w 0x21e611282c719c5 0xb1c43fc69b0dad 0x17442b74883844a 0x90c2e8c8790f0e)))))) (q (q (q (q (q (w 0x8442b182251106 0x174459c48839672 0x17462b182250486 0xc2ce85b10dcd) (w 0x269e10b82e68b63 0x26c611380610489 0x210a4f7c4630cb5 0x1362501c9351262)) (q (w 0x2ae61f58ab3896e 0x2bfe1738cb30ae1 0x15ea2b5c6110ad5 0x28ce147828d1466) (w 0x2c2624c85ad1411 0x2dae2b183eb0af1 0x28c631b86711461 0x1daa5bec9051739))) (q (q (w 0x2e762d68a0b15b2 0x2e8e30d8c150aa9 0x148637487650a41 0x15b25e2c3eb09b1) (w 0x2fde2f383d10b5e 0x2fbe264811117dd 0x17125fcc2cf0601 0x280c3da4c15852a)) (q (w 0x2ec430d4c238c3e 0x30ce2e4866a9763 0x316a4fec9fd13b9 0x30245724c3b9876) (w 0x163c2d28aa898af 0x2c8c3f34aa98c1a 0x316624c849f11c2 0x1772002c0050ab1)))) (q (q (q (w 0x2afa658c28b052a 0x1dfc3d74abf871e 0x184c1fd8ab0997f 0x1f8e1ee87e29563) (w 0xfd2662c51d09ad 0x129c0074cdd8e5e 0x19bc2b54ce1895a 0x154c227854e99c7)) (q (w 0x1f0e00187c299cf 0x1a12340c0030d01 0xc34746858006 0x1a1e00186868d1f) (w 0x1baa346c0030d19 0xc37646eb8006 0x1b9e00186e68ddb 0x1aaa354c0030d51))) (q (q (w 0xc12946ab8006 0x22ee00188ba84a7 0x267a5c9c0031725 0xc276499f8006) (w 0x1e001800689db 0x31325ccc0031731 0xc6494c4d8006 0x324e245899e8007)) (q (w 0x33a64cf83d10ad9 0x3fe07a80ff11a1 0x1baa3b1c6ef0ec5 0x8444744ceb8d1a) (w 0x239424d87f699db 0x1a76340869c99df 0x1dea678c4990bb9 0x23ec00c800f002a))))) (q (q (q (q (w 0x33ce34784388ef7 0x272c18085e90af5 0x1f043da8cf58e12 0x33e6311822519ef) (w 0x33ee0e18c4b0ff1 0xdcc1c4894b1005 0x33fe10882e699fb 0x37606e84f902ed)) (q (w 0x17cc09183170611 0x48c63844f98c02 0x1b943af850c98e3 0x145c28987409a03) (w 0x2f663078bd89a07 0x34161ee8107099d 0xf74267802f084d 0xe9c1d1878a805f))) (q (q (w 0x1e2e1a3899e87bb 0xe24683c94b115d 0xdcc30d87c10e12 0x342e24c854c9a13) (w 0x2452686c2c7179d 0x1952684c3dd1a12 0x241232ac5a30b52 0x1aa43904d0f8422)) (q (w 0x17640118b47052a 0x281c12485730bbe 0x1ef4370877f06d6 0xd341a387c10f6e) (w 0x8442d687e50c46 0x344e10882489a23 0x28a416282ff115d 0x16c2c24d1585e2)))) (q (q (q (w 0x180443645858b0e 0x21b612c82f905e6 0x345e2d385a50b09 0xdcc1768b051a29) (w 0xbc412c821a85db 0x4441ee891505da 0x22641d1839d10da 0x1c941fa42ed9a12)) (q (w 0x100c19f439d8e82 0x187c54587c0867f 0x18845aa824687bb 0x55c06781589517) (w 0x34261128a0096ab 0x1c2468ac2250605 0xe2445786210f82 0xbb6176890d06e6))) (q (q (w 0x26725ecc52d17b1 0xbb448a83a70746 0xe9e0e2814685db 0x267a1a9c3530941) (w 0x1814331499d8b6a 0xc745d74d198cea 0x346e07b871c975f 0x22bc611c2251845)) (q (w 0x183c308851111de 0x346448a86630cce 0x34762d485a505da 0x82410882f11131) (w 0x1844457822507ba 0x8e41834d1f8bea 0x22bc35c82d30256 0x97426885411846)))))))) (q (q (q (q (q (q (q (w 0x347c33585110aea 0xad422384450cee 0x316c1d682111132 0x16b430d87b70efe) (w 0x346448a86711232 0x24142d485a505da 0xc52690cd1d075e 0x10aa18ac6b905a6)) (q (w 0x91c2be805f07c6 0x2efc18a88af044a 0x122462c88991a42 0xdac62d85df0422) (w 0x1ef4370877f1396 0x186c3e087b70f6a 0x158c130825d10fa 0x24642d685750b26))) (q (q (w 0x19dc3bd8d1f0ce2 0xebc2238441088a 0x346448a8d1d075a 0x24142d485a505da) (w 0x8941234315856a 0x316633d86548857 0x195268ec6bd1919 0x246455d86558ce2)) (q (w 0x41c0ac4d1f84ba 0x348e1f584129a43 0x16a425c86170c05 0xb8a692c2d30b4e) (w 0x844163824913b2 0x16941768d189a4f 0x18343314d298b52 0x34b603782469a57)))) (q (q (q (w 0x3372697c0251131 0x16a46954cdd8d1e 0xc5448682ed0b4a 0x8445c282e69a63) (w 0x22642cb841d16fa 0x299c162860105a6 0xebc2d385a50b1e 0xbb431187c10d32)) (q (w 0x111c69489151a62 0x243430a8441088a 0x28a444c42ed862a 0x8245be8a07083b) (w 0xad4176821d0486 0x1f0437083af075a 0x34a448a8d310c46 0xbb62208445088e))) (q (q (w 0xffc2c7821d0601 0xb1406981110e3a 0x226417c82f10bea 0x169c2d282090422) (w 0x2df431187c10e12 0x28a62228441088e 0xffc17885f50b1d 0x3f4088871d0436)) (q (w 0x21b42d385a504b2 0x344432c891890db 0x16a415a886d1132 0x2df420685a30b32) (w 0x8742228441088e 0xeb415a8a2907ba 0x245418a890d075e 0x34c417688af1a52))))) (q (q (q (q (w 0x161a176cd290b2e 0x16942d382ed0c1a 0x22622c3c315121a 0x86c17883dd0422) (w 0x245412c82b516fa 0x110422284471a52 0x87469883af075a 0x185411a80090bea)) (q (w 0x161c12e8315121a 0x824108841c87bb 0x187c3e086e10486 0xf7468b823516fa) (w 0x97415a8587043a 0xbb469883af075a 0x34a448a8315121a 0xbb62208445088e))) (q (q (w 0x30ba18ac4b70e85 0xc8c55143ad8c1a 0x15c11a43dd8c0e 0x107618b8c24846b) (w 0x110608c80f702a9 0xee01d80d10791 0x1c24068cb5b09b1 0x161e3da89310f82)) (q (w 0x346a2d1c4b918d9 0x9c42b74659820e 0x343c171486d84da 0x299e1f58ac89453) (w 0x2b7203bc69d00ed 0x1d4124469d87e6 0x8dc02d872c9547 0x16c2b342378472)))) (q (q (q (w 0x24c44e58a6680b7 0x1cb6376879a8acf 0x220a533c5c1133d 0x220e1088c5b139a) (w 0x18cc4cf4ac98b5a 0x2d6e081815295bb 0x55a5c2ca990d69 0x336c3d84c2580f2)) (q (w 0x26e410885ad05ce 0x252c38189050efe 0x22bc62c82c71232 0xc7c18c839b1132) (w 0x189c312866306e6 0x16942d48cd7184e 0x189e10882e28c4b 0x32aa50eca1d1415))) (q (q (w 0x295262cc5630422 0x29562d285a90c22 0x1c72655c3731295 0xb8a38ec0c90146) (w 0x1ca41ec4d178592 0x1c743474d1b8d1e 0x17c0348061018a 0x29ca38ec2ed1192)) (q (w 0x29ce25e82db024a 0x34a611383f31619 0x124420d84530aa9 0x34ce03a841a9a63) (w 0x34d637382230d0d 0xdcc1128d2b1219 0x16942d48c7b1086 0x8944864d2b9262)))))) (q (q (q (q (q (w 0x16b44824d378606 0x23bc69588ae9a73 0x19dc5ec8a551a57 0x188c3e087b50e12) (w 0x2f66312891511f6 0x16941b986770ccd 0x34ee47d8bd90a22 0x34f631984ef0c91)) (q (w 0x34de457860d1a6d 0x34ec33b8a550cc2 0x2f6428885a50b52 0x23ec31187c10e12) (w 0x34aa47dc625122a 0x19c46178a550c1e 0x1f0438487b50b4a 0xdcc31289150c46))) (q (q (w 0x34ae4a282e697b3 0x22646878249027a 0x1b840e688350aa2 0x24c43e08d0f8d32) (w 0x205447d86230f6a 0x2cba69dc625122a 0x34fe2a7855309fe 0xbec1bc871b1a76)) (q (w 0x1efc3b888c90b32 0x189448a88fb0c46 0x243269dcbd91232 0xf8c10e82251552) (w 0x21f412c84db1086 0x1502421c5a704c2 0x184469d866b0342 0x16a42688843115e)))) (q (q (q (w 0x150c22384450b4a 0x1ed449887c10e12 0x189448a88fb0c46 0x34444824d3b86e6) (w 0x20d45d488991a23 0x153c2a985090932 0x19ac29e8853038e 0x246469d88ef0c1e)) (q (w 0x16942d4837317b2 0x188c3df87710b32 0x189448a88fb102a 0x226452a8d069753) (w 0x1c2448c8d1f0ce2 0x189448a86230f82 0x22bc4988d0e97b3 0x2ea43e087b518f6))) (q (q (w 0x189448a88fb0c46 0x1c740a34d07902a 0x20d43f98b8d16e2 0x122424f8b2f11c2) (w 0x154c61884ff0a12 0x15040d08d070a9e 0x22bc30883890cd6 0x16942d484d118f6)) (q (w 0x23242cc8447088a 0x1afc3da854305da 0x1f045ec87bf0ee2 0x2ea440a88fb0c46) (w 0x344238ec625122a 0x71c44c85530932 0x19ac29e88531a4a 0x16642d285a90712))))) (q (q (q (q (w 0x188c5ec87bf0ee2 0x2054312891511f6 0x1c74477860f1752 0xbfc16286028fe7) (w 0x1c242d385a90972 0x245430786230f82 0x1fcc470c8af0c4a 0x1c765d4871d11de)) (q (w 0x177c14c826f0dd5 0x17a41668b2f0af6 0x2fe4180868d0d1e 0x89403480610486) (w 0x22bc48685130856 0x183c308860d11de 0x16942d483730cd6 0x1b8438488c90b32))) (q (q (w 0xdac3da89cb0f82 0x23ec40a86230f7a 0x1c742888625122a 0x19ac3088d368857) (w 0x16a428c8853071e 0x34ba3f9c5110b4a 0x19ac1c488af1296 0x10ac3f988ef0c1e)) (q (w 0x16942d4871d0a22 0x205431187c10e12 0x10ae312891511f6 0x39434383f109b5) (w 0x2264171888b041e 0x142421c88350aa2 0x192c32685b309fe 0x1c6c3558331065e)))) (q (q (q (w 0x2e641bc87130e2a 0x19ac48c85410342 0x210c4578611185e 0x11142d285a909a2) (w 0x150c4648599088e 0x24ec3e086990e12 0x188c3da89310f6e 0x189448a88fb102a)) (q (w 0xdcc21582bb056e 0xcc4194864a865f 0x13fc24785d5133e 0x71c2a7855319ce) (w 0x19ac48c853d10a6 0xcbc477860f185e 0x16642d285a906e6 0x1dc43db893b1192))) (q (q (w 0x23ec40a86230f7e 0xaec15b8625122a 0x11cc3c5432f8856 0x23242cc85d70c96) (w 0x2b9426d85e31a72 0xdac49887b71276 0x1ed415d82b70f7a 0x1dc42a6850509fe)) (q (w 0x189448a86230f7e 0x23ec215832f17b2 0x73441a85511132 0x1ed41978c7b115e) (w 0x245447d88150c46 0x18d456e43318c4a 0x123c2ea854b0c92 0x23242cc8331092a))))))) (q (q (q (q (q (q (w 0x23ec31187b71276 0xcbc5ec82bb056e 0xcc631289150856 0x154432583471131) (w 0x17544cf88350c6a 0x339c27f8509091e 0x22bc198854f0aa6 0x1ed4464859918f6)) (q (w 0x1efc3b887b71276 0xaec15b88fb0c46 0x2454215832f17b2 0xd1c32543318c4a) (w 0x1c564cf83f18c6a 0x339c27f848f0baa 0x22640e3854f0aa6 0x19ac29e8d2510a6))) (q (q (w 0x16642d285a90712 0x1dc43db893b1192 0x23ec40a86230f7e 0xcbc5ec82bb056e) (w 0x183c31289150856 0x23bc470833111de 0x199a197c32f0662 0x24645ec867106e6)) (q (w 0xcc619785110b4a 0xb343268505133d 0x243411283010bca 0x19ac308860d115e) (w 0x14643f98b9906e6 0x16942d485170a26 0x1c6e28888c90b32 0x22bc42981c71665)))) (q (q (q (w 0x19ac1b98389071e 0xcc438d88ef0c1e 0xadc15d832f0a22 0x1c2435f893b0856) (w 0x23ec31187c10f6e 0x189448a85a50b52 0x9ac2eb432f902a 0x19c452a426b8bba)) (q (w 0x10ae2848a508663 0x299238dc3ed0d0d 0x2e6a38ec0450086 0x1e2e2d285a90c22) (w 0x1fce48682250601 0x28a240ac5e10af5 0x245431187c10d32 0x238616388438c4a))) (q (q (w 0xec41a187e51209 0x246452581df1132 0xc5c1c483310a82 0xbb422384450f16) (w 0x23ec2688543065e 0x8746578aa88663 0x169c130887d04b2 0x189462b891484b3)) (q (w 0xd8441a85090686 0x77c176838f0762 0x226468f832f063a 0xa642ee426191f6) (w 0x267c65882b705fa 0x166413085170a92 0x1f0438488af1192 0x16cc4fd87bd06d6))))) (q (q (q (q (w 0x1edc49d86510b6a 0x275431985e50c36 0x24541b088350a12 0xd0c198862511f6) (w 0x77c176838f0762 0x226468f832f063a 0x87c2bd890c84c3 0x173c335899f0c1a)) (q (w 0x303c2aa85110a2e 0x16d42f0863304c2 0x19444fd89d50b66 0xd0c1b088350a12) (w 0x16a41c781df0762 0xbb446485990b4a 0x24ec197831d115e 0x1dc43da89cb0f6e))) (q (q (w 0x226468f861b0f7e 0xcc431288fb122a 0x89412c890c84c3 0x23ec28c82599406) (w 0x214a176c7b51262 0xcc445782ed04c2 0x98631289150c36 0x245407088591209)) (q (w 0x24c412c42ed8c4a 0x189448a86210f6a 0x1fca12cc331115e 0x964288866b0c1a) (w 0xb1c2d285a91956 0x98431087c10e12 0xcc44578625122a 0x986115869c84b3)))) (q (q (q (w 0x210a17ec10702a9 0x2ddc1848899058a 0xcbc0918617062e 0x163a198c25911de) (w 0x183c335890d09be 0x16a411a8301044a 0x22bc2d3825d0b4a 0x11161f18b0c846b)) (q (w 0x9644778923065d 0x22bc1c48330888f 0xcc6223889911c2 0x30122ccc2710bbd) (w 0x169e19785a5862e 0x22ba176c2ed1131 0x243411b85a710f2 0x23bc25c825d1316))) (q (q (w 0x226431187c104b2 0x8de3128915088e 0x133a12ec659065d 0x139c02d825d010e) (w 0xcbc25c86170b4e 0x20d40f3818a810f 0xbb432a8919069e 0xd0c11b8087115e)) (q (w 0x23bc22388990662 0x8d2043c32f04b2 0x48c45782ff06e6 0x22bc1638b05065e) (w 0x23bc19780870246 0x2454223889904b2 0x79c5ad40878c4a 0x8de0308144846b)))))) (q (q (q (q (q (w 0x96623a846d0bb9 0x8e212ec53519c5 0x2c0a176c0530552 0xa2c116432f847a) (w 0x922198c2450492 0x11c122444780de 0x169e389837a88db 0x16a61b1867d0501)) (q (w 0x192a2e7c38f1461 0xad41db46258c6a 0x19660b481b68cab 0x20fc44e825d1121) (w 0x94c387469d910e 0xd56134825386aa 0x1b9a387c2cd0dd5 0x25b440c43bd877a))) (q (q (w 0xe24184478b9002 0x22ca41ac3170fe7 0x80c13148438d72 0xc24185837f070a) (w 0x7c5ca4309810e 0x7c013824890a7 0x16842cf87aa90fb 0x1b4636883309133)) (q (w 0x22be23584730bad 0x154a464c0a300b9 0xa542ed48e188d6 0x2132477c2b7048e) (w 0x23ee45488f504ba 0x7f241ac6111069 0xf941f589058de2 0x2456308830e921b)))) (q (q (q (w 0x296a48cc31702a5 0x1b9a4c5c6110712 0x2452514c2bb056e 0xd1c68b49158712) (w 0x10e436a822c9463 0x1922116c3e507d6 0x19dc27d46d58bca 0x292e18e82f889f7)) (q (w 0x19aa029c0530471 0x11b2528c1bd090a 0x177a236c4d9008a 0x2956597843908aa) (w 0x2996308838916e5 0x2aa61028203060d 0x2b76105834b05d1 0x2c3630883890cc9))) (q (q (w 0x2b9a2bfc2250afd 0x47c3ae4b33862e 0x2e3611283f496b7 0x98a48fc087123d) (w 0x21c1c54263810e 0xd76043835c8717 0x2af251cc0871471 0x21c5664abd810e)) (q (w 0x26de04389b6959b 0x2c8257dc08715f5 0x21c5954b21810e 0x2a6e0438a9a9657) (w 0x97a007c087001d 0x21c1c8425f810e 0x2a760438a9c8723 0x2c8a13dc08704f5))))) (q (q (q (q (w 0x21c00a4b23810e 0x660438018802b 0x9da5cac0871791 0x21c6154277810e) (w 0x2ea60438bba9737 0x314a402c0871009 0x21c4964bbb810e 0x287e0438a1e925b)) (q (w 0x31fa3fec0870ff9 0x21c0d94bc9810e 0x2f660438bfc8367 0x33825c4c0871711) (w 0xb343d54087810e 0x177c14785c48f57 0x173c44a4bfd8bae 0x25f448b45cf907e))) (q (q (w 0xc4418e8802980b 0xed42e48aba9857 0x314e33b838f0cce 0x1eaa62bc1150eb9) (w 0x78c3fd47ab8c6a 0x20b24b4c969101a 0x1e5a63fc1e703e6 0x2ccc3b94cab801e)) (q (w 0x2b6456286509667 0x1c2e354870a958b 0x32be4cf83750a41 0x338600780190ee5) (w 0x338e0f081d90fb1 0x186c3db893b1589 0xd7c48f4ac58b5a 0x6400a8caa9a0f)))) (q (q (q (w 0x343e384894a9957 0x80c5994d118f82 0x5c102800d0026 0x345e22a85d69667) (w 0xb8a4cac1df1329 0xfb426c4d1f8bca 0x34be64e81bc9a4b 0x98c30683930cce)) (q (w 0xe646404d379656 0x18341cc8c329903 0x32066408d369867 0x2f269bc5ad0ae5) (w 0x2ccc5cd4d39814e 0x35060e08cac9a77 0x102c23e847f0cc1 0x1bce31986f28817))) (q (q (w 0x33825adcb5b1165 0x17042ee4ce1802a 0x351622784129a87 0x351e095812511a1) (w 0x1772667cccf0b15 0xa45754d498f46 0x14445834d4b803e 0x353664e81ba960f)) (q (w 0x23426a7c04b026d 0x1f1208ac1150236 0x273a6a8c4a7095a 0x13624e7c2631426) (w 0x14cc3e24c5198a2 0x355629c87c49aa7 0x1d426abc6871a05 0x8a42bd4751838e)))))))))) (q (q (q (q (q (w 0x16cc4ce4d598b82 0x356e1c786ae933b 0x14643a84d5d907e 0x357e1b488208ea3) (w 0x35862ef846f0bb1 0x10625e1cbc3028d 0x14c43e24d638e6e 0x14fc6aa4d658a4e)) (q (w 0x144428c8d5c9aab 0x46e08d8c569abb 0x19aa62bc5bd0b11 0x33ca6b3c1bd193a) (w 0x290c0a14d6987da 0x35b61488b989ad7 0x35c64a58d6f8602 0x24726b9cb2f0a99))) (q (q (w 0x1552543c499150e 0x1a226bac1d1093e 0x7143fa43938726 0x35de29387c48d13) (w 0x65a0edc53503b5 0xd641a04d7982d6 0xfcc1f78cf28683 0x315e1f18c569af7)) (q (w 0x26026bec0a90189 0x2b3c4714d7f8c82 0x14442b54d8191fa 0x50a2b5c51910aa) (w 0xfcc54c8d838d6a 0x14e429f8ce09b0b 0x175c3d185529b0f 0x281650284d68f47)))) (q (q (q (w 0xed413dc2a104f5 0x88c1f68a529b13 0x11f423b855a9b17 0xedc15a878c9b1b) (w 0x2b366c48acc8f1b 0x16ea578c07315e1 0x17243314d89959e 0x20c440f8b21123e)) (q (w 0x363e31b836706d2 0x26ca6c8c0731455 0x120e31b86630906 0x21d2512c1d11449) (w 0x24b4417487583a2 0x24b643987ed109a 0xcc412486d31451 0xee41ad8b229b27))) (q (q (w 0x36561c381e10722 0x221a56ecadd0f85 0x1eba6cbc31f0632 0x17324e3c2e9138e) (w 0x290c0a24d998556 0x2ae05582629b37 0xeb26cec2231409 0x2c841b3891f0b92)) (q (w 0x315e10e8c56875b 0x17622c4c21d0b11 0x173452d4d9f8f3e 0x368e22f88609b43) (w 0x194a6d0c4831b41 0x13cc0b14da39b46 0x299e2df8a6689e7 0xe5c08e8d2f083d))))) (q (w 0x34be6bb8558883f 0x5e26bbc20b05c5 0x194123417989ee 0x369e22984ec9b4b) (w 0x331255fc677157d 0x7c403b4cc5896a 0x33761e08cdc80ef 0x4e7c35d139d))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509734935509093791509123785356886020),(2,140752589545632),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,99512312578073),(22,7674638256168252850309),(23,114362699792517),(24,828761849185075337),(27,1491011),(29,7342691439533838475398),(31,1108007568553951367),(41,126455515504783),(45,1108003719927357575),(59,21761550277852453192908804),(62,7416419880578728534151),(67,1013429776952729733),(69,15101255830),(85,6862963503626974257287),(86,113260906021007),(102,15827675737901775355923),(104,12618969110135272095799),(107,136904097587335),(109,1612420065151172678),(110,116010960257179),(127,9150292209824074612856),(128,8120770627),(138,9150301217023463555192),(141,9297875169613139968124),(156,7896021713497137275014),(173,1387141674270367764),(174,124824616366435576399953939),(175,16980476092),(182,1126021967331434643),(184,140752589668505),(185,1544788003401547801),(186,1040449725517054102),(188,1004404982089474194),(195,2039961),(197,900823290305814676),(211,1261048029985841169),(212,4058770140507771895876),(213,62870636590030026458628232),(217,9187519004480523280566),(237,140752589152413),(248,548888),(251,140754468692172),(252,1108009217821393094),(253,16980492471),(254,222108194734179),(255,2039991),(268,1153024870512320669),(269,11544076420),(278,144294679154188313281223648958407906746374),(280,218259904036963),(282,101165607100566),(283,153933305774087),(284,126455515504774),(294,139104933036185),(296,1040449724912705683),(297,37480611392548597035008028),(300,202316515500080),(302,139103321907359),(303,9445872477612232949920),(304,13209409044479287418887),(305,102266259734690),(309,202317522141229),(314,126034501461787381667758092),(315,68009124838320896237371540),(317,9445872481460993532066),(318,110513268105363),(320,1153060605445734581),(322,9445872479809846878356),(323,6936768500364279586829),(329,1396146124410445839),(331,13758963860),(334,130870278536229392593764366),(366,837769598330101906),(373,837771247731761301),(374,15436406927),(382,828746454143139973),(386,855785096552431766),(388,9076626847213796294806),(390,2892057),(394,15385134050510213890067),(397,6789217068524472811668),(400,1108007568822427798),(406,1603340847749963781),(407,13208364209366676840457),(408,89471357796394751366332422),(411,544996034964373574),(413,9445859000901500125390),(414,107599010185718710017753149),(415,74357461301979076927676551),(416,9224227823600260079773),(425,2150173129678439523142843855552528),(426,37480611392548597236351004),(430,851279847053607069),(437,3481969),(438,1747438441694011396),(439,9445859000902037020887),(440,1135011022027219100),(444,174826577117214),(446,12818235422),(453,105014904504479),(456,77378189259870929595662481),(457,8191196629828961018006),(462,2150187984958800258232302042628102),(467,1261024939771830280),(470,139103724609698),(473,127008492937417),(478,262474118076966323544475885574),(483,887298196832829572),(484,896305396087570564),(485,950348591616016516),(486,124804368744580),(490,1459208065542299652),(491,1459221259681832964),(492,1459221259950268420),(494,136904701649049),(496,112163609419908),(504,1711436585125765173),(506,12027736546106405347334),(514,963883583378350214),(515,1035941177416278150),(516,1035945575462789254),(517,77380476935385088490266758),(522,140754200363161),(526,968374535937269908),(527,75566350228087963141791897),(533,12987070831177568067609),(540,15053020595190753755202),(542,923326993851793540),(544,968375085223272584),(546,1612398074918641702),(547,1333091880396857361),(548,119860593524899),(557,126941195970631135958433804),(566,12618906059741294002183),(572,213861857525859),(577,1153060609338237118),(607,14698602694),(609,123705729663118),(610,136904097587350),(613,9150553421901131186296),(625,122060220711062),(628,9150553435095270719608),(630,2804229396311583113222),(633,10404391531424638009371),(634,129661795582611912733114394),(636,968389931113570457),(637,123709018079391),(653,12986944721041146249247),(656,262472306053458110236139733022),(680,12282405021),(690,16980582584),(691,15237474527328594370598),(693,633901773822614611312606175319),(703,1612349146650951735),(704,131407277514926),(706,9076870068535266394247),(707,1697904892972613687),(708,1071984270166769703),(710,1482899),(716,1657368647431487533),(721,1761413),(722,100616455266454),(723,1765445692438200350),(724,139103321915573),(728,14610321265866765189166),(731,14021128846212858519629),(732,14021128846212858257453),(733,15906472108),(738,1648378493358686254),(742,131407076245678),(743,9335052399377201397790),(744,108209781791927237838544932),(758,9445859002550767567054),(786,1711436585125773371),(787,1387164214594281522),(790,136905708339353),(810,1153025970829262897),(812,57430876234641815261855886),(814,16711950489),(819,140753462083774),(820,1351821),(832,1751936540138848260),(833,67102393472023290916814995),(834,1769950938648330244),(835,1787965337157812228),(836,9150233644879191466009),(837,15237379927543069704211),(838,1823994134176776196),(839,1842008532686258180),(840,3121495),(841,15385147558008749203476),(842,3022969),(843,463922444504735799),(844,3547445),(845,227052842532902),(846,6641386365669414961182),(847,3350797),(849,3481873),(850,3514641),(851,3547409),(852,1751958533056086060),(853,1769972931565568044),(855,137455665397950),(856,14094344349),(857,3350805),(860,12282405014),(862,3514649),(863,3547417),(864,3318043),(865,3350811),(866,1121499673456427156),(867,3547421),(868,1603350193733673028),(871,195720251220004),(872,118485651254122146397487110),(873,3252519),(874,1711436585126035507),(877,163284725137456),(878,3481897),(880,3547433),(881,128452426897000134244352014),(882,14352044320389790793794),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1842030525603495980),(887,14794766178158820032578),(888,14942340130748496445506),(889,126035128804232467466305562),(891,3579091736498750930976),(892,3121461),(895,14056905428455328612372),(896,6936696435076882399379),(900,3547447),(901,32038784983802034472189980),(902,12986944727638752886815),(903,14905446623357811671084),(904,1711436584052031547),(906,517249969098023311461261407400700556984364),(909,119989097659022580941733892),(910,12618969110134265028615),(911,3252549),(913,2761029),(914,3252551),(915,3318085),(918,1652879341253935148),(922,1661872247864344584),(923,3481929),(924,3514697),(926,3318097),(927,15053034108739421585474),(928,14610298737421724516418),(929,1878068121400131634),(930,1544801748974714930),(931,16980386002),(932,80273342496875),(934,4058747614811979825190),(935,80273342496868),(936,3579082729299630088217),(939,3514711),(941,900800198816596040),(942,1134987379439861884),(945,12876304794493026664514),(947,963850593599782998),(952,3514721),(953,819735405523927094),(955,1035908187637710950),(956,684627416702812184),(957,1008926177124515936),(959,3416421),(960,3449189),(961,3481957),(964,2941225),(965,83571205636120),(966,5192767332575173048481455815802918),(967,3481959),(971,810728206269186100),(976,544994933439070225),(977,4058770138308480204832),(978,657604719426961424),(979,9298127387684947132540),(981,15237573608719084118071),(982,9445872502903752286414),(983,13135468948546837192724),(984,1603340847750348853),(985,1878056574514593845),(988,123709488251030),(989,1153060609605869629),(993,6247244621162532862840330510303238),(994,1117012568181407864),(996,180871810457608),(997,1337628469735735332),(1002,7268841412844082880644),(1006,107605761626495690752827428),(1009,936859236700397701),(1010,68726255222837),(1017,1107986675685277846),(1022,9335065912380543484049),(1026,77379443638467942919012514),(1027,140754468937909),(1034,1612356293946564646),(1038,905324692319387796),(1043,1153060609606918317),(1050,100617260572822),(1053,1108003719121903763),(1057,1135006621967024182),(1058,711649014467035166),(1065,162730271219717),(1068,544991083940454420),(1070,1603338098971279413),(1072,140754468946124),(1074,17181941908),(1076,14942159953224739758086),(1078,1603336999258267693),(1080,109961364504585),(1082,1261061223655571473),(1084,238051180077109),(1086,162730942308357),(1087,163281168121894),(1089,486445391383289909),(1093,544968543817842708),(1100,227056332455986),(1103,544975691784421384),(1104,544968543952085012),(1111,202317387915335),(1115,11437229051170506792998),(1117,119998505593084561551015940),(1119,122407650373614628820762655),(1121,1153060609606918354),(1123,17181941970),(1124,59847953106111429574983815),(1125,486442088486084625),(1126,1130534910794539170),(1128,1116972980930379896),(1130,1013428126007705759),(1136,12986944728737727963168),(1143,13578136763118928650248),(1149,1139465687749017630),(1154,262474119626695511910847709250),(1158,2150183035919168982243682177048642),(1162,100617260679318),(1164,824246703007907988),(1166,12618036868861838114889),(1167,12819202210),(1168,15101198496),(1169,14429888665),(1170,154487692648518),(1171,3468379737510031597576),(1172,3579060201952221798408),(1173,1540284404713701407),(1174,9445561683048321482768),(1175,118211594543302),(1176,3383639),(1177,180875971715142),(1178,3383607),(1179,2287643984012358393864),(1180,2287643992258695602196),(1181,3416445),(1182,3121505),(1183,37783433354953239219109920),(1184,65892360838755939798630540),(1185,28412966863747914834059281),(1186,188022797295667),(1187,2056340),(1188,1153045214564843677),(1189,170428463505461),(1190,17181941996),(1191,122060220809366),(1192,3579082721602243395592),(1193,3121521),(1194,4612235518062315143248),(1195,11363464594523139842073),(1196,2072812),(1197,141303955292256),(1198,1134995625105686558),(1199,1612349146651205702),(1200,2072764),(1201,14094344345),(1202,1116981226327769118),(1203,262472003637517751443241058334),(1204,88517128732696),(1205,17181941948),(1206,2072757),(1207,29319919527919614859722784),(1208,136904701452472),(1209,15101313184),(1210,1843359),(1211,139103321890989),(1212,16980582632),(1213,139104932913353),(1214,208915598762076),(1215,810730402070560798),(1216,17247993976),(1217,3800484194429417627686),(1218,828762947891486870),(1219,15385147566807594008644),(1220,968375087236792479),(1221,140754468847799),(1222,14094541001),(1223,9076653871010986516646),(1224,544994935452770340),(1225,16980385980),(1226,88520953937948),(1227,3121511),(1228,84122639171612),(1229,1387138925356941332),(1230,309517956961044677848063229998),(1231,262470492037476332793191841836),(1232,103366442524819),(1233,7933005284632488460420),(1234,3088693),(1235,11363649242107861958661),(1236,544965795038658580),(1237,1761428),(1238,968375087236669593),(1239,9076653869361651695763),(1240,1333122116966621191),(1241,1153060609338359998),(1242,140752589668509),(1243,105015844151461),(1244,3416373),(1245,7932928714642126086279),(1246,112713432014995),(1247,140754468380829),(1248,83571273211928),(1249,810736453881167924),(1250,963858841211764822),(1251,881506404705173514148538253332),(1252,3449209),(1253,3383655),(1254,2941285),(1255,6678505075586893078685),(1256,7932955736241568268438),(1257,16712122600),(1258,563017031751532604),(1259,9076870063035359150228),(1260,2531625),(1261,7416419867934143488133),(1262,1711436586065633340),(1263,114859316620744659466362916),(1264,83566440783896),(1265,13540387581146570522690),(1266,3449161),(1267,29319845686892426971840520),(1268,3800484181233130151944),(1269,29319919473868721944264712),(1270,1153060609338491102),(1271,1153060606586691772),(1272,61964864639088881522802824),(1273,1878069772278267964),(1274,1589839396126556220),(1275,37783433305410893599178784),(1276,1387141674270367780),(1277,1711436584052023325),(1278,114861087508179586625536036),(1279,8523395679379461947524),(1280,1396149973036736550),(1281,1860038328989442086),(1282,3468379744108645072934),(1283,1333121018596032550),(1284,37782916796576829731733536),(1285,1585320401322975264),(1286,37782510954696409709248544),(1287,1544788004811014176),(1288,117656133673046),(1289,138000387637410),(1290,3468379737511575330854),(1291,1711436586065297453),(1292,3121433),(1293,140754200363239),(1294,29319845655344686706098184),(1295,9445732866022509371549),(1296,1585320401456799761),(1297,109959552278600),(1298,153938137653265),(1299,1477220814650114073),(1300,217710416314417),(1301,1477234008990990344),(1302,1477234008990990361),(1303,6936818032816711508108),(1304,1387177408666705956),(1305,108210298300736012535848998),(1306,1711436585126035539),(1307,114861087508179586625601596),(1308,103915996954786),(1309,3984933619668022067232),(1310,9224371956382669463709),(1311,120410617405597),(1312,103915996545052),(1313,2531609),(1314,1391629878721413128),(1315,828761849185280148),(1316,10920927395334150471705),(1317,846776246755074196),(1318,109960827248721),(1319,2433305),(1320,619044376771883155458056511638),(1321,3210102802481504731174),(1322,8276134274198908866357629110730800),(1323,9224227824150620070042),(1324,153941627371545),(1325,1153060609338491070),(1326,1121513967375269942),(1327,1265540635704983572),(1328,170427993727014),(1329,1720341),(1330,16980361399),(1331,274854729056008853637237784620),(1332,10330415389651463372805),(1333,1333121018595950600),(1334,7674638256168252850185),(1335,1711436584052031539),(1336,15790975927630359339028),(1337,100615985537171),(1338,1387176309222187028),(1339,554659404659050867546205044872),(1340,828750302635278469),(1341,8080520668986331078804),(1342,37783433305411991298629661),(1343,1711436586065633372),(1344,135254830145686),(1345,14430101705),(1346,1711436586065240109),(1347,31133418946815949248544841),(1348,1212485),(1349,66523675017224),(1350,14430011540),(1351,1603340847750209572),(1352,7047444454062500708488),(1353,1333105625097617433),(1354,963859941059395735),(1355,1612349146651058246),(1356,1860047126156468294),(1357,77378263046846124922241169),(1358,9445579743635178782865),(1359,846777897163571333),(1360,1477220814649696264),(1361,1333105625097601049),(1362,963857191877664901),(1363,6936754982421794029713),(1364,1107989974287311011),(1365,9445840952414975557776),(1366,9445809430516185956496),(1367,3121509),(1368,1040455223679312073),(1369,188022327394323),(1370,64986552030352146263359623),(1371,137454054727863),(1372,1540287703248609299),(1373,103915996954748),(1374,103915527094429),(1375,137455464095903),(1376,37783433363963737478234150),(1377,6936804533562768597140),(1378,55617266090229097342738524),(1379,614075085788296581294037450872),(1380,563006585048588341),(1381,6789217068524942598277),(1382,633901771609009860706066235549),(1383,1153045213423935648),(1384,14430085321),(1385,9445746393866908729503),(1386,140752589160529),(1387,115458654150789),(1388,15385147566807594008612),(1389,8523251547150365376687),(1390,6247244621162532862840329503670278),(1391,3088727),(1392,66526762426438),(1393,544992186069606473),(1394,66526762426450),(1395,101167352135846),(1396,8301971677009279041672),(1397,1477234008990973960),(1398,195719848288309),(1399,1477288985042165768),(1400,180324806459409),(1401,118210654806169),(1402,1477224663142137873),(1403,1153022670414536765),(1404,13208364209365737611302),(1405,105015642783906),(1406,1153058960070656111),(1407,30528992813381748808515604),(1408,9076626847213997645974),(1409,1612349146651205670),(1410,2547833),(1411,1126035159524434015),(1412,37782658542159797328248864),(1413,6936718953624775065733),(1414,140754267390135),(1415,13208332683068834390054),(1416,83572547788824),(1417,71939277553794800009076881),(1418,138548129792049),(1419,126453501706289),(1420,109960827043889),(1421,9664495665),(1422,12349530275),(1423,162738928484388),(1424,139100905914530),(1425,102266460979345),(1426,11438134382459358240823),(1427,828762948696793241),(1428,2302073),(1429,77380329253315318612508831),(1430,140754200363223),(1431,15053020599039849799746),(1432,1657385142790520909),(1433,10939998262),(1434,66522601168904),(1435,10330320812410021150725),(1436,1612349146651205687),(1437,12986944727639021322271),(1438,12986944727085306077213),(1439,563016480653590596),(1440,24696938544),(1441,1135029716073283614),(1442,3023129),(1443,1459210814321369092),(1444,1603340847884836932),(1445,1116994974048518160),(1446,88517397168144),(1447,819743646491574288),(1448,170428463505427),(1449,1603336998922854436),(1450,828750302635253896),(1451,1153060607727689918),(1452,103366375415972),(1453,76167972019532010070442038),(1454,67102393472023290447011975),(1455,107606351922306052008804424),(1456,12101528036447238037529),(1457,1612345298024710199),(1458,981897982155882520),(1459,118211594543305),(1460,14094344325),(1461,13208364209366677250121),(1462,1265571975679049776),(1463,170427993702407),(1464,62871559003799854209179781),(1465,139104731513022),(1466,1477224663142154265),(1467,968378385771700374),(1468,1585320401323008032),(1469,24696938576),(1470,119860593524836),(1471,153933775577095),(1472,153936527097881),(1473,14429905055),(1474,1265571975343562822),(1475,12101501004952929615880),(1476,1013429776953188487),(1477,1261048029985841172),(1478,98530332314965985953374214),(1479,16980476129),(1480,208924121587772),(1481,940872212773663045762414903324),(1482,981897982156275909),(1483,846777897297772704),(1484,3910993503941141299230),(1485,1139511873076740256),(1486,37782658542159797328052256),(1487,1333121018260299781),(1488,1153024870512328767),(1489,544988887400448032),(1490,7748533334249726804125),(1491,1396146124410363913),(1492,65894390187793823386845316),(1493,9297974246605583335548),(1494,207261163356168),(1495,99517749035161),(1496,544979540276445192),(1497,8043618174189278814354),(1498,118210654806173),(1499,195720251220036),(1500,544996034964373542),(1501,57430913245237297223557265),(1502,1711436584052285500),(1503,981902380337037398),(1504,1108016365452378302),(1505,2951807851951869337608),(1506,1540287703248683081),(1507,950360688592978068),(1508,9445872513896787853474),(1509,2941239),(1510,1004420927825969182),(1511,66524614680626),(1512,163279624413192),(1513,216193674982400008),(1514,111234678907652679548665902),(1515,1657393389127729200),(1516,9445872507299181199522),(1517,103366442524835),(1518,1130504673687797908),(1519,103915996864540),(1520,140754200477877),(1521,1265564827913945120),(1522,29319919473846178935898120),(1523,16712122552),(1524,16711868600),(1525,99515802632220),(1526,101167217795100),(1527,945865335302799494),(1528,1711436585126035547),(1529,74357498236005667501949062),(1530,1884387),(1531,1603336998251765833),(1532,170427993604115),(1533,7674750867053080666247),(1534,13578452015094321250382),(1535,7564011834922329342097),(1536,1108007568553951303),(1537,130305551278212),(1538,208924121587804),(1539,12986944728737324982289),(1540,563016480049487932),(1541,3448953),(1542,2891897),(1543,544988887534764064),(1544,1076488417469587590),(1545,122608969900183),(1546,1648378493358686247),(1547,37783433354953239218593817),(1548,1139547611433017528),(1549,16711950520),(1550,1035950524204638342),(1551,12618969113984703643703),(1552,140754468610253),(1553,544992186069606455),(1554,6789122479188201316487),(1555,2039992),(1556,544988887534665760),(1557,101716972716056),(1558,16040648871),(1559,139104731644094),(1560,544988887534608416),(1561,1126026915335233695),(1562,1657384043010195473),(1563,828749752879423623),(1564,1612345298024783945),(1565,37782916823603376103587876),(1566,828750302635262087),(1567,7416419879480425021588),(1568,828761849185075332),(1569,135254360244374),(1570,1540287703718486089),(1571,1657384043010400304),(1572,139104932839614),(1573,2072733),(1574,56826646987983072070380302455825514500),(1575,4058747620860099223622),(1576,3800470679781909250086),(1577,571996308418382140469490737276),(1578,53198824209243672341971077),(1579,1044962114592628775),(1580,1603350193733673013),(1581,1603340847884836900),(1582,563003285842878496),(1583,4612122909927339950112),(1584,123709756686490),(1585,8120885315),(1586,2924665),(1587,16912425027),(1588,3088695),(1589,136904298971296),(1590,1720453),(1591,12986944727638283100185),(1592,122060220588185),(1593,14698111124),(1594,1261037034869596185),(1595,1261061225534693401),(1596,238049166622745),(1597,1860038328989499447),(1598,16712007905),(1599,88520954478620),(1600,77379443584413201310408854),(1601,1585320401456848913),(1602,1212563),(1603,3579082729299630088221),(1604,13490167941),(1605,544994935318528068),(1606,1261037034802487321),(1607,138003609215111),(1608,140751515803838),(1609,17614238560735380151456110419145769004),(1610,127008023060630),(1611,539803820480350808250998997125),(1612,1153052361591742654),(1613,15385147558008279416877),(1614,16040902799),(1615,2941049),(1616,140754468831389),(1617,12027736547755672788998),(1618,15101255840),(1619,1761476),(1620,1153052361591603359),(1621,981897982156111924),(1622,66522601168916),(1623,144295676237479092629783422816950273032236),(1624,202315508604967),(1625,2924853),(1626,1794196),(1627,16980582588),(1628,66524144877606),(1629,140754200355017),(1630,228701640097800),(1631,15385971725539402489876),(1632,9076766473646994022553),(1633,2433145),(1634,188022595969055),(1635,13909408040910829879332),(1636,140753461821535),(1637,140750239948895),(1638,74357719556396108056346774),(1639,609136625549358436973267959942),(1640,828750302635261961),(1641,202326179414096),(1642,12986944727638752878617),(1643,2040040),(1644,16845930644),(1645,565269),(1646,30830486416546749686530052),(1647,139104933036215),(1648,981897982156128310),(1649,88521356574736),(1650,169878237888550),(1651,1585320401457225760),(1652,3969679664935280474793129573946818688950059052),(1653,262463237744553761983627837444),(1654,117653515968549),(1655,9298059812248247607377),(1656,1657385142522028080),(1657,262470492037476332790507159556),(1658,15976740414958627905574),(1659,1697917539570868262),(1660,66527836299319),(1661,9334737101768922226712),(1662,1396220898046287896),(1663,1387164214124494868),(1664,262472305979671133941301526556),(1665,119687567288493311217205314),(1666,13490135173),(1667,105016045510818),(1668,1396172513494884405),(1669,1585320401457348681),(1670,66524614680629),(1671,238048428613685),(1672,207262103035957),(1673,1333121018596032520),(1674,170431215026231),(1675,1657385141381210181),(1676,137455665529022),(1677,30225949706249592599789572),(1678,1932073379280691225),(1679,1387176309222187044),(1680,828750302635163781),(1681,12101528030949210136644),(1682,1540278906820042759),(1683,3726512549107098583048),(1684,1612345298226176007),(1685,103374521194786396806873108),(1686,1333091880531075089),(1687,77380403053820006666338424),(1688,106397573627091220791820296),(1689,1477224663142137881),(1690,2150098843603716468584701136879620),(1691,1603350193599184932),(1692,53199193144132843315757192),(1693,9334881264244521902134),(1694,1711436585126060123),(1695,1010265462141159845005571407904),(1696,544952599288422420),(1697,1657381293090275375),(1698,12101482989454908506180),(1699,9150409306713055330424),(1700,194071184932912),(1701,1477234008990588933),(1702,72241804224151581202047130),(1703,7896026202252887867529),(1704,9150598490336890331256),(1705,74961702855362755492569208),(1706,1117015316825890936),(1707,2150175607069896720337864199553028),(1708,1612345298024587311),(1709,137455665397919),(1710,75567051015164296392532020),(1711,1139514621653581852),(1712,202317387915312),(1713,1914073826997092360),(1714,1117016417612955768),(1715,619044377067098614631819894934),(1716,17614096576439607659686152916426702852),(1717,169876694179860),(1718,3910993503941007040542),(1719,767554863215720061215185403934),(1720,767554863141906062223071346718),(1721,1010265461440143036158560649282),(1722,1585320401322582033),(1723,1387141674136125485),(1724,8080394567646874599564),(1725,2150190460839210870385628521054212),(1726,62871780364728738858016904),(1727,17249050744),(1728,77380402963722719713820744),(1729,226501543010324),(1730,33249260460512247917215751),(1731,1004414879304769590),(1732,9445800442559525650592),(1733,3210102804130772172807),(1734,1153045213558136992),(1735,9445872511697629790236),(1736,1477234008990990353),(1737,732892543554561939917777207302),(1738,77380587336600511837364369),(1739,136901613240372),(1740,131407076245671),(1741,169876224376840),(1742,3468379744108645072903),(1743,228705801437232),(1744,9445872511700381974702),(1745,140754468946129),(1746,1333105625097617415),(1747,3431418694817707868166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x363a69dc2fb1a75 0xf041ce4d8f8ce2 0xf161e2890c873b 0x35ea486c59b1339) (w 0x1674533499d8782 0x8a61148a3294cf 0x314a519c0eb1a81 0x8442e84c5383c6)) (q (w 0x8b61f6822c8ba3 0x230a52ac3bf14a9 0x18ac2f786530be6 0xc5c69d4d7b8cf2) (w 0xf162cf83c49a77 0x8b2629c53518a5 0x2d0452a422d8782 0x36a633c8cba94ab))) (q (q (w 0x17426d5c0750289 0x30626d6c9cb0dba 0xc3a60cc60b0632 0x354a6d7c5ef0bf6) (w 0x9c42ec4d538a52 0x15f65e5857c9b63 0x2c4e29f85c71625 0x171234dc69b0d69)) (q (w 0x5ac0dc472d8e5a 0x36ce10782e69797 0x19bc6c080051a5d 0x17a45294d2f91fa) (w 0x16f459c4c5198a2 0x26e43bf89c69b03 0x35ac17349c78422 0x24940a14db58596)))) (q (q (q (w 0x32fe4dc8cbe924b 0x19e43144d9f9b3e 0x35266a485529b6f 0xffc095807b1191) (w 0x16444e943ff8466 0x271c35b48c98c0e 0x36ee03a8db98292 0x1d46dec6b70289)) (q (w 0x22a44518dbf938e 0x370e1c484829b83 0x271c6e2c6b70285 0x154c2888a649b8f) (w 0x12640a486bf0eea 0x19ec6e388db00ea 0x22a46dd88a29b93 0x372633d8dc91b77))) (q (q (w 0x219c4238d950fcd 0x19ec18c892d1b7e 0x7440e6867b1b82 0x173a496cdc9038e) (w 0x1f7a2e7c5110a32 0x71c0e8883f1b2a 0x1d424c85cf17ca 0x221c44683190cf6)) (q (w 0x15d4464892d10b6 0x24b618c862a8b9f 0x36544254be59b76 0x21bc0e581c10fd6) (w 0x20b41b48acc9b2b 0xc646bd886f1b2a 0x7dc6704acd837e 0x229c2af80051842))))) (q (q (q (q (w 0x256c5f281bf159a 0x30644484acd8c82 0x32ec5668be5910e 0x181c32085cf12b6) (w 0xc3618681428b9f 0x2582566c37d1891 0x337c4014d95875a 0x34aa2e7c6070b9e)) (q (w 0x1adc35a89b91262 0x15ac48382110286 0x2d2a66fc8171136 0xda432b83b70c76) (w 0x73442a8837070e 0x337c0df81c703a2 0xe4267463b902e 0x19044c0863a8073))) (q (q (w 0x156231dc5cf1162 0x259442a8acf1aa6 0x241a66fc8fd0cfa 0x50c35b8d2b938e) (w 0x354e47e867d1136 0x157c0e284af0fe9 0x6fc47e867d19be 0x1d46958dbc99bf)) (q (w 0x337c47188fd0cfa 0x226c40b863b1aa6 0x2ca40a445cf8b9e 0x209c4a6463b80ea) (w 0x216c6ca48278c6e 0x216c4e3887299bf 0x173c31187b71b2a 0x814101830a8b9f)))) (q (q (q (w 0x173e33885ce9a57 0x23ee174821111f5 0x67a198c20f0661 0x6f26a9c093021a) (w 0x12b42af4dbb8152 0x9bc13385de9b7b 0xed413d83ba84df 0x36fe150826284f7)) (q (w 0x17e431c898d0f89 0x358e6b186ba9b83 0x131a6e4ccc51899 0xd2c3754dcb88c6) (w 0x2fdc3a04dcd868a 0x2fde26b88bb096a 0x36526e7c45d07c1 0xb241724dd190be))) (q (q (w 0x375607d87969ba7 0x375e1638ba71351 0x1f7c33883ad1539 0x6fc6eb885b00de) (w 0x1c2435f81450286 0x186419286230f82 0x1c026ebc5cf05f6 0x22046ca470181f6)) (q (w 0x219c6ca4dd79bae 0x240c45d86e69bb3 0xb9c194820b041e 0xa44624851105ca) (w 0x33fc4a5830106e6 0x1ad44dc89351262 0xbec01b8dab0d6e 0x173e6eb85cf058e)))))) (q (q (q (q (q (w 0x173c33d8cbb1bb1 0x136a2e7ccdf1bae 0x36526ebc301008e 0x173e2e78dd98ffe) (w 0x13326edc47b0b1d 0x3c5ca80190796 0x1eca5cac449002a 0xf446b44ddd879e)) (q (w 0x249a6b4c41b0832 0x33726efc06307da 0x7b413d4de1808a 0x1b4634286d084f7) (w 0x20fa6f1c72107b1 0x88c0034de5838e 0xe10580029bcf 0x9ee1b4867d04f5))) (q (q (w 0x1f026f4c67910c9 0x37b63118deb98f2 0x312c6f7c81f1b29 0xdc16380029be3) (w 0x3ac6f8400385f6 0x145c6f045cf8b9e 0x1dd26f0c4d709b2 0x37c62a98c7998f2)) (q (w 0x37ce21d843f0a81 0x1e8a2e7c5cf19bd 0x135a6fac5110b7a 0x1ab40784df7896a) (w 0xb8a078c1f10d02 0x135a356c0f1004e 0x37ee0788df9896e 0x37626fec507133d)))) (q (q (q (w 0x28c05f45cf8b9e 0x38063ab84d69bff 0x1f72701c2bf0771 0x8442b74e058422) (w 0x1ecc66d82e89c0f 0x39c077868c99b7 0x382e1f084c69c13 0x189a6e6ce091b99)) (q (w 0x18446e14e09858e 0x38362d588829b87 0x316a6f9cdf310c1 0x13b24e6cb39139a) (w 0x131a707c2e90596 0x8945014e118976 0x89434d81429c27 0x1e3c2e84e15858e))) (q (q (w 0x32e22e8c7050dba 0x245265cc2c7044a 0x814101885f152a 0x2456108899090bf) (w 0x50c35b89b905c9 0x2a5616381cd01d6 0x26e4498894505c9 0x323470bc6b70d6a)) (q (w 0x50a70cc81701d6 0x34743834e179c2e 0x73470b4d1d9296 0xd0c41b881701d6) (w 0x3ac0e68e149c37 0x1c244988c1e9c2b 0x307e31087c10f6a 0x289267bccf70c41))))) (q (q (q (q (w 0x1c44714e1d8d7e 0x1bd43134e1f8fea 0x20c454a88109c43 0x13446f98c489c47) (w 0x1ffa6f9c6370a86 0x20f440f885f1a3a 0x16544bc485f89a2 0x217c31b8bc89a3b)) (q (w 0x312c302824d06e6 0x273242fcdf3071a 0x273640788030422 0x8944178a031c41) (w 0x316a6f9c2c7152a 0x8446c28add1966 0x208c45480eb039a 0x273401b8df3115a))) (q (q (w 0x273471188aa939b 0x1ffa4e6cda10512 0x36546e88d8f152a 0x16ac62589cd0aea) (w 0x27364b08343129a 0x9344e683190ac9 0x16f462485110c0a 0xb724e6c6371a32)) (q (w 0x34e30184cd01a6 0x1e424e6c38f1399 0x34c59c84b31c02 0x6b44c24d85910e) (w 0xe3c62483191736 0x118c4498bf51b0a 0xeb44a682ab112a 0x32ac65b835b1642)))) (q (q (q (w 0x14e42de89cd10b6 0x312468c84830a22 0xaae3028637071e 0x194c6368c03098d) (w 0xc1c10e8982939b 0x1ad44988944860f 0x7346b58cfe9307 0x24044188b9b81d6)) (q (w 0x358e6b181489b0b 0xb1c44187bb0c4d 0x2c3c3c48a6a8f77 0x360e5018d828f13) (w 0x17be2f785f31399 0x15f23e4c7c90831 0x15f652983010bce 0x2b72529cc510bd6))) (q (q (w 0xf3c3d84add846e 0xa240758adc98a3 0xd0c1b48b21105e 0x230646088731206) (w 0x2c3a56ec5f9098d 0xf4c2b84d8f844a 0xe3464c4dd18426 0x69e0e581a69be7)) (q (w 0x382a700c0eb02b5 0xfac6274e0b98da 0x35641668cea9c43 0x272c1808bf904c2) (w 0x1ed410987091262 0x158c31089910f82 0x7cc4904d59844a 0x38961088c5a9c47))))))) (q (q (q (q (q (q (w 0x38944604e27901e 0x1f0434c86bf1c4e 0x389631087b70efe 0x20c2713cdd91021) (w 0x56c47d4def9bde 0x389c6f78a3301d6 0xd0c5c785ab1c4a 0x1f0434c8c4b1326)) (q (w 0xcbc0a348fb8c42 0x1a744c581c10b7a 0x316c1068d59110e 0x20843c58d95112a) (w 0x225c42d88891126 0x1afc3bf89cb11f6 0x18843e087b70f6a 0x312c5c785ab0c82))) (q (q (w 0x18dc6d18e2312da 0x1a761128a52865f 0x23ee11283eb14a5 0x388a6acc5cb1be5) (w 0x33ca6f7c6371b46 0x128c2ab4df3896a 0x13362f984cc9c4b 0x238a713c0cf0225)) (q (w 0x23ec4714e219c42 0x38ae25485569c53 0x6722d4c3110b51 0x297c6d5419d9766) (w 0x2ece2e8830094bf 0x24b2716c2c7044a 0x17e4705492d8c16 0x38c61d4855e9c5f)))) (q (q (q (w 0x27ba719c6571b46 0x382c2638c211c62 0x2b72718ce330bf2 0x44432d86571806) (w 0x220c446465b85de 0x196e32d88649c6b 0x38be6d18c211c5d 0x32f271bc4490795)) (q (w 0x2f1265ec2bd00de 0x1540de4e398bd6 0x2c3c14a85b080ab 0xa4276868716d6) (w 0x189c17480cb0592 0x11542d5815f0686 0x844694885d0ade 0x1f0434c8aed0ac6))) (q (q (w 0x1ed44e587b70efe 0xdcc66540cb8c3a 0x3c41aa887c82bf 0x20c40e688108593) (w 0x141e283855486ab 0x25341a185ab0fb9 0x16c631b82110cae 0x1f763ff81cd103d)) (q (w 0x2c0a065c0cb11ed 0x133242ecc5b0476 0x247c4508c2f01c2 0x13362d8898b1152) (w 0x2c6c46d80850181 0x203c2eb85d90932 0x36542de8c9d054a 0x21cc26688c11642))))) (q (q (q (q (w 0x1a6435f83431c0a 0xdac3db877f0f82 0x117c2d586230f7a 0xa0c2dd846308ce) (w 0x30bc2f984c68183 0x1762266c85b123e 0x13342de85b190ba 0x224c42d8d95112a)) (q (w 0x272c3db877f0182 0x188c3de836b0f6a 0xa0c2dd84630b56 0xa0e0f080c28183) (w 0x3061b180c11299 0x1f5a266c1cd0285 0x25822ddc7f9039e 0xf0c26a40c18182))) (q (q (w 0xd8c6af43c18782 0x230608e89848787 0x2e824c5cadd0cad 0x2f6c42d4add856a) (w 0xeb4065889095db 0x30447a886f06c6 0x125428340c192d6 0x141e3b1850e8197)) (q (w 0x150c060c6710181 0x189c70787b28a1f 0xf4c57547638422 0x1a459b47b380da) (w 0x2cde0348a68961f 0x2dae2df83ef12bd 0xf625d0cab30d1d 0x133a5edc41300da)))) (q (q (q (w 0x1a1c3664ccb8206 0x6040bf88a09abf 0x153c2808b2e9c0b 0x9c0784e0f8aa6) (w 0x1ab635688a09c77 0x3c25fbc3e517ed 0x16241804d4b9a96 0x2f6e5ed84188b13)) (q (w 0xf446818ab30d0d 0xfac130841307a6 0x1ce43da89cb1262 0x39c4504e3d8f7e) (w 0x17de2fb858e9c7f 0x1a3a720cc4b1035 0x35f2721c0ed01ca 0xb1c3564d7d894a))) (q (q (w 0x391653288ac8d5b 0x289a723c5cf1021 0x143c1974a2787d6 0x346a060c6710182) (w 0x92424982270056 0x1d45138b751526 0x28fa197c3eb1572 0x4ac187450f8976)) (q (w 0x28fe33e8dee944f 0x51a68dc0eb1959 0xaf42234def8382 0xdfe1bf8a56888f) (w 0x289a52bcbf709b5 0x220c44d4a278466 0x238a5fbc907121e 0x19d420a4e49882a)))))) (q (q (q (q (q (w 0x37325fbc0c117ee 0x281c67f8627051a 0x1b8434c80651a12 0x1e4c3c488370e12) (w 0x363c11282c71942 0x304483890f1136 0x7c40608e49082a 0x2fdc2cd85ab0276)) (q (w 0x352a3c4c0c11afe 0x12dc67f86271b9a 0x247411382210bd6 0x1a6449885670e72) (w 0x15ac3c3877d0f0a 0x226c458821118b6 0x23f44898907121e 0x3046bf813b03e2))) (q (q (w 0x373431342278b56 0x89c4a6456799fe 0x35fc7248789082a 0x38d446d42278182) (w 0x1654113441591ba 0x20446258d84844f 0x1e2616388fb11ee 0x16ac70a8ca11051)) (q (w 0x237446c84151012 0x3046bf82270f12 0x225447d888c882b 0x16543174415882a) (w 0x15ac70d896a8c5f 0x3046bf88b11896 0x1e24155885e8f13 0x10540608d7f044e)))) (q (q (q (w 0xaae18c862e844f 0x35fc11388fd114e 0x18ba113c4150182 0x1054113889b1b2e) (w 0x18a2113c0c11afe 0x205c33c84158bde 0x89c0608595147e 0x20dc2888e188c5f)) (q (w 0x312c586834310aa 0x30431b899304ba 0x30447d88b10276 0x18bc2ca866f082a) (w 0x16546db425d844e 0x243c20ac6790bde 0x97611380c104ba 0x30412e841511c5))) (q (q (w 0x105444d425d844e 0x89e060822704ba 0x9761b1831d0501 0x7344f5856b1161) (w 0x97440b80750d3a 0x30447e88370932 0x89c40389bf07d6 0x89a12ec0c11afe)) (q (w 0x3044878281900e 0x974487866d04ba 0xa04471425d8182 0x238c336825d0182) (w 0x388212ec0c104ba 0x2f644d985bd0a22 0x22044bb8afb0c22 0x243c2b18e291162))))) (q (q (q (q (w 0x89c12e80c1120e 0xa0432d8d7a8503 0x974337825d044e 0x3044408d95044f) (w 0x173a140c67504bb 0x89c12e8281100e 0x89c12e8607049a 0x36bc61684ea84bb)) (q (w 0x184433286670bf2 0x2adc2fc81f88503 0xd0c5c841f98c2e 0x19dc0fa8a65076e) (w 0x127447c87f10a5a 0x204a20ac3890932 0x225c01286b90246 0x23e4481856f0422))) (q (q (w 0x105446f83fb03f2 0xdac5a08b7b056a 0x1edc3de877f1276 0x242c2cf859b0c46) (w 0x240a0fcc8ad11da 0x12645bd44159c0e 0x17be0ff88ac8ad7 0x7e62f781f91225)) (q (w 0x31c217ec08305f9 0x167419b462f8a5a 0x185c27083e30b3e 0xcde45684b90a5a) (w 0x30bc6e18d990609 0x2c0a32dc6710712 0xc2c10e8789993e 0x225a185c59d05a6)))) (q (q (q (w 0x185c2cd830b122a 0x103c276430b9206 0x51c5db895f008a 0x39435f877f1396) (w 0x32b43e087b70f6a 0x240c01288970c3e 0xc2c0978851038e 0x1674219833711f2)) (q (w 0xc2e0fc88ed115a 0xc2e18585ef1225 0xf3c5da8211112d 0x1dfc2cd8991176e) (w 0x20cc481861f0f6e 0x1edc49d8c050a12 0xc6448989170c3e 0x7e445688ed0616))) (q (q (w 0x15ec11f8146866f 0x1afc2cf859d1682 0xdac3da89cb0f82 0xc64489861f0f7a) (w 0x204c18581f9115a 0x214429e8e44881f 0x204c19b840f038e 0x30042bc433791da)) (q (w 0x17e430f87b51396 0x167418c8ab71226 0x103e29686170b3e 0x22b22f7c4b909c1) (w 0xc2c19b88f9081e 0xc2e0fc88ed1026 0x196a19bc3171159 0xcdc30b85750246)))))))) (q (q (q (q (q (q (q (w 0x79c53c440f915a 0x16c53e87491066 0xc1427c82db112e 0x21441c4883516ee) (w 0x168463885110a7a 0x23e448b81230c2e 0xc2c19b840f0c5e 0x7e647688ad03f2)) (q (w 0xc2e2cf859d1771 0x24b219bc1ed18d5 0x68c0a1440f8cfe 0x16863bf86ce89f3) (w 0x15e62cf859d0af1 0x3c2317c21f1a69 0x7c434387410a06 0x24622c80908cb7))) (q (q (w 0x2c22187c123061d 0x16b42ec44598a12 0x3b431783008e93 0x287a403c2c701ca) (w 0x18e46d1485f8a6a 0x81c30149158aae 0x149c586495f840a 0x264633e863912ef)) (q (w 0x226a12fc31104bd 0x36224d9cbe50182 0x89c32b865306ce 0x19f412f85cf0cfa) (w 0x30640028dc0937f 0x97c2e780c1044e 0x2202113c67d137e 0x371a12fc0c11832)))) (q (q (q (w 0xbec33e89b301d6 0x150c48381ed106e 0x97c11381bf102e 0x89e2d48c190182) (w 0xb6c30b81290fe5 0x3ac4e38cbc84bf 0x33b413d882b0fe7 0x223c40587e911d2)) (q (w 0x16a4113867d04be 0xfdc270425f8ffa 0x168c08984c89367 0x33b43f949bf8972) (w 0x202c3f488e91056 0x97c13d89bf111e 0x16a4113867d0ffa 0x27bc002844884bf))) (q (q (w 0x329c4df836903da 0x9ee33e801710d6 0xda633e86371c65 0x1d4535828b0491) (w 0xda412f428b8422 0x264411385a904f6 0x32fc3db861e844f 0x9ee29589b284bf)) (q (w 0x33021b4c06f074d 0x7cc69d452b8c2e 0x31a45004227844e 0x1fce58283028b53) (w 0x2e623fec0090265 0x11ec258499186a2 0x12c61a78e0088f7 0x26ce0a3801f0285))))) (q (q (q (q (w 0x8ae11583f314a5 0x226a1f9c1f50189 0x21444649bf8646 0x96c16149c78fbe) (w 0xd346bb425784ae 0x287e34c873a8587 0x28fe07084cd17d5 0x302c3e68c65146d)) (q (w 0x29f624a8b3094a7 0x193455bc6331219 0x2ada581c50913f6 0x299c2eb4ab78c6a) (w 0x7b455e83b49663 0x4d606781349683 0xfec10182070b15 0x32aa2c5c86b0c26))) (q (q (w 0x223a309c53b0a6e 0x19b46d04b778182 0x12e44af4bb58c0a 0x80c0098cce976f) (w 0x114c6a24bb9840e 0x2ede31b8bb697b3 0x3400b89dd0e9d 0x183c5db4be58026)) (q (w 0x2fae29d84e2976f 0x183c24084851999 0x14446004485837a 0x300643c87c097ef) (w 0x302e2a681a31745 0x30660608bb70ecd 0x1122616c477080d 0x15642988527159e)))) (q (q (q (w 0x61c44044498cee 0x1ffc59987ff1972 0x216c1b18aec9667 0x2ebe5d7885a985f) (w 0x1ffc10082051666 0x31962d688729667 0x71c6f64c69910a 0x1de418c884511a2)) (q (w 0x27441878aa9025e 0x3410280170c2e 0x2ee2187c2030026 0xfac43b86150b2e) (w 0x103418b8779145a 0x21ac30d87bf0e72 0x4c00b800d11a2 0xc3e1878b1d0632))) (q (q (w 0x136a4d6c3171359 0xe2418749d187ca 0x4c00680170ee6 0x181c669858e861f) (w 0x2aa624c82070406 0x16bc554861b11a1 0x1e7c3db874110ee 0x12d41f183eb07ca)) (q (w 0x135c26d88bb0efe 0x4c006801714ae 0x29b258ec87b10c6 0x101423b8a2b0902) (w 0xaf455487a507c6 0x22142d685df056a 0x4c006801704ba 0x1cdc2688499081a)))))) (q (q (q (q (q (w 0x187c440875506d6 0x1dda240c9310f6a 0x154c0df84811b1e 0x1264009800d002e) (w 0x24c43b487550f1e 0x1e7c5544481861e 0x2cfc2b688810efe 0x21dc12e88850b5a)) (q (w 0x179c1f183eb07a6 0x120426b84db163a 0x1f92240c873081a 0x381400d4aa9869e) (w 0x248c26487970206 0x30c43df87710a9a 0x12e418784990c36 0x5c00684810ece))) (q (q (w 0x2bbc5464b1d8026 0x2e925dcc0e1027a 0x2ee442c885b06c2 0x12e458e87790fba) (w 0x30c43df81bf0e72 0x1264206874f0c3e 0x342408767061e 0x19423eec013002e)) (q (w 0x15343b5893b18ca 0x2bb444283430a12 0x216c18f8c2f17da 0x2bb63ee88810932) (w 0x38467f8a1f1a65 0x1d3c26389ab079e 0x12e4009800d002e 0x12043b38499143f)))) (q (q (q (w 0x5c1878aed058e 0x1ffa240c013001a 0x1f744408481030e 0xc7c50f87968903) (w 0x5c0068013184e 0x13240708d9e8fbb 0xedc2de85f9056a 0x20f41c786670d5e)) (q (w 0x7a43ee886b0a32 0xd0c1a787a5103e 0x8443f282c71196 0x19d4613831f0f2e) (w 0x1de42d685110932 0x1204442874f030e 0x4c00b800d061e 0x18c42828a7e8f4b))) (q (q (w 0x18343ca866b0dd2 0x20f443b85c5071e 0x21ec43185191c7a 0x24ec69e8511061e) (w 0x120423a85bd0f6e 0xdac2ef85d7051e 0x1f762d684990f7a 0xfc40998af310b5)) (q (w 0xf444b3899f0342 0x13841f18413079e 0x1d9c25c894f0c1e 0x16e423a828f0fba) (w 0xdac69e85df0bae 0x1ef43bf893b0e72 0x234430d87b70f7e 0x5c3a785ad0f4a))))) (q (q (q (q (w 0x21ec4318013001a 0x144418782fb0932 0x21aa187c8850902 0x10341878bb704ba) (w 0xc8c4b88876861f 0x306223ac7ff1666 0x23440098017001a 0x4c00b800d0903)) (q (w 0x14245ef82f68b73 0x188c3db893b0ca2 0x3843d2c201040a 0x259e39483d48fbb) (w 0x5c00687dd11a1 0x16e444285ad0026 0x1f741a182f68fbb 0x384100820510b6))) (q (q (w 0x1dfc54485728fbb 0xb845448a5292e3 0x1f7431187b712e2 0x23442dc88850b5a) (w 0x3840098017001a 0x25c627f8bf08fbb 0x2eba3eec7dd10e5 0x80410287ff04be)) (q (w 0xbdc1a187a4943f 0x2b9a3d2c201040a 0x28fc3d24aed8622 0x4c31187c10d7e) (w 0x16b450f825f10b6 0x16e444287dd10e6 0x4c00b800d11a2 0x14241a186508b73)))) (q (q (q (w 0x8041028bed05e2 0x1dfc54789a685e3 0x30ba10bc2171372 0x1bea3d2c2df063e) (w 0x207a3eec6f51b5a 0xb1c17380eb1942 0x16442e7858a903f 0x8443ee881e8b17)) (q (w 0x162c3bb88731c1a 0x5c3d2867b0f2e 0x162e09d8013001a 0x1e964418cbb10ed) (w 0xbc40708a190999 0x81418f82f517da 0x19d43d242f18402 0x31a43a782f10f2e))) (q (q (w 0x3400b858b110a 0x16e418788670026 0x1dcc18c8ae685e3 0x34102801705e2) (w 0x11d42dc82030026 0xbc618788670b72 0x1ddc564858b1109 0x11d433f8a1b061f)) (q (w 0xc7c3cb83190ee6 0x4c00682f110de 0x1644187458b802e 0xc643cb87730b16) (w 0x4c0068475063e 0xbc44378c1b002e 0x3b40728cea861f 0x33fc1618223068e))))))) (q (q (q (q (q (q (w 0x1a641458a6b13f2 0x84443d88630dc2 0x133a145c2c700ea 0xb1c67f847581c2) (w 0x1af423a8daa8b17 0x1ec41e7858b0dfa 0x22142d6828b0f0e 0xbc4437867f1c62)) (q (w 0xc8c3bc83190ee6 0x1d6c613831f0f2e 0x5c006874f061e 0x78c569428b8026) (w 0x13942708133185a 0x341458480861f 0x2f92240c013002e 0x18743db893b0c62))) (q (q (w 0x3414588d1110a 0x183c4af8013002e 0x162e24083430972 0x144443b860d1649) (w 0x178c18084d7044a 0x1dcc5f285b98bca 0x1c241a183ab0622 0x24c43db893b0f82)) (q (w 0x162c435861b0f6a 0xa2c4688481110a 0x1e960098017001a 0x1edc49d834317c9) (w 0x234424088850c36 0x4c00b800d0516 0x2b9c2dc87728903 0x24c43d284810cee)))) (q (q (q (w 0x186c3e087b50e12 0xbc44378203040a 0x5c006828b11a2 0x12062c5886b0026) (w 0x78c6d5844910cd 0x1f046a086bf107a 0x384084861d0ef2 0x804102848105ee)) (q (w 0x234400d82f110de 0x4c00b800d0516 0xaec114870a8903 0x43c1b082f68453) (w 0x8062408201040a 0xcbc5ba85d31531 0x24c439c83eb18b2 0x1ed43df86e10efe))) (q (q (w 0x2ccc30f87c10f6e 0x2214100879710c6 0x4c14588d10182 0x1012102c00d002e) (w 0x31942eb432f9b1a 0x186c3de836b0903 0xa2c46880c1110a 0x19dc197858f0b7a)) (q (w 0x81443b860d09a2 0x21bc0f684490eb6 0x5c009800d05e2 0x7b456a8203040e) (w 0xcbe178886f0cee 0x78c4228a330ef1 0x19dc2af858b83e6 0x16e600b8013001a))))) (q (q (q (q (w 0x81c10184771bb5 0x163c2de84808ef3 0x16e42448779080a 0x1ef443b836b0c1a) (w 0x11243ad861b040a 0x80c197801b0b16 0x1e5c178886f040e 0x30444284d10402)) (q (w 0x5c006828b11a2 0xe2433342038026 0x183c203830f08fe 0x6a102c6770a5a) (w 0x156442281ed191a 0x188c3e086bf12ea 0x1d9c29682010f2e 0x3414588d10406))) (q (q (w 0x21bc33b8013002e 0x5c43ff420185e2 0x21bc29686770402 0x34101876705e2) (w 0x1382006c013002e 0x16cc32441718c12 0xb4c51c86c48403 0x5c629681708407)) (q (w 0x341e383cb098d 0xee446683b4840f 0x16445f9428b8cce 0xc3e04a819485e3) (w 0x1dcc44182f10eed 0xf3418f83190f2e 0x127c15e85de85e3 0x97e2d6825e865f)))) (q (q (q (w 0x2a141a682151a3d 0xf361668300878f 0x2752202c0e11b55 0x112644584078bca) (w 0x1352240c34f01d6 0x25ca2c5c4b51a7a 0x178c26c45b983e6 0x19be33789148d8b)) (q (w 0x10e43adc4b50f55 0x1dde111868f0c5e 0xc4435c805715cd 0x47c3b3477985a6) (w 0x42417947a5822e 0x20f60728684903f 0xdc5a8894b000d 0x19cc0ed484585f6))) (q (q (w 0x219e007820690c7 0x21ee2548b890032 0x1564002855f0a4e 0x37fa466c6731117) (w 0x29bc31348d180f6 0x36d248ac9b91276 0x31024afc0e50422 0xf943784a1b954a)) (q (w 0x28ce5e88248943f 0x124451fc5050aa9 0x2b4e1128a6094df 0xe252fc2c714bd) (w 0xfac2be4039807a 0x1b143244af3844a 0x1a6e34d8146963b 0x1e0c34c87cf13bd)))))) (q (q (q (q (q (w 0x277e2d68c5b0f0e 0x98a592c71f07a9 0x29aa184c30905b2 0x2a325c4c07517a2) (w 0x158c57f403d807a 0x3ac1a782e895ff 0x2ede1a3862e975f 0x27e416180e501da)) (q (w 0x1c2434c83011336 0x5fc3284bb9858e 0x16d43284bd182fa 0xb443404bdf86a2) (w 0xb461ea87210d52 0xbfa5d6cbad0c39 0x196c5de4be59ade 0x11341ec465b8e82))) (q (q (w 0x2ad618b8ab4977b 0x38c257fc21115fd 0x1f743134bed8cfa 0x178419e47dd858e) (w 0x84c25b8df2867b 0x2fc63bf85710e86 0x99e134826705d1 0xfde5d483f7001d)) (q (w 0x32aa4dfc9bf184d 0x325a5d4c4ad094e 0x2ab43314bf3887e 0x48408c8796955b) (w 0x26fe30c89be9833 0x216c413c827123d 0x2732616c89d0cda 0x120c29b8cab15a2)))) (q (q (q (w 0x181425c8c2d1892 0x120e44e866d0c6e 0x89444881cd1b05 0x365c71983c31002) (w 0x19b432b8605049a 0x164444a85650c6e 0x120c447889d12f2 0x21940708c490a22)) (q (w 0x223c12e889d0cda 0x216c413889d0906 0x1f221e1c89d0cda 0x12e430484e107c6) (w 0x2f0c1e784c68907 0x24089466d80ea 0x31b46018ca0904f 0x25e633d84b9098e))) (q (q (w 0x19842ae863d1751 0x149c5d489208cc3 0x19fc0fa8661139b 0x1ddc50146618c0a) (w 0xf4c2b4820d096e 0x28cc4a186b507ca 0xda422587c91786 0x149c41f8cab038a)) (q (w 0x222428885310a6a 0x31aa3bbc075112e 0x1ddc3338bc3874a 0x19fc1e188930c56) (w 0xaf432e88010c0a 0x18aa601c6610fbe 0x19fc29686671786 0x1274601888e985b))))) (q (q (q (q (w 0x181433087df185a 0x69c19b88209807 0x1ddc2ed87a90d7e 0x224c2d6849d057a) (w 0x176e1e1865d1002 0x7d44e681f518d5 0x176e2ed87df139b 0x17e46478c1102e1)) (q (w 0x2f0c3324c118a5a 0x19fc63e8c1b1822 0x2f0e3048c2d0a5a 0x27a2608c3731a29) (w 0xa941f987df00de 0x17341f184230842 0x1abc2fc827b02e2 0x2ce43c987091822))) (q (q (w 0x31f465d8c9d112a 0x200433f88931786 0x103c443852d0cba 0x5c63048c2d0b7a) (w 0x226a13dc9f50a99 0x127c5f14421984e 0x295a211c1d1144a 0x32ec449888d1ba2)) (q (w 0x135c11285e7112a 0x1da43bf89311406 0x1e4e44b88890ed6 0xf4c3d98bf10e65) (w 0xf942f185e7189a 0x136c4a284d70446 0x2ff24f4c9311406 0x1e7451588af13c6)))) (q (q (q (w 0x224c2d689e90e62 0x225c444807511f6 0x1c845af49e38786 0x1b942d685630efa) (w 0x8941f788931406 0x223465d88950d3a 0x153428284ff13c6 0x1e4c1e188971112)) (q (w 0xbc23c9c89b0cea 0x1c8403d86810192 0x84c1e78b47084e 0x1f8c3be856f0ada) (w 0xf8c50185ad0ac6 0x1a7411582251126 0x12644468cbb112a 0x108c3ef87930912))) (q (q (w 0x200433a86051112 0x226c1e18d970646 0x158c1a1878c85e3 0x8944498ac10b5a) (w 0x19d41e18cbb112a 0x1f7c70e87a8884f 0xedc15a82c119e2 0x22542e48abd1656)) (q (w 0x16f4213888d11f6 0x20fc1c781d90cce 0x14446ae85190c62 0x19d4302885b05e2) (w 0x365c44783231002 0x1f1a213c89b0842 0x1f7a3c6c7d319ea 0x31ac24489cd0eee))))))))) (q (q (q (q (q (q (q (q (w 0x335c2c8888d1242 0x20046cb888f0786 0xad444984210646 0x109c44881ed076e) (w 0x249a3c9c89b0cea 0xaf43bb47e3838a 0x198449087df0912 0x17243338cbb111a)) (q (w 0xf0c42d8793157a 0xc8c4008d97111e 0x226c33a842103da 0x198621388911126) (w 0x2d443bbc2cd0c5d 0x1ad4109893505fe 0x7141b48a33126e 0xbfa3c9c2bd00de))) (q (q (w 0x2e7a493c3030eee 0x249c2f482130f96 0x22323e5c2ff16a2 0x17c03a80c7095e) (w 0x1f2c11d8a8e924f 0x1dfc49a830305fe 0x3840a286b70d6a 0x1f7c04a8927033e)) (q (w 0x247c41f82650f26 0xdcc1cd83a3071e 0x200442d88971112 0x10840f68d970646) (w 0x109c44888930b5a 0x15723c9c89b0786 0x233444647cb9922 0x1e4c330889511f6)))) (q (q (q (w 0x223c213889103da 0x108644d84211b2e 0x2ce2213c1ed1199 0x24d44e58c1115fa) (w 0x1e4e4df889a8cc3 0x144459184230fbd 0x216c33186670c7e 0x5c444886750c0a)) (q (w 0x226c3c988010842 0x18a42c084e0924f 0x160630286650bf2 0x108a49bccbb1119) (w 0x2cb2211c5810a22 0x1afc5c0888d0b22 0x1d2444945818f52 0x20fc2e681c70b02))) (q (q (w 0x18fc332853d0a76 0xa9421187df1646 0x181442d89270b7a 0x10840b888910cea) (w 0x1e4c400889b0786 0xe8c5f44423856a 0xe8e44d84210846 0x2d422382870bbd)) (q (w 0xaf435186dd06d6 0x24dc44a428780de 0x1c1435d8c111702 0xe8c33a849f050e) (w 0x10840b88891038e 0xd943c988011136 0x4fa143c85b123e 0xf3c1208a8d01c2))))) (q (q (q (q (w 0x2d2462d84238bbe 0x1c0c382877f06d6 0x22544498d150b5a 0x2e0444683c30b22) (w 0x224433a8b2d038e 0x10843c9880102e2 0x13045b345819136 0x2dc403d8797015e)) (q (w 0x160424480c70186 0x6841d18b81111a 0x10840b88891038e 0xdcc3c988011136) (w 0x1f7c04a81e9071a 0x130642d891f050e 0x6cc05785fd125d 0x30c446807b07f6))) (q (q (w 0x6ce2448499018e 0x12e465d866d1119 0x24d460888950366 0x7a404a84c10d6a) (w 0x247c1c682870fbe 0x6841d1867510b6 0x10840b88891038e 0x1e4c40082fb1136)) (q (w 0x37c428884828367 0x8a44ee428780ea 0x19841ba85df0c62 0x22544498d150b5a) (w 0x24d44e5836b1976 0x1adc35a86bb1276 0x5ec33a8605112e 0x71c143888d0786)))) (q (q (q (w 0x5c444887931002 0x15ba114c89b0842 0x1e1c3d4856d0846 0x108e4c68caa87f7) (w 0xc0416286030c7a 0x8942d683fb0e12 0x22544498bf50ac6 0xf0c25c8cbb16ce)) (q (w 0xa1c44682290c0a 0x5c444881c70cea 0x1e4c400889b0842 0x180c17589aa8453) (w 0xa1e25c864b0c62 0x2e7c106806105a1 0xc0462d8b49048e 0x1c2437087810ba6))) (q (q (w 0xa1c3e987cd0f1a 0x224c5fa82250b5a 0x225c4448cbb112a 0xa2444682fb0786) (w 0xee41a18abd06b2 0x127c3ef81e9076e 0x6cc1148499092a 0x224433a860510b6)) (q (w 0x200444d842102e2 0x2fa20d9c3a30f26 0x226c21081b31b2e 0x6ec0c789aa8367) (w 0x199c1db8abd0562 0x20fc1c7853d03b2 0x108433a885b0366 0x226a0c7c3a31136)))))) (q (q (q (q (q (w 0x286453f41b397d2 0x17b444986310286 0x22342888b671976 0x12e41e18a0b0a9e) (w 0x19d44d580e1061a 0x20040e683c30a12 0x63c41081b30646 0x5c644d81711122)) (q (w 0x176a0d9c6331899 0x5c44478c030b7a 0x2332114c89b1b2e 0xaf4696428783ea) (w 0x1b5c14387df0563 0x89430288930cc2 0x8a44468cbb112a 0x365c32e88010cea))) (q (q (w 0x360433342d19136 0x157436b83a51396 0x1bc29884a3048e 0x26343ef8cab057a) (w 0x22541128893050e 0x19d4114888d1976 0x226c6cb865d1002 0x2244168863d0bf2)) (q (w 0x224a114c89b184e 0x1adc49d828794fe 0x18c426480e1099a 0x20041788d5d0bf2) (w 0x8a42848c270646 0x63c4108171111e 0x32aa0b8c89b0786 0xaec2ef418f82d6)))) (q (q (q (w 0x4bc30b84ea8453 0x1ac031868685a3 0xbc60e68ba285d7 0xd662518ab11955) (w 0x19aa1d1cb671955 0x18242f743a59a9a 0x1086665882087f7 0x1d1a241c1270f2d)) (q (w 0x12e45bb44c18972 0x157632083c31136 0x226c2ae83a316ed 0x2b440fb86410786) (w 0x19041e1889b16ee 0xe3c5ae43a38ce2 0x20fc3ef853d025a 0x15760df81c703a2))) (q (q (w 0x184a0bac40302e9 0x2234307803f131a 0x41c56b45818972 0x176e0198a8c8ba7) (w 0x267a16dc2db1069 0x168c60c45158a2a 0x70c61885808bdb 0x41c4cc80f7040e)) (q (w 0x1ee444884d112fe 0x17b425c894f0a22 0x17b60b884b90992 0xf222fec10d1ba9) (w 0xfec06b84c5019e 0xfee096848281af 0x209a136c26d0ae5 0xec27e44838022))))) (q (q (q (q (w 0x2a40c7403b898e 0x67a0c7c1bd0372 0x63c1c5809506ca 0x71c0e6883f1042) (w 0x28ba0c7c85b037e 0x131615f8b23157a 0x29c3cb85db0179 0x67c0cb8abd02ce)) (q (w 0x216c26285fd10b6 0x22440e3883f0aba 0x17b440081bf194a 0x24c1fd818e89fb) (w 0x20fc29e84fd012e 0x22442ae85fd038e 0x17b440081bf194a 0x7443ef81cd1042))) (q (q (w 0x20040df8ca51122 0x1444618418f8bda 0xd9c48f8b5707f7 0xe8c4b08671111a) (w 0x5c442d8509113a 0x1f221b3c821031e 0xf8c400888d00e2 0xcea27ec7df0912)) (q (w 0xd64655833b8c7a 0x11dc0fa84fd0952 0x19dc2f785590aae 0x63c30785ed0a5a) (w 0x16042fe84c886b3 0x2002254c4b9081a 0x17b4254888d1bda 0x22441b38171031e)))) (q (q (q (w 0xabc4f6435986b2 0xd9e31b86651792 0x31b4254c0d71355 0x122c28d44fd8972) (w 0x1dfc49d8a368abb 0x176e076883c8b03 0x9e619982791b7d 0x1962199c4ab11a1)) (q (w 0xe060eb8b230702 0x20aa1f9cb2307e5 0x2cd22fec80b01d6 0x1ed44988df90a8e) (w 0x30446946138c42 0x196603a889e8c97 0x2e5a30ac615144d 0x1804263466d862e))) (q (q (w 0x20e04182068d47 0x1e0607b8107040d 0x24c43e087090e39 0x2cfc44e478d8f6a) (w 0x17ac69247939126 0x1f36006891e8f2f 0x153c2a984ff1925 0x36c335482799ce)) (q (w 0x6ea06dc6310bc2 0x1314063483d82d2 0x23363388dc2913f 0x242493c6771ab1) (w 0x48c3d2409184e6 0x19be293866e84e7 0x28f23d2c63d12ed 0x14fc242492f8976))))))) (q (q (q (q (q (q (w 0x24de0058bf2890b 0x32024bbc11f1569 0x7a4262497f801a 0x22ee1e088ba898b) (w 0x10223b1c9b90ec5 0xf0452b4205840a 0x2fc15180ae8783 0x2bec4c740af818e)) (q (w 0x102633b89488547 0x226644c89050e85 0xf241e5852b0ee5 0x18cc277864c8a57) (w 0x22de45b8242920b 0xbfa4a4c34f12ad 0xcca4abc32b0652 0x14b401f4333812e))) (q (q (w 0x3ec642498f8c1e 0x14be29785589357 0x30a2100c4530401 0x26fe24f81c90a32) (w 0x20e24e6cdf9000d 0x2ef420b49e38182 0x7545e549e98832 0x2bdc17241d58a72)) (q (w 0x15624fac2c705fe 0x172450945298a52 0x289e5f083c29433 0x242451382c71765) (w 0x1814112854312b6 0x150c4ad8cba9457 0x2e52517ca2b1222 0x1324267845d0976)))) (q (q (q (w 0x20e40f6855f000a 0x84452f80e101d6 0x150c4ad8a271212 0x239451589110c0e) (w 0x289e32e8819145e 0x289c459895b1259 0x7443fb495b8a86 0x28ae0e68d1a944f)) (q (w 0xe9631e816b0749 0x258a517c9db16b5 0xc6e18d8a378c02 0x30fa51bca37103d) (w 0x28dc1af89630c02 0x1cdc5448af4946f 0x12cc4b14a3d8eaa 0x23946778a3d09ae))) (q (q (w 0x1fdc42b8519146e 0x7cc0f781df11fe 0x68409c803092c7 0x56461e831b09a2) (w 0x1804565413992c6 0x215c08d85d38ba6 0x258c18d81590272 0x27e46e6899a8237)) (q (w 0x1fc03c875c8273 0x258e0e38cac80f3 0x1a1c3478d031c1d 0x4643ae4a37800e) (w 0x46c4794a3d8242 0x54c0ac85d3147a 0x23ca2e9c31d0212 0x42418d4a3d9246))))) (q (q (q (q (w 0x46c51e431b863a 0x174c18d814d0212 0x53664a88288237 0x30ea18dc5631915) (w 0xbcc17a83430412 0x2cbc51f45d38b5a 0x145c2898439147b 0x17b44474a3f9a7e)) (q (w 0x2a3e606817094af 0x144429e8de50a9d 0xd640c78a0a956b 0xe245e78886831f) (w 0xa1c2f280db06e6 0x1edc3da893b1396 0x138444a83e30c36 0x2ad40c7888d0766))) (q (q (w 0x17b440084b906b2 0x36e54781710c1e 0x5c41ac849905e1 0x312c41085ed1002) (w 0x36c44e83a3111a 0x153458385dc81b7 0x1ef41b587bf0ee2 0x2dfc0e680f2831f)) (q (w 0x2cbc34786b3046e 0x16b44b88b9f0bbe 0x1b8435f8889112e 0xdac3db893b0f82) (w 0xf3c3c940f38f7a 0x208426b8ccb0bce 0x135a143c89d0a12 0xa1c32482f18bc6)))) (q (q (q (w 0x24c43db893b113a 0x270c4b942878f6a 0x36c44843a39122 0xf0c44d8b77044e) (w 0x19c433045ed913a 0x187c3da86370c1e 0xf0c44d889d16ee 0x22521e1c5ed110e)) (q (w 0xf0e44e83c319be 0xcf41b6c6e506d9 0x29fc32882130c66 0x24ec3bf85ad15b2) (w 0x28a42e187488bdb 0xf54390871f0d52 0x8341098635067a 0x16b456c8a7f0ca2))) (q (q (w 0xdac3db893b0efe 0x96219ec42f0f7a 0x15bc26a81470482 0x1edc3bf85e10bc6) (w 0x16b445787b51262 0x1f0435f87bd06d6 0x1a2e1c3c30c46 0x84c1208149030a)) (q (w 0x2dfc27681428293 0x52412c84d489db 0x13b42b68d370bce 0x2dfc55985c313ba) (w 0x22bc19e8359111e 0x16b44448897085e 0x24ec3bf87c10d7e 0xdac3da89310f6e)))))) (q (q (q (q (q (w 0xf0c0b886230f7a 0x10e42db8bfc8293 0x2acc2c5868f0f36 0x1dfc2d68889112e) (w 0x1ed449887b71276 0x2dfc10987bd06d6 0x5c431187c10d7e 0x16dc2ef433d8786)) (q (w 0x51c69e82410dd2 0xfd466e872b1bf2 0x222444b8b7f067a 0x1dfc3e086bf0b5a) (w 0x1ed449887b71276 0x5c431187bd06d6 0xcf610981490786 0xecc06d852d1121))) (q (q (w 0x37e469e839c885f 0x34dc5a984ed1566 0x5245bf833d15b2 0x1afc3bf893b1262) (w 0x188c3e087b70f6a 0x10341e185ad112e 0x5c444a842f111e 0x5246f6888c8293)) (q (w 0x3294448414982e2 0x184c6b4433d81b6 0x8a447783e51726 0x1d424c8a2d0f66) (w 0x1f043708889112e 0x1ef41b587bf0e72 0x186c3db893b12e2 0x10be1e181710b5a)))) (q (q (q (w 0x81c63d83ff110d 0x1c2c3808d530652 0xcf444788970686 0x22bc26a45c39042) (w 0x27744cf85e30c27 0x14142a385c30c4a 0x225c15b82bb1726 0x1ed449888951112)) (q (w 0x24ec4b887bd06d6 0x5c42d6861b0f6e 0x20fc0e887df0786 0x734217888d038e) (w 0x5240df833d111e 0x3cc2a48df8885f 0x24c42d6842f0bbe 0x186c3de836b0f6a))) (q (q (w 0x5240df833d111e 0x17b2079c3c302e2 0x6ce49d8a7f0366 0x135a217c93105e1) (w 0x27740c08d0109e2 0x16dc23781b3085e 0x225c5cf87490bbe 0x1f0437085ad1112)) (q (w 0xdac3db893b0efe 0x1ed449880f30f7a 0x223c0b883c30c36 0x6ce0a481bf067a) (w 0xedc54e83890649 0xd0c17889dc885f 0x186442d8677085e 0xad415e87df02e2))))) (q (q (q (q (w 0x24c43db893b0366 0xcf4447861b0f6a 0xf0c0b88149037e 0x6ce40080f31122) (w 0x114c45f8abf107d 0x277452986eb0c62 0x10bc1a186510c4a 0xaec3ef860d0cee)) (q (w 0x216c15a82bd056e 0x22542d68889112e 0x186c3db893b0c32 0x5240df833d111e) (w 0x3cc44883c302e2 0x2a4a178c1b31002 0x1d243e086e1182a 0xcf630d87bd06d6))) (q (q (w 0x17b425081cb1a01 0x1b943cc874b067a 0x177c12c85b70de2 0x3cc0d98d3d05e2) (w 0x1ef43bf893b06d6 0x20040a4861b0f6e 0x5c42d68889112e 0x15142f640f38786)) (q (w 0x225c28883a30932 0x24ec2db80f31112 0x24820a4c77f0786 0x52414388911386) (w 0x1d242ef846f0912 0x186c3db87bd06d6 0xf0c0b885ad0c82 0x5260798a5701e6)))) (q (q (q (w 0xd0c3368301110d 0x2b6436a86510476 0x1f7c0f782b50b5a 0x1f043848149057a) (w 0x3cc30d87b71276 0x15b20d9c3c302e2 0x1edc3bf85e11512 0x26640b885ad0c36)) (q (w 0x3cc1e181b30a12 0x19b417f888684b3 0x1c2c194832b03de 0x142412c89dd0686) (w 0xaec15b82b5112e 0x1c240a482bd0fbe 0x186c3db893b0f82 0x6cc1e1817101e6))) (q (q (w 0x16e42938ba88367 0x224412cc1ef1242 0x52415e87df0366 0x142421040f381e6) (w 0xc6c1e782591122 0xf0c07985ad02e2 0x16b442e87488293 0x8ec22284288367)) (q (w 0xf442ef888d138e 0x18cc31a8a670b6e 0x2224058814914fe 0xf3c2ba86190b26) (w 0x316c106893b0636 0x1ef41b581b30b5a 0x1edc3bf87b51396 0xf0c07981710c36)))))))) (q (q (q (q (q (q (w 0x32940278c1c8163 0xe8c212842d1386 0x2244244849d111a 0x1f7c15e8c350bbe) (w 0x1ef41e7836b0162 0x18642c9861b0636 0x15d41e185ad02e2 0x8842bd40b181e6)) (q (w 0x14c421141498b82 0x1e9433186670bf2 0x9661c486110cee 0x14145d181cd1725) (w 0xa1e4b8836d089a 0xfac55c858b19e5 0x19dc1b742f19a52 0x36c53f88910c62))) (q (q (w 0xbc4447860f06b2 0xc6c444889707a2 0x316c10989311276 0x6cc2df85bd0b5a) (w 0x1ef41b587b51396 0x5c430d87b70efe 0x199a06dc0f30786 0x96429688871822)) (q (w 0x225c14342f18cee 0x308a143c5ad1112 0x221c4478c111992 0x224433b825905e2) (w 0x16fc06d888d050e 0x6cc10682130b7a 0x272c1b58c5b0292 0x1ef4384877f1276)))) (q (q (q (w 0xc6c3e087b70f6a 0x158c2d681710c36 0xf0c058880101e6 0xf442db8bb08163) (w 0x3ce1f28b8681b7 0x342058c0b11125 0x133a068c9351262 0x19cc2af414987be)) (q (w 0x178c4f94171895a 0x122c1f289ea8367 0x144c25a896e8427 0x377c2a287c884b3) (w 0x19aa143c68f05d6 0x19dc3d242f189ee 0x12642848c6e8637 0x13ac2c1866a8653))) (q (q (w 0xcf64d9899c8657 0xd6630d8adf1789 0x14142a684510c91 0x24ac6fc833c86df) (w 0x36ba19ec519038e 0x16d411442ed85da 0xcee221833a8453 0xe8e0ca81691775)) (q (w 0x2a4406284610139 0x28e41af8279055a 0x1c2437088b6813b 0x19bc5df4279843e) (w 0x2e3c2af800508be 0xf0e1b982fe855b 0x187a210ca390161 0x23413a44238b52))))) (q (q (q (q (w 0x9d61b180b0811b 0x268454f87790eb9 0xb4c18888851472 0xb4c57643639166) (w 0x78462a44299166 0x1d413e88e4885b 0x91213ec11b1032 0x1d72217c21d1986)) (q (w 0x1fda13ec31104fa 0x17c037827d085a 0x46c40c8209085e 0x9f614f82a9045e) (w 0xbd2154c0fd1755 0xb4c11782a904fa 0xc44620427d8622 0x210c55282a905a6))) (q (q (w 0xd8c214822f04fa 0x9f626888b30236 0x134416983111435 0xee21b1c2a90236) (w 0x22144c08805035a 0x2c04117829f06c6 0xb4c1888255070a 0xaa20d6c91b0c16)) (q (w 0x22140d682030ef2 0xc4413e8ae71236 0xbd20d6c8b305a6 0x4c43d382a9007a) (w 0x6b435c88f305a6 0x23fa01ec8b30622 0x73465641ad804a 0x12bc574838a8407)))) (q (q (q (w 0x23943fb88570146 0x36ac0e581c100be 0x23fc5948143028a 0x46c40c88850406) (w 0x38408782a91072 0x2a4401a809c8407 0xda40a387f700be 0x2aec1b088851652)) (q (w 0x206452081c1073e 0x291c1c588570236 0x80c44282f305ea 0xb1458283c2806b) (w 0x1d7201ac03d006a 0x17e30082d718da 0x15c42b7845509d9 0x1fcc1e6837a813b))) (q (q (w 0x135c6f08519044a 0x280c38c84d300d2 0x80e43487091262 0x1fdc42b8b231a71) (w 0x22140df81cb0382 0x20640188669166a 0xd5c52082f50236 0xaa402f82f31576)) (q (w 0x1d440e88e48063 0x17c08d88190062 0x12e44c780318552 0x46c40c84d1035a) (w 0x1ed4071820280bf 0x2cd465682990f82 0x1a743f98cf70c42 0x7346f688d3044a)))))) (q (q (q (q (q (w 0x8f404e41ad91fe 0x378416285e70602 0x1afc3bf89311882 0x1a407080e30e12) (w 0x32b43e087b70f6a 0x6b4484861f166a 0x206447f81cd1bda 0x19dc54d409d8236)) (q (w 0x221403787f703ea 0xfca0d6c11b1032 0x28c257807b05aa 0x38442b87f71882) (w 0x51c0a28def0396 0x187c3e086bf035a 0x46c40c8035110a 0x10402f88f3013a))) (q (q (w 0x6b601e80310012 0x2cd40e08c5310ad 0x206447d891100ea 0x2740d688e50236) (w 0x23cc01880410012 0x111a018c03d00be 0x2c8c3e087f70dc2 0x206444283b10c46)) (q (w 0x2c54519403d8236 0x6fc0f487f700de 0xbe416a8209007a 0x290441c810f05e6) (w 0x46c40c80350062 0xd642980068063 0xeda01ec02906d9 0x199202fc35f0582)))) (q (q (q (w 0x2dba04ec60d0c7a 0x14646f841ad8f2e 0xcd406f4203838e 0x2df4131874f0976) (w 0x6dc05480a70146 0xce413140df90e6 0x6d40538b7d125e 0x25c04a88730152)) (q (w 0x143c29f8b7c836b 0x6d412ac1bb045f 0x254049819301be 0xe2c04b819103ae) (w 0x121a06fc09510e6 0x2ec24340b98172 0x16402b85cb0566 0x1c043a780150362))) (q (q (w 0x24c06f81d7014e 0x2e202cc16b012e 0x11dc06240b9809e 0xabc15080b900ba) (w 0x5402c81bd054e 0x1c040cc874f02d6 0x37c049809703ae 0x16604b822f014e)) (q (w 0x5a41c5853f0375 0x254439805904c6 0x37c53d8b7d0152 0x95202cc09703ae) (w 0x28c0c6809703ae 0x24c02c80fb0e9e 0x16604a88730716 0x1640eb80fb032d))))) (q (q (q (q (w 0xe2c41e405d82ce 0x382a05ccb230582 0x4840ba40bb8972 0x636167877681bf) (w 0x81a0c8c5370675 0x19220c9c10d01f6 0x71409f41978dfe 0x3ac52289488363)) (q (w 0x7b40fa882910e2 0x22820dac2c7037e 0x5b44d1422f869e 0x2ee20b6c63d0a6e) (w 0x314426742558422 0x17dc335427d8c8e 0x183c29b8320853f 0xa9e0718d568543))) (q (q (w 0x25241a78509080d 0x11419e8cdc8553 0x24ac2a98ce708d6 0x1ed4498851918ba) (w 0x26cc0a387bf0ee2 0xabe0e387c10d7e 0xaa630f89a50551 0xc52159c3110161)) (q (w 0x4a410342f38596 0x45c10341298262 0x13402583048263 0x1362a880b08097) (w 0x141a08dc11b1031 0x30447542f999ce 0xc5606088e68623 0x3044748ced18b5)))) (q (q (w 0xc4430e87b70efe 0xcd606088e88643 0x23fa1abc5391795 0x149c04e436392b6) (w 0xe1650784da813b 0xe7e6a98701040d 0x3b4072871b050d 0x85c3998aea850f)) (w 0xf0e03583d301da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287809437951800097018229098168324),(2,140752589545632),(3,19949194611137382822494212),(6,163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,99512312578073),(22,7674638256168252850309),(23,114362699792517),(24,1135008273314840697),(26,732880452451601299967869861894),(27,1491011),(28,1351813),(29,619037123106298518987569537158),(30,262470492037476336092465086485),(31,1108007568553951367),(37,855785096552194183),(38,12282208308),(41,126455515504783),(42,67102725648525156399890567),(44,716158662146629732),(45,1108003719927357575),(46,716158662280880228),(47,9445588749185904279697),(59,21761550277852453192908804),(60,9297848144166682435708),(62,7416419880578728534151),(65,905307647540011142),(67,1013429776952729733),(69,15101255830),(70,1032474635974962230622274428945),(72,1207024624592855044),(78,1153048513301143742),(85,6862963503626974257287),(86,113260906021007),(87,515045321926098099812703469702),(88,1474612),(92,549698878387692532640177594510),(93,14430077128),(96,16979533911),(101,1585320400316006429),(102,15827675737901775355923),(104,1860034479557951543),(105,619044376919470622146894938292),(107,9187478466033005797508),(109,940942028867065720432688177160),(110,116010960257179),(111,1040449725516685447),(120,1033125766064871882756),(121,12101501009351378804744),(127,9150292209824074612856),(128,8120770627),(138,9150301217023463555192),(141,138550612819992),(148,118209782145156),(152,824242854582861956),(154,7895918115861831000198),(156,6247244621162348395399592877989894),(164,13758529669),(166,8523364121745671389212),(173,1387141674270367764),(174,124824616366435576399953939),(175,140744938217535),(182,66196621629185579803713668),(184,1121520016032006289),(185,1544788003401547801),(186,1040449725516660871),(188,1004404982089474194),(195,2039961),(197,900823290305814676),(198,32038969437731422795522052),(199,933482356561556463124147208240),(200,1153056759973896407),(201,10537312390),(203,309521886043794948979329105940),(206,539798683504861648708785291404),(211,1261048029784514577),(212,4058770140507771895876),(213,62870636590030026458628232),(214,12618969110135473364999),(216,10330316306611035054088),(217,1878069770264928316),(218,4564037385502212610174862705991705),(234,8080529675635695755414),(237,140752589152413),(248,548888),(251,140754468692172),(252,7181353014),(253,16980492471),(254,222108194734179),(255,2039991),(256,1711436586065436741),(257,3579060207452598558745),(258,569520427897161589639768850566),(259,9798992004),(265,29319919505397218072068104),(267,15385071001762416197637),(268,1153024870512320669),(269,11544076420),(275,16980385975),(276,202318528774189),(277,56630687752199),(278,2150158273491089243907087965470759),(279,4612230984222426505236),(280,218259904036963),(282,101165607100566),(283,153933305774087),(284,126455515504774),(294,139104933036185),(296,1040449724912705683),(297,37480611392548597035008028),(298,1072093856864166918700715647001),(299,12550807696),(300,3579082731498989207584),(302,16980181079),(303,563016480653221908),(304,13209409044479287418887),(305,102266259734690),(307,1387137825576951828),(309,202317522141229),(310,13134568224770857869357),(311,202315508588581),(313,824242854582845526),(314,16980090932),(315,68009124838320896237371540),(316,1950088878577016868),(317,37783433305411993916276796),(318,107599858744953299576266805),(320,9445732883066818846870),(321,7674638255618497036428),(322,9445872479809846878356),(323,556767917189570167374622919557414574563349),(325,77380513720764852606353568),(329,1396146124410445839),(331,13758963860),(334,130870278536229392593764366),(335,74357719596932352993378470),(336,14698602646),(337,74355837817346209910931618),(339,144295842390971137499199812168315419279364),(340,4612231007312170688537),(341,1153058409241182391),(342,9445872500154435895382),(343,7646777937626614374887563379023890),(344,162730271252497),(345,12416639028),(353,1387177408264028205),(356,402914927618412271139657036521483664506886),(360,8191322758108935544991),(365,100615582826643),(366,837769598330101906),(373,14647043593583743614985),(374,9261301457382376915087),(376,9224480053219691053211),(377,15385134050510213914643),(380,479138177808791629520348145693450481958940),(382,905324690440110213),(386,855785096552431766),(387,40877614983828106289944744062851145801),(388,74355727132373220223893654),(389,66527634972710),(390,194065949990932),(391,56825896815999337094086801),(392,1139537163924217958),(394,1139533865389334624),(397,15101288631),(400,9335088446867193561141),(404,12987070831176158781465),(405,5071211537235903418585006428446870),(406,1603340847749963781),(407,202317388062737),(408,732949363068065812538844037125),(409,61964864567030738534408327),(410,139102583201892),(411,136904298971293),(413,1153056759973920987),(414,56830176156968597781785874137180528665),(415,74357461301979076927676551),(416,9224227823600260079773),(425,2150173129678439523142843855552528),(426,8486204919017993150497),(427,8080529676185585819798),(428,544992185599803465),(430,851279847053607069),(433,138555176222816),(435,1153060609338359970),(436,153933708468241),(437,3481969),(438,262470492037476336092465086468),(439,114860939934234693262360653),(440,1135011022027219100),(444,174826577117214),(446,12818235422),(447,1126003273486491802),(448,53500944979185885357678734),(450,3579091739247999762464),(453,105014904504479),(456,77378189259870929595662481),(457,8191196629828961018006),(462,262474119257666047147497807878),(463,6936696435076882374790),(465,31572978448508140351893715658757775500),(466,609136020754375697937693139101),(467,1261024939771830280),(470,139103724609698),(473,127008492937417),(478,262474118076966323544475885574),(480,881516675039932465394288762884),(481,32644723808787176632819717),(482,30226798351064124178899015),(483,14020912673430744506413),(484,896305396087570564),(485,950348591616016516),(490,1459208065542299652),(491,1459221259681832964),(492,1459221259950268420),(494,136904701649049),(496,112163609419908),(504,1711436585125765173),(506,12027736546106405347334),(507,8043748802220925706402),(509,1004369243867258912),(511,8523301086194899755143),(514,153941627707417),(516,123709957996701),(517,77380476935385088490266758),(519,16711950519),(522,1603340848153247797),(526,968374535937269908),(527,75566350228087963141791897),(528,103915527094324),(529,544969643463712806),(531,136904298799261),(533,12987070831177568067609),(540,15053020595190753755202),(542,923326993851793540),(544,968375085223272584),(547,162730137034769),(548,4612231004563861577748),(556,37782658542149351095140381),(557,126941195970631135958433804),(566,12618906059741294002183),(570,1605653),(572,213861857525859),(573,1076483470271283400),(576,4612231004563391619097),(577,810733705035423879),(578,7933032301282316247190),(596,1121518367435669636),(600,11363757329598631878681),(607,14698602694),(608,16980386007),(609,123705729663118),(610,6530877072654526980236),(613,9150553421901131186296),(614,1261061223924047892),(625,122060220711062),(628,9150553435095270719608),(630,84627611602420354550800402),(633,10404391531424638009371),(634,129661795582611912733114394),(636,10330604557878645956628),(637,123709018079391),(638,136904097587362),(643,307041169708493860410606764060),(647,14698143901),(650,17614238573113873849913672600012554271),(653,12986944721041146249247),(656,262472306053458110236139733022),(660,1153045214363123871),(661,64985740238497216365363254),(663,1153045214094688415),(686,12986944720490987782175),(690,16980582584),(691,6247244631740855145399419461148678),(693,202317320953929),(700,196819762864198),(702,3800421130838347235366),(703,1612349146650951735),(704,15385147566807593812028),(706,9076870068535266394247),(707,1697904892972613687),(708,93700532715274967217266738),(710,1482899),(716,1657368647431487533),(720,229255355867172),(721,1761413),(722,100616455266454),(723,1765445692438200350),(728,111234384876644607843950693),(731,14021128846212858519629),(732,15101313177),(733,5756068777312087449624),(738,1648378493358686254),(742,131407076245678),(743,1139537711398584407),(744,1400676115739500597),(745,455616644918064994844874154076),(749,14499438108649850052614),(759,135254830145734),(766,7895909108658213396501),(777,111233793463932744047935567),(778,8523251546600273862791),(786,1711436585125773371),(787,1387164214594281522),(790,136905708339353),(791,262463237744594294381683556356),(797,544975689233932308),(805,68177841807427),(810,1153025970829262897),(812,544975691784421401),(813,36176402835686365357567609183494498982437220040708),(814,16711950489),(819,140753462083774),(822,846777347072065689),(823,16980386011),(832,1751936540138848260),(833,67102393472023290916814995),(834,1769950938648330244),(835,1787965337157812228),(836,9150233644879191466009),(837,15237379927543069704211),(838,1823994134176776196),(839,1842008532686258180),(840,3121495),(841,15385147558008749203476),(842,3022969),(843,463922444504735799),(844,3547445),(845,2029367048982287818760),(846,56630687875127),(847,3350797),(849,1605811),(850,3514641),(851,3547409),(852,1751958533056086060),(853,1769972931565568044),(854,6247281757550138227375999679610886),(855,137455665397950),(856,14094344349),(860,12282405014),(862,3514649),(863,3547417),(864,3318043),(865,3350811),(866,188024743452742),(867,3547421),(868,1603350193733673028),(871,195720251220004),(872,6003845802398177097205290543136772),(873,3252519),(874,1711436585126035507),(877,163284725137456),(878,3481897),(880,3547433),(881,128452426897000134244352014),(882,14352044320389790793794),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1842030525603495980),(887,14794766178158820032578),(888,14942340130748496445506),(889,126035128804232467466305562),(891,3579091736498750930976),(892,3121461),(900,3547447),(901,32038784983802034472189980),(902,12986944727638752886815),(903,14905446623357811671084),(904,1711436584052031547),(906,517249969098023311461261407400700556984364),(909,119989097659022580941733892),(910,12618969110134265028615),(911,3252549),(913,2761029),(914,3252551),(915,3318085),(918,33551602663459632861003820),(922,1661872247864344584),(923,3481929),(924,3514697),(926,3318097),(927,15053034108739421585474),(928,14610298737421724516418),(929,1878068121400131634),(930,1544801748974714930),(931,16980386002),(932,1657393389731881008),(934,4058747614811979825190),(936,3579082729299630088217),(939,3514711),(941,124826203002631686776643639),(942,1134987379439861884),(945,126034243279441138918268934),(947,963850593599782998),(952,3514721),(953,819735405523927094),(956,12282404999),(957,1008926177124515936),(959,3416421),(960,10268876934),(961,3481957),(964,544996034964398118),(965,83571205636120),(966,1697904891965546503),(967,3481959),(976,544994933439070225),(977,4058770138308480204832),(981,15237573608719084118071),(982,9445872502903752286414),(983,13135468948546837192724),(984,1603340847750348853),(985,1477236209624883205),(988,123709488251030),(989,762648444787428043440544735285),(993,6247244621162532862840330510303238),(994,1117012568181407864),(996,2951807853051380965384),(997,9445746397715132563616),(998,1564844),(1002,7268841412844082880644),(1006,463926290983346229),(1009,28412966809681629091602440),(1010,68726255222837),(1022,6715326495144419672197),(1027,6287809440369762425722977720147989),(1034,1612356293946564646),(1039,846777897163571353),(1043,479138343962291102634094280808997119688736),(1050,100617260572822),(1053,1108003719121903763),(1058,93694038664112275101630468),(1068,544991083940454420),(1071,9445746376821391483037),(1072,140754468946124),(1073,136904298455197),(1074,17181941908),(1075,981897982155833478),(1076,14942159953224739758086),(1078,1603336999258267693),(1080,109961364504585),(1082,1261061223655571473),(1084,238051180077109),(1085,1013429776953229513),(1086,162730942308357),(1087,163281168121894),(1089,486445391383289909),(1093,140752589496480),(1100,567659611894114294978831787170373013356594),(1103,515032023742086849088814416008),(1104,544968543952085012),(1111,202317387915335),(1117,14648255077280830267396),(1119,122407650373614628820762655),(1120,828762947891486873),(1121,1153060609606918354),(1123,17181941970),(1124,16711999689),(1125,486442088486084625),(1126,16980238519),(1128,62871558931741709610090631),(1130,1013428126007705759),(1136,12986944728737727963168),(1143,13578136763118928650248),(1149,56630687899703),(1154,1711436584253612092),(1158,37782953658532082238308398),(1162,15385147562958699069493),(1164,824246703007907988),(1166,12618036868861838114889),(1167,12819202210),(1168,15101198496),(1169,14429888665),(1170,3468379737510031597588),(1171,15101190319),(1172,3579060201952221798408),(1173,1540284404713701407),(1174,17181909175),(1176,3383639),(1177,180875971715142),(1178,3383607),(1179,7563885733033251340421),(1180,2287643992258695602196),(1181,3416445),(1182,3121505),(1183,37783433354953239219109920),(1184,65892360838755939798630540),(1185,28412966863747914834059281),(1186,188022797295667),(1187,2056340),(1188,11363757328498918924313),(1189,170428463505461),(1190,17181941996),(1191,122060220809366),(1192,3579082721602243395592),(1193,3121521),(1194,4612235518062315143248),(1195,170428396429367),(1196,2072812),(1198,1134995625105686558),(1199,454892701570244627),(1200,2072764),(1201,544988883306356756),(1202,1116981226327769118),(1203,1837510434241421316),(1204,88517128732696),(1205,17181941948),(1206,2072757),(1208,1711436585126076507),(1210,1843359),(1211,968374535937269895),(1212,1139547609352437917),(1213,139104932913353),(1214,208915598762076),(1215,9445732859425305387158),(1216,17247993976),(1217,154487692648499),(1218,828762947891486870),(1219,15385147566807594008644),(1220,968375087236792479),(1221,140754468503740),(1222,14094541001),(1223,123709488251015),(1224,37782842856461102850752541),(1225,16980385980),(1226,88520953937948),(1227,3121511),(1229,1387138925356941332),(1230,262474421489161483201370275844),(1231,262470492037476332793191841836),(1232,103366442524819),(1233,7933005284632488460420),(1235,11363649242107861958661),(1236,544965795038658580),(1237,1286291),(1238,118209782243481),(1239,9076653869361651695763),(1240,1333122116966621191),(1241,153933775577093),(1242,140752589668509),(1243,105015844151461),(1244,3416373),(1245,7932928714642126086279),(1246,112713432014995),(1247,544988887064502289),(1248,83571273211928),(1250,963858841211764822),(1252,3449209),(1253,3383655),(1254,6936816843472828717520130381234180),(1255,6678505075586893078685),(1256,1540282755446333513),(1257,16712122600),(1258,563017031751532604),(1259,9076870063035359150228),(1260,2531625),(1261,7416419867934143488133),(1262,1711436586065633340),(1263,4612149944718371233828),(1264,83566440783896),(1265,702629719711604764),(1266,3449161),(1267,29319845686892426971840520),(1268,99143871148959455724503044),(1269,29319919473868721944264712),(1270,1153060609338491102),(1271,1153060606586691772),(1272,61964864639088881522802824),(1274,767615921090607812919257636884),(1275,37783433305410893599178784),(1276,1387141674270367780),(1277,1711436584052023325),(1278,114861087508179586625536036),(1279,8523395679379461947524),(1280,1396149973036736550),(1281,1860038328989442086),(1282,3468379744108645072934),(1283,1333121018596032550),(1284,37782916796576829731733536),(1285,1585320401322975264),(1286,37782510954696409709248544),(1288,117656133673046),(1289,138000387637410),(1290,3468379737511575330854),(1291,1711436586065297453),(1292,1130534913613070498),(1294,29319845655344686706098184),(1295,1002763471676183598563062243394),(1296,1585320401456799761),(1297,109959552278600),(1298,153938137653265),(1299,9297807599672186118169),(1300,217710416314417),(1301,544988884782784537),(1302,1477234008990990361),(1303,41874759087165481264996435036919005238),(1304,1387177408666705956),(1305,216192575470772232),(1306,1711436585126035539),(1307,3925075450783618357533252707112160277534130180),(1309,3984933619668022067232),(1310,8276094665860381450283442688770080),(1311,1010265462141159845005101645856),(1313,2531609),(1314,1391629878721413128),(1315,828761849185280148),(1316,10920927395334150471705),(1317,846776246755074196),(1318,109960827248721),(1319,2433305),(1320,619044376771883155458056511638),(1321,4612231013362706186300),(1322,123324010841229073163264048),(1324,153941627371545),(1325,1153060609338491070),(1326,1121513967375269942),(1327,2693472361880574173204),(1328,170427993727014),(1329,1720341),(1330,16980361399),(1331,33551491928950896100589612),(1332,10330415389651463372805),(1333,1333121018595950600),(1334,7674638256168252850185),(1335,12987070831176427577376),(1336,15790975927630359339028),(1337,100615985537171),(1338,1387176309222187028),(1339,554659404659050867546205044872),(1340,828750302635278469),(1341,8080520668986331078804),(1342,1657385142790660173),(1343,1711436586065633372),(1344,135254830145686),(1345,14430101705),(1346,1711436586065240109),(1347,31133418946815949248544841),(1348,1212485),(1349,66523675017224),(1350,14430011540),(1353,1333105625097617433),(1354,3578938596517422014489),(1355,1612349146651058246),(1356,1860047126156468294),(1357,77378263046846124922241169),(1358,9445579743635178782865),(1359,846777897163571333),(1360,1477220814649696264),(1361,1333105625097601049),(1362,963857191877664901),(1363,6936754982421794029713),(1364,68726255165469),(1365,9445840952414975557776),(1366,77380476935363096244125840),(1367,3121509),(1368,1040455223679312073),(1369,188022327394323),(1371,4612240021110173220910),(1372,1540287703248609299),(1374,103915527094429),(1375,137455464095903),(1376,37783433363963737478234150),(1377,6936804533562768597140),(1378,55617266090229097342738524),(1379,614075085788296581294037450872),(1380,563006585048588341),(1382,1139547609821003806),(1383,1153045213423935648),(1384,14430085321),(1385,170431214968885),(1386,140752589160529),(1388,15385147566807594008612),(1389,8523251547150365376687),(1390,1153024869437792305),(1392,66526762426438),(1393,544992186069606473),(1394,66526762426450),(1395,101167352135846),(1397,1477234008990973960),(1399,1477288985042165768),(1400,180324806459409),(1401,463918595274367026),(1404,13208364209365737611302),(1405,105015642783906),(1407,3800484180133484576788),(1409,7707625167344263710334683779022877),(1412,37782658542159797328248864),(1413,6936718953624775065733),(1414,140754267390135),(1415,1261025489796145157),(1416,83572547788824),(1417,8523328117690885988497),(1418,138548129792049),(1419,126453501706289),(1420,109960827043889),(1421,9664495665),(1422,114860570999345522154332230),(1423,162738928484388),(1424,139100905914530),(1425,102266460979345),(1426,1787970838340345860),(1427,828762948696793241),(1430,140754200363223),(1431,15053020599039849799746),(1432,7464194160325460987491691713216556),(1433,10939588632),(1434,66522601168904),(1435,1261037034869563397),(1437,12986944727639021322271),(1438,12986944727085306077213),(1439,563016480653590596),(1440,77379554345954532427841693),(1441,1135029716073283614),(1442,3023129),(1443,1459210814321369092),(1444,1603340847884836932),(1445,1116994974048518160),(1446,88517397168144),(1447,819743646491574288),(1448,170428463505427),(1449,1603336998922854436),(1450,828750302635253896),(1452,103366375415972),(1456,12101528036447238037529),(1457,1612345298024710199),(1458,981897982155882520),(1460,14094344325),(1461,1612345298226176079),(1462,1265571975679049776),(1463,170427993702407),(1464,62871559003799854209179781),(1465,139104731513022),(1466,1477224663142154265),(1468,1585320401323008032),(1469,24696938576),(1470,119860593524836),(1471,153933775577095),(1472,153936527097881),(1473,14429905055),(1474,1265571975343562822),(1476,3726571094801736007705),(1477,1261048029985841172),(1478,98530332314965985953374214),(1479,16980476129),(1480,208924121587772),(1483,846777897297772704),(1484,3910993503941141299230),(1485,3726679181193598181401),(1486,37782658542159797328052256),(1487,1333121018260299781),(1488,123625283020393905364451332),(1489,544988887400448032),(1490,7748533334249726804125),(1491,1396146124410363913),(1494,66523675000840),(1495,11363757328497979400217),(1498,1139547610358988974),(1499,20771337532983820924986806187289886724),(1501,57430913245237297223557265),(1504,1108016365452378302),(1506,1540287703248683081),(1507,950360688592978068),(1510,1004420927825969182),(1512,14020088505348523270165),(1513,216193674982400008),(1514,111234678907652679548665902),(1515,1657393389127729200),(1516,1477231810236194886),(1517,99143871148963304418385990),(1518,1130504673687797908),(1519,1711436584051908637),(1522,93695662004627204659839006),(1523,16712122552),(1525,118211393142934),(1526,139103322046649),(1527,945865335302799494),(1530,1884387),(1531,1108003719926767687),(1532,170427993604115),(1533,7674750867053080666247),(1534,13578452015094321250382),(1535,7564011834922329342097),(1536,207264854499381),(1538,208924121587804),(1539,12986944728737324982289),(1540,563016480049487932),(1541,106389936675052951844675615),(1543,544988887534764064),(1545,122608969900183),(1546,1648378493358686247),(1547,37783433354953239218593817),(1549,16711950520),(1550,1035950524204638342),(1551,544987237797314615),(1552,140754468610253),(1554,6789122479188201316487),(1555,2039992),(1557,101716972716056),(1560,544988887534608416),(1561,1126026915335233695),(1562,1657384043010195473),(1563,828749752879423623),(1564,1612345298024783945),(1566,828750302635262087),(1568,828761849185075332),(1569,135254360244374),(1570,1540287703718486089),(1571,1657384043010400304),(1572,139104932839614),(1573,2072733),(1574,56826646987983072070380302455825514500),(1575,4058747620860099223622),(1579,1044962114592628775),(1580,1603350193733673013),(1581,1603340847884836900),(1582,563003285842878496),(1583,4612122909927339950112),(1584,123709756686490),(1585,8120885315),(1587,16912425027),(1589,136904298971296),(1590,1720453),(1592,122060220588185),(1593,14698111124),(1594,1261037034869596185),(1595,1261061225534693401),(1596,194068701511705),(1597,1860038328989499447),(1599,88520954478620),(1601,1585320401456848913),(1603,3579082729299630088221),(1604,13490167941),(1606,1261037034802487321),(1612,1153052361591742654),(1613,15385147558008279416877),(1614,16040902799),(1617,12027736547755672788998),(1619,1761476),(1620,1153052361591603359),(1622,66522601168916),(1623,144295676237479092629783422816950273032236),(1624,202315508604967),(1625,2924853),(1626,1794196),(1627,16980582588),(1628,66527366144053),(1629,140754200355017),(1630,228700834701329),(1631,1878060425019826196),(1634,188022595969055),(1635,13909408040910829879332),(1637,13154623641),(1640,828750302635261961),(1642,12986944727638752878617),(1644,16845930644),(1645,15385971721688360329252),(1648,981897982156128310),(1649,88521356574736),(1650,169878237888550),(1651,1585320401457225760),(1652,3969679664935280474793129573946818688950059052),(1654,117653515968549),(1660,66527836299319),(1661,9334737101768922226712),(1662,1396220898046287896),(1663,1387164214124494868),(1664,262472305979671133941301526556),(1665,119687567288493311217205314),(1666,13490135173),(1667,105016045510818),(1669,1585320401457348681),(1670,66524614680629),(1671,238048428613685),(1672,207262103035957),(1673,1333121018596032520),(1675,1657385141381210181),(1676,137455665529022),(1678,139104932905160),(1680,828750302635163781),(1681,12101528030949210136644),(1682,1540278906820042759),(1683,3726512549107098583048),(1684,1612345298226176007),(1685,1107986675685154966),(1687,9335169481973605072968),(1688,106397573627091220791820296),(1689,1477224663142137881),(1691,1603350193599184932),(1693,139100503146649),(1694,1711436585126060123),(1697,1657381293090275375),(1699,9150409306713055330424),(1700,4058720597062371901472),(1703,7896026202252887867529),(1704,9150598490336890331256),(1705,846764701413154949),(1706,1117015316825890936),(1707,2150175607069896720337864199553028),(1709,137455665397919),(1711,1301576577401798660),(1712,202317387915312),(1713,24181209932196912868524040),(1714,1117016417612955768),(1715,619044377067098614631819894934),(1716,3657466509065925752195006043365936717879115780),(1717,169876694179860),(1718,3910993503941007040542),(1719,767554863215720061215185403934),(1720,767554863141906062223071346718),(1721,1010265461440143036158560649282),(1722,1585320401322582033),(1724,8080394567646874599564),(1725,139104932864184),(1726,62569327548896197049720968),(1729,28412966742131483441569812),(1731,1004414879304769590),(1733,3210102804130772172807),(1735,13208332683068834390071),(1736,1477234008990990353),(1737,732892543554561939917777207302),(1738,16980435106),(1741,169876224376840),(1742,3468379744108645072903),(1744,9445872511700381974702),(1745,140754468946129),(1746,1333105625097617415),(1747,3431418694817707868166),(1748,1139547610426384585),(1749,153936527040532),(1751,1130507972356915350),(1752,1657385140105904173),(1753,1387137825643855877),(1756,633901768398686337307095760904),(1757,67103020796430335752716433),(1758,1153045213423599761),(1762,228700566265876),(1764,56826646987982165043965189308180324356),(1765,15906521293),(1766,262463237855265752723526688774),(1767,114912388489348),(1768,1603336999258365957),(1769,1387141674538803220),(1771,103374594981762691779411975),(1772,139103724306456),(1774,1878109353287319605),(1775,3468379739159299039239),(1777,1747451636101980164),(1779,163424709834326936883669647364),(1780,139104932864148),(1781,207262841045017),(1782,66525352689689),(1783,1261024940040331272),(1784,3579091732649990160409),(1786,8818548029330207408160),(1787,188022797328471),(1788,188022797295635),(1789,846779399837820634627183788036),(1790,17614238568165740544017971682778382365),(1793,9445588750835305939089),(1796,1387164214594297909),(1797,14094532808),(1800,1794244),(1801,1860043277261791287),(1803,28412966764657727915630612),(1807,9150485859658302169097),(1809,15101198489),(1810,1153045214564835529),(1811,6641530511650326749316),(1812,9150485846463022293047),(1813,1153045214564819145),(1814,56631627276341),(1815,140754468610248),(1819,65894242622850078675615876),(1820,1540287703248609331),(1821,1365185175439622160390),(1823,4464382312055480492051),(1824,139098824359964),(1825,15089733919008555704326),(1827,9334863232799689334808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x81c63684bb010d 0x229c33f89ab0abe 0x364c0208047145a 0x28c43f08b4f1046) (w 0x1ce45358447175e 0x1e1c3c286e10d32 0x22b405882110ade 0x22a418f80750b5a)) (q (w 0x140b88ce0810f 0x1f841e781f51c22 0x1b643c184470f62 0x3ac4a48cbf0df6) (w 0xf3633f82110b5a 0x5c43f081c51285 0x149c42088a519c2 0x144400281db0a5a))) (q (q (w 0xaf436d844683b7 0x7b40ed89b487e7 0x2c433f83cd1046 0x38413e41db9152) (w 0x8443bf8ad9197e 0x364c0238a2c84fb 0x1d436c873314d6 0x1f941a3827d0422)) (q (w 0xc7c05881db114e 0x15d404385e90bce 0x21e45485ad115a 0x21e04388c91145) (w 0x76e043897b1165 0x2ec65382ef13dd 0x9445386791bd2 0x7346dc40bb914a)))) (q (q (q (w 0x19ec4bc88a71046 0x2ec0588bed14c6 0x97403a88a50972 0x22cc45481db1146) (w 0xc8c4014087810e 0x144c49f4087810e 0x21c61340bb8c66 0x4b60968174810f)) (q (w 0xd441a482b7133d 0x2ec51d83d107ca 0x7344f389511412 0x16b403a84990a12) (w 0x76e0398d1282eb 0x97610889b919b5 0x50a177c39515b5 0x122c3a08439050e))) (q (q (w 0x153c2a98ce709fe 0x37c45fb87c8850f 0x33fa191c49900ea 0x940584395948a) (w 0x215c0e38b80804b 0x1fc10343cd91ca 0x54c0ac8c3d022e 0x1fec0ec87f880ff)) (q (w 0x154c2aa85190a12 0x7fc0434153837e 0x34dc10083d4810f 0x27f21eac77f1276) (w 0x101e2d6877f1276 0x10a647285cf11ad 0x4fe09f86bd14e1 0x34da216c5131bed))))) (q (q (q (q (w 0x10be1088cff1966 0x3132221c5ad130d 0x524007444593a2 0x13fc319827a889b) (w 0x1146542871484f7 0x18a222fc121040d 0x18b4406446b8cfe 0x5e40cd446b88d6)) (q (w 0x5c423082570337 0x26d4002855f16ca 0xedc3fc89ab10c6 0x5c633f8343069e) (w 0x144440583d30781 0x1ec41e78c6b194e 0x1bd437d89310f06 0xb1c2d688130c4e))) (q (q (w 0x11841c1819a84af 0x157c2938b6502e2 0x26ac43189b5000a 0x95c1a1834f0ff2) (w 0x18ac18f80b1010e 0x349a0b8c67f0c0e 0x21c458887f9069e 0x2c40b881f503da)) (q (w 0x203c404862b063e 0x21c303867f07ba 0x61c40641718b22 0x5c6303846b02e2) (w 0x36a412bcbed1af5 0x5c41b1824d101a 0x63418141718c0e 0x93617d803705fe)))) (q (q (q (w 0x23d21e9c5c71931 0x21b467443dd8fca 0x11ae717855e88c3 0x159a22fc45f13fd) (w 0x1c2434c827916de 0x84416382fb006e 0xdc1a68bb688df 0x121e171847785f6)) (q (w 0x117e22f811913fd 0x122e54e8d071535 0x177c33a8cfd0ca9 0x1c0c3b5879f02a6) (w 0x16b43f2834304fa 0xc7c05885cf1032 0x61c0b88499184e 0x309a0a9c187101e))) (q (q (w 0x2540cd44af863e 0xe0c1c780d701f6 0xedc2648c6d123e 0x202c25c87ff0cea) (w 0x2c440c381e902a6 0x1fe43cf85df056a 0x1f941a1834f04fa 0x12642d684af0162)) (q (w 0x206206bc18702e2 0x35e06b81871bb2 0x203a0a9c19d033d 0x202206bc18701ae) (w 0x19d40c380d71976 0x5c61fc8b1281af 0x66e2d68a890b01 0x67607b80df040d)))))) (q (q (q (q (q (w 0xe6605383990375 0xe644e7835d061d 0x38da07cc0f902ce 0xe45e3400f801e) (w 0x219a01ccb690222 0x34f4290430f802a 0x6600c830e86bb 0x2c2187c1eb1b79)) (q (w 0x34940034399895e 0xbec01b85eb059e 0xf9449980f2895f 0x5400745398a2e) (w 0x29a452189a6801f 0x1d41ca455180d6 0x15460768550872b 0x1d4163887f14d5))) (q (q (w 0x15b66cd8cfe8acf 0x236a2c0c00d1b29 0x78c29743238646 0x160e284882a8a5f) (w 0x162e07680690ad9 0x1c2434c84870601 0x35ac4a44487858e 0xe640758087058e)) (q (w 0x13f22c8c0d7039a 0x2e2a2d4c52d001a 0x3ac29a88490382 0x232446b839901ae) (w 0x25242d486fd0d7a 0xe6406b8087058e 0x1fa40fa85588b87 0x170c3398ced088e)))) (q (q (q (w 0x252437d86dd0b52 0x35c0438399058e 0x10bc1e78ca68b87 0xe6416380eb085f) (w 0x16041b180d7010e 0xd8c2e188e711ea 0xe5448445c38b02 0xe640758087058e)) (q (w 0x23242c888e5039a 0x16462e180d70b02 0x4b442b81c70729 0x132407080fb0eba) (w 0x21c1cc82c71212 0x35c2c088c911ca 0x160441c85a30972 0x15b603a856c872b))) (q (q (w 0x81c096884d108e 0x4b607084b91076 0x28b42d68cbf0e65 0x304c07d814d105e) (w 0x3841f184030792 0x71c2178322829b 0x1324070814d025a 0xe6416386070952)) (q (w 0x12e446480d7010e 0x4b62d18395001a 0x4b20a6c0e50ad9 0x384217412d8b22) (w 0xb1c47a84b90992 0x16041b180870732 0x32f2096c12d0b52 0x3843f48323997e))))) (q (q (q (q (w 0x384400a84cf061e 0x23a44d587671b9e 0x43425d844c872b 0x23a42d6839518da) (w 0xe642af800519da 0x160447988c901ae 0x1644096882b03da 0xa3c37543958cfe)) (q (w 0xf1c1f885d70bbe 0x1c144dc893b06d6 0x11da1e4c5ad0e06 0xb1c3f28567029a) (w 0x23cc2d683c311da 0xe6404388e90b02 0x235c06b839511ce 0x1ada096c8c9025a))) (q (q (w 0xd341a3862f0b42 0x1f945c4895f028e 0xbec01b80750422 0x21c06b82c70aa2) (w 0x1414276414d8732 0x1c1c3d88ad90d7a 0x121c18087870e06 0xdc2c5895f0c5e)) (q (w 0xe5610882c705f6 0x1e7c2ef8add1295 0x157c13e84890e06 0xe5446c81b50cfe) (w 0x1f941a1834d068e 0x4ec2d6814d11be 0x232406b80870732 0x53446488da829b)))) (q (q (q (w 0x50c521815a836b 0x1a2c0d284f2872b 0x83c00188bb096e 0x1bac40386c114be) (w 0x24c417d80370dce 0x24d4180821f1296 0x1d6c28641a5858e 0x1a3c3b081fd147e)) (q (w 0x16cc07286870d1a 0xfc41ca820f0c9a 0x6941a38a310c6a 0x25241618b6f1206) (w 0x26e449d89350eea 0x51c35b86b50d7e 0x15d40a681b500ea 0x4b416382fb006e))) (q (q (w 0x5361cc808701ae 0x12d457583e51a01 0x1c843d583d913d2 0x394346868103fa) (w 0x56c107864d0b66 0xd1c518863507e2 0x1cdc1618b6f034a 0x1aec4dc893b126a)) (q (w 0xbec01b86b70d6a 0xf620dac075058e 0xdac57885df08aa 0xf0e15e849d0e6e) (w 0xfc432685b30a19 0xd1c0e983c30f9e 0x16cc4aa43c38c6a 0x14e42e287410a0a))))))) (q (q (q (q (q (q (w 0x1eac25a83c30932 0x1e543b081fd0e42 0x1a1c34686810d96 0x252c5b783750bb6) (w 0xb1c17d8037126a 0x36ac07680e500ea 0x93e31a824f036a 0x2bac1e1c6e51bc5)) (q (w 0x1d12217c53909fe 0x241434684d703fa 0x27a428683ed096a 0x7f632687210ebe) (w 0x88c5ba85d5048d 0x10bc0fe868107da 0x1cc41f8864d0b66 0x18d412787c70dae))) (q (q (w 0xb1c17d8037068e 0x36ac07680e500ea 0xfb44f441fd836a 0x91c514871f0d0e) (w 0x69431786d70e62 0x93e03a82fb006e 0x82c16189d91545 0x366c4a4442f8576)) (q (w 0x394127445581d6 0x6d40fe8dab01da 0xb1c03a8455085e 0x35c04385751206) (w 0x6d60a68399025a 0x140fec5270031 0x25f2002c30f0ab2 0x1e7c3e7856b0a1a)))) (q (q (q (w 0x10dc367877f0f06 0x1a1c31787610866 0x11541a3822301ca 0x159c217858b0ada) (w 0x6d403a82110fca 0x35c16382fb006e 0x18ba0dac399010e 0x1d4c28883011bf2)) (q (w 0x19fc13e89b50e06 0xd1c1a682fb006e 0x21c163812d0b16 0x35c2127c0d70732) (w 0x3672187c2c70e06 0x3942a38da70bce 0x32fc56c87b10ade 0x23640e3830f0efe))) (q (q (w 0x4b446f82c7049e 0xd34108808701ae 0x23241cc834f1052 0xe640a685ad0fca) (w 0x6d446488db036a 0x156425681fc829b 0x159a0dac1f50abe 0x1d04277864f08ee)) (q (w 0x362c26c868707ca 0x15bc1e885e10bce 0x1e1c3e983c10f62 0x84407284870eb2) (w 0xdc2d6856d0b16 0x15ca0fec2c705f6 0x16bc1e887330efe 0x10b434387411ad2))))) (q (q (q (q (w 0xdc49a893116de 0x93e29c849905f6 0xad41a182190799 0x1b5c37a8d131c12) (w 0x20e433a824f0d6a 0x162c1088b9b01ca 0x245c48480750ada 0xb1c0a6836311ca)) (q (w 0x4b446485810732 0x692043c08701ae 0x35e16389490586 0xdc161880702b5) (w 0xcea096c2c705f6 0xec264414d8c1e 0xd84058403b8c72 0x93e18f80b0834b))) (q (q (w 0x7da18fc40b005d 0x149c19d41f7887e 0x31219dc0870c0a 0xc342aa43619a9e) (w 0x123c28b854c861b 0x70c28c8c0e87a3 0x40c14b440b8a12 0x14f40938682885f)) (q (w 0x252a093c1d9071e 0xabc30d44339816 0x322409442af9bf2 0x39406644379502) (w 0x1ed449882ae819b 0x2a7c05842af8c36 0x121e29f8a5088ab 0x275a254c53f1b75)))) (q (q (q (w 0x51223dc47b0066 0xaba276c06b01da 0x18d417942af8a32 0x43e08780b085e7) (w 0x962279c5d30161 0xb5c058425989fe 0x180401c8c4085af 0x41c0a440398992)) (q (w 0x149e06089168293 0x106a18ec31d0161 0x1b8a20dc2010926 0x33c3dc42938526) (w 0xb7c16e40cf81aa 0xbd617a80b085bb 0x2c21afc35f0161 0xbdc05841098212))) (q (q (w 0x44e16f811285ef 0x2c2085c10b0161 0x41405840fd81fa 0x44608880b0820b) (w 0x2c2189c3130161 0xb5405842d385a6 0xc9616f832485ab 0x2c229cc6b90161)) (q (w 0x2b1c0584551948e 0xdc616f83708acf 0x2c22b9cb590161 0x1634058458b974a) (w 0x16464b680b08b1b 0x2c213bc2770161 0x248c05845a19586 0x16a65f780b08b47)))))) (q (q (q (q (q (w 0x2c22e1cac50161 0xb7c06945c59856 0x174e16f8e4681a7 0x389a2e7c2df0b9d) (w 0x292c05845d585be 0x17de40f80b08bdb 0x2c2303c9a10161 0xb7c241460b8ef2)) (q (w 0x189e5ee80b08907 0x2c208dc11b0161 0x17c05840318062 0xb7e16f842880bf) (w 0x2c2214c48b0161 0x1ac405840f981f2 0xe601c80b08917 0x36ca058cc5911d1))) (q (q (w 0x38b4474462981da 0x2974127808711d6 0xe2433b87ca8c57 0x6d4555462d8a62) (w 0xc5c30886770c5a 0x200a0dac9c511ce 0x306c496824f1106 0x19cc40780871022)) (q (w 0xa5c65a87c48c73 0x19dc14b8d651c4a 0x10962c984248c9f 0xcec00c85311c49) (w 0x2eba298c673052e 0x14c432745939966 0x128e251887a8a63 0x2ca191c2110645)))) (q (q (q (w 0xd0c203464f8d4e 0x10f22d0c5a10cab 0x6e43e280a302ce 0x351c1d284a9037a) (w 0xe960068611072e 0x8561a6821513bd 0x3ee64480fb0879 0x2ac429286770299)) (q (w 0x12e44c68a830032 0x10f65fd8c42829b 0xbd2292c3431aa5 0xc7421445f58bea) (w 0x19a629685b88cc3 0xec2139c2730a71 0x2f9a339c2bf03de 0x19ee47886050c56))) (q (q (w 0x16b42d0858315b1 0x19c430f88f30f6e 0x8244db83bb11d2 0x21ac13b85ed11ce) (w 0x19ea13bc3830cf6 0x9dc1b98d110c3e 0x87c676813884ef 0x1c2434c8a0116de)) (q (w 0x22e4476861f0f82 0x20ac33d82c706e6 0x1a6467682e68273 0x424163861d0f82) (w 0x9de13b80e10cf6 0x9dc21083650271 0x4e63e6886b071a 0x9de14a82990845))))) (q (q (q (q (w 0x239a14cc2b70bba 0x19dc15a83d5188e 0x17841da83b10e4e 0x15bc1a1832d0dd6) (w 0x33fc2d682791462 0xb0c47482110fca 0x1ef434c877f06d6 0x23b430d87c10f6e)) (q (w 0xe36163867b0272 0xed41d68ad311d5 0x23cc3e086710e12 0x4e4435838d0c3a) (w 0x17d4556438d8cf6 0x101c47443b58c4e 0x4e433083b50412 0xd0c33d861d0f6e))) (q (q (w 0xed613a88f310d6 0x239c2848a110ca1 0x20ac47983b50cee 0xed61a181a504ea) (w 0xad41048cd11759 0x19ec09c83b10bda 0x18743db893b076a 0x4e61c681090cf6)) (q (w 0x215a1c6c50913a9 0x23cc3fb88ff137e 0xeee15b8d42876b 0xf561a785090d25) (w 0x2062211c5011bf9 0x12ec0074501944e 0x17c45e0400f897a 0x160e57d86628977)))) (q (q (q (w 0x7341a780eb0729 0x50c5bf8e428b43 0xcf6662833c8bdb 0x24c44e58a9709a9) (w 0x17c628b85bf07de 0x14142d98a350ea1 0x17d628c8ce7127a 0x9b2313ccb11029)) (q (w 0xea4490426d84e2 0x306c33784a31326 0x12f418f83ca8cc3 0xa5c4c684830be6) (w 0x19bc49387c51842 0x312c2c88d951642 0x18dc33e88811326 0x228218fc13b0cc2))) (q (q (w 0x312c2c883430bfa 0xc7c06083cb9326 0xab218fc13b029a 0x150c060880b138a) (w 0x16ac31c42ad8cfa 0x17ce1568817171e 0x17cc0f9865d1a5d 0x10342a1814d055a)) (q (w 0x2c3fe42ad863e 0x382c2fc88608017 0xc7e33e843b055a 0x17ce4718c4511e1) (w 0xf2e06084c10795 0x17e633e89ef1315 0x18ae478862b1af5 0x19f46bd83a908d5)))))))) (q (q (q (q (q (q (q (w 0x197647d890e8c73 0x17e431c88e30b9e 0x17e61e5862b055a 0x173c156865d11c5) (w 0x6419d83cb0c56 0x130418f867d0bf2 0xc7c0f9846a863f 0x264a156c2ad0cfa)) (q (w 0x15fa156c2ad04ea 0x1a3c4b3433b87d6 0x15c42b780230b5e 0xf2e1ba894a8047) (w 0x11ae413855d0a29 0x130624f81cf0aa9 0x145659181e10771 0xaf443a8b451869))) (q (q (w 0xab411388a48ae3 0x25342d583208aff 0x2584338886b075a 0x16b434a8c348643) (w 0x23a42c888f3057a 0x27140f787e90cf6 0x1424026882a875b 0x9cc47981050b86)) (q (w 0x4e445281b51a76 0xeb418e88e90cf6 0x16b4663861a820b 0x6d659988768273) (w 0x2c0a139c1ef1849 0xeb6284865107a2 0xe6084831d0071 0xa2e33a828b0d5d)))) (q (q (q (w 0x56a18ec8c30ca5 0x4c22d7c9b914c6 0x4c611a89db00fa 0x17e61a785090ca1) (w 0x22c44538c311145 0x310c28885a51346 0x61c307894f00b6 0x4ec0da852b0242)) (q (w 0x4840ab81bf03e6 0x110409d81b50a56 0x1dcc4d6852a80b7 0x6d406f805a836b) (w 0x30c4472405b8882 0x14ae60387d8836b 0xd3c3b88829132a 0x6d430e88a10f7e))) (q (q (w 0x241a0dac039037e 0x61c48780390fba 0x8d441b8039069e 0x4840c3805b01be) (w 0xf8621f83e08b4b 0x5433884631299 0x169448d84c707c2 0x310a1f0c18708fa)) (q (w 0x4841f0843f8c1e 0x253a1f0c121129e 0x25640da447d8242 0xa8429d801508c6) (w 0x55c139823500b6 0xf84090815501c2 0x5623e8511098e 0x23fc01c822f18fd))))) (q (q (q (q (w 0x55c0aa80e103e6 0x372c4a641558242 0xa8429d86710ef6 0x4840ab81f302aa) (w 0x253c02d83e1002a 0x268c21f40158242 0x11040098121002a 0x83c23b8a608027)) (q (w 0x12dc30f87c10e12 0x106c50f8416802b 0x3c4375806d0052 0xd1c00a899b04f2) (w 0x178c25b84b50d5a 0x1ce43db893b03e2 0xb0c3848b6f0f7e 0xb1c30f87c10d32))) (q (q (w 0x1d0c55b8bd4802b 0x2fe4118879b0476 0xb1c00186e70dda 0xf1202dc211041e) (w 0x27546fd85b309de 0x18d41f887ab02b6 0x1edc49d8699068e 0x1c245b787b51262)) (q (w 0x556163861f0f82 0x87c15b84111515 0xfac0aa805b0532 0xdac38487b703e2) (w 0x1f0434c82c30f7a 0x83c00a82c70c3e 0xec1fb405b8422 0xee1fe84b915a2)))) (q (q (q (w 0x55604983ab033d 0x47c00d87d51995 0x29c029401b822e 0x29e66c8c3280a7) (w 0x22d20dac4d10049 0x30445241018202 0x14dc29d8018845f 0x9ce0f184fa8463)) (q (w 0x146466289b31899 0xe43c543c5838e 0x10460438bb487c3 0x642199c1d70665) (w 0x43422641918c1e 0x110633b885e887f 0x117a184cd2b0611 0x1674396444d801a))) (q (q (w 0x11de308858288bf 0xf21b6c3bf06d9 0x75c1cf403d877e 0x2e60ec80b8873f) (w 0x10da109c5170425 0x7ac00243bf8c2e 0x5e00b80f8800b 0xcaa07cc1e1113d)) (q (w 0x13fc05d432b8c1a 0x10de0e385f48177 0xe8a001c20f0005 0x9f412e41d783ae) (w 0x9f627f8b3a84bb 0xe8e3e0869913f1 0xc4e16983130bed 0xba42f486470add)))))) (q (q (q (q (q (w 0x8142f7447d85ce 0x53425c860f0a5a 0xf140e3855c840b 0x24c43e086bf055e) (w 0x186c3df87710f6a 0x1d8c2f5846c878b 0x73431d44fb85c6 0x21f46f382468abb)) (q (w 0x1fb22c1c2fb006e 0x176417884d00ba 0x38409e8aef19b1 0x16963c489088b3b) (w 0x3b40a2802105cd 0x11b623686d08beb 0x17de04381871021 0x2d60e781830169))) (q (q (w 0x2f5c48d89810509 0x33fc07080b5106e 0xd0c4dc86a50f52 0x349c36c86df0dc2) (w 0x1cc16382bd1a26 0x387c55040b58936 0x2f6a0c1c8e30fea 0x1a3c3a08729091a)) (q (w 0x18e035806305d6 0x12606380490185 0x1ae3338a190cc9 0x2462061c3cb01ad) (w 0x47c10340c781ee 0x31a08fcb5502ae 0x12c10340c7822e 0xcc00d404b823e)))) (q (q (q (w 0x332c081823502b2 0x206200dc31703e6 0x1b419840338182 0x636988bb0002) (w 0x29e44bb80f5040d 0x48c18b81e7083a 0x3d62d6825c80db 0x89c4014157901e)) (q (w 0x39416582e682b3 0x32240b684be839f 0x187407a87b682db 0x1952142c8f5046b) (w 0x2fac3bd43318412 0xa86150886f07ee 0x23dc44181ff114d 0x107647a85ad010e))) (q (q (w 0x42224dc34f07b9 0x66c4ee80e114ea 0x26343bd41099276 0x2a0c25fc4b9097e) (w 0x185c1fe85a88c2f 0xa8230bc4b910de 0x126c47f42a195a2 0x21bc15084df0076)) (q (w 0x20b45418617097e 0x7fc71688a68543 0x12fe04388f711ea 0xc5c00489bb0025) (w 0x348408f40138972 0x5a40558206823f 0x2ae0dc81bd02ce 0xadc3a48295140d))))) (q (q (q (q (w 0xac014899a82cf 0x6e635585a68053 0xa562d683c707e2 0x26a40ad83470005) (w 0x187c3e086990e12 0x169e1a38dd289bf 0x18ae26c847109ad 0x18e6114845f0bad)) (q (w 0xc5447f82850071 0xa160c388fd09a2 0x1922329c71f07b1 0xb6a32ac5b317b2) (w 0x18441514117822e 0xb6e28c8a028547 0x20640098cb91165 0x6841e6465d87c2))) (q (q (w 0xe8e1d1861e879b 0x195c231835b01a5 0x18dc2c88861129a 0xab411388a281a7) (w 0x118e6e784ce86b7 0x17a214c1f50851 0x23ec459465783ea 0x52400c46619222)) (q (w 0x7cc08b862d0096 0x52618d8389062e 0x12e42f7898f0b51 0x18b6306800d0a5a) (w 0x2761e9809d0031 0x12e40458c6d0251 0x204425888308cdf 0x1c41d3467d9222)))) (q (q (q (w 0x2374408884f0fde 0x204419d880880e3 0x12d43148c4c8677 0x621d3c91d0bd6) (w 0x359a294c5290a66 0x14ce308853d072e 0x239a2b5c56b11bd 0x4bc1404683850a)) (q (w 0x1662140c53d072e 0x1c24219459984d2 0x187c3df87710f82 0x12141ab80188867) (w 0x25c052801886af 0x2062024c049018a 0x3446a40a582b2 0x8400f89a8818b))) (q (q (w 0x2cc200fc02915d6 0x8627f85050c8e 0x146a014c1cb1669 0x12a400c4159891e) (w 0xdb20eac1dd03aa 0x71c40c401d803a 0x38fc34341dd90ae 0x2cf44cf8741068a)) (q (w 0x146e0e181590196 0x32a19ecce70679 0x1a0c40640cb839a 0x1a4e28c8c828d17) (w 0x2b234ac5111899 0x12140de8daf00a6 0x14e1cb812f0a66 0x35b45cc82b70485))))))) (q (q (q (q (q (q (w 0x7960f28bfe890b 0x123403283e90831 0xfa62cc8b9880cb 0x9dc15b83770525) (w 0x1f0438487bd043e 0xcaa13bc2c70c46 0x4bc2fd89850c02 0x2c2c17b42939312)) (q (w 0xad45cb410b8216 0xdd41bb86e68657 0xb5c0bc424d849a 0x224057417985aa) (w 0x1ae3e6806a8113 0x1e82057cb1f0b1d 0x315a16bc2bd1382 0x2a4c5ba85dd0b2e))) (q (q (w 0x1b8430c82bd093a 0xdac3df87390f82 0x1a1a299c61d0f7a 0x28f43a046a580c2) (w 0x18407286870d1e 0x1afc59b8147195a 0x1dc413e81590f82 0x2de213ec6230f7e)) (q (w 0x71c13e46ad8a0a 0x3242c2820684fb 0x201a064c5bd0ac2 0x15864a5814506ea) (w 0x59c2d688af08a1 0x12e53c804a8d63 0x9ea359c5ed147d 0xef411683470a26)))) (q (q (q (w 0xfb41f584991962 0x11e41798680845b 0x83c1ec87210d52 0x29245498245056e) (w 0x12641148075045a 0x18e213dc3ed07d6 0x16cc1f882f391de 0x34cc07983eb04f6)) (q (w 0x24ec24c8075145a 0x2af431f837e84f7 0x2fc15f8b23035e 0x22ba05fc1d90356) (w 0xe8c1fa84330c8e 0xc00a8725165e 0x37e426b86e70dda 0x102c2168ad315c2))) (q (q (w 0x24c428c82770796 0x2dbc3de836b0f6a 0x1f0434c82c30e12 0x27e20d5c2c70c3e) (w 0x83c03b41af8476 0x83e21b83c480ef 0x1254597839d1741 0xb340dc437f891e)) (q (w 0x107a1dec3030602 0xbb608e81bd05da 0xe8a1e2c87d09bd 0x29841db823b0686) (w 0xfb615a8d0d06e6 0x147422f890d0bb1 0x1a443e814487eb 0x10ce2db84a0883f))))) (q (q (q (q (w 0x22ca23cc0391005 0xb1c16144df8712 0x275413886488d73 0x1b2e01c880e84e3) (w 0x13ea367c3470e21 0x71c6f544fb8422 0x1d407983a68da7 0x8c401d85ee8daf)) (q (w 0xee006860f15a2 0x29da2f7c6710f59 0xaa441146db83d2 0x19c41b346df914e) (w 0xd9e006860f1166 0x180c27580d905b9 0x27b45fa838308fe 0x183c31b867116e6))) (q (q (w 0x28ac40c40d98972 0x31b422642dd9072 0x87414f43838972 0x10044a58a6106e6) (w 0x6214fc60f0b8e 0x49c28781530136 0x3ac131883906ca 0x6e4450832701c2)) (q (w 0x9ac2ee828d07d2 0x183c3358c330b7a 0x342c08857071e 0x340464d899e8137) (w 0xa36175841684d7 0x202440c8b09101d 0x26f41fb4365901a 0x34644816d1346)))) (q (q (q (w 0x100636f880287ef 0x23fa1c6c34f0719 0x2b4c48842dd85ba 0x81c08384c8889b) (w 0x12e401f84e50232 0x2b4c47b41198c1e 0x3642f7447f914e 0x36422688b281b3)) (q (w 0x36630e87c10e12 0x1dfc4558c591151 0x32e4408444d8f6e 0x32e412a890089cb) (w 0x1134272861d0f82 0x1ef41b580370ad6 0x1c2406c847f0c3a 0x36608c861d0f82))) (q (q (w 0x1c2434c8ad30cf9 0xb7430e84010f82 0x36401d84e107ee 0x36625c860f0232) (w 0x36208cc2351151 0x167404d43838706 0x1d46f581451296 0x239440c8499079a)) (q (w 0x1efc39c86bf0b02 0xa7c3de836b0ad6 0x188c3e0870906ce 0x26e06c83b30706) (w 0x36404d858111fd 0x75c0538abc8137 0x81c3f0810d0126 0xcfc09383cf03a2)))))) (q (q (q (q (q (w 0x21041be8d331bd6 0x200c200827d0932 0xdc25c860f1146 0x1ce404d8619064a) (w 0x1ef41b5856b0f7e 0x3641d983830c46 0x354c0644367801a 0xd0c2b780f10bae)) (q (w 0x84442c85ad03d2 0x165c40787f90fca 0x1c2430c8b6f0a36 0x15ac3b887b70efe) (w 0x1ce400f86b9058e 0xa643e086990f7e 0x188c3de836b0932 0x29a064c2d70fae))) (q (q (w 0x6455e810d07be 0x49c287839f040e 0x3430784b9067e 0x1bac032868c814f) (w 0x17e44fd8b0301ce 0x24ec1a7850907aa 0x1fec05387f880cb 0x183c16b87d70192)) (q (w 0xa640328709053e 0x1a6435c801f0932 0x1ef41b5856b0f82 0x188c3db87bf0e72) (w 0x106c1ec40c98766 0x88c34086350e42 0x252c53080e50372 0x1d46998255028a)))) (q (q (q (w 0x7c14c80c904fa 0x24ec35f87090932 0x15ac3df87390f6e 0x1a6435c87bd06d6) (w 0x3261d986230f82 0x293458c8bd711b5 0x9f44148847014e 0xdc06488090552)) (q (w 0x1ef41b5856b0136 0x1f043848367053e 0x3641d983830c46 0x20b4053884a8193) (w 0xa7c35c84b10ac2 0x1fac38486bf0d32 0x188c03a85330f82 0x236447c88a7101a))) (q (q (w 0xecc1c1809b0192 0x77204dc03701b2 0x28b46f583e305a2 0x12e453288e51032) (w 0x31c431187bf0e72 0xfdc16e40a78136 0x12e4307803b09c2 0x23fa064c09b18e2)) (q (w 0x26c06480a714ca 0x32662c880e814f 0x36631181570f6d 0x316442640f198e2) (w 0x28b41f182d1109e 0x76402942558972 0x14e12a88471052 0x84452480470da1))))) (q (q (q (q (w 0x13b40a280e5109a 0x1d451683e305a2 0x1b8435f82fb0972 0x15d43df87390f82) (w 0xeac04c815284ab 0x143c1c98193040e 0xa4c0ec8a7306ae 0x20a4140812f067e)) (q (w 0x9f40298255108e 0x183c1c480f10552 0x134417d81f90972 0x1edc3bf8101014e) (w 0x26c31187bf0e72 0x209413e881a80a7 0x13841fb80d90552 0x12e430780531706))) (q (q (w 0x26c17d81f918e2 0x23d2029c0a709a2 0x1dfc05388f718b2 0x26602986230f6e) (w 0x13ac20181931519 0x20b206cc60f0972 0x19641e780d90936 0x12e430784eb07c6)) (q (w 0x26c638880d014e 0x26604c805311b2 0x20b447a85250fc9 0x6fc0e280eb0fd6) (w 0x4bc0a381451096 0x236403a80990252 0x26c638880d014e 0x14c31187c10d7e)))) (q (q (q (w 0x2641df82a08133 0x1382029c09b00a6 0x12e4307803f0b52 0x4ca029c053001a) (w 0x19a429784c9019e 0x22c25c898f0cee 0x19bc029409980a6 0x40c0f240538132)) (q (w 0x18dc338831c8133 0x2fd4069409b8972 0x12e430786710b02 0x4a44d78206814f) (w 0x34e0e38146819f 0x242206cc3fb00a5 0x26426783431bba 0x70c3fb88390206))) (q (q (w 0x144404d8b43180e 0x3c629d85370032 0x3c440c8cfb0ff5 0x1edc029853d01b2) (w 0x3c631187bf0ee2 0xe8c1638ba715d5 0x133c1a18119079e 0x103403681030316)) (q (w 0x1efc39c87c10e12 0x3640df80f10c46 0x46607a882e80db 0x462094c5091a15) (w 0x3c409487b700da 0x144431187bf0ee2 0x3845ff406d80a6 0x8443f2847d0686))))))))) (q (q (q (q (q (q (q (q (w 0x301c2a687d7101e 0x1b43fd87f90932 0x3c406c81bf0252 0x14dc00c853d0a22) (w 0x1f0434c80530a76 0x1efc3b887b70efe 0x39040ee406d8c46 0x4ec61881cd038e)) (q (w 0x1f9432286b081b3 0x28b42a684ff109a 0x1b406c86d30932 0x1ce43b8836b0ad6) (w 0x1efc3de86e11276 0x188c08087c10f6e 0x64225853d0a22 0x1034029853b0a6e))) (q (q (w 0x43c0d28bfe80db 0x70c3eb87f901b3 0x1fec61882d7037e 0x168c29e851107c2) (w 0x14ec29b801900da 0x1344036802500a6 0x23fc07a88f480db 0x188c3db809b01e3)) (q (w 0x14b403685a30253 0x14b4036880d00a6 0x54e6f6812f80a6 0x10145ff834307b9) (w 0x20b43f58c4b11fe 0x54c0df81c1038a 0x212c29d85370032 0x188c3e086bf0a7a)))) (q (q (q (w 0x14c296806d025e 0x20b406c87ea8317 0x54c0df81c1038a 0x1b4425812f0316) (w 0x14dc00c853d0a5a 0x2022036c0530a76 0x142422440d995a2 0x48427383fd1052)) (q (w 0x38407b8107040e 0x41e03684b90c1e 0xf6c46d8a2314a5 0x14dc00c84cf079e) (w 0x48603680530a76 0x37c1288d05040d 0xbf406740df8972 0x22cc26f8123062e))) (q (q (w 0x244432e861d1802 0x1b4472860f01be 0x8d446d409b8136 0x41c09040cf80da) (w 0x14ec29b8019085e 0x8d441740df80a6 0x33c21780df069e 0x14c29d85370032)) (q (w 0x36400c409b8136 0x26c029853b0a6e 0x2634404409b80da 0x6425c809b0b46) (w 0x1b4029853b0a6e 0x236c2d585b08137 0x7ec46e894d0b7a 0x239405385810ce2))))) (q (q (q (q (w 0x237c45a8bcd04fa 0x272c3db877f00da 0x188c3de836b0f6a 0x32b2053c0530136) (w 0xf6c04d84cf01c2 0x14ec29b8019014e 0x12ac21e40a780a6 0xf6c1fb829701f6)) (q (w 0x71c5e6881b0fb6 0x14f430781cd03a2 0x3429d85370032 0x33c05381b4819f) (w 0x26e029806d0136 0x185c029852d0252 0x14b4036809b11b2 0xe2c055405380a6))) (q (q (w 0x1b60068093012a 0x1d0204dc4b90339 0x29e0ac80d30d4a 0x2ae25384ad0031) (w 0x1652069c2b90bb9 0x19d41188b2d07b6 0x3404384fd194e 0x37e01583d881b3)) (q (w 0x190425c8981118d 0x81c02a84e281f7 0xe3c09381d90996 0xa3c23540558a7a) (w 0xf1c1f88bd70bae 0x26e449d836b0eea 0x126435b86bb0d7e 0xddc4cf41078b5a)))) (q (q (q (w 0x390c1ca8939068e 0xd341ca41218872 0x48621c81211c86 0xfcc1a1839f0fe9) (w 0x241c2d682110fca 0x1f22004c0550012 0x241a02ac49900ea 0x233c4898b81020e)) (q (w 0x12640048855038e 0x33c52c8296820f 0x3d427087c50d6e 0xfdc541816d120e) (w 0x183c25c810711c6 0x20dc282800d1236 0x205c07d891b0a12 0x22c2067c0d911fa))) (q (q (w 0x118a06cc2ad044e 0x25d42ab800b0baa 0x14b40a6808b0cde 0x241a005c0cf0cee) (w 0xa04192408b8fca 0x2a062c677018a 0x33c2968677136a 0x33e04382aa8017)) (q (w 0x22c41638aff120d 0xf3c103890f0026 0x131c07080f70136 0x4e25c84c918da) (w 0x444a0409b8016 0x2c0c3809a8023 0x299c313899e8017 0x16d44e5836b1872)))))) (q (q (q (q (q (w 0x1dbc2f086330c6a 0x317c4fb8a090ed2 0x244c47184991416 0xd34373409b919e) (w 0x1d450e40f7868e 0xec48d40fb91c6 0x3ac07d89071552 0x205c0058837039a)) (q (w 0x194c514410791fa 0x27945ce8aa30836 0xd1c17086e11276 0x3b43ba876b0eda) (w 0x3ec50589e713ee 0x238c24c80751226 0xe0405b84c481f7 0x31e45054123801a))) (q (q (w 0x2152093c8e30016 0x246c09381c70012 0x205c47184991896 0x4ca004c10711fa) (w 0x26f41ed84ab087a 0x322400c853d09d2 0x5b45418c4309c2 0x232c3fa860f07ee)) (q (w 0x84401d891b0b5a 0x12e40838009120e 0x2600688fd102e 0xd3c0758a4502b5) (w 0x3ac1a7813e8077 0x26d442a88370382 0x2c2968677018a 0x238c03a80d91236)))) (q (q (q (w 0x98a005c009102e 0x3450940c5801a 0x49e0068420820f 0xe42094c00d1579) (w 0x3454e412f801a 0x4fe0068b228267 0x11020a9c00d1775 0x341c5416d801a)) (q (w 0x3e600680f88317 0x75a0cec00d0701 0x3405c41b5801a 0x75e00684768173) (w 0x14520f2c00d0515 0x3400d41f9801a 0x8c60068b408037 0xa8a128c00d0851))) (q (q (w 0x340354255801a 0x3600680be80d7 0x2a05fc06f0361 0x33fa004c009029a) (w 0x30dc07f400b858e 0x3162e480c4829b 0x2d42004c0130011 0x21c68e40139ade)) (q (w 0x18242ca89d28363 0x17e2131c009010e 0x22ca13ec9490df2 0x16b40cb42818632) (w 0x38b448441978422 0x6444c680188517 0x12e454180870cea 0xa32004c00904c6))))) (q (q (q (q (w 0x25245d782cb01be 0x37e28587410e3e 0x1fd470f81cb0281 0x24ec1f880d68323) (w 0x1cec39987310d32 0x115c229844f1a66 0x1e7468b8d2281af 0x124c3c889cb0e72)) (q (w 0xa36015836c84c7 0x22c45328df503f5 0x25842d58343152a 0x312c41b81cd129a) (w 0x238c06c88fd0932 0xa3e40b891b1302 0xb1c6b842938116 0x1c1c35e85ec853f))) (q (q (w 0x145c28c8439053e 0xa861a685050a8e 0x34040b6851f10a9 0xa8447e80d7064a) (w 0x238c4788913119e 0x20dc00488b1102e 0xa861478293069e 0x1af43ab85f50889)) (q (w 0xa8e38187071372 0x14141518203053d 0xaae1a682c70932 0x252c14f83770d51) (w 0xb1c28682a30ebe 0xd3415082ab01ae 0x22c4149834f068e 0x238c4788913119e)))) (q (q (q (w 0x35e14788170012 0x1b6c32f804f0b1d 0x6f425485ff076e 0x351c1198615033a) (w 0x18346a9839f0146 0x15c2027c1d90712 0x13c3fa88cb05c2 0x150c24c820310aa)) (q (w 0x205c00488e311e2 0xd3c41b86470686 0xf942468734833b 0x1d415a8d011ac2) (w 0x2740f683b70896 0x20dc0ce88fd0cee 0xa4c1a1834f0c8e 0x244c46780d70712))) (q (q (w 0x205c00488e311e2 0x241a06bc90f051e 0xad42ec419d93ba 0xd1c32383b708be) (w 0xdcc148819d0686 0x24ec1b5894b150a 0x1d643a987550e12 0x22c41638a0509ae)) (q (w 0x7b433b800911e2 0x18540c98cd8833b 0x2afc13985fb08ba 0x19dc1c4809d0c1a) (w 0x5141708aa28543 0xa8e03a86bf0dc2 0x1274331863f1695 0x1ea42ec85df0b7a))))))) (q (q (q (q (q (q (w 0x191c1db82b50546 0x6741c482930686 0x23f441b867703da 0x140c31984ef09e2) (w 0x238c06b843509fe 0x243c306828f102e 0x244c0fe890681af 0x676471800911e2)) (q (w 0x2c34204845d19b1 0x51c52786d08527 0x1f12155c0751bbe 0x4a42e3819f08ca) (w 0x133c4a38c330cd6 0x764287838f0c1a 0x22c40ce828e8573 0x190c51d419d902e))) (q (q (w 0x1fd40e882bd01f6 0x126428c8855009e 0x2447188f111fa 0xd3c41b8343102e) (w 0x3840cb8906809f 0x27458682930c62 0xd3c41b804f0cee 0xe2448785110116)) (q (w 0x27941b5827a809f 0x1dac3b6876f0dc2 0x23f424c854d0eea 0x238c4788913119e) (w 0x3ee17d88170012 0x65e471856d120d 0xb845ff86890555 0x65c07080ed01ca)))) (q (q (q (w 0x21541518759128a 0x7b41db82a1056a 0x20dc07d8677013a 0x13c0458343069e) (w 0x2447188f1119e 0xe2417d890f102e 0x13e06b828f033a 0x1c1c49d87571639)) (q (w 0x73404d40d78e06 0x11ec016409b8a12 0x10ec05480b9017a 0xe9421f810d0126) (w 0x143c0ec86110712 0x1afc3b786b2805b 0x60c0e8873b0e6e 0x244c467802d0fea))) (q (q (w 0x144447183eb0aea 0x23c447e851910aa 0xd3c04d402d8012 0xfac0b985f28137) (w 0x2447888fd11c6 0x26c41b802d102e 0x5da016c81711fa 0x259426181bb024a)) (q (w 0x18fc18d854310aa 0x19dc30883890cca 0x2ac09f8a6c8137 0x1ad40c8814103ea) (w 0x3ac04d81c11532 0x2447883eb106e 0x199431f831b11c6 0x19dc33385bd0c22))))) (q (q (q (q (w 0x344c483409b8712 0x1fd439d82bd0dc2 0x1d42448d510832 0x327404d81ed0ab6) (w 0xfac2ba88170cce 0xe24471800911e2 0x13c016831b0cee 0x241a016c19d051e)) (q (w 0x17cc3a9877f18b2 0x24147802d0a22 0x11c180402d809e 0x1514378839d0792) (w 0x29f2027c2c70a0a 0x18c41b6866b0b7a 0x2b641b586490056 0x1c0c382893b0886))) (q (q (w 0x13c3f2834d053e 0x145c28985110b5a 0x254c1f8402b8a32 0xa4460a837b0bae) (w 0x1e541e483011296 0x1bbc37486f10e2e 0x16b416385050a8a 0x13e28c85170a26)) (q (w 0x1f941a680d7053d 0x244c467802b009e 0x22c4487860d081a 0x146442a838f0b5a) (w 0x1a6a015c00911e2 0x1161ce8045008e 0x5c43e28333073d 0x1c1c3b88d750fea)))) (q (q (q (w 0x244c1a1834d053e 0x13e45888550a1e 0x11c2a583c90601 0xb1c378839d008a) (w 0xa5204dc50509fe 0x280c63d80bd8522 0x1e7c3ce86991276 0x22bc04d40d78f52)) (q (w 0x35c20688cf0b5a 0x244c00488f11162 0x24ec05e894a8137 0x1d643a987090d32) (w 0x244c04d8a1509b6 0x26e00488f11162 0x2f6239848f0f45 0x1160e382c7008a))) (q (q (w 0x1bdc021848f0241 0x71c0228a151252 0x233c27f85050136 0x23c4458840d1226) (w 0xe12021c5ad0012 0x71c21b8c5d008a 0xac02187e5009e 0x241c2d6827d106e)) (q (w 0x246c487840d1226 0x2447888b1058e 0x1fd4037803a8057 0x6fc0f681f5106e) (w 0xac47e86771116 0x246c01688171162 0x24478890f0b9e 0x17b45a28bfc8057)))))) (q (q (q (q (q (w 0x151437484390f2a 0x244c46785050a8e 0x145c28989070b5a 0x17b201dc00911e2) (w 0x28243e98b2f0d7e 0x233c1a781cd0bf2 0xffc1cf40439226 0x232c1a187f5008b)) (q (w 0x20dc027c2110fca 0x146442a803b0086 0x16b401588170a26 0x173c48d802d120e) (w 0xee00488f1121e 0x16b4015804f102d 0x142441b802d120e 0x23c448785cf1236))) (q (q (w 0xadc519404f8012 0x2f41ce899f00c2 0x1847218b2e8137 0x26c49486f7124a) (w 0x14140278855038e 0x103448988cf09fe 0x84401d85ad102e 0x241c3f2834d068e)) (q (w 0x243c2e7891b005a 0x215201dc00911e2 0x1dac3fa8cd5008a 0x2aa456c88cb106e) (w 0x8443f283430076 0xb440b89070b5a 0xac48785cf1236 0xc8a015c00911e2)))) (q (q (q (w 0x241c07087f50b5a 0x205c445853103ea 0x243c2e7891b005a 0x23f433b800911e2) (w 0xd1c533402b8056 0xac71689068077 0x127c14187f4808b 0x119c2a081cd0f46)) (q (w 0x16f464e82a50b56 0x368c41b88fd0a22 0x36844a681f710c2 0x36453281fb119a) (w 0x246c4c086371896 0x1b22027c6110712 0x1adc3bf821706da 0x1142030c5ad0286))) (q (q (w 0x170453387cf0c6a 0x16b45a481a90f06 0x1e7c0b3409b8ac6 0x267c3bf80bd8db2) (w 0x1f943be83470be2 0x244c467821518b2 0x13fc00488f1120e 0x114458804f0a0a)) (q (w 0x2440b802b0aea 0x14441a78e1681af 0x7b40708557106e 0x222c29884a3037e) (w 0x35c47e86770636 0x114458804f11e2 0x205c016802b0aea 0xf6c21240d78012))))) (q (q (q (q (w 0xe9207dcd65183a 0x15243fa809b003a 0x244c467806103a2 0x145c28985110aea) (w 0x23c410a851910aa 0x24c07c401d8012 0x1fd41d284a50102 0x12543e2830d03a2)) (q (w 0x15d4206801d0896 0x10c41b81d90a22 0x146442a85130b5a 0x2dfa00ec00911e2) (w 0x110c04d86b70a92 0x233c681803d0d0e 0x85428b85131226 0x394076800911e2))) (q (q (w 0x1dac1708ad8807b 0x12542d686ad1412 0x204049800c80c3 0x1fd41d284a50952) (w 0x112c3e2806103a2 0xe24206801d007a 0x143c0ec85110aea 0x241c2d68043106e)) (q (w 0x23c428c88550a26 0x22c402780d70012 0xb40158575008a 0x35ca006c009102e) (w 0x1dc405e86ed085a 0x1e143bf83471262 0x85462c87e50efa 0x23c44838913119e)))) (q (q (q (w 0x242ba804f0012 0x11445880d7001a 0x8e2006c8170056 0x199c3e28daf0b96) (w 0x19dc1c48e2b161a 0x120c09a80fb0636 0x14c425181e303da 0x23f433b831b1116)) (q (w 0x15d40168009001a 0x3602288b10056 0x12d448286911789 0xae49a80c2803b) (w 0x14645cd89831919 0x24c471c82e4805b 0x51435b86b51372 0x2b4c2c0890e807b))) (q (q (w 0x241c70486f5126a 0x77c2a040439236 0x34ec53288cd03ee 0x3402188b11302) (w 0x10e004891b0a86 0x11616382250af9 0x13e1d08aa70f99 0x2a9a030c1030571)) (q (w 0x22c204dc7cd0736 0x243c17683eb008a 0x116006800911e2 0x1daa021c08b0085) (w 0x12642a68a870366 0xb041d7897e8117 0x35e1f589ea8187 0x25aa07dc59904a5)))))))) (q (q (q (q (q (q (w 0x10c1a1810d9302 0x18402241219236 0x4841a7883703ce 0xe3c00688e30086) (w 0x2d448340458a22 0x264092c7f5016b 0x238c1a180611aaa 0x4841a7883703ce)) (q (w 0x3418b88b10086 0x23c44718697121e 0x3418b88b10012 0x87c0014045808a) (w 0x1cc15e8249048e 0x20dc0f380b480c3 0x22c40218121069e 0x2d6471800d062e))) (q (q (w 0x267c3358289020d 0x4d630684690b8e 0x5bc062c0c50cd5 0x233c09a87c50c7a) (w 0x1e7209ac60d1226 0x1e5410f8bfd1406 0x1f1423486e9133e 0x67c04a813509ee)) (q (w 0x40c04c809b0332 0x233c27f85050c8e 0x22c40f383431226 0x26e4878519062e) (w 0x87c1f2890d0c71 0x280c1b5842d09b6 0x342c3b4876f1262 0x2d43fa809b02df)))) (q (q (q (w 0x11442a85190d2e 0x3446783171162 0xd3c41b834d068e 0x2447880430242) (w 0x492022c8e30932 0x4841a7883703ce 0x26e471800d0086 0x14405b80ff0369)) (q (w 0xec40a980b90726 0x26c028c1e7071e 0x24478851910aa 0xd3c41b80450a22) (w 0x3402183430242 0x2b42fd8486816b 0x4741828835037a 0x14405a88b10c22))) (q (q (w 0x144428c8855071e 0x79c1a1800911e2 0x10c090834f106e 0x182056c045001a) (w 0x1b8449880619bf2 0x2d63ba87690e12 0x355404b814d0369 0xd0c1c7809b00a2)) (q (w 0x10c090834f106e 0x1a4a04dc045001a 0x87c50140b5816a 0x177c234879d133e) (w 0x4d415a84f70a82 0x67c02780950762 0x191c08180990332 0x244c46784ff0a0a))))) (q (q (q (q (w 0x79c09988f10a86 0x2d43fa816f0686 0x26c42a8697121e 0xd1c0068913119e) (w 0x4841a78837069a 0x126400488f10086 0x13e056804511c6 0x45c0f3811d0095)) (q (w 0xa6c327404b8712 0x35c6a4877508be 0x21540e486930426 0x126447880730096) (w 0x3fc03f404b91c6 0xb0412a830900ae 0x12c3fa8b4b0ce6 0x18441c4866d056a))) (q (q (w 0x114056804f1162 0xd341a383430012 0x4841a7883703ce 0x246a022c00d0086) (w 0x3d43cf404b821a 0x127c15e890717ae 0x30c4f8404f8fea 0xe3c0ef81d500da)) (q (w 0x5a409f4057810a 0x5540498219032a 0x14402b814b022a 0xd3c41b804f03be) (w 0x144428c88550096 0xd0c006800911e2 0xbc2025c0450086 0x11a43e28199128e)))) (q (q (q (w 0x18342eb8bfd0b7a 0x12d426e404f921e 0x1e6c0278b2f1946 0x252c37683730e5e) (w 0x1d4c3cf80bd16de 0x16b456480f50e06 0x233c081842f120e 0x11420683431226)) (q (w 0x79c1a683470096 0x10c090834f106e 0x2447882c7001a 0x13e18b81308097) (w 0x20dc0f3804b1162 0x10c0068121069e 0x19dc4454043808a 0x14740b086f2808b))) (q (q (w 0x157c22e8d648097 0x12b471140518ab2 0xaf4693890680af 0x20dc0288cca80db) (w 0x1fd4039806c80a3 0x23f406c891b069e 0x16e2036c8e30086 0x142042c0571aca)) (q (w 0x340f9808500da 0x22c402188fd0cee 0x23f40a4800c80a3 0x246a028c0510086) (w 0x7cc022406d81b2 0x14402188fd001a 0xd3c28489f6801b 0xb8c6e682e68087)))))) (q (q (q (q (w 0x2165c28c7480a3 0x3204cc07512a1 0x23ec47b409b8362 0x2433d40ad810e) (w 0x20442d08910816b 0x24940af8938816f 0xd92042c0eb010a 0x21440c834f0a12)) (q (w 0x21c05b83eb0cea 0xcea042c00d030e 0x18c42de864d132e 0x22c28886af0cce) (w 0xd3c2848675071e 0x17dc04388190ff6 0x2140e681c3030e 0x216006809b016a))) (q (q (w 0x14241f581cd0131 0x2de0c388028133 0x21445588b30132 0x26c0068087016a) (w 0x14245848900810b 0x2660438911069e 0x313a061c0751ac5 0xc1c2fd8d190b7a)) (q (w 0xfac07580c281af 0x32c42bd40c38932 0x243453389cb06d6 0x16cc3b4876f0a2e) (w 0x22c2f086350b6a 0x10c12c8a090aaa 0x7c440c834f0a12 0x126404c83eb0186)))) (q (w 0x22c28881e48133 0xc641a785090712 0x6fc0e683551032 0x21400680870132) (w 0x340c3809b016a 0x10b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8052963453100858569074884066328629),(1,767554863031225597780545544210),(2,140752589136017),(3,19949194611137382822494212),(4,14429388853),(5,1387164214258737172),(6,16643981365),(7,14161658060),(8,65892360838755939798581383),(9,767554863141906060573401137171),(10,20771641868170937893808828646160564248),(11,67101286662874168533590068),(12,14631420108),(13,1013410532009648156),(14,37782732320128344095531068),(15,812181757523868741917710131205),(16,61147023362351554587746831534156890156),(17,7220787912409269526703147860434950),(18,53332085735449),(20,544951499508293640),(21,68627642574071256218776733476666466329),(22,30528956005461993034326041),(23,114362699792517),(24,1135008269489610804),(25,684615321202122776),(26,732880452451601299967869861894),(27,1491011),(28,1253428),(29,2535576054278340768734262642253868),(30,255041944922859834691742236680),(31,1108007568553951367),(33,37783433305404294717243421),(34,15101141152),(36,539804727765020336780639010951),(37,1032479775090480891390486372381),(38,12282208308),(39,905324141154115737),(40,6247244621162274594912499157671942),(41,1761401),(42,436889300727234585),(43,123708816695441),(44,716158662146629732),(45,1393961289187789387488663321065521982019436568),(46,662084122818347024),(47,9445588744786985230388),(48,465557791536536197890161254804183165870097),(49,446468079699679226743785983839210970431497),(50,4650151845130372806013991751299731693907451908),(53,1153056760041029804),(54,136354542354552),(56,84633293776104745717596262),(59,178279385289371811164280922118),(60,9297848144166682435708),(62,7416419880578728534151),(63,6789226065828122886289),(65,905307647540011142),(66,554657589646755730897420853277),(67,2040039),(68,34564106562010543516398765987259793540),(70,1032474635974962230622274428945),(72,1207024624592855044),(77,139101643669557),(78,1153048513301020862),(82,1013393487364014104),(83,3925312288806579684723234020608479035545239556),(85,123709689569425),(86,9187487407806284898359),(87,732934860976542057292297011236),(88,13135045619527847690293),(90,8053768245),(91,136901411913752),(92,8191151593282797183118),(93,4612172460519565484064),(94,1873566171241291823),(95,1261024939771854865),(96,16979533911),(98,75566940564452160984006828),(99,100616052613267),(100,13134766396350950449176),(101,1585320400315981849),(102,129660319658415337140068371),(103,140754200101047),(104,1860034479557951543),(105,1657385141380964369),(107,2776777646639010100945256719369822493334904902),(108,139104865755256),(109,940942028867065720432688177160),(110,116010960257179),(111,245466874267262003601604295511934191549013849658335257),(120,1878139598111768629),(121,12101501009351378804744),(122,229256563826741),(123,14610384314609596538926),(124,7674561693325320093832),(125,911161349525518000965783240732),(126,10000425012),(128,13422764099),(130,117658012532788),(131,16845750444),(132,15385971750280025120828),(133,6936777500419930759220),(135,10537312308),(136,10000310324),(137,5756068780064155664437),(139,12282175635),(140,1878086814909505564),(141,138546787024920),(143,828762947488784520),(145,797224555756306577),(147,12685000756),(148,12685000861),(150,6288309585979060468621641064554521),(151,9445579743636588069009),(153,1153024871049199761),(156,563016480653541412),(159,12483698833),(164,15100993689),(171,1878084615886250008),(172,1585320400450224159),(173,1387141674270367764),(174,124824616366435576399953939),(179,13578136772466186821679),(182,123707407458461),(184,1040445326866243729),(186,2535563674273743309084675524501529),(188,1004401133798776884),(195,2039961),(197,12819202207),(198,32038969437731422795522052),(199,933482356561556463124147208240),(201,10537312390),(205,1878082416863387708),(210,12684861492),(211,1261048029784514577),(213,20771641868173960355900292611382173720),(214,12618969110135473364999),(215,11363464595622852960295),(220,3910993502291873857566),(231,1387137824704372755),(235,1153058959533727916),(237,10920927395334150553617),(238,9297870665461944557601),(242,1121518365758128288),(248,548888),(251,17181941979),(252,9445588751935421538449),(254,309517050082199012590687264793),(255,2039991),(256,1711436586065436741),(257,3579060207452598558745),(258,8486515702030253834374),(259,9798992004),(263,309521583738535051880781045785),(266,563006585048571949),(269,11544076420),(275,16980385975),(276,202318528774189),(277,56630687752199),(278,4103507275327333680580532497250846645571387431),(279,1139528365683712054),(280,9445746380121402884253),(282,68727597735989),(283,153933305774087),(294,119695093600585788241993732),(295,16711622708),(296,1153045212014190644),(299,139104932864200),(302,1878069771338817589),(303,563016480653221908),(304,13209409044479287418887),(305,13245257697513156747337),(307,1387137825576951828),(309,38091780363807241605667215380810507569909612265500),(310,1603336997245001773),(311,202315508588581),(312,14020088513051010760749),(313,15101198495),(314,16980090932),(315,544965795038748703),(316,1950088878577016868),(317,38094490206552836312020557540523710844338388246553),(320,1135044007711178806),(322,123155570753623),(323,3925312291963678733735443574920343932702556185),(325,1134975282730950709),(326,32039854985043498058162213),(330,7708078258234677582948282021560350),(331,13758963860),(332,13577348617789298352175),(334,130870278536229392593764366),(336,1040455221262934173),(339,144295842390971137499199812168315419279364),(340,4612231007312170688537),(342,16980385847),(343,309521583738535051881183698969),(344,162730271252497),(345,12416639028),(353,1387177408264028205),(356,402914927618412271139657036521483664506886),(361,12282388532),(362,12550823988),(363,5608373214886477627409),(365,15237447501880391680031),(367,69823362190011879207272501),(373,14647043593583743614985),(374,69521425837994449839579289),(375,1040432681274720431),(377,7464659632429988480223559419379720),(378,828760198978109492),(379,846774597487591476),(380,479138177808791629520348145693450481958940),(389,66527634972710),(391,125732196224414877990879262),(392,1139537163924217958),(393,103366375186484),(394,1139533865389334624),(397,15101288631),(399,1139534410983858229),(400,1139528361589784629),(402,1116994424628510773),(404,12987070831176158781465),(405,846777897297641521),(406,1603340847749963781),(407,202317388062737),(408,1878104959536308325),(409,7564070381167729320071),(410,139102583201892),(411,136904298971293),(414,479174402800838325154213251152462378950681),(416,9224227823600260079773),(425,2150173129678439523142843855552528),(428,544992185599803465),(429,139103322046536),(430,63140865368411048983798502823956070430),(431,12684992564),(432,35561068079107432087209217391078809742),(433,138555176222816),(436,153933708468241),(437,3481969),(438,32039854985043498058162180),(439,114860939934234693262360653),(440,1135011021691519029),(444,174826577117214),(446,12818235422),(447,465523892287833935297345225055296246824964),(454,4612235524108890578973),(460,2039860),(462,262474119257666047147497807878),(463,846764151657341062),(465,544968543952085028),(467,3813846674439143418487930540430834944115646489),(470,7708187196957802591970401326579741),(474,76170591740923851226185849),(477,202317052379183),(478,93695661977600658690588702),(480,881516675039932465394288762884),(481,262473514794756239832709087236),(482,49183971444855871826906234115168813061),(485,1396148323769294879),(488,1585320401323089999),(489,1153048513301045438),(490,15385147560757058314260),(491,1459221259681832964),(492,1459221259950268420),(500,111225086474612119397842974),(502,93701196473741964854337585),(506,4103507274662679117869471462054935409421811743),(511,8523301086194899755143),(515,1878069770868719652),(516,123709957996701),(517,4612231007314452406301),(519,16711950519),(520,139104932577454),(522,1603340848153247797),(525,114860054490519153861533704),(526,1121519460906958901),(527,1333219424550985733),(529,2150175606465101724096830399414301),(531,136904298799261),(533,12987070831177568067609),(534,188022998655063),(535,112713432015001),(537,63145551169535893015914955467708235792),(539,4612122915425166286873),(540,15053020595190753755202),(547,162730137034769),(554,846777896961876020),(556,37782658542149351095140381),(557,126941195970631135958433804),(559,4095636594410358423596),(560,3969679664935280474793129573946818689151483950),(566,465555461452709065829914458770141402431492),(567,15975357804922001596445),(570,1605653),(572,100059182432280),(576,4612231004563391619097),(577,702645114753835061),(578,89464421644986499935272990),(581,14094147636),(593,123709689569481),(596,7637807818416556523665),(599,6936799508080632525188102925492228),(600,11363757329598631878681),(605,130857119236286),(607,136904230830133),(608,1585320401322614801),(614,1261061223924047892),(623,138551283908662),(630,1261048031395127301),(633,455615737116792044564228309044),(634,129661795582611912733114394),(636,10330604557878645956628),(637,69292946627033717183475822717026402357),(640,9297843639466133823521),(643,307041169708493860410606764060),(647,14698143901),(656,262472306053458110236139733022),(659,68177841971287),(660,9445746398264686805151),(661,871556941076971878140948504604),(664,123708548219000),(665,8523296548504639578129),(668,12282150964),(680,828760199582089268),(686,4464548955135687204884),(688,51513264173817750176646051555858128904),(690,16980582584),(691,614075085788296564800222068788),(693,202323562160225),(697,103366375276596),(700,196819762864198),(703,139103322161238),(705,732877127905642395733913124872),(706,9076870068535266394247),(707,1697904892972613687),(708,93700532715274967217266738),(709,7748533334248317493300),(710,1204276),(712,2072628),(713,13171538247721515458585),(716,202315508719661),(720,4612122897831369613337),(722,9297717526031244255270),(723,1387177408666705940),(727,1878116497361395765),(731,14021128846212858519629),(733,5756068777312087449624),(737,55616048501535240717303860),(738,101708449873944),(742,131407076245678),(743,1139537709519003701),(744,1400676115739500597),(745,9334737104521325355032),(749,14499438108649850052614),(758,15090697696477517709337),(760,1860043277463117903),(763,16710942744),(764,14020088505352818434077),(766,7895909108658213396501),(771,103366442246196),(773,12282028084),(777,111233793463932744047935567),(778,8523251546600273862791),(786,1711436585125773371),(788,1387137825643896837),(789,188022327492687),(790,127008694263860),(791,262463237744594294381683556356),(796,911161651830858970556420014126),(797,544975689233932308),(805,68177841807427),(810,114860054490519153861533766),(811,9445746380120664449076),(813,36176402835686365357567609183494498982437220040708),(816,9298194941127789568073),(819,140753462083774),(829,14362280022),(833,123159664861280),(834,1769950938648330244),(835,1787965337157812228),(837,123159664394264),(838,1823994134176776196),(839,1842008532686258180),(842,56829020059617260258669030881804959748),(844,3547445),(846,56630687875127),(847,3350797),(849,1605811),(851,3547409),(853,1769972931565568044),(857,58491711198742370810111272035281010713),(860,1387177408398270509),(862,3514649),(863,3547417),(864,3318043),(865,3350811),(866,188024743452742),(867,3547421),(868,1603350193733673028),(869,6711312408),(871,1711436584052023349),(873,1697910390731825177),(874,1711436585126035507),(875,31243255239406099305667690236011009842136354299929),(878,3481897),(880,3547433),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1842030525603495980),(888,14942340130748496445506),(900,3547447),(901,32038784983802034472189980),(902,12986944727638752886815),(903,14905446623357811671084),(909,119989097659022580941733892),(910,12618969110134265028615),(911,3252549),(913,2761029),(914,3252551),(923,3481929),(924,3514697),(926,3318097),(927,15053034108739421585474),(928,14610298737421724516418),(931,16980386002),(932,1657393389731881008),(934,4058747614811979825190),(939,3514711),(952,3514721),(959,3416421),(960,10268876934),(961,3481957),(966,1697904891965546503),(967,3481959),(981,15237573608719084118071),(983,13135468948546837192724),(985,1477236209624883205),(989,762648444787428043440544735285),(993,6247244621162532862840330510303238),(998,1564844),(1009,28412966809681629091602440),(1010,68726255222837),(1058,93694038664112275101630468),(1073,136904298455197),(1074,17181941908),(1076,14942159953224739758086),(1080,109961364504585),(1082,1261061223655571473),(1084,238051180077109),(1086,162730942308357),(1093,140752589496480),(1100,567659611894114294978831787170373013356594),(1111,202317387915335),(1117,14648255077280830267396),(1119,122407650373614628820762655),(1120,828762947891486873),(1128,62871558931741709610090631),(1136,12986944728737727963168),(1149,56630687899703),(1154,1711436584253612092),(1158,37782953658532082238308398),(1162,15385147562958699069493),(1164,824246703007907988),(1173,1540284404713701407),(1176,3383639),(1178,3383607),(1179,7563885733033251340421),(1180,2287643992258695602196),(1181,3416445),(1189,170428463505461),(1195,170428396429367),(1198,1134995625105686558),(1201,544988883306356756),(1202,1116981226327769118),(1204,88517128732696),(1208,1711436585126076507),(1210,1843359),(1222,14094541001),(1224,37782842856461102850752541),(1226,88520953937948),(1229,1387138925356941332),(1230,262474421489161483201370275844),(1240,1333122116966621191),(1241,153933775577093),(1242,140752589668509),(1244,3416373),(1252,3449209),(1253,3383655),(1254,6936816843472828717520130381234180),(1264,83566440783896),(1265,702629719711604764),(1268,99143871148959455724503044),(1274,767615921090607812919257636884),(1276,1387141674270367780),(1277,1711436584052023325),(1281,1860038328989442086),(1282,3468379744108645072934),(1285,1585320401322975264),(1286,37782510954696409709248544),(1291,1711436586065297453),(1296,1585320401456799761),(1297,109959552278600),(1298,153938137653265),(1300,217710416314417),(1301,544988884782784537),(1302,1477234008990990361),(1303,41874759087165481264996435036919005238),(1304,1387177408666705956),(1307,3925075450783618357533252707112160277534130180),(1318,109960827248721),(1321,4612231013362706186300),(1322,123324010841229073163264048),(1325,1153060609338491070),(1328,170427993727014),(1335,12987070831176427577376),(1337,100615985537171),(1341,8080520668986331078804),(1343,1711436586065633372),(1346,1711436586065240109),(1348,1212485),(1349,66523675017224),(1354,3578938596517422014489),(1356,1860047126156468294),(1362,963857191877664901),(1364,68726255165469),(1367,3121509),(1369,188022327394323),(1372,1540287703248609299),(1375,137455464095903),(1376,37783433363963737478234150),(1380,563006585048588341),(1382,1139547609821003806),(1383,1153045213423935648),(1385,170431214968885),(1386,140752589160529),(1388,15385147566807594008612),(1393,544992186069606473),(1394,66526762426450),(1395,101167352135846),(1397,1477234008990973960),(1401,463918595274367026),(1404,13208364209365737611302),(1414,140754267390135),(1415,1261025489796145157),(1416,83572547788824),(1418,138548129792049),(1419,126453501706289),(1420,109960827043889),(1421,9664495665),(1426,1787970838340345860),(1427,828762948696793241),(1431,15053020599039849799746),(1434,66522601168904),(1435,1261037034869563397),(1439,563016480653590596),(1442,3023129),(1443,1459210814321369092),(1446,88517397168144),(1448,170428463505427),(1449,1603336998922854436),(1456,12101528036447238037529),(1457,1612345298024710199),(1461,1612345298226176079),(1462,1265571975679049776),(1463,170427993702407),(1464,62871559003799854209179781),(1466,1477224663142154265),(1469,24696938576),(1470,119860593524836),(1471,153933775577095),(1478,98530332314965985953374214),(1480,208924121587772),(1487,1333121018260299781),(1489,544988887400448032),(1494,66523675000840),(1512,14020088505348523270165),(1513,216193674982400008),(1514,111234678907652679548665902),(1515,1657393389127729200),(1519,1711436584051908637),(1522,93695662004627204659839006),(1532,170427993604115),(1535,7564011834922329342097),(1538,208924121587804),(1540,563016480049487932),(1547,37783433354953239218593817),(1549,16711950520),(1550,1035950524204638342),(1551,544987237797314615),(1555,2039992),(1560,544988887534608416),(1562,1657384043010195473),(1572,139104932839614),(1573,2072733),(1580,1603350193733673013),(1581,1603340847884836900),(1584,123709756686490),(1585,8120885315),(1587,16912425027),(1593,14698111124),(1594,1261037034869596185),(1595,1261061225534693401),(1603,3579082729299630088221),(1606,1261037034802487321),(1613,15385147558008279416877),(1614,16040902799),(1620,1153052361591603359),(1622,66522601168916),(1623,144295676237479092629783422816950273032236),(1624,202315508604967),(1627,16980582588),(1628,66527366144053),(1631,1878060425019826196),(1634,188022595969055),(1649,88521356574736),(1650,169878237888550),(1651,1585320401457225760),(1660,66527836299319),(1664,262472305979671133941301526556),(1665,119687567288493311217205314),(1669,1585320401457348681),(1670,66524614680629),(1671,238048428613685),(1673,1333121018596032520),(1676,137455665529022),(1684,1612345298226176007),(1688,106397573627091220791820296),(1691,1603350193599184932),(1694,1711436585126060123),(1706,1117015316825890936),(1707,2150175607069896720337864199553028),(1709,137455665397919),(1711,1301576577401798660),(1712,202317387915312),(1716,3657466509065925752195006043365936717879115780),(1722,1585320401322582033),(1724,8080394567646874599564),(1725,139104932864184),(1726,62569327548896197049720968),(1729,28412966742131483441569812),(1731,1004414879304769590),(1735,13208332683068834390071),(1736,1477234008990990353),(1746,1333105625097617415),(1747,3431418694817707868166),(1749,153936527040532),(1752,1657385140105904173),(1762,228700566265876),(1764,56826646987982165043965189308180324356),(1768,1603336999258365957),(1771,103374594981762691779411975),(1780,139104932864148),(1782,66525352689689),(1783,1261024940040331272),(1788,188022797295635),(1789,846779399837820634627183788036),(1793,9445588750835305939089),(1796,1387164214594297909),(1801,1860043277261791287),(1812,9150485846463022293047),(1814,56631627276341),(1821,1365185175439622160390),(1825,15089733919008555704326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e04388fb1061 0x21c41883eb00a9 0x15600680091056 0xb0419c85cd03ad) (w 0xee40fc83710a7e 0x1f6404cc12f03ca 0x19d41c483191036 0x1540df81c703a2)) (q (w 0x34043808b1046 0x1fe202ac0091056 0x340428055030e 0x168440440558136) (w 0x2394414800d030e 0x10a042c0550136 0x79431881e1149a 0x211c1cb83191ab6))) (q (q (w 0x28340e685110a32 0x235c0068809039a 0x61c284834f0012 0x239441480851146) (w 0x10e04d800d00aa 0x50425b826300c5 0x1cc43a68ac115f2 0x2b9c54c821d0d6a)) (q (w 0x17ec31885bd003a 0xe2418c8b0d0cce 0xd3c1f580eb0cea 0x23dc47c88bd0a22) (w 0xd8c05688a7010e 0x2364473882d0136 0x10c00680090d16 0x18142b180d680ab)))) (q (q (q (w 0x23d418c838907d6 0x2b4453808711ee 0x2446c88e700aa 0x26202ac043001a) (w 0x212c33a83890632 0x6fc0e581c10fd6 0x20b405688a700aa 0x10c34588d911ce)) (q (w 0x3404380090136 0x1560c388128087 0x2442042c1871031 0x24d46248301044a) (w 0x31d449c86b506e6 0x3ac0068087058e 0x22c56688b28117 0x22e00685110a32))) (q (q (w 0x123c65b89170845 0xa443ba854f0aa6 0xd2c6c189390d7e 0x2a5463a8343068a) (w 0x120c09b409981d6 0xea443284bd036e 0x327465b898d01ba 0x104452d8d8704b6)) (q (w 0xb4420837d1ab6 0x22cc31b85651152 0x2433a808b0132 0x343028087006e) (w 0x61c407402d8276 0x1b7401182448117 0x1bec5fc8b6f0f0e 0x1eec10885d108de))))) (q (q (q (q (w 0x18dc112808b0ac6 0x17dc33a8055010a 0x34011c2c7081a 0xdc006802d016e) (w 0x73401180b6805b 0x10c0068037005a 0xa046134023816a 0x8c0ff800c805b)) (q (w 0x168455488a88047 0x10c3f2808a8087 0x10e011834f001a 0x15607583d51b89) (w 0x16b462c8aaf0bf1 0x3402a85f70116 0x41c68c40238046 0x14fc16082bf0b9a))) (q (q (w 0x7942dd87fb0772 0xc640c386750712 0x8c0df81cd0386 0x8e00680870086) (w 0x21c4188e2d105d 0x10c0ff88228087 0x1563b886b28087 0x8e01180430019)) (q (w 0x8e01184bf0019 0xd8a021c40f1149 0x34011854304ae 0x2b4c6d588dc810b) (w 0x1bd437e89350d7a 0x1d401e409982b6 0x3ac04c88a31156 0xd3c0068087016a)))) (q (q (q (w 0x19fc067403d810a 0xf6011803d001a 0xd8c0c3831f0149 0x22a042c00d0a86) (w 0x2662fb808b9592 0x340c38803001a 0xf6011803d010a 0xf4042c40f0019)) (q (w 0x3543a3403d8046 0x120c60e802f0226 0x128c2af8557029e 0x21c6bd8de903ee) (w 0x150c1b186790012 0xbe01e8023001a 0xf60438aa91201 0xb1c1128ce502b5))) (q (q (w 0x8442c98c588137 0x3ac01e809b1152 0x22c401403d869e 0x3401e81870bee) (w 0xbe0178023010a 0xf618f82271045 0x103c4118ac9105d 0xf441c80871062)) (q (w 0x8c017800d030e 0x21c62589108047 0x8a017c00d0046 0xa2c016403d9896) (w 0xb6006802f007a 0x153a017c4a50031 0xd34187403d85f2 0x22ac48087e501ea)))))) (q (q (q (q (q (w 0x216043890b03fe 0x22e35b876b0d65 0x231404580f51201 0x21204dc0871216) (w 0x22a2042c09b038e 0x1af402a409b83fe 0x2960ff803680ab 0x3d43838ad30135)) (q (w 0x294042808b00aa 0x1a340b180cc8117 0x1b3c1dd86eb0d82 0x24ec64d836b0c52) (w 0x1c0c38287071372 0x1a741158ad309a6 0x18a434640ad858e 0x26c437581cf0daa))) (q (q (w 0x1b6405e86990f9e 0x8543c38783068e 0x84462c87e501ea 0x2b404d80b78b5a) (w 0x5ec28985490a8e 0x2d404581c7010a 0x2b60068023005a 0x15ec542836f0075)) (q (w 0x1f1c3b4878f0b5e 0x178c25985e7096a 0x281450187030e0a 0xee163822515a6) (w 0xd1c3cf854b0041 0x1f9407a8215016e 0x214056803b0136 0x3401680b50116)))) (q (q (q (w 0x22b456489028043 0x214052802103fe 0x1074006802d016a 0x2022010c00d005a) (w 0xb1c579403b830e 0x61c0ff8802810b 0x84016800d0132 0x23740fe89008043)) (q (w 0x2d401680871216 0x2c64123402d801a 0x1b7433f800510e2 0x89456988fb0e0a) (w 0x8401180b5005a 0x22aa016c13b001a 0x1f82043c087081e 0x218c00288410fc6))) (q (q (w 0x19fc4da840f0a22 0x16043807507d6 0x10c002840f1145 0x3401080230012) (w 0x144419b4005805a 0x1d5c5b185e709ba 0x2b4c38287070f1e 0x200a016c5f707d6)) (q (w 0xec0168187081e 0x3400480050cf6 0x8421380230042 0x1942002c00d0046) (w 0x27e2004cad905c2 0x3616382e51c76 0xbac180804713d1 0x15ac373871f0d0e))))) (q (q (q (q (w 0x8617d8037081a 0x141a011c2691b61 0x34c407584ef08e2 0x40431d8c311416) (w 0x28b403a8771081a 0x1431187bf0e72 0x14075855c805b 0x10e18889108077)) (q (w 0x11e41c80c11055 0x10b41f481af14a9 0x252c0a28e430602 0x6b407982c70532) (w 0x103408088f31166 0x1f0434c86bf0e12 0x1ef41b587b51262 0x1ce403a8aeb0932))) (q (q (w 0xb40e386230f7e 0x3041904087800a 0x26600280530117 0x133c0c986a30c29) (w 0x2640ee8087072e 0x14c0168043008e 0x1ef41b5856b0076 0x1d457583cf081a)) (q (w 0x1431187bf0e72 0x4b40098020805b 0x1ce43e086990e12 0xdac2b586d30f7e) (w 0x1420686230f7a 0x11d42d34013858e 0x4a010c7c10d32 0x1f0434c8299003e)))) (q (q (q (w 0xdac11487bf0e72 0x126400286230f7a 0x4c13d88a48027 0x1f0437087b70202) (w 0xdac2b587bf0e72 0x1420686230f7a 0xbec13d88e88027 0xb407a80210026)) (q (w 0x4040298aeb079e 0x1f0437087b700ea 0xdac2b587bf0e72 0x1420686230f7a) (w 0xa1c0728d568027 0x2cdc31d8a6f16fe 0x1f0435f840d0202 0x1431187bf0ee2))) (q (q (w 0x11c62588f2805b 0x2d8400280530076 0x1431187bf0e72 0x14142918d0a8077) (w 0x1ca427683d90862 0x8435586ed0eca 0x2bac1dd83e7079e 0x1264516822901ea)) (q (w 0x1ce43e086bf0f6e 0x1b4c03a87bf0ee2 0x188c3de836b0ad6 0x1b5a010c005081a) (w 0xb45ba84910a92 0x40401d802107d6 0x24c439c836b0ad6 0x1ed43df87bd0d32))))))) (q (q (q (q (q (q (w 0x103400986230f82 0x68c2904013800a 0x3946af81d28043 0x36ac01581ad0c52) (w 0xae49882c70962 0xb61f2848d16e9 0x1edc029831501e1 0x4e00280130c46)) (q (w 0x14240850301bd 0x2f9402d89f88077 0x19400a862b09b2 0xb1c0d5801f0532) (w 0x1a6438487b703e2 0x1ce43da89310f82 0xdac24c82290f7e 0x56002861f0f7a))) (q (q (w 0x187c3db81570065 0x1400980531016 0x166413782e88027 0x16e2bf88f2803f) (w 0x20aa032c00500a6 0xbec258832502da 0x1402986990c32 0x14c12f88e8810f)) (q (w 0x26e009800500ca 0x17f404382a11149 0x14c31187c10136 0x21e009800500ca) (w 0x188c3e086bf1b55 0x1ae42b0409b800a 0x29634c86bf0e12 0x222056cded0009)))) (q (q (q (w 0x2ac04b80118022 0x24dc05681c50fd2 0xe2418d809d07a6 0x384206867703da) (w 0x17f403a80a5114a 0x19404388490136 0x23b445c801311d6 0x1402986230f82)) (q (w 0x4c0588064810f 0x14c31187b70efe 0x156a032c005010e 0x35a424484930d2a) (w 0x1d0438d8416810f 0x29620d80898786 0xbca004c93b0011 0x22431a84930b66))) (q (q (w 0x24ec3e086e1014a 0x1d43de836b0f6e 0x188c3df8739005a 0xe3c6544089800a) (w 0x380c11840a58cee 0xbec4a5832506e6 0x2b60f580050c32 0x1403280c11211)) (q (w 0x2b425a846c8163 0x2c41088677010e 0xb429987f703d6 0x4c206804300ea) (w 0x24c43e086e10e12 0x188c3df87390f6a 0x3b432585270182 0x26c075804701ca))))) (q (q (q (q (w 0x2c6002806509a2 0x124c1d385110811 0xfac0168b750912 0x26c07580470162) (w 0x1a6400985270c96 0x1ce43da89310f82 0x19426886230f7e 0x12743f840b1800a)) (q (w 0x14cc3ec40b596f6 0x2de002840d1062 0x51c299802b0fc1 0x1864192816d00e2) (w 0x1a6435f87090f6a 0x1d420681010f82 0x188c3de836b016a 0x2c404d80eb016e))) (q (q (w 0x1403280130a86 0x2c5c68989008057 0x1431187c10dc2 0x21c044407180ea) (w 0x14cc3ed8087998a 0x7b401580710542 0x1ed449880b5016e 0x103408087bd06d6)) (q (w 0x1efc39c802d00ea 0x39407580ed0c46 0x19400280b10136 0x213a015c0130cee) (w 0xc6c0558273010e 0x242c41880ad1156 0x1ed449887c10e12 0xb403a840d0202)))) (q (q (q (w 0x3b431187bf0e72 0x1404d80e501d6 0x135a038c1f50cee 0x1f9404484b5120a) (w 0xc9409983431722 0x24c43db893b0c32 0x1408086230f6a 0x26c07280ed081a)) (q (w 0x206a043c1f50cee 0x42044c8331b92 0x14440448097126e 0xf4c22582730ab6) (w 0xc6c1c480ab013a 0xac0fa8071010e 0x4043da89310cee 0x1efc39c802d081a))) (q (q (w 0x3ac07680e10c46 0x1406080b10136 0x3402008c01300ca 0x7460485bf0caa) (w 0x2b8c1ac8a990d8a 0x272c1f585791262 0xd1c135401d800a 0x12d42df85c10caa)) (q (w 0x2a64362801d0bd6 0x24c43db893b06b2 0xfac2bc87bf0e72 0x1431187b51396) (w 0x4040168c590076 0x2c400883eb0af2 0x1dfc4e5873900ca 0x1edc3da87bf0d32)))))) (q (q (q (q (q (w 0x150c20686230f82 0x202a008c0050026 0x44002801d80a6 0xee409f87d68057) (w 0x2afc33b82d70c7e 0x1864192860d071e 0x206400280131022 0xee008802b0ba6)) (q (w 0x1f5c18d80ab04e5 0x150c4b4803b05ae 0x4c01585d31032 0xee00887fb000a) (w 0x112c43e88bf1175 0x7d404e89f507da 0x1b9c37583730cee 0x1ae41e582771a1a))) (q (q (w 0x4c30c8803064a 0x1b84384881303e2 0x1ed449887c10d32 0xec16b87d70c46) (w 0xac2e988191022 0x3da01dc011000a 0x440787e502ce 0xc6c055855b0a22)) (q (w 0x1b84409867703ea 0xdac3da89310f82 0x1f5c00986230f7a 0x1401d82fb05ae) (w 0x4401585d31032 0x14019802a8003 0x1dfc00080c90022 0x1400886230f6e)))) (q (q (q (w 0x4602988a48003 0x1052009c05311e5 0x2122015c59b0b3e 0x14c473403b80a6) (w 0x1c602988ec80cb 0x22ca043c0c111fd 0x16c4734089845e 0x25e24f80d280b7)) (q (w 0x23a204dc05300b5 0x14c00240ab80a6 0xbe255802e815b 0x10c00285cf0641) (w 0x12058c005015a 0xbc07c40b59456 0x81c04980811af2 0xffc0f08a730326))) (q (q (w 0x2044b188568103 0x21d43fb80b5008e 0x1430f87c10d7e 0x2de70489088127) (w 0x2dc4ab837f01f5 0x29842168c77043e 0x41638b6f0c52 0x1afc384891711a6)) (q (w 0x1ed449887c10d32 0x23cc30f87bd06d6 0x2f60588005015a 0x30d42f685170e7d) (w 0x140458a8a211aea 0x1f0435f88d30fee 0x1ef41b587bf0ee2 0x2b405888f30c3e))))) (q (q (q (q (w 0x339c05340c3800a 0x215c0ee8cc50a32 0x3b407280c30102 0xb7c05a80470126) (w 0x245c46980010086 0x1ed449887c10d7e 0x23cc30f87bf0ee2 0x22400280ad0162)) (q (w 0x20600280ad017a 0x25740f68c8d1071 0x20404386771116 0x1afc000804305be) (w 0x2b4479861f0f82 0x62040c0b1000a 0x48c6be81b702d6 0xccc095807b0146))) (q (q (w 0x24e0ec8387073e 0x2362051c52711d9 0x30402d40a786b6 0x215c0ee833c8163) (w 0x2b3c29440bd922e 0x146405e40c38ab2 0x32344f140bd8342 0x19dc445895d03da)) (q (w 0x1430f87c10d7e 0xd0c04940c991fe 0x20e448b88d30f86 0x1a1c68184d48127) (w 0x8c2f580690aee 0xb9c5d68243092a 0x99c00f81cf05d2 0x245c46980930416)))) (q (q (q (w 0x1ed449886990dc2 0x32e445987bd06d6 0x1afc43a87f7046e 0x1405a861f0f82) (w 0x8842e085a4803f 0x7e00288e5003e 0x74415e849f0165 0x1ec024402380de)) (q (w 0x4fc024cb71040e 0xc9c01187f7005e 0x1a3435086eb0142 0x3b448b88d30bb6) (w 0x3ac41c81d901ca 0x34a4484402390ae 0x2e8c22b85de80f7 0x4f42168b2f0e82))) (q (q (w 0x8c10582bb175a 0x1f0435389170be2 0x1ef41b587b51262 0x1a1c72180050c3e) (w 0x8e46980ed01ca 0xadc14e8097013d 0x17c401182210b82 0x176c350871306f2)) (q (w 0x20e42878a7300f6 0x4472801f01d6 0x1ef41b589cb11a6 0x1dc405e88571166) (w 0x1afc3da89310f7e 0x20465c861f0f82 0x32404c80050026 0x404c88e50026)))))))) (q (q (q (q (q (q (q (w 0x14c46b4013800a 0x8e029882a803f 0x19dc03dc1e30185 0xec00f805311ce) (w 0x24e0f680448103 0x3b404bc4531649 0x97c69b80f70012 0x1f9410881670b5a)) (q (w 0x1edc3bf87c10dc2 0x1431187bd06d6 0xb0c2f28a848013 0x1c400480aa8133) (w 0x27e0098001000a 0x3d4050c9751099 0x4c002861f0f6e 0x24e049882e8167))) (q (q (w 0x2d63ec81f50089 0x1f0435f8c8d0125 0x1430f87b701ea 0x236a049c0130166) (w 0x24c059c8df0012 0x13ea049c0130002 0x1a64370891516a6 0x24c43db877f0f82)) (q (w 0x14108861f0f6a 0x12601780488187 0x4fc31f82d90681 0x143c1c78a730092) (w 0x14154882e8193 0x234409b8122819b 0x32402c802f0092 0x213402e87ed0a1e)))) (q (q (q (w 0x1540df81d10093 0xaa430f87bf09a2 0x1400488f5019a 0x4c04f80930002) (w 0x15604f800518c6 0x2402a82af11e9 0x27c04980130002 0x1edc3bf802b000a)) (q (w 0x4c05980050c3e 0x1400e80098002 0x32fc19680968027 0x34dc0b3813901ee) (w 0x204c00087e50b5a 0x1f0437080090066 0x1ef41b587b70efe 0x203c00280130c3a))) (q (q (w 0x37ea000c00913c2 0x1c24000813b1bae 0xb8c01387b51262 0x1f0434c82c705ca) (w 0x14aa004c0050c3e 0x26540f381ef0a32 0x8d405540138002 0x21240608856803b)) (q (w 0x10a013c0ad000a 0x1f04056800510f2 0x266c02882c88067 0xddc6fc80030746) (w 0x7c44a583cb0a32 0x1b8438480010276 0x1ed449887c10d32 0xb1c00280ad0146))))) (q (q (q (q (w 0xc19088f28007 0x1f0438480ad16de 0xe16380050c3a 0xfe458a84bb015d) (w 0x18340b885c70a7e 0x10bc01982110032 0x1f0437080011212 0xfa44a540338a1e)) (q (w 0x1f0438480ad0146 0x1ef41b584990532 0x239405b80050c3a 0x1f0434c80470066) (w 0xe3c00280ad0c3a 0x2422001c003004e 0x18743e0800308de 0x2b400280890146))) (q (q (w 0xe00280ad0116 0x15643fb851100c1 0xdcc021809d00ae 0x28c4a583cb010a) (w 0x239433b80ad0112 0x1400081f3008a 0xcc4ba80268067 0xc341805b0162)) (q (w 0x1f0437087090002 0x2b430e87b51262 0x7c40d54003800a 0x12019c0010276) (w 0xcc002401d803a 0xb1c3848be48067 0x18743e086990d72 0x14600e8033000a)))) (q (q (q (w 0x18d436785051131 0x10b40dc84b70a2e 0x343c006800915a6 0x409d81f100a2) (w 0x1ed449887b71276 0xb1c5b786990d72 0x1430e87c10e12 0x1da004c01d0066)) (q (w 0x9e4545849f17f2 0x4ec15b8299043e 0x2dbc3de836b0002 0x18743e08709058e) (w 0xd3c1d6400d800a 0x24ec000813b03e2 0x1463df87710f6e 0x4e414a8b511b4d))) (q (q (w 0x24108800b1a6e 0xcc00a800d00a2 0x1dfc34c80010276 0xb1c5b787b71276) (w 0x1430e87c10e12 0x1edc3bf802b003a 0x22ea004c0050c3a 0x24c43708df9078a)) (q (w 0xddc1e586e70f6a 0x1a6435c87091296 0x2e002861d0f82 0x40f9804511b5) (w 0x2c28f83f4801b 0x2b4c006867707da 0x7c44a583cb06ee 0x1ef41b587090276)))))) (q (q (q (q (q (w 0x7cc3e086990d72 0x18743db80f5003a 0x2b400280090d06 0x196a005c0030002) (w 0x409d81f10d0e 0x3d400580a0801b 0x24341861d0f6e 0xc00080ad000a)) (q (w 0x2dec33b8ad48017 0x2434181f30016 0x18743de836b0002 0x22a40018005015a) (w 0xe0028003046a 0x2618b81ef00fd 0x2b447983210009 0x2ffc00c400b803a))) (q (q (w 0x31c517401594f6 0x239418b81e71232 0x13a00cc10305f6 0x1414592401d83ce) (w 0x4e43d7832d01ee 0x8443f281671a6e 0x6400e88db1446 0x1a6437080030002)) (q (w 0x3043de836b0f82 0x18743db877f0056 0x242200cc0050016 0x7658a87f703b6) (w 0x1cc2d9822d048d 0x1fb458d8c351b22 0x1ce4370800305f6 0xac3de836b0f7e)))) (q (q (q (w 0x1f0434c80990efe 0x2c30e87b71276 0xd0c195402b800a 0x7401587e517ae) (w 0x1b8400183170026 0xdac3df87710f82 0x14005861d0f7a 0x405686830932)) (q (w 0x179c28b86128027 0x3164518856f0c72 0x1b8410885ad02ce 0x1edc3bf87c10d32) (w 0x1ef41b587b51262 0x1264002800b0c3a 0x6400480128057 0x1a0c06080030206))) (q (q (w 0x140058001015a 0x47c03e80828013 0x2652009c317018e 0x191c00981bf0e1a) (w 0x20a441780c304ba 0x1efc3b887b70006 0x2c00086830c3a 0x2400280ad008e)) (q (w 0x64015882e8033 0x43418009008e 0x2004c005015a 0x2600480030036) (w 0x2b40048119008d 0x26002861d0f6e 0x4c0ef81ef0769 0x2c060800311ca))))) (q (q (q (q (w 0x4e00080ad000a 0x14640b280910311 0x135c361869f0a92 0x10e43088389031e) (w 0x16cc3188633056e 0x130460480ef01ce 0x1445c883d10d9e 0x14241ea85f9071a)) (q (w 0x4ec0f88013069e 0x24ec3e086c70006 0x1dc43da89310f6e 0x24060861d0f7e) (w 0x2c00080ad0d06 0x36940064013800a 0xf442d98cb1056e 0x3bc073849900a2))) (q (q (w 0x1f04370801c801b 0x1400580c10c3a 0xb1459340198026 0x70c0c082e5004e) (w 0x1a646858c3102fe 0x18743df87710f82 0xc5c05686830012 0x1400980010006)) (q (w 0x54411987808037 0x9c08e88c105da 0x1e400d85110a32 0x640f784df022e) (w 0x1400580c105f6 0xc18b80ad0d06 0x2e4400640198002 0xd3c28483d50bf2)))) (q (q (q (w 0x434180130032 0x24ec3e086e1015a 0xdac3df87710f6e 0x2c060861d0f7a) (w 0xa002c009000a 0x600080050292 0xaec389841f0d09 0x21c05e83bd06f6)) (q (w 0xb341b986670cee 0xc0c2de85c10a22 0x33e45018bf90602 0x245c469822b044a) (w 0x1c2401882b31166 0x24c43e086e10d7e 0x188c3df87710f6a 0x52001c0011032))) (q (q (w 0x18e2002c001034a 0xd82004c5df056e 0x2a425480b9002e 0x143c002802f0a7e) (w 0x41c7810f03d2 0x88c457839c8017 0x146416d842d09b6 0x1474657400d9262)) (q (w 0x136c1bb82010a3e 0xdc06884130d8a 0x22009c93105f6 0x5e2d9850b13f6) (w 0xc0c17f821f0e1d 0xdd41bb86ec8033 0xdc21c86f10032 0x140c025401b85f6))))))) (q (q (q (q (q (q (w 0x5c00d401d896a 0x4e114801307ca 0x92c15d85b517a9 0x1234374801b0f2a) (w 0xdc00e80130926 0x28da009c93b05f6 0x2cd460280e30e3a 0x142406584cd01d2)) (q (w 0xbec01b8641039a 0x24ec3e086bf0e12 0x1dc43da89310f6e 0x5e000861b0f7e) (w 0x16fc29080631bdd 0x2a643628655096a 0x2ae457183590af2 0x1afc17d803707d6))) (q (q (w 0x24c43db893b0f82 0x1efc39c87b51396 0x18ac5c640278c36 0x1a1c25b8bf91566) (w 0xae17d80370e4a 0x258c5bf89b31399 0xbec01b81c70a32 0x401a402f8002)) (q (w 0x74c01586cc8067 0x50c0a284f900d2 0x2fe415883030066 0xdc11282611406) (w 0xce4e5893105f6 0x24344ce850b0da9 0xfbc0e08cc5161e 0x264450b83bc806b)))) (q (q (q (w 0x17042f282cd006a 0xc2c5fc83030602 0xdc112869d19f2 0x1f0435f870905f6) (w 0x1ed449887b71276 0x2a2457540358c36 0x3843df873900ea 0x186c3e086bf1b56)) (q (w 0x6613280188097 0x13e000867704a1 0x50a01cc0010071 0x32c5878b7f054e) (w 0x122a028c1cd0856 0x41440540558002 0x417a40578002 0x176000824e80b3))) (q (q (w 0xd7a030c0010565 0x417b40638002 0x1ce000810e80d3 0x44203bc00101f9) (w 0x416940798002 0x1fe00082d480fb 0x49a041c00104e9 0x429c40858002)) (q (w 0x24600085508117 0x15ca049c0010acd 0x42c540978002 0x276000858c8133) (w 0x1a04fc0010b21 0x401240078002 0x2860008454804b 0x1712054c0010b85))))) (q (q (q (q (w 0x438540ad8002 0x2ce0008606815f 0x13ca05bc0010c15 0x451b40b98002) (w 0x30e000811a817b 0x17a018c0010061 0x4026405f8002 0x31e00081a4809b)) (q (w 0xe62064c001095d 0x418940cd8002 0x3460008582819f 0x18b2069c0010cad) (w 0x436540d58002 0x376000847881af 0x5e206fc0010215 0xab442b40018002))) (q (q (w 0x39e71488f081cb 0x2392074c3631235 0xadc37540a7814e 0x19447e40eb8576) (w 0x3b6406828500cb 0x28605980a1040d 0x1de03b8079040d 0x22c203cc0910435)) (q (w 0xc448d40898112 0x241c19a89088063 0x8345a982708123 0xaa059c6e70e82) (w 0xc2015cb7f1366 0x2c626885430162 0x1fe2077c0390ff5 0xe440940f18072)))) (q (q (q (w 0x1a413f821a81e7 0x1a6039819f01be 0x16204cc0990c02 0xe440b407980f2) (w 0x2c406c80e881bf 0x180402a40b18a86 0x134078405580d2 0x31c0f6805481b3)) (q (w 0x2f607180bc80ab 0x1b245b5828d18b5 0x1b545f240e98b5a 0x66a07acbdf0ca2) (w 0x3de07080a9030a 0x116a02dc0b100b5 0x16cc285808f092e 0x3c6398c60811f))) (q (q (w 0x23c21c846916fa 0xa5c347872907ae 0x1e3407080e3003a 0x21343db89c900ce) (w 0x72c30f8b35195a 0x236c41787ed00f6 0xdc48180d71152 0x13d43e8400f8cee)) (q (w 0x18cc0b0851d14fe 0x3dc656401d896a 0x187c3db8045037e 0x9b42f48be480cf) (w 0x23e2d68a53167e 0x72058c3490c49 0x12dc0ae401d8a06 0xdcc00c818a81ef)))))) (q (q (q (q (q (w 0x24ac470803c8033 0x245c42b81dd0a32 0x4a400a403d8276 0x2cc6e88686802b) (w 0xdd41f285e30bce 0x307c26d8ae51bf2 0xb6c28c821f085a 0x6b43db893b0efe)) (q (w 0x1f0438487b51262 0x7346f640b38c3e 0x1dc03c40f99072 0x172400a4079954a) (w 0x17460d40158b8e 0x22c4073890e80bb 0x241a02ec40d00ba 0x9403240ab8156))) (q (q (w 0xe400587d6804b 0x3cc074800d01de 0x25c43da89cb0efe 0xdac19787b71276) (w 0x16b4076861b0f7a 0x14c02b80c10186 0x3c406f80dd01ae 0xadc31a80ae801b)) (q (w 0x2f5c53f86510576 0x3cc00684950a0a 0x24ec06080c30b5a 0x186c3de836b0f6e) (w 0x14c02b80d701da 0x142407a400d81be 0x24ec3e087090816 0x1962d6861b0f6e)))) (q (q (q (w 0x32057c0391011 0x3cc06b80dd00ca 0x14c02b80c10186 0x3605780ed01be) (w 0x19441048343012d 0x3406c850915b2 0x24ec06080c30b5a 0x35c076861b0f6e)) (q (w 0x3606f805300ae 0x3c467180c70131 0xdac2d6840d065e 0x2cc077861b0f7a) (w 0x3cc06b80c10186 0x37c029805701da 0x22032c00d03e2 0x19428480b107a2))) (q (q (w 0x30406185ad1b1e 0x1ed44e587b71276 0x1ef41b587bf0ee2 0x14c02b80d70c36) (w 0x3b4006849901be 0xf442f084608013 0x142405883ad14fe 0xadc00480dd01b2)) (q (w 0x25c4006849917ae 0x1dfc49d877106d6 0x186c3db87bf0f7a 0x16b407981f101da) (w 0x14c02b80c10186 0x175a004c0d701be 0x3ac22f873d0866 0x362d682b7057a))))) (q (q (q (q (w 0x6c10683510119 0x1f5c6b085df092e 0x25a40fa801d1622 0x1540788039008a) (w 0x30c2d680f3015e 0x1c243db85430182 0x18743de836b0f82 0x37c02980570012)) (q (w 0x154078401b81ae 0x1ac06987d680cb 0x19dc1c7860d05ae 0x3bc29a80391022) (w 0x6c6c780650026 0x150c06080c301e6 0x272c3e087090f6e 0xdac3df87390f6a))) (q (q (w 0x15c004861d0f7a 0x6e06b80df00a6 0x19606783430211 0x22c05b81e300f1) (w 0x35c0328045015a 0x1f5a032c0dd00fa 0xe416b80ad009e 0x1a6400d8065015e)) (q (w 0x2430e87c10f6e 0x14c02b80c10186 0x2c01e400981be 0x10b401b813b1072) (w 0x2f200dc4d10012 0x133458780cb16fe 0x28943fb801b039a 0x1efc35f89310ee2)))) (q (q (q (w 0x186c47287c10f6a 0xdc05180c1010e 0x6e004802509a2 0x6c01cc09f1235) (w 0xf601280088037 0xc404180b70141 0x6e00d807d00c2 0x28944178b4d0091)) (q (w 0x240c47a820f00a2 0x1f0435f80370276 0x134430d87bf0ee2 0xdb2024c009004a) (w 0x2f5c6b0841f092a 0xcb442240578b5a 0x8ec0a28407090a 0xadc1de8223047e))) (q (q (w 0x1c2404780570576 0xdac3db877f0dc2 0xbc21685ad0f7a 0x1ed449887c10d7e) (w 0x2c42840578c36 0xbc02b88330fe2 0x1f0435f813b144a 0x134430d87b51262)) (q (w 0x12dc3d5402f8012 0x8342b480d108be 0x1d246b0808f043e 0xda41588447028a) (w 0x1c243da806f057a 0x1dfc3e086e10d7e 0x186c3de836b0f6e 0x16dc1a940658b5a))))))))) (q (q (q (q (q (q (w 0x1e62d68d610bbe 0x1fc00087cd0189 0x67c03480950bf6 0x1fac00581e90332) (w 0x31c47b860d00ca 0x23e4416803300e6 0x1afc384813b005e 0x186c3da87c10dc2)) (q (w 0x124004802509a2 0x1bc01440018036 0xac51480788053 0x1afc38481c1003a) (w 0x1ed4498877f0f82 0x24ec05887bd06d6 0xa42d6861b0f6e 0x6e44578586803b))) (q (q (w 0x1dfc15d82b7001a 0x1ef41b587b71276 0x1c8c5a3400d8b5a 0x177c20f85b70942) (w 0x74047800d1ac2 0xd405888f90052 0x1242d68001002e 0x1b8435f8709006e)) (q (w 0x1edc49d877f0f82 0x6c30d87bd06d6 0x15a000c009004a 0x236c46f88d900a2) (w 0x1f0435f80370002 0x6c30d87bf0ee2 0x1f82000c009004a 0x289442088230016)))) (q (q (q (w 0x229c451820f00a2 0x1afc3b88001115a 0x4ec30d87c10f7e 0x9426880370036) (w 0xdb469b40018012 0x8f43bf836b1ac2 0x28143a98755047e 0x1c16784b71bf2)) (q (w 0x51c5bf89b30286 0x5641ce40078b5a 0x384c3ba892b0446 0x1ad435f893105b6) (w 0x146421b80bb000e 0xcba003c5ad038e 0x215200bca25168a 0xdc41b80070016))) (q (q (w 0x4ec471891309a2 0x241c2d680170fea 0x305a003c0091162 0x142428c8c870bc6) (w 0x2cbc1208bd68017 0x1dbc3478ad906d6 0x50c02880e30ed6 0x14240a38b7f1366)) (q (w 0xae2d681cd0176 0x1ad449d893501e9 0x1424005802b0d6e 0x241c45885ad000e) (w 0x9400088fd1226 0x600d8009006e 0x162003c04d105d 0x2dc03b80a10662))))) (q (q (q (q (w 0xae03e800b80c2 0x30140284007800e 0x319c00480070a12 0x1edc49d87c10d7e) (w 0x190430d87bf0ee2 0xbc00588f4805f 0x1f400d861b0f6e 0x243a005c03d0002)) (q (w 0x142404280b905de 0x2dc41b809300ee 0x241c030804d0116 0x403e800b11fa) (w 0x542c440018036 0x140407080c907c6 0x3e40df81cd03ba 0x37b40a28a2d0f66))) (q (q (w 0x22cc04880870cc2 0x10342cb80750276 0x1c2401280c109a2 0x1ed449887c10d7e) (w 0x431187bf0e72 0x12c004400b8012 0x34f401088448037 0xcb40cd83c102fa)) (q (w 0x6b40a28b3501c2 0x23e445385ad01b6 0xb4005801b11ea 0x1dfc49d89310e72) (w 0x1ed43df87090d7e 0x1d431187c10f6e 0x240008025006e 0x12ec2c281368017)))) (q (q (q (w 0x1400a8d550952 0x338c03980c717fe 0x5d400b88370fea 0x21541c780390b5a) (w 0x126448782030c1a 0x244c48388b101ce 0x134404e800b11fa 0x2409d8037004a)) (q (w 0x16000840d0b2e 0xf406080610061 0xca4003400b800a 0x2c3b887b7000a) (w 0x2400086230f7e 0x5401588f4802b 0x1431187b70016 0xd0c0e684588017))) (q (q (w 0x2dc05088370072 0x23f44838061009a 0x4002807d0016 0x34c03540018012) (w 0x21a407280190a6a 0x1d40d68dab1bde 0x1fdc0fa8045014e 0x1afc498860d0052)) (q (w 0x1ed402180470e12 0xc02a86770f82 0x30429386210112 0x2409d809b09a2) (w 0xe01b80010a86 0x2e7c10680e30c5d 0xaf422380bf0562 0x20402281f50fd2)))))) (q (q (q (q (q (w 0x150c0048053003e 0x15401180710156 0x122413940058002 0xec05285bd0bae) (w 0x2c400280751bde 0x1afc370893b06d6 0x186c3e087b70f7a 0x4402a85ad0046)) (q (w 0xdc00080090156 0x7d400740058006 0x446d8055008a 0x2d2005c0050006) (w 0x20cc414803300ca 0x42a180551046 0x1b8435f87090f6a 0xc004861b0f82))) (q (q (w 0x72007c00b000a 0xa43f087db0fe2 0x150c022807b03ea 0x1d22008c677006e) (w 0x211c00680a50b7a 0x237c4518035003a 0x16b400780b10022 0xdc00085430016)) (q (w 0x1ef41b587b71276 0x1400180090c36 0x3602a882e8017 0x21141e081a306b9) (w 0x6b46d58b35065a 0x36c02a88231066 0x42a1800d0b5a 0x1f0435f8709006e)))) (q (q (q (w 0x24c43db893b0efe 0x2c01680750f6a 0x2430d87bf0e72 0x1fb2006c0050006) (w 0x69c306806b00be 0x24040f18535071e 0x22a4013884d0cee 0x40068def0a86)) (q (w 0xc30d87c10d7e 0x24002800b00ea 0x36ac5e88b34800b 0x3400285ad00ea) (w 0x1edc35f893b0016 0x24001861b0f82 0x150c030805a8007 0x13c01487ec800b))) (q (q (w 0xa43f3400b80c2 0x1c005804f00ce 0x1430d87b700c2 0xc000800900a6) (w 0x13c0d387e8801b 0x26c030800700a6 0x1afc3db80030a86 0x400686230f82)) (q (w 0x1c3db400f8012 0xc26880050c46 0x2a2003c00f0002 0x1dc59a814502fe) (w 0x1c030800b016e 0x1afc00784d1000a 0x3403a86230f82 0xe00080090006))))) (q (q (q (w 0x35404e803f0409 0x16296860f0972 0x63412680f70d0d 0x111c1588b9f041a) (w 0x1ad435d89350dba 0x2dc15e80bf1162 0x38403b87f50082 0x11429881f512ca)) (q (w 0x233c48389130a86 0x144788055106e 0xc004813b0002 0x1cdc1b58012800f) (w 0x1adc35a86bb126a 0x2e47d80751bde 0xad424e8b6d034d 0x18c02f83b70fea))) (q (q (w 0x2941c7806b0b7a 0x2c4b288550a6a 0x150c458805d0c1a 0x241c2d686771226) (w 0x238c02a883700da 0x400288f1000e 0x1600480030276 0x87415e81cb17a5)) (q (w 0x1840278ae70fea 0x238c03a800500fa 0xc02a8837000e 0x6680090002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h11 h20 h28 h42 h44 h52 h56 h58 h59 h63 h64 h96 h106 h108 h110 h114 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z862 65) 85),Z1808,(R u121 Z2944 121)⟩,⟨⟨Z180,Z4012,Z180,Z180⟩,(R u85 Z1109 85),(R u101 Z1997 101),Z3317⟩,⟨⟨Z497,(R Z4141 u114 114),Z497,Z497⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2333,Z3572⟩,⟨Z687,(R u96 Z1582 96),Z2626,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z943 20),Z1850,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z326 u5 5),Z4052,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1157 85),Z2033,Z3384⟩,⟨Z547,Z1436,(R Z2406 u63 63),Z3632⟩,⟨Z724,(R u96 Z1636 96),(R u37 (R u21 Z2720 21) 37),Z3828⟩⟩,⟨⟨⟨Z88,Z3965,Z88,Z88⟩,(R u20 Z1001 20),(R u101 Z1892 101),Z3158⟩,⟨⟨Z402,(R Z4087 u114 114),Z402,Z402⟩,(R u96 Z1222 96),(R u121 Z2106 121),Z3447⟩,⟨(R (R Z587 u11 11) u44 44),Z1496,Z2430,Z3665⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),(R u56 Z2813 56),Z3864⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3990,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1073 85),(R u101 Z1935 101),(R u127 Z3258 127)⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1305,(R Z2217 u108 108),Z3515⟩,⟨Z622,(R u96 Z1538 96),Z2488,Z3745⟩,⟨(R u96 Z811 96),(R Z1761 u114 114),(R u57 Z2923 57),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1815,(R u121 Z3028 121)⟩,⟨⟨(R Z191 u84 84),Z4036,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1129,Z2011,Z3322⟩,⟨⟨(R u106 Z501 106),(R Z4146 u114 114),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1390,Z2345,Z3579⟩,⟨Z695,(R u127 (R u96 Z1586 96) 127),Z2643,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,(R Z1868 u108 108),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z335,(R Z4057 u114 114),Z335,Z335⟩,(R u85 Z1167 85),Z2048,Z3401⟩,⟨Z554,(R u21 Z1449 21),Z2412,Z3641⟩,⟨Z753,(R u96 Z1644 96),(R u101 (R u85 Z2746 85) 101),Z3832⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3971,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,(R u57 Z1242 57),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3467⟩,⟨(R (R Z591 u28 28) u44 44),Z1510,Z2444,Z3674⟩,⟨Z786,(R u101 (R u65 Z1698 65) 101),(R u127 Z2850 127),Z3874⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3997,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1078 21),Z1958,(R u127 Z3262 127)⟩,⟨⟨Z470,(R Z4125 u114 114),Z470,Z470⟩,(R (R Z1314 u28 28) u58 58),(R Z2221 u108 108),Z3522⟩,⟨Z647,(R u96 Z1542 96),Z2551,Z3758⟩,⟨(R u96 Z817 96),Z1772,(R u57 Z2927 57),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z898 20),Z1825,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R Z270 u5 5),Z4041,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1140 21),Z2022,Z3328⟩,⟨⟨(R u106 Z505 106),Z4152,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u96 Z1421 96),Z2382,Z3604⟩,⟨Z705,(R u127 Z1592 127),Z2681,Z3791⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3954,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,(R u37 Z1875 37),Z3105⟩,⟨⟨Z353,Z4062,Z353,Z353⟩,(R u85 Z1171 85),(R Z2058 u120 120),Z3417⟩,⟨Z558,(R u21 Z1462 21),(R u127 Z2416 127),Z3652⟩,⟨Z762,(R u96 Z1653 96),(R u56 Z2766 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1053 21),(R u37 Z1908 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4098,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1254 57),Z2170,Z3500⟩,⟨Z612,Z1520,(R Z2459 u64 64),Z3716⟩,⟨Z795,Z1724,(R u56 Z2863 56),Z3878⟩⟩,⟨⟨⟨Z159,(R Z4001 u114 114),Z159,Z159⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R Z481 u42 42),Z4130,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1336 u122 122),(R u37 Z2281 37),Z3540⟩,⟨(R Z665 u69 69),Z1551,(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z821,Z1783,(R u121 Z2936 121),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3938,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,(R (R Z1843 u44 44) u52 52),Z3052⟩,⟨⟨Z291,Z4045,Z291,Z291⟩,(R u21 Z1144 21),(R u56 Z2028 56),Z3339⟩,⟨⟨Z542,Z4159,Z542,Z542⟩,(R u96 Z1427 96),Z2389,Z3611⟩,⟨(R Z720 u110 110),(R u127 Z1599 127),Z2700,Z3824⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z985 u84 84),(R u37 (R Z1888 u5 5) 37),(R u121 Z3137 121)⟩,⟨⟨Z392,Z4083,Z392,Z392⟩,(R u56 Z1192 56),(R u121 (R u106 Z2093 106) 121),Z3434⟩,⟨Z564,(R u85 Z1482 85),(R u127 Z2424 127),Z3658⟩,⟨Z773,(R u96 Z1657 96),Z2771,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R u37 Z1915 37),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1274 121),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3509⟩,⟨(R Z617 u108 108),(R u96 Z1529 96),(R (R Z2484 u108 108) u110 110),Z3724⟩,⟨(R u96 Z806 96),(R Z1737 u42 42),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3896⟩⟩,⟨⟨⟨Z172,Z4006,Z172,Z172⟩,(R u85 Z1104 85),(R u101 Z1986 101),Z3302⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R Z1340 u122 122),(R u101 Z2320 101),Z3566⟩,⟨(R Z670 u69 69),(R (R Z1576 u32 32) u63 63),(R (R Z2615 u52 52) u59 59),Z3769⟩,⟨(R u21 (R u1 Z836 1) 21),Z1797,(R u121 Z2940 121),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3924,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z868 65) 85),Z1811,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z182,Z4013,Z182,Z182⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z3318⟩,⟨⟨(R u106 Z498 106),(R Z4142 u114 114),(R u106 Z498 106),(R u106 Z498 106)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2339,Z3574⟩,⟨Z688,(R u127 (R u96 Z1583 96) 127),Z2639,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z944 20),Z1854,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z331,Z4053,Z331,Z331⟩,(R u85 Z1158 85),Z2042,Z3395⟩,⟨Z548,(R u96 Z1439 96),(R Z2408 u63 63),Z3633⟩,⟨Z734,(R u96 Z1637 96),(R u101 (R u85 Z2736 85) 101),Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3967,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1895 101),Z3167⟩,⟨⟨Z403,(R Z4088 u114 114),Z403,Z403⟩,(R (R Z1231 u84 84) u120 120),(R u121 Z2109 121),Z3449⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z1500,Z2435,Z3666⟩,⟨Z781,(R u37 (R u1 Z1677 1) 37),(R u56 Z2816 56),Z3866⟩⟩,⟨⟨⟨Z150,Z3991,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1937 101),(R u127 Z3259 127)⟩,⟨⟨Z460,Z4111,Z460,Z460⟩,(R (R Z1310 u28 28) u58 58),(R Z2218 u108 108),Z3517⟩,⟨(R Z642 u5 5),(R u96 Z1539 96),(R u57 Z2490 57),Z3746⟩,⟨(R u96 Z813 96),Z1765,(R u57 Z2924 57),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z894 20),Z1817,(R u121 Z3029 121)⟩,⟨⟨Z247,Z4037,Z247,Z247⟩,(R u21 Z1130 21),Z2016,Z3323⟩,⟨⟨Z502,Z4148,Z502,Z502⟩,Z1391,Z2349,Z3598⟩,⟨Z700,(R u96 Z1587 96),Z2644,Z3786⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R Z1869 u108 108),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z343,Z4058,Z343,Z343⟩,(R u85 Z1168 85),Z2050,Z3408⟩,⟨Z555,(R u21 Z1452 21),Z2413,Z3644⟩,⟨Z755,(R u96 Z1645 96),Z2753,Z3833⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),Z1905,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3470⟩,⟨Z594,Z1517,Z2450,Z3689⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R u127 Z2852 127),Z3875⟩⟩,⟨⟨⟨Z156,Z3998,Z156,Z156⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u127 Z3263 127)⟩,⟨⟨Z471,Z4126,Z471,Z471⟩,Z1317,Z2222,Z3524⟩,⟨Z648,Z1543,Z2560,Z3759⟩,⟨Z818,Z1773,(R u57 Z2928 57),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3934,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z899 20),(R (R Z1839 u44 44) u52 52),(R u121 Z3039 121)⟩,⟨⟨Z284,(R Z4042 u114 114),Z284,Z284⟩,(R u21 Z1141 21),(R u56 Z2023 56),Z3331⟩,⟨⟨Z506,Z4156,Z506,Z506⟩,Z1423,Z2383,Z3608⟩,⟨Z714,(R u127 Z1595 127),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3955,(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,(R u37 Z1876 37),(R u57 Z3111 57)⟩,⟨⟨Z378,Z4063,Z378,Z378⟩,Z1180,Z2064,Z3420⟩,⟨Z559,(R u85 Z1475 85),Z2417,Z3653⟩,⟨Z763,(R u96 Z1654 96),(R u56 Z2767 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1265 121),Z2181,Z3501⟩,⟨(R Z614 u108 108),(R Z1521 u32 32),(R (R Z2460 u44 44) u64 64),Z3718⟩,⟨(R Z801 u32 32),Z1728,(R u56 Z2869 56),Z3879⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4002 u114 114),(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R u127 Z3296 127)⟩,⟨⟨(R Z484 u42 42),Z4131,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1337 u122 122),(R u37 Z2291 37),Z3543⟩,⟨(R Z666 u69 69),Z1553,(R (R Z2567 u52 52) u58 58),Z3763⟩,⟨(R u96 Z822 96),Z1785,(R u121 Z2937 121),Z3913⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z932 u84 84) u114 114),(R (R Z1844 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z293,Z4047,Z293,Z293⟩,(R u21 Z1145 21),Z2029,Z3341⟩,⟨⟨Z543,Z4165,Z543,Z543⟩,Z1430,Z2391,Z3612⟩,⟨(R Z721 u110 110),(R u96 Z1633 96),(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3961,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z990 20),(R u101 Z1889 101),(R u121 Z3138 121)⟩,⟨⟨Z395,Z4084,Z395,Z395⟩,(R u56 (R u20 Z1195 20) 56),(R u121 (R u106 Z2096 106) 121),Z3436⟩,⟨Z565,(R u85 Z1487 85),(R u127 Z2425 127),Z3660⟩,⟨Z774,(R u96 Z1658 96),(R (R Z2802 u114 114) u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),Z1931,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u65 Z449 65),(R Z4106 u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1277 121),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3510⟩,⟨Z618,(R u96 Z1530 96),(R Z2485 u110 110),Z3735⟩,⟨Z807,(R u106 Z1749 106),(R u56 (R Z2882 u52 52) 56),Z3897⟩⟩,⟨⟨⟨Z174,Z4007,Z174,Z174⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u96 Z3303 96)⟩,⟨⟨(R u106 Z492 106),Z4136,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1341,(R u101 Z2322 101),Z3568⟩,⟨Z671,(R (R Z1577 u32 32) u63 63),(R (R Z2616 u52 52) u59 59),Z3773⟩,⟨(R u21 (R u1 Z842 1) 21),Z1799,(R u121 Z2941 121),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 (R u65 Z873 65) 85),Z1813,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z185,Z4014,Z185,Z185⟩,(R u85 Z1112 85),(R u101 Z2000 101),Z3319⟩,⟨⟨Z499,(R Z4143 u114 114),Z499,Z499⟩,Z1388,Z2343,Z3577⟩,⟨Z690,(R u96 Z1584 96),Z2641,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3947,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z945 20),(R Z1865 u108 108),Z3087⟩,⟨⟨Z333,Z4055,Z333,Z333⟩,(R u85 Z1159 85),Z2044,Z3397⟩,⟨Z550,(R Z1444 u84 84),Z2409,Z3635⟩,⟨Z740,(R u96 Z1638 96),(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3968,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1896 101),Z3168⟩,⟨⟨Z404,Z4089,Z404,Z404⟩,Z1235,(R u106 Z2152 106),Z3454⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z1506,Z2437,Z3668⟩,⟨Z782,(R u37 (R u1 Z1678 1) 37),(R Z2832 u63 63),Z3868⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3992,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1076,(R u101 Z1938 101),(R u127 Z3260 127)⟩,⟨⟨Z462,Z4112,Z462,Z462⟩,(R (R Z1311 u28 28) u58 58),(R Z2219 u108 108),Z3519⟩,⟨(R Z644 u5 5),(R u96 Z1540 96),Z2511,Z3752⟩,⟨Z814,Z1770,(R u57 Z2925 57),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z896 20),Z1818,(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z261,Z4038,Z261,Z261⟩,(R u21 Z1131 21),(R u56 Z2017 56),Z3325⟩,⟨⟨(R u106 Z503 106),Z4149,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1392,(R Z2351 u42 42),Z3601⟩,⟨Z702,(R u127 (R u96 Z1588 96) 127),Z2645,Z3787⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3952,(R u65 Z62 65),(R u65 Z62 65)⟩,Z962,(R Z1870 u108 108),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z349 u69 69),Z4059,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2052,Z3412⟩,⟨Z556,(R u21 Z1456 21),(R u127 Z2414 127),Z3645⟩,⟨Z757,(R u96 Z1647 96),(R u56 Z2764 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3973 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z429 u11 11),Z4094,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u57 Z1248 57),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3471⟩,⟨Z597,Z1518,(R (R Z2456 u44 44) u64 64),Z3690⟩,⟨Z790,(R u101 (R u65 Z1704 65) 101),(R Z2855 u120 120),Z3876⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3999,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u127 Z3291 127)⟩,⟨⟨Z473,Z4127,Z473,Z473⟩,Z1322,Z2276,Z3525⟩,⟨Z651,Z1544,(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨(R u96 Z819 96),Z1774,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3910 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,Z901,(R Z1841 u52 52),(R u121 Z3040 121)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u21 Z1142 21),(R u56 Z2025 56),Z3335⟩,⟨⟨Z539,Z4157,Z539,Z539⟩,Z1424,Z2386,Z3609⟩,⟨Z718,(R u127 Z1597 127),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3956,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z983 u84 84),(R u37 Z1879 37),(R u57 Z3112 57)⟩,⟨⟨Z379,Z4079,Z379,Z379⟩,Z1182,(R u57 Z2076 57),Z3432⟩,⟨Z560,(R u85 Z1478 85),(R u127 Z2418 127),Z3654⟩,⟨Z768,(R u96 Z1655 96),(R u56 Z2768 56),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1268 121),(R (R Z2191 u44 44) u59 59),Z3506⟩,⟨(R Z615 u108 108),(R Z1524 u32 32),(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨Z804,(R Z1734 u42 42),(R u56 Z2875 56),Z3881⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4003,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1102,(R u37 Z1972 37),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨Z486,(R Z4133 u114 114),Z486,Z486⟩,(R Z1338 u122 122),Z2299,Z3563⟩,⟨(R Z668 u69 69),Z1565,Z2594,Z3764⟩,⟨(R u96 Z823 96),Z1788,(R u121 Z2938 121),Z3915⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z936,Z1847,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1154,(R u56 Z2030 56),Z3351⟩,⟨Z544,(R u96 Z1432 96),Z2395,Z3613⟩,⟨(R Z722 u110 110),(R u96 Z1634 96),(R u37 (R u21 Z2716 21) 37),Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3962,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z992 20),(R u101 Z1890 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u56 (R u20 Z1201 20) 56),(R u121 (R u106 Z2100 106) 121),Z3437⟩,⟨Z576,(R u85 Z1490 85),(R u127 Z2427 127),Z3661⟩,⟨Z775,Z1659,Z2806,Z3862⟩⟩,⟨⟨⟨Z139,Z3985,Z139,Z139⟩,(R u85 Z1068 85),(R u101 Z1932 101),(R u127 Z3240 127)⟩,⟨⟨(R u65 Z450 65),Z4107,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1282,(R (R Z2196 u11 11) u59 59),Z3512⟩,⟨Z619,Z1532,(R Z2486 u108 108),Z3739⟩,⟨Z808,(R u106 Z1753 106),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3899⟩⟩,⟨⟨⟨Z176,Z4008,Z176,Z176⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u96 Z3306 96)⟩,⟨⟨(R u106 Z495 106),Z4138,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1363 u28 28) u59 59),(R Z2325 u110 110),Z3569⟩,⟨Z683,(R (R Z1578 u32 32) u63 63),(R (R Z2618 u52 52) u59 59),Z3775⟩,⟨(R u21 (R u1 Z847 1) 21),Z1800,(R u121 Z2942 121),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3927,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z875 65) 85),Z1814,(R u121 Z3027 121)⟩,⟨⟨(R Z190 u84 84),Z4034,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1128,Z2009,Z3321⟩,⟨⟨(R u106 Z500 106),(R Z4145 u114 114),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1389,Z2344,Z3578⟩,⟨Z694,(R u96 Z1585 96),Z2642,Z3783⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z946 20),(R Z1866 u108 108),Z3096⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,(R u85 Z1166 85),Z2046,Z3399⟩,⟨Z551,Z1447,(R u127 Z2411 127),Z3639⟩,⟨(R Z747 u11 11),(R u96 Z1641 96),(R u101 (R u85 Z2745 85) 101),Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3969,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1901 101),Z3178⟩,⟨⟨Z405,Z4090,Z405,Z405⟩,(R u57 Z1239 57),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3458⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1507,Z2439,Z3670⟩,⟨Z784,(R u101 (R u65 Z1692 65) 101),(R u127 Z2849 127),Z3873⟩⟩,⟨⟨⟨Z152,Z3994,Z152,Z152⟩,(R u21 Z1077 21),(R u101 Z1941 101),(R u127 Z3261 127)⟩,⟨⟨Z465,Z4124,Z465,Z465⟩,(R (R Z1312 u28 28) u58 58),(R Z2220 u108 108),Z3521⟩,⟨Z645,(R u96 Z1541 96),(R Z2537 u114 114),Z3756⟩,⟨(R u96 Z815 96),Z1771,(R u57 Z2926 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3932 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z897 20),Z1822,(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z262,Z4040,Z262,Z262⟩,(R u21 Z1133 21),(R u56 Z2019 56),Z3327⟩,⟨⟨(R u106 Z504 106),Z4151,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1393,(R Z2354 u42 42),Z3602⟩,⟨Z703,(R u127 (R u96 Z1589 96) 127),Z2646,Z3789⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3953 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,(R u37 Z1873 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z352 u69 69),Z4060,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),Z2055,Z3415⟩,⟨Z557,(R u21 Z1458 21),Z2415,Z3651⟩,⟨Z761,(R u96 Z1650 96),(R u56 Z2765 56),Z3839⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),(R u37 Z1907 37),(R Z3183 u58 58)⟩,⟨⟨(R u65 Z434 65),Z4097,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3495⟩,⟨Z603,Z1519,(R (R Z2458 u44 44) u64 64),Z3694⟩,⟨Z792,Z1712,(R u56 Z2862 56),Z3877⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4000,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u127 Z3293 127)⟩,⟨⟨Z476,Z4128,Z476,Z476⟩,Z1326,(R u37 Z2278 37),Z3528⟩,⟨Z654,Z1545,(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨(R u96 Z820 96),Z1782,(R u121 Z2935 121),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,(R (R Z1842 u44 44) u52 52),(R u121 Z3041 121)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,(R u21 Z1143 21),(R u56 Z2027 56),Z3337⟩,⟨⟨Z541,Z4158,Z541,Z541⟩,(R u96 Z1426 96),Z2387,Z3610⟩,⟨(R Z719 u110 110),(R u127 Z1598 127),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z984 u84 84),(R u37 Z1885 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z382,Z4080,Z382,Z382⟩,(R u56 (R u20 Z1189 20) 56),(R u57 Z2080 57),Z3433⟩,⟨Z562,(R u85 Z1481 85),(R u127 Z2420 127),Z3656⟩,⟨Z771,(R u96 Z1656 96),Z2770,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3979,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u37 Z1913 37),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u65 Z443 65),Z4104,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1271 121),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3508⟩,⟨(R Z616 u108 108),(R u96 Z1527 96),(R (R Z2482 u108 108) u110 110),Z3722⟩,⟨Z805,(R Z1736 u42 42),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3895⟩⟩,⟨⟨⟨Z163,Z4004,Z163,Z163⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u106 Z489 106),Z4134,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3564⟩,⟨(R Z669 u69 69),Z1570,Z2613,Z3765⟩,⟨Z830,Z1796,(R u121 Z2939 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3942,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z941 20),Z1848,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z322 u5 5),Z4051,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1156 85),(R u56 Z2031 56),Z3380⟩,⟨Z546,(R u96 Z1433 96),Z2400,Z3620⟩,⟨(R Z723 u110 110),(R u96 Z1635 96),(R u37 (R u21 Z2719 21) 37),Z3827⟩⟩,⟨⟨⟨Z87,Z3964,Z87,Z87⟩,(R u20 Z995 20),(R u101 Z1891 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,(R u96 Z1216 96),(R u121 Z2102 121),Z3439⟩,⟨(R (R Z586 u11 11) u28 28),(R u85 Z1493 85),(R u127 Z2428 127),Z3663⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u56 Z2812 56),Z3863⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u85 Z1069 85),(R u101 Z1934 101),(R u127 Z3245 127)⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,Z1288,Z2214,Z3514⟩,⟨Z621,(R u96 Z1537 96),(R (R Z2487 u108 108) u110 110),Z3742⟩,⟨(R u96 Z809 96),(R u106 Z1756 106),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3901⟩⟩,⟨⟨⟨Z178,Z4011,Z178,Z178⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u96 Z3309 96)⟩,⟨⟨Z496,Z4139,Z496,Z496⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2332,Z3570⟩,⟨Z684,(R u96 Z1580 96),(R (R Z2619 u52 52) u59 59),Z3776⟩,⟨(R u21 (R u1 Z849 1) 21),Z1801,(R u121 Z2943 121),Z3921⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
