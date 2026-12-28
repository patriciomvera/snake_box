import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2075409 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 6174572564) (lf 1157563658807279808)) (node (lf 13758505101) (lf 29140480991253) (lf 53332690051153) (lf 3309885)) (node (lf 88520954929301) (lf 1432179870104240174) (lf 132506789388457) (lf 125353990062096)) (node (lf 10773348927599370608644) (lf 6241787981) (lf 2007219) (lf 10773348927599370608644))) (node (node (lf 10000343173) (lf 12819226767) (lf 123159866687640) (lf 3178765)) (node (lf 7674638256168252850312) (lf 105565532881064) (lf 6913040483) (lf 3211591)) (node (lf 10403094669) (lf 35738154827808) (lf 139104396091597) (lf 125355600674856)) (node (lf 1324114368224616454) (lf 1695823) (lf 974935) (lf 1324114368224616454))) (node (node (lf 10134560903) (lf 62126769446953) (lf 8389369933) (lf 3244321)) (node (lf 3556974613) (lf 12550824091) (lf 8707908163813707907236) (lf 3178845)) (node (lf 53330676293657) (lf 13758931077) (lf 16175194287) (lf 1966192)) (node (lf 97318121824421) (lf 16040845519) (lf 68727732019293) (lf 97318121824421))) (node (node (lf 92919001325703) (lf 106114751733905) (lf 15101321435) (lf 3195179)) (node (lf 10268893331) (lf 12685107381) (lf 9076870067985174806694) (lf 3309933)) (node (lf 10805780625) (lf 14564253893) (lf 9445818464107210014896) (lf 126459138850916)) (node (lf 1417261) (lf 132505178579089) (lf 9445872510601273245884) (lf 1417261)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 531476438915366934) (lf 3227907)) (node (lf 11745239183) (lf 29140413874196) (lf 53332622934096) (lf 3244351)) (node (lf 6789122479188201341064) (lf 12953575599) (lf 68727060930661) (lf 1245208)) (node (lf 125906229469349) (lf 5167947789) (lf 2023603) (lf 125906229469349))) (node (node (lf 13221601413) (lf 35737416622121) (lf 6376087635) (lf 3227925)) (node (lf 3422724115) (lf 1531963) (lf 59930162520133) (lf 3342663)) (node (lf 990895282853200020) (lf 141300197695665) (lf 139104127590573) (lf 1474612)) (node (lf 127004935774343) (lf 6375989319) (lf 16577781975) (lf 127004935774343))) (node (node (lf 11208417415) (lf 91882494649641645491191824) (lf 16980353243) (lf 3195173)) (node (lf 99516071190675) (lf 68723839311931) (lf 1892455) (lf 3342685)) (node (lf 1297089473536073752) (lf 1630279) (lf 1080995317645164718) (lf 125357211287616)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 68727664902204) (lf 6789194545579406164104))) (node (node (lf 9731907717) (lf 8855234388183685070992) (lf 15101321431) (lf 3326251)) (node (lf 118207768879239) (lf 12953559221) (lf 7047274537) (lf 3342703)) (node (lf 15100813457) (lf 972891882010476680) (lf 9445818463007429755056) (lf 138553901154406)) (node (lf 4094009381) (lf 132506252353681) (lf 1153058959534047422) (lf 4094009381)))) (node (node (node (lf 2483101701) (lf 4058562945784431820814) (lf 9076798002144061571222) (lf 3318163)) (node (lf 44533509398541) (lf 9002857885867424759956) (lf 53332488618016) (lf 3350935)) (node (lf 7969822190145161576584) (lf 1581121) (lf 68726792429645) (lf 125354526933016)) (node (lf 125906229436549) (lf 15906513101) (lf 1859795) (lf 125906229436549))) (node (node (lf 7231862348606289805445) (lf 62126769446959) (lf 14832853147) (lf 3211543)) (node (lf 10134659219) (lf 4228341811) (lf 57731139018789) (lf 3260747)) (node (lf 12819062927) (lf 9445602264933595480224) (lf 1135037413527748780) (lf 126455917625396)) (node (lf 26940786663461) (lf 6375989263) (lf 1702428837122097210) (lf 26940786663461))) (node (node (lf 22541129293831) (lf 132504104607919) (lf 16980353229) (lf 3326245)) (node (lf 99516071190661) (lf 68723839311917) (lf 4353927054535982596166) (lf 3318163)) (node (lf 1581217) (lf 1468229558850871302) (lf 508967238281003056) (lf 123159664394326)) (node (lf 8560118009301034123400) (lf 15101206735) (lf 141304224719069) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 3959840787) (lf 14967070935) (lf 3162419)) (node (lf 18143619768341) (lf 16980123837) (lf 7584161833) (lf 3277179)) (node (lf 29140078370853) (lf 1044953874766004360) (lf 811091) (lf 29140078370853)) (node (lf 12685025453) (lf 679955) (lf 17249050849) (lf 12685025453)))) (node (node (node (lf 4630683653) (lf 16040468655) (lf 15101272279) (lf 3211529)) (node (lf 2951695242168969035784) (lf 106115288703145) (lf 9445746397716005126304) (lf 3260741)) (node (lf 1269907) (lf 292768064666468384) (lf 13429788191944442740780) (lf 98967321215016)) (node (lf 25841275035655) (lf 15906611405) (lf 16980549861) (lf 25841275035655))) (node (node (lf 4764803079) (lf 62125695672361) (lf 68725987057755) (lf 3326231)) (node (lf 29138736029715) (lf 12819341499) (lf 468429893160960036) (lf 3244369)) (node (lf 999903581619536014) (lf 6778626117) (lf 1648379043718479918) (lf 1753174)) (node (lf 468400752277372964) (lf 14027448463) (lf 2056411) (lf 468400752277372964))) (node (node (lf 9739988966106397196292) (lf 132503030833321) (lf 53332690001999) (lf 3260711)) (node (lf 47830433718291) (lf 11658900734477227950124) (lf 9076870068535266394310) (lf 3309923)) (node (lf 15100813465) (lf 14430036103) (lf 141303419363565) (lf 125359358771296)) (node (lf 483375) (lf 15101206733) (lf 9445872513900345131196) (lf 483375))) (node (node (lf 1155085) (lf 12550824083) (lf 14967038159) (lf 3178813)) (node (lf 17593863946260) (lf 16980091053) (lf 16175145191) (lf 98965710602256)) (node (lf 55528088969221) (lf 181425459019852) (lf 2023669) (lf 55528088969221)) (node (lf 15906218149) (lf 6241689621) (lf 17248821441) (lf 15906218149))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 1761367) (lf 3162371)) (node (lf 11610988677) (lf 33538661720085) (lf 53332690051105) (lf 3326269)) (node (lf 101715094462601) (lf 174826644299822) (lf 15638241449) (lf 126453501706256)) (node (lf 99517413531813) (lf 7315529805) (lf 2056439) (lf 99517413531813))) (node (node (lf 11074084997) (lf 16040583343) (lf 1794139) (lf 3260685)) (node (lf 7674638256168252833928) (lf 105565532881048) (lf 194620404039779) (lf 3227975)) (node (lf 12684845197) (lf 141300197744829) (lf 139104396091565) (lf 126455112319016)) (node (lf 1324114368627269638) (lf 5436465223) (lf 7986798679) (lf 1324114368627269638))) (node (node (lf 11208302727) (lf 62125695639569) (lf 12839492374438441861196) (lf 3293473)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 9003056068993060733092) (lf 3195229)) (node (lf 53330676293649) (lf 15369543813) (lf 16040911055) (lf 2064508)) (node (lf 101716168335525) (lf 16040714383) (lf 68727731888189) (lf 101716168335525))) (node (node (lf 10268778631) (lf 132504104607913) (lf 15101321435) (lf 3244331)) (node (lf 118207768879251) (lf 139100906021045) (lf 1908841) (lf 3342701)) (node (lf 12953329817) (lf 14027382921) (lf 8892402629997261095088) (lf 131956697071716)) (node (lf 3288703013) (lf 16175079633) (lf 1153058960071049438) (lf 3288703013)))) (node (node (node (lf 9798992004) (lf 4228243495) (lf 531472590289027094) (lf 3252619)) (node (lf 13892722831) (lf 32988905898004) (lf 436900847076114464) (lf 3277119)) (node (lf 7969714099905612644488) (lf 1581247) (lf 62129722662957) (lf 105563317338136)) (node (lf 125905424130181) (lf 7315628109) (lf 2056419) (lf 125905424130181))) (node (node (lf 11074183301) (lf 26941189333009) (lf 8255168603) (lf 3277077)) (node (lf 1812127763) (lf 4228358203) (lf 59930162520101) (lf 3162443)) (node (lf 990895282853150860) (lf 7121298999747529801888) (lf 139104127393965) (lf 105565196386356)) (node (lf 95668787273862) (lf 7449731143) (lf 2056315) (lf 95668787273862))) (node (node (lf 13356032135) (lf 106114751783081) (lf 139103322218701) (lf 3227941)) (node (lf 12147925139) (lf 68723570860085) (lf 61029808365639) (lf 3211615)) (node (lf 1297089473536073744) (lf 56630687948871) (lf 1974385) (lf 126456722931776)) (node (lf 8560118009301034123428) (lf 62128917192781) (lf 68727664771132) (lf 8560118009301034123428))) (node (node (lf 92919001325701) (lf 1466419) (lf 15101321423) (lf 3178801)) (node (lf 14429642899) (lf 139101174472885) (lf 7584161893) (lf 3252619)) (node (lf 15101075617) (lf 1044949476048404616) (lf 1007715) (lf 138554572243056)) (node (lf 7315234853) (lf 1728595) (lf 1153056760510791870) (lf 7315234853)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 9076770979996205891734) (lf 3326211)) (node (lf 2951623176328392572936) (lf 9002839869819446395028) (lf 9445746397716005191888) (lf 3178821)) (node (lf 7969822190145161560200) (lf 35738356260897) (lf 68726792429613) (lf 126454038577176)) (node (lf 810742502202318980) (lf 14832738501) (lf 1859763) (lf 810742502202318980))) (node (node (lf 1105927) (lf 62125695688721) (lf 9224371956933029675162) (lf 3227927)) (node (lf 12013756563) (lf 8254906427) (lf 59930162274341) (lf 3293515)) (node (lf 999887088542466190) (lf 9445602264933327044768) (lf 1957999) (lf 131953475846196)) (node (lf 26940786663433) (lf 14027448519) (lf 2072827) (lf 26940786663433))) (node (node (lf 22541666164743) (lf 132503030849681) (lf 1135030266232520908) (lf 3162407)) (node (lf 12147925125) (lf 68723570810925) (lf 4353927054535982596134) (lf 3342687)) (node (lf 1843361) (lf 14430101703) (lf 4169459615997977296944) (lf 125358687682646)) (node (lf 8560118009301034107016) (lf 16174948559) (lf 141304224653533) (lf 8560118009301034107016))) (node (node (lf 10268844169) (lf 1378133375302656018) (lf 14967070935) (lf 3227955)) (node (lf 13745439023113) (lf 12685058221) (lf 132506789404901) (lf 3309947)) (node (lf 55528357437477) (lf 647245) (lf 811059) (lf 55528357437477)) (node (lf 15906250925) (lf 14698602707) (lf 17249050817) (lf 15906250925)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 123709622509721) (lf 3227913)) (node (lf 6493974569610265067656) (lf 106115288703129) (lf 9445746397715736690848) (lf 3293509)) (node (lf 1532059) (lf 35738289143856) (lf 139104396091621) (lf 1376296)) (node (lf 56628003282983) (lf 14832738445) (lf 16980549813) (lf 56628003282983))) (node (node (lf 2617434119) (lf 35737416605713) (lf 8389369947) (lf 3162395)) (node (lf 1677893651) (lf 12685107355) (lf 486445941139210276) (lf 3260753)) (node (lf 1318945) (lf 6778560517) (lf 16175194343) (lf 1835104)) (node (lf 468396903785332744) (lf 14966972615) (lf 2056379) (lf 468396903785332744))) (node (node (lf 9740061023700435124228) (lf 106114751766673) (lf 1576312652513886286) (lf 3309863)) (node (lf 47830433718279) (lf 106115557187765) (lf 9076870068535266394278) (lf 3178861)) (node (lf 12953329809) (lf 15503777927) (lf 141303419363505) (lf 126458870415456)) (node (lf 163831125229612) (lf 16174948557) (lf 9445872513900345000124) (lf 163831125229612))) (node (node (lf 1207006484530044932) (lf 102266662445202) (lf 1827031) (lf 3195197)) (node (lf 13745371906056) (lf 9298023808194401697964) (lf 132506789404841) (lf 1179664)) (node (lf 55528894275589) (lf 1794255) (lf 2056437) (lf 55528894275589)) (node (lf 12684992653) (lf 6174687300) (lf 141304224686305) (lf 12684992653))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 52232641372183) (lf 3187075)) (node (lf 918828891648401540) (lf 32988906012708) (lf 53332689952801) (lf 3162431)) (node (lf 119309428007063) (lf 174826577149998) (lf 16175145129) (lf 138548129792016)) (node (lf 125905692598437) (lf 6241755205) (lf 2023651) (lf 125905692598437))) (node (node (lf 13221568645) (lf 16040452239) (lf 6376104027) (lf 3293453)) (node (lf 1204243) (lf 101716906541208) (lf 15504023779) (lf 3260743)) (node (lf 846764701211852940) (lf 141300197728441) (lf 132507057627309) (lf 131952670539816)) (node (lf 96218610196615) (lf 6376005711) (lf 2023655) (lf 96218610196615))) (node (node (lf 13355786375) (lf 62126769446929) (lf 139103322218715) (lf 3326241)) (node (lf 10182836929063844724740) (lf 1548349) (lf 9003074083391570215076) (lf 3277149)) (node (lf 1297071879269580816) (lf 125907840311429) (lf 16040911023) (lf 117660629778496)) (node (lf 101716705222793) (lf 8781650092566125265038) (lf 68726792364093) (lf 101716705222793))) (node (node (lf 11342520455) (lf 132503030800529) (lf 123710025162959) (lf 3260715)) (node (lf 10268893319) (lf 16980091067) (lf 7047274597) (lf 3285391)) (node (lf 15100813465) (lf 14564335813) (lf 9445818464107209818288) (lf 138553766936676)) (node (lf 4094042157) (lf 15101206673) (lf 1153058960071049406) (lf 4094042157)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 9076798002144061571270) (lf 3260675)) (node (lf 13892968591) (lf 6936804533563976614036) (lf 53332622934048) (lf 3309887)) (node (lf 7969822190145161576596) (lf 1564859) (lf 68727060930637) (lf 117657945423896)) (node (lf 99517413499013) (lf 14027432133) (lf 2056403) (lf 99517413499013))) (node (node (lf 13221666949) (lf 62125695688745) (lf 4501428942933745877018) (lf 3293461)) (node (lf 3422740499) (lf 4094124083) (lf 55531981545509) (lf 3195211)) (node (lf 12819112087) (lf 9445602264933595545776) (lf 1080994217999302828) (lf 123157382692916)) (node (lf 126455515504774) (lf 5302181903) (lf 8389615707) (lf 126455515504774))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 15101305037) (lf 3260709)) (node (lf 10268876933) (lf 35738221977645) (lf 56631493189671) (lf 3277151)) (node (lf 1319065) (lf 56630687883271) (lf 62129722499121) (lf 131954281152576)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 563017030879117372) (lf 8560081976655523119240))) (node (node (lf 10268778629) (lf 3959857203) (lf 15101321423) (lf 3260721)) (node (lf 14429642887) (lf 12953559213) (lf 62129454227497) (lf 3187075)) (node (lf 123708011454617) (lf 1044953874094915720) (lf 1007699) (lf 123708011454617)) (node (lf 7315365933) (lf 712787) (lf 1126035162746568894) (lf 7315365933)))) (node (node (node (lf 4630618117) (lf 12819243183) (lf 9076798002144061472918) (lf 3350935)) (node (lf 2951695233922430500872) (lf 9002857884217955877012) (lf 8302034753247350751392) (lf 3195205)) (node (lf 155035032051730) (lf 35738356162593) (lf 13429734148748914294828) (lf 131951596797976)) (node (lf 1026915284316102788) (lf 15906480325) (lf 1728691) (lf 1026915284316102788))) (node (node (lf 1543577607) (lf 35737416605737) (lf 1810525) (lf 3277079)) (node (lf 7748434236364146507923) (lf 3959840795) (lf 486445941139456068) (lf 3342667)) (node (lf 999903581619568790) (lf 9445602263833815416992) (lf 62129856897103) (lf 138550545711156)) (node (lf 26940786647049) (lf 14966989007) (lf 16980599003) (lf 26940786647049))) (node (node (lf 22541666164741) (lf 106114751766697) (lf 1826911) (lf 3211559)) (node (lf 810731505810817156) (lf 11658630518499585720364) (lf 4353900032388126785574) (lf 3162467)) (node (lf 10805780625) (lf 15503843527) (lf 508967238012370992) (lf 126458199326806)) (node (lf 385069) (lf 14027448465) (lf 141304224653501) (lf 385069))) (node (node (lf 11342585993) (lf 12550840499) (lf 1827035) (lf 3277107)) (node (lf 18143619768329) (lf 139100905971885) (lf 15638257893) (lf 3342715)) (node (lf 29139809902597) (lf 745549) (lf 679987) (lf 29139809902597)) (node (lf 12684992677) (lf 14430134419) (lf 17248952545) (lf 12684992677)))) (node (node (node (lf 2508919334607006007301) (lf 11745419407) (lf 14564384921) (lf 3293449)) (node (lf 7674566190327676371080) (lf 101716973658265) (lf 9445746396616225063072) (lf 3342661)) (node (lf 1794203) (lf 35738289143840) (lf 132507057823949) (lf 105564391079976)) (node (lf 56627600613383) (lf 15906480269) (lf 16443547829) (lf 56627600613383))) (node (node (lf 4764917767) (lf 62126769446957) (lf 6510321741) (lf 3195163)) (node (lf 3556941843) (lf 12819325107) (lf 9003074085041039229124) (lf 3293521)) (node (lf 35736342700049) (lf 1459221259950268420) (lf 132507192058031) (lf 1867876)) (node (lf 468400752277372936) (lf 16040714439) (lf 16846119099) (lf 468400752277372936))) (node (node (lf 84122371432583) (lf 132504104607917) (lf 1576312102422495310) (lf 3326247)) (node (lf 1252013892092182534) (lf 12953559227) (lf 9076843046387410583718) (lf 3195245)) (node (lf 15100813457) (lf 127008023109831) (lf 141303419314353) (lf 131956428636256)) (node (lf 1433773) (lf 14027432081) (lf 9445872513899808129212) (lf 1433773))) (node (node (lf 9731940485) (lf 1482805) (lf 1827023) (lf 3244349)) (node (lf 17593863946248) (lf 1564735) (lf 15638257833) (lf 105562780467216)) (node (lf 10773132750418941878276) (lf 14631420108) (lf 2007267) (lf 10773132750418941878276)) (node (lf 15906349229) (lf 6174687252) (lf 141304224686273) (lf 15906349229))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 531476438915366982) (lf 3195139)) (node (lf 9731956871) (lf 32988906012692) (lf 53332555735073) (lf 3211583)) (node (lf 119309428007049) (lf 12953575611) (lf 1941613) (lf 98966247473176)) (node (lf 99517145063557) (lf 7315497029) (lf 2023635) (lf 99517145063557))) (node (node (lf 11074117765) (lf 1450033) (lf 8255152219) (lf 3178773)) (node (lf 1543675923) (lf 105565532782744) (lf 1876069) (lf 3293511)) (node (lf 990879889287708812) (lf 141300197728417) (lf 139104127590605) (lf 138549740404776)) (node (lf 127005338443943) (lf 7449747535) (lf 2023639) (lf 127005338443943))) (node (node (lf 11208351879) (lf 91882494582086001678942224) (lf 15101305051) (lf 3178789)) (node (lf 10268876947) (lf 35738222026805) (lf 9003074085041038983332) (lf 3293533)) (node (lf 1297089471455625232) (lf 125358017388676) (lf 16040714415) (lf 123158187999296)) (node (lf 128105521225897) (lf 1712209) (lf 68727664902236) (lf 128105521225897))) (node (node (lf 84122371432581) (lf 132504104607889) (lf 15101321431) (lf 3309867)) (node (lf 14429659287) (lf 106115557138605) (lf 7584161895) (lf 3309935)) (node (lf 12953329809) (lf 1044953874766020804) (lf 9445818464106941382832) (lf 131956831289446)) (node (lf 7315267629) (lf 16174948497) (lf 1153058960070918334) (lf 7315267629)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 8191327264458147414166) (lf 3293443)) (node (lf 927837190414786694) (lf 9002857885867424759972) (lf 53332622835744) (lf 3326271)) (node (lf 7969822186296669536392) (lf 1564847) (lf 68727060930605) (lf 123155503644696)) (node (lf 125906229502117) (lf 14832771277) (lf 2056371) (lf 125906229502117))) (node (node (lf 13221798021) (lf 35737416622097) (lf 14967087323) (lf 3326229)) (node (lf 5570224147) (lf 8254890043) (lf 59930430971973) (lf 3244363)) (node (lf 14966546583) (lf 9445602264933595545760) (lf 1135039063399170220) (lf 125356405981236)) (node (lf 1384489) (lf 7449862223) (lf 8389615675) (lf 1384489))) (node (node (lf 1122313) (lf 106114751783057) (lf 16980386013) (lf 3309861)) (node (lf 12147957909) (lf 68723839311925) (lf 61029808136231) (lf 3293535)) (node (lf 1319057) (lf 1468220762757849094) (lf 508967238281003088) (lf 138551351017536)) (node (lf 8560118005452542083208) (lf 12396716465226540220432) (lf 68726725247036) (lf 8560118005452542083208))) (node (node (lf 11342520453) (lf 3557187603) (lf 1843423) (lf 3309873)) (node (lf 1253401) (lf 139101174472877) (lf 7047258153) (lf 3219847)) (node (lf 1351717) (lf 1044953874766020744) (lf 1007667) (lf 1351717)) (node (lf 11879686309) (lf 745555) (lf 17249050865) (lf 11879686309)))) (node (node (node (lf 2483200005) (lf 11879702671) (lf 9076798001593970114710) (lf 3178761)) (node (lf 2951695242168969052172) (lf 9002857885867424645268) (lf 9445746397716005191840) (lf 3227973)) (node (lf 155037179535378) (lf 35738221944865) (lf 13429788193594314162220) (lf 138548666662936)) (node (lf 1368103) (lf 13758931085) (lf 9224480056518695862450) (lf 1368103))) (node (node (lf 2617319431) (lf 26941055115281) (lf 6510321755) (lf 3293463)) (node (lf 1220629) (lf 4501284810151336230938) (lf 486445941139456036) (lf 3211601)) (node (lf 999903581619568782) (lf 1613893) (lf 62129856897071) (lf 1572928)) (node (lf 216195324652584968) (lf 16040730831) (lf 16980598971) (lf 216195324652584968))) (node (node (lf 22541666230281) (lf 97318390276241) (lf 53332690034775) (lf 3227943)) (node (lf 1237015) (lf 11658900736126696767532) (lf 4353927054535982366758) (lf 3228003)) (node (lf 12953329817) (lf 15503909063) (lf 508966138500743216) (lf 131955757547606)) (node (lf 483373) (lf 132506252353743) (lf 9445872513900345131228) (lf 483373))) (node (node (lf 11342651529) (lf 12148170899) (lf 14967038159) (lf 3309875)) (node (lf 18143619751945) (lf 16980091061) (lf 128108608659625) (lf 83572547584016)) (node (lf 55528894308389) (lf 745551) (lf 549504032302579762) (lf 55528894308389)) (node (lf 11611185293) (lf 14698569875) (lf 17248952513) (lf 11611185293)))) (node (node (node (lf 9463472261) (lf 16040452263) (lf 15101272217) (lf 3326217)) (node (lf 7674638256168252850316) (lf 106115288604825) (lf 1859683) (lf 3162439)) (node (lf 14698111123) (lf 35738289045536) (lf 132507057823917) (lf 123156577386536)) (node (lf 1324083581899038726) (lf 8707854109071898083468) (lf 974951) (lf 1324083581899038726))) (node (node (lf 4765048839) (lf 35737416572945) (lf 8389402717) (lf 3244315)) (node (lf 1677893637) (lf 12819325083) (lf 9003074085041039229092) (lf 3342673)) (node (lf 53328528744465) (lf 15369609413) (lf 16175194319) (lf 1884262)) (node (lf 468400752277356552) (lf 13893165199) (lf 2072701) (lf 468400752277356552))) (node (node (lf 9731907719) (lf 132503030833297) (lf 123710025195735) (lf 3162411)) (node (lf 1252047976952643590) (lf 139101174472891) (lf 9076870068535266164902) (lf 3244397)) (node (lf 15101075617) (lf 127008023044231) (lf 9445818464107210014928) (lf 138553498501216)) (node (lf 12483674284) (lf 132506252353741) (lf 9335178535360133824700) (lf 12483674284))) (node (node (lf 11611021453) (lf 33538661834773) (lf 1843297) (lf 3277117)) (node (lf 17593863929864) (lf 174826644299834) (lf 16175145189) (lf 117657408552976)) (node (lf 10773348923201055662084) (lf 5436448837) (lf 2007251) (lf 10773348923201055662084)) (node (lf 15906218125) (lf 5503483924) (lf 141304224555201) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1db61a58459080d 0x1dbe39f84e70e81 0xa361468581052d 0xa5e069818d05e6) (w 0x1dc606981870519 0xfea3b9c3ed0811 0x77a3bac5c70ada 0xdaa183c3070612)) (q (w 0x17e424e477789fa 0xe5e1cb80848ef3 0x17762f0857b0bb9 0x10322f0c0c1050d) (w 0x3e23bdc5a708ee 0x15f4263477d8182 0x89404744c18982 0x161c2c685e2898f))) (q (q (w 0x1e062d985d68eff 0x10423c1c3ed07f9 0x1e1e07387858b4e 0x10523c4c0e50015) (w 0xd4c207c40f0b0e 0x1b9432c458788ca 0x1cd428d872e8cb3 0xa6c38e478b8e66)) (q (w 0x55c088478d853a 0x1e4625084d08f1f 0x1e4e2d985f30bb5 0x176a3cac6ef0d59) (w 0xbac3c947978b66 0xbac2cd87928f33 0x1e762fc84968f37 0xbd42ed479f88de)))) (q (q (q (w 0x77a3d0c5f10b66 0x139c2aa47a3861e 0x1e9e1ac804c8f4b 0x1ea638e85030e91) (w 0x1c6a3d5c5030979 0x1ebe39b87ad853e 0xd5c26e47b18e12 0x1ed61ab84128f67)) (q (w 0x17623dbc41f0e8d 0xd6420a47b98b66 0x103a20ac5a708f6 0x17c43cb47bb86b2) (w 0x1efe27287588f7b 0xa4231ec6ef0c79 0x9540ef47c18b12 0x1f160a681328f87))) (q (q (w 0x177a3e3c3e30939 0x17723e4c4350a0e 0x184431b47cb8a36 0x1cac14f87188c23) (w 0x1b4435946378f1a 0x1e360ed83790cce 0xa423e6c54103bd 0x98c19647cf84ee)) (q (w 0x1f4e1ac800a8fa3 0x55c3eac30b0665 0x76c30a86688faf 0x1f662b984b88cd3) (w 0x1f6e17b859b0bb5 0x1e1a3eec5b703bd 0x1bac319478788f6 0x1f7e14e871a8c67))))) (q (q (q (q (w 0xe341b747e18e52 0x185431c47e386da 0x1f960f781de8c73 0x11443f3c5210bb9) (w 0x1fae1f683fe8fd3 0x1fb638a84eb0e21 0x1caa3f7c5b30fb5 0x74a3f8c72d02da)) (q (w 0x58c3a347f384c6 0x141c2ee47f582ca 0x1fe622f87ba8fef 0x10ca3fdc469081d) (w 0x15d41ff47fd8b6a 0x199e33381da8fff 0x20060ac846f0935 0xdf2401c44f0fb5))) (q (q (w 0x12741dd842f0726 0x47c21943938936 0x1cc085411f87ee 0x201e0668112900b) (w 0x178a2dec5bd0b2d 0x1bac30448098b66 0x203600386631017 0x12f426181f90a5d)) (q (w 0x7cc0fc81d2901f 0xbd40ef48118a5e 0x202c35742e385c6 0x1aba405c379000e) (w 0x112421948138dd6 0x149c25e4815823a 0x9e42db8596902f 0xb9417c81de9033)))) (q (q (q (w 0x184e30a861285cb 0x18561fd85710969 0x206e1fd83370979 0x6e23e7c0cb0f9d) (w 0x13b6276881d82ee 0x1d0240fc5b50b2d 0xdf2410c73d0a12 0x159c2b083b30a4a)) (q (w 0x159c0f9855e9047 0x14c62af8531104b 0x1722413c5bb03bd 0x5443ea48298a1e) (w 0x20ae1e6848e8fab 0xcba416c5070b8d 0x1824003482f82a2 0x15d41fe46098c16))) (q (q (w 0x46c09a460b8512 0x20ce16785ca9063 0x100241ac3870b8d 0x69c0ef4837816e) (w 0x203640681da9073 0x30441dc56f050d 0x20ea41ec833059e 0x76a419c833059e)) (q (w 0x15b42e346638cc6 0x15ac25a483b87fa 0x1abe3578378907f 0x77a420c2db03bd) (w 0x172a179c2f305c2 0x210e1fd856d8ada 0x16e423a811d0865 0x13b612084ec908b)))))) (q (q (q (q (q (w 0xa22423c1f50521 0x2cc13d48498182 0x9ae13582948167 0xfea13dc529097d) (w 0x180c003484b887a 0x11d42f646038c0a 0x1232426c5b90c0b 0x16cc2f2484f88aa)) (q (w 0xa1c2b785ca90a3 0x18ee376863a90a7 0x17b204fc25f013d 0x1e543654855861a) (w 0xbea22ec45d06f2 0x16ec42a42bb8576 0x23e10e808e85f7 0x102a10ec0770225))) (q (q (w 0xb9c420479581ae 0xa242b984b69083 0x159c1c8856090ab 0x21662c984c490af) (w 0x4aa42dc08d026d 0x117c206485d80fe 0x7bc146485f87e6 0xbb40ef4861866a)) (q (w 0x11bc2f3486385ba 0x1a56377869490cb 0xcca433c16f0519 0xf6424e486984a2) (w 0x119424d486b8896 0x14242e4486d87ae 0x21c6067828c90df 0xa32439c11b0585)))) (q (q (q (w 0x1032010c0210046 0x1240d5487588ce 0x146c2ec48778436 0x21ee2ff880290f3) (w 0x1dca3f2c2150fc9 0x169426e487d8b42 0x15f42c9829290ff 0x220e10c85e49103)) (q (w 0x1a442c3910939 0x13bc3b146138c26 0x22409c488789e2 0x222e04380a09113) (w 0xa4a446c4a109a5 0x119c3c24847908e 0x219e16288668f0b 0xf12447c4a109a9))) (q (q (w 0x209c2f248918116 0x10c023809a9127 0x225e10c8826912b 0x226617782df03bd) (w 0x209a44dc2430e99 0x22762f585e70a82 0xcf41bc88130d2d 0x227e284850d1027)) (q (w 0x14ec17d87a31139 0x97419a48a18b4a 0xc342f348a385ce 0x17aa452c82703be) (w 0x6522f4c5e90b06 0x131a0fbc02703ee 0xa41cb44c78786 0x11e023808e8053))))) (q (q (q (q (w 0x2ca047c4190b0d 0x166c3d040b38582 0xe5e07684148583 0x1db213dc59904f5) (w 0x183c00344158b46 0x17ae30380068b0f 0x76a003c60d000d 0x19840ed46078cbe)) (q (w 0x76e33281da8c1b 0x9ca307c67304e5 0x19dc139465f8cea 0x9ce33882728cc3) (w 0xde2332c6ab06f1 0x1ac41bc46718d5a 0x19d635983788ce7 0x128a1bcc6b506f1))) (q (q (w 0x1b6425146778dae 0x128e36a84a28d57 0x16c2356c6f10b61 0x1bcc2d846b18dea) (w 0x1a1637686848b63 0x1a7a329c6ed0ca5 0x1bb4303469f8dda 0x9ce37682728c0f)) (q (w 0x128a332c6ed0cc9 0x1bbc32444a38dda 0x19ee377867a8c93 0x1b72359c6ef0d85) (w 0x1bbc2f546b58dde 0x1836377860c8bd7 0x186a338c6ef0ce1 0x1bac314461b8dd6)))) (q (q (q (w 0x192e375864a8c53 0x1a5a32bc6eb0cad 0x1bac35146978dd6 0x183e375860e8d47) (w 0x193233bc6eb0ced 0x1b9434c464d8dca 0x188e37286228d33 0x1a92336c6e50cd9)) (q (w 0x1b9435d46a58dca 0x1e37280068d77 0x19ca0edc6e503b5 0x1b4430e46738dca) (w 0x189636886248c3b 0x190a316c6d10c59 0x1b4434d46438da2 0x1a9e36886a68d37))) (q (q (w 0x1b1a35ec6d10d79 0x1b4436746c38da2 0x161e36885868d8f 0x1a3a33ac6d10ce9) (w 0x1a44328468f8d22 0x1976348865c8ca3 0x18ba30fc6910c3d 0x1a44341462f8d22)) (q (w 0x191634886448d07 0x1312348c17710a9 0x12ea367c5cf0a0e 0x1f6414246d182ee) (w 0x9b440646d582ee 0xa2c143817504de 0x211c01181948daf 0x11ac1be40238526))))))) (q (q (q (q (q (q (w 0x14141b746d988c2 0xe1c3c646dd87c6 0x1b9625b84b903ce 0x13ec375c53b0ac1) (w 0x1bbe122831e8ddb 0x1bc639e84eb0e81 0x1bce27284eb0ecd 0x136c28f81a7104d)) (q (w 0x169429d86ed0bca 0x6fa37ac501094a 0x7c444b476d80ae 0xccc19785e70bd2) (w 0x1e862d3847b0616 0x21bc2b781770509 0xae015828e8fb3 0xa34423c1f70255))) (q (q (w 0x12dc2b585c690ab 0xfc41f7880a912f 0x22a61e58490914f 0xa3c1cc81f90a59) (w 0x160c2c485d90bb6 0x22ae3ff828683f3 0x17742ed81f30fb9 0x66c0ce880c83e7)) (q (w 0x20362d985e68fbb 0x214428385330aa1 0x19e416c48ad8f72 0x93c0ef48af8c0e) (w 0xf2c1bc424f84b6 0x2ac08b425b8792 0x1c31a80de8157 0x12443e485569163)))) (q (q (q (w 0x22ce13a88728f93 0xcc2456c5a71159 0x90419048b58616 0x11cc1f98814916f) (w 0x3ac05a44738b6a 0x32c08c827707ea 0x16d612786fa816b 0x205603e80b50015)) (q (w 0x2fc05d803b1161 0x22e607f80fd037a 0x146245dc1670df5 0xada45ec6750dc2) (w 0x10dc1fd4117822e 0x230623d880c917f 0x1fda461c5a71019 0x76418147f7886a))) (q (q (w 0x166c45642ff85fe 0x13c42f987390616 0x22b60a087368607 0x1342462c4a90aed) (w 0x82c0d1834f0b3e 0x17ac0dc865b0d42 0x2ec25984a90b0e 0x177c21a83fd07f6)) (q (w 0x17b21a7c5510a0e 0x229c1a7853308f6 0xf2445c805500a6 0x166c2d987c90796) (w 0x22b439e82fd0b4e 0xd3c18f8736869f 0x13c41818739115a 0xd3e21e88a88607))))) (q (q (q (q (w 0x17cc23d830b1185 0x22a60a786fc8f93 0x1dea45cc3990bb5 0xbdc18148c786a6) (w 0x1f403480a28607 0x232e2f9880c9193 0xff2445c05f1115 0x141c2a748cd886a)) (q (w 0x23462f988b4919f 0xcec00e48d3844e 0x760bc8055017e 0x234e12088d30e6d) (w 0x22a246ac2431175 0x234c46a82410486 0x234e1d7854e8487 0x90e17b82430605))) (q (q (w 0x1242181c0ed0f75 0x19e416a47bb887e 0x171c157860711ab 0x142421f88d78b9e) (w 0x236613e87430e7a 0x16b4157866904b5 0x236e2e785c70922 0x2376284843f112d)) (q (w 0x904116823911b1 0xe6410048d98486 0xdf4069812b031a 0x46c005881503be) (w 0x21c0458089023a 0x63605a8139026a 0x16b4157866511a9 0x173c2e383c90796)))) (q (q (q (w 0x237428481730aae 0x76c3454815887e 0x1cf2180c2ab0602 0x90c13e8743102a) (w 0x237e18884f111b2 0x238625b84a10345 0x238e0a088150e91 0x154418f820f11b5)) (q (w 0x2374284881502e6 0x1d0c471873d087e 0x90c46c88df04fa 0x16b422e424389e2) (w 0x11e420748158b96 0x236e2d785ca91b3 0x232246fc5a70bd9 0x17cc3dc48e387ce))) (q (q (w 0xbdc2cd850711cb 0x222e445800a91cf 0x23a61f388c9016a 0x239c475c74d0dfa) (w 0x4fc0a0813b044e 0x6ec01d860291cf 0x2fc05d84b301fa 0xf3c1fe83fb00ae)) (q (w 0x1b8433286bd07de 0xe0c1d285170db6 0x222a476c491091a 0x1daa445c3e71192) (w 0x4fc473870511d2 0x89c0f388ed0276 0x4ec17b88d091cf 0x4fc0a0813b11d6)))))) (q (q (q (q (q (w 0xbdc0a888d091d7 0x148c18388c291a3 0x23be2fe88ed91ca 0x1ada468c22711a1) (w 0x8fc39b48f18ce2 0xa32479c8f1079e 0xec0dd48f5854e 0x3f247bc05301fa)) (q (w 0x1afc1e7805701be 0x23dc00386130c6a 0x2dc05d88f502de 0x234447983ef07fa) (w 0xce40d780ef05ee 0xe9447386150676 0x89c4758491091a 0x23a438246bf8486))) (q (q (w 0x22d2468c13b027e 0x23a62fb88e782a2 0x145a35fc6bf0e85 0x6ea475c6650db6) (w 0x79c47548f380aa 0x22d62fb88b491f3 0x23ee12486070cd5 0xf3a47ec0190975)) (q (w 0x79c28b48f191e2 0x24062f7880891ff 0x1d0439f85a90a76 0x241600c80fe9207) (w 0x9aa477c8ef0e81 0x230a135c57702de 0x183c33149078bde 0x22d43a049098562)))) (q (q (q (w 0x50409d873705d2 0xf3a486c2271217 0x16bc35e85c70a22 0xe9412488fb0cde) (w 0x23ee0f285ce8cdf 0x1aec1e7490f8a26 0xe9440a82d50cfe 0xce430a46bb8922)) (q (w 0x76435d49118a22 0x2444248890f0cde 0x199c35e83ce8cdf 0x1aee1d288150592) (w 0x124246dc2c911b5 0x243c33782290d76 0x23dc458466f9222 0x235c1f783fb0966))) (q (q (w 0x3f400e80bb08ba 0x8fc048822b01fe 0x243c488866f00ae 0x9f44868491074a) (w 0x23d200ec6bf0486 0x2434246409182de 0x1d0a00ec243003a 0xf426a466f9206)) (q (w 0x824102888c8d77 0x15405f80fe8d7f 0x243625084b69207 0xff42008339114d) (w 0x166c17588ec921f 0x244e1d784d091db 0x15448249158752 0x3f40538612920b))))) (q (q (q (q (w 0x245e0da817901fe 0x159a35dc03b0d75 0x5e447e49198a76 0x180c48b88f291fb) (w 0xdf2479c6db0dc6 0x23bc217839908ee 0x166c17587930f72 0x1d021ccc7430e6e)) (q (w 0x10be3a187370bfa 0x17f61c2838b0975 0x176a477c523060d 0x117248bc2950b1e) (w 0x10bc1cc491b884a 0x24761c584b48733 0x17a248bc59b122d 0x90c1cc491f8a76))) (q (q (w 0x248e1ab84d89243 0x1aea492c53b09f2 0x19c235dc59f0942 0x1ade1e786b7086e) (w 0x19ba493c5ef0e81 0x22c435d892988f6 0x3f407f80a702f2 0x24841218141036a)) (q (w 0x246e2fe891a9257 0x17f448d86b7091d 0x23fc05d88f28d6f 0x3e40d983f90976) (w 0x23ce2fe88f701fa 0x1b8c32a88ff11c1 0x3fc05386130bd6 0xf9c1b5491b8376)))) (q (q (q (w 0x223e2cf888e925b 0x19be22a83a90cde 0x123c1d1888f1251 0x246c0d986b70cde) (w 0x8a447985fd11ee 0x68a0d9c141047e 0x1284337c6db0ca6 0x6ec25d84b911fe)) (q (w 0x17f40d98055120a 0x74121892b11ee 0x6ce49082290282 0x1ade2d385ef1181) (w 0x23062d985070bad 0x23ce2e084ab0aed 0x6ca41fc83f0b91 0x65200ec01d087e))) (q (q (w 0x7439e41b38a46 0x241600b81ba803b 0x2be05d80af07f9 0x180247dc1e711f5) (w 0x246e2f385ed0a76 0x7b40dc88f711c1 0x1a2c306865902e6 0x238615583050d0e)) (q (w 0x82c494859f1119 0xc8418f88e1041e 0x2386121801d087e 0x23de2d3853b09bd) (w 0x1fbe3a7842f0fdd 0x3fc0df80b70121 0x10d412187ee9243 0x8840ef47ef887e)))))))) (q (q (q (q (q (q (q (w 0x16dc29180a10662 0x1f6c2ee83e704ce 0x10bc3a186fb1176 0x13c02b82e90e82) (w 0x10bc48b87428b6f 0x5bc0df48bb85d2 0x16dc07f80b71176 0x7412187ef086a)) (q (w 0x23d22dbc43f11c2 0x15741b547ef908e 0x84c04081f3068e 0xf9c3d3809d0142) (w 0x21c076805f06b2 0xbdc3f780d30016 0x1bf43a780b50b36 0x50409d80ef0e9a))) (q (q (w 0x99c46841f3827e 0xf9e09f876b0e0a 0xf9c2cd82e90f26 0x10d42db843f03e6) (w 0x24820f9c243035e 0x1ae21f3c1af01de 0x243c1e780bb0c12 0x20522aec05300ae)) (q (w 0x24442ae83e7058a 0x18522dbc3a51206 0x1d3a30ac37f0706 0xf9c162832105ee) (w 0x16dc30a89030aba 0x90c248848d074a 0x171a1f3c1f3003a 0x1abc1fd842b0966)))) (q (q (q (w 0x2bc01d8609114e 0x157407e81bf037a 0x1bea057c3a51206 0x22d22aec74104ce) (w 0x242a2dbc2e904ce 0x37a35cc13f0aba 0x236c10586630c66 0x29c0de803b063e)) (q (w 0x2022319c0fd01fe 0x148c3dc47058a7e 0xe6217ac59b05ea 0x123430a80af0622) (w 0x7cc00e82430922 0x7ce45680af87ce 0x7cc05782430d71 0x2324076800a815f))) (q (q (w 0x6360a780b5031a 0x209c44e855b0bd9 0x1c040c6825f04a6 0xf1c22a863300ae) (w 0x10fc1688491091a 0xc8418f82fd058a 0x1e5a0c6c5a70282 0x1d920f9c59b0bde)) (q (w 0xc8416281f3031a 0x241c3b243998282 0x10d42468455031a 0xbf412187630732) (w 0x1d2400e8141063e 0xe0c3ba401d815e 0x974198418d86fe 0x17dc1858151113a))))) (q (q (q (q (w 0x123422a82e90733 0x1e6c3b283e7887e 0x169c1f3455b8b4e 0xf9c476876487cf) (w 0x156c21a848d08aa 0x1c021f3c7630bee 0xf9c09d813f0b6e 0x90c0578763003a)) (q (w 0x17b443b8416803b 0x90e21f848c815f 0x7cc428821b05c5 0x115412187650bde) (w 0x13642c58591015e 0x16a40d788f70a76 0x1d841ab888709c6 0xf9e00e84ef09d2))) (q (q (w 0x162c2c8884f015d 0x6bc47b853b09b2 0x138c1f384350b52 0x13a43b08357110e) (w 0x222a057c01d09de 0x1d2438080b504ce 0x2bc09d8141027e 0x7600e888709de)) (q (w 0x199a057c5ad0b95 0x7ca1f3c229046a 0x7439c455b85ee 0x16de2f782f4803b) (w 0x23a2319c47d06f9 0x1ae6174826784ce 0x1362380c68b0609 0xd5c29d84170b22)))) (q (q (q (w 0xfbc1fd479789f2 0x94418388928f4f 0x215a12ec5f704ba 0x14ec12e84f90a76) (w 0x12bc2e347ef8bee 0xe94246481587f6 0x202411188a4908f 0x176217ac2f51186)) (q (w 0x213e0ef82e30a46 0x22fa445c30f1139 0xbdc48b489387de 0x22d621f8742915b) (w 0x171a45dc35306f9 0xb4419048bf8b5a 0x23461ab840e9193 0xd1e3f1834706d9))) (q (q (w 0x137426c821f0355 0xdbc012836691c3 0x226e11f889a91d3 0x1522015c02b0521) (w 0x230c40482238446 0xd041ee83689187 0xfd4005434180d2 0x150418785e491db)) (q (w 0x241e13b829491ef 0x176401581b3051d 0xc7a0d9c5830b12 0x2454247490b8d7e) (w 0xcf434d86e0922b 0x64490c515122f 0x1dd2494c3fd03da 0x1242288c5110672)))))) (q (q (q (q (q (w 0xe8c2684847908e 0x1cfa1d3c915074e 0x11c4206491589ca 0x24962d389249257) (w 0x24be19d80bf0801 0x372498c2cf0b91 0xa42499c0070c6a 0xf4424d4935819e)) (q (w 0x344089446d88da 0xb9c430411380da 0x175a430c5f9060e 0x14ec12e49378a36) (w 0x14742b4425d8b4a 0x1c8427587249273 0x24f62f988509277 0x2a49fc3cd0921))) (q (q (w 0x864134406780ce 0x2506183832e84d3 0x6cc0fc49439146 0x7e644084c28367) (w 0x251630186930679 0x12fa4a3c5f3065d 0x2a4a4c51f031e 0x12fa4a5c0c7019a)) (q (w 0x32c005494d894a 0x168e2d18772929f 0x14cc4a8c2270aa1 0x255606083fc92a7) (w 0xcbc2f4821910c5 0x1f563ea81510616 0x56e0ad824f0655 0xc824abc0d3129d)))) (q (q (q (w 0x126a4acc2d111f6 0x257620c895b87c6 0x10a6212842907f9 0xcd419782bf0fc9) (w 0x1f6616787d892bf 0x17a24b0c14101f1 0x89409c49638a82 0x216414a49658bd2)) (q (w 0x259e2f785d690b3 0x13624b4c3e90931 0x25ae2d2854306aa 0x25b614e81890519) (w 0x25be2d2853b0bc5 0x25c623283d10929 0x17a2491c5a91245 0x17724b9c53f08d6))) (q (q (w 0x98c3eb497585e2 0x1ed62d487b492ef 0xa324afc95f0519 0x17624bcc1890532) (w 0x14a42cc85b305de 0x25f622787bc92f7 0xbdc3de497f85ee 0x4ac00f810a9303)) (q (w 0x16cc47b4983819a 0x20160aa8804930b 0x261e0aa80710211 0x14b24c4c23f063d) (w 0x3b420b4395872a 0x263602484129317 0x88e2f182230bcd 0x24da415c13f1055))))) (q (q (q (q (w 0x6a443f49378b32 0x177243fc35b094a 0x11a41814885910a 0x263e1ec849488d3) (w 0xda61ec833f06d1 0x26024c8c2e912f1 0x146c3c049818b36 0x1fe41be47818b32)) (q (w 0x8542b2408f811e 0xd641b4808e8ff3 0x14ba047c06301d2 0x1294261436983fe) (w 0x117e22f87fc9327 0x17a243cc59910f1 0x177a4cac3b5076e 0xd5c26f49978b66))) (q (q (w 0xb4441449998b52 0x266e12085549053 0x28a3dac3f50f69 0x21e21f0c3e10102) (w 0x159a4cec5b305ee 0x17bc4c2456787a6 0xbd24cfc5a7130b 0x5bc26042f58bde)) (q (w 0x58c06781289343 0x269621f83fa9347 0xdc24d3c1430ddd 0x18c08849a987c6) (w 0x16cc28d89669357 0xfd43c249678b32 0x62406482928f0b 0x1dc08849ad8b3a)))) (q (q (q (w 0x1c162358704935f 0x68a159c2b30635 0xc3445949b18cae 0x22ce0ef882705e6) (w 0x23b2129c25f04a6 0x16a4207841106be 0x62413a828e84bf 0x1f0e12587c286bf)) (q (w 0x1362476c3ed0815 0x10941bc49b38b4a 0x169426f438b8716 0x64a4dac53b09bf) (w 0xf54448402f805e 0x224607a848e8327 0x1e862fc815f0f41 0x26de05e80c30c25))) (q (q (w 0x117a421c43f1085 0xdf222fc44507e6 0x77a4dcc3d107b2 0x175c0fe89bb8572) (w 0x7c0e445db8bb6 0xfcc495401f804e 0x6c49940278b4e 0xfe4143828b04de)) (q (w 0x26f60f585ce9257 0x89611283c30a91 0x152616989bd0509 0x16c24dec3a306a1) (w 0x115420449bf8cea 0x24924e0c5a10bda 0x169442849c3894a 0xb142ef49c58a76))))))) (q (q (q (q (q (q (w 0x155c19084350a0e 0xf340a189c78922 0x163420b49c9848a 0x10fc3c149cb8bda) (w 0x273e28a85c8939b 0x23824e8c5a50bcd 0xb6c1af48e18b4a 0x21a216dc2990b3a)) (q (w 0x250c4518841060e 0x21a6299854e86bf 0x13722b3c53f0acd 0x1f1a451c1a906b6) (w 0x7fc29647c7883e 0x107c10e4943873a 0x274e03b8108843b 0x12724eac0770215))) (q (q (w 0xf1c24743b5876a 0x275e0a08320893b 0x1fda4ecc34906d9 0x38c3da47f7858a) (w 0x221622588848f6b 0xda24edc2f110f1 0x10642344369873a 0x25ee2f9897a88d3)) (q (w 0x1ed24e2c5ef1389 0x139444747b5883a 0x1aee27286ba911f 0x26724b8c41912e1) (w 0xba44d1499d8bde 0x26b614e89ac9347 0x24323cbc5a70f2d 0x1104288490d89ca)))) (q (q (q (w 0x23e20e808e8a23 0x230a3f7c5a50fdd 0x15e40d948c38b4e 0xd7e2fb835e8367) (w 0x213a476c5a111d9 0x8f4464484f8b36 0x23262d2891a847b 0x244248dc2771359)) (q (w 0xe0430a49118882 0x636220818c8c2b 0xd1a17ac5a705e9 0x1d82016c36d005a) (w 0xde21a3c4e909de 0x12e24d6c437087a 0x4aa4eec4a102ee 0xa224a1c5dd1286))) (q (q (w 0x17c4404417b82f6 0x25a62fa896893bf 0x27424f0c3e30931 0x25d24e8c5b30be6) (w 0x15cc14449758be6 0x24d614e893493c7 0x101c06c834b1015 0x1b2c22d45a38b46)) (q (w 0x105a4f2c6711017 0xfea4f3c5a707e6 0x25144f4c3790876 0x20d41fd49eb8c26) (w 0x189c06248358882 0xa744e949ed8c06 0x27c60f1818093df 0x27ce07180c90219))))) (q (q (q (q (w 0x125a4fac5450bd9 0x113424c43b5876a 0x8342aa43df87be 0xc2c43249f7840a) (w 0x27e6060869090cb 0x153c2aa81e71179 0x27ee16885ca83cf 0x26ea42dc30f10b5)) (q (w 0x49c094822103f6 0x217a0fdc1350f8a 0xd42110c5a906ae 0x233424a47c58d52) (w 0x178613685e090bf 0xe0624783810919 0x1e32466c9150e79 0x145a11dc8f10476))) (q (q (w 0x12844ee84b7070e 0x180c30b49bb82ee 0x243c21389be93bb 0x1ab42bb49bf8aee) (w 0x14841ed855e8d5b 0x7fc0fe812a93fb 0x7fe0ed870083fb 0x1aba380c0a713d9)) (q (w 0xff24ffc45908ae 0x13cc26d4a01887e 0x136c02584d89407 0x1abc3518350940b) (w 0x282619b8400940f 0x1f12505c5a50bc9 0xbc25e47c58c26 0x169449e402f897e)))) (q (q (q (w 0x5844a5810a927b 0x7a40f684b6941b 0x28460ba81be941f 0xc824eec9dd00b1) (w 0x50418f4a1383d2 0x31c0708986942b 0x16b421d85c6930f 0x2636025898c942f)) (q (w 0x1e3250cc16f0509 0x10fc41e4a1b8a6e 0x287e06088aa943b 0x6fa510c43b0f4d) (w 0x3ea511c173046a 0x12e2512c0d90176 0x223a513c1790676 0x28ae0ce8a29869a))) (q (q (w 0x171a307c60f0aed 0x1e0a516c5ad084a 0x184a517c87d01e2 0x1faa518c0d901b6) (w 0x1b142214a33866e 0x14242a746738ce6 0x28de35d88ec946b 0x27ba41ac3ed1069)) (q (w 0x35c4f74a39819e 0x134a51dc87d019e 0x262251ec20b041e 0x30c30449898286) (w 0xd441d58554947f 0x36c2f586a1137a 0xfb43b9840701b2 0x14c06d80fa9483)))))) (q (q (q (q (q (w 0x291601f81bc9487 0x102c523c3510072 0x19c41bc86a11462 0xebc1d285549493) (w 0x29262148a491497 0x21f4203803d0e01 0x23b2526c3ed0b42 0x1a8c0628a47014e)) (q (w 0x18be1bc86af0c5e 0x5e60078179037d 0xffc1c28a491481 0x102a351c3ed07fa) (w 0x29263b98a418752 0x20324bec59b12f9 0x7a43334a4f8be2 0x6fc2c3820b0556))) (q (q (w 0x36c18f8321037a 0x602528c0f101e6 0x6f40dc80f71426 0xe2c4a283fa9427) (w 0x133c3d285510706 0x161c309864f1426 0x1dcc2058a4b069a 0x2fc1f685a114a2)) (q (w 0x102a509c2410176 0x294e5188613069a 0x29560c6850d0aad 0xde419e84250f4d) (w 0xd44764a578d3a 0x29660ce834d037a 0x198415882ad0635 0xfec1c584b494b7)))) (q (q (q (w 0xea421586af0672 0x168452887730816 0x15dc05d80bf07da 0x294c2c3860914b6) (w 0x2ec05f83ed0b42 0x10b252ec4a114b2 0x24741fd42b5856a 0xeac29c491d8672)) (q (w 0x24340d8888d111e 0x1afc37186e911fe 0x297e2d08a53111f 0x22b62fd844f1159) (w 0x1abc18e80f11491 0xb242bb843b0562 0x182433385af11b6 0x2ec05f83ed0b0e))) (q (q (w 0x1a7419e89e89493 0x110c213857693d3 0x294c2c386c914b6 0x10a41d4867294c3) (w 0x298406c87730816 0xff41c2827d0b42 0x12841f683ff0676 0xd2c4894a619456)) (q (w 0xfb452983790b46 0x102c1d489e49227 0x244c06c877314c7 0x12841f685a10876) (w 0xff41c28a611456 0x1cfc1f683ff0676 0x28de1a68a3694c3 0x10a41d488f91219))))) (q (q (q (q (w 0x28943b9840b036a 0xe142d08a5f01b2 0xfb41ff833b07fa 0x1704138857694cb) (w 0x6d41d4890d0dca 0x36451287730816 0x28ac532843b1226 0xff41c285a10942)) (q (w 0x8a41f683ff0676 0x1b96237896884e3 0x1c0c3ad815d82ba 0x90411f82710ece) (w 0xfb41fe843514c2 0x10a4364844294c3 0xe1420584071462 0x29961f683fd07fe))) (q (q (w 0xdb41b583e30841 0x14ec2d2880894cf 0x299c1a48a6494d3 0xcdc07785a10806) (w 0x29ae27c83ed07fe 0x291c536c3770885 0x28c435486c914ca 0x1684535804f01f6)) (q (w 0xfb41fe83ff070a 0x170c18d4a6b8992 0x296c0d185770416 0x12b42f585870caa) (w 0x3ec0de81bf01b6 0x29be19d83ed144a 0x12b4333820b0371 0xaac2e182d10aee)))) (q (q (q (w 0x161c18f832114b6 0xd2420580d901ea 0x29bc027805314ce 0x168420184f914d6) (w 0xcec19b83fd01de 0x29ae26483ed07fe 0x168453586a30e81 0xfb41ff833b04fa)) (q (w 0xddc1a84a6b8992 0x28c435486c90886 0x299c02780fb01b6 0x299407784030692) (w 0xff41c283370b42 0x13241f683ff0676 0x12cc2e44a6f89f2 0x199c0d185af0376))) (q (q (w 0xc5c2f585870caa 0x289407d80ff01b6 0x29c611482350676 0xc7425482b10aed) (w 0x199c2d782c90b92 0x102c06c80f50b0e 0x13c0298a670692 0x100c27c8a6f14e2)) (q (w 0xcec19b80ef0b42 0x8d426483ed07fe 0x29ac12087410452 0x75418240f594c2) (w 0x285419082ab05b2 0x26f420342b18282 0x9c44ff848f14c3 0xff421f83850562))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c51886a90c12 0x3642c386810bd6 0x16840a080f901b6 0x9c61f683ff0676) (w 0x90435184151359 0x50407c8a3104e2 0xffc19d83fd0b42 0x3d613e80f507da)) (q (w 0x1c6a138c5f513c1 0x292452f40f581ea 0x297412082350452 0x16842508a2b123a) (w 0x2fc13e82b187da 0x2912351c0f50176 0x28c4309840b00a6 0x82c16c8318948b))) (q (q (w 0x288c0de81a303b2 0xd4252ec0f101e6 0x291a52fc40b0752 0xfb43b9840b0752) (w 0x168452286a914a2 0x29ae05d80bf07da 0x5bc39d88ad0e85 0x29be07988ad8376)) (q (w 0x29ba538c0b710fa 0x68c5388a5f016e 0x184c2f586a90caa 0x2ec05f83ed0b42) (w 0xfc4564a5f8452 0x297c06d80530816 0x29ac05b83ed0b42 0x12ac16485c8915b)))) (q (q (q (w 0x292433181bb0ad6 0x18242f586550346 0x2ec05f80f301b6 0x236a52fc229046a) (w 0x29be35786630876 0x2794057c43b015d 0x29c602980fd062e 0x1dcc20583a90f8a)) (q (w 0x1684456891114be 0x29ac05d80bf07da 0x29ce1208740915b 0x2ec05f887d14a2) (w 0x19545398a5c94eb 0x36c30485eb0cfa 0x6ec17b809094bb 0x904029803f0ed6))) (q (q (w 0x102c1d48a6b0f8a 0x3bc1f685a114ba 0x2ec05f80b70622 0x3d435188ad14ea) (w 0x297c528409184fa 0x244405d80bf0b42 0x29bc538860894bb 0xea453582350452)) (q (w 0x2444888a5d0816 0x2ec05f83ed0b42 0x3d435188ad14ea 0x2ec05f82b08123) (w 0xe8c21b86ae8563 0x123c2038381091a 0x12421c0c3ed0b42 0x11644ff89ad0c2a))))) (q (q (q (q (w 0x36c51886090702 0x14c3e246158282 0x1dcc20580fd08b2 0x5041f685a10c2a) (w 0x2fc13e80910562 0x25fa048c0f50176 0x24438d40f58b36 0x2fc1d487c48123)) (q (w 0x260439d42b18176 0x10d421b843b0e86 0x12e230ac3ed07fa 0x2dc1fc842704d6) (w 0x15bc15a866084d7 0x25f4246873a856b 0x16842cd82f704d6 0xad42bb426b87da))) (q (q (w 0x9ac3a1843b0b5a 0x161c489861501e2 0x16842508a27123a 0x36c06c827d07da) (w 0x233c3a6426b90fa 0x166c2d981f30bbe 0x10d417b859b0f26 0x166c3cc8736856b)) (q (w 0xff404882b48973 0xcec3e283ab0746 0x21f406c80db07fe 0xfb42d0840704d6) (w 0x126408e89b88c2b 0x57c23785f9026a 0xc2c3b9c73b0d47 0x18543a1843f0e6e)))) (q (q (q (w 0xfb404883fd086a 0x68a30ac87d01ae 0x1e660dd81bf040a 0x26b41d183ab0569) (w 0xad61f685a1080e 0x1cec15a89bd0915 0xa5447a858f10f6 0x244077859b05ee)) (q (w 0x1aa407880b7080e 0x5bc2d083ed1462 0x2fc2f586550f32 0x9ac30a80f301b2) (w 0xdf215ac87d01b6 0x1d02456c447089a 0x1bec13388210a9e 0xeb4049873705d2))) (q (q (w 0x1f1403d83a30756 0x5cc15a87431222 0x180c32a86210f32 0x2fc07880f30bd6) (w 0x36406d826b0c2a 0xfb42d0887d080e 0x52a135c091094e 0xea41bc86450906)) (q (w 0x289420580f900ae 0xff4214891301b2 0x28ac13580910b42 0xfb4250891d144e) (w 0x1cec2d9887a80af 0x2bc3a742b58e6e 0x89c3b685b4875b 0x17342fc83310966)))))) (q (q (q (q (q (w 0x1d0c39d82e902d6 0xaa415a83ad0616 0xfec2bb8661055a 0x161c22b84250856) (w 0x247402b80bb1226 0x16842508a2b144e 0x9ac048827d07da 0x1b041d4866480af)) (q (w 0xe14214844314ca 0xaa61f683fd07fe 0x116407c8a311359 0xeb61f683fd0906) (w 0x28c4309805301f5 0x102c00283508c2b 0x19c451886150d42 0x35c3b9476d86f2))) (q (q (w 0x16841d4840b0616 0x1dce1f683fd086a 0xcec39b83ad0eda 0xff41ff8429070a) (w 0x6ea3b6c3ed0b42 0x14c205803f807e 0x3cc3cc487b81b6 0xac42f5840b0caa)) (q (w 0x2ec05f83ed10f6 0xab413988d48563 0x12cc25685cd0aee 0x2356212842b07f6) (w 0x179a47ac0910e6d 0x16242c7830b0be6 0x11542cd82f7052a 0xcc404985b49227)))) (q (q (q (w 0x4d42fc807b0236 0x1cec174862102d6 0x36c07880f30c06 0xec4205830b01ae) (w 0x11544f283a9074a 0x1d0c46a8911017e 0x5cc05b816f1226 0x9f43b680bb0562)) (q (w 0xb522dac5a107da 0x24762e785c70b5e 0xfec1bc84b30d06 0x23542da843f08b2) (w 0x23d448987431222 0x2ec158816f02e6 0x9ac02b876d016e 0x24413e83ed0b42))) (q (q (w 0x27844a140578e36 0x2460b585ff089e 0x110a135c30b13a1 0x3644a242b18d82) (w 0xe142ffc0db0b6b 0x1cf44ce87408edb 0x6fc47ac24111ab 0x3644a280130036)) (q (w 0x273a489c38501b6 0x1e3436d897d8b5e 0x1d0c4bfc43b0cca 0xc5c0cd8241046a) (w 0x6c48181bb037e 0xe141a589450026 0x273e2d785c89303 0xd4430683770886))))) (q (q (q (q (w 0x1acc35a86a70a2a 0x195432d8241046a 0x6fc0a08317040a 0x6c48181bb0f32) (w 0x244c4c0876d0026 0xff41ff83850e6e 0x3641f685a1080e 0x68a359c87d01b6)) (q (w 0x27c40c081bd03aa 0xc1418c49138f32 0x6040eb81d503d2 0x11042e5431993e2) (w 0x1d0c52482c90b5e 0x133411a83e711aa 0xc640dd81bf0336 0x193c48987371426))) (q (q (w 0x17ac2c386550d0e 0x1acc05f80f101e6 0x36c06c805704fa 0xfb42d0840710fa) (w 0x1ace21a879a8633 0x1cea4c0c3ed07fa 0x289619889d18bf2 0x10fc52ec30b05d2)) (q (w 0x6fc09d82270e86 0x1db4009801b1206 0x21f41fe83ff1302 0x122c15a498187da) (w 0x1acc1fd894506fe 0x1d0215ac3ed0622 0x133c37d855304ce 0x9f44f881bd0132)))) (q (q (q (w 0x89c0a88a24899f 0xc2c17484cf037e 0xdfc1c383890916 0x1d0c4f5844107f6) (w 0x193c489834b056a 0x3cc2f585870caa 0xc644c080bf01e2 0x21f420380d901b6)) (q (w 0x15c13e83ed0b42 0xc6647a8736856b 0xac6332897f0561 0x18ec30380ab056d) (w 0x15ac2e485150db6 0xebc26887430ae6 0x90411a83150562 0x168418c8737062e))) (q (q (w 0x6ec1028483080a 0x240c009801b037e 0x10a452183850b6a 0xfb41fe805707fe) (w 0x23543a140ab856a 0x145430689cf056f 0x1cdc18b8241046a 0x2ac3cc86550d6a)) (q (w 0x6fc0dd82051206 0xe142da80130036 0xffc02b8a4307fa 0x4ec52e40ab87da) (w 0x2ac0df82270906 0x16d4009801b1206 0xe1452182b500ae 0x2ae1f683fd07fe))))))) (q (q (q (q (q (q (w 0x3ec1d480551025 0x10a41c280ab0816 0xfb42d083fd07fe 0x25f2055c2b500ae) (w 0xf9c11a83158592 0x110c39b8a1314a2 0x1b04370860913fe 0x161c32789130c06)) (q (w 0x2fc05d85eb0caa 0x3cc212827d01b6 0xdcc21e845a8633 0x1b2c15a84250632) (w 0x2ac05f80bb0bd6 0x202a18cc05701b6 0xdfc24880db0bd6 0xfec2ff837306ea))) (q (q (w 0xad402b83ed0632 0x2ac07880bb017e 0x7ac2a9855c8633 0x1e40df80990302) (w 0x54452e812b044e 0xde41d283af05d2 0x26613e8435084a 0x27fc04c85b507f5)) (q (w 0x116a04cc0db07da 0x12421c4c37506e6 0xe244d683fb06fe 0x193c18c809906e6) (w 0x161c30986090d96 0xad402b83ed0bd6 0x36c05d80bf016e 0x26605580f301e2)))) (q (q (q (w 0x291430989f110f5 0x1b4c22d43198ca2 0x15c05f80bb0632 0x26420583a904fa) (w 0xad421283ed0b42 0x102c1d489ad0156 0x2ec04c8319056a 0x9f402b80ab017e)) (q (w 0x295a1c4c5a107da 0x102c1d4845b06ea 0x26418c86d3056a 0x15c05580bf0176) (w 0x122e1f685a104fa 0x6fa267c8690bd9 0x16bc16a81e903ca 0x21ec4f88a468aa7))) (q (q (w 0x19fc301864d069a 0x157618c86a90cf2 0x504248837f0679 0xc6434e848b0e6e) (w 0x15c05580bf0176 0xe241fd85a104fa 0x109422d438987da 0xc64369840b0752)) (q (w 0xfb413e80bf0176 0xdd422d448b8b42 0x1a7420583a9067a 0x168413e83190da6) (w 0x2ec24583ed07f6 0x1e6c3a1448b817e 0x6ec4f881bc8c77 0x8b447d88d68d67))))) (q (q (q (q (w 0x21a42f4480b8aae 0xc2c3a185f311aa 0x173c07b855290d3 0xe1c43484910b8e) (w 0x102c19e855d06fe 0x168413e83190d3a 0x122c4d683fb0622 0x102c1d483190712)) (q (w 0x2ac05f80bb0132 0xfb42d082b508aa 0x15e38d805704fa 0x204a04cc0131289) (w 0x102c07d83a90026 0x3de00980fe8157 0xffc1fe83ad0906 0x9142ab42b587da))) (q (q (w 0x9b450782d68713 0xeb639581770516 0x5dc14582cd1375 0xb343ee84ec8917) (w 0x5dc145826d0916 0x12842bb83ad0e52 0x110c1bb84270f8a 0xeb62c386810b42)) (q (w 0x5dc245c5c50515 0xeb4276c72913f2 0xff41ff838501b6 0x101c30a86e30d92) (w 0x21f406c83ed0b42 0xff41ff887d0eda 0x76c33f43ad87da 0x1b94399455385ae)))) (q (q (q (w 0xc5c145872d0df2 0x4ec39b813d0482 0x4c00d8903037e 0xff41ff8435075a) (w 0x30439443ad87da 0xeb602b83ad0abb 0xa2c0f6826d05ad 0x1ca44fc81771092)) (q (w 0x3642c386810622 0x21f43b6887d01b6 0x18561f683fd07fe 0xe1430a84ed1289) (w 0x36c06c83fd07fe 0x18562ae83ed10fa 0xb1418582a50655 0x6fc11387290516))) (q (q (w 0x240c1ff813b0036 0xeb430a80bf00aa 0xeb6077805707da 0x2aa30ac5a10551) (w 0xff2055ca430b6a 0xeb430a83ed09da 0x10a405544ed80ae 0xfb41fe83ff070a)) (q (w 0x2ae1d685a109da 0x242276c5870cc1 0xbb444e409185e2 0x15c2ae43998732) (w 0x15c39440ab8156 0x195426887988b6b 0x8143c6860d075e 0x79430ac1bb037e)))))) (q (q (q (q (q (w 0x2124145857304da 0x6c20281bf0b6a 0xffc21480fb070a 0x405f805507fa) (w 0xfb42d083ad0156 0x2ae178879280ab 0xce442543ad8b32 0xe8c4488798880b)) (q (w 0x17ac4d686550b46 0x36419d81771462 0x1684203887d01b6 0xff421e843707fe) (w 0x154a2dac3ed0182 0x6fc13681e5040a 0x6c424828b0376 0x26407f81410bfe))) (q (q (w 0xffc21e843f0b6a 0x36c39480c107fa 0x154e1f6887d01b2 0xc2c465891d0e69) (w 0x5041fd872b0966 0x78c07e85a50906 0x2914029887b0e62 0x182433c8a3114a6)) (q (w 0x16844ff866506f2 0x115c22c845507da 0x154c15a80bb017e 0x1242202c3ed080a) (w 0xa9419745b58282 0xc2c0a882f10be6 0x4fc13386f88bd7 0x173c2488733058a)))) (q (q (q (w 0x1cac2f587351016 0xfec1bf83870b6a 0x101418c8379135a 0x168415a80bf0176) (w 0x154c22b845907da 0x99e02a805701de 0x154c13380c10569 0x1c6c02ac05700aa)) (q (w 0x7dc483800a80af 0x260c085812b00c6 0x594067859b05ee 0x99e3a3874f0f6e) (w 0x1c1c38780f50e2d 0x296c120888e8633 0x15dc05685870c26 0xb6418d44058942))) (q (q (w 0x68c0ec81d50416 0x1e6402c823f0372 0x19ec32e861f095a 0x2b435086a90aee) (w 0xf420287c506a2 0xe142d084070347 0x129c21a80d704ce 0x21ac1be42678632)) (q (w 0x107c2f88165076a 0xc64133872d0e6a 0xddc21184270876 0x10d443e805707da) (w 0xc3c42842678676 0x1c2218cc5a50a8a 0x6c444643b580ae 0x90447c8539121a))))) (q (q (q (q (w 0xff41c286728363 0xd9a202c3ed07fe 0x1cfc20f84f907c6 0x1cdc19b899b0e82) (w 0xfb42d084070692 0x10141a583ab0746 0xff41ff8267076a 0x108e1f685a1080e)) (q (w 0x17bc0f988f705c5 0x16cc2d2899b0eba 0x108c3a3875f0eb6 0x10141d183ab0696) (w 0x99c21a85a1080e 0x1ca41f683fd07fe 0x66c107888c880b 0x170c1f3831b060a))) (q (q (w 0x2b42bb87370b5e 0xde433a868f0c26 0x108e01e84a10696 0x1d042fa81650f8d) (w 0xe8c1d5899b0aa7 0x16842118737140e 0xf41c2843507da 0xfb42d084070676)) (q (w 0x8a2f5c26710fa 0xf6c1b58367020e 0x164c2c8884506fa 0x13e429d84d90afa) (w 0xeac2d28a350eba 0x281c3ad83a10746 0x17ac39680cf0846 0x10d413383b5080a)))) (q (q (q (w 0xd241fe8385066e 0x21f42d08407007a 0xfb41ff833b094e 0x41e18586a28047) (w 0xba442a42678e1e 0x101614d8367819e 0xc4414d87f506cd 0x1fc420f879e86cf)) (q (w 0xc4413383670e5a 0x21f406b80570046 0xfb425383fd086a 0xd9e230837c8047) (w 0x1cec3a180f50e51 0x17ae30880dc8847 0xd442bb86a70d55 0x6e22ffc377084e))) (q (q (w 0x75410586118302 0x170c1f3831b060a 0x128c32885770b5e 0x1a4c34e869b0d0a) (w 0x251419e834b015a 0x187e01e83851026 0x10ec3c682c90561 0x1ad418a860c8563)) (q (w 0xd2c3cc8655062b 0x81411a82410562 0x4c00d81bf0376 0x1cdc30f865d870a) (w 0x10ec01e83ed0b42 0x101c1fe83ff0846 0x8c43e83ed0b42 0x1d0c25c87288047)))))))) (q (q (q (q (q (q (q (w 0xba44e8895e8c3f 0xa6c3fa80cf1346 0x10d4330c7290622 0xff402b87090046) (w 0x66c3c6402387da 0x26c4331467b8696 0x281c37381b08cff 0x1d020d8c2290cea)) (q (w 0x9042adc7430ab6 0x16c415782b28d0b 0x68e33a81a30567 0xe8c1d5899b0ab5) (w 0x168439b86850346 0x16842038385086a 0x10fc21b887d07da 0x68e02b87290676))) (q (q (w 0x204c31c800301b9 0x156e21b8385135a 0xe8c1d5899b056d 0xade21f803d0ab6) (w 0x129427a878b0979 0xe8c1d587311336 0x1cd43978599082a 0x68c39b82b70ab6)) (q (w 0x101c01e833700ae 0x10fc43e83ed0b42 0x1ca40b184048347 0x10d402b84a70e12) (w 0x10d431d42b78346 0xeb43974405887e 0x68c15b84050e6a 0xffc011843f086a)))) (q (q (q (w 0x2412011c3ed07fa 0x5c0df41a3801e 0x1edc24b42b7801e 0x17402643ad8e8e) (w 0x17d444d86fd010e 0x4640cb800b075a 0x5c15b81fb0376 0x11bc526800d001e)) (q (w 0x2dc3a3870b02b2 0x101c1a480d7086a 0x17643e83ed0b42 0x16cc39d85f11005) (w 0xeb62fa87c6832f 0x90438485530e75 0x101621a8a4d056e 0x1c3c37b815d0e29))) (q (q (w 0x154e27c89b482bb 0x198a2d8c30f1111 0xb34145422b8456 0x794145463b82e2) (w 0x7b428b46a182e2 0x1a8e0bb86910516 0xfec36887f70da9 0x1ad632b87988d4f)) (q (w 0x1b460dd86630cf6 0x1d0236ac4151025 0x1ef43ae46e58f02 0x14ec25289b28dcf) (w 0x5d449946f789e6 0xf449946f9807a 0x6fc2f583e68e0f 0xa2413687070026))))) (q (q (q (q (w 0x25122f5c03d0df2 0x1be61c2817502ee 0x1a4450785c505ad 0xe14304867d128a) (w 0x101c01e83fd07fe 0xa2c43e83ed0b42 0x1c1e144826d0ae6 0x1b4433c843b05ad)) (q (w 0x6fc35082050c0e 0x9b438380130376 0x17ac37c82890516 0xf41fe83ff070a) (w 0x21f41f685a1080e 0x132c2a886e68cf3 0x1314283851b0bfe 0xcdc21a873d0b32))) (q (q (w 0xfb42138577093e 0xb140bb816f0e86 0xcf2213c229059e 0xe1422186c50d32) (w 0x198c34b833c8997 0xb3c26584270bff 0x5c40bb8385058e 0x1a4c1a584a2884f)) (q (w 0x170c2bb833d1026 0x1e4a1a5c3850996 0x1d0c39b873d0b32 0x10d41f6834b0876) (w 0xa1c0bb8427058a 0x19e4001826f0512 0x101c01e83fd07fe 0x8c43e83ed0b42)))) (q (q (q (w 0xbc439b442780ae 0x8e411686628997 0x110421d86ae8473 0x8ae11b822a8cf3) (w 0x8de28d84ff0981 0x8ac10289dd0375 0x29b2362c6090cc6 0x24c12446e786e6)) (q (w 0x1f7436281b88df3 0x15dc26681b88e0f 0xb4c16b86b103ca 0x19f6304867d0e0e) (w 0x15c358c0c31265 0x101c01e8427014e 0x1db643e83ed0b42 0xf43c0c0a71265))) (q (q (w 0x21f41f685a1080e 0x6420283fa8f17 0xfb421380570f16 0x153c12444058eda) (w 0x6d60da84ab0126 0x10d402e866104cd 0x15c3c5801907f6 0x21f41f680d7084e)) (q (w 0x251202ec4050eda 0x9261fe83ff070a 0xfec133c3870b9d 0x1016304867913d6) (w 0x1a6416384a30d59 0x105419e82870d26 0x17ac2ad800304de 0xfb42d08407007a)))))) (q (q (q (q (q (w 0xfe421e843710fa 0x251404c8a10884f 0x15dc36a86aa8957 0x5c434182d7055e) (w 0xa1c144869d0d36 0x17ae001826f067a 0x6ec13682050da1 0x12ac0ba86a10512)) (q (w 0x109c2f589450132 0x1684203803d07f2 0x10f421b887d07da 0x12ae05386b0884f) (w 0xfb42d08407007a 0xffc34cc87d0bd7 0x1222213c3ed084e 0x29c061894506fe))) (q (q (w 0xf421383fd07f6 0x21f41f685a1080e 0x27a2213c05700ba 0x30c4db83a306fe) (w 0x10fc1fe83fb0912 0x21f4203803d084e 0x109e02e83ed0b42 0x1cbc39a89670e65)) (q (w 0x5c0df82410d0a 0x10d402b8a4d001e 0x109c011805d087e 0x1a14213861e8d0b) (w 0x1a1602e843f086a 0xfb41fd80191499 0x109c01180570d43 0x276c39944278d0a)))) (q (q (q (w 0x26f44fb86a28d0b 0x1b1435486e3103a 0x184c2c387070cce 0xcec0f6826f04da) (w 0xa24145843d087e 0x5dc1fe83ff0d22 0x101c43e803d0d32 0xfb402b805d0b42)) (q (w 0x19bc47f4699884e 0x1d0a337c205007a 0x19bc120873712ea 0x23f40dd84a10a0e) (w 0x3c00b8179144e 0x15c21a843d149a 0x1a64011842700ba 0xfb42d0840710fa))) (q (q (w 0x1ab614d828c8cdf 0x19bc1fd833b1499 0x1a64011842700ae 0x10fc350442787da) (w 0x8c02e8057084e 0x17bc3ae40238d32 0x109e372805d8be2 0x19be39e89270dc9)) (q (w 0xae43e64699886a 0x7d42c2889d1012 0x166427f8237097a 0x17bc2d988790a36) (w 0x1d0419b845503eb 0xfb434c83fb0e7a 0x1a6620f895a846f 0x8de01182370e85))))) (q (q (q (q (w 0x1b8422c86c30dcd 0x18ec2fe851711d6 0xfb41fe86910852 0x56434c451782ee) (w 0xe401f46b18e76 0x11543588708807f 0x1cfa02ec05d0e82 0x27fc3048a2b14d2)) (q (w 0xfb42f786a70672 0x30c02e874108aa 0xd40dd405d817a 0x17602e87428d4f) (w 0x145e02b80230a2e 0xfc205803b0d4d 0x8de28b8236807f 0x1ee228bc15313c1))) (q (q (w 0x1cf42cc851b0996 0x10be3a0842f0e86 0x9bc35186090dbd 0xffc14485fd0676) (w 0xfc02e817707fa 0x8c11b842f02ee 0x1761f680570b42 0x155c365848108b5)) (q (w 0x18ec1c288bd0ce2 0x292c1fe83ff0852 0xe1c2ab42378482 0x19c6409837f085f) (w 0x12641e388c10aad 0x904384859902b2 0x1cea351c73b089e 0x1cf422a86a30be2)))) (q (q (q (w 0x10bc1bc46a38e86 0xe1c45e425b84b6 0xa0c19084850aae 0x96c4db803f02e2) (w 0xfb411b82411496 0xfa12dc4570b42 0x120c4db83210506 0x292c12d83fb135a)) (q (w 0x16841f682370482 0x17401180570d46 0x96e3ee84d2846f 0x1cda217c44f092d) (w 0x141c4a8444f8be6 0x132c0ab88e50662 0xc2c2f485330e12 0x1664227c44f0e6e))) (q (q (w 0x15c3a184550e7a 0x8de11b805d0046 0xcec1c5826f0c25 0xff41ff86910512) (w 0x24cc205438b82ee 0xcec13786918752 0xfb41ff82890716 0x9b4383438b82ee)) (q (w 0x10ac2bb850b0d47 0x1f141bc84a1121a 0xce4499840b0752 0xe2c4db80bd0186) (w 0x16841f68177007e 0x10944ff84428a17 0x1b2428583fb0bfa 0x30c05e89b70c12))))))) (q (q (q (q (q (w 0x8dc0bb803f0716 0x15c1f685a100ba 0x14ec505405d8046 0xde45258514846f) (w 0x184c11486db0a17 0x5d431d86d70c06 0x17f6143826f0516 0x6f436d82290c0d)) (q (w 0x266c01a803b0a2a 0xea41d283af0816 0x9b42e485fd1026 0xa2c14381750ade) (w 0x17f62d082cf0c76 0xcf2353c26f1289 0x66c26b46b18d3a 0x19a419e86930946))) (q (q (w 0x15dc4f283af0d62 0x5c416585c30696 0x16843538289050e 0x10a41fe8441087e) (w 0x1cea353c3ed07fe 0x1d040ae87f5075a 0xcf434b82390456 0x102c01a803b037a)) (q (w 0x168413688130752 0xcf434d86aa82bb 0xebc01d84d70457 0xd2c40985770816) (w 0x1a9c0ae82870b86 0x17f421f84350b42 0xffc21483fd0882 0x1b4430a415d87da)))) (q (q (q (w 0x15cc13682d3040a 0xa2414581bb037e 0x57400081750026 0xff41ff84290882) (w 0x25120aec3ed0b42 0x15bc1fc85cd070e 0xfb4140803f04fe 0x19e20ddc0bd0186)) (q (w 0xfb401f86090d22 0xfec13fc0bd0186 0xfb42d082810376 0xe1c28541bb82ba) (w 0xf9c05785490b9e 0xa0637182cf11b6 0x1c2c3a387f50d31 0x129429d8a028697))) (q (q (w 0xa0c2e743ad8b4a 0xb2c33e87c48a17 0x24cc202840b0506 0xa0419e837306ea) (w 0x30c4db85870d3a 0x16841f681bb017a 0x1cfa140c15d07f2 0xd2c18585e70b4a)) (q (w 0x8e428a85ce8697 0x128c37085770b5e 0xcf4349869b0d2e 0xd401d81bd09ae) (w 0x27941d483af0816 0xa0c0b883f90186 0x2bc13383ed007e 0xfe4140803f0506))))) (q (q (q (q (w 0x5742d083ed0376 0x8e602b802300ba 0x173c133c3871025 0x8e422c8457080b) (w 0xfe4140803f0506 0x8c02e815d0186 0x8e62d083ed00ae 0x18d41d480dd0815)) (q (w 0xfb44db800706f2 0x2792003c0bd0186 0xa062208425087e 0x1a2c0a383050639) (w 0x76e33381db0c86 0x173628a86770dbd 0x76c2d789cf0aee 0x6f426b823f0452))) (q (q (w 0x102c4cd80350076 0xa041d483a5075e 0x110421f85a107da 0x15dc2e685c88bfb) (w 0x1cec2fa834a8b9b 0xd2e3a085cd0b56 0x198c08bc2ff022d 0x15dc33b86890c7e)) (q (w 0xd2c2a7822d0b82 0xd401d81bd09ae 0xea41d283af0816 0xa0c00385fd0502) (w 0x1094220827f02e2 0x6ec11c83fb087e 0x15c2d0815d017a 0xfb402e802308aa)))) (q (w 0x15dc28986a282bb 0x102c3e284a1121a 0x1c49983770856 0xfc1c580c3017a) (w 0x16840ae81771222 0x174011805707da 0xbb 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,2393559569042402349378698727301126),(14,8412530502476195242009),(15,6789194545579405975685),(16,846777897163235461),(17,756661918311833641),(19,120411020517574),(20,108313439240333),(21,9002857885867424759941),(22,8560316189676816998536),(23,604186074354943536044875022504),(31,35667148993257142550298631),(35,113260906021007),(42,756661917841694745),(43,92365956767769),(46,756661917841793065),(51,689131017068421254),(71,1031448024155627655),(72,9335079445722031464596),(76,3689691126247949672454),(79,72845455256526777146785932),(85,139104597278913),(87,8389353532),(89,12081062043),(90,14429888659),(122,16980385973),(123,310765968152494085),(131,123709823656086),(137,7969822201690503454853),(139,6450504489018946349733092023222290),(143,1126021967399051411),(173,7121298999747664085137),(188,3837377657284981858309),(189,454892702778163205),(198,8389271629),(201,1071978770998018193),(203,16980025440),(209,468396903785209861),(216,1382806832868098009156628341257041929551814662),(217,633901773785923822537653264552),(218,1863596898966022293264608860182180866821342892512690421772),(237,237704134801232273419974934544),(243,2515298598550983041090666382344268),(249,1139543211641372853),(250,1139543212245631172),(251,125355601207437),(252,604184865318294815096062640276),(253,67103500276664964442407060),(254,1067474069577007252),(255,34638508965932),(270,8301863588420205617300),(272,1040455223679320279),(273,77380476935390587122335950),(274,131957436235919),(277,3763586205430411993092),(283,1153058959735447742),(285,2271852729299684337512623165022254),(286,563012080190726176),(289,68725987065888),(292,3689718120907678990340),(295,106115355779217),(297,132503299301521),(301,19608344260406572436115033634510094340),(302,132506654875825),(303,8523395679932774531204),(307,4021840617514677608452),(308,8855513613009849483408),(309,139103724880065),(312,1085491220154384544),(313,1751932144374407186),(317,9335097462319832473764),(326,846777897163456660),(331,101167217877125),(340,307044796596655691682904440836),(344,20771459311631945009401993755758018604),(345,14905527725537117085744),(346,436901396495933460),(347,468400752277233669),(349,9298023808193998979227),(352,1139534415548293293),(365,1031430430090764457),(369,139100905971886),(370,16980091054),(377,12685058222),(378,1139543211775811765),(381,135255903944891),(383,21341143103),(384,288265014862004268),(385,122060287959175),(387,12953575596),(394,973058653942692927491902128172),(396,140754468790447),(416,972890232742617221),(419,126459138875433),(423,62128917159968),(431,1085473625417883808),(435,123710025089228),(436,138554573168781),(444,224306412503116),(448,1783478785061609504),(452,4169450606598088564753),(457,77379554463061318557016224),(458,1080994217999245484),(459,14497276039),(460,9445840983753674465470),(467,35667149065323536439697440),(470,132506655170726),(474,92369178132567),(495,9445818456959444689056),(496,8892253978219376681096),(499,1819489987478298665),(514,309515236361441710868754038788),(519,999917878962077846),(522,463924093772251215),(529,8322285620),(531,1139536614570983520),(532,6376087572),(535,9445872500154973225120),(551,76473561101594512224419864),(558,427891448395448396),(559,1139534415481462938),(564,15101255815),(566,1153045214162182304),(569,16980336855),(581,4612176961917619044372),(590,114905475432480),(593,213861857525859),(597,238703975933845510),(604,139102986346560),(608,1062977070777794724),(611,131401304367238),(613,16980090944),(615,619044376771806551929703432272),(623,1071984270166769830),(630,2140056527769685770244),(645,4612172457768235868181),(648,8389435469),(651,1153054010859307228),(664,633901471333153050184327495884),(676,563000534513369133),(681,132506654916774),(685,247617327739647426152984928262),(686,12079800341),(691,1153054011328946352),(694,68725651431484),(707,222652312633348),(721,19608202258776616674080447321509773316),(728,999895335282327697),(730,436899746759057433),(731,139104395632813),(734,74357940935341590908985522),(742,170161456581006614329744240305647215067180),(749,77380587633871626241040558),(750,1153060608667254972),(752,32989308690457),(756,140753462083774),(757,3468379728163645874197),(767,30225949706245196432637956),(769,213856219611140),(770,1126035162746544318),(771,213858904293420),(772,218254266122244),(773,50581091942420),(774,216057927548972),(775,982961267783963183702539141138),(776,5922721126019523290836145675747332),(777,224851335888900),(781,3252489),(782,3318025),(783,120954601078836),(785,3285261),(786,3318029),(788,3252501),(790,3318037),(791,1159777600484875861610389310281839626846117892),(793,14967062732),(795,833250047998459944),(796,3350807),(797,292763115857453076),(798,3219739),(801,3318049),(802,3350817),(804,3219749),(805,3252517),(806,3285285),(808,3350821),(809,3186983),(811,3252519),(812,3285287),(814,1393938148990100345663326190941293293038780421),(815,1801471740275482642),(816,990898031162032180),(817,217707194990636),(818,213861052039244),(819,222105241501740),(820,224854020571180),(822,3285297),(823,139102985781348),(824,279805884639560104079702491140),(825,4575224926977527496780),(826,222657145061452),(828,217711691669582),(829,2089311044680134223620899460161575),(831,3763397025106856566790),(833,3350845),(834,633901773896608793328048013364),(839,3350847),(842,3219781),(844,9445818456959444320409),(845,3318085),(847,3187015),(848,3468402264855359455253),(850,3285319),(853,222108194734179),(854,7121289988698641997972),(855,217709342736460),(857,722988418703555085364703068164),(858,119989724978908981572468742),(859,139104395911358),(860,132504104640657),(861,56631627014151),(862,3318097),(863,4353900032388327940143),(867,3318111),(871,604183958513249628683049336892),(876,15101321420),(878,8892344072204706979976),(883,1567320846489067599),(885,9445818463007429943472),(886,9445818463007362384041),(887,508942496181780497),(888,16107995241),(889,131956831232101),(890,77380144826437215941165225),(891,132506655170758),(892,413801968990553399821884927436806659604488),(896,1918569482702643314692),(898,9445872511701120458959),(951,16108011625),(952,846777897163497605),(953,7120875610248755929108),(954,68726725247044),(955,8523332619641111781512),(956,8302025743848535761056),(957,972895731106570438),(958,29139205824534),(959,140753462083795),(960,108099036849946628),(961,6174728212),(962,1013428677843796115),(963,118761685926041),(964,84122774159492),(966,3320765255823988736044),(967,7969862735735947444360),(968,4353927054535982620742),(969,1139544860908855484),(970,680108420758126662),(971,1085494518689226902),(972,88859885123832280323784710),(973,139102986444981),(974,8302034753247350628512),(976,123709488111800),(977,12819316908),(978,508967237945262128),(979,6174761028),(980,1049444273005002792),(981,9003074083391570215081),(982,106115288473640),(983,101715093749800),(984,101709120864280),(985,9076843046387410722982),(986,127008022667411),(987,977386682524106816),(988,1153060609204256956),(989,68725986951200),(991,1026943867390058592),(992,9113790554088039424148),(993,106115355779241),(996,16980304065),(997,9445872508951536042172),(999,1098981675520925843),(1000,77380144655278989490192553),(1001,118210855846020),(1002,140752388104376),(1003,1153027619828400281),(1004,4612194980714980483113),(1005,1153060609606779061),(1006,31131979875570177766735876),(1007,101716973527080),(1008,101715093651496),(1009,1044953874564694152),(1010,105015844151461),(1011,9445872508950931939516),(1012,1153060609002676412),(1013,5839028244),(1014,1080989265095893016),(1015,132506654974145),(1016,6641553030194527731764),(1017,72846340790327503502999688),(1018,88520954478656),(1020,77380144857966262831538351),(1021,1013428677844189334),(1022,9335052421375286984858),(1023,4563820564),(1024,1153045214162190489),(1026,972861642219094161),(1027,7969822190145161461893),(1028,1153060609338491102),(1029,2535581007550171765673003395219497),(1030,1153060609338359998),(1031,623995533130310267332200071364),(1032,623994324093810174514053849224),(1033,3689754181594427990020),(1034,4612235515313066311762),(1035,76473561146694288360972484),(1036,76473634987712128386293907),(1037,73753182904656193364131922),(1038,3837377660034230853670),(1039,76473634987712128990462130),(1040,131956697178221),(1041,633898146676441616215547707565),(1042,9445818464106941382829),(1043,16845750444),(1044,563017031214440493),(1045,508960090515251217),(1046,130300517498972),(1047,1153027620231151800),(1048,999903583431557270),(1049,563000535318700052),(1050,68727664730189),(1051,9999974468),(1052,1040433780048076967),(1053,68726725246996),(1054,563000535318700057),(1055,4612172464368527114300),(1056,106115557138606),(1057,68725986852924),(1058,14765744338),(1059,53332488609824),(1060,29140413874201),(1062,135255903920318),(1063,77380587633869974691815598),(1065,563000534983155732),(1067,9445818464106941358256),(1068,604186074244114431924260602004),(1069,999912928475087002),(1070,8117414164280642797713),(1071,68010268680583497577545748),(1072,68009198656824039009681556),(1073,12953559214),(1074,1153058960070942913),(1075,828761847171096613),(1078,77380144799408473029337248),(1079,563017031214735420),(1080,846777897163456665),(1081,1126004373065261234),(1082,9076811512942943682758),(1083,105014636109975),(1084,9445872513900143747260),(1086,6308945942),(1087,1044962122512277639),(1088,1022418282630906004),(1089,9445859000898815402159),(1090,77380587521266241387331744),(1091,131956697014313),(1093,9445840983753674317996),(1094,4353927054535982620710),(1097,6510305348),(1098,6494006103054195196039),(1099,4612172464368527310884),(1100,139101174472878),(1103,37783101318059662709923844),(1104,1153054011261960364),(1105,9076843046387410346119),(1106,1153056759436656812),(1107,373841655125557252),(1108,105563921317904),(1109,37387422310420),(1110,15101305038),(1111,4575067281746565644332),(1112,387322213545590788),(1113,12148129964),(1114,16912228445),(1115,508942496047636512),(1116,77380587633871627382005948),(1117,119861197504711),(1118,37480722248671019093557292),(1119,68726725247067),(1121,77380587588827933520355534),(1122,36876591420795475506798642),(1123,118761685926095),(1124,76171551048213166906933438),(1125,1139545960554700990),(1126,15436906601),(1127,1067415241476603984),(1128,1040453574210543766),(1129,4169450606599095320655),(1130,139100368535652),(1131,37782916774043436552929324),(1132,972895730905170070),(1133,68725651284027),(1134,4612194982366664204324),(1135,1126030763626258622),(1136,8560329705973257404550),(1137,1085464277958140037),(1139,140750441906352),(1140,1044953874766020741),(1142,5839044630),(1143,1139543212782264511),(1144,4132476041012858945552),(1145,309520677154868823049275588645),(1147,1153058960071073967),(1149,68725651152941),(1150,3984965149810598518789),(1152,1139545961830138078),(1153,22542136057861),(1156,2324523968508660645906),(1157,292185285143143903719556767776),(1159,3726656676937343221764),(1160,68726456885325),(1162,15435898981),(1163,1643868844672458756),(1164,9445818460808339390640),(1165,1031423831812808851),(1167,1153054011261960382),(1168,33853944789819434383802372),(1169,1071984270166999255),(1170,132506655146199),(1172,277331515718272871215120556093),(1173,28110071226967416541208582),(1174,8892375587506359509128),(1175,55531511422981),(1176,563017030878896181),(1177,108099036648620036),(1178,9002857884217955917977),(1179,9445872513900143747292),(1180,77380144830940816776732848),(1181,1080989266169634856),(1182,1139541563112169662),(1183,508960090381090833),(1184,9445602263833815384224),(1185,633901773527669423098173849748),(1186,3689691126247949647876),(1187,9334921800491338236064),(1188,73753367372096930460377261),(1189,10268876934),(1190,9003074085041173471396),(1191,99515802632324),(1193,1076457625304793192),(1194,50583038238745),(1195,12147925126),(1196,563000535318634528),(1198,9445818456959444770976),(1200,436884899660742676),(1201,1153054010657718447),(1202,9445732869321916678294),(1203,139104396026076),(1204,8892344075504718184593),(1205,127558852821199),(1206,8449455562006065258644),(1207,1153058959735447774),(1208,1013430876867518624),(1209,1153054010859184318),(1211,9445818439364708212889),(1212,8449478083853298245780),(1213,139103590424749),(1218,139104731668655),(1219,828755250437578897),(1220,436884902143926289),(1221,9076798001593970114695),(1222,9076770979996205637767),(1223,8302034753247350726816),(1224,1031430429688012948),(1225,9003056070092773687460),(1226,140751515803838),(1227,1139544861982818492),(1228,1071984270166909094),(1229,4169459613797343305769),(1230,139104396026037),(1231,139104395911343),(1232,1062977070777794597),(1234,68725986967620),(1235,508960088569397265),(1236,8892375602351109079176),(1237,7969822190145161576583),(1238,224306882388046),(1239,7969822195093433688214),(1241,1071984270166999238),(1243,224853684822022),(1244,15101280465),(1246,1468229559052197894),(1247,1382806832369576643701433305282202998367371268),(1248,75566940595959759276490774),(1249,132506655170775),(1250,139104396042430),(1251,42041906573247772561218232999414726688),(1252,626473226744648405331644784657),(1253,74357719556396108056346774),(1254,68725987008532),(1255,68726724984891),(1257,6789163015433339715732),(1258,7969754636150751019156),(1259,436884902009765913),(1260,1044953873960206407),(1263,1139545961628704990),(1265,54429382639636),(1266,432397797070323788),(1267,999919528229519510),(1269,309515235992452785096099938308),(1270,1918569481602930360324),(1271,6678482550991082406036),(1272,10773348927599706152964),(1273,65289927187903518518485139),(1274,9224480049371601682607),(1277,563017029805154349),(1278,9445872508952140120269),(1279,1783478785128718412),(1280,68725986967572),(1282,9076870068535266394247),(1283,3763541157889266212870),(1284,13221199892),(1286,7969682573058617966726),(1287,468429893160902701),(1290,436884902143983641),(1291,8389492827),(1292,90713736257586),(1293,279808000370424894123485380652),(1294,563003284097769497),(1295,37387422310425),(1296,8389353540),(1297,3837377666631099293704),(1299,468429893160738821),(1300,463926292795146247),(1302,68726725271643),(1303,423388948346445849),(1304,1842020078028251140),(1305,13221158932),(1306,4612194985665400447056),(1307,56631627538439),(1308,815244452025278614),(1309,6678482550991081947223),(1310,4353900032388126728239),(1311,1787958190533656582),(1312,4353859491194313760790),(1315,98531291680769657035685929),(1316,170160791561298624937500849181996668329990),(1319,1139545960756265150),(1321,1012670619247540833861540921348),(1322,563012082808234032),(1323,15052993576341768601604),(1324,3837386685925183266823),(1328,807172572689305748030863581190),(1329,292182866996307241781923774486),(1331,72846340884910794071015560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2075409,get4 s2075409 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2075409 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cea0aec6590f31 0xe144f2417788b2 0x1cf44cd84268377 0x6ec1d283af0e86) (w 0xffc0118429086a 0x193a0ddc3ed07fa 0x8e619e822d8d36 0x102c01a803b0d66)) (q (w 0x204c13fc0010752 0x6ec30f42818002 0x1741f683fd086a 0xd2e12089c68377) (w 0x166c33785b3089e 0x10d424084830e52 0x1d0c22a83ed07fa 0x17401180570376))) (q (q (w 0xe2e0cb87288377 0x204a213c2b70ce1 0x174211444f8032 0x235412084268847) (w 0x19ba213c45708b2 0x120424185b30696 0xfb421383fb086a 0x251a1a5c7290b36)) (q (w 0xa6c18582eb02ae 0x1ca41a587090e6e 0x15c0dd84230e86 0x12f202bc05d0046) (w 0x218419741bb89e6 0x6ea1a5c29b02da 0x9ac39841bb894a 0x644f6426b8e56)))) (q (q (q (w 0x6bc2df80568847 0x17f61af8740884f 0x197a30ac1eb0301 0x19342518577055a) (w 0x28b405786150c8e 0x6402b844f0856 0x17413f803f000a 0x16841f681af0046)) (q (w 0x1a4c25185768c3f 0x10ac4f5833d0152 0x8c2d083ed089e 0x187c00c81af00ae) (w 0x128c3c08a408947 0x15400c80230c3e 0x128e1f685a1035e 0x102c01d80350d65))) (q (q (w 0xfc4f88a470c3f 0x1e041a8840a8cb3 0x1b3432486a50cb2 0xdcc1ba845b0d96) (w 0x1542d083ed0946 0x640d7805d0046 0x128e14d870886a3 0x199432683a90c3d)) (q (w 0x406286270c56 0x384005461f800a 0xccc10c88408cb3 0x17e414d816d0696) (w 0x197e05380c48697 0xfc52c864d13e1 0xfb406289ed0c56 0x6bc02a805d0b42))))) (q (q (q (q (w 0x1cdc25185fc8c9b 0x1244405813b0e52 0x2694227837f070e 0x17402a83ed087e) (w 0x6bc011845708b2 0x1c3a2fec1af00ae 0x102a0afc15702be 0xdcc1d4827f0f02)) (q (w 0xdce2fa869884ff 0x58c430834b0bd1 0x1cec384834b8bf2 0x15439487370946) (w 0x6bc011845500ba 0x217a251c5fd016e 0x4741be87b707b2 0xea420580d703f6))) (q (q (w 0x11542d089e50742 0x110421a80230852 0x17439580cf0e8e 0xfb41fe843f0fea) (w 0x1c2c213874f0946 0x1c22213c1af00aa 0xfb41fe84350cc2 0x109c0d7805d00aa)) (q (w 0x1f52213c4a3139a 0x107c24b44a38bf2 0x6bc21380568bfb 0x19860cd8a46884f) (w 0x186430b860d0d3e 0x6fc3c080590816 0x6f230bc03f0372 0x29c02c840b0cc2)))) (q (q (q (w 0x187431680c5000a 0x191c327869f0c0e 0xb4418b86170302 0xe1c24885cf0286) (w 0x17402a844f06fe 0x236c011845708b2 0x6421381af087e 0x113e1f685a1134a)) (q (w 0x18340c0819b0371 0x19241f385cf05a2 0x279436586c7070e 0x174011835108b6) (w 0xfec00c88db089e 0x185e1f681af084e 0x19a430a82290371 0x15dc52b84cd0ca2))) (q (q (w 0x29c05489fb0816 0x19341ba842b145a 0x8c2d083510c2e 0x6446d844f00ba) (w 0xfb40d7842707f6 0xfb41fd801904fe 0x17401180550b42 0x1c04531427f835e)) (q (w 0x15402e85a107da 0x6bc0118425089e 0xc5431843518882 0xea4205831581ba) (w 0x8a411a82410562 0x187c1a88003056e 0xfb413f84250882 0x15402e80230b42)))))) (q (q (q (q (q (w 0x9fe2278427035e 0x8ae2e1822b0aed 0x8ac26b819b0bfd 0xebc2058933015a) (w 0x168414089e50752 0x76a115c2d10592 0x6020edc229047e 0x19fa0c0c1b90472)) (q (w 0x76c18d81810416 0x17220c0c5cd0b5e 0x604268856b1242 0x1a1c34a833c8303) (w 0x75411a831b060a 0x24cc056818103ae 0xe941d7840b1336 0x168414089e50752))) (q (q (w 0xffc02a805d0456 0x11044e680230852 0x109c1f6827f07fa 0x90418a4181835e) (w 0x6fc2058229046a 0xc00d80130cba 0x11041ff8281139a 0x109c13f842907fa)) (q (w 0x6bc02a802300ba 0x15c0c085a107da 0xd42054057835e 0x219c2e74181837a) (w 0xb520eac509112e 0x1afc0dc422b941e 0x144c13fc67b0f1a 0x16bc11585cf0966)))) (q (q (q (w 0x102c50384a10aee 0x31400280a70152 0x27fc1bc86290d06 0x115c4d2833b0672) (w 0x1742d083ed08b2 0x15c0d7802300aa 0xea413f8a068503 0x144c01f87010816)) (q (w 0x172c2e785af0966 0x15402e8023015e 0xfec19d8911035e 0x9fe02b83ed0b42) (w 0x27b2115c5af0455 0x12a401f85770152 0xac62158a2d0966 0x12cc340822b0b8d))) (q (q (w 0x31401f862d095a 0xea420580a70f02 0x15413f82b113ca 0xa040d7802300ba) (w 0x16841fd833b1222 0xfb41fe805707da 0xa0621289e48457 0x1ec0a481d90df1)) (q (w 0x188c336864104e6 0x189c315862911e6 0xd4062803f037a 0x102c05387810076) (w 0xa041d483a50762 0x45a139c5090a26 0x195c31e860d0d12 0x128410287990caa))))) (q (q (q (q (w 0x5e451381a30ae6 0xc000800f002e 0x20fc2e0851304e6 0x8c21285a107da) (w 0x17402b843f0882 0x8ac1fc81af00aa 0x5e60538a62822f 0x8c21285a107da)) (q (w 0x6bc115843f0882 0xec01a81bc8347 0x52420581d9036a 0xec41d7807b05aa) (w 0x1a0432083a9074a 0x18a433286230cda 0x27b4313862b0c5a 0x12ec0b981a3018a))) (q (q (w 0x45c2e288fd096a 0x8c21285a107da 0x17402b843f0882 0x8ac1fc81af00aa) (w 0x289c2508798822f 0x314000800f002e 0x68e2e088c48293 0xcba0dac7730e6d)) (q (w 0x2794011420585d2 0x8c21281b5035e 0x8ac21f81170882 0x262402c4117835e) (w 0x66c44681bd041e 0x3143178669000a 0x186c31483e705a2 0x19d446d833b04fe)))) (q (q (q (w 0x26944e689ff06f2 0xfb422c8457087e 0x15402e80230b42 0x66e0d780571222) (w 0xf9c1d481990301 0x189c31686650c0e 0x5e40c0c0c513da 0x9fc19d82d10562)) (q (w 0xfb43c183fb11b6 0x17401180550b42 0x66c0d780571222 0x33c20f810a8333) (w 0x6d609d87290e12 0x6e4027820b063e 0x196c1f386670f32 0x1640da80968457))) (q (q (w 0x1ad204bc1bf009e 0x8a411f866300b2 0x1874312807b012e 0x172416482d10456) (w 0x16619d84b70ad6 0x4ec38483730e81 0x16bc2e181db0642 0x1640b984ad0aee)) (q (w 0x35c05681a30f22 0xebc2058a350e76 0xa041d483a50762 0x1542d083ed000a) (w 0x2444011845500ba 0x45c0cc819b035e 0x273c0ed405980ae 0x170c3078662812f))))))) (q (q (q (q (q (q (w 0x12cc11480970592 0xfc51181bd095a 0x102c499803b006a 0xcec02c89e50752) (w 0x15402e85a107da 0x10940cd80571222 0x6bc01181170332 0x10942d0817880b3)) (q (w 0x18a432b8148812f 0x3c0ae8634815b 0xfe01f89ed01ba 0x23cc0a389090639) (w 0xb240de883f047e 0x60401d803503b2 0xfc00b817313da 0xea41d7840b0f22))) (q (q (w 0x25c05686410cf2 0x16841f6805907fe 0x15c488805500ba 0x45c0cc84250336) (w 0x6ca00bc1af0046 0x232c39482f70be6 0xa6c39b830b0e86 0x1cdc22a87090e52)) (q (w 0x6bc011805500ba 0xee02b8017094e 0x177c1ce81fd0a59 0x16cc17b812b03e6) (w 0xacc2bb403f8b36 0x2a40d88a070942 0x16843c084230816 0x1406240598cea)))) (q (q (q (w 0xce44ff862900b2 0xfb41fe83fb0676 0x5c02b805500ba 0x6bc011845708b2) (w 0x53401f40058076 0x10d43948709019e 0x17402a8743000a 0x6bc00b8057094e)) (q (w 0x5e00b8742800b 0x175c1f183d90a59 0x17c42d982c10926 0x11b41be40238b36) (w 0x5a01dc41f02b2 0x1743948005032e 0x107c2174005835e 0x294c1bc401782b2))) (q (q (w 0xff41fd80bb0672 0x1562d083ed125e 0x1bea02bc1511151 0x16639b87410d72) (w 0x23742e781e902f9 0x1643a1805d8a12 0x102c01c80fd027e 0xde432586091462)) (q (w 0xfec05d83390d5e 0x16841f6892f07fa 0x115c22c827d000a 0x210419740598e12) (w 0xea41d78790812f 0xfb41fd833913ca 0xc2c10240ad8b42 0x3760a982990bf2))))) (q (q (q (q (w 0x67a08bc73b0e6e 0x161c276865b03b2 0x12843c884d3069a 0x83451484ec828f) (w 0x1ba40a3853903b2 0x24bc1fe80a914a6 0x142d083ed0aee 0x92c42040a98942)) (q (w 0x45c1da4147865e 0xcca02cc059022f 0x51e18585f9028e 0x5262fc85f70eb9) (w 0xfb4384855d07f9 0x25da02cc05902bb 0x17dc3a041738bee 0x1720bcc4550faa))) (q (q (w 0x1d0c28488dd0a16 0xcec19c89ff0c96 0x141f6817907f6 0x16407780050f62) (w 0x128c38f405d8f06 0x5260a487d482f3 0x28b44f283a511a5 0x8743af417d8a12)) (q (w 0x5241fd833902fa 0x115400283ed02f2 0x164077805d02be 0x1a643924179816e) (w 0x1c7c48885f902fa 0x1154002829f0e4e 0xff20afc0ef02be 0xfb402e815f02f2)))) (q (q (q (w 0xc1a02cc73700b2 0x176199833505ce 0x92c12a88411281 0xd243ca405d80ba) (w 0x107c03b86dd021e 0x2dc4c8876282bf 0x6061a7881282f3 0x153c47d820911ad)) (q (w 0x64409889f14aa 0x9f40c084850333 0x269400c845708b2 0x16740fc419b87da) (w 0x17dc0a8805c8347 0xed414c819b02f2 0x5e44c8876482f3 0xfb41fe83b5016e))) (q (q (w 0x26443ac417980b2 0x2dc14c8151028e 0xff40bc8059076a 0x147c183414787da) (w 0x51e0a3815c82f3 0xcbc19a8255060d 0x6452a88128337 0x6ce002871a8363)) (q (w 0x724072806b0015 0x17b4193821f13de 0x16242c783070bce 0x1f0c14982e71082) (w 0xb6c0c4859d12f2 0xa7c22a87631236 0xfec0cc8764836b 0x141c267419987da)))))) (q (q (q (q (q (w 0x131419185890b1e 0x16744bc88810526 0x121402e81990312 0xcdc00c81810276) (w 0xfb422c845707f6 0xa7c05b827d08aa 0xfec19b86ce80bb 0x16744bc8881058a)) (q (w 0x1743ac875f0312 0xa7c05b834b07da 0x5cc0da405d88aa 0x17605b829f00ba) (w 0x3942c484c71381 0x4d409b82c301ae 0x9543e188270236 0xa7c195824b04c2))) (q (q (w 0x10120b9c30b02c6 0x115c4d28173058a 0x1dac22a83ed08b2 0x115439980c30292) (w 0xa7c3eb4149853e 0x1740a485f704c6 0x17602c81470366 0x5120a4c3ed02e5)) (q (w 0xde43c686450466 0x173c47d85af070e 0x640c081b10b96 0xb143a183ed07f6) (w 0x116422b80ef0292 0x1640a381b308aa 0x35c4e9405980ba 0xe1c4f283a90816)))) (q (q (q (w 0xfec2e585cf0856 0x5cc162829f0b42 0x1d7a02ec3ed08aa 0xa7c22a805d0946) (w 0x6cc05b805902c6 0x147c2604059828e 0x1b3a02ec501030a 0x1e0a0a3c881058a)) (q (w 0x51c146405980b2 0x1cda0a3c1890b3a 0x132c417405980b2 0x9aa0a4c5f30616) (w 0x1c240a4829900aa 0x3043844055876a 0x115c1fe80550293 0x115402c83ed08b2))) (q (q (w 0x5ce2f987d480ab 0x66605b80910e59 0x6640b9c29902e5 0x66625383b508aa) (w 0x66406080910e1d 0xff42538455016e 0x15602c83ed00aa 0x24618387c30655)) (q (w 0x17a4198850712a5 0xbc418581510bb2 0x5cc39785990d0a 0xed422a87090182) (w 0xfb41fe85f30b66 0x1f0a02ac05900aa 0x55c3eb819b05be 0x66614f81738be6))))) (q (q (q (q (w 0x6c618387c30665 0x17cc0cd82ef05be 0x1540cc81b2836b 0x229202ac73700b2) (w 0xc3c4b1405991ee 0x7262bc87c0837f 0x199a0ecc1490e51 0x13020edc8db12b2)) (q (w 0x172c283856f1432 0xd2432f840a83d3 0xfb403b850506d6 0x3bc00c83370b42) (w 0x7ce314827d0e36 0x1bec03885051259 0x144c2e741f9866e 0x61c03e8030840b))) (q (q (w 0x192c259817e8413 0x15bc4ff82850a92 0xb3c2e785cb070e 0xc72106c7270e32) (w 0x8ae0ed8321040e 0x19d43948743059e 0x115c22c837f090a 0x2a119c3ed07f6)) (q (w 0x261c132803311c6 0xde439486fb136e 0x50c09d845708b2 0x9ae16785ce84cb) (w 0xe1c139c7290e86 0xa14259851484ff 0xb3c2e5856f0a92 0x1b843f0874304e6)))) (q (q (q (w 0x1f7c22b84590cea 0x1402a83ed07f6 0x184c01c840a8503 0x50405d8a3101fa) (w 0x1c24158c5a107da 0x6422b845906f2 0x1c42159c3ed07f6 0xdfc2da8717028e)) (q (w 0x2dc15983370672 0x1543c183ed07f6 0x7540c042b78366 0x12441e381f30e82) (w 0xfec00c80b7000a 0x7ce3a1878307da 0x39403882090015 0x50c4f786fb01c2))) (q (q (w 0x1e0c05b81f30276 0x27fc1f683fb066e 0x6cc02a845708b2 0x51c39e41f3856e) (w 0x140c0d141478e86 0xce40a341a38312 0xcdc3c180b703e6 0x7ce0d983ed07f6)) (q (w 0x5fc104c56f0509 0xb3c284850f0b96 0x1ca43a182730e82 0x27fc132864b056f) (w 0xfb41fd8019041a 0x574119849104fe 0xfb41fd878303e6 0x1c220f9c00500aa)))))))) (q (q (q (q (q (q (q (w 0xacc1bf820d8b6a 0xfb41fd80050fbe 0xada119c0550f06 0x27fc140864b0a96) (w 0xfb41fd8019000a 0x154119815d0f06 0xfb41fd823304fe 0xde20f9c1f300aa)) (q (w 0x642da82b106fe 0x8ce3c183ed07f6 0x17d41ef853b0a61 0x54c132c4fb07c6) (w 0x129c0ea873f0e82 0x115439d8147015a 0xcdc3c180b703e6 0x1d0c1da83ed07f6))) (q (q (w 0x17d4450873e8503 0x51c41081d50152 0xcdc13e873b0e12 0x60c0c483ed07f6) (w 0x2dc2e582c5051a 0x115451683b50f06 0xa04215837703e6 0x57c3a042818e86)) (q (w 0x1c6c39d814703aa 0xcdc3c180b7000a 0x7cc1f685a107f6 0xace0ac821c82bf) (w 0xa040af87270ebe 0x1e0c05b81f3000a 0x996132873e82bf 0x129c0be80ad0e82)))) (q (q (q (w 0x28c40a9869d067a 0x11544f283a90816 0xfb42d083fb0032 0x1c240f9873b076a) (w 0x2a413240ad8f06 0x1154253817d1042 0x2a60f9873b02a6 0x1cf40c4859d10b1)) (q (w 0x2bc28382c50152 0x2b41bb842b145a 0x1e0c05b827d0e12 0xed41f683fb066e) (w 0x57c13e80050fc2 0xa542c984c28153 0x6242ce8503058a 0xe1c39e85cf0e36))) (q (q (w 0x2dc00280a90672 0xfb41fd83370f06 0x2b603a836a8153 0x1d0a0afc4f71325) (w 0x13dc39f40a98152 0xea41d784c109a2 0x5bc25989e50e7a 0x2bc2b7856b050a)) (q (w 0x9cc16785070b96 0x7cc002871b0e52 0x15405483fb066e 0xfec13f83ed0b42) (w 0x2a61f680550152 0x199a0f9c41f13a9 0x1d0a132c2c7059a 0x30439640a98152))))) (q (q (q (q (w 0x8242e542738e1e 0x8ca13fc4b30413 0x2a2119c45908ae 0x1543848233032e) (w 0x1dc43c489ee8467 0x31417b814d014a 0xa7405b80ef04fa 0xfb43c183fb0032)) (q (w 0xce44ff86290366 0xfb41fd82330152 0x31617b896c814b 0x2dc05281b30e7a) (w 0x29611980a90f06 0x8c222844b0075 0x1438f85f1083e 0x29411980a908aa))) (q (q (w 0x27bc13b87888047 0xbdc0a689350ee2 0x2a405b829d0b36 0xff411984a70046) (w 0xc3c406402387da 0x25b414982e30b12 0x4e2140c1890b36 0x169418685e9044a)) (q (w 0x259215bc8a503be 0xc3c2f442c1861e 0x1407a871e8587 0x22042ea84c481eb) (w 0x166c0c4896d0502 0xacc3ac4281853a 0x115407a829d0502 0xff41fd8337016e)))) (q (q (q (w 0x2a41f680a50046 0x54c24c40238466 0x3d616182e4814b 0x14b20aec02302b9) (w 0x4ac2ef807f0102 0x4144ec840a8467 0xd543bb410581ae 0xc3c4fa428187aa)) (q (w 0x11241be42c38b4a 0xa0411982d588a2 0x8ce3a089c90df6 0x4640ef80830015) (w 0x20e09581290236 0x20242f785d10465 0x1144224837d0a86 0x169416182e50106))) (q (q (w 0x1dc0198a370e7e 0x16842538339000e 0x3bc19b80b708aa 0x1438d84570b66) (w 0xf540504007829a 0x2c113808706fa 0x141c08c811d0aae 0x177c094839d00fa)) (q (w 0xb92119c14d0256 0x16cc2c285ed061e 0x12f42ea80f48503 0xe1c2a785330502) (w 0x166419b85031026 0x17b417d87a281eb 0x12f42608585030a 0xc3c18681de8503)))))) (q (q (q (q (q (w 0x174c29485e905b7 0xe1c2a785330502 0x140c07a88130466 0x272424286fb00e2) (w 0xcdc05b84550302 0xfb41fe83fb0032 0x1c6c22b84590b66 0x3d639e8599000a)) (q (w 0x17425e858500b1 0x1d042f7851b0a02 0x1c39e859901ea 0x1154002871b0e52) (w 0xfb41fd833707fa 0x15401180a90b66 0x17c400b400782ba 0x57422a873b002f))) (q (q (w 0x1c7a003c0070152 0xb0415b4017802e 0x15605f82b08047 0x1d0c3cd87370e12) (w 0x11644d6843f086a 0x25b438d4059800e 0x53417b805d807e 0x1402c8743016e)) (q (w 0x166003843f086a 0x7a054c2b50e11 0x216c09b8217008e 0xbcc091807d061e) (w 0x1ac0c387710062 0x27bc07080e50016 0x1c9c14e80cf029a 0x33c0a6805c803f)))) (q (q (q (w 0xcdc054801f05ee 0x141f6805907fe 0x1c21f843508aa 0x1bec040837c803f) (w 0x4ac08e80790126 0x5f412340478252 0x292403d86ab0126 0x67c18284d703ae)) (q (w 0xb1418e8321040e 0x19ac32d868d008e 0x54c30185870c42 0x2fc07880f301b6) (w 0x142d087090e76 0xec41d283a1086a 0x23b405380b7075e 0x110421289e50752))) (q (q (w 0x1302023c117000e 0x1cf428381890a06 0x9c43a0817d0a9e 0xe9422a873b02a6) (w 0x11c1ff8337075e 0x109421a83ed13ca 0x1d0c0038441076a 0x872023c01f032e)) (q (w 0x166393875f053a 0x16400b80c5007d 0x11041c283ff016e 0x115400283ed13ca) (w 0x5340038425086a 0x1c7a00bc047003e 0x26e424a403f93de 0x1660fd811d083e))))) (q (q (q (q (w 0x23b406b843508aa 0x14067803f0752 0xea447680d7029a 0x11c00f8007002e) (w 0x16740c4815e802f 0xfe06b88ec803f 0x66c16e82ed0361 0x5c39440478bf2)) (q (w 0x1c21f873a802f 0x93412c81de80bb 0x9f40ec80a880f3 0x5dc339407b802e) (w 0xfb41ff8385084a 0x9f4003807b04e6 0x1cfa03dc05d002e 0x1d0451b85ef12de))) (q (q (w 0x20a049c5b30cde 0x16c437d408385ca 0x102c2cc80d71392 0x1cfc51b834d0e7a) (w 0x1cdc04980830586 0x1c6c0a685b30332 0x168400283ed0e86 0x83c18240838066)) (q (w 0x1bbc19085550556 0x20c4db4093848a 0x17421a8455016e 0x5c03d8459135a) (w 0xb1c4df40a9800e 0x1cfc14384a1018b 0x17bc304896f04de 0xffc33787410676)))) (q (q (q (w 0xa1a070c7430b66 0x1284304826f018a 0xc12062c3ff0676 0xb1418e828704da) (w 0x1cf429b85990466 0x10d41f680c503ce 0x168400384250d5e 0x1438d80710e86)) (q (w 0x1fc08d81de81e7 0xb0c172812b0252 0x16cc0a680f30e7e 0x2a407080930df6) (w 0x1cdc1f68455086a 0x1d0c002871b0332 0x1204241868f00ba 0x11644d6843d0d5e))) (q (q (w 0x109400b85a100f6 0x95c04d40f3800e 0x46c090830f03be 0x39404381330272) (w 0x3cc06380cd0016 0x38404986fb00e2 0x120421a845507da 0x534054868f0906)) (q (w 0x1438d81990e6e 0x10f4357805d0e86 0x168403d8459135a 0x1c600b8007084a) (w 0x1c4019894b0105 0x1ec02e843508aa 0xffa02ec73b000e 0x116c1c286d3136e))))))) (q (q (q (q (q (q (w 0x1cda038c42513ca 0x54c023407b820e 0x102c06b807a8107 0xea421a85a107da) (w 0x1c212844113ca 0x5fa049c05d08fe 0x180c25981eb0c8e 0xa2c2b7801b0b92)) (q (w 0x36c06c8a1f050e 0x1c24054c0050182 0xea404982cf11da 0x11fc00b842513ca) (w 0x24e003844100ba 0x9b404a81e505ad 0xa2c34186450296 0x5436480ff0512))) (q (q (w 0xec437380130036 0x403883ff074a 0x16841f680c10552 0x17423f8017000e) (w 0x181c0d08210802b 0xc5c18982cd0ca6 0xebc360826d09a2 0x278c14583a90762)) (q (w 0x19cc22180ff0512 0xe14009801b0002 0x3041ff80150552 0x16841f680930e12) (w 0x5c0038425000a 0x1cda000c05d08fe 0x53400ac71b008e 0x1edc4d740718f5e)))) (q (q (q (w 0x1c600280708127 0x7ca04ac05d0002 0x13d426040e1816e 0x141c259873f0e7a) (w 0x15cc0b785c909a2 0xa1c14583370ade 0x102c06b80e107fe 0xfb44f283a9075e)) (q (w 0x53423f84250b42 0x1438d805d0002 0x5c16780070882 0x17c42fe4017812a) (w 0x10d422a80170e86 0x1c02e8001029a 0x1cdc0da87428003 0x5e14c8736800f))) (q (q (w 0x6401e8a2f1265 0x29c1fd8407091a 0x16841f6887d0f06 0x10d425c874280bb) (w 0x25602e8729087e 0xffa00bc0170e51 0xfb402a8a3101ee 0x123c1d189ac80ab)) (q (w 0x1c240a0805580aa 0x17404a887d080e 0x17600085a107da 0x2561f689550e11) (w 0x168c35489bd091d 0x4ec07f80131462 0x168420380e181b6 0x21f41ff800707da))))) (q (q (q (q (w 0xed41f687090182 0x25421e843f086e 0x1ec2003c00100ba 0xfb42d0840701c2) (w 0x714016894281c3 0xcc42cc8263038e 0x1d0c17885f30f26 0x168c3a5402d8616)) (q (w 0xfb43d484fd0676 0x3fc09f86fc81e7 0x3cc1b6804f00ea 0xcdc1a480e1005a) (w 0x30406d83ff080e 0x10f400387b110fa 0x25421a8437087e 0x400285a107da))) (q (q (w 0x11fc2018421076a 0x12ac3c1400780ba 0xfb42d08407007a 0x1544aa402d90fa) (w 0x21f420387090282 0x16841f6805d000e 0x160443940078002 0xfb435083fc80ab)) (q (w 0x274a04ac0ef00bb 0x1e0c05b848d0276 0x1ec443e80d70366 0x1d0a070c0ef000a) (w 0x1c6c07787b102e6 0x38421f8737000a 0x172070c001000e 0xf3437d402d805a)))) (q (q (q (w 0x5843a0848f00bb 0x1f6c51c85ef0276 0x1c6c06b87290b66 0x53451c40f38e86) (w 0x21f400280f281eb 0x3bc016843f086a 0x1272079c001000e 0xcdc0fc836b0286)) (q (w 0xffc3a0850500ee 0x101c1a480ef0bd6 0x3cc43e83ed0b42 0x6cc003800101c2) (w 0x140c062873c81ef 0xf1c1d1836b140e 0x101c1a4848f0702 0xfb41ff83370b42))) (q (q (w 0x1abc062855a822f 0xc5c2aa83ab140e 0x10dc01e84871256 0x3161ff843d087e) (w 0x17ac0628077022d 0xf421e843f086e 0x3cc1f6840710fa 0x6cc00380ef005a)) (q (w 0x407085a101ee 0x1cdc0b58014800f 0x443e40158e76 0x1c0028014805b) (w 0x25a00ac3b5002e 0x35c237830b0582 0x1c6443e816d0bf2 0x1431b871f0e3a)))))) (q (q (q (q (q (w 0x24e0ac8092802f 0x24a04bc1631475 0x25c3a3802d01ae 0x5400b80050c6e) (w 0x1cb2016c001000e 0xb43f8872b008e 0x1400a8637002e 0x1d0a00ac0070002)) (q (w 0x7543a04017832e 0xed42fa85bf028e 0xfec19b8783016e 0x2292016c73b07da) (w 0x11bc0e4828d0306 0x76c1158203058a 0x2dc1da8709145e 0x64203803d0b0e))) (q (q (w 0x29c2d083ed07f6 0x54016887d0f06 0x5c00080070e76 0x8c4524402d800e) (w 0x153c2aa86ab0a1e 0xde41d183ab146a 0x2fc51885870b46 0xfb42d08407007a)) (q (w 0x28d2023c87d01b2 0x1aa41bc89bd0756 0xf419d8a310b46 0xfb42d0840710fa) (w 0x24c0d1873c8127 0x1d0402383ff066e 0x25e1f683b50e12 0x1304408839106d5)))) (q (q (q (w 0x2c0c4850300ca 0x24c06580d30e7a 0xd241da87090e82 0xffc19b85bf080e) (w 0x25c2d083ed016e 0x17d42378516812f 0x110421d8097018b 0xb439d8017086a)) (q (w 0x1ca400a80070002 0x25e2d6842c805b 0x198c1188a55008d 0x45404b8a2f12b2) (w 0xf405f86090c7e 0xff446d85a1080e 0x25e1f6887d01b2 0x714070c56706f9))) (q (q (w 0xf7c282844714ce 0x25c3a085f5018a 0x100c1fd833702a6 0x16842038349076a) (w 0x25e384846f07da 0x4f437d83e50159 0x1cf404c850301fe 0x11c1ff83370126)) (q (w 0x110421d80c50e82 0xd241da8097086a 0xfb42d08407007a 0x5c43e870901b2) (w 0x401682a30e76 0x5600a8311000e 0x16200bc0f50e3d 0x5c0a680cf08de))))) (q (q (q (q (w 0x10d443e80d7000a 0x1c00a8729012a 0xd2420340058002 0x5e16780a8802b) (w 0x1cea016c01b0491 0x3bc2554007800e 0x17242598248808f 0xffc2b7826f0036)) (q (w 0x1661f682870516 0x11e01e82cf008e 0x35c1fe843500f5 0x5241f6800110fa) (w 0x16203dc005000e 0xf416780170956 0xf406084aa802f 0x21f41f685a1080e))) (q (q (w 0xe2202cc0050002 0xf942ee86fb0a0e 0x8c24c82f9078e 0x35c06281530e82) (w 0x5c3a1846f0be2 0xff421a85a1080e 0x1ec02c887d07da 0x5e0008005000e)) (q (w 0xea011c00700e2 0x107c24b888508c2 0x24ac16287430be2 0xff41ff843501de) (w 0x11c0a6803d07da 0x443e85a1080e 0xfb402c8007002e 0x242000c0050046)))) (q (q (q (w 0x1e09480058236 0xcac1cd82610109 0x141838007024a 0x1840728108800b) (w 0x5e1eb8498800f 0xc2011c0cf0565 0xee260803186d2 0x136a023c18504f5)) (q (w 0x17ec49b40598a7a 0x146c28084be80e3 0x21617b887080f7 0x24606782f30519) (w 0x17b2049c2f10e55 0x222c45240958a8e 0x150c2d289de812f 0x147419f84c08153))) (q (q (w 0x3161868078815b 0x3be222844b06f9 0x3ce09c82250bd9 0x140c0c583430981) (w 0xc60c583430062 0x6b207ac01b1155 0x82c18040f78426 0x45e09f893e822b)) (q (w 0x1222090c30d1061 0xf6c2b4412394c2 0x92400d83fe8267 0x140c43f401b8512) (w 0xa24166817e827b 0xb140954147850e 0x22ac016828a8297 0x5760608960805b))))))))) (q (q (q (q (q (q (q (q (w 0x20320b9c97b060d 0x5de2d985e50782 0x4220bec87303bd 0x23bc2b0418180c6) (w 0x65e12e853b138a 0x6661a181910985 0xff409189b70d51 0x1d62091c5a107da)) (q (w 0x24ea0cdc71f09de 0x151449e419f910e 0x68e2a284da8343 0x6c639184f10ecd) (w 0x6ce1a1818b02bd 0x21e421a858b1035 0x6d62cc851b0f96 0x226417783070341))) (q (q (w 0x1d8c27387608343 0x77c41c81a2838b 0xcfc40b41a38b4a 0x165c1fb837d038f) (w 0x25ac0d1800b04f2 0x7562d985a5027a 0x75e10f82130ac1 0x16cc3dc88f705c9)) (q (w 0x12fa0edc51b0b32 0x272017c02f03de 0x8c413241e587aa 0x7e629a8a1a83cf) (w 0x11441ee8081073d 0xa120fdc527067e 0x1064110420382e2 0x84623889e6841f)))) (q (q (q (w 0x1c12056c4ff0159 0x17e443242178be2 0x8e14e8022843f 0x66203dc59900f5) (w 0x11ec17a41998b3a 0xc603780308443 0xe62037c5f7032d 0x54400241978616)) (q (w 0x40e0818104800b 0x1f3a082c8a713d5 0x262115c59b05ee 0x17dc0cb40998072) (w 0x8ce17e8a14832f 0x17a2122c30d109d 0x31629f8567018a 0x16cc18c82451389))) (q (q (w 0x22e43dc42458bde 0x11f42a18192848f 0x4d608e81348327 0x252124c4611371) (w 0x79204ac47d061e 0x70c26e41e58116 0x1c84272872284cb 0x13a43ad4271868e)) (q (w 0x13a4392427b8e3e 0x544d9428189ce 0x13c43a0401588aa 0x3c44f642858e36) (w 0x48c2468019014e 0x176c21a83fb07fa 0x154c4d9821b0afa 0x10242038349007a))))) (q (q (q (q (w 0x132427185a107da 0x25bc22a853b138a 0x413885b30bde 0x66c10b836681e3) (w 0x25bc2d289fd01e2 0x138c2d985ef0a76 0x1baa078c00104e2 0x166400084e3005e)) (q (w 0x17bc07884a50a36 0x24dc2c18058805f 0xfec171843503ae 0x129425e8337036a) (w 0xbc2f7851b0b32 0x3c400084e307da 0xf41bf8944805f 0x10242038489014e))) (q (q (w 0x6419b81f508aa 0x259c21a83fd07f6 0x16841f6802f04f6 0xbe07884a70002) (w 0x1114225853f06f9 0x138c1f189670abe 0x3c400085fb0a36 0xa14000402f805e)) (q (w 0x68a017c02f007b 0x25ba053c0791046 0x16cc2f7853b002a 0x168400084e307da) (w 0x77c29186ec802b 0x27144c2830d00f2 0x542c2802f0bde 0x1cf448a8000802b)))) (q (q (q (w 0x1efc3ad4015802a 0xfec21a896680f3 0x76a078c01507da 0xcdc25e85850bde) (w 0x166400084e301e2 0x1c4a00ac0150a36 0x2078c71109ca 0x6d600a81238de2)) (q (w 0x1cc20e2c6f30389 0x7520ebc73309ce 0x129402385990366 0x427181b5005e) (w 0x5600a80010ede 0xc7a017c1a10f25 0x4e20dac31d03ce 0x8540ef408b8116))) (q (q (w 0x76e136828683ab 0xb3414581e30641 0x47e08f837c83c7 0x2720f3c52b03bd) (w 0xedc1be409d810e 0xa7c00341f5871a 0x856230896e800f 0x24a054c46b0151)) (q (w 0x13d425e409385ee 0x9b61138320842f 0x1c52062c5050189 0x1d22138c71309ce) (w 0x1d2a13dc74b09ca 0x1d2214ec74d09ce 0x28f2154c74d09d6 0xf6c1be42b18ae6)))))) (q (q (q (q (q (w 0x283c45742b387a6 0x73610c81cc856b 0x86623384190819 0x103215bc1690931) (w 0x23a400542c18afe 0xb3628389308587 0x15216bc3870a29 0x12c0d540558af6)) (q (w 0x203a16ec4db09b2 0x230a16fc5790b0a 0x54c24b42e38be2 0x9bc01642e7888a) (w 0xd4c20642ed8aea 0x1382177c4650832 0xbd62d4840d0b22 0xb0217cc5a713bd))) (q (q (w 0x169c10c42c18af2 0x10642d488748433 0x150c1ae89b28603 0x3f400780f8860b) (w 0x256446d8662801f 0x169c2338a4e861b 0x3fc01a890e8627 0xeb218ac92f01f2)) (q (w 0x80a025c6f70096 0x4c453420385a6 0x3fc20083fd006a 0xe426a42d381f2) (w 0xde35d80fd006e 0xe6117823111e1 0x3f62c485950819 0x1302117c0150e71)))) (q (q (q (w 0xa1c0b7856f059a 0xb0a166c2cf0516 0x16a43da841d131a 0xb3c18d42c386ae) (w 0xc8e20d849a8633 0x21e217cc46705f1 0x263a193c5b30bde 0xf0c4e5432f889a)) (q (w 0xcc609c85a7077e 0xff2199c0bd147d 0x11e4198433587e2 0x17e423383228663) (w 0xce621c88be8647 0xc021a3c43f1075 0x52c2e4430186ae 0x105a0a5c50706d2))) (q (q (w 0x4921a5c0d708f6 0x13c4000434d80fe 0xd760b6879c86a3 0x16e42dd80a71365) (w 0x25bc29d84fb0b16 0x17c417340a78bea 0x128451e890a85cf 0x27602f809c86d7)) (q (w 0x26a1b9c36b0f19 0x26e0b380a30772 0x21ba1bbc2410631 0xf0420743818ade) (w 0xe941e74389877a 0x4aa1c6c491091a 0x2462093c1270576 0x63424842bb8bea))))) (q (q (q (q (w 0x14940994391887e 0xe661c7837c8267 0xe6e07480e30015 0x2a1cec12d0935) (w 0x11ec0cb40eb81d6 0x24e21cfc5a7032f 0x14740dd43a187b6 0xe8e2fb896e8377)) (q (w 0xedc1d9877f0ef5 0x169c0b981768757 0x39c40241738be6 0xb8e23382e282ef) (w 0x14fc23b85a71201 0x1de4124835c8763 0x88e2dc82228493 0x274a1d9c5f7123d))) (q (q (w 0x11a1dac29f02ae 0x1e3a1dbc4a509ee 0x7c40ea43b981ce 0x15bc10141d58572) (w 0xfdc2de41f19052 0xef62ce89488573 0x1e321dfc3f3103d 0xc742e782070706)) (q (w 0x81e4ac88db0642 0xe0e0ab829b0655 0xf062c585bb0345 0x25a215bc3e9056d) (w 0xa040d8416982d2 0xa0623082e68363 0x1a0e3c599038d 0x5b4191400782ae)))) (q (q (q (w 0xc8e27f83a085cf 0x8ea1d0c4770755 0x139401b40398072 0x1dc20f836e806f) (w 0x1da427287648477 0xf0e14f80828757 0x1de201fc349007d 0x22b401f810b06c6)) (q (w 0xd541ad800b018e 0x40d8816d083e 0x24470403f8786 0x6c40cf84a509c6) (w 0x111c12440098002 0x2c031836f1372 0x107c271803f0012 0x261e1800102da))) (q (q (w 0x203c16f857b043d 0x1b41a1837107b2 0x67c0d884a50012 0x427180150786) (w 0x139c3b44009883e 0x3ec04c88ec807f 0x1fac1f683fd070a 0x35405881068133)) (q (w 0x24409800d801a 0x1fac1fe8385086a 0x32058c3ed016e 0x2dc1fe84350012) (w 0xea443e400d87da 0xcf434e8a3111da 0x1d0c21d80b1001a 0xff41c286f1094e))))))) (q (q (q (q (q (q (w 0xfb400a80010fd6 0x37405b80830f62 0x1d0a006c311035e 0xea44094083802a) (w 0x23b404c887d0006 0xd6c13280048007 0x4640c285790016 0x52c09484c10f56)) (q (w 0x6c016856f058a 0x129400180db01b2 0x1dbc253803102d6 0x138c00a86f10e52) (w 0x10d419b800d0002 0x20c21d83ff070a 0x1c241f683fd01ba 0x37400481d90012))) (q (q (w 0xb32002c001050a 0x2600084e31466 0xcdc1fc81e904d5 0x7f4093400d859e) (w 0xa4093401b86d2 0xb64b583668053 0x2662bd811f0f11 0x2532058c76f0001)) (q (w 0x1bc401881850132 0xf9400d80290162 0x8ec3f1843507a2 0xcdc1a4845507f6) (w 0x35c08188ed10fa 0x138c1f6821d03e6 0x168400a80050002 0xf40118077083e)))) (q (q (q (w 0x2401f876a8037 0xd6c14e81d7038a 0x1fac005833706da 0x6c05b80c7019a) (w 0x1400084e30046 0xf403b841f002a 0x2439b401b82b2 0x6c04181490013)) (q (w 0x36c0014023800a 0x1fac1c284b105da 0x20f4057828b050e 0xaa43f682cf0182) (w 0x6c04180010046 0x10d40fe4003800a 0xfec2978153016e 0x12fc19b833f0fd6))) (q (q (w 0xfb42ce8189003e 0x543b784a509c6 0x1ca40918001007a 0xb405340038006) (w 0x138c00184a5015a 0x7041d640058002 0xf8c27180050576 0x6ea002c0010006)) (q (w 0x24a43d3401b867e 0xdd421d80af142e 0x25ac1be401f87da 0x8e252800109c6) (w 0x158c26d821305b9 0x147400d85790a76 0xf8c00084e30046 0x1600284a50006))))) (q (q (q (q (w 0x8e2fa85b90429 0xa622384630149 0x1600180230009 0xc2fa83e30051) (w 0x76400487288047 0x26056818904c6 0x382014c5f50005 0x427183230046)) (q (w 0x312016c0290006 0xb4004837d08d6 0xa404180230006 0x13a439f40098e36) (w 0x1400080090047 0xf8c2fa8800800b 0x16002841f0006 0x285c00f84af0f4d))) (q (q (w 0x2332004c0010876 0x136a002c001000a 0x16942c588270426 0x7c237896e803f) (w 0x138c29d85f50576 0x1400183e30002 0x14ec2fa88248053 0xc1f180050052)) (q (w 0xdf2001c00109c6 0x10942e54005823a 0xd0c26140298b5a 0x3a4005402d89ea) (w 0x129427a87b2807b 0x344356403f8b52 0x29600a87548133 0x29e23a814d0269)))) (q (q (q (w 0x22ea057c3931351 0x111c21940b1865e 0x107446840c5823a 0x5da063c47b01ce) (w 0x5e437a40d5883a 0x36613185f70dda 0x36e2dc84750bcd 0x26aa06ec5f71231)) (q (w 0x1e12070c0e9083a 0x178a07dc41b01c6 0x5043dd410388f6 0x47e2bd85e2820f) (w 0x103c1ac80731419 0xde428a8a1680e7 0x1fc04f41238dc6 0x49e2d98600813f))) (q (q (w 0x1242039c41d00e5 0xdec1114129840e 0x2c620c80b08297 0x15920b6c29b06bd) (w 0x14fc1eb85e903aa 0x1114225837d08d6 0x16cc038851b10f2 0x5b60b6872880e3)) (q (w 0x1ca200bc46b002d 0x13cc1de417785d6 0x9e44394179894a 0x6ee238814a8363) (w 0x2a0eac0c11399 0x118c06241d788d2 0x7661c38920818b 0x44c4f980e10015)))))) (q (q (q (q (q (w 0xed4003865881c3 0xc52003c6ad030e 0x167c3aa4113908e 0x30430541e98b42) (w 0x141c19b89a083e7 0x81e001875483fb 0x1cda109c0150ea1 0x28743844215943a)) (q (w 0x87e16385e0843b 0x4d2111c2b906f9 0xd141be413588ea 0xa1c2b789308477) (w 0x7600e87288493 0x72057c3e3015d 0x27343a14265943a 0x7d41b742a9802a))) (q (q (w 0x136a0fac36d09be 0x73641c81df039a 0x97a01ec03d04bd 0x236201ec03d01c6) (w 0xd540c9425f81ce 0x22418781368327 0x22cc179834c8113 0x32e06581190112)) (q (w 0x224092807f1165 0xae64dc88e88233 0x106020804903e9 0x1262a184771011) (w 0x6f20fac2790445 0xe741c441bd8a9a 0x119c17182f90742 0xa1c1fc85ce8447)))) (q (q (q (w 0xb362848381107e 0x52a16ec3ed1349 0xba4394414b8b4e 0x15942d5882c85bf) (w 0xac39442e38bc6 0x22e23e808a8057 0x266212fc35304bd 0x1fe42f242e989f2)) (q (w 0x11ec04b42eb8a82 0x33e0678728812f 0xbb6463858d0129 0x1ca213bc2770e51) (w 0x17e41d0429b8536 0x60c394431585ce 0xa3e14787288307 0x1ca2149c2930e51))) (q (q (w 0xa443944297852e 0xa5614a87288523 0x1ca2146c28d0e51 0x32439440d381a6) (w 0x34606887288193 0x1ca2191c59b0e51 0xa6439443458b3a 0x61e0c387288533)) (q (w 0x1ca213ac2750e51 0x62439442e185c2 0x63e0c787288313 0xa920c8c1910e51) (w 0x9f415142a584fa 0xa8613e82a08547 0x1ca217bc2f70e51 0x9f405942f385e6))))) (q (q (q (q (w 0x8601087288167 0x1ca205ac0b50e51 0x88439443498b6e 0xd364ab87288443) (w 0x1ca21a9c99d0e51 0x27cc394425384a6 0x9ce13e827286b3 0x1ca213ec8b30e51)) (q (w 0x24439441c98392 0x21604287288123 0x1ca21afc94f0e51 0x914394422b8456) (w 0x6660cc8728848b 0x1ca21b1c6ad0e51 0xef439443678706 0x26604c872886d3))) (q (q (w 0x1ca2003c0070e51 0x5e439440e181c2 0x32e065872882f3 0x5ea08cc1190e51) (w 0x21220bdc33b0ffe 0x4c00883ff0aea 0x4e252802c8023 0xb606180f50515)) (q (w 0x16942f681270bd1 0x17c420c822281eb 0x217413e41278626 0xb8414a422385e6) (w 0x2d40eb42e184ea 0x7e40ba825a83af 0x26e4107814a82eb 0x52e233849b12ba)))) (q (q (q (w 0x13f417a88770bd9 0x1634207896b0a86 0xd5c2d4840d0b22 0x46404482f283f3) (w 0x118422381688113 0x111422588ba8233 0x96e0a983de82d3 0x119c173838f06b9)) (q (w 0x147427f84bc85cf 0x1a0c37142f5867e 0xdd44908a168677 0x17dc128832c867f) (w 0xb3c006884284a3 0xa42006c43f1066 0xa421aec2f7019e 0xc1c3e8437584ee))) (q (q (w 0x2340ef437b8bee 0x14fc23e83c505f6 0xbee17a837c811b 0x13021c0c58b0b72) (w 0x25ca1c1c51f031e 0x26e424943858bea 0x11ec07380728713 0x16e41f980c48727)) (q (w 0x30424581f2818b 0xdfc05f8812873b 0xb4a1d0c3fb07fa 0xa521bfc40106fe) (w 0x9fc42143a9906e 0x9fe21f82cf04d6 0x14843f482eb05c9 0xdf2175c37d07b6)))))))) (q (q (q (q (q (q (q (w 0xec42f782e50fd2 0xa521dac473133e 0x30c0bd43bd816e 0xf0e2e2840082f7) (w 0x119c2f882810711 0x112c3f342818832 0x1262d480488713 0xf1614c81870519)) (q (w 0xc1c0d183c10361 0x129403d87428783 0xa7c3f9407b8316 0x129427b8198853f) (w 0xa7c0068736879f 0x1ec27b818b00d6 0x16640d9407b879e 0x174c40641b3916a))) (q (q (w 0x11c405982bd0ffa 0xc1411d83bf07e6 0x7341178599094a 0x11c0af84bf004a) (w 0x62c27b84a50b32 0x282426040258b4a 0x62c060883b0a0e 0x1c240668030808f)) (q (w 0x1d0c0d984f7008e 0x1c22018c54b004a 0x1d0403d80d9042a 0xf3c01287430062) (w 0xc60018738804b 0x18cc2f640478e76 0x17ec038407b8c0a 0x2ce0e9871a80e3)))) (q (q (q (w 0x3662be85930521 0xa420afc1890e35 0xa4a0c4c57f0b2a 0xd620d9c0c904ee) (w 0x107414d800b02c6 0x18e39c806300da 0x1ce414d841d0771 0x64404c406380c6)) (q (w 0x266064837480db 0x104a064c7d30825 0x3a408780450312 0x62616e8082808b) (w 0xa42072c0e50301 0x2a0c0c57b0b1e 0x60c1e283c11146 0x427181c5033e))) (q (q (w 0x3640e4816302da 0xa6c148834506c6 0x60c1bd419180c6 0x427787410e36) (w 0x5b60ab816c833f 0x18e031829b033d 0x18e031816d0ec5 0xc1c0ef88830659)) (q (w 0x5b40c7806282db 0x6040e4854b0bee 0x64413a83630536 0x494097810880c7) (w 0x860ca81f70042 0x8403680e50015 0x55c003836703de 0x6040e4830b0bda))))) (q (q (q (q (w 0x64413b83630536 0x56c0f782688043 0xa6c003830b06ce 0x18c0c8827506c6) (w 0x2003c2df0042 0x33c003402189d2 0x186030871a800f 0x2a031c1cf0e35)) (q (w 0xc2c1d9406d8f6a 0x25ac1c0412f88f6 0x17942c5857b09e6 0x17dc29d85a50616) (w 0x3744ca837c82db 0x17942dc825d10ae 0x17dc29d85a50616 0x5b40cd80008303))) (q (q (w 0x60427d812f0ea2 0x16cc2d38102825f 0x28c21883988207 0xca409581250136) (w 0xc5203ec07d064a 0x17ec1c4409b8836 0x4ae0fa800a824b 0x4f40e3896b0346)) (q (w 0x16942cc84a5076e 0x138c3b786f1050a 0x5b62d98246827b 0x1bc414280250279) (w 0x1f2439b40258ede 0x6061c9822e827b 0x10fc42182c50751 0x646282871a831f)))) (q (q (q (w 0x6ea0cac41d04bd 0x17d400b419b8b4e 0x67e0ea8082802f 0x52a0d1c47703f1) (w 0xc8c1ae414b8832 0x72620d82e68377 0x20a0e6c30904a1 0x20d404141cf8486)) (q (w 0x38620e80e083a7 0x25a0eac5a705d9 0x2404140978b4e 0x7be16782488013) (w 0x88a044c14f0111 0x2fc00841f5829e 0xde25080368023 0x1c6a0fbc2550e35))) (q (q (w 0x96438d41f984ae 0x60e0c1871a842b 0x1c6a111c24b0e35 0x98c38d422f84c2) (w 0x91e280871a8477 0x1c6a124c4f70e35 0x13ec38d424b8a06 0x95627e871a84a3)) (q (w 0x1c6a12bc2990e35 0x93438d41c18382 0x1d603a871a849b 0x1c6a03bc0770e35) (w 0x19438d406b80d6 0x61e0c3871a80cb 0x1c6a0d2c1a50e35 0x6a438d41a7834e)))))) (q (q (q (q (q (w 0x6160c2871a8353 0x1c6a0c5c18b0e35 0x72c38d41c38386 0x7460e8871a8397) (w 0xa9a0d5c1af0355 0x6bc1524259835e 0x6be0d782a084bb 0x130a12fc16f0779)) (q (w 0xdb2130c34502be 0x1f5a131c41d00ee 0x86c0d542698f5a 0x12cc1e18a1e8357) (w 0x4a210dc0c1073a 0xa624883a50052 0xc32094c33908b9 0xa1601b836b0c12))) (q (q (w 0x10f421b83a706e5 0x167c25081410226 0xc3c2a280f48227 0xa4e04a827c81eb) (w 0xa6620b83610821 0x9aa14dc2570659 0x6bc03b429f887e 0xea085c10d0216)) (q (w 0xdba01dc18b0686 0xa220d7c0770322 0x265a05cc0b904de 0xfcc1be428985aa) (w 0x3ca0cac787032a 0x6a426f42a18b1a 0x165406442a586b6 0xa3414780d10202)))) (q (q (q (w 0x3ac20740998132 0x61c14640c98606 0x1844a540d181a2 0x18a030c10d0222) (w 0x76a075c0b301ee 0x1f2410940f78596 0x43623982ea8203 0x84c2d383b10b66)) (q (w 0x60c18341118ebe 0x64429d82a483b7 0x77c0c180b28427 0x162021c1a50086) (w 0x1fea02cc251034e 0xa040b48419025a 0x15a2096c14b0626 0x5a6123851f042a))) (q (q (w 0x696123815f0981 0x7a08fc579023d 0x7e29d82bb104a 0x7260cd81c906f9) (w 0x5ac1ef42158136 0xa962dc837c851b 0x72a153c3850bce 0x7e410040438086)) (q (w 0x12fa100c18500fe 0x6162cc8529030a 0x24215dc0010e71 0x60437d42bd8306) (w 0xcc409a837c8303 0xb2e0a08708826b 0x2ec05f828503b1 0x237a16eca21142e))))) (q (q (q (q (w 0x162c04b82db0ab2 0x11ec13081a50706 0x1ac00541a5848e 0xb8412680430166) (w 0x6cc12380cf0122 0x10e0af87e1068a 0x7cc1a381fd0801 0x1d7c2f7811080d7)) (q (w 0x1d04166873c8123 0x148c07785dc8223 0x117a0d9c5f50762 0x15041be81df057e) (w 0xbe41d881250366 0x8843a141258626 0x7ce29f82e28367 0x7f63f082bd04f9))) (q (q (w 0xbc40b181f71281 0x91e2f987ad04d2 0xcac0fb822304f9 0xc2c12b815105be) (w 0x9a60b1880682a3 0x1e1c0c0857f1391 0x1d0439b841d0b66 0x2084125800c857b)) (q (w 0xaf445a874304d6 0x1cf2135c73b0e6e 0x43215ec27f001a 0x1d0c2d985ef0762) (w 0x1cec1358191057a 0x259a086c5a70e6e 0x343a183b105aa 0x1cdc39d88cd0ede)))) (q (q (q (w 0x436086826b89c6 0xe5c073894b0215 0x5360a6810b883a 0x15520cac41d0329) (w 0x3cc118814f00ba 0x1df40f180d703fe 0x1c240a48141043e 0x237c299805d85fa)) (q (w 0x3ce23d85a705fa 0x1874008803500b5 0x3043be81b501fe 0x3cc4d387090282) (w 0x1d0a02dc5b30e82 0x16c079c709143a 0x16e39d810d0e6e 0x1da40898239028d))) (q (q (w 0xcd41ff843d076a 0xd4458826f07e2 0x1df407f81e30022 0x5040608a1d043e) (w 0x4639b84030e12 0xa2c10d81eb03b1 0xb3c0f7802d143e 0x1d1c38782730122)) (q (w 0x43402d854b0022 0x17c4096401184d6 0x2c066803a80b7 0x444047824b0123) (w 0x16c3a182cf00ee 0x59424d40cd81f6 0x334086c3e30bea 0x242066c41908ce))))))) (q (w 0x1dc02d81c5011e 0x33408684e301f6 0x23e008841908ce 0x12cc19e822d02fd) (w 0xa2c455844103d6 0xb3c41e81ef005a 0x3363a180918182 0x2dc05b0e12)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(1,1843287),(2,13826097307),(3,12953264180),(4,7516938327),(6,8560320643241886621749),(7,17593863946245),(8,8486511198433310056488),(9,1099005318040682629),(10,2072663),(11,1085491220020060320),(13,1099010815733571789),(14,8412152194057900466201),(15,77380513806356338425209040),(16,6912925737),(17,15435898921),(18,139104327901281),(19,120411020517574),(20,37782510959200007860224032),(21,9002857885867223064628),(22,4026966021),(23,1139544861647274177),(24,1843414),(27,4353895527684558233607),(28,277325772619590373231521382449),(29,623994323909329192188529123368),(30,8523395679932774555780),(31,127008962699430),(32,70126220915314025257164935),(33,1085493414545752104),(34,4990007617581981817374267178803252),(35,1753184),(36,1153060608331669711),(37,132506655170695),(42,134702926627003),(43,10805051408),(44,9076883578784056729640),(45,8302003190656429105192),(46,22838706401664069415630025599551811475111053615157),(48,7969822190145161576488),(49,8560118003803140194344),(50,9195020328),(51,689131017068421254),(53,574473393843712303245780262932),(54,1040449721691324548),(55,1139543212447031489),(56,139104396026081),(57,999917325045121169),(58,9731907624),(59,10268778536),(60,1035953273654026336),(61,1126035162746421438),(62,636359517689497831742335156357),(65,1015895),(66,1139511871801598004),(68,999883789604888628),(69,932349587208978577),(70,9076883566138398130348),(71,69521167592568118109970472),(72,562985691106312217),(73,139100905013300),(74,137455463948463),(75,140753663353004),(76,40878710313184537770268599524483342388),(77,1013428127551463577),(78,936836693155217543),(79,8892267487368991350926),(82,139103657705574),(83,120409275179158),(84,139103724904655),(85,139104597278913),(86,132506520756388),(87,633898146455049161034129735816),(88,8302034752147771941024),(89,8560118009300698333224),(90,14429610036),(92,29139474259987),(98,15101288663),(99,15503909017),(100,999917878962077828),(101,999887088072663092),(102,1134942843782365209),(103,10268876852),(104,6936804518167793008680),(105,10000310324),(106,118207768854673),(108,1022420481855356980),(109,140753998930110),(110,8892375605649107067056),(112,968375085693083700),(114,828750302635262087),(117,70126183868674899044253736),(119,139103322218702),(120,1035953268822188056),(121,1134990675491168309),(122,8855477610054709412015),(123,68723436593172),(126,999917878962077875),(128,139103254880352),(129,140754468847831),(130,37782621563094457204654084),(131,563003285104500761),(133,968379483739594805),(138,288265014861987879),(139,508960090381033489),(140,132506252435601),(143,140753931976926),(144,122058341351574),(145,123315045791168742289932332),(146,1139543211977138364),(147,1139542662556950743),(148,37782916796578479401975884),(149,609140252142259762632718336132),(151,1085494518823264352),(153,9445818460806594298029),(154,968386082822684822),(158,16980303936),(164,10200981525),(165,140752589611168),(166,118210386141237),(168,12952436776),(173,7121298999747664085137),(174,436884901539815446),(175,125905154768936),(180,9445818459157528158248),(182,1153060609204003004),(185,1139536614236217537),(186,10779834708993706439414797338658168811693629808658),(187,139101174472756),(188,1085494519158644788),(189,6778429445),(190,9224227824150016016556),(192,16979795984),(193,95118829191208),(194,9335097462319832473640),(195,90718635196456),(196,6510272580),(197,125905155432488),(198,8389271629),(199,73751042776041685133066292),(200,16175145000),(201,15503843473),(202,14430077081),(203,135256105214145),(204,1044961022799028276),(205,1153053461439013079),(207,53332152852505),(208,139103724642493),(209,127008090284239),(210,8892362086053325471784),(211,127005338427432),(212,127004801294376),(213,105014568730665),(215,8892303535410014003240),(216,1126004373065261203),(217,132505580568628),(221,1139511872741122100),(222,34156176262740237086933000),(223,140753663410351),(224,97317987590184),(225,101716034101288),(226,131956832239721),(227,1139538264443338957),(228,633897844149807280532712071321),(229,8560118009300832780328),(230,1085473625686343855),(231,53332622893088),(232,8560118009300832550952),(233,8187994189),(234,118761685901487),(235,123709487611956),(236,4132561619850535206916),(237,869299742516346920),(242,932333093527847048),(243,1139541011611467950),(244,15436791927),(248,4612194960922965811241),(249,5192905997880127958638415274025052),(250,990887585466425396),(251,106114751766568),(252,97318390079528),(253,139103590523025),(254,95667779698728),(255,34638508965932),(256,8707894630471280238632),(257,562979093835259945),(258,563005484933021741),(259,126458938441830),(260,563000534983155748),(262,684600475848933441),(263,127008694296791),(264,120410953269398),(265,132506654400552),(266,77380107928443271549296793),(267,9003074084491283415236),(268,123709488251078),(270,684615869347143733),(271,35738087759897),(272,139104395911220),(273,106114751782952),(274,131957436235919),(277,139100570148916),(279,106114751537192),(281,860240859504181273),(283,1153058959735447742),(285,132504104607784),(286,563012080190726176),(289,68725987065888),(290,139104396042292),(291,139101174177832),(292,128108608659496),(293,15638241320),(294,132503030849576),(295,106115355779217),(296,132506789404712),(297,132503030603828),(298,15638257704),(299,106115287646248),(300,105565532651561),(301,1153054010859307213),(302,101715026550825),(303,9002857882560231677973),(304,8560320698773867495464),(305,8560257632985922347048),(306,68913383840948737563500569),(307,4021840617514677608452),(308,7969862735735947329669),(310,97311141625888),(312,1080990364607520792),(314,12550823988),(315,12013690932),(317,1035953271506542656),(318,11678351412),(319,563005485268607029),(320,139103322210519),(322,170160791683032704197450586227685455970308),(324,1139544861982703804),(326,9445818456959444689089),(327,9002857885867223318580),(328,9002857885867223187508),(329,1126035160665784372),(330,9002857882567748780084),(331,101166680678452),(332,9076798001593970106518),(333,77378373754336014173110312),(334,1080990367291875392),(335,563009333559304245),(336,609139043364086162035750207638),(337,105565532651573),(338,16846012620),(339,77380329338911752434843838),(340,6510272532),(344,4353900032385777819695),(345,16175022289),(346,307040565540767977725334290478),(347,9445818456959444811921),(348,8560302679978654875781),(349,1753192),(350,1044903839536783413),(352,1103503968993730758),(353,70126220901799928511389849),(357,83569393803297),(361,3394552232117081939988),(362,16980353230),(363,13429734148748914237484),(365,1564844),(366,1393957206796652195931795843472272429336961045),(367,12953559092),(369,5192905997880718317499718518677596),(370,16980091054),(372,1085498367583903910),(375,1108009217821393103),(377,12685000756),(378,1099010815599329485),(379,16980090932),(381,9003096601389707247822),(383,21341143103),(384,127008694264018),(387,12953575596),(396,562985691710398512),(401,16980549684),(403,139104396026044),(407,1013431976446238880),(409,218256615055366),(410,6174179347),(413,2990397),(415,37783064384039667796115460),(416,972890232742617221),(418,16443547700),(419,68726725287956),(420,139104395567156),(421,1108003719927611415),(422,10000318516),(423,62128917159968),(424,7584014377),(425,139104396025908),(431,81922609938484),(436,8892375604550803234868),(437,35667149065325183559393312),(443,4612194960923569856553),(444,224306412503116),(447,3394565744015475679252),(450,132506252337342),(453,16979329076),(454,101553901355201108105232400),(456,68725986926624),(457,14429659281),(458,1080994217999245484),(461,118207768879236),(463,16174997697),(464,30226540096644343801692185),(465,1126032413497737409),(467,35667149065323536439697440),(469,1135033565236396137),(470,132506655170726),(472,139104395911375),(473,1085494518689046718),(474,16980517079),(495,9445818456959444689056),(496,8892253978219376681096),(499,1819489987478298665),(522,463924093772251215),(532,6376087572),(558,427891448395448396),(564,15101255815),(569,16980336855),(623,1071984270166769830),(648,8389435469),(691,1153054011328946352),(694,68725651431484),(750,1153060608667254972),(756,140753462083774),(771,213858904293420),(773,50581091942420),(776,5922721126019523290836145675747332),(796,3350807),(797,292763115857453076),(801,3318049),(808,3350821),(812,84122774061188),(819,222105241501740),(842,3219781),(859,139104395911358),(862,3318097),(876,15101321420),(888,16107995241),(891,132506655170758),(951,16108011625),(954,68726725247044),(963,118761685926041),(971,1085494518689226902),(976,123709488111800),(978,508967237945262128),(982,106115288473640),(984,101709120864280),(989,68725986951200),(996,16980304065),(1001,118210855846020),(1003,1153027619828400281),(1004,4612194980714980483113),(1006,31131979875570177766735876),(1008,101715093651496),(1009,1044953874564694152),(1010,105015844151461),(1015,132506654974145),(1021,1013428677844189334),(1034,4612235515313066311762),(1036,76473634987712128386293907),(1038,3837377660034230853670),(1040,131956697178221),(1042,9445818464106941382829),(1043,16845750444),(1045,508960090515251217),(1057,68725986852924),(1058,14765744338),(1062,135255903920318),(1065,563000534983155732),(1073,12953559214),(1078,77380144799408473029337248),(1081,1126004373065261234),(1097,6510305348),(1098,6494006103054195196039),(1107,373841655125557252),(1110,15101305038),(1112,387322213545590788),(1114,16912228445),(1115,508942496047636512),(1118,37480722248671019093557292),(1124,76171551048213166906933438),(1125,1139545960554700990),(1126,15436906601),(1127,1067415241476603984),(1133,68725651284027),(1135,1126030763626258622),(1139,140750441906352),(1149,68725651152941),(1153,22542136057861),(1163,1643868844672458756),(1169,1071984270166999255),(1170,132506655146199),(1193,1076457625304793192),(1196,563000535318634528),(1203,139104396026076),(1205,127558852821199),(1207,1153058959735447774),(1208,1013430876867518624),(1220,436884902143926289),(1221,9076798001593970114695),(1227,1139544861982818492),(1249,132506655170775),(1252,626473226744648405331644784657),(1259,436884902009765913),(1280,68725986967572),(1282,9076870068535266394247),(1290,436884902143983641),(1291,8389492827),(1296,8389353540),(1310,4353900032388126728239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2075409 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x16a07dc3b101dd 0xbba02dc011011e 0x10d445683fd07d6 0x440b2810a811f) (w 0x25c4062837c8217 0x54c2338419065e 0x1c2c06085a7011e 0x46008805b0216)) (q (w 0x1d743ab800d0105 0x294006876880b7 0x71402d84e70eb6 0xa202dc2bb09c6) (w 0x23e04181cf087e 0x62414f841504cd 0x42e04183ed0012 0x20c3a183270ea5))) (q (q (w 0x1ce2086c2c5059e 0x434016854b0216 0x343b0402d89ca 0xb4052876904fe) (w 0x16c0c882bb0e76 0x594057402d8022 0xf8c20f8077035e 0x244386405b8bea)) (q (w 0x1d4c038874300b6 0x138c27384e50eae 0xb410380030576 0xdf2008c7370022) (w 0xb60aa80a70116 0x7fa02dc5290401 0x1c607b82870562 0x8ac06880450015)))) (q (q (q (w 0x10743f080cf05ee 0x2541be40458b4e 0x7ec02d847304fa 0x16e2d985a705ee) (w 0x4dc1ea83dd0009 0x89c46f82250142 0x53c18e832105fa 0x3c31c80de800b)) (q (w 0xfc41f788a706f2 0xad415682af0aee 0xdac01b83a7000a 0x1d402d873d0942) (w 0x27241a7847b0df6 0x114384873b0282 0x400885b30646 0x1bea002c7430a96))) (q (q (w 0x22d424883cd02c2 0x38409d85bf0e76 0x9dc005400f8fc2 0xd14019803b052a) (w 0x1cf4082824b02be 0x2dc05d80bf050a 0x1bec1bf82c500ea 0xd3c08b83a50052)) (q (w 0x22d40a087bb0486 0x16fc2a587090e76 0x1cfc0088005001e 0x3e2cf873e800b) (w 0x6cc3a04005800a 0x2a014c0050022 0x3a407180eb030e 0x33c08740338fc2))))) (q (q (q (q (w 0x1dc20e87e10066 0xdfc16e845c8067 0x90c1d2818d12b2 0xcc384820d0282) (w 0x16fc000873b116a 0x4401487410322 0x1cdc007873f000a 0x2c0768298800b)) (q (w 0x165413b82610332 0x232014c24b0b26 0xd942c8837d06d2 0x9b201bc4170422) (w 0x264059813b058a 0x1dc20e87e101c2 0x288400c833e808b 0x25641d2845d06fe))) (q (q (w 0x6608382430722 0x2c06480ed006d 0x6941a180b50fa6 0xde0af80ad08f6) (w 0x265a02dc1910b4e 0x10dc22e83af119e 0xcdc0c7408b886a 0x57c1a281a50052)) (q (w 0x1415d40298b4e 0x7541798294800b 0xdf40c382c101fa 0x3140eb834d0162) (w 0x119c0a9832f08d2 0x14046c0110832 0x138c02240058576 0xd140af829d0b4e)))) (q (q (q (w 0x1160088005038a 0x246002854b0edd 0x116002804504e1 0x3c4014c47b0051) (w 0x1427180330e1e 0x4402282210e86 0x138c01b83aa8067 0x10fc00c40378b4e)) (q (w 0x100c02d80790282 0x4a42578a208033 0x123408383a508ba 0x144403c8141087e) (w 0x100c01b8019094e 0x14048876f0442 0x9ea00cc0330022 0x643a3874f0052))) (q (q (w 0x14008876f0442 0x1dbc0024019811a 0xd4c27287528053 0x1c22019c015014a) (w 0xe941d040378086 0x41c1f680090486 0x1cec39c843f0282 0x152c46684a7006e)) (q (w 0x1400880330e86 0xa639b80290032 0x2b436c81bf04f9 0xf8c2fa815f02d2) (w 0x139c27287570ea6 0x640148003040e 0x182002c011000a 0x1dc0b182690736)))))) (q (q (q (q (q (w 0x14008c41d0f5a 0x1d0427380198576 0x39401d86588053 0xaa40ab80b70212) (w 0x1d6c00880a50eaa 0x1eb403b824b0052 0x71400c4011800a 0x85439c40118022)) (q (w 0x1400885f90006 0x1d0c45a806a8023 0x166416a80aa8033 0x524384801902e6) (w 0x14008824b0053 0x5b41be40338e76 0x17cc0b985990336 0x1d0c4108346806f))) (q (q (w 0xee39d81490f92 0x4600880050066 0x44019c76f0575 0x1ce40b5814a8023) (w 0x1400885f90006 0xde0bb80368023 0x46002801102a1 0x1fc04083070269)) (q (w 0x1ec43eb404382ce 0x17dc11d83110e12 0x6b2022c0050022 0x73405981cb00ca) (w 0xdf202dc23b0322 0xc2c04b80db0266 0x6442d385f70ace 0x18600280110476)))) (q (q (q (w 0x18439c819f008d 0x76c02d4045808a 0x95c2fb823b0536 0x14008804505be) (w 0x123c0458490800b 0x27240c04011869e 0x9c20e8708808b 0x1b202dc1c706fa)) (q (w 0xd5c12a82630686 0x1c5a030c03f0352 0x16e387800d00b6 0x2064005818b0025) (w 0x6141be81df07e6 0x129412a81c70b32 0xfe01f81a70352 0x25ac030805b019a))) (q (q (w 0xd5c12a85a5094a 0x68c3f1837c80b7 0x95403b841d004e 0x196384806186ae) (w 0x248c05984b312a5 0xfc42c8816f07fe 0x35c45884170172 0x3fc07c804f006a)) (q (w 0x1cf40a0817b08f6 0x100c12a87410e76 0x19437880c106ae 0x1842d2805b0546) (w 0x5f201ac0050e6e 0x3d416d859505ca 0xb541be884508ea 0x1d0c2d98185038e))))) (q (q (q (q (w 0x954252800d12d6 0xaea006c73b000a 0xd4006804f8de2 0x104005400d8e6e) (w 0xc043fd82b907ea 0xd620c820f06ae 0x1412a800d0062 0x1d0c2f78102801b)) (q (w 0x106002800d0a76 0x107416180270565 0xd5c29d82e904a2 0x1cea02dc9250b22) (w 0x3402d8041043a 0x1ce2020c737000a 0x94415e405b8106 0x34002805b0e76))) (q (q (w 0x1792020c7370082 0xf8c00f882505b6 0x1042fa853b0b4a 0x36002800d04a2) (w 0x1242cc82d5005d 0xec3a1801f8be6 0xbe002800d00c2 0x5241a380291041)) (q (w 0x14030800d04aa 0x1bfa014c73b005e 0x1154473882b045e 0x91c386830b1196) (w 0x1d443ab85f30342 0x142d280830e86 0x2a017c029001a 0x209c0ef88630362)))) (q (q (q (w 0x7dc111818b06b6 0x16940e8806309ba 0x4c0054041894a 0x77c439805504f2) (w 0xcac0fb81c1104e 0x1040d481a710c6 0x1dc3d681630616 0x1415d84e30de2)) (q (w 0x1bc2020c029001a 0xaec0a487090032 0x1cec2df800504aa 0xa601780290082) (w 0x12242d584550745 0x141c3a1843f0b8e 0x3742b0806f078e 0x17dc29d8251025e))) (q (q (w 0x3400280290476 0xa612a8034801b 0x36002800d0062 0x2c0ef85451409) (w 0x34406c82750306 0x33c0dd822b010a 0xbe3f085a505ee 0x1694252896b007d)) (q (w 0xd340fa403f84aa 0x13742a282d50352 0x9542d2892312d6 0xd2c07c404186ae) (w 0x12639d87370282 0x137c28385430511 0xa540b781c3096e 0x127c02480b701b2))))))) (q (q (q (q (q (q (w 0x1cf402085930b22 0x272437d82f7007e 0x1cdc39d8709004a 0x1d042d285b30646) (w 0x1841ab8255001a 0x1dd2012c743000a 0x12fc2618507066e 0xfe252815f068a)) (q (w 0xf241e581290485 0x22d401f88210922 0x1cdc39d87090282 0x95403085bf0e82) (w 0x100c0068005004a 0xa44015835e804b 0x70c1a682948057 0x15f42c982f30056))) (q (q (w 0x84c1748925034e 0x3400280250a76 0x1fc0fc80a2804b 0x92401f402b829e) (w 0x9340d381d0807f 0x954017404184a2 0x9f42a2807a805f 0x12940c281c705b6)) (q (w 0x12612a85b30b4a 0xdc416a8395132d 0xf1c03a81930056 0x13ac4e480110dfe) (w 0x50417b80490ea6 0x95401784210e1a 0x1d5c3a285b30646 0x3400280830e86)))) (q (q (q (w 0xfc027402b804a 0x34002802b087e 0x1d0a015c73b004a 0x14015800d048a) (w 0x25ac09581de805f 0xd1400d801300b2 0x1694252817902be 0x7f2009c21304a2)) (q (w 0x6e3f080770082 0xe42d582331191 0x144440a84550592 0x1eec121808f074a) (w 0x6c38480090282 0x1ce41f680130e7a 0x9400680050576 0x10fc2df802b0a96))) (q (q (w 0x2639d8737005e 0x26004800d02a1 0xc400480290009 0xc440a640058012) (w 0x7fc29b805c8013 0x11ec31d821f142a 0x16cc39f81490e12 0x13c400482410b4e)) (q (w 0xcc39d8741000a 0xc440a680f28013 0x1d5451e81fe801b 0x7a4278835106ee) (w 0x1d9c01087568027 0x5c42b585af0026 0x10fc16782090b96 0x24002800d0e86))))) (q (q (q (q (w 0x1ce409e80098e76 0x2439b400d802a 0x39c15087868013 0x107418585a702ae) (w 0xfbc0ba401388f6 0xcd4287850d0ae2 0xd1c07b8a010c16 0x13c445a87430292)) (q (w 0x1400680130b3e 0x2639f80330012 0x1d02006c0bd0669 0x4043a340098012) (w 0x26004873a8027 0x53404d85f90391 0x49c3a140158012 0x524038401b8012))) (q (q (w 0x1cdc16781f106ee 0x167c00284e90036 0x9743d0401b802a 0x2400280150036) (w 0x26019873f0e82 0x5743844015818e 0x79c2ef401b81ae 0x53c16a837d0242)) (q (w 0x15fc4e486fb0326 0x11cc1728357082e 0xc4407a85b30b4a 0x13c4004847b0036) (w 0x540798005002a 0x6c09e87428037 0xec27a80188037 0x87439b87090292)))) (q (q (q (w 0x2400a801b0b7e 0xd200cc7410e76 0xa0200dc73d09ea 0x6400480a901de) (w 0x1f6400d40218e86 0x1e8439b401b800a 0x24010801b04ba 0x1d0400a80050032)) (q (w 0x1d0400283510e72 0x16cc022873a8013 0x13c400487430646 0x240038737000a) (w 0x9c1a0837c802b 0xd5c20e803d0346 0x146419d82d88033 0x237c299855103da))) (q (q (w 0xd3c18f82fd0556 0x1c2200dc241116e 0xb2c00d84a7003a 0x1427880150806) (w 0xe2a00dc5b30012 0x11ec00dc01b0012 0x146448b88928043 0x15441e481ed117a)) (q (w 0x11ec2f440258f4a 0xd3c17e80250a66 0x275c50a8903094e 0x1da4300801d0282) (w 0x904010875f0e2e 0x13c420180090622 0x2a012c015000a 0x1fc0f2809d00d2)))))) (q (q (q (q (q (w 0xdf404a802784fa 0xf3437e805703f6 0x4405a8473078e 0xc8c2d984f10b4e) (w 0x24c0028403003a 0xf5401340118012 0x16cc0fd837d012a 0x1bf405a802788e6)) (q (w 0x169c008813b027e 0x1c24201801d006e 0x940048005002a 0x262a012c0250026) (w 0x1f2014c00b0fa6 0x943a1402b80d2 0x4fc01386fc804b 0x964008822b0276))) (q (q (w 0x6c384801d003e 0x169c2018009000a 0x4623d8025002a 0x1d0c00880210025) (w 0x6e412f84288023 0x163c22e81ff0416 0x11541d285e70af6 0x123424882c505fa)) (q (w 0x8f41c888b7063e 0x236c12085a70806 0x1bea009c43f09e2 0x4c0a180e700e6) (w 0x442df83110c02 0x50438480050012 0x16fc18886010026 0x11ec00480050022)))) (q (q (q (w 0x240038736802b 0x14c0de401b802a 0x11740828a17033a 0xb4c48184a70176) (w 0xf242018709003a 0x13c424684910796 0x225200fc73f087e 0x17c043804d0086)) (q (w 0xac00587d301da 0x46c127815b11ce 0x2e16f80b50112 0x34c50083eb0051) (w 0x1bec05a800b016e 0x169c004813f0616 0x7c005c7090276 0x4400a801b0e6e))) (q (q (w 0x5623d80050012 0x12441e680190df9 0x2400386010026 0x4421f85bf000a) (w 0xd1410b4007802a 0x141c2848711094a 0x11745108a17066e 0x123424883a50796)) (q (w 0x54003843f0806 0x85a003c0090022 0x288450b83370a0e 0xf241e5848d08ba) (w 0x7424884a5068a 0x142018009000e 0x1e00a8011087e 0x6c165800b0e6d))))) (q (q (q (q (w 0x1cec23d8011000e 0x119c1978194800f 0x1c0ac80070836 0x16e405882188017) (w 0xa4a008c4670b1a 0x3140eb837d052e 0x442fc85a704b2 0x2420c814b065e)) (q (w 0x2c0038467000a 0x1ce43a0800702a6 0x1e3a0800506a2 0x2623a811d0111) (w 0x1c39c86b70e85 0x4604182fd0017 0x9fc14f817103b1 0x30c2b683fb0412))) (q (q (w 0x4e167843f10a6 0x4a00ac9c30e79 0x4400280070a96 0x5439f40138e76) (w 0x1e1c2c882f4802b 0x661a2841d032a 0x28f40ff82d10409 0x3c00c873d0942)) (q (w 0x39c3cb80070e7e 0x10fc46d80070e12 0x1944308400f88f6 0xe940ff81230416) (w 0x90c25382d10722 0x275c0a089030f76 0x3c21f88db04ca 0x100c00280070a96)))) (q (q (q (w 0x52007c0110026 0x1c00784e909de 0xd5417d400f800a 0x1bdc2528345109a) (w 0x1cfc39e85a50a76 0x1415d84e909de 0xbf40078019800e 0x1cda007c73b0026)) (q (w 0x4e00385a7032e 0x4540db401b801e 0x173c10180510506 0xe441c3856f028a) (w 0x30c199833d03a6 0x10fc0cf82a90312 0x190c00c800109de 0x1a1c34686890d2a))) (q (q (w 0x1400d873905fe 0x46007801105fa 0x13a4000839f0ea1 0x443a3812f0eb6) (w 0x3e0038005001e 0x10fc42182d70b9d 0x1c4c1c987028023 0x16e412d837c8037)) (q (w 0x17d42d384670bce 0xbf4003800f070a 0x3e00780030e72 0xb41f0808700cd) (w 0x39c12980cb0272 0x262423d82cb0df6 0x4ec00582cf0e76 0x1c002831f0636)))))))) (q (q (q (q (q (w 0x2e0098001001e 0x207400d817b0fb9 0x177421a800d0e7a 0x17bc193852312de) (w 0xb1c16280070b66 0xd2400780050636 0x28544c482db0e86 0x11ec0078005000e)) (q (w 0x1cda006c00b0e76 0x2c006801b8616 0x4c41c7809e801b 0x2240ee81f508a6) (w 0x1bec16d80cf0012 0x1cec4c482cb08f6 0xc7c18d813b059e 0x6c2df8007000a))) (q (q (w 0x26005800f001a 0x2e1d6804b0355 0x2600080090e71 0x1ce400385ef012d) (w 0x3c18d82d10e86 0x2600481e10002 0x4006c0130e71 0x4943a140098012)) (q (w 0x3c003831b058a 0x2423f80470012 0x169c2fa82a68037 0x1f94147401d88ce) (w 0x163c2dd82e304b2 0x178c08f84350836 0xf5c29f801710da 0xf7c00e80c506fa)))) (q (q (q (w 0xc7c18d813b058a 0xc4400280070bea 0x6c18c84670b4e 0x11fc023800f0012) (w 0xa3400bc7370012 0x1ce423385f5003a 0x600380090002 0x6000830b002d)) (q (w 0x13a4004c015000d 0x56002800109de 0x3c003810d0635 0x3e002800109de) (w 0x3c39e800b0031 0x13bc00380150046 0x12007c0050002 0xeec15240158046))) (q (q (w 0xecc3f786f7046e 0x5e39b873d0bee 0x13bc00b800b0e79 0x2e00a8007000a) (w 0x352000c001001e 0xe441c6400f819e 0x1af436d8011062e 0x10fc46d86670c0e)) (q (w 0x1c1da87428023 0xb2c00786fa802f 0x14441f386bd071a 0x10fc00888db04fe) (w 0x1cec11a8229047e 0x1c2a58005002e 0x3e15d80130002 0x8a40084013802a))))) (q (q (q (w 0x4621f88fb047e 0x1427784c90011 0x4c04180098e72 0x152c0084013801e) (w 0x400784ef000e 0x3c0058013000a 0x5c15d400b8e76 0x1d8407d8966801f)) (q (w 0x13bc0048769040e 0x1c002800f09d2 0xdf2004c00b0006 0x464226843503e6) (w 0x17d437d83e9056e 0x1411f84670b4e 0x4113800b0012 0x60058031000e))) (w 0x2c00080030019 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h36 h44 h58 h60 h64 h79 h81 h91 h106 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3945 u14 14) u27 27) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u100 := (R (R (R Z4053 u27 27) u36 36) u91 91)
  have u42 := (R (R (R Z4054 u27 27) u91 91) u106 106)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2075409 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3316 u124 124)⟩,⟨(R u78 Z288 78),Z1296,Z2437,Z3603⟩,⟨Z592,(R (R Z1577 u15 15) u63 63),Z2686,Z3910⟩,⟨(R Z908 u17 17),(R u37 Z1907 37),(R u121 Z2934 121),(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1169 85),(R (R Z2272 u106 106) u124 124),Z3372⟩,⟨Z404,(R (R Z1442 u91 91) u124 124),(R u57 Z2490 57),Z3644⟩,⟨(R u78 Z702 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2793,Z4026⟩,⟨(R (R Z960 u17 17) u27 27),Z1958,(R u60 (R u57 Z3002 57) 60),(R (R Z960 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z116 65),Z1200,(R u42 Z2346 42),Z3471⟩,⟨(R u42 Z475 42),(R u85 Z1490 85),Z2590,Z3742⟩,⟨Z796,(R u100 Z1751 100),(R u127 Z2841 127),(R (R Z4061 u27 27) u91 91)⟩,⟨Z1016,(R u101 Z1998 101),Z3166,Z1016⟩⟩,⟨⟨Z175,Z1225,(R u127 Z2411 127),Z3519⟩,⟨(R u79 Z539 79),(R u78 Z1532 78),Z2646,Z3816⟩,⟨(R u78 Z814 78),(R u100 Z1846 100),Z2907,Z4141⟩,⟨Z1076,Z2053,Z3210,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R (R Z2193 u44 44) u171 171),Z3321⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨Z612,(R u127 Z1588 127),Z2764,(R (R Z3924 u27 27) u91 91)⟩,⟨Z924,(R u37 Z1912 37),(R u121 Z2938 121),Z924⟩⟩,⟨⟨(R u65 Z68 65),Z1187,(R u37 Z2287 37),Z3415⟩,⟨(R u1 Z414 1),Z1447,Z2547,Z3651⟩,⟨(R u78 Z720 78),Z1650,Z2797,(R (R Z4034 u27 27) u91 91)⟩,⟨Z972,(R u37 Z1969 37),(R u121 Z3039 121),Z972⟩⟩,⟨⟨(R u65 Z128 65),Z1206,(R u78 Z2365 78),Z3489⟩,⟨Z488,Z1504,Z2594,Z3749⟩,⟨(R (R Z800 u14 14) u15 15),Z1765,(R Z2855 u117 117),Z4071⟩,⟨Z1036,Z2019,(R (R (R Z3180 u58 58) u64 64) u190 190),Z1036⟩⟩,⟨⟨(R u100 Z180 100),Z1231,(R u79 Z2415 79),Z3525⟩,⟨Z547,(R u78 Z1538 78),(R u60 Z2656 60),Z3825⟩,⟨(R u78 Z818 78),(R u100 Z1866 100),Z2911,Z4152⟩,⟨(R u21 Z1081 21),Z2057,(R u127 Z3261 127),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1154 u151 151),Z2219,Z3326⟩,⟨Z369,Z1337,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨Z616,Z1606,Z2770,Z3932⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z2942 121),Z929⟩⟩,⟨⟨Z87,Z1191,(R u101 Z2311 101),Z3424⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2557,Z3666⟩,⟨(R u79 Z764 79),Z1656,(R Z2804 u117 117),Z4043⟩,⟨Z990,(R u37 Z1973 37),(R (R Z3129 u53 53) u63 63),Z990⟩⟩,⟨⟨Z147,Z1217,(R u78 Z2375 78),Z3496⟩,⟨Z499,Z1515,(R Z2615 u179 179),Z3756⟩,⟨(R u79 (R u78 Z806 78) 79),(R (R Z1788 u33 33) u36 36),(R (R Z2881 u64 64) u184 184),Z4124⟩,⟨Z1040,(R u100 Z2042 100),Z3196,Z1040⟩⟩,⟨⟨Z184,(R u57 Z1254 57),(R u127 Z2420 127),Z3553⟩,⟨Z566,(R u78 Z1542 78),(R u60 Z2665 60),Z3870⟩,⟨Z894,(R u100 Z1870 100),(R u57 Z2926 57),Z894⟩,⟨(R u85 Z1104 85),(R u57 (R u42 Z2074 42) 57),(R u127 Z3293 127),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1159 85),(R u100 Z2254 100),Z3352⟩,⟨(R Z379 u136 136),Z1431,Z2485,Z3637⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1627 u28 28) u160 160),(R Z2778 u53 53),Z4017⟩,⟨Z942,(R u101 Z1939 101),(R u121 Z2977 121),Z942⟩⟩,⟨⟨(R u1 Z92 1),Z1195,Z2332,Z3430⟩,⟨Z462,(R u85 Z1475 85),(R (R Z2565 u58 58) u178 178),Z3691⟩,⟨(R u79 Z775 79),(R u42 Z1729 42),(R (R Z2830 u53 53) u63 63),(R (R Z4055 u27 27) u91 91)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1988 101),(R u127 (R u121 Z3143 121) 127),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R Z163 u36 36),Z1221,Z2387,Z3503⟩,⟨Z516,(R Z1525 u14 14),Z2641,Z3773⟩,⟨(R u79 Z810 79),(R u100 Z1800 100),Z2887,Z4133⟩,⟨(R u21 Z1050 21),(R u100 Z2048 100),Z3206,(R u21 Z1050 21)⟩⟩,⟨⟨Z247,(R u121 Z1280 121),(R u79 Z2426 79),Z3598⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1546 78),(R u100 Z2679 100),Z3901⟩,⟨Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2930 121),Z899⟩,⟨(R u85 Z1109 85),(R u42 Z2135 42),(R u127 Z3300 127),(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,Z2170,Z3317⟩,⟨(R u78 Z290 78),Z1305,Z2439,Z3604⟩,⟨Z599,(R (R (R Z1578 u15 15) u27 27) u63 63),(R u100 Z2689 100),Z3911⟩,⟨Z920,(R u37 Z1908 37),(R u121 Z2935 121),Z920⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),Z2276,Z3376⟩,⟨Z405,(R (R Z1443 u91 91) u124 124),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3645⟩,⟨(R u78 Z705 78),Z1636,Z2794,Z4027⟩,⟨(R (R Z962 u17 17) u27 27),(R u37 Z1959 37),(R u57 Z3013 57),(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z117 65),Z1201,(R Z2353 u14 14),Z3473⟩,⟨(R u42 Z479 42),Z1496,Z2591,Z3743⟩,⟨Z797,(R u100 Z1754 100),(R u127 Z2849 127),(R (R Z4063 u27 27) u91 91)⟩,⟨Z1017,(R u101 Z2000 101),Z3168,Z1017⟩⟩,⟨⟨(R u100 Z176 100),Z1226,(R u79 Z2412 79),Z3521⟩,⟨Z542,Z1533,Z2647,Z3817⟩,⟨(R u78 Z815 78),(R u100 Z1851 100),Z2908,Z4144⟩,⟨(R u21 Z1077 21),(R u100 Z2054 100),(R u127 Z3258 127),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1140 21),(R (R Z2194 u44 44) u171 171),Z3322⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2457 u44 44) u176 176),Z3610⟩,⟨Z613,(R u127 (R u79 Z1589 79) 127),Z2766,Z3925⟩,⟨Z925,(R u37 Z1913 37),(R u121 Z2939 121),Z925⟩⟩,⟨⟨(R u65 Z69 65),Z1188,(R u37 Z2290 37),Z3417⟩,⟨(R u1 Z417 1),(R u21 Z1449 21),Z2548,Z3661⟩,⟨(R u78 Z723 78),Z1653,Z2799,Z4035⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1970 37),Z3105,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2369,Z3491⟩,⟨(R u78 Z491 78),Z1507,Z2606,Z3752⟩,⟨(R (R Z801 u14 14) u15 15),Z1782,Z2859,Z4072⟩,⟨Z1037,Z2025,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1037⟩⟩,⟨⟨Z181,Z1235,(R u127 Z2416 127),Z3545⟩,⟨(R u79 Z551 79),Z1539,(R u60 Z2658 60),Z3854⟩,⟨(R u78 Z819 78),(R u100 Z1867 100),(R u57 Z2923 57),Z4163⟩,⟨(R u21 Z1083 21),Z2064,(R u127 Z3262 127),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),Z2220,Z3327⟩,⟨(R Z375 u136 136),Z1338,Z2482,Z3632⟩,⟨Z617,Z1609,Z2771,Z3933⟩,⟨(R Z930 u81 81),(R u101 Z1936 101),(R u121 Z2943 121),(R Z930 u81 81)⟩⟩,⟨⟨Z88,Z1192,Z2325,Z3425⟩,⟨(R u65 Z449 65),(R u21 Z1462 21),Z2560,Z3668⟩,⟨(R u79 Z772 79),Z1657,Z2806,Z4046⟩,⟨Z995,(R u101 Z1985 101),(R u127 (R u121 Z3132 121) 127),Z995⟩⟩,⟨⟨Z149,Z1218,(R Z2376 u106 106),Z3498⟩,⟨(R u78 Z502 78),Z1518,(R Z2616 u179 179),Z3757⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1796 100),(R Z2882 u184 184),Z4125⟩,⟨Z1041,(R u100 Z2043 100),Z3198,Z1041⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1256 u17 17) u27 27),(R u79 Z2421 79),Z3557⟩,⟨Z567,(R u78 Z1543 78),Z2674,Z3871⟩,⟨Z896,(R u37 Z1873 37),(R u57 Z2927 57),Z896⟩,⟨(R u85 Z1106 85),(R u121 Z2102 121),(R u127 Z3294 127),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1166 85),Z2256,Z3353⟩,⟨Z400,Z1432,Z2486,Z3639⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2790,(R (R Z4018 u27 27) u91 91)⟩,⟨Z943,(R u101 Z1940 101),(R u121 Z2979 121),Z943⟩⟩,⟨⟨(R u1 Z102 1),Z1196,(R u42 Z2335 42),Z3441⟩,⟨(R u42 Z463 42),(R u85 Z1481 85),(R (R Z2567 u58 58) u178 178),Z3692⟩,⟨Z777,(R u42 Z1732 42),(R u127 Z2837 127),(R (R Z4056 u27 27) u91 91)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1995 101),(R u127 (R u121 Z3144 121) 127),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R Z164 u36 36),Z1222,(R (R Z2406 u15 15) u63 63),Z3505⟩,⟨Z521,Z1527,Z2642,Z3810⟩,⟨(R u79 Z811 79),(R u100 Z1801 100),Z2894,Z4134⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2049 100),Z3207,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z1282 u81 81) u91 91),(R u127 (R u79 Z2427 79) 127),Z3599⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1548,Z2680,(R (R Z3902 u27 27) u91 91)⟩,⟨Z903,(R u101 Z1895 101),(R u121 Z2931 121),Z903⟩,⟨(R u85 Z1110 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3304,(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),Z2188,Z3318⟩,⟨(R Z296 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2444,Z3606⟩,⟨Z601,(R (R (R Z1579 u15 15) u27 27) u63 63),(R u100 Z2692 100),Z3916⟩,⟨Z922,(R u37 Z1910 37),(R u121 Z2936 121),Z922⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R u37 Z2278 37),Z3378⟩,⟨Z406,(R (R Z1444 u91 91) u124 124),(R u121 Z2516 121),Z3647⟩,⟨(R u78 Z718 78),Z1645,Z2795,Z4030⟩,⟨Z968,(R u37 Z1960 37),(R u127 (R u121 Z3036 121) 127),Z968⟩⟩,⟨⟨(R u65 Z118 65),Z1202,Z2358,Z3475⟩,⟨(R Z480 u14 14),Z1500,Z2592,Z3746⟩,⟨(R (R Z798 u14 14) u15 15),Z1757,(R u127 Z2850 127),Z4069⟩,⟨Z1032,Z2009,Z3178,Z1032⟩⟩,⟨⟨(R u100 Z177 100),Z1227,Z2413,Z3522⟩,⟨(R u79 Z543 79),(R u78 Z1536 78),(R u60 Z2649 60),Z3823⟩,⟨(R u78 Z816 78),(R u100 Z1855 100),Z2909,Z4146⟩,⟨(R u21 Z1078 21),(R u100 Z2055 100),(R u127 Z3259 127),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2217,Z3323⟩,⟨(R u79 Z346 79),Z1335,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩,⟨Z614,(R u127 (R u79 Z1595 79) 127),Z2767,Z3930⟩,⟨Z926,(R u101 Z1932 101),(R u121 Z2940 121),Z926⟩⟩,⟨⟨(R u65 Z70 65),Z1189,(R Z2299 u173 173),Z3418⟩,⟨(R u1 Z420 1),(R u21 Z1452 21),Z2551,Z3663⟩,⟨(R u79 Z756 79),Z1654,(R Z2802 u117 117),Z4041⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1971 37),(R u57 Z3111 57),(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z139,Z1215,(R u78 Z2370 78),Z3493⟩,⟨(R u78 Z496 78),Z1511,Z2610,Z3754⟩,⟨(R u79 (R u78 Z804 78) 79),Z1785,Z2875,Z4075⟩,⟨Z1038,Z2031,(R (R Z3183 u58 58) u190 190),Z1038⟩⟩,⟨⟨(R u100 Z182 100),(R u57 Z1242 57),(R u79 Z2417 79),Z3548⟩,⟨(R u79 Z556 79),(R u78 Z1540 78),Z2660,Z3866⟩,⟨Z822,(R u100 Z1868 100),(R u57 Z2924 57),Z822⟩,⟨(R u21 Z1085 21),(R u57 (R u42 Z2067 42) 57),(R u127 Z3263 127),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u85 Z1157 85),Z2221,Z3328⟩,⟨(R Z376 u136 136),Z1339,Z2483,Z3633⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1614,(R Z2776 u53 53),Z3936⟩,⟨(R Z932 u81 81),(R u101 Z1937 101),(R u121 Z2944 121),(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1193,Z2329,Z3427⟩,⟨Z455,(R u21 Z1464 21),(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨(R u79 Z773 79),Z1658,Z2812,Z4048⟩,⟨Z1001,(R u101 Z1986 101),(R u121 Z3137 121),Z1001⟩⟩,⟨⟨Z155,Z1219,Z2382,Z3500⟩,⟨(R Z509 u106 106),(R Z1521 u14 14),(R Z2618 u179 179),Z3765⟩,⟨(R u79 Z808 79),(R u100 Z1797 100),(R (R Z2884 u64 64) u184 184),Z4126⟩,⟨(R u21 Z1044 21),(R u100 Z2044 100),Z3199,(R u21 Z1044 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u121 Z1268 121),(R u127 (R u79 Z2424 79) 127),Z3559⟩,⟨Z570,Z1544,(R u100 Z2676 100),Z3872⟩,⟨Z897,(R u37 Z1875 37),(R u57 Z2928 57),Z897⟩,⟨(R u85 Z1107 85),(R u121 Z2106 121),(R u127 Z3298 127),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u85 Z1167 85),(R u100 Z2258 100),Z3357⟩,⟨Z401,Z1434,Z2487,Z3641⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2791,Z4019⟩,⟨Z946,(R u101 Z1941 101),(R u121 Z2981 121),Z946⟩⟩,⟨⟨(R u1 Z103 1),Z1197,(R u42 Z2340 42),Z3443⟩,⟨(R u42 Z469 42),(R u85 Z1484 85),Z2588,Z3694⟩,⟨Z794,(R (R Z1735 u33 33) u36 36),Z2839,(R (R Z4057 u27 27) u91 91)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1996 101),(R u121 Z3150 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z172,Z1223,(R (R Z2408 u15 15) u63 63),Z3506⟩,⟨(R (R Z533 u15 15) u27 27),(R u78 Z1529 78),Z2644,Z3811⟩,⟨(R u79 Z812 79),Z1808,Z2903,Z4137⟩,⟨(R u85 Z1060 85),(R u100 Z2050 100),Z3208,(R u85 Z1060 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1288,(R u127 (R u79 Z2428 79) 127),Z3601⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,(R u100 Z2683 100),Z3903⟩,⟨(R Z904 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2932 121),(R Z904 u17 17)⟩,⟨(R u85 Z1111 85),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3305,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R (R Z2191 u44 44) u171 171),Z3319⟩,⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2450,Z3608⟩,⟨Z611,(R u127 Z1583 127),Z2753,Z3923⟩,⟨Z923,(R u37 Z1911 37),(R u121 Z2937 121),Z923⟩⟩,⟨⟨(R u65 Z67 65),Z1182,(R u37 Z2284 37),Z3412⟩,⟨(R u1 Z408 1),(R (R Z1445 u91 91) u124 124),Z2541,Z3649⟩,⟨(R u78 Z719 78),Z1648,Z2796,Z4032⟩,⟨Z969,(R u37 Z1961 37),(R u127 (R u121 Z3037 121) 127),Z969⟩⟩,⟨⟨(R u65 Z126 65),Z1205,(R u78 Z2359 78),Z3488⟩,⟨(R u78 Z486 78),Z1501,Z2593,Z3747⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1763 u97 97) u106 106),(R u127 Z2852 127),Z4070⟩,⟨Z1033,Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1033⟩⟩,⟨⟨Z178,Z1228,(R u127 Z2414 127),Z3524⟩,⟨(R u79 Z545 79),Z1537,(R u60 Z2652 60),Z3824⟩,⟨(R u78 Z817 78),(R u100 Z1865 100),Z2910,Z4150⟩,⟨(R u21 Z1080 21),(R u100 Z2056 100),(R u127 Z3260 127),(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),Z2218,Z3325⟩,⟨(R Z349 u69 69),Z1336,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨Z615,(R u127 (R u79 Z1599 79) 127),Z2768,Z3931⟩,⟨Z927,(R u101 Z1933 101),(R u121 Z2941 121),Z927⟩⟩,⟨⟨(R u65 Z71 65),Z1190,(R u101 Z2304 101),Z3420⟩,⟨(R u1 Z421 1),(R u21 Z1456 21),Z2553,Z3665⟩,⟨(R u79 Z763 79),Z1655,(R Z2803 u117 117),Z4042⟩,⟨Z989,(R u37 Z1972 37),(R u57 Z3112 57),Z989⟩⟩,⟨⟨Z141,Z1216,(R u78 Z2371 78),Z3495⟩,⟨(R u78 Z497 78),Z1513,Z2613,Z3755⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1787 u33 33) u36 36),(R (R Z2880 u64 64) u184 184),Z4077⟩,⟨Z1039,(R Z2034 u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1039⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1245 57),(R u127 (R u79 Z2418 79) 127),Z3550⟩,⟨Z565,Z1541,(R u60 Z2662 60),Z3868⟩,⟨Z883,(R u100 Z1869 100),(R u57 Z2925 57),Z883⟩,⟨(R u85 Z1103 85),(R u57 (R u42 Z2070 42) 57),(R u127 Z3292 127),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1158 85),Z2222,Z3351⟩,⟨(R Z377 u136 136),Z1340,Z2484,Z3635⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1620,(R Z2777 u53 53),Z3938⟩,⟨Z936,(R u101 Z1938 101),(R u121 Z2945 121),Z936⟩⟩,⟨⟨(R u1 Z91 1),Z1194,(R u42 Z2330 42),Z3428⟩,⟨Z459,(R Z1470 u157 157),(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨(R u79 Z774 79),Z1712,Z2813,(R (R Z4050 u27 27) u91 91)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1987 101),(R u121 Z3138 121),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z158,Z1220,Z2383,Z3501⟩,⟨Z512,(R Z1524 u14 14),(R Z2619 u179 179),Z3769⟩,⟨(R u79 Z809 79),(R u100 Z1799 100),(R (R Z2885 u64 64) u184 184),Z4129⟩,⟨(R u21 Z1046 21),Z2045,Z3205,(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 Z187 100),(R u121 Z1271 121),(R u127 Z2425 127),Z3560⟩,⟨Z576,(R u78 Z1545 78),Z2677,Z3895⟩,⟨Z898,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z898⟩,⟨(R u85 Z1108 85),(R u121 Z2109 121),(R u127 Z3299 127),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1168 85),(R u100 Z2267 100),Z3359⟩,⟨Z403,Z1437,Z2488,Z3642⟩,⟨(R u78 Z651 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2792,Z4025⟩,⟨(R (R Z957 u17 17) u27 27),Z1957,(R u60 (R u57 Z3001 57) 60),(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z104 1),Z1199,(R u42 Z2341 42),Z3445⟩,⟨(R u42 Z474 42),(R u85 Z1487 85),Z2589,Z3696⟩,⟨Z795,(R u100 Z1750 100),(R u127 Z2840 127),(R (R Z4058 u27 27) u91 91)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1997 101),Z3158,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u100 Z174 100),Z1224,Z2409,Z3517⟩,⟨(R (R Z538 u15 15) u27 27),Z1530,Z2645,Z3813⟩,⟨(R u79 Z813 79),Z1811,Z2906,Z4139⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2051,Z3209,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u78 Z287 78),Z1294,Z2435,Z3602⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1576 u15 15) u27 27) u63 63),(R u100 Z2685 100),Z3908⟩,⟨(R Z906 u17 17),(R u37 Z1906 37),(R u121 Z2933 121),(R Z906 u17 17)⟩,⟨(R u85 Z1112 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3306,(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
