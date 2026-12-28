import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev n4 := ReplayFast.Store4.node
private abbrev l := ReplayFast.lf
set_option maxRecDepth 524288 in
private def sShared : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x7803980e0066) (l 2023635) (l 0xc105f02f01600a0) (l 1286173)) (n4 (l 14161240211) (l 0x7e03900f8064) (l 0x7883841a20cd) (l 1286173)) (n4 (l 92919001325701) (l 0x7203580c8056) (l 35738356244535) (l 1286173)) (n4 (l 3260675) (l 680005) (l 811091) (l 1286173))) (n4 (n4 (l 0xec06e034019c0c4026) (l 0x7e82f417609d) (l 32988906012708) (l 1286173)) (n4 (l 62129454243941) (l 16577650871) (l 14832771277) (l 1286173)) (n4 (l 6778560517) (l 237593) (l 3293473) (l 1286173)) (n4 (l 0x7203800c8060) (l 0xe805802a414c088) (l 3211543) (l 1286173))) (n4 (n4 (l 2056379) (l 0x6082f416a0ad) (l 0xfc07003741b40cc) (l 1286173)) (n4 (l 12483674284) (l 237587) (l 17593863946248) (l 1286173)) (n4 (l 16980549813) (l 3309933) (l 0x7a02f016a0b2) (l 1286173)) (n4 (l 98966247473176) (l 4765048839) (l 3326251) (l 1286173))) (n4 (n4 (l 14966989007) (l 22541666164741) (l 3228003) (l 1286173)) (n4 (l 0x4f00f803d01d00d005801c) (l 0x7202700c801c) (l 3244363) (l 1286173)) (n4 (l 0x7e03800f8060) (l 47830433718291) (l 3342667) (l 1286173)) (n4 (l 3260715) (l 1286173) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 16040730831) (l 0x7883841a20cf) (l 1466419) (l 1286173)) (n4 (l 15906218125) (l 10134560903) (l 0x1ec0ee074039c18c0a6) (l 1286173)) (n4 (l 62126769446929) (l 3227943) (l 53330676293649) (l 1286173)) (n4 (l 0x2d8070036819009802c) (l 0x81004800c004) (l 3326247) (l 1286173))) (n4 (n4 (l 0x788304162091) (l 0x4101f00f0060020) (l 12953575599) (l 1286173)) (n4 (l 62129722499121) (l 0x5e02d41640a4) (l 68726792429645) (l 1286173)) (n4 (l 0x6d02e8136092) (l 0x5e82d415a09d) (l 53330676293657) (l 1286173)) (n4 (l 0x11a02d00e8036012) (l 1007699) (l 62126769446959) (l 1286173))) (n4 (n4 (l 3342687) (l 35737416622121) (l 0x1e80ec07403941c40a4) (l 1286173)) (n4 (l 417811) (l 15436906723) (l 0x1600a00488238118088) (l 1286173)) (n4 (l 565253) (l 0x7202d80c8036) (l 0x7e837419a09d) (l 1286173)) (n4 (l 0x6002d0080034) (l 0x6b826412e087) (l 1695949) (l 1286173))) (n4 (n4 (l 0xe605702a014e086) (l 1974385) (l 0x73835c19e0c7) (l 1286173)) (n4 (l 0x6801800a404c024) (l 0x680148098048008) (l 0x13e02000fc07402e) (l 1286173)) (n4 (l 11074084997) (l 30239321546759) (l 0x7002600c0018) (l 1286173)) (n4 (l 15906513101) (l 0x7883a41ce0e5) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 0x1ec0ee074039c1c40c6) (l 0x73835c18e087) (l 3557007385) (l 1286173)) (n4 (l 12819226791) (l 0xfa07b03b81bc0be) (l 22541129293831) (l 1286173)) (n4 (l 12148170899) (l 434205) (l 0x7202d00c8034) (l 1286173)) (n4 (l 0x7002d00c0034) (l 0x1ec0de06c035c1a40c6) (l 4094074917) (l 1286173))) (n4 (n4 (l 0x6d03581a6092) (l 0xfd07a03b01b80bc) (l 1499191) (l 1286173)) (n4 (l 0xdc05e027413408c) (l 0x1e80ec07403941c40c4) (l 974903) (l 1286173)) (n4 (l 62125695688721) (l 0xfd07d03d01d80dc) (l 99517413531813) (l 1286173)) (n4 (l 0x6b02600ac018) (l 16040714439) (l 56628540153895) (l 1286173))) (n4 (n4 (l 1884262) (l 0x6082f81780b0) (l 0x6c03401940c4044) (l 1286173)) (n4 (l 0x7e82f415a09d) (l 10403111059) (l 14430134419) (l 1286173)) (n4 (l 12953575607) (l 8389615707) (l 16040845503) (l 1286173)) (n4 (l 0x7202600c8018) (l 35736342700049) (l 1384489) (l 1286173))) (n4 (n4 (l 3187075) (l 15906250925) (l 62128917192721) (l 1286173)) (n4 (l 0x7883bc1ce0af) (l 0x7882c415a0a9) (l 3195173) (l 1286173)) (n4 (l 0x7e02400f8010) (l 8389615675) (l 0x6082fc16e0af) (l 1286173)) (n4 (l 0x7a02d41640a4) (l 2056315) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 0x6801800a404c008) (l 0x70834419e091) (l 35738222026805) (l 1286173)) (n4 (l 0xe106f03701b00a0) (l 1728691) (l 59930162520133) (l 1286173)) (n4 (l 6913040483) (l 12819325111) (l 3162443) (l 1286173)) (n4 (l 8255168603) (l 3293443) (l 98966515908636) (l 1286173))) (n4 (n4 (l 0x24c06601b00b804e006) (l 745555) (l 3285391) (l 1286173)) (n4 (l 4630585349) (l 1941613) (l 1835104) (l 1286173)) (n4 (l 22541666164743) (l 4094042157) (l 0x7303580cc056) (l 1286173)) (n4 (l 0x6082f417609d) (l 99517145063557) (l 3326211) (l 1286173))) (n4 (n4 (l 0xf107703b01d00b0) (l 0x7002a00c0028) (l 15101321423) (l 1286173)) (n4 (l 47832446984211) (l 95118293082253) (l 12819325083) (l 1286173)) (n4 (l 0xec068033818808c026) (l 0xf007683901980ac) (l 204819) (l 1286173)) (n4 (l 0xe106f03701a00a0) (l 0x4c00e004001880b8058010) (l 0xbe05b82c814c096) (l 1286173))) (n4 (n4 (l 0x9500e805c02c) (l 53328528744465) (l 0x7e82f416a0ad) (l 1286173)) (n4 (l 0x7d03d81bc0be) (l 0x7883bc1da0d1) (l 0xc005f82e816c0ae) (l 1286173)) (n4 (l 0xb605702a014e086) (l 12819341499) (l 2023603) (l 1286173)) (l 1286173)))) (n4 (n4 (n4 (n4 (l 0x1a00b0050024411c088) (l 3244383) (l 0x7282d41520a5) (l 1286173)) (n4 (l 0xf605f02dc14c096) (l 5436465223) (l 30238247673863) (l 1286173)) (n4 (l 0x7883b41ca0cd) (l 0x7601b80c804c016) (l 68727060930605) (l 1286173)) (n4 (l 56628540203047) (l 1277980) (l 53332690001999) (l 1286173))) (n4 (n4 (l 8389492796) (l 8254873627) (l 35738289143856) (l 1286173)) (n4 (l 0x5b026006c018) (l 55528894308389) (l 1007667) (l 1286173)) (n4 (l 35738221912093) (l 0x7382dc1520a7) (l 95119098552453) (l 1286173)) (n4 (l 16040845519) (l 62125695688745) (l 0x7282d415a0a5) (l 1286173))) (n4 (n4 (l 3318163) (l 2617434119) (l 0x6d02e813809b) (l 1286173)) (n4 (l 1630279) (l 0x6b82dc132097) (l 0x7b03b81bc0be) (l 1286173)) (n4 (l 12953575611) (l 14967087323) (l 0x22803400e0060024004) (l 1286173)) (n4 (l 0x7282d414a085) (l 55528894341157) (l 0x1ec0be05b82c814c096) (l 1286173))) (n4 (n4 (l 0x5b82a414e087) (l 7047274537) (l 0x6c0280132096) (l 1286173)) (n4 (l 1867876) (l 0x7883a41ca0a9) (l 16846119099) (l 1286173)) (n4 (l 87971199107208) (l 0x7302400cc010) (l 1908841) (l 1286173)) (n4 (l 0x7e83b41ca0ad) (l 0x7e02d80f8036) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 0x7e83b41ba0bd) (l 62126769446953) (l 4093911069) (l 1286173)) (n4 (l 35738154827808) (l 68723839311901) (l 1237015) (l 1286173)) (n4 (l 0x2d807c03801b409802c) (l 0x7282a414a085) (l 0x1f40f607a03881a40b2) (l 1286173)) (n4 (l 3219847) (l 0x6082c415a0a9) (l 2072827) (l 1286173))) (n4 (n4 (l 0xdc050027413408c) (l 0x2d807c036819009802c) (l 1794253) (l 1286173)) (n4 (l 35738221944865) (l 1966192) (l 0x7802400e0010) (l 1286173)) (n4 (l 1532077) (l 0x5b826412e087) (l 3260711) (l 1286173)) (n4 (l 62128917192781) (l 0x24806401a00b004a004) (l 0x7e83b41ca0cd) (l 1286173))) (n4 (n4 (l 68723570810925) (l 0xf107703a01a00b0) (l 2023639) (l 1286173)) (n4 (l 0x7202400c8010) (l 3288703013) (l 8255135771) (l 1286173)) (n4 (l 1204357) (l 7449747535) (l 4094124083) (l 1286173)) (n4 (l 11879686309) (l 0x27c04001f80e806c02e) (l 0x7602b814808c016) (l 1286173))) (n4 (n4 (l 62129454243881) (l 3959873587) (l 56628003282983) (l 1286173)) (n4 (l 0x1f40de06e036c1a409a) (l 3326241) (l 86321394720901) (l 1286173)) (n4 (l 0xe006f83681ac0ce) (l 3211583) (l 0x708284132091) (l 1286173)) (n4 (l 0xf0077839819c0ae) (l 2056439) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 12819243183) (l 385069) (l 62128917192783) (l 1286173)) (n4 (l 15906480269) (l 62129856897071) (l 0x7e03c00f8070) (l 1286173)) (n4 (l 0xec06e034019c08c026) (l 83572547584016) (l 3309867) (l 1286173)) (n4 (l 0x7382dc14e087) (l 16846119067) (l 11074117765) (l 1286173))) (n4 (n4 (l 0x7883b419a0ad) (l 0x5b02a006c028) (l 3162467) (l 1286173)) (n4 (l 0x7883841a2091) (l 0x708304142099) (l 85772107743256) (l 1286173)) (n4 (l 0x1a00b0050024411c08c) (l 3342691) (l 0x7883041620a9) (l 1286173)) (n4 (l 1581121) (l 8389607484) (l 0x7883b41ca0ad) (l 1286173))) (n4 (n4 (l 15906611405) (l 8254906427) (l 53332689952801) (l 1286173)) (n4 (l 12684992677) (l 7315529805) (l 0xfd07d03b01b80bc) (l 1286173)) (n4 (l 7047258153) (l 0x7e83c41da0cd) (l 0x7083641ae099) (l 1286173)) (n4 (l 7986667575) (l 0x7302600cc018) (l 35738221977645) (l 1286173))) (n4 (n4 (l 2056403) (l 0xd2059026812c093) (l 12550824083) (l 1286173)) (n4 (l 62129856946225) (l 68723839311917) (l 3178801) (l 1286173)) (n4 (l 12819292335) (l 0x66827412208d) (l 3178773) (l 1286173)) (n4 (l 0x70834419a091) (l 9798992004) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 6778626117) (l 1695823) (l 1433647) (l 1286173)) (n4 (l 0x7103701a00a0030) (l 99517413499013) (l 2617319431) (l 1286173)) (n4 (l 0x680328188088024) (l 3178813) (l 0x6d8274136093) (l 1286173)) (n4 (l 14967038159) (l 2056437) (l 0x1ec0d806b834818c096) (l 1286173))) (n4 (n4 (l 2214797321) (l 1532079) (l 0x7103601a00a0030) (l 1286173)) (n4 (l 52232641372183) (l 3277151) (l 0x7883041620ad) (l 1286173)) (n4 (l 0x7e82f416a09d) (l 0x16e03801bc09c02e) (l 1204359) (l 1286173)) (n4 (l 35738222026781) (l 0x22c03600c005c024006) (l 0x7203000c8040) (l 1286173))) (n4 (n4 (l 0x1e80ec07403941880a4) (l 0x7e83841ba0cd) (l 56630687883271) (l 1286173)) (n4 (l 0x600260080018) (l 11745419407) (l 0xec06e034019c0c4046) (l 1286173)) (n4 (l 35736342732817) (l 0x7883a41ce0a9) (l 0x15e030017c0b404e) (l 1286173)) (n4 (l 0x7a02f016c0a401a) (l 4228243495) (l 0x7002700c001c) (l 1286173))) (n4 (n4 (l 647245) (l 0x2400400108070030010) (l 0x6702b811e086) (l 1286173)) (n4 (l 1433773) (l 3277107) (l 0x7601f00dc04c016) (l 1286173)) (n4 (l 7315497029) (l 0x6c0280132088) (l 3326229) (l 1286173)) (l 1286173)))) (n4 (n4 (n4 (n4 (l 62125695672361) (l 0x1ec0de06c035c18c096) (l 11208302727) (l 1286173)) (n4 (l 2072701) (l 16980549861) (l 16040452263) (l 1286173)) (n4 (l 1474612) (l 745549) (l 68723570860061) (l 1286173)) (n4 (l 1572928) (l 56631493189671) (l 0x1e80ec07283881880a4) (l 1286173))) (n4 (n4 (l 0x6082f41760b5) (l 0x7802d80e0036) (l 1794139) (l 1286173)) (n4 (l 1859763) (l 7986798647) (l 12685025453) (l 1286173)) (n4 (l 3326271) (l 3178861) (l 2056411) (l 1286173)) (n4 (l 0x7602f015c0a4016) (l 3293535) (l 0x6082c415e0a9) (l 1286173))) (n4 (n4 (l 188435) (l 0x5b82bc1520a7) (l 434195) (l 1286173)) (n4 (l 0x7882c4152091) (l 0x5b826412e093) (l 6376005711) (l 1286173)) (n4 (l 0x6002d8080036) (l 68727060930661) (l 4764917767) (l 1286173)) (n4 (l 0x7302700cc01c) (l 0x1fa0fa07a03b01b80bc) (l 16175194287) (l 1286173))) (n4 (n4 (l 0x1ec0ee074039c1c40a6) (l 68723570860085) (l 0x13e01f80e806c02e) (l 1286173)) (n4 (l 6510215200) (l 0xf405e02d41640a4) (l 5436448837) (l 1286173)) (n4 (l 0xf605f02dc164096) (l 0xe006e836819809c) (l 0x7e83c41da0ad) (l 1286173)) (n4 (l 0x6d82ec13a09b) (l 0x6b82dc12e093) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 3326245) (l 26940786663461) (l 3178789) (l 1286173)) (n4 (l 3288719399) (l 3293515) (l 0x3e01b80c804c016) (l 1286173)) (n4 (l 97318390276241) (l 15906218149) (l 14698602707) (l 1286173)) (n4 (l 712787) (l 3309923) (l 13356032135) (l 1286173))) (n4 (n4 (l 30239992635415) (l 0x7602f015c0a4046) (l 4228341787) (l 1286173)) (n4 (l 0x5b024006c010) (l 35737416572945) (l 974951) (l 1286173)) (n4 (l 0x77839c18e0a7) (l 35738356162593) (l 53332622835744) (l 1286173)) (n4 (l 0x7002d80c0036) (l 0x7382dc15e0a7) (l 9463472261) (l 1286173))) (n4 (n4 (l 0xfd07d03d01b80bc) (l 1007735) (l 0x60828413a091) (l 1286173)) (n4 (l 1253401) (l 1728595) (l 3277119) (l 1286173)) (n4 (l 1679437) (l 7449600047) (l 0x6082f81600a0) (l 1286173)) (n4 (l 88521223381137) (l 16040911055) (l 0x6082fc1760b7) (l 1286173))) (n4 (n4 (l 1613893) (l 0x7d03d81dc0be) (l 0x7a03b01880a4032) (l 1286173)) (n4 (l 11879702695) (l 0x7e03000f8040) (l 0x1f80c005e82e815809c) (l 1286173)) (n4 (l 11208417415) (l 0x7803000e0040) (l 8254890043) (l 1286173)) (n4 (l 974899) (l 0x70837c1b60d7) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 13221798021) (l 0x70828413a091) (l 0x7e03980f8066) (l 1286173)) (n4 (l 2007251) (l 0x6082f416a09d) (l 0x7a02f016a0a4) (l 1286173)) (n4 (l 974935) (l 16040583343) (l 15504023779) (l 1286173)) (n4 (l 92919001325703) (l 26941189333009) (l 0x7303800cc060) (l 1286173))) (n4 (n4 (l 0x7e830417a09d) (l 68727732019261) (l 16040452239) (l 1286173)) (n4 (l 53330676293661) (l 16040714383) (l 7584161833) (l 1286173)) (n4 (l 0x1e20ee07603a01a00b0) (l 0x70828413a099) (l 68727664902204) (l 1286173)) (n4 (l 29140078370853) (l 974931) (l 47830433718279) (l 1286173))) (n4 (n4 (l 13355901063) (l 0x7003000c0040) (l 14967070935) (l 1286173)) (n4 (l 0xfc07683901980ac) (l 4228243471) (l 0x7883041620af) (l 1286173)) (n4 (l 3162371) (l 0xb00548298148088) (l 3195139) (l 1286173)) (n4 (l 0x7382bc1520a7) (l 14027448519) (l 303109) (l 1286173))) (n4 (n4 (l 16577781943) (l 3195211) (l 35737416605737) (l 1286173)) (n4 (l 4228259887) (l 98965710602256) (l 2023655) (l 1286173)) (n4 (l 2023669) (l 0x60828413a099) (l 92919001391241) (l 1286173)) (n4 (l 1490998) (l 0x7302d80cc036) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 1794255) (l 35738356211759) (l 1368103) (l 1286173)) (n4 (l 12282405043) (l 68723839311931) (l 0x1b80bc050027413408c) (l 1286173)) (n4 (l 0x6b82dc12e087) (l 7047274597) (l 0xf107703b01d00d0) (l 1286173)) (n4 (l 0xe405602a014a084) (l 3227941) (l 26941055115281) (l 1286173))) (n4 (n4 (l 62126769446957) (l 0x5e82ec16a09d) (l 56628540137479) (l 1286173)) (n4 (l 3244349) (l 1826911) (l 3195179) (l 1286173)) (n4 (l 14161207443) (l 0xd8050026412c088) (l 4094074931) (l 1286173)) (n4 (l 0xbc050027413408c) (l 47832447000599) (l 0x6b826412e093) (l 1286173))) (n4 (n4 (l 15101321435) (l 1482805) (l 3342715) (l 1286173)) (n4 (l 155655) (l 0xa5016809c04c) (l 0x16e037819809c02e) (l 1286173)) (n4 (l 34638307680279) (l 6375989319) (l 0x72833418a085) (l 1286173)) (n4 (l 0xf605f02dc1640a6) (l 0x13e02000fc06c02e) (l 12550840499) (l 1286173))) (n4 (n4 (l 3350935) (l 0x7883bc1da0b1) (l 15101321431) (l 1286173)) (n4 (l 53328528777241) (l 0x7e830417a0ad) (l 16980598971) (l 1286173)) (n4 (l 0x7e83841ba09d) (l 0x24c06601700a004e006) (l 62129856716849) (l 1286173)) (l 1286173)))) (n4 (n4 (n4 (n4 (l 0x7282b41520a5) (l 1876069) (l 35736342732825) (l 1286173)) (n4 (l 0x7802d00e0034) (l 12282388627) (l 11611185293) (l 1286173)) (n4 (l 434201) (l 0x1e80e807283881880a4) (l 2056371) (l 1286173)) (n4 (l 0x1bc0d806b834818c096) (l 0x22c05601b005c024006) (l 7315365933) (l 1286173))) (n4 (n4 (l 7449485359) (l 0x4f008003d01d00d005801c) (l 11208351879) (l 1286173)) (n4 (l 1179664) (l 35738356260897) (l 0x22c05600c005c024006) (l 1286173)) (n4 (l 16577781975) (l 3691405331) (l 2214797335) (l 1286173)) (n4 (l 671812) (l 2023651) (l 2023607) (l 1286173))) (n4 (n4 (l 0x6082fc17a0a1) (l 3691421747) (l 1450033) (l 1286173)) (n4 (l 1417261) (l 0x7083741b609d) (l 0xfc07803b41980ac) (l 1286173)) (n4 (l 3244331) (l 57731273498665) (l 4094009381) (l 1286173)) (n4 (l 84122371432581) (l 0x1ec0de06b834818c096) (l 0xf605b82c814c096) (l 1286173))) (n4 (n4 (l 14832853147) (l 1761367) (l 0x6b02d80ac036) (l 1286173)) (n4 (l 0x6801800a4048008) (l 16040911023) (l 0x1ec0ee073838818c0a6) (l 1286173)) (n4 (l 0xdc05e028013a08c) (l 7449862223) (l 0x6c03401940c4024) (l 1286173)) (n4 (l 53332690034775) (l 14698569875) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 0x7d03b81bc0be) (l 1245208) (l 16175194343) (l 1286173)) (n4 (l 1007715) (l 0x7302d00cc034) (l 14698569883) (l 1286173)) (n4 (l 2007219) (l 0x7e830417a0b5) (l 0x7e02d00f8034) (l 1286173)) (n4 (l 16443547829) (l 0x1a00a00488238118088) (l 14967070931) (l 1286173))) (n4 (n4 (l 679955) (l 0x7e83ec1da0bd) (l 3342701) (l 1286173)) (n4 (l 0x7802600e0018) (l 0x7e83c41da0e5) (l 2064508) (l 1286173)) (n4 (l 0x7802700e001c) (l 35738289143840) (l 3162411) (l 1286173)) (n4 (l 0x74839c1ca0a9) (l 0xf405e02d41640a4) (l 3959857203) (l 1286173))) (n4 (n4 (l 16175194319) (l 0x5b02d006c034) (l 811059) (l 1286173)) (n4 (l 1753174) (l 0x7601f00dc064016) (l 16040468655) (l 1286173)) (n4 (l 0xc40520230110085) (l 3260709) (l 0x6c026412c088) (l 1286173)) (n4 (l 0xc105f02f01600a0) (l 4630814725) (l 0x7882c415a091) (l 1286173))) (n4 (n4 (l 679987) (l 3227907) (l 14631420108) (l 1286173)) (n4 (l 30238247673875) (l 1318945) (l 35738289045536) (l 1286173)) (n4 (l 59930162274341) (l 0x7601f00dc064026) (l 12685107355) (l 1286173)) (n4 (l 0x600240080010) (l 53328528777233) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 0x13e02000fc074036) (l 3277077) (l 3211615) (l 1286173)) (n4 (l 30239724216359) (l 3309887) (l 1712209) (l 1286173)) (n4 (l 204805) (l 1548349) (l 73733) (l 1286173)) (n4 (l 55528088969221) (l 1564735) (l 8389607532) (l 1286173))) (n4 (n4 (l 0x7382a414e087) (l 6510329936) (l 0x1ec0e8073838818c0a6) (l 1286173)) (n4 (l 1351717) (l 7449468967) (l 35738221977629) (l 1286173)) (n4 (l 4228358203) (l 3277117) (l 62129856897103) (l 1286173)) (n4 (l 4764803079) (l 0xe106f03601a00a0) (l 0x60027008001c) (l 1286173))) (n4 (n4 (l 0x7e83841ba0db) (l 0x1ec0de06c035c1a4096) (l 0x6082f01600a0) (l 1286173)) (n4 (l 0x7103701b00d0030) (l 0xe80548298148088) (l 16980599003) (l 1286173)) (n4 (l 0x70837419a09d) (l 0x7e02700f801c) (l 0x24806401600a004a004) (l 1286173)) (n4 (l 0x7d03d81dc0de) (l 47832446984199) (l 56627600613383) (l 1286173))) (n4 (n4 (l 0x7882c415e0a9) (l 0x6082f81780a0) (l 68723839311925) (l 1286173)) (n4 (l 0xf107603a01a00b0) (l 3227925) (l 0x6082f415a09d) (l 1286173)) (n4 (l 62125695639569) (l 1376296) (l 7315234853) (l 1286173)) (n4 (l 0xfd07d03d01d80bc) (l 0x7e02600f8018) (l 1286173) (l 1286173)))) (n4 (n4 (n4 (l 483375) (l 0x7e82f41760b5) (l 7315267629) (l 1286173)) (n4 (l 0x5b027006c01c) (l 3309947) (l 0x7883bc19e0af) (l 1286173)) (n4 (l 0x1e00c005882b81580a8) (l 3252619) (l 2483101701) (l 1286173)) (n4 (l 3309861) (l 7584161893) (l 1286173) (l 1286173))) (n4 (n4 (l 2007267) (l 0x1f40be05e02ec16409a) (l 0x1d80e807283881880a4) (l 1286173)) (n4 (l 14027432133) (l 0x17a03e01ec0b403a) (l 1957999) (l 1286173)) (n4 (l 0xb101980c8063) (l 0x70830414209d) (l 0x7303000cc040) (l 1286173)) (n4 (l 12550856883) (l 2056419) (l 1286173) (l 1286173))) (n4 (n4 (l 0x7803900e0064) (l 0x7e830417a0bb) (l 3154436111) (l 1286173)) (n4 (l 0x7883bc1ce0cf) (l 0xf107703b01a00b0) (l 0xe805802a414c0a4) (l 1286173)) (n4 (l 97318524493969) (l 15906349229) (l 0x26403a01b00d0066012) (l 1286173)) (n4 (l 6510329888) (l 14967070875) (l 1286173) (l 1286173))) (n4 (n4 (l 0x15e02f81680ac04e) (l 55528357437477) (l 1543577607) (l 1286173)) (n4 (l 0x7e83741b609d) (l 15906480325) (l 3277079) (l 1286173)) (n4 (l 434181) (l 483373) (l 13355786375) (l 1286173)) (n4 (l 0xe805802a4148088) (l 0x1d00b00548298148088) (l 1286173) (l 1286173)))))) (l 1286173) (l 1286173) (l 1286173))
set_option maxRecDepth 524288 in
private def pShared : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1eea3e5c77915e21f0e89487328f772ee44ec47b387721eae64c8b388f4755843cd898109c209ea3cdd30108b25584904827a8f27178c68088a88df7526437d8eb88f17526459c4783a292412435480e900c21164ab08da104b21c4c13d87730e8642c44a487688ef73204158913104f11dce1cc806113f219646d0956104851dae41482288ec726a4121473ba2521cea3adc5bb1b5246423a9c5ab27f238623a5d6c10a251d0e82486a90bd512ae28084aa8e77038c1e18ae125f20d62399d62907c11cae8d4975904851c8e0a48c311ac11c6e35483908e2702e4470823a8e17566411c96588e07002c2c985988df7408459c46f3a14254c2375ca8921011b8e28082711dc21f0236dc42127711b4eb14823307c231449f046cb837605ca361d00908821f0235dc1710d6745848dc46ab9712402431c84cb00161f0489097712d924ec2351cc890d37074486c4693a5b247646ac41839512060c840468b81122b84b08468399522c447e4467b83e22ea2339c1f12bd119ae0f896208cc707c4018465b83e212422f1c1090bc5166e084859a8ca70424748464b821252022e1d0e10b8516ae87085aa8c87438469c45f398f217ca31dcc79184118ce63c8e708c5731e45ec45db8c52176a2ddc6290b75168e31485a28c4718a49e0460b8382182a2e9c1c10ba516ce0e085b28c3729e457c4613a2e22be2305d0c909f1180e71884f88bf7332427c45f3a30213e22f5d58116e1178e5188b708bb727445b845d3a8c22dc22e5cbe92af1170e3c081e08b774bc40f045b3a97207822d5c6011c41168eaa88e208b373984710438b94220e2a1fdd09907f5164eb2492190ce1138e01c8fa9261112ae61c84ab13b111ee48092e922b113ae27584e308f5162e98483e12e220b6a2c1cf89145209e21f5d2b91c120a6451483ea8af71ee42ec8db08ae75144020456ba83226c22b1cbf112f20c022add6990785154e80890992641152e2e085d92491150e16d89b08a0709c4281825289271504249453bad3206ec00d453390522ac4954452b98b2110a291d1f101150dee1bd87c08a37074400d451388c20202285c27100360904b8c4503ad3258a42e489b109f748443b844f38c721c243e041bb8b9206ea275d1592a6257041ad4473ab8211cc3b844e3a6a20d6a13dc27b1c41136e021953109a74ce44d844cb81f20a443e044c381f20a445c844bb9202010a259c451005512ae8ac950124a25dc40cdc0490335128eaa48cf089372ae43ec4493ad32006a245c4b11481120eb4c85410ee1112e225972888f727648ac97312b824ba41804473876254c2235c7710b220ec465481a08557118c9749351060210cc1554463aa624564ae0843288b74d44a984453a8a20642225d6010ac1110e16c800a887733e48ac44338dc24f64180442b95021504211d1f107c1106e8ac87290015104e5408f91268259a2205cb990601100e640827887f72da48f443f392521e840b0435b92020d6a1f5cab1045102ee0fc8b71017641621f1d409025253421edcb6109910f4e48c8c0887974fa43d89230878758a44d843bba4124c021d9c1b10d310eae578877887471d247789728873707042a88e20872752841f896d887171e248904383a7521662175c41905d50dee1a4950086e71a641b5cea11d910d8e65088f106010d6e048830086a74e045b8434ba27236e21a1c51903c10ceeb44832a8487090c0f043338ea20c02195c27117210c8e2f49658845750c4115431b98b23b22189c16112521e841a8430b84820ec44a0430398f226e471042fb95c25962179d25907210bae640966085c7476411442db82020c02169d47106a20b2e49489c128e10b0e49481611ea203248dc42b38c620aca15dcd211a222242159c74911610aaeb9889d885474d64a14429b95120e82149c69903622b02145c6f928510a0e34c9601228109ee0f896e084e722041a0830084d724646dc4263a3924fc4a14425b9232420211dcb711c4208ec9c0425390f24784180424b9582306461893188487388428c823b98f226e2119d6290eb108ae9c4942884471084114421b9a220222109cdd101a245620d9c2710a0206ca105ca812e31080e79096f11f9107ee7cc9469075107ce2f8818a83d751240f041e3ad325c620edd3590751074e66892e0839733446e889508387190456487208377318418041b389d254020d5d52103473524025419b8e520c020c9ce592771062e27485010261060e89c846882f730e4a608043128105ceb4c859082d707840f8970082c739642c8415b9572054eb888160829753040054143a992250209dc4412a0104ce0c49718825707845b89449021228c2091cab90095046e5a891791b71044e714830082175a0494c4103abc2540207dd4c1060103ce6e88e0881d731c434040e3ac521f6206dd32911121a82069cc390197140405940c395924b8205dc62913a102ceb148130815711849b440a3843250e455c944081374384a5440938c322004408408ba2522562041d629198101ee48c8b3880e702a42cc95b9094101ae40081c90eb1018eaf082910321016e87c80f902d1014e89486691c81012e4608e692691010e28490a1060100eeb2c8ea10d3100ce1a492190de100ae318869080473b84005401b84e21642009ca691942002e550843924a1000ebb095e10411) (ReplayFast.packedGroup 6 0x20ecaac46a38d721a8a6c9cb092a92024a5bdd12928622dea6c5c131198235e46f083008ab706ec2ad41db82b250c40ed4d83a22217e413d4d7ba94220e26b9d42105311a8ea2886a29ad713a4b6c4d63a7a24882145c1d10515356e9e880409aa718c4b944d4b83a21dc26a1c75103b23a02089d691022534ee804977117212c8e24c809312b221045914d33a01234aa4c5d161131534ae13886390f81348e9a085229a373224b8c4d138a82000a685ce592111340ea18895899f750c48a8895899e70b4465c4ceb8c560bc2671d62909d2126a66dc4e90245334e8ec9080999720a41344cc39af24c6224dca110935076e7d881da9977088498c4cb380922de2655d6f108824d044e4408394222ae40414ca39592098264dcfa90392322a5d1ca111745324e960928916712c4e3ac8b1307c1322e720815112b1320e67c876098f74be49b44c7395624ee2635c4e918c717c40594c5b8f122844b148bf10fb11b0e31c86c298a704e48b084e298974f4481c8758988740240054c3b92324b0459c4c339792296c1144c2b88c20a04acc433b99420cea611c3b10341306e0dd84e307c213ec16d4c139b025b4413d4c0b8b623f22601c5b103412eee5718bba89f7314427d4bfba8a244825f9d6c92d1244825f5c5410b212f8e2658c1897b72ee41d54bd388f62f2e02189d8978709c41bd853a89b74f6426d843297770f0cb888563128227c40714bb3961225625d5d3d12072150a5d1cab91981106e021890108352e6e1688778972716ac9fc8ee897174764a684b83a5623b247e0823914824be40404b7ba2a239025b9cae101112dae488877096c70024b5884c896b717243b849d393a62d4e6948a0926d12d2e8788c0896872a4443886091b712cee95080690075274e4e994b09667264c9dc431b9f820c6a595cdc90b312c8e9a08fc896371f0c1198b1398a21ea2585cd412cb1206e548881a960734441414afb98b20dca579d22906123c62575d4190f812b8e541804295b74ba49a8830095a713a450d4543a5d24d4402185429597010c2c54ac391c21a6255dd629150606ec1f04ab39df229024b5d6990a8225ac974858a95574b043a54aa387823ac40c84a9b924247440f54a939a823b22545c5490711282e9c88b490075280e95c8c390a02280c50580e2950714048f08922942734246c8498b827208ca539c7f314e652841f8877392e203a403090710ee62784509898a8ee70e644fc80612582096445585b90d320dcc0dc9499167213643b94a138fb6284c44880a1056129ee9c88b49050529ce95c850107e2276c05992b894d72a0400d4a63a562144a52dd0791335294eba88ba0949713841dd4a4380a23f2251dd2b108c226ea519d03909c5286e2808a1a9457256c511c16b2171286e75c94190261284e1388a810ee124ae7c485110a0230e405980e31256282e68481490cd246e2501cc39126527ee81c892893e725249d049eb9cb236e24ddc9091375278e2808c391105276e61c8a511ab1274e6b889cb9b324da24e1d03920a126eea8885609367210c3bc49ab94e2236a4d1d2a100d20a0a4cdcce101111e2e1e88db8908752841f8911912e2262c960884301125964670878b07a222aa421d0792932210c4c9c3d104620f2a4c5d4a11772216c30889838fb6294439c497b88e225ce7c88fc892d715044a089010b1524ae495889092c740e4119495ba0f210a24a9cf610b664f224a5c5d3192210a24a1cc811c1124eeac8804292671404554892b81c6564402187c292475644071478ba5121e2a48dcae101c5244e8948a409217166c33c48b3a822236e6e08ec8920725c495c890319020e244658d1111b627e41ac93b91a6222ca481c3f12942236cb7448fb92e24ae464088db071123ce26c88eba742238e2e1933091b7232c68889f921d20224b2c90490d523504ad885d31135234e5d896e91a220224b2c88b32b620fc4451487b90f61e8c95c83910542152eb2c8d410e8521ee96092b910f60e22421c8430a963b2426c88a28a974a246e08c090686368422c9561060521ee4658d111062596494494991811230e528885b18b2230c1c882a10111230e52888bb99023562431d1191d12004443188bb11863a2400888bb10f6004474489a1260226042708c812ac20c0c1a1854b1b820e4415096588a97152c8988d589197344438548c38a821ce245dcf891a423444459c0892cb20e446a095b102d61d0a431cbb910c522ae04496592b62228e2d9889b98d22262449cd112281222e61c84e9105521ae43592d10a020e44af887a325821d0c64090910ef20e247048af12c5244a4059874b0eb254840a0877b9e6246e2435c86b0ef620a4308477b8a0217643bd888384e2540243dd229092521ce898829890d720a4308911910c71f6c8004393987213a41c9485387e2214c70481b30fa1216e1f88e0890a74b045dc80111d1220a488c949910863964425d0010c21210e3d983cb167211646d08762907736846044833987213a41c98c59045220ae64096d890470524098481bad821582409c4890451202e1c085c319b1200e9f881308ff70b6475c47f3a94218423f5c1491ac11f8e19591988f0739643c183ab09c51cee39d87db8a821f4237dc50101d20e6416c86fa8e77140439d47bb9cb21eec3e547d380b201e47b847bb9cb2)) (q (ReplayFast.packedGroup 6 0xe8416c8eb910f200a41c496111d321b4a9cdd6c12616158497c913913d6138a9c9c1110bf64d4c8d8857126e54e2e41490e8a7071b648d1537b9592106c4ec5373905247cc8698f1aa6d73c2c13d8f3905c22e829a5c50101a602cc9a594f88f570d843d5536395e235c46cc930b26a620a4859535b9f422b029a9c5012c5204c41c48ba300024d2e1299343a7a22e64119533ba666484e280921324761442999c93925661c8298dc8292c524b840f987d12c525a641f0931b1c114cae55d8aa8a64750e47ec8a011f1218e413884f306f61a0c29d531b9cb2434a989ca89210244444c881290b3607ac12c829b07a209aa939c121123217acab493910bd20e446d5808913d259044c8921b24e607aa985d6c108914c0e88885f90c62360c2d585eb27f235c47749728a5f75a642a083e09fb74f44a2890391fb54bce33091b0a5d742e48ec89ab15362a4c6d580890bd217ac971d0b30c414b6eb1483e10ba24f4409887110be25942969d0391ff54b2e97c84e2a587246413584490bf646c44a48612a5774ae457886110fb61cccb4c87d0a5675a642a087329a17342c3c9c6310d321e642288631105242cc9558d8322861b44b208229229243a42f48792a5571d0c95185ea9a174ae41c48c4115e24b849358a1110521f44b1480b32d320f8462c8d0aa54717a48745143a2865ca448491f91741258e3e889630281450e36c9142a5374a24b2c529381861622945c94923614a0e2f48088a4f72464840974920c22a6c931527384b20e82935d2b90be23822931c3a124b709641a1524ba496494e2908698a49712cc318845111625444921c1111725204e8e88812a47709c42819500a46734843a08b8109b65ba290dd671243548ae0088e8906852faeb4c8beaa4473e8481c94511ab5486e7288342a427278c14486b124172b242555203ab520a628fdc27103c547cea2c97510731294ea2c8a52a3d75cc4ae08300a3c7192486c44bba2b212eca98515b94e2456a8edc7212dd214448e9c6391785472e6508702a38752841c851bbad325c228d9c419082146ae8748e8914b622aa8d1cba11e4601828cdc61b2361464e331910304f63c8c8a5518ba7220e428c1cc1103d255a28bdccf925c145ce0f48c1127220e44b688ef38b463bca8b5cf231d5237e44249519232222828b1d1131e463aa4030884901c1456e6e094d0a2a7348413c8ce31121452eb6884e12e52450e7808ba0a27714046b58883226709e463586b0a25716c424151239632446e2ac91b8a2272e841cc823101c1442e13c84932db135ae61c8d6a98d714046355103982609ecb9484e1215543ee72c90f39c064ae24b1c1d112c543ae9e8823295a717c456950e3aeb245a403091f91cd5436e6b89728a1a74ee48149088a19718c422884b31162430ea888fc2a1773d0436d50b39b324c4413450ab9e020182851c5f90605426e7b585ab27f1424e48c908904d620c4840508b9ed234c40405083ad823c2a83dc239010141ce3188322a0d73bc42595063a93212ca82dc8292111414e1a18da10605412e32c848108d1410e51d859a985734445448c2aa0772924095503385b24202815cb090005408e3198342a03752849dc444ba2d23d64225410b8b46042a809c4390ee1402e1388770a0072c246784ffba7a226c2601c771180616427f9d2b11fd72464b608db89fc75b040304fdb9f42064268dc1d11a353f4e0dd8a409f9758243cc83529f87044478d4f93a1025d447c94fbb94c22004584859088b7116c1e14fb3981244e40404fab9a1246e221dc43308753e8ea908f9b87f246e27c9c90b2ab13e2e6908c711fa13e0e68485a89ef71f2443091b89ee72884afc80929ed72ce46dc890925313d8e5e48ec89eb708c456c82689ea748042ac87609e9744a48f88f189e873bc41b08f591e353cee14c8fb91c113cceb7891889e5740c47544f2396523aa278dc39b2b925422789cad926e10c8e19186989e170d8464c8c089e0744a4a188f189df7176c779d0592ad13bae48484489dc747c4aa48e5a9db70564769c96923713b2eac891e100953b0eb14969928513aee04c83d106970d2c0404eb389b254a46dc4eaba6b20fe40c54ea38b2619c4160852909413a6e23096c11a322e84a2c96c112323a6c1d08ce121013a6eb608a91123209ac60483a121020f4426c81111376090a749c04b1d1711ec2cc4e8398e239ea66dc5f119b539ee2308a8908d139ce1948c711b112eee2808bba955734645554c1bad32306a6ddc7491b7539ae2288d52912739e444944db9ba2136a081c5d102052c6e8948b1a95775a6455d4d3b8c7234ea6a1cd691a8504ce5408132867718e419d4a3b98e228ea531cc7114c532ee1248cba9cc73f041f04e5bab520b2476c4e53ab22012a725d2c104d5390ea5082289c775a642a083c29c674964a58445383a2114a22dd7110ac511ee12482211ac12f4e5e9847b06b6010c22d4e2b8c72024469d4e23a7a20f8270dca411c27072478c4e0ba38250841c84e03a07237ee9e883c29be75a241c54deb94c21f026f1c2db28512d6e0e88eb116b5114e75884529bb7064c0b94dd3a3e2364a099c4710265372eae08b6a9b870be42684dbb9eb23024780972889b75a642a089d90866136c6d9d41908e536ae09490811b4757640444d9b83d60d0c2cd86331eb2) (q (ReplayFast.packedGroup 6 0x2d643fc83b104a634ec261838b06015d6e55c8b8922415d4e129802903b249e45bc574b878206426e5c2711b960d6aba1ce09190220e2b9dd6990ee2354494881baae67016c65dccbb0a715caeab0845904f55c8e0e8850aae370864a2080a317120582b89c8712d424ee2b85c2711a355c0e6b4903917820582b7dc4b30c621144458951108325aeab79d7491e124202b75c30911615b8e88c8192867709c419d56dbadb6320492156db896648a43e88e092d325b6a201c40305115b6e0a5801aada71404b148d4919821f64940887904a6556cb888b78ad971ccc1e186890b515b0e8358838ad7717e4921506388a218c425981110d3222c43bc85212a22418c5c956b38c72402419556ab95923344b6c56a3a0625562729ccf90c2142ee4b8948aaab707645e08300867706240f1414b8b9206ec1b1814a96d706ec5b551cb8676472a935d6990e661724108968b1c1249ac139955aac975a64b2596532c1617c43998e590b9242ec20c82732ab62ee442886db189142ee2f8870104e642ecaad885117a1592eb4c87330b92594cb05964b0be206ec1398e52ad372ee41c891c11dd738243988298ad274c0cb49916904665ca497c8eeaad27258c554568b83a63822b41cc411c1159eea20967398822e02b35cf812cc601a41c456638f32582422886311f96178c2f5862b0c76526cb15565b88321d02b29c2eb25923104380564b8572106410c564384e214045789482ac771b241c490090a02554c3e0563388c211a2b15d5091e860dc419087ab2e5257eca00919aac472e2455c805aab5758243cc95aaac3716e4b09d5c31d91582ead084190c81580e830974903d557ee1748b39181221c47088df0ab3717a4acd95932b0557ce20895eb8c621a6488894931232564c8ec8dab210216e47c955e3919224e4acd91d915c23b2454992890472420416c85b91df634846b88d9900b64da435c8fd0ab0718c434c85e9182207a4290808914523d0cab495a31012194cac155db9df619845858a931ec628a47a197292ba60c843d58f0b236221c49308e1102d617eaae9d5091e36572478085b310e20f2aae5cefb1ae21f441d18838ab5718c434c8521238656ac9c885eaab171044ac592b8ab874a2484055a38c621a642f495a28d173e243458d20ab7718c434c85212b064ae2ad9c6310d3214843cc96092b6617acad58838ab6706c4034939123863f643458740ab57114431894a12ac2304c980827b0db25ca2ad1d07301122a64649559b92723e24ac9d1d9011155ceab9822907a232e2ac5d1d901123b242f492891f9642046d586330b725562ac1d56b2ae555ee7648ae1251240cc02d5573935630cc0f5556b88a221c43d593b906063d644c9549b8c62526aab1c4190511556e3b096290262012c2e88a1104662f84749554baa961404a809553abc25dc4369554b8a0248eaaa1c17b08223104a9dc0f32a65548e61c9522aa67532c5f889792a57010c0899530aa472b8c0a1417b8a0230e4005950102f65dc408954bb90723204a5d84ab0821546eb4c81bb0b151aae804863918861aac3e083632bc25064b8887588d17402431c800b0996316434555139d92022452d8dc10bd217ac095867b2a1713044f45503a232296c39c8e590fb62464a49826b06063e4c7ad8991068553ee0e18c41289553ce3188411257231048888e091ba24564a988c590fb62464a498dab1f25534ea698aa8a9d71a042c090090c72310c2658c590d32538e0d8868aa9b72ee425d54d38c620e2434c81b12955532e4ec91591c52010aa61c839190212eca5dd17b1c1152ce5008fd9188632044ed54a3a9460e24a55d00917122f8e31c8be2a94705e415c8c431902294425c44bb89765a44714835b17954dee564937aa937360ca49c9191b75522e8d98838a9075a64b14837b2a023f4c27d8252a8f725ac1445473921251ae8fc80608a573444385852b0111518e43881eaa887510c5e48a93011217a477d54439e865ca46b894431e360c8478582590b860d0c57485f325e655a2a21c37122864f0ca84545ba72217a41c88a990111514e3d583cb1b424eca9d5d6c1261615846cc9139275622cc6dc8a492741476e208923323b618e4a29945b0512510c964545ba8964dee20d937b09c5514e35894432ed1512e6e88ac92ed1510e5288882a877490cb94540396162a4c459940918b21caca015433818620e2a15c28912d60ae2a11c6230b4645a4bac93e32e51506e06187db2806504e62c8a92a817420c20893cb23b5500e005873905b244641d053fb88a218c4a848f1b10b2450c87186431e45476e8ed96e8a7e74e442f48391205202229bdcac926f654c499c835aa7d73c6c1908f0b0f56096477d8661236217ec32d93a109b23b228edc51106d209c48ed84f30d054f8e8fc91a2a7b7490c86d45cb8cc22c2c54993d32062190c30591b12a52172a9e9d5d91d514f2e5e98aa8a78721643218ea8a777196c290936b04f6096419089f30f554ece2908f1b04f60b448c585eaa7575b04985856119d244e46988db893e727cc8d853a381a610429add45126b54d2e4348d7127364b842088edb26954b6e58087ab1cb21ccc96d93d11ad628e23bdd3d10ef608ca9b1c86926c63b6c970539395e21484088859b04f606c428086c921824e6c2fd9393236240844d480b11536) (ReplayFast.packedGroup 6 0x2f4c2085b93ac522e8c55c849b02b225a48dc9161027220842719abb16f11e2e12c878ab55701c4d555b8b88121342dc1c8710b652bce0dc8b312c0230245798560b6f737242645b73846202642245b0bb6160e42245c48b1e310a2e18082db05156dae7d0995ab6c742e42f5862116156c0e0b59b02b4c75c84d314b2384062c8adadc42134656d4e110824906a16d2eaa496f11a456d0e7998fc8841709c41054deb84a237aa575ce6915d56cee5cc82dab6673da46988448b65715a46395b23a25247c4645478b8f160e82d8dd3d11df20b6c1d88190b6272c646415953a922654acbdc4d103220ec4cbd557ba3b206c4abd9592b4f72a44d3d4b3390e22cca7d9ca911f65694ed5d9a52b4e719a4d395993a922664acf5cac933d531ee7e0823918f62902cb1c2c932c56c2e61989ab045232e404483d1169204aad81d0b932e515ee299857a854750c41515afba3425144d758de30c7209c40e89ae31f921c2460c91212ae23ae48dc822b28620c04a148eb12e9622e498c5af3b5d6378c31c827103a243640208eb135c60c041159af318321c247e45af38c7251447e48a432ae23ae489091b910f20de498c5aeb83a221048f14bf38c722fcad71c27128a26b6a6f1c27128a2378cd6d985b06016b6e31c9689224235e475c5ad3a92246e26f1c4a911d218e40e8945104e2378c31c9ad309e2146ad69c2711bc25402d65c1d11d62114cd61cc512e116aee6f0929132456aceb1483e11b1631441195aaba9222c4ad51ca8114323e44b8c4acba2522b2a2b9cfa10ae56a6eba88ea8b52704e4334999ab51747c458d57dba2525f6ad41d1292fa65f8ad3dc9bb169569ce0108f5134d701ac0295a6380e244025d9ca811765692e5689a4a8de710249ad4573893215cacadc1d132b55e8e6e886f32f45674ece98940b4b726a48295a539bc20f644948d7918a20c02d25d0d123d1690e5058390b47730e46615a33945215a41145a2b9232334ad11c1990941686e5a086f0b427586483c8228b41720a4cf158c39052630a2b9d1a10ae50cee654833aa25709c48958492b1e7312c81c8d691df2524408098f31ab5680eab084590b3567ae8f899eaa1474444851509b923244442fc909ab3f758a424d59f3a3e2666acf5d5491db1678e8ec9088b3b745448dc59d38df22b6ace5c16b217222a2ce1ce59335566eeaf08a611c81618e0949862b367488cb188fdab35744a48f88732b3473cc48d08d5ab2d71744cb5599ba25208cacc9c17125f5404e2e89012b31758c4b8459839e820a62cbdc191008258c42f059738bd21882829c25920a565ae1288e408ae70de42b9596390a21d82cadc54120722eac7fd8ef929220404551804105860c02c5dd69907c2138c0e498bb1e3248442588ecb9d821ea2805cc8903a2402a401c8e910052daeb4c827123c22dac12948039d96200aca9c1711895652e1f484a927c1116e5f8804308b5650e4008a610ee164ee48c96c1181164ce48c86eab25760cc0d54a2b94565662c91c04906015b4ec0d80b2aea749a407057bba0125eecbad815912d23be424d97532371200e280825310060c02aa5d0092c4606c4c814e739d86638c0ec9711125249641c888d928422bc473995d12a953b0e3a08c711e91638e28098e2ae071404138970316423b0c5418abb2da6156c34496392371646e0ac8969131646e2b8dc64101c65c6c62c966105a2644e114911905e60f62c85cab91422310407198331c1160eeac48c41320606c4b118ac105b23a6404180e318b2096cc1d59038c621a62075c0eb2ca163ee6388140add75624318962920725bac62558f3aab60b0cc1157039c065c0c0dd4293ab1218c455c8a1128a20a4ab75caf12dd6356ac75caa925a23762c71c25301f5636e7a498d399021c42c65cc4104f1630e0d483a09047208c07158bb9f525064b8446ab93163b6c041576baed61aaac59ce790a555c6e274971ab1472a44c5158ab95123a6ac51c6091d755e0e2e89782b13709c4aa9589395224c2ac45d6991fa5620e4c48fe2945741e451558539422614a551c1d115455d6e508975ab0f709c42794f03a2a23c0ac39c6f9051623e41009239018161ae7bc84a0b0c71b44840503ba9b240eac2dcb9908a5612ebf1984ab0a75aa4a908cc0b0971ea41e1584385a208a25fdcfa117f560ee55c827904e62204a9083f90da65c448dc818128e160ce13983412e22156ac15c2511cd21e441d45823a7a20c041999812ae075644b81581b8ac62fc4021980aaef75dec071581397320642b65d533159228449e897d301661ccc68496cab0172e646fd5803ab1224eabfdc9610a921a0249dcbab2072380c49d8160afe7380cac881baafd703446e8821301c627644e0804286171dc41858c02afc758a44d886890e655f6e1f097d398b6010abe5c8212f8748048dc57bb94222e8c77c975aaf6717c413980b2a8c75004a3157aba1e2090abcdcdd12f364284b489530af373744bcd57a39ba210cc8ac579b8866532a111cf410445288e5118620af273da4479571b9342084444082732ab65c44b8d577b8292284aaa5d54b10f2094caad97111d020904271576b8d862e24bb5977aaea72084ba9578ba1d234a41ac40fbaa02002cbb880faaf0757843e0577ba01234eabb9c36300155dae20086511f915d8e89887389a77)))) (q (q (ReplayFast.packedGroup 6 0x2a4cd855fc384827e8a185c54106157eeee419e7b18317ece16c9c52bf575d040d05fa3ae821782fcdcff91bb17e4e7408dd8bf1735446ec5f83a6f23762fbdc1891bb17dce6148dd8bed700646ec5f6399123762fadc0d91bb17d4e3a88dd8be9724446ec5f43b9163762f9dc4011bb17cce2bc8dd8be5707646ec5f2386223762f8dcd691bb13e0e35c8dd887b72e246ec5a63a9923762019dc4b1bb1472ea448dd8ae472f046ec480388623762ea5ce291bb12bce7688af289174f442454c7b926231eae91dc833b055f6eb1497da87a74b041e95dbbaa9276eade1d1293785702e8549c0aad67470c1444823ac52208a371dc7b3a166a4c0dd87c301c64544f6d413382661b8c7e48f912682142cea99ceb39a65acce258b2104c60c02f0ddd1b2e85336eba19cc30be2336cf0d9d233a96200c7514b6bb9262dac6ec876b18b270caf0dc5f12b22786a28dc53b0952146c8fd97233aa62ee43819d432ee6472c0cd803334c606641fd910125020f6c2c9cd7325c11c0e970900b85a238225adcb113a862d6c8059cdb2ee67a4c3819a630b263e0c3788e2318c2688af89cb093e1735ec9705f03961247c4e518839330676cce498c1ab947382480c88389817736c16d86f11482302cd25847916c575ce9d491f10706658c0549ca33ae57bee0a59d3a88470b6c2118338b7d753a4b4c81bb18c2570c5b09beb24e261ac250996335556fae5b095c329d26faadbdc06b1e95308e0d08c230b922da490884e302e24584dbd91b8bde740647045eeb8ad20a62d0dc3391612128aed9c4a92b862d84d0d9db28aa742648088b610aa638e4b9c88610f92448c3d491b90d7649c47248a40b6f71f24dbd446bad32724cae19cdb037614ecf71846b0ee232a45888b691f924ea438c9320bdc7724c3b8891139b52e2eaa48b8abdb735248dc5ed3961214eab71c9b12dc60fcaf65c66933463be46255ec396b23762f5dc6511bb17ace79d92e09f675b047d95ea3b9662eecf5192b8bd57726cf499d6309a57a8ee599ea289a7010c18084d31281050e2a48aa91bb2712c0a15ea395527a6ec598388bd2739a4509d41938655fae95c9c7b22524e8cb149e6b2fd6284cbed8bbabd172c24a9c5e83b876716af3ddcab1bb179cea658dd8bbb70464eed9c72bcd771ecdd593a30292038af31dc6b38c604648848f793cb744a45659bb33555794ee3d9bab3865106e56495491bd21684575978323e2106c1f047238ff237625dddc7b17761c8af25d2111361790eb9080711b2178eeaa49c02bc675acc6ec5e2ba3b2086a5b5dc7b39262dace1947eb8fb21fac0985e2398824b22e09c4993825068e4b481a2845747c4894898b33e6740ce3d989b20721b4cd598b2104563b4af0ddcc30095784e8ec95932c360dcaee5d1d9258224646d59dcabc17106484d5e03aa922ecaefdd31136c577ceba480f1210257641ac5debb966714a4bdc97b14d5778e5b9805a95673a64559598b82a2662a0a1c0430285776ee2580428617050c185557ba3b255ec1b95dd387866aec0b05dcb8bf2426c12d9dc3b7065a8aeddd1f133d64a046515db3b7d61662ed5dd931cb24b2cc495d93ad822a44ec95da3837202e46049a7b02156eee5d98b093775766e894949122a21d62ec9cdb92272206aec5c1711632658a83dc93120f5760ee7d8c18baf7726ce519c5298175a640a59c933a761dc40118b411815402e0a5900abae71284c359aaa8e471c8c2085bbbb77610426f5cdeb08212bae57584108417082c208433b86761042d1dda3b0821200e401841096d72dac208500ba0161042eb5c13b08215e0ebc18410aee75dcc2085d63820610420a5c14b0821472e8e58410bab712ec20856b3ad661042b91d7230821754eb858410a8f751ec208589bb136104228dc51b082162cec598410a3f747ec2085d4b95a61042ea1c1b3082174ee00d8410ba67454c2085d2bb0f61042e91ceab0821336e66d84109a5734ac2085d1b99c61042655ccab08211c0e381841097772eec208441b88361042e89c0cb0821742e5418410ba072aec2084a6b94d61042495c92b08211b8e3718410b9f7132c20844c389861042e79c4f30821142e28584108a7714ec2085ceb84a61042e71c37b0821736e1b18410b9a70cac2085ccba3c21042e61c4e9082172ee3848410b9675a242085caba0121042e51c8f10821726ebb88410b92709c42085c8b9dc21042e41c639082171ee28084108047008c2085c7380161042e35c9010821718e04884108027004c2085c5b8f821042e29cb910821712ea608410b88729a420855c3994210425c5da7333d5684eba49a1304522e2c59495c2b87711042084cb3ae2232cc4d85c33aa02104217dc75916f23f0417d5c2ba25219a40298ec10465708e5288410b7075004dc158c3ad82630ae0dcb3934b6502494d5c139e6219a41195c0baa4201cae01d6d92d56448c1305a5b9672696c1e5509b92322ce46dc890921356fee505812ab7e710641b45bebb4461bc221dc43b04f16f8e4a081431756308adedc96b082113ae2758410b3a7114495894e08617674c1855bd3a3e2546ade5d12b08211c8e61c80e301a61c8c0054cfba25233eabd5c919258201ec6048f692f556f0e8a89aaab4b73264d2d5bbb84a22f0add9d3d129220f82dd5cc3908216e8e1ad8410b737) (q (ReplayFast.packedGroup 6 0x3aa433190b90c4259630a5ce5942958b6f16d84d92f260e851718ceb20521de41c893113f9602ec2dc8ac299d722646759508c5c732640888c08c5b74b04764837301124a246e085b90f1623aad4dd2c11d928aac9448dc1192242e42d9866335361e2b169d1110bf247e420c810ac59737e442486d1074244446d0859b14b24e83161d933053613651416143c2860ce315dce4310322f2515962a3c5368a8d1598bc9011257641d0907102823f6c1c462b390e25004dc1816b19228aac54c9dfbb4861de4efd8390c5570dcccb98088c547620cb6083a128f23cac5e48da29e576e0c795629ba3b22464f09959306e6618cd816293a5728a2e89487c33526806cced6283a222414adb5d75321e743cc0a057538bf24b04c41993b23f244440856273c4e65d4c20c87d136d689eaba9ca8905360e647b49752b6d71f443089b6b071113aeded8bdb09d589eea7c8f490e2237441556273a2224ac42fc8fbb44e604a4395964107410c6e5d592d306364003139cec92c2608e4368908b11c5858e620a1628dc7160501586e2c4d780ec95c5d13a57220e4e859ed2aef708a462c977b3a25610ece192d930864b82ce1c3392572858e3e8a16b1c1188ceaa49bbabb5726248949dab44660c250b16233931288cd11d5b3b80866cea1f5dc832b8677aad95cbb92b52480c668968b0c226cacce183eaa8e7292c414876b27722f2508560e3a5824b44894882905a2838c8f99c1b28e63f0b131d1f91f85892e41c814107e24b451254fb38fa2724ce79897ac497892ca4c8e8900223ecc1e488aac4b7838c16894a125a220a43e8814131865b04c419dab079651e436c8fc2c4a786cc308624b81d2620b121e1930c21790e5789f0b0ef24b82409cf8105a22e6c38d83910ed6204c9dc931118b21ba472c891325f20d645708f113c861ea4834812b33962b0c3ad85b93186636b11dd6c107963ecc72ca15a9bb72c246ed4fbb9322236a171da0b41c60b8ac5dcb09317618445848fbab177682c72c98ba9f7715047dd48238c22606c5f584391045702e3b5905b177235cc72c8dc9381646ec75882730e622caae05ca19381588ce914a21ac45764ec914a21b2a9242eb111d1f122521f446e99e0316120724530a2230c223964d056223b31629048dd92113f55886e8948959012607241849892c3170ce4c558c410712862c7044e3b8c221f443ed8e3b3096484481590ba9c2744a47f9993b3b56396491483091c260f83109d57b0711882ed319f1b25c26e6c4fd8bb905e5880ed3190393e360fccf655a3ba8a23e0cf3d9c83224230645fc9a3b38e587ee9e8a1f3a07287af0e992b8c3c73e0d0e561dbb9267d8cd51a0cb03223f2407c9f434016734b0e9da934036814b0e5d4513cf6720c8908c1915c206c401d61c38fa2732c95c61bbb4c640e4f8d92e113f6058449d925915c24ae4b2c88d91f822bc46255ecba072766cf6591b8c367704cc0d8a112fb65b4c41191511f4636430d5d95323e2312c77ca07333465f0b0d1df1b2af55fce81c93d12fe6774c071481bbe3640e49e892b92c526a4cecd91b907e6206cb71619ba5624b047e86193b7566a0c5089bc3104646e30c5d62935066f0cc2991b8bbc70dcc0d89de2b7f72c2cbc59bfb21d16eee8f89bbac307626c151617bb9261de45789b0b183631640199c72b99771ec8949c93399585ced498edac2d764acc199a931f4646e402591512b22546b0b1c1c91c81856e97c89129cc73164e358ec90086398b0a9ccf9384679cb0a5d9ab2571850e95ca03b071184ee89491f1422584ce8dca12b82720beb091dd032571846e8948f890d5608aa0d1d9ab33e66a4c0d1a11b2e2246e4180936103b5846ed4995911db6012b089d91b3565058e89491f1369682ecaa48b093c06400c5308bb902c5842ed019462c207214414c60fbbe660c02471c8e31e51828f0518fd8a0876d2d05d954923e23e24f018b0914c233c40b98bb919a239643498cb8b42768ac8ec9a1319725004a319dc320865eab079c4190d81748e1ed9e7b3a4671cc0d88afac1d74764fe960e39cb22a641f08fc11d91836e4cca0d386624ae4ee5de133b95732ee6581bb0ee27d2ce759c32b99771ece65a0c2c1977dec238820a82c7058c65c60c38066734b05ddebb41677cec7e460ab94221e24fb59120c14741046ac5fdbbfb646848dc9201413703245bc5fdba3e2312c77c903900d64f44fed93990b623d2b049d1f12d8276ac1a583cb06124be49149b7ac11744a48f88c5335a60f83041ccf91ea581ee5c59bc33b7646e3039d03913f681ae1659b1ac0c70f6cb64972307b10d2eb60834ac0b74f84ca58de10fd5814eecd91b8c09700cc0216043b1560e2301dd9fb4056804cd4980831f4680ce62096d8c0576a4c894a01b39d646e4b889d9ac04744a48a883f90da660acd59601bb8f658a46a48823198273ac9408cb2b7971504e499bcb37c61dc3009d12908b5802e3b89abb3f05800e5888a1917d57fee2a4829a9a5779ec6955ff38d9606ec37c80033e960c024f5df4338e5206ef91859292f715044bd5893ad822a44c49881b25f244e44f58912b677138cd9d83e0bfd77d8c2415fe3ae467cac1804e839c023a0afedcc4b20723be402093993f467c6a7ddcfbb1a262faca0c848abfa76c2c3bc5fcb961602ead85c3912622) (ReplayFast.packedGroup 4 0x324515584190bf25904851a27b0e5649045d05d339cb274cc0dd9d0b257174ce40c89a11f1267ece998c5919e56c0ed81837294474a6c1918a22c717656c308638380862eac8509fdac6f76fcc2a0804321424ba421d6373b7b6820c2015e3ba3e276ecf1d636ba5a605031b1cec92c3259631adc0430c218d4e0949612c1372bc433491512a82184446c91b90086150c92ca09ac6974ae4a7c999b25f20d2b1a1d03904664ae2fe1cfdb33667f0b19dd151201606ac8dc6333a582666c62592f906960503195c7db0c218c8e7c48541176185ae9dc92e125721f450b5900a8637050418d8610c63717e5141ce4b1f768a0a879cff321e5270e3e18e1b1386138a70dd1292d820d2cec983cb25f20c249148e1ac4c747cd1319882c6273fcc0a042ab8fa20aac704630b828244442fc8fbb0e560e84b208b8288b74ae470187d10c22116c1856303a5c24ee416899c2c5f70c6419c9bcba25247c42c54e13955653e4edda08331b577ae9608ec918b277ac9748940bbd753e4b748e133bd5298e6299129335647c427183e125f240e47e0949123724ae45318aab0281298e29889a114465962ffdcec918b213644718f693ff6298c7e89bcb29f18bcf0419e22c5d73b24538875b1ed2298c0a04ceb93423b248ec8a710eb63da41d0806128f2))) (q (ReplayFast.packedGroup 3 0x370adc5caf122a223648dc925937158f4e73494910de646e31e5d2b91c6740e49e891193526380d0e9999b3b36396457891b9212635241548e3316f1236e50897f2c7874b0452d96c131468f0c6dc88eb11e6236b1e1d289037226a451163bb94b617e47dda28307a28a6c47558abb1560503021e04302818ece95c912933f6874cb889cea9d073fcc72c8cb10f964ae31d5ca890e16584c20c88d129e28ead13d92b11d058eaf0cd8fd11d07118474191b0c7474ae4d49a28b38f6806d0e991b92a82860a515ca890dd6060c89c96b900d228ab1cdcd890e225d8ca7c639388323b2483da27a99e726841a185b312a6) (q (ReplayFast.packedGroup 2 0x4e648d091b924020bea771cee32a9276ac6c443ebc7d66f4ce49a23307d65d0b1f5d1f122520ac477182c90806658cec5855942657f6e1f4903932a67f6b1f1d03933e64ae2dc9cc0137264ae2355cf890d5634831edcfc12cb1370f1c59fc2c7a740e47d0857337161f44c2d8e2329220b6d1e991b92d92) (ReplayFast.packedGroup 0 0x1bdba3e21f44ded8610bb5740e4ca98c4b3fb6138c77c82db0482)))))
set_option maxRecDepth 524288 in
private def commonOut : List (Nat × Nat) := [(4569,0xf1072835c0f8034),(689,0x7e830417a0ae),(2037,0xec06701f00dc06a029),(1869,0xce06501b80d4052024),(2277,95118829854760),(1937,0x24806401a00c404a004),(3849,68726255263797),(1269,0x5e0214068028),(1461,0x3f41e80b70388104068020),(4333,0x7b03b81d00e706b82dc068028),(729,0xc280e805c02c),(317,0xcc804800c004),(1473,0x7b037817c07d034019c078026),(1745,68723503636517),(1197,0x2d807c03801b4098031),(945,0xdc06602e016004800c004),(4465,64874877337619),(2009,0xe506b830406c034),(4137,0x77035c19c0cc),(3281,0xe807383881ae0cf),(2873,0x7202700c8035),(1401,0x7b03781ae068033814c06e026),(3221,0xfd078833416e09d),(3209,0x3c41d80e80308104078020),(2545,0x1240340190068029013005c00e004),(73,0xde06c035c18c096),(3149,0xfd06f0300166034),(4357,0x1e20e70700304068028),(97,0x608284132060),(4165,0xf1070835c1980be),(905,0x53027013000c004),(2145,0x8e03400e006002e004),(1337,0x3701ae0b503801a00ca06101800a4042019),(1117,0x7e02700f8019),(4221,0xba05882b0122028),(1157,0x92804800c004),(1989,0xe607202d80d2036),(2881,1278005),(3425,0x3d81de0b705902bc14c096),(2173,0x78839c0f803f),(537,0x6082f415c09d),(4349,0xf1073835c0f8034),(1813,0xe506082ec16a0a9),(2697,0x1f40e205a027011408003c0188084038018),(1193,0x1c008003a01880b8058010),(2381,8389492787),(933,0x1d80dc068033819406e029),(1497,0x1bc0d806b834816e099),(4065,0x1e20e707282fc16c029),(1413,8389492827),(1089,0x7a02f016e0b5),(1329,0xf1070835c17c03a01b80b8058029),(4401,0x6803380dc0680300148070030017),(3041,0xf107083681a20ce),(3977,0x1c00d705b825c082021),(4593,0xf107383841ae07c),(3825,0xe807282900fa03c),(4429,0x3e81c008203a01b80d405c029),(1873,0xe406e03681780ba05602a014a09d),(1265,0x7e830416e0b5),(1773,0x35c16e0b204c8104060020),(2153,35738289045533),(3701,0x7e82f415c034),(769,0xca01980c8063),(4217,0x6b02600ac035),(1485,53332622712861),(3377,0x788304162028),(2177,0x332076034015c0a40300148064024004),(2561,0xc105f02d414007d03881a00ce05b0148074024004),(4229,0x8203f01b80b0032006),(1977,0xde06c035c112087),(3689,0xf405e02dc148034),(2609,0x19402080fc06e02c),(1341,57181383303245),(4201,0x3f013205602080dc06a028),(921,0x7e83d81bc0be),(3661,12550823988),(4177,0xfc04e02600f8035),(1877,0x7e836c16a09d),(353,0x3c41dc0e806d031c1600ad),(2273,53331683188761),(413,0xb7054826410e034),(4069,0xfa06c02f815809c04c),(1701,0xe705f02dc1640a6),(2361,0xcc065031812003e81a00be05a027011408003701a80a4038018),(573,0x7803b41c808d),(201,0x5f8104060020),(2393,0x7e83781820b7),(37,0x7e83b01b80bc),(2081,0xfc070835c13207c02080d806a028),(3145,0x7d03781ae068033811806e029),(2313,0x1fa0b5030010006c018),(3389,0xd006703100dc064007),(1077,0x3f41c80d705e02d40e206101880a4040019),(645,0xf605b82bc12c034),(717,0xca804800c004),(1881,0x7601e80ec06e026),(3745,0x7e82dc13a034),(3181,0x730270130066),(3637,0x6082f415a034),(2077,0x1c40de06702d013007402c),(1381,0xf106f035c1820ac),(77,3285287),(821,3350823),(3449,0x74039c1ca0e206b831816e0b5),(445,0x7a02d41640ad),(1013,0x3f41f40f407803901780ac),(3801,0x15a0a004e825c122034),(1601,0x1c20de06e034018209d),(1081,0x60828413a010),(557,0x1ec0f105f01f0080036),(3477,0x3841ae0c005082640c0029),(2485,0x19903b01a00ae04501b80a404c006),(217,0x7e82dc16a09d),(2341,0x5e02b814806c018),(3781,0xf1070836c13a091),(197,0xfd07d037016a09d),(1597,0x3d81bc0be03d81a00ce046),(2577,0x6240ec06803381900ae05201a00a4024004),(1757,0x5702900dc064007),(2713,0x7e83041520a0),(4213,0x7d030810406a020),(4389,0x1cc09803e81c40c204001b80d0052021),(3737,0x78839417e07c030810406c034),(4497,0xfc05f81f0080036),(825,3350805),(3889,0x35c1820bd0508270136034),(2253,0xca01f00ec06202d0148074032),(797,3252519),(1705,64877025083414),(1665,0x1ec0de06d83601ae096),(253,0x1f40de06e036c13a093),(461,0xc2804800c004),(1313,0x628294124086),(481,0x7e83d81dc0be),(3865,0xe505e02dc068028),(761,0xc681980c8063),(89,0x7e83d01b80bc),(3273,0x70836c1820b7),(1409,0x7d03881a00ca044),(261,0xd705b829812c034),(857,0x70837c1b40cc),(4481,0x7883800f805602080f806c030),(2709,0xc105d02b01520a0),(365,16845750444),(2493,0xe106f030416a099),(3921,0x1ec0f006082b414a034),(3493,0x70835c132093),(1109,0x1f40d804001a00b805801c),(4589,16845348972),(121,0x60828413201c),(5,12617949348),(3165,0x1e00e706f035c16e09903e81c406a029),(3069,0xe407002a00d2060),(1821,0x7e83d81e00e606b810006c035),(1417,0x1f40f607803981bc0ce),(893,0x3f41780b503b01a007c03701800a4042019),(3129,0xfa07a039c1c40d605f02f01760b7),(2457,0x1fa0de05a010006c034),(241,0x5b82c814c096),(4361,0xe803e8190082035),(3341,0x1c20b70500264110056),(209,0xfd07883841ae0bc),(301,32989040255012),(3797,0xf6078839c1c20de06b82d816007d),(3437,0x1d00e507102d41640ad),(4089,0x5b82b012c028),(1961,0x1e20e106f033414009d),(1181,0xfd07883a01ce0c1),(425,0xc6016809c04c),(2321,0x78839c1ca0c6),(277,0x3f41e20e4070835c180034),(589,0xfd07d03c41ca0bc),(3641,12617809972),(4077,0x3c41ce0e106b82d81600ad),(3333,0xfa07102080f806a029),(1521,0xe8072831016a0a4),(669,0x5b82b012c034),(2265,1474585),(2373,0xec06202900fc076032),(3353,0x7d02080c003a011),(2533,0x6082d4140070),(1801,0x3c41cc0e106f035c19a06e032810006e029),(2929,0x7d03d81e20ee0740334082020),(713,0x700240082021),(1397,16845668404),(1553,0xe607082dc1500a70500274122086),(2829,0xfa06d0328114078035),(2597,0xc105082640c001c),(1121,0x7e030417a0b50388184062019),(1301,0x7c03801a00ca03c01a80c405c029),(3913,16845865012),(833,0x5b826412e084),(909,62128917159968),(265,0xfd06082c013a099),(1289,0x7d83d0178034),(973,0x19901b8080032008),(1037,0x3c41ce0e006b81f0082028),(1837,0x1e20e106f0360132091),(1465,15905824828),(297,0x7e82f416a0ae),(469,14966071328),(3093,0x1ea0de06e036c17609d),(2241,0xaf01800be04d),(2441,0xfa076034019406e03501900a400c004),(3645,16980549684),(1909,88520953921552),(1021,0xf405e02d4164025),(1853,0xd0067032811006a029),(3189,16107503721),(3561,0xf1070835c16e0ac),(3473,0xe106c035c1a4087),(2481,0x3f416a07603401900c005f027810406e029),(1353,8389353532),(4277,0x7883801ae07c02080f806c030),(4301,15436529783),(3321,0x7e83b81c20d7),(2189,0xe106e836819c09d),(2185,0x9301a00cc0360148090010006),(2105,68727664730189),(2865,0x1f00c205f02b81300820370140070030004),(173,0x1fa0f107403941600af),(205,0x5f82e81620a5),(677,0x33007d03881b00c2051),(33,12953575596),(53,15973728467),(741,0x3e81d80cc06402f816c0a403601a0094024004),(3961,85766269313049),(3057,0x7e83d819e0be),(2689,0x6082f014007d03b01c40d006402b81480a003501880a0024004),(613,15235195044),(2001,0x7e837419c09d),(3969,0x70835c16e0a004b8104068021),(2161,0xd006702b80c0052007),(1229,68726724894765),(1045,0x600270080019),(1985,0x74839c1ca028),(1537,0x3d81cc0be05b82c815c0a8),(1669,0xf807103401900be05702080d806a029),(3197,15435898981),(617,0x1f40f606082f01740ac),(1965,0x71034014005e027),(3513,0xec068033811806202f),(1609,67624126308374),(1253,0x1d80d0067031017c09e046),(1685,0x7282dc068028),(2613,0xd0030014809802e007),(549,0x1d80d006702b80dc04c007),(1573,0x7d03c41ce0de),(3769,0x3d81cc0e106e035c14009d049024410a034),(969,0xf807103401900c205f02b810406a029),(4269,0xfa06f035c17c06f),(433,0x5e82d415c09d),(2521,0x6102d013808a04101a0060024006),(2157,0xec05f02b814809e016),(169,0xf107603a01600af),(709,0xf6078837817c0ac),(2401,0xcc01f00ec06e03401900b405202300dc06a026),(693,0x7b03b817c0b3),(2549,0xfa07603301900c005f02b814809c04c02000dc06802900e006000c004),(3957,79169199546397),(213,0xfd078833417809d),(113,0x7e83d01d80bc),(2809,0x16807d02b810406e028),(105,0x7e83701820b5),(4485,0x1ec0e606f02f80fa06801a80c0058029),(2025,0x1f40f6077037816e0ac),(665,0xf00480104062029),(1513,0x78830416a0a0),(2953,0x7102080dc05e020),(1005,12953575478),(2069,0xd705f02dc14c099),(1653,0x7881f40f4068032013008203f01b00c0058029),(4405,0xf1072835c0f8040),(2933,0x3f41e20e707101d80d2057),(2741,0x6340ae04101b80bc040004),(3205,0xfd078839416e035),(1689,0x7282dc16a0a9),(2917,0x7e839c1ca0d606082f0152099),(1525,0x6082dc164096),(777,0x19803e01ec0b403a),(853,0x3d81e20e105b01f00c8036),(2781,0x65031a0fc02b810406e020),(3185,0x7e82d415c0a9),(1489,0xfd07d03c41ca0dc),(1917,0x6002f816809c04c),(349,0x1e00e405b01f40da036),(681,0x7b03981c20be05e02b815a0a70500274122087),(29,8389492804),(1729,27447959558),(3309,0x6f835c19c0cc),(1141,0x4001f80e805c02c),(1441,0x6702080dc06402f),(3757,0x6082a4140034),(2405,14899724399),(1457,0x1a00b0050024411c085),(4449,0x6803280fc06e03501800b0052004),(3605,0xfd06c035c1a40cf),(4577,0x7d03801a00ce06402000dc062029),(3841,0x1c20de06b834816e099),(4157,0x1e00e6070835c182099),(2465,0x7e839c1bc0af),(2345,671749),(3469,0x1f60ee074039c1620ac),(4153,0xfb07883a01ce0d0),(1101,0x61008003d01d00d005801c),(2945,0x1fa0f107202dc16a0a9),(1317,0x370148080032007),(3125,0x6f82e8136092),(3877,0xfa07b02f815e0a7),(1273,0x9f01d80c405202000fc06402e),(913,0xe80580290110028),(2257,0x9201a00c80340148098010004),(4545,0xf1077039c1c20da06b830417e0b6),(3873,0x70037c130041),(4373,0xe106f035c0ec06803380dc06a029),(2357,0x3f41c20de05b82640c001c),(2857,12080873624),(3089,0x1d00e707102e81580a9),(2681,0x7e03041680b004c81900ae028),(3229,0xec06701b80d4052016),(3545,0x7383781b60be),(1677,0xe705b82c8152096),(3313,0x7d02080f806a030),(4149,0x3ec1e20ee074039c1a00b1),(3949,0xfd07883b41b40ce),(3857,85772107948056),(3085,0x7e839c1820bd),(3997,84121834528808),(3025,0x6082c013a099),(569,0x1ec0c105b82c815e0a0),(4505,0xfd07d03c41bc0d703400f806e029),(1637,0xe206e0340140082029),(2317,0x18c01d00c4052011),(2821,0x7002d0130060),(3445,0x1d00e7071035c16e087),(4325,0x1d00e707281f4068028),(4565,0x1e20e603e81a00ca04001b00d405201c),(1557,0xfa071033819406a029),(3577,0x600260080035),(745,0xc2816809c04c),(3649,16443547700),(3785,0xd006702300f806e029),(4309,0xf1074039c1c20d7),(4341,0x1ec0f1077035c0f8034),(1717,0xfd05e82d408001c),(2997,0x3c41ca0de06002d4152099),(1017,0x600184042019),(9,95118292983860),(3697,0x7a02c815a034),(2333,0x7e83d016e0b5),(2225,0x498248068033019006c034014802000c004),(2905,0x16c0980308140082036),(3385,0x6c035c1a20cf),(1613,0xfb06f03601ae087),(1789,0x7e83b81ce0be),(937,0xac03600b804800c004),(177,0x3841ae0b704c8104078028),(1841,0x1ec0de06082f40fa034),(661,0xb503e81c40d0065),(137,0x6082e81620a9),(3989,0x7882c415e028),(2797,0x1f40ec06002f815c0a404e026011408203a01b80d0030004),(1257,0x1d80d0067031018409e020),(1885,0x1d80d006701b80c405e026),(4025,0x72829410a028),(305,0x3f41ec0f40710348176093),(2509,0x3780ec068033811806e029),(2685,0x1820b405082640c0040),(925,0xfd06b83041780b503881a006c030),(501,0xf107283841ae0b003e80d8068010),(1345,0x7e83c416a0ad),(2805,0xfa05702080dc06a028),(2385,0xe2068028013408a030),(4473,0x7883841bc0cd060826006a018),(597,0x7e830416a0a0),(1949,85771571437601),(4329,0x1fa0f607883b81ae034),(2149,0xbc05701a0070030004),(2581,0x3781820b504c01c006c018),(3121,0x7d01a80c805a029),(1385,0xfd07082d414809d),(4097,0x6082dc132093),(1057,0x2d40fa06101880a4042019),(4417,0x1f407c03701a80b0052004),(3741,0xf605f02dc12c034),(3725,0xfd078839413a034),(1053,0xec03701900a402c007),(1785,0x1fa0e8072838816a0ad),(637,0xf607782dc1640af),(2989,0x1fa0f107283881520a4),(2593,0x1f40ec06803301900c005f02b814809c04502080e806e0340148070030004),(4525,12819202112),(1145,0x4001f80f405c02c),(3893,0x7e8334182034),(1041,0x1fa0e706682dc12c040),(949,0x7102080f0052020),(2585,0x6082840c0018),(1333,0xd705f02dc12c034),(3945,0xd705b82b0132034),(4033,0xe80580298148028),(2733,0x7882e81620a9),(3805,0xe106b8334182099),(3669,0x7282a414a034),(1425,0x1ce0de06c035c132084),(1737,0x1c20de06b831816e099),(1133,0x1fa0f1074039c1ca0b7),(841,0xfc04e010407a035),(4253,0xfd07a03c41c20d7),(3985,0x7882c4122028),(4293,0xfd078039818206702b00dc06a029),(861,15101321420),(1049,0x1fa0bd05a8184060019),(653,0x39c1c00b704b0104068021),(93,0x5f02d015809c04c),(4061,0x1d00e50710310068028),(181,0xcc80e805c02c),(3673,0x7282b414a034),(3177,0x7302700cc019),(161,0x3041780a503801a40ca034),(2005,0x6f837419c0cc),(2489,0x71034010407c0340148060024006),(2701,0x78837816e0ac),(1233,68726456885325),(3573,0xe607082fc16e0a004e824410e034),(1761,0x3c41d00e707282fc080029),(3933,84121834545192),(3557,0xf1070835c17c0ac),(897,0x700270082021),(733,0xc480e805c02c),(2421,0x66032807d03401900be04502080d4064029),(1149,0x1f80e405a81c40d006102000c0052019),(153,0x7e83d81e80d705b82c8152034),(2337,0x3600c005c00c004),(3049,0x7e83941820bf),(685,0x7e83b816e0ac),(3721,0x1e20d705b81f0068018),(1137,0x8003f01d00d805c02c),(1165,0x7e83d017806d),(1245,0xec068033818802e007),(3173,0x5b027006c035),(2205,0x1fa0b5030010006c01c),(1241,0x2d40fa06102f00c4052019),(3793,0xec06803381880ac05301b8098030004),(1741,0x1d80c805701d00dc06402e0160094024004),(385,0xc6804800c004),(2845,0x3f41bc0b605a82a40c8041),(2517,0xb704f80fa076034019c0be04602000dc05201d),(4573,0xfa07001b80d4062029),(1209,0xd705b825c10c084),(2665,0xb505481c00c8057),(401,68727664689229),(2113,0xec06702b80dc052013),(4129,0xe607200dc06a029),(1429,0x1b80cd05e028013a091),(117,0xe607203800d2060),(1217,0x1820b5058028013a036),(2973,0x2f416e0b20548298148088),(3081,0x1ec0e8073838815e0a6),(4005,0x5b82bc14e028),(3653,92919806599220),(1389,0x7883041740b1),(2825,68723503702052),(2309,0xfd070830416a099),(4517,0x3981bc0d706001f00ec06802000f806e029),(2629,1474712),(545,12617949221),(2193,0x70837419c09d),(2213,0x3b01a00ae0520148090032007),(4529,8389607469),(1205,0xf106f030416e0b5),(3453,0x3a01ce0e506b831c16e0b5),(3225,0x6501e00dc06a029),(2097,53332622893110),(2217,0x3f416c0b5038019006c01c),(81,0x1da0b403e01c00c8034),(849,0xe7072831816e0a9),(2569,12684599387),(3253,0xf506f03601ae0c6),(3201,712772),(1857,0xd703e019c0c204101b80d4062029),(1953,0xae03701a007002e004),(2365,0xca06300d004101b80d4052024),(1781,14161313844),(1929,0x16e037819809c027),(309,0x7601f00dc06a026),(4109,0xfd07b03c419a034),(2353,0xc601a007403701800b0052024),(1829,34088551882790),(4205,0x3f01ae09902080dc06a028),(145,0xfd07883941b80bc),(1169,0xfd07a03c41780ad),(2625,0x1fa0f406f02dc16a0b2),(1713,0xee074039c18c0a6),(2981,0x3d81e20e8073838815e0a6),(1825,0x6102080f0060019),(4169,0x70835c0ec06803380f806e029),(2785,0x5e82b413a034),(3481,0xec068033811807e02f),(4013,0x73829c10e028),(1189,0x1f00e006d02d013809802c),(329,0x1fa0f107383940d2057),(2017,0x6801c00c005c00c004),(1105,0x10007a03a01a00b805801c),(4057,0xf405e02c8068025),(1177,0x3f41bc0d706082f016a070),(457,0x1fa0bd05a8184042019),(3429,0x3a01ce0e505b82c815e096),(3305,15436791927),(1509,0x6082f01580a0),(3097,0xfd07882f416e09d),(321,59380608049220),(2505,0xfd05a81e80ec068032017c0a4046022810406e034014806002e006),(4313,0x1fa0e707283801ae0c1),(4393,0x1fa0e707283801ae040),(2893,0xa104c81c40c201c),(4317,0xf10738380182028),(1061,0xbe05e02c0140040),(2429,0x7d03781820b7),(2269,0xbe05b82c814c096),(13,0xf605f02dc16a096),(2165,0x7e83b81ce0de),(3217,0x5f82e81620ac),(3593,0x7e839c1ae0cf),(3073,0xfd078839c182069),(609,0x7182f0148034),(4001,90718635196456),(1861,0x3c01da0e406e02f014009d),(2861,0x7202600c8035),(881,0x3c41c00d705b81f00c0034),(4273,0xfd078835c06c035),(4305,0x3c41ce0e503e810406a028),(2409,0x7d03c41ce0be),(749,0xc4816809c04c),(965,0x1d80d003701900bc052024),(1529,0x1e20e8072838816a0ad),(2529,0x22a06401a00b004a004),(2325,0x18c03880e8062029),(3749,0x6082c415a028),(1817,0x1fa0f1073835c0ec06102080dc062029),(3465,0x1c20de06d834018209d),(1901,0x7e83841ba0ce),(3421,12819341489),(4557,0x7302f81780b00330100038010),(3029,0x3380e806e0350160058024004),(1541,0x7b03c01bc0d006002f816e0ae056028013a091046021810a034),(649,0xec06e034019c0ca026),(4321,0xd703e00d8068028),(2541,0x7602f815c0a404f01b006000c004),(1889,0xe607202600d2018),(1069,85768416796697),(1913,0x1800be05a027004800c004),(2093,0x7102080f8078029),(3101,0x3f41e80f107603941800b605481a40ae035),(3585,0x7083781b00ce060026408001c),(345,51682885550135),(961,0x3b80e206803281840a203f01b80c0052019),(2925,0x5a82a40bc05701b005c00c004),(2461,0x3f41bc06002000d8068018),(3441,0x1d00e707282dc16a0ad),(25,95118829191208),(1633,0xfc07803b41980bd),(1033,0xfd07d03d01e00e607003781ae09803e01c40d006102080c005201d),(3337,0x7d033810406e0350140080024004),(3993,97318524297256),(2301,0x5b829812c034),(4453,0x6802000fc06e03501800b4052004),(725,0xc8804800c004),(129,16577429685),(2673,0x3d01ca0e205201f408a03c),(1225,30239858483222),(429,0x6082f416a0ae),(3905,0x7a0290126034),(1645,0x1fa0f107082a0130034),(1009,0x3d01ac0bc05a82900ac036),(2833,0x1fa0f107283101520a4),(2937,0x6502080d406402d),(225,0x1680a104c8180080034),(3497,0x7e03b41c808d),(2789,0x5b02600c005f02d015c0a404c),(3357,0x1e00e70728304068028),(477,0x370100064010007),(2957,0x3f41e80f107603a01c00b40548190082034),(2853,0x3f41bc0b705a02600c0041),(2449,0x1f807c03200d8068018),(1221,0xfd07b03c41c20cf),(109,0x8d01ec036012),(1605,0x1ec0de06c035c1a4087),(2985,0x19c0ac03701a80c0052018),(3521,0x18502080fc06e02c),(2049,0x1b00d705b8280132088),(1173,0x35c16c07c038010006c034),(1001,0x9f010007e036),(1437,8389435469),(1085,0xfc07201c40d006101b80c4052019),(1621,0xd704d0264126034),(605,0x6082d41520a0),(521,0xd806b831816e093),(1393,0xfd078830417e0b5),(2965,27447730182),(2897,0x30806401600a004a004),(1921,0x6d835c18c096),(809,3318111),(1517,14966595681),(4533,0x7d03c417c066),(985,0x7601f00dc032013),(4265,0xe10608274068028),(533,0xfa070835c1820b7),(3349,0x7d02080dc06a024),(1505,0x7a02dc16a096),(4585,0x78839c1ca0d705f02c00c2036),(773,0xc281980c8063),(3077,0x7e839c17c0af),(1029,0x1f007a03a01a00b805801c),(325,0x3d01ce0e206902dc15c0ac),(233,88521223381088),(873,0x1fa0f606f03001740b6),(3821,0xc105f82a4142034),(757,0xcc016809c04c),(2721,0x7e8304152099),(1025,97318390079528),(1725,83569393803297),(1673,0x6082dc14c096),(4397,0x3d81cc0de05b01f40e206102080d0052021),(2601,0x7603081680ae04e022810407c03701a00a4030016),(4041,0xe80580298110028),(2661,0x6082f01520a0),(941,0x3f01d00d805c02c),(3517,0x1dc0e106f035c18c096),(2053,85768417058849),(2909,0x3601a806002e006),(2501,0xe206c0340140082029),(2653,0xfd06082600c0034),(373,12080873497),(3617,95118829854772),(3417,0xfd07b03d01bc0dc),(2565,0x2800ec07003381900ae04001a00a4030013),(3409,0x6b82dc14c093),(1585,0xfd07a038417809d),(785,3219749),(133,0xac01800b804800c004),(4489,0xe601f00dc06a029),(1449,0xec06803381880a204f),(877,0x7102080f8040011),(1281,0x1ba0d706082d40f8070),(2425,0xec06202f816c0a4032),(2033,0xd006701b80c0052008),(2445,0x7e837816a071030010406c029),(1469,0x6d83601ae0c6),(125,0xf405e02d415c0a9),(4021,0x7282b414a028),(1805,0xde06b82f80ec06803380f806e029),(3065,0x1fa0f407883a01ce0b7),(917,0x19c07402c014809c024004),(561,0xc105b82c014009d),(149,0xb404e02600e805c02c),(2329,0x1c806402000d8038018),(3269,0x1ec0c705f02dc164087),(2181,0x16a09c04b010006c01c),(17,0x5e02a410a034),(3629,0x7a02c8148034),(2469,0x3f41bc07603401800be04f02000dc068029),(1849,0x7e83c41d00e6072030016a0a90348184082018),(889,0x1e80f1073839419a0c4),(3237,0x6002fc16c0ad),(2249,0x6640ec068032015c0a40340148064024004),(3733,0x7282dc10a034),(1305,0x78839c1bc0be),(953,0x1ae0c105a81f40e006803281840800300148084038019),(3109,0x1fa0f6078039817c0ae),(2633,0x5702900dc06a007),(4289,0xfd07b03d01c40de06d835c180034),(157,0x7a02f016a093),(765,0xcc01980c8063),(1565,34088551882774),(2041,0x6701f00dc06a029),(3301,0x1f00da06402600e805c02c),(269,68727060865084),(1261,0xc105e82d40f801c),(2197,0x6082dc16a087),(1697,0xf107382bc152088),(357,0xf107703a01a00ad),(2889,0x1fa0f606f01d80e006802f81680ae05202600d806a018),(541,0x3841820b605802b806c01c),(625,15973728446),(101,0x7e83701780b5),(565,0x7302f416e0a004e8264122034),(2773,0x6102f815c082019),(3233,0x6982f816e0a6),(2201,0x1fa0b605a818006c01c),(1533,0x1e80f1076039c1ca0a4),(3021,0x6082a413a099),(3117,0xe8073839416e0af),(3533,0x788304140034),(3265,79169199546393),(2793,0x11c08203a01b80d005801c00c0058024004),(1661,0x6d83601ae096),(3657,12282388532),(453,0x1fa0e8072838815a0a4),(1865,0x3f41e00e406e02f014009d),(789,3252501),(2753,0x3e81800be057026810406e034),(3369,0xf1074034017e0bd),(1201,0xfd07883780cc036),(3329,27179294726),(1993,0x3200f006a03201600a0024006),(3001,95668518756404),(989,0x1fa0d706082f00c203f),(793,3252517),(2085,0x680328188052005),(3941,0xf1074039c1ae0cc),(3829,0x3d01e20e606f035c17c0b205681f40f4068032010006e029),(3729,0xf107281f4068028),(3633,0x6082f4176034),(3981,0x7883a41ce028),(1,0x5f02dc14c096),(981,0x7602b80f806e013),(4561,0x3d81e20e206b83000f8034),(4029,0x5b829c10e028),(361,0x3f01e20ee07403901a00cc),(341,0xf1060828006c01c),(2745,0x19403e8104078020),(3761,16577429556),(1357,0x19402080e8062029),(3681,0x7e82f413a034),(2677,0x3f01c00b505481900c0052),(1957,0xe106b834818c096),(3017,0x4001f80f4058027),(1649,0xfd078839416a09d),(4441,0x3e81c00c806102080fc06e02c),(3365,16040190086),(3973,0x700260082021),(2969,0x7e03c01d00e50620290110085),(4085,0xe706082dc164028),(4597,0x7883841ae0b605801f406c010),(441,8389165116),(3925,0xc105e02cc158034),(3393,0xfd072835c19e0c1),(1625,0x1f40f607883b01a00af),(2589,0x3b015c0a404601b006000c004),(405,0xf405e02dc16a0a4),(2073,90713736257586),(629,0xf106082dc0c2034),(3289,0x78839c1ca087),(3965,0x1ec0b7054827412c034),(3401,0x7e83c41ae0cf),(3553,0x7803981b60d7),(2453,0xfd06f02dc16a070),(3325,0x7e83c41ca0bc),(45,0xec07403941880a4),(1445,0xec06701b80c802c007),(2841,0x680338194088024),(249,0xfd07d038416a09d),(865,0x7282d4152093),(1325,8389009453),(957,0xfd07383781b40cc),(281,0x7e83d81dc0de),(1349,15301681193),(2437,0x1d80dc068033811806e029),(3777,0x1e80e80728310148034),(2237,0x60828413a060),(4133,0xc105f8294068028),(1893,0xf0077839818e0ae),(1113,8389091357),(3213,0xfd07b03c41c20dd),(3457,0x3e81c00da06401e00e805c02c),(2837,0xca049822807c03b017c0b4057029010406e0340140070030004),(333,0xd006501a80c0052026),(3717,0x7e83c415a034),(2293,0x6082fc16e0ac),(3929,0x700270120021),(493,0x7883a41ca028),(2553,0x7d030813408a01d),(869,0x5b82c8158096),(3837,0x6600fa0700320184058020),(4461,0x3e81d80d0065030815809804001f80dc06803001600a4030004),(2637,0xcc815c06e035),(2369,68724644683836),(837,0x3f01880b605a82a40c8036),(2801,0x1f80c405b02d00fa07603401800be04c022810406c028),(3705,0x7282c810a034),(237,0xfd070836c1ae09a),(2261,0x7d03881b00d005002000d005201c),(1933,0x6801c00c004800c004),(2141,1245237),(4433,0xf103e81c00d0064030810407e03a01b80c005c029),(2013,8389091381),(1129,0x1f80e406001c40c204001a00b8058019),(3009,16577232948),(3141,0xfa077037816e0ac),(189,0x7e830416a0a9),(3033,0xfd07a038415c09d),(1941,0x32010407e03701a00b004a004),(1793,0x7e83c41ce0be),(829,3350817),(2977,1278104),(2089,0xe806e02c014809c024004),(3809,0x32010407e03701600a004a004),(1617,0x1c20de06e0360182099),(4553,0x3c41cc0b703e81b80d004001e00d404c01c),(1549,0x6f02dc1640ac),(4345,0x1ec0f1073835c0f8034),(529,0x1ec0e105f02b8158056),(805,3318049),(4365,0x6f03601ae096034019c06e029),(4145,0xf1072834015a028),(4421,0xfd078835c17c034),(49,0xee074039c1660a6),(3133,0x7282dc16a085),(4141,0xfd07d03d01e00e406002fc16c0ae),(3381,0x1dc0de06c035c19e0c6),(997,0xfd06b82f80c2020),(4297,0x3f41e00e6072835c182034),(3869,0x3841ae0ce066826408001c),(581,0x7d039c1bc0d706902f814e096),(2901,0xe1050826408001c),(3909,0xd806b82dc132088),(3373,0x1d807c03701600a402c004),(3245,0xf1074039c1820b7),(377,14026547232),(3901,0x728294068028),(3397,0x1fa0f007303841ae0ce),(2941,51682885419061),(4385,0x3f41e00e6072835c080034),(3537,0x6082f415c034),(3013,0x7103601a009e030),(3885,0x1bc0db06b830417c0ac),(1373,0xfd078837816e0b5),(2921,0xfd07a039c1b80c1),(3817,0x3f41ec0f107703b01d00bd),(2221,68726725025851),(3405,0x7d03801a00c803c01b80d0058029),(1097,0x7d03881940c4044),(4257,0xf103e01900ac040),(1073,0x3f01c80c105e02d40e206101b00c4052019),(3613,12013690932),(3569,0x1e20c105f02f014e086),(1569,0x7282f016a0a9),(3285,0x7e83841ae0be),(421,0x1d80dc06803380f806e029),(2057,0x7a82f816e0a6),(633,0x7282d4164085),(2813,0x4980ec06302f815c08e04101b80c8050006),(393,0x3f01e20ee07403901600ac),(721,0xc4804800c004),(4053,0xe6057029c10c029),(3113,0xfd07d039419a09d),(3625,0xf405e02c8148034),(3713,0xfd078837816e034),(3609,0x7a02f0164034),(4101,0x7b03a017a0b70590298148028),(2045,0x7d03b81ce0be),(657,0xe106c035c1a4096),(3169,0xe206702080dc052024),(1709,0xee074039c1c40c6),(2413,0x1fa0de03b01980c005702000dc068013),(4501,12818317366),(1065,0xfd05e02d40e206101880a4042019),(1777,0x1d00e707282dc16a093),(525,0x1c20d7060826410a034),(2433,0x7602f81680ae04c01b00d4030006),(3505,0x6600fa070032013809802c),(3153,0x6803380dc06202f),(4245,0x3d81e20de068033c16007d),(753,0xca816809c04c),(473,1613906),(1481,0x6c01800b804800c004),(3845,0x7602b00f806e035),(2817,0x19402080f406a02e),(4037,0xb00530290110028),(4413,0x3c41cc0b70330100038018),(513,0x5b0270130036),(1405,12684599364),(1905,0xf107303841bc0d704c80dc052010),(3501,0x7d038810403a011),(4045,0x1d00b00530290110028),(1501,0xfd07b0390182034),(3053,0xfd07283781ae0c1),(621,0x6082dc13a099),(2065,0x9280e805c02c),(2349,0x31803a01b80b0052027),(4445,0xe503e81c00c204101f80dc060019),(21,64877494984726),(2573,0x1820b504c81f40d006002d80d8052026),(1997,0xfd06e833819809d),(1477,0xe106b833c182099),(1321,57177356419077),(3105,0x7883800f805602080d806a030),(1681,0xe106c035c12c093),(2513,0x7e8370182034),(4281,0xfd07883841ba0d7),(2021,0x18c030817c0ae04c),(4513,0xf6078839c1bc07c),(3621,95119098552372),(3361,68725986926624),(3461,0xfa06102f8104078020),(2605,0xfa061026811408203f),(4521,68723033874468),(4121,0x600270080035),(1125,0x7d03881a00ca024),(4125,0xfd07883941ae040),(3241,0x78839c1c20db),(1369,0x77038c1bc0be),(2849,0x7e82dc16a05f),(1897,0xfd07083741b40ce),(2525,0x6640ec068031015c0a404502000dc052006),(2729,0x1fa0de06002d816a0b3),(3937,0xe80530290110028),(3897,0x6082f0140028),(1297,0x7d03d01c00c805201d00cc05c02c),(845,0x1d00e7071031816e0a6),(2877,0x7202d0138064),(2993,0x1820be05e02c013a091),(285,0xb404e026004800c004),(4381,0x7d03781ae06803380dc052016),(1641,0x7d02080d4064024),(4161,0x1e20e106f033418209d),(4009,0x7382bc14e028),(2961,0x7882c415a028),(1981,0x7083681a2091),(737,0xc880e805c02c),(3765,0x7a02f0126034),(577,0x6082dc1640a6),(69,0xde06c035c1a4096),(2557,0xd0067032015c06802900e0060024004),(85,0xec06e034019c0ca046),(3549,0x1c20d806b82dc132034),(193,0xd006502200f006a029),(2621,0x3c41bc0c104c00d8068018),(3037,0x1fa0f1072838416a0a9),(3345,0x6e82e8136092),(1945,0xd806b8280132093),(4237,0x7883841ae0c005b01f006c034),(1249,0x1e20de06b82f80f807603400f806e029),(2109,0x7b03701a00ce026),(3413,0xf607803981bc0db),(4537,0x7883841bc0cd060826006c034),(585,0x6082dc16a096),(229,0xa104e82640c0040),(929,0x19803881840b4051),(1765,0x1ec0c105e82dc16a0a9),(505,0xf107703a019a0b0),(3833,0x1c40dc06802080d406402d),(4081,0x7882e8162028),(2389,0xcc01c40d006102d013808a030),(2297,57177826205701),(1721,79171347292193),(3861,0x7d0388194082035),(409,0xe705d02b01520a7),(221,12819292332),(1577,0x78838419e0be),(65,0x7e83c41ca0dc),(3677,0x72829410a034),(4185,0x99049022410c028),(2869,0x7202740f806102f815c08a04101b80a0030004),(1925,0x7602b80dc04c013),(3773,0xf405d829013a034),(1213,0xd706082dc108034),(1629,0x3f01e00ed0620290110085),(1361,0x1e20e8073838816e0af),(2377,0xc104c8258110060),(289,0x7402e016004800c004),(4093,0xf607883980fa07a037019408003f01b00c0058029),(2693,0x9001c40800310178084038018),(3709,15235055668),(4409,0x4981e207d034010007e03601a80c005201c),(2537,0x24806d03200d004a004),(1365,0x6e033819406e029),(801,3285285),(2061,0x6102080f8060019),(2233,0x5f02b813408a02000c805c024004),(2101,51682885427225),(1277,0xf1074039c1a00b0),(381,0x3d81e20ee06f034016007d),(4193,0x1e80bc05b82b4068028),(1769,0xe106b831816e099),(593,0x1c20d7050026412c088),(705,0x1f80b604e010407a036),(2029,0x78839c1ca0a6),(497,0x7d03d01c406a02d),(489,30240126844950),(4377,0xe106b82dc132034),(4457,47282556952585),(41,0xd806b834819e0c6),(641,0x7e82f416e0b5),(4189,84122438541352),(2125,0xec05601f00dc06a018),(3193,0x78839c1bc0a9),(4285,0x2dc0fa06102080d0050020),(1733,0x1fa0fa07a037017e0ae),(1285,8389271629),(3261,0x1ec0f107703b01d00e7071034016c0a8),(2705,0xfd078830416a0a9),(509,13825794191),(4017,0x7382dc14e028),(1657,0x3c41cc0b703e81a00c804001d00d406202e01600a4038012),(2229,0x13e092019008203601a0094040004),(3881,0x7e8304164034),(4073,0x7d0308104078020),(3249,0x1e20e106f037013a091),(2129,26642653190),(3589,0xfd073837019a0b704e826412c0710308104078029),(3581,0x3e81c40d806801d00c005c02c),(3853,0xfd0788394130034),(3813,0x1f40ac04101b80d4050018),(2885,88520954478620),(2777,0x7e02d4152098030817c0ae041),(4173,0x3d81e20df06b82fc0c2040),(4581,0x1e20e706b81f00ec06102080dc062029),(4113,0x1fa0db06b830016c09d),(817,3350821),(3565,0x1e20e106b810006c034),(1693,0x3f41d00e505a82a4148088),(1309,56631627014151),(4493,0xfa03e01b80d4058029),(2737,0x5b026006c035),(901,0x7d03601a00ca024),(781,0x19403e01ec0b403a),(3061,0x1c00d706082640f8034),(977,0x19901b80a4040019),(2641,0x3101820b505482600e0064),(397,0x1e20be05001f40cc040),(57,0x1b80da050027412408c),(2725,0x1fa0f107282d4152057),(313,0x7e82f415c09d),(2289,0x3d81d00e7071031816e087),(485,34088551759894),(3601,0x6082f413a034),(273,0x7102080f0032011),(2649,0x3f01820b505482600f8064),(1293,0xfd06e02f016a0a4),(4437,0x2d807d038019007802c),(1973,0x8b01d80ac03e01b80c8030012),(1797,62128917061649),(257,0x6b826412e084),(465,0x57029011806e019),(3665,85772108046369),(697,0xf107383941ae0cf),(1809,0x7d039c1bc0be),(2245,53331481894944),(3433,16846012620),(4197,0xd705b821c068028),(813,3350847),(4209,0x3781ae07d038818408203701a00a4042018),(1589,0x7e838416a09d),(2137,0x71034017c09e030),(3293,0xde06c035c18c0b3),(2497,0x124034019008e034014809800e004),(417,0xc600e805c02c),(3137,0x6701b80c0052008),(3525,0xf107703a01ca0df06b8338160061),(2949,0xe705b82d4152096),(2285,0x6f01900c004001b00d0038018),(4337,0xe707281f4068028),(369,0x7b03780fa07102080d4060029),(185,0x5f02dc164096),(3597,0x3e81d80e203e01b80a402c004),(1161,0xfa07703781ae0be),(3045,0x7883841b40d1),(4225,0x70828413a010),(449,0x1b80bc0500274122085),(2761,68726725025845),(2749,0xe807281f4082035),(2117,0xec068033818807e02f),(3693,0x5e82b813a034),(2417,0x16c03681a00c805f027813006002c),(2657,0xc105a82a4130060),(4241,0xf106f02dc0f8034),(4541,0x78838417e09802000d806a01c),(1453,0x39c1c80e006b02dc1640a004e826412e034),(1153,0x1f80e406002d40e206803080c0052019),(993,0x7e83781ae0be),(245,0xca00e805c02c),(601,6308945942),(3753,0xe705b82a412c034),(1593,0x4101f00a4040011),(1093,0xfd05e82d4080019),(2397,68176096788534),(1433,0x4101b80bc040016),(2669,0x6082d4152021),(1749,68723033915437),(701,0xf00600240062029),(673,0xf607883b81820b1),(3157,0xe603280dc06a029),(3789,15973703895),(1581,0x7e83941820ad),(3161,68727060865076),(1969,68727664549933),(61,0x7601f00dc06a016),(3917,0x7201f40e2034),(1833,0x70828413a040),(2281,0x7282dc16a096),(2133,0xd004701800a4010007),(3541,0x7e830417a034),(4353,0xf1073835c182028),(4469,0xe603e81e80dc06502080fc06c02c),(2913,83569192656951),(3485,0xf607383781820ac),(2769,0x1f40ae04d02080dc042016),(1237,8389140539),(2473,0x3f41bc0dc05a81c00cc064),(4181,0x1fa0e8072838815a028),(337,0x3f41ec0f4071036c1ae0b2),(3317,0xe106b8340182099),(1377,745540),(3953,0x3d817c0bd05b82a413a034),(553,0x1dc0e8073839416e0af),(165,0xbf05b82a413a034),(1561,68723839180832),(3277,0x7e83b81bc0d7),(3509,0xf105f01f00ac03701a80c0052018),(3685,0xfd06b82dc068028),(2757,0xfc05a01840be0570228104050004),(437,8389287996),(4249,0x7b03c41bc0da068033016007d),(3529,0x1e20e106b01f00c8056),(2169,0x3c417c07c01f00dc06a029),(4425,0xf106b82f80f8034),(3257,0x2d8070036819008a02c),(141,0x7601b80c805e00f),(1421,0x1fa0f007303781ae0ce),(4509,0xfd078837c1ae0ce05e0184082021),(517,0x77839c1740ac),(389,0x1ec0f107303041780b7),(3297,0xf103e015806c01c),(4261,0x70835c0f803f),(2477,0x1e80f1076039c1ca0c4),(4117,0xfd078835c17a034),(1493,0x78839c1820b1),(4369,0x1cc0e106b830013207d03880d806a029),(2717,0xfd06082a413201c),(4233,0x1fa0f607a03c41c20de),(293,0x7e03d01e00e807283881980c4),(3005,0xfd07a03801be09c02080d0060020),(1545,0x19902b806402e004),(4105,0xfd078835c1820bd),(2305,0x708284132010),(1845,5839044630),(4477,0xf107082f80ac02d),(2617,0x1f40e204101b80a4040019),(2209,0x1d80d005702900a4048007),(1753,0x1f60f606082dc15e0a0),(4049,0xb6057029c10c029),(2645,0xf1072831016a0a9),(3489,0x1b00d7050026410c084),(2121,0x1d808203e01e00dc06a029),(2765,0x1f80b605a01f40c005f02b813408a041),(885,0x6501e00d4064029),(1185,1277977),(4549,0xf1074039c16e040)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem commonOk : (fits4 (runProg 7 (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl
set_option maxRecDepth 524288 in
private def sNeg : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (n4 (l 0xf1072835c0f8034) (l 0x7e830417a0ae) (l 1105927) (l 1105927)) (n4 (l 0xec06701f00dc06a029) (l 0xce06501b80d4052024) (l 1105927) (l 1105927)) (n4 (l 95118829854760) (l 0x24806401a00c404a004) (l 1105927) (l 1105927)) (n4 (l 68726255263797) (l 0x5e0214068028) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f41e80b70388104068020) (l 0x7b03b81d00e706b82dc068028) (l 1105927) (l 1105927)) (n4 (l 0xc280e805c02c) (l 0xcc804800c004) (l 1105927) (l 1105927)) (n4 (l 68723503636517) (l 0x2d807c03801b4098031) (l 1105927) (l 1105927)) (n4 (l 0xdc06602e016004800c004) (l 64874877337619) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe506b830406c034) (l 0x7202700c8035) (l 1105927) (l 1105927)) (n4 (l 0x7b03781ae068033814c06e026) (l 0x1240340190068029013005c00e004) (l 1105927) (l 1105927)) (n4 (l 0xde06c035c18c096) (l 0x1e20e70700304068028) (l 1105927) (l 1105927)) (n4 (l 0x608284132060) (l 0xf1070835c1980be) (l 1105927) (l 1105927))) (n4 (n4 (l 0x53027013000c004) (l 0x3701ae0b503801a00ca06101800a4042019) (l 1105927) (l 1105927)) (n4 (l 0x7e02700f8019) (l 0xba05882b0122028) (l 1105927) (l 1105927)) (l 0xe607202d80d2036) (l 1105927))) (n4 (n4 (n4 (l 1278005) (l 0x78839c0f803f) (l 1105927) (l 1105927)) (n4 (l 0xf1073835c0f8034) (l 0xe506082ec16a0a9) (l 1105927) (l 1105927)) (n4 (l 0x1f40e205a027011408003c0188084038018) (l 0x1c008003a01880b8058010) (l 1105927) (l 1105927)) (n4 (l 8389492787) (l 0x1d80dc068033819406e029) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1bc0d806b834816e099) (l 0x1e20e707282fc16c029) (l 1105927) (l 1105927)) (n4 (l 8389492827) (l 0x7a02f016e0b5) (l 1105927) (l 1105927)) (n4 (l 0xf1070835c17c03a01b80b8058029) (l 0x6803380dc0680300148070030017) (l 1105927) (l 1105927)) (n4 (l 0x1c00d705b825c082021) (l 0xf107383841ae07c) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe807282900fa03c) (l 0x3e81c008203a01b80d405c029) (l 1105927) (l 1105927)) (n4 (l 0x7e830416e0b5) (l 0x35c16e0b204c8104060020) (l 1105927) (l 1105927)) (n4 (l 35738289045533) (l 0x7e82f415c034) (l 1105927) (l 1105927)) (n4 (l 0xca01980c8063) (l 0x6b02600ac035) (l 1105927) (l 1105927))) (n4 (n4 (l 53332622712861) (l 0x788304162028) (l 1105927) (l 1105927)) (n4 (l 0x332076034015c0a40300148064024004) (l 0xc105f02d414007d03881a00ce05b0148074024004) (l 1105927) (l 1105927)) (l 0xde06c035c112087) (l 1105927))) (n4 (n4 (n4 (l 0x19402080fc06e02c) (l 57181383303245) (l 1105927) (l 1105927)) (n4 (l 0x7e83d81bc0be) (l 12550823988) (l 1105927) (l 1105927)) (n4 (l 0xfc04e02600f8035) (l 53331683188761) (l 1105927) (l 1105927)) (n4 (l 0xb7054826410e034) (l 0xfa06c02f815809c04c) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe705f02dc1640a6) (l 0xcc065031812003e81a00be05a027011408003701a80a4038018) (l 1105927) (l 1105927)) (n4 (l 0x7803b41c808d) (l 0x5f8104060020) (l 1105927) (l 1105927)) (n4 (l 0x7e83b01b80bc) (l 0xfc070835c13207c02080d806a028) (l 1105927) (l 1105927)) (n4 (l 0x7d03781ae068033811806e029) (l 0x1fa0b5030010006c018) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f41c80d705e02d40e206101880a4040019) (l 0xf605b82bc12c034) (l 1105927) (l 1105927)) (n4 (l 0xca804800c004) (l 0x7601e80ec06e026) (l 1105927) (l 1105927)) (n4 (l 0x730270130066) (l 0x6082f415a034) (l 1105927) (l 1105927)) (n4 (l 0x1c40de06702d013007402c) (l 0xf106f035c1820ac) (l 1105927) (l 1105927))) (n4 (n4 (l 3285287) (l 3350823) (l 1105927) (l 1105927)) (n4 (l 0x74039c1ca0e206b831816e0b5) (l 0x7a02d41640ad) (l 1105927) (l 1105927)) (l 0x15a0a004e825c122034) (l 1105927))) (n4 (n4 (n4 (l 0x60828413a010) (l 0x1ec0f105f01f0080036) (l 1105927) (l 1105927)) (n4 (l 0x3841ae0c005082640c0029) (l 0x19903b01a00ae04501b80a404c006) (l 1105927) (l 1105927)) (n4 (l 0x7e82dc16a09d) (l 0x5e02b814806c018) (l 1105927) (l 1105927)) (l 0x3d81bc0be03d81a00ce046)) (n4 (n4 (l 0x6240ec06803381900ae05201a00a4024004) (l 0x5702900dc064007) (l 1105927) (l 1105927)) (n4 (l 0x7d030810406a020) (l 0x1cc09803e81c40c204001b80d0052021) (l 1105927) (l 1105927)) (n4 (l 0x78839417e07c030810406c034) (l 0xfc05f81f0080036) (l 1105927) (l 1105927)) (l 3350805)) (n4 (n4 (l 0x35c1820bd0508270136034) (l 3252519) (l 1105927) (l 1105927)) (n4 (l 64877025083414) (l 0x1ec0de06d83601ae096) (l 1105927) (l 1105927)) (n4 (l 0x1f40de06e036c13a093) (l 0xc2804800c004) (l 1105927) (l 1105927)) (l 0x628294124086)) (n4 (n4 (l 0x7e83d81dc0be) (l 0xe505e02dc068028) (l 1105927) (l 1105927)) (n4 (l 0xc681980c8063) (l 0x7e83d01b80bc) (l 1105927) (l 1105927)) (n4 (l 0x70836c1820b7) (l 0x7d03881a00ca044) (l 1105927) (l 1105927)) (l 0x70837c1b40cc)))) (n4 (n4 (n4 (n4 (l 0x7883800f805602080f806c030) (l 16845750444) (l 1105927) (l 1105927)) (n4 (l 0xe106f030416a099) (l 0x1ec0f006082b414a034) (l 1105927) (l 1105927)) (n4 (l 0x70835c132093) (l 0x1f40d804001a00b805801c) (l 1105927) (l 1105927)) (n4 (l 16845348972) (l 0x60828413201c) (l 1105927) (l 1105927))) (n4 (n4 (l 12617949348) (l 0x1e00e706f035c16e09903e81c406a029) (l 1105927) (l 1105927)) (n4 (l 0xe407002a00d2060) (l 0x7e83d81e00e606b810006c035) (l 1105927) (l 1105927)) (n4 (l 0x1f40f607803981bc0ce) (l 0x3f41780b503b01a007c03701800a4042019) (l 1105927) (l 1105927)) (n4 (l 0xfa07a039c1c40d605f02f01760b7) (l 0x1fa0de05a010006c034) (l 1105927) (l 1105927))) (n4 (n4 (l 0x5b82c814c096) (l 0xe803e8190082035) (l 1105927) (l 1105927)) (n4 (l 0x1c20b70500264110056) (l 0xfd07883841ae0bc) (l 1105927) (l 1105927)) (n4 (l 32989040255012) (l 0xf6078839c1c20de06b82d816007d) (l 1105927) (l 1105927)) (n4 (l 0x1d00e507102d41640ad) (l 0x5b82b012c028) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1e20e106f033414009d) (l 0xfd07883a01ce0c1) (l 1105927) (l 1105927)) (n4 (l 0xc6016809c04c) (l 0x78839c1ca0c6) (l 1105927) (l 1105927)) (l 0xfd07d03c41ca0bc) (l 1105927))) (n4 (n4 (n4 (l 12617809972) (l 0xfa07102080f806a029) (l 1105927) (l 1105927)) (n4 (l 0xe8072831016a0a4) (l 0x5b82b012c034) (l 1105927) (l 1105927)) (n4 (l 1474585) (l 0xec06202900fc076032) (l 1105927) (l 1105927)) (n4 (l 0x7d02080c003a011) (l 0x6082d4140070) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3c41cc0e106f035c19a06e032810006e029) (l 0x700240082021) (l 1105927) (l 1105927)) (n4 (l 16845668404) (l 0xe607082dc1500a70500274122086) (l 1105927) (l 1105927)) (n4 (l 0xfa06d0328114078035) (l 0xc105082640c001c) (l 1105927) (l 1105927)) (n4 (l 0x7e030417a0b50388184062019) (l 0x7c03801a00ca03c01a80c405c029) (l 1105927) (l 1105927))) (n4 (n4 (l 16845865012) (l 0x5b826412e084) (l 1105927) (l 1105927)) (n4 (l 62128917159968) (l 0xfd06082c013a099) (l 1105927) (l 1105927)) (n4 (l 0x3c41ce0e006b81f0082028) (l 0x1e20e106f0360132091) (l 1105927) (l 1105927)) (n4 (l 15905824828) (l 0x7e82f416a0ae) (l 1105927) (l 1105927))) (n4 (n4 (l 14966071328) (l 0xaf01800be04d) (l 1105927) (l 1105927)) (n4 (l 0xfa076034019406e03501900a400c004) (l 16980549684) (l 1105927) (l 1105927)) (l 88520953921552) (l 1105927))) (n4 (n4 (n4 (l 0xf405e02d4164025) (l 16107503721) (l 1105927) (l 1105927)) (n4 (l 0xf1070835c16e0ac) (l 0xe106c035c1a4087) (l 1105927) (l 1105927)) (n4 (l 0x3f416a07603401900c005f027810406e029) (l 8389353532) (l 1105927) (l 1105927)) (n4 (l 0x7883801ae07c02080f806c030) (l 15436529783) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e83b81c20d7) (l 0x9301a00cc0360148090010006) (l 1105927) (l 1105927)) (n4 (l 68727664730189) (l 0x1f00c205f02b81300820370140070030004) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f107403941600af) (l 0x5f82e81620a5) (l 1105927) (l 1105927)) (n4 (l 0x33007d03881b00c2051) (l 12953575596) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3e81d80cc06402f816c0a403601a0094024004) (l 85766269313049) (l 1105927) (l 1105927)) (n4 (l 0x7e83d819e0be) (l 0x6082f014007d03b01c40d006402b81480a003501880a0024004) (l 1105927) (l 1105927)) (n4 (l 0x7e837419c09d) (l 0x70835c16e0a004b8104068021) (l 1105927) (l 1105927)) (n4 (l 0xd006702b80c0052007) (l 68726724894765) (l 1105927) (l 1105927))) (n4 (n4 (l 0x600270080019) (l 0x3d81cc0be05b82c815c0a8) (l 1105927) (l 1105927)) (n4 (l 0xf807103401900be05702080d806a029) (l 15435898981) (l 1105927) (l 1105927)) (l 0x1f40f606082f01740ac) (l 1105927))) (n4 (n4 (n4 (l 0xec068033811806202f) (l 67624126308374) (l 1105927) (l 1105927)) (n4 (l 0x1d80d0067031017c09e046) (l 0x7282dc068028) (l 1105927) (l 1105927)) (n4 (l 0x1d80d006702b80dc04c007) (l 0x7d03c41ce0de) (l 1105927) (l 1105927)) (l 0x3d81cc0e106e035c14009d049024410a034)) (n4 (n4 (l 0xf807103401900c205f02b810406a029) (l 0x5e82d415c09d) (l 1105927) (l 1105927)) (n4 (l 0x6102d013808a04101a0060024006) (l 0xec05f02b814809e016) (l 1105927) (l 1105927)) (n4 (l 0xf107603a01600af) (l 0xf6078837817c0ac) (l 1105927) (l 1105927)) (l 0xcc01f00ec06e03401900b405202300dc06a026)) (n4 (n4 (l 0x7b03b817c0b3) (l 0xfa07603301900c005f02b814809c04c02000dc06802900e006000c004) (l 1105927) (l 1105927)) (n4 (l 79169199546397) (l 0xfd078833417809d) (l 1105927) (l 1105927)) (n4 (l 0x7e83d01d80bc) (l 0x16807d02b810406e028) (l 1105927) (l 1105927)) (l 0x7e83701820b5)) (n4 (n4 (l 0x1ec0e606f02f80fa06801a80c0058029) (l 0x1f40f6077037816e0ac) (l 1105927) (l 1105927)) (n4 (l 0xf00480104062029) (l 0x78830416a0a0) (l 1105927) (l 1105927)) (n4 (l 0x7102080dc05e020) (l 12953575478) (l 1105927) (l 1105927)) (l 0x7881f40f4068032013008203f01b00c0058029)))) (n4 (n4 (n4 (n4 (l 0xf1072835c0f8040) (l 0x3f41e20e707101d80d2057) (l 1105927) (l 1105927)) (n4 (l 0x6340ae04101b80bc040004) (l 0xfd078839416e035) (l 1105927) (l 1105927)) (n4 (l 0x7282dc16a0a9) (l 0x7e839c1ca0d606082f0152099) (l 1105927) (l 1105927)) (n4 (l 0x6082dc164096) (l 0x19803e01ec0b403a) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3d81e20e105b01f00c8036) (l 0x65031a0fc02b810406e020) (l 1105927) (l 1105927)) (n4 (l 0x7e82d415c0a9) (l 0xfd07d03c41ca0dc) (l 1105927) (l 1105927)) (n4 (l 0x6002f816809c04c) (l 0x1e00e405b01f40da036) (l 1105927) (l 1105927)) (n4 (l 0x7b03981c20be05e02b815a0a70500274122087) (l 8389492804) (l 1105927) (l 1105927))) (n4 (n4 (l 27447959558) (l 0x6f835c19c0cc) (l 1105927) (l 1105927)) (n4 (l 0x4001f80e805c02c) (l 0x6702080dc06402f) (l 1105927) (l 1105927)) (n4 (l 0x6082a4140034) (l 0x6803280fc06e03501800b0052004) (l 1105927) (l 1105927)) (n4 (l 0xfd06c035c1a40cf) (l 0x7d03801a00ce06402000dc062029) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1e00e6070835c182099) (l 671749) (l 1105927) (l 1105927)) (n4 (l 0x1f60ee074039c1620ac) (l 0x61008003d01d00d005801c) (l 1105927) (l 1105927)) (l 0x1fa0f107202dc16a0a9) (l 1105927))) (n4 (n4 (n4 (l 0x370148080032007) (l 0x6f82e8136092) (l 1105927) (l 1105927)) (n4 (l 0xfa07b02f815e0a7) (l 0x9f01d80c405202000fc06402e) (l 1105927) (l 1105927)) (n4 (l 0xe80580290110028) (l 0x9201a00c80340148098010004) (l 1105927) (l 1105927)) (n4 (l 0xf1077039c1c20da06b830417e0b6) (l 0x70037c130041) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe106f035c0ec06803380dc06a029) (l 0x3f41c20de05b82640c001c) (l 1105927) (l 1105927)) (n4 (l 0x1d00e707102e81580a9) (l 0x7e03041680b004c81900ae028) (l 1105927) (l 1105927)) (n4 (l 0xec06701b80d4052016) (l 0xe705b82c8152096) (l 1105927) (l 1105927)) (n4 (l 0x3ec1e20ee074039c1a00b1) (l 0x7e839c1820bd) (l 1105927) (l 1105927))) (n4 (n4 (l 84121834528808) (l 0x6082c013a099) (l 1105927) (l 1105927)) (n4 (l 0xfd07d03c41bc0d703400f806e029) (l 0xe206e0340140082029) (l 1105927) (l 1105927)) (n4 (l 0x18c01d00c4052011) (l 0x7002d0130060) (l 1105927) (l 1105927)) (n4 (l 0x1d00e707281f4068028) (l 0x1e20e603e81a00ca04001b00d405201c) (l 1105927) (l 1105927))) (n4 (n4 (l 0xfa071033819406a029) (l 0x600260080035) (l 1105927) (l 1105927)) (n4 (l 0xc2816809c04c) (l 16443547700) (l 1105927) (l 1105927)) (l 0xd006702300f806e029) (l 1105927))) (n4 (n4 (n4 (l 0xf1074039c1c20d7) (l 0x1ec0f1077035c0f8034) (l 1105927) (l 1105927)) (n4 (l 0xfd05e82d408001c) (l 0x3c41ca0de06002d4152099) (l 1105927) (l 1105927)) (n4 (l 0x600184042019) (l 95118292983860) (l 1105927) (l 1105927)) (n4 (l 0x7a02c815a034) (l 0x7e83d016e0b5) (l 1105927) (l 1105927))) (n4 (n4 (l 0x498248068033019006c034014802000c004) (l 0x16c0980308140082036) (l 1105927) (l 1105927)) (n4 (l 0x6c035c1a20cf) (l 0xfb06f03601ae087) (l 1105927) (l 1105927)) (n4 (l 0x7e83b81ce0be) (l 0xac03600b804800c004) (l 1105927) (l 1105927)) (n4 (l 0x3841ae0b704c8104078028) (l 0x1ec0de06082f40fa034) (l 1105927) (l 1105927))) (n4 (n4 (l 0xb503e81c40d0065) (l 0x6082e81620a9) (l 1105927) (l 1105927)) (n4 (l 0x7882c415e028) (l 0x1f40ec06002f815c0a404e026011408203a01b80d0030004) (l 1105927) (l 1105927)) (n4 (l 0x1d80d0067031018409e020) (l 0x1d80d006701b80c405e026) (l 1105927) (l 1105927)) (n4 (l 0x72829410a028) (l 0x3f41ec0f40710348176093) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1820b405082640c0040) (l 0xfd06b83041780b503881a006c030) (l 1105927) (l 1105927)) (n4 (l 0xf107283841ae0b003e80d8068010) (l 0xe2068028013408a030) (l 1105927) (l 1105927)) (l 0x7883841bc0cd060826006a018) (l 1105927))) (n4 (n4 (n4 (l 0x7e830416a0a0) (l 0x1fa0f607883b81ae034) (l 1105927) (l 1105927)) (n4 (l 0xbc05701a0070030004) (l 0x3781820b504c01c006c018) (l 1105927) (l 1105927)) (n4 (l 0x7d01a80c805a029) (l 0xfd07082d414809d) (l 1105927) (l 1105927)) (l 0x6082dc132093)) (n4 (n4 (l 0x2d40fa06101880a4042019) (l 0x1f407c03701a80b0052004) (l 1105927) (l 1105927)) (n4 (l 0xfd078839413a034) (l 0xec03701900a402c007) (l 1105927) (l 1105927)) (n4 (l 0x1fa0e8072838816a0ad) (l 0xf607782dc1640af) (l 1105927) (l 1105927)) (l 0x1f40ec06803301900c005f02b814809c04502080e806e0340148070030004)) (n4 (n4 (l 12819202112) (l 0x4001f80f405c02c) (l 1105927) (l 1105927)) (n4 (l 0x7e8334182034) (l 0x1fa0e706682dc12c040) (l 1105927) (l 1105927)) (n4 (l 0x7102080f0052020) (l 0x6082840c0018) (l 1105927) (l 1105927)) (l 0xe80580298148028)) (n4 (n4 (l 0x7882e81620a9) (l 0x1ce0de06c035c132084) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f1074039c1ca0b7) (l 0xfd07a03c41c20d7) (l 1105927) (l 1105927)) (n4 (l 0x7882c4122028) (l 0xfd078039818206702b00dc06a029) (l 1105927) (l 1105927)) (l 0x1fa0bd05a8184060019)))) (n4 (n4 (n4 (n4 (l 0x39c1c00b704b0104068021) (l 0x5f02d015809c04c) (l 1105927) (l 1105927)) (n4 (l 0x1d00e50710310068028) (l 0xcc80e805c02c) (l 1105927) (l 1105927)) (n4 (l 0x7282b414a034) (l 0x7302700cc019) (l 1105927) (l 1105927)) (n4 (l 0x3041780a503801a40ca034) (l 0x6f837419c0cc) (l 1105927) (l 1105927))) (n4 (n4 (l 0x78837816e0ac) (l 68726456885325) (l 1105927) (l 1105927)) (n4 (l 0xe607082fc16e0a004e824410e034) (l 0x3c41d00e707282fc080029) (l 1105927) (l 1105927)) (n4 (l 0x700270082021) (l 0xc480e805c02c) (l 1105927) (l 1105927)) (n4 (l 0x66032807d03401900be04502080d4064029) (l 0x1f80e405a81c40d006102000c0052019) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e83d81e80d705b82c8152034) (l 0x3600c005c00c004) (l 1105927) (l 1105927)) (n4 (l 0x7e83941820bf) (l 0x1e20d705b81f0068018) (l 1105927) (l 1105927)) (n4 (l 0x7e83d017806d) (l 0xec068033818802e007) (l 1105927) (l 1105927)) (n4 (l 0x5b027006c035) (l 0x1fa0b5030010006c01c) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2d40fa06102f00c4052019) (l 0xec06803381880ac05301b8098030004) (l 1105927) (l 1105927)) (n4 (l 0x1d80c805701d00dc06402e0160094024004) (l 0xc6804800c004) (l 1105927) (l 1105927)) (l 0x3f41bc0b605a82a40c8041) (l 1105927))) (n4 (n4 (n4 (l 0xb704f80fa076034019c0be04602000dc05201d) (l 0xfa07001b80d4062029) (l 1105927) (l 1105927)) (n4 (l 0xd705b825c10c084) (l 0xb505481c00c8057) (l 1105927) (l 1105927)) (n4 (l 68727664689229) (l 0xec06702b80dc052013) (l 1105927) (l 1105927)) (n4 (l 0xe607200dc06a029) (l 0xe607203800d2060) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2f416e0b20548298148088) (l 0x1ec0e8073838815e0a6) (l 1105927) (l 1105927)) (n4 (l 0x5b82bc14e028) (l 92919806599220) (l 1105927) (l 1105927)) (n4 (l 0x7883041740b1) (l 68723503702052) (l 1105927) (l 1105927)) (n4 (l 0x3981bc0d706001f00ec06802000f806e029) (l 1474712) (l 1105927) (l 1105927))) (n4 (n4 (l 12617949221) (l 0x70837419c09d) (l 1105927) (l 1105927)) (n4 (l 0x3b01a00ae0520148090032007) (l 8389607469) (l 1105927) (l 1105927)) (n4 (l 0xf106f030416e0b5) (l 0x3a01ce0e506b831c16e0b5) (l 1105927) (l 1105927)) (n4 (l 0x6501e00dc06a029) (l 53332622893110) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f416c0b5038019006c01c) (l 0x1da0b403e01c00c8034) (l 1105927) (l 1105927)) (n4 (l 0xe7072831816e0a9) (l 0xf506f03601ae0c6) (l 1105927) (l 1105927)) (l 712772) (l 1105927))) (n4 (n4 (n4 (l 0xd703e019c0c204101b80d4062029) (l 0xae03701a007002e004) (l 1105927) (l 1105927)) (n4 (l 0xca06300d004101b80d4052024) (l 14161313844) (l 1105927) (l 1105927)) (n4 (l 0x16e037819809c027) (l 0x7601f00dc06a026) (l 1105927) (l 1105927)) (n4 (l 0xfd07b03c419a034) (l 0xc601a007403701800b0052024) (l 1105927) (l 1105927))) (n4 (n4 (l 34088551882790) (l 0x3f01ae09902080dc06a028) (l 1105927) (l 1105927)) (n4 (l 0xfd07883941b80bc) (l 0xfd07a03c41780ad) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f406f02dc16a0b2) (l 0xee074039c18c0a6) (l 1105927) (l 1105927)) (n4 (l 0x6102080f0060019) (l 0x70835c0ec06803380f806e029) (l 1105927) (l 1105927))) (n4 (n4 (l 0x5e82b413a034) (l 0xec068033811807e02f) (l 1105927) (l 1105927)) (n4 (l 0x73829c10e028) (l 0x1f00e006d02d013809802c) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f107383940d2057) (l 0x6801c00c005c00c004) (l 1105927) (l 1105927)) (n4 (l 0x10007a03a01a00b805801c) (l 0xf405e02c8068025) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f41bc0d706082f016a070) (l 0x1fa0bd05a8184042019) (l 1105927) (l 1105927)) (n4 (l 0x3a01ce0e505b82c815e096) (l 15436791927) (l 1105927) (l 1105927)) (l 59380608049220) (l 1105927))) (n4 (n4 (n4 (l 0xfd05a81e80ec068032017c0a4046022810406e034014806002e006) (l 0x1fa0e707283801ae0c1) (l 1105927) (l 1105927)) (n4 (l 0x1fa0e707283801ae040) (l 0xa104c81c40c201c) (l 1105927) (l 1105927)) (n4 (l 0xf10738380182028) (l 0xbe05e02c0140040) (l 1105927) (l 1105927)) (l 0x7d03781820b7)) (n4 (n4 (l 0xbe05b82c814c096) (l 0xf605f02dc16a096) (l 1105927) (l 1105927)) (n4 (l 0x7e83b81ce0de) (l 0xfd078839c182069) (l 1105927) (l 1105927)) (n4 (l 0x7182f0148034) (l 90718635196456) (l 1105927) (l 1105927)) (l 0x7202600c8035)) (n4 (n4 (l 0x3c41c00d705b81f00c0034) (l 0xfd078835c06c035) (l 1105927) (l 1105927)) (n4 (l 0x3c41ce0e503e810406a028) (l 0x7d03c41ce0be) (l 1105927) (l 1105927)) (n4 (l 0xc4816809c04c) (l 0x1e20e8072838816a0ad) (l 1105927) (l 1105927)) (l 0x22a06401a00b004a004)) (n4 (n4 (l 0x18c03880e8062029) (l 0x6082c415a028) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f1073835c0ec06102080dc062029) (l 0x1c20de06d834018209d) (l 1105927) (l 1105927)) (n4 (l 0x7e83841ba0ce) (l 12819341489) (l 1105927) (l 1105927)) (l 1105927))))) (n4 (n4 (n4 (n4 (n4 (l 0x7302f81780b00330100038010) (l 0x3380e806e0350160058024004) (l 1105927) (l 1105927)) (n4 (l 0x7b03c01bc0d006002f816e0ae056028013a091046021810a034) (l 0xec06e034019c0ca026) (l 1105927) (l 1105927)) (n4 (l 0xd703e00d8068028) (l 0x7602f815c0a404f01b006000c004) (l 1105927) (l 1105927)) (n4 (l 0xe607202600d2018) (l 85768416796697) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1800be05a027004800c004) (l 0x3f41e80f107603941800b605481a40ae035) (l 1105927) (l 1105927)) (n4 (l 51682885550135) (l 0x3b80e206803281840a203f01b80c0052019) (l 1105927) (l 1105927)) (n4 (l 0x5a82a40bc05701b005c00c004) (l 0x3f41bc06002000d8068018) (l 1105927) (l 1105927)) (n4 (l 0x1d00e707282dc16a0ad) (l 95118829191208) (l 1105927) (l 1105927))) (n4 (n4 (l 0xfd07d03d01e00e607003781ae09803e01c40d006102080c005201d) (l 0x7d033810406e0350140080024004) (l 1105927) (l 1105927)) (n4 (l 0x5b829812c034) (l 0x6802000fc06e03501800b4052004) (l 1105927) (l 1105927)) (n4 (l 0xc8804800c004) (l 16577429685) (l 1105927) (l 1105927)) (n4 (l 30239858483222) (l 0x6082f416a0ae) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7a0290126034) (l 0x1fa0f107082a0130034) (l 1105927) (l 1105927)) (n4 (l 0x3d01ac0bc05a82900ac036) (l 0x6502080d406402d) (l 1105927) (l 1105927)) (l 0x1680a104c8180080034) (l 1105927))) (n4 (n4 (n4 (l 0x7e03b41c808d) (l 0x5b02600c005f02d015c0a404c) (l 1105927) (l 1105927)) (n4 (l 0x1e00e70728304068028) (l 0x3f41e80f107603a01c00b40548190082034) (l 1105927) (l 1105927)) (n4 (l 0x3f41bc0b705a02600c0041) (l 0x1f807c03200d8068018) (l 1105927) (l 1105927)) (n4 (l 0xfd07b03c41c20cf) (l 0x8d01ec036012) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1ec0de06c035c1a4087) (l 0x19c0ac03701a80c0052018) (l 1105927) (l 1105927)) (n4 (l 0x18502080fc06e02c) (l 0x35c16c07c038010006c034) (l 1105927) (l 1105927)) (n4 (l 0x9f010007e036) (l 8389435469) (l 1105927) (l 1105927)) (n4 (l 0xfc07201c40d006101b80c4052019) (l 0xd704d0264126034) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6082d41520a0) (l 0xd806b831816e093) (l 1105927) (l 1105927)) (n4 (l 0xfd078830417e0b5) (l 27447730182) (l 1105927) (l 1105927)) (n4 (l 0x6d835c18c096) (l 3318111) (l 1105927) (l 1105927)) (n4 (l 14966595681) (l 0x7d03c417c066) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7601f00dc032013) (l 0xe10608274068028) (l 1105927) (l 1105927)) (n4 (l 0xfa070835c1820b7) (l 0x7d02080dc06a024) (l 1105927) (l 1105927)) (l 0x78839c1ca0d705f02c00c2036) (l 1105927))) (n4 (n4 (n4 (l 0xc281980c8063) (l 0x7e839c17c0af) (l 1105927) (l 1105927)) (n4 (l 0x1f007a03a01a00b805801c) (l 0x3d01ce0e206902dc15c0ac) (l 1105927) (l 1105927)) (n4 (l 88521223381088) (l 0xc105f82a4142034) (l 1105927) (l 1105927)) (n4 (l 0xcc016809c04c) (l 0x7e8304152099) (l 1105927) (l 1105927))) (n4 (n4 (l 97318390079528) (l 83569393803297) (l 1105927) (l 1105927)) (n4 (l 0x6082dc14c096) (l 0x3d81cc0de05b01f40e206102080d0052021) (l 1105927) (l 1105927)) (n4 (l 0x7603081680ae04e022810407c03701a00a4030016) (l 0xe80580298110028) (l 1105927) (l 1105927)) (n4 (l 0x6082f01520a0) (l 0x3f01d00d805c02c) (l 1105927) (l 1105927))) (n4 (n4 (l 85768417058849) (l 0xe206c0340140082029) (l 1105927) (l 1105927)) (n4 (l 0xfd06082600c0034) (l 12080873497) (l 1105927) (l 1105927)) (n4 (l 95118829854772) (l 0x2800ec07003381900ae04001a00a4030013) (l 1105927) (l 1105927)) (n4 (l 0x6b82dc14c093) (l 0xfd07a038417809d) (l 1105927) (l 1105927))) (n4 (n4 (l 3219749) (l 0xac01800b804800c004) (l 1105927) (l 1105927)) (n4 (l 0xe601f00dc06a029) (l 0x1ba0d706082d40f8070) (l 1105927) (l 1105927)) (l 0xd006701b80c0052008) (l 1105927))) (n4 (n4 (n4 (l 0x7e837816a071030010406c029) (l 0x6d83601ae0c6) (l 1105927) (l 1105927)) (n4 (l 0xf405e02d415c0a9) (l 0x7282b414a028) (l 1105927) (l 1105927)) (n4 (l 0xde06b82f80ec06803380f806e029) (l 0x1fa0f407883a01ce0b7) (l 1105927) (l 1105927)) (l 0x19c07402c014809c024004)) (n4 (n4 (l 0xb404e02600e805c02c) (l 0x16a09c04b010006c01c) (l 1105927) (l 1105927)) (n4 (l 0x5e02a410a034) (l 0x3f41bc07603401800be04f02000dc068029) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41d00e6072030016a0a90348184082018) (l 0x1e80f1073839419a0c4) (l 1105927) (l 1105927)) (l 0x6640ec068032015c0a40340148064024004)) (n4 (n4 (l 0x7282dc10a034) (l 0x78839c1bc0be) (l 1105927) (l 1105927)) (n4 (l 0x1ae0c105a81f40e006803281840800300148084038019) (l 0x1fa0f6078039817c0ae) (l 1105927) (l 1105927)) (n4 (l 0x5702900dc06a007) (l 0xfd07b03d01c40de06d835c180034) (l 1105927) (l 1105927)) (l 0xcc01980c8063)) (n4 (n4 (l 34088551882774) (l 0x6701f00dc06a029) (l 1105927) (l 1105927)) (n4 (l 68727060865084) (l 0xc105e82d40f801c) (l 1105927) (l 1105927)) (n4 (l 0x6082dc16a087) (l 0xf107382bc152088) (l 1105927) (l 1105927)) (l 0xf107703a01a00ad)))) (n4 (n4 (n4 (n4 (l 0x1fa0f606f01d80e006802f81680ae05202600d806a018) (l 15973728446) (l 1105927) (l 1105927)) (n4 (l 0x7e83701780b5) (l 0x7302f416e0a004e8264122034) (l 1105927) (l 1105927)) (n4 (l 0x6102f815c082019) (l 0x6982f816e0a6) (l 1105927) (l 1105927)) (n4 (l 0x1fa0b605a818006c01c) (l 0x1e80f1076039c1ca0a4) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6082a413a099) (l 0xe8073839416e0af) (l 1105927) (l 1105927)) (n4 (l 79169199546393) (l 0x11c08203a01b80d005801c00c0058024004) (l 1105927) (l 1105927)) (n4 (l 0x6d83601ae096) (l 12282388532) (l 1105927) (l 1105927)) (n4 (l 0x1fa0e8072838815a0a4) (l 0x3f41e00e406e02f014009d) (l 1105927) (l 1105927))) (n4 (n4 (l 3252501) (l 0x3e81800be057026810406e034) (l 1105927) (l 1105927)) (n4 (l 0xf1074034017e0bd) (l 0xfd07883780cc036) (l 1105927) (l 1105927)) (n4 (l 27179294726) (l 0x3200f006a03201600a0024006) (l 1105927) (l 1105927)) (n4 (l 95668518756404) (l 0x1fa0d706082f00c203f) (l 1105927) (l 1105927))) (n4 (n4 (l 3252517) (l 0x680328188052005) (l 1105927) (l 1105927)) (n4 (l 0xf1074039c1ae0cc) (l 0x3d01e20e606f035c17c0b205681f40f4068032010006e029) (l 1105927) (l 1105927)) (l 0xf107281f4068028) (l 1105927))) (n4 (n4 (n4 (l 0x6082f4176034) (l 0x7883a41ce028) (l 1105927) (l 1105927)) (n4 (l 0x5f02dc14c096) (l 0x7602b80f806e013) (l 1105927) (l 1105927)) (n4 (l 0x3d81e20e206b83000f8034) (l 0x5b829c10e028) (l 1105927) (l 1105927)) (n4 (l 0x3f01e20ee07403901a00cc) (l 0xf1060828006c01c) (l 1105927) (l 1105927))) (n4 (n4 (l 0x19403e8104078020) (l 16577429556) (l 1105927) (l 1105927)) (n4 (l 0x19402080e8062029) (l 0x7e82f413a034) (l 1105927) (l 1105927)) (n4 (l 0x3f01c00b505481900c0052) (l 0x4001f80f4058027) (l 1105927) (l 1105927)) (n4 (l 0xfd078839416a09d) (l 0x3e81c00c806102080fc06e02c) (l 1105927) (l 1105927))) (n4 (n4 (l 16040190086) (l 0x700260082021) (l 1105927) (l 1105927)) (n4 (l 0x7e03c01d00e50620290110085) (l 0xe706082dc164028) (l 1105927) (l 1105927)) (n4 (l 0x7883841ae0b605801f406c010) (l 8389165116) (l 1105927) (l 1105927)) (n4 (l 0xc105e02cc158034) (l 0xfd072835c19e0c1) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1f40f607883b01a00af) (l 0x3b015c0a404601b006000c004) (l 1105927) (l 1105927)) (n4 (l 0xf106082dc0c2034) (l 0x78839c1ca087) (l 1105927) (l 1105927)) (l 0x1ec0b7054827412c034) (l 1105927))) (n4 (n4 (n4 (l 0x7e83c41ae0cf) (l 0x7803981b60d7) (l 1105927) (l 1105927)) (n4 (l 0xfd06f02dc16a070) (l 0x7e83c41ca0bc) (l 1105927) (l 1105927)) (n4 (l 0xec07403941880a4) (l 0xec06701b80c802c007) (l 1105927) (l 1105927)) (n4 (l 0x680338194088024) (l 0xfd07d038416a09d) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7282d4152093) (l 8389009453) (l 1105927) (l 1105927)) (n4 (l 0xfd07383781b40cc) (l 0x7e83d81dc0de) (l 1105927) (l 1105927)) (n4 (l 15301681193) (l 0x60828413a060) (l 1105927) (l 1105927)) (n4 (l 0xc105f8294068028) (l 8389091357) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3e81c00da06401e00e805c02c) (l 0xca049822807c03b017c0b4057029010406e0340140070030004) (l 1105927) (l 1105927)) (n4 (l 0xd006501a80c0052026) (l 0x6082fc16e0ac) (l 1105927) (l 1105927)) (n4 (l 0x700270120021) (l 0x7883a41ca028) (l 1105927) (l 1105927)) (n4 (l 0x7d030813408a01d) (l 0x5b82c8158096) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3e81d80d0065030815809804001f80dc06803001600a4030004) (l 0xcc815c06e035) (l 1105927) (l 1105927)) (n4 (l 68724644683836) (l 0x3f01880b605a82a40c8036) (l 1105927) (l 1105927)) (l 0x1f80c405b02d00fa07603401800be04c022810406c028) (l 1105927))) (n4 (n4 (n4 (l 0x7d03881b00d005002000d005201c) (l 0x6801c00c004800c004) (l 1105927) (l 1105927)) (n4 (l 1245237) (l 0xf103e81c00d0064030810407e03a01b80c005c029) (l 1105927) (l 1105927)) (n4 (l 8389091381) (l 0x1f80e406001c40c204001a00b8058019) (l 1105927) (l 1105927)) (l 16577232948)) (n4 (n4 (l 0xfa077037816e0ac) (l 0x7e830416a0a9) (l 1105927) (l 1105927)) (n4 (l 0xfd07a038415c09d) (l 0x32010407e03701a00b004a004) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41ce0be) (l 1278104) (l 1105927) (l 1105927)) (l 0xe806e02c014809c024004)) (n4 (n4 (l 0x1c20de06e0360182099) (l 0x3c41cc0b703e81b80d004001e00d404c01c) (l 1105927) (l 1105927)) (n4 (l 0x6f02dc1640ac) (l 0x1ec0f1073835c0f8034) (l 1105927) (l 1105927)) (n4 (l 0x1ec0e105f02b8158056) (l 3318049) (l 1105927) (l 1105927)) (l 0x6f03601ae096034019c06e029)) (n4 (n4 (l 0xf1072834015a028) (l 0xee074039c1660a6) (l 1105927) (l 1105927)) (n4 (l 0x7282dc16a085) (l 0xfd07d03d01e00e406002fc16c0ae) (l 1105927) (l 1105927)) (n4 (l 0x1dc0de06c035c19e0c6) (l 0x3f41e00e6072835c182034) (l 1105927) (l 1105927)) (l 0x3841ae0ce066826408001c)))) (n4 (n4 (n4 (n4 (l 0xe1050826408001c) (l 0xd806b82dc132088) (l 1105927) (l 1105927)) (n4 (l 0x1d807c03701600a402c004) (l 0xf1074039c1820b7) (l 1105927) (l 1105927)) (n4 (l 14026547232) (l 0x728294068028) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f007303841ae0ce) (l 51682885419061) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f41e00e6072835c080034) (l 0x6082f415c034) (l 1105927) (l 1105927)) (n4 (l 0x7103601a009e030) (l 0xfd078837816e0b5) (l 1105927) (l 1105927)) (n4 (l 68726725025851) (l 0x7d03801a00c803c01b80d0058029) (l 1105927) (l 1105927)) (n4 (l 0x7d03881940c4044) (l 0xf103e01900ac040) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f01c80c105e02d40e206101b00c4052019) (l 12013690932) (l 1105927) (l 1105927)) (n4 (l 0x1e20c105f02f014e086) (l 0x7282f016a0a9) (l 1105927) (l 1105927)) (n4 (l 0x7e83841ae0be) (l 0x1d80dc06803380f806e029) (l 1105927) (l 1105927)) (n4 (l 0x7a82f816e0a6) (l 0x4980ec06302f815c08e04101b80c8050006) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3f01e20ee07403901600ac) (l 0xc4804800c004) (l 1105927) (l 1105927)) (n4 (l 0xe6057029c10c029) (l 0xf405e02c8148034) (l 1105927) (l 1105927)) (l 0xfd078837816e034) (l 1105927))) (n4 (n4 (n4 (l 0x7a02f0164034) (l 0x7b03a017a0b70590298148028) (l 1105927) (l 1105927)) (n4 (l 0x7d03b81ce0be) (l 0xe206702080dc052024) (l 1105927) (l 1105927)) (n4 (l 0xee074039c1c40c6) (l 0x1fa0de03b01980c005702000dc068013) (l 1105927) (l 1105927)) (n4 (l 12818317366) (l 0xfd05e02d40e206101880a4042019) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1d00e707282dc16a093) (l 0x1c20d7060826410a034) (l 1105927) (l 1105927)) (n4 (l 0x7602f81680ae04c01b00d4030006) (l 0x6600fa070032013809802c) (l 1105927) (l 1105927)) (n4 (l 0x6803380dc06202f) (l 0xca816809c04c) (l 1105927) (l 1105927)) (n4 (l 1613906) (l 0x6c01800b804800c004) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7602b00f806e035) (l 0x19402080f406a02e) (l 1105927) (l 1105927)) (n4 (l 0xb00530290110028) (l 0x3c41cc0b70330100038018) (l 1105927) (l 1105927)) (n4 (l 0x5b0270130036) (l 0xf107303841bc0d704c80dc052010) (l 1105927) (l 1105927)) (n4 (l 0x7d038810403a011) (l 0x1d00b00530290110028) (l 1105927) (l 1105927))) (n4 (n4 (l 0xfd07b0390182034) (l 0xfd07283781ae0c1) (l 1105927) (l 1105927)) (n4 (l 0x9280e805c02c) (l 0x31803a01b80b0052027) (l 1105927) (l 1105927)) (l 0xe503e81c00c204101f80dc060019) (l 1105927))) (n4 (n4 (n4 (l 64877494984726) (l 0x1820b504c81f40d006002d80d8052026) (l 1105927) (l 1105927)) (n4 (l 0xe106b833c182099) (l 57177356419077) (l 1105927) (l 1105927)) (n4 (l 0x7883800f805602080d806a030) (l 0xe106c035c12c093) (l 1105927) (l 1105927)) (n4 (l 0xfd07883841ba0d7) (l 0x18c030817c0ae04c) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf6078839c1bc07c) (l 95119098552372) (l 1105927) (l 1105927)) (n4 (l 68725986926624) (l 0xfa06102f8104078020) (l 1105927) (l 1105927)) (n4 (l 0xfa061026811408203f) (l 68723033874468) (l 1105927) (l 1105927)) (n4 (l 0x7d03881a00ca024) (l 0xfd07883941ae040) (l 1105927) (l 1105927))) (n4 (n4 (l 0x78839c1c20db) (l 0x77038c1bc0be) (l 1105927) (l 1105927)) (n4 (l 0x7e82dc16a05f) (l 0x6640ec068031015c0a404502000dc052006) (l 1105927) (l 1105927)) (n4 (l 0x1fa0de06002d816a0b3) (l 0xe80530290110028) (l 1105927) (l 1105927)) (n4 (l 0x7d03d01c00c805201d00cc05c02c) (l 0x1d00e7071031816e0a6) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7202d0138064) (l 0x1820be05e02c013a091) (l 1105927) (l 1105927)) (n4 (l 0xb404e026004800c004) (l 0x7d03781ae06803380dc052016) (l 1105927) (l 1105927)) (l 0x7382bc14e028) (l 1105927))) (n4 (n4 (n4 (l 0x7882c415a028) (l 0x7083681a2091) (l 1105927) (l 1105927)) (n4 (l 0xc880e805c02c) (l 0x7a02f0126034) (l 1105927) (l 1105927)) (n4 (l 0x6082dc1640a6) (l 0xde06c035c1a4096) (l 1105927) (l 1105927)) (l 0xd0067032015c06802900e0060024004)) (n4 (n4 (l 0xec06e034019c0ca046) (l 0x3c41bc0c104c00d8068018) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f1072838416a0a9) (l 0x6e82e8136092) (l 1105927) (l 1105927)) (n4 (l 0xd806b8280132093) (l 0x7883841ae0c005b01f006c034) (l 1105927) (l 1105927)) (l 0x1e20de06b82f80f807603400f806e029)) (n4 (n4 (l 0x7b03701a00ce026) (l 0xf607803981bc0db) (l 1105927) (l 1105927)) (n4 (l 0x7883841bc0cd060826006c034) (l 0x6082dc16a096) (l 1105927) (l 1105927)) (n4 (l 0xa104e82640c0040) (l 0x19803881840b4051) (l 1105927) (l 1105927)) (l 0x1ec0c105e82dc16a0a9)) (n4 (n4 (l 0xf107703a019a0b0) (l 0x1c40dc06802080d406402d) (l 1105927) (l 1105927)) (n4 (l 0x7882e8162028) (l 0xcc01c40d006102d013808a030) (l 1105927) (l 1105927)) (n4 (l 57177826205701) (l 79171347292193) (l 1105927) (l 1105927)) (l 0x7d0388194082035)))) (n4 (n4 (n4 (n4 (l 0xe705d02b01520a7) (l 12819292332) (l 1105927) (l 1105927)) (n4 (l 0x78838419e0be) (l 0x7e83c41ca0dc) (l 1105927) (l 1105927)) (n4 (l 0x72829410a034) (l 0x99049022410c028) (l 1105927) (l 1105927)) (n4 (l 0x7202740f806102f815c08a04101b80a0030004) (l 0x7602b80dc04c013) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf405d829013a034) (l 0xc104c8258110060) (l 1105927) (l 1105927)) (n4 (l 0x7402e016004800c004) (l 0xf607883980fa07a037019408003f01b00c0058029) (l 1105927) (l 1105927)) (n4 (l 0x9001c40800310178084038018) (l 15235055668) (l 1105927) (l 1105927)) (n4 (l 0x4981e207d034010007e03601a80c005201c) (l 0x24806d03200d004a004) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6e033819406e029) (l 3285285) (l 1105927) (l 1105927)) (n4 (l 0x6102080f8060019) (l 0x5f02b813408a02000c805c024004) (l 1105927) (l 1105927)) (n4 (l 51682885427225) (l 0xf1074039c1a00b0) (l 1105927) (l 1105927)) (n4 (l 0xe106b831816e099) (l 0x1f80b604e010407a036) (l 1105927) (l 1105927))) (n4 (n4 (l 0x78839c1ca0a6) (l 0x7d03d01c406a02d) (l 1105927) (l 1105927)) (n4 (l 30240126844950) (l 0xe106b82dc132034) (l 1105927) (l 1105927)) (l 47282556952585) (l 1105927))) (n4 (n4 (n4 (l 0xd806b834819e0c6) (l 0xec05601f00dc06a018) (l 1105927) (l 1105927)) (n4 (l 0x78839c1bc0a9) (l 0x2dc0fa06102080d0050020) (l 1105927) (l 1105927)) (n4 (l 0x1fa0fa07a037017e0ae) (l 8389271629) (l 1105927) (l 1105927)) (n4 (l 0x1ec0f107703b01d00e7071034016c0a8) (l 0xfd078830416a0a9) (l 1105927) (l 1105927))) (n4 (n4 (l 13825794191) (l 0x7382dc14e028) (l 1105927) (l 1105927)) (n4 (l 0x3c41cc0b703e81a00c804001d00d406202e01600a4038012) (l 0x13e092019008203601a0094040004) (l 1105927) (l 1105927)) (n4 (l 0x7e8304164034) (l 0x7d0308104078020) (l 1105927) (l 1105927)) (n4 (l 26642653190) (l 0xfd073837019a0b704e826412c0710308104078029) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3e81c40d806801d00c005c02c) (l 0xfd0788394130034) (l 1105927) (l 1105927)) (n4 (l 88520954478620) (l 0x7e02d4152098030817c0ae041) (l 1105927) (l 1105927)) (n4 (l 0x3d81e20df06b82fc0c2040) (l 0x1e20e706b81f00ec06102080dc062029) (l 1105927) (l 1105927)) (n4 (l 0x1fa0db06b830016c09d) (l 3350821) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1e20e106b810006c034) (l 0x3f41d00e505a82a4148088) (l 1105927) (l 1105927)) (n4 (l 56631627014151) (l 0xfa03e01b80d4058029) (l 1105927) (l 1105927)) (l 0x5b026006c035) (l 1105927))) (n4 (n4 (n4 (l 0x7d03601a00ca024) (l 0x19403e01ec0b403a) (l 1105927) (l 1105927)) (n4 (l 0x1c00d706082640f8034) (l 0x19901b80a4040019) (l 1105927) (l 1105927)) (n4 (l 0x3101820b505482600e0064) (l 0x1e20be05001f40cc040) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f107282d4152057) (l 0x7e82f415c09d) (l 1105927) (l 1105927))) (n4 (n4 (l 0x3d81d00e7071031816e087) (l 34088551759894) (l 1105927) (l 1105927)) (n4 (l 0x6082f413a034) (l 0x7102080f0032011) (l 1105927) (l 1105927)) (n4 (l 0x3f01820b505482600f8064) (l 0x2d807d038019007802c) (l 1105927) (l 1105927)) (n4 (l 62128917061649) (l 0x6b826412e084) (l 1105927) (l 1105927))) (n4 (n4 (l 0x57029011806e019) (l 85772108046369) (l 1105927) (l 1105927)) (n4 (l 0xf107383941ae0cf) (l 0x7d039c1bc0be) (l 1105927) (l 1105927)) (n4 (l 16846012620) (l 0xd705b821c068028) (l 1105927) (l 1105927)) (n4 (l 3350847) (l 0x3781ae07d038818408203701a00a4042018) (l 1105927) (l 1105927))) (n4 (n4 (l 0x71034017c09e030) (l 0xde06c035c18c0b3) (l 1105927) (l 1105927)) (n4 (l 0x124034019008e034014809800e004) (l 0xc600e805c02c) (l 1105927) (l 1105927)) (l 0x6701b80c0052008) (l 1105927))) (n4 (n4 (n4 (l 0xf107703a01ca0df06b8338160061) (l 0xe705b82d4152096) (l 1105927) (l 1105927)) (n4 (l 0x6f01900c004001b00d0038018) (l 0xe707281f4068028) (l 1105927) (l 1105927)) (n4 (l 0x7b03780fa07102080d4060029) (l 0x5f02dc164096) (l 1105927) (l 1105927)) (l 0xfa07703781ae0be)) (n4 (n4 (l 0x7883841b40d1) (l 0x70828413a010) (l 1105927) (l 1105927)) (n4 (l 0x1b80bc0500274122085) (l 68726725025845) (l 1105927) (l 1105927)) (n4 (l 0xe807281f4082035) (l 0xec068033818807e02f) (l 1105927) (l 1105927)) (l 0x5e82b813a034)) (n4 (n4 (l 0xc105a82a4130060) (l 0xf106f02dc0f8034) (l 1105927) (l 1105927)) (n4 (l 0x78838417e09802000d806a01c) (l 0x39c1c80e006b02dc1640a004e826412e034) (l 1105927) (l 1105927)) (n4 (l 0x1f80e406002d40e206803080c0052019) (l 0x7e83781ae0be) (l 1105927) (l 1105927)) (l 0xca00e805c02c)) (n4 (n4 (l 6308945942) (l 0xe705b82a412c034) (l 1105927) (l 1105927)) (n4 (l 0x4101f00a4040011) (l 0xfd05e82d4080019) (l 1105927) (l 1105927)) (n4 (l 68176096788534) (l 0x4101b80bc040016) (l 1105927) (l 1105927)) (l 1105927))))) (n4 (n4 (n4 (n4 (n4 (l 0x6082d4152021) (l 68723033915437) (l 1105927) (l 1105927)) (n4 (l 0xf00600240062029) (l 0xf607883b81820b1) (l 1105927) (l 1105927)) (n4 (l 0xe603280dc06a029) (l 15973703895) (l 1105927) (l 1105927)) (n4 (l 0x7e83941820ad) (l 68727060865076) (l 1105927) (l 1105927))) (n4 (n4 (l 68727664549933) (l 0x7201f40e2034) (l 1105927) (l 1105927)) (n4 (l 0x70828413a040) (l 0xd004701800a4010007) (l 1105927) (l 1105927)) (n4 (l 0x7e830417a034) (l 0xf1073835c182028) (l 1105927) (l 1105927)) (n4 (l 0xe603e81e80dc06502080fc06c02c) (l 83569192656951) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf607383781820ac) (l 0x1f40ae04d02080dc042016) (l 1105927) (l 1105927)) (n4 (l 8389140539) (l 0x1fa0e8072838815a028) (l 1105927) (l 1105927)) (n4 (l 745540) (l 0x3d817c0bd05b82a413a034) (l 1105927) (l 1105927)) (n4 (l 68723839180832) (l 0xf105f01f00ac03701a80c0052018) (l 1105927) (l 1105927))) (n4 (n4 (l 0xfd06b82dc068028) (l 0xfc05a01840be0570228104050004) (l 1105927) (l 1105927)) (n4 (l 8389287996) (l 0x1e20e106b01f00c8056) (l 1105927) (l 1105927)) (l 0x3c417c07c01f00dc06a029) (l 1105927))) (n4 (n4 (n4 (l 0xf106b82f80f8034) (l 0x7601b80c805e00f) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f007303781ae0ce) (l 0xfd078837c1ae0ce05e0184082021) (l 1105927) (l 1105927)) (n4 (l 0x77839c1740ac) (l 0xf103e015806c01c) (l 1105927) (l 1105927)) (n4 (l 0x70835c0f803f) (l 0x1e80f1076039c1ca0c4) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1cc0e106b830013207d03880d806a029) (l 0x7e03d01e00e807283881980c4) (l 1105927) (l 1105927)) (n4 (l 0xfd07a03801be09c02080d0060020) (l 0x19902b806402e004) (l 1105927) (l 1105927)) (n4 (l 0x708284132010) (l 5839044630) (l 1105927) (l 1105927)) (n4 (l 0xf107082f80ac02d) (l 0x1f40e204101b80a4040019) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1d80d005702900a4048007) (l 0xb6057029c10c029) (l 1105927) (l 1105927)) (n4 (l 0xf1072831016a0a9) (l 0x1b00d7050026410c084) (l 1105927) (l 1105927)) (n4 (l 0x1f80b605a01f40c005f02b813408a041) (l 0x6501e00d4064029) (l 1105927) (l 1105927)) (n4 (l 1277977) (l 0xf1074039c16e040) (l 1105927) (l 1105927))) (n4 (n4 (l 0x5f82dc14e097) (l 0x7803980e0066) (l 1105927) (l 1105927)) (n4 (l 0xc105f02f01600a0) (l 0xe00600284138090) (l 1105927) (l 1105927)) (l 56630151012359) (l 1105927))) (n4 (n4 (n4 (l 7449468943) (l 16174948497) (l 1105927) (l 1105927)) (n4 (l 3342661) (l 0x7e03900f8064) (l 1105927) (l 1105927)) (n4 (l 13758931085) (l 92919001325701) (l 1105927) (l 1105927)) (n4 (l 0x7203580c8056) (l 35738356244535) (l 1105927) (l 1105927))) (n4 (n4 (l 1204243) (l 3227975) (l 1105927) (l 1105927)) (n4 (l 0xa00300088038018008) (l 811091) (l 1105927) (l 1105927)) (n4 (l 0xec06e034019c0c4026) (l 32988906012708) (l 1105927) (l 1105927)) (n4 (l 16577650871) (l 14832771277) (l 1105927) (l 1105927))) (n4 (n4 (l 6778560517) (l 68723570745373) (l 1105927) (l 1105927)) (n4 (l 0x21804c016007001a004) (l 237593) (l 1105927) (l 1105927)) (n4 (l 0x72033018a084) (l 0x7203800c8060) (l 1105927) (l 1105927)) (n4 (l 0xe805802a414c088) (l 0x6082f416a0ad) (l 1105927) (l 1105927))) (n4 (n4 (l 3178761) (l 12483674284) (l 1105927) (l 1105927)) (n4 (l 237587) (l 17593863946248) (l 1105927) (l 1105927)) (l 16980549813) (l 1105927))) (n4 (n4 (n4 (l 3309933) (l 0x7a02f016a0b2) (l 1105927) (l 1105927)) (n4 (l 98966247473176) (l 4765048839) (l 1105927) (l 1105927)) (n4 (l 14966989007) (l 22541666164741) (l 1105927) (l 1105927)) (l 0x4f00f803d01d00d005801c)) (n4 (n4 (l 0x7202700c801c) (l 3244363) (l 1105927) (l 1105927)) (n4 (l 0x7e03800f8060) (l 47830433718291) (l 1105927) (l 1105927)) (n4 (l 1122313) (l 0xd80680318188088) (l 1105927) (l 1105927)) (l 0x6682b413a08d)) (n4 (n4 (l 8255135803) (l 1286173) (l 1105927) (l 1105927)) (n4 (l 0x5b82bc14e087) (l 16040730831) (l 1105927) (l 1105927)) (n4 (l 1466419) (l 15906218125) (l 1105927) (l 1105927)) (l 10134560903)) (n4 (n4 (l 3309863) (l 62129454227497) (l 1105927) (l 1105927)) (n4 (l 0x1ec0ee074039c18c0a6) (l 62126769446929) (l 1105927) (l 1105927)) (n4 (l 53330676293649) (l 0x2d8070036819009802c) (l 1105927) (l 1105927)) (l 0x4101f00f0060020)))) (n4 (n4 (n4 (n4 (l 3557007379) (l 12953575599) (l 1105927) (l 1105927)) (n4 (l 62129722499121) (l 85771570872336) (l 1105927) (l 1105927)) (n4 (l 3309875) (l 68726792429645) (l 1105927) (l 1105927)) (n4 (l 0x6d02e8136092) (l 0x5e82d415a09d) (l 1105927) (l 1105927))) (n4 (n4 (l 53330676293657) (l 1007699) (l 1105927) (l 1105927)) (n4 (l 15101206733) (l 62126769446959) (l 1105927) (l 1105927)) (n4 (l 3342687) (l 35737416622121) (l 1105927) (l 1105927)) (n4 (l 0x1e80ec07403941c40a4) (l 417811) (l 1105927) (l 1105927))) (n4 (n4 (l 15436906723) (l 6375989263) (l 1105927) (l 1105927)) (n4 (l 565253) (l 0x7202d80c8036) (l 1105927) (l 1105927)) (n4 (l 0x7e837419a09d) (l 0x6002d0080034) (l 1105927) (l 1105927)) (n4 (l 0xd8050026412c088) (l 14027432077) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6b826412e087) (l 0x4f00f804001e80e805801c) (l 1105927) (l 1105927)) (n4 (l 1695949) (l 0xe605702a014e086) (l 1105927) (l 1105927)) (l 1974385) (l 1105927))) (n4 (n4 (n4 (l 97318121824421) (l 0x6801800a404c024) (l 1105927) (l 1105927)) (n4 (l 0x680148098048008) (l 0x13e02000fc07402e) (l 1105927) (l 1105927)) (n4 (l 11074084997) (l 30239321546759) (l 1105927) (l 1105927)) (n4 (l 0x7002600c0018) (l 15906513101) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7883a41ce0e5) (l 0x1ec0ee074039c1c40c6) (l 1105927) (l 1105927)) (n4 (l 0xe106f03701b00d0) (l 0x73835c18e087) (l 1105927) (l 1105927)) (n4 (l 12819226791) (l 16175145129) (l 1105927) (l 1105927)) (n4 (l 0xa0030010004401c00c) (l 0xfa07b03b81bc0be) (l 1105927) (l 1105927))) (n4 (n4 (l 22541129293831) (l 5839151123) (l 1105927) (l 1105927)) (n4 (l 88520954929289) (l 434205) (l 1105927) (l 1105927)) (n4 (l 3195259) (l 3260743) (l 1105927) (l 1105927)) (n4 (l 0x24803401600a004a004) (l 0x7202d00c8034) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7002d00c0034) (l 15101206735) (l 1105927) (l 1105927)) (n4 (l 0x1ec0de06c035c1a40c6) (l 4094074917) (l 1105927) (l 1105927)) (l 0x1f80c005e82d015809c) (l 1105927))) (n4 (n4 (n4 (l 0x6d03581a6092) (l 1499191) (l 1105927) (l 1105927)) (n4 (l 0xdc05e027413408c) (l 0x1e80ec07403941c40c4) (l 1105927) (l 1105927)) (n4 (l 974903) (l 3178765) (l 1105927) (l 1105927)) (n4 (l 0xfd07d03d01d80dc) (l 99517413531813) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6b02600ac018) (l 16040714439) (l 1105927) (l 1105927)) (n4 (l 56628540153895) (l 1884262) (l 1105927) (l 1105927)) (n4 (l 14564384921) (l 0x10e02700b802000f) (l 1105927) (l 1105927)) (n4 (l 3195205) (l 0x6082f81780b0) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e82f415a09d) (l 10403111059) (l 1105927) (l 1105927)) (n4 (l 14430134419) (l 3162439) (l 1105927) (l 1105927)) (n4 (l 12953575607) (l 14027432081) (l 1105927) (l 1105927)) (n4 (l 16040714415) (l 8389615707) (l 1105927) (l 1105927))) (n4 (n4 (l 16040845503) (l 0x7202600c8018) (l 1105927) (l 1105927)) (n4 (l 35736342700049) (l 1384489) (l 1105927) (l 1105927)) (l 3187075) (l 1105927))) (n4 (n4 (n4 (l 11342520455) (l 15906250925) (l 1105927) (l 1105927)) (n4 (l 62128917192721) (l 0x7883bc1ce0af) (l 1105927) (l 1105927)) (n4 (l 0x7882c415a0a9) (l 0x7e02400f8010) (l 1105927) (l 1105927)) (l 8389615675)) (n4 (n4 (l 0x7a02d41640a4) (l 3293449) (l 1105927) (l 1105927)) (n4 (l 2056315) (l 0x2a0070030014409c04c) (l 1105927) (l 1105927)) (n4 (l 0x6801800a404c008) (l 0x21002800c0040012004) (l 1105927) (l 1105927)) (l 35738222026805)) (n4 (n4 (l 14832738501) (l 0xe106f03701b00a0) (l 1105927) (l 1105927)) (n4 (l 1728691) (l 59930162520133) (l 1105927) (l 1105927)) (n4 (l 6913040483) (l 12819325111) (l 1105927) (l 1105927)) (l 8255168603)) (n4 (n4 (l 98966515908636) (l 0x24c06601b00b804e006) (l 1105927) (l 1105927)) (n4 (l 745555) (l 92918464454789) (l 1105927) (l 1105927)) (n4 (l 3285391) (l 4630585349) (l 1105927) (l 1105927)) (l 14430036103)))) (n4 (n4 (n4 (n4 (l 1941613) (l 1835104) (l 1105927) (l 1105927)) (n4 (l 22541666164743) (l 4094042157) (l 1105927) (l 1105927)) (n4 (l 3277179) (l 9731907717) (l 1105927) (l 1105927)) (n4 (l 0x7303580cc056) (l 3244369) (l 1105927) (l 1105927))) (n4 (n4 (l 99517145063557) (l 6107619411) (l 1105927) (l 1105927)) (n4 (l 0xf107703b01d00b0) (l 0x7002a00c0028) (l 1105927) (l 1105927)) (n4 (l 15101321423) (l 47832446984211) (l 1105927) (l 1105927)) (n4 (l 95118293082253) (l 57349) (l 1105927) (l 1105927))) (n4 (n4 (l 0xec068033818808c026) (l 0xf007683901980ac) (l 1105927) (l 1105927)) (n4 (l 204819) (l 0xe106f03701a00a0) (l 1105927) (l 1105927)) (n4 (l 7449731143) (l 0x4c00e004001880b8058010) (l 1105927) (l 1105927)) (n4 (l 53328528744465) (l 0x6b834c18e097) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e82f416a0ad) (l 0x7d03d81bc0be) (l 1105927) (l 1105927)) (n4 (l 3293455) (l 0x2a00600288138098010) (l 1105927) (l 1105927)) (l 0xc005f82e816c0ae) (l 1105927))) (n4 (n4 (n4 (l 0xb605702a014e086) (l 12819341499) (l 1105927) (l 1105927)) (n4 (l 2023603) (l 0x1a00b0050024411c088) (l 1105927) (l 1105927)) (n4 (l 0x7282d41520a5) (l 0x7683a41ca0c5) (l 1105927) (l 1105927)) (n4 (l 5436465223) (l 30238247673863) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7883b41ca0cd) (l 0x7601b80c804c016) (l 1105927) (l 1105927)) (n4 (l 56628540203047) (l 1277980) (l 1105927) (l 1105927)) (n4 (l 53332690001999) (l 0x2400600108070030010) (l 1105927) (l 1105927)) (n4 (l 8389492796) (l 22542605918217) (l 1105927) (l 1105927))) (n4 (n4 (l 35738289143856) (l 13893165191) (l 1105927) (l 1105927)) (n4 (l 0x5b026006c018) (l 55528894308389) (l 1105927) (l 1105927)) (n4 (l 55531981545509) (l 1007667) (l 1105927) (l 1105927)) (n4 (l 0x18c0a604b0238110087) (l 35738221912093) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7382dc1520a7) (l 0x1dc0de068033c18c08e) (l 1105927) (l 1105927)) (n4 (l 95119098552453) (l 62125695688745) (l 1105927) (l 1105927)) (l 0x1d80dc068033418808c) (l 1105927))) (n4 (n4 (n4 (l 0x7282d415a0a5) (l 15638257833) (l 1105927) (l 1105927)) (n4 (l 3318163) (l 62129722662957) (l 1105927) (l 1105927)) (n4 (l 3195197) (l 2617434119) (l 1105927) (l 1105927)) (n4 (l 0x6d02e813809b) (l 0x6b02700ac01c) (l 1105927) (l 1105927))) (n4 (n4 (l 1630279) (l 0x6b82dc132097) (l 1105927) (l 1105927)) (n4 (l 13758931077) (l 14967087323) (l 1105927) (l 1105927)) (n4 (l 0x22803400e0060024004) (l 0x7282d414a085) (l 1105927) (l 1105927)) (n4 (l 35737416622097) (l 14430101703) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1ec0be05b82c814c096) (l 0x5b82a414e087) (l 1105927) (l 1105927)) (n4 (l 7047274537) (l 0xf007483981c80a8) (l 1105927) (l 1105927)) (n4 (l 0x6c0280132096) (l 1867876) (l 1105927) (l 1105927)) (n4 (l 0x7883a41ca0a9) (l 87971199107208) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6002a0080028) (l 61029808136231) (l 1105927) (l 1105927)) (n4 (l 0x7302400cc010) (l 1908841) (l 1105927) (l 1105927)) (l 7986798679) (l 1105927))) (n4 (n4 (n4 (l 0x7e83b41ca0ad) (l 0x7e02d80f8036) (l 1105927) (l 1105927)) (n4 (l 62126769446953) (l 4093911069) (l 1105927) (l 1105927)) (n4 (l 35738154827808) (l 68723839311901) (l 1105927) (l 1105927)) (l 6376087579)) (n4 (n4 (l 1237015) (l 0x21002800c002400c004) (l 1105927) (l 1105927)) (n4 (l 0x2d807c03801b409802c) (l 0x7282a414a085) (l 1105927) (l 1105927)) (n4 (l 0x16e03801bc0cc04e) (l 0x1f40f607a03881a40b2) (l 1105927) (l 1105927)) (l 3219847)) (n4 (n4 (l 0x6082c415a0a9) (l 25841275035655) (l 1105927) (l 1105927)) (n4 (l 14027382981) (l 2072827) (l 1105927) (l 1105927)) (n4 (l 1794253) (l 35738221944865) (l 1105927) (l 1105927)) (l 0x7783a41ce0a7)) (n4 (n4 (l 1966192) (l 3293461) (l 1105927) (l 1105927)) (n4 (l 0x7802400e0010) (l 1532077) (l 1105927) (l 1105927)) (n4 (l 745551) (l 0x5b826412e087) (l 1105927) (l 1105927)) (l 62128917192781)))) (n4 (n4 (n4 (n4 (l 0x24806401a00b004a004) (l 0x7e83b41ca0cd) (l 1105927) (l 1105927)) (n4 (l 68723570810925) (l 0xf107703a01a00b0) (l 1105927) (l 1105927)) (n4 (l 2023639) (l 0x7202400c8010) (l 1105927) (l 1105927)) (n4 (l 3293511) (l 3288703013) (l 1105927) (l 1105927))) (n4 (n4 (l 59930430971973) (l 1204357) (l 1105927) (l 1105927)) (n4 (l 7449747535) (l 0x1c20de06e03601a00a0) (l 1105927) (l 1105927)) (n4 (l 4094124083) (l 11879686309) (l 1105927) (l 1105927)) (n4 (l 3244351) (l 4764852231) (l 1105927) (l 1105927))) (n4 (n4 (l 26940786663433) (l 0x6082c4152091) (l 1105927) (l 1105927)) (n4 (l 97318121808009) (l 0x7602b814808c016) (l 1105927) (l 1105927)) (n4 (l 3195235) (l 0x4f00f804001e80d005801c) (l 1105927) (l 1105927)) (n4 (l 3959873587) (l 56628003282983) (l 1105927) (l 1105927))) (n4 (n4 (l 86321394720901) (l 0xe006f83681ac0ce) (l 1105927) (l 1105927)) (n4 (l 3211583) (l 0xf0077839819c0ae) (l 1105927) (l 1105927)) (l 12819243183) (l 1105927))) (n4 (n4 (n4 (l 385069) (l 62128917192783) (l 1105927) (l 1105927)) (n4 (l 0x7303900cc064) (l 15906480269) (l 1105927) (l 1105927)) (n4 (l 15638241449) (l 62129856897071) (l 1105927) (l 1105927)) (n4 (l 10268844169) (l 0x7e03c00f8070) (l 1105927) (l 1105927))) (n4 (n4 (l 0xec06e034019c08c026) (l 83572547584016) (l 1105927) (l 1105927)) (n4 (l 0x7382dc14e087) (l 0xe606b033818e086) (l 1105927) (l 1105927)) (n4 (l 11074117765) (l 0x5b02a006c028) (l 1105927) (l 1105927)) (n4 (l 0x708304142099) (l 85772107743256) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7883041620a9) (l 14027382921) (l 1105927) (l 1105927)) (n4 (l 98967321215016) (l 2214830107) (l 1105927) (l 1105927)) (n4 (l 1581121) (l 8389607484) (l 1105927) (l 1105927)) (n4 (l 0x7883b41ca0ad) (l 15906611405) (l 1105927) (l 1105927))) (n4 (n4 (l 8254906427) (l 0xcc056027012008d) (l 1105927) (l 1105927)) (n4 (l 53332689952801) (l 12684992677) (l 1105927) (l 1105927)) (l 7315529805) (l 1105927))) (n4 (n4 (n4 (l 7047258153) (l 0x7e83c41da0cd) (l 1105927) (l 1105927)) (n4 (l 0x7083641ae099) (l 7986667575) (l 1105927) (l 1105927)) (n4 (l 15101272279) (l 0x6f835c1a6097) (l 1105927) (l 1105927)) (n4 (l 0x7302600cc018) (l 35738221977645) (l 1105927) (l 1105927))) (n4 (n4 (l 2056403) (l 96218610196615) (l 1105927) (l 1105927)) (n4 (l 12550824083) (l 62129856946225) (l 1105927) (l 1105927)) (n4 (l 68723839311917) (l 3178801) (l 1105927) (l 1105927)) (n4 (l 0xe605b02b814e086) (l 12819292335) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe806c034018c0c4) (l 0x66827412208d) (l 1105927) (l 1105927)) (n4 (l 3178773) (l 9798992004) (l 1105927) (l 1105927)) (n4 (l 6778626117) (l 0x7802a00e0028) (l 1105927) (l 1105927)) (n4 (l 1695823) (l 1433647) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7103701a00a0030) (l 99517413499013) (l 1105927) (l 1105927)) (n4 (l 2617319431) (l 0x680328188088024) (l 1105927) (l 1105927)) (l 3178813) (l 1105927))) (n4 (n4 (n4 (l 14967038159) (l 2056437) (l 1105927) (l 1105927)) (n4 (l 0x1ec0d806b834818c096) (l 2214797321) (l 1105927) (l 1105927)) (n4 (l 1532079) (l 0x7103601a00a0030) (l 1105927) (l 1105927)) (l 3326269)) (n4 (n4 (l 52232641372183) (l 3277151) (l 1105927) (l 1105927)) (n4 (l 0x7e82f416a09d) (l 0x16e03801bc09c02e) (l 1105927) (l 1105927)) (n4 (l 1204359) (l 35738222026781) (l 1105927) (l 1105927)) (l 0x7203000c8040)) (n4 (n4 (l 0x7e83841ba0cd) (l 14564237449) (l 1105927) (l 1105927)) (n4 (l 56630687883271) (l 0x600260080018) (l 1105927) (l 1105927)) (n4 (l 11745419407) (l 0xec06e034019c0c4046) (l 1105927) (l 1105927)) (l 0x7883a41ce0a9)) (n4 (n4 (l 0x15e030017c0b404e) (l 0x7a02f016c0a401a) (l 1105927) (l 1105927)) (n4 (l 4228243495) (l 0x7002700c001c) (l 1105927) (l 1105927)) (n4 (l 3244337) (l 647245) (l 1105927) (l 1105927)) (l 1105927))))) (n4 (n4 (n4 (n4 (n4 (l 0x2400400108070030010) (l 0x6702b811e086) (l 1105927) (l 1105927)) (n4 (l 3557007365) (l 1433773) (l 1105927) (l 1105927)) (n4 (l 0x10e02700b801e006) (l 16175079633) (l 1105927) (l 1105927)) (n4 (l 0x6f835c18e097) (l 7315497029) (l 1105927) (l 1105927))) (n4 (n4 (l 0x6c0280132088) (l 62125695672361) (l 1105927) (l 1105927)) (n4 (l 11208302727) (l 2072701) (l 1105927) (l 1105927)) (n4 (l 16980549861) (l 16040452263) (l 1105927) (l 1105927)) (n4 (l 1474612) (l 745549) (l 1105927) (l 1105927))) (n4 (n4 (l 68723570860061) (l 1572928) (l 1105927) (l 1105927)) (n4 (l 56631493189671) (l 0x1e80ec07283881880a4) (l 1105927) (l 1105927)) (n4 (l 0x6082f41760b5) (l 0x7802d80e0036) (l 1105927) (l 1105927)) (n4 (l 1794139) (l 1859763) (l 1105927) (l 1105927))) (n4 (n4 (l 3244399) (l 7986798647) (l 1105927) (l 1105927)) (n4 (l 3178861) (l 3293509) (l 1105927) (l 1105927)) (l 2056411) (l 1105927))) (n4 (n4 (n4 (l 0x7602f015c0a4016) (l 0x6082c415e0a9) (l 1105927) (l 1105927)) (n4 (l 188435) (l 0x5b82bc1520a7) (l 1105927) (l 1105927)) (n4 (l 26940249612297) (l 434195) (l 1105927) (l 1105927)) (n4 (l 0x7882c4152091) (l 0x5b826412e093) (l 1105927) (l 1105927))) (n4 (n4 (l 6376005711) (l 0x6082f41620a1) (l 1105927) (l 1105927)) (n4 (l 0x6002d8080036) (l 68727060930661) (l 1105927) (l 1105927)) (n4 (l 3228009) (l 4764917767) (l 1105927) (l 1105927)) (n4 (l 0x7302700cc01c) (l 0x1fa0fa07a03b01b80bc) (l 1105927) (l 1105927))) (n4 (n4 (l 0xe806c0318188088) (l 16175194287) (l 1105927) (l 1105927)) (n4 (l 0x7003641ac098) (l 0x1ec0ee074039c1c40a6) (l 1105927) (l 1105927)) (n4 (l 68723570860085) (l 53332622835744) (l 1105927) (l 1105927)) (n4 (l 6510215200) (l 0xf405e02d41640a4) (l 1105927) (l 1105927))) (n4 (n4 (l 5436448837) (l 0xf605f02dc164096) (l 1105927) (l 1105927)) (n4 (l 0xe006e836819809c) (l 0x7e83c41da0ad) (l 1105927) (l 1105927)) (l 4094009357) (l 1105927))) (n4 (n4 (n4 (l 1859683) (l 0x6b82dc12e093) (l 1105927) (l 1105927)) (n4 (l 26940786663461) (l 3178789) (l 1105927) (l 1105927)) (n4 (l 0xe806c0340188088) (l 3288719399) (l 1105927) (l 1105927)) (n4 (l 3178785) (l 97318390276241) (l 1105927) (l 1105927))) (n4 (n4 (l 15906218149) (l 57727649128487) (l 1105927) (l 1105927)) (n4 (l 14698602707) (l 0x6b02400ac010) (l 1105927) (l 1105927)) (n4 (l 712787) (l 13356032135) (l 1105927) (l 1105927)) (n4 (l 30239992635415) (l 0x7602f015c0a4046) (l 1105927) (l 1105927))) (n4 (n4 (l 4228341787) (l 0x5b024006c010) (l 1105927) (l 1105927)) (n4 (l 35737416572945) (l 974951) (l 1105927) (l 1105927)) (n4 (l 35738356162593) (l 0xf403e01e00ec06401a) (l 1105927) (l 1105927)) (n4 (l 57731273252903) (l 0x7002d80c0036) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7382dc15e0a7) (l 0xfd07d03d01b80bc) (l 1105927) (l 1105927)) (n4 (l 1253401) (l 92369177608216) (l 1105927) (l 1105927)) (l 3277119) (l 1105927))) (n4 (n4 (n4 (l 1105927) (l 0x1a00b00488238118088) (l 1105927) (l 1105927)) (n4 (l 0x1f80c005e82e816809c) (l 0x6b03000ac040) (l 1105927) (l 1105927)) (n4 (l 1679437) (l 7449600047) (l 1105927) (l 1105927)) (l 15101272217)) (n4 (n4 (l 0x6082f81600a0) (l 88521223381137) (l 1105927) (l 1105927)) (n4 (l 16040911055) (l 35737416605713) (l 1105927) (l 1105927)) (n4 (l 1613893) (l 0x7a03b01880a4032) (l 1105927) (l 1105927)) (l 11879702695)) (n4 (n4 (l 0x144032013008a004) (l 0x7e03000f8040) (l 1105927) (l 1105927)) (n4 (l 11208417415) (l 0x7803000e0040) (l 1105927) (l 1105927)) (n4 (l 8254890043) (l 974899) (l 1105927) (l 1105927)) (l 0x70837c1b60d7)) (n4 (n4 (l 0x300148098048008) (l 13221798021) (l 1105927) (l 1105927)) (n4 (l 0x70828413a091) (l 0x7e03980f8066) (l 1105927) (l 1105927)) (n4 (l 2007251) (l 0x6082f416a09d) (l 1105927) (l 1105927)) (l 974935)))) (n4 (n4 (n4 (n4 (l 3227973) (l 16040583343) (l 1105927) (l 1105927)) (n4 (l 15504023779) (l 92919001325703) (l 1105927) (l 1105927)) (n4 (l 0x24806401a00a004a004) (l 3309935) (l 1105927) (l 1105927)) (n4 (l 26941189333009) (l 0x7303800cc060) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e830417a09d) (l 61029808365639) (l 1105927) (l 1105927)) (n4 (l 3211569) (l 1859795) (l 1105927) (l 1105927)) (n4 (l 53330676293661) (l 16040714383) (l 1105927) (l 1105927)) (n4 (l 7584161833) (l 0x1e20ee07603a01a00b0) (l 1105927) (l 1105927))) (n4 (n4 (l 0x70828413a099) (l 29140078370853) (l 1105927) (l 1105927)) (n4 (l 974931) (l 47830433718279) (l 1105927) (l 1105927)) (n4 (l 3557187621) (l 13355901063) (l 1105927) (l 1105927)) (n4 (l 0x7003000c0040) (l 14967070935) (l 1105927) (l 1105927))) (n4 (n4 (l 68727664902204) (l 0xfc07683901980ac) (l 1105927) (l 1105927)) (n4 (l 4228243471) (l 0x7883041620af) (l 1105927) (l 1105927)) (l 0xb00548298148088) (l 1105927))) (n4 (n4 (n4 (l 0x7382bc1520a7) (l 303109) (l 1105927) (l 1105927)) (n4 (l 16577781943) (l 0x600200088038018008) (l 1105927) (l 1105927)) (n4 (l 35737416605737) (l 4228259887) (l 1105927) (l 1105927)) (n4 (l 26940786647049) (l 98965710602256) (l 1105927) (l 1105927))) (n4 (n4 (l 92369446043676) (l 2023655) (l 1105927) (l 1105927)) (n4 (l 2023669) (l 0x60828413a099) (l 1105927) (l 1105927)) (n4 (l 92919001391241) (l 1490998) (l 1105927) (l 1105927)) (n4 (l 0x7302d80cc036) (l 1794255) (l 1105927) (l 1105927))) (n4 (n4 (l 0x24c03601700a004e006) (l 35738356211759) (l 1105927) (l 1105927)) (n4 (l 1368103) (l 12282405043) (l 1105927) (l 1105927)) (n4 (l 68723839311931) (l 0x6b82dc12e087) (l 1105927) (l 1105927)) (n4 (l 0x70837c1ae0cf) (l 7047274597) (l 1105927) (l 1105927))) (n4 (n4 (l 0xf107703b01d00d0) (l 0xe405602a014a084) (l 1105927) (l 1105927)) (n4 (l 26941055115281) (l 62126769446957) (l 1105927) (l 1105927)) (l 56628540137479) (l 1105927))) (n4 (n4 (n4 (l 3244349) (l 1826911) (l 1105927) (l 1105927)) (n4 (l 0xb604c025c124086) (l 4093878299) (l 1105927) (l 1105927)) (n4 (l 0xd8050026412c088) (l 4094074931) (l 1105927) (l 1105927)) (n4 (l 0xe206e03601a00a0030) (l 0xbc050027413408c) (l 1105927) (l 1105927))) (n4 (n4 (l 16174948557) (l 47832447000599) (l 1105927) (l 1105927)) (n4 (l 0x6b826412e093) (l 15101321435) (l 1105927) (l 1105927)) (n4 (l 3293521) (l 1482805) (l 1105927) (l 1105927)) (n4 (l 3309885) (l 0x146033013808e006) (l 1105927) (l 1105927))) (n4 (n4 (l 155655) (l 0xa5016809c04c) (l 1105927) (l 1105927)) (n4 (l 0x16e037819809c02e) (l 6375989319) (l 1105927) (l 1105927)) (n4 (l 0x72833418a085) (l 0xf605f02dc1640a6) (l 1105927) (l 1105927)) (n4 (l 68727060930637) (l 12550840499) (l 1105927) (l 1105927))) (n4 (n4 (l 3350935) (l 0x2d007003481980c8028) (l 1105927) (l 1105927)) (n4 (l 15101321431) (l 53328528777241) (l 1105927) (l 1105927)) (l 29139809902597) (l 1105927))) (n4 (n4 (n4 (l 0x7e830417a0ad) (l 15503777927) (l 1105927) (l 1105927)) (n4 (l 16980598971) (l 3277083) (l 1105927) (l 1105927)) (n4 (l 0x7e83841ba09d) (l 0x7803800e0060) (l 1105927) (l 1105927)) (l 0x7083741a20a1)) (n4 (n4 (l 0x24c06601700a004e006) (l 14564253833) (l 1105927) (l 1105927)) (n4 (l 11342520453) (l 15503909063) (l 1105927) (l 1105927)) (n4 (l 0x7282b41520a5) (l 1876069) (l 1105927) (l 1105927)) (l 35736342732825)) (n4 (n4 (l 0x7802d00e0034) (l 3342673) (l 1105927) (l 1105927)) (n4 (l 12282388627) (l 434201) (l 1105927) (l 1105927)) (n4 (l 0x1e80e807283881880a4) (l 0xd604c025c124086) (l 1105927) (l 1105927)) (l 0xe80680318188088)) (n4 (n4 (l 2056371) (l 0xe405a02b014a084) (l 1105927) (l 1105927)) (n4 (l 15369609413) (l 3342697) (l 1105927) (l 1105927)) (n4 (l 11342585993) (l 0x22c05601b005c024006) (l 1105927) (l 1105927)) (l 7315365933)))) (n4 (n4 (n4 (n4 (l 7449485359) (l 57727112241189) (l 1105927) (l 1105927)) (n4 (l 0x4f008003d01d00d005801c) (l 1179664) (l 1105927) (l 1105927)) (n4 (l 35738356260897) (l 16577781975) (l 1105927) (l 1105927)) (n4 (l 3691405331) (l 2214797335) (l 1105927) (l 1105927))) (n4 (n4 (l 671812) (l 0xa00200088038018008) (l 1105927) (l 1105927)) (n4 (l 2023651) (l 4093878285) (l 1105927) (l 1105927)) (n4 (l 2023607) (l 0x6082fc17a0a1) (l 1105927) (l 1105927)) (n4 (l 3691421747) (l 1450033) (l 1105927) (l 1105927))) (n4 (n4 (l 1417261) (l 0x7083741b609d) (l 1105927) (l 1105927)) (n4 (l 3342663) (l 0xfc07803b41980ac) (l 1105927) (l 1105927)) (n4 (l 57731273498665) (l 3422740499) (l 1105927) (l 1105927)) (n4 (l 4094009381) (l 84122371432581) (l 1105927) (l 1105927))) (n4 (n4 (l 0x1ec0de06b834818c096) (l 1761367) (l 1105927) (l 1105927)) (n4 (l 0x6b02d80ac036) (l 0x6801800a4048008) (l 1105927) (l 1105927)) (l 16040911023) (l 1105927))) (n4 (n4 (n4 (l 0x1ec0ee073838818c0a6) (l 10268778631) (l 1105927) (l 1105927)) (n4 (l 0xdc05e028013a08c) (l 7449862223) (l 1105927) (l 1105927)) (n4 (l 0x6c03401940c4024) (l 0x1d80bc05802b414808c) (l 1105927) (l 1105927)) (n4 (l 53332690034775) (l 14698569875) (l 1105927) (l 1105927))) (n4 (n4 (l 1245208) (l 16175194343) (l 1105927) (l 1105927)) (n4 (l 1007715) (l 0x7302d00cc034) (l 1105927) (l 1105927)) (n4 (l 2007219) (l 0x7e830417a0b5) (l 1105927) (l 1105927)) (n4 (l 0x7e02d00f8034) (l 16443547829) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7e02a00f8028) (l 0x1a00a00488238118088) (l 1105927) (l 1105927)) (n4 (l 0xdc03e01800bc04c00e) (l 0x14602b013808e006) (l 1105927) (l 1105927)) (n4 (l 679955) (l 0xe806c034018c088) (l 1105927) (l 1105927)) (n4 (l 1843297) (l 3342701) (l 1105927) (l 1105927))) (n4 (n4 (l 0x7802600e0018) (l 0x7803580e0056) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41da0e5) (l 2064508) (l 1105927) (l 1105927)) (l 0x7802700e001c) (l 1105927))) (n4 (n4 (n4 (l 14966972615) (l 11342651529) (l 1105927) (l 1105927)) (n4 (l 35738289143840) (l 95117487743109) (l 1105927) (l 1105927)) (n4 (l 16175145189) (l 15369543813) (l 1105927) (l 1105927)) (n4 (l 0x74839c1ca0a9) (l 0xf405e02d41640a4) (l 1105927) (l 1105927))) (n4 (n4 (l 3959857203) (l 16175194319) (l 1105927) (l 1105927)) (n4 (l 0x5b02d006c034) (l 811059) (l 1105927) (l 1105927)) (n4 (l 1946378253) (l 0xe106e03601a00a0) (l 1105927) (l 1105927)) (n4 (l 3211529) (l 92368640737296) (l 1105927) (l 1105927))) (n4 (n4 (l 0x2a00700288138098010) (l 14564335815) (l 1105927) (l 1105927)) (n4 (l 1753174) (l 0x7601f00dc064016) (l 1105927) (l 1105927)) (n4 (l 16040468655) (l 0xc40520230110085) (l 1105927) (l 1105927)) (n4 (l 68726792429613) (l 0x6c026412c088) (l 1105927) (l 1105927))) (n4 (n4 (l 3211631) (l 0xc105f02f01600a0) (l 1105927) (l 1105927)) (n4 (l 4630814725) (l 679987) (l 1105927) (l 1105927)) (l 3211591) (l 1105927))) (n4 (n4 (n4 (l 0x7202a00c8028) (l 34638307680295) (l 1105927) (l 1105927)) (n4 (l 14631420108) (l 30238247673875) (l 1105927) (l 1105927)) (n4 (l 1318945) (l 35738289045536) (l 1105927) (l 1105927)) (l 59930162274341)) (n4 (n4 (l 3211535) (l 0x7601f00dc064026) (l 1105927) (l 1105927)) (n4 (l 14027448465) (l 0x600240080010) (l 1105927) (l 1105927)) (n4 (l 3178821) (l 53328528777233) (l 1105927) (l 1105927)) (l 3211559)) (n4 (n4 (l 3277077) (l 3211615) (l 1105927) (l 1105927)) (n4 (l 30239724216359) (l 3309887) (l 1105927) (l 1105927)) (n4 (l 1712209) (l 204805) (l 1105927) (l 1105927)) (l 1548349)) (n4 (n4 (l 5167947789) (l 0x608284132091) (l 1105927) (l 1105927)) (n4 (l 73733) (l 55528088969221) (l 1105927) (l 1105927)) (n4 (l 1564735) (l 8389607532) (l 1105927) (l 1105927)) (l 0x7382a414e087)))) (n4 (n4 (n4 (n4 (l 6510329936) (l 4228341811) (l 1105927) (l 1105927)) (n4 (l 0x210018008002400c004) (l 0x1ec0e8073838818c0a6) (l 1105927) (l 1105927)) (n4 (l 1351717) (l 7449468967) (l 1105927) (l 1105927)) (l 35738221977629)) (n4 (n4 (l 4228358203) (l 3277117) (l 1105927) (l 1105927)) (n4 (l 62129856897103) (l 4764803079) (l 1105927) (l 1105927)) (n4 (l 0xe106f03601a00a0) (l 0x60027008001c) (l 1105927) (l 1105927)) (l 0xfc06e836819809c)) (n4 (n4 (l 0x7e83841ba0db) (l 0x1ec0de06c035c1a4096) (l 1105927) (l 1105927)) (n4 (l 0x1800bd05d02d015809c) (l 11879702671) (l 1105927) (l 1105927)) (n4 (l 0x6782bc12208f) (l 0x6082f01600a0) (l 1105927) (l 1105927)) (l 3227913)) (n4 (n4 (l 3244303) (l 0x7103701b00d0030) (l 1105927) (l 1105927)) (n4 (l 237573) (l 22541666230281) (l 1105927) (l 1105927)) (n4 (l 3309873) (l 1892455) (l 1105927) (l 1105927)) (l 34638307581975))) (n4 (n4 (n4 (l 56630687948871) (l 0xe80548298148088) (l 1105927) (l 1105927)) (n4 (l 16980599003) (l 3244321) (l 1105927) (l 1105927)) (n4 (l 0x70837419a09d) (l 0x7e02700f801c) (l 1105927) (l 1105927)) (l 16175145191)) (n4 (n4 (l 0x24806401600a004a004) (l 0x7d03d81dc0de) (l 1105927) (l 1105927)) (n4 (l 3162419) (l 47832446984199) (l 1105927) (l 1105927)) (n4 (l 56627600613383) (l 0xc00508270130090) (l 1105927) (l 1105927)) (l 0x7882c415e0a9)) (n4 (n4 (l 0x6082f81780a0) (l 68723839311925) (l 1105927) (l 1105927)) (n4 (l 0xf107603a01a00b0) (l 0x6082f415a09d) (l 1105927) (l 1105927)) (n4 (l 62125695639569) (l 1376296) (l 1105927) (l 1105927)) (l 0xe00508270130090)) (n4 (n4 (l 0x1a00b00500244118088) (l 0x7302a00cc028) (l 1105927) (l 1105927)) (n4 (l 3227955) (l 0xfd07d03d01d80bc) (l 1105927) (l 1105927)) (n4 (l 3342703) (l 0x7e02600f8018) (l 1105927) (l 1105927)) (l 483375))) (n4 (n4 (n4 (l 15101206673) (l 0x3c010007403400c) (l 1105927) (l 1105927)) (n4 (l 7315267629) (l 0x5b027006c01c) (l 1105927) (l 1105927)) (n4 (l 10268778629) (l 3252619) (l 1105927) (l 1105927)) (l 68723570810909)) (n4 (n4 (l 16174948559) (l 2483101701) (l 1105927) (l 1105927)) (n4 (l 3260753) (l 9731907719) (l 1105927) (l 1105927)) (n4 (l 15503843527) (l 3309861) (l 1105927) (l 1105927)) (l 7584161893)) (n4 (n4 (l 5302181903) (l 2007267) (l 1105927) (l 1105927)) (n4 (l 0x1f40be05e02ec16409a) (l 14027432133) (l 1105927) (l 1105927)) (n4 (l 0x17a03e01ec0b403a) (l 1957999) (l 1105927) (l 1105927)) (l 0xb101980c8063)) (n4 (n4 (l 0x70830414209d) (l 0x7303000cc040) (l 1105927) (l 1105927)) (n4 (l 15638257893) (l 12550856883) (l 1105927) (l 1105927)) (n4 (l 2056419) (l 0x7803900e0064) (l 1105927) (l 1105927)) (l 0x7103701b00d0050))) (n4 (n4 (n4 (l 0x7e830417a0bb) (l 0x7883bc1ce0cf) (l 1105927) (l 1105927)) (n4 (l 0x8c02600b0038010007) (l 3211601) (l 1105927) (l 1105927)) (n4 (l 0xf107703b01a00b0) (l 0xe805802a414c0a4) (l 1105927) (l 1105927)) (l 7584161895)) (n4 (n4 (l 0x7003580c0056) (l 15906349229) (l 1105927) (l 1105927)) (n4 (l 3244301) (l 0x26403a01b00d0066012) (l 1105927) (l 1105927)) (n4 (l 0x66827411a085) (l 57727112224777) (l 1105927) (l 1105927)) (l 6510329888)) (n4 (n4 (l 1106053) (l 0x15e02f81680ac04e) (l 1105927) (l 1105927)) (n4 (l 55528357437477) (l 1543577607) (l 1105927) (l 1105927)) (n4 (l 1677910025) (l 0xd803c01800b404800c) (l 1105927) (l 1105927)) (l 0x2400600200084038018)) (n4 (n4 (l 15906480325) (l 3277079) (l 1105927) (l 1105927)) (n4 (l 13221568645) (l 434181) (l 1105927) (l 1105927)) (n4 (l 483373) (l 13355786375) (l 1105927) (l 1105927)) (l 0xe805802a4148088)))))) (l 1105927) (l 1105927) (l 1105927))
set_option maxRecDepth 524288 in
private def pNeg : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2d894442bbf7230c4211f7910b32092c0c8441bd322b362209c33363b1102efd8b4b92801100fabca80887f7c1445a8b53167210fceeec9ad087d754442b843e3e9b23fe42b843dbd0f28ac590c80d087a7aee4a0043cba6e247421e1cb5122310eefda889d88767a6c47c843ab9372bbe21d1e2d950220e6ec7ca2d90f910e4e598a6192b625165c40945108a10e2f49ca7f0870763e55dca2d90cb2a8e515842e3c03286621bdc37b1ab10c2ec7ca2d959310dee1bd932886074dc4534436bb4a2ba6586c437beaa20dec1b583035e120c2c1bd82e30462bce41818d8886f745041714373ab2286421b5c30b06060b8d3004363b3b26b42171c2e306160c0ce4c9bf942020d8c1b5ae5920f2b4441a1436bb9326fe508082996bb20daa1b1c2996bb20dad788ae59276231458a8ae610c02388412c9db133b2df62171c30b06067264dfc829905c68405688b5d906d60d8ceec91d164f22fc52cc42e38532d765130836b06c67764171436b90a2b9e42ac8c515cc2e1421b1c4e15cb10c2e185b5508357b4640d5435bc22276e21a9e2d931f20d2f5dca2b08687be24110433bade2c802115d53176610caead890d88647cb65cac433380b2c465404430b86161984185830366720f04e4c829906668984191ae791a3260e5788b5d95a223145030b0217a623ec412c99d95b620cac458b341363244c59cc4323c4c20ccc191b23139320a6417194b93bd2096c2ac4323c4c2726419983233df2726414c82e35a22216513c822b0ab10cceeacbd2086470a65a28b0812cf266c412db7d960621562189d07902150b6e4bcad608617bb641859c9086370c6c2ac430b8606e9641859c9937f20a64b8882db2ec21444ab8b3394b222fc4189832333a276c4628822120f243655ac832b2812a804680a7f944f296e42acae791a323ae4c1caf111162d1c4ef4b7b93cf2d462195c8515e22c54445843238636156573c8d195e223144c84aa0152d2c54454c88b15972048218dd5e153f10c4e5f8a1390ec10c2fc04823148322fc411891d92e221f458f082d3f642ad8216dc97905b60b4d76c42dbb9326fe4b78829917a238640c88ec104b63ec42ac82595cf2d76462899d95e2222c58a8b58085a7e0245f8971128c10beee38b39885c7d3c5e98a060860768e418182e32bd253c4d1c82e30606e982171c30366722745768a21963520c0cd1c9a8906066a8418184488597e3441654303860627457f48d5905c60c0c28042e3cec2e324181c3033f810bcfda880e8860768e418197115ba24504e4c82f31ab24504171b1d948310b8e8a0b5512fb25c456e89c993fa283c4171b19110a2180417db1994832cae48e8acb905b60b4a17de67904b23144cecadb11a02992505887912eb23fc53d8acd95a32d7c2179dfd1347244c54b489116b923ec4dfc82593b62d7642cc82f343222144afc95915ab25f644689fd141e2a5a430089116b926fe412ca1393b621665d58a1916af2564533cadb167310c0ed1c97112c620c0cc88add12b429c65e78a45106323824b8895a100a299e5abcb1f105f6a822181fc294e820bee8988689644272654b49fd11222d7247d89bf904b276c5aec859905e62144afc8d015ab28da55ac9c711bb2eb4486ca9513bd10bcf788ae5927626c64a68b39885d79ec505842e3de224ec5aec8c5162a2cd0216ddb1152a237e533ca0b121b2d5e465c8119756215458b8b3d085a709e5d8442cbd3b2b982161fd3943210aee368925945b277c53d49d1141f2d4e5ad8b320856793e58e887b08557f2e4dbca6908547b0c4dbcb418853716e4dbcbcb0852777c516c8a50851743657b8897970320e22141f0196562d36213ddd5124323b64980993119f226e48d88c7884e7456580cb159223109ae1d8af0121629ae2081c1031151098e39c99f084b7254499c425392a261c2125c9515c31090e4a8a7d084772544728423392a28ec2115d7b116f1088ebd8b4b08387c5e40e1421be2f24a62109f1794621082f8bc80388407c5e4e3c41ebb7a207aa0eddbd103b507eede8915083a75cc40e941f3ae62b4c20f5d4b12af1078e828957883b751c4ebc41d395f2afe20e5d03157f1070e77cabf8820722e40814003aea2000a059c1b1016501ce8b8807280675c44019402ba2e200aa0ddea993a72038e2cca53901c600e20d9ef9963a26a620d5d5b108a1068ed1c81716ef1066e79c94008327456580ca87083178ae543c4183a5621a446cc80d082f745e410c41738be228c59ac416b943244e20b1da791561056ede89b3082a72c64ecc8eb0829789c42fcb5b8828726657e896b0827788c5d8c413387a2b1c2095e1590431048f54cb7d88237a5c56384113e9a2d3c2085d59172b103ce4e880f282071c6534c80fbdef29c42079e7911a5103af038a93081c7c5e51c840dbb1e270c2069f2b109e27442065eab90431030e2e8b9313ff102ee8d89ff881678544fec9d1080d7766403540ab80a24c02051c6d936f29cc204dc4995af2d362049f31941f1022efd8ad7081079265388407be032cd62039cf3900d77ec4a004063b332814202dd9993871014f5dc89f08097aee543c4043bf62734201dd99926620fe2019edd10ca29c62015dcb976a25002011f5995eb2026200dc45156b28b42009e1513b71002ed5c99f96831000e07c92d17631) (ReplayFast.packedGroup 6 0x208c83c8df910560d0d13081d310764b4412c990933b2098cd68b7d93362216241ddf992632cce56888c51104637e483c834303a6898441d924090571f8d20c41d3bb620964cec94d10c72ce6493881d35c81208e628b5d926323384419a64958e26f64afca3209077b4e563883d11075120e3ed87e366724c64fcc95b10e8698a43e9ad1118a2120c68098d93b62ce640e5927178c2d3c576c47db8fd20f443f1a4191077b72595c4623c0f2072a3f1c7e30c46d3e2421e4b90945188efcca33902924c642b4ad396bb2314431188330182c2c4428a3692a324ec2419cc516bb2b4e437546238e86008c234ae61722292e4311af691bf2184a3e5cb3170d23d223f1f4f918a2d76599c87e30f9608c498c9f9910660525638af1125a2214437548338462b0e57309bf972928404e4c47cb98a2d7643e547e38fc620cc4218c516bb24c64fcc883b44c21f6d638ad39104642e5918881b1056b9823edcc516bb21f6c3d1483be6721f8c419ad1110863145aec93193f3220ed638ad3910461bac4e8885153225b65c7888b117e2138241dec395cc2992409c9bd91076204a421cc516bb21fa43d1883b93a21f42419c82318a2d76498c9f99106689843ed814958e2b4e4375882b90a2bc45ae8b1212481206e608af688fb7c8c485cac390fd520ce411ad1126327e64419ac3910a20525638a13953221f6a419f23118a2d76568893193f32a8053248c5937b29ec4419a139103657e43edc8b120f220ac3ed4833da221fa4afc88b120f28144415eed96382ab42411cc516bb24c64fcc8e8118b21e8c98c814958e2b4e43bd481bd8e2b4e5d9c4813f0b257e439993b14f627be47f899913f211f8e628b5d966721f2e98c87430fa61f2c4e890b964621fac3f1480b83c6ec623edc7db7a31200f16c8be08ff71264edcb01919311d8e6f887628fe7b1c569c924089074c643d59909090603e44d047eb98a2d7646808c113bd11f8efcc87ab0666f364b7cb2010c26246540481ab28a2afc23edea4917211f2ead89d2118a2d76498c9f991a02b9843e5b39918a2d76498c9f990f460525638ad393b6238843e9d57104b11f2e0e5a07924e213423e1c91132121eee2cc94108f67c3a4e9cb1f08f57aa455008df158e11e8fc2c95f95872c7648e893b15cb234047f8827938b277a23cdeaf954011e4e0a4aba08f173d6572c4783b2123884dc0821326a21dec44cb2908ef7ece553caa108ee75e447f444e3a662138a3b5eaf95cc11d8e774b2908de78ce553c8f710de51d6ebeca0288ea78ce40a4474b82f2a9c2371cff10dc51d0e97c873b9be206aa399cdf92172b962275f31909d5008e598870b00451caee588ec88d171a2c43c4723d9b2a80462c471bb8b27ee486c4713c17272c2385c1ab07e28da2381e399386105ae6cc816a8df7c94404c46f3c5a2bd642b446ebd40219aa371ee792761008e59880228db73884109bb388da7d64537840fb9152f4a544c80fa81b74cc406d46cbd03247c463c40438c62198cb4080428d877444858b1f88d77bbe498088f91d311ace76c8cf88d5734c4d88a11948f11a8e4ac91d172222aa234de17106721ae2349ef694b0212e2345f5810e211a0e18cb271747119ef13892f1306224c2339c44132110d2e7bc834a8cd73165d9c4153e0b2aee40a946639b32cc64a00443b9e6210ea32dc6d12391194f59c89d88c17182d2d8464bbf3244c472c4023c672008a181c25969e230c4181464388f60962241c4837632ae4431dc0f91e9118cf80cac508c57096c0c846238c32bda54a8abf08c3735440b888f08917edc42454023d2e2008a1e5eeb90795122e45c848a87478ae41d1406ba66201aa309fcb906550e0e8388382876777c41d94513b332144a1d5d219075506afe5c81aa8a674cc4299433b90620cea029d33100a514ce59c85328c1746459ac4603c2b270c22fde1597aa104aeccc812a80f7666403d45f3def2d4e22f5ced13ff114ef1ac853a8bc7d5e4fbc45dbc5720f6a2e9e2d90c910ece05c83b28b9755653d4434b90720d2a2e1c83906a516ef2a885b3ca62d6e22d5dbb963a225620f1d8d17671168e3f48d81263230659cc9db10b46e5c527c81e28b4736042d1b3115ff2c2646809de92401168e98c8c1967321fa42209db17081166ec78bd508b279ac451889d88b178b659b045838ae24465198b7f955e115ef1ecac4145a2e44444c8a688047008d16845738ae20f8c3fc95108ad71bc44ac45638de21342135c26b7ab1156f06c91388aa71b4507c454be03244622a1edd11d1114ee1bca87084d7856413545339a62014a295f05957723e42291d1796721146f6e8ba988a1720e4adc406bc1b218c4fd8850b00d5144e8bc827287573b641d5406b805601ac4ec450b94623ee59c845039462a9c227de1b910727f640c544f3b4b2ce62275cd9913e10fae1f183ea80a7c16402944e3c2b2f56226df0590695134eacc82fa89978ae45cc84c3a6f28ac20f1c9c903c512ef80c9171156112ce8b884abe03249e2251e3695ab21a245689a008937c06467c4493a09276e2245c7192cb216848e44483aea2052223df58127b21662239c9b1393111afe2c821888c70764dbcb57088b70b4467c4453c6a25542225e1397631110f06cad70886798642194353a0e20d4a21deb9923a110ceef4af691a02)) (q (ReplayFast.packedGroup 6 0x23cc4e0891b2ae224eceb889335402f3646808d1913a22aa4345b91167e2256567887329277b984375893b08d20ccd10cab715ed224ac30946a3a63209643f188d30fd2c94557c93193f32ec6447989c11236b9841a883d127321a8cc68945101f21dc4431805b05b2700446dc0632aa1218ea409e794972e44443146a3923655c446987e926327e65d8c88f30fc6c94557c89c15cc21bac59884692b625c243e5a0b11bf21a8c8ec88db0dd611a4598aa014b72240d5d8b19902228f6443db4d126b29fc248dc8d30fd2abe43f1b2511a02cde55008c5926327e65d8c88f31382246c12c847b1286dfc43bd890b16629444305438ba632c485e98838a9237234c3f493193f32ec6447987e31236e9643fd881348320b644259a189287b98423db7f10fb21bac1a18b310d164264a609c715a028f6428ca1788ff71f8c46987e926327e65d8c88f31236abe59288d190d16238c1a1491ba63209643f4aaf964a234059bc93193f32ec6423db7f10fb21bac48d8b3101e2182a49dc6eb0666240a2f1d319138209649cca2610fd2abe5928ae613f32ec641a883d14cb2178c07c805b12764e4513499710ff61b6249dee59276237e4cec8dd91166bda22f1df9976321bac59887cb4162f4c4cec838b0c7124ce3f188d30fd24c64fccbb1911e6204c49985e2902762c4e1c86b110262e42499d7e15db124aee38891929a2248f1ecb0a09207a804b7c86eb57e211a22f1c8d30fd24c64fccbb1911e6178d20c46a3a7221fa41e887e30d45236f878af6938e2236a48dc7e955f2c945730867926327e65d8c83d10dd60d0c80c8b312722096423d869910f64764351fd5105b123cf57cb2510fc67e64d2caff95402b9846808c5917f2a3e565888f30d46b345400b2896622258500886eb03c63444a4c9df90af222ac44146a3d962b98547c8d01263269643519df91236cc44a4c887111561e8c481491ba632bac44854913e172bda2485c64304b23ca2481ee6117f2a80462c8d010dd6078ce40b7f10af2ce6468899b15d9221ea351e8f934b2258527ca4390d4615ed9689c811a32ce6426886f14972bda2479ecb15cc204e4bf8a8f917f2a80462c8d0126326964479acd15002cc444b082590dd6078cefc957128a215e44458d114c627be5680882bab32ce656d89f79110611c441548f3a632696447186eb166223cd058b31111f7a14568088aa91e7b98433c93195962238c375880111e62cc4bf8a8f934b290e42bd9df904b211ec34cb8190fb221edaa098b91cc28964378b451673288e4fbc48f39c72406245dcd11117523ae455b9609137dbe5000889a91c7dfc4321457b966215ea46dc5916731234e98c87e36301232f9f889589187b98409c87a310e298c5c20a8516732306505847a3b31222ad058487b90f64ec245dc8bb0f467de245debb110578965a28405bb872b7c56cca77900b620aa459d9b1083218e2455ee615ed2530588c868b1161228e76c9159225101ee21c807a913748657c04893e532eb22429c853686121ae44c886a9117a144b4c8883dcb221eed58868a90e7666580c91590ae10cee19dae5890278144d7888128b1763e42c5486b9cf2eb22399c73317a221ac9d8ae591bb279e4d8c94d13bd21344accb39890d72aa4a8cb5d138e2d4651ec8ad9123243622b1e1692b32158a16df23165921b6d81c82da90c7bda46fca0b090b703e5e38838890a7966593c91811531212ed78aed91027cb65a3c47a3a9f2b942305c071416105ce76c915919f1178ea7887e305b2178c3589ad92c1266642d481730c16194a2f1c7e907a2178ced08b908bc76bc4189d9992aa1208f8cca8089077b3042dc482bb1f2c0642b842db93a20b6d5f886131232a0220e9c7e305b11feec7c87fa89071a6423d4633847218ca0e5cd0103951f8e3f190a08fd7b4e410447e38fc6d3e23edf7b108f51f8e3f193193f321f6d09cad116bb231443f5ac715a72120c0e9825929e27e6599c9b891222b1c42cc882b0d32e06441d9c996fb26b454f88822907753c4fccac715f1220edaa8bad9062699243758e7116628da5168ab5938e24c458cca8b09077be25bd0883b75b2aa050e886e10bc680a241dec311902a4420e9f5d918a24c6412c9f9966726e24918891158e2b4e42ccba190fe10c4f1c0831319c1120e98c82593f32cce43f1b5d918a26e244888483483208c4e4c86990b310d0e68086eb66f22cc4b84b001116120aedc48c592ee289e5ac0a4691be23385800877a904766c442c9c5950a2b962241d3193f32cce43f1b5d918a21facdc492310fb6b1c569c87f11067e8643e14023a4621fc23f5f85918a2d7643ed87e326320965634ac39572211ea3edc7e366724c64fcc87e976320f4519cab9158721f6ca78ad116bb2e164afca6491a020f64decb379068203e432182590d321f651c4b7a16f321384458ae596232e96480ca25903029d623edc7e95872ae4519c87e36672b445aecb8592bf299246809bd91ce2cde41a0a41937f2aba4458ae5978e242e43ed87eb5db11f6f5688bf1105246e502846338ef246e4319ba288fc7d3e43f187db3f328ce40a493190ad2008c419b0b147022144670a36938e24ec46fcb0b91881008e628b5d93f328ce45988743004611a5168a649633271c4738a8b08fb71f8d99c93193f321f6c241ad1118a2) (ReplayFast.packedGroup 6 0x234cfcc931934320c8c29cb2517462e1a5454ac711bb2ece4bac8c5903b675a54604323de620d0c49d92d1543223ec4699f9926320c8d57cac7100f6224a191df992632bcc43f188d3543223ec618857b0eb228e49cc834312766364968a1a9540222ecec4990958e21a65c0c87d906467de58f880591a710c8fac0a9192812a6e5500aa1906463764d8cb3997082e224bfc959900e285e59ec868b68a2b962191f5815232b985500aa1961821a2c491b84129820c8d9cc4923b8e2248a191d7112b226c650589079064623ca49def3111a6a864435931911f67e641a1893b04b101ee61893190af622ecbaca38100f61dece3886290fc1224e61893190af65d6445da381092201ec3bd9c710c527024a60b871610124ef09cab8918624c6449dac711132abe42bda5d90fe2e86423d493b986224ec618a13961924c642bda5d911470e2c3f8486b90d6bb6249dcb311be2e1a41c587ea90d74c6412c886b068623ecfcc91211862234c1a193193f3224ec3f8a5d947e215ec111853964a2e1a4451ac709277234c1a19db112761f8c98c9f9958e2abe4469834303c124ee6189f990717e8643e1859979d24f6403da98103e6228e598bb3890d7234cd0c457b8e12992557cb0b11ed2b1c203df0b11ed122ee61886ea91f7234c1a188fb5db2686445db2b91902906245dda1926320964c6c92d1117620ac34c9c99247201ec37048bbb1b24b4509c892900f7274403d48fb91a60d0c3f188fa905730c4071407baf9201ea47de1396112c825844a139343206258449a19657224a23d1fa5101c620cfd28ad3958e2b7e58a8b0c111871664125b37891a74c64fcc88d3118669657fca3811d42230c98c9a594702bfe4469acb106861f8d84c84416b023405730891132320964d3088334602dfc42cc4833a63269651c084415ff220ca461c8d306861f8c98c9f991186b34513084915ff2c264564bac92fa276c563886eb2b62184d9cc9d590f45230e98c82593f324c643f1834311a6bfe446184915d6223ec96898d935a2222fc0c80e291f71f8c1a188d33f324c6447d88c30922bac58908f2926321245758a4395ff2490569ca8d958e2b7e58a893b105e216649ec824b041604240c8b39933621f85bc89ad091877e6498c88fb6132bfe565884411a022444d3085996fe2e865d64890b58e2bac4a4c88c30dd5220f7589ad08fa7b7c593c9c392b9212aa47dd3193f32096584caff9263250e4248b13969a218e4471f81908f5234e1a187e326327e644699a595ff28e04471acd16622c264680ae6112c223ec3e9b94891f74c6412cb0996b025dc59b8991962621105658acd126326964ab89df911f6376444182994862a3644458d11105698c2441d31934b223ecab896f94b726424ed8b3995b62220a47decd111f634a2441f581323277e4ab8a64907b2b3454008dd922c240644419f795ca253e533c4883eb02cdc5898abb11116344444184711175238e469931934b28e04fccaff906861f8d658b0990882d60573096f93232238c96898d9729209649cc8699703215ec43588a316622004178b19957e232841c5b1f091475be4d2c9d896732e104f7c95990de234e5988b16120f22464c9caed96aa2228c3e848f391e66fc2435c3f110d515ee98c9a594702bfe584cae613f32110496898d92df2316468083a112c290e5758857b76724f456389ba13cf2246426848e391a64c64d2ca3815ff20d0c98cb099088220cc91888e30fe120cebe8883290d78b4459886ea91a70d0c3f1931911a621ac12c9f992632b34424884416132bfe4ab8bac958e2b4e437599092b62184ced8b39952a21e8e1ac87a290d721ac1a197e883c746e52d8486b91a60d0c790407b81c61a657a048d391a61f8c1a1aed96132bfe403d87d142724c6412c95717292b9843a1ac2880f71f4565882d940a2ab448dc807a91a70d0c469aed88957666425548d3a6320965aa887d1273284e448dedd12c423b6490c91591146a4c57788a596742aca5068808286871fa498c9f997632ca641a188991236234c3f182590a2227055008c5910d66fe403cb3d931a2078c345893b2e110cee0f180788687246c46987e326327e6566887e97632ca657fc8441613231641a1b28902d201e4eac98d103c61e8cc84949962410d0e3f493193f32ec6594c87e311a6246c220bcd918b2c2657fcacd1068601e44d881e30d160cec309434392364c643f188d359a27e65d8c87e96532bfe584c83435cc2a3e42208c5906a2b2c59dc889334b2a00598886eb03c67764eb8b49923b200643998cb90bc6e3c42c5af988bc7178c4994733c162b404a604933adb25485d1445e38b16acc21c5d4f900310d0e3f493193f32ec6594c8d015cc22585d64486ba6327e643f4bb19653221aa351e3890f61246e48d88d30fc64c64fcc87e911320965d8c8c3165322704351847b6fe21a641a1b49967b21a2a351f2991862918248dc8d30fd24c64fccbb196532096444caff908f61a6403c48f39146b662469d3194c82234c3f493193f32ec64479aaf964a21f8c4e0ae611a02246c351825976520e2d19487e129822aa584088ab1bb2c2e4cec8863c7b262021c5d3193f32ec6594489c107161fa5928aaf954026424a2898d15cc2218c3b885e28d474c6412c86a374b21f8c46987e964a2abe498c9f997632))) (q (q (ReplayFast.packedGroup 6 0x18e2475ee6111d5244f730adb13ab20bec47547d38fa6b662335c7a30666bcc43f188d33f324c6412c851142c2b1c43359351435210a51c0b0b10922a9e4e38a3691bf2244c9d8466bde620d0d69c93190f460ccc12ca2613f3214e5c34a8a91bb22cc436d866b3b6275a56a4a8b15b6209e431c4333de620ccc3d187e33f324c640f9b1d176520964d688f111cf26764eac84911156b984a40a0b11fe2bda20f9c2030665216e358bd195fe2496565c83b1044287c5c18a3a167829e82101c2035e621e8d13088d306861f8cfcc931904b2304442d851126e207cc3f99351435235c41218ec114022aa569ca5d11065080f79887a344c21f8c46983433f324c6496898d904b2e524c84b2c91822144442d820308522aa49b893510f06a18429cbc7150124ec58cc877310f10c6fbcc84f88fe722643f943338f464c64fcc82590a228984199831b5e620d0c46987e310b607cc920ad3958e2226523093510922090ca6899d9367223edbec41f3bb622a04cecadb10922ce65d18a1a891f766c4175485b8f464c64fcc82590a22898579887e311a60d0d890b4f135a266c4cec9d590922d585638ad3910b61b6a199c31b0f46bcc41a187e311a67e6498c92d131b20964288957172926424214826326a214e444cba3158e21b6cad8b39933620bacd6899d93ab2216e42d8389066682c2175c71b10b124ef16cb41886377e65d94931904b21e8d1308e791e22bcc41a187e311a60c6c49d92415a72b1c502883d148c2124483c99d935a2776411089912c120c4a49dddb1150267656d884910396ce6218ddf9976524b44c6cb9490426b9843a184911bf267641c49ad14ba2a744e4c831b0ef620ce9d8adf958e10c6f768983906351e8e3d188331276bcc4175a91111f6234cfcc931904b230c50b081f358e2be641a8883910d61a65c0ca50971e23de516c90c890d70bad798883310d60d0cc6c92d126320c8e41582588f470bad798883310d60d0cc6c92d10fc6234cfcc93192472726412c86991e221e8c5d04833de620d0c98c9f9905d620cc3f1832311a60964618a16158e2b4e40f98c110af66f02419ef3111a60d0c3f19f992632096461888332632bcc4175825918623044191857b11a60d0cfcc81fb03d6224dd0c9db115022265d18821158e2ce643e18c1979d2a185d34b2314161076fa88bd1975b2aa020f5d3195e620bac12c8c31182215ec469834303f61fc4920a5d96912e0643848aa935a24dc5930807178e282c2191c2eb5e62234c1a19f9926323c4473cb1d104b2c484d68b8190f4611ea2bdc2eb5e621f8c46983433f324c6496898d904b230c42bd832342c24c249a498d925a2038a0f9df9961c2224a2bdd3193f32096461882eb5e6230441a198d925a2234c3f1882b0d32e064e4c9ad124725e449b8b5d10af601c548cb37903e62804119824326a214e444c887958e207ac9d8457b892282c572ca46110f2b1c4dac871164c207cc0f5fc710ef50bae49daed926327e6417581eb1662e1a48d0af3111a61f8d4a4a1a904b20d0c2bd87594bb239c40ed80e15a72228a175c1db5e620d0d09c88d30fc627a579888d334324c64fccaf310fc60d0c4698e7904b220cc0ed81eb05d69062419f7f15a7220cd35442ebde621f8dae0b7a126327e644698f111cf20e052ec83430fe2ba0498c9f995e62234c3f18f111cf20e052ec83430fe2e86509ca9c12632096473c8f115e620d0c920a14925f211ea0edc93b5db2bcc41a198d925a207ac46987e33f324c6412c8c31064620ac34cb819393206a48ecb5091127bcc43f188d333910c8e98c82591862bcc41a198d925a2038ce9442fbb3620bea0f5d31904b207ac191af3111a60d0cfcc93191126dfc5d0c8c310fe297651f892310e12076c11182eb5a91224e49daed9186207ac191af310fc6234c1a19f992632224d0b0ac715a720e2d2d04893986207ad798834311a67e6498c8f11112620cc23d489388f60e2f79888d306867e6498caaf90f460e2d63841eba632096419181fb9862bcc446983430fc67e6498c81fb6fe2e8643f8a5d947e21c2411182eb48c201efd9cac7085d71245800877b58e2c54560041fba6327e6579887e318620d0c0fdb00903f630c579883433f324c644159db10c861665d1893d90212ce620fddf992632bcc41a188d31066124429c8c3111f620ac2904323a6320964618af310686636496888d30fc67e6498c832311f620ac34cb81916426b44e4c99b153a207ec29c849126a27164ef041fbeac2b1c5d9c975918b207ed380885901e28ca4e2c82ea8647bcc446983433f324c641918c315e620d0c968893b11a67e6498c86997032bb645909ad13932d34456ca9d1470285856a4866b58e10c8ec6c92d13212e5247c087a35a9124ef79887e311a67e6498caa1911f624ec191807b1662e1a48d0a949435248e412c8483393101ee98c82590646bcc41a1893b31b24b4550c88fb3f324c6403d853964a2e8c5454ac71722207acbacbb3883d7076c0f5b39880f730c449d83235e620d0cc6c92d1543223ec3f188d33f324c642bd97591742abe585887a358e28da434c9c992a321dea191d31904b20c8d798aa1911f630c459888d30fc67e65c3491a16b02a465860a98143520d0c49d98d925a2642434c868b67b27262191ef31068624ec968aa1911f6) (ReplayFast.packedGroup 6 0x4c6445d46738f964c6412c8c310ad619cd30848bbd8e21e2516888bb4972e4442d14673c2720bac33986335972410576cb5510a821f450acb2b11b52e4c405d46338ce60bac98c87cb04b24e6431995710d3272648ec85fb07a2bca52088883d222434487888a08c6719cc78cb3390f964c64fcc825918626364968856b7292cb2595c8633448119ce17587cb59d118ce91ca1611056b1c21add3992ae20d6d838482ba47230c4c6c92d17292cb24214a58126a214e4c2ca8a970d292e5c88905907723064ef4882b673285a42dddd5935a10d6e95cb2b106b503ee92c80fb4e22bde46bc85bb6a711e8e5ac96e88f9790643e587a305d6e4223d1c7cb0f46074c16cadb93432cb65624b5508f471f2c3d1b3b9427234256dcacb1316218cdd7847a3c2721f2c96898d95ba2678498c87a35b7219cc66847a385b231456e899e13f324c6595ca33904b2b1c43d188bb34328e04b88b2d906e51f2e3e5a41885b7a3e4934af6887e756e4894bc1900a20fcdcac47cb8f960bac16d88830ba61d0576c931936127764fcc825969e26b44ed8b8192482b4e563883d111b5174e2e982db0f960bac441931925a2636412c8c3101863bc4d0c8f19080677643d9aed88e77c2642b5931934b2562598884416852e1c57e447b3d9624c6412c8c3101861ecc8404403e1327e6498c82591862030c8ec856b5db21ecd69045d385b61f2c17588830fa213c42e94293c06254c4278bcb13aa2ec849dc9cf13ff2c7e4149a83936e1174e2b5aac09107a38509c882126324aa498c92d131b2096461880c300211ece61887b301c51f2fd7087cb03a617a23e5c2db03a64da40e9931904b24e648b4931904b230c4c6c92d16672030c7788c3101c606ec3d99ad13ef28ca402ca9d16041030e65080e2826766650ac82837ab20d4409940d3c2b2cac42a542dbc8320b6c069856b69f23c65ae0812b40a1034e06982db0ad64c6417580c304b21444ab8b9490c52bb6554c9b4911061f2a061d3190fa213c4d0cacb15ff2c26412caad12ae2aae5ca483995cc2de84ac440d385b6034c06185415db1030e78cb5c17141034e16d856b05d6cce498c80d304b21444ab8b9490c521f2d76c40d3e7727e643e884f142b2cac406980c30ba632e4324840356610bae2b5b4f885b70b6dd70467384b26964ab8a3810ce51a8efcc931944c238856388e791e2237c573042db83a64c6416d86a305b209642b495715a724904ed8a4192632314568885696bb28ce599c9f995db20bac37586f35322bc451b491d92fb21cea175e3392b6237c59ccb5811a0271c4bb882eb0c7275642519de943b2208a39dc39909f250652a046a385b6074c16ca1390d465f44ed8873b0cd6048d76c466b8cd6196d20c473be6721cecad8856b3f324c659ccb5d9746224edabc831b0246966218df7a140511cef99c87aa927756c449db3988f5756c42b59f992632ce65aecba310f565be449dabf13df2c1e439d81ca927756c41e493111be234040e587913df212e2351df9926320964ab892415a721a8d638465bef42196c49da0288d47b44599c83d10d469065bd0b32906351b6efcc931904b255c4920ad3951b20f2216df3390ad64c6496898d905b60b6519cad116bb209643d185692ae21b6d4c8aa791c4264251c0a3695e2218a4eb4826369a2ad64e38a8b11de20bac078b0b96332d3c4e5887715ac2436216dd8d925a2074cfcc931905b2906595c82590cb61444ab88c5105b6acc23e5ea9936926b44e2c9cb08cb7b2e432d466bb5729de4a70a6908f477e6498cb5d904b23144ab882db8f5664222b5ef310ad60b6c3d1866b0f961f8c1a188d310a67064d0cb3b942721c2c031ab31006617c4594470bc27211a4598b5790eb61c2a429c56b05b61e8c98caf3110a60964ab8866b0fc60d0d09c88d3248275c546c97e11076bcc41a187e30f464c6412c9571248275c42b582db0cd6cee509c97e100c600ca0f1d99903c5232fc94aad08ad71f8d02842dbde62074a41dd99910762ac23e5ef3111a61f2cd0c483babb2c06441d47cb8cd65c45ca0b2b880675c456e88033156264c580c8a3148a119ae335aed88fc71f8d79887a306864c6412c85112ae21f2a3f1c8535e620d0cc6c92d10cd61e8c3f188d33f324c6412c85112ae2e525964842905b614e4248935129a248e42b5b3990386188c465456bc2d2cfc42b542dbe5927e652308ba158e2e8c416d86db2b62158d9cc4853de621f8c1a188d30cd6214c3d1931904b255c428887cb48326865ae081c15db11f2efcc92d131b2e52596482130f96b98557ca381616212443a1ac7138e28da46fc877b617277a23e5c53964a21f2c03d4853a632096498c866b0f46bcc43f188d306861444ab888533f320ccd76cbb0134310ccf09cb9495db2b985d108491483241e596c822090a719ad798834311a63c4509c88536f42bb64480ba211282d022335c66b0f460ccd79887e3263209641018f111cf2c7441b189128cd71e8c199af310fc64c6433582591e2239e448999d9116662051c048b38f460ccc335931904b2bcc43f18f111cf2244ccec9f9929a20bec6fc83435cc2bda46ec88b3053290c4d68a9d154b221ed85c886291670ccc3d193195e621f8c33582591e2239e4489ae6144c267645408e2092277e642488913116643644758ad94a22)) (q (ReplayFast.packedGroup 6 0x20acd0cacb153c2d3e43b195710d32e064650b5513ef2c7c5be4a15921e2d5e5d2c859b75621a44e8847638ad6d3e4fccacb153c24c6412c8c3120526365098b9491592082c2cc92593f324c643b1ab3142b21b450a885537aa274441e8b27158e281a41a883017832a1e2415d02926327e6412c98d924b284c509c9a1900524e64ab8882b6aa10a2ee4c89b145e100ce98c8259186200cd95c828b677222ed3949589613248c5350847a9177168cd0c428b8b460a2cd0c8080851700cc339828b0b4684e445db551051600cc3e5b2b934b2442498cb09904b230c4ac48d010f229ca4918a6a15cc219cd09c856b3f32078c4019a590c064904ed8b3995b6253459889bb172e2bda525caa3162c2c1e533c4603da720a6546c87693ef20f25518aeb95b620ee4491af68900784e440192413b62ce65e2495b10c06b1c2401e1395a72a36563883c90c070f44301b1b91006e0e20f1c1e354a122ee35881e38872078a019c28b1e324c643e585a304b230c49cc8673543284e42b592d131b2cae4019b3b91176232d658ab210d32726439d891b2db1232e61888cb0f6122ee019b3b90f9619cc2d1828b657263649688f19263209646189399543284e42b59f994b22ac8434cb81939325e4445d826b0e7620ae48d87d084d73c650b0b8b942b243c563883513b7284442dcb1f12a32a2a51b4a991435122eebc891d9263233c5dac859b2b120f4445d40338b46cae401987490f966364968828b1e324c642d1825918624e64339aa190ad67e64ab8990956429ca491c8f1119e22e84e4ca15955f21d8caecac7155b20d4400940338f9619cc145b2b91e324c6412c8c31543215acc34428bf5c2168e3398d490ce61f2c2d1a13905d659822d1d3190b460962069d99901a5168e2d182eb27320a2c33987cb4272cee4a789f99263200cd63883d12e22018caa4826a80670d459dca05100c600cd0ac812b3372ce42145c5a30ce61f2c98c92d131b20964618828b1056030c46593193f3209646188f192e22cce42b5a16158e2220c9a88ba10bb28e054c880e348d25644e38a3690d32e0643ec90394322a8a4e4c9dd92a32d7e2441d3193f320964618b33942c2b1c41a893995152038c34cb81939325e44a8cb1f1110632441ad4883eef25b645f8ac4881874e65618ac4919222fc5a0ca9792472030a415c28b0f964c6412c8c3131b24b442b5b2f11056232e91c9c990d32038a415c56b03b21f2c98c9f9904b230c4c6c92d10b463c6599c867305728584d54ac716ae2030c778882b7032c7c4a8ca8a946d2a6445d0428be572168c78c93193f321f2c12c95717292960421498d925a2cb2461886732e22cce550c856b4a5248e4788884117428e04ac8ab5938e286441d89dd920f20a2c8e845a38ce684e42d1acb92e224d822d1c1d30b460b6498c87cb04b24e6568890290ce6b74446597116a22bfc48688bf121e2220a1b9e07113b1168e3e582d920524c6412c957118a2b445aec86735ba260a42b4ad39248276c446597113f324c657f88bf10b4656c41b9b3988b471bac1b9a380850766650ac82828ce7bb6433987cb0ad64c6412c8c310b461b6c0e5830357d293e5c0cb4f169a2804598888c305f10c0e2d19a188397072c1819f9926321ac40958133087216e41598f88839733c4181ebe949f24a8236dfae10b471f2c2d1867342721b6cbe89db11502d3c58e883030f570bad56886a340a10c0f65cb4f13bb28645d6ca13103a60c0daa88c513f320845a78b339263209646188c110a821ead6d8b3990396070d61c86195ed2b1c49e8a99154f2e9c578890596ba2336236dc5a359724c643e58259426219cc2b586db057655c5c0c9ad13bb2c7440eda19175b207641c886a3887204aa15dc5a305d64105aa89f990b46150498c86db05d6b2e433982bb58e20f459608421197206adc1c81334d210aee2d1854126321b6c1758259186219cd09c83515a720fc471082bb263209649cc9f99333285640958133093210e50a896d90d469a4215decb9667284c58dca1590576e0e46f886a35cc2216c18882517262b5c5be8bd288db7168d65c931904b219cd09c81d306061b6dc0c9ad13bb20885c988da88db7168d65c93193f32096461886732482b4e563883d15522cb0448885990db6acc2181d041597262c539885410db2cac46d4b931236208851fc849a8b474c64fcc87cb0b46096461886730ad60c0c26ca1d135b22e456dcacb161329ca4ac49a596df2c3e468084390f2218cced8b3997892210a319d2314d422e442b584d93f324c64920ad391087b1c41e88603b332180a181d3190f96168c12c867329221f2c2d1856b6b424c64fcc87cb0b4609649cc86730ad65ca2285d9590a15220fcacbc192b71168e33987cb0ad6168d99c888309b290a59784883a6320964ab893996672bca4441a4288b47168d76c8f1926327e6412c8c31667219cc3e58c110606b50498c9f9904b230c599cad3958e20f4444ca16155f2c74468082a905d6128e8ec85fa86074c64fcc8259273215ad978bd195e521504099b4188b47bb642d19db12fa24c64fcc82591862cce43e5b4f10422c74595ca16158e20b6462883035e2241651b4a99109461baa181d3193f32b1c41088c110de60c0c42186ea8b474c64339a0888e779ca57e4b5d10e7522eed2cb0993f32) (q (ReplayFast.packedGroup 6 0x78c019af510d3519ae2dc99f955b1120e2418823b3f2acc2241c3b30fa11a6e368a0690602f0657bc8ac085570e44dbc96d88d870ecdaa886c30065216e155885a8d876de43e843b390160ecc361869b17911b0e40586c3076665a213dfcb907211b0e1d9880b113653c4019af512c821b0dc7096012712246e98c8259186200cc6288231467215a57889c9954f21bcc34cbcb908f51b0e40583b32c82b7458d083b310161b0c520a1596f111b0e16ca13902e751a595c46f3a6323145aec823128d28ce42b4af1125a21bcc37543b39016226ca7880335ea21a6c76c83b3603205cc35c9af90d86246c13d43b390161a6c76c9219677200cd7a8889b51120ecc34da8408767226c34d8ed92432202ca78803344111a6e34db5510066bc8234dc80b0066bd44fcc93190d36b7449d4a2d963428ae4c44a13976320d4486483b34af25f84874469bbf32d9e440593194cb21a6c52c97794af24ea58d0a1390132ec641a8b299076643a55a882594ce222646189d710dd51a6efcc80334081202e3d9880b0d3600cc76caf516032a1a435c891b88f217c51ac89d890171a6d9dc80333f324c6440588db04b230c49cc891b42720265d8c80791132ca64241480b8d3600ccab0469b8066174d7a8add145b2c68515c869b10162884c448652901700cc2e9add1634284e5b3c889b3f324c6404cbb19653209644059bf91862226491cb85943511ecf090803285d73b656e882eb2c42c065e50a4990d710a4e41c93c12e22b745114bca10525100ecfc8d516ae10ace159af1891b7a9446a8b8388ba7186c0ecbcb94df11b2e365ad8941a25942175edd12c42f28524c9aa954823b648ac82eb14a23a64b38ab5140510a4f034883934429c447bca2288d77bc449c89db88ea748e4118baf08b07160c35c4603d2e2180a3edea790fb5190e30086428de7a5c437946c3a4321b0a401d2191005210f0a888429197986446544c3b1f2130a0e5fad903950dcf4b8a8a880874cc402140fbd2e2e1a2135d15904d51d8f2c887628697c1641a54153a2e2054a369e8f10da50eaf0388fb92862d4c52b896d08d8746e4401f9694e324c044dc880282676ee57f840bbaf2221e2195d4590655130f0fc84c289f7b74515c84fb09962b056b88b7167a2e3644ec80eb9f7203aa44dc89b4831216fbbc99f911e1226e44d885b65b208e5684485b9136216c05d8133427200cc361a3a95ea20eac0ecadd12c6267e4630ad690c651b0e019a3a936f2cee436184628267428444d40bb90b600cc05d99f92c623c6532c813328d203ec0058373054502eefcc8f194cb202edab880fb0ea6d06205dc0330d8613c4fcc87536f42ecc2361ef510756af85e5c86c290b700cd7988d51026505cf80c81729137226c019bcb933f235457a8885b65b207e550c80bb132233c42dca6e142b280052a086ba8177226c019bcb933f235457a8885b0176b2c414940bb83f2bc6436ca731400295049904293847207e415c96d9072295050aca0011db21aee461b21914a1216e44d80331aa267e5e5c80335ea2216c1d587d109e2b285a3cbb3135e21aec1c88c8959620a4a35dd2191db22d8435dbb1119f10eafab883ab03b1216e36c83ab4e61142f8acabd10a1518cf37c9a394d21226e019af5111360b64099863310b606e40fc8843ca8201a50ac9d108c67ab64049b8e9055623c242def514cb298851d4b041053504ce09986c38d869be20edc5b9347233c2159c1714e61226e019889b05661b0d37c82290577b2c4d4c46c3dba2bd4430d9a394d223b64b1081f940024b849d042b3e672bd4409982b3037207e5000a54100d21b0d8fca7b910728ae517042b3dea2988532cb04104520aca0e1f1b936f2d442159c2b336f29002159ecb12db104ce099abe108c63185000a1088267af842318373a4328ae57c095a179e231844808d2170c10eae76c92192c420eacbbc837291879504e884303857268e4b6c44638346118a1b9e93111f24b847dc89d906f233e2405df992632202c2208c58913700cd7a8aa1932e28ae531086d936f29cc490c9811764224049a08d212cb2226d000ab5106e656820e5f15966a256e2169c2d32751046f57c811a81f7b74407d427bd48209ec47c83e8823737c408d44fba1e213ea36dc3015ef242453d4435b93621dc231dcdf10c75202e405807888e771442394883bff283e4061db9936e10cefca4833b1411180e98cac7102928b4569c860284d70b447dc912883279264d7c819287e709649cc83f28e770ca56b848cbe1e22b449884603d3221baa049d0d142b243c53744283c2b20a0d95880929007074538841e3a77268a22b5ca3116a2ce423d5eff15a2262c20e9d0d1510243c52a09ff88aa73fc41dc40338066154c0e9acb10f5500ce019ba1103a600cdc2441d38066154c0e9856b40a21fa41e888bb69f1074e019ba1103a66862251f8b13b71074e01987e93f324c6412c8c317632ca640e9920885d75c450b883390d36bbe467c95597941154e019855305d61fa41e884a337f1154e0198553742103eea98bb314132174407d45538066f3822cdcee14ef11d8fc10a41891778564cccbd5890570f4594847cbf5b2434428546738ef212222d1d3190ad100ce01985a30ce61f2d09c882b211222ed658a051458120ae92cadd1427215ac98c825975c2) (ReplayFast.packedGroup 6 0x9ca57dc48a39aa265c4cccb4a109563d4421c88a33531220f78ca6f90956046c21c82b88d47736401988c30ca6ace414d880b0fa6cee57a890d10d4665c50ac828311051a8e08d82d90d46ab4208dd3191e22046c485480bd672c0657a880b35fc265c5d788d515e32064c2788cf939e2b2c5388a88113211f4eb18adf14ef21f4c6a887515282b2c5a18466bf2b2f065e9cb5e14e210a6ee0c865339b2acc43f5e339652251a40199d191be203edaec87ea89877e64a34a3396522b4e498c80334ef27464261a2d10f67d34487044c3cef264246f8ac888ca7230c2a488391186c064019af510ca622e426189d905a28b6435c46538ca620e4461b0190066bd443d982d105362ae516c98e88f6720e4019af5109962762215fa1962422a04215941085373ee59c440b3b5e212aa329c0331186c0657a8865368d202c433446538066bd44461883904d6194c4744933e1f2064d1d048c3918624cc16c48c3918602ccd0c829b00661ecc461a3390cd623cc405466b8cd6410400540b38536230c3d982ab006602cc33590d175b200cd7a8931907e502ce44d80b365220d4414d88c30f660aac019af516cf220e42e5b4310b36eb6486887cb34623ee5aec8c510e76b1622e5f29106a23b85b3c87e95a725b849cc87cb16b2d76462886eb0c06a64553cb4d146d2bc4482cb4f08537230c05987b312664c64019875b0146216c14db6790b96ca443f483515a72d76462886eb54f2bc44798812b0026c1c2095db791fa2004ebdc81793592004a2e5c85b07a28ce50f482a2918724cc4d442ab9136bb6239ddc212b22180a499c7b311778564ccc9f990066bd4498c8259273212641a8ac7107a222ea329c4cb0ca5242f8e88e79121502ce019a121016624cdd704673edf2b6e4d6c44838906acc2059c93301662ee40e98673006502ce05993f1126600cc39d8673814619cd68882aa816700cd7a8ad710362074c42da1b93fb202cc46194190b96d0252bca87892676664d78893302f604acccc80335ea2118c201883903b6176d6b8816b0315176e0198463080623cc2ed41dbb3320d4441595508bb720e57a893f10bb524ce019893303b6100cd789999125645e506cad712aa2016c9bca4f15962cd65270830280b700cc20184631072bd45c4c85da92576664d78821892676bc4095458be032d1a22f1eb317972d5420a1c6f949b2b1e500c48b3f97222ca365c6cb02851cce99895508657516419546fbd2e21bea175d15905d5094f4c882528aa707c4bd446f3d2e21bca22dd15908b5090e58c82428d3745c434d40eba43203aa319e39917d101ef59c807a8807100c3194253f672094c2a948a39a326282479cf7911e50a4e0198d588717eb659a89539583123ce479b4e110723c04479c2c9597220e447987191ec2f525a1c838a91e76824479a2d905260b25d6cacb9107222e5010b3d10262574562ca2913462228cec048f3859220e445cac9915e20e2e0e5ad70914722e50dc8368861795e455c830a8f8741c479c8eb1033634c449c41eba66214cd5dc81ea8107020c1d4472b8e361caa449d179088507aeec0849883f783659c8457bdeb25364dd4a2d090d74cc4140445b8672116a391c72309d523eeeccad808ee77264dfc82990ab11e0f0dcab793b7120cea4c9ba88b9786442e589888227044da484413ab62cfa42094243bb320a223f9dcb9051122aed1c803288374c4420db5f08a0743e42814723966244c4964b3e92ed28da51ecaa7968b21c8a275c033226213ad5f8b4610eb28b44e38b260865737e41958979416113af66c860112475d64491b2608e87aee582c8533266213ac3a141f383e29102475c033533121ee44d8e5891673ba57888f7154f211421b1c21931e2a16240ddc111035188e83886229227766403d4203e0b23ac551c80d88a87150c3bd4333b97245c5358bb5108161aac3a1469bb9721a6a03dc4791562c065d5c877b02a622423bdc89b1ab11d0e1f1ad708ac76c4474483710c473ce48b88eb080a78d44029474b9f321d2a41dc379067227623aded9936f26fc2385ed9933f29de2429da9933f25b62469d97133f21b62129c2530f211b0e361831a8ed7c9443b5459b8b362a621a1fa5923a11f8f964831b2f421b0a35dc35107e21aea131d8d937f11e6e7bca9308df71bec3cd431ba3a2256575c810092773dc4345465bf5e2cf6517844f38eb211a41c9abf08a177e25034469bcd622ac2085c9b160e10b4fd6082d28207b4a408146f3d5f2af020f1ed795b22276237de4b10df50ecf1288098812738c4ae8a67090178ce595c46c3e7e2f344ef4489b91361b0c40580930766078c019880b0d86226c820800b21a2486437999f932e25404628a3396bb22fc408586028de77e641d981e30066202c361889b2082002c868921926329a4436ca3395a2215a4b6c9d1917e2042d16844fb806613eccfcb8390de665c227df1b912361b62241d9f90fa1226e36192190766202d798889b0066a86424181e30cd6002cfcc931934b256259dcb0995ff29ca427d89110d36762428584f28d37c2657fc8d016772696427d80335ea27e6498cac4149920965988939908f641e5d0c95b970820464279450bf082e8643dd44fbaff26ec5a1441e38066bd44361880b1072078c90c850b09f5120e019848310161b0c019af511072))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa496883728aa745c580c8f39156243e522c89d907768d642a9441bd7e2106a2e5c9d9067285c56d086a972d1148f6b8b1590a450fce12c86996bb2038a331c1531e7245c42c986629217164c55844abf4b2866209dd7792c321b2e0c189d88cd7b8e5d984423f432108c54043e3c83281444d8b7c93931060e7dc82d122b2a4c21c5c8f306f5090e4688db14892090a369d06902f645e58ac80a16ab2c9a555ca7d96a021b4c1c5a6f091f711e42f883ba848745c4121893911f60eec4f84663d772c1647588d3106e2500433181835ae2eac4ee883e28407aee582c8eb154720dc4a0084cb173285441018183756107ef5dc852303f512ce79c92790966164c0a9866a8167cf057384913a8920c8501c907122e21f4c5d4984946629ac471889131e721f0c2fc96810166ce44a88b0d179525684365b4808d471a8c968813b00f105ce41c81729107220cd0c411b8a8268620e9c1d3343101ce0399a188c7718ecd0c48bb91766862479c8f334310e2e1c59a1885d70bacd0c46cbe6721b2a0e5c1cb3431180f99cb4c08b1763e42c5452bb1f214aa1b9d13100665b841b9b29118620c8da68860345a10c8e98c8b216fb209c4191413ba26265e4351b4f131a204ea141e0f125a201e2351da5932f28045a789ad14462f4c401888194702b985a14b0311c41220e0a8bd1179311f4ebcca1f105e63ce4910466ba0e29722059c9d90b2602ca499f41956d29462349e6795322c4643494163cb92488517c8e315b22058a2f5c831276115ee61c857a8a7786244ec45439136a6620f1dd911b32078a049e3391ab120cf84caff910e220ca46dcb3948f1078e24cb36103c6d3621d9d8d907650b0f6dc837b86f66862115c89b72a1122e3e89a190916cb64161822a8917686412987d10916be84e4494e08917b2e492c95315f4253856e4978923923125bccbd117812772514ca499091657c446d809339f28d4401983f88127844543891f922b2022531ca1990126c1444704073cee20882315d6f10ab218adbc8425384a601cc0a5c8c31ab1194e461985080e745c4039ad714232c522039f4b900e5126e8ac849a8897230dca842538fa2094ca98978110d22762129c2530896194d6dc9a190296b722225cb511c6217e4ccc91790a96112c2b546538ca60cc234dce3175721a6a129f01922e2094c2a19b112a623ce4744a0290f7214ea1e1fb5139729b4234dda790d35094ec7cabb907c5150f80c854309e2cac424d8253078617ad31c46739136e3c2405e3510e65074f0ac81d284372ce427147eb96921dca221c299393115ce2b98443386107ee9988533577207ed6b844c3b4b2d3c5118aff904b280459709ad10f4767642f9f8190845116ed0c88f337e11fcf5dc817922e292259c8840b60a2b5c2121c2430fe62762219e9d908651ece9d498508c773ea5250a3e08587cb64b8882c325c1140e8b885028f17dec43c548a3af423284e4c83cb1036a184105b5c9282230c42cc42539772094a381d33131e21c0a1e1cbb9078514ef9e0a7208327aa64d904583a6620862059e4d169b121ce998817b5922156e31893310ab5128e7dc84a35261034e2c983e2889763e55784253d7a27fe21b9c03364a203ec1b9b2913a32094a2f5cbb90bd50f4e99883d28a07140c1dd401bda323544598801a8ae745e4e1840bb846202ea159c89b30a1180ee8c86029177eb64158b891705220e582ca2b121a23744c74404be0b220e47bc804a82e73de58ac95b88d77bf448f8ae710751230e019af511186c06435d817345b27e220b9c6bb0ca6230d80c80335ea28b65a348e416342232509ca06902e5194e35d86531186c064019af512632226cfcc88bb0566666516c98a90d7215cde78835108962ac245dc8bb05b11aee01986530bc510ae0198a8108560a6e13894108ca7230d80c80335ea29964329829b0d76666406988734ef202cc2c19f8090e71aec46193193f3221cc0c988c30ca6034c29da6f90d763c64019a139114514ee45d86ba8b073ee4168858281a700cc6a886bb11864c6412c939901a6d3e2439fb1906a26b2443946bb80661aec6a8853b0536230d7a8863b40d2d3e43d992593f0209ac22d80b10be61f023d9ef5104c218ef80c9cf13f12126d1acb27104d6276235dc653566114ee32980330a763544cb89ab94672064c14d88c36032bd44a34b2914272b444d4c86bb13b28d6431d46bbc272c0647dc862123b21aea31de0290d725f64028a1a16fb110ee9b8843a8a7714ed978af190326230cb18b3b90ca69be519c931900667e64215b2913a32d764628a2d10f6618ea29dc1931186c06429dba5909e262643d182d9118658c59dc819308560a6c3299cd909861fac4eca51946b24944798ab0140511fae215803346721fac7a8a7391e62086dbf4881a8987130c54c453b918600cd7a8845b053614ec4ec47a384d6434483c8fb90066bd442788c713b720d443d185a31322ba256f841938ca6230c019af511136064a14dc8c30066bd4498c829b24b2586559ca65140d273c424db271359244a214df2b91186194c019af5111360a6c0c9ef991aa213640c9880b6df2b444339893375b24344335480ba6326b24069429bd672230c329b3b92c6200cce6c829b10161f4c45188830d460a0c08dab3939b20b6467484aa8507cee4019a73955b2) (ReplayFast.packedGroup 6 0x100c79c807b6132bfe42a587334d220aecfe4843911e2156c4f54733b4b241c520491d90e660f443c48e692fb2e44500487d14cd2272d3e4454b80f6bb624ddc40322e23ce44ddb0190256152c25d9279120616c421cacb1077621ad4bc49bba04201ed980a4f93682100c4dd806b13d717ec4edc3035ae10f8e1f189a886b7be441ad43e387c6276c040963134b284c499885cb46c296653bc84c34022526584caff940120f443b195508b9741c42e543e38102100c2c1c7d10b068e652c883e32d41278e009851a93b74cc4305b2b88b97b7440949ce90b95274ec0093e95861272f3a899808b37166ce9c9d0093875a45af849bbe8323e2561849b38ef6bb624a1f0495d821825a949c2904d235044a1b069218118ae6089bf916927044e4c82995592a18525cb1d936a2c4651ec862b310126af030941115023145aec818b0be5268e11883c319a11eefaec87ba9337e824e1449938a36aaa5568498b806639624c1e1b1063243024bde98934a20c2586c4523a2e2a484bcc8db1328102ce8388f392a62158c744a02957721ee4059494392867702021c4392042c0648b8812b1206100cfd8808b0a9676045a89a7910d6030a289c51300d6b5c203dd44900f623ec8b88f395dc20c84bf0b23938822d0501cadd1129271a57d48d310086148a4a1c3db14329c45d0490c090d7f0e458c886a8ba748a52ac948892a7174c4a9495bc572256d654a2e92cb2f064031ac9892b7b2a44ada2e925b2f0646d88db95212b5c53f084c11285030e86080c36a9125ce698808a92d7138d658aff092c7f145eac495befa2c2a45844953af8243024a5f5311c6204acbe0b30922320ba4888a19890975f656b4409b8406862404d4803afb208e43c08d211d225484aac88037451204f1a887fba3b2036d150460bc6a2f5648bc840341b2b5c42998db93a12c7a5db88e48928740046644453d572114a481c4030256d362181dd4162b232a202dc10b40d24005aa4492b8806d5220c5c8b3082605af730881a8bb722e5174a87883b70144c40432386460aaa039ef315aa107af798a6b882172ee5a7c43dbc6e2d3e2369c1b169f1174f7d8b4f888078565a7c446baf72d3e2031e15169f117ee878b4f8805791c5a7c48b3ab6222ca27dc8c309f510ae21582aa83f74cc40fd436b8a620daa1b1c4e347911fce59082aa8cd780c433544b3a2e212ca101c1f10405220f76088828897138c16c412be562d3e2189f2295db2ba8444d8d593622118576c83130fa2d3e444d8f194c1281441bda4e88627bb6575083c30401198f554aea17a110f0e8ec83c30cc60c4c09583c300c1198f254a56905b204ac8ec83c314529fa5914866307c2d6c5db8a06908966fa4d2888f37272236487cabc944e2230ca8887f31ab1198e46186631ab104ce3a9813331610f0e1e1836324c10f0e1b19a81025623cc8ecb2295bd292a41b1d1d90296d482095c12b3772ab44a7891d9025608c41b1a05124b228a40a58f394232d2e56b886712e0281a4cd0a45949c28724434880928f274c41e14363825608c5028925906c65aa41b1812b24b24765914b4f91452acc40158a610aa23644df48d51348200ccad4402b8256c8a41b18a2923b2aa841f0a0690ac2694446ca45921f22764461802b1ab1112e79c814a86c79484095c12b69f20b641b1a0515662112d1a8b7d1713235656b885896aa25164019444ba4b29404604ae31663271a40a5412b85b204ac6d0990123b2112d6b8b8990bf5112e92c91d96452ab8588880a17aa20b851a886916822112ca94412b85b20d8c095a8a1713264048ecad7100c611aa095d2b923b2e4651a49ff95ea281440198c2086c7476491c97914612ab4542cb2295052032576085e30066356499883628137026c4ec41d3b3f200ca01dcd510065138e27180a90076074c01992e15ea2210e908aed93bb2892524c9ca114a1074e01d87d103a622ada7c41d38152d40401d81d31086216c01944e389c60285154a821025672a2271c12b52020284250a2a92c625c8483084e28257032576092e95db2028510884e3eaa200ec01998608e7782e43cc421bd20235e201dc03b1ab241c4a20821b42b21cec27186315ae2ab845c48aa144928a64095473be212510201dc03b39b235644b4873b1ab24cc5eac8d5900761cec2019331167218c42e9ad710da605ec8eca7d907b6bd44c7c810a87b7aee582c83db03d6c9a22e9cd5976d2356401d933102f64764350803b1ab24cc436985d302f647653ec810b00e6f402085c7d10236042ce4c4073ea0201ca201cd5926628122231c5335ae11cee01d8d5941b24cc48bc907110e64764658ad711a621a8523c403b8076356439d863141b2f562009c7f97162ce4239dc73b1ab2b5c5224ba8976d253c400995c90b02032576084635fa2654401d922888c70285db484e34d71004e6ac873b5ae200ec9e4473b9ab28b246ac803b22f21b4deac82194fb2032c39d90710d92bb6400980a11542d565a80b2594de2f0c4838a6513032ce42009d0792a12ab85a888a213692c6e5e809819787220ed9c8473b84329e64050a961154266a592c873a825758e4460473bcca2f0e45a882f313b11f2f5dc86228d0763e508886828b3793e4608b4f15ed22b642e49ae95322d7c2485dbb1375101ee8b88f3900f6242a1b9c2ab42c2)) (q (ReplayFast.packedGroup 6 0x6ca005eed92c62002dc7084fb63a248e5974400bddb258c57b0af516772002c099862b07e6010c3d5462bb16218ac668400bdd82c12576c840321823f25480ae493bb21202159c89b05660bac00540c387b60d0c001af5107c6030d76c894324b2c8a41e186c371c2266cdfca1395692776425080a1741281a5e1080836a72086d85485b29337100c4cdb7d17132b5c59f09c291a8243024cdd2594a02266d4504943cb2258c57b084fb6772250c1f9891b00860fe4a3485a3085637c407cac890045010e118862a87e7f46472c823162024c642159bf905320fca27df8e12c021d2c00598508e9710acb708c3106e5250eb18b3b912861d2cc5840c391360acc5e0800bf97264421edc3430006bd441f1885b60920f6d76c800b10a6c744240400b90b6002c92c86c28017216d824af510016030c469891b33f213ed36c491bf072246cc2843db91360acccfca6d88187100ce14b54907b6030a1a1c34322e2000d7a883e30906010c2a984b312a6178c79cb01920e2c12576087a904d6ce841218c295c910d0f20c83e300060d0c385848313b60a6c4f5a9a10bc527ae700b2b913d6f2e5830429b8e160f8c0018343090641c44ed829b0d86178a14de6595db2cae44f5b3b96512e3841189bf962020a65030829b720127ae78ca4a9226218ad028470b87c61c2c4f5adf10c16272a4f5c3e30e16276d76c80035ea227ac20998b10266ebc58e8ab490d01104e20193310c16104c18192295d2284444a583bb120527ae1f1870b13b6bb641a190710006bd444f598b132e2602568cbcb90d861d2e668a4a90c5527ae20193310c1627aa385c0030e16234a1a1c82300051c2e1f1800310b6c124385af510685000e00182928667bb0582485fb10c268c47dca5f11306b162361f2290bf6c1253c0a0c915c26fa2001c0030d860ccc3e885533921254e79cb56912421aad97cba0912a6b5c2199c7d100860b62361e41907c6000cb18807b1e721b0c199aed90e9610eca5cab316aa2aa64395861288773e25aa8474bda22ab4582485fb0e9628a4bd0a85956d2be4421d9dd9297213a40288502866745c479c90715db20ccd68886936ad21aad6b8b3e11266ab42349d6313572b0c5920ad19651256c4540924935a24dc4e80b5f10d264c42499f22962822a8405083a967826fa2199eed91e3258c479c8333357224cca644333a2e23ce5ab486ab0666b5c2499f0490bf658c54d0874b12669464eec93712972be4428180514cf2c3c42744503dd8268c5e0cae488667cf8408585fb4f020ccdbf090c08d870f8c001963100f61b0a199f22920e2d4e45708f390bf6072c199ae714a911b0f76c86c305b11d2e8b8817908d61d2c7ccb4d948b2140a361dcd910e64a44e648ce880f701ec308891280070a4c001a418939704ac4e5adf08007000c1f186c340a244c44bd88b312e608c5aec8c510316acc24b9c8b342621f44095897323b292a4209c40326620c0c89c4973a26284c43e8812b182200ccdfc9c99382284e414cab493bb225cccb895b10826206d4308213083525ce20193310606e004a008973639122ce01988b30462c404dfc8b4938220a6503094111862108a459c8b302560b6509889ca9167dde436c85fb60920d0e2018873014243048ec9dd9068525ef76c89db0fa11b0e00183e30d868144608897b11666d2554c9ad10e56de047ac937132e272c411886292f42206a395d5b134923d64465872a916725ed25488a39822228a4bdc87323b26fe4e4cab491362c744b5046c3d662814576c800307c61b0c4bd95b1226292a416c8ca12a8222cc269942966f20c6c38d871292f7cea4db4aea150b2d5458248269555225ed700806a89a744c445997a12b6264a4309851152a21804a14831b09a677a2361c00356628144db4887323b23284bd0933108063c6401996a10d021b0ce4c829940c208cc11d95d92822ccc49cc8f111cf2ce45eac8d0167620d441e896b913f1000f20c80035a32acc2001eb3100060f8c39987d1025626ac30583c32c520b65aa884131166d764628816a8c174cc430549ab8066f4644e58cd1468208c4dfc829961d270444d549cb88064cc44f5fd59060718c459c80c367c2b5c2399c00307c61ccd76c89dba0e2ba8409482eb32c210c44ecbc396b111ccfc7886116831000e1f180035a321cca001c3e300061ccfc1c9ab90c221ccd7cc400387c6000c4ed830340a21cce1e1a8e88607a864b188cd17a3208c4e4c9bf9194211cc14cab494a3277642358c516bb2062d61886430bf6c12576081990606b925224ad7093b74cc4439860b23b2a865e8c9bf939320a644d8a5194732f1a5a54b12135a230c40dd4003ddb20f8d95c861080d711ad6e885fb6092f3241d5897b4e224ac590c81f333d125ee0e8897a87c790641f1814b07c601ac095829340a2000c159af9930024fa44784003f972000a445ddd949f20aad76ca9293221000f7fc96311ab20aac98c842b2dc2afa4001888a91f7cba4155441badf2106a035c2935ea2216c03599f905664fa57cc406bcdb24fa415540439e7212ecca491716032010c93c43e3c8320f8c4d449bb9e7212ecca4855322010f8e1f191711e7226ec035b019097649e448188fb008501af7a89021080601ec42d806b13b526ee8b88f3939b2b2c44ddb01919d249e24ddc9bb2042) (ReplayFast.packedGroup 6 0xa865c08b55100c620e5824aec1346256e43fcac591106260d22486d280f70aac225ad1172a2270c03d41cb8686212d908a0510686238c3e881cb543288455dc80631072c1257609a312b720ccc26587f90a75072e42587d10686018c471a2b90896072c23986c9089638058d889c396d2270c01541cb91c6212c225834343c2072c700484bc0a29064425864b2c6205cc471883b0e96356241dc8e3068620ed95c464bc0a205cc4718343109620ec32582a3076623ad4f4875a8767a7a41d9b8114db21d2e3a5923963a223ea1d9d9116ef25b8461883b32472098c22143b3c2c20ecc1b942a3d3d20a8a41dc0634572c8a5174830140d2e82506480a085470a8c4c5484b936605cf028834302e6238d20c88814cb2212c41d82d8909782a516c823162026fe45a495d942720a650308a8100a2e8e5d2c81c91a8231a5010884a82e781440b9812b11c60d0c051ad990136b7c5688a9e937e21d6cda4b7815532048ca689ad133621c6c38988590c5204e2051c8e30686a7a404d87d11822028c118b1012f422d24e08a0f11036a1841c4820b03261eea051cc114e62028d1309b496f02aa64a688f5915026b4438d9cb152323b04500aa31149105cf76ca051068605cc25581e35b320b64df8875b5a22c9e426d847357b1078e3e8834302e6078c09584ab06866da55dc806302161d4c235941155a2110e650868108861f8a235d39908d6b444249a83088d78bc4249c46b0925042e1a1817336d2d54426da8588da71b4c085ad7089b7238d554834302e6ba855dc8063095604ad098846b09b6f06408c851b3b724e65eb0af708a3711ad554aea15ba2018c5ecb5312a42276428dbc390ba65605228a1b11272e8246b0bcc88957026c1a1412b91c60d0d15c812b45b282a50e0aed90956880454cbd1919a208c429583532e925de52bcbc1937f284e56b497d90b56a5e4df480c889570d0c41d812bccb2238c1a1812b00c6026c255b22945d27425ab4830100b6b5c2255f4191532f46466882313982c904e4ca0f13fa2e404dfc44db82e611ad554aea100c68ae426d84cb6af2548428d805116027de533c87ab2bb212aa0b9c063457220e4265817282574024471c34311c604ac0a548e391c60d0c8f088e329e20d0db3c88430616256c201860359626964898a011790200cc98cadb947025b8436c844135d230c584c9b793b12a3e5ac08d0108f60bec38882da8807b2c4d2ca05108061f446ac931947025b841418c317042c264375882b7aa1256e4ad88e30686018cb74953145d2b2a42ed9c496052f0646dca7a9437259656b8a90902169f85984495b91c60d0c4adb2b88617210c4d941e3b6f2d5422edeca97832176a471c34311c682a40f1814b0281078e47196310686d9e40f1830b387223ad4cc93191256562412ca72935d231657dca7392ae20cea495c34306162a64495a6c08617078c471963106860c2d27c84c3415237844e9892b30026f82185c3430556bb649d497d90616192c72c8789012683a2185e0a945d20c2d8c441e38686238c41da6c10686238c41da2d90a568ba4b1881e349f2130cb74483b86a6a8e55dca2d90a5682a499887438e86862441d41e386865284471c8e301a7230c1a180631ab2066e8b8815357721f2c0cd80d31a62078d6b848e38686210c471ad99387223ac2a1a99936f296656dc93193f32b7c44958a9934b21a8cac48259402230c584c9ae96b02d0a4680847b51f21c44a4c82dbbbd23284fe887d947a2824400c82db1621238f6dc834311c624ac42183310066074c051492bc5d2018c201892b6612c9c503486da91c7210c0e982930546238cdbc98010ce69b62471d91105564c64b70abe92b12c2657fc88e283a7210c1a1806303a5210e1a1812bdb720b6404debb900c6100c998809a82e7012cba48d611072018c0759219582227653888b197a82b5c4ea0817283a74fa44d947ab85d2b26543caab109510d0e1a187ab03a604ad34088432c62122d340bb31365219aa0e9edb903a519af340812b0cd64304ee086d336e1074e1a187ab4d02b2c416ca4c155a11eae3d581d310b60a4a0e9c7ab02960d0c3e887ab03a625ad82485fb0056208c2718033066201ee239ab188f570d0c4b590710f569a2479c917100f684a425981630fa61a6c2c9977906e202cc4ec8ab10c46e485e7885b106a2032c42d84a164b280a5abcbb415f320f2548847ab868625ac27187ab10b6234dbd4ad110396214a3d5c34312d61eac32da051068625ac3e8844b05163805688811b07210a2e2258b695db211cc08d80a160e2270fd04bb211385196e83886c88f570d0c4b584e30fa217ed824b7a9039600ac3d5865b08e6b445418465b8cb60a2a015c02b08d643020e5eec1609217ec5b493e15392b92443081cb066636c47dc808b05e614ea4e1c02b4e9106efa54b12135a2d3c4e9c81bb15b211ec53c89c2819717ed49841d3f072074c1fc496b93520d0c4b588c30c8235624b5c96b10b600cc6ac8343019602024b5c34312d60aecc28848300650aee06582ba92d71f440e98d590686100c99880cb12d6258c8ec821892c7100c2fd907126627264dfc95d942724465a6cb15912c6236c04540cba662100c0654263a472098a1a1c343029690641a1800307c60f6c06182b35db2002c1e1a9a171c26fe55a4b1d104f6))) (q (q (ReplayFast.packedGroup 6 0x34c091854b0c461c0ce488f990cc620441898a1134724764ae0b1d929724dc51f486e376110c4f0e883134b31152e43982d88c4712cc091487381a6048ce6c870309c621cc4c0401b9e7276a41e88f390036bd241a883710c45048f02880d33472996438181230a9684e40f9919907f601e4aeca0f11362156c16c837b0f06a1622adc0d30e06048c2a583fb4cb20b641c5b2b887f707cd09c84e337f2476403c89b107f6156d5ec43fba3b28a842adebb92662156c1fd84628a97152c0699a394cb21c0c1e589a32262182c1bdb3b9009683c4fe8b85953e2d764628864361628b449d888313101012e38180d34cb2182c1bdaec10796714409189a34262476441c80d3347241c542cabb900960d2c7bcb579173259643d587714922e9655bc8d990ba6128c4ec460b8c160b623c1e13100960d2c7bc8cb92cb2a52524881990f061804d6449a381a61c0c09183cb0c1699644d189935be20e2c54c460b8796152c06987030c163c640a1bd688c17138c3cd860b15311e6e1e1b2b88797048c069a6590e060f2c1c5837b3932cee50789fd16bb2314432180c165710f2e381854b02460f2d32c9bf939320a64fe8a06128222a049cc805155329cc441caec10f350f2e091854b01a61c0c27183cb393226c4009abd88247048c2a5870301a6228c2f5ab810246228d20c899385b2996438180d306f610022f5eb3134726fe4e4c9fd141e2996416c837b6bb2cee4628a0610c862a0497c88510bd5228e09187030287138d20c41238a96034c38183cb23b2048c0f881f349528a84284a5716a6263c42ad81428247034c381854b079641c41e1ab08879768e460889d120e20f2cae0b1d937f27764beca1394ca287c43dc8bb10246228dd848ff17ac282c22a5eed940a2152c3818993427207cc6e0a41949526fe24c9c9930a96996438180d301d60b641bd89e081d7152d254add10e06ba840699a3936d227444c9854b4cb25704650b1d93bb25f64e4ca02941e2d5e45cca67900a2ea64a909bf940c27064a0889d9186203ac1bda73175e26764788a0b11276b9624c9eed940a2264c38180d30a960b6532c837b0491264f76c854b7182152c4c998b15a2207ea4c9c7035d42b7440699a3913a2152c20481fbdba21c0c069854b3472274525495c163b25f6413c99e96af299e4fdc89092f420b64189b2b88027aee4998a7c1040686241fd89d88a971c0c271a41940a21c0c2a5aed95d426da542cabb92662080cc78a18913b20fec009b5314f8207ed09c85b10d02264a2a5e05101a61c0c4e8854b7242cae478ca6590d162744d1cab316aa2a324bb48b311bf256c41c981ab5fb2232d330aa791246b362345c7035db2034cdb489d10a96e48595c8f19266227456e89a395662a165464976946f21a2d09c81f178721a044ec83ab55a11a2e5989da936020f4553ca2d130b21a2a2a5f2290786b202381c7030fa122ae4558d588e07034c45587031ab103ae41c8f7901d51c0e4d487031e7273642a589714f82b2c4674817a8e071f444d480d30e06bfe41e99a590a96200d65891c12352ab4584c9ba9266214cc3b18e6907a215ca401c3d30e0644c532c854b4572906576cacb10992e084401aad087a71c0cd2c80d307a607c5e1c89d9233203cc05591c149f282857fc810104961665a5440ab81a668e407981f1596227442a5aed955a2d544a9080ab069503ced2c9ce15ff203cd704b09912150f4e06989d10a968ae48f4a0515db2034cd1c87035962152c1e983d176d21e2556897d94052d5e45cc965906b65485cb4863350b10f4e1e9854a8e07034c2a5b2b946a21c0d658a221427207c5e1c89d91026202ce1caff165426704c2081035ef2b3e4dc8a0c17271202edfc91d91015204f50c881340a11c0f76cb2b946a2152c38181f1787227656e0870303e2f0e44ecb2b946a2034c2a5a0515962ab44a90bae93bb2aee4998853300a65e6444989e28157d5e4b2ca67972d202aa381c54b65728d441e9454b8a96052c381454bd6621f440698d515a321c0c79c82c113521c0c32080d30a961c0c148454b8a961c0f02887d10e061dec06988ab0b06036d76c98515b7268e584c913125829e24d2c91c10d8222ad7fca7090376ca652b0a5c081b7acc42c180d30ef690644d4913134724b041e893315962e084ed4a13900f226c406da8588b07034c4558d590b0626a4998b2b95962114d56845d3a452174ca44a3b951a11c0e069889b1ab21c0c2c1859b566101ce838a6c91122aca40398e3176a2b6441f5459b9136df022c1c77b48311c0e838aa210ef71dec381858371e293e426145838ef6034c3819a59226268e445585835db2614527c91c16242afa56208c110b351dee3e8877b0b07034c4e88703596253c4d2c91315662ab45620a7892582a324bb4b91148725ce49c8af690b060b2c16c4703c0a21c0c06988135db293e5970b4f148722b64cd883bb4d2200ed36c43bbdec268e4455a0a130a2cfa5d844813ddb2cae56dc8b8105b24764d4080db6f911c0e44d8d5940a226a5658b2b955a21c0d09c881337f11c0f1a8870345428d4499892295ba2034c38186ab28023e841ddbb510116224c8e894310d762d449fc9dd90cf6d562069c0d311c60d0c425b4010396212c471834300c60fe401988890385018e0e5834311c6212c03187d100f6) (ReplayFast.packedGroup 6 0x88e44da41882b741c4381a180913700cc2b1b1d909a2226c43de4f90f35226e38180208ac71c0cbec8563118604ec44d9a9082771c0c0698d51027621ec329413bdea21c0c43480d320e23ce40a0a6510c3687c409d489bafb2158c461889b02b63564a24aed90307060c38188691186356479c90714ca258644eca02945b2d5e406982a083071c0c4618d591e7241c59d0a65140528b645d887b943e2034d714415bafb2e44525c8d5901a61c0c940489b8ac6226c46187031ab25f64a2490711e7280a516c84f34ca22ec5abc80d354d2158c44d88c30e0658c46ac97d920e23ce4434a6512c322764bbca1f102b6094c0c19bf086c71c0d6f883632e81056ebbca1f10306b0c2279c7032c628744129a59890f7c06516cade10b1663e4d60489b9136052c2b1489b91365f64381856320e23ce5328a0291762d5e516c9a110e06158cbec88691e7241c5328961913b246645d8889b01a67e8244dc56311863564c488563c0a2158c89880d3113621ec2798d5900664c64b708d5102e230c407d97f901e2a2c4738971934e2056c111876b0b321e4d63887f37672d34437940fb81a65b84618803302e23544bec87032c620cad95485f301f6df64c408bb10de611ed87480794272b5a559844f390f6226c2b180d30e0658c532c84f30986198c0719fb91862e902071cc316951198e07897f901a605c532c866301a605c407144c389e605c4261832b04f216ec05d8dd91fb21cea05dce793ac116ee89884f302e20cac13c84c36552310471c85bb0f32e80405d857b45a209642f998808177b7e4afca7088b7705c59fc807166f218a412d813910b2a9654e8a8b90fd50cafa549ad1186217ca279c4f3065637e4eac8168865703c4bfc97c90656198efdc8a817482a2c4738add902b6d2242ccb7f161d297e403c432b81e25fe4be480e3e9526b45c0ca8b11ce2056c2cc44f3a2625f2426184f3677289841bd872889e7c92413cb2a941624ec4038a91966f218a412d813910b23c454e8b581169212c43b944c3dff269648d4b09923826ea473496690f32bac4261487bafb21c0c1558d5901225f6444d82ab1ab221ec2b180d35ff2b02406985635ff25f6444d82ab1ab221eda2084338e060aadd24489b8ac644c406987032c62e44525c889b086692042798d5102e2eaa49b89c1104226d85a54b12135a248e5a68a2311862e064071859912226e049a8889945a21e4c65c98510cd26442279c89b052510ce44d856301a65f64381963105561ecd76c8d512ed22cc5058a379086613cce2c832b23a2644491c8bc172a113cf25cb91164c213cd5d44433a2625da46a88b3141628de525cb91134b24b05144a4390865226e2b1a4b9722244c406987032c62226d24086631aa205c5d54937138220845a549ad12472d344618b8190b322444dc09b6126a222651688cb956628b64295466381a61c0cb188563722292e444da4814cb2198c1bd96c88cc7034c38196310ac6e44525c889b4902996433185bb2262898525cb911151235c405db1d120b26fe4e4c82990712e404a08bd315b621e2c4399350817735c438891d169526b44be4923933b24d4572c853901750e4e5988469072656c40d5832b4c5213aa331c0d30e0658c42b1b9114972a6a444dd7d90e0602456dca6590ac65f6438180d37821158f028856311361c0cb1880d30cc635640198d5102e24a24738add934e2056dad4815308b6cae20a9c03302e2b2c56dc96e15ff26ba42cc87f31692e065a68801935a24704258aeb165521e6222dc48b08b69de2331c5630cc61f2f95c819b8a469062331c5630e06034d95c86635ea235440b887a38f46acc2331c89b01a6b2c42b192892e321c043819a688a471c0c754463b9532138c66847a3d092170cdf84563c0a2158c06987a365720a4c6a881710c75058e06987c39aa2acc231deb3111e6d5423d1c56301a65f64381a6590f4635440b880730c760e2d59847a39136158d32c80d30e0658c4608b2b907867264e088b4937f2ec2414c8ff140c282c49d8941115028de43d145bba6e216ea31dc0d302e241c4381863b11e6014f39883535472014a31dcd5132e218ec30d407380e66ae22b1c89b01a61c0cb18856280e7170d6184563c9f2bfe4708825965c260055f4a4390be5152e2e1b51091370aac44d86239ab21bee37daed90e06978237dc7032c620aac6acaa890bc2034c38182ab1ab2b1840d1c37b008121ee38180d31aa222ac2e1bb495f31226ebec889b05561c0d028b0915db248e52c8aea110f62a4244dc2ab0e06452243dc7032c92d7a443d48ab81a605c4381861b2752a4423d9c7b35db1048e1e1b1d88e07034c381812311569b64fcc88c300664c6444db1b95ea235440b881a34d22bb0441c88f3683210ac12c9399452230c48cc80e30b324b443c986fb122121cec2c94d9673122ae06981231155006e6a891710035048e3e8870301a668e409188730c4645c42a587790ac601cc00d95008ac745c479c9071577210442b187c280e745c479c80d320e201cc0b194c90f72ad048e48da9503239223e1c5230f85152e09191710c46476479c80d30e06152c331abb903361f2c0a9820328029da57708f7913b20f45788939152c265042b581ea8cc7198d09880d33472048c2a591710036188c8ec887312269de5d48af988cc7)) (q (ReplayFast.packedGroup 6 0x58c4069879b41c2096c6ac88bb06f614ac1d198f91c5114af16cadf131f214ac1a9abb92662a8e43a148bb80661c0cb1880d310f6188c3cda0e104b63565098856345b2d9e5d2c82b11ad28a0445d81e900a21b2cc10425bc65244c40198d1964621fac608af693bd2cee5944842904b60b0c3b995192472d7440719351113221223cdc623006621ec381963101a61e6c1cd819b07361c0c069887b0c46158d16cba596aa2b3440b4805131f229421cdc7030ac60ac4019963101a621ec311879b1ab2a984381887b74b2158cb444623c0a2188c381856307368204291439b8066356406986232262158c43d870369d1188e311a05100661c0c2b1a2d96cf221edd2c80d31a320e6c4c587b35db2ac65034813b04561a0c1b5439b8ac6bb64381a2d910f6e964094b011073627622b1c1630ac503ee6ac96e101f630c42f988628fd78ca468cb2310fd5158e2b1829340a2034c43d87032c6210cd59892c97882ca241c9443381a61c0cb18887b4652346591887eb65120e4d5984293c0a200cc38182931ab2158c29197d90122034c2b1843320210a4e2b1a051052653c43819071091610c485486b381a66382245c7030002acc4069887b02c1158e43dba590e0658c406985635ea235440b8861b0916e0e468cb23121723d4508886b30fd6be622b1c0330ac6356209dc70359621a0509c96488ac7158c09d86fb40a200cc06984b303370dec0cd863a89671c0c069acb10966f30209dc87b0e0658c4069813b40a21e6e85cb2311a321fac608980165122aa412d879b0ee504eea788563086241c4381813b2151172f0e885cb52f1158f02885630df6cee43e584b3b192034d658887b74b21c0d95c84b362320164c1ca5a93bb2002402cb1196132b46498885c90342ac4487082595d621f6c45844b381a646a443da3296132b2c43818ae88ac7158c43d80d31a321c0cb18b3b9646242e502887eb982277a4500825b1c32cda5ae887ea8ac7158c381a05127021c0c048856381a621ec381813b2172c8c59dc96310ac504ef658803361221c0a2b1e4f92352afa4294487b8e06034c43daf5102e2158c461813b096684c43e1814106478a04c884513a042144a259c56310f604ec38180d302e2bd44259a2d90a920c8c2c9850a8967158c43d870301a63544b1886530c366ae479c855322e212cc129840b0d56144d6b8b2f960a209ca2b1c0d310f605c42b187030a9684c4898a05111161f0c41982d31ab20aacb7093996aa219a57608cb97122076d1ec42d381a605c57a887034cb20b4cdf8837b09c69cc2169e2d911760b4471448338e061f0d16ca2b91116152c89880d310f605c57a8856362c232e502c866959325084df8a57910660b4d76c488b8a9644c4069887b02e2158c38184d13bb2058c4458669525232e576cad0126e210aa445d32901a510af09896310cd2baa465ca49147b2f5c5a68af593a91152e43d854b0f47122c38196310f463564fcc80d302e2bd44215888b79220c8f140ac3091174c657a8888b509270e4df896e15c420d45d8ca13925a2b5a45d8832291172a65618a5890746b8856f081592ad1122e381963101a63544d5ca7790916b2c56dcacc88f47034c0b88d515ea21c0c3d180728a97158c2a5888b0246cae2445c0d310f605c42b18703111613422a5c0d310f605c46a887034cb201cc3e1854b0ff60f0c479838b00a51fee06981715ea21c0c2e1a91106a695e58c447c381a61f0c43d43c382e2bd4521048ab8e06170c455487b8ac61c0c069803310f60f0c6ac87fb426244c5db0822356628b642a4815b3181088e38180d3226200cc6ac8f3903066f223fdc7fb6f42056e1e1a41886c7b2c43818de9009212ca3fdc70310f600cc1e18d591e72f00427987fb1b9221ec1e187030066356479cbc0109e61fec1b185530e411fee78cae690c7513ce3818f39780221a56589fa95b720d8a25dc7030976ce0427944bb9e72652425d44f39e72d7a427943c38526158c43db1d923b212ca43de05110f644c406983c30ff611642b1852359c2d3445d8a3d916621704381bc888d9735656b486ca8a4700cc6ac815b0a4521ee3fd83c340a21f2c069a4396692188e019862287871fec019856363b21344eec937172e281441e1aed91ab221ed95c47fb8066356502887fb044644c4069889b20e2158c381815b5dd25f2442494e907a2034c2b1815b20e21c0c1c197692bf244c4bb48b312d82ca051eca0b118023c45a68988121c20964cec87da82b741c4381815b0e62850438180d34f120d8465c852b5661056e83880330e06056d6d487032262034c0d1844b35c1056e381907106923c2406947fb8ff6088a43dc7030252a244381add101a63302111c89b0ac6088cc64b1d910f61342111c89b3192158c38199209137158c44d82230a46056d028bc3903e227648cca13901a6158c38196312f926fe403c91d962d244c40198b3168925b04538a2390e45056e2b1889b0446148c89880d300661c0c8c4a0512f928f052c486cba0e21c0c069a77909c680a5328997146b287c4bbc96190d960dea291c70301221c0c06996108447226c3fdc0d30ac644c58eca4a92f9221241e887fa87070e0d598489b9136088d028852342726fe48ecacb10e06e2a244dc89b02b641c4111a0510ed6148e291b2b88ed71c0d2c480d30f41) (q (ReplayFast.packedGroup 4 0xd0840698623097621ec68c87030226102d688855300366a62205c01b32e1044e79c80d30e06d3222c5c7030c4621edd2c858a897712ec3118f3910f6034c68c89b354321c0dd2c811329522485734a8190aa6c0648b8840b0d361acc355ad7152b2c14417144bbeaa2034c311870310f6e9644d98d1909763d02359e8315a228bc225dc6230e0621edd2cacb1097624842a98391093773c424d44bb8c461c0c2a99c60936726cc38186237502bb6425d86230e0665257e0a8690d66ba8225dc62311861c0c06984bb137635440b887fb5f32194c478994950d112ee31188c3097635624ddc623118635643118f39137621ec06987030b9697a5918963175427764c3cac210aa6c3e22e5d4f16792b2c42e549bb8c46230c381ae110c463ce43819071048226ed2f487029377d54431187030a2626ea311e05101a621ec311a31902e2158c381963105561e8d098913146521fac195832305a603ea191d13162c2c2e52e047a38c461e8c15580d310f6188c0b887032c621faa155c0d310f6188d18c81710ac61c0c15587fb426244c419188ab0b865f658b082d28647d9e419187b28b87170c7f0a9108ff7034c0b8af510e061fec72caed91f8264423fdc0d302e2d9e438187fb00e5188e311a050822793e408946238c4600cc2b1887b0e06) (ReplayFast.packedGroup 2 0x381c70301a621edd2c86231186052c6ac8f390b1613cc6a8861b4ef2126de8044f389e6acc489880d30c46230c0a58d591366ed84bec818289e71c0c311814b11863564374836309e5052e311814b097684c43118f3920e221ec4d9870374b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okNeg : (runProg 7 (evenMask 217) (sNeg,get4 sNeg 0) pNeg).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def sPos : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (n4 (l 0xf1072835c0f8034) (l 0x7e830417a0ae) (l 1105927) (l 1105927)) (n4 (l 0xec06701f00dc06a029) (l 95118829854760) (l 1105927) (l 1105927)) (n4 (l 68726255263797) (l 0x5e0214068028) (l 1105927) (l 1105927)) (l 0x3f41e80b70388104068020)) (n4 (n4 (l 0x7b03b81d00e706b82dc068028) (l 0xc280e805c02c) (l 1105927) (l 1105927)) (n4 (l 0xcc804800c004) (l 0x7b037817c07d034019c078026) (l 1105927) (l 1105927)) (n4 (l 64874877337619) (l 0xe506b830406c034) (l 1105927) (l 1105927)) (l 0x77035c19c0cc)) (n4 (n4 (l 0xe807383881ae0cf) (l 0x7b03781ae068033814c06e026) (l 1105927) (l 1105927)) (n4 (l 0xfd078833416e09d) (l 0x3c41d80e80308104078020) (l 1105927) (l 1105927)) (n4 (l 0xde06c035c18c096) (l 0xfd06f0300166034) (l 1105927) (l 1105927)) (l 0x1e20e70700304068028)) (n4 (n4 (l 0x608284132060) (l 0xf1070835c1980be) (l 1105927) (l 1105927)) (n4 (l 0x53027013000c004) (l 0x8e03400e006002e004) (l 1105927) (l 1105927)) (n4 (l 0x3701ae0b503801a00ca06101800a4042019) (l 0x7e02700f8019) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xba05882b0122028) (l 0x92804800c004) (l 1105927) (l 1105927)) (n4 (l 0xe607202d80d2036) (l 1278005) (l 1105927) (l 1105927)) (n4 (l 0x3d81de0b705902bc14c096) (l 0x78839c0f803f) (l 1105927) (l 1105927)) (l 0x6082f415c09d)) (n4 (n4 (l 0xf1073835c0f8034) (l 0xe506082ec16a0a9) (l 1105927) (l 1105927)) (n4 (l 0x1f40e205a027011408003c0188084038018) (l 0x1c008003a01880b8058010) (l 1105927) (l 1105927)) (n4 (l 8389492787) (l 0x1e20e707282fc16c029) (l 1105927) (l 1105927)) (l 8389492827)) (n4 (n4 (l 0x7a02f016e0b5) (l 0xf1070835c17c03a01b80b8058029) (l 1105927) (l 1105927)) (n4 (l 0x6803380dc0680300148070030017) (l 0xf107083681a20ce) (l 1105927) (l 1105927)) (n4 (l 0x1c00d705b825c082021) (l 0xf107383841ae07c) (l 1105927) (l 1105927)) (l 0xe807282900fa03c)) (n4 (n4 (l 0x3e81c008203a01b80d405c029) (l 0xe406e03681780ba05602a014a09d) (l 1105927) (l 1105927)) (n4 (l 0x35c16e0b204c8104060020) (l 35738289045533) (l 1105927) (l 1105927)) (n4 (l 0x7e82f415c034) (l 0xca01980c8063) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x6b02600ac035) (l 53332622712861) (l 1105927) (l 1105927)) (n4 (l 0x788304162028) (l 0xc105f02d414007d03881a00ce05b0148074024004) (l 1105927) (l 1105927)) (n4 (l 0x8203f01b80b0032006) (l 0xde06c035c112087) (l 1105927) (l 1105927)) (l 0xf405e02dc148034)) (n4 (n4 (l 0x19402080fc06e02c) (l 57181383303245) (l 1105927) (l 1105927)) (n4 (l 0x3f013205602080dc06a028) (l 0x7e83d81bc0be) (l 1105927) (l 1105927)) (n4 (l 12550823988) (l 0xfc04e02600f8035) (l 1105927) (l 1105927)) (l 0x7e836c16a09d)) (n4 (n4 (l 0x3c41dc0e806d031c1600ad) (l 0xb7054826410e034) (l 1105927) (l 1105927)) (n4 (l 0xe705f02dc1640a6) (l 0xcc065031812003e81a00be05a027011408003701a80a4038018) (l 1105927) (l 1105927)) (n4 (l 0x7e83781820b7) (l 0x7e83b01b80bc) (l 1105927) (l 1105927)) (l 0xfc070835c13207c02080d806a028)) (n4 (n4 (l 0xd006703100dc064007) (l 0x3f41c80d705e02d40e206101880a4040019) (l 1105927) (l 1105927)) (n4 (l 0xf605b82bc12c034) (l 0xca804800c004) (l 1105927) (l 1105927)) (n4 (l 0x7601e80ec06e026) (l 0x7e82dc13a034) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x730270130066) (l 0x6082f415a034) (l 1105927) (l 1105927)) (n4 (l 0x1c40de06702d013007402c) (l 0xf106f035c1820ac) (l 1105927) (l 1105927)) (n4 (l 3285287) (l 3350823) (l 1105927) (l 1105927)) (l 0x74039c1ca0e206b831816e0b5)) (n4 (n4 (l 0x7a02d41640ad) (l 0x3f41f40f407803901780ac) (l 1105927) (l 1105927)) (n4 (l 0x15a0a004e825c122034) (l 0x1c20de06e034018209d) (l 1105927) (l 1105927)) (n4 (l 0x60828413a010) (l 0x1ec0f105f01f0080036) (l 1105927) (l 1105927)) (l 0x3841ae0c005082640c0029)) (n4 (n4 (l 0x5e02b814806c018) (l 0xf1070836c13a091) (l 1105927) (l 1105927)) (n4 (l 0xfd07d037016a09d) (l 0x3d81bc0be03d81a00ce046) (l 1105927) (l 1105927)) (n4 (l 0x6240ec06803381900ae05201a00a4024004) (l 0x5702900dc064007) (l 1105927) (l 1105927)) (l 0x7e83041520a0)) (n4 (n4 (l 0x7d030810406a020) (l 0x1cc09803e81c40c204001b80d0052021) (l 1105927) (l 1105927)) (n4 (l 0x78839417e07c030810406c034) (l 0xfc05f81f0080036) (l 1105927) (l 1105927)) (n4 (l 3350805) (l 0x35c1820bd0508270136034) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0xca01f00ec06202d0148074032) (l 3252519) (l 1105927) (l 1105927)) (n4 (l 0x1ec0de06d83601ae096) (l 0x1f40de06e036c13a093) (l 1105927) (l 1105927)) (n4 (l 0xc2804800c004) (l 0xe505e02dc068028) (l 1105927) (l 1105927)) (l 0xc681980c8063)) (n4 (n4 (l 0x7e83d01b80bc) (l 0x70836c1820b7) (l 1105927) (l 1105927)) (n4 (l 0x7d03881a00ca044) (l 0xd705b829812c034) (l 1105927) (l 1105927)) (n4 (l 0x7883800f805602080f806c030) (l 0xc105d02b01520a0) (l 1105927) (l 1105927)) (l 16845750444)) (n4 (n4 (l 0xe106f030416a099) (l 0x1ec0f006082b414a034) (l 1105927) (l 1105927)) (n4 (l 0x70835c132093) (l 16845348972) (l 1105927) (l 1105927)) (n4 (l 0x60828413201c) (l 12617949348) (l 1105927) (l 1105927)) (l 0x1e00e706f035c16e09903e81c406a029)) (n4 (n4 (l 0xe407002a00d2060) (l 0x7e83d81e00e606b810006c035) (l 1105927) (l 1105927)) (n4 (l 0x3f41780b503b01a007c03701800a4042019) (l 0xfa07a039c1c40d605f02f01760b7) (l 1105927) (l 1105927)) (n4 (l 0xe803e8190082035) (l 0x1c20b70500264110056) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xfd07883841ae0bc) (l 32989040255012) (l 1105927) (l 1105927)) (n4 (l 0xf6078839c1c20de06b82d816007d) (l 0x1d00e507102d41640ad) (l 1105927) (l 1105927)) (n4 (l 0x5b82b012c028) (l 0x1e20e106f033414009d) (l 1105927) (l 1105927)) (l 0xc6016809c04c)) (n4 (n4 (l 0x78839c1ca0c6) (l 0x3f41e20e4070835c180034) (l 1105927) (l 1105927)) (n4 (l 0xfd07d03c41ca0bc) (l 12617809972) (l 1105927) (l 1105927)) (n4 (l 0x3c41ce0e106b82d81600ad) (l 0xfa07102080f806a029) (l 1105927) (l 1105927)) (l 0x5b82b012c034)) (n4 (n4 (l 1474585) (l 0xec06202900fc076032) (l 1105927) (l 1105927)) (n4 (l 0x3c41cc0e106f035c19a06e032810006e029) (l 0x7d03d81e20ee0740334082020) (l 1105927) (l 1105927)) (n4 (l 0x700240082021) (l 16845668404) (l 1105927) (l 1105927)) (l 0xe607082dc1500a70500274122086)) (n4 (n4 (l 0x7e030417a0b50388184062019) (l 0x7c03801a00ca03c01a80c405c029) (l 1105927) (l 1105927)) (n4 (l 16845865012) (l 0x5b826412e084) (l 1105927) (l 1105927)) (n4 (l 0x7d83d0178034) (l 0x19901b8080032008) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x3c41ce0e006b81f0082028) (l 0x7e82f416a0ae) (l 1105927) (l 1105927)) (n4 (l 0x1ea0de06e036c17609d) (l 0xaf01800be04d) (l 1105927) (l 1105927)) (n4 (l 0xfa076034019406e03501900a400c004) (l 16980549684) (l 1105927) (l 1105927)) (l 88520953921552)) (n4 (n4 (l 0xf405e02d4164025) (l 0xd0067032811006a029) (l 1105927) (l 1105927)) (n4 (l 16107503721) (l 0xf1070835c16e0ac) (l 1105927) (l 1105927)) (n4 (l 0xe106c035c1a4087) (l 0x3f416a07603401900c005f027810406e029) (l 1105927) (l 1105927)) (l 8389353532)) (n4 (n4 (l 0x7883801ae07c02080f806c030) (l 15436529783) (l 1105927) (l 1105927)) (n4 (l 0x7e83b81c20d7) (l 0xe106e836819c09d) (l 1105927) (l 1105927)) (n4 (l 0x9301a00cc0360148090010006) (l 0x1f00c205f02b81300820370140070030004) (l 1105927) (l 1105927)) (l 0x1fa0f107403941600af)) (n4 (n4 (l 0x5f82e81620a5) (l 12953575596) (l 1105927) (l 1105927)) (n4 (l 15973728467) (l 0x3e81d80cc06402f816c0a403601a0094024004) (l 1105927) (l 1105927)) (n4 (l 85766269313049) (l 0x7e83d819e0be) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x6082f014007d03b01c40d006402b81480a003501880a0024004) (l 15235195044) (l 1105927) (l 1105927)) (n4 (l 0x7e837419c09d) (l 0x70835c16e0a004b8104068021) (l 1105927) (l 1105927)) (n4 (l 0x600270080019) (l 0x74839c1ca028) (l 1105927) (l 1105927)) (l 0x3d81cc0be05b82c815c0a8)) (n4 (n4 (l 0xf807103401900be05702080d806a029) (l 15435898981) (l 1105927) (l 1105927)) (n4 (l 0x1f40f606082f01740ac) (l 0x71034014005e027) (l 1105927) (l 1105927)) (n4 (l 0xec068033811806202f) (l 0x7282dc068028) (l 1105927) (l 1105927)) (l 0xd0030014809802e007)) (n4 (n4 (l 0x1d80d006702b80dc04c007) (l 0x7d03c41ce0de) (l 1105927) (l 1105927)) (n4 (l 0x3d81cc0e106e035c14009d049024410a034) (l 0xfa06f035c17c06f) (l 1105927) (l 1105927)) (n4 (l 0x5e82d415c09d) (l 0x6102d013808a04101a0060024006) (l 1105927) (l 1105927)) (l 0xf6078837817c0ac)) (n4 (n4 (l 0xcc01f00ec06e03401900b405202300dc06a026) (l 0x7b03b817c0b3) (l 1105927) (l 1105927)) (n4 (l 0xfa07603301900c005f02b814809c04c02000dc06802900e006000c004) (l 79169199546397) (l 1105927) (l 1105927)) (n4 (l 0xfd078833417809d) (l 0x7e83d01d80bc) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x16807d02b810406e028) (l 0x1ec0e606f02f80fa06801a80c0058029) (l 1105927) (l 1105927)) (n4 (l 0x7102080dc05e020) (l 12953575478) (l 1105927) (l 1105927)) (n4 (l 0xd705f02dc14c099) (l 0x7881f40f4068032013008203f01b00c0058029) (l 1105927) (l 1105927)) (l 0xf1072835c0f8040)) (n4 (n4 (l 0x3f41e20e707101d80d2057) (l 0xfd078839416e035) (l 1105927) (l 1105927)) (n4 (l 0x7282dc16a0a9) (l 0x7e839c1ca0d606082f0152099) (l 1105927) (l 1105927)) (n4 (l 0x6082dc164096) (l 0x19803e01ec0b403a) (l 1105927) (l 1105927)) (l 0x3d81e20e105b01f00c8036)) (n4 (n4 (l 0x65031a0fc02b810406e020) (l 0xfd07d03c41ca0dc) (l 1105927) (l 1105927)) (n4 (l 0x6002f816809c04c) (l 0x1e00e405b01f40da036) (l 1105927) (l 1105927)) (n4 (l 0x7b03981c20be05e02b815a0a70500274122087) (l 8389492804) (l 1105927) (l 1105927)) (l 27447959558)) (n4 (n4 (l 0x6f835c19c0cc) (l 0x4001f80e805c02c) (l 1105927) (l 1105927)) (n4 (l 0x6702080dc06402f) (l 0x6082a4140034) (l 1105927) (l 1105927)) (n4 (l 14899724399) (l 0x1a00b0050024411c085) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x6803280fc06e03501800b0052004) (l 0xfd06c035c1a40cf) (l 1105927) (l 1105927)) (n4 (l 0x7d03801a00ce06402000dc062029) (l 0x1c20de06b834816e099) (l 1105927) (l 1105927)) (n4 (l 0x1e00e6070835c182099) (l 0x7e839c1bc0af) (l 1105927) (l 1105927)) (l 671749)) (n4 (n4 (l 0xfb07883a01ce0d0) (l 0x1fa0f107202dc16a0a9) (l 1105927) (l 1105927)) (n4 (l 0x370148080032007) (l 0xfa07b02f815e0a7) (l 1105927) (l 1105927)) (n4 (l 0xe80580290110028) (l 0x9201a00c80340148098010004) (l 1105927) (l 1105927)) (l 0xf1077039c1c20da06b830417e0b6)) (n4 (n4 (l 0x70037c130041) (l 0xe106f035c0ec06803380dc06a029) (l 1105927) (l 1105927)) (n4 (l 0x3f41c20de05b82640c001c) (l 12080873624) (l 1105927) (l 1105927)) (n4 (l 0x7e03041680b004c81900ae028) (l 0xec06701b80d4052016) (l 1105927) (l 1105927)) (l 0x7383781b60be)) (n4 (n4 (l 0x7d02080f806a030) (l 0xfd07883b41b40ce) (l 1105927) (l 1105927)) (n4 (l 85772107948056) (l 0x7e839c1820bd) (l 1105927) (l 1105927)) (n4 (l 84121834528808) (l 0x6082c013a099) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x1ec0c105b82c815e0a0) (l 0xfd07d03c41bc0d703400f806e029) (l 1105927) (l 1105927)) (n4 (l 0xe206e0340140082029) (l 0x18c01d00c4052011) (l 1105927) (l 1105927)) (n4 (l 0x1d00e7071035c16e087) (l 0x1d00e707281f4068028) (l 1105927) (l 1105927)) (l 0x1e20e603e81a00ca04001b00d405201c)) (n4 (n4 (l 0xfa071033819406a029) (l 0x600260080035) (l 1105927) (l 1105927)) (n4 (l 0xc2816809c04c) (l 16443547700) (l 1105927) (l 1105927)) (n4 (l 0xd006702300f806e029) (l 0xf1074039c1c20d7) (l 1105927) (l 1105927)) (l 0x1ec0f1077035c0f8034)) (n4 (n4 (l 0x3c41ca0de06002d4152099) (l 0x600184042019) (l 1105927) (l 1105927)) (n4 (l 95118292983860) (l 0x7a02c815a034) (l 1105927) (l 1105927)) (n4 (l 0x498248068033019006c034014802000c004) (l 0x16c0980308140082036) (l 1105927) (l 1105927)) (l 0x6c035c1a20cf)) (n4 (n4 (l 0xfb06f03601ae087) (l 0x7e83b81ce0be) (l 1105927) (l 1105927)) (n4 (l 0xac03600b804800c004) (l 0x3841ae0b704c8104078028) (l 1105927) (l 1105927)) (n4 (l 0x1ec0de06082f40fa034) (l 0x6082e81620a9) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x7882c415e028) (l 0x1f40ec06002f815c0a404e026011408203a01b80d0030004) (l 1105927) (l 1105927)) (n4 (l 0x1d80d0067031018409e020) (l 0x72829410a028) (l 1105927) (l 1105927)) (n4 (l 0x3780ec068033811806e029) (l 0x1820b405082640c0040) (l 1105927) (l 1105927)) (l 0xfd06b83041780b503881a006c030)) (n4 (n4 (l 0xf107283841ae0b003e80d8068010) (l 0x7e83c416a0ad) (l 1105927) (l 1105927)) (n4 (l 0xfa05702080dc06a028) (l 0x7883841bc0cd060826006a018) (l 1105927) (l 1105927)) (n4 (l 85771571437601) (l 0x1fa0f607883b81ae034) (l 1105927) (l 1105927)) (l 0xbc05701a0070030004)) (n4 (n4 (l 0x3781820b504c01c006c018) (l 0x7d01a80c805a029) (l 1105927) (l 1105927)) (n4 (l 0x6082dc132093) (l 0x2d40fa06101880a4042019) (l 1105927) (l 1105927)) (n4 (l 0x1f407c03701a80b0052004) (l 0xf605f02dc12c034) (l 1105927) (l 1105927)) (l 0x1fa0e8072838816a0ad)) (n4 (n4 (l 0xf607782dc1640af) (l 0x1fa0f107283881520a4) (l 1105927) (l 1105927)) (n4 (l 0x1f40ec06803301900c005f02b814809c04502080e806e0340148070030004) (l 12819202112) (l 1105927) (l 1105927)) (n4 (l 0x4001f80f405c02c) (l 0x7e8334182034) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x1fa0e706682dc12c040) (l 0x7102080f0052020) (l 1105927) (l 1105927)) (n4 (l 0x6082840c0018) (l 0xd705f02dc12c034) (l 1105927) (l 1105927)) (n4 (l 0xd705b82b0132034) (l 0xe80580298148028) (l 1105927) (l 1105927)) (l 0x7882e81620a9)) (n4 (n4 (l 0xe106b8334182099) (l 0x7282a414a034) (l 1105927) (l 1105927)) (n4 (l 0x1ce0de06c035c132084) (l 0x1c20de06b831816e099) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f1074039c1ca0b7) (l 0xfc04e010407a035) (l 1105927) (l 1105927)) (l 0xfd07a03c41c20d7)) (n4 (n4 (l 0x7882c4122028) (l 0xfd078039818206702b00dc06a029) (l 1105927) (l 1105927)) (n4 (l 15101321420) (l 0x1fa0bd05a8184060019) (l 1105927) (l 1105927)) (n4 (l 0x39c1c00b704b0104068021) (l 0x5f02d015809c04c) (l 1105927) (l 1105927)) (l 0x1d00e50710310068028)) (n4 (n4 (l 0xcc80e805c02c) (l 0x7282b414a034) (l 1105927) (l 1105927)) (n4 (l 0x3041780a503801a40ca034) (l 0x6f837419c0cc) (l 1105927) (l 1105927)) (n4 (l 0x71034010407c0340148060024006) (l 0x78837816e0ac) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 68726456885325) (l 0xe607082fc16e0a004e824410e034) (l 1105927) (l 1105927)) (n4 (l 0x3c41d00e707282fc080029) (l 84121834545192) (l 1105927) (l 1105927)) (n4 (l 0xf1070835c17c0ac) (l 0x700270082021) (l 1105927) (l 1105927)) (l 0x66032807d03401900be04502080d4064029)) (n4 (n4 (l 0x1f80e405a81c40d006102000c0052019) (l 0x7e83d81e80d705b82c8152034) (l 1105927) (l 1105927)) (n4 (l 0x7e83b816e0ac) (l 0x1e20d705b81f0068018) (l 1105927) (l 1105927)) (n4 (l 0x8003f01d00d805c02c) (l 0x7e83d017806d) (l 1105927) (l 1105927)) (l 0xec068033818802e007)) (n4 (n4 (l 0x5b027006c035) (l 0x1fa0b5030010006c01c) (l 1105927) (l 1105927)) (n4 (l 0x2d40fa06102f00c4052019) (l 0xec06803381880ac05301b8098030004) (l 1105927) (l 1105927)) (n4 (l 0x1d80c805701d00dc06402e0160094024004) (l 0xc6804800c004) (l 1105927) (l 1105927)) (l 0x3f41bc0b605a82a40c8041)) (n4 (n4 (l 0xb704f80fa076034019c0be04602000dc05201d) (l 0xfa07001b80d4062029) (l 1105927) (l 1105927)) (n4 (l 0xb505481c00c8057) (l 0xec06702b80dc052013) (l 1105927) (l 1105927)) (n4 (l 0xe607200dc06a029) (l 0x1b80cd05e028013a091) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xe607203800d2060) (l 0x1820b5058028013a036) (l 1105927) (l 1105927)) (n4 (l 0x2f416e0b20548298148088) (l 0x5b82bc14e028) (l 1105927) (l 1105927)) (n4 (l 92919806599220) (l 0x7883041740b1) (l 1105927) (l 1105927)) (l 68723503702052)) (n4 (n4 (l 0xfd070830416a099) (l 0x3981bc0d706001f00ec06802000f806e029) (l 1105927) (l 1105927)) (n4 (l 1474712) (l 0x70837419c09d) (l 1105927) (l 1105927)) (n4 (l 8389607469) (l 0x3a01ce0e506b831c16e0b5) (l 1105927) (l 1105927)) (l 53332622893110)) (n4 (n4 (l 0x1da0b403e01c00c8034) (l 0xe7072831816e0a9) (l 1105927) (l 1105927)) (n4 (l 12684599387) (l 0xf506f03601ae0c6) (l 1105927) (l 1105927)) (n4 (l 712772) (l 0xd703e019c0c204101b80d4062029) (l 1105927) (l 1105927)) (l 0xae03701a007002e004)) (n4 (n4 (l 0xca06300d004101b80d4052024) (l 14161313844) (l 1105927) (l 1105927)) (n4 (l 0x16e037819809c027) (l 0x7601f00dc06a026) (l 1105927) (l 1105927)) (n4 (l 0xfd07b03c419a034) (l 34088551882790) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x3f01ae09902080dc06a028) (l 0xfd07883941b80bc) (l 1105927) (l 1105927)) (n4 (l 0xee074039c18c0a6) (l 0x3d81e20e8073838815e0a6) (l 1105927) (l 1105927)) (n4 (l 0x70835c0ec06803380f806e029) (l 0x5e82b413a034) (l 1105927) (l 1105927)) (l 0xec068033811807e02f)) (n4 (n4 (l 0x73829c10e028) (l 0x1f00e006d02d013809802c) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f107383940d2057) (l 0x6801c00c005c00c004) (l 1105927) (l 1105927)) (n4 (l 0xf405e02c8068025) (l 0x1fa0bd05a8184042019) (l 1105927) (l 1105927)) (l 0x3a01ce0e505b82c815e096)) (n4 (n4 (l 15436791927) (l 0x6082f01580a0) (l 1105927) (l 1105927)) (n4 (l 0xfd07882f416e09d) (l 59380608049220) (l 1105927) (l 1105927)) (n4 (l 0xfd05a81e80ec068032017c0a4046022810406e034014806002e006) (l 0x1fa0e707283801ae0c1) (l 1105927) (l 1105927)) (l 0x1fa0e707283801ae040)) (n4 (n4 (l 0xa104c81c40c201c) (l 0xf10738380182028) (l 1105927) (l 1105927)) (n4 (l 0x7d03781820b7) (l 0xbe05b82c814c096) (l 1105927) (l 1105927)) (l 0x7e83b81ce0de) (l 1105927))))) (n4 (n4 (n4 (n4 (n4 (l 0x5f82e81620ac) (l 0x7e839c1ae0cf) (l 1105927) (l 1105927)) (n4 (l 0xfd078839c182069) (l 0x7182f0148034) (l 1105927) (l 1105927)) (n4 (l 0x3c01da0e406e02f014009d) (l 0x7202600c8035) (l 1105927) (l 1105927)) (l 0x3c41c00d705b81f00c0034)) (n4 (n4 (l 0xfd078835c06c035) (l 0x3c41ce0e503e810406a028) (l 1105927) (l 1105927)) (n4 (l 0x7d03c41ce0be) (l 0xc4816809c04c) (l 1105927) (l 1105927)) (n4 (l 0x1d80d003701900bc052024) (l 0x1e20e8072838816a0ad) (l 1105927) (l 1105927)) (l 0x18c03880e8062029)) (n4 (n4 (l 0x6082c415a028) (l 0x1c20de06d834018209d) (l 1105927) (l 1105927)) (n4 (l 0x7e83841ba0ce) (l 0x7302f81780b00330100038010) (l 1105927) (l 1105927)) (n4 (l 0x3380e806e0350160058024004) (l 0x7b03c01bc0d006002f816e0ae056028013a091046021810a034) (l 1105927) (l 1105927)) (l 0xd703e00d8068028)) (n4 (n4 (l 0x7602f815c0a404f01b006000c004) (l 0x7102080f8078029) (l 1105927) (l 1105927)) (n4 (l 0x3f41e80f107603941800b605481a40ae035) (l 0x7083781b00ce060026408001c) (l 1105927) (l 1105927)) (n4 (l 51682885550135) (l 0x3b80e206803281840a203f01b80c0052019) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x5a82a40bc05701b005c00c004) (l 0x3f41bc06002000d8068018) (l 1105927) (l 1105927)) (n4 (l 0x1d00e707282dc16a0ad) (l 95118829191208) (l 1105927) (l 1105927)) (n4 (l 0xfc07803b41980bd) (l 0xfd07d03d01e00e607003781ae09803e01c40d006102080c005201d) (l 1105927) (l 1105927)) (l 0x7d033810406e0350140080024004)) (n4 (n4 (l 97318524297256) (l 0x5b829812c034) (l 1105927) (l 1105927)) (n4 (l 0x6802000fc06e03501800b4052004) (l 0xc8804800c004) (l 1105927) (l 1105927)) (n4 (l 0x3d01ca0e205201f408a03c) (l 0x6082f416a0ae) (l 1105927) (l 1105927)) (l 0x7a0290126034)) (n4 (n4 (l 0x1fa0f107082a0130034) (l 0x3d01ac0bc05a82900ac036) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f107283101520a4) (l 0x6502080d406402d) (l 1105927) (l 1105927)) (n4 (l 0x1680a104c8180080034) (l 0x7e03b41c808d) (l 1105927) (l 1105927)) (l 0x5b02600c005f02d015c0a404c)) (n4 (n4 (l 0x1e00e70728304068028) (l 0x370100064010007) (l 1105927) (l 1105927)) (n4 (l 0x3f41e80f107603a01c00b40548190082034) (l 0x3f41bc0b705a02600c0041) (l 1105927) (l 1105927)) (n4 (l 0x1f807c03200d8068018) (l 0xfd07b03c41c20cf) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x8d01ec036012) (l 0x1ec0de06c035c1a4087) (l 1105927) (l 1105927)) (n4 (l 0x18502080fc06e02c) (l 0x1b00d705b8280132088) (l 1105927) (l 1105927)) (n4 (l 0x35c16c07c038010006c034) (l 0x9f010007e036) (l 1105927) (l 1105927)) (l 8389435469)) (n4 (n4 (l 0xfc07201c40d006101b80c4052019) (l 0xd704d0264126034) (l 1105927) (l 1105927)) (n4 (l 0x6082d41520a0) (l 0xd806b831816e093) (l 1105927) (l 1105927)) (n4 (l 27447730182) (l 0x30806401600a004a004) (l 1105927) (l 1105927)) (l 0x6d835c18c096)) (n4 (n4 (l 0x7d03c417c066) (l 0x7601f00dc032013) (l 1105927) (l 1105927)) (n4 (l 0xe10608274068028) (l 0xfa070835c1820b7) (l 1105927) (l 1105927)) (n4 (l 0x7d02080dc06a024) (l 0x7a02dc16a096) (l 1105927) (l 1105927)) (l 0x78839c1ca0d705f02c00c2036)) (n4 (n4 (l 0xc281980c8063) (l 0x1f007a03a01a00b805801c) (l 1105927) (l 1105927)) (n4 (l 0x3d01ce0e206902dc15c0ac) (l 0x1fa0f606f03001740b6) (l 1105927) (l 1105927)) (n4 (l 0xc105f82a4142034) (l 0xcc016809c04c) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x7e8304152099) (l 97318390079528) (l 1105927) (l 1105927)) (n4 (l 83569393803297) (l 0x3d81cc0de05b01f40e206102080d0052021) (l 1105927) (l 1105927)) (n4 (l 0x7603081680ae04e022810407c03701a00a4030016) (l 0xe80580298110028) (l 1105927) (l 1105927)) (l 0x6082f01520a0)) (n4 (n4 (l 0x3f01d00d805c02c) (l 0x1dc0e106f035c18c096) (l 1105927) (l 1105927)) (n4 (l 85768417058849) (l 0x3601a806002e006) (l 1105927) (l 1105927)) (n4 (l 0xe206c0340140082029) (l 0xfd06082600c0034) (l 1105927) (l 1105927)) (l 95118829854772)) (n4 (n4 (l 0xfd07b03d01bc0dc) (l 0x2800ec07003381900ae04001a00a4030013) (l 1105927) (l 1105927)) (n4 (l 0x6b82dc14c093) (l 3219749) (l 1105927) (l 1105927)) (n4 (l 0xac01800b804800c004) (l 0xe601f00dc06a029) (l 1105927) (l 1105927)) (l 0xec06803381880a204f)) (n4 (n4 (l 0x7102080f8040011) (l 0x1ba0d706082d40f8070) (l 1105927) (l 1105927)) (n4 (l 0xec06202f816c0a4032) (l 0x7e837816a071030010406c029) (l 1105927) (l 1105927)) (n4 (l 0x6d83601ae0c6) (l 0x7282b414a028) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0xde06b82f80ec06803380f806e029) (l 0xc105b82c014009d) (l 1105927) (l 1105927)) (n4 (l 0xb404e02600e805c02c) (l 0x1c806402000d8038018) (l 1105927) (l 1105927)) (n4 (l 0x1ec0c705f02dc164087) (l 0x16a09c04b010006c01c) (l 1105927) (l 1105927)) (l 0x5e02a410a034)) (n4 (n4 (l 0x7a02c8148034) (l 0x3f41bc07603401800be04f02000dc068029) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41d00e6072030016a0a90348184082018) (l 0x6002fc16c0ad) (l 1105927) (l 1105927)) (n4 (l 0x6640ec068032015c0a40340148064024004) (l 0x7282dc10a034) (l 1105927) (l 1105927)) (l 0x78839c1bc0be)) (n4 (n4 (l 0x1ae0c105a81f40e006803281840800300148084038019) (l 0x5702900dc06a007) (l 1105927) (l 1105927)) (n4 (l 0x7a02f016a093) (l 0xcc01980c8063) (l 1105927) (l 1105927)) (n4 (l 34088551882774) (l 0x6701f00dc06a029) (l 1105927) (l 1105927)) (l 0x1f00da06402600e805c02c)) (n4 (n4 (l 68727060865084) (l 0xc105e82d40f801c) (l 1105927) (l 1105927)) (n4 (l 0xf107382bc152088) (l 0xf107703a01a00ad) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f606f01d80e006802f81680ae05202600d806a018) (l 0x3841820b605802b806c01c) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 15973728446) (l 0x7302f416e0a004e8264122034) (l 1105927) (l 1105927)) (n4 (l 0x6102f815c082019) (l 0x6982f816e0a6) (l 1105927) (l 1105927)) (n4 (l 0x1e80f1076039c1ca0a4) (l 0x6082a413a099) (l 1105927) (l 1105927)) (l 0xe8073839416e0af)) (n4 (n4 (l 0x788304140034) (l 79169199546393) (l 1105927) (l 1105927)) (n4 (l 0x6d83601ae096) (l 12282388532) (l 1105927) (l 1105927)) (n4 (l 0x3f41e00e406e02f014009d) (l 3252501) (l 1105927) (l 1105927)) (l 0xf1074034017e0bd)) (n4 (n4 (l 27179294726) (l 0x3200f006a03201600a0024006) (l 1105927) (l 1105927)) (n4 (l 95668518756404) (l 0x1fa0d706082f00c203f) (l 1105927) (l 1105927)) (n4 (l 3252517) (l 0x680328188052005) (l 1105927) (l 1105927)) (l 0x3d01e20e606f035c17c0b205681f40f4068032010006e029)) (n4 (n4 (l 0xf107281f4068028) (l 0x6082f4176034) (l 1105927) (l 1105927)) (n4 (l 0x7883a41ce028) (l 0x5f02dc14c096) (l 1105927) (l 1105927)) (n4 (l 0x7602b80f806e013) (l 0x3d81e20e206b83000f8034) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x5b829c10e028) (l 0x3f01e20ee07403901a00cc) (l 1105927) (l 1105927)) (n4 (l 0xf1060828006c01c) (l 0x19403e8104078020) (l 1105927) (l 1105927)) (n4 (l 16577429556) (l 0x19402080e8062029) (l 1105927) (l 1105927)) (l 0x7e82f413a034)) (n4 (n4 (l 0x3f01c00b505481900c0052) (l 0xe106b834818c096) (l 1105927) (l 1105927)) (n4 (l 0x4001f80f4058027) (l 0x700260082021) (l 1105927) (l 1105927)) (n4 (l 0x7e03c01d00e50620290110085) (l 0xe706082dc164028) (l 1105927) (l 1105927)) (l 8389165116)) (n4 (n4 (l 0xc105e02cc158034) (l 0xfd072835c19e0c1) (l 1105927) (l 1105927)) (n4 (l 0x3b015c0a404601b006000c004) (l 0xf405e02dc16a0a4) (l 1105927) (l 1105927)) (n4 (l 90713736257586) (l 0xf106082dc0c2034) (l 1105927) (l 1105927)) (l 0x78839c1ca087)) (n4 (n4 (l 0x1ec0b7054827412c034) (l 0x7e83c41ae0cf) (l 1105927) (l 1105927)) (n4 (l 0x7803981b60d7) (l 0xfd06f02dc16a070) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41ca0bc) (l 0xec07403941880a4) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x680338194088024) (l 0xfd07d038416a09d) (l 1105927) (l 1105927)) (n4 (l 0x7282d4152093) (l 8389009453) (l 1105927) (l 1105927)) (n4 (l 0xfd07383781b40cc) (l 0x7e83d81dc0de) (l 1105927) (l 1105927)) (l 15301681193)) (n4 (n4 (l 0x1d80dc068033811806e029) (l 0x1e80e80728310148034) (l 1105927) (l 1105927)) (n4 (l 0x60828413a060) (l 0xc105f8294068028) (l 1105927) (l 1105927)) (n4 (l 0xf0077839818e0ae) (l 8389091357) (l 1105927) (l 1105927)) (l 0xfd07b03c41c20dd)) (n4 (n4 (l 0x3e81c00da06401e00e805c02c) (l 0x7e83c415a034) (l 1105927) (l 1105927)) (n4 (l 0x6082fc16e0ac) (l 0x700270120021) (l 1105927) (l 1105927)) (n4 (l 0x7883a41ca028) (l 0x7d030813408a01d) (l 1105927) (l 1105927)) (l 0x6600fa0700320184058020)) (n4 (n4 (l 0x3e81d80d0065030815809804001f80dc06803001600a4030004) (l 0xcc815c06e035) (l 1105927) (l 1105927)) (n4 (l 68724644683836) (l 0x3f01880b605a82a40c8036) (l 1105927) (l 1105927)) (n4 (l 0x1f80c405b02d00fa07603401800be04c022810406c028) (l 0x7282c810a034) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0xfd070836c1ae09a) (l 0x7d03881b00d005002000d005201c) (l 1105927) (l 1105927)) (n4 (l 0x6801c00c004800c004) (l 1245237) (l 1105927) (l 1105927)) (n4 (l 0xf103e81c00d0064030810407e03a01b80c005c029) (l 8389091381) (l 1105927) (l 1105927)) (l 0x1f80e406001c40c204001a00b8058019)) (n4 (n4 (l 16577232948) (l 0xfa077037816e0ac) (l 1105927) (l 1105927)) (n4 (l 0xfd07a038415c09d) (l 0x7e83c41ce0be) (l 1105927) (l 1105927)) (n4 (l 3350817) (l 1278104) (l 1105927) (l 1105927)) (l 0xe806e02c014809c024004)) (n4 (n4 (l 0x32010407e03701600a004a004) (l 0x3c41cc0b703e81b80d004001e00d404c01c) (l 1105927) (l 1105927)) (n4 (l 0x1ec0f1073835c0f8034) (l 0x1ec0e105f02b8158056) (l 1105927) (l 1105927)) (n4 (l 3318049) (l 0x6f03601ae096034019c06e029) (l 1105927) (l 1105927)) (l 0xf1072834015a028)) (n4 (n4 (l 0xfd078835c17c034) (l 0xee074039c1660a6) (l 1105927) (l 1105927)) (n4 (l 0x7282dc16a085) (l 0xfd07d03d01e00e406002fc16c0ae) (l 1105927) (l 1105927)) (n4 (l 0xfd06b82f80c2020) (l 0x3841ae0ce066826408001c) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x7d039c1bc0d706902f814e096) (l 0xe1050826408001c) (l 1105927) (l 1105927)) (n4 (l 0xd806b82dc132088) (l 0x1d807c03701600a402c004) (l 1105927) (l 1105927)) (n4 (l 0x728294068028) (l 0x1fa0f007303841ae0ce) (l 1105927) (l 1105927)) (l 51682885419061)) (n4 (n4 (l 0x3f41e00e6072835c080034) (l 0x6082f415c034) (l 1105927) (l 1105927)) (n4 (l 0x1bc0db06b830417c0ac) (l 0xfd07a039c1b80c1) (l 1105927) (l 1105927)) (n4 (l 0x3f41ec0f107703b01d00bd) (l 68726725025851) (l 1105927) (l 1105927)) (l 0x7d03801a00c803c01b80d0058029)) (n4 (n4 (l 0x7d03881940c4044) (l 0xf103e01900ac040) (l 1105927) (l 1105927)) (n4 (l 0x3f01c80c105e02d40e206101b00c4052019) (l 12013690932) (l 1105927) (l 1105927)) (n4 (l 0x7282f016a0a9) (l 0x7e83841ae0be) (l 1105927) (l 1105927)) (l 0x1d80dc06803380f806e029)) (n4 (n4 (l 0x7a82f816e0a6) (l 0x7282d4164085) (l 1105927) (l 1105927)) (n4 (l 0x4980ec06302f815c08e04101b80c8050006) (l 0x3f01e20ee07403901600ac) (l 1105927) (l 1105927)) (n4 (l 0xc4804800c004) (l 0xfd07d039419a09d) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xf405e02c8148034) (l 0xfd078837816e034) (l 1105927) (l 1105927)) (n4 (l 0x7a02f0164034) (l 0xe106c035c1a4096) (l 1105927) (l 1105927)) (n4 (l 0xe206702080dc052024) (l 0x1fa0de03b01980c005702000dc068013) (l 1105927) (l 1105927)) (l 12818317366)) (n4 (n4 (l 0xfd05e02d40e206101880a4042019) (l 0x1d00e707282dc16a093) (l 1105927) (l 1105927)) (n4 (l 0x1c20d7060826410a034) (l 0x7602f81680ae04c01b00d4030006) (l 1105927) (l 1105927)) (n4 (l 0x6600fa070032013809802c) (l 0x6803380dc06202f) (l 1105927) (l 1105927)) (l 0x3d81e20de068033c16007d)) (n4 (n4 (l 0xca816809c04c) (l 1613906) (l 1105927) (l 1105927)) (n4 (l 0x6c01800b804800c004) (l 0x7602b00f806e035) (l 1105927) (l 1105927)) (n4 (l 0x19402080f406a02e) (l 0xb00530290110028) (l 1105927) (l 1105927)) (l 0x5b0270130036)) (n4 (n4 (l 12684599364) (l 0xf107303841bc0d704c80dc052010) (l 1105927) (l 1105927)) (n4 (l 0x7d038810403a011) (l 0x1d00b00530290110028) (l 1105927) (l 1105927)) (n4 (l 0xfd07b0390182034) (l 0x6082dc13a099) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x9280e805c02c) (l 0xe503e81c00c204101f80dc060019) (l 1105927) (l 1105927)) (n4 (l 0x1820b504c81f40d006002d80d8052026) (l 0xfd06e833819809d) (l 1105927) (l 1105927)) (n4 (l 0xe106b833c182099) (l 57177356419077) (l 1105927) (l 1105927)) (l 0x7883800f805602080d806a030)) (n4 (n4 (l 0x7e8370182034) (l 0xfd07883841ba0d7) (l 1105927) (l 1105927)) (n4 (l 0x18c030817c0ae04c) (l 0xf6078839c1bc07c) (l 1105927) (l 1105927)) (n4 (l 95119098552372) (l 68725986926624) (l 1105927) (l 1105927)) (l 0xfa06102f8104078020)) (n4 (n4 (l 0xfa061026811408203f) (l 68723033874468) (l 1105927) (l 1105927)) (n4 (l 0x600270080035) (l 0x78839c1c20db) (l 1105927) (l 1105927)) (n4 (l 0x77038c1bc0be) (l 0x7e82dc16a05f) (l 1105927) (l 1105927)) (l 0xfd07083741b40ce)) (n4 (n4 (l 0x6640ec068031015c0a404502000dc052006) (l 0xe80530290110028) (l 1105927) (l 1105927)) (n4 (l 0x6082f0140028) (l 0x1d00e7071031816e0a6) (l 1105927) (l 1105927)) (n4 (l 0x7202d0138064) (l 0xb404e026004800c004) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x7d02080d4064024) (l 0x1e20e106f033418209d) (l 1105927) (l 1105927)) (n4 (l 0x7382bc14e028) (l 0x7882c415a028) (l 1105927) (l 1105927)) (n4 (l 0x7083681a2091) (l 0x7a02f0126034) (l 1105927) (l 1105927)) (l 0xd0067032015c06802900e0060024004)) (n4 (n4 (l 0xec06e034019c0ca046) (l 0x1c20d806b82dc132034) (l 1105927) (l 1105927)) (n4 (l 0xd006502200f006a029) (l 0x3c41bc0c104c00d8068018) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f1072838416a0a9) (l 0x6e82e8136092) (l 1105927) (l 1105927)) (l 0x7883841ae0c005b01f006c034)) (n4 (n4 (l 0x1e20de06b82f80f807603400f806e029) (l 0x7883841bc0cd060826006c034) (l 1105927) (l 1105927)) (n4 (l 0x6082dc16a096) (l 0xa104e82640c0040) (l 1105927) (l 1105927)) (n4 (l 0x1ec0c105e82dc16a0a9) (l 0xf107703a019a0b0) (l 1105927) (l 1105927)) (l 0x1c40dc06802080d406402d)) (n4 (n4 (l 0x7882e8162028) (l 0xcc01c40d006102d013808a030) (l 1105927) (l 1105927)) (n4 (l 57177826205701) (l 79171347292193) (l 1105927) (l 1105927)) (n4 (l 0x7d0388194082035) (l 0xe705d02b01520a7) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 12819292332) (l 0x78838419e0be) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41ca0dc) (l 0x72829410a034) (l 1105927) (l 1105927)) (n4 (l 0x99049022410c028) (l 0x7202740f806102f815c08a04101b80a0030004) (l 1105927) (l 1105927)) (l 0x7602b80dc04c013)) (n4 (n4 (l 0xf405d829013a034) (l 0xd706082dc108034) (l 1105927) (l 1105927)) (n4 (l 0x3f01e00ed0620290110085) (l 0x1e20e8073838816e0af) (l 1105927) (l 1105927)) (n4 (l 0xc104c8258110060) (l 0x7402e016004800c004) (l 1105927) (l 1105927)) (l 0xf607883980fa07a037019408003f01b00c0058029)) (n4 (n4 (l 0x4981e207d034010007e03601a80c005201c) (l 0x24806d03200d004a004) (l 1105927) (l 1105927)) (n4 (l 0x6102080f8060019) (l 0x5f02b813408a02000c805c024004) (l 1105927) (l 1105927)) (n4 (l 0xf1074039c1a00b0) (l 0x3d81e20ee06f034016007d) (l 1105927) (l 1105927)) (l 0x1e80bc05b82b4068028)) (n4 (n4 (l 0xe106b831816e099) (l 0x1c20d7050026412c088) (l 1105927) (l 1105927)) (n4 (l 0x1f80b604e010407a036) (l 0x78839c1ca0a6) (l 1105927) (l 1105927)) (n4 (l 0x7d03d01c406a02d) (l 30240126844950) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xe106b82dc132034) (l 47282556952585) (l 1105927) (l 1105927)) (n4 (l 0x7e82f416e0b5) (l 84122438541352) (l 1105927) (l 1105927)) (n4 (l 0xec05601f00dc06a018) (l 0x78839c1bc0a9) (l 1105927) (l 1105927)) (l 0x2dc0fa06102080d0050020)) (n4 (n4 (l 0x1fa0fa07a037017e0ae) (l 0x1ec0f107703b01d00e7071034016c0a8) (l 1105927) (l 1105927)) (n4 (l 0xfd078830416a0a9) (l 13825794191) (l 1105927) (l 1105927)) (n4 (l 0x7382dc14e028) (l 0x3c41cc0b703e81a00c804001d00d406202e01600a4038012) (l 1105927) (l 1105927)) (l 0x13e092019008203601a0094040004)) (n4 (n4 (l 0x7e8304164034) (l 0x1e20e106f037013a091) (l 1105927) (l 1105927)) (n4 (l 26642653190) (l 0xfd073837019a0b704e826412c0710308104078029) (l 1105927) (l 1105927)) (n4 (l 0x3e81c40d806801d00c005c02c) (l 0xfd0788394130034) (l 1105927) (l 1105927)) (l 0x1f40ac04101b80d4050018)) (n4 (n4 (l 88520954478620) (l 0x7e02d4152098030817c0ae041) (l 1105927) (l 1105927)) (n4 (l 0x3d81e20df06b82fc0c2040) (l 0x1e20e706b81f00ec06102080dc062029) (l 1105927) (l 1105927)) (n4 (l 0x1fa0db06b830016c09d) (l 3350821) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x1e20e106b810006c034) (l 0xfa03e01b80d4058029) (l 1105927) (l 1105927)) (n4 (l 0x5b026006c035) (l 0x19403e01ec0b403a) (l 1105927) (l 1105927)) (n4 (l 0x1c00d706082640f8034) (l 0x3101820b505482600e0064) (l 1105927) (l 1105927)) (l 0x1e20be05001f40cc040)) (n4 (n4 (l 0x1b80da050027412408c) (l 0x1fa0f107282d4152057) (l 1105927) (l 1105927)) (n4 (l 0x7e82f415c09d) (l 34088551759894) (l 1105927) (l 1105927)) (n4 (l 0x6082f413a034) (l 0x7102080f0032011) (l 1105927) (l 1105927)) (l 0x3f01820b505482600f8064)) (n4 (n4 (l 0xfd06e02f016a0a4) (l 0x2d807d038019007802c) (l 1105927) (l 1105927)) (n4 (l 0x8b01d80ac03e01b80c8030012) (l 62128917061649) (l 1105927) (l 1105927)) (n4 (l 0x6b826412e084) (l 0x57029011806e019) (l 1105927) (l 1105927)) (l 85772108046369)) (n4 (n4 (l 0xf107383941ae0cf) (l 0x7d039c1bc0be) (l 1105927) (l 1105927)) (n4 (l 53331481894944) (l 0xd705b821c068028) (l 1105927) (l 1105927)) (l 0x3781ae07d038818408203701a00a4042018) (l 1105927))))) (n4 (n4 (n4 (n4 (n4 (l 0x7e838416a09d) (l 0x71034017c09e030) (l 1105927) (l 1105927)) (n4 (l 0xde06c035c18c0b3) (l 0x124034019008e034014809800e004) (l 1105927) (l 1105927)) (n4 (l 0xc600e805c02c) (l 0x6701b80c0052008) (l 1105927) (l 1105927)) (l 0xf107703a01ca0df06b8338160061)) (n4 (n4 (l 0x6f01900c004001b00d0038018) (l 0xe707281f4068028) (l 1105927) (l 1105927)) (n4 (l 0x7b03780fa07102080d4060029) (l 0x5f02dc164096) (l 1105927) (l 1105927)) (n4 (l 0x3e81d80e203e01b80a402c004) (l 0xfa07703781ae0be) (l 1105927) (l 1105927)) (l 0x7883841b40d1)) (n4 (n4 (l 0x70828413a010) (l 68726725025845) (l 1105927) (l 1105927)) (n4 (l 0xe807281f4082035) (l 0xec068033818807e02f) (l 1105927) (l 1105927)) (n4 (l 0x5e82b813a034) (l 0x16c03681a00c805f027813006002c) (l 1105927) (l 1105927)) (l 0xc105a82a4130060)) (n4 (n4 (l 0xf106f02dc0f8034) (l 0x78838417e09802000d806a01c) (l 1105927) (l 1105927)) (n4 (l 0x39c1c80e006b02dc1640a004e826412e034) (l 0x1f80e406002d40e206803080c0052019) (l 1105927) (l 1105927)) (n4 (l 0x7e83781ae0be) (l 0xca00e805c02c) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 6308945942) (l 0xe705b82a412c034) (l 1105927) (l 1105927)) (n4 (l 0xfd05e82d4080019) (l 68176096788534) (l 1105927) (l 1105927)) (n4 (l 0x4101b80bc040016) (l 0x6082d4152021) (l 1105927) (l 1105927)) (l 68723033915437)) (n4 (n4 (l 0xf00600240062029) (l 0xf607883b81820b1) (l 1105927) (l 1105927)) (n4 (l 0xe603280dc06a029) (l 15973703895) (l 1105927) (l 1105927)) (n4 (l 0x7e83941820ad) (l 68727060865076) (l 1105927) (l 1105927)) (l 0x7601f00dc06a016)) (n4 (n4 (l 0x7201f40e2034) (l 0x70828413a040) (l 1105927) (l 1105927)) (n4 (l 0x7282dc16a096) (l 0x7e830417a034) (l 1105927) (l 1105927)) (n4 (l 0xf1073835c182028) (l 0xe603e81e80dc06502080fc06c02c) (l 1105927) (l 1105927)) (l 83569192656951)) (n4 (n4 (l 0xf607383781820ac) (l 8389140539) (l 1105927) (l 1105927)) (n4 (l 0x3f41bc0dc05a81c00cc064) (l 0x1fa0e8072838815a028) (l 1105927) (l 1105927)) (n4 (l 0x3f41ec0f4071036c1ae0b2) (l 0xe106b8340182099) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 745540) (l 0x3d817c0bd05b82a413a034) (l 1105927) (l 1105927)) (n4 (l 0x1dc0e8073839416e0af) (l 0xbf05b82a413a034) (l 1105927) (l 1105927)) (n4 (l 68723839180832) (l 0x7e83b81bc0d7) (l 1105927) (l 1105927)) (l 0xf105f01f00ac03701a80c0052018)) (n4 (n4 (l 0xfc05a01840be0570228104050004) (l 8389287996) (l 1105927) (l 1105927)) (n4 (l 0x7b03c41bc0da068033016007d) (l 0x1e20e106b01f00c8056) (l 1105927) (l 1105927)) (n4 (l 0x3c417c07c01f00dc06a029) (l 0xf106b82f80f8034) (l 1105927) (l 1105927)) (l 0x2d8070036819008a02c)) (n4 (n4 (l 0x7601b80c805e00f) (l 0xfd078837c1ae0ce05e0184082021) (l 1105927) (l 1105927)) (n4 (l 0x77839c1740ac) (l 0x1ec0f107303041780b7) (l 1105927) (l 1105927)) (n4 (l 0xf103e015806c01c) (l 0x70835c0f803f) (l 1105927) (l 1105927)) (l 0x1e80f1076039c1ca0c4)) (n4 (n4 (l 0xfd078835c17a034) (l 0x78839c1820b1) (l 1105927) (l 1105927)) (n4 (l 0x1cc0e106b830013207d03880d806a029) (l 0xfd06082a413201c) (l 1105927) (l 1105927)) (n4 (l 0x1fa0f607a03c41c20de) (l 0x7e03d01e00e807283881980c4) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xfd07a03801be09c02080d0060020) (l 0x19902b806402e004) (l 1105927) (l 1105927)) (n4 (l 0xfd078835c1820bd) (l 0x708284132010) (l 1105927) (l 1105927)) (n4 (l 5839044630) (l 0xf107082f80ac02d) (l 1105927) (l 1105927)) (l 0x1f40e204101b80a4040019)) (n4 (n4 (l 0x1d80d005702900a4048007) (l 0x1f60f606082dc15e0a0) (l 1105927) (l 1105927)) (n4 (l 0x1b00d7050026410c084) (l 0x1d808203e01e00dc06a029) (l 1105927) (l 1105927)) (n4 (l 0x1f80b605a01f40c005f02b813408a041) (l 0x6501e00d4064029) (l 1105927) (l 1105927)) (l 1277977)) (n4 (n4 (l 630853) (l 0xba05b02d0166092) (l 1105927) (l 1105927)) (n4 (l 0x5f82dc14e097) (l 0x7803980e0066) (l 1105927) (l 1105927)) (n4 (l 2023635) (l 0xc105f02f01600a0) (l 1105927) (l 1105927)) (l 0xe00688338198090)) (n4 (n4 (l 0x11a02d0070036012) (l 0x7e03900f8064) (l 1105927) (l 1105927)) (n4 (l 0x7883841a20cd) (l 13758931085) (l 1105927) (l 1105927)) (n4 (l 92919001325701) (l 0x7203580c8056) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 35738356244535) (l 1204243) (l 1105927) (l 1105927)) (n4 (l 0x6702b812008f) (l 0xa00300088038018008) (l 1105927) (l 1105927)) (n4 (l 811091) (l 0xec06e034019c0c4026) (l 1105927) (l 1105927)) (l 0x7e82f417609d)) (n4 (n4 (l 32988906012708) (l 62129454243941) (l 1105927) (l 1105927)) (n4 (l 16577650871) (l 14832771277) (l 1105927) (l 1105927)) (n4 (l 68723570745373) (l 237593) (l 1105927) (l 1105927)) (l 0x73035818e086)) (n4 (n4 (l 0x7203800c8060) (l 0xe805802a414c088) (l 1105927) (l 1105927)) (n4 (l 3211543) (l 2056379) (l 1105927) (l 1105927)) (n4 (l 3178761) (l 12483674284) (l 1105927) (l 1105927)) (l 237587)) (n4 (n4 (l 17593863946248) (l 16980549813) (l 1105927) (l 1105927)) (n4 (l 3309933) (l 0x7a02f016a0b2) (l 1105927) (l 1105927)) (n4 (l 98966247473176) (l 4765048839) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 14966989007) (l 0x7482a414a089) (l 1105927) (l 1105927)) (n4 (l 0x7202700c801c) (l 47830433718291) (l 1105927) (l 1105927)) (n4 (l 1122313) (l 0x6682b413a08d) (l 1105927) (l 1105927)) (l 8255135803)) (n4 (n4 (l 1286173) (l 0x5b82bc14e087) (l 1105927) (l 1105927)) (n4 (l 16040730831) (l 0x7883841a20cf) (l 1105927) (l 1105927)) (n4 (l 1140924423) (l 7583965201) (l 1105927) (l 1105927)) (l 1466419)) (n4 (n4 (l 15906218125) (l 3309863) (l 1105927) (l 1105927)) (n4 (l 62129454227497) (l 62126769446929) (l 1105927) (l 1105927)) (n4 (l 53330676293649) (l 0x2d8070036819009802c) (l 1105927) (l 1105927)) (l 12953575599)) (n4 (n4 (l 62129722499121) (l 85771570872336) (l 1105927) (l 1105927)) (n4 (l 68726792429645) (l 0x6d02e8136092) (l 1105927) (l 1105927)) (n4 (l 0x5e82d415a09d) (l 53330676293657) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 14027448463) (l 1007699) (l 1105927) (l 1105927)) (n4 (l 62126769446959) (l 3342687) (l 1105927) (l 1105927)) (n4 (l 35737416622121) (l 0x1e80ec07403941c40a4) (l 1105927) (l 1105927)) (l 417811)) (n4 (n4 (l 15436906723) (l 0x1600a00488238118088) (l 1105927) (l 1105927)) (n4 (l 565253) (l 0x7803a41cc0e4) (l 1105927) (l 1105927)) (n4 (l 0x7202d80c8036) (l 0x7e837419a09d) (l 1105927) (l 1105927)) (l 827461)) (n4 (n4 (l 0x6002d0080034) (l 0xd8050026412c088) (l 1105927) (l 1105927)) (n4 (l 14027432077) (l 0x6b826412e087) (l 1105927) (l 1105927)) (n4 (l 0x4f00f804001e80e805801c) (l 1695949) (l 1105927) (l 1105927)) (l 0xe605702a014e086)) (n4 (n4 (l 1974385) (l 0x73835c19e0c7) (l 1105927) (l 1105927)) (n4 (l 0x6801800a404c024) (l 0x680148098048008) (l 1105927) (l 1105927)) (n4 (l 0x13e02000fc07402e) (l 11074084997) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 30239321546759) (l 0x7002600c0018) (l 1105927) (l 1105927)) (n4 (l 15906513101) (l 0x7883a41ce0e5) (l 1105927) (l 1105927)) (n4 (l 0x1ec0ee074039c1c40c6) (l 0xe106f03701b00d0) (l 1105927) (l 1105927)) (l 0x73835c18e087)) (n4 (n4 (l 12819226791) (l 1677860873) (l 1105927) (l 1105927)) (n4 (l 0xfa07b03b81bc0be) (l 0x78834419a091) (l 1105927) (l 1105927)) (n4 (l 0x5b82cc14e097) (l 7584161893) (l 1105927) (l 1105927)) (l 88520954929289)) (n4 (n4 (l 434205) (l 0x24803401600a004a004) (l 1105927) (l 1105927)) (n4 (l 0x7202d00c8034) (l 0x1ec0de06c035c1a40c6) (l 1105927) (l 1105927)) (n4 (l 4094074917) (l 0x6d03581a6092) (l 1105927) (l 1105927)) (l 95667176464518)) (n4 (n4 (l 1499191) (l 0xdc05e027413408c) (l 1105927) (l 1105927)) (n4 (l 0x1e80ec07403941c40c4) (l 974903) (l 1105927) (l 1105927)) (n4 (l 0xfd07d03d01d80dc) (l 0x6b02600ac018) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 16040714439) (l 56628540153895) (l 1105927) (l 1105927)) (n4 (l 1884262) (l 0x6082f81780b0) (l 1105927) (l 1105927)) (n4 (l 0x6c03401940c4044) (l 0x7e82f415a09d) (l 1105927) (l 1105927)) (l 57179302821896)) (n4 (n4 (l 10403111059) (l 14430134419) (l 1105927) (l 1105927)) (n4 (l 12953575607) (l 16040714415) (l 1105927) (l 1105927)) (n4 (l 8389615707) (l 16040845503) (l 1105927) (l 1105927)) (l 0x7202600c8018)) (n4 (n4 (l 35736342700049) (l 1384489) (l 1105927) (l 1105927)) (n4 (l 3187075) (l 15906250925) (l 1105927) (l 1105927)) (n4 (l 0x7883bc1ce0af) (l 0x7882c415a0a9) (l 1105927) (l 1105927)) (l 0x7e02400f8010)) (n4 (n4 (l 8389615675) (l 0x7a02d41640a4) (l 1105927) (l 1105927)) (n4 (l 2056315) (l 0x6801800a404c008) (l 1105927) (l 1105927)) (n4 (l 0x70834419e091) (l 35738222026805) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 14832738501) (l 0xe106f03701b00a0) (l 1105927) (l 1105927)) (n4 (l 1728691) (l 6913040483) (l 1105927) (l 1105927)) (n4 (l 0xcc056027011a084) (l 12819325111) (l 1105927) (l 1105927)) (l 8255168603)) (n4 (n4 (l 12013756563) (l 98966515908636) (l 1105927) (l 1105927)) (n4 (l 5839052807) (l 745555) (l 1105927) (l 1105927)) (n4 (l 2751537157) (l 14564376728) (l 1105927) (l 1105927)) (l 57179973926920)) (n4 (n4 (l 1941613) (l 1835104) (l 1105927) (l 1105927)) (n4 (l 0xdc05e028013a09a) (l 4094042157) (l 1105927) (l 1105927)) (n4 (l 0xf00688338198090) (l 0x7303580cc056) (l 1105927) (l 1105927)) (l 0x6082f417609d)) (n4 (n4 (l 0xf107703b01d00b0) (l 15101321423) (l 1105927) (l 1105927)) (n4 (l 47832446984211) (l 95118293082253) (l 1105927) (l 1105927)) (n4 (l 12819325083) (l 57349) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xec068033818808c026) (l 0xf007683901980ac) (l 1105927) (l 1105927)) (n4 (l 204819) (l 0xe106f03701a00a0) (l 1105927) (l 1105927)) (n4 (l 7449731143) (l 53328528744465) (l 1105927) (l 1105927)) (l 0x7d03d81bc0be)) (n4 (n4 (l 0x7883bc1da0d1) (l 0xc005f82e816c0ae) (l 1105927) (l 1105927)) (n4 (l 12819341499) (l 2023603) (l 1105927) (l 1105927)) (n4 (l 0x1a00b0050024411c088) (l 0x7282d41520a5) (l 1105927) (l 1105927)) (l 5436465223)) (n4 (n4 (l 0xa804c022410c084) (l 1677795333) (l 1105927) (l 1105927)) (n4 (l 0x7883b41ca0cd) (l 0x7601b80c804c016) (l 1105927) (l 1105927)) (n4 (l 3020201997) (l 68727060930605) (l 1105927) (l 1105927)) (l 56628540203047)) (n4 (n4 (l 1277980) (l 53332690001999) (l 1105927) (l 1105927)) (n4 (l 14966972559) (l 0x2400600108070030010) (l 1105927) (l 1105927)) (n4 (l 8389492796) (l 22542605918217) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0xa8048022410c084) (l 35738289143856) (l 1105927) (l 1105927)) (n4 (l 0x5b026006c018) (l 55528894308389) (l 1105927) (l 1105927)) (n4 (l 1007667) (l 0x18c0a604b0238110087) (l 1105927) (l 1105927)) (l 0x7382dc1520a7)) (n4 (n4 (l 2751602697) (l 0x1dc0de068033c18c08e) (l 1105927) (l 1105927)) (n4 (l 16040845519) (l 62125695688745) (l 1105927) (l 1105927)) (n4 (l 0x7282d415a0a5) (l 62129722662957) (l 1105927) (l 1105927)) (l 2617434119)) (n4 (n4 (l 0x6d02e813809b) (l 0x6b02700ac01c) (l 1105927) (l 1105927)) (n4 (l 1630279) (l 92918464454791) (l 1105927) (l 1105927)) (n4 (l 0x6b82dc132097) (l 0x22803400e0060024004) (l 1105927) (l 1105927)) (l 0x7282d414a085)) (n4 (n4 (l 0x78834419e091) (l 0x1e00b105702b0150090) (l 1105927) (l 1105927)) (n4 (l 0x77839c19e0af) (l 6912794631) (l 1105927) (l 1105927)) (n4 (l 0x1ec0be05b82c814c096) (l 0x7803a41c80a8) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 7047274537) (l 0x6c0280132096) (l 1105927) (l 1105927)) (n4 (l 1867876) (l 0x7883a41ca0a9) (l 1105927) (l 1105927)) (n4 (l 87971199107208) (l 0x6002a0080028) (l 1105927) (l 1105927)) (l 61029808136231)) (n4 (n4 (l 0x7302400cc010) (l 1908841) (l 1105927) (l 1105927)) (n4 (l 7986798679) (l 3162431) (l 1105927) (l 1105927)) (n4 (l 0x7482a414e0a5) (l 0x7e83b41ca0ad) (l 1105927) (l 1105927)) (l 0x7e02d80f8036)) (n4 (n4 (l 0x7e83b41ba0bd) (l 62126769446953) (l 1105927) (l 1105927)) (n4 (l 35738154827808) (l 68723839311901) (l 1105927) (l 1105927)) (n4 (l 6376087579) (l 860201) (l 1105927) (l 1105927)) (l 1237015)) (n4 (n4 (l 0x7282a414a085) (l 62129722662989) (l 1105927) (l 1105927)) (n4 (l 0x16e03801bc0cc04e) (l 0x1f40f607a03881a40b2) (l 1105927) (l 1105927)) (n4 (l 2751668233) (l 6510223437) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 25841275035655) (l 2072827) (l 1105927) (l 1105927)) (n4 (l 1794253) (l 35738221944865) (l 1105927) (l 1105927)) (n4 (l 1966192) (l 0x7883b41a20b1) (l 1105927) (l 1105927)) (l 0x7802400e0010)) (n4 (n4 (l 1532077) (l 745551) (l 1105927) (l 1105927)) (n4 (l 0x5b826412e087) (l 0x7002400c0010) (l 1105927) (l 1105927)) (n4 (l 0x24806401a00b004a004) (l 0x7e83b41ca0cd) (l 1105927) (l 1105927)) (l 84122371432583)) (n4 (n4 (l 68723570810925) (l 0xf107703a01a00b0) (l 1105927) (l 1105927)) (n4 (l 2023639) (l 0x7202400c8010) (l 1105927) (l 1105927)) (n4 (l 3288703013) (l 1204357) (l 1105927) (l 1105927)) (l 7449747535)) (n4 (n4 (l 860263) (l 0x7602b814808c016) (l 1105927) (l 1105927)) (n4 (l 62129454243881) (l 3959873587) (l 1105927) (l 1105927)) (n4 (l 0x1f40de06e036c1a409a) (l 86321394720901) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 3211583) (l 0x708284132091) (l 1105927) (l 1105927)) (n4 (l 0xf0077839819c0ae) (l 2056439) (l 1105927) (l 1105927)) (n4 (l 7047258153) (l 12819243183) (l 1105927) (l 1105927)) (l 385069)) (n4 (n4 (l 0x7303900cc064) (l 15906480269) (l 1105927) (l 1105927)) (n4 (l 62129856897071) (l 0x7e03c00f8070) (l 1105927) (l 1105927)) (n4 (l 0xec06e034019c08c026) (l 83572547584016) (l 1105927) (l 1105927)) (l 0x7282b414a085)) (n4 (n4 (l 0x7382dc14e087) (l 3326231) (l 1105927) (l 1105927)) (n4 (l 0x7883b419a0ad) (l 0x5b02a006c028) (l 1105927) (l 1105927)) (n4 (l 0x7883841a2091) (l 0x708304142099) (l 1105927) (l 1105927)) (l 85772107743256)) (n4 (n4 (l 0x1a00b0050024411c08c) (l 0x7883041620a9) (l 1105927) (l 1105927)) (n4 (l 1581121) (l 8389607484) (l 1105927) (l 1105927)) (n4 (l 0x7883b41ca0ad) (l 15906611405) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 18143619768329) (l 53332689952801) (l 1105927) (l 1105927)) (n4 (l 7315529805) (l 7047258153) (l 1105927) (l 1105927)) (n4 (l 0x7e83c41da0cd) (l 0x7083641ae099) (l 1105927) (l 1105927)) (l 6778626117)) (n4 (n4 (l 0x7302600cc018) (l 35738221977645) (l 1105927) (l 1105927)) (n4 (l 2056403) (l 96218610196615) (l 1105927) (l 1105927)) (n4 (l 62129856946225) (l 68723839311917) (l 1105927) (l 1105927)) (l 0xe605b02b814e086)) (n4 (n4 (l 12819292335) (l 0x66827412208d) (l 1105927) (l 1105927)) (n4 (l 0x70834419a091) (l 9798992004) (l 1105927) (l 1105927)) (n4 (l 6778626117) (l 0x7802a00e0028) (l 1105927) (l 1105927)) (l 1695823)) (n4 (n4 (l 1433647) (l 0x7103701a00a0030) (l 1105927) (l 1105927)) (n4 (l 0x680328188088024) (l 14967038159) (l 1105927) (l 1105927)) (l 2056437) (l 1105927))))) (n4 (n4 (n4 (n4 (n4 (l 0x1ec0d806b834818c096) (l 7583965263) (l 1105927) (l 1105927)) (n4 (l 2214797321) (l 0x7103601a00a0030) (l 1105927) (l 1105927)) (n4 (l 5302181895) (l 0xb405602a014a084) (l 1105927) (l 1105927)) (l 52232641372183)) (n4 (n4 (l 0x7883041620ad) (l 0x7e82f416a09d) (l 1105927) (l 1105927)) (n4 (l 0x16e03801bc09c02e) (l 1204359) (l 1105927) (l 1105927)) (n4 (l 0x7203000c8040) (l 0x7e83841ba0cd) (l 1105927) (l 1105927)) (l 0x600260080018)) (n4 (n4 (l 0xec06e034019c0c4046) (l 35736342732817) (l 1105927) (l 1105927)) (n4 (l 0x7883a41ce0a9) (l 0x15e030017c0b404e) (l 1105927) (l 1105927)) (n4 (l 0x7a02f016c0a401a) (l 4228243495) (l 1105927) (l 1105927)) (l 0x7002700c001c)) (n4 (n4 (l 647245) (l 0x2400400108070030010) (l 1105927) (l 1105927)) (n4 (l 0x6702b811e086) (l 1433773) (l 1105927) (l 1105927)) (n4 (l 0x10e02700b801e006) (l 0x6f835c18e097) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 7315497029) (l 0x6c0280132088) (l 1105927) (l 1105927)) (n4 (l 62125695672361) (l 11208302727) (l 1105927) (l 1105927)) (n4 (l 2072701) (l 16980549861) (l 1105927) (l 1105927)) (l 16040452263)) (n4 (n4 (l 1474612) (l 745549) (l 1105927) (l 1105927)) (n4 (l 1572928) (l 0x1e80ec07283881880a4) (l 1105927) (l 1105927)) (n4 (l 0x6082f41760b5) (l 0x7802d80e0036) (l 1105927) (l 1105927)) (l 1794139)) (n4 (n4 (l 1859763) (l 7986798647) (l 1105927) (l 1105927)) (n4 (l 12685025453) (l 3178861) (l 1105927) (l 1105927)) (n4 (l 2056411) (l 0x6082c415e0a9) (l 1105927) (l 1105927)) (l 188435)) (n4 (n4 (l 0x2400600200084030010) (l 434195) (l 1105927) (l 1105927)) (n4 (l 0xd605b025c124086) (l 0x7882c4152091) (l 1105927) (l 1105927)) (n4 (l 0x5b826412e093) (l 6376005711) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x6082f41620a1) (l 0x6002d8080036) (l 1105927) (l 1105927)) (n4 (l 68727060930661) (l 4764917767) (l 1105927) (l 1105927)) (n4 (l 0x7302700cc01c) (l 0x1fa0fa07a03b01b80bc) (l 1105927) (l 1105927)) (l 16175194287)) (n4 (n4 (l 0x7382bc14e087) (l 0x1ec0ee074039c1c40a6) (l 1105927) (l 1105927)) (n4 (l 68723570860085) (l 5436383241) (l 1105927) (l 1105927)) (n4 (l 6510215200) (l 5436448837) (l 1105927) (l 1105927)) (l 0x7e83c41da0ad)) (n4 (n4 (l 0x6d82ec13a09b) (l 1859683) (l 1105927) (l 1105927)) (n4 (l 0x6b82dc12e093) (l 26940786663461) (l 1105927) (l 1105927)) (n4 (l 16845856923) (l 3178789) (l 1105927) (l 1105927)) (l 59930162520101)) (n4 (n4 (l 3288719399) (l 3178785) (l 1105927) (l 1105927)) (n4 (l 97318390276241) (l 15906218149) (l 1105927) (l 1105927)) (n4 (l 14698602707) (l 0x6b02400ac010) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 712787) (l 3288702989) (l 1105927) (l 1105927)) (n4 (l 13356032135) (l 30239992635415) (l 1105927) (l 1105927)) (n4 (l 0x7602f015c0a4046) (l 0x5b024006c010) (l 1105927) (l 1105927)) (l 925801)) (n4 (n4 (l 35737416572945) (l 974951) (l 1105927) (l 1105927)) (n4 (l 35738356162593) (l 0xf403e01e00ec06401a) (l 1105927) (l 1105927)) (n4 (l 53332622835744) (l 0x7002d80c0036) (l 1105927) (l 1105927)) (l 0x7382dc15e0a7)) (n4 (n4 (l 3244315) (l 0xfd07d03d01b80bc) (l 1105927) (l 1105927)) (n4 (l 1253401) (l 3277119) (l 1105927) (l 1105927)) (n4 (l 1105927) (l 0x6b03000ac040) (l 1105927) (l 1105927)) (l 1679437)) (n4 (n4 (l 7449600047) (l 0x6082f81600a0) (l 1105927) (l 1105927)) (n4 (l 88521223381137) (l 16040911055) (l 1105927) (l 1105927)) (n4 (l 0x6082fc1760b7) (l 1613893) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x7d03d81dc0be) (l 0x7a03b01880a4032) (l 1105927) (l 1105927)) (n4 (l 11879702695) (l 0x7e03000f8040) (l 1105927) (l 1105927)) (n4 (l 0x7803000e0040) (l 8254890043) (l 1105927) (l 1105927)) (l 6912860231)) (n4 (n4 (l 0x70837c1b60d7) (l 12550824091) (l 1105927) (l 1105927)) (n4 (l 13221798021) (l 0x70828413a091) (l 1105927) (l 1105927)) (n4 (l 0x7883bc1d20d1) (l 0x7e03980f8066) (l 1105927) (l 1105927)) (l 2007251)) (n4 (n4 (l 0x6082f416a09d) (l 974935) (l 1105927) (l 1105927)) (n4 (l 16040583343) (l 15504023779) (l 1105927) (l 1105927)) (n4 (l 92919001325703) (l 26941189333009) (l 1105927) (l 1105927)) (l 0x7303800cc060)) (n4 (n4 (l 0x7e830417a09d) (l 0x5d0270136092) (l 1105927) (l 1105927)) (n4 (l 565253) (l 16040452239) (l 1105927) (l 1105927)) (n4 (l 1677795335) (l 1859795) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x6082c415a091) (l 0x74839c18e0a7) (l 1105927) (l 1105927)) (n4 (l 53330676293661) (l 16040714383) (l 1105927) (l 1105927)) (n4 (l 7584161833) (l 0x70828413a099) (l 1105927) (l 1105927)) (l 68727664902204)) (n4 (n4 (l 29140078370853) (l 13221601413) (l 1105927) (l 1105927)) (n4 (l 47830433718279) (l 3557187621) (l 1105927) (l 1105927)) (n4 (l 13355901063) (l 0x7003000c0040) (l 1105927) (l 1105927)) (l 6510223377)) (n4 (n4 (l 14967070935) (l 68727664902204) (l 1105927) (l 1105927)) (n4 (l 0xfc07683901980ac) (l 0xb00548298148088) (l 1105927) (l 1105927)) (n4 (l 5436399685) (l 0x7382bc1520a7) (l 1105927) (l 1105927)) (l 14027448519)) (n4 (n4 (l 16577781943) (l 35737416605737) (l 1105927) (l 1105927)) (n4 (l 4228259887) (l 26940786647049) (l 1105927) (l 1105927)) (n4 (l 92369446043676) (l 2023655) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 2023669) (l 0x60828413a099) (l 1105927) (l 1105927)) (n4 (l 92919001391241) (l 1490998) (l 1105927) (l 1105927)) (n4 (l 0x7302d80cc036) (l 1794255) (l 1105927) (l 1105927)) (l 35738356211759)) (n4 (n4 (l 1368103) (l 12282405043) (l 1105927) (l 1105927)) (n4 (l 68723839311931) (l 0x1b80bc050027413408c) (l 1105927) (l 1105927)) (n4 (l 0x6b82dc12e087) (l 0x70837c1ae0cf) (l 1105927) (l 1105927)) (l 0xf107703b01d00d0)) (n4 (n4 (l 26941055115281) (l 62126769446957) (l 1105927) (l 1105927)) (n4 (l 0x5e82ec16a09d) (l 56628540137479) (l 1105927) (l 1105927)) (n4 (l 3244349) (l 1826911) (l 1105927) (l 1105927)) (l 0xb604c025c124086)) (n4 (n4 (l 0xf0070034419c0cc) (l 0xd8050026412c088) (l 1105927) (l 1105927)) (n4 (l 0x1f80c005e82e81680ac) (l 7047012421) (l 1105927) (l 1105927)) (n4 (l 0xe206e03601a00a0030) (l 0xbc050027413408c) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 47832447000599) (l 7584161833) (l 1105927) (l 1105927)) (n4 (l 0x6b826412e093) (l 15101321435) (l 1105927) (l 1105927)) (n4 (l 1482805) (l 3309885) (l 1105927) (l 1105927)) (l 3211553)) (n4 (n4 (l 155655) (l 0x16e037819809c02e) (l 1105927) (l 1105927)) (n4 (l 6375989319) (l 6912925767) (l 1105927) (l 1105927)) (n4 (l 0x72833418a085) (l 0xf605f02dc1640a6) (l 1105927) (l 1105927)) (l 68727060930637)) (n4 (n4 (l 3350935) (l 860261) (l 1105927) (l 1105927)) (n4 (l 0x7883bc1da0b1) (l 15101321431) (l 1105927) (l 1105927)) (n4 (l 1269787) (l 53328528777241) (l 1105927) (l 1105927)) (l 0x5e828413a09b)) (n4 (n4 (l 0x7e830417a0ad) (l 16980598971) (l 1105927) (l 1105927)) (n4 (l 3277083) (l 0x7e83841ba09d) (l 1105927) (l 1105927)) (n4 (l 0x7803800e0060) (l 1187857) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 0x24c06601700a004e006) (l 9597689991) (l 1105927) (l 1105927)) (n4 (l 0x7282b41520a5) (l 6510223439) (l 1105927) (l 1105927)) (n4 (l 1876069) (l 35736342732825) (l 1105927) (l 1105927)) (l 0x7802d00e0034)) (n4 (n4 (l 11611185293) (l 434201) (l 1105927) (l 1105927)) (n4 (l 0x1e80e807283881880a4) (l 2056371) (l 1105927) (l 1105927)) (n4 (l 4765294601) (l 16845873339) (l 1105927) (l 1105927)) (l 0x22c05601b005c024006)) (n4 (n4 (l 7315365933) (l 7449485359) (l 1105927) (l 1105927)) (n4 (l 0x4f008003d01d00d005801c) (l 1179664) (l 1105927) (l 1105927)) (n4 (l 35738356260897) (l 16577781975) (l 1105927) (l 1105927)) (l 2214797335)) (n4 (n4 (l 671812) (l 2023651) (l 1105927) (l 1105927)) (n4 (l 2023607) (l 0x6082fc17a0a1) (l 1105927) (l 1105927)) (n4 (l 3691421747) (l 1450033) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 1417261) (l 0x7083741b609d) (l 1105927) (l 1105927)) (n4 (l 3342663) (l 0xfc07803b41980ac) (l 1105927) (l 1105927)) (n4 (l 12819226767) (l 0x6b02a00ac028) (l 1105927) (l 1105927)) (l 57731273498665)) (n4 (n4 (l 4094009381) (l 84122371432581) (l 1105927) (l 1105927)) (n4 (l 0x1ec0de06b834818c096) (l 0xf605b82c814c096) (l 1105927) (l 1105927)) (n4 (l 1761367) (l 0x6c8284132097) (l 1105927) (l 1105927)) (l 0x6b02d80ac036)) (n4 (n4 (l 0x6801800a4048008) (l 16040911023) (l 1105927) (l 1105927)) (n4 (l 0x1ec0ee073838818c0a6) (l 0x7883b41d20d1) (l 1105927) (l 1105927)) (n4 (l 0xdc05e028013a08c) (l 7449862223) (l 1105927) (l 1105927)) (l 0x1d80bc05802b414808c)) (n4 (n4 (l 53332690034775) (l 1245208) (l 1105927) (l 1105927)) (n4 (l 16175194343) (l 1007715) (l 1105927) (l 1105927)) (n4 (l 0x7302d00cc034) (l 2007219) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x7e830417a0b5) (l 0x7e02d00f8034) (l 1105927) (l 1105927)) (n4 (l 0xcc056024011a084) (l 16443547829) (l 1105927) (l 1105927)) (n4 (l 7047274597) (l 0x1a00a00488238118088) (l 1105927) (l 1105927)) (l 0xdc03e01800bc04c00e)) (n4 (n4 (l 0x67824411e087) (l 0x6b02d00ac034) (l 1105927) (l 1105927)) (n4 (l 1843297) (l 3342701) (l 1105927) (l 1105927)) (n4 (l 0x7802600e0018) (l 0x7803580e0056) (l 1105927) (l 1105927)) (l 0x7e83c41da0e5)) (n4 (n4 (l 2064508) (l 0x7802700e001c) (l 1105927) (l 1105927)) (n4 (l 14966972615) (l 0x6b033818e086) (l 1105927) (l 1105927)) (n4 (l 0x73033818e086) (l 12819325107) (l 1105927) (l 1105927)) (l 0x7483981c80a8)) (n4 (n4 (l 35738289143840) (l 95117487743109) (l 1105927) (l 1105927)) (n4 (l 0x74839c1ca0a9) (l 0xf405e02d41640a4) (l 1105927) (l 1105927)) (n4 (l 0x5400e00600288138098010) (l 16175194319) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 3211529) (l 1753174) (l 1105927) (l 1105927)) (n4 (l 0x7601f00dc064016) (l 16040468655) (l 1105927) (l 1105927)) (n4 (l 5436399625) (l 0x6c026412c088) (l 1105927) (l 1105927)) (l 3211631)) (n4 (n4 (l 0xc105f02f01600a0) (l 13691822212) (l 1105927) (l 1105927)) (n4 (l 0x7882c415a091) (l 679987) (l 1105927) (l 1105927)) (n4 (l 679955) (l 3211591) (l 1105927) (l 1105927)) (l 0x7202a00c8028)) (n4 (n4 (l 34638307680295) (l 14631420108) (l 1105927) (l 1105927)) (n4 (l 1318945) (l 35738289045536) (l 1105927) (l 1105927)) (n4 (l 3211535) (l 0x7601f00dc064026) (l 1105927) (l 1105927)) (l 12685107355)) (n4 (n4 (l 53328528777233) (l 3211559) (l 1105927) (l 1105927)) (n4 (l 3211615) (l 30239724216359) (l 1105927) (l 1105927)) (n4 (l 3309887) (l 0x7803a41cc0a8) (l 1105927) (l 1105927)) (l 1105927)))) (n4 (n4 (n4 (n4 (l 1712209) (l 204805) (l 1105927) (l 1105927)) (n4 (l 0x7e03580f8056) (l 1548349) (l 1105927) (l 1105927)) (n4 (l 0x2400600200084038010) (l 0x608284132091) (l 1105927) (l 1105927)) (l 73733)) (n4 (n4 (l 55528088969221) (l 1564735) (l 1105927) (l 1105927)) (n4 (l 8389607532) (l 0x7382a414e087) (l 1105927) (l 1105927)) (n4 (l 0x6c0340194088024) (l 6510329936) (l 1105927) (l 1105927)) (l 5839118407)) (n4 (n4 (l 0x1ec0e8073838818c0a6) (l 1351717) (l 1105927) (l 1105927)) (n4 (l 7449468967) (l 35738221977629) (l 1105927) (l 1105927)) (n4 (l 4228358203) (l 2751537159) (l 1105927) (l 1105927)) (l 62129856897103)) (n4 (n4 (l 4764803079) (l 0xe106f03601a00a0) (l 1105927) (l 1105927)) (n4 (l 0x60027008001c) (l 0xfc06e836819809c) (l 1105927) (l 1105927)) (n4 (l 0x7e83841ba0db) (l 15034163352) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x1ec0de06c035c1a4096) (l 0x6782bc12208f) (l 1105927) (l 1105927)) (n4 (l 0x76839419a0ad) (l 0x6082f01600a0) (l 1105927) (l 1105927)) (n4 (l 3244303) (l 0x7e83b419a0ad) (l 1105927) (l 1105927)) (l 0x7103701b00d0030)) (n4 (n4 (l 237573) (l 1892455) (l 1105927) (l 1105927)) (n4 (l 34638307581975) (l 35738356260913) (l 1105927) (l 1105927)) (n4 (l 16980599003) (l 3244321) (l 1105927) (l 1105927)) (l 0x70837419a09d)) (n4 (n4 (l 0x28c06602b013808e006) (l 0x7e02700f801c) (l 1105927) (l 1105927)) (n4 (l 0x24806401600a004a004) (l 13893165199) (l 1105927) (l 1105927)) (n4 (l 0x7d03d81dc0de) (l 47832446984199) (l 1105927) (l 1105927)) (l 56627600613383)) (n4 (n4 (l 0xc00508270130090) (l 0x6082f81780a0) (l 1105927) (l 1105927)) (n4 (l 68723839311925) (l 0xf107603a01a00b0) (l 1105927) (l 1105927)) (n4 (l 0x6082f415a09d) (l 62125695639569) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 1376296) (l 7315234853) (l 1105927) (l 1105927)) (n4 (l 0x1a00b00500244118088) (l 0x7302a00cc028) (l 1105927) (l 1105927)) (n4 (l 0xfd07d03d01d80bc) (l 3342703) (l 1105927) (l 1105927)) (l 57179973926980)) (n4 (n4 (l 0x7e02600f8018) (l 0x6c8284132089) (l 1105927) (l 1105927)) (n4 (l 0x6082c415e091) (l 0x7e82f41760b5) (l 1105927) (l 1105927)) (n4 (l 0x3c010007403400c) (l 7315267629) (l 1105927) (l 1105927)) (l 0x5b027006c01c)) (n4 (n4 (l 3244397) (l 68723570810909) (l 1105927) (l 1105927)) (n4 (l 2483101701) (l 3309861) (l 1105927) (l 1105927)) (n4 (l 2007267) (l 1089541) (l 1105927) (l 1105927)) (l 14027432133)) (n4 (n4 (l 1957999) (l 57179973910536) (l 1105927) (l 1105927)) (n4 (l 0x70830414209d) (l 0x7303000cc040) (l 1105927) (l 1105927)) (n4 (l 12550856883) (l 2056419) (l 1105927) (l 1105927)) (l 1105927))) (n4 (n4 (n4 (l 0x7803900e0064) (l 0x7103701b00d0050) (l 1105927) (l 1105927)) (n4 (l 0x7e830417a0bb) (l 3211601) (l 1105927) (l 1105927)) (n4 (l 0xf107703b01a00b0) (l 0x73833c18e087) (l 1105927) (l 1105927)) (l 7584161895)) (n4 (n4 (l 0x7003580c0056) (l 15906349229) (l 1105927) (l 1105927)) (n4 (l 7047094341) (l 0x66827411a085) (l 1105927) (l 1105927)) (n4 (l 6510329888) (l 7584096337) (l 1105927) (l 1105927)) (l 1106053)) (n4 (n4 (l 1543577607) (l 1677910025) (l 1105927) (l 1105927)) (n4 (l 0x7e83741b609d) (l 15034163414) (l 1105927) (l 1105927)) (n4 (l 15906480325) (l 13221568645) (l 1105927) (l 1105927)) (l 434181)) (n4 (n4 (l 483373) (l 0x420050018008002400c004) (l 1105927) (l 1105927)) (n4 (l 13355786375) (l 0xe805802a4148088) (l 1105927) (l 1105927)) (l 0x1d00b00548298148088) (l 1105927)))))) (l 1105927) (l 1105927) (l 1105927))
set_option maxRecDepth 524288 in
private def pPos : Prog := (q (q (q (ReplayFast.packedGroup 6 0x85e416ca651497298c54ac81aa8b7790e40cca07912a216ea2edc199487246e42cda07912a2174c914a9310b869bc45dc8dd16462486473ca959583263455dc8ad15ef2b0a4125ac396d7280e419c9ab119b2b8c526c95a08b779bc4b38abb915a2172eb64af014fb2b5e4aa045d3cbf2716455c895140f2c8c42e1859b03325b25780b4e11fb2b5e42e985cb524219647f445b3ecb2d6422e5cf71037271c48dc8bc90b9663442d9b0290ab22ea42ddb65909b24bc50bc82d94971174f2fc9c5912a281e42e1859b0332196567491b903722ae4b64af015af2a7e40b8b4e13032172c5e4a2f104f62a64db484d9073291c4bac45bb9ee216ea2e5d819432209edb4cb7088b87166c8dc8199487202448cc81b951622ae503ca5f92d92bc053ecad79577255022dde161605111ce7bcafb908e516ce36ca4e08b4728042d145abace218c22d1c26b6e11166e0cc80828b2706c4b64401bb662006a2c5db3103f512cee7c84b28b0722e498c4363df720d8a2bdf3f10ae794e50e8456bd1a26cc42644563dde2d762175cff105d641422adc9992ab1154e330b1788a9759c426c4543b6628c8229df3f1105114cf08483ca8a57010c07c45239ba202ca28df5511051144eae8aad88a178c644cc91b082470ce4091450395a269e40cc865905f270c427dc5916f9113cf5dc8ad13882b0a2275dcb92ab23b64a6844e3c5b2082d3aca33089b7b4c5880a53089a7d9a44f044cb8932db64268891955326942231c0d108c5130f9fca7f08977992556c44b3dfa20542255ef0149620162251f6b91a22336224de4d913c1124eccca5b903f1092eb38ae515e6253c503ca25912a2092a245da792c12da64d684483a06211eecf8a67120a111cf968a0d088d703442214463abf2d40222defb91cf1016eb38805a8657d1c419541c3e762070a229c6392f41112e8f88f915df1110e51ca3d88877b7e50384433c63201456ac442ba972c9e2211dab92631106f71ca8b912e1104e47caa9888171bc4cccad90880712c43b8425be8622fa412d43fb9472c062159f53155620aca1a1c3436f410fce5a8b50087d7d7e58ec43e394625f421edf11909a2a0621e9d4b10f110f2eaacadb08787dd6527843bbc8a275621d9ebb14be225e21d5d719421101ef9f8807a874702c455880a88737a6e4a4c96f08727b6e58d8438bdb7283421c1d43948610def1d8863086e76d65898436baa325b44ca8435386a6d0821b1c6396a010d6f5fc83e886a7a3e537c96d10e410d2f658a7f08687b145428433bc2f28f82199e8592f02dc22185e5b906150cae378a9788647cfe49cc431b89a241420a9e89902a50c4ed98985083071ae40c1430bb6620aaa181f15135724e6217dd2b91ab2d8656ac42f380a25562175e1794b610b8e6e8997885b76fc4bfc42d3a3b218c2165e85932f22ee49cc42c391b213e215df2314ba10acfbaca12881f71d4407dac58855707ec3a442a381e2b94214dcdd128010a0f028af3084b79ee588c4233ecf203e2149e1d9052666a2145c5491c62d2c2149c87105260a2c119a78904b60a4c141b6b16b7208cc2144293ca820a0a145c25b04665804141c25b2ce26cc503ca7794602a164318ae510cb26f44700425b84b621c213dd67135a109cf468905084b7096c670825b5b8209ca055ceb1663202ac53c427381c24c65b4c826b68c1098ec4ca12084b708cc12d825326324fe5b4c826304d7ab440414263e6f227c51f0425b8ab2dac454c81594c62cb84129db315bc1092e978a080848789e5ac84233a17208cc121ae111ee242e4121823305c1090e11991b948e2af4444c9849046642e418482330d423324119c23348e222450ec824304669c02121f3e104660d2211ddb314ef108cf630823300e69502115eeb16e7108ce85ca6310e6208cdbc8a0f16f429665bb8a1515e329225318b7a109a263e43bca8190456d822119eca9338208af7d880731c41088e318821b95f2b942109cbf10031082e05c8b796861080fa9c8ad883f71964818b42148f23fc20f9f3f94ef107af8b890d94661078fb5880728277a3e537c8b79017204ea0bdd99902f5076f368aab16361074f2dc9330839796e443841c3d96224640bd41bb9aa23e44d9c400b9cb2002a0d9cc5154e1052e538814a801783c40054063e132018a061e239018506aed98a7908347dde554c419be4b2b9c20c9c7791761062fa789bf91d31060e2b8aad882f7cac540c417387a29de20b5e37121a1058fb5c8cd96ef200e20adccd96fb1054e7fc84788297aee53784143ee62d08209dd799686104cf958a77882571de4091cdd119b1046e95c899955b1044f99cadb082179e6537ca9d919329f42081f2b135a103ee21ca6f951f202e539040f3ace2b942075d6714372b942071ec7160b231c206de5791cf1034e7cca33126a297c439c40cbc232674583840c385a2964205dc8f9626102ced98b3b132f102af76c9050814759c404df3f943726b42049db312661022ed988db081076cc432c407beaa262e2039f3f9263101aed98921880c7cbc5898405b87a2cdc2029c3b110720f62025e1d92bd1002e005b6d92f61010eac888d155b100ee48c9a50806716e52b8402bcc6205652cc4023edb2a9648bc401ba0623fc2009d9f94fe1002fa80983160a2d0c42f8803931325f42001c4395c61) (q (ReplayFast.packedGroup 6 0x170c315867b0cb110ae6d896d90ac2616584c9d108cf7d4e51148b316a72066433da6f123827265a7c9d610d162805a70902133723f65614b51958326a64c6894714072bbc54ccb2c107a2934434c842b34123cc4978955105b24de2215e0f10856c86434d82988cf70664c0c814b1662d4e58a4b53903321a2c7ec99d958326a64c688ad129724964500b4e12042b0a5a8ca0396582bbc419cafd91ec2404433d9a090c365ce233dc67b1d221a0d90c869ba3520fc41b0af788d2715640cc86590d2618ac339a439664218ac34d859118811a6e32d862b0b86634434d85c3033290e5378b4f90cb618acaf0469bb1a2d4e4c0ca4d124b206640a58ad141e286a434d85ab38621d422d5e0f11662de65318a43914024085780ac296a3280e59609ab15de21765894966109b221c523c85ab5eb2190d6c8469bc1e298c4bd884d12972052c74893888d27196c14c468bdb125b25a7c81b14de2a042341e6310862cae494881594e42b8c55a8ab008cf736c4b6caee930b119ce32d862b0b8619cd21c81990cb21b653a885fa8ce7196c31585c30ce517ee0cc8b310b22192c2a485fb0b9519cfa9c968941125a25a9c82995f125a2414caf295271172e59881991a92172d37845fbb932b5e525885fa8c97db4431d85495af22b45a3cb2c137a29bc230de17909b117ef378814b24b2550232dc1994872196c2fd96593bf2d60489085fb03325965ac0a4393bf2196c2d8862b0b869a64e2090215e02d3855aca7190cb2638430dad011772da65a6c9ad10752b0a501c86510c9656c4278b6115fb2bd8475c8f308c971864b2c82310572bae5a0897508c3790e40cc96596b027104efca69969c2bc04c68861b4072b0a4d90a0512b62192a2fdc1990106066432ca4390332170c315865b0bf60e4415c95b10ce69d4436c975101321524568b4791c62026da5846738b8618ac32da439033217ec1c895b136423ea40cc866b988218ee5dcb6994de217e4d6842a3833290e53489b212ea2026415145fbc87217ec0cca6993bf23525378866309e63e222fdc1994872196534c9df90332aae41c896c94fb235242fda6f085470a8c5dcb69969b29bc44a085f937a2d2c5728ac9922628802151c5491052d1e589482a28cb7166c32d81992cb2d604efc862b4d32d38431d8bc90c47164432c463b8cb60664b2cb5813bf218ad21c81992cb29a657809c416a7218ecc68a03909e6da05028880126e289e4b20463bd262596560c8bb96d32d364d6887a140a2dd4561482310c7680e230df1790332596517898d1407213cdb40a05110024dc43cc8a188cb70664041865b0c56a24232dc65b0c560e8232dc59b0b8618ad21c85594d3277e42d881990cb2196c36c887121e2de640cc861b0057198d378465b8b62d4e432d802b0c4616c5bcca6993bf2066430da6f10cc613cc56898d12d9280e53ecaab90bf5186edacb09941e260646a49bd10bf2b9457989ad16cb291e403caa9923f294643bc99190832186a331c59115a2178a32dc43134a24cc40fc88b10c26396585cb1a952a264641a88be96a0100af84ca0f148825ec594cb2711cb203a55804633833290e4048865923322cc5700442b885600ac319442b9b62856447498588c5718ac0cca439233210ac32c4633d072486447490388c570664c60859b0c560245a7c85c31da2bc056bcb4e165f216640cca439233218ccde09a795772da0432d86630cb249642c885e36582bf654cca039021262c4808a94159a2866434c93788cc790e40cc85c30c560244768b4f9233218ccde09a795e02aee5b40865b5af2196492c85916582a66501cb1293162178a32def015af2d38597c859921f2196c97882d92aa265c4b0c865924b252e5960a83115f2a6650e8a0390d3204249bc4503a4a2140a32dc4d90ca7496432c4643d872190a2d5caa10c86b0e4428421b8ab223a487846339da2d3e4efcb4e1140290e40cc8633010669e4a9c81992cb213cd01c821b24a216aa10dc5b12cb2066410d8231607254c432cacd124b2136210dda792cb2066415c865924b21645b8498b129c2bf657b08eb95ca118ce768b4f93bf2bc05a7087611da2d3e4efc81990c6656c5238865943a2496410d464bae0268247984643e13211c554c463be072c902319c2b953a25964500b1795e0290e40cc9a79577239c42798659407216442f198b129c2c4a4c9cafd90a226562315c1990b8616022e5ebb924b2172a22dc45b6571188ebdcafb94ab1186f84c9b591542aa6561c8be92231184e218afb91161182ed3c86030a920082301da7957721525b4045fba4b2aee4a9045cb96626cc42e545f3e6f213622f5db5122a287e22f1ce3934f2df222ddc7095852d4658c095408497170d36c45dbac6286c4eb8801106f1170e2e184a08ba75b25780817163723164cb897308b8705e42cd91b9033290e42e1a07912a2174d3788bb92452176c12586d90b5719642c8b70884973dc521c8199237281e44a8922952629bc45dcb2310cb259c55dc94b915a218c561496c95e02092caec99b94fb2b5e483c95415fb2586560c98d14072bbc5b08853909b2554541845db8ba6176c54cb6b10b55176e0cc8659487246e42cda07912a2174c914a9310b869bc45dc85db0b76b064c68967157722b45614af01049680e57ec9ab15de2d84589484d948f2) (ReplayFast.packedGroup 6 0x19cce70468b88a29ac2015e0f16d72c6a5580a4d95f3277241b4469b8ab21a6c3d8802b0cb690e40cc86590d163664265a4111df20264d90866b5691132e26582988d172d84265c69b0ce62904325c59b10e11a6e0cca4390cb61a6c32c8b31005619ec3259a7142b289642d8a6994f5290a4b2cb17969c2bc0597ca4b109968bc4c68a0391d929bc40d590596d023904aa4860bacb208c525485a329e285e457c8c7126e2bd440bd8a188997a4c4b2ca9215e02d38433da439033231045dcb4d94de206ac82c87a115f2168db28a3f153d2404501c9d516d01168e118a4a929e28742325c1990cb61a6c32c802b2722196c34d867b0082066521c865b0d361965bcc802b0cf65ea234dc69b0332188a34dc69b0ab236640cca4390cb22cc48dc802b0cb69a44325a1c11b32066521c8659166246e433d8bb94de27264eb0b4f958e240857809431525290653fc848a8c97066432cb7990cf6b5c57d4905901251a6e2ac869b31a28bc412581994872196459891b90cb6bdc543cac716842cd4549c9d614de29b644a8864b0c6251655f4b6310b4621c2325c1994872194d378469b83327224015c65b03321964598867b06220664339802b148216ae04188708057066432c8591005636648dc865b033290e432c86d94ea219ec5e48549527216ac220402b8ce6196d3b445ab91722cc436ca7511792caa5010b5d107725aa4c7499390b56016232dca990cb600ac339818888e75224ec0402b8cb600ada9c92d9671289642d8a1b108e675c2015f5390cb61b6536c895141e23f8521c8199527206e401586588c5713cdb409d5116e24dc232dc65b15311a4f43888592ee2dca232dc65b0ce6166c349862b638215640cc998950f290e432caf712ea2634404c8c411772da653789c710d3518ae315859b0cb619cc349a7510db201cd0f882991b32192d43c85590b62066432c807309962a02325e6994872066432c8b3100e637646cc867b0ab2132c0d0462b8b36196c339869321e29dc433d94c08d273b85a9c842103320ca4039b09089979a642d8a66924927104331a61925626b4232dcb610cb6092ce08465b8b36092cdf4824b03321965bccb1e903321965bcc86d9049601cd0f8865b34a253259a8a95950f2994426597508cb7254440c866335a1172e2e5a8508b872ee5b4c99788ce719ec0bc45cbb232ca2233dc1990106066432c85910cf691442e586734872170c32d86930c561b653a881990cb2192c5989d61231200c537886633262182a325c67b48a2172c349862b0db29d442e1865b4872066445c93190cb2cc64e18864b6b41172f228862b033290e433d85cb0b861a2c32d8659166275853788bb90c369a442fd8fc08d17172c2fd867b48a2196c315a439033270c417cb3a958e21a2cd90af712ea23f648e8ac196b022ee4810af014de2d465894a4e95d022be479845cb8332196459885cb0c061a0ce4c814a8b9719ed22885c30cb618ad21c81993862b1c432c9b212ea2026432585ca8bf719ed22885c30cb618ad21c81994ea21b6432c8b310bf60a8ceb0a6f1231264e42e4a6910db29d445e48549105252a5894925967e2136527497508c3790e577086828547066432ca4510cf618ac36ca7510b86196ce1888b958e2d68488882a28bf7066521c865948a218ac36ca7510cb6170c2fd4003d2b2000a34dd07121626b4233dc67b0ab2066521c869b0c368144c7485a148a2196c2e1b1c9109218ac34599d902e2aee4370469b8d369144315b5390cb6170c31d82108be78ce472c8a510282668231de4510cb60a640cca43948a2170c31582f90c761a6c30d85f3153118ee5dc863b1a5117cf22885c310c2a1040cca4390cb670c417c95811fb218ad60ca901033290e5228865b0b8670c417c95811fb218ad60ca2996a7217040cc8659386291442e1865b0c5690e462089c939f2172a34dc67b0ab2914431586d94ea2186c32d85c34872066432c8b310d3616ad98c8099263281246eca5890d0791442e1865b30d116ae598b7092f02052ce4cb5d08d3790e40cc86591662914431586d94ea270c5ad4b709168228040a5abb968f2b264d70809b5db229e57b892316961186e0cc86590b2219ec2ac8b310c361a6d22885c30cb618ad21c81990b5675853788bb90d063e822d5cb310c361a6d228862b0b8690e40cc9c310b562ee53789c71091642c454c92e94db116af21c819948a2196c34599d90c561a0c500b4e12042bc055acac296e12d464c68a0395de216ad37892596582bf65b089231497285e42f945abdde2914431598d10cb6a665960ab190b5668242dda4e91e6116ae53c9b2108b2d2c2341e4390332d3e4568a6f08c37066430186588b7787e51dcabd15031180e0cca43948a2170c598862b0c061824301a4510b86196c315a4390bf66344598a4510cb6170d21c81990b967264c98a6f1407249642dd4603c8720665228862b0cb618ec1c883b9166219cc2e185fb5e411a6e0cc865948a218ac36ca7510cb6170d21c85fb48a2196c315a4390332164436ca7516e122f24c10864b0f9119ee0cc865948a218ac33d86d9213219cd21c81990d363b44c9896a94de21644301a4a10c151a6f228862b0cf61b6484c86734872066434db4f900551a6f2288b310c5619ec36ca75109f519ef228865b21321a4c0cc86734872))) (q (q (ReplayFast.packedGroup 6 0xa1e56004173edf20f440b9a81909b2de64268a4790ee7aa65b94ac396fb1090fb2c82428ed7d9c498c4763837218c20c5e6d103151d6f08cac7936f11d4ed5c82708e9735656ac4743d0f2ce4239df09921511ccf8fc8cd95172c742395e2b96bf2c562391e8214bb11c6f2488e7887b7a1e547883da8e27dde41b44703b732d0c2371c6e305a717ec379d99921e10feecccb2988df7dde4abca5988dc71b8c37d83fb0de649a2375e5b90de20dc21fdc6e307f61bed1f443fb8df61b8c1fd8f710bf689c516086eb02c22204514819905a51bee2fd86eb0df61c2e37896d88df71bec37586f30dc617ec38586f136b2c26489c88e96f425964b3cb21950f21c0d2eca6596d111c2e37d86f311d23964dd446fb8dc61bccdacb09920b217ed13883fb1d121bec379a2408e0754a53e046fb87f61bccdacb0990dc63dc42fd8e088de71bac43885fb47411baf21c85fb03321badbbca5a16a72466579c86588dd790e42fd82408dc71b8c2fd832b0dd617ec5f046eb8d9617ea371cb210bf51b6eebca3d88da78f04074aa488d47b0e4ee0a3394c6283c4c54a1210d451b2ecd481788d8794e449886608d7788657dc8d813602d4042f4a7b95e329a02359e2d94a611aae1d8aee88d4703a472cac395c42d0c4dcca4d92fa2336417da2488aa7154d1dc44e3e0f2138a321e631443230a22e9d4790ba514ae518852a8a8745c42a14483e762120a2ddf4795ca118efa3c809a85472fa5a18b0f96a011a0f8288ae149b22fa2279c33909e5180e97c8df9623112ee35c84ba88c737e52cc43fb953217eda3899994b720fec231815929922da40fc44638942118a0a5f7210707ddc5730446388c6134e37885fa88c717ed138b471333296e41fd846309a6102c1b8a7713a428002269c1590c724b64269a5590b626162269c9f90f72d9a53b8a00128a293c436884d336b272e4d2883835ab1118fa3899994b720fed138846308160fc41b8a77136b2878547caef90da2d5c583caa3115627642231d2d91012124d520935887f789c4195b5f137b2c26561c9b5907f6c4c47d8815908c50dcf84c837288c77744231a3d887f7b0e584c9b5953623ec58988a3907f68f643dc846281176265754442bb57205ca281f65909b100af078ab010056c304b3c836888e76ae4d6845e3806264e5974443bdb1207622d5c1c919f113ce6e884f289973de4265461b8236b7c2331c1394cb22962279c77913c11a6ec8caec88317be64bf043eb83160faa319cc3917d112af5d084aa8a376ee428d467bcca2ad45a10ab7902b2bc22315e2196841172f3b885cb0151092ea58842285a706e5b58b5e905a64c620c9f539032510ce21984788cb785e540c44fb9c7213ea335e1215a51086f5f89439597106ae5b8a7f08bf717ec2d887510356086c2fd85b10cd6196c048824b033290e48cc862b0ed219ec31981794d32a464efc96c94fb2bc046e885595772bee4b2c88510d3621c564484f30fe22fa4331b50136324aa2279c0596c2200c57b0466397d2d0c466892a92da2a922315cd990c551a6fb5cafb961323d6561c822108f2d2e45f4465b8356092c2fd867b0b62196c0bc869b4192132c54c465b8bf69a64335a4390332196cb2c91990cb2020c33184f324a280e232dc24b035617ec2d8866b0cf690e40cc865b0c3646646cc81991ba2aee4041a8294ac2bde5ba49118835719ace4885fb0cd663221a5f2b1069518cf48c867b178236655c4424b843693422fdc2990cd617ec12586330cf690e40cc86592332de640bc81ab4c6206642d5abb966a210ec42841abef3206ad4acb351577286842f1b238887786842f1cf5914b118ce04881994872466548c8d990cb27264319ac712ea2bdc404c92510bc5092e3359c91049519ce928941884970a6433580914872066432c8b312332a46412580888bf7086c33585fb0ce610eca44853108e6132d0aca2d13312a1e521c81995ee2140c8cc443b843617ec3398a990c022c222fdc66b392219ac048a939053271c42fd421b8cd6086c0489c710875002ed8c800a88772d6496c93f91bb210ea305c05129f1086e335821b392118af48cab88843719acdb045fb98d22a6232dcb5936f2b1a432d461bad72dd25838465bdae26de4265a1188d3793e57888e7889976624e6896f9644119ae33584cb0d36196da9c861b5d1217ec2d88cc149a1122e6ecb0b942e21e25358461b96c2186c14c867b02f216c43f08b5925b201cd734adf91272826230dc8a9033290e432c86d91cb21ec5a9c82990b2258a2335c66b1b32066432d86591662de6434da0f10c36a4e432590590bf659642d886730916934410da5591542322543c9528843742657dc821a89179a640cca4295e0292c4810a719286259653d4a9315242d3858bc85b10cf690e42458c4131a280e4764b6810c569bc4305b65147e24042245c67b4022122d658a7f88bf7132c14c461b8cd636640cc865b09961964598869b213219ed3a886d95272186c82c85fb085616c4045442bef3242640cca2d1117270c4039b5a10856d3e40a545fb8cb61a6c335a9391b32066432c8b31213219ec158808b8b22d48230dc4cb5272186cbe486d94ea2066426586592be2dc253d4808a8c37196c34d866b527236640cc86591662426433db0e88cd72d84265c69b6b921a6c32d859b6a72) (ReplayFast.packedGroup 6 0x4b64054a72107c668c40dd89134bb25264a7c81394cb2036d2a48a5881b717ed2ec861b0dd60cad23cb3510ce21c2d6f880db03961c8a06dd6590dc6036a489eab147a293c486cae993b610f8e2fd80e309a602a53908f2105f61aac30d86eb065689c437192d937f20f8cd9ca4f112266aa46a8ae9911e604e532ca3d912b2296523cb3510e16596415da5d90d26076d4a8b2d16172036a349d6595cf28964349b7388577072c1cd43e3b7f2a8642fd80e309a602a53908f2105f61aac30d86eb065689c4371aab11f2255c52eca3d912b25264a7c866348f2cd44385965903960e6cb688f394c728964a6c8693e1720de40349a1883975964371a0d901b51aae76cb1694b4202a436586ab3441134e2fd92d94da2134c46181ca89a7134c42842fb8bf6038c96cb66101d20bec3a5c6f110a10bee76c82fb0e961b2a071e27101c60cac375b4512ee21a4c42caef91f228f65afcaff881c789c476cadc93422b8a22a5c6e30ab1250e2d8a4f88c371bc489c466b8de2c8e20b9e45102e5212e35c884a8e9774a43a5467bcc6219ea00ddb3100350c4f2dc83128547ccc41514713aaf21c4a271c2f109c51fee86c87fa88d7bee584c85888e776d64e88846b0e75060ebbc87208ce7ab44339419b9ff2c76206dc23164c2036d41c470380b6b94414846a399221a8c381819b1eb2a6c513881831a325a6433541838d461c0c0cd8f59536289c40c1861b0cd7200c33586e361b119ae409a95946721b8d918b3594ba291c4449a2190641204e371b7b08c371a8c30da9594672b0e435c96912672b7c4ee888130cd633647e8a1215eb119aedcc866a8d471a8c3818a988d47066c7ac81790d4691c40cda27152b28ce44a181830a96038d7ac83e3057634e4b58893a81c7066d138a3390d7291e49e88f31067203a4be843e3c8e2a56519cac395eb2a1e50e8a27907c60ce4075837925126ca22a5c9430306066c7ac86a344e291c54aca3394ca29b2523cadf12672152a0c1e3391c92060d6f849438d46186c0cd8f5944e2a56561c89432d3232424a1c5fb128634650ec4943c8e217ed19c86b9128621e5bd8854b01d6038d23c83394ba2bd6466c97d1187256824a1e25156128ca5b3c418395e2060a209e95927a2104a381c61b52b28ce435c848107024a6594487c10e0524ee30da3390d72d0c43819b992101186e0cda2710c3624ce2fda1d88a9717ed86c854b6f610aee2fd82ba925736256f8461b8d72066d05ca3391b129b2430d4813d2b277452ec93b910251a8e0cda9b121e1066e0cdb361587266040cdc19b4672b0e43519b991fa26f857e492b95ab11a8e444819b1db21a8d1a4a9594672b0e435c9a215ce2d6c4478a8d96e22c4c4ee8a3d883378d254aca33958721ae518c91b1122215c56f89dd10336296589893b95142bd6546cab796861066f4ac9bf93ba2c4c56ac97716272bd65a18b5b103350aee15db7b09247b0e5be842fb8d723064ce8a64913c20becbe8491b80f647452e04913c9e253e5618986092178ae57c8a3d89207c2e41adf4f106b523ef9d8834a91e75b44004437be2a20dea475c2d924f1238f42cb27891b72b6596cadb091a7574492048cb91a24ec456c4583e7f2160a461c2a13a52b56245de5512c72d382459d78907565562455d3c127f104ef77c8ed93ab121af014886b0275228ec40b59084e788c4139410b821600e21adc8f135f20d6a44dcd5150e2bbe2211c7d90845224fa38854a911748c5aa897509107b0e57e4487bac729a22089f4594e62044a439c05117a25002435cb793101218e4bc81314661006e00d865890b76bc56f8485394f284c4041484b99b246c4ce8b7d0908742e42fd483bba722b62419c5913772d102415d55915b1208f24cad395fa24dc240df3310441204f978aa9890177624c1c99788f9791c43e5473bb6b21cea28dc65124a2146a0b9f2b102e5200e2fdb59884771b8cd6c453bb6529a4429d47fb9ea220c23a5c2a10e9602a2171f551123292a2109e971042514ce11c85328717c7c5ab8838b2cf2c8658f8b5714bb2cce533c8ab162211c0f61c870319b1056e6e8877902b51f4ed9882728fc76c643dcb5008a6759e5068b1b125f223c589c853329a2a8e43ed971900921f8da2c882104a21f4d31ca5996a020bc43f9f09942a114ce29986e32cf2c6c403c92f9488255c43f982e30ff6dc65bc8a3b14b7208ea3fdd67941a23de58d892f962725c6402487e368b2208508482510fa674e531cb5012f32c3c542842e38a6659e506887f31ef24be522086e3636201e589cb7b134a25c64024a5b936621f8da2c82e35b611fceb3cb1b12ae24be4299a0d10df236043f986e36f6289651ac47f3acf24be5410b1b141a2c4e4b8c80490a3276e437da5996a0204e4d8cacd91042b6c50849d392ab2aba5a1845338dc659e5068b1b125f223c589cb0b942e2534522085334ba2de452dc9b310b628d6531897b109a29105bc8a5a104e6d342299c8f12cf24be589cb1b141a285c4a68b0b92e3201252d087e38fc6966409c85328fd78424aac47e3bbb21f4d31c9401543255623edc6e343b11f4e1289dd93b7298e23e5c919196263e23e1d4b127311eef0dc84c28f676cc47f847abe7621e8ed988a208f3746c518c89995ab11e4fb58878b8de20fc23c1e6596e411def0789b591542)) (q (ReplayFast.packedGroup 6 0x5e44f984309297c7c5ab88b9084e787645a4a1d904e633c44a5ac912e92a3a5550494b9296aa84c14a47951d2014a4a5ccf143028b25390894b22c25e45a4cacb96942ab024a5c55943029c85164a87919e205e44a58adb0232286a571e479003610c250dccf10616bdc42188e5151d2286a56dc55950f20aa41859b290862de655a0a8e915d21dca4a5e37945b20aa557897b90616252a139c2736e62050d3b0b4a104928605164a7210072a94526ca9d92ab29e64dd88018929704cc2184273c13209cdbd4a8e956a2a965550ac914592046572c8a1b80726545528989949b2646425cacb96fb2286a139e099086233c4ba4855904e6aa85a50a2c95cb233c401c991949b25ee42b59c3884e791e48b080538862188400d4a1b93164ca237defb12cb2276513c86fb17621bcc878877938d11fcf9cc84d335b11beeb2c8069121277e59844363b442064a409e77932f261e433c88488fa745643e94ad3b27200c4055b6108187030d7dc8ad36491030e1e48ad344b2030c40983630df69764b3c92f96a021fcd9388a1a8df70d8c061b2196a02cbc450dca1b1ef240221b1c6391d81030e56984530fb6030c409a2594bb259e411c804925f21f8d2209a5114363de41b186395702146426886fb4b32b365a1887d30272014d4f083f088a7114c50d40c38fb6d1c40bca2711026030d3b8844b04e61bac4a5a5d884e72024061c8130f62124c205b0995872d16406182734bb1030e02480c32d2109cf84cb2195591204f12c8ad31026062d394a52907e24d64d289b3104e613441b18a1a95a70e2c3ed45bbe8e216ea189e77936a20c4a175d0310f66ab45b84aa096ed2cf64175b6d11af213e41894acbc2f256c432caad146228f82561d5b1003523ae22c88ea91c7170c4714abbe762cfe4cbc8679157518cf7dc8d21699218cda804abbcce2cec4088a2594d3235a4b6498a103b2170c3e1a7f88c473be57b8862323a26242311ddf91df241657b8a13124a2194460899610c4690451388cf96a32dda51008b4156b2a165a58b27912628042559ef6137a26a42555daf15a6241c2551e01943f12a6f9fcb27895276c8441447c3b5721f0a545f1e1371205220d5ebd103552a0e85cabd114f69fc22d5ef7131225d4432889190b5529ef7d88c790f32bd82539d9291291278f75089e294d745c400d41cbdb72072a531ed61102208a252dc6a30525294f83c82a89497b1c57b8415b9232d5440e4a4e8815769242ddaf008f9724643e593890f3273c405588289487354577c9d796e51048f728812335a104cf22899990e62dbe41e88133148605ed95881735ca2de6523c84d14fe26b44abc833902b6dca228def712ea2194428d86b16c226b4480caf00948742e451df6f909b128cf8f888b285570aac14c458b8b160a624b1c9630531226e44d82988db71b6c14c46a38d460a62515f2090531104e20982989447d42414c46d38da60a62321c64305311aee35d82988c5718ac14c467b8cf60a6250dd1b95981000e0018298942751a414c45f38be60a622e5c5cb05310c2e185829886a70d4c14c4a0ba9920a6207dc0fb0531280f0d4829884c7098c14c49fbcc520a624f9c9a9053127ae4b482988287050c14c49e398d20a62061d1b90185276f5bc82988b6737642d941a3afe2068a459f139097222ca4e9dd515a720aea4e5dcb94e6214048fc97713ab11fcfa8087f34b311a2f82c868a9387c4e5a98b1b14cf2c2e573c47ebdb72182ebf8ad610c161faa4ddcdf152a126ceb80a70893576ae4c7849a38dc6d662359f59958e297420fdc1fb0531162f9d8858a90b794c4359885a93378964149c29305310d0e528834293271b8d2e844cb9ef2132a4c1cd311305262e9dca5d893072ac439c497b89a687624b9c4d34ba125afbb88cb891a70a6519c88d2825765e4095a7f092c7b0e54d8b20892b766c42514953c5020a624a5d67925f29102435c26b269105ae258816a8217464445c9d608997132c435810a92778e64cf0add92741212e35c884b64a22b62349e7316672a98213df47104f50aee254b6108fd768e43f542dbafe253e20c9f27903269fc2161d30905850d0e3dc8342821729453cca6f91932042d1c8a7d08fd71fad6b04663c1a2a8c533c41cbba8299e2479c6e369a11b6f4aca9b13a2242a561cb4593ba2cd4436da36885f7134dacc40dbe9e2a8642a8470b9b52cee244defb944325362415ca315432346441543e3ed4258e4984432b8dc6de42355eab14bb1134e2fd999921e217ed13880e309a61aac19586eb07c6354444d9af901a206edb94b3510b621c2a44dc5fb01c6134c355832b07c61bac7c8889b4ee24b654a8b1b165a2150585c80db0e150f8e1f199190bf6038c26986ab0dd60cac17da27111e6768409ca6590396198d898a3d96bf236e4dfc82da839717ec26980e311e67684ac886ab07c6dd652ec991968621bac195b3510e16072c1cda0d91225072e28c80da91e717ec07184d30d560f8dbaca5d93232d0c417d861b0dd60cad39096d116a223cd23cb3510ce21c2c06d81cb4ad225653d848f38bf6038c1f199196862d5645a884d30d56dd652ec86eb44e223cc06d870b52b2bd62479cb512da28364490839b6c722964485a7b081b717ec489c5b103771bc488c43e38bf60bec07184d30d561bac195a2710332) (ReplayFast.packedGroup 6 0x3664244a4d10526d5a21d1c55962420d6cc0046cb8ea2b7c520ca2d958b10d6e6ec835b0d960e8d038b1f112f50e8e1d1835b28c11b2f5949de94db237641d1835b41228aa4365897b5b923b656dcab211e42c2845eca32913969762365c3a306b6824487886a30d9621c435d87a30ab10d6e1ad864b61c10d6e325948107461a8c6ecaaa91c22aca4325cdd912f6a6821d1c3a360b21d447b88dd90746dac4325a4d11cb28aa44bdadb91a324ce56f8b6f117020d6c44d80e90ab2368506cab6120d283a546cb40901d283a4878adb941f2a944395b1592b928925b9897f10f56aa64438464b8746dac52688e590c961ca432583a31cb237655548179455221444f9a0e12fa28ac4a088071288217ed62449f38746aaa4325a2a91b323764e50afe101d2c3458f0aed113e6536506c9af94bb25944269a1d90456a2e567ca3888457bb458f0b15901b608aa4f9edb912f5192eb9083a3874605e536c8a5349a2214432595d115e25a650ecadf1645221c4c6c85fa8c973964780a2893a622664374897a87479b641d1afa14a0239646ec864b5be25a65ae0a071522227cd8f8ada893e73965ae0a071522225cd6fc464b9cb2376555491612f22aa8483889612ba2364508889735b510e8f36c8a5307466a84b4c90614a0287656f8b2290c950e8e49c8dd91e324f257fca27149a217edb104a539bb222e4a5889890ea2dc042acac59555282a44a4ab410d370c2c4384a1384327362561db31158629a22e5d77123f1138f16cb0795c3202e42718979026238622f9ee410be509ce13985cb02f222afa3885fa8b97172c4558e591425172e2e588ab4d528604139869b0bf69c85164a2711642294d8b0991968d293c41d19d908d3709cc96c85cb5bf222ad7208119459222ad0c0ac9104e64b642fda2710d36ad0513089f347520fac10dadf08d3789c434d84928b97134c13948ab9156aa84894a4210b9614a2455c5cb2602aa8475091290e622e8533088aa8b9725255a085690ab2aa8424888ab90e209cc2fd8e6093571dada3093f882875744780427384e6050d0ec89ab11560aa46ec93f96a72172d72caaa0915726ac9e48a53615222ad4c049abdc82c1e46ec89ab263122afa9c88aa828709cc5aca1d923d209cd0ec81430ee6376583c93f92632d4e403c89ab19e2a6050c082195542d3a5330af19027526af9fc89aa8ee741c44dcad315be20c2c15488715682a3a5550a87936525d45bcc84d10ee5050e139a1d90286234d6989af151323fe5510b19913c6000c21193e936f1000ed5c842336f2000d93c912911a2080a4f1c30b2661234e46981792162278c3a9b29919e2026a4f1f73145b2278d8cc842336f1050e0a1819a8ea7294c0e84143e8e205e20cdc27343b2066c858817909b291e44f1b01102866bc49e0875293c74fa555047539ff26bc5698931927f21d4da9cb4594ec22b620a1c17921621365728afd90286278d6f8414382868b6543c93e92782bdc4ba893f9263219450bcb69913e22a4a4f1e4794062aa8543caf712ea219450bc8e693491066e139a1d96cb205e5b60afb10336278c1a98a0b67f24f0498c4a0bd3523dc4505b3a90846aa021a9e9a919e242c47b8b7b935e28b6404daa816752282e154a55893c742c438c8eb95e62d76523c91d15ee2126f43caaa08137cfe404dadf164f237444dca2510405066e6ecb07926326ae562c4273c3b209cd698819b6ae2c7c539cadb96201066e139a1d90336126c4f1a1814e41278f0ec827303366fe44f18fc90936282c1a99c395f62128c491843103f76cc40fd4923d01266c5a2ca2795a62ad040a49ab111a2d76456c833964a23362251e4795a6241c485884d96cb2a3e21a9efb144f266240bca0516bb26ac41a989488937b4c4acca8616732126ce1c84a307b2248c0bca7716e825ee44a9858b0861248e378b65940a2c04479883d148f2abc4105930106a60522251ec9127d28b242ac9c190fe20aa4bdc82f90a0770c5780b3a91116d84224ded313362126a1a9f12156820d4c2ac449ba0e242c4a1ca89902f2d1c424daaa107b291e4281449bc3029aa516482a90936248c251419bc3b209cd698819b46f2084c3fdb4593362058ccccb47114165ee40bc8e294591058f83caaf102c6aa8523c828311b6c7443998cd95c7220c2141d579093225220b1e2c90632c74571c81628ff7b4c5430b39960f2abc4e1c86f10ff68b2408c8cf1050605e410da26115c50a0e37883d140a2b945b7c97b95e62646523cb4a100711fee378aaa148f21fec218a26105051fef550a4790de26cc40d4421383368de50ec827337f2b964505821313c7278d9cc4a0be8e296e40bc8a0b0861084f72caaa148f244a583caaf1042670e43fd88db8672a9e40bc83d15e611feecd8ad3163a21fec86c88db1062d8e43994213dcb2aa8523cb07955e25c24141c17907a20a0a0cde1d904e6b4c40cdad3119e2084c00c9a3911a29d844a4a47960f2abc5164ae590072c76526c9919216250e420597b9147605e2139c27343b2252d6f8acc90ad215651848f7100a6b1a5bc0894956820d4e185843080a78764139894b5be2b3242b48559406257a483890b100a60d4d43c93e9459270643f882a92f72ca4421882f9568227cc1148179111691e428d84d886a78764139adf106a68c22029f4714b72)))) (q (q (q (ReplayFast.packedGroup 6 0x264c2acb3c922224c649fca6916d326f25638830b269219843f899395bb2cd2488c8371219232a21d9c5fb5f621cc484c877b0766146da68b7910ed60ceed98833a87671dec84c85fb0e620ecc35db790876716c43bd824b07651deead4877a87679ca484c87b10e621aec458acf12ed211844f98f9907669762011c2a3004689c4375861b67420fcc31186e300150fce375861b674289c41f98623982219aa1f9c61b0dd65ca46f081bb42024c65a9c807907e5008e15185fb004652c400586230ab2294c49146238c46260c39895d1214203642ac8ef948224004efc996136526c4467c94a90af1002f0eca729527257448508b891802a72400549238616248a011c5fb0546008c4f5855927f26f2543cac710496050db8cadf90d6627cc7cca0988287092c0a19b310555050e678892320c2050d810a889195222c24f5e5a90a3608ec4f5814a8047008c4c9c5590f01188ed38862320024cc2011c5b10bf61cc401185e10476d3444c9876b1bc25ca5bc8a8d10fa66cc43d989c11595008f394802322728e643b589da80479ca4678a0f12ba24284d8c964944f21d6543c9179004668e428993f90ab6080a4edd0990e6244e4dbc89a111d24cc4049833b82220cea491d331633256a4864846113e64b0228dccf141e29ca5890851b2ec2976425c97196802bc2573889db12450a8e151a4d085e733c4ca880a917e21d04179adb085472a6487882a31557aca403942a3c9a22a64151840b0bf6876455590f104960c2c678b3f915364c65a9c8dd910a2b16443889f300264325a5094f8955743c42acade900e6376445c875158b264a43218aab6002b7c2431f3f941e233c443142a38546286d6fca4d10816200d7d885fb69a2cd640399df967f23764211a0a140e2b52534c9c7100622e6432d9408943793441518a1b15320782579e2795a91286e1518a9941e2102c67892d95f62286c878b3f95a92218f13c8b990325108ea2c84228d871b0db84498393061562151c2a349a22a644c48a1a8547102c151886310062bac1ada4d10bf601cd9ac4aeb8bf66b62431c2a31e52a4e4511ccf12ba241840a1afe914460bc5444ab411952acc42e8a3095be25b058008c9925810a8e151886349a2102c40185590816260e2fd90010c46de42431e4d10546218c54c95d12142286c6ec94a113061564311ab3090c78464d38b2990f56188c99842a38fb69344794a9392ba2428454c8a1b05e2b8646ec8b8929420a8c4f9a1895da2218d2ec4a1b80e643c256de39944b20fc228df12119e257447809aa12d0273a24c1c9f343124b058c4825910c6ada519840138ef2106c009b65926a2260d1984053948697624a5c9010e16a144c80a8891b51138f1108a5141d297647c88e595b72b4244158bf154b2ac846b8aef90776138c51dedf1267240a519446ab9db2b724754890129d2d1a435548a39ef2228a2e5eab16eb293c42e583ba95c709843994003b4a213443e944ebdb729605204aa91361213ac91c87791ba23fe4134800334a11cce8e48a334bb1138e47c9b712772068a44dedb92392c7c5b48826114c29764a6884e31135236eca880a958629365a18a2c90812a14205dec3932a2730405497f15862976526cb4316f1202ea38df2310e350b6e09c82da879733c56dc93210795112ead490c96e51270f55889c287e7d984e2441dbe3e228cc1c981db590114cf800b0695be10e2f6dc8cf1401230242c49a396992c7c41c5a8c10a66c6c52ecaf0913620fca18dcea928a2084c0e0a51906361b42221d5a961326d650f0a44164b2dde43348fb106e6112c2214163e1323dc42d890c92d021fefa00814892a7b2458908cf16e4294a5060a721052623444a942139d5221a54f0458bd0a2aea5550413bb232a58409d474399e2dd657f894f95302182d52ca18112a7a2240a4409b94a2026a405ccf12ec24864405a1192cb2372599897a10e86254a405d7611802372219de8d10fa606a4405833a92a79ca46788ed91d52aa452ec91f12592d402491d72906611c2f0c0a2c952c21c2a0c1c1834f91128e19ca0515dd270e2505cb3967e269222b1e6b962520c042b140dbd1c25b0406d9a895be1138f3ac84e286a74da4754b18895472a8cc504183dd52ab640c1b18892574da4495419ba6d2144a2b9e3f10ae5026e09493395d511d4e4bca0590ee12a8ee3c8aa2884792656a44a6bd3a229aa231d2f90c72118a545ea592fe22a2a289ca310a2524aeb60892a8007a1a5bc4af4886676cc400d95b13651204ec849b31003609ac0419b2904f24f65638b5d10666204a469d5a938c104ee72ca7a1677123af2dc905902220384d94b709003623ad03cb76944b20a4d2d841738e6205ca3b9e4516fb1086f228b7d087d749c40bc40dbc16205e2115edd102f127ce49c81788e57d2640bc4313cb720c4a42dcf9910b5226f3908ac88867dae421947eb99e21faa305c1390c15094f2dc825289c76fe427141ab9de206aa559efb1156528ce6788a3290578944415470bd5521c2a39df0990e75192e139aa6894e7c48453948b399e222ca465eb5111951e8e139a6d88d7759656449b3102221dac165854947c20c0493c95b10eb1272ed94a879029122ee45d9ad08297c48472c80e9044285240a5b7a08747aaa42acb1210dc68764518a2e10ab20e8c87881790dc6) (ReplayFast.packedGroup 6 0x28cc3ad8a230546a4e5590a88906b69b6424da86964621d643a8a2790787c7841794a43ab524324521a5d955620f0a1cdccf15b725c6506caa91073664641b5a35085e733c56dca0e93b42654544494994bb235c58589cd89467110c84c82a35b721d6c511b1f11466182c17989c344f20f2d2ecb6391f22198c1c98dd901a2234c3acac71061622c2221c75b14460a8c2aca2a14e523024221475b8546134d0ec875b0b620a8d6dc84d3144677e408d804b5f62896534c822b07e275c4c448dd961422bcd300422bdf62b6e4269b1f115e60bca08dccf10546b6e43ad90991446a1258f8a8c154c2270c468811b2ab1012e3ad85b12132288c1519b790c1627a23adc29b0546288c3ad834bd0f202842ac460bdb72c7c451981db1386b4823adc29b19e20a8c511875b0b62896430583793ae2da2431997694d81182e678adb963e2182c2ac97108eb7a1257a04a2395320a8c4bd8a230eb60a8c1a5a6d9009608ac878487b90f6b7659a482ba845708ac428b3f116721ecc0b19c5913a6afa20b1c84110f60aea3d9d45910f64402115e879081608ad6c8b29960421ecc0fc422bd0f208ac2b5a939604221c249de3991672cfc4a2caaf907122dc5608893b4fe240c4a5c8658845744e5810b29106e1012f36cb2310ea243c4205a6d9009608ac428a1d11262bec528487590af620cd918816311762a4a0b1f2c902c64fc4411422bcdb2012d9f484110c5208ac205b3e9082201ec01888330f626c84678adb910a2184c3619df156c220ec3a9461398e271643e9407be7d2b16245de01911751f4ec9c803144f2bec43e9807b6aa247456c098f930e2b5423e9c83336422604549a0194fe108ae438ac592192ad04174822b4312020245df349202260e445d4163ca126c84328b2c95de2ae6435889d90f2207c47dca7791c72aa22025d0f10c52a4e59d088708a070be48e8aed91c821c0428147539376976241dccf1627223c4a4c97192ab21c8c41d422b84563ca4834875326a297c41aca5d886970a8c51190f163e2134c1a58f495322826503896c100950d2f6dc8c210ea2c7c585c84db21d28262511c75b05460a6c4288a230696a1e40b185595b722d65078b121044245e426887d36462184c86487fa8f67a3443d98003c8f2aa820b1edb916b20de42eda0f1699234858908c3922f2058c001434b8696adc450193588697102c1a58559140783c5864b4c91a42c484501a279083630e4558875943a25a046ec868b6cb245e43b8b64102d50d2f6dc8b5906f2176d078b0c969923485890a2790ef2106c61c8ab10eb287441a5968102c63765b2cb3714702100c8bc4a23db72c7c451985591446c324690887300a24324531475b8eb6a12222dedb9619234857dc8ab152a11d6e151875b08b60bed7bc90391842a5a437da1190b62832424584f1163211cce38b6e92852d06569c80239ad24042239cc2152d29ba2245d65952d2c7c4efca0a14a6271c5b749429683216aa37df1f1521216c5064445b8eb60a8c4bd9df95b7230858f8a96908b6214534c965919e262246eca53138e250a4018940921e2b224b748e510df5116e2d8845b1842a5a58f888c936f1116e610a96963e2c2e5484a9388eb70a8c5ac875b05f6a0e56dc8cf163e2182c2c485b108b51d6e151875b09160a6e3ed855889171ec4245855910e7c7c56dca0f16192d324690860b54a2b922245c5b10ab2c7c4678b0c9699211ac0e5a279091695623adc2a309a61d6d0ec446bc1e211adb648c608eb7b6e58f89d0141e2c325a648d210eb6182d52888732ba2b9223adf1f119e2b6e5864b4c91a4211ac0e5a27910e637643ac95d10eb50a8f26882a315310def76c870086070c0c1bda3b16a7271c414d847285470a8c39880236cf22b6c375a5b9037643255a0877b0bc223cc33589930c361e4d34893f96792444498cb69926921984c9cadd90e32d764d588bf9139523ce37888f28ef71badb3c81bb219296e43988cf10d7619ac4c9861b56529a455a093f96792444498cb5396d326f249a4a8790cc24244e3880f911a205224c9f3a10dd506ee375a271182219ac2a581bb0de2d3420ddc8b319e21bad138a0f111d25ca5394a5d96d92a8c40dd9c4935528405a9c9da095b7008c1518adb13261dec2acab2926324fe5b4c9111679217ec398844b07c621ac4d5444b8bf6d18413581113502112cd28477b8ab21dec19df6b106b627423bdd3f93792a1e43bdb0210d351dee98c93f96d32cf242fdb46104d60444d40844b2661264e56d80235652264a56dc0230bf6d9e4151873121322b6c35d85e16f62d345b58877b0ed60cec19546bb99e29ca4459824baec2976256dc0230bf6d9e415185b115b6040412590990e621dec35db00895b717ed0eca7291166976456d9d994e52276c600875080470a8c01183b344e21bac28d866b18221aa228dcd990dc6146c375972950f223a4371a0f144e2bec42d8a0a1037691e48b4b6c91bf20dcd13c87834bb10ece15183b307e6188c2ac400b8616de42311c30b0c45112e268b7990895188e43886a887e70ecc2fd8b0100450ece2fd82a30766146e28da1d88767008c1d985fb05468764125efb10bf6092cb2c88713bf2b224129801b5a929a64e8c83015e021c04428424b99e256a4dac9729259264645f48b888767008c15187310766)) (q (ReplayFast.packedGroup 6 0x896536c86ab11352ace37982a34fc22acc169a1d895679344559834321e24b6437982a36d7216ad13c872a8b57bec56a4472bb332bec59fc93191bb22a6da9c84cb2cb24b64395a8795ee28284728ad490b563ae40c94ab3a1e20d0c2ac99990de60a8d17caec115666665b5ca74156021de5a9c84c30b660c8a559e2796ec22acd34c84cb67f212aa1a1c3430de60a8d49c8a5126d2cca404d8d8920821b2545484995be2262d324a4d91e121025400b0609317c68512c93590f5669421a1c6f30546a4e4528936966521b2552c97790ab2dae5760834317411bce15186f31d52262c4bdb34093171bcc151898b0e76200c4d1a8396b320664398a5b924320a8577488c31ba2032cef89659485219648c88e390b223b44c488a0126911cee4c586f30e763be512c88833ad25964a84a6993bf217ec0ccb5814b72168cc48844891071cec77c82a344b2882444184bb6f62166d80444bb9db23aa49b4a64909763404b4cb0d152d219a41a9473b85463aa476cb6b90a9615641fcaa4963521ceda9cb791366296e418d87c36e32118527886d10fa20e0c389879a9317262c54c480b9db2a0e5394880b3401262f12c92d905461bcc7548ed91316102c77c9d691106144d36c488381266ca2205c2a30241144e9b4a6490a25262e15186f30e763aa460885588e771cec47446f385461bcc269898b08160bed9ac88836f2259a42ac85b112e6062c604a2590d06dec5a80b0b92011220e44182a288172a64379898b0546102d12c93695b7214ac1fd93588a57c7c4ae8852a87f70fec84c85b11df218a41e99a51617230858f895d152d29ce21fdc7b107f669441bc85b13ae218cc268825287f70e2ce80440b93160a8d12c840a93171bcc269898b05f6cd641fdb7910fb602ea1fdc98b0de60fec17d85b112e60a8db5cb1a108d61564a848ef948f272024c5ca9944b21bcc151898b02a64d640fc838b3662adc477c9b2882a79b641c58871017759a42ac43d3916259a527c498b8de6a124151ac39634210056dcb6b963e229854e0898b38e20f4ca14a27901750f4f8f88c2152d216c4dbcb0b94131262f4a48aa93472262c52c46f385461bcc1e988830867124c4994883a6d2dae561cb1a1110610cc0a992b903050f4f12c82a30de64da5b5c83d32072cae4d0cb3f92ba2144c495aea90086126490c852310950f4f26882a326d29b64ae88d895d52a5a513c90f10b620f4cc9090708817dae536c892be342b0e48a093692ba224ac0c146f38de6102c55dd0393332200a205c6f349a2102c24985fb66b22aedbc8440b8de60a8d8d08c1105350fee1fd8aea8de7896526886f30926102a0f9f3f92cb207ca379c6f321e29b6415185e35272b0e420083db1532d9642d88c110ab21d4584cae9167f22684039a8195cd21344144825a87b72a642d88c110ab21d45078b09967f2268403983db5cd282844f980d348f2ada57a445e3c9a289c58d0840a83e7b2257d892d909966cc405981f30cf29a642f1ad48881743c454c8871157777e59fc9b3115769de2525c87106466cc42e1811168c12aee55d82528d671accba845038a06292a221f2313831244e1ad996885470a8c48982730886102c480a1d90bf689c4375878b2192ad0415492c10492252c6ec90b10ec6186a489c4430546102d0ec85fb122689643c549138bf62405b6089128817110c205893289972cc4c3c81f28e570f65b2c84090e56130cd10ada088870a8c221adb90996a60407182a31202162f0c0858a81c70a8c22184cb5b72a604071813b44b2bec457180c35b72a60570c890119e20fc41bc85b13ae281a4451a2792852bd84e38833909d60bca09dc2a308862b8c265a2590275030e4c880a0827733c42d8813a89970a8c22190c150923424dc882a3088633c56dc90c10996030d424935907e215acd2890c955425d02061c0c30ab1132e86084cb1a121c2cea444cba18233c42d8a25913a2132ceb84443c9a20a8c221849b6cf2114c35d830b11662144378830364621d449c080fa916722cc4809a510e8656a486480528d77126d424413b93a275c4528ad1102766202229c8b308a61aec2ac4453c4b20de539484534bb1126e15184431202db0424d44438546102c221875b15e62145b3c92d91ee220cd268a6d921e2cfe454d80736a72254440c81f335a237457e898395ac2204427d8d61129120cf12cafb12cb262449ac883315462c6534c9df95a925024ac497c114f6208a579c4430546a4e5424870b99e21c2d800a2e88eb7110db3c82a311669b65268a25912a7156496cb7c112a69762221c2a3088621443ad840b04e616c4a10a4d121e220cd7d88cf125b2cfe4551a87915e60f65b2c84090e560d8a551d65915460ded7b84aa3acb26c8534c8d6905c62a8a3adc2730b621d4549ca1391b8257454b490708887156415184430937a2041394443ed8218e509c84094bc10a8e54c82a312f61d2c221849b0eb60a8c5118a331486a1e59f8ac7116720f0a179e5d955626d221e1c75119e2b6e41e19da150d20bca1e1c7b119e2b6e513c839b078621ec42843c39bb28aa5850957108c22c42521ca330886126c3d8909905461d6c511b2310ea2290d434aa290785290e678adb93b4289e41cd875943a23765154b659614255c4521836b4bb128ce519a6d886d732e5bac91f88937) (ReplayFast.packedGroup 6 0x21448a4a05167f201cc0d5938910c622e50bc89b34c111faf554835b1d01154e2a990f09087210d0ec45538546210d0ec90f150920a8c85c85535b721fac1c5b1f114c2d5e444d85590d26a4e57d88a9948e23be448dab914d322b4a349f1f10d265744554a5d91206a2022a9d0f150920a8c2a99df903e659646cc90b925b20c8d2e0a69960926925bb0b6e94c8256255e89ba0864715640f982a321720a8c3f58a996bc22b0c4384723cbb252652ec8723361266c56f841f38aa6596415190b948e207cc191a5c165429a64efc8ad28647934415184b95fe29765a9c85b10ab21d444d090b93b3259659fc832315064e2543ca609672208c401882b9385107ce151a4710fd6dae4508a4d1054642e523885530fd68be40f9802367f21eed1f8b65115061dcc9c4455385461fad49c855338422a6d26845538ab2a4e4ae887eb0aa6bfc425ca5d900c2154d7f884b94bb2d4e549c95d105461fad26885b10ea226856b4a879064793442d8875106463765b70ae688aa7a4e4a808a990546008d268b65147e20a8d23890b90fd68be59fcb2792b62154a011e4714c1289e405487790f7693422a9c7bb40223cc463c85528397072d86447eb8fd625ec01147eb90a243c415180714732008d6dca4c15092008c86082a30fd6008c78847eb804615658f8adb919e2c6a5864b4c90fd630e40288a490dd21382011e4d121e20a8c42180230dc6d34512ca6991086bec485cb4c10c76132cac446e390a2008c15186e30ae642e5a14a27940a233c4b2cafb1153615652e0aa012f8256c490440238546210d0ec80231536a125420a9392ba2490552c808a9537d4e454d46e385461b8d0ec88cb00462144371a460804715cc54c48cb99e215cd310463bdfa218ea3b9dc290c32154a2b9c573054643c43b988510ab20d04b1045738dc615cd0ec408b8116232a2b9c2a349a243c4678b3f90ae6d4e593c4573c8e21eec3bca0f1176289e5304857310a2d945238b3f90de606ac01146f3b9f216ea465eea95422c8449d488ca8117b8642f8808b44910a8e151b6b90de6238c321897b5b72236d39084090b15190e47186f30546dae43218ed91d52b7259a0824b0ab2258c159a5d91f22d1a571482c1367219a44b58a0969125b445a88f913672134426982fb5942376559c86b292c7dae44b1424bed12092a321c8e309a6876447186f30546b6e401586430c561a6d7d882a35872c684864ab4162622964afca8d958a28fe51ecb5f90292bd24d58aa5911a20ce5aecad5144f271c4064462b8c860a8c379862b10a6aaa49b48d895fd2066c680adf101d29b646a0b2311162ca452ac4853d882214c998462b85461bcc471802b0c55190e15186f311c61564015edb96d72c48401548e38de60a8c4719c010c860a8c37988e30d1210ca321c2a311c6524526882a30de6238c321869b0d11190e37988e304e6d9e43d186430926c8c44a989fb03f69e44458b12108c5190e37988e30f460a8c864b5e155424fa5b0048e3c9a22a6447182a30c861bcc55da2110016558471c85fb17f2bce408593189577238c55d864305463aa476c86f36d7288440e9aaa926d2340518c80e92af2b5020e9c1d315d52aef26886430de60a8c471a2f91576884424985fb66b2078dbc848e38536190e15186430de60a05108869a8c87934432186f305468be510892d9092612440fc80e101066cc447182ea8c87156415186f30c8619edb3c88fb0f62018d2688a9909260fac2f582ca80c7c485b5cac392192296420080634bb28f6425c83ab1042d3c4e9c48fbc9a22a658d0a27107d623ec165d3593662dac408882cb07c61dadb8448fbc4e2c6841f585eba5b28be40f1db3103c617aa1f5c1f903c6694233dc6430f624b6437982a345f236642ac867b09260fac47d82a30de61ec433d849325b28be45399039243201ad9fc808364f2120c2e182ea94e70a8c3798a730f6219ec24992d945f2160c4f182a30de629cc96cb6b967f202cc6e8847b624246c423c83e104c614ca1f5c2a30de6190c3d885590cf6124c6cc92d945f20fac47df2b92f7210c4d9885eb803617ac041848305d517aed988313403235e405985eb203245459e888fb4b6210ed3fc43eb85461bcc2ac86430f6219ec24992d907d640e490c806b67f2044593c80830b86120da3043eb85461bcc2ac83eb0c861ec433d849325b28be42c189e301b611ef28c847b1712292a4f1e559366222e43b5865905960baa06dc2a30de6190c3d885590cf60fac2c1b12101b6124db5c89e3351204ac1f088695be25a05800412bea92d9659fc9b310255278e15186f30c861ec42ac867b09260fac2c1a4790035160e0fc8583116119ef61cb1a12192100403186410cf5190e96c86f30546dae43218ed91d52cf042ac89e3040284659cc89d16282024c998b54150b223aa4f1c2a30de6190db5c8ed9678215640cd89e312c7b0e44b190c95682084da1893010451190e32186f30546142d49caaa926d21a8c6c4afe91a02b7c4074a6d91a82110c489b2314ab1244e48987ab8f564862285d0990336278c315ec39634243255a0b13114b257e4844aaa08337aaa40cd46438de67022539f6b9325229cc321862b60020a0c980a8895be2d0c526c850a87d764a453986430c56c004141930151120fac4adadf08de70a8c3798ab312f6))) (q (q (ReplayFast.packedGroup 6 0x89e5074adb919e26544a4ca5d93b32394438d82a360811c6e45584d343b2d444455e4d1054622ac38d8a9b0b760a8c2f9873125b2d1c402d80ab32e21fe4734822305b248c422c8f3109b2d1040d897310ba65f644a8944908b5088ecb887f91cd26ca4ba8a1791e6213640d8973102e25f64b649449095270c422deb1907a2986498c40abdf6239a402d80ab20b2038414987a881576b24a3c8b291e624bc56bc94a92a723164e1880aa80b777e4b2cb0494d329704d24b6e942d2d1c5728471bc4f217cc2a5a1d966222a6c50585bb054677e454482a30b7677e454d8a0b01820e8e2f9854b49912a6e151b47112660a8da3882a30be61cc42dd803132722a6c34092d907460a4d0e443a3854617cc39885bb006264e454d868110260a8c2f987310b7600c4c9c9049153789e42f9b31144b24b642dda2790be60a8cc8845bb8b769342455c8ab43b116ee2dd8a9b0e07a4e4015c6a315312a6e151b47115360a8c2d885bb6212b6648c085f309d11a8e2f9b52882e7846413989d08b7793442dd82a302e6a4e4499807153e22144351887082e70a8da388a9b0b764b64151a69152720d6c98c911167924fe41c4b6996832d185728ab19022116ee54d82a30be61cc477c9df94d328c4432c996120029a4520882b936220e2564cb4190b76408254dc54b153607af0ec85538aa615642f982088aa717cc398854b43b24424c0482a30be6152d0ecaae104770a4cc204a9bc4f22a6c2a585f349a254442ac88b90562c48411d81909537152c2f999c8847717cd0a496110475282fa3882a290870d6d6ec45f3854617cc42188ab66b103ce0798e691415210e15185f31085158f7d8807140a203cc2b18a9b173271655f44a9b958212a22f9d0f10be62a6c2a981eb1ef26e443d141eb85462a6c85c81eb0be637642a9a6d902e600ac38183a31bb21c6ccc8b600874742e454ca0611dd21a8c1d147039bb281e551c87030522016c3189c9937a25b24618845b0446b765248445bb7a2116a0b9c2a3153607ac2f9a6d91bb24b640b9850340f259c4318818112a2c8c47a08e7948e21bca0b9d0b91bb29b6503caa390e060a4402d863139326f44b648c3108b6088d028add95ef1116e96c9a588be717cc2a98a9b08b60a8c0f5adb919e205cc34885db27d233c409981ab58b104ce85cb6f9656204cc075827b4fe2086c27945dba7d20ac45ac8cf10bb605ed9b881ab83562e040e541abe9e206aa0bdf6f902f604cc01d4173953205cc151a47108b62a6d6dc8553112691e4001a8792822982526ca2796942c842001e4710006224a0e5edb90396ad844dd872288b7116c2f945038a064685238b23104164462281d0b95f620fc4eb89a190a061565a64a27923c1116e54d845b054642e449dafb103d6154c3e593e90ad6214502891e1048603aa3e5ca9902e60a8c49da4712ce2c044428420bace2c0420b9c1eb4db115ae15190b95f62b6e467883f106f247842b5a27934a26545ac8ab4102e6b0c4105b370874791c41adadd90746818249dc553153624ec015a9390d4612442ac43a3a8f29b641d1887167e209ac3e5493b927617ce0f5b2489277154c49da9390be62a6249dc2a3153642e422d85590aa691c549c835b10a2b76449da0608397b6e57cca731471107ae1518a9b16b2154c1399b810aa609cc54c85531536c7c56dc82a304e607ac0e5855909b6216c530a4716af2156485cafb102b671c43a8888b242270c4569415bc8e2d5e4dfc85592172c7c4610a53121621364365815a90b72a6485c87510a06214226dca9b1842b6e58f8855309b6b7c40e58559054609cc678885b1532240d62c81c3026621c242dca9b1842b6e58f8855309b6b7c5abc81cb0ab20a8c85c81eb04e633c442d9c7110a22a6485ca4710af60ceca2c87d290b7d124a00885b4a6209c46e88102839700ac0e541eb8aa62a6d8f8a2695271040e85881029207c7c448181131842b6e516cb6f10356504526c81eb6421044e5f89499022697620d5f6f15b725365b9cab6164d2be6561896d164212a6e54da4d08677056c8a4457bc732982459c857a82b791c485ca0611082cfc459c815a95372a6d9fc833b0356130c03987b164f28be41518cf125b2028db3c8dd11772b6c4a00a2513a725664161433b89869b62039c2a30aa606ac03984c325b20cec4319a1914b68462261c0730356130c15185530f56366455597e88f5709cc3f587ab42311fae1ada9388f5709cc35187aa835706ac261855305461fac039a78103561fac54c8863cdb24b642a982a30526c8023f5c1ab0aa62aae1398a9883572a6c15185530356130a2bdd0b90af691c4e64914960222dc46bc815b82b655a20d5c07319e20d6d4c444c38ab2934426181ab25b2154c1518aab4db20a4cef04aab83562aaa261c55949a2130c2a982a303569b6496c82930591130e2ac81ab098206ac261a1b164621faa261c553624283c415190b948e206ad84487ebc1e2154c15181ab217291c5594a0615bb289e4a3cb2110ef263e422ca70910829b641d1a9388357154c1398a9949a2154c0d587eb0546156485ca47162423664678b3f9098601cc9c4877911722e2443184d13252206c301a5d94e620a0c66c812306724b45a3cabe157d11fae2a982a348e21fad49c41abc9a2154c2ac82a348e21fad290a9392172) (ReplayFast.packedGroup 6 0x2b0dbc84aeb8be61d2c76cb6b9368222ac15186d30e960e642ac85f31db222adb2c82a34e52aa452ec91f123f2aec4561acf08da71d2c2f9a9b10da62bac2ac92608e971d2c305893349a217ec151afb1115617cc398a6e11336214502888c120b2a344149b4a959c2020a4cdc2a30be61cc4455a6e11027a6a42fd91310fd641644cd8812926793442fd85f3126687643058a2b44f2cc44151860b07462a42499c60b49a224cc7b885f319e2284c198b6a90aa70a8cb704a138be6000442882a31156d582305c2a368e217ed0ec860b1426154d26885fb0546192c015c293005605ca325c5f3054616c432599409427182c45585f30e620a8c509a4d102279ae489885fb13361fac800881294273dc4305833119e217cc509b6a88e0744e42a193308c179344305855320b21c0c325d949054616c4455b6590be6a4e4325871948b2d0e5224a8795812916438ca39960624e8481886592b624965798464b8546c124455a9a94d3216c42f9b3688c171b4c45582a30be61cc482c91314d7293443f5e6914402198564ca5e951e276a2369c6d30be693447c085f366221b4e15188ab0be6284d35c913120b21cc436944b39df29ae4898a6912022bdc46b4aed90965284e2d885fb2a2217ca369cef9609216a5208427384e669422a5c54b0ab21b4cd6c48ab8546d1c445585f3054617ec50987eb43b2182c3d8afb123c2192c4288ed95b92044cd6040c38be6030c185a8389387030c2d889c34681192e2f982a35f6217ed0ecadb9082611a2305c60b5082044e3f58a988e6717cc06185b10e66270d1a08a514e2272c5b1449c3db7296858f889c36c92044a399c5f3018698456dcb1f11386d924399ae088c1717cc50985fb0fd687656dca6010696182d2348a130fd617cc2fda1d95b7298041a5860b0c9684648d08cf15b72654552c8bf101523b64870a0e9151620ac51d460b9b3205a40b9434b8be6b6e5300a0e90b62d92512c864a89c717cc061af8109c5030f6dca0f101868f24050a5a103b68d0438844e3db7217ccb0890e101523b6427147eb926622ac1518a130fd6bec50e8a8790be647841a586c10c16b6e476ca5a105b65a82305ec7150f2028488c860b07e2942407947eb94262d6445587eb0d820d6c42187f286b722ac50987eb0d82b6e467890991ee217cd6eca1d11bb20d6d43c8ee9614298041cda5d95562dd64a7c82db54b2b0c5a74872102911fae2fda1d90697284c45585f306968742509e4d11426bec415187eb0d4603644558a2b26c24744728b5d940a2bf042f98508877787653f483ba945717ed0ec8a2b0365284e35187eb49a21c0c15182b94b9207ae2fd81ea8fd71a8c2fd88ab5bb2874543cb3f147e293441ad855943b21fad49c46a38bf6876526886a31426bec4151871b19e222ac2f98a2b43d239a54648f6938e20a8d7d888ab1cd21ec467885fb0be6194c4288ed965020a4c119806b0cb272655ec8de96bb2164c618423399e209cc79082328ca7c04502893414802194a515ccf10be628ad7f884b964a29764da085f305461ec4678b42910a2ca04405a721452235c48fcaa310fc629ad3c84a2b99e217ec2f98a2b189217cd7d882a304761e8d1b04a2b8be633c55e4b58905451a8f2688a135f6222ac151871b1cd2a32445582a35bb2874543c8ce90fd6156477c88b90f6217cc64088510d46ca023f5c5f34e5294442f9a0f105468502509c71b1156284cca4add90fd68742509c71b329222ac2f985208e3722ac38d8a13036628ad268b539054622ac2f993f964f23764cf4b01123b24d02515c8ab0e36284c0d9afb1054617ec2f9802949a239a4ae09a29077733c42f982a35ef2a604ba08273015265441f8b7596ef25264149a5d9077628aa0d9c5f3662217cc151931094271c6c15188ab0be61cc450981b36a72bfc425ca5d949a276657d8add956523664a50a1d116723be543c8dd90bf62e2593ca5f16e7256e4339881350b2dc24145882900664a057ec92011bd106ce38dafb111560a8d0e88a131df2a1e42f981b3005270e53f497f154b24f84798801b094610c20d9c71b5f6222ac151a1d11426b1c477c87b10be633a4734a8c91902214476ca7e91ca229e426886db0d47204c4384a13854622ac2f9855954921925ac4471b8e36284d26886a36a724fe46ec85b10be624a238dc71b036633c4509a4d103461a8e351a938834717ccd1482a34081284e38d8a98836733c42f9b3808e3717ec455add943a21c6c3f5cef90fd51c6e2f99220915717cd13c88ab09a6282d8c8a2791156134c38d81b343b2d3242ac8413882617cd07484d343b2b6e46789951293297640548ed90ef20a8c65044138be6134d0ecadb919e27684ca880a91db2394552c97f1054672a21ddcd710776104d3308a12836789e4018993943b20a8c2f9a4808e3722ac38d84d30be6876513cb4c919e2b6e4ed080a91db2138cca88e510ef20a8cd7482a311561c6c26985f343b289e5a648cf15b7276840548ed909c683a4ca894994bb239445f881b350f251e4970b4191e62b94523c81a3518259c4325c5f33432192d5e041a39ae24cc508c81a31427242c50941b3bb321cc4c5cb4b1593206cd88444e38be60a8cd38a8390432138a38dc71b12f622aa38dc71b44f217cc4558cf15b7265440548e510ef23b65a4885f31156)) (q (ReplayFast.packedGroup 4 0xac8414d85b1054607ad6dc88ab073217cdb2c85cb096609c42a9911889678e642594553d6c295a2271c2a3053622ad29084b322710a6e14d85f303d6d2042ac84e303d617cd1e49a6111d2154d89044e389c6282c0ed44e383d6134c271a1d883b707ac269a1d90be607ada4081eb5b72076c45582a30be61c0c30891310e629a8543c80a10a86c8e2381d0591ee21c0cd3441db83d6134c2f9ab1103d617cc0ed8ed9668234854d8a79083b707ad6dc85f319e269040ed86110be5076e2f981eb19e2690443881eb0be6ac8445582a30732d9642e581db4792ad844a141dbdb7223a4e2881db4ad2cc020f5c2a368e207aa00dd90922626cc400d826b0a76bae418941ebc9a207ac2fd88ab0be61cc415187eb5f629b854d488130e960a4c1399b310036020cd94842b5a32af64b80b5d91d72aa02139c27324311d2e2fd85f30e620a8c45581eb0fd69b84409a1d90f621d2c76ca2f96cb2a6c43f4b2810db6604426883bb58411fae0f585fb115617cc39882a30fd6044c015811303d60ccc43841138be61d2d4d885fb0e620a8c45581eb0fd6876447085f31156d9643a59d088fd744c535c87eb20b2044a0f5e4d103d617cc3a586d3610228aa369c5fb43b20a8c0f5afb10e9622ac2f9af6883d707ac2fd85f30e960a8c3698aeb0a96) (ReplayFast.packedGroup 3 0x2a3854607ada38834a83d707ac26985f312f68764455b6596682a6c414d92191386030a14dedb91db202a452892a153010d2e1a588515f620a8c0f584d312f6876414d91e144f2104a1a5c5f303d625ec269a1d903d21ccc1a5497b83d625ec151b47109c61ec40f5adb919e222ac14d85f36cb222840f588ab05460e64271801b0536172c2b188508b97bec56dc8cf107e281448f0a27955f2a80200dedb9054617cd3a444e38546d1c427185f303d6cd054d8801b10e1138e271801b85460a6c00d88aa89c721c415181eb0be622adb2c829b07320f040f585f309c6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okPos : (runProg 7 (evenMask 217) (sPos,get4 sPos 0) pPos).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b

theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Za := (m.pinC 0 0 (by decide))
  have Zb := (m.pinC 0 1 (by decide))
  have Zc := (m.upC 0 0 [1, 2] (by decide))
  have Zd := (m.upC 0 0 [2, 8] (by decide))
  have Ze := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Zf := (m.upC 0 1 [1, 2] (by decide))
  have Zg := (m.upC 0 1 [1, 8] (by decide))
  have Zh := (m.upC 0 1 [2, 8] (by decide))
  have Zi := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Zk := (m.upC 1 0 [0, 3, 9] (by decide))
  have Zl := (m.upC 1 0 [0, 3, 17] (by decide))
  have Zm := (m.upC 1 0 [0, 3, 33] (by decide))
  have Zn := (m.upC 1 0 [0, 9, 17] (by decide))
  have Zo := (m.upC 1 0 [0, 9, 33] (by decide))
  have Zp := (m.upC 1 0 [0, 17, 33] (by decide))
  have Zq := (m.upC 1 1 [0, 3, 5] (by decide))
  have Zr := (m.upC 1 1 [0, 3, 17] (by decide))
  have Zs := (m.upC 1 1 [0, 3, 33] (by decide))
  have Zt := (m.upC 1 1 [0, 5, 17] (by decide))
  have Zv := (m.upC 1 1 [0, 17, 33] (by decide))
  have Zw := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Zx := (m.sepC 2 (by decide))
  have Zy := (m.upC 2 0 [3, 0, 10] (by decide))
  have Zz := (m.upC 2 0 [3, 0, 18] (by decide))
  have ZA := (m.upC 2 0 [3, 0, 34] (by decide))
  have ZB := (m.upC 2 0 [0, 6, 34] (by decide))
  have ZC := (m.upC 2 0 [0, 10, 18] (by decide))
  have ZD := (m.upC 2 0 [0, 10, 34] (by decide))
  have ZE := (m.upC 2 0 [0, 18, 34] (by decide))
  have ZF := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have ZH := (m.upC 2 1 [3, 0, 10] (by decide))
  have ZI := (m.upC 2 1 [3, 0, 18] (by decide))
  have ZJ := (m.upC 2 1 [3, 0, 34] (by decide))
  have ZK := (m.upC 2 1 [0, 6, 18] (by decide))
  have ZL := (m.upC 2 1 [0, 10, 18] (by decide))
  have ZM := (m.upC 2 1 [0, 10, 34] (by decide))
  have ZN := (m.upC 2 1 [0, 18, 34] (by decide))
  have ZO := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have ZP := (m.sepC 3 (by decide))
  have ZQ := (m.upC 3 0 [2, 7, 19] (by decide))
  have ZS := (m.upC 3 0 [2, 11, 19] (by decide))
  have ZV := (m.upC 3 0 [1, 11, 19] (by decide))
  have ZY := (m.upC 3 0 [7, 11, 19] (by decide))
  have Zad := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Zae := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Zaf := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Zai := (m.upC 3 1 [2, 7, 35] (by decide))
  have Zaj := (m.upC 3 1 [2, 11, 19] (by decide))
  have Zak := (m.upC 3 1 [2, 11, 35] (by decide))
  have Zal := (m.upC 3 1 [2, 19, 35] (by decide))
  have Zam := (m.upC 3 1 [1, 7, 11] (by decide))
  have Zan := (m.upC 3 1 [1, 7, 19] (by decide))
  have Zao := (m.upC 3 1 [1, 7, 35] (by decide))
  have Zap := (m.upC 3 1 [1, 11, 19] (by decide))
  have Zaq := (m.upC 3 1 [1, 11, 35] (by decide))
  have Zar := (m.upC 3 1 [1, 19, 35] (by decide))
  have Zas := (m.upC 3 1 [7, 11, 19] (by decide))
  have Zat := (m.upC 3 1 [7, 11, 35] (by decide))
  have Zau := (m.upC 3 1 [7, 19, 35] (by decide))
  have Zav := (m.upC 3 1 [11, 19, 35] (by decide))
  have Zay := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Zaz := (m.upC 5 1 [7, 1, 13] (by decide))
  have ZaA := (m.upC 5 1 [7, 1, 21] (by decide))
  have ZaB := (m.upC 5 1 [7, 13, 21] (by decide))
  have ZaC := (m.upC 5 1 [7, 13, 37] (by decide))
  have ZaD := (m.upC 5 1 [1, 13, 37] (by decide))
  have ZaE := (m.upC 5 1 [13, 21, 37] (by decide))
  have ZaG := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have ZaI := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have ZaJ := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have ZaL := (m.upC 6 1 [7, 22, 38] (by decide))
  have ZaO := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have ZaQ := (m.upC 7 0 [3, 15, 23] (by decide))
  have ZaR := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have ZaS := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have ZaT := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have ZaU := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have ZaV := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have ZaW := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have ZaX := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have ZaY := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have ZaZ := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Zba := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Zbb := (m.sepC 8 (by decide))
  have Zbc := (m.upC 8 0 [9, 10, 0] (by decide))
  have Zbd := (m.upC 8 0 [9, 0, 24] (by decide))
  have Zbf := (m.upC 8 0 [10, 0, 24] (by decide))
  have Zbg := (m.upC 8 1 [10, 12, 0] (by decide))
  have Zbh := (m.upC 8 1 [10, 0, 40] (by decide))
  have Zbj := (m.upC 8 1 [12, 0, 40] (by decide))
  have Zbk := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Zbl := (m.sepC 9 (by decide))
  have Zbm := (m.upC 9 0 [8, 11, 41] (by decide))
  have Zbn := (m.upC 9 0 [8, 13, 25] (by decide))
  have Zbo := (m.upC 9 0 [8, 13, 41] (by decide))
  have Zbp := (m.upC 9 0 [8, 25, 41] (by decide))
  have Zbq := (m.upC 9 0 [11, 13, 25] (by decide))
  have Zbr := (m.upC 9 0 [11, 13, 41] (by decide))
  have Zbs := (m.upC 9 0 [11, 1, 41] (by decide))
  have Zbt := (m.upC 9 0 [11, 25, 41] (by decide))
  have Zbu := (m.upC 9 0 [13, 1, 25] (by decide))
  have Zbv := (m.upC 9 0 [13, 1, 41] (by decide))
  have Zbw := (m.upC 9 0 [13, 25, 41] (by decide))
  have Zbx := (m.upC 9 0 [1, 25, 41] (by decide))
  have Zby := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Zbz := (m.sepC 10 (by decide))
  have ZbA := (m.upC 10 0 [11, 8, 26] (by decide))
  have ZbB := (m.upC 10 0 [11, 8, 42] (by decide))
  have ZbC := (m.upC 10 0 [11, 2, 26] (by decide))
  have ZbD := (m.upC 10 0 [11, 2, 42] (by decide))
  have ZbE := (m.upC 10 0 [11, 26, 42] (by decide))
  have ZbF := (m.upC 10 0 [8, 26, 42] (by decide))
  have ZbG := (m.upC 10 0 [2, 26, 42] (by decide))
  have ZbH := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have ZbI := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have ZbJ := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have ZbK := (m.upC 10 1 [11, 8, 26] (by decide))
  have ZbL := (m.upC 10 1 [11, 8, 42] (by decide))
  have ZbM := (m.upC 10 1 [11, 2, 26] (by decide))
  have ZbN := (m.upC 10 1 [11, 2, 42] (by decide))
  have ZbO := (m.upC 10 1 [11, 26, 42] (by decide))
  have ZbP := (m.upC 10 1 [8, 26, 42] (by decide))
  have ZbQ := (m.upC 10 1 [2, 26, 42] (by decide))
  have ZbR := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have ZbS := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have ZbU := (m.sepC 11 (by decide))
  have ZbV := (m.upC 11 0 [10, 9, 15] (by decide))
  have ZbW := (m.upC 11 0 [10, 9, 3] (by decide))
  have ZbY := (m.upC 11 0 [9, 15, 3] (by decide))
  have ZbZ := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Zca := (m.upC 11 1 [10, 15, 3] (by decide))
  have Zcd := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Zce := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Zcf := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Zcg := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Zch := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Zci := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Zcl := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Zcm := (m.upC 12 1 [13, 8, 44] (by decide))
  have Zcn := (m.upC 12 1 [13, 28, 44] (by decide))
  have Zcp := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Zcq := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Zcr := (m.sepC 13 (by decide))
  have Zcs := (m.upC 13 0 [12, 15, 9] (by decide))
  have Zct := (m.upC 13 0 [12, 9, 5] (by decide))
  have Zcu := (m.upC 13 0 [12, 9, 29] (by decide))
  have Zcv := (m.upC 13 0 [15, 9, 29] (by decide))
  have Zcw := (m.upC 13 0 [9, 5, 29] (by decide))
  have Zcx := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Zcz := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have ZcA := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have ZcC := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have ZcD := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have ZcE := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have ZcF := (m.sepC 15 (by decide))
  have ZcG := (m.upC 15 0 [13, 11, 31] (by decide))
  have ZcH := (m.upC 15 0 [13, 11, 47] (by decide))
  have ZcI := (m.upC 15 0 [13, 7, 31] (by decide))
  have ZcJ := (m.upC 15 0 [13, 7, 47] (by decide))
  have ZcK := (m.upC 15 0 [13, 31, 47] (by decide))
  have ZcL := (m.upC 15 0 [11, 7, 31] (by decide))
  have ZcM := (m.upC 15 0 [11, 7, 47] (by decide))
  have ZcN := (m.upC 15 0 [11, 31, 47] (by decide))
  have ZcO := (m.upC 15 0 [7, 31, 47] (by decide))
  have ZcP := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have ZcQ := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have ZcR := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have ZcU := (m.upC 15 1 [13, 11, 7] (by decide))
  have ZcV := (m.upC 15 1 [13, 11, 31] (by decide))
  have ZcW := (m.upC 15 1 [13, 11, 47] (by decide))
  have ZcX := (m.upC 15 1 [13, 7, 31] (by decide))
  have ZcY := (m.upC 15 1 [13, 7, 47] (by decide))
  have ZcZ := (m.upC 15 1 [13, 31, 47] (by decide))
  have Zda := (m.upC 15 1 [11, 7, 31] (by decide))
  have Zdb := (m.upC 15 1 [11, 7, 47] (by decide))
  have Zdc := (m.upC 15 1 [11, 31, 47] (by decide))
  have Zdd := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Zde := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Zdf := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Zdg := (m.sepC 17 (by decide))
  have Zdh := (m.upC 17 0 [19, 21, 25] (by decide))
  have Zdi := (m.upC 17 0 [19, 21, 49] (by decide))
  have Zdj := (m.upC 17 0 [19, 25, 1] (by decide))
  have Zdk := (m.upC 17 0 [19, 25, 49] (by decide))
  have Zdl := (m.upC 17 0 [19, 1, 49] (by decide))
  have Zdm := (m.upC 17 0 [21, 25, 49] (by decide))
  have Zdn := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Zdo := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Zdp := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Zdq := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Zdr := (m.upC 17 1 [19, 21, 25] (by decide))
  have Zds := (m.upC 17 1 [19, 21, 1] (by decide))
  have Zdt := (m.upC 17 1 [19, 21, 49] (by decide))
  have Zdu := (m.upC 17 1 [19, 25, 1] (by decide))
  have Zdv := (m.upC 17 1 [19, 25, 49] (by decide))
  have Zdw := (m.upC 17 1 [19, 1, 49] (by decide))
  have Zdx := (m.upC 17 1 [21, 25, 1] (by decide))
  have Zdy := (m.upC 17 1 [21, 25, 49] (by decide))
  have ZdA := (m.upC 17 1 [25, 1, 49] (by decide))
  have ZdC := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have ZdD := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have ZdE := (m.sepC 18 (by decide))
  have ZdF := (m.upC 18 0 [19, 22, 26] (by decide))
  have ZdG := (m.upC 18 0 [19, 22, 2] (by decide))
  have ZdH := (m.upC 18 0 [19, 22, 50] (by decide))
  have ZdI := (m.upC 18 0 [19, 26, 2] (by decide))
  have ZdJ := (m.upC 18 0 [19, 26, 50] (by decide))
  have ZdK := (m.upC 18 0 [19, 2, 50] (by decide))
  have ZdL := (m.upC 18 0 [22, 26, 50] (by decide))
  have ZdM := (m.upC 18 0 [26, 2, 50] (by decide))
  have ZdN := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have ZdO := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have ZdP := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have ZdQ := (m.upC 18 1 [19, 22, 26] (by decide))
  have ZdR := (m.upC 18 1 [19, 22, 2] (by decide))
  have ZdS := (m.upC 18 1 [19, 22, 50] (by decide))
  have ZdT := (m.upC 18 1 [19, 26, 2] (by decide))
  have ZdU := (m.upC 18 1 [19, 26, 50] (by decide))
  have ZdV := (m.upC 18 1 [19, 2, 50] (by decide))
  have ZdW := (m.upC 18 1 [22, 26, 2] (by decide))
  have ZdX := (m.upC 18 1 [22, 26, 50] (by decide))
  have ZdZ := (m.upC 18 1 [26, 2, 50] (by decide))
  have Zea := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Zeb := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Zec := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Zed := (m.sepC 19 (by decide))
  have Zee := (m.upC 19 0 [18, 17, 23] (by decide))
  have Zef := (m.upC 19 0 [18, 17, 3] (by decide))
  have Zeg := (m.upC 19 0 [18, 17, 51] (by decide))
  have Zeh := (m.upC 19 0 [18, 23, 3] (by decide))
  have Zei := (m.upC 19 0 [18, 23, 51] (by decide))
  have Zej := (m.upC 19 0 [17, 23, 3] (by decide))
  have Zek := (m.upC 19 0 [17, 3, 51] (by decide))
  have Zel := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Zem := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Zen := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Zeo := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Zep := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Zeq := (m.upC 19 1 [18, 17, 23] (by decide))
  have Zes := (m.upC 19 1 [17, 23, 3] (by decide))
  have Zeu := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Zev := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Zew := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Zex := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Zey := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Zez := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have ZeA := (m.pinC 20 0 (by decide))
  have ZeB := (m.pinC 20 1 (by decide))
  have ZeC := (m.upC 20 0 [21, 22] (by decide))
  have ZeD := (m.upC 20 0 [21, 28] (by decide))
  have ZeE := (m.upC 20 0 [22, 28] (by decide))
  have ZeF := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have ZeG := (m.upC 20 1 [21, 22] (by decide))
  have ZeH := (m.upC 20 1 [21, 28] (by decide))
  have ZeI := (m.upC 20 1 [22, 28] (by decide))
  have ZeJ := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have ZeK := (m.sepC 21 (by decide))
  have ZeL := (m.upC 21 0 [20, 23, 17] (by decide))
  have ZeM := (m.upC 21 0 [20, 23, 29] (by decide))
  have ZeO := (m.upC 21 0 [20, 23, 53] (by decide))
  have ZeP := (m.upC 21 0 [20, 17, 29] (by decide))
  have ZeR := (m.upC 21 0 [20, 17, 53] (by decide))
  have ZeS := (m.upC 21 0 [20, 29, 5] (by decide))
  have ZeT := (m.upC 21 0 [20, 29, 53] (by decide))
  have ZeU := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have ZeV := (m.upC 21 1 [20, 23, 17] (by decide))
  have ZeW := (m.upC 21 1 [20, 23, 29] (by decide))
  have ZeX := (m.upC 21 1 [20, 23, 53] (by decide))
  have ZeY := (m.upC 21 1 [20, 17, 29] (by decide))
  have ZeZ := (m.upC 21 1 [20, 17, 5] (by decide))
  have Zfa := (m.upC 21 1 [20, 17, 53] (by decide))
  have Zfb := (m.upC 21 1 [20, 29, 53] (by decide))
  have Zfc := (m.upC 21 1 [20, 5, 53] (by decide))
  have Zfd := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Zfe := (m.sepC 22 (by decide))
  have Zff := (m.upC 22 0 [23, 20, 18] (by decide))
  have Zfg := (m.upC 22 0 [23, 20, 30] (by decide))
  have Zfh := (m.upC 22 0 [23, 20, 54] (by decide))
  have Zfi := (m.upC 22 0 [20, 18, 30] (by decide))
  have Zfj := (m.upC 22 0 [20, 18, 6] (by decide))
  have Zfk := (m.upC 22 0 [20, 18, 54] (by decide))
  have Zfl := (m.upC 22 0 [20, 30, 6] (by decide))
  have Zfm := (m.upC 22 0 [20, 30, 54] (by decide))
  have Zfn := (m.upC 22 0 [20, 6, 54] (by decide))
  have Zfo := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Zfp := (m.upC 22 1 [23, 20, 18] (by decide))
  have Zfq := (m.upC 22 1 [23, 20, 30] (by decide))
  have Zfr := (m.upC 22 1 [23, 20, 6] (by decide))
  have Zfs := (m.upC 22 1 [23, 20, 54] (by decide))
  have Zft := (m.upC 22 1 [20, 18, 30] (by decide))
  have Zfu := (m.upC 22 1 [20, 18, 6] (by decide))
  have Zfv := (m.upC 22 1 [20, 18, 54] (by decide))
  have Zfx := (m.upC 22 1 [20, 30, 54] (by decide))
  have Zfy := (m.upC 22 1 [20, 6, 54] (by decide))
  have Zfz := (m.sepC 23 (by decide))
  have ZfA := (m.upC 23 0 [22, 19, 31] (by decide))
  have ZfB := (m.upC 23 0 [22, 19, 7] (by decide))
  have ZfC := (m.upC 23 0 [22, 19, 55] (by decide))
  have ZfD := (m.upC 23 0 [22, 31, 7] (by decide))
  have ZfE := (m.upC 23 0 [22, 31, 55] (by decide))
  have ZfF := (m.upC 23 0 [22, 7, 55] (by decide))
  have ZfG := (m.upC 23 0 [21, 19, 31] (by decide))
  have ZfH := (m.upC 23 0 [21, 19, 7] (by decide))
  have ZfI := (m.upC 23 0 [21, 19, 55] (by decide))
  have ZfJ := (m.upC 23 0 [21, 31, 7] (by decide))
  have ZfK := (m.upC 23 0 [21, 31, 55] (by decide))
  have ZfL := (m.upC 23 0 [19, 31, 7] (by decide))
  have ZfM := (m.upC 23 0 [19, 31, 55] (by decide))
  have ZfN := (m.upC 23 0 [19, 7, 55] (by decide))
  have ZfO := (m.upC 23 0 [31, 7, 55] (by decide))
  have ZfP := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have ZfQ := (m.upC 23 1 [22, 19, 31] (by decide))
  have ZfR := (m.upC 23 1 [22, 19, 7] (by decide))
  have ZfS := (m.upC 23 1 [22, 19, 55] (by decide))
  have ZfU := (m.upC 23 1 [22, 31, 55] (by decide))
  have ZfV := (m.upC 23 1 [21, 19, 31] (by decide))
  have ZfW := (m.upC 23 1 [21, 19, 7] (by decide))
  have ZfX := (m.upC 23 1 [21, 19, 55] (by decide))
  have ZfZ := (m.upC 23 1 [21, 31, 55] (by decide))
  have Zga := (m.upC 23 1 [21, 7, 55] (by decide))
  have Zgb := (m.upC 23 1 [19, 31, 7] (by decide))
  have Zgc := (m.upC 23 1 [19, 31, 55] (by decide))
  have Zgd := (m.upC 23 1 [19, 7, 55] (by decide))
  have Zge := (m.upC 23 1 [31, 7, 55] (by decide))
  have Zgf := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Zgh := (m.sepC 24 (by decide))
  have Zgi := (m.upC 24 0 [25, 26, 56] (by decide))
  have Zgj := (m.upC 24 0 [25, 28, 56] (by decide))
  have Zgk := (m.upC 24 0 [26, 28, 56] (by decide))
  have Zgl := (m.upC 24 0 [26, 8, 56] (by decide))
  have Zgm := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Zgn := (m.upC 24 1 [25, 26, 56] (by decide))
  have Zgo := (m.upC 24 1 [25, 28, 56] (by decide))
  have Zgp := (m.upC 24 1 [25, 8, 56] (by decide))
  have Zgq := (m.upC 24 1 [26, 28, 56] (by decide))
  have Zgr := (m.upC 24 1 [26, 8, 56] (by decide))
  have Zgs := (m.upC 24 1 [28, 8, 56] (by decide))
  have Zgu := (m.sepC 25 (by decide))
  have Zgv := (m.upC 25 0 [24, 29, 9] (by decide))
  have Zgw := (m.upC 25 0 [24, 17, 9] (by decide))
  have Zgx := (m.upC 25 0 [29, 17, 9] (by decide))
  have Zgy := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Zgz := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have ZgA := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have ZgB := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have ZgC := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have ZgD := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have ZgE := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have ZgF := (m.sepC 26 (by decide))
  have ZgG := (m.upC 26 0 [24, 30, 18] (by decide))
  have ZgH := (m.upC 26 0 [24, 30, 10] (by decide))
  have ZgI := (m.upC 26 0 [24, 18, 10] (by decide))
  have ZgJ := (m.upC 26 0 [30, 18, 10] (by decide))
  have ZgK := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have ZgL := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have ZgM := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have ZgN := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have ZgO := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have ZgQ := (m.upC 26 1 [30, 18, 10] (by decide))
  have ZgR := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have ZgS := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have ZgT := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have ZgU := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have ZgV := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have ZgW := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have ZgX := (m.upC 28 0 [29, 30, 20] (by decide))
  have ZgY := (m.upC 28 0 [29, 24, 20] (by decide))
  have ZgZ := (m.upC 28 0 [29, 20, 60] (by decide))
  have Zha := (m.upC 28 0 [30, 24, 20] (by decide))
  have Zhb := (m.upC 28 0 [30, 20, 12] (by decide))
  have Zhc := (m.upC 28 0 [30, 20, 60] (by decide))
  have Zhd := (m.upC 28 0 [20, 12, 60] (by decide))
  have Zhe := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Zhf := (m.upC 28 1 [29, 30, 20] (by decide))
  have Zhg := (m.upC 28 1 [29, 20, 12] (by decide))
  have Zhj := (m.upC 28 1 [30, 20, 12] (by decide))
  have Zhm := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Zhn := (m.sepC 29 (by decide))
  have Zho := (m.upC 29 0 [28, 31, 25] (by decide))
  have Zhp := (m.upC 29 0 [28, 31, 13] (by decide))
  have Zhq := (m.upC 29 0 [28, 31, 61] (by decide))
  have Zhr := (m.upC 29 0 [28, 25, 61] (by decide))
  have Zhs := (m.upC 29 0 [28, 13, 61] (by decide))
  have Zht := (m.upC 29 0 [31, 25, 21] (by decide))
  have Zhu := (m.upC 29 0 [31, 25, 13] (by decide))
  have Zhv := (m.upC 29 0 [31, 25, 61] (by decide))
  have Zhw := (m.upC 29 0 [31, 21, 13] (by decide))
  have Zhx := (m.upC 29 0 [31, 21, 61] (by decide))
  have Zhy := (m.upC 29 0 [31, 13, 61] (by decide))
  have Zhz := (m.upC 29 0 [25, 21, 61] (by decide))
  have ZhA := (m.upC 29 0 [25, 13, 61] (by decide))
  have ZhB := (m.upC 29 0 [21, 13, 61] (by decide))
  have ZhC := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have ZhD := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have ZhE := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have ZhF := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have ZhG := (m.upC 29 1 [28, 31, 25] (by decide))
  have ZhH := (m.upC 29 1 [28, 31, 13] (by decide))
  have ZhI := (m.upC 29 1 [28, 31, 61] (by decide))
  have ZhJ := (m.upC 29 1 [28, 25, 13] (by decide))
  have ZhK := (m.upC 29 1 [28, 25, 61] (by decide))
  have ZhL := (m.upC 29 1 [28, 13, 61] (by decide))
  have ZhM := (m.upC 29 1 [31, 25, 21] (by decide))
  have ZhN := (m.upC 29 1 [31, 25, 13] (by decide))
  have ZhO := (m.upC 29 1 [31, 25, 61] (by decide))
  have ZhP := (m.upC 29 1 [31, 21, 13] (by decide))
  have ZhQ := (m.upC 29 1 [31, 21, 61] (by decide))
  have ZhR := (m.upC 29 1 [31, 13, 61] (by decide))
  have ZhS := (m.upC 29 1 [25, 21, 13] (by decide))
  have ZhT := (m.upC 29 1 [25, 21, 61] (by decide))
  have ZhU := (m.upC 29 1 [25, 13, 61] (by decide))
  have ZhV := (m.upC 29 1 [21, 13, 61] (by decide))
  have ZhW := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have ZhY := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have ZhZ := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Zia := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Zib := (m.sepC 30 (by decide))
  have Zic := (m.upC 30 0 [31, 28, 26] (by decide))
  have Zid := (m.upC 30 0 [31, 26, 22] (by decide))
  have Zie := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Zif := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Zig := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Zih := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Zii := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Zij := (m.upC 30 1 [31, 28, 26] (by decide))
  have Zik := (m.upC 30 1 [31, 28, 62] (by decide))
  have Zil := (m.upC 30 1 [31, 26, 22] (by decide))
  have Zim := (m.upC 30 1 [31, 26, 62] (by decide))
  have Zin := (m.upC 30 1 [31, 22, 62] (by decide))
  have Zio := (m.upC 30 1 [28, 26, 62] (by decide))
  have Zip := (m.upC 30 1 [26, 22, 62] (by decide))
  have Ziq := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Zir := (m.sepC 31 (by decide))
  have Zit := (m.upC 31 0 [30, 29, 15] (by decide))
  have Ziu := (m.upC 31 0 [30, 23, 15] (by decide))
  have Ziv := (m.upC 31 0 [29, 23, 15] (by decide))
  have Ziw := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Zix := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Ziy := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Ziz := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have ZiA := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have ZiB := (m.upC 31 1 [30, 29, 15] (by decide))
  have ZiC := (m.upC 31 1 [29, 23, 15] (by decide))
  have ZiD := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have ZiE := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have ZiF := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have ZiG := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have ZiH := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have ZiI := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have ZiJ := (m.sepC 33 (by decide))
  have ZiO := (m.upC 33 0 [37, 41, 49] (by decide))
  have ZiP := (m.upC 33 0 [41, 49, 1] (by decide))
  have ZiQ := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have ZiR := (m.upC 33 1 [35, 37, 49] (by decide))
  have ZiS := (m.upC 33 1 [35, 37, 1] (by decide))
  have ZiT := (m.upC 33 1 [35, 49, 1] (by decide))
  have ZiU := (m.upC 33 1 [37, 49, 1] (by decide))
  have ZiW := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have ZiX := (m.sepC 34 (by decide))
  have Zje := (m.upC 34 0 [38, 42, 50] (by decide))
  have Zjf := (m.upC 34 0 [38, 50, 2] (by decide))
  have Zjg := (m.upC 34 0 [42, 50, 2] (by decide))
  have Zjh := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Zji := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Zjk := (m.upC 34 1 [35, 38, 42] (by decide))
  have Zjl := (m.upC 34 1 [35, 38, 50] (by decide))
  have Zjm := (m.upC 34 1 [35, 38, 2] (by decide))
  have Zjn := (m.upC 34 1 [35, 42, 50] (by decide))
  have Zjo := (m.upC 34 1 [35, 42, 2] (by decide))
  have Zjp := (m.upC 34 1 [35, 50, 2] (by decide))
  have Zjq := (m.upC 34 1 [38, 42, 50] (by decide))
  have Zjs := (m.upC 34 1 [42, 50, 2] (by decide))
  have Zjw := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have ZjI := (m.upC 35 1 [34, 33, 39] (by decide))
  have ZjJ := (m.upC 35 1 [34, 39, 43] (by decide))
  have ZjK := (m.upC 35 1 [34, 39, 3] (by decide))
  have ZjL := (m.upC 35 1 [34, 43, 3] (by decide))
  have ZjM := (m.upC 35 1 [33, 43, 3] (by decide))
  have ZjN := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have ZjO := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have ZjP := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have ZjQ := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have ZjR := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have ZjS := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have ZjT := (m.pinC 36 0 (by decide))
  have ZjU := (m.pinC 36 1 (by decide))
  have ZjV := (m.upC 36 0 [37, 38] (by decide))
  have ZjW := (m.upC 36 0 [37, 44] (by decide))
  have ZjX := (m.upC 36 0 [38, 44] (by decide))
  have ZjY := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have ZjZ := (m.upC 36 1 [37, 38] (by decide))
  have Zka := (m.upC 36 1 [37, 44] (by decide))
  have Zkb := (m.upC 36 1 [38, 44] (by decide))
  have Zkc := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Zkd := (m.sepC 37 (by decide))
  have Zke := (m.upC 37 0 [36, 39, 33] (by decide))
  have Zkf := (m.upC 37 0 [36, 39, 53] (by decide))
  have Zkg := (m.upC 37 0 [36, 33, 53] (by decide))
  have Zkh := (m.upC 37 0 [36, 33, 5] (by decide))
  have Zki := (m.upC 37 1 [36, 39, 33] (by decide))
  have Zkj := (m.upC 37 1 [36, 39, 45] (by decide))
  have Zkk := (m.upC 37 1 [36, 39, 53] (by decide))
  have Zkl := (m.upC 37 1 [36, 39, 5] (by decide))
  have Zkm := (m.upC 37 1 [36, 33, 45] (by decide))
  have Zkn := (m.upC 37 1 [36, 33, 53] (by decide))
  have Zko := (m.upC 37 1 [36, 33, 5] (by decide))
  have Zkp := (m.upC 37 1 [36, 45, 53] (by decide))
  have Zkq := (m.upC 37 1 [36, 53, 5] (by decide))
  have Zkr := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Zks := (m.sepC 38 (by decide))
  have Zkt := (m.upC 38 0 [39, 36, 34] (by decide))
  have Zku := (m.upC 38 0 [39, 36, 46] (by decide))
  have Zkv := (m.upC 38 0 [39, 36, 54] (by decide))
  have Zkw := (m.upC 38 0 [36, 34, 46] (by decide))
  have Zkx := (m.upC 38 0 [36, 34, 54] (by decide))
  have Zky := (m.upC 38 0 [36, 34, 6] (by decide))
  have Zkz := (m.upC 38 0 [36, 46, 54] (by decide))
  have ZkA := (m.upC 38 0 [36, 46, 6] (by decide))
  have ZkB := (m.upC 38 1 [39, 36, 34] (by decide))
  have ZkC := (m.upC 38 1 [39, 36, 46] (by decide))
  have ZkD := (m.upC 38 1 [39, 36, 54] (by decide))
  have ZkF := (m.upC 38 1 [36, 34, 46] (by decide))
  have ZkG := (m.upC 38 1 [36, 34, 54] (by decide))
  have ZkI := (m.upC 38 1 [36, 46, 54] (by decide))
  have ZkK := (m.upC 38 1 [36, 54, 6] (by decide))
  have ZkL := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have ZkM := (m.sepC 39 (by decide))
  have ZkP := (m.upC 39 0 [38, 47, 55] (by decide))
  have ZkR := (m.upC 39 0 [37, 47, 55] (by decide))
  have ZkV := (m.upC 39 0 [47, 55, 7] (by decide))
  have ZkW := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have ZkX := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have ZkY := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Zla := (m.upC 39 1 [38, 35, 47] (by decide))
  have Zlb := (m.upC 39 1 [38, 35, 55] (by decide))
  have Zlc := (m.upC 39 1 [38, 35, 7] (by decide))
  have Zld := (m.upC 39 1 [38, 47, 55] (by decide))
  have Zle := (m.upC 39 1 [38, 47, 7] (by decide))
  have Zlg := (m.upC 39 1 [37, 35, 47] (by decide))
  have Zlh := (m.upC 39 1 [37, 35, 55] (by decide))
  have Zli := (m.upC 39 1 [37, 35, 7] (by decide))
  have Zlj := (m.upC 39 1 [37, 47, 55] (by decide))
  have Zlk := (m.upC 39 1 [37, 47, 7] (by decide))
  have Zlm := (m.upC 39 1 [35, 47, 55] (by decide))
  have Zln := (m.upC 39 1 [35, 47, 7] (by decide))
  have Zlo := (m.upC 39 1 [35, 55, 7] (by decide))
  have Zlp := (m.upC 39 1 [47, 55, 7] (by decide))
  have Zlt := (m.sepC 40 (by decide))
  have Zlu := (m.upC 40 0 [41, 42, 56] (by decide))
  have Zlv := (m.upC 40 0 [41, 44, 56] (by decide))
  have Zlw := (m.upC 40 0 [41, 56, 8] (by decide))
  have Zlx := (m.upC 40 0 [42, 44, 56] (by decide))
  have Zly := (m.upC 40 0 [42, 56, 8] (by decide))
  have Zlz := (m.upC 40 1 [42, 44, 56] (by decide))
  have ZlA := (m.upC 40 1 [42, 56, 8] (by decide))
  have ZlB := (m.upC 40 1 [44, 56, 8] (by decide))
  have ZlC := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have ZlD := (m.upC 41 0 [40, 33, 9] (by decide))
  have ZlE := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have ZlF := (m.sepC 42 (by decide))
  have ZlG := (m.upC 42 0 [46, 34, 10] (by decide))
  have ZlH := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have ZlI := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have ZlJ := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have ZlK := (m.upC 42 1 [40, 46, 10] (by decide))
  have ZlL := (m.upC 42 1 [40, 34, 10] (by decide))
  have ZlM := (m.upC 42 1 [46, 34, 10] (by decide))
  have ZlN := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have ZlO := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have ZlP := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have ZlQ := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have ZlR := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have ZlS := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have ZlT := (m.upC 43 1 [42, 47, 35] (by decide))
  have ZlU := (m.upC 43 1 [42, 47, 11] (by decide))
  have ZlV := (m.upC 43 1 [42, 35, 11] (by decide))
  have ZlW := (m.upC 43 1 [47, 35, 11] (by decide))
  have ZlY := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Zmb := (m.sepC 44 (by decide))
  have Zmc := (m.upC 44 0 [46, 36, 60] (by decide))
  have Zmd := (m.upC 44 0 [46, 36, 12] (by decide))
  have Zme := (m.upC 44 0 [36, 60, 12] (by decide))
  have Zmf := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Zmg := (m.upC 44 1 [45, 46, 36] (by decide))
  have Zmh := (m.upC 44 1 [45, 36, 12] (by decide))
  have Zmi := (m.upC 44 1 [46, 40, 36] (by decide))
  have Zmj := (m.upC 44 1 [46, 36, 12] (by decide))
  have Zmk := (m.upC 44 1 [40, 36, 12] (by decide))
  have Zml := (m.upC 44 1 [36, 60, 12] (by decide))
  have Zmm := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Zmn := (m.upC 45 1 [44, 47, 61] (by decide))
  have Zmo := (m.upC 45 1 [44, 47, 13] (by decide))
  have Zmp := (m.upC 45 1 [44, 61, 13] (by decide))
  have Zmq := (m.upC 45 1 [47, 37, 61] (by decide))
  have Zmr := (m.upC 45 1 [47, 37, 13] (by decide))
  have Zms := (m.upC 45 1 [47, 61, 13] (by decide))
  have Zmt := (m.upC 45 1 [37, 61, 13] (by decide))
  have Zmu := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Zmv := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Zmw := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Zmx := (m.sepC 46 (by decide))
  have Zmy := (m.upC 46 0 [47, 44, 42] (by decide))
  have Zmz := (m.upC 46 0 [47, 42, 38] (by decide))
  have ZmA := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have ZmB := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have ZmC := (m.upC 46 1 [47, 44, 42] (by decide))
  have ZmD := (m.upC 46 1 [47, 44, 62] (by decide))
  have ZmE := (m.upC 46 1 [47, 42, 38] (by decide))
  have ZmF := (m.upC 46 1 [47, 42, 62] (by decide))
  have ZmG := (m.upC 46 1 [47, 38, 62] (by decide))
  have ZmH := (m.upC 46 1 [44, 42, 62] (by decide))
  have ZmI := (m.upC 46 1 [42, 38, 62] (by decide))
  have ZmJ := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have ZmK := (m.sepC 47 (by decide))
  have ZmL := (m.upC 47 0 [46, 39, 15] (by decide))
  have ZmM := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have ZmN := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have ZmO := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have ZmP := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have ZmQ := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have ZmR := (m.upC 47 1 [45, 39, 15] (by decide))
  have ZmS := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have ZmT := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have ZmU := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have ZmV := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have ZmW := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have ZmX := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have ZmY := (m.sepC 48 (by decide))
  have ZmZ := (m.upC 48 0 [49, 50, 56] (by decide))
  have Zna := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Znb := (m.upC 48 1 [49, 50, 56] (by decide))
  have Znc := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Znd := (m.sepC 49 (by decide))
  have Zne := (m.upC 49 0 [48, 53, 33] (by decide))
  have Zng := (m.upC 49 0 [48, 33, 17] (by decide))
  have Znh := (m.upC 49 0 [51, 53, 33] (by decide))
  have Zni := (m.upC 49 0 [53, 33, 17] (by decide))
  have Znj := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Znk := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Znl := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Znn := (m.upC 49 1 [51, 53, 33] (by decide))
  have Zno := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Znp := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Znq := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Znr := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Zns := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Znt := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Znu := (m.sepC 50 (by decide))
  have Znv := (m.upC 50 0 [51, 34, 18] (by decide))
  have Znw := (m.upC 50 0 [48, 54, 34] (by decide))
  have Znx := (m.upC 50 0 [48, 34, 18] (by decide))
  have Zny := (m.upC 50 0 [54, 34, 18] (by decide))
  have Znz := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have ZnA := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have ZnB := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have ZnC := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have ZnD := (m.upC 50 1 [51, 54, 18] (by decide))
  have ZnF := (m.upC 50 1 [54, 34, 18] (by decide))
  have ZnG := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have ZnH := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have ZnI := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have ZnJ := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have ZnK := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have ZnL := (m.sepC 51 (by decide))
  have ZnM := (m.upC 51 0 [50, 49, 55] (by decide))
  have ZnN := (m.upC 51 0 [50, 49, 59] (by decide))
  have ZnP := (m.upC 51 0 [50, 49, 19] (by decide))
  have ZnQ := (m.upC 51 0 [50, 55, 59] (by decide))
  have ZnR := (m.upC 51 0 [50, 55, 19] (by decide))
  have ZnT := (m.upC 51 0 [50, 59, 19] (by decide))
  have ZnU := (m.upC 51 0 [49, 55, 59] (by decide))
  have ZnW := (m.upC 51 0 [49, 55, 19] (by decide))
  have ZnY := (m.upC 51 0 [49, 59, 19] (by decide))
  have Zob := (m.upC 51 0 [55, 59, 19] (by decide))
  have Zoe := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Zof := (m.upC 51 1 [50, 49, 55] (by decide))
  have Zog := (m.upC 51 1 [50, 49, 35] (by decide))
  have Zoh := (m.upC 51 1 [50, 49, 19] (by decide))
  have Zoi := (m.upC 51 1 [50, 55, 35] (by decide))
  have Zoj := (m.upC 51 1 [50, 55, 19] (by decide))
  have Zok := (m.upC 51 1 [50, 35, 19] (by decide))
  have Zol := (m.upC 51 1 [49, 55, 35] (by decide))
  have Zom := (m.upC 51 1 [49, 55, 19] (by decide))
  have Zon := (m.upC 51 1 [49, 35, 19] (by decide))
  have Zoo := (m.upC 51 1 [55, 35, 19] (by decide))
  have Zoq := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Zou := (m.sepC 53 (by decide))
  have Zov := (m.upC 53 0 [55, 49, 61] (by decide))
  have Zox := (m.upC 53 0 [55, 49, 21] (by decide))
  have Zoy := (m.upC 53 0 [55, 61, 37] (by decide))
  have Zoz := (m.upC 53 0 [55, 61, 21] (by decide))
  have ZoA := (m.upC 53 0 [49, 61, 37] (by decide))
  have ZoB := (m.upC 53 0 [49, 61, 21] (by decide))
  have ZoC := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have ZoD := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have ZoE := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have ZoF := (m.upC 53 1 [55, 49, 61] (by decide))
  have ZoG := (m.upC 53 1 [55, 49, 37] (by decide))
  have ZoH := (m.upC 53 1 [55, 49, 21] (by decide))
  have ZoI := (m.upC 53 1 [55, 61, 37] (by decide))
  have ZoJ := (m.upC 53 1 [55, 61, 21] (by decide))
  have ZoK := (m.upC 53 1 [55, 37, 21] (by decide))
  have ZoL := (m.upC 53 1 [49, 61, 37] (by decide))
  have ZoM := (m.upC 53 1 [49, 61, 21] (by decide))
  have ZoP := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have ZoQ := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have ZoR := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have ZoS := (m.sepC 54 (by decide))
  have ZoT := (m.upC 54 0 [55, 50, 38] (by decide))
  have ZoU := (m.upC 54 0 [55, 50, 22] (by decide))
  have ZoV := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have ZoW := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have ZoX := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have ZoY := (m.upC 54 1 [55, 50, 62] (by decide))
  have ZoZ := (m.upC 54 1 [55, 50, 38] (by decide))
  have Zpa := (m.upC 54 1 [55, 50, 22] (by decide))
  have Zpb := (m.upC 54 1 [55, 62, 38] (by decide))
  have Zpc := (m.upC 54 1 [55, 62, 22] (by decide))
  have Zpd := (m.upC 54 1 [55, 38, 22] (by decide))
  have Zpe := (m.upC 54 1 [50, 62, 38] (by decide))
  have Zpf := (m.upC 54 1 [50, 62, 22] (by decide))
  have Zph := (m.upC 54 1 [62, 38, 22] (by decide))
  have Zpi := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Zpj := (m.sepC 55 (by decide))
  have Zpk := (m.upC 55 0 [54, 53, 23] (by decide))
  have Zpl := (m.upC 55 0 [54, 39, 23] (by decide))
  have Zpm := (m.upC 55 0 [53, 39, 23] (by decide))
  have Zpn := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Zpo := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Zpp := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Zpq := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Zpr := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Zps := (m.upC 55 1 [54, 53, 39] (by decide))
  have Zpt := (m.upC 55 1 [54, 53, 23] (by decide))
  have Zpx := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Zpy := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Zpz := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have ZpA := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have ZpB := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have ZpC := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have ZpD := (m.pinC 56 0 (by decide))
  have ZpE := (m.pinC 56 1 (by decide))
  have ZpF := (m.upC 56 0 [58, 60] (by decide))
  have ZpG := (m.upC 56 0 [58, 40] (by decide))
  have ZpH := (m.upC 56 0 [58, 24] (by decide))
  have ZpI := (m.upC 56 0 [60, 48] (by decide))
  have ZpJ := (m.upC 56 0 [60, 40] (by decide))
  have ZpK := (m.upC 56 0 [60, 24] (by decide))
  have ZpL := (m.upC 56 0 [48, 40] (by decide))
  have ZpM := (m.upC 56 0 [48, 24] (by decide))
  have ZpN := (m.upC 56 0 [40, 24] (by decide))
  have ZpO := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have ZpP := (m.upC 56 1 [57, 58] (by decide))
  have ZpQ := (m.upC 56 1 [57, 60] (by decide))
  have ZpR := (m.upC 56 1 [57, 48] (by decide))
  have ZpS := (m.upC 56 1 [57, 40] (by decide))
  have ZpT := (m.upC 56 1 [57, 24] (by decide))
  have ZpU := (m.upC 56 1 [58, 60] (by decide))
  have ZpV := (m.upC 56 1 [58, 48] (by decide))
  have ZpW := (m.upC 56 1 [58, 40] (by decide))
  have ZpX := (m.upC 56 1 [58, 24] (by decide))
  have ZpY := (m.upC 56 1 [60, 48] (by decide))
  have ZpZ := (m.upC 56 1 [60, 40] (by decide))
  have Zqa := (m.upC 56 1 [60, 24] (by decide))
  have Zqb := (m.upC 56 1 [48, 40] (by decide))
  have Zqc := (m.upC 56 1 [48, 24] (by decide))
  have Zqd := (m.upC 56 1 [40, 24] (by decide))
  have Zqe := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Zqf := (m.upC 57 0 [56, 59, 41] (by decide))
  have Zqg := (m.upC 57 1 [56, 61, 49] (by decide))
  have Zqh := (m.upC 57 1 [56, 61, 25] (by decide))
  have Zqi := (m.upC 57 1 [56, 49, 25] (by decide))
  have Zqj := (m.upC 58 0 [59, 56, 50] (by decide))
  have Zqk := (m.upC 58 0 [59, 56, 42] (by decide))
  have Zql := (m.upC 58 0 [59, 56, 26] (by decide))
  have Zqm := (m.upC 58 0 [56, 50, 42] (by decide))
  have Zqn := (m.upC 58 0 [56, 50, 26] (by decide))
  have Zqo := (m.upC 58 0 [56, 42, 26] (by decide))
  have Zqp := (m.upC 58 1 [56, 62, 50] (by decide))
  have Zqq := (m.upC 58 1 [56, 62, 42] (by decide))
  have Zqr := (m.upC 58 1 [56, 62, 26] (by decide))
  have Zqs := (m.upC 58 1 [56, 50, 42] (by decide))
  have Zqt := (m.upC 58 1 [56, 50, 26] (by decide))
  have Zqu := (m.upC 58 1 [56, 42, 26] (by decide))
  have Zqv := (m.sepC 59 (by decide))
  have Zqw := (m.sepC 60 (by decide))
  have Zqx := (m.upC 60 0 [61, 56, 44] (by decide))
  have Zqy := (m.upC 60 0 [61, 56, 28] (by decide))
  have Zqz := (m.upC 60 0 [56, 44, 28] (by decide))
  have ZqA := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have ZqB := (m.upC 60 1 [61, 62, 56] (by decide))
  have ZqC := (m.upC 60 1 [61, 56, 44] (by decide))
  have ZqD := (m.upC 60 1 [61, 56, 28] (by decide))
  have ZqE := (m.upC 60 1 [62, 56, 44] (by decide))
  have ZqF := (m.upC 60 1 [62, 56, 28] (by decide))
  have ZqG := (m.upC 60 1 [56, 44, 28] (by decide))
  have ZqH := (m.sepC 61 (by decide))
  have ZqI := (m.upC 61 0 [60, 53, 29] (by decide))
  have ZqJ := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have ZqK := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have ZqL := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have ZqM := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have ZqN := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have ZqO := (m.upC 61 1 [60, 53, 29] (by decide))
  have ZqP := (m.upC 61 1 [53, 45, 29] (by decide))
  have ZqQ := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have ZqR := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have ZqS := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have ZqT := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have ZqU := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have ZqV := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have ZqW := (m.sepC 62 (by decide))
  have ZqX := (m.upC 62 1 [54, 46, 30] (by decide))
  have ZqY := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have ZqZ := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Zra := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Zrb := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Zrc := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Zrd := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Zre := (m.bitC 0 0 (by decide))
  have Zrf := (m.conC 0 (by decide))
  have Zrg := (m.bitC 0 1 (by decide))
  have Zrh := (m.bitC 0 2 (by decide))
  have Zri := (m.bitC 0 3 (by decide))
  have Zrj := (m.bitC 0 4 (by decide))
  have Zrk := (m.bitC 0 5 (by decide))
  have Zrl := (m.conC 9 (by decide))
  have Zrm := (m.conC 10 (by decide))
  have Zrn := (m.bitC 2 0 (by decide))
  have Zro := (m.bitC 3 0 (by decide))
  have Zrp := (m.bitC 3 1 (by decide))
  have Zrq := (m.bitC 3 2 (by decide))
  have Zrr := (m.bitC 3 4 (by decide))
  have Zrs := (m.bitC 5 0 (by decide))
  have Zrt := (m.bitC 5 2 (by decide))
  have Zru := (m.bitC 6 1 (by decide))
  have Zrv := (m.bitC 6 2 (by decide))
  have Zrw := (m.bitC 6 4 (by decide))
  have Zrx := (m.bitC 7 2 (by decide))
  have Zry := (m.bitC 9 0 (by decide))
  have Zrz := (m.bitC 9 2 (by decide))
  have ZrA := (m.bitC 9 3 (by decide))
  have ZrB := (m.bitC 9 4 (by decide))
  have ZrC := (m.bitC 9 5 (by decide))
  have ZrD := (m.bitC 10 1 (by decide))
  have ZrE := (m.bitC 10 3 (by decide))
  have ZrG := (m.bitC 11 4 (by decide))
  have ZrI := (m.bitC 12 3 (by decide))
  have ZrJ := (m.bitC 13 1 (by decide))
  have ZrK := (m.bitC 15 0 (by decide))
  have ZrM := (m.bitC 15 2 (by decide))
  have ZrN := (m.bitC 15 4 (by decide))
  have ZrO := (m.bitC 15 5 (by decide))
  have ZrP := (m.bitC 17 0 (by decide))
  have ZrQ := (m.bitC 17 1 (by decide))
  have ZrR := (m.bitC 17 2 (by decide))
  have ZrS := (m.bitC 17 3 (by decide))
  have ZrT := (m.bitC 17 4 (by decide))
  have ZrU := (m.bitC 17 5 (by decide))
  have ZrV := (m.bitC 18 1 (by decide))
  have ZrW := (m.bitC 18 2 (by decide))
  have ZrX := (m.bitC 18 3 (by decide))
  have ZrY := (m.bitC 18 4 (by decide))
  have ZrZ := (m.bitC 18 5 (by decide))
  have Zsa := (m.bitC 19 3 (by decide))
  have Zsb := (m.bitC 20 0 (by decide))
  have Zsc := (m.bitC 20 1 (by decide))
  have Zsd := (m.bitC 20 2 (by decide))
  have Zse := (m.bitC 20 3 (by decide))
  have Zsf := (m.bitC 20 4 (by decide))
  have Zsg := (m.bitC 20 5 (by decide))
  have Zsh := (m.bitC 21 1 (by decide))
  have Zsi := (m.bitC 22 0 (by decide))
  have Zsj := (m.bitC 23 0 (by decide))
  have Zsk := (m.bitC 23 1 (by decide))
  have Zsl := (m.bitC 23 2 (by decide))
  have Zsm := (m.bitC 23 4 (by decide))
  have Zsn := (m.bitC 24 0 (by decide))
  have Zso := (m.bitC 24 2 (by decide))
  have Zsp := (m.bitC 24 3 (by decide))
  have Zsq := (m.bitC 24 4 (by decide))
  have Zsr := (m.bitC 25 1 (by decide))
  have Zss := (m.bitC 26 0 (by decide))
  have Zst := (m.bitC 28 0 (by decide))
  have Zsu := (m.bitC 29 0 (by decide))
  have Zsv := (m.bitC 29 1 (by decide))
  have Zsw := (m.bitC 29 2 (by decide))
  have Zsx := (m.bitC 29 3 (by decide))
  have Zsy := (m.bitC 29 4 (by decide))
  have Zsz := (m.bitC 29 5 (by decide))
  have ZsB := (m.bitC 30 1 (by decide))
  have ZsC := (m.bitC 30 2 (by decide))
  have ZsD := (m.bitC 30 3 (by decide))
  have ZsE := (m.bitC 30 4 (by decide))
  have ZsF := (m.bitC 30 5 (by decide))
  have ZsG := (m.conC 5 (by decide))
  have ZsH := (m.bitC 31 2 (by decide))
  have ZsI := (m.bitC 33 0 (by decide))
  have ZsJ := (m.bitC 33 1 (by decide))
  have ZsK := (m.bitC 33 2 (by decide))
  have ZsL := (m.bitC 33 4 (by decide))
  have ZsM := (m.bitC 33 5 (by decide))
  have ZsN := (m.bitC 34 0 (by decide))
  have ZsO := (m.bitC 34 1 (by decide))
  have ZsP := (m.bitC 34 2 (by decide))
  have ZsQ := (m.bitC 34 3 (by decide))
  have ZsR := (m.bitC 34 4 (by decide))
  have ZsS := (m.bitC 34 5 (by decide))
  have ZsU := (m.bitC 36 0 (by decide))
  have ZsV := (m.bitC 36 1 (by decide))
  have ZsW := (m.bitC 36 2 (by decide))
  have ZsX := (m.bitC 36 4 (by decide))
  have ZsY := (m.bitC 36 5 (by decide))
  have ZsZ := (m.bitC 39 1 (by decide))
  have Zta := (m.bitC 39 2 (by decide))
  have Ztb := (m.bitC 39 3 (by decide))
  have Ztc := (m.bitC 39 4 (by decide))
  have Ztd := (m.bitC 39 5 (by decide))
  have Zte := (m.bitC 41 1 (by decide))
  have Ztf := (m.bitC 42 0 (by decide))
  have Ztg := (m.bitC 44 0 (by decide))
  have Zth := (m.bitC 46 1 (by decide))
  have Zti := (m.bitC 46 2 (by decide))
  have Ztj := (m.bitC 46 3 (by decide))
  have Ztk := (m.bitC 46 4 (by decide))
  have Ztl := (m.conC 4 (by decide))
  have Ztm := (m.bitC 46 5 (by decide))
  have Ztn := (m.bitC 47 2 (by decide))
  have Zto := (m.bitC 48 0 (by decide))
  have Ztp := (m.bitC 48 1 (by decide))
  have Ztq := (m.bitC 48 2 (by decide))
  have Ztr := (m.bitC 48 4 (by decide))
  have Zts := (m.bitC 48 5 (by decide))
  have Ztt := (m.bitC 49 1 (by decide))
  have Ztu := (m.bitC 50 0 (by decide))
  have Ztv := (m.bitC 51 2 (by decide))
  have Ztw := (m.bitC 51 5 (by decide))
  have Ztx := (m.bitC 53 0 (by decide))
  have Ztz := (m.bitC 53 4 (by decide))
  have ZtA := (m.bitC 53 5 (by decide))
  have ZtB := (m.bitC 54 1 (by decide))
  have ZtC := (m.bitC 54 2 (by decide))
  have ZtD := (m.conC 3 (by decide))
  have ZtE := (m.bitC 54 4 (by decide))
  have ZtF := (m.bitC 54 5 (by decide))
  have ZtG := (m.bitC 55 2 (by decide))
  have ZtH := (m.bitC 56 0 (by decide))
  have ZtI := (m.conC 2 (by decide))
  have ZtJ := (m.bitC 59 0 (by decide))
  have ZtK := (m.bitC 59 1 (by decide))
  have ZtL := (m.bitC 59 2 (by decide))
  have ZtM := (m.conC 8 (by decide))
  have ZtN := (m.bitC 59 3 (by decide))
  have ZtO := (m.bitC 59 4 (by decide))
  have ZtP := (m.bitC 60 1 (by decide))
  have ZtQ := (m.conC 1 (by decide))
  have ZtR := (m.bitC 60 3 (by decide))
  have ZtS := (m.bitC 60 4 (by decide))
  have ZtT := (m.bitC 60 5 (by decide))
  have ZtU := (m.conC 7 (by decide))
  have ZtV := (m.bitC 61 2 (by decide))
  have ZtW := (m.conC 6 (by decide))
  have ZtX := (m.unitC 4 0 (by decide))
  have ZtY := (m.unitC 4 1 (by decide))
  have ZtZ := (m.pairC 7 0 11 0 (by decide))
  have Zua := (m.pairC 7 0 13 0 (by decide))
  have Zub := (m.pairC 7 0 14 0 (by decide))
  have Zuc := (m.pairC 7 0 19 0 (by decide))
  have Zud := (m.pairC 7 0 25 0 (by decide))
  have Zue := (m.pairC 7 0 26 0 (by decide))
  have Zuf := (m.pairC 7 0 31 0 (by decide))
  have Zug := (m.pairC 7 0 42 0 (by decide))
  have Zui := (m.pairC 7 0 49 0 (by decide))
  have Zuj := (m.pairC 7 0 50 0 (by decide))
  have Zuk := (m.pairC 7 0 55 0 (by decide))
  have Zul := (m.pairC 7 0 61 0 (by decide))
  have Zum := (m.pairC 11 0 13 0 (by decide))
  have Zun := (m.pairC 11 0 14 0 (by decide))
  have Zuo := (m.pairC 11 0 19 0 (by decide))
  have Zup := (m.pairC 11 0 25 0 (by decide))
  have Zuq := (m.pairC 11 0 26 0 (by decide))
  have Zur := (m.pairC 11 0 31 0 (by decide))
  have Zus := (m.pairC 11 0 42 0 (by decide))
  have Zut := (m.pairC 11 0 47 0 (by decide))
  have Zuu := (m.pairC 11 0 49 0 (by decide))
  have Zuv := (m.pairC 11 0 50 0 (by decide))
  have Zuw := (m.pairC 11 0 55 0 (by decide))
  have Zux := (m.pairC 11 0 61 0 (by decide))
  have Zuy := (m.pairC 13 0 14 0 (by decide))
  have Zuz := (m.pairC 13 0 19 0 (by decide))
  have ZuA := (m.pairC 13 0 25 0 (by decide))
  have ZuB := (m.pairC 13 0 26 0 (by decide))
  have ZuC := (m.pairC 13 0 31 0 (by decide))
  have ZuD := (m.pairC 13 0 42 0 (by decide))
  have ZuE := (m.pairC 13 0 47 0 (by decide))
  have ZuF := (m.pairC 13 0 49 0 (by decide))
  have ZuG := (m.pairC 13 0 50 0 (by decide))
  have ZuH := (m.pairC 13 0 55 0 (by decide))
  have ZuI := (m.pairC 13 0 61 0 (by decide))
  have ZuJ := (m.pairC 14 0 16 0 (by decide))
  have ZuK := (m.pairC 14 0 19 0 (by decide))
  have ZuL := (m.pairC 14 0 25 0 (by decide))
  have ZuM := (m.pairC 14 0 26 0 (by decide))
  have ZuN := (m.pairC 14 0 31 0 (by decide))
  have ZuO := (m.pairC 14 0 32 0 (by decide))
  have ZuP := (m.pairC 14 0 32 1 (by decide))
  have ZuQ := (m.pairC 14 0 35 0 (by decide))
  have ZuR := (m.pairC 14 0 41 0 (by decide))
  have ZuS := (m.pairC 14 0 42 0 (by decide))
  have ZuT := (m.pairC 14 0 47 0 (by decide))
  have ZuU := (m.pairC 14 0 49 0 (by decide))
  have ZuV := (m.pairC 14 0 50 0 (by decide))
  have ZuW := (m.pairC 14 0 52 0 (by decide))
  have ZuX := (m.pairC 14 0 52 1 (by decide))
  have ZuY := (m.pairC 14 0 55 0 (by decide))
  have ZuZ := (m.pairC 14 0 61 0 (by decide))
  have Zva := (m.pairC 19 0 25 0 (by decide))
  have Zvb := (m.pairC 19 0 26 0 (by decide))
  have Zvc := (m.pairC 19 0 31 0 (by decide))
  have Zve := (m.pairC 19 0 47 0 (by decide))
  have Zvf := (m.pairC 19 0 49 0 (by decide))
  have Zvg := (m.pairC 19 0 50 0 (by decide))
  have Zvh := (m.pairC 19 0 55 0 (by decide))
  have Zvi := (m.pairC 19 0 61 0 (by decide))
  have Zvj := (m.pairC 25 0 26 0 (by decide))
  have Zvk := (m.pairC 25 0 31 0 (by decide))
  have Zvm := (m.pairC 25 0 47 0 (by decide))
  have Zvn := (m.pairC 25 0 49 0 (by decide))
  have Zvo := (m.pairC 25 0 50 0 (by decide))
  have Zvp := (m.pairC 25 0 55 0 (by decide))
  have Zvq := (m.pairC 25 0 61 0 (by decide))
  have Zvr := (m.pairC 26 0 31 0 (by decide))
  have Zvs := (m.pairC 26 0 42 0 (by decide))
  have Zvt := (m.pairC 26 0 47 0 (by decide))
  have Zvu := (m.pairC 26 0 49 0 (by decide))
  have Zvv := (m.pairC 26 0 50 0 (by decide))
  have Zvw := (m.pairC 26 0 55 0 (by decide))
  have Zvx := (m.pairC 26 0 61 0 (by decide))
  have Zvy := (m.pairC 31 0 42 0 (by decide))
  have Zvz := (m.pairC 31 0 47 0 (by decide))
  have ZvA := (m.pairC 31 0 49 0 (by decide))
  have ZvB := (m.pairC 31 0 50 0 (by decide))
  have ZvC := (m.pairC 31 0 55 0 (by decide))
  have ZvD := (m.pairC 31 0 61 0 (by decide))
  have ZvE := (m.pairC 42 0 47 0 (by decide))
  have ZvF := (m.pairC 42 0 49 0 (by decide))
  have ZvG := (m.pairC 42 0 50 0 (by decide))
  have ZvH := (m.pairC 42 0 55 0 (by decide))
  have ZvJ := (m.pairC 47 0 49 0 (by decide))
  have ZvK := (m.pairC 47 0 50 0 (by decide))
  have ZvL := (m.pairC 47 0 55 0 (by decide))
  have ZvM := (m.pairC 47 0 61 0 (by decide))
  have ZvN := (m.pairC 49 0 50 0 (by decide))
  have ZvO := (m.pairC 49 0 55 0 (by decide))
  have ZvP := (m.pairC 49 0 61 0 (by decide))
  have ZvQ := (m.pairC 50 0 55 0 (by decide))
  have ZvR := (m.pairC 50 0 61 0 (by decide))
  have ZvS := (m.pairC 55 0 61 0 (by decide))
  have Zj := (m.sepC 1 (by decide))
  have Zu := (m.upC 1 1 [0, 5, 33] (by decide))
  have ZG := (m.upC 2 1 [3, 0, 6] (by decide))
  have ZR := (m.upC 3 0 [2, 7, 35] (by decide))
  have ZT := (m.upC 3 0 [2, 11, 35] (by decide))
  have ZU := (m.upC 3 0 [2, 19, 35] (by decide))
  have ZW := (m.upC 3 0 [1, 11, 35] (by decide))
  have ZX := (m.upC 3 0 [1, 19, 35] (by decide))
  have ZZ := (m.upC 3 0 [7, 11, 35] (by decide))
  have Zaa := (m.upC 3 0 [7, 19, 35] (by decide))
  have Zab := (m.upC 3 0 [11, 19, 35] (by decide))
  have Zac := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Zag := (m.upC 3 1 [2, 7, 11] (by decide))
  have Zah := (m.upC 3 1 [2, 7, 19] (by decide))
  have Zaw := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Zax := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have ZaF := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have ZaH := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have ZaK := (m.upC 6 1 [7, 2, 38] (by decide))
  have ZaM := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have ZaN := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have ZaP := (m.sepC 7 (by decide))
  have Zbe := (m.upC 8 0 [9, 0, 40] (by decide))
  have Zbi := (m.upC 8 1 [12, 0, 24] (by decide))
  have ZbT := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have ZbX := (m.upC 11 0 [10, 15, 3] (by decide))
  have Zcb := (m.upC 11 1 [10, 15, 43] (by decide))
  have Zcc := (m.upC 11 1 [15, 3, 43] (by decide))
  have Zcj := (m.sepC 12 (by decide))
  have Zck := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Zco := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Zcy := (m.upC 13 1 [12, 15, 29] (by decide))
  have ZcB := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have ZcS := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have ZcT := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Zdz := (m.upC 17 1 [21, 1, 49] (by decide))
  have ZdB := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have ZdY := (m.upC 18 1 [22, 2, 50] (by decide))
  have Zer := (m.upC 19 1 [18, 17, 51] (by decide))
  have Zet := (m.upC 19 1 [17, 3, 51] (by decide))
  have ZeN := (m.upC 21 0 [20, 23, 5] (by decide))
  have ZeQ := (m.upC 21 0 [20, 17, 5] (by decide))
  have Zfw := (m.upC 22 1 [20, 30, 6] (by decide))
  have ZfT := (m.upC 23 1 [22, 31, 7] (by decide))
  have ZfY := (m.upC 23 1 [21, 31, 7] (by decide))
  have Zgg := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Zgt := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have ZgP := (m.upC 26 1 [24, 18, 10] (by decide))
  have Zhh := (m.upC 28 1 [29, 20, 60] (by decide))
  have Zhi := (m.upC 28 1 [30, 24, 20] (by decide))
  have Zhk := (m.upC 28 1 [24, 20, 12] (by decide))
  have Zhl := (m.upC 28 1 [20, 12, 60] (by decide))
  have ZhX := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Zis := (m.upC 31 0 [30, 29, 23] (by decide))
  have ZiK := (m.upC 33 0 [35, 37, 41] (by decide))
  have ZiL := (m.upC 33 0 [35, 37, 49] (by decide))
  have ZiM := (m.upC 33 0 [35, 41, 49] (by decide))
  have ZiN := (m.upC 33 0 [35, 41, 1] (by decide))
  have ZiV := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have ZiY := (m.upC 34 0 [35, 38, 42] (by decide))
  have ZiZ := (m.upC 34 0 [35, 38, 50] (by decide))
  have Zja := (m.upC 34 0 [35, 38, 2] (by decide))
  have Zjb := (m.upC 34 0 [35, 42, 50] (by decide))
  have Zjc := (m.upC 34 0 [35, 42, 2] (by decide))
  have Zjd := (m.upC 34 0 [35, 50, 2] (by decide))
  have Zjj := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Zjr := (m.upC 34 1 [38, 50, 2] (by decide))
  have Zjt := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Zju := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Zjv := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Zjx := (m.sepC 35 (by decide))
  have Zjy := (m.upC 35 0 [34, 33, 39] (by decide))
  have Zjz := (m.upC 35 0 [34, 33, 51] (by decide))
  have ZjA := (m.upC 35 0 [34, 33, 3] (by decide))
  have ZjB := (m.upC 35 0 [34, 39, 3] (by decide))
  have ZjC := (m.upC 35 0 [33, 39, 51] (by decide))
  have ZjD := (m.upC 35 0 [33, 39, 3] (by decide))
  have ZjE := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have ZjF := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have ZjG := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have ZjH := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have ZkE := (m.upC 38 1 [39, 36, 6] (by decide))
  have ZkH := (m.upC 38 1 [36, 34, 6] (by decide))
  have ZkJ := (m.upC 38 1 [36, 46, 6] (by decide))
  have ZkN := (m.upC 39 0 [38, 35, 47] (by decide))
  have ZkO := (m.upC 39 0 [38, 35, 55] (by decide))
  have ZkQ := (m.upC 39 0 [37, 35, 47] (by decide))
  have ZkS := (m.upC 39 0 [35, 47, 55] (by decide))
  have ZkT := (m.upC 39 0 [35, 47, 7] (by decide))
  have ZkU := (m.upC 39 0 [35, 55, 7] (by decide))
  have ZkZ := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Zlf := (m.upC 39 1 [38, 55, 7] (by decide))
  have Zll := (m.upC 39 1 [37, 55, 7] (by decide))
  have Zlq := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Zlr := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Zls := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have ZlX := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have ZlZ := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Zma := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Znf := (m.upC 49 0 [48, 53, 17] (by decide))
  have Znm := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have ZnE := (m.upC 50 1 [51, 34, 18] (by decide))
  have ZnO := (m.upC 51 0 [50, 49, 35] (by decide))
  have ZnS := (m.upC 51 0 [50, 59, 35] (by decide))
  have ZnV := (m.upC 51 0 [49, 55, 35] (by decide))
  have ZnX := (m.upC 51 0 [49, 59, 35] (by decide))
  have ZnZ := (m.upC 51 0 [49, 35, 19] (by decide))
  have Zoa := (m.upC 51 0 [55, 59, 35] (by decide))
  have Zoc := (m.upC 51 0 [55, 35, 19] (by decide))
  have Zod := (m.upC 51 0 [59, 35, 19] (by decide))
  have Zop := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Zor := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Zos := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Zot := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Zow := (m.upC 53 0 [55, 49, 37] (by decide))
  have ZoN := (m.upC 53 1 [49, 37, 21] (by decide))
  have ZoO := (m.upC 53 1 [61, 37, 21] (by decide))
  have Zpg := (m.upC 54 1 [50, 38, 22] (by decide))
  have Zpu := (m.upC 55 1 [54, 51, 39] (by decide))
  have Zpv := (m.upC 55 1 [53, 51, 39] (by decide))
  have Zpw := (m.upC 55 1 [53, 39, 23] (by decide))
  have ZrF := (m.bitC 10 5 (by decide))
  have ZrH := (m.bitC 12 2 (by decide))
  have ZrL := (m.bitC 15 1 (by decide))
  have ZsA := (m.bitC 30 0 (by decide))
  have ZsT := (m.bitC 35 3 (by decide))
  have Zty := (m.bitC 53 2 (by decide))
  have Zuh := (m.pairC 7 0 47 0 (by decide))
  have Zvd := (m.pairC 19 0 42 0 (by decide))
  have Zvl := (m.pairC 25 0 42 0 (by decide))
  have ZvI := (m.pairC 42 0 61 0 (by decide))
  intro h10 h15 h28 h44 h46 h60 h64 h79 h81 h92 h106 h127 h128 h188
  have uc := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have ud := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have ug := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have ul := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have um := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have uq := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have us := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have uw := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have ux := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have uz := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have uD := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have uH := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have uI := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have uad := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have ua := Za
  have ut := Zb
  have uv := (R uc Zbl 10)
  have uf := ZeA
  have uy := ZeB
  have uj := ZjT
  have uC := ZjU
  have uo := ZpD
  have uF := ZpE
  have uG := (R uq Zqv 60)
  have ur := (R uH ZqW 127)
  have uag := (R uad ZtJ 188)
  have uai := (R uad ZtK 188)
  have uaj := (R uad ZtL 188)
  have uak := (R uaj ZtM 209)
  have uam := (R uad ZtN 188)
  have uao := (R uad ZtO 188)
  have uah := (R uai ZtU 208)
  have uae := (R ZtV uak 210)
  have uaf := (R uag ZtW 206)
  have ub := ZtX
  have uu := ZtY
  have ue := (R (R ZuJ ud 15) uw 79)
  have uh := (R (R ZuO ud 15) uw 79)
  have uA := (R (R ZuP ud 15) uw 79)
  have uk := (R (R (R ZuR ud 15) uw 79) uD 106)
  have un := (R (R ZuW ud 15) uw 79)
  have uE := (R (R ZuX ud 15) uw 79)
  have up := (R uq (R uo (R uk Zqf 42) 57) 60)
  have ual := (R uam Zrl 212)
  have uan := (R uao Zrm 214)
  have uK := (R Zrx uak 210)
  have uL := (R ZrG uan 213)
  have uM := (R ZrJ uah 207)
  have uN := (R Zsa ual 211)
  have uP := (R Zsi uaf 205)
  have uQ := (R Zsr uah 207)
  have uR := (R Zss uaf 205)
  have uS := (R Zst uaf 205)
  have uT := (R ZsH uak 210)
  have uV := (R Zte uah 207)
  have uW := (R Ztf uaf 205)
  have uX := (R Ztg uaf 205)
  have uY := (R Ztn uak 210)
  have uZ := (R Ztt uah 207)
  have uaa := (R Ztu uaf 205)
  have uab := (R ZtG uak 210)
  have uac := (R ZtH uaf 205)
  have sharedGood : Claims4 f sShared := ⟨⟨⟨⟨⟨⟨ZvQ,(R uF ZpW 121),(R ZiG uI 128),Zcr⟩,⟨(R ut Zbj 65),ZvP,Zlj,Zcr⟩,⟨Zap,ZvF,Zic,Zcr⟩,⟨Zri,(R uk (R uc ZlD 10) 42),(R uo ZpL 57),Zcr⟩⟩,⟨⟨(R ZnA uaa 179),ZhL,(R (R (R Zgy ug 28) up 58) uQ 154),Zcr⟩,⟨ZnM,(R uF Zqu 121),(R uC Zkj 101),Zcr⟩,⟨(R uk ZiP 42),(R uk (R uc Zbr 10) 42),ZrN,Zcr⟩,⟨ZvJ,(R Zey uz 92),ZrD,Zcr⟩⟩,⟨⟨(R uH (R uF ZqF 121) 127),ZhM,(R Zmu uD 106),Zcr⟩,⟨(R (R uy (R (R ZeJ uu 69) ux 81) 85) uE 117),(R uk (R uc Zbo 10) 42),(R (R (R ZbZ ug 28) ul 44) uL 140),Zcr⟩,⟨(R uF Zqh 121),Ztz,(R (R ZgB uv 74) uz 92),Zcr⟩,⟨Zup,(R ua ZE 1),Zsg,Zcr⟩⟩,⟨⟨(R uC ZkC 101),ZV,Ztq,Zcr⟩,⟨ZhE,ZuF,ZsW,Zcr⟩,⟨ZvM,ZbB,ZsY,Zcr⟩,⟨Zse,Zcr,Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R uC ZkD 101),Zld,Zgh,Zcr⟩,⟨(R uy Zfc 85),(R ut ZH 65),ZnJ,Zcr⟩,⟨ZfO,ZrW,ZcO,Zcr⟩,⟨(R ZoC un 53),(R (R (R (R ua Ze 1) ub 5) ue 17) uh 33),ZrZ,Zcr⟩⟩,⟨⟨Zge,(R (R Ziw ug 28) uT 160),(R uH Zin 127),Zcr⟩,⟨Zpm,(R (R Zgz uv 74) uz 92),ZoA,Zcr⟩,⟨(R (R Zcq uu 69) uw 79),ZhS,ZcN,Zcr⟩,⟨(R (R Zcl ub 5) ud 15),(R uo ZpJ 57),ZfE,Zcr⟩⟩,⟨⟨Ztm,ZfA,Znp,Zcr⟩,⟨(R uc (R ua Zbd 1) 10),(R (R (R Znc ux 81) uA 97) uE 117),ZaV,Zcr⟩,⟨(R uc (R ua Zo 1) 10),Zvu,Zmt,Zcr⟩,⟨Zvk,ZbN,(R uC ZjZ 101),Zcr⟩⟩,⟨⟨(R Zeb ux 81),Zpj,Zjq,Zcr⟩,⟨(R (R Zem ug 28) uN 148),(R (R Zen ug 28) uN 148),(R (R Zig ud 15) ur 63),Zcr⟩,⟨(R ut Zr 65),ZdI,Zut,Zcr⟩,⟨(R uC Zkk 101),Zof,Zcr,Zcr⟩⟩⟩,⟨⟨⟨ZnG,Zjs,(R uc Zbq 10),Zcr⟩,⟨(R uy Zft 85),(R uH Zrd 127),ZQ,Zcr⟩,⟨(R uF Zgp 121),(R uk (R uc Zbw 10) 42),Zvn,Zcr⟩,⟨Zvm,ZlN,(R uc Zgx 10),Zcr⟩⟩,⟨⟨(R (R ZlC uA 97) uD 106),(R ZqV uI 128),ZgF,Zcr⟩,⟨(R ZcD uv 74),Zno,(R uq (R uo Zql 57) 60),Zcr⟩,⟨ZfF,(R ZqQ uI 128),Zdr,Zcr⟩,⟨Zus,(R uC ZkG 101),ZdJ,Zcr⟩⟩,⟨⟨(R (R ZuV ud 15) uw 79),(R (R ZiE uz 92) uI 128),(R (R Znj up 58) uZ 178),Zcr⟩,⟨ZhV,(R ut Zbg 65),(R uF ZlA 121),Zcr⟩,⟨(R uH Zim 127),(R uo Zqx 57),(R uH ZqX 127),Zcr⟩,⟨Zuu,ZcL,Zed,Zcr⟩⟩,⟨⟨Zrf,(R uy ZeX 85),ZkV,Zcr⟩,⟨Zpa,ZfX,ZrQ,Zcr⟩,⟨Zul,(R uo Zqy 57),Zil,Zcr⟩,⟨(R (R ZgC uv 74) uz 92),Zqw,Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R (R Zeo ug 28) uN 148),Zle,Zho,Zcr⟩,⟨(R ZmU uI 128),(R uF Zqd 121),Zne,Zcr⟩,⟨(R uo ZmZ 57),(R uH Zio 127),ZsU,Zcr⟩,⟨(R uj Zmc 37),Zrj,ZuA,Zcr⟩⟩,⟨⟨(R ZdP ue 17),(R uo (R uk Zlv 42) 57),ZtD,Zcr⟩,⟨(R ua Zm 1),Zou,(R (R ZuT ud 15) uw 79),Zcr⟩,⟨ZS,(R uf ZeM 21),ZvG,Zcr⟩,⟨ZhH,Zdu,Zrk,Zcr⟩⟩,⟨⟨(R Zpy uI 128),Zve,(R uH ZmG 127),Zcr⟩,⟨ZbF,ZaB,(R uy Zhj 85),Zcr⟩,⟨(R ZnB uaa 179),(R ZoP uE 117),(R uk (R uc Zbm 10) 42),Zcr⟩,⟨(R ZmV uI 128),ZfP,(R ZgR uz 92),Zcr⟩⟩,⟨⟨(R (R uf (R (R ZeF ub 5) ue 17) 21) un 53),ZcM,ZhT,Zcr⟩,⟨(R (R uH Zra 127) uI 128),Zps,(R Ziq uw 79),Zcr⟩,⟨(R Zea ux 81),(R uy Zhf 85),(R uF ZpX 121),Zcr⟩,Zcr⟩⟩⟩,⟨⟨⟨⟨ZaZ,Zti,Zdv,Zcr⟩,⟨(R ZgV uz 92),(R uj Zkt 37),ZbC,Zcr⟩,⟨ZoG,(R (R ZgN ug 28) uR 155),Zoz,Zcr⟩,⟨ZdL,(R (R Zuy ud 15) uw 79),Zmz,Zcr⟩⟩,⟨⟨(R (R (R (R ZqN um 46) up 58) us 64) uae 190),(R uf Zhd 21),(R (R (R Zix ug 28) us 64) uT 160),Zcr⟩,⟨Zuq,Zdk,(R uo ZpK 57),Zcr⟩,⟨Zhw,ZdU,Zds,Zcr⟩,⟨(R uC ZkI 101),ZfC,Zdy,Zcr⟩⟩,⟨⟨Ztl,(R ua ZC 1),(R (R Zcp uu 69) uw 79),Zcr⟩,⟨ZiX,ZbO,(R (R uH Zrc 127) uI 128),Zcr⟩,⟨(R uH Zik 127),(R uC Zmg 101),(R uc Zby 10),Zcr⟩,⟨ZdA,Zdm,ZgW,Zcr⟩⟩,⟨⟨ZdT,(R uq ZnT 60),(R (R Zcf uv 74) uz 92),Zcr⟩,⟨(R (R ZuU ud 15) uw 79),Zom,(R uF ZqG 121),Zcr⟩,⟨(R (R Zcd uv 74) uz 92),Zuj,ZnL,Zcr⟩,⟨ZoM,Zvx,Zcr,Zcr⟩⟩⟩,⟨⟨⟨ZqP,ZfM,(R uc Zcv 10),Zcr⟩,⟨(R (R (R ZiA ug 28) us 64) uT 160),Zhy,Zbz,Zcr⟩,⟨(R ZoD un 53),Zdw,(R uF Zqe 121),Zcr⟩,⟨ZtQ,ZfV,(R uH (R uF ZqB 121) 127),Zcr⟩⟩,⟨⟨(R ZcA uv 74),(R ZoE un 53),(R uC Zka 101),Zcr⟩,⟨Ziv,(R (R ZuY ud 15) uw 79),Zuk,Zcr⟩,⟨(R uy ZeH 85),ZbM,ZrX,Zcr⟩,⟨ZkR,(R Zdq ue 17),ZoL,Zcr⟩⟩,⟨⟨Zhz,(R ZpB uI 128),(R uH (R uF Zqq 121) 127),Zcr⟩,⟨Zui,(R uf ZeL 21),(R uj Zme 37),Zcr⟩,⟨(R ut Zg 65),(R uj Zkv 37),(R uf ZgY 21),Zcr⟩,⟨(R uy ZeV 85),(R Zie ur 63),(R (R ZlJ ul 44) uW 171),Zcr⟩⟩,⟨⟨ZnR,(R uo Zgk 57),ZdH,Zcr⟩,⟨Zmm,ZrO,Zaz,Zcr⟩,⟨(R ZmJ uw 79),ZsB,Zdb,Zcr⟩,⟨(R Zpi uE 117),(R uF ZpU 121),Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R uy Zfq 85),(R uf ZeC 21),ZkP,Zcr⟩,⟨(R uC Zkq 101),ZoU,ZvS,Zcr⟩,⟨(R ZnC uaa 179),ZtZ,Zsf,Zcr⟩,⟨ZdZ,(R uC Zml 101),(R ut Zt 65),Zcr⟩⟩,⟨⟨ZoK,Zvb,Zto,Zcr⟩,⟨Zlp,Zdc,Zum,Zcr⟩,⟨ZaY,Zts,Zgc,Zcr⟩,⟨Zir,(R (R (R (R ZqL um 46) up 58) us 64) uae 190),ZoH,Zcr⟩⟩,⟨⟨(R uC Zkp 101),(R uf Zhc 21),ZmL,Zcr⟩,⟨(R uy ZeY 85),(R uj Zkf 37),(R ZqT uI 128),Zcr⟩,⟨(R uq ZnY 60),ZoI,ZlU,Zcr⟩,⟨(R uo Zqo 57),Zuv,Zht,Zcr⟩⟩,⟨⟨(R uF ZpZ 121),(R Zbk uv 74),(R uF Zgs 121),Zcr⟩,⟨Zpk,Zhx,Zsj,Zcr⟩,⟨(R uH Zip 127),ZaC,Zry,Zcr⟩,⟨Zlk,(R (R (R (R ut Zi 65) uu 69) ux 81) uA 97),Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R uk ZiO 42),Zks,Zfe,Zcr⟩,⟨(R (R Zpq us 64) uab 184),Zdx,(R ua Zz 1),Zcr⟩,⟨(R (R Znl up 58) uZ 178),Zsu,Zcm,Zcr⟩,⟨(R uH ZmI 127),(R uF ZpQ 121),ZlQ,Zcr⟩⟩,⟨⟨(R uc ZbY 10),(R uy ZeI 85),(R (R Zpr us 64) uab 184),Zcr⟩,⟨ZlG,Ztj,ZfZ,Zcr⟩,⟨ZhU,(R (R ZoW un 53) ur 63),(R ut Zh 65),Zcr⟩,⟨Zhp,(R ZbH ud 15),ZvA,Zcr⟩⟩,⟨⟨Znt,Zmq,Zjg,Zcr⟩,⟨Zur,(R uy Zfu 85),(R Znz uaa 179),Zcr⟩,⟨ZcI,Zoj,(R (R ZmA ud 15) ur 63),Zcr⟩,⟨(R (R Zmf um 46) uX 173),(R uf Zfi 21),ZuE,Zcr⟩⟩,⟨⟨(R uj ZjV 37),(R ZcP ud 15),(R (R ZaO uu 69) uw 79),Zcr⟩,⟨(R uy ZeG 85),Zsp,(R (R ZgO ug 28) uR 155),Zcr⟩,⟨(R uj Zkg 37),(R (R Zci uv 74) uz 92),ZrC,Zcr⟩,Zcr⟩⟩⟩,⟨⟨⟨⟨ZfI,ZlR,(R ut ZI 65),Zcr⟩,⟨ZqH,(R uF Zqg 121),(R uy Zfv 85),Zcr⟩,⟨(R (R ZuL ud 15) uw 79),(R uj ZjW 37),Zhs,Zcr⟩,⟨(R (R ZuN ud 15) uw 79),Znx,Zns,Zcr⟩⟩,⟨⟨ZhG,Zvw,Zmb,Zcr⟩,⟨(R uF Zqc 121),(R uo Zqn 57),(R uy ZeW 85),Zcr⟩,⟨ZsF,Ztx,(R uH (R uF ZqE 121) 127),Zcr⟩,⟨(R (R ZlI ul 44) uW 171),Ztk,ZfQ,Zcr⟩⟩,⟨⟨(R uc (R ua Zbc 1) 10),ZdQ,(R uk (R uc Zbp 10) 42),Zcr⟩,⟨Zgd,ZbK,(R uj Zku 37),Zcr⟩,⟨Zvr,Zov,(R ua ZD 1),Zcr⟩,⟨ZuG,ZqU,(R uH Zpc 127),Zcr⟩⟩,⟨⟨ZnH,Zhr,(R (R Zii ud 15) ur 63),Zcr⟩,⟨(R (R (R (R ZmQ ul 44) um 46) us 64) uY 176),(R ZgA uz 92),(R uj Zke 37),Zcr⟩,⟨(R ZgT uz 92),(R Zmv uD 106),ZoJ,Zcr⟩,⟨Zcn,ZbP,Zcr,Zcr⟩⟩⟩,⟨⟨⟨ZrU,Zee,ZrP,Zcr⟩,⟨(R uf Zff 21),ZsX,(R (R ZgK ug 28) uR 155),Zcr⟩,⟨ZfW,(R uy Zfa 85),(R uF Zlz 121),Zcr⟩,⟨(R uo (R uk Zlu 42) 57),Ztr,(R ut ZN 65),Zcr⟩⟩,⟨⟨ZgI,(R (R ZlH ul 44) uW 171),(R uf Zhb 21),Zcr⟩,⟨Zue,ZfL,(R uq (R uo Zqj 57) 60),Zcr⟩,⟨ZnF,Ziu,(R (R (R ZmP ul 44) us 64) uY 176),Zcr⟩,⟨Zvt,ZdX,(R ut Zq 65),Zcr⟩⟩,⟨⟨(R ZqS uI 128),(R uo ZpF 57),ZcX,Zcr⟩,⟨ZbU,Zlt,ZsD,Zcr⟩,⟨Zkd,(R uf Zfm 21),(R (R ZiH uz 92) uI 128),Zcr⟩,⟨ZcU,(R uH Zpe 127),Zij,Zcr⟩⟩,⟨⟨ZiJ,(R (R uH ZqZ 127) uI 128),(R (R (R uo ZpO 57) up 58) uac 185),Zcr⟩,⟨(R uy Zfp 85),ZvD,ZhZ,Zcr⟩,⟨(R ut ZL 65),ZvC,(R uf ZgZ 21),Zcr⟩,⟨(R uo ZpH 57),ZmC,Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R ut Zv 65),ZcY,ZvR,Zcr⟩,⟨(R uF ZpS 121),ZhN,(R (R ZgE uv 74) uz 92),Zcr⟩,⟨(R uq (R uo Zqk 57) 60),(R uy Zfx 85),(R uF Znb 121),Zcr⟩,⟨Zaj,ZfB,ZvK,Zcr⟩⟩,⟨⟨ZhR,ZqI,(R uy Zfy 85),Zcr⟩,⟨ZcK,(R uC ZkK 101),(R uq Zob 60),Zcr⟩,⟨Zpz,ZcW,(R (R (R ZqK up 58) us 64) uae 190),Zcr⟩,⟨Zdh,(R uo ZpG 57),ZbD,Zcr⟩⟩,⟨⟨(R ut ZM 65),Zvz,(R uH ZmH 127),Zcr⟩,⟨(R ZoR uE 117),(R uf Zfl 21),ZfU,Zcr⟩,⟨Zre,(R Zeu uz 92),Zrg,Zcr⟩,⟨ZdS,(R uC ZkB 101),(R uc (R ua Zn 1) 10),Zcr⟩⟩,⟨⟨(R uF Zqt 121),ZsV,ZfG,Zcr⟩,⟨(R uf Zfg 21),Zud,(R uH (R uF Zqp 121) 127),Zcr⟩,⟨(R uF ZpP 121),ZcV,Zas,Zcr⟩,⟨(R (R ZuM ud 15) uw 79),Zvv,Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R uC Zkb 101),Zid,ZdE,Zcr⟩,⟨(R uF Zgn 121),Zhq,ZcC,Zcr⟩,⟨ZbQ,(R uq ZnN 60),(R Zpx uI 128),Zcr⟩,⟨(R ZdC ux 81),ZrR,ZfH,Zcr⟩⟩,⟨⟨ZfK,ZhJ,ZdM,Zcr⟩,⟨Zsw,Zmx,Zsc,Zcr⟩,⟨(R ut Zbh 65),(R Zch uz 92),(R uc Zgv 10),Zcr⟩,⟨(R Zcz uv 74),ZbE,ZbL,Zcr⟩⟩,⟨⟨(R uH ZmD 127),Zgu,ZtT,Zcr⟩,⟨(R ua Zd 1),(R (R uj (R (R ZjY ub 5) uh 33) 37) un 53),(R (R ZoX un 53) ur 63),Zcr⟩,⟨ZgH,(R uj Zkw 37),ZiU,Zcr⟩,⟨(R ZgS uz 92),(R (R Zih ud 15) ur 63),(R uF Zgo 121),Zcr⟩⟩,⟨⟨ZsG,Zpt,(R uH ZmF 127),Zcr⟩,⟨ZcH,ZhQ,(R uF ZqD 121),Zcr⟩,⟨Zms,(R ZdO ue 17),Zpl,Zcr⟩,Zcr⟩⟩⟩,⟨⟨⟨⟨Zdt,Znd,ZcG,Zcr⟩,⟨Zvp,(R uF Zgr 121),(R uy ZeZ 85),Zcr⟩,⟨(R uk (R uc Zbt 10) 42),Znr,(R uF Zqa 121),Zcr⟩,⟨ZlO,(R ZbJ ud 15),(R uf ZeT 21),Zcr⟩⟩,⟨⟨(R uf Zfh 21),ZhC,(R ut ZK 65),Zcr⟩,⟨(R (R Zub ud 15) uw 79),Zit,(R ZbI ud 15),Zcr⟩,⟨(R uF Zqs 121),(R uo Zgl 57),(R uc ZbV 10),Zcr⟩,⟨(R (R (R (R (R uk ZlE 42) ul 44) um 46) up 58) uV 170),(R uF ZpV 121),(R uH (R uF Zqr 121) 127),Zcr⟩⟩,⟨⟨ZiB,(R uo Zgi 57),Zfz,Zcr⟩,⟨ZeK,Zmo,(R ZoQ uE 117),Zcr⟩,⟨Zsd,ZnP,(R uf ZeP 21),Zcr⟩,⟨Zam,ZlS,(R ZgU uz 92),Zcr⟩⟩,⟨⟨(R uC Zmh 101),ZlF,Zvs,Zcr⟩,⟨(R (R Zep ug 28) uN 148),(R uH Zpf 127),ZnK,Zcr⟩,⟨(R ZcE uv 74),(R uj Zkz 37),(R (R Znk up 58) uZ 178),Zcr⟩,⟨Zmy,(R uF ZlB 121),Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R (R uH Zrb 127) uI 128),(R (R Zun ud 15) uw 79),(R uH ZoY 127),Zcr⟩,⟨(R uo ZpI 57),Zvo,(R uC Zmk 101),Zcr⟩,⟨(R uF ZpT 121),ZhO,Zvq,Zcr⟩,⟨(R uF Zqi 121),ZaW,(R uC Zmi 101),Zcr⟩⟩,⟨⟨(R uo (R uk Zlw 42) 57),ZqO,ZtA,Zcr⟩,⟨Zuw,ZoF,(R (R ZuZ ud 15) uw 79),Zcr⟩,⟨ZuH,(R (R (R Ziy ug 28) us 64) uT 160),Zsb,Zcr⟩,⟨Zoh,(R ZgD uv 74),(R uo Zgj 57),Zcr⟩⟩,⟨⟨(R uH Zpb 127),Zvj,(R uo ZpM 57),Zcr⟩,⟨(R (R ZuS ud 15) uw 79),(R (R ZgM ug 28) uR 155),(R uy Zfs 85),Zcr⟩,⟨(R Zw uv 74),ZrS,(R (R Zcg uv 74) uz 92),Zcr⟩,⟨(R ZiD uz 92),(R ua Zp 1),Zga,Zcr⟩⟩,⟨⟨(R uo ZpN 57),Zrh,(R (R uC (R (R Zkc uu 69) uA 97) 101) uE 117),Zcr⟩,⟨ZbA,ZcF,(R (R (R Ziz ug 28) us 64) uT 160),Zcr⟩,⟨Zni,(R (R ZgL ug 28) uR 155),(R uy Zhg 85),Zcr⟩,⟨Zuf,ZcJ,Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R (R Zif ud 15) ur 63),ZrA,Zth,Zcr⟩,⟨ZdF,ZsE,ZkM,Zcr⟩,⟨(R uk (R uc Zbs 10) 42),Zhn,(R uc (R ua Zk 1) 10),Zcr⟩,⟨Zdl,Zib,(R (R (R (R ZqJ um 46) up 58) us 64) uae 190),Zcr⟩⟩,⟨⟨ZdV,(R (R (R (R ZmM ul 44) um 46) us 64) uY 176),ZnI,Zcr⟩,⟨Zdg,(R uf Zfk 21),Zhu,Zcr⟩,⟨(R uf ZgX 21),Zsx,ZoT,Zcr⟩,⟨(R ua ZA 1),(R ZmW uI 128),ZuC,Zcr⟩⟩,⟨⟨Zmn,ZlP,(R (R ZiI uz 92) uI 128),Zcr⟩,⟨(R (R Zpo us 64) uab 184),(R Zex uz 92),(R uF ZqC 121),Zcr⟩,⟨Zmr,ZuI,(R Zdo ue 17),Zcr⟩,⟨(R (R uH ZqY 127) uI 128),ZbG,ZdK,Zcr⟩⟩,⟨⟨ZfS,(R (R ZiF uz 92) uI 128),Zhv,Zcr⟩,⟨(R ZpC uI 128),Zrz,ZhP,Zcr⟩,⟨ZfN,(R (R ZuK ud 15) uw 79),(R uf ZeR 21),Zcr⟩,⟨(R ZqR uI 128),Zux,Zcr,Zcr⟩⟩⟩,⟨⟨⟨(R uf ZeE 21),ZhK,(R uf ZeO 21),Zcr⟩,⟨ZuB,ZtS,Zpd,Zcr⟩,⟨Zgf,ZtI,(R ua Zl 1),Zcr⟩,⟨ZrT,(R uq ZnU 60),Zcr,Zcr⟩⟩,⟨⟨(R uF ZpR 121),Zhm,Znq,Zcr⟩,⟨(R uC Zki 101),(R (R ZqA un 53) ur 63),ZoS,Zcr⟩,⟨(R (R (R Zna ue 17) uh 33) un 53),ZcZ,ZvB,Zcr⟩,⟨(R uF Zgq 121),(R uF ZpY 121),Zcr,Zcr⟩⟩,⟨⟨ZvO,ZhI,(R uf Zfj 21),Zcr⟩,⟨ZoZ,(R ZpA uI 128),(R Zev uz 92),Zcr⟩,⟨ZfR,(R uy Zfb 85),(R Zgm ue 17),Zcr⟩,⟨(R (R (R (R ZmO ul 44) um 46) us 64) uY 176),(R uC Zmj 101),Zcr,Zcr⟩⟩,⟨⟨(R (R ZmB ud 15) ur 63),Zdi,(R ua Zy 1),Zcr⟩,⟨Zmp,(R uC Zkn 101),ZrE,Zcr⟩,⟨(R uk (R uc Zbx 10) 42),(R uf ZeD 21),(R ut ZJ 65),Zcr⟩,⟨(R Zez uz 92),Zew,Zcr,Zcr⟩⟩⟩⟩⟩,Zcr,Zcr,Zcr⟩
  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) 7 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1
  have defaultValid : Sat f (mkLits 64 0x7803980e0066) := ZvQ
  have B := readAllFits sharedFinal commonOk defaultValid
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h36 : occ 36
  · have ui := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
    have uB := (R ui Zjx 36)
    have uU := (R ZsT ual 211)
    have good : Claims4 f sPos := ⟨⟨⟨⟨⟨⟨⟨(B 0),(B 1),Zx,Zx⟩,⟨(B 2),(B 4),Zx,Zx⟩,⟨(B 6),(B 7),Zx,Zx⟩,(B 8)⟩,⟨⟨(B 9),(B 10),Zx,Zx⟩,⟨(B 11),(B 12),Zx,Zx⟩,⟨(B 16),(B 17),Zx,Zx⟩,(B 18)⟩,⟨⟨(B 19),(B 21),Zx,Zx⟩,⟨(B 22),(B 23),Zx,Zx⟩,⟨(B 25),(B 26),Zx,Zx⟩,(B 27)⟩,⟨⟨(B 28),(B 29),Zx,Zx⟩,⟨(B 30),(B 31),Zx,Zx⟩,⟨(B 32),(B 33),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 34),(B 35),Zx,Zx⟩,⟨(B 36),(B 37),Zx,Zx⟩,⟨(B 38),(B 39),Zx,Zx⟩,(B 40)⟩,⟨⟨(B 41),(B 42),Zx,Zx⟩,⟨(B 43),(B 44),Zx,Zx⟩,⟨(B 45),(B 48),Zx,Zx⟩,(B 49)⟩,⟨⟨(B 50),(B 51),Zx,Zx⟩,⟨(B 52),(B 53),Zx,Zx⟩,⟨(B 54),(B 55),Zx,Zx⟩,(B 56)⟩,⟨⟨(B 57),(B 58),Zx,Zx⟩,⟨(B 60),(B 61),Zx,Zx⟩,⟨(B 62),(B 63),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 64),(B 65),Zx,Zx⟩,⟨(B 66),(B 68),Zx,Zx⟩,⟨(B 69),(B 70),Zx,Zx⟩,(B 71)⟩,⟨⟨(B 72),(B 73),Zx,Zx⟩,⟨(B 74),(B 75),Zx,Zx⟩,⟨(B 76),(B 77),Zx,Zx⟩,(B 78)⟩,⟨⟨(B 79),(B 81),Zx,Zx⟩,⟨(B 83),(B 84),Zx,Zx⟩,⟨(B 87),(B 88),Zx,Zx⟩,(B 89)⟩,⟨⟨(B 92),(B 93),Zx,Zx⟩,⟨(B 94),(B 95),Zx,Zx⟩,⟨(B 96),(B 97),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 98),(B 99),Zx,Zx⟩,⟨(B 100),(B 101),Zx,Zx⟩,⟨(B 102),(B 103),Zx,Zx⟩,(B 104)⟩,⟨⟨(B 105),(B 106),Zx,Zx⟩,⟨(B 107),(B 108),Zx,Zx⟩,⟨(B 109),(B 110),Zx,Zx⟩,(B 111)⟩,⟨⟨(B 114),(B 115),Zx,Zx⟩,⟨(B 116),(B 117),Zx,Zx⟩,⟨(B 118),(B 119),Zx,Zx⟩,(B 120)⟩,⟨⟨(B 121),(B 122),Zx,Zx⟩,⟨(B 123),(B 124),Zx,Zx⟩,⟨(B 125),(B 126),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(B 127),(B 128),Zx,Zx⟩,⟨(B 130),(B 131),Zx,Zx⟩,⟨(B 132),(B 135),Zx,Zx⟩,(B 136)⟩,⟨⟨(B 137),(B 138),Zx,Zx⟩,⟨(B 139),(B 140),Zx,Zx⟩,⟨(B 142),(B 143),Zx,Zx⟩,(B 144)⟩,⟨⟨(B 145),(B 146),Zx,Zx⟩,⟨(B 147),(B 149),Zx,Zx⟩,⟨(B 150),(B 151),Zx,Zx⟩,(B 152)⟩,⟨⟨(B 153),(B 154),Zx,Zx⟩,⟨(B 156),(B 157),Zx,Zx⟩,⟨(B 160),(B 161),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 162),(B 163),Zx,Zx⟩,⟨(B 164),(B 165),Zx,Zx⟩,⟨(B 166),(B 167),Zx,Zx⟩,(B 169)⟩,⟨⟨(B 170),(B 171),Zx,Zx⟩,⟨(B 172),(B 173),Zx,Zx⟩,⟨(B 174),(B 175),Zx,Zx⟩,(B 177)⟩,⟨⟨(B 178),(B 179),Zx,Zx⟩,⟨(B 182),(B 183),Zx,Zx⟩,⟨(B 184),(B 185),Zx,Zx⟩,(B 186)⟩,⟨⟨(B 189),(B 190),Zx,Zx⟩,⟨(B 191),(B 192),Zx,Zx⟩,⟨(B 195),(B 196),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 197),(B 200),Zx,Zx⟩,⟨(B 202),(B 203),Zx,Zx⟩,⟨(B 204),(B 205),Zx,Zx⟩,(B 206)⟩,⟨⟨(B 207),(B 208),Zx,Zx⟩,⟨(B 209),(B 210),Zx,Zx⟩,⟨(B 211),(B 212),Zx,Zx⟩,(B 213)⟩,⟨⟨(B 214),(B 215),Zx,Zx⟩,⟨(B 216),(B 217),Zx,Zx⟩,⟨(B 218),(B 220),Zx,Zx⟩,(B 221)⟩,⟨⟨(B 222),(B 224),Zx,Zx⟩,⟨(B 225),(B 226),Zx,Zx⟩,⟨(B 227),(B 228),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 229),(B 230),Zx,Zx⟩,⟨(B 231),(B 232),Zx,Zx⟩,⟨(B 235),(B 236),Zx,Zx⟩,(B 237)⟩,⟨⟨(B 238),(B 239),Zx,Zx⟩,⟨(B 240),(B 241),Zx,Zx⟩,⟨(B 242),(B 245),Zx,Zx⟩,(B 246)⟩,⟨⟨(B 247),(B 248),Zx,Zx⟩,⟨(B 249),(B 251),Zx,Zx⟩,⟨(B 252),(B 253),Zx,Zx⟩,(B 256)⟩,⟨⟨(B 257),(B 258),Zx,Zx⟩,⟨(B 259),(B 260),Zx,Zx⟩,⟨(B 261),(B 262),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(B 263),(B 265),Zx,Zx⟩,⟨(B 269),(B 270),Zx,Zx⟩,⟨(B 271),(B 272),Zx,Zx⟩,(B 273)⟩,⟨⟨(B 274),(B 276),Zx,Zx⟩,⟨(B 277),(B 278),Zx,Zx⟩,⟨(B 279),(B 280),Zx,Zx⟩,(B 281)⟩,⟨⟨(B 282),(B 284),Zx,Zx⟩,⟨(B 285),(B 286),Zx,Zx⟩,⟨(B 287),(B 288),Zx,Zx⟩,(B 289)⟩,⟨⟨(B 290),(B 291),Zx,Zx⟩,⟨(B 292),(B 293),Zx,Zx⟩,⟨(B 294),(B 295),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 296),(B 297),Zx,Zx⟩,⟨(B 298),(B 299),Zx,Zx⟩,⟨(B 300),(B 301),Zx,Zx⟩,(B 302)⟩,⟨⟨(B 304),(B 306),Zx,Zx⟩,⟨(B 307),(B 309),Zx,Zx⟩,⟨(B 311),(B 312),Zx,Zx⟩,(B 313)⟩,⟨⟨(B 314),(B 315),Zx,Zx⟩,⟨(B 316),(B 317),Zx,Zx⟩,⟨(B 319),(B 320),Zx,Zx⟩,(B 321)⟩,⟨⟨(B 323),(B 325),Zx,Zx⟩,⟨(B 326),(B 327),Zx,Zx⟩,⟨(B 328),(B 329),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 330),(B 331),Zx,Zx⟩,⟨(B 332),(B 333),Zx,Zx⟩,⟨(B 335),(B 336),Zx,Zx⟩,(B 337)⟩,⟨⟨(B 338),(B 339),Zx,Zx⟩,⟨(B 340),(B 341),Zx,Zx⟩,⟨(B 342),(B 343),Zx,Zx⟩,(B 344)⟩,⟨⟨(B 346),(B 347),Zx,Zx⟩,⟨(B 348),(B 349),Zx,Zx⟩,⟨(B 351),(B 352),Zx,Zx⟩,(B 353)⟩,⟨⟨(B 354),(B 355),Zx,Zx⟩,⟨(B 356),(B 357),Zx,Zx⟩,⟨(B 358),(B 360),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 361),(B 362),Zx,Zx⟩,⟨(B 363),(B 365),Zx,Zx⟩,⟨(B 367),(B 368),Zx,Zx⟩,(B 369)⟩,⟨⟨(B 370),(B 371),Zx,Zx⟩,⟨(B 372),(B 374),Zx,Zx⟩,⟨(B 376),(B 377),Zx,Zx⟩,(B 378)⟩,⟨⟨(B 379),(B 380),Zx,Zx⟩,⟨(B 382),(B 383),Zx,Zx⟩,⟨(B 384),(B 385),Zx,Zx⟩,(B 388)⟩,⟨⟨(B 389),(B 390),Zx,Zx⟩,⟨(B 391),(B 392),Zx,Zx⟩,⟨(B 393),(B 394),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(B 395),(B 396),Zx,Zx⟩,⟨(B 397),(B 398),Zx,Zx⟩,⟨(B 399),(B 400),Zx,Zx⟩,(B 401)⟩,⟨⟨(B 402),(B 403),Zx,Zx⟩,⟨(B 404),(B 405),Zx,Zx⟩,⟨(B 406),(B 407),Zx,Zx⟩,(B 408)⟩,⟨⟨(B 409),(B 410),Zx,Zx⟩,⟨(B 411),(B 412),Zx,Zx⟩,⟨(B 413),(B 414),Zx,Zx⟩,(B 415)⟩,⟨⟨(B 416),(B 417),Zx,Zx⟩,⟨(B 419),(B 420),Zx,Zx⟩,⟨(B 421),(B 422),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 423),(B 424),Zx,Zx⟩,⟨(B 425),(B 426),Zx,Zx⟩,⟨(B 427),(B 428),Zx,Zx⟩,(B 430)⟩,⟨⟨(B 431),(B 432),Zx,Zx⟩,⟨(B 435),(B 436),Zx,Zx⟩,⟨(B 437),(B 438),Zx,Zx⟩,(B 439)⟩,⟨⟨(B 440),(B 441),Zx,Zx⟩,⟨(B 442),(B 443),Zx,Zx⟩,⟨(B 444),(B 445),Zx,Zx⟩,(B 446)⟩,⟨⟨(B 447),(B 448),Zx,Zx⟩,⟨(B 450),(B 452),Zx,Zx⟩,⟨(B 453),(B 454),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 455),(B 456),Zx,Zx⟩,⟨(B 457),(B 459),Zx,Zx⟩,⟨(B 460),(B 461),Zx,Zx⟩,(B 462)⟩,⟨⟨(B 463),(B 464),Zx,Zx⟩,⟨(B 465),(B 467),Zx,Zx⟩,⟨(B 469),(B 471),Zx,Zx⟩,(B 473)⟩,⟨⟨(B 475),(B 476),Zx,Zx⟩,⟨(B 477),(B 478),Zx,Zx⟩,⟨(B 479),(B 480),Zx,Zx⟩,(B 481)⟩,⟨⟨(B 482),(B 483),Zx,Zx⟩,⟨(B 484),(B 485),Zx,Zx⟩,⟨(B 486),(B 488),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 489),(B 490),Zx,Zx⟩,⟨(B 493),(B 494),Zx,Zx⟩,⟨(B 496),(B 497),Zx,Zx⟩,(B 498)⟩,⟨⟨(B 499),(B 500),Zx,Zx⟩,⟨(B 501),(B 502),Zx,Zx⟩,⟨(B 504),(B 506),Zx,Zx⟩,(B 507)⟩,⟨⟨(B 508),(B 509),Zx,Zx⟩,⟨(B 510),(B 511),Zx,Zx⟩,⟨(B 512),(B 513),Zx,Zx⟩,(B 514)⟩,⟨⟨(B 515),(B 516),Zx,Zx⟩,⟨(B 518),(B 519),Zx,Zx⟩,(B 521),Zx⟩⟩⟩⟩,⟨⟨⟨⟨⟨(B 522),(B 523),Zx,Zx⟩,⟨(B 524),(B 525),Zx,Zx⟩,⟨(B 527),(B 528),Zx,Zx⟩,(B 529)⟩,⟨⟨(B 530),(B 531),Zx,Zx⟩,⟨(B 532),(B 533),Zx,Zx⟩,⟨(B 534),(B 535),Zx,Zx⟩,(B 537)⟩,⟨⟨(B 538),(B 540),Zx,Zx⟩,⟨(B 541),(B 543),Zx,Zx⟩,⟨(B 544),(B 545),Zx,Zx⟩,(B 547)⟩,⟨⟨(B 548),(B 552),Zx,Zx⟩,⟨(B 553),(B 554),Zx,Zx⟩,⟨(B 555),(B 556),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 557),(B 558),Zx,Zx⟩,⟨(B 559),(B 560),Zx,Zx⟩,⟨(B 561),(B 562),Zx,Zx⟩,(B 563)⟩,⟨⟨(B 564),(B 565),Zx,Zx⟩,⟨(B 566),(B 567),Zx,Zx⟩,⟨(B 569),(B 571),Zx,Zx⟩,(B 572)⟩,⟨⟨(B 573),(B 574),Zx,Zx⟩,⟨(B 575),(B 576),Zx,Zx⟩,⟨(B 577),(B 578),Zx,Zx⟩,(B 579)⟩,⟨⟨(B 580),(B 581),Zx,Zx⟩,⟨(B 582),(B 583),Zx,Zx⟩,⟨(B 584),(B 585),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 586),(B 587),Zx,Zx⟩,⟨(B 589),(B 590),Zx,Zx⟩,⟨(B 591),(B 592),Zx,Zx⟩,(B 593)⟩,⟨⟨(B 594),(B 595),Zx,Zx⟩,⟨(B 596),(B 597),Zx,Zx⟩,⟨(B 599),(B 600),Zx,Zx⟩,(B 601)⟩,⟨⟨(B 604),(B 605),Zx,Zx⟩,⟨(B 606),(B 607),Zx,Zx⟩,⟨(B 608),(B 609),Zx,Zx⟩,(B 610)⟩,⟨⟨(B 611),(B 613),Zx,Zx⟩,⟨(B 614),(B 616),Zx,Zx⟩,⟨(B 617),(B 618),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 619),(B 620),Zx,Zx⟩,⟨(B 621),(B 623),Zx,Zx⟩,⟨(B 624),(B 625),Zx,Zx⟩,(B 626)⟩,⟨⟨(B 627),(B 628),Zx,Zx⟩,⟨(B 629),(B 630),Zx,Zx⟩,⟨(B 631),(B 632),Zx,Zx⟩,(B 634)⟩,⟨⟨(B 635),(B 636),Zx,Zx⟩,⟨(B 637),(B 639),Zx,Zx⟩,⟨(B 640),(B 641),Zx,Zx⟩,(B 642)⟩,⟨⟨(B 643),(B 644),Zx,Zx⟩,⟨(B 645),(B 647),Zx,Zx⟩,⟨(B 648),(B 650),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(B 651),(B 654),Zx,Zx⟩,⟨(B 655),(B 656),Zx,Zx⟩,⟨(B 657),(B 658),Zx,Zx⟩,(B 659)⟩,⟨⟨(B 660),(B 661),Zx,Zx⟩,⟨(B 662),(B 664),Zx,Zx⟩,⟨(B 665),(B 666),Zx,Zx⟩,(B 667)⟩,⟨⟨(B 668),(B 670),Zx,Zx⟩,⟨(B 672),(B 673),Zx,Zx⟩,⟨(B 674),(B 675),Zx,Zx⟩,(B 676)⟩,⟨⟨(B 677),(B 678),Zx,Zx⟩,⟨(B 680),(B 681),Zx,Zx⟩,⟨(B 682),(B 683),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 684),(B 686),Zx,Zx⟩,⟨(B 687),(B 688),Zx,Zx⟩,⟨(B 690),(B 691),Zx,Zx⟩,(B 692)⟩,⟨⟨(B 693),(B 694),Zx,Zx⟩,⟨(B 696),(B 697),Zx,Zx⟩,⟨(B 699),(B 700),Zx,Zx⟩,(B 702)⟩,⟨⟨(B 704),(B 705),Zx,Zx⟩,⟨(B 706),(B 707),Zx,Zx⟩,⟨(B 708),(B 709),Zx,Zx⟩,(B 711)⟩,⟨⟨(B 712),(B 713),Zx,Zx⟩,⟨(B 714),(B 715),Zx,Zx⟩,⟨(B 716),(B 717),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 718),(B 719),Zx,Zx⟩,⟨(B 720),(B 721),Zx,Zx⟩,⟨(B 722),(B 723),Zx,Zx⟩,(B 724)⟩,⟨⟨(B 725),(B 726),Zx,Zx⟩,⟨(B 727),(B 731),Zx,Zx⟩,⟨(B 732),(B 733),Zx,Zx⟩,(B 735)⟩,⟨⟨(B 736),(B 737),Zx,Zx⟩,⟨(B 739),(B 740),Zx,Zx⟩,⟨(B 741),(B 742),Zx,Zx⟩,(B 743)⟩,⟨⟨(B 744),(B 745),Zx,Zx⟩,⟨(B 746),(B 747),Zx,Zx⟩,⟨(B 748),(B 749),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 751),(B 752),Zx,Zx⟩,⟨(B 753),(B 754),Zx,Zx⟩,⟨(B 755),(B 756),Zx,Zx⟩,(B 757)⟩,⟨⟨(B 758),(B 759),Zx,Zx⟩,⟨(B 760),(B 761),Zx,Zx⟩,⟨(B 762),(B 763),Zx,Zx⟩,(B 764)⟩,⟨⟨(B 765),(B 768),Zx,Zx⟩,⟨(B 769),(B 770),Zx,Zx⟩,⟨(B 771),(B 772),Zx,Zx⟩,(B 774)⟩,⟨⟨(B 775),(B 776),Zx,Zx⟩,⟨(B 777),(B 778),Zx,Zx⟩,⟨(B 779),(B 780),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(B 781),(B 782),Zx,Zx⟩,⟨(B 783),(B 784),Zx,Zx⟩,⟨(B 785),(B 786),Zx,Zx⟩,(B 787)⟩,⟨⟨(B 788),(B 789),Zx,Zx⟩,⟨(B 791),(B 793),Zx,Zx⟩,⟨(B 794),(B 795),Zx,Zx⟩,(B 796)⟩,⟨⟨(B 797),(B 799),Zx,Zx⟩,⟨(B 801),(B 802),Zx,Zx⟩,⟨(B 803),(B 804),Zx,Zx⟩,(B 805)⟩,⟨⟨(B 806),(B 807),Zx,Zx⟩,⟨(B 808),(B 809),Zx,Zx⟩,⟨(B 811),(B 813),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 814),(B 815),Zx,Zx⟩,⟨(B 816),(B 817),Zx,Zx⟩,⟨(B 820),(B 821),Zx,Zx⟩,(B 822)⟩,⟨⟨(B 823),(B 824),Zx,Zx⟩,⟨(B 826),(B 828),Zx,Zx⟩,⟨(B 829),(B 830),Zx,Zx⟩,(B 831)⟩,⟨⟨(B 832),(B 833),Zx,Zx⟩,⟨(B 834),(B 835),Zx,Zx⟩,⟨(B 837),(B 838),Zx,Zx⟩,(B 839)⟩,⟨⟨(B 840),(B 841),Zx,Zx⟩,⟨(B 842),(B 843),Zx,Zx⟩,⟨(B 844),(B 846),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 847),(B 848),Zx,Zx⟩,⟨(B 849),(B 852),Zx,Zx⟩,⟨(B 853),(B 855),Zx,Zx⟩,(B 856)⟩,⟨⟨(B 857),(B 858),Zx,Zx⟩,⟨(B 859),(B 860),Zx,Zx⟩,⟨(B 861),(B 862),Zx,Zx⟩,(B 863)⟩,⟨⟨(B 864),(B 865),Zx,Zx⟩,⟨(B 866),(B 867),Zx,Zx⟩,⟨(B 868),(B 869),Zx,Zx⟩,(B 871)⟩,⟨⟨(B 872),(B 873),Zx,Zx⟩,⟨(B 874),(B 875),Zx,Zx⟩,⟨(B 876),(B 878),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 879),(B 881),Zx,Zx⟩,⟨(B 883),(B 884),Zx,Zx⟩,⟨(B 885),(B 886),Zx,Zx⟩,(B 887)⟩,⟨⟨(B 889),(B 890),Zx,Zx⟩,⟨(B 891),(B 892),Zx,Zx⟩,⟨(B 893),(B 894),Zx,Zx⟩,(B 895)⟩,⟨⟨(B 896),(B 897),Zx,Zx⟩,⟨(B 898),(B 901),Zx,Zx⟩,⟨(B 902),(B 903),Zx,Zx⟩,(B 904)⟩,⟨⟨(B 905),(B 907),Zx,Zx⟩,⟨(B 908),(B 910),Zx,Zx⟩,⟨(B 911),(B 913),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(B 915),(B 916),Zx,Zx⟩,⟨(B 917),(B 918),Zx,Zx⟩,⟨(B 919),(B 921),Zx,Zx⟩,(B 924)⟩,⟨⟨(B 925),(B 926),Zx,Zx⟩,⟨(B 927),(B 928),Zx,Zx⟩,⟨(B 929),(B 930),Zx,Zx⟩,(B 932)⟩,⟨⟨(B 933),(B 936),Zx,Zx⟩,⟨(B 937),(B 938),Zx,Zx⟩,⟨(B 940),(B 941),Zx,Zx⟩,(B 942)⟩,⟨⟨(B 943),(B 944),Zx,Zx⟩,⟨(B 945),(B 946),Zx,Zx⟩,⟨(B 947),(B 948),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 949),(B 950),Zx,Zx⟩,⟨(B 951),(B 952),Zx,Zx⟩,⟨(B 953),(B 954),Zx,Zx⟩,(B 955)⟩,⟨⟨(B 956),(B 957),Zx,Zx⟩,⟨(B 958),(B 959),Zx,Zx⟩,⟨(B 960),(B 961),Zx,Zx⟩,(B 962)⟩,⟨⟨(B 965),(B 966),Zx,Zx⟩,⟨(B 969),(B 970),Zx,Zx⟩,⟨(B 972),(B 973),Zx,Zx⟩,(B 974)⟩,⟨⟨(B 975),(B 976),Zx,Zx⟩,⟨(B 977),(B 978),Zx,Zx⟩,⟨(B 979),(B 980),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 981),(B 982),Zx,Zx⟩,⟨(B 984),(B 985),Zx,Zx⟩,⟨(B 986),(B 987),Zx,Zx⟩,(B 988)⟩,⟨⟨(B 989),(B 991),Zx,Zx⟩,⟨(B 992),(B 993),Zx,Zx⟩,⟨(B 994),(B 995),Zx,Zx⟩,(B 996)⟩,⟨⟨(B 997),(B 999),Zx,Zx⟩,⟨(B 1000),(B 1001),Zx,Zx⟩,⟨(B 1002),(B 1003),Zx,Zx⟩,(B 1004)⟩,⟨⟨(B 1005),(B 1006),Zx,Zx⟩,⟨(B 1007),(B 1008),Zx,Zx⟩,⟨(B 1009),(B 1010),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 1011),(B 1014),Zx,Zx⟩,⟨(B 1015),(B 1017),Zx,Zx⟩,⟨(B 1018),(B 1020),Zx,Zx⟩,(B 1021)⟩,⟨⟨(B 1022),(B 1023),Zx,Zx⟩,⟨(B 1024),(B 1026),Zx,Zx⟩,⟨(B 1027),(B 1028),Zx,Zx⟩,(B 1029)⟩,⟨⟨(B 1030),(B 1031),Zx,Zx⟩,⟨(B 1032),(B 1033),Zx,Zx⟩,⟨(B 1034),(B 1035),Zx,Zx⟩,(B 1036)⟩,⟨⟨(B 1037),(B 1038),Zx,Zx⟩,⟨(B 1039),(B 1041),Zx,Zx⟩,(B 1043),Zx⟩⟩⟩⟩,⟨⟨⟨⟨⟨(B 1044),(B 1045),Zx,Zx⟩,⟨(B 1046),(B 1047),Zx,Zx⟩,⟨(B 1048),(B 1049),Zx,Zx⟩,(B 1050)⟩,⟨⟨(B 1052),(B 1053),Zx,Zx⟩,⟨(B 1054),(B 1055),Zx,Zx⟩,⟨(B 1056),(B 1057),Zx,Zx⟩,(B 1058)⟩,⟨⟨(B 1059),(B 1061),Zx,Zx⟩,⟨(B 1062),(B 1063),Zx,Zx⟩,⟨(B 1064),(B 1065),Zx,Zx⟩,(B 1066)⟩,⟨⟨(B 1067),(B 1068),Zx,Zx⟩,⟨(B 1069),(B 1070),Zx,Zx⟩,⟨(B 1071),(B 1072),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 1073),(B 1074),Zx,Zx⟩,⟨(B 1076),(B 1077),Zx,Zx⟩,⟨(B 1078),(B 1079),Zx,Zx⟩,(B 1080)⟩,⟨⟨(B 1081),(B 1082),Zx,Zx⟩,⟨(B 1083),(B 1084),Zx,Zx⟩,⟨(B 1085),(B 1086),Zx,Zx⟩,(B 1088)⟩,⟨⟨(B 1089),(B 1090),Zx,Zx⟩,⟨(B 1091),(B 1093),Zx,Zx⟩,⟨(B 1094),(B 1095),Zx,Zx⟩,(B 1096)⟩,⟨⟨(B 1097),(B 1099),Zx,Zx⟩,⟨(B 1100),(B 1101),Zx,Zx⟩,⟨(B 1102),(B 1103),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 1104),(B 1105),Zx,Zx⟩,⟨(B 1106),(B 1107),Zx,Zx⟩,⟨(B 1108),(B 1109),Zx,Zx⟩,(B 1110)⟩,⟨⟨(B 1112),(B 1113),Zx,Zx⟩,⟨(B 1114),(B 1115),Zx,Zx⟩,⟨(B 1116),(B 1117),Zx,Zx⟩,(B 1118)⟩,⟨⟨(B 1119),(B 1121),Zx,Zx⟩,⟨(B 1122),(B 1123),Zx,Zx⟩,⟨(B 1124),(B 1125),Zx,Zx⟩,(B 1126)⟩,⟨⟨(B 1127),(B 1128),Zx,Zx⟩,⟨(B 1129),(B 1130),Zx,Zx⟩,⟨(B 1131),(B 1132),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(B 1133),(B 1134),Zx,Zx⟩,⟨(B 1135),(B 1136),Zx,Zx⟩,⟨(B 1137),(B 1138),Zx,Zx⟩,(B 1139)⟩,⟨⟨(B 1140),(B 1141),Zx,Zx⟩,⟨(B 1144),(B 1145),Zx,Zx⟩,⟨(B 1146),(B 1147),Zx,Zx⟩,(B 1148)⟩,⟨⟨(R uk (R ui ZiK 36) 42),(R Zgt ux 81),Zx,Zx⟩,⟨ZgQ,ZvQ,Zx,Zx⟩,⟨(R uF ZpW 121),(R ZiG uI 128),Zx,Zx⟩,(R Zlr uB 100)⟩,⟨⟨(R (R Zck ub 5) ud 15),ZvP,Zx,Zx⟩,⟨Zlj,(R uC Zko 101),Zx,Zx⟩,⟨Zap,ZvF,Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨Zic,Zbb,Zx,Zx⟩,⟨(R (R ZaN uu 69) uw 79),(R ZaT uK 136),Zx,Zx⟩,⟨(R uo ZpL 57),(R ZnA uaa 179),Zx,Zx⟩,ZhL⟩,⟨⟨(R (R (R Zgy ug 28) up 58) uQ 154),ZnM,Zx,Zx⟩,⟨(R uF Zqu 121),(R uC Zkj 101),Zx,Zx⟩,⟨ZhB,(R uk (R uc Zbr 10) 42),Zx,Zx⟩,(R (R Zjv uA 97) uB 100)⟩,⟨⟨ZvJ,(R Zey uz 92),Zx,Zx⟩,⟨ZrD,(R uH (R uF ZqF 121) 127),Zx,Zx⟩,⟨Zro,(R (R uy (R (R ZeJ uu 69) ux 81) 85) uE 117),Zx,Zx⟩,(R uk (R uc Zbo 10) 42)⟩,⟨⟨(R (R (R ZbZ ug 28) ul 44) uL 140),(R uF Zqh 121),Zx,Zx⟩,⟨Ztz,(R (R ZgB uv 74) uz 92),Zx,Zx⟩,⟨Zup,(R ua ZE 1),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R uC ZkC 101),Zet,Zx,Zx⟩,⟨ZuF,ZbB,Zx,Zx⟩,⟨ZP,ZaE,Zx,Zx⟩,(R uo Zqz 57)⟩,⟨⟨Zcr,ZdW,Zx,Zx⟩,⟨(R uC ZkD 101),Zld,Zx,Zx⟩,⟨(R ui ZR 36),(R ui ZkU 36),Zx,Zx⟩,Zgh⟩,⟨⟨(R uy Zfc 85),ZrY,Zx,Zx⟩,⟨ZnW,ZfO,Zx,Zx⟩,⟨ZcO,(R ZoC un 53),Zx,Zx⟩,(R uH Zin 127)⟩,⟨⟨Zpm,Zua,Zx,Zx⟩,⟨ZoA,(R (R Zcq uu 69) uw 79),Zx,Zx⟩,⟨ZhS,ZcN,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R uC ZkE 101),(R uo ZpJ 57),Zx,Zx⟩,⟨ZfE,Ztm,Zx,Zx⟩,⟨ZfA,Znp,Zx,Zx⟩,(R uc (R ua Zbd 1) 10)⟩,⟨⟨(R (R (R Znc ux 81) uA 97) uE 117),ZaV,Zx,Zx⟩,⟨(R uc (R ua Zo 1) 10),(R (R Zop uB 100) uG 124),Zx,Zx⟩,⟨Zvu,Zmt,Zx,Zx⟩,(R uk (R ui ZiM 36) 42)⟩,⟨⟨Zvk,(R Zce uv 74),Zx,Zx⟩,⟨(R uC Zkl 101),ZbN,Zx,Zx⟩,⟨ZhD,(R uC ZjZ 101),Zx,Zx⟩,(R Zeb ux 81)⟩,⟨⟨Zpj,Zjq,Zx,Zx⟩,⟨(R (R Zem ug 28) uN 148),(R (R Zen ug 28) uN 148),Zx,Zx⟩,⟨(R (R Zig ud 15) ur 63),(R ut Zr 65),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZdI,Zut,Zx,Zx⟩,⟨(R uC Zkk 101),Zof,Zx,Zx⟩,⟨ZnG,(R ZmS uI 128),Zx,Zx⟩,Zjs⟩,⟨⟨(R uy Zft 85),(R ui ZZ 36),Zx,Zx⟩,⟨(R uH Zrd 127),Zll,Zx,Zx⟩,⟨ZgP,(R ui ZnV 36),Zx,Zx⟩,Zca⟩,⟨⟨(R uk (R uc Zbw 10) 42),(R Zdn ue 17),Zx,Zx⟩,⟨Zvn,ZlN,Zx,Zx⟩,⟨(R uc Zgx 10),(R (R ZlC uA 97) uD 106),Zx,Zx⟩,(R (R ZaM uu 69) uw 79)⟩,⟨⟨ZgF,(R ZcD uv 74),Zx,Zx⟩,⟨Zno,(R uq (R uo Zql 57) 60),Zx,Zx⟩,⟨(R ZqQ uI 128),Zus,Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(R uC ZkG 101),ZdJ,Zx,Zx⟩,⟨(R (R ZuV ud 15) uw 79),(R (R ZiE uz 92) uI 128),Zx,Zx⟩,⟨(R (R Znj up 58) uZ 178),ZhV,Zx,Zx⟩,(R (R (R ui ZjF 36) ul 44) uU 164)⟩,⟨⟨(R ut Zbg 65),(R uF ZlA 121),Zx,Zx⟩,⟨(R uH Zim 127),(R uH Zph 127),Zx,Zx⟩,⟨(R uo Zqx 57),(R uH ZqX 127),Zx,Zx⟩,Zuu⟩,⟨⟨ZcL,Zed,Zx,Zx⟩,⟨Zrf,(R uy ZeX 85),Zx,Zx⟩,⟨Zpa,ZfX,Zx,Zx⟩,Zul⟩,⟨⟨(R uo Zqy 57),(R (R ZgC uv 74) uz 92),Zx,Zx⟩,⟨Zqw,(R (R Zeo ug 28) uN 148),Zx,Zx⟩,⟨Zle,Zho,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R uC Zkm 101),(R ZmU uI 128),Zx,Zx⟩,⟨(R uF Zqd 121),(R uo ZmZ 57),Zx,Zx⟩,⟨(R ZaH uu 69),(R uH Zio 127),Zx,Zx⟩,(R uj Zmc 37)⟩,⟨⟨(R ut Zbi 65),ZuA,Zx,Zx⟩,⟨(R ui Zjc 36),(R uo (R uk Zlv 42) 57),Zx,Zx⟩,⟨(R ui ZX 36),(R (R (R ZlZ uB 100) uD 106) uG 124),Zx,Zx⟩,(R (R (R ui ZjG 36) ul 44) uU 164)⟩,⟨⟨Zou,(R (R ZuT ud 15) uw 79),Zx,Zx⟩,⟨(R ZcB uv 74),(R uf ZeM 21),Zx,Zx⟩,⟨(R Zls uB 100),ZvG,Zx,Zx⟩,ZhH⟩,⟨⟨(R Zpy uI 128),(R uH ZmG 127),Zx,Zx⟩,⟨ZbF,ZaB,Zx,Zx⟩,⟨(R uy Zhj 85),(R ua Zc 1),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R ZnB uaa 179),(R ZoP uE 117),Zx,Zx⟩,⟨(R uk (R uc Zbm 10) 42),(R ZmV uI 128),Zx,Zx⟩,⟨(R uj Zkx 37),ZcM,Zx,Zx⟩,(R (R uH Zra 127) uI 128)⟩,⟨⟨Zps,(R Ziq uw 79),Zx,Zx⟩,⟨(R uy Zhf 85),(R uF ZpX 121),Zx,Zx⟩,⟨ZaZ,Zdv,Zx,Zx⟩,(R uj Zkt 37)⟩,⟨⟨(R Zax uB 100),(R ui ZW 36),Zx,Zx⟩,⟨ZoG,(R (R ZgN ug 28) uR 155),Zx,Zx⟩,⟨(R uf ZeQ 21),Zoz,Zx,Zx⟩,ZdL⟩,⟨⟨(R (R Zuy ud 15) uw 79),Zmz,Zx,Zx⟩,⟨(R uC ZkJ 101),(R ZcQ ud 15),Zx,Zx⟩,⟨(R (R (R (R ZqN um 46) up 58) us 64) uae 190),Zef,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R Zaw uB 100),(R (R (R Zix ug 28) us 64) uT 160),Zx,Zx⟩,⟨Zuq,Zdk,Zx,Zx⟩,⟨(R uo ZpK 57),ZO,Zx,Zx⟩,ZdU⟩,⟨⟨(R ui Zaa 36),ZkL,Zx,Zx⟩,⟨(R uC ZkI 101),ZfC,Zx,Zx⟩,⟨Zdy,Zox,Zx,Zx⟩,(R ua ZC 1)⟩,⟨⟨(R (R Zcp uu 69) uw 79),ZuD,Zx,Zx⟩,⟨ZiX,Zah,Zx,Zx⟩,⟨ZbO,(R uc Zby 10),Zx,Zx⟩,ZdA⟩,⟨⟨Zlf,Zgg,Zx,Zx⟩,⟨Zpg,(R ui Zjd 36),Zx,Zx⟩,⟨ZgW,(R (R Zot uB 100) uG 124),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(R uq ZnT 60),(R (R Zcf uv 74) uz 92),Zx,Zx⟩,⟨(R (R ZuU ud 15) uw 79),Zom,Zx,Zx⟩,⟨(R (R Zcd uv 74) uz 92),Zvc,Zx,Zx⟩,Zny⟩,⟨⟨Zuj,ZnL,Zx,Zx⟩,⟨(R uo Zqm 57),ZsA,Zx,Zx⟩,⟨Zer,ZoM,Zx,Zx⟩,Zvx⟩,⟨⟨ZqP,ZfM,Zx,Zx⟩,⟨(R (R (R ZiA ug 28) us 64) uT 160),Zhy,Zx,Zx⟩,⟨(R uj Zmd 37),(R uq (R ui Zod 36) 60),Zx,Zx⟩,Zbz⟩,⟨⟨Zdw,Zow,Zx,Zx⟩,⟨(R (R ZoV un 53) ur 63),(R uF Zqe 121),Zx,Zx⟩,⟨(R ui Zab 36),(R ui ZkQ 36),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZdG,(R uH (R uF ZqB 121) 127),Zx,Zx⟩,⟨(R uC Zka 101),Ziv,Zx,Zx⟩,⟨(R (R ZuY ud 15) uw 79),Zpw,Zx,Zx⟩,Zuk⟩,⟨⟨(R uy ZeH 85),(R uj ZjX 37),Zx,Zx⟩,⟨ZbM,Zuh,Zx,Zx⟩,⟨(R Zdq ue 17),ZoL,Zx,Zx⟩,Zag⟩,⟨⟨Zhz,(R ZpB uI 128),Zx,Zx⟩,⟨(R uH (R uF Zqq 121) 127),Zui,Zx,Zx⟩,⟨(R uf ZeL 21),(R ut Zg 65),Zx,Zx⟩,(R uj Zkv 37)⟩,⟨⟨(R uq (R ui ZnS 36) 60),(R (R ZlJ ul 44) uW 171),Zx,Zx⟩,⟨ZnR,(R uo Zgk 57),Zx,Zx⟩,⟨Zmm,Zaz,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZsB,Zdb,Zx,Zx⟩,⟨(R Zpi uE 117),(R uF ZpU 121),Zx,Zx⟩,⟨(R ui ZnZ 36),(R uy Zfq 85),Zx,Zx⟩,(R uf ZeC 21)⟩,⟨⟨ZvN,(R uC Zkq 101),Zx,Zx⟩,⟨ZoU,ZvS,Zx,Zx⟩,⟨(R ZnC uaa 179),ZtZ,Zx,Zx⟩,Zdz⟩,⟨⟨ZdZ,ZrF,Zx,Zx⟩,⟨ZoK,Zvb,Zx,Zx⟩,⟨Zlp,Zdc,Zx,Zx⟩,Zum⟩,⟨⟨ZaY,Zgc,Zx,Zx⟩,⟨Zir,(R (R (R (R ZqL um 46) up 58) us 64) uae 190),Zx,Zx⟩,⟨ZoH,(R uC Zkp 101),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZbX,ZmL,Zx,Zx⟩,⟨(R uj Zkf 37),(R uq ZnY 60),Zx,Zx⟩,⟨ZoI,ZlU,Zx,Zx⟩,(R ui ZiL 36)⟩,⟨⟨Zuv,Zht,Zx,Zx⟩,⟨(R uF ZpZ 121),ZdR,Zx,Zx⟩,⟨Zpk,Zhx,Zx,Zx⟩,(R Zec ux 81)⟩,⟨⟨(R uH Zip 127),ZaC,Zx,Zx⟩,⟨Zlk,(R (R (R (R ut Zi 65) uu 69) ux 81) uA 97),Zx,Zx⟩,⟨(R uk ZiO 42),Zvh,Zx,Zx⟩,Zks⟩,⟨⟨Zfe,(R (R Zpq us 64) uab 184),Zx,Zx⟩,⟨(R (R Znl up 58) uZ 178),(R uH ZmI 127),Zx,Zx⟩,(R uF ZpQ 121),Zx⟩⟩⟩⟩,⟨⟨⟨⟨⟨ZlQ,(R ui ZkO 36),Zx,Zx⟩,⟨(R uc ZbY 10),(R (R Zpr us 64) uab 184),Zx,Zx⟩,⟨(R ui Zja 36),(R ZdB ux 81),Zx,Zx⟩,ZlG⟩,⟨⟨ZfZ,ZhU,Zx,Zx⟩,⟨(R (R ZoW un 53) ur 63),(R ut Zh 65),Zx,Zx⟩,⟨ZvA,Zmq,Zx,Zx⟩,Zur⟩,⟨⟨(R Znz uaa 179),ZcI,Zx,Zx⟩,⟨Zoj,(R (R ZmA ud 15) ur 63),Zx,Zx⟩,⟨(R (R Zmf um 46) uX 173),(R uf Zfi 21),Zx,Zx⟩,ZuE⟩,⟨⟨(R uj ZjV 37),(R ZcP ud 15),Zx,Zx⟩,⟨(R (R ZaO uu 69) uw 79),(R uy ZeG 85),Zx,Zx⟩,⟨(R (R ZaJ ub 5) ud 15),ZlM,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R uj Zkg 37),(R (R Zci uv 74) uz 92),Zx,Zx⟩,⟨ZfI,(R ut ZI 65),Zx,Zx⟩,⟨ZqH,(R uF Zqg 121),Zx,Zx⟩,(R uy Zfv 85)⟩,⟨⟨(R (R ZuL ud 15) uw 79),(R uj ZjW 37),Zx,Zx⟩,⟨(R (R ZuN ud 15) uw 79),Zns,Zx,Zx⟩,⟨ZhG,Zvw,Zx,Zx⟩,Zmb⟩,⟨⟨(R uF Zqc 121),(R uo Zqn 57),Zx,Zx⟩,⟨(R uy ZeW 85),Ztx,Zx,Zx⟩,⟨(R uH (R uF ZqE 121) 127),ZfQ,Zx,Zx⟩,(R uc (R ua Zbc 1) 10)⟩,⟨⟨(R ZcT ud 15),(R uk (R uc Zbp 10) 42),Zx,Zx⟩,⟨(R ZbT uw 79),Zgd,Zx,Zx⟩,⟨ZbK,(R uj Zku 37),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZiC,Zvr,Zx,Zx⟩,⟨Zov,(R ua ZD 1),Zx,Zx⟩,⟨ZuG,ZqU,Zx,Zx⟩,(R uH Zpc 127)⟩,⟨⟨ZdY,ZnH,Zx,Zx⟩,⟨Zhr,(R ui ZjD 36),Zx,Zx⟩,⟨(R (R (R (R ZmQ ul 44) um 46) us 64) uY 176),(R uj Zke 37),Zx,Zx⟩,ZoJ⟩,⟨⟨Zcn,ZmY,Zx,Zx⟩,⟨ZbP,Zee,Zx,Zx⟩,⟨(R uy Zhl 85),ZrP,Zx,Zx⟩,Znf⟩,⟨⟨(R uf Zff 21),ZrK,Zx,Zx⟩,⟨ZfW,(R uy Zfa 85),Zx,Zx⟩,⟨(R uF Zlz 121),Zug,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R uo (R uk Zlu 42) 57),(R uf ZeN 21),Zx,Zx⟩,⟨(R ut ZN 65),ZgI,Zx,Zx⟩,⟨(R (R ZlH ul 44) uW 171),Zue,Zx,Zx⟩,(R uq (R ui Zoa 36) 60)⟩,⟨⟨ZfL,(R uq (R uo Zqj 57) 60),Zx,Zx⟩,⟨Ziu,(R Zhe uS 157),Zx,Zx⟩,⟨(R (R (R ZmP ul 44) us 64) uY 176),Zvt,Zx,Zx⟩,ZdX⟩,⟨⟨ZrH,(R ZqS uI 128),Zx,Zx⟩,⟨ZbU,ZsD,Zx,Zx⟩,⟨Zx,Zvy,Zx,Zx⟩,Zkd⟩,⟨⟨(R uf Zfm 21),(R (R ZiH uz 92) uI 128),Zx,Zx⟩,⟨ZcU,(R uH Zpe 127),Zx,Zx⟩,⟨Zij,ZiJ,Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(R (R uH ZqZ 127) uI 128),(R (R (R uo ZpO 57) up 58) uac 185),Zx,Zx⟩,⟨(R uy Zfp 85),ZvD,Zx,Zx⟩,⟨ZvC,(R uf ZgZ 21),Zx,Zx⟩,(R ui ZiZ 36)⟩,⟨⟨ZmC,(R uy Zhk 85),Zx,Zx⟩,⟨(R ut Zv 65),ZcY,Zx,Zx⟩,⟨Zpu,ZvR,Zx,Zx⟩,(R uF ZpS 121)⟩,⟨⟨ZhN,(R uq (R uo Zqk 57) 60),Zx,Zx⟩,⟨(R uy Zfx 85),(R uF Znb 121),Zx,Zx⟩,⟨Zaj,ZfB,Zx,Zx⟩,ZvK⟩,⟨⟨ZhR,(R (R Zco uu 69) uw 79),Zx,Zx⟩,⟨(R uk (R ui ZiN 36) 42),(R uy Zfy 85),Zx,Zx⟩,⟨(R ui ZT 36),(R uF Zqb 121),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZfY,ZnE,Zx,Zx⟩,⟨ZcK,(R uC ZkK 101),Zx,Zx⟩,⟨(R uq Zob 60),ZcW,Zx,Zx⟩,(R (R (R ZqK up 58) us 64) uae 190)⟩,⟨⟨Zdh,(R ut Zu 65),Zx,Zx⟩,⟨ZbD,(R uc Zgw 10),Zx,Zx⟩,⟨(R ut ZM 65),Zvz,Zx,Zx⟩,(R ui ZkT 36)⟩,⟨⟨(R uH ZmH 127),(R (R (R ZqM um 46) up 58) uae 190),Zx,Zx⟩,⟨(R ZoR uE 117),(R Zeu uz 92),Zx,Zx⟩,⟨(R ui Zjy 36),ZdS,Zx,Zx⟩,(R uC ZkB 101)⟩,⟨⟨(R uF Zqt 121),ZfG,Zx,Zx⟩,⟨(R uf Zfg 21),Zej,Zx,Zx⟩,⟨Zuz,(R uH (R uF Zqp 121) 127),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R uF ZpP 121),ZcV,Zx,Zx⟩,⟨Zas,(R (R ZuM ud 15) uw 79),Zx,Zx⟩,⟨Zvv,(R uC Zkb 101),Zx,Zx⟩,Zid⟩,⟨⟨ZdE,(R uF Zgn 121),Zx,Zx⟩,⟨Zhq,ZcC,Zx,Zx⟩,⟨ZbQ,ZmE,Zx,Zx⟩,(R Zpx uI 128)⟩,⟨⟨ZfH,ZfK,Zx,Zx⟩,⟨ZhJ,ZdM,Zx,Zx⟩,⟨Zsw,Zmx,Zx,Zx⟩,(R ZbR uw 79)⟩,⟨⟨(R Zlq uB 100),(R Zch uz 92),Zx,Zx⟩,⟨ZhX,(R ui Zjz 36),Zx,Zx⟩,⟨(R Zpp uab 184),(R Zcz uv 74),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZbE,(R ui Zoc 36),Zx,Zx⟩,⟨ZbL,(R uH ZmD 127),Zx,Zx⟩,⟨Zgu,Zsy,Zx,Zx⟩,ZrL⟩,⟨⟨(R ua Zd 1),(R (R ZoX un 53) ur 63),Zx,Zx⟩,⟨(R uj Zkw 37),(R ui Zjb 36),Zx,Zx⟩,⟨ZiU,(R ZgS uz 92),Zx,Zx⟩,Zoy⟩,⟨⟨ZsG,(R uq (R ui ZnX 36) 60),Zx,Zx⟩,⟨Zpt,(R uH ZmF 127),Zx,Zx⟩,⟨Zcj,ZcH,Zx,Zx⟩,Zcy⟩,⟨⟨ZhQ,(R uF ZqD 121),Zx,Zx⟩,⟨ZrI,Zms,Zx,Zx⟩,⟨ZvL,ZaP,Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨(R ZdO ue 17),(R ut ZG 65),Zx,Zx⟩,⟨Zdt,(R ui ZkN 36),Zx,Zx⟩,⟨Znd,ZcG,Zx,Zx⟩,Zvp⟩,⟨⟨(R uy ZeZ 85),(R uk (R uc Zbt 10) 42),Zx,Zx⟩,⟨Znr,(R uF Zqa 121),Zx,Zx⟩,⟨(R ui ZjA 36),(R uy Zhh 85),Zx,Zx⟩,(R ZbJ ud 15)⟩,⟨⟨(R uf ZeT 21),(R uf Zfh 21),Zx,Zx⟩,⟨ZhC,(R (R Zub ud 15) uw 79),Zx,Zx⟩,⟨Zit,(R uF Zqs 121),Zx,Zx⟩,(R uc ZbV 10)⟩,⟨⟨(R (R (R (R (R uk ZlE 42) ul 44) um 46) up 58) uV 170),(R uF ZpV 121),Zx,Zx⟩,⟨(R uH (R uF Zqr 121) 127),ZiB,Zx,Zx⟩,⟨(R uo Zgi 57),Zfz,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZeK,Zmo,Zx,Zx⟩,⟨ZsS,(R ZoQ uE 117),Zx,Zx⟩,⟨(R uy Zfw 85),Zvd,Zx,Zx⟩,ZnP⟩,⟨⟨(R uf ZeP 21),Zam,Zx,Zx⟩,⟨ZlS,(R ZgU uz 92),Zx,Zx⟩,⟨ZlF,Zcb,Zx,Zx⟩,Zvs⟩,⟨⟨(R (R Zep ug 28) uN 148),(R uH Zpf 127),Zx,Zx⟩,⟨ZnK,Zpv,Zx,Zx⟩,⟨(R ZcE uv 74),(R uj Zkz 37),Zx,Zx⟩,Zfd⟩,⟨⟨Zmy,(R (R Zun ud 15) uw 79),Zx,Zx⟩,⟨(R uH ZoY 127),(R uo ZpI 57),Zx,Zx⟩,⟨Zvo,(R uF ZpT 121),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZhO,Zvq,Zx,Zx⟩,⟨(R ZaF uu 69),(R uF Zqi 121),Zx,Zx⟩,⟨(R ui ZnO 36),ZaW,Zx,Zx⟩,(R Zfo uP 151)⟩,⟨⟨ZaK,Zvl,Zx,Zx⟩,⟨ZmK,ZtA,Zx,Zx⟩,⟨Zuw,ZvH,Zx,Zx⟩,ZoF⟩,⟨⟨(R (R ZuZ ud 15) uw 79),ZuH,Zx,Zx⟩,⟨(R uC ZkF 101),(R (R Zjt uA 97) uB 100),Zx,Zx⟩,⟨(R (R Zju uA 97) uB 100),(R uy Zhi 85),Zx,Zx⟩,(R (R Zor uB 100) uG 124)⟩,⟨⟨(R (R (R Ziy ug 28) us 64) uT 160),ZaA,Zx,Zx⟩,⟨Zoh,(R ZgD uv 74),Zx,Zx⟩,⟨ZkZ,(R uH Zpb 127),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨Zrp,(R (R ZuS ud 15) uw 79),Zx,Zx⟩,⟨(R (R ZgM ug 28) uR 155),(R uy Zfs 85),Zx,Zx⟩,⟨(R ui ZjB 36),(R (R Zcg uv 74) uz 92),Zx,Zx⟩,ZtB⟩,⟨⟨(R ZiD uz 92),(R (R (R ZiV uA 97) uB 100) uD 106),Zx,Zx⟩,⟨Zga,(R uo ZpN 57),Zx,Zx⟩,⟨(R uc (R ua Zbe 1) 10),ZsO,Zx,Zx⟩,Zvf⟩,⟨⟨ZgG,(R (R uC (R (R Zkc uu 69) uA 97) 101) uE 117),Zx,Zx⟩,⟨ZcF,(R (R (R Ziz ug 28) us 64) uT 160),Zx,Zx⟩,⟨Zru,(R (R ZgL ug 28) uR 155),Zx,Zx⟩,(R uy Zhg 85)⟩,⟨⟨ZcJ,ZrV,Zx,Zx⟩,⟨Zth,ZdF,Zx,Zx⟩,⟨ZsE,(R (R Zos uB 100) uG 124),Zx,Zx⟩,Zx⟩⟩⟩,⟨⟨⟨⟨ZkM,(R uk (R uc Zbs 10) 42),Zx,Zx⟩,⟨ZvI,Zhn,Zx,Zx⟩,⟨(R ZcS ud 15),Zda,Zx,Zx⟩,(R uc (R ua Zk 1) 10)⟩,⟨⟨Zdl,Zib,Zx,Zx⟩,⟨(R (R (R (R ZqJ um 46) up 58) us 64) uae 190),ZdV,Zx,Zx⟩,⟨(R (R Znm up 58) uZ 178),(R (R (R (R ZmM ul 44) um 46) us 64) uY 176),Zx,Zx⟩,(R ui ZiY 36)⟩,⟨⟨ZnI,Zdg,Zx,Zx⟩,⟨(R uf Zfk 21),Zhu,Zx,Zx⟩,⟨(R uf ZgX 21),(R ui ZU 36),Zx,Zx⟩,ZoT⟩,⟨⟨(R ua ZA 1),(R ZmW uI 128),Zx,Zx⟩,⟨ZuC,(R Zmw uD 106),Zx,Zx⟩,⟨Zmn,(R (R (R Zma uB 100) uD 106) uG 124),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZlP,ZaL,Zx,Zx⟩,⟨ZoN,(R (R ZiI uz 92) uI 128),Zx,Zx⟩,⟨Zrv,ZoO,Zx,Zx⟩,(R (R Zpo us 64) uab 184)⟩,⟨⟨(R uk (R uc Zbv 10) 42),Znu,Zx,Zx⟩,⟨ZgJ,Zis,Zx,Zx⟩,⟨(R uF ZqC 121),ZrM,Zx,Zx⟩,Zmr⟩,⟨⟨(R Zjj uh 33),ZuI,Zx,Zx⟩,⟨(R Zdo ue 17),(R uC ZkH 101),Zx,Zx⟩,⟨(R (R uH ZqY 127) uI 128),ZbG,Zx,Zx⟩,ZdK⟩,⟨⟨(R Zdd uw 79),(R (R ZiF uz 92) uI 128),Zx,Zx⟩,⟨Zhv,(R ZpC uI 128),Zx,Zx⟩,⟨ZhP,ZfN,Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨(R (R ZuK ud 15) uw 79),(R uf ZeR 21),Zx,Zx⟩,⟨Zba,Zvg,Zx,Zx⟩,⟨(R ZqR uI 128),ZtF,Zx,Zx⟩,(R (R (R ui ZjE 36) ul 44) uU 164)⟩,⟨⟨Zux,Zcc,Zx,Zx⟩,⟨ZfT,ZhK,Zx,Zx⟩,⟨(R (R Zcx um 46) uM 142),(R uf ZeO 21),Zx,Zx⟩,ZuB⟩,⟨⟨Zty,ZhA,Zx,Zx⟩,⟨(R ua Zl 1),ZrT,Zx,Zx⟩,⟨(R uF ZpR 121),Zj,Zx,Zx⟩,(R uC Zki 101)⟩,⟨⟨ZoS,(R (R (R ui ZjH 36) ul 44) uU 164),Zx,Zx⟩,⟨ZcZ,ZvB,Zx,Zx⟩,⟨(R uF Zgq 121),(R uF ZpY 121),Zx,Zx⟩,Zx⟩⟩,⟨⟨⟨ZvO,(R (R Zpn us 64) uab 184),Zx,Zx⟩,⟨ZhI,ZsZ,Zx,Zx⟩,⟨(R ZpA uI 128),Zjr,Zx,Zx⟩,(R uq ZnQ 60)⟩,⟨⟨ZvE,(R uy Zfb 85),Zx,Zx⟩,⟨(R ui ZjC 36),ZaD,Zx,Zx⟩,⟨(R (R (R (R ZmO ul 44) um 46) us 64) uY 176),(R ui ZkS 36),Zx,Zx⟩,(R ut Zf 65)⟩,⟨⟨(R ua Zy 1),(R uc ZbW 10),Zx,Zx⟩,⟨Zmp,(R (R (R ZlX uB 100) uD 106) uG 124),Zx,Zx⟩,⟨(R uC Zkn 101),(R ut Zs 65),Zx,Zx⟩,(R uk (R uc Zbx 10) 42)⟩,⟨⟨(R uf ZeD 21),Zac,Zx,Zx⟩,⟨(R ut ZJ 65),(R Zez uz 92),Zx,Zx⟩,Zew,Zx⟩⟩⟩⟩⟩,Zx,Zx,Zx⟩
    exact refute (finish_target 7 217 (init4 good) pPos okPos)
  · have ui := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
    have uB := (R (R (R ZuQ ud 15) ui 36) uw 79)
    have uJ := (R Zrn uaf 205)
    have uO := (R Zsh uah 207)
    have good : Claims4 f sNeg := ⟨⟨⟨⟨⟨⟨⟨(B 0),(B 1),Zx,Zx⟩,⟨(B 2),(B 3),Zx,Zx⟩,⟨(B 4),(B 5),Zx,Zx⟩,⟨(B 6),(B 7),Zx,Zx⟩⟩,⟨⟨(B 8),(B 9),Zx,Zx⟩,⟨(B 10),(B 11),Zx,Zx⟩,⟨(B 13),(B 14),Zx,Zx⟩,⟨(B 15),(B 16),Zx,Zx⟩⟩,⟨⟨(B 17),(B 20),Zx,Zx⟩,⟨(B 21),(B 24),Zx,Zx⟩,⟨(B 25),(B 27),Zx,Zx⟩,⟨(B 28),(B 29),Zx,Zx⟩⟩,⟨⟨(B 30),(B 32),Zx,Zx⟩,⟨(B 33),(B 34),Zx,Zx⟩,(B 36),Zx⟩⟩,⟨⟨⟨(B 37),(B 39),Zx,Zx⟩,⟨(B 41),(B 42),Zx,Zx⟩,⟨(B 43),(B 44),Zx,Zx⟩,⟨(B 45),(B 46),Zx,Zx⟩⟩,⟨⟨(B 47),(B 48),Zx,Zx⟩,⟨(B 49),(B 50),Zx,Zx⟩,⟨(B 51),(B 52),Zx,Zx⟩,⟨(B 54),(B 55),Zx,Zx⟩⟩,⟨⟨(B 56),(B 57),Zx,Zx⟩,⟨(B 59),(B 60),Zx,Zx⟩,⟨(B 61),(B 62),Zx,Zx⟩,⟨(B 63),(B 64),Zx,Zx⟩⟩,⟨⟨(B 65),(B 66),Zx,Zx⟩,⟨(B 67),(B 68),Zx,Zx⟩,(B 70),Zx⟩⟩,⟨⟨⟨(B 72),(B 73),Zx,Zx⟩,⟨(B 75),(B 76),Zx,Zx⟩,⟨(B 77),(B 80),Zx,Zx⟩,⟨(B 81),(B 82),Zx,Zx⟩⟩,⟨⟨(B 83),(B 84),Zx,Zx⟩,⟨(B 85),(B 86),Zx,Zx⟩,⟨(B 88),(B 89),Zx,Zx⟩,⟨(B 90),(B 91),Zx,Zx⟩⟩,⟨⟨(B 93),(B 94),Zx,Zx⟩,⟨(B 95),(B 96),Zx,Zx⟩,⟨(B 98),(B 99),Zx,Zx⟩,⟨(B 100),(B 101),Zx,Zx⟩⟩,⟨⟨(B 102),(B 103),Zx,Zx⟩,⟨(B 104),(B 105),Zx,Zx⟩,(B 107),Zx⟩⟩,⟨⟨⟨(B 109),(B 110),Zx,Zx⟩,⟨(B 111),(B 112),Zx,Zx⟩,⟨(B 113),(B 114),Zx,Zx⟩,(B 117)⟩,⟨⟨(B 118),(B 119),Zx,Zx⟩,⟨(B 121),(B 122),Zx,Zx⟩,⟨(B 123),(B 124),Zx,Zx⟩,(B 125)⟩,⟨⟨(B 126),(B 128),Zx,Zx⟩,⟨(B 129),(B 130),Zx,Zx⟩,⟨(B 131),(B 132),Zx,Zx⟩,(B 133)⟩,⟨⟨(B 134),(B 135),Zx,Zx⟩,⟨(B 136),(B 137),Zx,Zx⟩,⟨(B 138),(B 139),Zx,Zx⟩,(B 141)⟩⟩⟩,⟨⟨⟨⟨(B 142),(B 144),Zx,Zx⟩,⟨(B 145),(B 146),Zx,Zx⟩,⟨(B 147),(B 148),Zx,Zx⟩,⟨(B 149),(B 150),Zx,Zx⟩⟩,⟨⟨(B 151),(B 152),Zx,Zx⟩,⟨(B 153),(B 154),Zx,Zx⟩,⟨(B 155),(B 156),Zx,Zx⟩,⟨(B 157),(B 158),Zx,Zx⟩⟩,⟨⟨(B 159),(B 160),Zx,Zx⟩,⟨(B 161),(B 162),Zx,Zx⟩,⟨(B 163),(B 164),Zx,Zx⟩,⟨(B 165),(B 166),Zx,Zx⟩⟩,⟨⟨(B 167),(B 168),Zx,Zx⟩,⟨(B 169),(B 170),Zx,Zx⟩,(B 172),Zx⟩⟩,⟨⟨⟨(B 173),(B 175),Zx,Zx⟩,⟨(B 176),(B 177),Zx,Zx⟩,⟨(B 178),(B 179),Zx,Zx⟩,⟨(B 180),(B 181),Zx,Zx⟩⟩,⟨⟨(B 182),(B 184),Zx,Zx⟩,⟨(B 185),(B 186),Zx,Zx⟩,⟨(B 187),(B 188),Zx,Zx⟩,⟨(B 189),(B 190),Zx,Zx⟩⟩,⟨⟨(B 191),(B 192),Zx,Zx⟩,⟨(B 193),(B 194),Zx,Zx⟩,⟨(B 197),(B 198),Zx,Zx⟩,⟨(B 199),(B 200),Zx,Zx⟩⟩,⟨⟨(B 201),(B 203),Zx,Zx⟩,⟨(B 204),(B 205),Zx,Zx⟩,(B 206),Zx⟩⟩,⟨⟨⟨(B 207),(B 209),Zx,Zx⟩,⟨(B 210),(B 211),Zx,Zx⟩,⟨(B 212),(B 213),Zx,Zx⟩,⟨(B 214),(B 215),Zx,Zx⟩⟩,⟨⟨(B 216),(B 218),Zx,Zx⟩,⟨(B 219),(B 220),Zx,Zx⟩,⟨(B 221),(B 222),Zx,Zx⟩,⟨(B 223),(B 224),Zx,Zx⟩⟩,⟨⟨(B 226),(B 227),Zx,Zx⟩,⟨(B 228),(B 229),Zx,Zx⟩,⟨(B 231),(B 232),Zx,Zx⟩,⟨(B 233),(B 234),Zx,Zx⟩⟩,⟨⟨(B 235),(B 237),Zx,Zx⟩,⟨(B 238),(B 239),Zx,Zx⟩,(B 240),Zx⟩⟩,⟨⟨⟨(B 242),(B 243),Zx,Zx⟩,⟨(B 244),(B 245),Zx,Zx⟩,⟨(B 247),(B 248),Zx,Zx⟩,(B 249)⟩,⟨⟨(B 250),(B 252),Zx,Zx⟩,⟨(B 253),(B 254),Zx,Zx⟩,⟨(B 255),(B 256),Zx,Zx⟩,(B 257)⟩,⟨⟨(B 258),(B 259),Zx,Zx⟩,⟨(B 260),(B 261),Zx,Zx⟩,⟨(B 262),(B 263),Zx,Zx⟩,(B 264)⟩,⟨⟨(B 265),(B 266),Zx,Zx⟩,⟨(B 267),(B 268),Zx,Zx⟩,⟨(B 269),(B 270),Zx,Zx⟩,(B 272)⟩⟩⟩,⟨⟨⟨⟨(B 273),(B 274),Zx,Zx⟩,⟨(B 275),(B 276),Zx,Zx⟩,⟨(B 277),(B 278),Zx,Zx⟩,⟨(B 279),(B 280),Zx,Zx⟩⟩,⟨⟨(B 281),(B 282),Zx,Zx⟩,⟨(B 283),(B 284),Zx,Zx⟩,⟨(B 285),(B 286),Zx,Zx⟩,⟨(B 287),(B 288),Zx,Zx⟩⟩,⟨⟨(B 289),(B 290),Zx,Zx⟩,⟨(B 291),(B 292),Zx,Zx⟩,⟨(B 293),(B 296),Zx,Zx⟩,⟨(B 297),(B 298),Zx,Zx⟩⟩,⟨⟨(B 300),(B 302),Zx,Zx⟩,⟨(B 303),(B 305),Zx,Zx⟩,(B 306),Zx⟩⟩,⟨⟨⟨(B 307),(B 308),Zx,Zx⟩,⟨(B 309),(B 310),Zx,Zx⟩,⟨(B 311),(B 312),Zx,Zx⟩,⟨(B 313),(B 314),Zx,Zx⟩⟩,⟨⟨(B 315),(B 316),Zx,Zx⟩,⟨(B 318),(B 319),Zx,Zx⟩,⟨(B 320),(B 322),Zx,Zx⟩,⟨(B 324),(B 327),Zx,Zx⟩⟩,⟨⟨(B 328),(B 329),Zx,Zx⟩,⟨(B 331),(B 332),Zx,Zx⟩,⟨(B 333),(B 334),Zx,Zx⟩,⟨(B 336),(B 337),Zx,Zx⟩⟩,⟨⟨(B 338),(B 339),Zx,Zx⟩,⟨(B 340),(B 341),Zx,Zx⟩,(B 342),Zx⟩⟩,⟨⟨⟨(B 343),(B 344),Zx,Zx⟩,⟨(B 345),(B 346),Zx,Zx⟩,⟨(B 347),(B 348),Zx,Zx⟩,⟨(B 349),(B 350),Zx,Zx⟩⟩,⟨⟨(B 351),(B 352),Zx,Zx⟩,⟨(B 353),(B 354),Zx,Zx⟩,⟨(B 355),(B 356),Zx,Zx⟩,⟨(B 357),(B 358),Zx,Zx⟩⟩,⟨⟨(B 359),(B 360),Zx,Zx⟩,⟨(B 361),(B 362),Zx,Zx⟩,⟨(B 363),(B 364),Zx,Zx⟩,⟨(B 365),(B 366),Zx,Zx⟩⟩,⟨⟨(B 368),(B 369),Zx,Zx⟩,⟨(B 370),(B 373),Zx,Zx⟩,(B 374),Zx⟩⟩,⟨⟨⟨(B 375),(B 377),Zx,Zx⟩,⟨(B 378),(B 379),Zx,Zx⟩,⟨(B 380),(B 381),Zx,Zx⟩,(B 382)⟩,⟨⟨(B 383),(B 384),Zx,Zx⟩,⟨(B 386),(B 387),Zx,Zx⟩,⟨(B 388),(B 389),Zx,Zx⟩,(B 391)⟩,⟨⟨(B 392),(B 393),Zx,Zx⟩,⟨(B 394),(B 395),Zx,Zx⟩,⟨(B 396),(B 397),Zx,Zx⟩,(B 400)⟩,⟨⟨(B 401),(B 404),Zx,Zx⟩,⟨(B 406),(B 408),Zx,Zx⟩,⟨(B 409),(B 410),Zx,Zx⟩,(B 412)⟩⟩⟩,⟨⟨⟨⟨(B 413),(B 414),Zx,Zx⟩,⟨(B 415),(B 416),Zx,Zx⟩,⟨(B 417),(B 418),Zx,Zx⟩,⟨(B 419),(B 420),Zx,Zx⟩⟩,⟨⟨(B 422),(B 423),Zx,Zx⟩,⟨(B 424),(B 425),Zx,Zx⟩,⟨(B 428),(B 429),Zx,Zx⟩,⟨(B 430),(B 431),Zx,Zx⟩⟩,⟨⟨(B 432),(B 433),Zx,Zx⟩,⟨(B 434),(B 436),Zx,Zx⟩,⟨(B 438),(B 439),Zx,Zx⟩,⟨(B 440),(B 441),Zx,Zx⟩⟩,⟨⟨(B 442),(B 443),Zx,Zx⟩,⟨(B 444),(B 445),Zx,Zx⟩,(B 446),Zx⟩⟩,⟨⟨⟨(B 447),(B 448),Zx,Zx⟩,⟨(B 449),(B 450),Zx,Zx⟩,⟨(B 451),(B 452),Zx,Zx⟩,⟨(B 453),(B 455),Zx,Zx⟩⟩,⟨⟨(B 457),(B 458),Zx,Zx⟩,⟨(B 459),(B 460),Zx,Zx⟩,⟨(B 461),(B 462),Zx,Zx⟩,⟨(B 464),(B 465),Zx,Zx⟩⟩,⟨⟨(B 466),(B 467),Zx,Zx⟩,⟨(B 468),(B 469),Zx,Zx⟩,⟨(B 470),(B 471),Zx,Zx⟩,⟨(B 472),(B 473),Zx,Zx⟩⟩,⟨⟨(B 474),(B 475),Zx,Zx⟩,⟨(B 476),(B 478),Zx,Zx⟩,(B 479),Zx⟩⟩,⟨⟨⟨(B 480),(B 481),Zx,Zx⟩,⟨(B 482),(B 483),Zx,Zx⟩,⟨(B 484),(B 485),Zx,Zx⟩,⟨(B 486),(B 487),Zx,Zx⟩⟩,⟨⟨(B 488),(B 489),Zx,Zx⟩,⟨(B 490),(B 491),Zx,Zx⟩,⟨(B 492),(B 493),Zx,Zx⟩,⟨(B 495),(B 496),Zx,Zx⟩⟩,⟨⟨(B 497),(B 498),Zx,Zx⟩,⟨(B 499),(B 500),Zx,Zx⟩,⟨(B 501),(B 502),Zx,Zx⟩,⟨(B 503),(B 504),Zx,Zx⟩⟩,⟨⟨(B 505),(B 506),Zx,Zx⟩,⟨(B 507),(B 508),Zx,Zx⟩,(B 511),Zx⟩⟩,⟨⟨⟨(B 512),(B 513),Zx,Zx⟩,⟨(B 514),(B 515),Zx,Zx⟩,⟨(B 516),(B 517),Zx,Zx⟩,(B 518)⟩,⟨⟨(B 519),(B 520),Zx,Zx⟩,⟨(B 521),(B 524),Zx,Zx⟩,⟨(B 525),(B 526),Zx,Zx⟩,(B 528)⟩,⟨⟨(B 529),(B 530),Zx,Zx⟩,⟨(B 531),(B 532),Zx,Zx⟩,⟨(B 533),(B 535),Zx,Zx⟩,(B 536)⟩,⟨⟨(B 537),(B 538),Zx,Zx⟩,⟨(B 539),(B 540),Zx,Zx⟩,⟨(B 541),(B 542),Zx,Zx⟩,Zx⟩⟩⟩⟩,⟨⟨⟨⟨⟨(B 543),(B 544),Zx,Zx⟩,⟨(B 545),(B 546),Zx,Zx⟩,⟨(B 547),(B 548),Zx,Zx⟩,⟨(B 549),(B 550),Zx,Zx⟩⟩,⟨⟨(B 551),(B 553),Zx,Zx⟩,⟨(B 555),(B 556),Zx,Zx⟩,⟨(B 557),(B 558),Zx,Zx⟩,⟨(B 559),(B 560),Zx,Zx⟩⟩,⟨⟨(B 562),(B 563),Zx,Zx⟩,⟨(B 565),(B 566),Zx,Zx⟩,⟨(B 567),(B 568),Zx,Zx⟩,⟨(B 570),(B 571),Zx,Zx⟩⟩,⟨⟨(B 572),(B 573),Zx,Zx⟩,⟨(B 574),(B 576),Zx,Zx⟩,(B 577),Zx⟩⟩,⟨⟨⟨(B 578),(B 579),Zx,Zx⟩,⟨(B 580),(B 582),Zx,Zx⟩,⟨(B 583),(B 584),Zx,Zx⟩,⟨(B 585),(B 586),Zx,Zx⟩⟩,⟨⟨(B 587),(B 588),Zx,Zx⟩,⟨(B 589),(B 591),Zx,Zx⟩,⟨(B 592),(B 593),Zx,Zx⟩,⟨(B 594),(B 595),Zx,Zx⟩⟩,⟨⟨(B 596),(B 597),Zx,Zx⟩,⟨(B 598),(B 599),Zx,Zx⟩,⟨(B 601),(B 602),Zx,Zx⟩,⟨(B 603),(B 604),Zx,Zx⟩⟩,⟨⟨(B 605),(B 606),Zx,Zx⟩,⟨(B 607),(B 608),Zx,Zx⟩,(B 610),Zx⟩⟩,⟨⟨⟨(B 611),(B 612),Zx,Zx⟩,⟨(B 613),(B 614),Zx,Zx⟩,⟨(B 615),(B 617),Zx,Zx⟩,⟨(B 618),(B 619),Zx,Zx⟩⟩,⟨⟨(B 620),(B 621),Zx,Zx⟩,⟨(B 622),(B 623),Zx,Zx⟩,⟨(B 624),(B 625),Zx,Zx⟩,⟨(B 626),(B 627),Zx,Zx⟩⟩,⟨⟨(B 629),(B 631),Zx,Zx⟩,⟨(B 632),(B 633),Zx,Zx⟩,⟨(B 634),(B 636),Zx,Zx⟩,⟨(B 637),(B 638),Zx,Zx⟩⟩,⟨⟨(B 639),(B 640),Zx,Zx⟩,⟨(B 641),(B 644),Zx,Zx⟩,(B 646),Zx⟩⟩,⟨⟨⟨(B 647),(B 648),Zx,Zx⟩,⟨(B 649),(B 650),Zx,Zx⟩,⟨(B 651),(B 652),Zx,Zx⟩,(B 653)⟩,⟨⟨(B 655),(B 658),Zx,Zx⟩,⟨(B 659),(B 661),Zx,Zx⟩,⟨(B 662),(B 663),Zx,Zx⟩,(B 665)⟩,⟨⟨(B 666),(B 667),Zx,Zx⟩,⟨(B 668),(B 669),Zx,Zx⟩,⟨(B 670),(B 671),Zx,Zx⟩,(B 673)⟩,⟨⟨(B 674),(B 675),Zx,Zx⟩,⟨(B 677),(B 678),Zx,Zx⟩,⟨(B 679),(B 680),Zx,Zx⟩,(B 681)⟩⟩⟩,⟨⟨⟨⟨(B 682),(B 684),Zx,Zx⟩,⟨(B 685),(B 686),Zx,Zx⟩,⟨(B 687),(B 688),Zx,Zx⟩,⟨(B 689),(B 690),Zx,Zx⟩⟩,⟨⟨(B 691),(B 692),Zx,Zx⟩,⟨(B 694),(B 695),Zx,Zx⟩,⟨(B 696),(B 697),Zx,Zx⟩,⟨(B 698),(B 699),Zx,Zx⟩⟩,⟨⟨(B 700),(B 701),Zx,Zx⟩,⟨(B 702),(B 703),Zx,Zx⟩,⟨(B 704),(B 705),Zx,Zx⟩,⟨(B 706),(B 707),Zx,Zx⟩⟩,⟨⟨(B 708),(B 709),Zx,Zx⟩,⟨(B 710),(B 711),Zx,Zx⟩,(B 712),Zx⟩⟩,⟨⟨⟨(B 713),(B 714),Zx,Zx⟩,⟨(B 715),(B 716),Zx,Zx⟩,⟨(B 717),(B 718),Zx,Zx⟩,⟨(B 719),(B 720),Zx,Zx⟩⟩,⟨⟨(B 721),(B 722),Zx,Zx⟩,⟨(B 723),(B 724),Zx,Zx⟩,⟨(B 725),(B 727),Zx,Zx⟩,⟨(B 728),(B 729),Zx,Zx⟩⟩,⟨⟨(B 730),(B 731),Zx,Zx⟩,⟨(B 732),(B 733),Zx,Zx⟩,⟨(B 734),(B 735),Zx,Zx⟩,⟨(B 736),(B 737),Zx,Zx⟩⟩,⟨⟨(B 738),(B 739),Zx,Zx⟩,⟨(B 742),(B 743),Zx,Zx⟩,(B 744),Zx⟩⟩,⟨⟨⟨(B 745),(B 746),Zx,Zx⟩,⟨(B 747),(B 748),Zx,Zx⟩,⟨(B 749),(B 750),Zx,Zx⟩,⟨(B 751),(B 752),Zx,Zx⟩⟩,⟨⟨(B 753),(B 754),Zx,Zx⟩,⟨(B 755),(B 756),Zx,Zx⟩,⟨(B 757),(B 760),Zx,Zx⟩,⟨(B 761),(B 763),Zx,Zx⟩⟩,⟨⟨(B 765),(B 766),Zx,Zx⟩,⟨(B 767),(B 769),Zx,Zx⟩,⟨(B 770),(B 771),Zx,Zx⟩,⟨(B 772),(B 773),Zx,Zx⟩⟩,⟨⟨(B 775),(B 776),Zx,Zx⟩,⟨(B 777),(B 778),Zx,Zx⟩,(B 779),Zx⟩⟩,⟨⟨⟨(B 782),(B 783),Zx,Zx⟩,⟨(B 784),(B 785),Zx,Zx⟩,⟨(B 786),(B 787),Zx,Zx⟩,(B 788)⟩,⟨⟨(B 789),(B 790),Zx,Zx⟩,⟨(B 791),(B 792),Zx,Zx⟩,⟨(B 793),(B 795),Zx,Zx⟩,(B 796)⟩,⟨⟨(B 798),(B 799),Zx,Zx⟩,⟨(B 800),(B 801),Zx,Zx⟩,⟨(B 802),(B 803),Zx,Zx⟩,(B 804)⟩,⟨⟨(B 805),(B 807),Zx,Zx⟩,⟨(B 808),(B 809),Zx,Zx⟩,⟨(B 810),(B 812),Zx,Zx⟩,(B 813)⟩⟩⟩,⟨⟨⟨⟨(B 815),(B 816),Zx,Zx⟩,⟨(B 817),(B 818),Zx,Zx⟩,⟨(B 819),(B 820),Zx,Zx⟩,⟨(B 821),(B 822),Zx,Zx⟩⟩,⟨⟨(B 823),(B 824),Zx,Zx⟩,⟨(B 825),(B 827),Zx,Zx⟩,⟨(B 830),(B 831),Zx,Zx⟩,⟨(B 832),(B 833),Zx,Zx⟩⟩,⟨⟨(B 834),(B 835),Zx,Zx⟩,⟨(B 836),(B 837),Zx,Zx⟩,⟨(B 838),(B 839),Zx,Zx⟩,⟨(B 840),(B 842),Zx,Zx⟩⟩,⟨⟨(B 843),(B 844),Zx,Zx⟩,⟨(B 845),(B 847),Zx,Zx⟩,(B 848),Zx⟩⟩,⟨⟨⟨(B 849),(B 850),Zx,Zx⟩,⟨(B 851),(B 853),Zx,Zx⟩,⟨(B 854),(B 855),Zx,Zx⟩,⟨(B 856),(B 857),Zx,Zx⟩⟩,⟨⟨(B 858),(B 859),Zx,Zx⟩,⟨(B 860),(B 861),Zx,Zx⟩,⟨(B 862),(B 864),Zx,Zx⟩,⟨(B 865),(B 866),Zx,Zx⟩⟩,⟨⟨(B 867),(B 868),Zx,Zx⟩,⟨(B 869),(B 870),Zx,Zx⟩,⟨(B 871),(B 873),Zx,Zx⟩,⟨(B 874),(B 875),Zx,Zx⟩⟩,⟨⟨(B 876),(B 877),Zx,Zx⟩,⟨(B 879),(B 880),Zx,Zx⟩,(B 881),Zx⟩⟩,⟨⟨⟨(B 882),(B 883),Zx,Zx⟩,⟨(B 885),(B 886),Zx,Zx⟩,⟨(B 887),(B 888),Zx,Zx⟩,⟨(B 890),(B 891),Zx,Zx⟩⟩,⟨⟨(B 892),(B 893),Zx,Zx⟩,⟨(B 894),(B 895),Zx,Zx⟩,⟨(B 896),(B 897),Zx,Zx⟩,⟨(B 899),(B 900),Zx,Zx⟩⟩,⟨⟨(B 901),(B 902),Zx,Zx⟩,⟨(B 903),(B 905),Zx,Zx⟩,⟨(B 906),(B 907),Zx,Zx⟩,⟨(B 909),(B 910),Zx,Zx⟩⟩,⟨⟨(B 911),(B 912),Zx,Zx⟩,⟨(B 913),(B 914),Zx,Zx⟩,(B 917),Zx⟩⟩,⟨⟨⟨(B 918),(B 919),Zx,Zx⟩,⟨(B 920),(B 921),Zx,Zx⟩,⟨(B 922),(B 923),Zx,Zx⟩,(B 924)⟩,⟨⟨(B 925),(B 928),Zx,Zx⟩,⟨(B 929),(B 930),Zx,Zx⟩,⟨(B 931),(B 932),Zx,Zx⟩,(B 933)⟩,⟨⟨(B 934),(B 935),Zx,Zx⟩,⟨(B 936),(B 937),Zx,Zx⟩,⟨(B 938),(B 939),Zx,Zx⟩,(B 940)⟩,⟨⟨(B 941),(B 942),Zx,Zx⟩,⟨(B 943),(B 944),Zx,Zx⟩,⟨(B 945),(B 946),Zx,Zx⟩,(B 947)⟩⟩⟩,⟨⟨⟨⟨(B 948),(B 949),Zx,Zx⟩,⟨(B 950),(B 951),Zx,Zx⟩,⟨(B 952),(B 953),Zx,Zx⟩,⟨(B 954),(B 955),Zx,Zx⟩⟩,⟨⟨(B 956),(B 960),Zx,Zx⟩,⟨(B 961),(B 962),Zx,Zx⟩,⟨(B 963),(B 964),Zx,Zx⟩,⟨(B 965),(B 966),Zx,Zx⟩⟩,⟨⟨(B 967),(B 968),Zx,Zx⟩,⟨(B 969),(B 970),Zx,Zx⟩,⟨(B 971),(B 972),Zx,Zx⟩,⟨(B 975),(B 977),Zx,Zx⟩⟩,⟨⟨(B 978),(B 979),Zx,Zx⟩,⟨(B 980),(B 981),Zx,Zx⟩,(B 982),Zx⟩⟩,⟨⟨⟨(B 983),(B 986),Zx,Zx⟩,⟨(B 987),(B 988),Zx,Zx⟩,⟨(B 989),(B 990),Zx,Zx⟩,⟨(B 991),(B 992),Zx,Zx⟩⟩,⟨⟨(B 993),(B 994),Zx,Zx⟩,⟨(B 995),(B 996),Zx,Zx⟩,⟨(B 997),(B 998),Zx,Zx⟩,⟨(B 1000),(B 1001),Zx,Zx⟩⟩,⟨⟨(B 1002),(B 1003),Zx,Zx⟩,⟨(B 1005),(B 1006),Zx,Zx⟩,⟨(B 1007),(B 1008),Zx,Zx⟩,⟨(B 1009),(B 1010),Zx,Zx⟩⟩,⟨⟨(B 1011),(B 1012),Zx,Zx⟩,⟨(B 1013),(B 1014),Zx,Zx⟩,(B 1015),Zx⟩⟩,⟨⟨⟨(B 1016),(B 1017),Zx,Zx⟩,⟨(B 1018),(B 1019),Zx,Zx⟩,⟨(B 1020),(B 1021),Zx,Zx⟩,⟨(B 1023),(B 1024),Zx,Zx⟩⟩,⟨⟨(B 1025),(B 1026),Zx,Zx⟩,⟨(B 1027),(B 1028),Zx,Zx⟩,⟨(B 1029),(B 1031),Zx,Zx⟩,⟨(B 1033),(B 1034),Zx,Zx⟩⟩,⟨⟨(B 1035),(B 1036),Zx,Zx⟩,⟨(B 1037),(B 1038),Zx,Zx⟩,⟨(B 1040),(B 1041),Zx,Zx⟩,⟨(B 1042),(B 1043),Zx,Zx⟩⟩,⟨⟨(B 1045),(B 1046),Zx,Zx⟩,⟨(B 1047),(B 1048),Zx,Zx⟩,(B 1049),Zx⟩⟩,⟨⟨⟨(B 1050),(B 1051),Zx,Zx⟩,⟨(B 1052),(B 1053),Zx,Zx⟩,⟨(B 1054),(B 1055),Zx,Zx⟩,(B 1057)⟩,⟨⟨(B 1058),(B 1059),Zx,Zx⟩,⟨(B 1060),(B 1061),Zx,Zx⟩,⟨(B 1062),(B 1063),Zx,Zx⟩,(B 1064)⟩,⟨⟨(B 1066),(B 1067),Zx,Zx⟩,⟨(B 1068),(B 1069),Zx,Zx⟩,⟨(B 1070),(B 1071),Zx,Zx⟩,(B 1072)⟩,⟨⟨(B 1073),(B 1074),Zx,Zx⟩,⟨(B 1075),(B 1076),Zx,Zx⟩,⟨(B 1077),(B 1078),Zx,Zx⟩,Zx⟩⟩⟩⟩,⟨⟨⟨⟨⟨(B 1079),(B 1080),Zx,Zx⟩,⟨(B 1081),(B 1082),Zx,Zx⟩,⟨(B 1083),(B 1084),Zx,Zx⟩,⟨(B 1085),(B 1086),Zx,Zx⟩⟩,⟨⟨(B 1087),(B 1089),Zx,Zx⟩,⟨(B 1090),(B 1092),Zx,Zx⟩,⟨(B 1093),(B 1094),Zx,Zx⟩,⟨(B 1095),(B 1096),Zx,Zx⟩⟩,⟨⟨(B 1097),(B 1098),Zx,Zx⟩,⟨(B 1099),(B 1101),Zx,Zx⟩,⟨(B 1104),(B 1105),Zx,Zx⟩,⟨(B 1108),(B 1110),Zx,Zx⟩⟩,⟨⟨(B 1111),(B 1112),Zx,Zx⟩,⟨(B 1113),(B 1115),Zx,Zx⟩,(B 1116),Zx⟩⟩,⟨⟨⟨(B 1117),(B 1119),Zx,Zx⟩,⟨(B 1120),(B 1121),Zx,Zx⟩,⟨(B 1122),(B 1124),Zx,Zx⟩,⟨(B 1125),(B 1126),Zx,Zx⟩⟩,⟨⟨(B 1129),(B 1132),Zx,Zx⟩,⟨(B 1133),(B 1134),Zx,Zx⟩,⟨(B 1136),(B 1137),Zx,Zx⟩,⟨(B 1138),(B 1139),Zx,Zx⟩⟩,⟨⟨(B 1140),(B 1142),Zx,Zx⟩,⟨(B 1143),(B 1144),Zx,Zx⟩,⟨(B 1146),(B 1147),Zx,Zx⟩,⟨(B 1148),(B 1149),Zx,Zx⟩⟩,⟨⟨ZgQ,ZvQ,Zx,Zx⟩,⟨(R ZiG uI 128),(R Zdf uw 79),Zx,Zx⟩,Zjf,Zx⟩⟩,⟨⟨⟨(R uf Zfn 21),(R uB Zlo 100),Zx,Zx⟩,⟨ZsM,ZvP,Zx,Zx⟩,⟨(R uC Zko 101),Zap,Zx,Zx⟩,⟨ZvF,Zic,Zx,Zx⟩⟩,⟨⟨Zbb,ZsP,Zx,Zx⟩,⟨(R ZaT uK 136),(R uo ZpL 57),Zx,Zx⟩,⟨(R ZnA uaa 179),(R (R (R Zgy ug 28) up 58) uQ 154),Zx,Zx⟩,⟨(R uF Zqu 121),(R uC Zkj 101),Zx,Zx⟩⟩,⟨⟨(R uk ZiP 42),ZhB,Zx,Zx⟩,⟨(R Zay ub 5),(R uk (R uc Zbr 10) 42),Zx,Zx⟩,⟨(R (R ZiW uA 97) uD 106),ZvJ,Zx,Zx⟩,⟨(R Zey uz 92),ZhM,Zx,Zx⟩⟩,⟨⟨Zro,(R (R uy (R (R ZeJ uu 69) ux 81) 85) uE 117),Zx,Zx⟩,⟨(R uk (R uc Zbo 10) 42),(R (R (R ZbZ ug 28) ul 44) uL 140),Zx,Zx⟩,(R uF Zqh 121),Zx⟩⟩,⟨⟨⟨Ztz,(R (R ZgB uv 74) uz 92),Zx,Zx⟩,⟨Zup,(R ua ZE 1),Zx,Zx⟩,⟨(R uC ZkC 101),ZV,Zx,Zx⟩,ZhE⟩,⟨⟨ZuF,ZsW,Zx,Zx⟩,⟨ZvM,ZbB,Zx,Zx⟩,⟨ZP,(R uB ZjO 100),Zx,Zx⟩,ZaE⟩,⟨⟨(R uo Zqz 57),Zcr,Zx,Zx⟩,⟨ZdW,(R uC ZkD 101),Zx,Zx⟩,⟨Zgh,(R uy Zfc 85),Zx,Zx⟩,(R ut ZH 65)⟩,⟨⟨ZrY,ZnW,Zx,Zx⟩,⟨ZnJ,ZfO,Zx,Zx⟩,⟨ZcO,(R ZoC un 53),Zx,Zx⟩,(R (R Ziw ug 28) uT 160)⟩⟩⟩,⟨⟨⟨⟨(R uc Zbn 10),(R uH Zin 127),Zx,Zx⟩,⟨Zpm,Zua,Zx,Zx⟩,⟨Zsq,ZoA,Zx,Zx⟩,⟨(R (R Zcq uu 69) uw 79),ZhS,Zx,Zx⟩⟩,⟨⟨ZcN,(R uo ZpJ 57),Zx,Zx⟩,⟨(R uB Zlg 100),ZfE,Zx,Zx⟩,⟨Ztm,ZfA,Zx,Zx⟩,⟨Znp,(R uc (R ua Zbd 1) 10),Zx,Zx⟩⟩,⟨⟨(R (R (R Znc ux 81) uA 97) uE 117),(R uj ZkA 37),Zx,Zx⟩,⟨(R uc (R ua Zo 1) 10),Zvu,Zx,Zx⟩,⟨Zmt,Zvk,Zx,Zx⟩,⟨(R Zce uv 74),(R uC Zkl 101),Zx,Zx⟩⟩,⟨⟨ZbN,ZhD,Zx,Zx⟩,⟨(R uC ZjZ 101),(R Zeb ux 81),Zx,Zx⟩,Zpj,Zx⟩⟩,⟨⟨⟨Zeq,(R (R Zem ug 28) uN 148),Zx,Zx⟩,⟨(R (R Zen ug 28) uN 148),(R (R Zig ud 15) ur 63),Zx,Zx⟩,⟨(R ut Zr 65),ZdI,Zx,Zx⟩,⟨Zut,(R uC Zkk 101),Zx,Zx⟩⟩,⟨⟨Zof,ZnG,Zx,Zx⟩,⟨(R ZmS uI 128),Zjs,Zx,Zx⟩,⟨(R uy Zft 85),(R uB Zoo 100),Zx,Zx⟩,⟨(R ZaU uK 136),(R uH Zrd 127),Zx,Zx⟩⟩,⟨⟨ZQ,(R uo Zly 57),Zx,Zx⟩,⟨Zca,(R uk (R uc Zbw 10) 42),Zx,Zx⟩,⟨ZtP,ZsQ,Zx,Zx⟩,⟨(R Zdn ue 17),Zvn,Zx,Zx⟩⟩,⟨⟨Zvm,(R uB Zla 100),Zx,Zx⟩,⟨ZlN,(R uc Zgx 10),Zx,Zx⟩,Zia,Zx⟩⟩,⟨⟨⟨(R (R ZlC uA 97) uD 106),ZgF,Zx,Zx⟩,⟨(R ZcD uv 74),Zno,Zx,Zx⟩,⟨(R uq (R uo Zql 57) 60),Zrs,Zx,Zx⟩,⟨(R ZqQ uI 128),Zdr,Zx,Zx⟩⟩,⟨⟨Zus,(R uC ZkG 101),Zx,Zx⟩,⟨ZdJ,(R (R ZuV ud 15) uw 79),Zx,Zx⟩,⟨(R uB ZlV 100),(R (R ZaI ub 5) ud 15),Zx,Zx⟩,⟨ZsJ,(R (R ZiE uz 92) uI 128),Zx,Zx⟩⟩,⟨⟨ZhV,(R ut Zbg 65),Zx,Zx⟩,⟨(R uF ZlA 121),ZsN,Zx,Zx⟩,⟨(R uH Zim 127),(R uB Zli 100),Zx,Zx⟩,⟨(R uH Zph 127),(R uo Zqx 57),Zx,Zx⟩⟩,⟨⟨(R uH ZqX 127),Zuu,Zx,Zx⟩,⟨ZcL,Zed,Zx,Zx⟩,Zrf,Zx⟩⟩,⟨⟨⟨(R uB Zal 100),(R uy ZeX 85),Zx,Zx⟩,⟨ZkV,Zpa,Zx,Zx⟩,⟨ZfX,Zul,Zx,Zx⟩,(R uo Zqy 57)⟩,⟨⟨(R (R ZgC uv 74) uz 92),Zrr,Zx,Zx⟩,⟨Zqw,(R ZkW ui 36),Zx,Zx⟩,⟨(R (R Zeo ug 28) uN 148),(R Zaf ui 36),Zx,Zx⟩,Zho⟩,⟨⟨(R uC Zkm 101),(R ZmU uI 128),Zx,Zx⟩,⟨(R uF Zqd 121),Zne,Zx,Zx⟩,⟨(R uo ZmZ 57),(R uH Zio 127),Zx,Zx⟩,(R uj Zmc 37)⟩,⟨⟨ZuA,(R ZdP ue 17),Zx,Zx⟩,⟨(R uo (R uk Zlv 42) 57),Zan,Zx,Zx⟩,⟨ZtD,(R ua Zm 1),Zx,Zx⟩,(R uB Zjo 100)⟩⟩⟩,⟨⟨⟨⟨Zou,(R (R ZuT ud 15) uw 79),Zx,Zx⟩,⟨ZS,(R uf ZeM 21),Zx,Zx⟩,⟨ZtR,(R uB Zao 100),Zx,Zx⟩,⟨ZvG,Zta,Zx,Zx⟩⟩,⟨⟨Zdu,(R uo Zlx 57),Zx,Zx⟩,⟨(R Zpy uI 128),Zve,Zx,Zx⟩,⟨(R uH ZmG 127),ZbF,Zx,Zx⟩,⟨ZaB,(R ua Zc 1),Zx,Zx⟩⟩,⟨⟨(R ZnB uaa 179),(R ZoP uE 117),Zx,Zx⟩,⟨(R uk (R uc Zbm 10) 42),(R ZmV uI 128),Zx,Zx⟩,⟨(R uj Zkx 37),ZfP,Zx,Zx⟩,⟨ZcM,ZlL,Zx,Zx⟩⟩,⟨⟨ZhT,(R (R uH Zra 127) uI 128),Zx,Zx⟩,⟨Zrw,(R ZkX ui 36),Zx,Zx⟩,(R Ziq uw 79),Zx⟩⟩,⟨⟨⟨(R Zea ux 81),(R uy Zhf 85),Zx,Zx⟩,⟨(R uF ZpX 121),ZaZ,Zx,Zx⟩,⟨Zdv,Znn,Zx,Zx⟩,⟨(R uj Zkt 37),ZbC,Zx,Zx⟩⟩,⟨⟨ZoG,(R (R ZgN ug 28) uR 155),Zx,Zx⟩,⟨ZdL,(R (R Zuy ud 15) uw 79),Zx,Zx⟩,⟨Zmz,(R ZcQ ud 15),Zx,Zx⟩,⟨(R (R (R (R ZqN um 46) up 58) us 64) uae 190),Zef,Zx,Zx⟩⟩,⟨⟨(R (R (R Zix ug 28) us 64) uT 160),(R uB Zjm 100),Zx,Zx⟩,⟨Zuq,Zdk,Zx,Zx⟩,⟨Zng,(R uo ZpK 57),Zx,Zx⟩,⟨ZO,Zhw,Zx,Zx⟩⟩,⟨⟨ZdU,ZkL,Zx,Zx⟩,⟨Zds,ZfC,Zx,Zx⟩,Zkr,Zx⟩⟩,⟨⟨⟨Zdy,(R uB Zok 100),Zx,Zx⟩,⟨Ztl,Zox,Zx,Zx⟩,⟨Zsv,(R ua ZC 1),Zx,Zx⟩,⟨(R (R Zcp uu 69) uw 79),ZuD,Zx,Zx⟩⟩,⟨⟨ZiX,ZbO,Zx,Zx⟩,⟨(R uB ZiS 100),(R uC Zmg 101),Zx,Zx⟩,⟨(R uc Zby 10),ZdA,Zx,Zx⟩,⟨ZfD,(R uB Zjk 100),Zx,Zx⟩⟩,⟨⟨ZgW,ZdT,Zx,Zx⟩,⟨(R uq ZnT 60),(R Zoq uG 124),Zx,Zx⟩,⟨(R (R Zcf uv 74) uz 92),(R (R ZuU ud 15) uw 79),Zx,Zx⟩,⟨Zom,(R (R Zcd uv 74) uz 92),Zx,Zx⟩⟩,⟨⟨Zvc,Zny,Zx,Zx⟩,⟨Zuj,ZnL,Zx,Zx⟩,(R uo Zqm 57),Zx⟩⟩,⟨⟨⟨ZoM,Zvx,Zx,Zx⟩,⟨ZfM,(R uc Zcv 10),Zx,Zx⟩,⟨(R (R (R ZiA ug 28) us 64) uT 160),Zhy,Zx,Zx⟩,(R uj Zmd 37)⟩,⟨⟨Zbz,(R Zae ui 36),Zx,Zx⟩,⟨(R ZoD un 53),Zdw,Zx,Zx⟩,⟨(R (R ZoV un 53) ur 63),(R uF Zqe 121),Zx,Zx⟩,ZtQ⟩,⟨⟨ZfV,ZdG,Zx,Zx⟩,⟨(R uB ZjI 100),(R uH (R uF ZqB 121) 127),Zx,Zx⟩,⟨(R uC Zka 101),Ziv,Zx,Zx⟩,ZnD⟩,⟨⟨(R (R ZuY ud 15) uw 79),ZrB,Zx,Zx⟩,⟨Zuk,(R uy ZeH 85),Zx,Zx⟩,⟨(R uj ZjX 37),ZbM,Zx,Zx⟩,ZkR⟩⟩⟩,⟨⟨⟨⟨(R Zdq ue 17),ZoL,Zx,Zx⟩,⟨Zhz,(R ZpB uI 128),Zx,Zx⟩,⟨(R uH (R uF Zqq 121) 127),Zui,Zx,Zx⟩,⟨ZsR,(R uf ZeL 21),Zx,Zx⟩⟩,⟨⟨Znh,(R ut Zg 65),Zx,Zx⟩,⟨(R uj Zkv 37),ZmT,Zx,Zx⟩,⟨(R uf ZgY 21),(R uy ZeV 85),Zx,Zx⟩,⟨ZsC,(R ua ZB 1),Zx,Zx⟩⟩,⟨⟨Zeh,Zgb,Zx,Zx⟩,⟨Zes,(R (R ZlJ ul 44) uW 171),Zx,Zx⟩,⟨Ztp,ZhF,Zx,Zx⟩,⟨(R uo Zgk 57),ZdH,Zx,Zx⟩⟩,⟨⟨Zaz,(R ZmJ uw 79),Zx,Zx⟩,⟨ZsB,(R Zpi uE 117),Zx,Zx⟩,(R uy Zfq 85),Zx⟩⟩,⟨⟨⟨(R uf ZeC 21),ZkP,Zx,Zx⟩,⟨ZvN,(R uC Zkq 101),Zx,Zx⟩,⟨(R uB Zon 100),ZoU,Zx,Zx⟩,⟨(R uB Zat 100),ZvS,Zx,Zx⟩⟩,⟨⟨(R ZnC uaa 179),ZtZ,Zx,Zx⟩,⟨ZdZ,(R Zjw uA 97),Zx,Zx⟩,⟨(R ut Zt 65),Zvb,Zx,Zx⟩,⟨Zdc,Zum,Zx,Zx⟩⟩,⟨⟨Zgc,(R uB ZjK 100),Zx,Zx⟩,⟨Zva,(R uc Zcs 10),Zx,Zx⟩,⟨Zir,(R (R (R (R ZqL um 46) up 58) us 64) uae 190),Zx,Zx⟩,⟨ZoH,(R uC Zkp 101),Zx,Zx⟩⟩,⟨⟨(R uf Zhc 21),(R ZaG uu 69),Zx,Zx⟩,⟨ZmL,(R uy ZeY 85),Zx,Zx⟩,(R uj Zkf 37),Zx⟩⟩,⟨⟨⟨(R uq ZnY 60),ZoI,Zx,Zx⟩,⟨ZlU,(R uo Zqo 57),Zx,Zx⟩,⟨(R uB ZlT 100),ZlK,Zx,Zx⟩,⟨Zuv,Zht,Zx,Zx⟩⟩,⟨⟨(R uF ZpZ 121),ZdR,Zx,Zx⟩,⟨(R uF Zgs 121),Zpk,Zx,Zx⟩,⟨Zhx,Zsj,Zx,Zx⟩,⟨(R Zec ux 81),(R uH Zip 127),Zx,Zx⟩⟩,⟨⟨(R uB ZjN 100),ZaC,Zx,Zx⟩,⟨Zry,(R (R (R (R ut Zi 65) uu 69) ux 81) uA 97),Zx,Zx⟩,⟨(R uk ZiO 42),Zvh,Zx,Zx⟩,⟨Zks,Zfe,Zx,Zx⟩⟩,⟨⟨(R (R Zpq us 64) uab 184),Zdx,Zx,Zx⟩,⟨(R ua Zz 1),(R (R Znl up 58) uZ 178),Zx,Zx⟩,Zsu,Zx⟩⟩,⟨⟨⟨(R uH ZmI 127),(R uF ZpQ 121),Zx,Zx⟩,⟨ZlQ,(R uc ZbY 10),Zx,Zx⟩,⟨(R uy ZeI 85),(R (R Zpr us 64) uab 184),Zx,Zx⟩,Zsz⟩,⟨⟨ZlG,Ztj,Zx,Zx⟩,⟨ZhU,(R (R ZoW un 53) ur 63),Zx,Zx⟩,⟨(R ut Zh 65),Zhp,Zx,Zx⟩,ZvA⟩,⟨⟨Zmq,(R uB ZjM 100),Zx,Zx⟩,⟨Zjg,Zur,Zx,Zx⟩,⟨(R uy Zfu 85),(R Znz uaa 179),Zx,Zx⟩,Zoj⟩,⟨⟨(R (R ZmA ud 15) ur 63),(R (R Zmf um 46) uX 173),Zx,Zx⟩,⟨(R uf Zfi 21),ZuE,Zx,Zx⟩,⟨Zsl,(R uj ZjV 37),Zx,Zx⟩,Zx⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R ZcP ud 15),(R (R ZaO uu 69) uw 79),Zx,Zx⟩,⟨(R uc Zbu 10),(R uy ZeG 85),Zx,Zx⟩,⟨(R (R ZaJ ub 5) ud 15),(R uB Zlm 100),Zx,Zx⟩,⟨ZlM,(R uj Zkg 37),Zx,Zx⟩⟩,⟨⟨(R (R Zci uv 74) uz 92),ZfI,Zx,Zx⟩,⟨(R ut ZI 65),ZqH,Zx,Zx⟩,⟨(R uF Zqg 121),(R uy Zfv 85),Zx,Zx⟩,⟨(R (R ZuL ud 15) uw 79),(R uj ZjW 37),Zx,Zx⟩⟩,⟨⟨Zhs,(R (R ZuN ud 15) uw 79),Zx,Zx⟩,⟨Znx,Zns,Zx,Zx⟩,⟨ZhG,Zvw,Zx,Zx⟩,⟨Zmb,(R uF Zqc 121),Zx,Zx⟩⟩,⟨⟨ZtC,(R uo Zqn 57),Zx,Zx⟩,⟨Ztx,ZsL,Zx,Zx⟩,(R uH (R uF ZqE 121) 127),Zx⟩⟩,⟨⟨⟨(R (R ZlI ul 44) uW 171),ZfQ,Zx,Zx⟩,⟨(R uc (R ua Zbc 1) 10),ZdQ,Zx,Zx⟩,⟨ZaQ,(R uk (R uc Zbp 10) 42),Zx,Zx⟩,⟨Zgd,ZbK,Zx,Zx⟩⟩,⟨⟨(R uj Zku 37),ZiC,Zx,Zx⟩,⟨Zvr,Zov,Zx,Zx⟩,⟨Ztv,(R ua ZD 1),Zx,Zx⟩,⟨ZuG,ZqU,Zx,Zx⟩⟩,⟨⟨(R uB ZjQ 100),(R uH Zpc 127),Zx,Zx⟩,⟨(R (R ZlY uD 106) uG 124),ZnH,Zx,Zx⟩,⟨Zhr,(R (R (R ZmN ul 44) um 46) uY 176),Zx,Zx⟩,⟨(R (R (R (R ZmQ ul 44) um 46) us 64) uY 176),(R ZgA uz 92),Zx,Zx⟩⟩,⟨⟨(R uj Zke 37),(R ZgT uz 92),Zx,Zx⟩,⟨(R Zmv uD 106),ZoJ,Zx,Zx⟩,(R uf ZeS 21),Zx⟩⟩,⟨⟨⟨ZmY,ZbP,Zx,Zx⟩,⟨Zee,ZrP,Zx,Zx⟩,⟨(R uB ZjS 100),(R uf Zff 21),Zx,Zx⟩,⟨ZrK,ZfW,Zx,Zx⟩⟩,⟨⟨(R uy Zfa 85),Zei,Zx,Zx⟩,⟨(R uF Zlz 121),Zug,Zx,Zx⟩,⟨(R uo (R uk Zlu 42) 57),(R ut ZN 65),Zx,Zx⟩,⟨ZgI,(R (R ZlH ul 44) uW 171),Zx,Zx⟩⟩,⟨⟨(R uf Zhb 21),Zue,Zx,Zx⟩,⟨ZfL,(R uq (R uo Zqj 57) 60),Zx,Zx⟩,⟨Ziu,(R Zhe uS 157),Zx,Zx⟩,⟨Znv,Zvt,Zx,Zx⟩⟩,⟨⟨ZdX,(R ZqS uI 128),Zx,Zx⟩,⟨ZbU,Zuo,Zx,Zx⟩,ZsD,Zx⟩⟩,⟨⟨⟨Zx,ZaX,Zx,Zx⟩,⟨ZhY,Zvy,Zx,Zx⟩,⟨Zkd,(R uf Zfm 21),Zx,Zx⟩,(R uB ZlW 100)⟩,⟨⟨(R (R ZiH uz 92) uI 128),ZcU,Zx,Zx⟩,⟨(R uH Zpe 127),ZfJ,Zx,Zx⟩,⟨ZiJ,(R (R (R uo ZpO 57) up 58) uac 185),Zx,Zx⟩,(R uy Zfp 85)⟩,⟨⟨(R (R ZiQ uh 33) ui 36),ZvD,Zx,Zx⟩,⟨(R ut ZL 65),ZvC,Zx,Zx⟩,⟨(R uf ZgZ 21),(R uo ZpH 57),Zx,Zx⟩,ZmC⟩,⟨⟨(R (R Zel ug 28) uN 148),(R ut Zv 65),Zx,Zx⟩,⟨ZcY,ZvR,Zx,Zx⟩,⟨(R uF ZpS 121),ZhN,Zx,Zx⟩,(R uq (R uo Zqk 57) 60)⟩⟩⟩,⟨⟨⟨⟨ZsK,(R uy Zfx 85),Zx,Zx⟩,⟨(R uF Znb 121),Zaj,Zx,Zx⟩,⟨(R Zdp ue 17),ZtE,Zx,Zx⟩,⟨ZfB,ZvK,Zx,Zx⟩⟩,⟨⟨ZhR,Znw,Zx,Zx⟩,⟨Zsk,(R uF Zqb 121),Zx,Zx⟩,⟨ZcK,(R uC ZkK 101),Zx,Zx⟩,⟨(R uq Zob 60),Zpz,Zx,Zx⟩⟩,⟨⟨ZcW,Zdh,Zx,Zx⟩,⟨(R uo ZpG 57),ZbD,Zx,Zx⟩,⟨(R uc Zgw 10),(R ut ZM 65),Zx,Zx⟩,⟨Zvz,(R uH ZmH 127),Zx,Zx⟩⟩,⟨⟨(R (R (R ZqM um 46) up 58) uae 190),(R ZoR uE 117),Zx,Zx⟩,⟨(R uf Zfl 21),ZfU,Zx,Zx⟩,(R Zeu uz 92),Zx⟩⟩,⟨⟨⟨ZdS,(R uc (R ua Zn 1) 10),Zx,Zx⟩,⟨(R uF Zqt 121),(R ZaR uK 136),Zx,Zx⟩,⟨ZfG,(R uf Zfg 21),Zx,Zx⟩,⟨Zej,Zud,Zx,Zx⟩⟩,⟨⟨Zuz,(R uH (R uF Zqp 121) 127),Zx,Zx⟩,⟨(R uF ZpP 121),ZcV,Zx,Zx⟩,⟨Zas,(R (R ZuM ud 15) uw 79),Zx,Zx⟩,⟨Zvv,(R uC Zkb 101),Zx,Zx⟩⟩,⟨⟨(R ZdN ue 17),Zid,Zx,Zx⟩,⟨ZdE,(R uF Zgn 121),Zx,Zx⟩,⟨Zhq,ZbQ,Zx,Zx⟩,⟨ZmE,(R uq ZnN 60),Zx,Zx⟩⟩,⟨⟨(R Zpx uI 128),(R ZdC ux 81),Zx,Zx⟩,⟨ZfH,ZfK,Zx,Zx⟩,ZdM,Zx⟩⟩,⟨⟨⟨Zsw,Zmx,Zx,Zx⟩,⟨(R ZbR uw 79),(R uc Zcu 10),Zx,Zx⟩,⟨(R Zch uz 92),(R uc Zgv 10),Zx,Zx⟩,⟨(R Zpp uab 184),(R Zcz uv 74),Zx,Zx⟩⟩,⟨⟨(R uB Zlh 100),ZbE,Zx,Zx⟩,⟨ZbL,(R uH ZmD 127),Zx,Zx⟩,⟨Ztc,Zgu,Zx,Zx⟩,⟨Zsy,(R (R Zji uh 33) ui 36),Zx,Zx⟩⟩,⟨⟨(R ua Zd 1),(R (R uj (R (R ZjY ub 5) uh 33) 37) un 53),Zx,Zx⟩,⟨(R (R ZoX un 53) ur 63),(R uj Zkw 37),Zx,Zx⟩,⟨ZiU,(R ZgS uz 92),Zx,Zx⟩,⟨Zoy,(R uF Zgo 121),Zx,Zx⟩⟩,⟨⟨ZsG,(R Zoe ui 36),Zx,Zx⟩,⟨(R uH ZmF 127),ZcH,Zx,Zx⟩,Zdj,Zx⟩⟩,⟨⟨⟨ZhQ,(R uB Zjp 100),Zx,Zx⟩,⟨(R uF ZqD 121),ZrI,Zx,Zx⟩,⟨Zms,ZvL,Zx,Zx⟩,ZmR⟩,⟨⟨(R ZdO ue 17),(R uB ZjL 100),Zx,Zx⟩,⟨(R uB Zar 100),(R uB Zjn 100),Zx,Zx⟩,⟨Zdt,Znd,Zx,Zx⟩,ZcG⟩,⟨⟨Zvp,Ztd,Zx,Zx⟩,⟨(R uF Zgr 121),(R uk (R uc Zbt 10) 42),Zx,Zx⟩,⟨Znr,(R ZbS uw 79),Zx,Zx⟩,(R uB ZjP 100)⟩,⟨⟨(R uF Zqa 121),(R ZdD ux 81),Zx,Zx⟩,⟨(R uB ZiR 100),Ztw,Zx,Zx⟩,⟨(R uB Zau 100),(R ZbJ ud 15),Zx,Zx⟩,(R uf ZeT 21)⟩⟩⟩,⟨⟨⟨⟨(R uf Zfh 21),Zeg,Zx,Zx⟩,⟨ZhC,(R (R Zub ud 15) uw 79),Zx,Zx⟩,⟨Zit,(R uF Zqs 121),Zx,Zx⟩,⟨(R uo Zgl 57),(R uc ZbV 10),Zx,Zx⟩⟩,⟨⟨(R (R (R (R (R uk ZlE 42) ul 44) um 46) up 58) uV 170),(R ZaS uK 136),Zx,Zx⟩,⟨(R uF ZpV 121),(R uc Zcw 10),Zx,Zx⟩,⟨(R uH (R uF Zqr 121) 127),ZiB,Zx,Zx⟩,⟨(R uo Zgi 57),Zfz,Zx,Zx⟩⟩,⟨⟨ZeK,Zmo,Zx,Zx⟩,⟨ZsS,(R ZoQ uE 117),Zx,Zx⟩,⟨ZnP,(R ua Zbf 1),Zx,Zx⟩,⟨(R uf ZeP 21),Zam,Zx,Zx⟩⟩,⟨⟨ZlS,ZlF,Zx,Zx⟩,⟨Zvs,(R (R Zep ug 28) uN 148),Zx,Zx⟩,(R uH Zpf 127),Zx⟩⟩,⟨⟨⟨ZnK,(R uB Zak 100),Zx,Zx⟩,⟨(R ZcE uv 74),(R uj Zkz 37),Zx,Zx⟩,⟨(R (R Znk up 58) uZ 178),Zfd,Zx,Zx⟩,⟨Zmy,(R uF ZlB 121),Zx,Zx⟩⟩,⟨⟨(R (R Zun ud 15) uw 79),(R uH ZoY 127),Zx,Zx⟩,⟨(R uo ZpI 57),Zvo,Zx,Zx⟩,⟨(R uF ZpT 121),ZhO,Zx,Zx⟩,⟨Zvq,(R uF Zqi 121),Zx,Zx⟩⟩,⟨⟨Zvi,ZaW,Zx,Zx⟩,⟨(R Zfo uP 151),(R (R Zjh uh 33) ui 36),Zx,Zx⟩,⟨(R uo (R uk Zlw 42) 57),(R uB ZjR 100),Zx,Zx⟩,⟨ZmK,ZtA,Zx,Zx⟩⟩,⟨⟨Zuw,ZvH,Zx,Zx⟩,⟨ZoF,(R (R ZuZ ud 15) uw 79),Zx,Zx⟩,ZuH,Zx⟩⟩,⟨⟨⟨(R uC ZkF 101),(R uB Zav 100),Zx,Zx⟩,⟨(R (R (R Ziy ug 28) us 64) uT 160),ZaA,Zx,Zx⟩,⟨(R uB Zol 100),(R uB ZiT 100),Zx,Zx⟩,⟨Zoh,(R ZgD uv 74),Zx,Zx⟩⟩,⟨⟨(R uo Zgj 57),(R uH Zpb 127),Zx,Zx⟩,⟨Zvj,(R uo ZpM 57),Zx,Zx⟩,⟨(R uc Zct 10),(R ZmX uI 128),Zx,Zx⟩,⟨Zrp,Zuc,Zx,Zx⟩⟩,⟨⟨(R ZkY ui 36),(R uB ZjJ 100),Zx,Zx⟩,⟨(R (R ZuS ud 15) uw 79),(R (R ZgM ug 28) uR 155),Zx,Zx⟩,⟨(R uy Zfs 85),(R Zw uv 74),Zx,Zx⟩,⟨ZoB,(R (R Zcg uv 74) uz 92),Zx,Zx⟩⟩,⟨⟨ZtB,(R ZiD uz 92),Zx,Zx⟩,⟨(R ua Zp 1),(R uo ZpN 57),Zx,Zx⟩,ZsO,Zx⟩⟩,⟨⟨⟨Zvf,ZgG,Zx,Zx⟩,⟨(R (R uC (R (R Zkc uu 69) uA 97) 101) uE 117),ZbA,Zx,Zx⟩,⟨ZcF,(R (R (R Ziz ug 28) us 64) uT 160),Zx,Zx⟩,Zni⟩,⟨⟨Zru,(R (R ZgL ug 28) uR 155),Zx,Zx⟩,⟨(R uB Zlc 100),Zuf,Zx,Zx⟩,⟨ZsI,ZcJ,Zx,Zx⟩,ZrV⟩,⟨⟨ZrA,Zth,Zx,Zx⟩,⟨ZdF,ZsE,Zx,Zx⟩,⟨ZkM,(R uk (R uc Zbs 10) 42),Zx,Zx⟩,Zhn⟩,⟨⟨(R uj Zkh 37),Zda,Zx,Zx⟩,⟨(R uc (R ua Zk 1) 10),Zdl,Zx,Zx⟩,⟨Zib,(R (R (R (R ZqJ um 46) up 58) us 64) uae 190),Zx,Zx⟩,ZdV⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R ZmM ul 44) um 46) us 64) uY 176),(R uf Zha 21),Zx,Zx⟩,⟨(R Zad ui 36),ZnI,Zx,Zx⟩,⟨Zdg,(R uf Zfk 21),Zx,Zx⟩,Zhu⟩,⟨⟨(R uf ZgX 21),Zsx,Zx,Zx⟩,⟨ZoT,(R ua ZA 1),Zx,Zx⟩,⟨(R ZmW uI 128),ZuC,Zx,Zx⟩,(R Zmw uD 106)⟩,⟨⟨Zmn,ZlP,Zx,Zx⟩,⟨ZhW,(R uy Zfr 85),Zx,Zx⟩,⟨ZaL,(R (R ZiI uz 92) uI 128),Zx,Zx⟩,Zrq⟩,⟨⟨Zrv,(R (R Zpo us 64) uab 184),Zx,Zx⟩,⟨(R uk (R uc Zbv 10) 42),ZY,Zx,Zx⟩,⟨Zsm,Znu,Zx,Zx⟩,ZgJ⟩⟩,⟨⟨⟨Zje,(R Zex uz 92),Zx,Zx⟩,⟨(R uF ZqC 121),ZrM,Zx,Zx⟩,⟨Zmr,ZuI,Zx,Zx⟩,(R uB Zoi 100)⟩,⟨⟨(R Zdo ue 17),(R (R uH ZqY 127) uI 128),Zx,Zx⟩,⟨Zsn,ZbG,Zx,Zx⟩,⟨ZdK,(R Zdd uw 79),Zx,Zx⟩,ZfS⟩,⟨⟨(R (R ZiF uz 92) uI 128),Zhv,Zx,Zx⟩,⟨(R ZpC uI 128),ZhP,Zx,Zx⟩,⟨ZfN,(R (R ZuK ud 15) uw 79),Zx,Zx⟩,(R Zde uw 79)⟩,⟨⟨Zba,Zvg,Zx,Zx⟩,⟨Zso,(R ZqR uI 128),Zx,Zx⟩,⟨ZtF,Zux,Zx,Zx⟩,(R uf ZeE 21)⟩⟩,⟨⟨⟨(R uB Zln 100),(R (R Zcx um 46) uM 142),Zx,Zx⟩,⟨(R uf ZeO 21),ZuB,Zx,Zx⟩,⟨(R uB Zaq 100),ZtI,Zx,Zx⟩,ZhA⟩,⟨⟨(R uB Zlb 100),(R ua Zl 1),Zx,Zx⟩,⟨Ztb,(R uB Zai 100),Zx,Zx⟩,⟨(R uB Zjl 100),ZrT,Zx,Zx⟩,(R uq ZnU 60)⟩,⟨⟨(R uj Zky 37),(R uF ZpR 121),Zx,Zx⟩,⟨Zhm,(R uC Zki 101),Zx,Zx⟩,⟨(R (R ZqA un 53) ur 63),ZoS,Zx,Zx⟩,(R (R (R Zna ue 17) uh 33) un 53)⟩,⟨⟨ZcZ,ZvB,Zx,Zx⟩,⟨(R uB Zog 100),(R uF Zgq 121),Zx,Zx⟩,⟨(R uF ZpY 121),ZvO,Zx,Zx⟩,(R (R Zpn us 64) uab 184)⟩⟩,⟨⟨⟨ZhI,ZoZ,Zx,Zx⟩,⟨(R ZF uJ 131),ZsZ,Zx,Zx⟩,⟨(R ZpA uI 128),(R Zev uz 92),Zx,Zx⟩,(R uq ZnQ 60)⟩,⟨⟨ZvE,(R uy Zfb 85),Zx,Zx⟩,⟨Zrt,(R Zgm ue 17),Zx,Zx⟩,⟨ZaD,Zek,Zx,Zx⟩,(R (R (R (R ZmO ul 44) um 46) us 64) uY 176)⟩,⟨⟨(R ut Zf 65),(R (R ZmB ud 15) ur 63),Zx,Zx⟩,⟨Zdi,(R ua Zy 1),Zx,Zx⟩,⟨(R uc ZbW 10),(R ZeU uO 150),Zx,Zx⟩,(R ZcR ud 15)⟩,⟨⟨(R uC Zkn 101),ZrE,Zx,Zx⟩,⟨(R ut Zs 65),(R uk (R uc Zbx 10) 42),Zx,Zx⟩,⟨(R uf ZeD 21),(R ut ZJ 65),Zx,Zx⟩,(R Zez uz 92)⟩⟩⟩⟩⟩,Zx,Zx,Zx⟩
    exact refute (finish_target 7 217 (init4 good) pNeg okNeg)
