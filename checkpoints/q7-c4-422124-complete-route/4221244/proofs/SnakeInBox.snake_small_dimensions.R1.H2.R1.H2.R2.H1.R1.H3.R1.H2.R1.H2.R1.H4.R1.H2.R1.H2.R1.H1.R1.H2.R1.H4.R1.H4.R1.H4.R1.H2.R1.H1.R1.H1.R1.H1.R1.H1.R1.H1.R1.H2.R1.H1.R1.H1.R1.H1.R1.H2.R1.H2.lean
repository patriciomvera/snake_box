import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2080645 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 12839492374438441861196) (lf 3342701)) (node (lf 2951623176328392572936) (lf 531458844581576726) (lf 132506789388457) (lf 16912449571)) (node (lf 8117288054694580748428) (lf 1581121) (lf 811091) (lf 876628)) (node (lf 1384489) (lf 5436448837) (lf 3350935) (lf 1384489))) (node (node (lf 11074084997) (lf 62126769446929) (lf 55531981545509) (lf 9664380944)) (node (lf 46732801122323) (lf 8254906427) (lf 68727060930637) (lf 12080283700)) (node (lf 10805813393) (lf 9445602264933595545776) (lf 9224480056518695862450) (lf 16912449632)) (node (lf 128104447385737) (lf 7449747535) (lf 3227941) (lf 128104447385737))) (node (node (lf 13355835527) (lf 132503030800529) (lf 4353927054535982596166) (lf 15771828248)) (node (lf 30238247673875) (lf 11658900736126696767532) (lf 1957999) (lf 876598)) (node (lf 29139809902597) (lf 6778691653) (lf 13946297033705294348346) (lf 29139809902597)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 3309875) (lf 1433773))) (node (node (lf 79790579942186610048679940) (lf 33538661720085) (lf 860263) (lf 16107405424)) (node (lf 18143619751945) (lf 139100905971885) (lf 508967238012370992) (lf 1597526)) (node (lf 1026915284316102788) (lf 13356253318) (lf 9335178535360133824700) (lf 1026915284316102788)) (node (lf 15906218149) (lf 64877025181766) (lf 3260747) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 1450033) (lf 14832730268) (lf 3342703)) (node (lf 7674638256168252850312) (lf 106115288703129) (lf 893035) (lf 13087604776)) (node (lf 1269911) (lf 35738221944865) (lf 2023669) (lf 786518)) (node (lf 468400752277372964) (lf 7315497029) (lf 3277077) (lf 468400752277372964))) (node (node (lf 13221798021) (lf 132503030849705) (lf 486445941139456036) (lf 138548129792016)) (node (lf 46732801122309) (lf 12685107355) (lf 110016824881924623630434348) (lf 126455917625396)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 2023543) (lf 131956697071716)) (node (lf 8560081976655523119240) (lf 6510223439) (lf 3211559) (lf 8560081976655523119240))) (node (node (lf 1122313) (lf 1466419) (lf 135805324288167) (lf 11275567144)) (node (lf 47832447000599) (lf 106115557187741) (lf 13503521126143666798638) (lf 12885590080)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 2072701) (lf 55528894275589)) (node (lf 1925307) (lf 5839167571) (lf 3277117) (lf 1925307))) (node (node (lf 92919001325701) (lf 32988905898004) (lf 7584161893) (lf 442403)) (node (lf 17593863929864) (lf 9298023808194401632412) (lf 141303419314353) (lf 15302418532)) (node (lf 30239321546759) (lf 5436399625) (lf 17249050817) (lf 30239321546759)) (node (lf 3288719399) (lf 64877025083414) (lf 3293521) (lf 3288719399)))) (node (node (node (lf 106662426886276) (lf 62126769446959) (lf 6510215200) (lf 3309947)) (node (lf 5570207763) (lf 101716906541208) (lf 1941739) (lf 125355600674856)) (node (lf 1318945) (lf 35738289045536) (lf 2007219) (lf 1925206)) (node (lf 97318121824421) (lf 15906513101) (lf 3277079) (lf 97318121824421))) (node (node (lf 2617434119) (lf 106114751766697) (lf 9003074085041039229092) (lf 10200989720)) (node (lf 86321931657363) (lf 35738222026805) (lf 132507057823917) (lf 138550545711156)) (node (lf 106113677861009) (lf 811075) (lf 7986798679) (lf 131956831289446)) (node (lf 385069) (lf 6510223437) (lf 3162411) (lf 385069))) (node (node (lf 22541129293829) (lf 3959873587) (lf 9076870068535266164902) (lf 1278019)) (node (lf 10256777027746147745798) (lf 139100906021021) (lf 16175194287) (lf 126456722931776)) (node (lf 99517413531813) (lf 6912860231) (lf 68727664902236) (lf 99517413531813)) (node (lf 4094042157) (lf 5839151123) (lf 3211583) (lf 4094042157))) (node (node (lf 86321394720901) (lf 9002857885867424759956) (lf 7047258153) (lf 688163)) (node (lf 828750302635278472) (lf 35738356211759) (lf 9445818464106941382832) (lf 16107044931)) (node (lf 56628540137479) (lf 57179302821896) (lf 3187075) (lf 56628540137479)) (node (lf 3154436111) (lf 1810525) (lf 3342685) (lf 3154436111)))) (node (node (node (lf 2483200005) (lf 62126769446957) (lf 106993846205060452603936802) (lf 92368640737296)) (node (lf 14161240211) (lf 4094124083) (lf 1941613) (lf 131952670539816)) (node (lf 1297071879269580816) (lf 141300197728433) (lf 2056419) (lf 15435874400)) (node (lf 101716168335497) (lf 15906611405) (lf 3211553) (lf 101716168335497))) (node (node (lf 10134560903) (lf 132504104607917) (lf 9003074085041038983332) (lf 10201251864)) (node (lf 99516339658901) (lf 68723839311925) (lf 139104127590573) (lf 704566)) (node (lf 811043) (lf 1859779) (lf 2056315) (lf 16912449643)) (node (lf 483375) (lf 7584096337) (lf 3309867) (lf 483375))) (node (node (lf 22541666230281) (lf 12148170899) (lf 7047274597) (lf 1278048)) (node (lf 1253401) (lf 106115557073053) (lf 62129722499121) (lf 138551351017536)) (node (lf 125905424130181) (lf 6912794631) (lf 9445872513900345131228) (lf 125905424130181)) (node (lf 7315365933) (lf 50583239802948) (lf 3211591) (lf 7315365933))) (node (node (lf 9731956871) (lf 30239992635415) (lf 860201) (lf 15435874339)) (node (lf 12550643867) (lf 12953575599) (lf 974899) (lf 704596)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 3260675) (lf 127005338443943)) (node (lf 4058562945784431820814) (lf 53332555767885) (lf 3309923) (lf 4058562945784431820814))))) (node (node (node (node (lf 155653) (lf 11745419407) (lf 12839492372788973043788) (lf 3211631)) (node (lf 2951695233922430500872) (lf 531454995955236886) (lf 128108541542568) (lf 98967321215016)) (node (lf 8117414157133615939732) (lf 35738356260913) (lf 811059) (lf 1925204)) (node (lf 26940786663461) (lf 6241787981) (lf 3211529) (lf 26940786663461))) (node (node (lf 11074117765) (lf 91882494582086001678942224) (lf 57731139018789) (lf 9664462864)) (node (lf 29138736029701) (lf 3959840795) (lf 68727060930605) (lf 12080300084)) (node (lf 12953329821) (lf 9445602264933595545760) (lf 16980549861) (lf 126459138850916)) (node (lf 128105521160329) (lf 7449731143) (lf 3309861) (lf 128105521160329))) (node (node (lf 11208417415) (lf 132504104607889) (lf 4353927054535982596134) (lf 131951596797976)) (node (lf 47830433718291) (lf 11658900734477227950124) (lf 62129856897103) (lf 1925174)) (node (lf 55528894308389) (lf 5704818693) (lf 2072827) (lf 55528894308389)) (node (lf 1925293) (lf 132505178579089) (lf 3178813) (lf 1925293))) (node (node (lf 84122371432583) (lf 32988906012708) (lf 7047274537) (lf 16912711804)) (node (lf 17593863946260) (lf 139100905971869) (lf 508966138500743216) (lf 786499)) (node (lf 1368103) (lf 5436399685) (lf 9445872510601273245884) (lf 1368103)) (node (lf 15906349229) (lf 47834259308566) (lf 3293515) (lf 15906349229)))) (node (node (node (lf 1597573) (lf 35737416622121) (lf 53332555735073) (lf 3252619)) (node (lf 7674638256168252833928) (lf 101716973658265) (lf 909419) (lf 11274977320)) (node (lf 1269903) (lf 292768064666468384) (lf 2056437) (lf 15301640278)) (node (lf 468396903785332744) (lf 7315628109) (lf 3293461) (lf 468396903785332744))) (node (node (lf 1543577607) (lf 106114751783057) (lf 468429893160960036) (lf 10470227992)) (node (lf 10182836929063844724740) (lf 12550824091) (lf 110016824868412175078228012) (lf 12080472116)) (node (lf 88521223381137) (lf 565315) (lf 974951) (lf 138553766936676)) (node (lf 8560118005452542083208) (lf 7583965263) (lf 3227943) (lf 8560118005452542083208))) (node (node (lf 22541666164743) (lf 3691421747) (lf 9076870068535266394310) (lf 12080873524)) (node (lf 47832446984211) (lf 139101174472891) (lf 13503516619794991923246) (lf 12885606464)) (node (lf 88253503491431971867082756) (lf 112163408068740) (lf 68727732019293) (lf 88253503491431971867082756)) (node (lf 128655344124076) (lf 6107603027) (lf 3309885) (lf 128655344124076))) (node (node (lf 92919001391241) (lf 101716973625493) (lf 62129454227497) (lf 12885426211)) (node (lf 6789122479188201341064) (lf 9298010295745849426076) (lf 9445818464107210014896) (lf 15436636262)) (node (lf 56628540153895) (lf 5436383241) (lf 17248952513) (lf 56628540153895)) (node (lf 4228259887) (lf 6241869907) (lf 3342673) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 62125695688721) (lf 53332488618016) (lf 3342715)) (node (lf 1812127763) (lf 105565532782744) (lf 1958123) (lf 126455112319016)) (node (lf 53328528744465) (lf 35738154827808) (lf 2056439) (lf 16107044950)) (node (lf 101716168335525) (lf 14832738501) (lf 3293463) (lf 101716168335525))) (node (node (lf 4764917767) (lf 97318390276241) (lf 8707908163813707907236) (lf 105563317338136)) (node (lf 99516071190675) (lf 68723839311931) (lf 139104396091597) (lf 12885426230)) (node (lf 303139) (lf 1614019) (lf 7986798647) (lf 138553901154406)) (node (lf 368675) (lf 7583965261) (lf 3195179) (lf 368675))) (node (node (lf 22541666164741) (lf 3691405331) (lf 9076870067985174806694) (lf 1597596)) (node (lf 10256777044238822162438) (lf 106115557138605) (lf 16040911023) (lf 12885778496)) (node (lf 125905692598437) (lf 5302181895) (lf 68727664902204) (lf 125905692598437)) (node (lf 7315267629) (lf 14161559698) (lf 3277119) (lf 7315267629))) (node (node (lf 95118293082253) (lf 9002839869819446395028) (lf 925801) (lf 704547)) (node (lf 828750302635262088) (lf 1432179870104240174) (lf 9445818463007429755056) (lf 16107724912)) (node (lf 88859811084653856798556166) (lf 57179973926920) (lf 3195139) (lf 88859811084653856798556166)) (node (lf 7449468967) (lf 53332555817045) (lf 3318163) (lf 7449468967)))) (node (node (node (lf 4630683653) (lf 35737416572945) (lf 15504023779) (lf 9664118800)) (node (lf 1220629) (lf 8254890043) (lf 68727060930661) (lf 138549740404776)) (node (lf 1297089471455625232) (lf 141300197728417) (lf 2056371) (lf 876640)) (node (lf 128105521160359) (lf 14832738445) (lf 3244321) (lf 128105521160359))) (node (node (lf 11208302727) (lf 132503030833297) (lf 1892455) (lf 10201333784)) (node (lf 99516071190661) (lf 68723839311917) (lf 139104127393965) (lf 786486)) (node (lf 1351717) (lf 1613893) (lf 8389615707) (lf 16913358972)) (node (lf 483363) (lf 6510223377) (lf 3326251) (lf 483363))) (node (node (lf 1677860873) (lf 102266662445202) (lf 57731273498665) (lf 15436316774)) (node (lf 18143619768341) (lf 139101174472877) (lf 508967238281003088) (lf 688195)) (node (lf 125906229502117) (lf 56630687948871) (lf 9445872513900345131196) (lf 125906229502117)) (node (lf 11879686309) (lf 50583239802900) (lf 3162443) (lf 11879686309))) (node (node (lf 11745239183) (lf 34638307581975) (lf 132506789404901) (lf 876579)) (node (lf 102265051635858) (lf 1581247) (lf 1007715) (lf 786516)) (node (lf 127004935774343) (lf 1679555) (lf 3293443) (lf 127004935774343)) (node (lf 11879702695) (lf 68725987057749) (lf 3342691) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 139103053652125) (lf 3244399)) (node (lf 7674566190327676371080) (lf 531458844581478422) (lf 131957033566376) (lf 11274731560)) (node (lf 8117414157133615939724) (lf 35738356260897) (lf 679987) (lf 16107044948)) (node (lf 22542605918217) (lf 7315529805) (lf 3178765) (lf 22542605918217))) (node (node (lf 13221601413) (lf 106114751783081) (lf 59930162274341) (lf 9664552976)) (node (lf 46730922074117) (lf 4501284810151336230938) (lf 68726792429645) (lf 12080382004)) (node (lf 10805780625) (lf 9445602264933595480224) (lf 16980549813) (lf 15301697636)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 3326245) (lf 6789194545579406164104))) (node (node (lf 13355901063) (lf 8855301943827497320616) (lf 4353900032388126785574) (lf 138548666662936)) (node (lf 30238247673863) (lf 11658900736126696718380) (lf 62129856897071) (lf 16107044918)) (node (lf 55528088969221) (lf 55531042086981) (lf 16980598971) (lf 55528088969221)) (node (lf 1532079) (lf 16107839692) (lf 3195197) (lf 1532079))) (node (node (lf 92919001325703) (lf 32988906012692) (lf 7047274537) (lf 11274616867)) (node (lf 13745371906056) (lf 139100905906333) (lf 132507192107185) (lf 1597536)) (node (lf 30239724216359) (lf 7047012421) (lf 1153058960071049406) (lf 30239724216359)) (node (lf 15906218125) (lf 64877025181718) (lf 3342667) (lf 15906218125)))) (node (node (node (lf 1597575) (lf 26941189333009) (lf 6510313552) (lf 3187075)) (node (lf 1204243) (lf 106115288604825) (lf 876643) (lf 11274993704)) (node (lf 1564827) (lf 35738289143856) (lf 2007267) (lf 15435874390)) (node (lf 468400752277372936) (lf 3984911095072614285324) (lf 3326229) (lf 468400752277372936))) (node (node (lf 2617319431) (lf 132504104607919) (lf 486445941139210276) (lf 10200834072)) (node (lf 10182981044251920580612) (lf 9224227824150620029082) (lf 139104396091621) (lf 15772057652)) (node (lf 106113677893785) (lf 581699) (lf 974935) (lf 15435915366)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 3309863) (lf 8560118009301034123400))) (node (node (lf 1677795335) (lf 3959857203) (lf 9076870068535266394278) (lf 1278006)) (node (lf 47832446984199) (lf 103916399665309) (lf 16175194343) (lf 12885688384)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 68727731888189) (lf 88255274378863047984037892)) (node (lf 1417261) (lf 5704933395) (lf 3326269) (lf 1417261))) (node (node (lf 1206988890464952324) (lf 6936804533563976614036) (lf 860261) (lf 548899)) (node (lf 720660063086346376) (lf 1564735) (lf 8892402629997261095088) (lf 1925187)) (node (lf 56627600613383) (lf 7046995977) (lf 141304157569216) (lf 56627600613383)) (node (lf 7449485359) (lf 8255152219) (lf 3178845) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 35737416605737) (lf 1859683) (lf 10470162448)) (node (lf 3422740499) (lf 1531963) (lf 1925347) (lf 11275165736)) (node (lf 53330676293657) (lf 106115557171377) (lf 2023651) (lf 16912449622)) (node (lf 101716705222823) (lf 15906480325) (lf 3162395) (lf 101716705222823))) (node (node (lf 4765048839) (lf 132503030833321) (lf 9003056068993060733092) (lf 13087473688)) (node (lf 99516339626131) (lf 68723570860085) (lf 139104396091565) (lf 548918)) (node (lf 319523) (lf 1630403) (lf 7986667575) (lf 16107044971)) (node (lf 483373) (lf 62128917192781) (lf 3244331) (lf 483373))) (node (node (lf 1677795333) (lf 92484965266054652776169490) (lf 1908841) (lf 1278036)) (node (lf 10268893331) (lf 106115557138589) (lf 1974385) (lf 15772155968)) (node (lf 99517145063557) (lf 6912925767) (lf 68727664771132) (lf 99517145063557)) (node (lf 4094009381) (lf 51132995624981) (lf 3350935) (lf 4094009381))) (node (node (lf 112710479126669) (lf 9002857884217955877012) (lf 7584161833) (lf 786467)) (node (lf 155037179535378) (lf 1432179320012849198) (lf 1007735) (lf 16912449603)) (node (lf 88859811120685952352403462) (lf 57179973910536) (lf 3227907) (lf 88859811120685952352403462)) (node (lf 4228243471) (lf 68725987057755) (lf 3162467) (lf 4228243471)))) (node (node (node (lf 4630814725) (lf 62126769446953) (lf 1876069) (lf 13087408144)) (node (lf 29138736029715) (lf 4228341811) (lf 62129722662989) (lf 12080037940)) (node (lf 1297089473536073744) (lf 141300197695665) (lf 1859763) (lf 1925216)) (node (lf 128104447402121) (lf 15906480269) (lf 3178789) (lf 128104447402121))) (node (node (lf 13355786375) (lf 106114751733905) (lf 61029808365639) (lf 126454038577176)) (node (lf 99516339626117) (lf 68723570810925) (lf 8855504637150434525356) (lf 15301640246)) (node (lf 29140078370853) (lf 5704884293) (lf 8389615675) (lf 138554572243056)) (node (lf 876603) (lf 7583965201) (lf 3211569) (lf 876603))) (node (node (lf 2751602697) (lf 1482805) (lf 7584161895) (lf 1278059)) (node (lf 13745439023113) (lf 139101174472861) (lf 508967238281003056) (lf 1597524)) (node (lf 125906229436549) (lf 56630687883271) (lf 9445872513900345000124) (lf 125906229436549)) (node (lf 15906250925) (lf 46734747664404) (lf 3195211) (lf 15906250925))) (node (node (lf 95667176464518) (lf 279253416822489110) (lf 128108608659625) (lf 1925155)) (node (lf 121508719763613) (lf 1564859) (lf 1007699) (lf 15301640276)) (node (lf 95668787273862) (lf 1925325) (lf 3318163) (lf 95668787273862)) (node (lf 11879702671) (lf 68725987057741) (lf 3178861) (lf 11879702671))))) (node (node (node (node (lf 9518817198302440767492) (lf 8781505959783715618958) (lf 16913244364) (lf 3285391)) (node (lf 7674638256168252850316) (lf 106115288703145) (lf 1925227) (lf 105564391079976)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 549504032302579762) (lf 16912449620)) (node (lf 26940786663433) (lf 6241755205) (lf 3178773) (lf 26940786663433))) (node (node (lf 13221666949) (lf 97318524493969) (lf 486445941139456068) (lf 15771762704)) (node (lf 46732801155093) (lf 12819341499) (lf 110016382146554406048989228) (lf 125356405981236)) (node (lf 12953329817) (lf 9445602264933327044768) (lf 16443547829) (lf 15772450916)) (node (lf 8560118009301034123428) (lf 1712209) (lf 3162407) (lf 8560118009301034123428))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 4353927054535982366758) (lf 1277987)) (node (lf 47830433718279) (lf 106115557187765) (lf 13503521126143666995278) (lf 16912449590)) (node (lf 55528894341157) (lf 55531042021381) (lf 2056379) (lf 55528894341157)) (node (lf 1925295) (lf 14027423888) (lf 3244349) (lf 1925295))) (node (node (lf 84122371432581) (lf 29140413874196) (lf 7584161893) (lf 12080021539)) (node (lf 17593863946248) (lf 9298023808194401697964) (lf 141303419314385) (lf 15301640259)) (node (lf 56628003282983) (lf 4765294601) (lf 17249050865) (lf 56628003282983)) (node (lf 1433647) (lf 531472590289027094) (lf 3178833) (lf 1433647)))) (node (node (node (lf 1597587) (lf 62125695688745) (lf 6510313504) (lf 3219847)) (node (lf 1543675923) (lf 105565532881064) (lf 1007723) (lf 11275075624)) (node (lf 855771900466610318) (lf 35738289143840) (lf 2007251) (lf 876630)) (node (lf 468400752277356552) (lf 14832771277) (lf 3211543) (lf 468400752277356552))) (node (node (lf 4764803079) (lf 132503030849681) (lf 9003074085041039229124) (lf 98966247473176)) (node (lf 10182981059645083369476) (lf 1548349) (lf 132507057823949) (lf 131953475846196)) (node (lf 106113677893777) (lf 680003) (lf 974903) (lf 15772467302)) (node (lf 8560118009301034107016) (lf 53331750412305) (lf 3326247) (lf 8560118009301034107016))) (node (node (lf 2751537159) (lf 3557187603) (lf 9076843046387410583718) (lf 12886179904)) (node (lf 10256632912558071889926) (lf 139100906021045) (lf 132507192058031) (lf 125357211287616)) (node (lf 88255274414894044026257412) (lf 5839118407) (lf 68726792364093) (lf 88255274414894044026257412)) (node (lf 3288703013) (lf 6107619411) (lf 3162431) (lf 3288703013))) (node (node (lf 1207006484530044932) (lf 9002857885867424759972) (lf 7047258153) (lf 1597475)) (node (lf 828750302635278484) (lf 35738356244535) (lf 9445818464107209818288) (lf 1925315)) (node (lf 56628540203047) (lf 57179973926980) (lf 3162371) (lf 56628540203047)) (node (lf 4228243495) (lf 549489738181656602) (lf 3277149) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 62125695672361) (lf 6913040483) (lf 9663963152)) (node (lf 12013756563) (lf 4228358203) (lf 2056427) (lf 15771959336)) (node (lf 53330676293649) (lf 106115557105825) (lf 2023603) (lf 15301640288)) (node (lf 128104984289447) (lf 13758931085) (lf 3195163) (lf 128104984289447))) (node (node (lf 9597689991) (lf 106114751766673) (lf 9003074083391570215076) (lf 10201235480)) (node (lf 86321931657349) (lf 35738221977645) (lf 139104127590605) (lf 688182)) (node (lf 417827) (lf 1728707) (lf 2023655) (lf 16108052592)) (node (lf 385059) (lf 53331750395921) (lf 3260715) (lf 385059))) (node (node (lf 2751537157) (lf 12550840499) (lf 7047274597) (lf 1278038)) (node (lf 10268893319) (lf 139101174472885) (lf 62129722695729) (lf 131954281152576)) (node (lf 125906229469349) (lf 5839052807) (lf 68726725247036) (lf 125906229469349)) (node (lf 7315234853) (lf 51132995510293) (lf 3293509) (lf 7315234853))) (node (node (lf 918828891648401540) (lf 9002857885867424645268) (lf 7584161833) (lf 15301640227)) (node (lf 10537361555) (lf 12953575611) (lf 974931) (lf 16913031292)) (node (lf 96218610196615) (lf 876635) (lf 3252619) (lf 96218610196615)) (node (lf 7449600047) (lf 68725718605909) (lf 3228003) (lf 7449600047)))) (node (node (node (lf 10000343173) (lf 62125695639569) (lf 59930162520101) (lf 9664364560)) (node (lf 46730922074131) (lf 4228341787) (lf 62129722662957) (lf 105565196386356)) (node (lf 10805813401) (lf 7121298999747529801888) (lf 1728691) (lf 16107044960)) (node (lf 128104984289445) (lf 5436465223) (lf 3195173) (lf 128104984289445))) (node (node (lf 11208351879) (lf 132504104607913) (lf 61029808136231) (lf 10201423896)) (node (lf 1237015) (lf 11658630518499585720364) (lf 9298240007368015970476) (lf 15435874358)) (node (lf 55528357437477) (lf 6778626117) (lf 8255135803) (lf 55528357437477)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 3277107) (lf 10994736881380318609442))) (node (node (lf 2751668233) (lf 33538661834789) (lf 7584161895) (lf 1925276)) (node (lf 18143619768329) (lf 103915996946589) (lf 4169459615997977296944) (lf 704579)) (node (lf 810742502202318980) (lf 98531217821735768159698950) (lf 9445872513899808129212) (lf 810742502202318980)) (node (lf 11611185293) (lf 50583239688212) (lf 3244363) (lf 11611185293))) (node (node (lf 1187857) (lf 531458844581576742) (lf 132506789404841) (lf 16107044899)) (node (lf 6936696433977169445004) (lf 1564847) (lf 1007667) (lf 15435874388)) (node (lf 126455515504774) (lf 15705145538) (lf 3326211) (lf 126455515504774)) (node (lf 16040468655) (lf 68725718556749) (lf 3309933) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf822a0c48f0a81 0xd6c1f0473f86aa 0x9b428882768e83 0x9de05e815504db) (w 0x57a3a1c3c907c9 0xf623a2c0b70172 0x72a3a3c55109fa 0xf8a17bc2f705f2)) (q (w 0x1da1f1c3e909ee 0x142c2af43e9872e 0x29c13244f78ac6 0xf8a2b1c24b0abf) (w 0x29c071474986aa 0x10cc28684388e97 0x10e60b2827e8867 0x1d3628b851d0899))) (q (q (w 0x1d3e27c850507c9 0x15623a8c24b0501 0xf241ed47538a86 0x3dc05a80fe8eab) (w 0x35406b80108eaf 0x1ac425686a68eb3 0x49c078475b8d5e 0x1d7e20b84408ebb)) (q (w 0x15723b0c28d0eb9 0x81a3b1c5430ad2 0x183c2ee476589a2 0x1da617d810e8ecf) (w 0x1d8a3b5c5430ab9 0x14943b1476d85ae 0x1d84366476f85ae 0x140421547618d1e)))) (q (q (q (w 0x1acc14686848ee3 0x49c3b447738c62 0x1dd62a1855a8ed3 0x5440ab87270395) (w 0x165e30785968eef 0x43a3bcc58f019d 0x145c138410f823e 0x163e2c780d08ef7)) (q (w 0x9fa3bec2310395 0x99a0fac1f503e2 0x12642b0477f8496 0x12b427b478187e2) (w 0x15f62be85928f07 0xde42dc85f30bc5 0x8fc1904593837e 0x1e1e0a8826c8f0b))) (q (q (w 0x1e2609382fb064d 0x16ee0df85810b75 0x15723c5c5030855 0x1a8a3c6c2e30a4a) (w 0x3b23c7c68d0516 0x2e43504791823e 0x12cc27b47938caa 0xf241ee4795880a)) (q (w 0x1e6611f81ae8f2f 0x3aa3cdc49909ed 0x14141ee479d824e 0x16e62dc81be8f3f) (w 0x1d623d0c6e10eb1 0x141413247598dba 0xde43b386028f47 0x1e9630585748ecf))))) (q (q (q (q (w 0x6ba3d3c0070b6a 0x77625f81dd03c2 0x1ea616782e10395 0xde400387a50bbd) (w 0x1eae12582628f4b 0x10c23d6c4fb0851 0x92c13f47af896e 0xb4417281ca8f63)) (q (w 0x15fe2c0857e85cb 0x16061ec8501084d 0x1ece1ec833b085d 0x1ed623581430311) (w 0x1b123dbc53507c1 0x1eda3dcc6bd0936 0xee420947bb8792 0x1efe2a381ca8f7b))) (q (q (w 0xbda3e0c2b90625 0x48c194832705b2 0x1f161df84108f87 0x104a3e3c34107b1) (w 0x15d400347c9874e 0x14141ed45758aee 0x11c41b8457784ce 0x1f3602c80e68f97)) (q (w 0x1a9a3e5c05f0f95 0xae42aa47cf8682 0x1f4e1a086bc8fa3 0xdca3eac1790395) (w 0x1dfa3ebc3b908ee 0x1e9c0df47d9814e 0x1f6e27f82648f4f 0x1f763e882b9014e)))) (q (q (q (w 0x1f463e882b90fb5 0x15422dac5b5037d 0x109a3edc3db09fa 0x177c1bc47df89f6) (w 0x1f8616381ca8bbf 0x1f8e16f82cd0395 0x1f961ec84fd0aa9 0x1f9e1a0846906dd)) (q (w 0x99a3f4c21d0f69 0x25c12d47eb814e 0x96e1248274812f 0x193a3f6c4b90861) (w 0xfe41ec47ef822a 0x15c42b780068fe3 0x14d406483e68adf 0x1efe24b87be8ae3))) (q (q (w 0x1fce09981370fd5 0xf623fac0590c41 0x31407347f78676 0x1fee2a185648ff3) (w 0x9f614284f904f9 0xa0a142c24b0505 0x155227cc3e70a0a 0x16523fec26509fe)) (q (w 0xaa417345958c1a 0x1f6101807c8553 0x1f82101c21b0625 0x140c21442e785a6) (w 0xe4427547e184ce 0x11dc0c6439189e2 0x17c0c647ff80be 0xca411b82f69003)))))) (q (q (q (q (q (w 0x1ec04448038646 0x201e26981ca900b 0xb6616482d90395 0x9b2404c33b086d) (w 0x1404222480b8276 0x203e1168326901b 0xf72408c36909c1 0x126c2a947cf8f9e)) (q (w 0x20561a684529027 0x9c240bc3bd06e9 0xfc404d855d0a36 0x113a40cc3d907ba) (w 0xf9a40dc163069a 0x3e4156481d901a 0x7c010826c855b 0x86256855a803f))) (q (q (w 0x1d0a40fc35507cd 0x14dc22748218a5a 0x143428e82729047 0x209e0ff8564904b) (w 0x11322bfc57f000d 0xef427148298a6e 0x11d423787289057 0x20be20b8442905b)) (q (w 0x1112405c2af1015 0x14c41aa8831882e 0x20d63df85649067 0x20de16d82cb0395) (w 0x7060e081c505d5 0xbae16982390651 0x8e01181df02c1 0x1f2012c02507d1)))) (q (q (q (w 0xcd41b0407d807e 0xcde19b83d283bf 0x12f2199c3330695 0x124425f434b8922) (w 0x25e155809686c3 0x12a2155c4890955 0x122425343d38912 0x5d609a817487d3)) (q (w 0x9520b9c13502e5 0xcac1a44255826e 0xd7e196835e8693 0x13220a5c1330295) (w 0x122c26544a78916 0x12ae24584c68953 0x53220cc48d0831 0x4cc0a7414d8266))) (q (q (w 0x12f629187ae829f 0x20ca25fc5230fd9 0x14c439f44c788b2 0x132e29887408993) (w 0x1aca0eec49103b9 0x4a4401473f8192 0x1ebe29288188e83 0x1a3f6c531103d)) (q (w 0x15cc003457b8af6 0x1e2bc80068ae7 0x6fa2bcc5b1037d 0x16dc0df45b18b66) (w 0x16ce2df8254837f 0xde212ac5c104a9 0x17741bc45b78bb6 0x17062f083788b7f))))) (q (q (q (q (w 0xde22edc5e306f1 0x17dc20c43798bca 0x17862fd84188bbb 0x10622f1c5f90831) (w 0x184c2a044198bea 0x150630885408bcb 0x169a2e7c60d0b9d 0x18342bc45a78c1a)) (q (w 0x16de30685b68af3 0x167a20cc60d0831 0x183c2e2459f8c1e 0x15ce30785728b8b) (w 0x16fa2d8c60f0b61 0x182c2d045bf8c1e 0x16ae30585aa8b43 0x1a2eec60b0bb9))) (q (q (w 0x181c0df40078c0e 0x170630385c0837f 0x175a2c5c5f30b15 0x17cc2f445d78be6) (w 0x15ee2f9857a8bd3 0x16922edc5f30bb5 0x17542d745a58baa 0x16362ea858c8b5f)) (q (w 0x422e6c5d50b99 0x19bc00845d58dde 0xcd619a80108be7 0x4219cc3390021) (w 0x1a24008437b86f6 0x17de37480108beb 0x422fcc6dd0021 0x1bcc00845fb8dee)))) (q (q (q (w 0x182e37080108c0f 0x42306c6eb0021 0x1b94008460f8c6a 0x184e30e80108c23) (w 0xdfa008c6530021 0x2c1bf400f801e 0x36006837e8017 0x178a1bfc1390bc1)) (q (w 0x4e420c45e18272 0x177609c85dc8833 0x10b22f1c1430fc1 0x1e2c131461d8286) (w 0x9343d346358286 0x92c1324653849e 0x55c12c82728cdf 0x1b7626684ea8d13))) (q (q (w 0xd5c2ba46e188fe 0x1b961f283e307a2 0x1cf2374c46d0d79 0x1a9a375c72b08ce) (w 0x11b439546ef88da 0x1bde239882a8de7 0xc9a3c5c14304c5 0x92414042f985f2)) (q (w 0x200e08a87bc8fc3 0x20661368023020d 0x207e21484fb0aa1 0x20ae1e683cb0f49) (w 0x10aa419c3b906e9 0x26c280826d0276 0xd2a41cc3df07b2 0x9920f0c39903c2))))))) (q (q (q (q (q (q (w 0x8ac0e5483b8f3e 0x3042ba422b846e 0xeb41da8378846f 0x63413d80e4907b) (w 0x2d605a85f8907f 0x20ba049c09301e9 0x164406940f582d6 0x1e0427140d3800e)) (q (w 0x95c15647818826 0xc941158545055b 0x210e13d818c9083 0xbec192484581ce) (w 0x212610e8312908f 0xeb41da882b07b5 0x12c070884b8816 0x122c26e40e180a6))) (q (q (w 0x4cc0c4484d8912 0x27c3d3484f826a 0x20fc09f814502d2 0xfba428c18f031a) (w 0x214441e829f0542 0x5a40b2882b0afe 0x20fc0c680a5013e 0x102c1d683b501c2)) (q (w 0x36c3f08274853f 0x94c14043b58136 0x20fe1f983d88fc3 0x138c428c4990ee9) (w 0x1e6e1f8879a90a7 0x109a42ac41309c6 0xcac19886e710a2 0x212c00e83de8dcf)))) (q (q (q (w 0x63409d8169076a 0x214c20580e1031e 0x2152070c5250dce 0x38629780e10772) (w 0x1b9c070829f081d 0x138c2a1855d07e2 0x1ae429287750932 0x1be4427884d0e16)) (q (w 0x1b2a070c4750ad2 0xee43c0429f822a 0x38414f85250a86 0x109427140e188ea) (w 0x17c1dc8375031e 0xabc189864e853f 0x38416b82e30fde 0x17c1a0837481c3))) (q (q (w 0x1b9e0b48282876b 0x211a3c0c49909b5 0x19da3f7c2090ad2 0x212e09981390852) (w 0x4a410e87ef0d95 0x87410f86cb0c42 0xb8c32747ef81c2 0x8743f7885185ae)) (q (w 0x31411b40e181c2 0x1fbe02f80e6846f 0xafa429c3fb0825 0xafe14d85790b86) (w 0x215624d83fb103d 0x20f242bc2d50cc5 0x6fc2e948598a76 0x138242dc29705e6))))) (q (q (q (q (w 0x123c15f485d8772 0x154215fc5570aa2 0x14f42aa4551891e 0xafc1fd86f890bf) (w 0x97410e820f042e 0xa7c385849b0ce6 0x38423a870b0e2a 0xcbc19583d881c3)) (q (w 0xafe2b48774853f 0x211a149c29304d9 0x218e2b588618246 0x21962db85fd07a5) (w 0x2192433c3410b01 0x21a60e988658912 0x10b2423c56b108d 0x16dc2f3486b8036))) (q (q (w 0x21b60e983d28bcf 0x21be2b78587015d 0x96e283813b04b5 0x1542438c48d0851) (w 0x4cc0c545518912 0x7442ab4873826a 0x12941a2858090eb 0x21e602f887290ef)) (q (w 0x211a42fc2b310bd 0x4ec149487b8252 0x21f601984448527 0x21fe0f681e9105d) (w 0x220602980a501d1 0x3a2441c4170851 0xb5c42b488580be 0x21f6018887c90af)))) (q (q (q (w 0x13c2443c38510d9 0x105c2134889899a 0x21ae0a2886a9117 0x22361c3838b0859) (w 0x15d42f7809f0805 0x1802447c5df0b82 0x2246244886d0b76 0x1b5a057c3f3015d)) (q (w 0xa92449c5670ad2 0x15ac36c4895858a 0x109a449c8930e7a 0xfe443748978716) (w 0x1c2c480af06f2 0x3a406080c50afe 0x14ac41840af81ce 0x20c602f83728b13))) (q (q (w 0x141a438c48910e1 0x154a20fc54b083e 0xea41b9454b8fbe 0x1fe602587f88fbf) (w 0x17da44cc0190315 0x226e005800f001a 0xa0a43ac1d310e9 0x17c422489d830a)) (q (w 0x227e2928706908b 0xe161c083850b01 0x1606244848d084d 0x149417084b50ee9) (w 0x1dae2b3876a85c3 0xfec20748a18a4a 0x229629d85549147 0x34c41580af07b1)))))) (q (q (q (q (q (w 0xea41d883710066 0x23c44083b50682 0x11bc02f80e701d2 0x1b7c339825d0df2) (w 0x16e2057c70b0e1e 0x3d2069c20b042a 0x3430548a78a5e 0x22a6388800f0016)) (q (w 0x188416a824310c5 0x45408986570d96 0x2be0708713015e 0xf62070c5d305e9) (w 0x15142b042f58796 0x8b417b88348a8b 0x62a41ac56b0472 0x4a4192486382d6))) (q (q (w 0xe8c22248ab8486 0x14cc20b845b01ea 0x12d42ad40f582d6 0x20fa456c1cb0f52) (w 0x60c215483f8796 0x22c624d84e2915f 0x72a1dbc3b70825 0xbda11cc239045a)) (q (w 0x146c13942e185c2 0x22d61fd86c69167 0x22de41c82af0fc9 0x1cdc007800d0c0d) (w 0x22ee15d83129173 0x22f6117807b010d 0x22fe26882ff0ac9 0xa0a460c3a90821)))) (q (q (q (w 0xc42461c135026e 0xd143a348c590fe 0x5bc13f44a5894a 0xa0a0b7c53305e2) (w 0x15ec11b88c782e2 0x1102464c5b90b6a 0x10441d0c3a1073e 0x233630184a69197)) (q (w 0x52a467c3fb0ca9 0x14cc46448d183ae 0x234e15c85529193 0x104246ac04503bd) (w 0x236608988d78776 0x156246dc3370a41 0xd0445b48dd895a 0x14dc2668834916f))) (q (q (w 0x237e1a08370906b 0x1a62470c499084d 0xafa471c69108ce 0x134441b832109ca) (w 0x15a43fd48e58ff6 0x23a61dc841091cf 0x3c2475c06701e5 0x23b6031812501ae)) (q (w 0x23be26183510881 0xc8a478c1ff048d 0x1a4a479c2eb05ee 0xe407948f588c2) (w 0x2fc410403981de 0x1ce039808a91ef 0x10c2406c80d0991 0x1a6247cc4b102b6))))) (q (q (q (q (w 0xee420648fb88e6 0x23fe20d843091fb 0xde245bc46d116d 0x1d0a2c6c3a90b1a) (w 0xb8447249018a62 0x240e1dc84e291cb 0xb26164822b0f85 0x21923e1c0a707b5)) (q (w 0x31c2bf486583ae 0x177c1bc86e50186 0x24162d085de8dcb 0xc7a164c2c90e81) (w 0x207a094c1290456 0x88427047418276 0x24261a083de920f 0x9fa485c3f5081d))) (q (q (w 0xa7a486c135026e 0x159c2ac490f87f6 0xa2c0ab826c9223 0x24560c8844c9227) (w 0x13da48bc5270d11 0x49c077491985ba 0x156a48ec28d1237 0x12e4291854305b6)) (q (w 0x247e2a188be8973 0x2486092806b01d5 0x992491c21b0621 0x44c3e249258136) (w 0x24a61258506924f 0x2372495c2f7063d 0x55c13948dd8a46 0x148c2568752925b)))) (q (q (q (w 0x16602c80e88ea7 0x82497c41b0869 0x150c2b040218a46 0xd860f183609263) (w 0xa02499c2b904c5 0x1d40454935817e 0xb8c01049378786 0x159c48f49398a86)) (q (w 0x24ee1fd83d8923f 0xcbc19687b70d69 0x1ede05f82828d6b 0x244235ac6b50dbd) (w 0x24462918543095a 0xf8249ec1f3094d 0x2cc139493f8a5a 0x16b24a0c52702ae))) (q (q (w 0xa0a2f4c3c10bd2 0x3c2fc49438e9e 0x2516381800d0016 0x1f8c156c2fd0559) (w 0x8ec11781cb0f7e 0x2c405b85f88477 0xbbc04787a6928f 0x252613f816f0506)) (q (w 0x252e0ab825704dd 0x13aa3bec2250ef9 0x13dc17284cf0452 0x253e1e483e6929b) (w 0x11424a8c5370895 0x254e26684518a6e 0x10420afc02902bd 0x23ba06fc37301be)))))))) (q (q (q (q (q (q (q (w 0xb942a248ef88be 0x2a42bf45458396 0xfec3f249558142 0x34007860e92af) (w 0x1cc2307c6410016 0xa024acc46108e6 0x1d3e06485350e9e 0x15640f182a70395)) (q (w 0x2c45c42a78aba 0x194c13248b98e6e 0x1e4606b87908ca7 0xf844adc3630819) (w 0x14b41fd87e512bb 0x1b9c0a6495f8792 0x16d42bd85a1019a 0x75c2ab49618b72))) (q (q (w 0xf9a4b1c2bd04c6 0x25960668283006a 0x259e09981371265 0x17ca4b4c5db0a81) (w 0x17ce03280690d12 0x4d429883550889 0xd0433844458272 0x1a2609c81330856)) (q (w 0x212a4b5c21d109d 0xd04215484b8936 0x25be16a864692db 0xf924b8c2e30c8d) (w 0x2e432349738a5a 0x25ae23a896a92eb 0x23fa4bbc4790cc9 0x19dc33c8157095a)))) (q (q (q (w 0x1154292846d08c2 0x147e28f827292f3 0x25e44bdc4730cfd 0x324141497792ee) (w 0x14bc316897d8ce6 0x25fe09b81350cd2 0x260626685370ff5 0x19e44c1c4630889)) (q (w 0x19cc4b5867f1302 0x1994335890d05da 0x14bc4bf828b0512 0x25e422249858cd2) (w 0x25e633989830cca 0x26044c1c2ed1219 0x19a429789790cf2 0x19ac16b832092f3))) (q (q (w 0x2614427896b0412 0x243417689790cfe 0x25e64bb86690a5e 0x10a424c89710ee9) (w 0x25dc29281390266 0xfc43aa867092ef 0x25c4489855d0136 0x25e433285250ce6)) (q (w 0x15764bb86770a86 0x18b409b813512f9 0x1576334852f0aba 0xfc424c82af0ac1) (w 0x45c20984e30626 0x24824b8c221077e 0x199446180bf12ea 0x19a44b8861712d6))))) (q (q (q (q (w 0x15a433585670cfe 0x149433a855d0a86 0x18b4064867292ef 0x19a4461897712f3) (w 0x25dc145897892ef 0x19fc461896b0cca 0x19a42b485670cd6 0x32446149778aba)) (q (w 0x19a4144862d12f3 0x25dc2b3897a92fb 0x1576334852f0aba 0x141a4bbc3950665) (w 0x25ee09c81370792 0x19c44c2c3fb0ea9 0x261e2ae86810136 0xeec20983fb0ce1))) (q (q (w 0xa2c4908617022e 0x15743408283017e 0x4dc09a86690a5e 0x13f41f485529313) (w 0x176c1f0842b0bfe 0xec41b4836b07ea 0xc0c208840f0752 0x25ac439884f060e)) (q (w 0x261c4c4866508f2 0x19b40d981390266 0x24344bc862d0cf6 0x19a4297855d0d02) (w 0x17fe145892086d3 0x110a1b4c3690ce9 0xda4339484f88c6 0x3ac098861686d3)))) (q (q (q (w 0x21cc05f804900ba 0x14bc09b81350506 0x19a41b4866b0512 0x252c0e5461792ea) (w 0x5e4258896b85ce 0xa1c0ab81a70862 0x199411f85270836 0x11b423c867f0cee)) (q (w 0x19ac33e845508e6 0x5e44b5498786d2 0x19f411f84b1034e 0x10c41b4866b050e) (w 0x11f420d852702ae 0xc7c09186468963 0x212a4b5c3690cd6 0x1574340867708ce))) (q (q (w 0x19a429789789097 0x19dc4c3868892f3 0x185c31644b18962 0x185e339898712f2) (w 0x772258c4b10cca 0x10c421a85f3072a 0x18b423e815712ea 0x185c4bc897d0cca)) (q (w 0x19fc42585270836 0x1574334852f0962 0x77633983690cd6 0x252a258c1271255) (w 0x15761438527058e 0xda4335896f12d5 0xa1c334852f1306 0xda4335855d0efa)))))) (q (q (q (q (q (w 0x25d43ce45f38cfa 0x12405f83690cd6 0x19a429788c310e6 0x19e42f9866508c6) (w 0x18b230bc97f03ba 0x118c30b828910f2 0xda433585f30cca 0x203a1b4c1dd0cf2)) (q (w 0x23cc17582e705ee 0x19dc22b868885d7 0x7760ee867906d2 0xda60ee89670ccd) (w 0xcf42e0834f07c1 0x153417983d90ba6 0x25ec1b482630a76 0x6dc0998137121a))) (q (q (w 0x199c33d866d0376 0x19a433883c903ba 0x7743f9866686d3 0x17ce1f887f68ba7) (w 0x185e1ce81e50695 0x199627b81070a46 0x19a414180bf01dd 0xbca09ac137026a)) (q (w 0xc0416085c30b9e 0x6cc334828f121a 0x98c1b481bb036e 0x77433381350266) (w 0x6ce09b85d30c5a 0xfb41fc83ad12d1 0x19b40dd840f0822 0x115c22241b78cf6)))) (q (q (q (w 0x260401086790cee 0xc140db867f0ace 0x19a4335890d05da 0x98c15781b3051a) (w 0xda43408133026a 0x4e409b85070a72 0x199c33a85d30c5a 0x99a09ac3c903ba)) (q (w 0x7743338133026e 0x191c08f81350136 0x4ce33885d30c5a 0x4ca09ac1150625) (w 0x3ca099c6730a5a 0x1e6a09bc28d00d2 0x26c3bf4139855e 0x6de29787b08367))) (q (q (w 0x1782014c0290665 0xcc42ee41bb8662 0xda6198837e83bb 0x221a1bfc3310831) (w 0x15a425c441989b2 0x12e62b38980888b 0x21ea2c4c4570b11 0x159c49c45cf8486)) (q (w 0x177614589408ba7 0x12922f0c4571105 0x11c41da44a587fe 0xbae2b582ea876b) (w 0x253a170c56b05c1 0x14d44b244718a5a 0x191e29288ac8c5b 0x2392333c5351285))))) (q (q (q (q (w 0x11fc4a646698ad6 0x19b609188408cd7 0x229a2eec2590bb9 0xffc43b467188b6) (w 0xe161c183848ce7 0x19b2334c5250cd1 0x50c3bf466d85ba 0xe4c1cb81048ceb)) (q (w 0xfcc1fc8378820b 0x19de23c88f4872f 0x18d43e381390c39 0x185c083413988da) (w 0x23c43e87a68c2f 0x99c13181eb052e 0x92c3d882830312 0x19e6099816b0a66))) (q (q (w 0x19e40c481d104c5 0x99a33cc16b0496 0x1ad412586790026 0x19ee1b485068cf3) (w 0xdca33ec14904cd 0xe4c014467f874e 0xf744aa83968053 0xf9a1c9c1330f8e)) (q (w 0x14c41aa83d10186 0xa5c14c827e8d03 0x1e6e1aa84408d13 0x324072479d882e) (w 0x1fce393889a8f4f 0xf6a3fbc5691231 0xd6c3d2480f8a02 0x4cc48083e10186)))) (q (q (q (w 0xcfc24e84268f4b 0x94c14148418a02 0x161c055484b8196 0x3ba439c1330ade) (w 0x73c0a748778516 0x21ee2ce814e90f3 0x199a443c0bb11d5 0x11b4394489b8192)) (q (w 0x14bc35c48a788e6 0x1eb440948ad8a5a 0x35c06a86108f5b 0x114c24988069027) (w 0x3c30948078a6e 0x184e313800d0016 0x32406580cd10e5 0x23961f5840c9187))) (q (q (w 0x23ae0f481f309c1 0x3422f1c0a70bc5 0x23ce140827f0062 0x103a2afc24d0abd) (w 0x15ba47ac4110706 0x4cc003456f8266 0x15ce0998572800f 0x15fa415c1331055)) (q (w 0x4cc2ba457f8266 0x15ee099857a8aeb 0x16ea2dcc1330b71 0x4cc2da45bb8266) (w 0x15e609985788b6b 0x6fa2d8c1330b61 0x4cc2c941bf8266 0x34e09980d28b27))))))) (q (q (q (q (q (q (w 0x21ba447c133111d 0x4cc448486f8266 0x216e099885a9123 0x232211bc133046d) (w 0x4cc37248c98266 0x240609989488dcb 0x2552329c1330ca5 0x4cc4b0490d8266)) (q (w 0x15ec2d681728267 0x24662e085ee8b5b 0x168a495c57b0b71 0x184249cc14d0af6) (w 0x1c74007800b001a 0x250e2bf83789283 0xc3c18982ef01a5 0x1dbc1cc860e9293))) (q (q (w 0x252e16b8525057e 0x150c3fd85090ab1 0x7940f18106929b 0x99400c893883c7) (w 0x24341b441e584c6 0x1de249cc35506ae 0x6fc07047798ae6 0x253e047887281c3)) (q (w 0x20524aac33d1285 0x324140481582c6 0x1a5a4b0c24b0a6a 0x11bc4b2c737047e) (w 0x3bc320496788ce 0x208404d80a7017e 0x11cc4b249698eaa 0x13dc39d496588f2)))) (q (q (q (w 0x25ae24883f107f6 0x25be31382430e6d 0x3aa01ec03d03bd 0x1ec405f81850366) (w 0x6ce024824b0502 0x63a4bac47b0899 0x67c48a49798286 0x112a0cfc4950926)) (q (w 0x1254249844d008e 0x25ee05c865e922b 0x9fa4bec16b0319 0x25fe295824b02d6) (w 0x20224c0c1430fe5 0x29c07248098276 0x261e1fd88fc9307 0xf2426449899282))) (q (q (w 0x263638187111317 0x9ca4c7c4a30b25 0x50c356828912f6 0x264610481890276) (w 0x14242ad82dd0cbd 0xbec248856911ce 0x1c724c9c4970926 0x1cec24d84e3077e)) (q (w 0x8f430982091326 0x265641087029327 0xcce21b80270665 0x189a4cbc5370ac9) (w 0xdcc34b805b047a 0x25ba02dc9651062 0x16a1ddc3b90776 0x125c4cb4831877a))))) (q (q (q (q (w 0x263439782fb0926 0x8f4418861292df 0x11c4381483186fa 0x149c199826c9333) (w 0xcce24a849106fa 0x1ab405387a71151 0xc7418c87030666 0x4ec36184e9090a)) (q (w 0x183c4b7805f031e 0x115434b820906fa 0x20c41a688068667 0x13a439b8333032e) (w 0x25bc24a81c90386 0x2634397837d0c1e 0x1ab406482848667 0x14a4361826f0e22))) (q (q (w 0x58c0c885090a2e 0x16c1a684510896 0x8fc3098737077a 0xc6424a8493047a) (w 0x1cbc4b78333063a 0x16e1be860f131a 0x9bc21889810d59 0x4ec226874d0a12)) (q (w 0x17c0c6818f02c6 0x8244b2805b0d2e 0xc6424a84910926 0xdf4307896f063a) (w 0x16e199898d0e5e 0x15c218cc91502f9 0x67a199c2830a0a 0x1244219842f0a12)))) (q (q (q (w 0x1744bc419f892a 0xdf422a847b0fe6 0x15c62848430890b 0x4ec0a1844d0e4e) (w 0x124c0c6818f02c6 0x10ba307c4950922 0x70c0afc43102be 0x20a2418c4950922)) (q (w 0x26343978493092a 0x10c428483189053 0x4ec0a1896f8e4e 0x82441481630312) (w 0x8fc34b8491038e 0x20a624a898d0e5e 0x142418cc3190899 0x20a44b387271062))) (q (q (w 0x1cbc12e81c7047e 0x20a62498495131a 0x15c24b3c3c90e05 0xd34228844b0322) (w 0x67c19d83bd06de 0x1cbc24a84910926 0xdf411e8613131a 0x15c629b88e6833f)) (q (w 0x25940cf89930fe5 0x67e1be88290e6e 0x6243da813b12dd 0x1a5c24881c702c6) (w 0x9ec4cc47b5892a 0x11441a685290366 0x125422687110d86 0xdac30e41b38926)))))) (q (q (q (q (q (w 0x156c39d849b09c6 0x98c15781b3063a 0x1fcc12589910286 0x1d3428488310d86) (w 0x4c430787b5089a 0x25940cf8697048e 0x70c10488290e6e 0xdf40e38493092e)) (q (w 0x263439784950922 0x1c0a0cfc25d00b6 0x121430941b38142 0xc744cb44858486) (w 0x1cbc17d8493092e 0x824242431d931a 0x12164c6872f06fa 0x153c075809b0cdd))) (q (q (w 0x1f5c271840d0092 0x1cec4a088d50776 0x14dc40388e7069a 0x121439b82470262) (w 0x71c24981c30412 0xbec24a837d0392 0x115402d898d0e5e 0x1b0c18e8697033e)) (q (w 0x1cdc4c48702863b 0x1594473856b0e76 0x11241be8493092e 0x67c4c6872f063a) (w 0x32c1f2431d85f6 0x126c2b8873a8777 0x8f430983bd09c6 0x8fc39b820908aa)))) (q (q (q (w 0x67c18e847d0fe6 0xbec4c6872f06fa 0x1eec361419f8926 0xc763818711069a) (w 0x16c0cf897b0d59 0x3ac18b826c8893 0x1a5c0c4813b0892 0x5f4021803b08aa)) (q (w 0x114c2258163032e 0x67c35682890a6e 0x82424a81c70926 0xc744c6872f00b6) (w 0x125424983188087 0xf8202dc537038e 0x1bb4439419f8792 0xc660b18806862f))) (q (q (w 0x12540e481c31096 0x4e415c873a8893 0xf7422483170c6a 0x13c1a0852f0792) (w 0x1154388805f00ae 0x1c9c36186d509d2 0x70c122805b08f6 0x10e34b81c70086)) (q (w 0x72402183190319 0x1a5c22a8209092a 0x1c42021c1c300b6 0x14bc021834d033e) (w 0x10c2021c7030d86 0x7240e387270eee 0x201a02dc4950922 0x4e624a81c90386))))) (q (q (q (q (w 0x124c09c819712a1 0x10e18e8043092a 0x158209cc3d107c9 0x148c1e4842f0be6) (w 0xabc15c873b0e06 0x65e24a8491092e 0x16a0cfc1550ba9 0x1cba02dc7270a4e)) (q (w 0x1c444b380430992 0x9cc05c82e88087 0x9160e481c304de 0x2032137c5730b1d) (w 0x5ac38882e986aa 0x33440e43178d86 0x228c381431986ba 0x11260b582e8863b))) (q (q (w 0x1752242c1150621 0x35449044e98162 0x16842da45298162 0x16862dd86088b1f) (w 0x164a2f9c13b04c5 0xfec3ee44c5898a 0x117c06f83e28c1f 0x197a06fc3b906aa)) (q (w 0x3243a4445f825a 0x16e02d86968c27 0x109a3a6c3fb116d 0x98a213c42b11a2) (w 0xd0441d4777849a 0xfdc17a47b5814e 0x15e42fe42f58682 0x4fc10a818e8fbb)))) (q (q (q (w 0x179e2f383c08fe7 0x20360a283470855 0x20760b6835d0b11 0xec419f88970825) (w 0x20a602f8374867f 0x20c62da81690ae9 0x1b0c468c0c90e85 0x208406d87549243)) (q (w 0x10441fa883c92cb 0x31c2bf496f881e 0x248438149798186 0x2082320c52d0c82) (w 0x190438849218192 0x13840e984da8c83 0x262619d87969303 0x17062e085ef0801))) (q (q (w 0x10da2f7c3f90825 0x263624a84910a46 0x324017802d0665 0x215642a87028667) (w 0x1cba4bdc97b0c81 0x1e424c8c37306aa 0x2024393499380c6 0xd54263818b06e2)) (q (w 0xf4229872f02d6 0x12424a84910926 0x11e4236805a9013 0x2e443b405b88aa) (w 0x26661a0863490ef 0x266e320811f0cbd 0x4ca4cec4fb0885 0x640a1813d0366))))))))) (q (q (q (q (q (q (q (q (w 0x1bb4243866f04c6 0x1c0a0d9c24b0a5a 0x26c3a2898d1312 0x77a3a2c6410386) (w 0x1c0a4c4c44b122a 0x230c4b9495f92be 0xf243aa83d90036 0xb8c2b0870307e2)) (q (w 0x1bb424884970cbe 0x25ce35685250d86 0x265c224c4490e5d 0x1b0c2968493092e) (w 0x4342038102931b 0xabc088865f06fa 0x2634176830d0622 0x25ec39b856d043a))) (q (q (w 0x139c04444078daa 0x20240ef804109cf 0x124c0e18807089a 0x1b0c02184950392) (w 0xfc27340418a6e 0x1040be803b122a 0x1a5c02181c70a6e 0x25cc4af873a807f)) (q (w 0xfec3e340418e3a 0x259c381872709cf 0x40a404c71d0a4e 0xe9c086840d07e2) (w 0x202401f84ef132e 0x10c2488493092e 0x190408f871d12f6 0x14b408b86270892)))) (q (q (q (w 0x197c157871d0d86 0xfe38e831d0d2e 0x4361fe83b10825 0x1cec356803f0081) (w 0xf14045403f92e6 0x17fc06b85d500e2 0x197c313852900d6 0x10c1be8111022e)) (q (w 0x106320828b0e3a 0x35406b819f0489 0x15942ff85090a2e 0xc3c11082ed0c4e) (w 0x25ec24984970626 0x67e320828b0daa 0x9b4393813b10a9 0x1040cf82af1226))) (q (q (w 0x15b44bd86970516 0x1cdc4b9873b080e 0x1c7436a86ad0c82 0x69423f817e8083) (w 0x35c2ea8155035e 0x1ac2ff8529033f 0x71c08b865f0c4e 0x1904145871d0086)) (q (w 0x17fc06a819e848b 0xa2c02181c700d6 0x235c38e419f8c82 0xc761fe83b6838f) (w 0x9140cf81c70c4d 0x1b54020803f12f6 0xb5432f403f8d5a 0x10c17d8127063e))))) (q (q (q (q (w 0x1ab401f86410512 0x1d1433a8726807f 0x6ca020c6970136 0x1b0c18682ef05e2) (w 0x24d4077419f807e 0x67c1258641060a 0x266c12e828f0082 0x1a5c10e865f0d86)) (q (w 0x14b439b86d5007e 0x1cec15c819e8083 0x1cdc36a821d007e 0x10441d683968367) (w 0x1c743768487081e 0xac417887030b76 0x1041898311056e 0x121c36a821d0366))) (q (q (w 0x1cdc34b803f0d86 0x253416e84088083 0xdf42498569064a 0x15d20d9c0430922) (w 0x212c33381c7819a 0xede42e871c848b 0x190406c83fb0159 0x21642aa43c58e3a)) (q (w 0x15fc2c383c5081a 0x212c33380cd0ade 0x1c7429686ed090e 0x114c1a687d6878b) (w 0x5ac0c2872f0a6e 0x98c0a083c502c6 0x92c24a84930cde 0xff638e803f0d86)))) (q (q (q (w 0x216c10781f7076d 0x1440c743b7890e 0x15ec08c8141043e 0x5942d885b90b32) (w 0xa0413f80cd0196 0xff415a82bd076e 0x190406c86ed090e 0x1b0c01f824b0a5a)) (q (w 0xedc21c85ba80a3 0xeb41bc82b5057a 0x104447a83fd07ea 0x14b43768487081e) (w 0x1c7401f86c30496 0x49c0d9873b00a2 0x1cdc020830105f6 0x16d2020c6970c82))) (q (q (w 0x60c12287b105de 0x67c0a0813d0416 0x14b4376848704c6 0x14601f86c30496) (w 0x1c0c2b3896b12d1 0x14415782b90e76 0x97436a828f1336 0x10438e803f0d2e)) (q (w 0x265c18b872e80a3 0x124c24b82fb0ad6 0x10602086970a5a 0x67e18681830f61) (w 0x2652020c04100a1 0x240a028c6c304f6 0x9142da821903ae 0x121c17782f100a2)))))) (q (q (q (q (q (w 0x98c00c852d0dda 0x1b0c125871d04ca 0xd141c64051807e 0x177c1cb883d093a) (w 0xf2428384cb0a7e 0x5cc03680ad082e 0x16a42c285870b72 0x15bc2bf857b0aea)) (q (w 0x33406581e50ae6 0xa0410c82210422 0x121c028830d0f62 0x14b432080d90dda) (w 0x98c00c80410302 0x1b0c125871d04ca 0x14dc4c44051807e 0x1b624a849308fe))) (q (q (w 0x16f40e781170445 0x9ec2b9830d061e 0xba40b887490196 0x1cdc036872f02de) (w 0x994131801900a2 0x1b0c125852d0dda 0x1c740208181007e 0x15ec05483da80a3)) (q (w 0x132c2dd85b9072e 0x1c74376848702de 0x3c2036c3c90496 0x201c4a8819b033a) (w 0x2fc065806d0e5e 0x208408f862d069a 0x1c0c32f83c90f76 0x70c02882b70562)))) (q (q (q (w 0x190424a81c90926 0x10401f86c30496 0x1cec2b4878880a3 0x1b63208043078a) (w 0x189c40383bf1321 0x694024806b007a 0x7240e1806d02c6 0x1b541468043092a)) (q (w 0x4ec020864100a2 0x1c7413282630032 0xf601f86c30496 0xfe32080430f11) (w 0xf4157845f063d 0xa3401f856b0e6e 0x10c02886d505f6 0xc6201ec0410c82))) (q (q (w 0x7dc221403f82e2 0x60c131404183de 0x146125830d0f62 0x1b647980070b21) (w 0x138a0cdc3fb0aa9 0x19e40c5419d83b2 0x20e20d9c143082e 0xd043b841c38682)) (q (w 0x2dc27441c98f8e 0x45c49142238c82 0x1404130842a848b 0x1ec218bc7c71212) (w 0x694176831982c6 0x1dfc157813b063e 0x1b0c297824b04ca 0x10c04d822300ca))))) (q (q (q (q (w 0x88e320812d051a 0x1a5a01ec03d0e21 0x1c9a1c6c03d08f2 0x1dfc1328423032e) (w 0x2e41ee86ad0496 0xf422a86410136 0x254439741978792 0x125424981df08c2)) (q (w 0x1e421d6c03d08aa 0x19040cb83ad00ca 0x65e3618711071a 0x15d202dc05b0079) (w 0x65c32f438d8152 0xeb609d877e832f 0x13b21dbc4790079 0x3ac39b806b078e))) (q (q (w 0x16c356822308e6 0x12441be8493025a 0xa3401e84550086 0x197c32083b70d2e) (w 0x1c4447b81970daa 0xd40c6403d8e06 0xf84019894e8087 0x1ad41e4852d1042)) (q (w 0x4c0a2818e80b7 0xa5c0ea85b8832f 0x6340c7857b03de 0x37406383110626) (w 0xd741f3422381b6 0x11c21bec9790afe 0x5b41ae818d0056 0xa7414c830c82db)))) (q (q (q (w 0x88c3a1435d84aa 0x123c04f80a50a5a 0x14b42bd835d0a0e 0x5b404f80a50792) (w 0xfba0b6c6b5082e 0x225c1ec42a38546 0x16cc2834345868a 0x129a0dec48f037a)) (q (w 0x60c41785890746 0x1804304886d0bc2 0xd76296837d10fe 0xd1404f80a50dc6) (w 0x1e921bec3c9082e 0xf242dc885f07ee 0x2942bd820b042a 0xf2400381bd013e))) (q (q (w 0xede20b809f014a 0xcb419588af0b11 0x20741a2837d076e 0x9741e4852d082e) (w 0xc3c06d874286fb 0x14f41598507053a 0x2941e4857b0b72 0xfb4283429d813e)) (q (w 0x1c0de87a4876f 0xd041ee43c58792 0x5b41fec3c907df 0xff426a837d04ba) (w 0x1bc414e835c86fb 0x87410a820b0e6a 0x20741a2837d02da 0x9741e4852d082e))))))) (q (q (q (q (q (q (w 0x5b61fe809f014a 0x15fc1f3804b0085 0xb0c185404392f2 0x6340ba81b903de) (w 0x1d0c06d80dd0fe6 0xde42e385a907ee 0xd5c1a785750ae6 0x1f1c1c285810f96)) (q (w 0x1ad402183b50682 0x29412e83c90a5a 0x12340de4043813e 0xa761fb88a4837b) (w 0xd3c2bf85eb0781 0xd041c287cb06ae 0x135404f80a5076a 0x10e35a80430436))) (q (q (w 0x6f4111821d0d89 0xf84063832d000e 0x2941e4852d1042 0xb8c1494223813e) (w 0x5b402182228527 0x177a021c25d07fa 0x23d4207839f07e6 0xf24296841107c2)) (q (w 0x31c2ba8007037a 0x1fbc08a83c90a5a 0xa4c37a416d822a 0xcc448786510856) (w 0x364021816d0656 0x29404d830104ba 0xde2021c3fd013e 0x1a120b6c57f05ea)))) (q (q (q (w 0x1aea021c9210086 0x88e1e483db07e6 0xf5c1f6825b0855 0xa8c12a425b8136) (w 0x103c35d429389fe 0x14b4292885104b6 0xa4c283425b8792 0x96c36383f70a76)) (q (w 0x15ec1e2822301b6 0x14b420b880d068a 0x30c021825d0792 0x1b5a111c821018e) (w 0x150c45085610f02 0x214429287630a4a 0x1db4359425b87e2 0x7a40ba42938a4a))) (q (q (w 0x96a151c18b031e 0xf841cb839f0746 0x1aec3e383c90a5a 0x1c0de89790086) (w 0x29429683c904ba 0x208406383fd0186 0x1ee426d86c484b7 0x1acc16a861b0b9e)) (q (w 0xe8c1d280810c9a 0x19cc0b6806f073e 0xa8c09f825b0d8e 0x1c2d48585037a) (w 0x36c06e85730ade 0x31c11183fd014a 0x14b441083e10186 0x10c20e825d0792))))) (q (q (q (q (w 0x15fc02580e48087 0x1744179408192f2 0x2484021416d8b62 0x14b446886850d6a) (w 0x53c0da82548087 0x168c1f682a30a0e 0x17c1a786e50b52 0x25e42b9857b06d2)) (q (w 0xcb406380c30192 0x20820dac38707c2 0x6f40da42238e7e 0x31c06180c9000e) (w 0xd0c003c3e1065a 0x14f42a941b586aa 0xf6c0da83dc837b 0xf2429683e104ba))) (q (q (w 0x6c40ba41b59042 0xa8c43c814f031a 0x16a42d183550363 0x29406e85730af6) (w 0x324021825d036a 0xcb441080c70186 0x10e1e4852d07c2 0x1e1f08355000d)) (q (w 0xc9206ec4db0e69 0xe241ec41b58412 0x96e2a0850684ab 0x15ec2d485a30361) (w 0xcf41bc42c38ae6 0xc2e08a87ee85e7 0xcc60c588790319 0x1a121a2c5cf0e69)))) (q (q (q (w 0x10e021835d8192 0x3961f3836701c9 0xf721bec01701d1 0xd74072c3c901ca) (w 0x14b4021874286bb 0x20040f7830c8087 0x97c2dc822301a6 0xddc1f68507049a)) (q (w 0x6ec04085f10802 0xd54151813d0af6 0x30c1b385730b52 0xe1c1f0832d018e) (w 0xf741ed80070192 0x20629683c91042 0x122424788d30da5 0x2041fb86e50447))) (q (q (w 0x20841fe8007069e 0xe1c29683e1065a 0x2061e483db07ba 0x6fe16081bf0b91) (w 0x1acc18482690d49 0x5c00e8881031e 0x3241e483dd0102 0x29c34e40819042)) (q (w 0x2084064808104bf 0x32434e40818086 0x93416043859042 0x50c3f5826903b2) (w 0x172c18083850bc6 0xf8419680c30af6 0xf2441080c70a5a 0x6340f88082874b)))))) (q (q (q (q (q (w 0x141c12685b9041a 0x1bc08e837707da 0x6ec151813d0802 0xd9c074835506c6) (w 0xc0406483a5000e 0x16644bc85f10af6 0x15bc2c285730b52 0x14b41f0832d0186)) (q (w 0xf741c38821018e 0x1b92003c3c907b6 0x1c1fb834f0e36 0xcb41ed83dd070e) (w 0x97c1e4852d07c2 0xc7a003c8210192 0x9a415782fb0522 0x740c782090d3a))) (q (q (w 0x14c44083dd0222 0x3240408007014a 0x36402183c91042 0x136c16e8344800f) (w 0x1b4c39c865d0c4a 0xde2037c4890916 0x2061968979069e 0x9340e881e9037d)) (q (w 0x1fac134818b031e 0x44c0378081003a 0xd9c07481150816 0xf741f983f907f6) (w 0xf841c280a707b6 0x1c1e4852d1042 0x51c13440078086 0x14b41ae406f856e)))) (q (q (q (w 0x10c0038683014e 0x134c17f87fa800f 0x252c32240438a6e 0x10f428340818c5e) (w 0x16742d581b08107 0xcc208ec5b70bbe 0x6c20f8c50704f2 0xdfc1b4859d0b5e)) (q (w 0x141c1f6811c8363 0x25616180950362 0xda42d183ed03e1 0x15fc2bd8379023b) (w 0xd9c1aa80950196 0xe1c35a83c9069e 0x15f406741b18066 0x20841a181b0819f))) (q (q (w 0x6c61e4852d07c2 0x6f20a7c14f0311 0xd3c4a141f18566 0x6c41ee420d8686) (w 0x6c61fe83c907b6 0x8342bf857b0239 0xd541b383c90686 0x4761c380330196)) (q (w 0x97e36382930d39 0x2132198c41b1045 0x1c6c0d84345843a 0xd6c0b385928363) (w 0x159c3c6864c82cf 0x87436386c50a86 0xd7614d850686b7 0xd3c1b3811d0129))))) (q (q (q (q (w 0xe1c1e484c90686 0xf8435a83410066 0x25641083c90a5a 0x9e409d83670315) (w 0xb8c12486c104ea 0x197428385250172 0x123431f86ab0e72 0x6c41fd8095091e)) (q (w 0x20841ed83dd07c2 0x25600383c90a5a 0x63a08ec0131131 0xdd20d8c0130032) (w 0x1c7a1bbc34f0bce 0xdfe32c82e31142 0xe16247848d0a0d 0x1c841ff83f706ee))) (q (q (w 0x86c10e827906fe 0x4c00c81b10316 0xf5c1f886b500b6 0xf2429683e11042) (w 0x25400386cd0d76 0x3e420d880686ef 0x21ac08181e30d9e 0x15843688499023e)) (q (w 0x150c292885102d6 0x18cc36c86b30c9e 0x14b41f0834d0136 0x1e321bfc1630792) (w 0x150c31586430ace 0xe7c1d184da874b 0xf06144891a876b 0xf1609e82b704d1)))) (q (q (q (w 0xff609e81d104d1 0x10b431a81d90581 0x6c1a082c2880f 0xd9c1aa82a28587) (w 0x59c2d582a28827 0x1b120b3c18b0b6a 0x137a21cc7d30ea6 0x10f6107818d03e6)) (q (w 0x11ec266841b12a1 0x1ad40a087788887 0x1ad43bc44498066 0x34a22fc03308a7) (w 0x117c00b818f019e 0xcc2248267049a 0x224c21c86c6819f 0xaac12685b5087a))) (q (q (w 0x6ec1f683f70a0e 0x18041aa820d06c6 0x15fc2ba857b06ce 0xf240a08143027a) (w 0xaae1c383f10d6a 0xf742b985a90825 0xf2429683e10066 0xfdc16044139042)) (q (w 0x7a42bc81670b86 0x5c0c5818f07fa 0x99c134824d0826 0xe1c35a80cf0556) (w 0xf8401983db07ba 0x33e41083c90a5a 0x12b41b184e30e3d 0x1af429184370932)))))))) (q (q (q (q (q (q (q (w 0xfb428384150676 0x50c09d86c70792 0x16da0b3c20b0572 0xe1c20085ed069e) (w 0x16d41aa81dc8557 0xaac1f681670a0e 0x1ad41e482b10572 0x6ea0b3c13d0286)) (q (w 0xd3c1aa81dd8bb6 0xaac2a6850707fb 0x148c3b142ab870e 0xfdc36386b30d7a) (w 0xfc435a83c90556 0x176c12d4413855e 0x104a12dc34f07fa 0x99c132814302ce))) (q (q (w 0xf6c1ee80cf049e 0x1b041e4852d07c2 0x177a067c007012a 0x1dda0b3c3ff07ee) (w 0xddc3524413856a 0xd541b382c286ef 0x1ad405487788587 0xcc067808f000e)) (q (w 0x20841e4852d07c2 0x8741c185e8886f 0x6c41ba82a30436 0xf6402d80130032) (w 0xf241a783550586 0x23c22942a38d6a 0x14b41f080330587 0xa8a21cc8210792)))) (q (q (q (w 0xcc067808f000e 0x20841e4852d07c2 0x16bc0ba42a3886e 0xfdc1a7835506f2) (w 0x7a41f8825f07fe 0x6c4360818b07b2 0x10e4009801b0032 0xcc06780070d6a)) (q (w 0x20841e4852d07c2 0xeda067c2a3086e 0x50c1c3820d0376 0xe143bf83db07ba) (w 0xd5429683c90496 0x1ec40c283748377 0x1004177838304bf 0x24e428383ed0bca))) (q (q (w 0x17c412583c90286 0x5942da42a387ae 0x7d40fc43878312 0x4cc06982f102ca) (w 0x141c19e820d0a7e 0x6ec151893907b2 0xe141a783550956 0x18242bd852d0792)) (q (w 0x4f40a1824b0afe 0xfb414d85e483eb 0x2a40a0877e83f3 0xffc2bd81ba87ff) (w 0xc341b388428377 0x984151821d07b2 0x15fc1e4852d03ea 0x32c06681bb07fe))))) (q (q (q (q (w 0xac4069838683eb 0x34e1258263056e 0x59c2ab825506f1 0x34c13081f5053a) (w 0x14b41e4824b070a 0xffc2bd85750afe 0xd3c06580cd0376 0xe0c150825e83eb)) (q (w 0xf5c1f684010bca 0x7ac0c642558be2 0x14fc09981650f62 0xf641b3833d06f2) (w 0x92c1e4813d04aa 0xd9c0c74255869e 0x7e416083d903a2 0xf2412a82630536))) (q (q (w 0xbcc1ec42558496 0x141c12a81670a76 0xf2412583851272 0x63a12ac34f0b8e) (w 0x10641ba425f9022 0x1a24254825f030e 0x76420383d30372 0x266430e8167111a)) (q (w 0x9540a183410f8e 0xe141a7835503ea 0x180429683c90496 0x15d42e3857f0c12) (w 0x32c06681bb07fe 0xa8428341b98d6a 0xf0435241bb84fe 0x16a0fac63b0d9a)))) (q (q (q (w 0xf840dc8095000e 0x33c41083c90a5a 0xf64180837684ab 0x6e404a82550036) (w 0x33c410852d07c2 0x2fc00381f50792 0xf840dc80950136 0xf2406788210a5a)) (q (w 0x6e64ad83d8819f 0x93c12d835d04c9 0x7d61e483fd041a 0xe1412ac24b0d81) (w 0x24340fa83dc84bf 0xf241f983f9072e 0x97c0dc81f5869e 0x14b41f080330d6a))) (q (q (w 0x6e2150c3c91042 0x14b41f082a107f6 0x1aba150c0cf0792 0xa8e35386b11222) (w 0x102c283829b1291 0xdd412d83fd0bb6 0xd6c13c8385069e 0x62c1f0821d0546)) (q (w 0x16c0098019031e 0x1ad41e4852d1042 0xfe41f983f1000e 0x2541eb80cf07f6) (w 0x4b4331425b8542 0x20414483290f5e 0x224c151837f10ae 0x63c104818b0792)))))) (q (q (q (q (q (w 0x20cc02d80130032 0xf5c003805b0026 0xfc412d82a1012a 0x16a040c0cf07f6) (w 0x96e1e483d90036 0x2041508095000e 0x15d406987788103 0x14b41f080330af6)) (q (w 0x34e35a88210792 0x1044270821f0231 0xe7c1d181d907a6 0xf5c1cb861d0c6a) (w 0x166c486860107f2 0x28406986b50aea 0x208401983ef0152 0x21c41e4852d07c2))) (q (q (w 0x33c04087c70286 0xf2427383c9000e 0x1042069c081019e 0x24c15282c50612) (w 0x169c2e6817504f6 0xe7c2fe86010b2a 0xcc434886d1122 0x1b1a0bac1d303d2)) (q (w 0x9e632686b30fee 0x17142d880931129 0x9ec08c85990b2e 0x87c26c841104f2) (w 0x105c24c8175043a 0x7a40e9850309f6 0x65c406886b0316 0x16c2c080130032)))) (q (q (q (w 0xfc41f983f907ae 0x20406780070d6a 0xf8441080d3012a 0x9b2049c3c90a5a) (w 0xd1c02d41758512 0x204003809307b2 0x16e1e480d3012a 0x1c02d83fb04b5)) (q (w 0x1e0698095019e 0x16e19e83570419 0xf9a040c0490319 0x13344ba40938196) (w 0x111a04ac5370836 0x11ec21740cf82d6 0x65e06587e081a7 0xbda069c41b01a5))) (q (q (w 0xf40e5421f807a 0x9e601e82e48397 0xb9a14dc03d0fc5 0xf416c42a1807a) (w 0xb0601e8836854b 0x2a162c03d0f51 0xf4336400b807a 0x8ae01e822a85b3)) (q (w 0x3a006c03d0019 0xf4323400f807a 0xb9e01e866885cb 0xbaa11cc03d0471) (w 0xf417042eb807a 0xbce01e883485c3 0xb22094c03d0251 0xf415342c9807a))))) (q (q (q (q (w 0xbde01e877c854f 0x8ea1adc03d0cd5 0xf42a2423b807a 0xd9e01e84b086bb) (w 0x6ea01ec03d0fa9 0x1ad443941bb84a2 0xdfe2a8873886ef 0xe0e066835707cd)) (q (w 0x16e21c3c0d50bf5 0x60400343c185e2 0x207c4058556800f 0xd042c043d38936) (w 0xe740f1834a87fb 0x78e08388a10ac2 0x78a1a5c00f0bf5 0x47c17185430a4a))) (q (q (w 0x15ac38f41e38172 0x1006125862c873b 0xb4c10f4407921a 0xc8a169c3270652) (w 0x8c4150840b843e 0x87a169c2d3044a 0x106619183290462 0x166c2da82130231)) (q (w 0x87c17b831e8233 0x106416582f68427 0xa342b481270f12 0xb861708784886f) (w 0xb2c10f82f7064d 0xb2e2b4841905b6 0xb8616b856905c1 0x101a20cc5090ef5)))) (q (q (q (w 0x17cc21944078792 0x10e62aa849909fe 0xf9a21ec2b90aad 0x25e4073857f005e) (w 0x14b41e48115013e 0xf9e27f8262813f 0xd2a224c47d125d 0x7921a5c00b001a)) (q (w 0xae44b18263084a 0x284200824b087a 0x114e1e483d907b6 0x98c0f281cf0619) (w 0xac415b85b888bf 0x18ec05386a4890f 0x124e1f385548923 0x12b42194425884a))) (q (q (w 0x105c21544958902 0x190c05386ae892f 0xbfc17e81ca8957 0x12c608f865885ff) (w 0x132e08f81250c29 0x27a26cc11f01dd 0x4c419409f814a 0x193c48981e289bf)) (q (w 0x139e3b788510d0e 0x139a274c11f0c91 0x139e3b7864f0172 0x13b629381570891) (w 0x14a605880b70c21 0x14fe11482350395 0x39629680c901c9 0x1de22a0c59d0299))))))) (q (q (q (q (q (q (w 0x103c00d803312ca 0x23c1ec829f07c2 0x14b41e488210eaa 0xfc414986c6853f) (w 0xa4e14f869d07f6 0x27c4bc837d07b9 0xe7c1cb409f8792 0x18c408a809f0822)) (q (w 0xa4c41083e1065a 0x27e29683c9053e 0xa4e1e487c30c61 0x14b41f080c70419) (w 0x1ad41ee80c30792 0xf2431880a71042 0x27c14983f907e6 0x30e05482c2813f))) (q (q (w 0x836296834103e9 0xf6a0dcc3c90371 0x253a12dc3c904b6 0x1e5a149c3d709be) (w 0x19141d2829300b6 0x96c1f883f307f6 0x33406586b50c5e 0x27c1f089211042)) (q (w 0xe5a12dc3c90a5a 0xa4e35a8407069e 0xfec149820d0f2d 0x3341f0825b0372) (w 0xf2404f86b51042 0x444077409f8a5a 0x2fc3aa809b081e 0x1c3b981b99042)))) (q (q (q (w 0x4b4326425b81b2 0x3643b986c70596 0xfec35980070d0a 0x25741ec425b84b6) (w 0x1a62149c52d0792 0x239c26084e509ba 0x1d8c24c82090a12 0x15a416e87f7064a)) (q (w 0xfc41fd869b0c92 0x1a1c17d81270526 0x6e214fc09f000e 0x7e428341b9851a) (w 0xe4a0fcc57f0842 0x7d60fa834f041a 0xf8433188770d62 0x2fc0668437024e))) (q (q (w 0x1ad429683c91042 0x96c14f81b907f6 0x134427741b9813e 0xe3c16782c50a7e) (w 0x150c25985590ab6 0x1c273420d8a4a 0x14b41e481f4853f 0x14b41f081f587f6)) (q (w 0xa7c34f83c90802 0x96c1f883fb0db2 0x6e404f86b50526 0x99433e81f88373) (w 0x186a0fcc3dd04ce 0x4ac3628411077e 0x1e3443b85670222 0x193405f869d0a86))))) (q (q (q (q (w 0x21da095c6c70d0a 0x198c358825b823e 0x17d214fc0bf0d36 0x25c430c8071001a) (w 0x41c25b869901ee 0x78c2b085670206 0x14943c682e30172 0x150c324868309d2)) (q (w 0xb3e02d83dc83c7 0x105c24c835b0d51 0x21cc00c842b085a 0x1f3c1f886b507ae) (w 0x1abc15185670ea6 0x32c1e483e10066 0x4ac14f81e304b6 0xa4c1f8800707f6))) (q (q (w 0x208405f852d01b2 0x21ca151c09f0372 0xcc35a83d709be 0x4ac06583c907c2) (w 0x36414983f107f6 0xb3c41080070a5a 0xf241f086b50546 0xfec09580cb07e6)) (q (w 0x2084296829307e2 0x42095c007013e 0x834005800f001a 0x1ac07840118ace) (w 0x19844b884cb0c2a 0x192c14585250022 0xa7c2a181e30256 0xfc441080bf000e)))) (q (q (q (w 0x27c0dc829307f6 0xf84019829303ea 0x14b41e486b51042 0x18ea04fc6bb0023) (w 0x4ae008809f1242 0x1c347825b0cb1 0x440958821017e 0xf820dcc0110d4a)) (q (w 0x2e433141e3869a 0x83649086ba83eb 0xfdc28384210555 0xf6c1ee83e10a9a) (w 0x1c8404d877f04ca 0x92c09382cb01de 0x1b3414688f70d76 0x1a3c371852d0792))) (q (q (w 0x364061425b800e 0xf74127805a8187 0x93e14e83c904ca 0x30c229834f02cd) (w 0x93c04780a90aea 0xcc00386e30572 0x14a403280f08187 0x51c131416781de)) (q (w 0xef4483424f856e 0x114438f84c10527 0x66438c862312a6 0x3b41aa81a300d6) (w 0xd34003868f0136 0x15fc33d41998962 0x16c00e835507da 0xf6c1ee877f03f2)))))) (q (q (q (w 0x196425881670332 0x30c04f824b0196 0x208405f83e10066 0x1b8c347812b04b6) (w 0x44003852d0792 0x84418840118372 0x7bc0b9405b85e2 0x30e4258197013f)) (q (w 0x40c095c0f90425 0xe6c11e807682cf 0x87c0b380ff063e 0x35c07540778256) (w 0x1204275412b80ca 0x59e35786a70eb6 0x3aa0ccc34312a9 0x7e604d81b98962))) (q (w 0x532109c1d709c5 0x1b04008425b83aa 0xd042768724853f 0x122c296879b0e5a) (w 0x1c0088695091a 0x2a38676 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,57180443811881),(5,1671301),(6,1671303),(7,1671315),(8,58281096306773),(15,846777897163235461),(16,9445872513900143747260),(17,125355601207437),(18,108313439240333),(20,14832672933),(28,828750302635262087),(30,1040433780048076967),(31,4353900032387388465159),(32,4353900032388126728239),(33,140754468790447),(40,35665710034617308832768041),(44,184665178586120209),(45,508942495712141344),(54,19607857388480248734228877926404767748),(55,454899300049461268),(57,62870636653085369849487496),(59,3914970574576477838235788184289412),(62,11208360079),(64,617050326775963686),(65,36876591429803774273183794),(73,4353823459647710224403),(74,132506655170726),(75,12081062043),(79,10847144917140509089798),(87,8412530502476195242009),(90,6678428501746964791380),(97,727944410175009867644922912774),(103,35667370430758767548620841),(105,9003096605238333579460),(110,8854932610720404930640),(111,508963389251969049),(112,3910993502292410744876),(114,391859900516605972),(122,463926292258414633),(130,7564052382712339865754),(134,68725986926624),(135,7010469897823791005838),(140,8032114009533835648090066039087128),(142,468396903785209861),(148,7121298999747664085137),(149,6789163015433339699335),(153,10779756650938334606390874889960962898313741484036),(154,436884902009765913),(155,7121204408760111628421),(156,64877024690195),(165,10773132750418941878276),(166,10773348923201055662084),(167,5922721126019523290836145675747332),(175,604186074354943536044875022504),(179,5192886172401683367290121199845428),(182,3910998008641085620268),(183,463906499438460975),(185,10847144907794660253702),(186,7121289988698641997972),(203,531472588946726931),(204,262470492295739758674184388614),(205,563017030140862524),(206,4169432579004164341805),(207,292173496603584993958035791909),(216,468400752277233669),(217,262474724200294771623815618598),(218,9445602264933595349041),(219,34088551882790),(220,6789090952341407989856),(221,4353872999242873102374),(222,68726724984891),(223,37480611406061045989883948),(224,1135011022027219100),(225,56826302738915410263638101),(227,119989097627488584571437060),(228,468429892758446116),(229,12483674284),(238,262474119626695511910847709250),(239,1630342),(240,1080994217999442085),(241,109409326522450),(242,2028404386586195586886435954900998),(248,68726725025851),(250,1135006622168555644),(252,6789090952340602355733),(257,292766963879641105),(262,52782397300761),(265,4169432579003291901989),(271,12953575596),(273,105561505751093),(277,106115355779217),(283,14647012062339038109700),(284,132504104681649),(285,1085467027878158481),(290,436884902143926289),(295,454899300049502253),(298,7181082675),(301,10773348932546904498180),(303,64878367359029),(310,846777897163456660),(311,25994340200031293565616132),(315,6936804533563372576901),(316,139100905914525),(318,34088551759894),(322,531454996156563478),(329,508967238012248081),(333,103915996954781),(334,68725584339004),(335,57180443811894),(336,106115557138606),(337,815208712997871685),(338,106115557081245),(339,77380587633871626241040558),(340,9298023808193998979227),(342,1126003273486475421),(351,1139544861982597308),(352,139101174472878),(353,1992356458997481521156),(354,139100905971886),(356,1153027619828244625),(357,1139516820946231456),(361,9445602261634590777504),(364,77380587377136758049448081),(368,9335137974922451001513),(370,77380587633869974691815598),(371,9335160519309470924981),(372,531481937547288614),(373,1085473625417883808),(377,132506654875825),(378,68726255476821),(379,106115355779241),(380,9445602261634255282336),(383,1564844),(389,436884900734509078),(395,31435797966661147397955637),(396,752166013118111797),(398,563003284902903825),(408,1044962122512515238),(409,4353823444801282973703),(410,109411205955716),(411,1728658),(412,124804368744580),(415,3837377684776531107872),(418,508965588744806441),(420,11953940565911115702276),(421,16913105020),(430,76473561164703735578198173),(431,12027736550504854511622),(432,1135039063399170237),(435,7121289990348714901657),(436,224307217989731),(443,1918569481602930360324),(444,15053020595190753755202),(445,112709740839044),(447,16912310364),(449,531472590288904199),(450,64878367359026),(451,9297848146914723266684),(454,119989023840511190087385094),(456,9445818464106941358256),(459,123314344747336099095494722),(462,141300197097568),(464,4353900032388126875727),(470,90713400713236),(474,508966138500735047),(475,4353873005292334759986),(477,531472590288904211),(480,122105418783589787358388268),(482,292763115857453076),(489,455616643811156761033868877916),(497,5839044630),(499,67623992074276),(500,13429734148748914294828),(503,55531042127892),(510,58830852235349),(511,382836208453361669),(512,391858251249393671),(515,123615875171906914477318165),(517,9445602263833815384224),(521,68723436593188),(524,1112492474403037332),(527,309520677154868823049275588645),(530,37782953708079374922121269),(531,722988418740655753939327975428),(537,1062977070777794724),(539,139101174309017),(540,574473396463276071850569334837),(542,563009333223759925),(545,132506655170758),(546,139103590424749),(548,9003051565391419875492),(559,16616688747296235092697038377055305734),(568,47834460635158),(578,436884902143983641),(579,14905446628856040955950),(584,810731502253547541),(585,563000534983155748),(586,9335137994714465509540),(587,468430992873914404),(594,68726255427661),(595,1648379043718479918),(596,1648378493358686254),(597,8855247886883912065045),(604,139104396042430),(606,9335097462319832735908),(607,9335097462319832473764),(610,18777597050402363529304283675741339692),(611,56631627538470),(612,6912925778),(613,10805780496),(620,828748653367836820),(630,1040457421158785193),(635,1153060608667254972),(636,4353823453049633685526),(655,9002961468658854166676),(660,707149264137011296),(671,132503634845865),(672,14315123785353289572356),(677,4612172464368527114300),(686,1031430430090764457),(687,382838957635182617),(689,382838957366747161),(695,1751936540138848260),(696,1139541563112169662),(697,1769950938648330244),(698,1787965337157812228),(699,414377898519330836),(700,1751958533056086060),(701,1823994134176776196),(702,3318039),(703,1842008532686258180),(704,58830852235332),(708,56631627399206),(709,3318037),(710,83722024154955344087973954),(711,1319612968828518444),(713,262470492037476332793191841836),(719,3219749),(720,1652879341253935148),(722,3350821),(723,3186983),(725,3252519),(726,252559716987521837668862312452),(728,1769972931565568044),(730,1783483730447679532),(731,14352044320389790793794),(732,1819512527466643500),(733,1842030525603495980),(735,14499618272979467206722),(736,307041169819187842248950251586),(743,132504104698001),(745,1139543212245295261),(747,3318085),(749,14942340130748496445506),(750,1031423831812808851),(751,14610298737421724516418),(752,59380540940324),(759,436895898468458528),(763,1026900988382969956),(764,80273342496852),(765,1134987379439861884),(767,6678482547142590365841),(771,1080944183911415920),(773,80273342496854),(774,1035908187637710950),(775,4612122914324849532953),(776,80273342496864),(777,56630687752217),(779,594282856124500891624589729940),(790,391858251249369095),(809,2150098844208105591415719610859524),(818,5192923330250267910396295674830996),(823,32989040254996),(824,495452590638030889),(826,454893802491289620),(827,15436415081),(830,454892702778163205),(831,114905944997896),(832,56630687506451),(858,67),(878,9445818463007429943472),(880,9445818463007362384041),(882,2393586803723266636764592965099524),(883,4353679326865501896711),(884,15301681206),(885,1135039062794535017),(887,125356406022196),(889,138553766936681),(891,62129655119889),(928,6087988553658181394524),(929,64877025206294),(931,563009333223923780),(933,382835107532316694),(934,6789217039383924580437),(935,47832917008409),(936,531458844581601302),(939,6936791011218812985484),(940,84122774044756),(942,869295893421146248),(943,4353927054535982620742),(944,5645379301272462032936),(945,1139544860908855484),(946,8892186424225972928654),(947,13540387581146570522690),(948,869279400746729614),(949,1139544862318362812),(951,139102986444981),(954,1153060609204256956),(959,30240126828564),(961,9445872508951536042172),(962,77380144655278989490192553),(963,6936804533563641110676),(964,1153027619828400281),(965,454896551270432809),(967,833250049474854952),(969,84122639433780),(970,9445872508949925167261),(971,47834460618772),(972,72846340790327503502999688),(973,4353927054535982596183),(974,4353927054535982620759),(975,46733808001044),(976,84122774044758),(977,45633759518740),(979,391843405828882440),(981,32989040255012),(982,37783101313563761207377956),(984,531458844581601318),(985,604186074354943536038968729682),(986,454910295635566617),(987,680108418610380838),(989,47834460635191),(990,62128917282848),(991,16845750444),(992,562985691106377760),(994,62128916791313),(995,55531511914578),(996,114905475416096),(998,184665178586136593),(1000,563000535318700052),(1001,125350030385206),(1003,508960088904769544),(1004,382836208453320729),(1005,563009333223923732),(1006,1643872141999194156),(1007,468427692862652424),(1010,563000536661000252),(1011,508962288934977606),(1012,4169419059958408093734),(1013,382835108740366361),(1014,56630687973398),(1015,22542136057878),(1016,436895898602676292),(1018,648565628093014025),(1020,247720521641435143),(1021,1153060609338491070),(1022,563000534983155732),(1023,508933148923707417),(1025,508960090381361177),(1026,7674638264415596716168),(1027,8523413684433733386406),(1030,3837377684775725506565),(1031,54432000286740),(1033,84122774044768),(1034,9076870067985173766183),(1035,508963937061052424),(1036,4624934140076169162931527503552660),(1037,9076843046387409543207),(1042,1022418282630906004),(1043,9445859000898815402159),(1044,468418346275381273),(1045,262468981064678267941168398340),(1046,131956697014313),(1048,17613609726801645310645872814238875652),(1049,508963939007627272),(1053,382843355748802580),(1055,53332421550148),(1056,508963939276185677),(1058,31434395847458016482033689),(1059,1085473625686278304),(1060,508942496047636512),(1061,531472588476825619),(1063,4353927053985890770982),(1065,563003285440167968),(1067,106115557138556),(1069,3910998008641286946860),(1070,508967238012510256),(1071,68725651284027),(1072,1153027620096835741),(1073,3837386668332527419400),(1074,307042983687519092713074475045),(1075,486445941139406933),(1079,25389877416323669033009156),(1082,68725651152941),(1085,14315123789751604518916),(1086,4353900032388126400519),(1088,382828510462550021),(1089,486445941273698340),(1090,22542136057876),(1091,6789217058628868120709),(1092,9445818460808339390640),(1093,486445941273698372),(1095,168797668150216573936684183442075429158916),(1099,3837377684776262672452),(1101,47832447107097),(1102,35665341045682192544612361),(1103,134702322122836),(1105,68725986992160),(1107,16107995241),(1108,1671254),(1109,9445818439365111021713),(1110,119),(1112,4612194982366664065072),(1113,9261364504478491115668),(1114,1134960438653132854),(1115,6789217039383924539477),(1116,16107798640),(1117,562985690770808864),(1118,8892267488468502978700),(1119,1153058960071073967),(1120,6510207008),(1121,26296571794562482562048004),(1122,292185285143143903719556767776),(1123,4353895502396998729735),(1124,144296838723706290810476723457673614475268),(1125,35667149065323536439697440),(1126,1765472634030112814),(1127,85770296369245),(1129,563017030878896181),(1130,1630359),(1131,6509821969),(1132,6509764625),(1133,9224480056518695600274),(1134,9445872513900143747292),(1135,468429892288561160),(1136,1067410293070250052),(1137,1080989266169634856),(1138,53332421533776),(1139,1139545961628442814),(1140,7584096288),(1141,508963937866604583),(1142,101165338599559),(1143,531486885349703759),(1144,8855513613009849483408),(1146,6510190624),(1148,73753367372096930460377261),(1149,131952670482472),(1150,7584096348),(1151,9003074085041173471396),(1152,1315888263552030488972578404796024352996900868),(1154,10810269458237556883522),(1156,55531511914516),(1157,68725987041312),(1158,15089819494550180372486),(1159,68725986992195),(1160,139104396026076),(1161,8449455562006065258644),(1163,8449437547607555735699),(1164,12876304794493026664514),(1166,869287647083937940),(1167,139104731668655),(1168,47834460512281),(1170,81917643235378),(1171,62128916733969),(1172,4501537032622733451317),(1173,262463237744553761983627837444),(1174,73752924434039987816964244),(1176,1139544861982818492),(1177,562985691106394148),(1179,72845344589573134576918664),(1181,563003285440184388),(1182,1648379043718479911),(1183,5839142982),(1184,1671264),(1186,1671252),(1187,707149264137011284),(1192,1071984270166999238),(1193,1085495069048881318),(1195,563003285440069692),(1196,16108011625),(1200,391847256133115929),(1201,563000534513369133),(1206,468429893161099300),(1207,123315045795675641727172640),(1208,626473226744648405331644784657),(1211,15906414724),(1212,15089828501747556081668),(1214,3837386668332997222408),(1215,463904850171043881),(1216,508967238012370989),(1217,382835107062530056),(1218,563003285574426644),(1219,68727060832341),(1221,6912925781),(1223,20771479616327491572077834781940203566),(1225,707149264069992583),(1227,1153058959534121150),(1230,4538430527368699109414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080645,get4 s2080645 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080645 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf74392809b1259 0x149c39242ab8b02 0x92415185810556 0x123c29683c90a0e) (w 0x248431f828b091a 0x4434a86ab053e 0x9542834007800e 0x1234247852d0792)) (q (w 0x12fa003c0070022 0x1e1c03b401182a6 0x113203bc2d504ee 0x1efc1564255899e) (w 0x1942fd42778396 0x25dc218429f80d2 0x2e414d826c8547 0x10c401389768557))) (q (q (w 0x12844c74027886a 0xb3e47585ac855b 0x9e429f84d102cd 0x59e26a854905a2) (w 0x5fa196c0d7070d 0x5fe0d781ab03f6 0xf721adc1630505 0x1f741f4437d8842)) (q (w 0x7e602481f8870f 0xca609682a50651 0x5321c9c1711255 0xe6e1328267056e) (w 0x89e11982270395 0x160a119c58f0299 0xbc449543a58b3e 0xbbc1e043ed85de)))) (q (q (q (w 0x6fe0ea81be8783 0x236a1d9c3b30b81 0x87a1fbc09701ee 0x44c3e64421888a) (w 0x16608980588857 0x1e6a0ccc32b0331 0x12d410f432b8a62 0xbcc26684b909d6)) (q (w 0x1a3c2378716885b 0x114641688e2888b 0x1c5a229c4d30ae1 0x1132247c71f08ce) (w 0x14643d944b189a6 0x12b43c1802107e2 0x87c22944b38a46 0xb82160c2c105b6))) (q (q (w 0x96c2b142db850e 0xf4258425b8fb2 0x1a170c5370396 0x8bc402445388da) (w 0x7ee0fd84ea845f 0x7ea258c45b1105 0x22fc13c41fb840a 0x12b429185430eea)) (q (w 0x57c0ed8430897f 0x12fe25f864c82bf 0x104226fc47b11fd 0x15ec24344e5875e) (w 0x12dc202855889cf 0x151602580e689d3 0x9e40e584bb09ed 0x13de02787d68977))))) (q (q (q (q (w 0x98a261c4c30989 0x26419b44c5827a 0x13e027818c8133 0x212a19bc4691081) (w 0x14d40cb454d8a6a 0xd1623a8344832f 0x20aa274c52309d1 0x14c43ce432f865e)) (q (w 0x154e231897c8aa3 0x9da067c533019d 0xa1c16942778536 0xe0e29a838285a7) (w 0x622216c56b0859 0x14c4174455988de 0xfe29a803e85d3 0xab203bc28700ed))) (q (q (w 0x122c26142ad8912 0xcce29a83328987 0x59a002c0050185 0x14cc48040c38ace) (w 0x4ce29a813282cf 0x1da2a8c4590aa1 0x14d400240778246 0x30e17180c2800b)) (q (w 0x1e9a1e9c46707a5 0xbf4172455b80be 0x12dc082842e85cb 0xb9425c41058a46) (w 0xb962b385430086 0x1a422b8c5a10951 0x23ea2c2c47908da 0x78c4a8459188f2)))) (q (q (q (w 0x16162c2800683c7 0x1c22a815f0db9 0x161420d84ad0a46 0x144c12a415f8ace) (w 0xb141f881fb11ba 0x10bc19d84b307b2 0x159c25685230836 0x1c22a83c902be)) (q (w 0x164400386770b0a 0x13340f1415f800e 0x14b400384550792 0x72c25a86e083c7) (w 0x12e448f82fd0a7e 0x78c28a815f0ace 0x7ee230872283c7 0x78e00381e308a6))) (q (q (w 0xf241ec83f11221 0x12fa1ecc1e3058b 0x159c3ba82af0f56 0x1254217813b0a2a) (w 0x1c22a83d90676 0x78c256852302be 0x8243e484f287b3 0x30c325442f8626)) (q (w 0x10741ec85670eea 0x57c0f184ad0a46 0x125419d82c48187 0x57c0f180c302ae) (w 0x78e23681fa8187 0x34007800b0671 0xb16453800683f7 0x11cc36243398186)))))) (q (q (q (q (q (w 0x1c24ac77f07b3 0x18bc072869c8967 0xcec224813b0966 0x11cc25540e58f2e) (w 0x148c0af800701ca 0x1a072c3390186 0x30c07284ab92b2 0x4ec061849481cb)) (q (w 0x1e5c19d815f0892 0x112619c80070a46 0x112424ac4730d5d 0xf62224c0070186) (w 0x22e21ecc0070186 0x47c1fb82d1020a 0x148c330853705c2 0x14e4239841b0022))) (q (q (w 0xf6420383691252 0x57c00384550792 0x14b435a8339083a 0x112421d80e50186) (w 0x1c061849481cb 0x30c003895901ca 0xb840e2827681cb 0x4406184730cc2)) (q (w 0x57c00384550836 0x30c255833901ca 0x9a40a486528023 0x1464153406f80de) (w 0x1be243806e8187 0x992072c0110d6d 0xe142d84105849a 0x5cc2d685a907a2)))) (q (q (q (w 0x5419981d5052e 0xa0c3d3866f03de 0x14d4125877f12c2 0x22740afc0c90d6a) (w 0x32429a824b0efe 0x71400886a0838b 0x716072843b0f4e 0x334141803507c5)) (q (w 0x71431b42698a6a 0x86c0c741c58022 0x1c407b85f8854f 0xdc2038c103020e) (w 0x31c2a241038702 0x50c09e8132818f 0x1bea099c6b50496 0x1d3c35b42d18022))) (q (q (w 0x139a170c4b905da 0x63c0c4804b03de 0x874188831304c2 0x11d404e80a3022a) (w 0x187c2b482c88097 0x12c21582910d92 0x7bc13485ad0302 0x32412589610506)) (q (w 0x1954382852d0d6e 0x10ec00886db0e02 0xb440e2809d0146 0x44350801105c2) (w 0x7161e783e48097 0x1ad42b785870159 0xb861e883ba8593 0x4e616482c30271))))) (q (q (q (q (w 0x12e008804b0c6d 0x4aa161c0cd0dcd 0x148c26f412b851a 0xce6125878a8667) (w 0xa0a1b4c07b0ec9 0xe06125837182d6 0xe02174c16b05d1 0x32421543bb8192)) (q (w 0x1324280832a87b3 0x20610480808657 0x39a1f2c0c907c5 0x5ac0d943f78192) (w 0xa9e02e82a68367 0x180c33880f5094d 0xbec0938324880f 0x125617082c88893))) (q (q (w 0x3aa201c9190805 0x14c4bc44ab80c6 0xd161a2873480a7 0x1cb2065c0cb038d) (w 0x3720e3c48b0aa2 0x233206ec4890916 0x154426385bf03e6 0x5c1a441c7838e)) (q (w 0x24a1a4c37306de 0x1842c1857307a2 0xfc1b78373002e 0x15fa00bc6b506aa) (w 0x1b3a049c0a3013a 0xabc21744b388da 0x12b4488802107e2 0x1184354442f8a86)))) (q (q (q (w 0x12fe230863c896b 0x32c46344c9822a 0xbbc1e085b50af6 0x113402381de89bf) (w 0x23c16444e78896 0x16c4158826289e7 0x5cc2d685a90292 0x65c14080cd049e)) (q (w 0x3720b9c24b0f62 0x213a06ec7350772 0xf6a246c48d0916 0x540c445138f46) (w 0x14e60b288308a2b 0x21722a2c0190465 0xe241f4455188ee 0x126c23584dc87d3))) (q (q (w 0x112c023817c88d7 0xd04445444b889a 0x1a34237870a89bb 0x128c24d81e48aff) (w 0x39c00980e28b0b 0x110c02380948b0f 0xaf615e84c4808f 0x1ae209cc4950271)) (q (w 0x1c36540e581ca 0x14ec15644958d92 0x6ec2d842ad8a7a 0x12c40e981888377) (w 0xae4186413f827e 0xcce25683328963 0x17e21e7c3cf127d 0x87423544c5800e))))))) (q (q (q (q (q (q (w 0xe841a8836e88d7 0x150c2b3802086a3 0x158425b86168043 0x1b21d0c4050ed6) (w 0x1b612580a10152 0xf6a1c6c0a10719 0x11cc2624561879a 0x16561fd87da898b)) (q (w 0x10322cbc05f1305 0x19943b1459b87f6 0xdec26288a88b3f 0x994054814c898b) (w 0x936158824d04c6 0x168605980bb0c15 0x18e03380630c15 0x16a603280690c15))) (q (q (w 0x10620b80411189 0x218a101c1170405 0x74c18945af80be 0x92c49941d983b2) (w 0x40415481068b67 0xaa61d583b2820f 0xece143823f034d 0xf8a1b0c2d706c1)) (q (w 0x16f6064889b1036 0x14e202ec05d0aa5 0xbe419445c184a2 0x85c27142f9825a) (w 0x11e4003447788ee 0x15402685748b87 0x1a8c00386a0809b 0x110c02381de80ab)))) (q (q (q (w 0x171e43e88c68b8b 0x14822e4c1170621 0xcf43f84097812e 0xa4e23482928b97) (w 0x23e20e3c43b038d 0x131430345cd8a4e 0x18dc00886388ba3 0xbc01684f88bab)) (q (w 0xa2418f44f98a6a 0xa419945e3824e 0x12aa014c4ad01a6 0x96426240d381ae) (w 0x9b4293815d04e2 0x12ae28283828667 0x14ac2c4893d0ebd 0xa0404f8282895b))) (q (q (w 0x30e28680c2813f 0xb82095c1270255 0x101425d42e18a6a 0xeee29a83ba8977) (w 0x237a161c5350585 0x14ac24644c588da 0xe862a183a0891b 0x16ba09fc45b027d)) (q (w 0x484038458988ca 0x16be29985c680e3 0x1b20d9c45b0365 0x14d40b9406d8d6a) (w 0x5e298801682e7 0x1cca22dc53109bd 0x115c39544df88c2 0x118435f45318e66))))) (q (q (q (q (w 0xf5c21c843c8b8f 0x41a1ebc2b90676 0xf41d94025804a 0x106c2e681570aba) (w 0xece230865a807b 0x174221cc4730e79 0x77428345cd8016 0x55c15141dd870a)) (q (w 0xa8e20d852709da 0x1bf21c2c4790d35 0x141e38584ed8022 0x10a21d8c3b10bdd) (w 0x2ec09b4429839e 0xa6414b82808bcb 0xa6605d8174852f 0x179e38680110dfd))) (q (q (w 0x17a60f781f7088d 0x201a2f5c0a707dd 0x49407641df83be 0xbbc09987148bdb) (w 0x1eac00c819f05e2 0xabc14d86b10cde 0x1a6c04680f701fe 0x17b4033806b0bf6)) (q (w 0x1ec09287390a5e 0xdb4074419f80f2 0x223a1b6c0070f2e 0x103c019839f07e6) (w 0xf8447a84110e86 0x1c841e486f50e72 0x296296836d014a 0xa9426883910695)))) (q (q (q (w 0x10e417d88ab0486 0x1b64089862908aa 0x1c840528663022a 0x15ac21c4113800e) (w 0x45436c80070226 0xc9a052c721014a 0x6ba089c23f051a 0x2e414f86b1075a)) (q (w 0x1154331809b0162 0x1b1c0528645000e 0xdb60b1854c853f 0x163a1d6c439000d) (w 0xc4c178839b056e 0x45c2e48423003a 0x18a414a877f0f2e 0x8fc120853f0db2))) (q (q (w 0x1c8439c824b075a 0xeb61048181000e 0xa7c1d681f50d61 0x26c05286450d8e) (w 0x1674170856e83eb 0x1004211801d0736 0x1ac43bf87970496 0xa34363828b0db2)) (q (w 0xf2437a809b03ea 0x6040528645000e 0x1c1b2879683eb 0x41c1c78084853f) (w 0x18a403a806b033e 0x73c18981170696 0x1b640c0814d039a 0x1bd42b7859d023e)))))) (q (q (q (q (q (w 0xf0418c8952810b 0x107412786eb0a62 0x67e12584550e72 0x21635882610109) (w 0x1ec439981630661 0xadc24383c102de 0x67c39580850f56 0x2fc14f80a90af6)) (q (w 0xf843a182e1069a 0x115429686f50e72 0xf2420081f5000e 0xa3436c87210cc6) (w 0x191414586b10496 0x1a042c0a50d8e 0x1364331419f8de6 0x29432280bf04c3))) (q (q (w 0x191214fc08503ea 0x2140fa80a504c2 0x5fc221843883eb 0xcb406b806902b2) (w 0xa7c238834d03ea 0x19140038455033e 0x1c1c28085014a 0x2960b7845a810b)) (q (w 0x22220acc02b09f1 0x214383417f8ad6 0x444189419f8e2a 0x34e09280d283eb) (w 0x147a130c50b1165 0xf340cc429f8a1e 0x6661ef83db0796 0xcba18cc4571115)))) (q (q (q (w 0xd041ef83ef0716 0x38c02980e8865b 0x38e10a88ba80a7 0x16fc026810306e5) (w 0x13625386030c0a 0x228a081c34f0fbd 0x26404b4331822a 0x2662698206812f)) (q (w 0x111a103c11711ad 0x17a418881e903da 0x230c238434b8a56 0xe2e1788578870b) (w 0x44a1c7c4a308ed 0x5641b941138ad6 0x171425a415986ae 0x1521cdc0550dde))) (q (q (w 0x1561cd86af08e6 0xe6e02a828905d5 0x133420d847b0895 0x1fd42a943ad8a6e) (w 0x152121c2090486 0xb7432b42a18542 0xfbe25c870c87c3 0x152211c55d00a9)) (q (w 0xa9432b443985ae 0x112e06088c8888f 0xa3a22bc4ab0585 0x116e07680ef00d6) (w 0x170223bc2690271 0x3542e844ab84a6 0x13660538984896b 0xa0414b81ef037d))))) (q (q (q (q (w 0x7bc1c941bf8506 0x92c29787510506 0x247409584b4852f 0x9b21c9c17502aa) (w 0xb5c15f876f03c2 0xb5e2d1842683c3 0x13e6296852b0e19 0x120a287c0a70aed)) (q (w 0x120e27884ef095e 0x1c2228fc0070df5 0xac42af42d185a2 0x14fe27f88d28a63) (w 0x195a2aec2bb0b75 0x25ba2afc6550022 0x2bc02a457780a6 0x170624d87ac8b1f))) (q (q (w 0x163a2e4c4051289 0x2f405a45e98c1e 0x261404240b58caa 0x12d407740bd8022) (w 0x3341ab83e28bdb 0x5ce0f481728bdf 0xf0406680190af5 0x15341318265049e)) (q (w 0x92c35a87b10506 0x11a40e141e98a6a 0x9fc018806c8387 0x9f2036c24b0502) (w 0x98e35a82810956 0x1ad402882c307d9 0x17b21f6c24b0a6a 0x14d609288ed110e)))) (q (q (q (w 0x1a322f6c2af12ad 0x342e640af815e 0x2be05787088b9b 0x21ba2e6c00f0b99) (w 0x1ad428282530706 0xe0e20285cc84a7 0xe2a202c3c91275 0xb5402a438b85de)) (q (w 0x126c25083488be3 0x17ce003868a8693 0xc9419382d50521 0x14041be87ea85ab) (w 0x1a321bec0a70a06 0x152281c68b000e 0x96402a40b98172 0x154408881b484b3))) (q (q (w 0x1fec38284c111d2 0x14dc16085690972 0x6d600382fb05a2 0x4441f887bd0e09) (w 0xb44169876f05b6 0x15a400381b50be6 0xb6c21b804a85b7 0x1520dac1b50be6)) (q (w 0x73c1f342898512 0xadc0ec831311a6 0x6a413581ac83b3 0x6b616f80548353) (w 0x1520a8c15100a9 0x9c402a426b84e6 0x9ce163805484e3 0x15213ac27500a9)))))))) (q (q (q (q (q (q (q (w 0x1d5c02a426d84da 0x2ce0598054858f 0x15205dc0bb00a9 0x149c02a42db8a4a) (w 0xa1e143805485bf 0x152145c28b00a9 0x95c02a415582aa 0xb36166805484af)) (q (w 0x1520abc15700a9 0x57402a415b82b6 0xa4612e829082bb 0x152147c25d051d) (w 0xa6c02a42e385c6 0x7e00f80548537 0x7021f3c82500a9 0xb6402a41c184ba))) (q (q (w 0x10de48b805485b3 0x152292c89f00a9 0x215c02a45278ede 0xb9e17380548be7) (w 0x1522fac81900a9 0x244c02a42eb85d6 0x174e2e980548bf7 0x1522eec5dd00a9)) (q (w 0x17fc02a423b8476 0x180645b80548bff 0x152303c74d00a9 0x97424843d387a6) (w 0x9de13b80548923 0x152169c2d300a9 0x1dc02a44198832 0xaae155805480ef)))) (q (q (q (w 0x12a172c2e500a9 0x5d402a404b84ba 0x41e12e810682eb 0x1521b0c36100a9) (w 0xf402a45e38bc6 0x9612e8024807b 0x152151c2a300a9 0x179402a43338666)) (q (w 0x98613080548bcb 0x15214fc29f00a9 0x97404b42998532 0xe4e1c98054812f) (w 0x116a2d0c5a100a9 0x2d402a425d84ba 0x7860f08054816b 0x1520e1c1c300a9))) (q (q (w 0x2bc02a445b8a6a 0x1560d48054815f 0x6a61a3879f0cf9 0x1c321a3c2fb0d91) (w 0x90c38643ad875a 0x204075424385e6 0x20541b94081864e 0xe440fd4535831a)) (q (w 0x95c29041fb889a 0xfc43a0444d8a8e 0x1702290c5f504da 0x148624d8521055e) (w 0xb3612b82cd04e9 0x26722a3c3e70869 0xacc2ae44f589ea 0x14e4027857a8abb))))) (q (q (q (q (w 0x74e0e98428809f 0x177a098c1310735 0x28c06d857511ea 0x216008808481b7) (w 0x10a6284851704d5 0xf3414185af04dd 0x2c41bd45058a0a 0xfec38440b1816e)) (q (w 0xdee1c58540816f 0x1426054806d0f56 0x1f4415c83d712ad 0x14cc1b843d787f6) (w 0xdc634682490d72 0x195a28bc13b04d5 0xeb438945418a42 0x1a3423a84630afe))) (q (q (w 0x7cc0fb87b0875b 0x239404141f38a5e 0xe8c2ed8571055a 0x20e25185b90942) (w 0x20c1a480b70819 0x92c0f985b90bae 0x128c38584e10846 0x1b7c38786f70936)) (q (w 0x18841df82950a5e 0x82411e82f70e12 0x44c3898447063e 0x20e165871505f6) (w 0x4de07781370f41 0x155c29e849b0465 0x4da119c55512c6 0x4de157824b124a)))) (q (q (q (w 0x4dc165c5f10cad 0xbec0418225063e 0xbec089871308e6 0x1c2405b88fc8107) (w 0x83c0f984e0816f 0x2dc37c413788ea 0xa1405f8080816f 0x1c34337816b0136)) (q (w 0xbcc15783ad0103 0x15ac1938323045a 0x7ce34682fb0a5e 0xc8c15782c10101) (w 0x11d405b87150ad2 0xbec29781f30e26 0x201a040c0830d1a 0x106c022827104ae))) (q (q (w 0x1c2a022c33305be 0x3ac38680450a82 0x624024816302d6 0x4ec0ed8715031e) (w 0xc7c0ba85690412 0x1c4c23a82fb0646 0x116165868d05d6 0x11405bc0b90cad)) (q (w 0x17ea022c0830102 0x5743d04081816e 0x34c15386208107 0x4ec0ae82590c16) (w 0xabc16f826d04e2 0x1a32069c0b708f2 0x20615780d30102 0x8840d784810e25)))))) (q (q (q (q (q (w 0x1edc2ff40d38412 0x34c0d2862102c6 0x17742d488ad0412 0x2dc13582490d72) (w 0x692069c15705be 0x1c220f9c22706b6 0x7cc3108313022e 0x16a404088ad017e)) (q (w 0x95c12486b90bba 0x55c16f80b704d6 0x7d407541f381a6 0x20405b80d303e6) (w 0x1e8205bc5dd0b52 0x6b432b40098012 0xdc4386825703be 0x22b4124828302c6))) (q (q (w 0x9ac1f3826d017e 0x2dc35c80090b42 0x254389400985be 0x26041800881a7) (w 0x18c0c582590a2d 0x1682041c0eb0092 0x5ac041818b91da 0x4942e284790e1a)) (q (w 0x212410d87130c42 0x1a3404082df0626 0x34a092c009016e 0x5ac0c7870d043a) (w 0x9ac041813b02c6 0x124031825908f2 0x2dc34682df01d6 0x4940c580090222)))) (q (q (q (w 0x188410187088013 0x2dc34680810012 0x11436540098d72 0x1b2c35c81270012) (w 0xce438540098012 0x22a4157839108f6 0x15ac17984cd108e 0x22a433f84828103)) (q (w 0xac01980cf0982 0x19bc08e808f04de 0x15ac36f82af062a 0x5ac142804501b2) (w 0x204386852f08c6 0xbec089868d0736 0x82402e4033824e 0xcc2e788470c42))) (q (q (w 0x44c34680810e1a 0x1ae4093839b05f6 0x17aa019c7130d96 0x48c32b405d865e) (w 0x20422383248103 0x8fc040c56b05f6 0x1c4c26886cb0e26 0x134404087128107)) (q (w 0x23e1c888a88103 0x111a05bc3c31151 0xc9c19281a3045e 0x1812067c23f0222) (w 0xdac25680e7046e 0x178400e88cb06c6 0x1b7c23684170632 0x13bc24c86b9115a))))) (q (q (q (q (w 0x1c4c46c8621016e 0x120438540d38822 0x1c3405b80cf01a6 0x2364310808f08fe) (w 0x8fc041870905f6 0x18e438986cb0ad6 0x70422340838066 0xc9c190812f07c2)) (q (w 0x6411b408f8522 0x1fbc44283a90bbe 0x1c5438683f50b12 0x1c3c057852708f6) (w 0x2be1f8868d0dbe 0x1c5404e83f501b5 0xf8402c842b075e 0x1b7c387808f0c42))) (q (q (w 0xa44190868d0c72 0x104447a840f015e 0x1ae434687f90ad6 0xb5432b40598c72) (w 0x13c417d80590222 0x188202cc7090ad6 0x18e438480b711b2 0x1a3412186b8811f)) (q (w 0x2bc0478058815f 0x20c05780810c72 0xcc31c87130d96 0x1663bf86c68067) (w 0x2062b5821f0f09 0x14e02980c70125 0x140a041c19708bd 0x23a2047c43b0cee)))) (q (q (q (w 0x1eec3464093822a 0x110c1a686850d16 0x140a047c08f0d26 0x1b2047c08f0b22) (w 0xcf4482406d814e 0xf7c00e814d0796 0x2be053850f07b6 0xc63d880310ea1)) (q (w 0x14bc12589630a11 0x103205bc2b90fa2 0x5342ce85b70752 0x13f429d84930b96) (w 0x2a415c841d0336 0x13fc4b140c78fa2 0x31e15c819b018e 0xae421e842512ad))) (q (q (w 0xee415440cf87f6 0x160c103806081a7 0x138206dc0a10ae6 0x20ec1d188c10612) (w 0x11a41dc836f065a 0x39c05380da81cf 0x11a41dc836f005e 0x39e05481a881b7)) (q (w 0x400a835f0989 0x16fc2d285d9084e 0x14044b683cb06f2 0xdd41cf84c48003) (w 0x1a4423685028227 0x476146808f811e 0xc5c2c0889700b9 0x1761a0837d0292))))))) (q (q (q (q (q (q (w 0x16e2092c3fd0e49 0x157a027c6b5009e 0xd4402e412f85c6 0x16bc1a087b50fb2) (w 0x1fb202ec24b082e 0x1ad4052827b07a2 0x2940cb82c8814b 0xbbc02740a5807e)) (q (w 0xac429c404f85e2 0xe3401a84408293 0x1ff42da84fb09ea 0xd615c885f0aaa) (w 0x217c3fe85450925 0x116426e418b8572 0x4c0178376831f 0x15ba0d1c37506de))) (q (q (w 0x27a060c0c1018a 0x3041428983005a 0x14bc12d859d0b4e 0x27e45a86b6805b) (w 0x62a062c28d0f31 0x92c4b187b105e2 0x6a646786628317 0x43a0e0c24b0059)) (q (w 0x44310407d80fa 0xe0c3b1410f8c3e 0x135433a85070a46 0x195c180803307c2) (w 0x13541c141df8d72 0x167c32b83010066 0x29c32b85d5025a 0xf8437c81df0136)))) (q (q (q (w 0xc042b4803309aa 0x7ce096865683bf 0x11435c41f58d96 0xc040fa86cb0512) (w 0x6be0d7808e83eb 0x1834047803d0bed 0x1154230847908da 0x10dc38b403d8ba2)) (q (w 0x88623c846d011e 0x89e16d843904e1 0x10e42938399057d 0x1474138422d85b6) (w 0x2e432c42438a1a 0xa9e0ab808e851b 0x9ae059825904d5 0x2120aec15d0531))) (q (q (w 0x1cc13b4299880a 0x1a039c22f0476 0x8fc1b342a988de 0x5d414481510726) (w 0x142c28d8270857f 0x1c140d483d28597 0x14820d4c6fb0dfa 0x4ec144846700ee)) (q (w 0xb1437e4077825a 0x1c7c3038704858b 0x4b41cd82c500ee 0xb7c113819f02ea) (w 0x1de0fa828904e2 0xe6a040c1510101 0x181c38282c5824e 0xb1439442d58512))))) (q (q (q (q (w 0x1112162c19f05aa 0x1c7c37d80070102 0x2060fa8289058a 0x6a400382bf08a1) (w 0x7d403b808109aa 0xb7c113819f02ea 0xc8203bc28904e2 0x87e10f81cb104e)) (q (w 0x15ac10f815b0101 0xb2c20c84d505ce 0x1dc12b81750512 0x87e23a851e8103) (w 0x7860f0842111cd 0x57441680070351 0x3ec3b480d70ba2 0x7840cf825903ea))) (q (q (w 0x7f404784190a22 0x20415f81db048e 0x95c14481750252 0x3ee17d85e300ee) (w 0x7c07f810901d5 0x174200fc1610046 0x3ec00f815d0072 0x49c15f85e303b6)) (q (w 0x9640ba828905f6 0x23c200fc08100ee 0xbec2f1812903b6 0x95c0ba8289057e) (w 0x7e00f808100ee 0x13c2011c12705a5 0x8e42688391078e 0xa8422a85910262)))) (q (q (q (w 0x9cc0fa8023000e 0x11d40034023803e 0x17c401186548073 0x179425a4023803e) (w 0x7c011831b123a 0x1de011856b0256 0x1dc011856b0b21 0x17c432a81f5000e)) (q (w 0x1174003401f803e 0x262c3c9801e8047 0x5ec391407783ea 0x8fc062805502ae) (w 0x1560328077003e 0x1544ac82a3114d 0x11b423c803d011e 0x115400f80b30176))) (q (q (w 0x156032808e807b 0x1e4c0fa803d000d 0x6ac047401f803e 0xbcc1c88940807b) (w 0x147a032c56b099a 0x11fc38485c5088a 0xf5420f406580ca 0x2060b987b080ef)) (q (w 0x13ca059c3991151 0x21f42cb40bb8032 0x75447780af0332 0x143c2898909101e) (w 0x14ac23986b5014e 0x31600386b8815f 0x42635b80fb88e6 0x1694486806f0499)))))) (q (q (q (q (q (w 0xed41cb85db0b26 0xfe4419836f005e 0x86426d81ed07e6 0xa12017c3b909c6) (w 0x148c014406f8a5e 0xc629780308053 0x151a095c489070d 0x11b4433413185be)) (q (w 0x57623282e882af 0x4ca089c46d0225 0x1ad413741338282 0x5ce118808e82c3) (w 0x23a0bac235011d 0x894047415182a2 0x6a611e808e8333 0x23a0d5c23f011d))) (q (q (w 0x11f404741db8902 0x7b623f808e83c3 0x23a0fac287011d 0x64404741fd8482) (w 0x866114808e8323 0x23a0cac195011d 0x1a4047406b80d6 0x5560aa808e80d3)) (q (w 0x23a0bbc177011d 0x5ec047417982f2 0x54e0a9808e82f7 0x23a0c9c193011d) (w 0xa2c04741a18342 0x69e0d3808e844b 0x5f2047c1a5011d 0x604148417d8302)))) (q (q (q (w 0x6060c0828e834b 0x1832026c48b0099 0x24ca113c4610886 0xe9c03942298a7e) (w 0x1ce265806b002e 0x5f2118c11d05f1 0x16340d1417d8402 0x1f1c0a280910156)) (q (w 0xd040e482f51212 0x182a048c4a507f6 0x17da055c5f908a6 0x182c00380ab044e) (w 0x2ae2e883350bf2 0x51624a81b50bcd 0x72a060c0c1037d 0x5320d1c1750432))) (q (q (w 0x15e4068859d0006 0x121c15882b70afa 0xa040b8826504ce 0x92c299827f00da) (w 0x3461fd843c8007 0x21a0b8c2b90cdd 0x179a01bc08b006e 0x640a6404b8096)) (q (w 0x12f40a9835c8117 0x19620a9c523096e 0xaa438b41b58a52 0x92413a82df0df6) (w 0x9b4112816504fe 0x156438b41bf8a5a 0x5440ad820b02ca 0xbc40df82770276))))) (q (q (q (q (w 0x56e35d865903ce 0xa340ad829b0cb1 0x20422f415b83ce 0xc4186819702de) (w 0x14b4178824b00a2 0x1b340ad82b90d76 0xb44390871b0dc6 0x6ac194865880a3)) (q (w 0x118c38f839d023a 0x1c6437d80070046 0x1a040c05103ce 0x204032871f08e6) (w 0x1c7a028c6fb00a2 0x118c28f4081843e 0x6c3bf415b8e32 0x216c2c2401d803a))) (q (q (w 0x6dc254898109b6 0x742b985ad0c06 0x2341b9834f06ae 0x188c23983bd102e) (w 0x154034806b0c22 0x14438d86e30092 0x19438f843b0602 0x7c16887210496)) (q (w 0xc0405f8760811b 0x11c437d41bf811a 0x78420d844f069a 0x123c28f41e78a6e) (w 0x6fe03281bf03ce 0x2fc09381b501d5 0x6fc0b1817b00de 0x23600f811d011a)))) (q (q (q (w 0x1dfc33782b50265 0x1c7c10f808c81d7 0xad4082408d80ca 0x23604686ba820b) (w 0xbe432c413382b6 0x117438f839d0356 0x4cc08e808d0e32 0x25438b408d8a3e)) (q (w 0x4ce230846d0e32 0x1a40d0826b0155 0x4cc28f415b80aa 0x2ac110851e8267) (w 0x5ee146805500d2 0x7b438b84c70e31 0x204c0dc41a183b6 0x4ec2d9828d02aa))) (q (q (w 0x1b341688721035e 0x3dc03e4155811a 0x204c3d882ed0cb2 0x1a4035817b0156) (w 0x58c296815500aa 0x10cc257894081ef 0x46c32c807f004a 0x7641f885990222)) (q (w 0x7940c58573039a 0x26c00c80cd0e2e 0x16cc0b8806f03d2 0x8940c982b90496) (w 0x58c2a681a101ee 0x1c6c37186bb0266 0x234366852d01b2 0x1f2012c2d10e42))))))))) (q (q (q (q (q (q (q (q (w 0x3e417f806f017e 0x1aec0b186590556 0x3ba03ec1950322 0x1fe08f80691026) (w 0x1c5c38c81470149 0x76c0f681a1000e 0x92c06c871b08aa 0x9dc2d981710032)) (q (w 0x9410c81750cb2 0x23436682d10e42 0x29403f803c814b 0x16cc0b8813b0136) (w 0x1b3435d865904ee 0x1f41688721011a 0x5d40d181fd0432 0xf24200403d804a))) (q (q (w 0x162c17080ad0af6 0x1c6c37181470782 0x1c842d9801901b2 0x1fe04686cd05a2) (w 0x1c5c04a898b0e31 0x92c132830d00fe 0x1b3435d82090572 0x8941688721011a)) (q (w 0x7f410c807d007a 0x1bec01281750346 0x204012c51f08f2 0x16cc07084b0807b) (w 0x1f611484a30826 0x8a403e84d70a3d 0x9438f80510e36 0x23436682d10e42)))) (q (q (q (w 0xe2c018808280fb 0x5c400c814d0b3a 0x1b8c0e786bb0496 0xb4439082b90e36) (w 0xf403e808d0d9a 0x188c03a89408063 0x73425181070dee 0x8cc1f8865906f6)) (q (w 0x92c0b8809b0032 0x1f415c80510e36 0x9438f84b1007a 0x1c8401887c10222) (w 0x1aec04686cd05a2 0x9b40d686588063 0x69a01ec2a7044a 0x7fc102808f02b6))) (q (q (w 0xf417f81cb0aca 0x10a413083e7089a 0x15b41538225053e 0x23414682d1004a) (w 0x87c38b803105be 0x147a018c0250e3e 0x9438f803108ce 0xc61688720804b)) (q (w 0x63c24b835110c9 0x5440d7403d882e 0xee0bb803b0396 0x1460f6817904a9) (w 0x86420a88e109d5 0x1460f684cf00a2 0x1f60ed82a70865 0x2aa01dc03b034d))))) (q (q (q (q (w 0x2e007800d0016 0x154006c0690155 0x15608486c4801f 0x1a608a88e90e25) (w 0xfec06780c70e15 0x94384407f800e 0x20606286b6804b 0x10fc3f3408392b2)) (q (w 0xc1442e81b70006 0x92c0b783b90612 0x17244a380708007 0x23e0e8819c811b) (w 0x29606783fb016d 0x541e580d306e9 0x743bf83df07ba 0xa5a055c6b50152))) (q (q (w 0x2fc17783070426 0x19bc12e806d0142 0xc492810f0f56 0x2ac1dc8111022e) (w 0x1c34389819f11d2 0x1ad4297800700fe 0x37424a824b01b2 0x81c00b400392b2)) (q (w 0x1bfc38286f90772 0x125406c800300ff 0xe02a802512b2 0x20cc2ed801505ad) (w 0x25b424e88ef107e 0x1c2c20b818f0682 0x14bc38687130012 0x1c06e82250d6a)))) (q (q (q (w 0x1544ac807f12b2 0x256424a800301b2 0x3042ce4003804a 0x45431c407f84b6) (w 0x1c00180ab91d2 0x2564003871312b2 0x18dc0498704815b 0x256424a8003015a)) (q (w 0x2b600387088007 0xe4ac80030df6 0xa9c0fe806b035d 0x2de35e861b03b6) (w 0x1af201ec83f0079 0x27c36380c7019e 0x39445186c68183 0x2de30380b6818b))) (q (q (w 0x30636086b50181 0x3040cf8225016d 0xc062811701ca 0x159c0ed842e816f) (w 0xf61a0803c8183 0x304386870b0762 0x14bc35a84d50a92 0x228c0cf40c5800e)) (q (w 0x31605b8003018a 0x7f403589370015 0x1c001855f0c42 0x31606281170222) (w 0x67a063c2230e71 0x2dc06c80c7014a 0x17b205bc0c5000e 0xa9c098826d0676)))))) (q (q (q (q (q (w 0xcec03e40c783b6 0x1804385407d8932 0x67c1fd8009019b 0x1c06280b7044a) (w 0xecc274800a816f 0x3160f185670a86 0xf7a004c2250011 0x31c04d859500fa)) (q (w 0x137c1fd83d7044a 0x2dc22a81e3018a 0xf4283407d8006 0x1b7c08a80c10762) (w 0x152427c86390e1a 0x1f4003800309aa 0x18e4198819e807b 0xf603e8007007a))) (q (q (w 0x228a05bc4610bcd 0xf405b84df0992 0xfac1db403d80fa 0x6ba03ec24b0806) (w 0xb3410c803b001a 0x9ac0ed80b90556 0x36153822505be 0xc4c18781d30781)) (q (w 0x242c1bc85db0aba 0x1bf420b80411196 0x1c040868655001a 0x3629584610db6) (w 0x105c19f807d081d 0x14ac06088c109da 0x23201dc4610a92 0x8bc044827900f2)))) (q (q (q (w 0x19540fe806b074e 0x44408b861f002e 0x1b6c38080e50076 0x5e37c80d908c2) (w 0x105c19f83cf038d 0x135406088c109da 0x195201dc46106aa 0x10608b861f00e6)) (q (w 0x1b6c00b86b70076 0x5e37c80d908c2 0xfc035c0190271 0x36435b85b302e2) (w 0x3201fc52b08c2 0x1c1c01f86b70082 0xc06c86f9002e 0x3601e86ff08c2))) (q (q (w 0xd2c485804d0655 0x1a0401d88c10e0e 0x18dc08a86f906aa 0x1b6c37f8461001a) (w 0xe00184d5007a 0xc36884610929 0x3619e812a8007 0x1bec38c84610159)) (q (w 0x128426140038006 0xf9435b4017806a 0x5cc20540358c6e 0x47411882dd025a) (w 0x66413b403b8ad2 0xbec091831f02e6 0xfe08e8788807b 0x92c35a852f00fd))))) (q (q (q (q (w 0x1dfa020c7d90ac6 0x7441980150026 0x4740f980448027 0x1744c38040808b) (w 0x20400980450c72 0x1c24389870d0e1e 0xc1808959000e 0x8c41d9404189f2)) (q (w 0x136003856b0356 0x29c05e84610e31 0xcc003804d097e 0xc180804109aa) (w 0x1364a386548083 0x49c3ae80f301ae 0xee41b98049023a 0x17623083550df6))) (q (q (w 0x1bec02e80df0c6d 0x15ac01f803480bb 0xd5402e87050356 0xc02086ff0df2) (w 0x195c2f8803c806b 0xd40fa8959000e 0xfdc2e3403f8006 0xbac0d781110092)) (q (w 0x11540f184bf054e 0x13540d58033000e 0x7d400f8301007e 0x1ada01fc003006a) (w 0x1bfc37c86370c26 0xc01a801f007e 0x6412584768007 0x1c2200cc1710b66)))) (q (q (q (w 0xf2011c7190046 0x195401ac5f103ea 0x36c0178156807b 0x4c1dc834106ea) (w 0xfe2698152805f 0x195c1c185cd09ce 0x14dc1eb8085033e 0x10600181e10836)) (q (w 0x1c2a02ec0250c75 0x4940038713005e 0x15435a8041114e 0x11cc24a402f80ba) (w 0x1a438440418dae 0x10401780a702be 0xbe001843b00aa 0x1a62a580770fc9))) (q (q (w 0x70408a801501d1 0x1ad4363872100b2 0xa44884059814e 0x1f4c04f87e48053) (w 0x1a2039c5490d76 0x29438b834108da 0x92c2d981710446 0x1aea034c2b90a5e)) (q (w 0x16415c860f0ac6 0xc21d841d0052 0x2cc06184e680b3 0x81c31081fd09d6) (w 0x1c2c1a0846d00a2 0x1c242b384b90052 0x133429b8085033e 0xf5a014c00303da))))))) (q (q (q (q (q (q (w 0xc039805183da 0x1c5a039c0290572 0x174003805908da 0x258c1bd40598e12) (w 0x18b4236825f08be 0x28405480070792 0x1a4297824b0b66 0x14403986b50fa2)) (q (w 0xae402c860f07f6 0xa601780030052 0x125423685c50d9d 0xa601780030052) (w 0x1ad400983b9059d 0x126c00e802c805f 0xfec053859507be 0xec32b401d8496))) (q (q (w 0x249c0d48620805b 0xb431c855f10c2 0x1c2438985690582 0xa40018085033e) (w 0x3cc06a800e805b 0x2f4093809b01de 0x3e012811d008a 0x1ad4389801d0c71)) (q (w 0x13642398642803b 0x1c2200ec01d000e 0x7431d849102be 0x10ec0168055001e) (w 0x67a007c0290006 0x5fc21683a70b36 0x3c0d581ed00ca 0x1d1a007c0290006)))) (q (q (q (w 0x10c421a84990676 0x7620d82a705be 0xa4c0a583a500c1 0xed41a983a3093e) (w 0x44c1d580150fce 0x1d9c25440258682 0x138c26d83b50422 0xfc41fc89310932)) (q (w 0xcdc01280008053 0xd0440187c70392 0x760f0801c8003 0x25440bc829b0485) (w 0x960f684cd12a6 0x1f9c1f9812f0051 0xb6c38786df0002 0x1c4c23983b90d96))) (q (q (w 0x1c2c00480aa8053 0x1b2c0cf87130052 0x3c001843b010a 0x1c4c000870a8013) (w 0x744538007024a 0xfec21d80410d6a 0x600780030012 0x123c20d85bd0d75)) (q (w 0x1c2402e800708aa 0x600185370002 0x400782e5033d 0x1ba404040018006) (w 0xfec001800f003a 0xd941c240098002 0x2f41a180070d6a 0x1e3c31c40298532))))) (q (q (q (q (w 0x740148331019a 0xc007800907f6 0x7425940098002 0x41fd8009092a) (w 0x172000c00f0006 0x4004c709041a 0xe541b0826c8003 0xb7c2188435004e)) (q (w 0x7d420d81e1054e 0x149c01a8662803b 0x181c2f981c307e2 0x229c00380330e16) (w 0x40fa8301003a 0x123a013c003001e 0x9c3848007003a 0x76000800f0006))) (q (q (w 0x4440cf83a710a5 0x19417582e702fe 0x7d400e81ab03da 0x3c00185370002) (w 0x172401f85cc8003 0x78420d853709ce 0x3e00080030caa 0x76476804d01e5)) (q (w 0xbc2bd83c1036d 0x1bf412785ef05c2 0x1c042398013001e 0x10ec35b824b0db6) (w 0x1bec37c87050006 0x1f12007c0010d92 0x126c0454027822e 0x16ec0f88413020a)))) (q (q (q (w 0x25bc0ec82110b4a 0xa615c8115026a 0x67c01480190d6d 0x1b2437c852d001e) (w 0x1c1437d86db0e02 0xec32a400f8002 0x15d2014c00f0002 0x22c2002c5ab000a)) (q (w 0x168c0ea814d0232 0x15ec3bf866f020a 0x23a429782e10272 0xee406c8301000a) (w 0x11cc0ac84730026 0x1b6c380843b0772 0x1be400080030d6e 0x1c1437d80290e0e))) (q (q (w 0x16b2002c00f0002 0x27403781ef04d2 0x57c06489610146 0x1adc12586f9001f) (w 0xc21d80050c6e 0x7ea002c0010db6 0xbfc3d8817502c6 0x14dc2b384b905da)) (q (w 0x1c1a014c1ed099a 0x1400180290032 0x435b86f90a5a 0x15ac11886548033) (w 0x36400c86c90356 0x18da002c001000a 0x1adc1258005001e 0x436d843b0df2)))))) (q (q (q (q (q (w 0xf436440058006 0x8943c9845a801f 0x6404986368033 0x1bec38280270c3e) (w 0x40078001000a 0x14172800f800a 0x235407740198006 0x89405c811f004a)) (q (w 0x43448586e4804b 0x45406485871182 0x1c1c32a80250c6e 0x14b436d87010032) (w 0x1400786b70df2 0x6600086fb0006 0x4441d384110df5 0x7d40d582eb02fe))) (q (q (w 0x3c0f680190d92 0x60008003000a 0x8dc1e2805b0b69 0x14c408a874b1102) (w 0x3c2001c6b5014e 0x154c08f80bf0092 0x179c2af85d50702 0x604297821d0006)) (q (w 0x404183450602 0x1616880110e26 0x3440b7885f002d 0xfec15c82bd053a) (w 0x11d401c819f0e1a 0xd1435a824b0a5e 0x3e00280010106 0x344177800d0fc9)))) (q (q (q (w 0x25fc1fd82b9057a 0x1cc439e81b302de 0x20c1a2824b001e 0x1242006c0050002) (w 0x5c405f855303f2 0x1c7c3908381043a 0x604002800d0e32 0x418080830a5e)) (q (w 0x361ac84f6800b 0x44007c1df0d95 0x1582008c0050002 0x4c0b040178142) (w 0x14bc23a8381001a 0x2bc1fd80170072 0x67c386870f07f6 0x4400080390106))) (q (q (w 0x118c0038032801b 0x14000800d0e62 0x14011871e800b 0x361c68652800b) (w 0x1fa412780a10291 0x1ad433a833901ce 0x23c42d40118496 0xad429e819a8033)) (q (w 0x40447680b08047 0x43c1c1800b00ea 0x106c291809712e2 0x3940c080110e16) (w 0x3c0ef855f023e 0x1c3c00285370a86 0x423a80390e12 0x464c3819e800b))))) (q (q (q (q (w 0x401c8709000a 0x3c00180e4800b 0x1431c87090e1e 0x1c2400880010072) (w 0x1c4a001c0010072 0x400180058b86 0x3e1c185268007 0xb8c16d83a11151)) (q (w 0xe4001811f0172 0x18e438480110002 0x195a012c0010072 0x211424240278072) (w 0x8740138025022a 0x11d407d80390e12 0x3c00840258002 0x1c2401286cb0cae))) (q (q (w 0x1400080390006 0x61403740038002 0x14d433787ab0176 0x154427184c10a9e) (w 0x25ba002c3b908ea 0x1d64077400f80a6 0x23b400e894700ce 0x1bec47481170c3e)) (q (w 0xc040c08655023e 0x4600180010e0a 0x1c1c008815d0289 0x402a870508ea) (w 0x16ca008c0030df2 0x14b4161817100d6 0x14206401d8496 0x11d445886fd0836)))) (q (q (q (w 0x1bfc1dc824b0586 0xb0c16480ea800b 0x60c3d540258496 0x940cb854d0032) (w 0x4dc37f8537000a 0x11d41dc801302ba 0x15406c8011003a 0x1c0438286f90df6)) (q (w 0x262002c0010006 0x8ac09482a500f6 0x454364816d052a 0x594383800f057a) (w 0x12c30f865502c6 0xf64176806f0dfe 0x6944b080c90776 0x15412580050c6e))) (q (q (w 0x438286db0e02 0x1600186fb0df2 0x187c4c985c900e1 0x25c432a82e30f26) (w 0x1c1c2a184750a4a 0x1bec002801f0d92 0x3e00180010e0a 0x2fc13182e1009d)) (q (w 0x14d4024805701da 0x130437e85370836 0x15441c788b10dfe 0x14b438083b902ba) (w 0x1adc08f80b90df2 0x11d40078655043a 0x1400f86c90e0a 0x3e00186fb0002)))))))) (q (q (q (q (q (q (w 0x18dc35b80c90615 0x1be437d8001001e 0xb6420440118006 0x15a4116852705f6) (w 0xf6430f80110d92 0x1bec37c87070d6e 0xc0078637000a 0x11ac0a740118002)) (q (w 0x15740d881f703de 0x25bc2bb82bb0b4a 0x8742428115026a 0x5ac44d401388ea) (w 0xab41e881dc803b 0x40c0b284ab0712 0x22c427181b110de 0x115c3ff8829071e))) (q (q (w 0x7141dc855b00be 0x11d4002852d0192 0x18dc00886b7003a 0x1c1437c86fb001e) (w 0x400187010db6 0xa0c128816c803b 0x12840ee402584fa 0xf442e081bd0a7a)) (q (w 0x98c437801902da 0x40c1ba801b04a6 0x5a40b581c50772 0x1e9c2968475004a) (w 0x85c0128183030e 0x1adc064801d041e 0x3c31b80110026 0x1b6c38086fb000a)))) (q (q (q (w 0x1be429680010e0a 0x14540c640038006 0x67a002c27b0196 0x11e4040400f87de) (w 0xdac20840118002 0x341e6830507ba 0x4f42da816702c2 0x5ac015848d0312)) (q (w 0x14bc35a85530702 0x92c1ff82f105de 0xaf41c4812a801b 0x92c06780d112ae) (w 0xe2c43d40138572 0x255c1f485568033 0xc14207401b87f6 0xdfc1c585fd0036))) (q (q (w 0x24200ec54907f6 0x1ad42a483fb06fe 0x3409e844a804b 0xbbc35a824b0702) (w 0x5ac0c4801505e2 0x36297855308c6 0xbbc2d884070031 0x174c32b401985e2)) (q (w 0x6409f870b004f 0x5ac0c48015001a 0x67c38784630aa6 0xc26a8085001e) (w 0x36008800105da 0x7420e858f0049 0x1c17782f10026 0x9dc0b18368802b))))) (q (q (q (q (w 0x75c32b823b0312 0xaec10185570c42 0xbb40038015039a 0xbc4006801307f6) (w 0xc26a801105de 0x3600084790002 0x135400685c30065 0x2600480010006)) (q (w 0x6dc01180170a71 0x15241fd837f0d6a 0x254023817c801b 0x159c3ca800a802b) (w 0xcc004830d055e 0x5e003800309aa 0x24dc03a82c700c5 0x67c15c823b0016))) (q (q (w 0x18e43108657002e 0x12141228111055e 0xcc3848311061a 0x2400184d50002) (w 0x13540194009800e 0xaf200bc0070006 0x11e400440198496 0xc2420740098002)) (q (w 0x217c2bc85fd0036 0x33c048401b87f6 0x1b042f4890f0036 0x7610a820b000e) (w 0x3ba012c5c70101 0x2fc04d863901fa 0xe0433785630cae 0xc04003852f0302)))) (q (q (q (w 0x844888027055e 0x8600180070002 0x203430185050375 0x19c420b858f094e) (w 0x8438580f50366 0x1c34387819f02d6 0x135410582150062 0x14bc35a80090006)) (q (w 0xcc0038001004a 0x86003800309aa 0x340f5801302d9 0x15241bf83ff0046) (w 0x242006c3fb10ea 0x82c00d841d0bd2 0x15241bf80070d6a 0x34009c3fb10ea))) (q (q (w 0x400184d50012 0x1c00184d50066 0x9400380210e12 0x1b2010c00108f2) (w 0x14bc19c86750606 0x67c00a850705ca 0x10ec0048003001e 0x404080070042)) (q (w 0x107400e400f802e 0x1b0410582150036 0x4004800f0066 0x56001800709aa) (w 0x5400680130065 0x13540008009001e 0x1c38480070006 0x42003c00108f2)))))) (q (q (q (w 0x437f86f902ba 0x12ec32a4009800e 0x12e402182fd0016 0xdb404a400d8ace) (w 0x50c0a086fd07da 0x1c1c2d982b90032 0x1c0400186f9001a 0x40088009000e)) (q (w 0x3e00386f8801b 0x140e284e50bb5 0xacc17883c10b6a 0x86c1018245063a) (w 0x1608b852f01c6 0xa6c05a810b01fd 0x1d445e8037010e 0x48411d800b0786))) (q (q (w 0x1c1c32a80050c3e 0xc006800f05ca 0x1bec00086db0e02 0x11e40088009000e) (w 0x171437e40058002 0x15ac22482af0672 0x14364801f05e6 0x1c00180090002)) (q (w 0x1c00283468003 0x226c40a83e28017 0x32400589970a32 0x15ac35b80010c6e) (w 0x133429b80050d92 0x1c37c80030012 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h58 h60 h64 h79 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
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
  have u108 := (R (R (R (R (R Z2270 u100 100) u106 106) u107 107) u112 112) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080645 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),(R Z2353 u14 14),Z3817⟩,⟨(R Z375 u136 136),(R (R Z1364 u28 28) u155 155),Z2686,Z4013⟩,⟨Z719,Z1606,(R u57 Z2926 57),(R Z4118 u106 106)⟩,⟨Z989,(R u37 Z1906 37),Z3328,Z989⟩⟩,⟨⟨(R u65 Z64 65),Z1202,Z2551,(R Z3908 u107 107)⟩,⟨Z469,(R u21 Z1462 21),Z2767,(R Z4039 u106 106)⟩,⟨(R u79 Z805 79),Z1654,(R u121 Z2945 121),(R Z4139 u112 112)⟩,⟨Z1031,(R u37 Z1961 37),Z3491,Z1031⟩⟩,⟨⟨(R u65 Z127 65),Z1227,(R Z2615 u179 179),Z3935⟩,⟨Z515,(R Z1524 u14 14),Z2806,(R Z4059 u91 91)⟩,⟨Z897,(R u36 Z1726 36),(R Z3129 u63 63),Z897⟩,⟨(R u85 Z1060 85),Z2035,Z3560,(R u85 Z1060 85)⟩⟩,⟨⟨Z162,Z1305,(R u60 (R u36 Z2655 36) 60),(R Z3957 u14 14)⟩,⟨Z576,Z1544,(R (R Z2884 u64 64) u184 184),(R Z4084 u107 107)⟩,⟨(R Z932 u81 81),(R (R (R Z1813 u100 100) u103 103) u107 107),Z3209,(R Z932 u81 81)⟩,⟨(R u85 Z1109 85),(R (R (R Z2191 u44 44) u47 47) u171 171),Z3666,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3825⟩,⟨Z404,Z1432,(R u37 (R u21 Z2710 21) 37),Z4021⟩,⟨(R u111 (R u79 Z763 79) 111),Z1620,(R u121 Z2930 121),(R (R Z4124 u107 107) u112 112)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1911 37),Z3417,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1215,(R (R Z2563 u58 58) u178 178),Z3916⟩,⟨Z479,(R u85 Z1481 85),Z2777,Z4043⟩,⟨(R u79 Z811 79),Z1658,Z2999,Z4144⟩,⟨Z1038,(R u36 Z2016 36),Z3500,Z1038⟩⟩,⟨⟨Z141,Z1235,Z2629,(R Z3943 u14 14)⟩,⟨Z522,Z1529,(R Z2830 u63 63),(R Z4068 u106 106)⟩,⟨Z903,Z1737,Z3158,Z903⟩,⟨(R u85 Z1073 85),(R u57 Z2067 57),Z3602,(R u85 Z1073 85)⟩⟩,⟨⟨Z181,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u36 Z2659 36),(R Z3985 u91 91)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1550,Z2903,Z4088⟩,⟨Z944,(R u36 Z1825 36),(R u127 Z3294 127),Z944⟩,⟨(R u21 Z1130 21),(R (R (R Z2195 u44 44) u47 47) u171 171),Z3694,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1191,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3871⟩,⟨(R u1 Z415 1),(R (R Z1444 u91 91) u124 124),(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨Z777,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2934 121),(R Z4128 u107 107)⟩,⟨Z1016,(R u101 Z1934 101),Z3427,Z1016⟩⟩,⟨⟨(R u1 Z102 1),Z1219,Z2589,(R Z3924 u91 91)⟩,⟨Z486,Z1501,Z2792,Z4048⟩,⟨Z820,(R u37 (R u1 Z1678 1) 37),(R u57 Z3013 57),Z4150⟩,⟨(R u21 Z1044 21),(R u36 Z2022 36),Z3517,(R u21 Z1044 21)⟩⟩,⟨⟨Z153,(R u57 Z1248 57),Z2645,(R Z3947 u14 14)⟩,⟨(R Z534 u15 15),Z1536,(R u127 Z2841 127),Z4072⟩,⟨Z920,(R u36 Z1771 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z920⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),Z3608,(R u21 Z1078 21)⟩⟩,⟨⟨Z284,Z1337,(R u36 Z2663 36),(R Z3995 u106 106)⟩,⟨(R Z616 u108 108),Z1558,Z2910,Z4095⟩,⟨Z956,(R (R (R u36 Z1842 36) u44 44) u164 164),Z3318,Z956⟩,⟨(R u21 Z1141 21),Z2329,Z3749,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1197,Z2511,Z3900⟩,⟨(R u65 Z450 65),(R u21 Z1452 21),Z2753,Z4030⟩,⟨(R (R Z798 u14 14) u15 15),Z1647,(R u121 Z2939 121),(R Z4134 u112 112)⟩,⟨Z1023,(R u101 Z1939 101),Z3470,Z1023⟩⟩,⟨⟨(R u65 Z116 65),Z1223,Z2593,(R Z3930 u107 107)⟩,⟨Z497,Z1513,Z2797,(R (R Z4055 u91 91) u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z3105,Z4158⟩,⟨(R u21 Z1050 21),(R u36 Z2028 36),Z3524,(R u21 Z1050 21)⟩⟩,⟨⟨Z158,(R u121 Z1271 121),(R u36 Z2650 36),(R (R Z3952 u14 14) u112 112)⟩,⟨Z565,Z1540,Z2875,Z4077⟩,⟨Z925,(R u36 Z1775 36),Z3205,Z925⟩,⟨(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3644,(R u21 Z1085 21)⟩⟩,⟨⟨(R u79 Z331 79),Z1355,(R u60 (R u36 Z2667 36) 60),Z4003⟩,⟨(R u79 Z647 79),(R u127 Z1588 127),(R u57 Z2922 57),(R (R Z4114 u106 106) u107 107)⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z3323,Z969⟩,⟨(R Z1154 u151 151),Z2340,Z3773,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1167 85),(R Z2354 u14 14),Z3820⟩,⟨(R Z376 u136 136),(R (R Z1365 u28 28) u155 155),(R (R Z2697 u100 100) u124 124),Z4017⟩,⟨Z720,Z1608,(R u57 Z2927 57),(R Z4119 u106 106)⟩,⟨Z990,(R u37 Z1907 37),Z3352,Z990⟩⟩,⟨⟨(R u65 Z67 65),Z1205,Z2557,(R Z3909 u112 112)⟩,⟨Z473,(R u21 Z1464 21),Z2768,(R Z4040 u107 107)⟩,⟨(R u79 Z806 79),Z1655,(R u121 Z2977 121),Z4141⟩,⟨Z1035,(R u37 Z1970 37),Z3495,Z1035⟩⟩,⟨⟨(R u65 Z128 65),Z1228,(R Z2616 u179 179),Z3936⟩,⟨Z516,(R Z1525 u14 14),Z2812,(R Z4060 u91 91)⟩,⟨Z898,(R u36 Z1727 36),(R u127 (R u121 Z3132 121) 127),Z898⟩,⟨(R u85 Z1064 85),Z2053,Z3598,(R u85 Z1064 85)⟩⟩,⟨⟨Z172,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u60 Z2656 60),(R Z3959 u14 14)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1545,(R (R Z2885 u64 64) u184 184),(R Z4085 u112 112)⟩,⟨Z936,(R u36 Z1819 36),Z3210,Z936⟩,⟨(R u85 Z1111 85),(R (R (R Z2192 u44 44) u47 47) u171 171),Z3668,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1187,Z2450,Z3854⟩,⟨Z405,Z1434,(R u37 (R u21 Z2716 21) 37),(R Z4023 u106 106)⟩,⟨(R u111 (R u79 Z765 79) 111),(R (R Z1627 u28 28) u160 160),(R u121 Z2931 121),(R Z4125 u107 107)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1913 37),Z3418,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),Z1216,(R (R Z2565 u58 58) u178 178),(R Z3918 u14 14)⟩,⟨(R Z480 u14 14),(R u85 Z1490 85),Z2778,Z4044⟩,⟨Z814,(R u37 (R u1 Z1666 1) 37),(R u60 (R u57 Z3001 57) 60),Z4146⟩,⟨Z1039,(R u36 Z2017 36),Z3501,Z1039⟩⟩,⟨⟨Z149,(R u57 Z1239 57),Z2641,(R Z3944 u14 14)⟩,⟨Z528,Z1530,(R Z2832 u63 63),(R Z4069 u107 107)⟩,⟨Z904,(R (R Z1760 u100 100) u106 106),Z3166,Z904⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2070 57),Z3603,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z184,Z1328,Z2660,Z3987⟩,⟨Z612,Z1551,Z2907,Z4090⟩,⟨Z945,(R u36 Z1831 36),(R u127 Z3299 127),Z945⟩,⟨(R u21 Z1131 21),(R u37 Z2281 37),Z3696,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1192,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3872⟩,⟨(R u1 Z417 1),(R (R Z1445 u91 91) u124 124),(R u101 (R u85 Z2742 85) 101),Z4027⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2935 121),(R Z4129 u107 107)⟩,⟨Z1017,(R u101 Z1936 101),Z3428,Z1017⟩⟩,⟨⟨(R u1 Z103 1),Z1220,Z2590,Z3925⟩,⟨Z488,Z1504,Z2793,(R Z4050 u91 91)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R u57 Z3014 57),Z4152⟩,⟨(R u21 Z1045 21),(R u36 Z2023 36),Z3519,(R u21 Z1045 21)⟩⟩,⟨⟨Z155,(R u57 Z1251 57),Z2646,(R Z3948 u14 14)⟩,⟨(R Z538 u15 15),Z1537,(R u127 Z2850 127),Z4073⟩,⟨Z922,(R u36 Z1772 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z922⟩,⟨(R u21 Z1080 21),(R (R (R Z2112 u106 106) u107 107) u109 109),Z3610,(R u21 Z1080 21)⟩⟩,⟨⟨Z287,Z1338,(R u60 (R u36 Z2664 36) 60),(R Z3997 u107 107)⟩,⟨(R Z617 u108 108),(R (R Z1577 u15 15) u63 63),Z2911,Z4096⟩,⟨Z959,(R (R (R u36 Z1843 36) u44 44) u164 164),Z3319,Z959⟩,⟨(R u21 Z1142 21),Z2330,Z3756,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1199,(R u121 Z2516 121),(R Z3902 u91 91)⟩,⟨Z459,(R u21 Z1456 21),Z2764,Z4032⟩,⟨(R (R Z799 u14 14) u15 15),Z1648,(R u121 Z2941 121),(R Z4135 u112 112)⟩,⟨Z1024,(R u101 Z1940 101),Z3471,Z1024⟩⟩,⟨⟨(R u65 Z117 65),Z1224,Z2594,(R Z3931 u112 112)⟩,⟨Z499,Z1515,Z2799,(R (R Z4056 u91 91) u112 112)⟩,⟨Z883,Z1712,(R u57 Z3111 57),Z4159⟩,⟨(R u21 Z1053 21),(R u36 Z2029 36),Z3525,(R u21 Z1053 21)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1282 u81 81) u91 91),Z2651,(R Z3954 u14 14)⟩,⟨Z566,Z1541,(R (R Z2880 u64 64) u184 184),(R Z4081 u106 106)⟩,⟨Z927,Z1782,Z3206,Z927⟩,⟨(R u85 Z1103 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3661,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1358,Z2674,Z4005⟩,⟨(R (R Z669 u69 69) u109 109),(R u127 (R u79 Z1589 79) 127),(R u57 Z2923 57),(R (R Z4115 u106 106) u112 112)⟩,⟨Z972,(R u101 Z1890 101),Z3325,Z972⟩,⟨(R u85 Z1156 85),Z2341,Z3774,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),Z2375,Z3821⟩,⟨Z401,(R (R Z1366 u28 28) u155 155),(R (R Z2699 u100 100) u124 124),(R Z4018 u91 91)⟩,⟨Z721,Z1609,(R u57 Z2928 57),(R Z4120 u106 106)⟩,⟨Z992,(R u37 Z1908 37),Z3372,Z992⟩⟩,⟨⟨(R u65 Z68 65),Z1213,Z2560,Z3912⟩,⟨Z474,(R Z1470 u157 157),Z2770,(R Z4041 u112 112)⟩,⟨(R u79 Z808 79),Z1656,(R u121 Z2979 121),Z4142⟩,⟨Z1036,(R u37 Z1971 37),Z3496,Z1036⟩⟩,⟨⟨(R u65 Z129 65),Z1230,(R Z2618 u179 179),Z3938⟩,⟨Z520,(R Z1526 u14 14),Z2813,(R Z4061 u91 91)⟩,⟨Z899,Z1729,(R u121 Z3138 121),Z899⟩,⟨(R u85 Z1066 85),(R (R (R Z2058 u100 100) u103 103) u112 112),Z3599,(R u85 Z1066 85)⟩⟩,⟨⟨Z175,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u36 Z2657 36),Z3981⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1546,Z2889,(R Z4086 u112 112)⟩,⟨Z941,(R u36 Z1821 36),(R u127 Z3259 127),Z941⟩,⟨(R u85 Z1112 85),(R (R (R Z2193 u44 44) u47 47) u171 171),Z3670,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1188,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3866⟩,⟨Z406,Z1437,(R u37 (R u21 Z2719 21) 37),(R Z4024 u107 107)⟩,⟨(R u111 (R u79 Z766 79) 111),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2932 121),(R Z4126 u107 107)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1931 u166 166),Z3420,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1217,(R (R Z2567 u58 58) u178 178),Z3920⟩,⟨(R Z481 u14 14),Z1496,Z2790,Z4045⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),(R u60 (R u57 Z3002 57) 60),Z4148⟩,⟨Z1040,Z2019,Z3505,Z1040⟩⟩,⟨⟨(R u36 Z150 36),(R u57 Z1242 57),Z2642,(R (R Z3945 u14 14) u91 91)⟩,⟨Z532,Z1532,(R u127 Z2837 127),(R Z4070 u112 112)⟩,⟨Z906,Z1765,Z3168,Z906⟩,⟨Z1076,(R u57 Z2074 57),Z3604,Z1076⟩⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z1335,(R u60 (R u36 Z2661 36) 60),Z3989⟩,⟨(R Z613 u108 108),Z1553,Z2908,Z4092⟩,⟨Z946,(R u36 Z1834 36),(R (R Z3316 u112 112) u124 124),Z946⟩,⟨(R u21 Z1133 21),(R u37 Z2284 37),Z3742,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1193,Z2488,(R Z3896 u14 14)⟩,⟨(R u1 Z420 1),Z1447,(R u101 (R u85 Z2745 85) 101),Z4028⟩,⟨Z796,Z1643,(R u121 Z2936 121),(R Z4131 u107 107)⟩,⟨Z1020,(R u101 Z1937 101),Z3441,Z1020⟩⟩,⟨⟨(R u1 Z104 1),Z1221,Z2591,Z3927⟩,⟨Z491,Z1507,Z2794,(R Z4051 u91 91)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),(R u57 Z3015 57),Z4154⟩,⟨(R u21 Z1046 21),Z2025,Z3521,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z156 36),Z1256,Z2647,(R (R Z3950 u14 14) u106 106)⟩,⟨(R u79 Z539 79),Z1538,Z2859,Z4074⟩,⟨Z923,(R u36 Z1773 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z923⟩,⟨(R u21 Z1081 21),Z2124,Z3613,(R u21 Z1081 21)⟩⟩,⟨⟨Z288,Z1339,(R u60 Z2665 60),(R Z3999 u112 112)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1579 u15 15) u63 63),(R u57 Z2919 57),Z4099⟩,⟨Z962,(R (R (R u36 Z1844 36) u44 44) u164 164),Z3321,Z962⟩,⟨(R u21 Z1143 21),Z2332,Z3765,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1200,Z2541,Z3905⟩,⟨Z462,(R u21 Z1458 21),Z2765,(R Z4034 u91 91)⟩,⟨(R (R Z801 u14 14) u15 15),Z1650,(R u121 Z2943 121),(R Z4136 u112 112)⟩,⟨Z1025,(R u101 Z1941 101),Z3488,Z1025⟩⟩,⟨⟨(R u65 Z118 65),Z1225,Z2606,Z3933⟩,⟨Z502,Z1518,Z2802,(R Z4057 u91 91)⟩,⟨Z894,(R u36 Z1723 36),(R u57 Z3112 57),Z4163⟩,⟨(R u21 Z1057 21),(R u36 Z2030 36),Z3546,(R u21 Z1057 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1288,(R u60 Z2652 60),(R Z3955 u14 14)⟩,⟨Z567,Z1542,(R (R Z2881 u64 64) u184 184),(R Z4082 u106 106)⟩,⟨Z929,Z1785,Z3207,Z929⟩,⟨(R u85 Z1106 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3663,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R Z1362 u28 28) u155 155),Z2677,Z4006⟩,⟨Z713,(R u127 (R u79 Z1595 79) 127),(R u57 Z2924 57),(R Z4116 u106 106)⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1892 101),Z3326,(R (R Z983 u81 81) u91 91)⟩,⟨(R u85 Z1158 85),Z2343,Z3810,(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1180,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3823⟩,⟨Z403,Z1431,Z2700,Z4019⟩,⟨Z723,Z1614,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4122 u106 106)⟩,⟨Z995,(R u37 Z1910 37),Z3412,Z995⟩⟩,⟨⟨(R u65 Z70 65),Z1214,(R (R Z2562 u58 58) u178 178),Z3913⟩,⟨Z475,(R u85 Z1475 85),Z2776,Z4042⟩,⟨(R u79 Z809 79),Z1657,(R u121 Z2981 121),Z4143⟩,⟨Z1037,Z2011,Z3498,Z1037⟩⟩,⟨⟨(R u65 Z130 65),Z1231,(R Z2619 u179 179),(R Z3941 u14 14)⟩,⟨Z521,Z1527,(R Z2827 u63 63),(R Z4063 u91 91)⟩,⟨Z901,Z1732,(R u127 (R u121 Z3144 121) 127),Z901⟩,⟨(R u85 Z1068 85),(R (R (R Z2059 u100 100) u103 103) u112 112),Z3601,(R u85 Z1068 85)⟩⟩,⟨⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2658 60),Z3983⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1548,Z2902,Z4087⟩,⟨Z943,(R u36 Z1822 36),(R u127 Z3292 127),Z943⟩,⟨Z1129,(R (R Z2194 u44 44) u171 171),Z3689,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1189,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3868⟩,⟨(R u1 Z408 1),(R (R Z1442 u91 91) u124 124),(R u37 (R u21 Z2720 21) 37),(R Z4025 u112 112)⟩,⟨(R u79 Z771 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2933 121),(R Z4127 u107 107)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1933 101),Z3424,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1218,Z2588,Z3923⟩,⟨(R Z484 u14 14),Z1500,Z2791,Z4046⟩,⟨Z817,(R u37 (R u1 Z1677 1) 37),(R u60 (R u57 Z3003 57) 60),Z4149⟩,⟨Z1041,Z2020,Z3506,Z1041⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1245 57),Z2644,(R Z3946 u14 14)⟩,⟨(R Z533 u15 15),Z1533,Z2839,Z4071⟩,⟨Z908,(R u36 Z1770 36),Z3178,Z908⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3606,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1336,(R u60 Z2662 60),Z3990⟩,⟨(R Z614 u108 108),Z1554,Z2909,Z4094⟩,⟨Z954,(R (R (R u36 Z1839 36) u44 44) u164 164),Z3317,Z954⟩,⟨(R u21 Z1140 21),(R (R Z2299 u47 47) u173 173),Z3746,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1195,(R u57 Z2490 57),Z3898⟩,⟨(R u65 Z449 65),(R u21 Z1449 21),(R u101 (R u85 Z2746 85) 101),Z4029⟩,⟨Z797,Z1646,(R u121 Z2938 121),(R Z4133 u112 112)⟩,⟨Z1022,(R u101 Z1938 101),Z3443,Z1022⟩⟩,⟨⟨(R u65 Z115 65),Z1222,Z2592,(R Z3929 u106 106)⟩,⟨Z496,Z1511,Z2796,(R (R Z4054 u91 91) u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),(R u127 (R u121 Z3036 121) 127),Z4155⟩,⟨(R u21 Z1049 21),Z2026,Z3522,(R u21 Z1049 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1268 121),(R u60 Z2649 60),(R (R Z3951 u14 14) u107 107)⟩,⟨(R u79 Z543 79),Z1539,Z2872,Z4075⟩,⟨Z924,(R u36 Z1774 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z924⟩,⟨(R u21 Z1083 21),Z2135,Z3639,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1340,(R u36 Z2666 36),Z4001⟩,⟨(R u79 Z645 79),(R u127 Z1583 127),(R u57 Z2921 57),Z4100⟩,⟨Z968,(R u37 Z1885 37),Z3322,Z968⟩,⟨(R u21 Z1144 21),Z2335,Z3769,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1201,Z2548,(R Z3907 u106 106)⟩,⟨Z463,(R u21 Z1461 21),Z2766,Z4035⟩,⟨(R u79 Z804 79),Z1653,(R u121 Z2944 121),(R Z4137 u112 112)⟩,⟨Z1028,(R u37 Z1959 37),Z3489,Z1028⟩⟩,⟨⟨(R u65 Z126 65),Z1226,Z2613,Z3934⟩,⟨Z512,(R Z1521 u14 14),Z2803,(R Z4058 u91 91)⟩,⟨Z896,(R u36 Z1724 36),(R u57 Z3124 57),Z896⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,Z3559,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u36 Z161 36),Z1293,(R u36 Z2653 36),(R Z3956 u14 14)⟩,⟨Z570,Z1543,(R Z2882 u184 184),(R Z4083 u107 107)⟩,⟨(R Z930 u81 81),Z1791,Z3208,(R Z930 u81 81)⟩,⟨(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3665,(R u85 Z1108 85)⟩⟩,⟨⟨Z353,(R (R Z1363 u28 28) u155 155),Z2680,Z4009⟩,⟨Z718,(R u127 (R u79 Z1599 79) 127),(R u57 Z2925 57),(R Z4117 u106 106)⟩,⟨(R (R Z988 u81 81) u91 91),(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u109 109),Z3327,(R (R Z988 u81 81) u91 91)⟩,⟨(R u85 Z1159 85),Z2346,Z3816,(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
