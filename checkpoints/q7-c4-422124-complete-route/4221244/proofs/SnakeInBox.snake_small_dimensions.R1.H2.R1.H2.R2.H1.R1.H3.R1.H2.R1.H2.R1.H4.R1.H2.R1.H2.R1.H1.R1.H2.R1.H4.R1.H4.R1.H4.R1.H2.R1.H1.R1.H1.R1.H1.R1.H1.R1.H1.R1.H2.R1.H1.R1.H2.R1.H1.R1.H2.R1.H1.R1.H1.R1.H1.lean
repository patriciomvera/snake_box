import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952670539816) (lf 57349) (lf 57349)) (lf 1925307) (lf 110514274869385) (lf 1941613)) (node (node (lf 110512261111943) (lf 15033172052) (lf 110512261111943) (lf 110512261111943)) (lf 132504104607917) (lf 62128917192783) (lf 2007251)) (node (lf 12282159239) (lf 8254906427) (lf 14564376776) (lf 3260709)) (node (lf 125906229436549) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3285391))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (lf 12684992653) (lf 12175328519692063703106) (lf 62129856897103)) (node (node (lf 1771031555610981269512) (lf 131956428636256) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 12550840499) (lf 132506252353743) (lf 2056315)) (node (lf 414348759649124364) (lf 4362575917) (lf 6241869909) (lf 3244337)) (node (lf 100617059377319) (lf 46734143692805) (lf 130307497681061) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 125357211287616) (lf 4764803079) (lf 4764803079)) (lf 12819226791) (lf 6241755205) (lf 62129856946225)) (node (lf 14161207443) (lf 9002857884217955877012) (lf 5839167571) (lf 140754267521246)) (node (lf 6510092321) (lf 1432179320012849198) (lf 1826911) (lf 3211591)) (node (lf 26940786647049) (lf 43435608825863) (lf 131407277777063) (lf 15301640216))) (node (node (node (lf 22541129293831) (lf 15436636262) (lf 22541129293831) (lf 22541129293831)) (lf 62126769446953) (lf 6375989319) (lf 8892402629997261095088)) (node (lf 46732801122309) (lf 828762948696850582) (lf 531476438915366982) (lf 3293443)) (node (lf 29139809902597) (lf 35738356260897) (lf 14967038159) (lf 3211615)) (node (lf 8560118009301034123428) (lf 7896134315035445444742) (lf 132506789388457) (lf 15435874339)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094042157) (lf 8560262142083443769540) (lf 7584194637)) (node (node (lf 110512261177481) (lf 1925204) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 53331750395921) (lf 2056371)) (node (lf 18143619768341) (lf 16845856923) (lf 8255152219) (lf 3211559)) (node (lf 1368103) (lf 581699) (lf 6913040483) (lf 3187075))) (node (node (node (lf 10000343173) (lf 123157516910646) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 1925325) (lf 13503516619794991923246)) (node (node (lf 6493974569610265067656) (lf 131956697071716) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550824083) (lf 132505178579145) (lf 2056379)) (node (lf 10403111055) (lf 499765) (lf 6510321749) (lf 3309875)) (node (lf 127005875314855) (lf 97926090784102505085681668) (lf 8707908163813707907236) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 131954281152576) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 14832771277) (lf 62129789829168)) (node (lf 29138736029715) (lf 30239992635415) (lf 5839151123) (lf 137454927200446)) (node (lf 53330676293649) (lf 12953575607) (lf 1576312102422495310) (lf 3342663)) (node (lf 26391030824968) (lf 56630687948871) (lf 1071984270166999238) (lf 16107044888))) (node (node (node (lf 13745036271621) (lf 1925315) (lf 13745036271621) (lf 13745036271621)) (lf 91882494649641645491191848) (lf 6375989263) (lf 1007735)) (node (lf 47830433718291) (lf 101717107974313) (lf 531476438915268630) (lf 3178761)) (node (lf 55528894275589) (lf 35738289143840) (lf 53332689952801) (lf 3342687)) (node (lf 8560118009301034107016) (lf 1646665) (lf 1049465172316979368) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 4094009357) (lf 8560262142083443769480) (lf 110016382146554406048989228)) (node (node (lf 1216014781417381894) (lf 126458199326806) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 1466419) (lf 62127843385361) (lf 1126034062429536434)) (node (lf 17593863946260) (lf 4362575931) (lf 4501428942933745877018) (lf 3162411)) (node (lf 30239321546759) (lf 1630403) (lf 1876069) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 15772074038) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 1794243) (lf 16175194319)) (node (node (lf 7674638256168252833928) (lf 16107044971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32988906012692) (lf 132505178579089) (lf 8188166236)) (node (lf 999903581619568782) (lf 105565801365676) (lf 6241820749) (lf 3326271)) (node (lf 127005875298439) (lf 112713432342661) (lf 1892455) (lf 12080021528))) (node (node (node (lf 11208351879) (lf 1597524) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 15906480325) (lf 141303419363565)) (node (lf 1677893637) (lf 531458844581576726) (lf 981902380672499858) (lf 141303419248833)) (node (lf 123708011454609) (lf 12819325111) (lf 15101321431) (lf 3293515)) (node (lf 101716705222823) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 12885426211))) (node (node (node (lf 40133852274697) (lf 117661166649416) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 14966972615) (lf 1007699)) (node (lf 47832446984211) (lf 101717040857256) (lf 122609976533143) (lf 3162383)) (node (lf 99517413531813) (lf 106115557171361) (lf 53332488618016) (lf 3309923)) (node (lf 483375) (lf 44535120437257) (lf 893035) (lf 13087604776)))) (node (node (node (node (lf 1089541) (lf 15772057652) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 745551) (lf 130307497500845)) (node (node (lf 927837190414786694) (lf 125359358771296) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 101553901350691461298487312) (lf 974903)) (node (lf 4093861909) (lf 35738221977645) (lf 14698569883) (lf 3309867)) (node (lf 56628540137479) (lf 46734412161093) (lf 59380406698052) (lf 9664225296))) (node (node (node (lf 7231862348606289805445) (lf 109964048269376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702695) (lf 5436448837) (lf 131407143362735)) (node (lf 5570224147) (lf 6936804533563976614036) (lf 132506252353681) (lf 7248511036)) (node (lf 4362346521) (lf 11732417495893935570990) (lf 123160135155916) (lf 3227973)) (node (lf 1384489) (lf 1026932878448541828) (lf 495452590436827174) (lf 13422362648))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 62125695672361) (lf 1695823) (lf 141303419314353)) (node (lf 46730922074117) (lf 105015777091735) (lf 46734747664404) (lf 3195139)) (node (lf 811043) (lf 1564855) (lf 14967070935) (lf 3244369)) (node (lf 128105521160357) (lf 118210990497927) (lf 132506789404873) (lf 688163))) (node (node (node (lf 79791760533807327459983364) (lf 13422649416) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 106114751766697) (lf 16040714383) (lf 679987)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 999917878962077846) (lf 3293463)) (node (lf 125906229469349) (lf 7121298999747529801888) (lf 141302345441441) (lf 3342701)) (node (lf 1532077) (lf 43985364615176) (lf 1941739) (lf 123156577386536))))) (node (node (node (node (node (lf 286725) (lf 100067638165556) (lf 286725) (lf 286725)) (lf 128655344124076) (lf 128106595147913) (lf 7584194661)) (node (node (lf 92918464454789) (lf 15301640276) (lf 92918464454789) (lf 92918464454789)) (lf 132503030833297) (lf 53331750395977) (lf 2007219)) (node (lf 14429642887) (lf 12819341499) (lf 15034163400) (lf 3309861)) (node (lf 810742502202318980) (lf 9445602263833815416992) (lf 9445746397715736690848) (lf 3309935))) (node (node (node (lf 4630683653) (lf 109963377180726) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 1695949) (lf 62129856897071)) (node (node (lf 2951695242168969052172) (lf 126459138850916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12148170899) (lf 123709085573265) (lf 1007707)) (node (lf 414364153214615564) (lf 532541) (lf 6241869909) (lf 3309873)) (node (lf 96218610196615) (lf 55530236715013) (lf 128108474179749) (lf 123154966773776))) (node (node (node (lf 4764852231) (lf 126456722931776) (lf 4764852231) (lf 4764852231)) (lf 11745419407) (lf 7315497029) (lf 62129856716849)) (node (lf 14161240211) (lf 9002857885867424645268) (lf 6107603027) (lf 140754267521214)) (node (lf 35736342700049) (lf 106115691405495) (lf 53332690034775) (lf 3227975)) (node (lf 26391030841380) (lf 56630687899719) (lf 128108608413863) (lf 15435874328))) (node (node (node (lf 22541666164743) (lf 876611) (lf 22541666164743) (lf 22541666164743)) (lf 62125695639569) (lf 7449731143) (lf 9445818464107209818288)) (node (lf 10000416900) (lf 855785096552431766) (lf 423386199232135190) (lf 3318163)) (node (lf 55528894308389) (lf 35738356162593) (lf 1827031) (lf 3277151)) (node (lf 8560081976655523119240) (lf 8486430125394151096454) (lf 128108474212521) (lf 876579)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 7969930299079227113608) (lf 7584194605)) (node (node (lf 900799099506311300) (lf 16107044948) (lf 900799099506311300) (lf 900799099506311300)) (lf 132504104607889) (lf 62127843418129) (lf 1859795)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 6376087635) (lf 3227943)) (node (lf 30239724216359) (lf 680003) (lf 106993846205060452603936802) (lf 3219847))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1695939) (lf 16175194343)) (node (node (lf 7674566190327676371080) (lf 15435915366) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1482805) (lf 114912724066449) (lf 16846119099)) (node (lf 14966546575) (lf 499757) (lf 6510321741) (lf 3162431)) (node (lf 127004935774343) (lf 97926681079912863791333380) (lf 9003056068993060733092) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 15906513101) (lf 62129789599792)) (node (lf 46730922074131) (lf 34638307581975) (lf 14698602707) (lf 17248952545)) (node (lf 12953329809) (lf 12953575607) (lf 123710025195735) (lf 3162443)) (node (lf 101716168335525) (lf 56630687883271) (lf 1071984270166999206) (lf 11274616867))) (node (node (node (lf 22541666164741) (lf 16107044931) (lf 22541666164741) (lf 22541666164741)) (lf 91882494582086001678942224) (lf 14027448519) (lf 974931)) (node (lf 30238247673863) (lf 106115288719529) (lf 119311441748167) (lf 3211529)) (node (lf 88253503491431971867082756) (lf 35738289045536) (lf 53332622934096) (lf 3162467)) (node (lf 385069) (lf 44535120453701) (lf 1080992019110232232) (lf 100066832859176)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 8560262142083443753096) (lf 132507057823949)) (node (node (lf 1216014783430647814) (lf 14362173526) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3691421747) (lf 62128917192721) (lf 16443547829)) (node (lf 13745371906056) (lf 4094124085) (lf 14967087323) (lf 3195179)) (node (lf 56628540153895) (lf 1728707) (lf 59930162520133) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 131953610063926) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 1925339) (lf 16175194287)) (node (node (lf 1204243) (lf 16108052592) (lf 1204243) (lf 1204243)) (lf 29140413874196) (lf 132506252353737) (lf 8188166204)) (node (lf 999903581619536014) (lf 1564735) (lf 6241820749) (lf 3350935)) (node (lf 819750800968704134) (lf 125907571875973) (lf 61029808136231) (lf 12214255640))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 13758931085) (lf 141303419363561)) (node (lf 3556974613) (lf 531454995955236886) (lf 51132995510293) (lf 141303352131776)) (node (lf 303139) (lf 12819325111) (lf 15101321431) (lf 3342667)) (node (lf 128104984289447) (lf 118211393167559) (lf 132506789404901) (lf 548899))) (node (node (node (lf 40134926016521) (lf 123158724870216) (lf 40134926016521) (lf 40134926016521)) (lf 106114751783057) (lf 16040714439) (lf 1007667)) (node (lf 47832446984199) (lf 105565532897448) (lf 999917878962176198) (lf 3211535)) (node (lf 95119098552453) (lf 141300197728433) (lf 123710025179297) (lf 3342691)) (node (lf 483363) (lf 43985364631620) (lf 909419) (lf 109962437656616)))) (node (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 876623) (lf 1080994218401956012)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 123709085573321) (lf 7986798679)) (node (lf 4093911061) (lf 4362575925) (lf 1810525) (lf 3326251)) (node (lf 88858040197222780681601030) (lf 55530505183301) (lf 59380406698020) (lf 13087408144))) (node (node (node (lf 1105927) (lf 12885590080) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 6241787981) (lf 8855513644349823500462)) (node (lf 10134659219) (lf 9002857885867424759972) (lf 8855446076609906966728) (lf 17249034479)) (node (lf 6509830169) (lf 1432179870104240182) (lf 15034196186) (lf 3293509)) (node (lf 26940786663461) (lf 1630279) (lf 531481387455791142) (lf 688152))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605713) (lf 5436465223) (lf 141303419117745)) (node (lf 46732801155093) (lf 105015642742935) (lf 50583239688212) (lf 3227907)) (node (lf 1351717) (lf 1564847) (lf 14967070935) (lf 3293521)) (node (lf 128105521225897) (lf 127007083520135) (lf 132506789404841) (lf 14362001443))) (node (node (node (lf 79791760605864921497911300) (lf 15772221512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318390276241) (lf 1712209) (lf 549504032302579762)) (node (lf 12282159251) (lf 4094124083) (lf 999917328870719638) (lf 3178789)) (node (lf 125905424130181) (lf 9445602264933595545776) (lf 9445746397716005191888) (lf 3162479)) (node (lf 1925293) (lf 114912455614661) (lf 1958123) (lf 125355600674856))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 1417261) (lf 128107668906181) (lf 62129722662989)) (node (node (lf 110510650499205) (lf 15435874388) (lf 110510650499205) (lf 110510650499205)) (lf 106114751733905) (lf 62127843418185) (lf 2056419)) (node (lf 14429905047) (lf 16845873339) (lf 1794139) (lf 3326245)) (node (lf 1026915284316102788) (lf 1597507) (lf 9445746396616225063072) (lf 3342703))) (node (node (node (lf 4630814725) (lf 12214501430) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 1679555) (lf 13503521126143666995278)) (node (node (lf 2951695242168969052168) (lf 15301697636) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 12550856883) (lf 132505178595473) (lf 1007675)) (node (lf 414364153214566412) (lf 4094074925) (lf 53332555767885) (lf 3227955)) (node (lf 127005338443943) (lf 55531042086981) (lf 9003074085041039229124) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 12885778496) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 5167947789) (lf 62129722499121)) (node (lf 1220629) (lf 1499191) (lf 5704933395) (lf 140754267390142)) (node (lf 53328528744465) (lf 12953575611) (lf 53332690001999) (lf 3260743)) (node (lf 22542538801160) (lf 47833655336967) (lf 131407143526599) (lf 876568))) (node (node (node (lf 40133852209159) (lf 1925187) (lf 40133852209159) (lf 40133852209159)) (lf 62126769446929) (lf 5302181903) (lf 9445818464106941382832)) (node (lf 1237015) (lf 855784546461073558) (lf 531476438915366934) (lf 3326211)) (node (lf 55528088969221) (lf 35738221944865) (lf 1843297) (lf 3293535)) (node (lf 8560118005452542083208) (lf 8486466154191170060422) (lf 132506789159081) (lf 1925155)))) (node (node (node (node (lf 1204357) (lf 12080283700) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 8560226109437932765320) (lf 7315693645)) (node (node (lf 9887797121270329483268) (lf 123159664394326) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8855301943827497320616) (lf 62128917192777) (lf 1859763)) (node (lf 18143619768329) (lf 1548349) (lf 8255168603) (lf 3309863)) (node (lf 25841275035655) (lf 811075) (lf 15504023779) (lf 9663873040))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 1794255) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 15772467302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661720085) (lf 132506252353741) (lf 8255283261)) (node (lf 999887088542466190) (lf 106115557187765) (lf 6510321741) (lf 3211583)) (node (lf 100617059360903) (lf 97926681115943859833552900) (lf 9003074083391570215076) (lf 286744))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 14027432077) (lf 62129655382064)) (node (lf 5704425491) (lf 279253416822489110) (lf 14430134419) (lf 17248952513)) (node (lf 15100813457) (lf 12953575599) (lf 15101321435) (lf 3195211)) (node (lf 92919941079177) (lf 98530627489893313900199942) (lf 1044962122311188646) (lf 12080021539))) (node (node (node (lf 40133852209157) (lf 16107724912) (lf 40133852209157) (lf 40133852209157)) (lf 91882494649641645491191824) (lf 14966989007) (lf 974899)) (node (lf 47830433718279) (lf 106115288703145) (lf 119311441649815) (lf 3195149)) (node (lf 88255274378863047984037892) (lf 35738154827808) (lf 53332622934048) (lf 3195235)) (node (lf 483373) (lf 40136939708425) (lf 1080992018976014504) (lf 105564391079976)))) (node (node (node (node (lf 1597587) (lf 126455917625396) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 647245) (lf 132507057823917)) (node (node (lf 9731956871) (lf 15772336214) (lf 9731956871) (lf 9731956871)) (lf 3959857203) (lf 101553310987325458780586000) (lf 974951)) (node (lf 17593863946248) (lf 4094124085) (lf 16846135515) (lf 3244331)) (node (lf 56627600613383) (lf 1859779) (lf 55531981545509) (lf 100065222246416))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 1053962173398220994) (lf 16040911055)) (node (lf 1543675923) (lf 32988905898004) (lf 123709085524113) (lf 8188035132)) (node (lf 1318945) (lf 35738356244535) (lf 761941) (lf 3178821)) (node (lf 1035923583082487942) (lf 125907840311429) (lf 531485236082262086) (lf 12885426200))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 35737416605737) (lf 14832738445) (lf 141303419347177)) (node (lf 5704458261) (lf 531458844581478422) (lf 50583239802948) (lf 3162371)) (node (lf 319523) (lf 1564859) (lf 15101321423) (lf 3178833)) (node (lf 101716168335497) (lf 127007486189767) (lf 128108608659657) (lf 1597475))) (node (node (node (lf 40134926082057) (lf 125357748158536) (lf 40134926082057) (lf 40134926082057)) (lf 132504104607919) (lf 13893165199) (lf 811091)) (node (lf 10256632912558071889926) (lf 105565532881064) (lf 999917878962176150) (lf 3211543)) (node (lf 125905692598437) (lf 141300197728417) (lf 123709890961617) (lf 3178861)) (node (lf 10994736881380318609442) (lf 40136872591368) (lf 876643) (lf 11274977320)))) (node (node (node (node (lf 2483101701) (lf 105565330604086) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 745539) (lf 1067481769849749676)) (node (node (lf 26940249612297) (lf 15033262176) (lf 26940249612297) (lf 26940249612297)) (lf 92484965266054652776169490) (lf 132505178595529) (lf 7986798647)) (node (lf 4093812749) (lf 4362575925) (lf 53332555817045) (lf 3178801)) (node (lf 88859811084653856798556166) (lf 42336097181701) (lf 55531914428452) (lf 109960827043856))) (node (node (node (lf 1543577607) (lf 117660629778496) (lf 1543577607) (lf 1543577607)) (lf 11879702671) (lf 7315529805) (lf 1974385)) (node (lf 14161191059) (lf 9002857885867424759956) (lf 8265082710607389065360) (lf 16846282943)) (node (lf 4362346513) (lf 1432179870104240174) (lf 14832845004) (lf 3342661)) (node (lf 22542605918217) (lf 47834058006599) (lf 531485236082032678) (lf 14362001432))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 62126769446957) (lf 6376005711) (lf 9445818464107210014928)) (node (lf 5704425477) (lf 855785096552530086) (lf 1761367) (lf 3252619)) (node (lf 29140078370853) (lf 1581121) (lf 1827035) (lf 3342673)) (node (lf 128105521160329) (lf 127008023109831) (lf 128108608430249) (lf 15033172003))) (node (node (node (lf 92918464454791) (lf 131954818023496) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 53331750412361) (lf 2056437)) (node (lf 14429642899) (lf 8254890043) (lf 123709622509769) (lf 3195173)) (node (lf 125906229502117) (lf 9445602264933595545760) (lf 8302034753247350751392) (lf 3211631)) (node (lf 1532079) (lf 119310502125765) (lf 1925347) (lf 11275165736))))) (node (node (node (node (node (lf 286727) (lf 12080144436) (lf 286727) (lf 286727)) (lf 3288703013) (lf 119310502109321) (lf 62129722662957)) (node (node (lf 110512261111941) (lf 876628) (lf 110512261111941) (lf 110512261111941)) (lf 132504104607913) (lf 62128917192781) (lf 2056403)) (node (lf 118209782145159) (lf 12550824091) (lf 6376104027) (lf 3162407)) (node (lf 1026919682631049348) (lf 565315) (lf 1859683) (lf 3252619))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 8707709976289488437388) (lf 1794253) (lf 13503521126143666798638)) (node (node (lf 2951695242168969035784) (lf 15772450916) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12282388627) (lf 123709085556937) (lf 2056411)) (node (lf 14966595735) (lf 4094074925) (lf 6510321749) (lf 3277107)) (node (lf 100616656707719) (lf 55531042021381) (lf 9003074085041039229092) (lf 9664552976))) (node (node (node (lf 4764917767) (lf 15772155968) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 14027432133) (lf 62129789829200)) (node (lf 1677893651) (lf 34638307680279) (lf 6107619411) (lf 140753462083774)) (node (lf 53330676293657) (lf 106115691372719) (lf 1576312652513886286) (lf 3293511)) (node (lf 26391030841352) (lf 56629748359175) (lf 131407143297191) (lf 1925144))) (node (node (node (lf 40134925950983) (lf 1597547) (lf 40134925950983) (lf 40134925950983)) (lf 91880723694654925561987088) (lf 7449862223) (lf 9445818463007429755056)) (node (lf 30238247673875) (lf 106115288719541) (lf 531472590289027094) (lf 3350935)) (node (lf 55528894341157) (lf 35738289143856) (lf 53332690051105) (lf 3318163)) (node (lf 8560118009301034123400) (lf 8486466157489704943750) (lf 1080992019110461608) (lf 16107044899)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 8560262138234951729288) (lf 7315693613)) (node (node (lf 112161729912964) (lf 125358687682646) (lf 112161729912964) (lf 112161729912964)) (lf 8855234388183685070992) (lf 53331750363153) (lf 1728691)) (node (lf 18143619751945) (lf 4362575931) (lf 6376087579) (lf 3326247)) (node (lf 56628003282983) (lf 1614019) (lf 1053968771944571074) (lf 9663963152))) (node (node (node (lf 10000375941) (lf 12214689846) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 1925327) (lf 132507192058031)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32988906012708) (lf 123709085556881) (lf 7315628093)) (node (lf 999903581619568790) (lf 106115557138605) (lf 794717) (lf 3277119)) (node (lf 127005875364007) (lf 125907840344261) (lf 9003074085041038983332) (lf 11274616856))) (node (node (node (lf 13355786375) (lf 688195) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 14832738501) (lf 132507192107241)) (node (lf 46732801122323) (lf 531458844581576742) (lf 14698569875) (lf 17248821441)) (node (lf 15101075617) (lf 1581247) (lf 123710025162959) (lf 3244363)) (node (lf 128104447402149) (lf 98531217785703672605851654) (lf 1071984270166769830) (lf 12214255651))) (node (node (node (lf 22541666230281) (lf 13422461000) (lf 22541666230281) (lf 22541666230281)) (lf 106114751783081) (lf 16040730831) (lf 1007715)) (node (lf 47832447000599) (lf 105565532897460) (lf 118211661586583) (lf 3326221)) (node (lf 88255274414894044026257412) (lf 106115691389089) (lf 53332622835744) (lf 3228003)) (node (lf 385059) (lf 44535120453641) (lf 1925227) (lf 11274838056)))) (node (node (node (node (lf 106662426886276) (lf 12080472116) (lf 106662426886276) (lf 106662426886276)) (lf 12685025453) (lf 745549) (lf 132507057627309)) (node (node (lf 11745239183) (lf 131955757547606) (lf 11745239183) (lf 11745239183)) (lf 3557187603) (lf 101553901283135817486237712) (lf 974935)) (node (lf 17593863929864) (lf 499771) (lf 14832853147) (lf 3260715)) (node (lf 56628540203047) (lf 1613893) (lf 59930162274341) (lf 105562780467216))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 4058562945784431820814) (lf 1679437) (lf 16040911023)) (node (lf 3422724115) (lf 103916265447589) (lf 132505178546321) (lf 67077457805372)) (node (lf 2214797329) (lf 35738356211759) (lf 761933) (lf 3195205)) (node (lf 1035927981531652230) (lf 918844288368394372) (lf 531485236082262054) (lf 1597464))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 26941055115281) (lf 15906480269) (lf 141303419347121)) (node (lf 29138736029701) (lf 105015777091751) (lf 50583239802900) (lf 3187075)) (node (lf 417827) (lf 12819292335) (lf 1843423) (lf 3211601)) (node (lf 101716168319113) (lf 127008023060679) (lf 128108608659625) (lf 13422362659))) (node (node (node (lf 79790579942186610048679940) (lf 126457259802696) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132503030849681) (lf 16040845519) (lf 811059)) (node (lf 10256777027746147745798) (lf 1531963) (lf 972895731106496662) (lf 3277079)) (node (lf 99517145063557) (lf 141300197695665) (lf 141302345474257) (lf 3309933)) (node (lf 1433773) (lf 43985364631560) (lf 1007723) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 12214362166) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 876635) (lf 1957999)) (node (node (lf 44533509398537) (lf 15772418144) (lf 44533509398537) (lf 44533509398537)) (lf 12282405043) (lf 114912858284177) (lf 7986667575)) (node (lf 6241624085) (lf 4362575917) (lf 6510321755) (lf 3211569)) (node (lf 88859811120685952352403462) (lf 55531042054213) (lf 59380406452260) (lf 9664364560))) (node (node (node (lf 2617319431) (lf 123158187999296) (lf 2617319431) (lf 2617319431)) (lf 16040468655) (lf 5436448781) (lf 62129856946257)) (node (lf 10403111059) (lf 9002839869819446395028) (lf 1728595) (lf 16040845503)) (node (lf 6509830161) (lf 1432179870104207406) (lf 15034196172) (lf 3162439)) (node (lf 26940786663433) (lf 56630151028807) (lf 131407277777095) (lf 15033171992))) (node (node (node (lf 13745036271623) (lf 15435874371) (lf 13745036271623) (lf 13745036271623)) (lf 35737416572945) (lf 7449747535) (lf 9445818464107210014896)) (node (lf 5704687637) (lf 855785096552530070) (lf 52232641372183) (lf 3260675)) (node (lf 55528357437477) (lf 35738356260913) (lf 14967038159) (lf 3162463)) (node (lf 6789194545579406164104) (lf 127008023044231) (lf 132506789388489) (lf 15301640227))) (node (node (node (lf 110510650499207) (lf 14362001492) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766673) (lf 62127843434569) (lf 2007267)) (node (lf 118209782145171) (lf 4228341787) (lf 15034163414) (lf 3227941)) (node (lf 125905692565637) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 3244399)) (node (lf 1925295) (lf 128106595147973) (lf 2056427) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a45ac3c309c1 0xb7a15cc2b90d06 0x130427242c3853e 0x1ac433884d4916f) (w 0xd141a682029173 0x22ee2ee840c868b 0x138e274866b09c5 0x13a614980db0561)) (q (w 0xb4a45ec55f09e5 0x16ba45fc5bb0cee 0x2622d4c5a90cfe 0x1a342e545af8492) (w 0x230e07781109183 0x1392462c6870d81 0xb42463c66d0cf2 0x130426b48c98526))) (q (q (w 0xb040eb82bc9197 0x153c1e984f883af 0x233e06982b0919b 0x1d32468c5890b69) (w 0x1b3c2bf48d38f16 0x80a46ac14f0aae 0xd6417148d786b6 0x236e33a859c91b3)) (q (w 0x210246ec35905bd 0x237e3f688390bc6 0xf5c470c1a90b99 0x23961eb85cc91c7) (w 0x13d2473c3d709ed 0xbb43da48e98aa6 0x229c10148eb8f5e 0x13e2476c17102f2)))) (q (q (q (w 0x16a477c55107b2 0x1bd407a405b8356 0x23ce0b8820291e3 0x80a47ac6f501ed) (w 0xa4c15948f784f2 0x1b8e37186f891f3 0x108438c87670ea1 0x18cc10146f983ea)) (q (w 0xa1c1bd48fb8bf6 0x7d4373871a91fb 0x23fe10a82028e37 0x173a480c4c109b1) (w 0xd4c10149038352 0x241e30187c0920b 0xb82484c55309f1 0x19e426c490b8d1e))) (q (q (w 0x1c6638c81f4921b 0x243e2ee81ab03cd 0x1b12488c2870701 0x14bc09249138cfa) (w 0x24560b182b4824b 0x14bc48bc6030d71 0x90411c83789233 0x2476132836c9237)) (q (w 0xaba355c6ab0d21 0x1cc3c6491f8652 0x248e3c386da9243 0x186a492c0090e2a) (w 0x249e2d285ab043e 0x186c10d821f03d1 0x24491874e9253 0x23cc15f49238842))))) (q (q (q (q (w 0x24ae14982ae91e7 0x166a496c7870e9d 0xa4c167492f8cde 0x1b9637386e49263) (w 0x1662373c6a70d21 0x24d626a89338cea 0xaf41a8821d0405 0xd4614f82c3057e)) (q (w 0x70a49bc2a50d21 0xa94101493982c6 0x14a406f84d69277 0x24fe0b1859c927b) (w 0x2506420839f1071 0x20ca4a1c69f09c1 0x250a4a2c82b0c06 0x12342b849438982))) (q (q (w 0x11ac30b8434928f 0x25261c886650cbe 0x252e332821b0cb9 0x80a4a6c65d0c3a) (w 0x182c359494f8d52 0x254e1cf84d492a3 0x224aac6010d61 0xdea36dc6dd0db6)) (q (w 0x135a36ec2410472 0x21f24abc2b30cf2 0xb4a4acc8750c06 0x1bc08a495b8ce6) (w 0x257e26586aa92bb 0x204a4b0c07507e9 0x1ad24b1c80b073e 0x18043304965863a)))) (q (q (q (w 0x394088496788f6 0x20ac1cf882292d3 0x25b622186b092d7 0xaea4b7c0c509b5) (w 0xa7c40c4971853e 0x25d60d2820292e7 0x1d44bbc48d07ed 0x25ee06d88f892f3)) (q (w 0xac2492c92503e9 0xc7406d897d8ce6 0xc744be497f92ca 0x1c540fa497d92ca) (w 0x260633b82ce8e2b 0x260e26b86710d61 0x10824c2c66f0b31 0xcb4101474f8e9e))) (q (q (w 0x1a2418288f2930f 0x19c435a48f38bfe 0x1b224c5c4d51313 0xe7c1f9498d8a82) (w 0x264648682b2931f 0xaca4c9c21d0579 0x1c43c8499581b6 0x149426a499780ea)) (q (w 0x1b5c36a80089333 0x1b5e29484d68dab 0x15b24cdc5290ad9 0x3bc273499d8276) (w 0xd2c361499f8d3e 0x268e07284e29343 0x1b224a7c5ff129d 0x15b24d2c6a70aba)))))) (q (q (q (q (q (w 0x1bc3d049a78a82 0x26ae1cb84d49353 0x21024d6c0eb0229 0x26be0ad81630b56) (w 0xb3616a866d0599 0x1b408b42d58666 0x26c614982d28cdb 0xb4a4d9c05d0229)) (q (w 0xcc24dac4e70cf2 0x1b224dbc223060a 0x35c08b49b986b2 0x26f60b181c49377) (w 0xac44dfc6730d69 0x270e14882de9383 0x1b224e2c0751379 0x253c10189c786aa))) (q (q (w 0xca406f82b09393 0x273630186b09397 0xc1e18483070d21 0x152421088d30ec1) (w 0x6cc1a986c88613 0x271a469c1fd0d52 0x90c04c49c78d52 0x261e19789868133)) (q (w 0x16024e7c21d0661 0x15f24e8c51b026a 0x4e41b649d38aa6 0x14d435a49d58646) (w 0x197a4ecc32913af 0x71a4edc6650896 0x19d42da49dd80ea 0x261a4f0c4e713bf)))) (q (q (q (w 0x278e1c0837d04e6 0xdf41c1827f0689 0x279e04b80ae93cb 0x89a4f4c53509ad) (w 0x80a327c2810c9e 0x85c14749eb8c6e 0x27b61c0837d047e 0xcc4b883030661)) (q (w 0x132c2a584f293df 0x3fc26684f693e3 0xd2c2a886c489ef 0x1d4037879c93e7) (w 0x27d62ab86c48f3b 0x13624fbc3970b59 0x1e2c39b49f99282 0x16417047378eae))) (q (q (w 0x56c15c49fb80ae 0x27fe33a85ba93fb 0xe02500c58d0b95 0x154c2c14a0384ea) (w 0x281e30186b2940b 0xb72504c3bb0ba1 0x282e1a586c30b82 0xafc15e8303139d)) (q (w 0x283624883f8939f 0x8e41c04a0f80e6 0x261c13f83829423 0x5444f1834d068a) (w 0xd1c14082029427 0x28561be83830686 0xb7250bc9ff09cd 0xac15c4a198696))))) (q (q (q (q (w 0x15442794a1b8052 0x287e2e386c8943b 0x27ca510c0c513f9 0x1b3c1c049f38d9e) (w 0xb6c02a81b29447 0x14d44654a258482 0x28a614f8a18944f 0x23fa515c3c309cd)) (q (w 0x13c2e648ff8476 0x28be34b88b6945b 0x279a518c5d10bd5 0x1a3415f4a3386e6) (w 0x1b940044a358cfe 0x28de03983f88dcb 0x193251cc275130d 0x284416e4a3b8922))) (q (q (w 0x19f44d04a11868e 0x28fe0d882e0947b 0xe0c1c08347130d 0x24161ab89049483) (w 0x290e3498181057d 0xb82522c24505b9 0x291e14f82c30482 0xafa524c5890b6d)) (q (w 0xc344fe49939326 0x292e30f86c893fb 0x97c3d54a4d8666 0xc143484a4f84c2) (w 0x294e48282c294a3 0xf0c52ac5890b75 0x98c3e44a578d36 0xd2c1614a598f1a)))) (q (q (q (w 0x29764a786c294b7 0x297e3cf82631115 0x298625985d90821 0x27a2531c23f129d) (w 0x16342e44a6581be 0x1e5c131884894cf 0x1b14319894e94d3 0xccc3624a6b8d8e)) (q (w 0x29b633986a105a2 0x24b6210892d0e71 0x180c3048a6f8756 0x271c46b8a6a94e3) (w 0x28e450a48d78c56 0xa041c14a159482 0x1a142d64a39865e 0x80c1aa86c49483))) (q (q (w 0x11e42d74a73929e 0x26602880988b5f 0x18ea1f3c39107cd 0xe441f1463b8bf6) (w 0x163e1ca858e87c7 0x13421f0c39107c1 0xe3c1dc44d18726 0xede1c783b68773)) (q (w 0xf92466c4fd1199 0x17e430d43e58722 0x18762fc861c8c37 0x184252dc2e714b5) (w 0x5540cd46118be2 0x67e0aa819e8337 0xa720cec1550339 0xe1c1d6429d82ae))))))) (q (q (q (q (q (q (w 0xeae1c383aa875b 0xf421e6c3890799 0xe241e743d18712 0x5ae0a9816a879f) (w 0xea2313c5f30c4d 0x17cc31443a9870e 0x18962f986248c53 0x5b22c5c5f50b15)) (q (w 0x54c0b7416d82a6 0x23be27e88ee82df 0x22d2487c081121d 0x7ec4a448b58d36) (w 0x23ce33e88f29293 0x284a494c5f91251 0x17c45384a138d9e 0x29b63348a6c94e3))) (q (q (w 0x28aa1a8ca4706a1 0x1b840044a2b8d36 0x1b6636c80088dc3 0x7d2004c6df0011) (w 0x1c4c0fa46df8e22 0x7d638b81f48e23 0xa72389c7250539 0x1ca414e47178e4e)) (q (w 0x1c963a58420853b 0x1082393c74d0841 0x1d4c21047298ea2 0x1d2e3b7858a8843) (w 0x162a3a6c7730b15 0x1dc42c547518eda 0x162e3b5858a8ea7 0x1bc2395c7890e55)))) (q (q (q (w 0x1e2438346f18f12 0x1cfe3c4873e8e0f 0x1dea3afc7890ebd 0x1e2436f476b8f12) (w 0x1c963c487248dbf 0x1bb22c5c7890b15 0x1e2c37e46ed8f16 0x1b663c586d88dfb)) (q (w 0x1c9a388c78b0e21 0x1e2c3a847278f16 0x1bfe3c386fe8ea3 0x1ce2385c7870e15) (w 0x1e1c3a147398f0e 0x1c4e3c387128e87 0x1c023a5c7870e95 0x1e043a247018f02))) (q (q (w 0x263c080088e8b 0x1cea0fac78103e9 0x1d9c3a3473b8ece 0x1d6e3b3875a8e8f) (w 0x1b823b2c7670ec9 0x1d9c39446e18ece 0x1cc639987308e53 0x1c3a382c7330e09)) (q (w 0x1ccc377470f8e66 0x1cce43480168ddf 0x5a215c42b002d 0xe3c00b43938726) (w 0x1d9e3ea8016871f 0x5a3b6c867002d 0xe4400b4385870a 0xe561ca80168723))))) (q (q (q (q (w 0x5a212c425002d 0x1fc400b44318862 0x1dc642e80168edf 0x5a3b9c84d002d) (w 0x20dc00b477b90a2 0x1e1e43680168f03 0x5a3c4c855002d 0x218400b478b9042)) (q (w 0x1ede3db80168fab 0x5a3f8c859002d 0x1e6c00b48099012 0x5600a8434802f) (w 0x10d2007c00f0869 0x5643a640138026 0x1d360ac8752886b 0x1d422c5c1590b15))) (q (q (w 0x5643a5475182b2 0x1d4e1c38a708e97 0x1e6e35c86010b59 0x208614b82951249) (w 0x243c0f28215030d 0xaf241bc1ab0bba 0x1a2435489930662 0x214614982b0909b)) (q (w 0x21560bc82a3057d 0x28ea42cc90505bd 0xf0c40a485d8c06 0x292443b48619016) (w 0xf1436d486790ea 0x21a627284e30992 0x23fa426c67d1099 0x79c0f282dd06a6)))) (q (q (q (w 0x6a431585db1182 0x18ac2ed88c090db 0x18ac0d485ca91ff 0x29d62f0858d14e3) (w 0x298a53bc06f0391 0xdf436286c7042e 0x29e62b1834f0702 0x251a53bc26314ed)) (q (w 0xcc15d4a7b828e 0x29f639a83a88067 0x29fe2cd866f0d61 0x248e26284c31245) (w 0x45a540c0d509b5 0x121c2b84a8381aa 0xae40ad859c950b 0x136c26a80c50cea))) (q (q (w 0x2a260318922950f 0x2492486c90d0561 0x1922545c18f032a 0x6240e14a8d8c3e) (w 0x9cc1014a8f82b6 0x39c36d4a9184fe 0x2a560c985b69527 0x2a5e24084870841)) (q (w 0x292254cc0d1022d 0x1bdc07c4a9b8326 0xb2c0e34a9d8012 0x15043604a9f822a) (w 0xd3c1bf4aa18c3e 0x2a96130836c9547 0x2a9e2f885f30c91 0x2aa60aa81530385)))))) (q (q (q (q (q (w 0x1e92555c0d509ad 0x11454e47a58296 0x135c0358a88955b 0x2a2629480d5022e) (w 0x1b92557c44309b5 0x3640658ab181d6 0x442559c117022a 0x1b9255ac0e70196)) (q (w 0x2ad4559806b00c6 0x2ade14d82d09567 0xd2416f4ab981ce 0xa7c1738abb820a) (w 0x2afe0c58714957b 0x1352560c13512d1 0x7c419f4ac38a3a 0xb9c4b8433b8676))) (q (q (w 0x2b1633c82d0867f 0x4ca563c5630d91 0x14945424ac9812a 0x31c0688aac950b) (w 0x2ab608b8115038e 0x16642cd81650751 0x48606381209597 0x442566c31f06d9)) (q (w 0x16ea567c0e7018e 0x31c3704ad18326 0x2a24240857095a7 0x1e0256aca850a52) (w 0x2b5e0078013002a 0x72456cc5970c99 0x2b6e03a848d07f2 0xb7a564c1031591)))) (q (q (q (w 0x2af44114add85ce 0x2b860728a5a95bf 0x1f7a571c5290ae1 0x2b960a981590b36) (w 0x2a4a573c4670c8d 0x1d408a4a9381d6 0x4540688ab095d3 0x1662558c117159e)) (q (w 0xe3442d8aeb8c06 0x17dc3594aed870e 0x1c6c54b4aef8be2 0x1ac42b886a305fa) (w 0x180c2938af18d72 0xde2579c82b0f9e 0x149c53f4af58696 0x3540884af78c06))) (q (q (w 0x9645798ae115f3 0x1f7a570caed04a2 0x2b82579c15315ee 0x149c3584ae18276) (w 0x2b8657085f10bee 0x4540e0852f14fd 0x296c57a80e5026a 0x220c412860305ce)) (q (w 0x1ae2570c24b15c2 0xc3429385710c8a 0x24644414afb8276 0x2466570830d15f6) (w 0x1ac42fb86a3152d 0x2acc29385710c8a 0x2b865798aed0276 0x180c09d852f15e1))))) (q (q (q (q (w 0x2b8444187d9110e 0x9641288aed1232 0x180c09d8af09233 0x1f44422883b0a4e) (w 0x94412c89191082 0x1cba48ccaed04c2 0x2b8617c833d03ea 0x2a9c5548aed15a9)) (q (w 0x2b2a56ac9190276 0x24b633786a3125a 0x24b4565c52f0d61 0x2b6c3268481090e) (w 0x2bb456a88830c06 0x1ac248cc919154e 0x1a8c184492d8bee 0xa6433d4ad58d6a))) (q (q (w 0x2bb635286b495b7 0x19c45554af1862e 0x62c0e34afb8d62 0xe2c1c384d495fb) (w 0x45402281c495ff 0x1bc5414b0180c6 0x2a8e3668aa29607 0x2c1613686df0e39)) (q (w 0x125c583c7250ea9 0xea4372873c9613 0xaf2585c3870046 0x2582586c29f05ce) (w 0x166a587c389070e 0xcbc5354b118bea 0x1b34173834b06f6 0x8b411582cc9627)))) (q (q (q (w 0x2c5e11682ce962b 0x712496c5f11259 0x1ae258cc15502a6 0x2c763078b1b8412) (w 0x15c422e892d1511 0xe9449a4b1f95fe 0x2c7e58f8b218c1a 0x1c8c591c75b092d)) (q (w 0x7bc58c826d00ea 0x15c422e8b1d163e 0xe7c5914b1f9642 0x130c18884d50e32) (w 0x1174496830915aa 0xc445764b2395fe 0x2c8e591857095db 0x1f8431585d90cc1))) (q (q (w 0x1dac1e686270b72 0x125c3eb87550e7e 0x2b9458c860100ea 0x55400381590fce) (w 0x92c58f824d1646 0x15c422e847b163a 0x2c122dccb031642 0x2c0e58e892d15e2)) (q (w 0xae441282e71075 0x7140628b1f82b6 0x2340904b23822e 0x125c3ab86ed0db2) (w 0x48603a806b00c6 0x1d2424b83d112c1 0x2a6c36d86e50eb2 0x5942cb869901d6)))))))) (q (q (q (q (q (q (q (w 0x4540e28b2301ce 0x143c18686b10242 0x24b41848ad50d46 0x52c551412188ba) (w 0x20d43cc89870a1f 0x15c4090886510d6 0x10e44c286b08243 0x8ac09046ed8c1a)) (q (w 0x92c5818229045e 0x4ec2b886ed163a 0xea439d87228243 0x2c642ce826d00ea) (w 0xc0a9815903de 0x15c43768b1d0242 0xc8c35a41218276 0x2c3c37c86a31607))) (q (q (w 0x24b438c875b092e 0x2bb42b886ed08ba 0xea439b84969647 0x56458c859d00ea) (w 0x934591800302a6 0x1bb422e8b1d0242 0x2c02090c13b0ae2 0x34436d80eb163e)) (q (w 0x152420e8ad5061a 0x2bc438c87150eca 0x2c6405a80c5125a 0x97c1278117022a) (w 0x16e4376812100de 0x246409d857108ba 0x16ea090c99d163a 0x8ac5244737808e)))) (q (q (q (w 0x36408b4b1f845e 0x16242cd4b2380d6 0x136c1d28922964b 0x16d2593caff09ae) (w 0x2cae2308b2988ce 0xea239bc0450e6d 0xccc16743a98872 0x2cbe180833c965b)) (q (w 0x1662598c62b0cc9 0x1d40e24b338b12 0x2cde08282e4966b 0x1b1a59cc2cb0389) (w 0xf5c2e44b3b8c56 0x2cfe31585d9167b 0x2d0634a85890e6d 0x29525a1c4b70819))) (q (q (w 0x1ac54c4a558d2a 0x2d1603a83f69533 0x1aca588c5f11621 0x1aca5a3c60f0412) (w 0xa7c56e4b49930a 0x2d2e01b838e95bb 0x45a5a6c6af0b3d 0x14bc0904b4f80ea)) (q (w 0x183c4978b468243 0x2d4606282c0968f 0x220a5a9c0631359 0x7125aac1210a52) (w 0x2e426b4b578042 0x5bc58040b98196 0x1c6438a86e10dfe 0x2a740318a829603))))) (q (q (q (q (w 0x2c8c42d87df0172 0x2e60a38af9028e 0x10d433d84c30a91 0xda416782fd0326) (w 0x2c043b483350532 0x2e434c8ab51566 0x15c422e88831646 0x51c12682550ada)) (q (w 0x216c3ef88a50556 0x5400987708173 0x48444142fd801e 0x2104589882a953b) (w 0x18443584b598a82 0x2c0424486a516b7 0x82c58d426d84da 0x261c3d28aa29603))) (q (q (w 0x229c1258229049e 0x1e94580826c8f4b 0x15c442088a50556 0x1b6438f8ab30ef2) (w 0x2d4c3ef885b156a 0x92c454856d16b2 0x2e454e813b1646 0x2e648c812116aa)) (q (w 0x13d427d83d70a05 0x18ac36941218d0e 0x722136c6c50d92 0x29223d2c16500d6) (w 0x18ac2e74a9d8d2a 0x2ad60ad81c89567 0xdb258dc54109f1 0x2d6641d8b558646)))) (q (q (q (w 0x2d6256bc84715ad 0xcac55f4b598172 0x125c0378ad5038e 0x2d4c56786db0eb2) (w 0x2bc42b8856d08ba 0x1084307871a957f 0x2d7e36686c496bb 0x2d8621c843d1269)) (q (w 0x1bc36d8759092d 0x135c08b84c500c6 0x15b422e8b6101aa 0x2aa45918aff0ae2) (w 0xeec58d47599232 0x4541fa856d01ca 0xfa403a839f0a06 0x14bc05c85650eb2))) (q (q (w 0x24e04980a09637 0x13542f880451245 0x24d408a81c715fe 0x3641fc8b6108fa) (w 0xe7c0e48153022e 0x41417940a180ea 0x125c377875c96c3 0x1522046c43f011a)) (q (w 0x2aca21fc6b50d46 0x20cc41685d907ae 0x6240c7818b15be 0x10742a4418f8386) (w 0x15b422e8aa9157e 0x107619d892d0ae2 0x295420e8625046d 0xcac388818f037a)))))) (q (q (q (q (q (w 0xf3421f8abd15e2 0x1cfc3af876b0122 0x1d5c3aa872b0de2 0x2aa4031806f092e) (w 0xd742b6845d0f4a 0x2462b886ed125a 0x1a84435834f16bd 0x24b42a086b515aa)) (q (w 0x1c440c5881e831f 0x62c049441d8db2 0x1bd43ab80f9092e 0x47455e841d0de6) (w 0x2d40af8af1031e 0x45c0e481c7008a 0x1e945548091022a 0x1bb4496856d08ba))) (q (q (w 0x17d42cc40918ae2 0x62c55640938be2 0x2aa44968af10e32 0x2d40af86e1038e) (w 0x45c0e481c7008a 0x24403a8b0f022a 0x246455487a516b2 0x1d62048c52f0172)) (q (w 0x2c6c04840a18142 0x541c840918276 0x10e421e88b88173 0x15b422e8a8901f3) (w 0x1f7c45285270ae2 0x24409d888310b6 0x1b2451284fa8123 0x10763008666831f)))) (q (q (q (w 0x266a21fc3211249 0x1a8c35a45498a82 0x93412a87188ddf 0x18bc0d785ca8de3) (w 0x2842dc856c8de7 0x21fc44789190a52 0x1a6454d40918122 0x2c4c1408a6a8143)) (q (w 0x1e222dcc6cd0696 0x225400a800f0026 0x24609d80908eab 0xd023abcaed0df1) (w 0x1a2c2e443418e5e 0x17641eb862b09f6 0x1d7628184f48eb3 0x28943afc6850d91))) (q (q (w 0x18ac55987590b92 0x46428847a587ae 0x144626184d48233 0x2466366834514d5) (w 0xa0413a834514b9 0xd3c3634a5d8d9a 0x2ab61d183f49513 0x1e9255fc1930389)) (q (w 0x118c2dd47a58bb2 0x64c34e85891536 0x176431589da9537 0x2b7e366862b14ba) (w 0x13e2587c7490799 0x11742b64b138776 0x2d6608381b49637 0x71a5afc62f0b9d))))) (q (q (q (q (w 0x1a142e44b63831a 0xd6c5354b658d82 0x2b0e2618ac296cf 0x19225b4c10511b9) (w 0x180c3264b6b8c52 0x1226244857096db 0x80a5b7c52f0ad9 0x1b025b8c28104ea)) (q (w 0x13ea5b9c5fb0bfe 0x2dde0728b758776 0x2de627d868b0b99 0x2dee543830d1315) (w 0x2df629386031269 0x2e61e983d90171 0x1e1a1ecc69d15a1 0x2b4645980150026))) (q (q (w 0x1ac25bfc3b10825 0x1a8c3584b818d42 0x172412281b29707 0x17f42c74b858b9a) (w 0x104401684088b1f 0x2e261dc8408970f 0xaf25c5c30d0d71 0x91c31d40338066)) (q (w 0xec4255840a971b 0x1d0c1e64b8f810a 0x2e4e26683929723 0x1b0a5cac29f16d1) (w 0x9dc4a7820306aa 0x18c44a642838506 0xa0e1418664929b 0xdec19789a71231)))) (q (q (q (w 0x1fec174882a972f 0x1fd417488249733 0xc8c56a4b9b8a4e 0x15b43f787fd173b) (w 0xe8c382816a973f 0x1a8c10685990842 0x1ac453f86b90cde 0x20bc40f8b9c9743)) (q (w 0x130c1844ba38ada 0x1d5a5d2c39f09aa 0x1ab458f867b0a16 0x1b24199836906d6) (w 0x15042c482910d12 0x149c41246ad8c1e 0x2e9e22e83088eaf 0x27a258ecb1d1599))) (q (q (w 0x11745cf4ba981aa 0x1fb42b8856d0dda 0x2acc0e88660973f 0x2e725d5c3d70c56) (w 0x15c42b686ed08ba 0x207e174882f103e 0xee411180350581 0x103433084510c3a)) (q (w 0x4441868b508773 0x1b24072833306d2 0x20725d6c62b0eb2 0x2e645cf82e9103e) (w 0x207e0488b9b0122 0x2e725cccb1506d5 0x15b42b8845d10be 0x55c1694b9b925a))))))) (q (q (q (q (q (q (w 0xfbc08a4b9f82aa 0x2ec658f836a975f 0x2ca25d9c69d066e 0x18342cc4b29877e) (w 0x2d745d04bb58736 0x24b45ce4b5d925a 0x15b422e86ed176f 0x2bfc4274bb98ae2)) (q (w 0x20ea5dccbb91777 0x24b45dc8ba5974a 0x15c42b6845d0dda 0x1ab45a84bb99776) (w 0x2b5435884d7061a 0x21bc18486a30a16 0x2ee43eb883910ee 0x15b4376845d1776))) (q (q (w 0x76434c892d0ae2 0x159436986530bb6 0x76640f82c505e6 0xa2413887a91391) (w 0x2e6a356c66104fa 0x15b42a086ad0c56 0x2eba4e4c57108f6 0x162433d85b50592)) (q (w 0x1ab430f89c9153a 0xc2430086a30a16 0x1a6404882ab1742 0x1504376847b125a) (w 0x15c4247856d08ba 0x18ac2da8b9a8d5b 0xa2430086610c3e 0xe1c1c687990b32)))) (q (q (q (w 0x11ec34c86ad0712 0x1ab62b8848f0dda 0x24b435688351749 0x15c42b6845d0dda) (w 0x9f413882028d5b 0x16d23ccc661138e 0x6642c487151722 0x18ac4338877032e)) (q (w 0x1ac430087990c3e 0xc2458e8aed0d46 0x1f5c43d884b1072 0x1bb42a0845d0d5a) (w 0x24b42b8856d08f6 0xbcc2b286d30d32 0x7660ec881f058a 0x15b4241847d1739))) (q (q (w 0x216c43a88410ae2 0x76629781d9114a 0x1e62356cb2b0add 0x17945d5484b8c56) (w 0x104c275840c90cf 0x19ec14881d70d22 0xe5c2c980c50d76 0x221428884d70f32)) (q (w 0x1804433858f115a 0x142c56a86b1061a 0x17945dd83090d46 0x15b42a0847b125a) (w 0x75e34c85710dda 0x2a742c7c0490799 0x1d243c286270b6a 0x142c33d81570e36))))) (q (q (q (q (w 0x2ecc5dd83090d46 0x2bb449683e90b12 0x2eb235dc699163a 0x17240e586850d1a) (w 0x17941eb862b1566 0x27240eb88a29393 0x1aea0ebc56d0a82 0x1cec3bb46bb8dda)) (q (w 0x8c3bbc6110756 0x2b5435884d70642 0xc24351850b0a22 0x1aec42d888301f2) (w 0x24b41f4863d03ae 0xc220ebc56d0ae2 0x1ad435c86a30c1a 0x24b4451885f0646))) (q (q (w 0x17c03486da90b7 0x75434683b890bf 0x2acc2e486570396 0x17941eb862b10ce) (w 0x2c2442f8ab08397 0x75656784210e9e 0x65c0cc871b161d 0x1e6430f8a9d0b6a)) (q (w 0x2b54358832b0c02 0x1bb457881d50d46 0x15040e588430b12 0x1a642b8856d08f6) (w 0x1f4441a8845108e 0xfa431e81d71082 0x159436981d90bca 0x72e40f82c505e6)))) (q (q (q (w 0xb3a0eacb1b0ae1 0x75e34e8337032e 0x72a1dcc19905a5 0x6641e641cb83aa) (w 0x1d043138a9d0b6a 0x1a6439487270f06 0x116c2da46578b12 0x1ab6356878388be)) (q (w 0x22142c48bb30cae 0x213c44385631392 0x1a641f4863d1106 0x149c295851f1076) (w 0xb1417981d90396 0x72e2b286d3103e 0x72a0ecc5db1095 0x11f45ae41cb8276))) (q (q (w 0x15c411686a30c1a 0xda457886b50d72 0x195e297832316aa 0x15c4351860d174d) (w 0x14bc2b686b50d72 0x1ff43f787fb0646 0xfc408b47998122 0x212e3be8626903f)) (q (w 0x198242fc35705b9 0x27262ed88678c56 0xb7212dc25b06d9 0x1f6432b4ab18342) (w 0x2441558bbb10de 0x76430086b88caf 0x195e32b8882959f 0x11745908aff176d)))))) (q (q (q (q (q (w 0x262a56ac5710ada 0xc8c2b880d5103e 0x14bc32b8ad510ea 0x22241918ace8caf) (w 0x1aee35d885a903f 0x7542b68541103e 0x11ec31e8b95104a 0x21c01a840c903f)) (q (w 0x1b244e780bb01c6 0x172434686850eb2 0x269c2f2862b07ae 0x1aec5d140e388f6) (w 0x38c2b6845d1642 0x15c431e881f172a 0x1aee2ac84f281c7 0x7c580809f0119))) (q (q (w 0x262c1b68117024a 0x15b41f4863d08ba 0x220c06a852f0646 0x195c29780e30ae2) (w 0x159436981cb0f32 0x27e107816a811b 0x27a401e801f1245 0x2c84088811709b6)) (q (w 0x14bc41d80d503aa 0x21043e88835108a 0x29c2046c13b011a 0x36426d40e38bb6) (w 0x187c2db4125874e 0x1a8433786c90397 0x1aca32bc6950d6a 0x11cc1f14799863a)))) (q (q (q (w 0x11c427883e0903f 0x304268447180ae 0x14fc213853a90b7 0x514247856e8a77) (w 0x2bc013808e8a7f 0x5044cd4027815a 0x273e24d8582811f 0x2972538c39f16f5)) (q (w 0xe7c1fa4acf8c56 0x28b60268a2c95ab 0x15ba58dc6130ccd 0x124c2b84b1d891a) (w 0x2d461df85b49657 0xd141be4b5d8c42 0x4d44d34b7b9472 0xdc2d18184934f))) (q (q (w 0x2e4651a85aa8b47 0x2e6e36a87350755 0x2e7630a817d0b4d 0x29125d0c58d0b4d) (w 0xe7c5404a45848e 0x2e8e02a81b49503 0x1b925d2c0db09ad 0x108443480e901da)) (q (w 0x1bfc3a748698e9e 0x253a5d5c16b174f 0x241436386c5148a 0x52c5488378975b) (w 0x2ece0388a0c975f 0x199a5dbc2390369 0x14d45404bb98966 0x2ef6132864a9777))))) (q (q (q (q (w 0x251a5dfc39f09b5 0x2c041b64bc18a56 0x12cc2c14bc38642 0x142c26b4bc589fa) (w 0x55c167450b8a0e 0x14d426a4bc782aa 0x2f2e1c3838b1793 0x442541c13b1505)) (q (w 0x2f3e06a8bcd8276 0x4425e8c52715fd 0x14a426d4bd381a6 0x18cc3634bd581aa) (w 0x1b1c124813297af 0xe1c1c584d897b3 0x13f42bd4bdb81be 0x12e42c04bdd8966))) (q (q (w 0x2f2e5e5884e97bf 0x18d41eac3d50b91 0x2f8e31586c097c3 0x18c45f2c5550d8d) (w 0x5e417682b897cf 0x2fae2ab86c697d3 0x233a5c4cb871711 0x16d25f6c2930636)) (q (w 0xccc1c04bef8c3e 0x2fce0a6858297e3 0x2fd6279805709e9 0x4525fbc31d09d1) (w 0x2e343624bf980e2 0xa243324b8d8d82 0x2fee3438bf48513 0x16025fec13906d1)))) (q (q (q (w 0x1bc08b4bff8aae 0x300e2a8857a9803 0x16aa112c2250c35 0x11bc3634c058b1a) (w 0xf5c2e74c0788da 0x254619089509813 0x2fca605c16f0391 0x88c30d4bf38aae)) (q (w 0x303e2658bf4981b 0xaba608c2610c95 0x12743324c13863a 0x30562a0856e893b) (w 0x17a260bc15b0b51 0x18c43324c198372 0x307629384d49837 0x79260fc4cb09e9))) (q (q (w 0xccc1b34c218352 0x309611986269847 0x23a2613c1a905c1 0xa441584c29899a) (w 0xa7c34982be9857 0x30be1ac82e4985b 0x30b2618c2e90579 0x30ba619c2e902f2)) (q (w 0x21c0f24c358d1e 0x12844a64c378bba 0xb4a4a6c6cb0846 0x543bd4c39918e) (w 0x30ee4448013001e 0x13e427a83df1725 0xf7c04a805a9727 0xcd405a892480b7))))))))) (q (q (q (q (q (q (q (q (w 0x249616781d705a6 0x30f60bc82a10575 0x139a47bc26f11ed 0x13c1f34c3f8982) (w 0x13e204841308e6 0x66a01bc0370305 0x31062da85bb0466 0x15ba470c58d11c1)) (q (w 0x2a8a621c3f7021a 0x53c53c4aa3829e 0x3843724c458d9e 0x149c4c54c47819e) (w 0x4c00a87b69893 0xb42625c7c7001e 0x231e077869f118e 0x2b46459800f15a1))) (q (q (w 0x1aea410c8210561 0x9ec0f146bb8996 0x16b2626c08302e6 0x5fc1da8c4f8c32) (w 0x19f4353894f15a2 0x23862eb88e098a3 0x18ea629c20f0d71 0xaba124c24908f2)) (q (w 0x2842629c32718a6 0x1242734a118d12 0x1d9a62ac0f305a6 0x2ec3b34c578546) (w 0xd1c5584c59857a 0x1a6c1e185ba98b7 0x1f6262ec15902aa 0x5640a9859d073e)))) (q (q (q (w 0x54c0aa8b3498bf 0x2e5e3668b96966b 0x1f7427f84dd0121 0xeec20586630d96) (w 0x16dc2dd83970c3e 0x1f842ce86010d2a 0x176425b87df15ca 0x1743f3878f0bbe)) (q (w 0x714125826104be 0x2cd43eb8c619552 0xb9c3e587d10f5a 0x5640a9815505d2) (w 0x54c0aa8c6098c7 0x1dac3744c6182b2 0x97c23180790c4e 0x2aa40e285b70b76))) (q (q (w 0x18f42ec87e10d2a 0x54c003800302aa 0xe1f481ef02b2 0x1f9c632c2611551) (w 0x2b92001cc610006 0x1f7c3f38c618c06 0xc3e585e30bca 0x319e0d387668007)) (q (w 0x54c634c39f0b39 0x2da43ed4c6b82b2 0x1f7c2eb87e118ba 0x1f5c631829f18d6) (w 0x262a62ec7d90006 0x16ec1f685350646 0x1f9c2e987e10d2a 0x71463582610fbe))))) (q (q (q (q (w 0x1f5c62e87cb1552 0x5640a981550006 0x261c15d40038fb2 0x28643f281a1039e) (w 0xa7c63180030fa2 0x4d41868af498bb 0x1f7429385710d72 0x98c321878f1426)) (q (w 0x8e455485b70c82 0x1f9c3f081b50d2a 0x2cd43eb85df0baa 0x1a4c3d68c5d0f96) (w 0x1f640ac87e502aa 0xa7c6318a1900aa 0x317600187d114b6 0x1eb262cc03318b1))) (q (q (w 0x4d407280c50222 0x4d457c87ac98db 0x6bc2f386cd142a 0x28643ec87e5130e) (w 0x296c072829f18c6 0x179e62e80030fa2 0x286436e8a0b0369 0x1f7457987e68dbb)) (q (w 0x1b74505c6cf0d9a 0x1f642f38c590cfa 0xa7c6318a1900aa 0x317400187d114b6) (w 0x261c505837a8bcf 0x31742f381a103a6 0xc3e8834b1432 0xa7c3f287d918c6)))) (q (q (q (w 0x179e1318aa88007 0xda236ec5410cad 0x1f42505c1390646 0x1eb41998a0b14b6) (w 0x79262ec2e90586 0x2412631c1770052 0x1d9c02581e502e2 0xc3f282db18c6)) (q (w 0x44216dc0bb05d2 0x180c53f4c638272 0x1f9c29a86930fbe 0x1f444c382870066) (w 0xa43ec81e918c6 0x1540d0876702ee 0x39405d82db05ba 0xa7c0a987e518ba))) (q (q (w 0x3143d682e90006 0x31760a2856e85b7 0x1f64637c0d5144d 0x4143ed4c718f5a) (w 0x1eb2638cc7118e7 0x31c416183331416 0x2fc6334c7185d2 0xd0c18582c305ba)) (q (w 0x19f40bb81710406 0x1f944c382bd0572 0x1f4416d82e9053e 0x31c43e88c5b18e2) (w 0x139205fc29f05d2 0xb6e34b86c90a82 0x1f5a633cc73148d 0x6bc5004c71966a)))))) (q (q (q (q (q (w 0x7f40fb83309403 0x1f9a639c29f057a 0x4ec35c8b970c82 0x1f9450987dd0a5e) (w 0xaf41868c730496 0x1bc3c78aa9053e 0x5642db8153038a 0x5543d680bf0f96)) (q (w 0x19061208c670d2e 0x19f43ec84c105b5 0xa7c52282410c82 0x1f846338a4701ca) (w 0xb6e14f885f035e 0x4dc63680a90f1d 0xbc01487ad0222 0x90c11c81ad0ece))) (q (q (w 0xa7c062835705ba 0xb6c52380bb01ca 0x1f7c300859a805f 0x18bc25b8a010cc2) (w 0x97c3eb87e70f1e 0x2aa459a824b04c2 0x2a63f0815902a6 0xc2e783d718e1)) (q (w 0x1f2c3ed81af0f5a 0x1f420d6c637017e 0x2fc3e582e718ca 0xf343a1877e85b7) (w 0x16ec2db84630c4e 0x5640038155166a 0x1f2c34a87ad03de 0x1f8416dc2db017e)))) (q (q (q (w 0x13fa0d6c02f035a 0x12dc33284110d96 0xeec30f87e70f1e 0x92c130825f00ba) (w 0x2aa40e285bb0b6e 0x13740ac815302aa 0x2cd43eb86418d2e 0x6b405f87cb0006)) (q (w 0xbc17387d10f5a 0xb9c3e887ad0152 0x2fc3e58003005e 0x2a62c68b3e805f) (w 0x1f620d6c5411371 0x1b3434987e715e6 0x1541bd87dd18b2 0xa7c50c834b1426))) (q (q (w 0x1bc3c78aa90496 0x54c0aa81c50f5a 0x261c17380bf0f96 0x219a42fc02f0fca) (w 0x19043f387e1096e 0x217c433c7d104c2 0x1f5c554824b0006 0x1eb4037878f166a)) (q (w 0x1f2c0a98155038a 0xc4334a13817e 0x2cd43eb8aa90496 0x7143d6806f0f1e) (w 0x2fc3e5815302aa 0x296a433ca1314b6 0x253c348485f90be 0x234a579c4bf1427))))) (q (q (q (q (w 0xf6c57984e10a82 0x18ac2e485cb0776 0x1a4c30a858d0406 0x19043f387e115ca) (w 0x180442f87d104c2 0xa7c3f2869710ce 0x1f5c554802f0006 0x2fc3e587ad166a)) (q (w 0xb0c5ac82dc8c83 0x241405487e105b6 0xbc14f87e50c2a 0x1f2c3d68b350fae) (w 0x2b9432087db017e 0x41c3b342db8c02 0x1a441a184cd15ba 0xcc10f85a10406))) (q (q (w 0x1f441738987067e 0x1a4c16d87e704c2 0xa7c3f286a115ca 0x2fc3e58aa9005e) (w 0xb6e30086410fb6 0xd0c56e810718b1 0xcfc10f85a18406 0x1f944c382e7053e)) (q (w 0x1a4c572485f805e 0x1f4419186b290cf 0x180416d886710be 0x16da16dc6410fb6) (w 0x187c05487e10d2a 0x9843f384b70cc2 0x92c0ac81550fa2 0xcfc0be85a090bf)))) (q (q (q (w 0x1a4c42f82e7130e 0x1f2c001829f0fca 0x104a017c02f017e 0x1f741cb84b509fa) (w 0xbc3ef80910b3a 0x1e3c32087db05b6 0x1eb459a806f0fae 0x55455481c500ba)) (q (w 0x1f2c001815902a6 0x3c3b34003817e 0x24244748473099a 0x317c3ef402f8fca) (w 0xb6e34782be817f 0xeda2d0c05d1631 0xccc5e34641801e 0x16e03e805a90bf))) (q (q (w 0x1eb403ec0ef173d 0x2aa600187cf10cf 0x1b1a579c58d1679 0x2d6630f8b198a82) (w 0x13ea5cbc451076d 0x317e3648b9f8d0e 0x14bc2b84c678776 0x31c63c7848f18db)) (q (w 0x2dba639c5271195 0x1a644334c758a82 0x1f82433c0030f9e 0x1b1c30f862b0b6e) (w 0x55463287e70d96 0xc3e7869902b2 0x16ec30f8c6698cb 0x1a640ac81550b6e))))))) (q (q (q (q (q (q (w 0x319e2b180030f9e 0x16ac2d384510c81 0x31ac3ef85d702f2 0xf743eb87d90c83) (w 0x1a9c27a84fb09fa 0x1f9433e86850d0e 0x80c62683b698ef 0x16ac18385a708a2)) (q (w 0x31ac3ef869302f2 0x4bc3eb87d90b5e 0xf7c2df85c70266 0x13ec2bc84fd0b8a) (w 0x16aa183c7e509ea 0x5dc63587df076a 0x16fc5c987d7005e 0x1a0427583d707be))) (q (q (w 0xbe3ec84cb0d16 0x13e427e86410fad 0x1a2c26587d9005e 0xbe31a87e50d02) (w 0x18dc01783070d89 0x1f842b18c770d92 0x158c63287cb18ce 0x253a017c8670fb6)) (q (w 0x5e40d285a70c2a 0xc1e2e986850cfa 0x172c1838b350f95 0x19f4342808d0ba6) (w 0x1d6436486c70fae 0x1f6c2b1835d0c56 0xccc01787dd10ce 0x1a6416980e5178e)))) (q (q (q (w 0xc3e7815702aa 0x1b4c09086c4811b 0x1f6c2b1835d011a 0x2f1c199802f10ce) (w 0x1a6416980e50f5a 0xc3e7815702aa 0x5640aa81ca805f 0x23600187cf0d32)) (q (w 0x1a1c27d83bb0b75 0x158c0ac808d0d92 0x2f1c19988670fb6 0x55434c82d301ca) (w 0x23600187cf02ae 0xbe046802f0fc1 0x6944c38c3d0405 0x1f94143861503c2))) (q (q (w 0x169c01787d105da 0x175c2c6869302f2 0xb45d7808a811b 0x24a40fc832f145a) (w 0x16ac228808d0c36 0x16342eb81790b4e 0xccc1f487e50d26 0x2cd43e582ed178e)) (q (w 0x1eb400187cf0d32 0x315a046c02f0fa2 0x6944c382bb1436 0x1f940f081e90356) (w 0x48601787d105da 0x53c0a58c710fb9 0xbc3e88379026a 0x23604680be8397))))) (q (q (q (q (w 0x13ea05fc1a516bd 0x4ec4cd430781ca 0x1f642a087dd09d7 0x316447384fb09fa) (w 0x172433f868d0d16 0x243c05f89870c56 0xf5c3d687e5050e 0x177401787d105da)) (q (w 0x1f7a05fc08d0fae 0x9e430d45af98c2 0x169c2d58121075e 0x16bc349858d02f2) (w 0x1f442ee80bf0fce 0x2fe04687d7005e 0x1e3c0a585630265 0x1445e385e70666))) (q (q (w 0x17542e68b8500aa 0x1a643f385af0b1a 0xc3e7802f0fa2 0x1f2c04687d707ae) (w 0x1f5c59f8121817e 0x168453045af811a 0x163404887dd09fa 0x2fc3e581210b5e)) (q (w 0x1eb404687d707ae 0x1a6403e408d89ba 0x1f6a03ec0030f9e 0x30f2046c08d10ce) (w 0x2fe1768693065a 0x314090c137022d 0x1eb43c7876710aa 0x1740408089010e)))) (q (q (q (w 0xbb434985e303d2 0x1f4405f88f702f2 0x1f722d0c7e5005e 0x31142b186570a5e) (w 0x1f43ed81cb061a 0x1f8401787d102aa 0x1f5c3d6885f011a 0xc3e786990b42)) (q (w 0x1f4405f88f705da 0xcf20e5c7e5005e 0x118c1e687490e62 0x5545e385b70b76) (w 0x7cc0f78159000e 0xbc3d6807d0d32 0x2343f080030f9e 0x72c3e587ad166a))) (q (q (w 0x261c1a28a02805f 0x19ea03ecb7b1472 0x1d0439386a30986 0x13743ec839f079a) (w 0x1f8c3e9800702ae 0x54c2ce8ae50c1a 0x5642dd85b708c6 0x1f7c00187cf0d32)) (q (w 0x55404687e1005e 0x1c55487da800f 0xe00187cf0d32 0x191a003c34b1221) (w 0x18c424e402f8c3e 0x5560b981e8811b 0xaca0acc2a505b9 0x1f340a9815701be)))))) (q (q (q (q (q (w 0xdb2001c7d90006 0x16344714153828e 0x72e34c893082af 0x1b120f7c4b90b05) (w 0xe343a641f38d42 0x16861c6874a893b 0x162a21ac38d0869 0xe343a8458b871a)) (q (w 0x89622b8224871b 0x16a22bc28b0a1d 0x175c0ab405b8206 0x143e2988b2082af) (w 0x28522d7c42f1299 0x2c41b45c585ce 0x1f6366807c8bcf 0x3142306c69b13c1))) (q (q (w 0x1a5c61f46418d0a 0x1d3634f8c548e97 0x2b323a8c207168d 0x1a7c61c476784ba) (w 0x179e04085e68f1f 0x1bb23d6c42915bd 0x14c407c46ed8876 0x1f2e0b188f881f3)) (q (w 0x147628e85250841 0x2b4a292c589127d 0x1ee23e6c00301a2 0x20723cec79d1242) (w 0x155436047cf820a 0x2e6a3e8c67d0c6a 0x1b2c5ef47d38006 0x132407484e68faf)))) (q (q (q (w 0x1f6e34d83c30fb3 0x1f7617c82fb059d 0x8b43efc9810b6d 0xf0c2da47e1845e) (w 0x3bc08947e38b12 0xbf645382fc8fcb 0xaca3f3c67509ad 0x2d458548378cee)) (q (w 0x21560018117022a 0x217e39387610a8d 0xe6c302c6050b31 0x132c27d439b8cea) (w 0x108429084d490cf 0xc37287d311c7 0x3c414d82d291cf 0x14c44b684d4921f))) (q (q (w 0x1ad4011843e9223 0x10fe00184d709aa 0xef44a1845d07ed 0x24a6103816e9243) (w 0x1e3a4a1c6fb02dd 0x18dc2e7478f81de 0x1a5c34c8826929b 0x24be4978a069303)) (q (w 0x27862e885fb13d5 0x4c0078015002d 0xe8449149eb8f52 0x1abc30484d709b6) (w 0x154427d4a038006 0x8ac119864a942b 0x28b61a789f49437 0x28e617581a91431))))) (q (q (q (q (w 0x1ad2530c29f1861 0x50c12d4aa98642 0xb3c02280f684b7 0xf5c4f840f785a2) (w 0x2b363a483ce93e3 0x2b4e2b7843b0ad9 0x1b52545c0031515 0xc00446d58006)) (q (w 0x1b6600186d88013 0x1b92491c0031245 0xc36d46e58006 0x1b8600186e08db7) (w 0x1c6a38cc0030e31 0xc38a471b8006 0x1b7e00186de8e2b 0x7d2388c0030e21))) (q (q (w 0xc59341f58006 0x1be600186f895bf 0x2c12378c0030de1 0xc5854ae58006) (w 0x2b860018ae0960b 0x21a2549c0031525 0xc49248698006 0x20860018820924b)) (q (w 0x2bca001c003188d 0x1b8438c4af38baa 0x2c8624688709617 0x16340d485d70b95) (w 0x2cd60018420964f 0x1ec5a3c6d50dd1 0x2d7e370870280f7 0x12343254b7b82da)))) (q (q (q (w 0x3c00987f09737 0x10825d7c89f002a 0x5045b74bc78dca 0x136c156898896df) (w 0x23ac47e4bdf8a4e 0x29ba47ec35d0f5e 0x19dc2db4c31891a 0x16b43e04c3985a6)) (q (w 0x1a3434186010c06 0xac40108b7a987b 0x5fc2d44b7b855e 0x23c636c88f0987f) (w 0x25c21a0c1f50681 0xf7c2e64c4785d2 0x150c3a74c518356 0x68449d4c558a8a))) (q (q (w 0x270249dc2e310b2 0x1b2262bc53501be 0xe645e34c59920a 0x135406e80cd18c3) (w 0xf141de84c1144e 0x28260c48a0898cb 0xa4c34f80ef05a1 0x31ae0c485d098cf)) (q (w 0x172a638c6030b3d 0x1642e44c778ba6 0x31e62fe85fb0b96 0xf3a5b9c55116e5) (w 0x222263dc74f0e86 0x71a63ec0c5144e 0x64c1674c7f8326 0x15c2640c6950526)))))))) (q (q (q (q (q (q (q (w 0x56c4fb4c83828a 0x17e40e483f9190b 0x13dc3994c878bfa 0x64c16e88308e67) (w 0x17fc3614c898312 0xd3c3668c8b8bf6 0x149c5ef84d4991b 0x135c15686b497bf)) (q (w 0x2f7c53784c30d46 0x15ac24684870902 0x2ebc29386c90a82 0x10a42fd85ff0d9e) (w 0x21942f78433085e 0x22240e181611166 0x1a0c3498c891032 0x32343ff834f0496))) (q (q (w 0x2c3a5efc377114e 0x16dc2dd86e50c42 0x18c26c8675098a 0x10bc21489011896) (w 0x2c3e34a88650866 0x31406f82b91031 0x17ac1f48889161e 0xe5c45987ff0b62)) (q (w 0x56c00e85a70b5a 0x17f42fc81c3038e 0x41c3994b0f8ffe 0x222406f89010eaa) (w 0x17ac1ff84050766 0x7ec2d1833f1032 0xe5c219842f0852 0xdc14f8c8887ff)))) (q (q (q (w 0x17e40fd83ff0b4e 0x20c417185b10bfa 0xde0c487ff0326 0x20c40fd8a290305) (w 0xffe0c487ff0326 0x247a24acb070929 0x60440c8a190522 0x1ffc0c9883107fe)) (q (w 0x6f401b85ad0312 0xde3ff85fd0bf2 0x222406f81131895 0x7240ad833f1032) (w 0x20c417180e5006e 0x2f7c58781890326 0x10cc21784290496 0x1ffc4538c8d069e))) (q (q (w 0x2faa01bc37706e6 0xd3c64543ff8bf6 0x1be201bc0370b47 0x6d416e47338c16) (w 0x28a652d829f0202 0x58c40c8c7d0571 0x1ffc592815b06e6 0x1b3445980370c06)) (q (w 0x1f1a5efc5a306ee 0x58c40c8bdf0122 0x22cc3018591164a 0x10bc3678baf0d9a) (w 0xdc2d184330852 0x2e8c16f40378ffe 0xd41db4ba385ba 0x31f6293888897bf))))) (q (q (q (q (w 0x10a42178baf0ad6 0x17fc2fd898d0866 0x322c3678baf0926 0x10a4219842f13d6) (w 0x17ec2ff8ac6931b 0x322e63e85709913 0xa1c45982851319 0xfca01bc34f006e)) (q (w 0x25cc16e498d8786 0x71c0e4818902c6 0x1c414287a892e7 0x323e5a283f70ffe) (w 0x2062648c06f038d 0x1b945664c938122 0xb941dd89a2959b 0x124464749a38ba2))) (q (q (w 0xa142ee89eb10f6 0x22b4219842f0852 0x32141fa4c95806e 0x21ec2f680750392) (w 0x32163ff85fd0bf2 0x225464bc74b1111 0x39464a8c8507ae 0xb7417183bb0d06)) (q (w 0x17f42fd824b0ba2 0xd3c32c88b306ee 0x10bc2198c4b0b46 0xb8e01b88ad0852) (w 0x192422f853515bd 0x31444486030c9a 0xbf449c88190572 0x740ad887b0baa)))) (q (q (q (w 0x71c0e189dd00c6 0xb8c0c481d30ffe 0xddc1b985ef0496 0xdc45686591166) (w 0x10bc2198c4b0b46 0x149c24a42e38852 0x260c43285ef0a42 0x143c326864908be)) (q (w 0x321644484958c06 0x10a4219849505f9 0x175444480d5085e 0x22b4459824b07d2) (w 0x10bc2198c4b006e 0x7ec147809b0852 0x26e2d1865903fe 0x1a4c15c8bdf0b59))) (q (q (w 0x12562fe85f90852 0x44c54983130e29 0x13a40ae816101b6 0x17bc44484951032) (w 0x17b41bb837310ca 0x20c432c89dd0316 0x1d40e4815b05c6 0x312c2d1809b10f6)) (q (w 0x92c214842f0866 0xeec4f0409b8ffe 0x22cc04d81d3192a 0x17f410081fb0cb2) (w 0x10bc2198c4b0b46 0x26e01b88ad0852 0x124464783bb0b91 0xa1414389eb1166)))))) (q (q (q (q (q (w 0x22b404d85fd0bf6 0x10bc2198c4b006e 0x6242e541d38852 0x74c3ff8075038e) (w 0x312c2fe85fb0496 0x22b4214842f0866 0x172a0e9c09b006e 0x22b42fd85fd0136)) (q (w 0x56c2d341fb806e 0x20641488683132a 0x1d2c0728add05be 0x2cf444a85f91112) (w 0x17f42fd85c90776 0x22cc0628c8485c7 0x1ea440c828b0572 0x70c037815b02c6))) (q (q (w 0x6cc17182fd12e6 0x1ffc0fd818918f2 0xddc1b981ff0496 0x74c43d834f0b46) (w 0x312c01b88ad0136 0x7ee214842f0866 0xb8e1698679133d 0xeec41880ef192d)) (q (w 0x22542e585c90352 0x7ec2fd85fd167a 0x22b404d81d310f6 0x10bc2198c4b006e) (w 0x3c427240378852 0x17ec2ff81ac8137 0x74e0a08b54835b 0x2f1a0fdc14106d5)))) (q (q (q (w 0x14cc3a742fd88ba 0xdde36d83738a46 0x267a219c32306cd 0x1b22299c0ef158a) (w 0x168e2fd85ff0666 0x196601b8323108d 0x1b224b9c3331911 0x27ae2fd85ff0aa2)) (q (w 0xccc562c5570d91 0xdb25efc5fb0bfe 0x211c1258c858282 0x1b242ab889f006e) (w 0x92c61185fb0bfe 0xb7201bc037108e 0x840b54c23853e 0xde32c80369913))) (q (q (w 0x196610682130b35 0x23d2647c3210df1 0x39417248f58db2 0x2d1c03c4c958666) (w 0xf2c0798a1680f3 0x2d1e4cd8888942f 0x1c5264bc14706d5 0x1ac264cc16b0dfe)) (q (w 0xea464dc6a30a42 0x27d61ac89f48753 0x17ec64ec33317d5 0x41448584fa993f) (w 0x328e03a81c89943 0x27aa652c05907c5 0x56c1574ca78666 0x32ae31186f89953))))) (q (q (q (q (w 0x2c924bfc52712fd 0x310c2714cad8c06 0x1c32621c48d0786 0x2432620cc410dc2) (w 0x14c1f14caf81b6 0x17ec2ff89a080a7 0xfdc1e188949343 0x1ea425e807116e6)) (q (w 0x21ec23d842f0852 0x2a4c38a44298972 0x12f60738110885f 0x28a2658c52714e1) (w 0x27c2cc4a2985ce 0xa54157409f8b3a 0x32d614c82ce9967 0x32364598c8d108d))) (q (q (w 0x198465bc47b1915 0x22cc01b85f90bf6 0x32e63e38c8d028e 0x1f1c646897f1111) (w 0x2f0c5d5859c9977 0x149c1cf8ac3024a 0x2ed40a388650bde 0x229c2c486ad1112)) (q (w 0x51c45981b90bc2 0x1de45ad4cbd8d2a 0x93437c871b0d46 0x1504364833306d6) (w 0x31f42b68bc315da 0x21942f785fb0bfe 0x1644636848308fa 0x32ec65e87ff0bd2)))) (q (q (q (w 0x51c1f485b11972 0x2722241cc8d0f8e 0x51c01b85f9196e 0x11ec1dd8b449393) (w 0x17e42fd86610b92 0xd025adc0370bfa 0xb2c1578255052a 0x58c1b683690456)) (q (w 0x4542f7831d137a 0x6b45b749bd80ea 0x206404880ef1062 0x174c45389bd16df) (w 0x1ffc03a811516b6 0x51c24188ad1392 0x120e3e38c8d1166 0x26f606d839f1219))) (q (q (w 0x14424e4c70302d5 0x31b61cf8b5b8a42 0x1bc263ec6df0ee9 0x2c1c24c4cb78dc2) (w 0x2c1e365889e8933 0x322a241c8b30906 0x12cc44f8cb9828e 0x1794330847b1977)) (q (w 0x21ec01b85f90bf6 0x25fc42a8524997b 0x2dbc0a381151682 0x14964538147022a) (w 0x1ad42a1831d1925 0x2c24351851f0ada 0x1bb4356852500de 0x19842ef88a70b12))))))) (q (q (q (q (q (q (w 0x17ec34a8cb908f6 0xdc43285f90bde 0x14960a3887b1166 0x6cc23d81ad0add) (w 0x176463c85cb0cc2 0x17ec0a38525115a 0xdc2fe85f903fe 0x22cc65e87ff10f6)) (q (w 0x5941d3859c835b 0x14961e58a5482cb 0x6b458346ed832a 0x32343e388b30906) (w 0x227c25c87a8835b 0x21ea241c1470286 0x17ec331847b1976 0xdaa42ac0370bf2))) (q (q (w 0x12e43d4825f193e 0x17e42fd86630906 0x11843a747a9806e 0x15c42b7851f0a56) (w 0x8c36d87a9113e 0x45408b8047016a 0x21545a2807507f2 0x120c23d88650bde)) (q (w 0xdc2fc85fb0cc6 0x22b42f284288f53 0x198c3d487ff0bb6 0x17e42fd80370cbe) (w 0x322c44f44299166 0x198c23d84830852 0xdc2fc85fb035a 0xde3e38c8d1166)))) (q (q (q (w 0x274a0d6c2330e35 0x1d4643442989fa 0x43c0e4448390f6 0x22541cb815b1202) (w 0x175459e85a50b4e 0x197e2fe85f90bf6 0x302a241c8890906 0x1bec011810f01b6)) (q (w 0x1be436f85110a16 0xfe23d4c8650bde 0x64436d485580ea 0x9841b348b38e2a) (w 0x274e1ac8ac49203 0x17fc45b80ef1062 0x64c58748b78bf6 0x1d455a4ac58ffe))) (q (q (w 0x22b432f887b092a 0x1a4c41882f3158a 0xc3418e881906b2 0xccc423836b06ce) (w 0x22545b989eb0d9e 0x1ffc3e3863d116e 0xd644f54495806e 0x1a6434b8831112a)) (q (w 0x260445b4495892a 0x1b3c5b989a1112a 0x1f1c24a8261108e 0xb3224ac0370ffe) (w 0x20c407787a91436 0x1824305860306b2 0xc44357864b08ce 0x1ffc01b833306ce))))) (q (q (q (q (w 0x1b24199836b0f8e 0x197e2a085fb0bfe 0xd640878afd1061 0x1abc18888cb0f52) (w 0x1b24199836b06ce 0x17ec2ff865f08ba 0x1f1c304860b0c06 0x197e2a080370ffe)) (q (w 0x22de42386cf0d81 0x15042fd85ff0cbe 0xdc30188a7092a 0x27740c587a88cbf) (w 0x2bcc241887b08ba 0x20c41798ac5115a 0xc7440c83590d26 0xd9c18686af0622))) (q (q (w 0x1b3c199884706d6 0x197c44a8b7313d6 0x1824305863d0bf6 0x229c24a87ff0f8e) (w 0xffa241c0370c06 0x98442386cf069e 0xffe01b87ff0906 0x17fc46383330d85)) (q (w 0xffc44444838bf6 0x12565ef889e87ff 0x268444a84831061 0x211a241c6cf16e6) (w 0xdac3e384830272 0x227c2418847092a 0x120c42382610f8e 0xdc44f87c70ffe)))) (q (q (q (w 0x1a8c28386b08907 0x1c9c07c88888cbf 0x21942f785470ec2 0x1924233864d0cbe) (w 0x227c241803707fe 0xffc13088b687ff 0x17fc44f84830a82 0xffe3ff80370bf6)) (q (w 0x120e51781091195 0x266c2418ac71129 0x1ea62fd85ff0a4e 0x15b42b7851f152d) (w 0x1ea63d4888890f7 0x22b61ff87c70666 0x1b9245bc34f06f5 0x1ea24d0c0e901da))) (q (q (w 0x325c42389eb869e 0x22b61ff87c7115a 0x22b42d1c5410b45 0x2ad61a786c89437) (w 0x150450d8c97108e 0x1f1c2fd85ff115a 0x27ac3e348ad87fe 0x22b4130884707fe)) (q (w 0x2ad21ffc0370ffe 0x98442383ff0a82 0x17ec2ff87ff115a 0x165c15743ff806e) (w 0x22b617482c28fff 0x274a4f5c0ef145d 0x20c44e9c5fb0bfe 0x1f1c44f8495118e)))))) (q (q (q (q (q (w 0x286e4e9889e892b 0x125444a8ca7113d 0x2b161cf8aea956b 0x2b12563cbfd0f8d) (w 0x1a4c2d64ac58b12 0x2b1a453c8a711da 0x2dcc36788470646 0x125444a889f11db)) (q (w 0xd3c4234495956a 0x12543d48b47028e 0x14bc4ce44958f8e 0x10401f82e28f53) (w 0x14b42b8484781de 0x14024cec4870a5b 0x2ad62c0857f096a 0x17be43285ef10bd))) (q (q (w 0x14443018397114d 0x8040ff85070cbe 0x12541ff85fd0bf2 0x19cc3a641ff806e) (w 0x17bc3b089110db2 0x267c23088650a8e 0x36406584950982 0x20c44f481ff0f8e)) (q (w 0x2254260889f13a6 0xccc1b441ff9032 0x7fe0ff88888403 0x286c41885a318cd) (w 0x7fc3e38895092a 0x227c4b988ec83ff 0x180c32341ff83fe 0x1b241a786d287ff)))) (q (q (q (w 0x18f42fd85ff0d82 0x7fc2b284950a82 0x2d043a54037806e 0x1256260891083ff) (w 0x100620184010b51 0x1222201c1410ae1 0xccc58c44898a56 0x17be0cc8a168b47)) (q (w 0x17e611882350b6d 0xd9c49881bb055d 0x2437b45fb8526 0x149c35a45fd81ee) (w 0xe7c41b893e8bff 0xe7c46d47c782c6 0xa4c4e5481992a6 0x20de07086da9063))) (q (q (w 0xf3c0208049038d 0x119c22e864a90cb 0x225601281c89113 0x227e1b5811b06cd) (w 0x139a453c32313ad 0x64436c48db88c2 0x1b941e584e691db 0x141c288493f9342)) (q (w 0x25ce39e84210756 0x4cc02882430369 0x1cf41d588e293a7 0x1426284867a91c7) (w 0x1f5a0ffc3cb03fd 0x13fa3ebc14d0aae 0x285e207840d0966 0x30ba50dc139022d))))) (q (q (q (w 0x1b2c3634ac78312 0x14843774afd86b2 0x18ac36582828ddf 0x2c1e01b84b30bb2) (w 0x28448785f3178d 0x8ac0cf4b0f8326 0x286258cc1c50392 0x268428e4b4780aa)) (q (w 0x135c2b385450222 0x18c089451d8982 0x2dce02481c496df 0x2f7e388872d0679) (w 0x30ba605c5271399 0x1a943594c79853e 0x71c0f5819e990f 0x67e58c892902de))) (q (q (w 0x22c263ccc791039 0x10542a34c8b8c8e 0x10e42b84c8d882e 0x1c24381819e9927) (w 0x71264fc6d90dc2 0x1c0c0c98c7f1252 0x71a653c6e1159a 0x1f4a65cc1c51252)) (w 0x65dc01f07da 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,77380144655275690619642016),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(19,62871669684270893737582734),(23,131399223705680),(25,9002857885867424759941),(27,235),(39,591805464962424588981524570308),(41,1035941177416278159),(45,1040449722765156487),(60,178283313818643190094904737796),(61,178283314408939000453610389508),(62,8892384591956030169248),(70,9445818460806728720560),(71,53332622876737),(72,8412530502476195242009),(73,7181475908),(76,113260906021007),(77,4353854987594686193683),(79,88255311515560969450618884),(80,495452590638030889),(84,1085494519158989001),(92,70730204196258027646017668),(95,1031430430090764457),(113,1085494518957400233),(123,688330328327469298499432153106),(124,5704917069),(140,36875705900513246224818197),(144,13745237663752),(146,454914145603756037),(169,436884902009765913),(170,70124486732196270763475077),(171,8523427204579471057065),(172,855786745887121574),(178,454917444138770437),(181,10773132750418941878276),(182,10773348923201055662084),(183,10773348927599370608644),(199,619041958920279965994392551591),(205,10846928735012546469894),(206,10847144907794660253702),(207,48855051561269917769169213553247305732),(214,15089936610131060293671),(229,34088551882790),(233,6510092336),(234,53332488609824),(235,463906499438460975),(236,72846488548953519981985961),(247,77380144799411771630944401),(249,140752388079739),(250,1806001728584532012),(253,53330676531248),(255,463926292795531271),(256,105007723020320),(274,16108069005),(292,131957436235919),(301,292766964148019217),(310,9224412491528900444350),(321,77380144857965164930662545),(324,77380144857964063808102545),(334,14905230450026009223186),(348,846777897163456660),(353,855785096552554646),(358,34088551759894),(362,105007051751446),(365,9002961468658854166676),(369,35666521727382599151853590),(382,2150170653798360943369593620054020),(387,999917328870719511),(388,32040039506532928642973762),(413,174826644299830),(415,9002880406064719110308),(416,3910993502292410744876),(418,128655814025388),(424,73753108901481824625279124),(441,14610298739071461736514),(443,262471398990104467993576652804),(450,80273342496835),(454,216060880781411),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(461,508962288800735305),(468,97926976295376985558392836),(469,11953940561512800755716),(470,11953940565911115702276),(475,112163609419908),(476,4353895502396998729735),(486,12027664488512367419398),(487,12027736546106405347334),(488,12027736550504854511622),(490,8781695141208057831625),(492,463924642386993193),(496,963883583378350214),(497,1035941177416278150),(498,1035945575462789254),(499,1035945575865442438),(511,62129789771856),(512,8707894637619850805385),(513,53332488618049),(526,9445818460806795624557),(528,15053020595190753755202),(530,112709740839044),(532,8302025743298780012704),(533,113809252466820),(535,2150098843603716468584700197396484),(536,120406322233476),(537,4362584112),(538,224307217989731),(543,166075409194554278433489542603624016920582),(555,132504104698001),(568,122608969900183),(577,3468402264857574121497),(580,53331481591825),(586,67076048461901),(588,2271892347914856037619194541916176),(590,222108194734179),(606,247715573369307155),(616,119861130453138),(625,51682885550102),(628,382838957366747161),(629,53332622876697),(635,972895730301067411),(644,4353873005292334759986),(645,52232909922324),(647,6778691661),(648,50583642480708),(654,2150175607069896760870261315764228),(658,463926292795146247),(662,53331683287072),(665,4353823453050103586841),(669,1835229),(671,436900845800595473),(676,122602056753184),(709,213861857525859),(711,12027664488512367419431),(720,218259904036963),(721,140753461043263),(724,1062977070777794724),(727,1085495068847775951),(732,1085489568940482741),(738,77380144839928223144255648),(755,69823878703367138647023751),(759,531481386717470727),(764,531481387455733807),(765,35665710034617308832768041),(766,19607857388480248734228877926404767748),(767,67076719550524),(770,508962289807368260),(774,495452589698629654),(776,13429734148748914294828),(781,131957301805228),(782,130307430383788),(786,1648379043718676558),(787,1648379043718479918),(788,1648378493358686254),(797,1080995317645164718),(800,75868950649410937341124720),(807,596759340850327303037004316812),(811,8191210109287264649254),(812,55531914371117),(815,7248535643),(822,328780366661976069),(853,9003029041896664555698),(854,4353895526039653310496),(861,120411020517574),(874,1751936540138848260),(875,53332018872340),(876,1769950938648330244),(877,1787965337157812228),(878,7010226671004225601574),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,1099002568590901426),(886,463926292795170823),(887,6107603004),(888,14905446628855839596585),(889,8892375605650314944687),(892,262470492037476332793191841836),(894,3219749),(895,3252517),(896,3285285),(898,3350821),(899,3186983),(901,3252519),(903,3350823),(904,1769972931565568044),(905,14646976032994075500562),(906,1783483730447679532),(907,14757656497436332810258),(908,1819512527466643500),(909,1842030525603495980),(914,14352044320389790793794),(915,14499618272979467206722),(916,14942340130748496445506),(917,3187007),(920,3350847),(921,2292182188181057955849465059819566),(923,531481387455406087),(924,3252549),(925,3318085),(927,3187015),(929,3252551),(930,3285319),(931,3318087),(933,47834460635158),(934,391858251249369095),(935,14610298737421724516418),(936,6778396717),(937,34156176199688195116933124),(938,981902380337037398),(939,100062068449334),(940,8892371097102147199126),(941,3318097),(942,8265141262350749859990),(943,130857119236286),(946,3318111),(947,62126769414176),(949,3187055),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,900800198816596040),(955,277331515718200808123054522372),(957,80273342496852),(960,864771401797632064),(961,531481387455881295),(963,1080944183911415920),(964,963850593599782998),(965,819735405523927094),(967,423386197419933721),(972,67077457584181),(973,73752924623199417563578428),(974,109960826789897),(978,8892371097102147199144),(980,6510329881),(982,1085494517548261569),(987,80273342496792),(995,3726625148993387438100),(997,454893802491289620),(998,1823994134646661126),(999,968379483134885942),(1000,1153056210285240527),(1001,247610980104290664207699984388),(1002,1035908187637710950),(1003,132506252443793),(1004,531472589483352083),(1005,463918595274121235),(1006,531458295094239270),(1007,4353927053983474966566),(1008,4353895502396931825702),(1009,4353927053986092474441),(1010,391843405828882440),(1011,54432000286740),(1016,1008886589873487968),(1023,4021845109568224796722),(1028,810728206269186100),(1036,454914145604149284),(1039,1076486768202145926),(1040,2150098844208105591415719610859524),(1048,5704704053),(1051,119989023840511190087385094),(1059,4353823444801282973703),(1061,1765472634030112814),(1062,1130509071935774868),(1064,32989040254996),(1066,360328106927792153),(1068,8633904989444767056022),(1069,119861130453143),(1070,508962288129409041),(1071,32040076422541273222185026),(1072,8486403092793753395252),(1074,98531217785703672605704233),(1075,999919528229519510),(1076,160630891364396463137371789459258297491460),(1078,72846414748440585120850056),(1085,123314603042287727302688800),(1092,62128782958640),(1098,310774765319159813),(1103,35738289045525),(1107,8187977793),(1110,855784546662424726),(1113,17613609726801645310645872814238875652),(1114,463922444504809545),(1115,1153027620096901296),(1116,59379802611780),(1117,69823140833611887920095368),(1118,972895731106570438),(1119,4353895510643671613462),(1120,1071984270166614182),(1121,391843406298685460),(1122,140753462083795),(1123,423386197889835033),(1124,531458844581601302),(1125,50583374045204),(1126,1013428127551529110),(1127,32988906012697),(1128,531485236082286662),(1129,8781650081018635673734),(1130,123709823844545),(1131,9445818461907851133100),(1132,101167352037526),(1133,4353859491194313760790),(1134,101167352135830),(1135,8597047484457519939624),(1136,1040457421293019305),(1137,67792777968062397151519314978296840196),(1138,8560329705974398525606),(1139,144296340648633082010574631419854062665732),(1140,1013428677844287638),(1141,833265441161150488),(1142,118779396995075568186834948),(1143,1013428127148458119),(1144,19949268380100378662846468),(1145,75867068878839691840135316),(1146,25994340200031293565616132),(1147,1053948428160475305),(1148,30240126828564),(1149,132507191689388),(1150,633898145016045481903455010840),(1151,1085494515803168934),(1152,508942496182009897),(1153,8781695141206178586793),(1154,128655679742124),(1155,125351909761048),(1156,1013428677844189334),(1157,950360688727212182),(1158,382843355748802580),(1159,531472588476825619),(1160,67075914219597),(1161,140753931845822),(1162,454896551270359060),(1163,62129185718332),(1164,1085496167956488364),(1165,7121289990348647751840),(1166,508942496047562769),(1167,3557179428),(1168,3210116318229397168136),(1169,262468981064678267941168398340),(1170,1315888263552030488972578404796024352996900868),(1171,604187283354563639420124758212),(1172,10773348927599706152964),(1173,32989040255012),(1174,876636),(1175,508966138299252772),(1176,531458844581601318),(1177,59380406575172),(1178,486444291267928132),(1179,9224471039422762541239),(1180,454892702644117542),(1181,70729171038966764644147350),(1182,53332018872373),(1183,8295797712875854511016283685928964),(1184,8412616123095850721344),(1185,14315123789751604518916),(1186,1080989267109191734),(1187,508960090381426720),(1188,633898146676441616215547707565),(1189,9445818464106941382829),(1190,1044962120431952038),(1191,16845750444),(1192,67077793128493),(1193,454914145604223049),(1194,15905800284),(1195,414377898519330836),(1196,1080989268317151304),(1197,554007629043908630),(1198,184665178586136593),(1199,9003029041897000100018),(1200,328801260268757017),(1201,8412616116498780954676),(1202,67076383842357),(1203,8892402627794478932049),(1204,83015275585556),(1205,8412616117598292582454),(1206,67076383940677),(1207,81919790981188),(1208,9002857885867559002276),(1209,67792777968065419576748815993490915332),(1210,8634116660276118233255),(1211,508960089106333704),(1212,4169401049959085973529),(1213,382836208453320729),(1214,50581897388052),(1215,436895897461628953),(1216,14362787959),(1217,59379802611732),(1218,67627213692996),(1219,1053948428361834670),(1220,6174695484),(1221,50583239688252),(1222,463918595744276548),(1223,454910296977907782),(1224,382843355278901268),(1225,9002839869819446468756),(1226,382835108740366361),(1227,756683907134595081),(1228,436895898602676292),(1229,53332622876704),(1230,62128917159968),(1231,391858252256043033),(1232,15089828501747556081668),(1233,4827785482278566801817606686490711),(1234,15973703870),(1235,122606351818844),(1236,7895855029175781105673),(1237,108308070047826),(1238,247715573369208839),(1239,4949482415780776796520441406890021),(1240,531454996156563478),(1241,75318694191126),(1242,4353823453049633685526),(1243,138004615659709),(1244,137454927200439),(1245,238708374114467845),(1246,3726625148993857298457),(1247,6174507059),(1248,50581561843732),(1249,855785096552300595),(1250,3726571094801937383449),(1251,15973728443),(1252,14905203422929881440260),(1253,5704687666),(1254,67077793423452),(1255,77379554490087314904653984),(1256,9445746397715198877729),(1257,69521425837986203972141206),(1258,4362469401),(1259,8187977788),(1260,8187977781),(1261,9445818464106941358256),(1262,328789163828887577),(1263,531485236082139206),(1264,8523413684433733386406),(1265,633896029395861154103377002641),(1266,77379886400860857776210065),(1267,7674638264415596716168),(1268,5704925204),(1269,423386199433338905),(1270,5192891141994123632034088530215056),(1271,4949383369999090282144607939764357),(1272,8523409192380991725769),(1273,1126023616330735799),(1274,140754267414711),(1275,9003074083391569952837),(1276,68916151280401209981665300),(1277,896317493198864519),(1278,828761847171096613),(1279,531481386449158182),(1280,8781695141208258961583),(1281,18777556485577715617030788684892504070),(1282,9445746394417134698656),(1283,67077793423420),(1284,1071983720074371111),(1285,4362584089),(1286,508946894630821896),(1287,508946894631018513),(1288,77380513590157164810723488),(1289,9003029036946714640556),(1290,1013428127752831126),(1291,72846340884912443473035400),(1292,869295895434641574),(1293,35735805788168),(1294,1013428677844287686),(1295,9224412490427845296295),(1296,846777897162416149),(1297,8301904132363334844576),(1298,105014636109975),(1299,5839167508),(1300,69520355926838176094994600),(1301,463918595878494230),(1302,140754267414721),(1303,51682885672982),(1304,594283158540450264216363139238),(1305,636364051456599911014700556424),(1306,1022418282630906004),(1307,360328106927792145),(1308,1040437629077045417),(1309,508966136420106257),(1310,1153056210754740407),(1311,8523224525002509566087),(1312,9261364533069014925476),(1313,8449437547608159715461),(1314,1076461478293684399),(1315,828762948898250902),(1316,531485236082286630),(1317,137453853196399),(1318,137453852549183),(1319,1080943079768596521),(1320,9003029036947452944562),(1321,8633904989444968382614),(1322,56631627399206),(1323,463926292795432998),(1324,1080943078694789144),(1325,106115154485398),(1326,1085498367785050289),(1327,1080943081043664937),(1328,9002857885317668872340),(1329,138004749754540),(1330,5704925237),(1331,1071984270167023814),(1332,8855301925678172479529),(1333,1153054010657718444),(1334,1153043558652370966),(1335,2150183033198643116711202311913476),(1336,6789217026189180969033),(1337,1153050162366890156),(1338,1085494519158726825),(1339,508929300297359377),(1340,1153039715060351136),(1341,4169401060404647960601),(1342,14315051745353585434628),(1343,59380406648868),(1344,454914145604149273),(1345,53332018405384),(1346,508960089911697440),(1347,56826302738913760392159300),(1348,140753462083777),(1349,2150190453584585897409895756611588),(1350,131399223705648),(1351,91820294275113),(1352,1053948428160475281),(1353,14647012062339038109700),(1354,4353927053985890885673),(1355,123314603042287727034376258),(1356,22542136057861),(1357,463926292258414633),(1358,60480052568102),(1359,19042611016973841802141704),(1360,140754266480735),(1361,1085491218207965360),(1362,508942496047636512),(1363,7584178224),(1364,67076383842349),(1365,50583239802905),(1366,454903699236519941),(1367,490942942623146004),(1368,7010591510958326538409),(1369,1085495069048881318),(1370,77379554490089514397335697),(1371,531458844581347347),(1372,531458844581371923),(1373,968380035106267314),(1374,118210453495989),(1375,463901000940683272),(1376,88520819679252),(1377,53332421550148),(1378,508963389520388169),(1379,100617260548135),(1380,8191322747111268819079),(1381,8188166241),(1382,252563344724350999821138575364),(1383,1085496168560468145),(1384,1080983771162443888),(1385,53332622811168),(1386,454910296508121096),(1387,981897982156210240),(1388,4169419068205819101221),(1389,4501537032622733484087),(1390,869299193969549462),(1391,262473817100029646078455365636),(1392,3910998008641286946860),(1393,53332018855968),(1394,277330607695589446404865884176),(1395,508966137896763471),(1396,328785314934104086),(1397,62129185767492),(1398,6174548027),(1399,876604),(1400,753723),(1401,1071983720276877513),(1402,7121289990349184696480),(1403,508962289740324900),(1404,46731391868950),(1405,59379802611737),(1406,1085498367181308087),(1407,6174711875),(1408,6174416941),(1409,8188035137),(1410,25390246441303524251942918),(1411,1085494518890438801),(1412,2271892346101135253292025345753104),(1413,262463237744553761983627837444),(1414,9002880406064719110292),(1415,1315884179831807271071589527514254725945016324),(1416,7181475876),(1417,999917878961684551),(1418,30239858483222),(1419,4353679326866038972454),(1420,88859811120683203371794438),(1421,77380144830940816776732848),(1422,508960090515644448),(1423,531481387656945711),(1424,7896107245602079424593),(1425,382828510462550021),(1426,59380540940324),(1427,1071983720276615337),(1428,4353895526039519092809),(1429,508960090381090833),(1430,860252403705200678),(1431,1432212305764409390),(1432,9445818460808339390640),(1433,59380540940356),(1434,2150158272886700134584118252052486),(1435,968378385771675814),(1436,2324537473809313357832),(1437,1153054011261960382),(1438,8781695141208057897161),(1439,1085494518957662409),(1440,56631627014151),(1441,72846340826363998915141768),(1442,360328107062009881),(1443,7121271975400583651463),(1444,59380406452284),(1445,108312969494662),(1446,454914694219014180),(1447,328785314934104084),(1448,4353927053985891082313),(1449,247720521641435143),(1450,4362469408),(1451,184668476852469765),(1452,140750239948895),(1453,6107603012),(1454,4353940564784773193801),(1455,1319590975911280644),(1456,968379485417439383),(1457,216198623388565511),(1458,9445804950009457393862),(1459,1153054010657595564),(1460,118209849516210),(1461,110620881945344067928195118),(1462,62129185620016),(1463,184661330094096391),(1464,1085496166010273969),(1465,319778115947659271),(1466,999917328870326343),(1467,999917328869679127),(1468,70126220933327874010955926),(1469,2028404386586195586886435954900998),(1470,508962289740324932),(1471,70125667467949770584162437),(1472,16845209692),(1473,7248511067),(1474,70126220951332925597876358),(1475,8560262142083443769477),(1476,70126110225837986101665990),(1477,12684460124),(1478,9445858997602965242062),(1479,7969916788280344584325),(1480,604184865318294815096062640276),(1481,8523395679932774531204),(1482,118209849516213),(1483,130305551278212),(1484,2398355982998862823446),(1485,508967237542551600),(1486,73753367372096930460377261),(1487,1130525566690705558),(1488,9003074085041173471396),(1489,69520245219352135872135336),(1490,414377900465627161),(1491,10810269458237556883522),(1492,5704925209),(1493,17614096554156082120610028742137651204),(1494,77379886531463047879737516),(1495,1008926177124515936),(1496,35667112162810045474922528),(1497,508946894630887441),(1498,55531914502217),(1499,1035925232349929606),(1500,77380144848956865694474416),(1501,55531042054169),(1502,508967236401635345),(1503,454914145604149268),(1504,508960089374793760),(1505,50581897322528),(1506,77380144799411771564171424),(1507,262470492037476332790507159556),(1508,5704925252),(1509,67),(1510,53327991848980),(1511,53332018405398),(1512,6510256195),(1513,29139205824534),(1514,53332018757657),(1515,1153054010657718447),(1516,9445732869321916678294),(1517,5704802357),(1518,77380144799411771899830473),(1519,3910998008641085620268),(1520,1044962122311262409),(1521,1153058959735447774),(1522,1153052361591742654),(1523,1153054010859184318),(1524,8449478083853298245780),(1525,140753462108350),(1526,35737819324441),(1527,1076425189040603206),(1528,9445602261634255159359),(1529,1153045214162190481),(1530,999917878962176135),(1531,382841706145816601),(1532,328780366661992465),(1533,1130525566757953671),(1534,35738289143833),(1535,1153045214430625952),(1536,184665178586120209),(1537,9445746396616225120464),(1538,9003056070092773687460),(1539,140751515803838),(1540,8781695141207319584934),(1541,549501283724959829),(1542,131957301805245),(1543,999919528296767623),(1544,508967236401635369),(1545,35737685082148),(1546,122602056712224),(1547,1062977070777794597),(1548,1049465172316979241),(1549,9445818460806795878576),(1550,53332018872388),(1551,999919528296767638),(1552,70126220762173494038659208),(1553,855785096552554662),(1554,1648379043718479911),(1555,8523224525002509721750),(1556,1013428677843796115),(1557,98410317651988),(1558,8449437548707872800916),(1559,100617260679318),(1560,153825244147689483557369369362417890902020),(1561,1031424932129874068),(1562,116010759012502),(1563,69822882502617717389164677),(1564,4353927053983005065238),(1565,119860593524820),(1566,7231929911394981224472),(1567,8707908163811694452869),(1568,19608202268674091584376044697782632452),(1569,34155954870293305093595161),(1570,123709488111800),(1571,9002857885317668872356),(1572,53332018757692),(1573,119860593524760),(1574,8560068465856640852101),(1575,73752924623204367514050724),(1576,8560329705974398263431),(1577,50581092057133),(1578,119687567288493311217205314),(1579,5704745013),(1580,9224444022223850102956),(1581,7121271975400583848105),(1582,436900846270357521),(1583,8781650096413811916950),(1584,17614096571487847391846150224063021060),(1585,35735805804564),(1586,262471096943157547919076810818),(1587,391847256133115929),(1588,454917444139032612),(1589,1071983720075411495),(1590,55531444805705),(1591,5839167513),(1592,62129185521700),(1593,53332153114644),(1594,14966071328),(1595,8892402627248280846502),(1596,7084364967106553839670),(1597,2150187984958800258232302042628102),(1598,1643872141999194156),(1599,463901001410486280),(1600,463904850171043881),(1601,436899746758729745),(1602,53330676514864),(1603,7248248891),(1604,10773132750418941878293),(1605,1080924390957080656),(1606,192420978090061),(1607,2150158270771006118245676865765422),(1608,216195324652494865),(1609,436899746557763616),(1610,824256599484260375),(1611,436884902143983641),(1612,262460819671553603842240454660),(1613,7248502869),(1614,140753462108223),(1615,16949685350642450149446969670903054340),(1616,8191322751510926254246),(1617,328789163828871193),(1618,1035941177416278183),(1619,1115143439989502666448198445580239168839139332),(1620,90713736257586),(1621,18777597050402363529304283675741339692),(1622,62129320009764),(1623,382843355748802585),(1624,6789217026189516513353),(1625,32989308690468),(1626,531458844850053158),(1627,2150098845719447346883892655210500),(1628,88255274414892394825711620),(1629,247610980067397176060280905734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14742b3801f022d 0x147626084d909ae 0x4541d5856709a9 0x1ce436d8041078a) (w 0xad265ec4c118aa 0x1e644224cbf8d5e 0xa76370829c9983 0x1472661c1470ae1)) (q (w 0x176450b451d81aa 0x1bec387819e942f 0x70a387c58b086a 0xc446434cc582de) (w 0xe841de8bc6998f 0x332e0d885cc9993 0xb7c1a183470405 0x3741bb4ccd806e))) (q (q (w 0x2d5e00d8b5686ef 0x333e00d80210391 0x23c224cc49907f1 0x11c05a8bcb01ba) (w 0x28bc260869709c2 0x17dc2fa867a99a3 0x116c231864699a7 0x335e127871499ab)) (q (w 0x327a66cc20b0391 0x1e264fc023073e 0x18ac53340a38146 0x2f2c4784cdb8ba6) (w 0x337e2608a6499bb 0x1c52482c0371209 0x335a670c25904a2 0x1e40e2425784ae)))) (q (q (q (w 0x1b6c38a82570456 0xc546594cd79796 0xf0c1f68c9e9967 0x1a9418b86b6993f) (w 0x1ec452d87b2862f 0x28c0e34ce38f6a 0x337605a8cdc8147 0x33465138c6f19a1)) (q (w 0x1422051cbcb0145 0x58c2208cc9093a 0x334c47c84d709b2 0xf0c34b84c10526) (w 0x70c0c587148a13 0x136422087d299a7 0x335c6694ce589ae 0x3840b088f899a7))) (q (q (w 0x1f2c2848ce499cf 0x142667386e10982 0x239c26a84430d71 0x14223e5c6db06e6) (w 0x3cc0788bcb01be 0x254c04983768a13 0xc0433d4377873e 0x46435b4301859e)) (q (w 0x2c3c0e186a30b2e 0x1a5c2708acd0326 0x62c18b8714961f 0x7240e3815f0b2e) (w 0x1f0c50b87c899d3 0xf24674805d0f72 0xeec26e8b0f0836 0x3c436d869709c2))))) (q (q (q (q (w 0x143c5e58a2f01e6 0x130429a84d5072e 0xb3c17f81228837 0x27412b82990fba) (w 0x2b34653819300f2 0x134c3e98415088a 0x28b204ecbcb0db6 0x1a8c08c41238d9e)) (q (w 0x46629a84c10dde 0x1f2c0c9832b1989 0x1f4c04e841510ca 0x1354496811918ca) (w 0x13842848a270a6a 0x1b943a484c10d2e 0x2f2c07886e10e06 0x334451780f318de))) (q (q (w 0x13041de8376813b 0xbfc325841a85ff 0x24b4210846308b6 0x2f2c07986e50a6a) (w 0x143c08c8a2f01e2 0xdde260869709c2 0xb3c1dec6730d61 0x62c11685970837)) (q (w 0x95c3788ae519ae 0x2bc41bb8b0119c2 0xbfc29a84d5125a 0x2f2c36d86e1013a) (w 0x289c07980f118de 0x28bc260869709c2 0x1b3c5ff409d99a2 0x289c06e809c84af)))) (q (q (q (w 0xe641e28cc8813b 0xdde0208b7285ff 0x139c022803d0389 0x110c326437786ee) (w 0x16da222ca970842 0x1bc45b145099516 0x29bc39486f900ce 0x1dd412686de8f97)) (q (w 0xf40228611038e 0x117423384e71822 0x31da3e5c7cb08c2 0x1b1250bc58d0c56) (w 0x110c3e54a2d8696 0x1a5c57686ef0d72 0x3d427347cb8982 0x2421086f708c2))) (q (q (w 0x3845e584c10006 0x64c2de4009819e 0x28ac1f6819e81eb 0x1cec381419f89ce) (w 0x1141fb8cb90756 0x118422e84e7007a 0x11427346f78002 0x1c0c1e280671972)) (q (w 0x437b872914de 0x1c0c386819e959b 0x327c273419f816a 0x8c5e584c111e2) (w 0x2c3a5b1c7d3161f 0xe645668729033e 0x29bc5e584c10046 0x100a0cfc0231796)))))) (q (q (q (q (q (w 0x174c2d24b738872 0x2ade0788ab697ff 0x1b94012801f0389 0x285c40d4c77921e) (w 0x32e264fc813102a 0x33260c88ca78082 0x3cc0c88ca709cd 0x1932653c6fd0db2)) (q (w 0x64c1e74cd184c2 0x1cd46648c770e7e 0x107c4b983ab0e0a 0x16345ff441f882e) (w 0xd1601b83448e7f 0xd42101c0370405 0xdc4934351806e 0x25ce01b8986924f))) (q (q (w 0x171246bc03711ad 0xdc53945c5806e 0x294e01b8a52930f 0x21624f1c03713c5) (w 0xdc4364859806e 0x3e01b800e90db 0x2a424f2c03713c9 0xdc0094a73806e)) (q (w 0x5601b80148027 0x246252ec03714b9 0xdc0ec4919806e 0x2a4601b8b7083b3) (w 0x1f2141c0370505 0xdc567407d806e 0x2e601b80b8959f 0x23da5b8c0371759)))) (q (q (q (w 0xdc62c48f7806e 0x25d601b8974975b 0xc0201bc0371275 0x2cbc33d43018532) (w 0x19dc11a82ce9277 0x64c07a85bb0c4e 0x5046498420965f 0x2ffe0118bcb0dca)) (q (w 0x62c05b893b156d 0x1cc40118c770dca 0x31542d08acd0e63 0x16862a185450842) (w 0x110c35c811b0ae1 0x1684269893b8872 0x337c04e86970982 0x1686269892d1796))) (q (q (w 0x24b42d0893b033d 0x151466f8c6f0d2e 0x1686269809d0a86 0x307262cc20f02dd) (w 0x1c5a2d0c4c10b42 0x1c042c5867b05f6 0x197c3778c590df6 0x31bc496819f0a1a)) (q (w 0xddc002802309a6 0x130404e8cdf0dee 0xfb438740058d2e 0x2d405b84e70cf6) (w 0x31bc34b84c1161e 0x19ea1f6c02319be 0xeac05b87350b16 0x67c28683ed11ce))))) (q (q (q (q (w 0x337c04e86970982 0x140118c6f1796 0x67c66e88da833f 0x8c3e2809d000a) (w 0x16260869718de 0x1140cfc03d1971 0xddc494886509ce 0x33741e784e687db)) (q (w 0x1d8c37e874507da 0x105c1cc85470ec2 0x1a5c2608005082a 0x8c66f809d18de) (w 0x162e17387b2800b 0x1932002c5a10009 0x1c06323862904a2 0x1626080051791))) (q (q (w 0x2b3427383c5083d 0x27434b84c101e6 0xa0a1e2cbcb19be 0x18ac2e984b90d96) (w 0x210442187971092 0x1c3e10986108507 0x7ba38bc6b10dde 0x31640e141ef829e)) (q (w 0xfc438b8ce10e02 0x143466f82c91972 0x3362164c299013a 0x1c6419586b7041e) (w 0x139c65d8cb90316 0x143433d82990592 0x1de421a84210df6 0x1b6c36a86e10fa6)))) (q (q (q (w 0x1df404e83c50dca 0x13045e58cdf194e 0x1b3c0f742c98d2e 0xa0c3e4878d0a02) (w 0x2bc467041ef8f7e 0x248403981ef1112 0x1bdc36d87d307d2 0x130426e80cd0592)) (q (w 0x31bc5e58cdf0d2e 0x142d0809d0a82 0x134c496802309a6 0x1d141f6873083df) (w 0x1d8c3b486fd071a 0xe6401185470ec2 0x13040f78415082e 0x2f2c66f809d0d2e))) (q (q (w 0x13045e480050b42 0x7be3528ada800b 0x19bc358870f0d69 0x19c3ba873712ee) (w 0x1c943728a2b0786 0x1ae2141c42114de 0x24ec14142c98236 0x150c2a28bcb019a)) (q (w 0x30740118527013a 0x70a141c6970982 0xae41bc815b0496 0x31bc3e28282871b) (w 0x67c2734283800a 0x1bf436c83cb032a 0x1ecc2dc87c8833f 0xf16637809d0a82))))))) (q (q (q (q (q (q (w 0xe321f6c14f0f7d 0x2bc4305830d1516 0x151c1e2865f0dde 0x1d8429a80c5013a) (w 0x2f2c06680dd033e 0x162c260869719be 0x67e63783ed069e 0x118437b8cdd09cd)) (q (w 0x67c3da438d882a 0x13541c68283000a 0x27466f80dd0a6a 0x1ec4260869718de) (w 0x17120cfccdf18de 0x188c19e438d8da2 0x19dc5978af1059e 0x64c07a85bb08ce))) (q (q (w 0xf0c20f8546878b 0x1cb414183c508c2 0x274653877d0ec2 0x2f2c5ab853509aa) (w 0x140c9890f19be 0x1f142608697033e 0x2022002ca2718de 0x2f0c3e5419f801e)) (q (w 0x3340a0832317fe 0x2742a185451796 0x8c0028527125a 0x2d8a141c4c1183a) (w 0x1bbc35c8443159a 0x14d419187c509aa 0x1a5c26080cd01ba 0x31bc5e58cdf013a)))) (q (q (q (w 0xb2c0e143c5800a 0x1bec3788c59113e 0x118436a86e109ce 0x1d8433985470e9a) (w 0x329c37786b50d72 0x37429a8af10646 0x27434b84c1019a 0xa0c0028bcb19be)) (q (w 0x14d44964005878a 0x1c62002c0050507 0x1451343c5866e 0x9441278b08800b) (w 0x71c01e84e6849f 0x46c2b8824f10ca 0x165c37c86b9031a 0x1b6c376837702be))) (q (q (w 0x15142a18c550e86 0x93e34b8af11796 0x29fc20ac9fd0d71 0xa7433d441f8c06) (w 0x197c2cb859306ee 0x39467144358a1a 0x10d442f846109ce 0x31bc5e58cdf049e)) (q (w 0x143c06e80cd013a 0x130426a800512a6 0x130426b869715e2 0x10d62dc87b2849f) (w 0x93e1418535049d 0x227c0e182310e29 0x183c1bb8cd70db6 0x1ae406680dd0b2e))))) (q (q (q (q (w 0x2bc4513895309aa 0x1a5c26085350646 0x93c0028c6f1796 0x7bc669424f8506) (w 0x2f2c36d85930c1e 0x2f2c36d8cd28b43 0x19bc19586b68ddb 0x168418b859b0dda)) (q (w 0x1d3a18bc69706ee 0x27428785970cbe 0x37418b8bcb0db6 0x254c26a89e9019a) (w 0x142608c6f0a6a 0x14d435c4377849e 0x28c116841a8b43 0x11a42d0811b023a))) (q (q (w 0x1c540c5837708ba 0x57c04e8bcb0db6 0x165c34b859503de 0x27a406680dd062e) (w 0x130426a8c6f12a6 0x276002824f0a6a 0x165c04e83bd0e99 0x135406680dd062e)) (q (w 0x130429a89e912a6 0xa0c002824f18de 0x1463787ae800b 0xe9449f8420813b) (w 0x135c26a8aff0196 0x28e34b84c1024a 0x2bdc35c820d02d5 0x1304555411d8c06)))) (q (q (q (w 0x23f4319897283df 0x4743e486cd0d8e 0xe9c1d2874f0dfe 0xaac3da834f183a) (w 0x15142a18bcb0a3a 0x4762a080050982 0x66a127c35905b9 0x1b8414e870d03e2)) (q (w 0x162446885b70796 0x8cc292829c8337 0x1e140cd862703e2 0x49426b80b7127e) (w 0x1434b84c10cf6 0xcb447b40b78b12 0xd3c367838106fa 0x1ed43df83ed0337))) (q (q (w 0x1b3445041f191d6 0x7bc0f843178d9e 0x47604e8005023a 0x2cd20f7c5db1565) (w 0x31cc14983a50e9a 0x2f2c26087b1183a 0x130453287b086ef 0x47608e84c11556)) (q (w 0xe9e4028ba50f69 0x2b9a1f6c2930e99 0x180c32f885f08ba 0x118422e83f28837) (w 0x14761f6800288d3 0xe0c292c32f0689 0xd141be43838702 0xe0c137827912e6)))))) (q (q (q (q (q (w 0x1ade06a87c88707 0xe1c2b88a851861 0x8c3a982c88ddb 0x43c17f83f68def) (w 0x1ae217fc3870196 0x1a4c18682bf187a 0x1c063e08be902f2 0x1bb42b486f705fe)) (q (w 0x150c2a2809d05da 0x30740118397018a 0x1a4c5c842ff8982 0x1f02376c1790bc2) (w 0x1adc37686f781aa 0x130460e839705fe 0x135c062809d05da 0x7c217fc11d0982))) (q (q (w 0xbb4380470f81aa 0x274002870e8e03 0xbfe26084d705fe 0x35406fc0df0f61) (w 0x37e17f80de8e1f 0x67e00a8013033d 0x169a06fc0d501bd 0xbfe2f081750c2a)) (q (w 0x37e26080df09ad 0x2dea38bc3970f35 0x18542d4473198a6 0x1e6a3a2c5e102ea) (w 0x1a4c15c8a35061a 0x175c51588428ec7 0x1e6e42087ed11be 0x1a343008b8b0581)))) (q (q (q (w 0x1e6c3e5c5ab0b52 0x207407784d5072e 0x5e43da80c51866 0xe9c34980050fda) (w 0x47406f88410982 0x1d8a06fc4c109ae 0xd6401b411d82f2 0x1d8e4828a6a874f)) (q (w 0x1e6e00780150edd 0x20b2432c35b17ad 0x29fc051860103b2 0x28e04e87b31056) (w 0x1a2415088fb0d91 0x200c06d87b2913f 0x1f040ff87c291b7 0xe06d800303ff))) (q (q (w 0x1b24329804f12c6 0xd74369839704da 0x24fa46fc4dd09fe 0x13043d888150196) (w 0x130428e48fb8d2e 0x45442386da8a3b 0x14743d880cb1526 0x2c5228ec69711b6)) (q (w 0x2adc1b586db01e6 0x1c62423c697066e 0x80c17b88fd9786 0xaf433e86c90c66) (w 0x227e1ae86d3113e 0x8243a682990e35 0x2adc1b583690db6 0x1ca4423889f0666))))) (q (q (q (q (w 0x10e42b48c550842 0x15142b285410d2e 0x2bfc26084d50a86 0x12dc2f284128e9b) (w 0x254c3c687b90112 0x330c2b887c10292 0x29ba0a4c4d5072e 0x187c44fc8771492)) (q (w 0x139c364841307d6 0x6240d481cd039e 0x241416e80e50cfa 0x28c14f8a5314c2) (w 0x52423d84390e9a 0xae4376815b02e2 0x3142a185450a82 0x1354011839715fe))) (q (q (w 0x1b4c46584c10d2e 0x137427f809d06ba 0x147421040a38aca 0x151421c856918aa) (w 0x1cc20e6c0230a86 0xc741f680cf0526 0x73466183770f62 0x150c2a2800511b6)) (q (w 0x2bfc26084d51196 0x1a24558894e839b 0xfac537859111be 0x130401b80e509ce) (w 0x108423d80230d2e 0xc47d41cf8872 0x1d1446f868501c6 0x11ec21c8421039e)))) (q (q (q (w 0xd743698023072e 0x110c5158a6e8007 0x1f0c01b86b901ca 0x164453a8745063a) (w 0xc66181490f62 0x15142a081cd06b2 0x8c1cb8aff0a86 0x1b4c46584c109aa)) (q (w 0x137427f809d06ba 0x26844d940038aca 0x25ac3d985e50826 0xcd447e4037872e) (w 0x232c011884706d2 0x130426a84390e52 0x13c44f41cf95fe 0x1b241f5861f0ca6))) (q (q (w 0x6a407288f309ce 0xb7416f81890342 0x10e423d839709ba 0x73c01b8201053e) (w 0x10e42b48c550842 0x28c0a4830d08f6 0x15142a080030dda 0xe5c57f80c50a86)) (q (w 0x130434b84d50046 0x2741ae86d31196 0xe2b284dd09fe 0x32c4d08cbd09cd) (w 0x130401b87b30b22 0x137427f80230d2e 0x10842b4847b0aca 0xde2a285430872)))))))) (q (q (q (q (q (q (q (w 0x211c027caed11f9 0x315439480370147 0x150c2a284390ad2 0x130426a802315fe) (w 0x178434987ca806f 0xba401b814902f2 0x13541cb88cb018a 0x137427f809d0982)) (q (w 0x7fc00440378aca 0x1a1407188fb01b6 0x8c2a0869711be 0x73e162835d0da6) (w 0x1f0c022831d0cad 0xfac06d800909ce 0x164453a8a6f11f6 0x11ec21c8421039e))) (q (q (w 0x2bfc2a185450a82 0x130434b84d50046 0x232c1ac82c5013a 0x1594369803705de) (w 0x16a2004c35d0006 0x1ad430086731952 0x178418e86b9039f 0x2466181490f62)) (q (w 0x27427f8003006e 0x130426a839709ba 0xe1ae85650da6 0x314c37f859702d9) (w 0x110c3398c55055e 0x1fa418e86b90d6a 0xdb411683688013 0xc7435c4037809e)))) (q (q (q (w 0xe00180de8293 0x454372804109cd 0x13040a380cb1342 0x50405141ff8d2e) (w 0x108439481ff0f66 0x2bfc2a1854518aa 0x28e26084d50046 0x10e4661811d0f81)) (q (w 0x264a100c397074a 0xa7c5b883591226 0x3142a082010146 0x37c46584c109aa) (w 0x20aa100c09d0006 0x19cc157411d823a 0x37c10081cc85df 0xdde4b288fa839b))) (q (q (w 0x6a41bb84950841 0x1b1434486a105ba 0x13540118aff06b2 0x240e688cb0982) (w 0x15142a080050402 0x13540118aff0a86 0xc06f88cb0982 0x13545b980a28013)) (q (w 0x28e06f88cb0982 0x1ec20e6c2e90139 0x10e4210420192ca 0x8c57f8cc303fe) (w 0x7fe46584c109aa 0x2605181cd0011 0x8041ac800303e5 0x15142a181ff0a82))))) (q (q (q (q (w 0xe00480a301be 0x232c004c0d50f65 0x7fe58387c88147 0xdde42f83230ddd) (w 0x135422183230d71 0x106c0ff43ed8982 0x1f0c49083ab0f72 0x4f42da878d00ee)) (q (w 0x1ba439a80370cde 0xc8c36a86e10d6a 0x267c05a80f30f7e 0x14230846709ce) (w 0x1a5c26a802301be 0x28c1bb88cb0982 0xfb406f8bcb0006 0x175c60241ff81be))) (q (q (w 0xae41118bb886ef 0x1b2c5b8817104fa 0x107c3dc87c90bca 0xa7c3df87c112a6) (w 0x39446e43ed9866 0xc42f846109ce 0xa7c260869715fe 0x22a2209c1ff039a)) (q (w 0x2eb4365861f0c8e 0xc3415c817116e2 0x125444c86b90d42 0x104c1d284390886) (w 0xc2a0809d1866 0x130426a88cb018a 0x104e0ff81cd053e 0x4541b08365046d)))) (q (q (q (w 0x189402480410086 0x3b43bf871509ce 0x164c33d829d0e26 0x2bfc062841f016e) (w 0x130426a802315da 0x1a5c55486b50556 0x1dc2021c8cb0196 0x10c46e810101f6)) (q (w 0x130404e83ed02ee 0xaf434982b9058a 0x3140e686b5061a 0x143432f829f1196) (w 0xc2a084130832 0x2042021c0df03fe 0x1ffa11bc7bf01b6 0x1ec43398149063a))) (q (q (w 0x23fc17243ed8402 0x206c40a83590352 0x139c1ff88d101ca 0x217c230845d08ce) (w 0xc1d283ed01b6 0x37c46584d515fe 0x130434b8043013a 0x175c3e143ed83fe)) (q (w 0x119c0ad85b50b52 0x217c30082af08c2 0x19cc3378149063a 0xc10087b10f82) (w 0x37c26a839715fe 0x27402184c10d2e 0xfdc3e943ff87da 0x1174273810b01da)))))) (q (q (q (q (q (w 0xffc065885f08c2 0x13540118aff0006 0xfb446584c10d2e 0x104e3b48c8c87ff) (w 0x14761dd88e111f6 0x147427389a10825 0x110c0a487b11026 0x7fc00183ed07fe)) (q (w 0x1a5c26a802315fe 0x10c06f88cb0982 0x76440a43ed813a 0x258c40d80b70966) (w 0xb142a085910836 0x27457f84d503fe 0x106400182370982 0x36c32f8601082e))) (q (q (w 0x232c1f6850d0402 0x238a001c04301be 0x238447d88151456 0x204c26083bb09be) (w 0xdac11885bc816f 0x19ec129863f093a 0xa7421f861107ee 0x3b43bc88e30dc2)) (q (w 0x139c4d081090216 0x32c06d8003016e 0x143432f82011552 0x2741f68419082e) (w 0x2bb457f81ff058a 0x130434b84d50046 0xe02180df1196 0x165c021c2ef0d69)))) (q (q (q (w 0x37e1918916816f 0x2f62084c5890b39 0xd5410141d986b6 0x187c36341ff86b6) (w 0x7660ec89868403 0xa762b884930f19 0xdda001c5350005 0xdca177c69302f2)) (q (w 0x9f410143558dfe 0x17940f1835b84e2 0x1a4c0bc8c4686ef 0x734176881c87db) (w 0x11c24188f087ff 0x2bfc270856d0046 0x28bc46580b509aa 0x2012209c6970982))) (q (q (w 0xffe1ff880305d6 0x104e00185290825 0x1f43e4841f0e01 0x266c0628397026a) (w 0x23ac2938c73183a 0x1426087b10f6a 0x27ac260893d013a 0x23e0018413011e)) (q (w 0x66a209c003145d 0x20a440e8803029e 0x35452d87b48833 0x39420c88cb0e1e) (w 0x2741ff808f0826 0x7c43d843ff8a6a 0x1404e83ff13d6 0x2372002c08f0006))))) (q (q (q (q (w 0x39441481f1853e 0x47420f883287ff 0x31404e86cb03e2 0x130426a83971196) (w 0x47651780e507fe 0x155c15c8171130d 0x13c01b8229061a 0x31404e87b30906)) (q (w 0x8c27080470dc2 0x1a5c57f84c109aa 0x7c451788cb016a 0x23c1ff8005023a) (w 0x13e0018a2f01ca 0x13a08ec44b0819 0x19bc24a404f8a6a 0xf2454e85b711ce))) (q (q (w 0x205430f801907d2 0x6a4364880910c2 0x23641ac8189034e 0x138434482a70aae) (w 0x39407680e911ba 0x1ec44088803145e 0x1a5c260804f100e 0x13e04e808f0006)) (q (w 0x28e0e685350145 0x13c0518c6f0f61 0x22445d87c2809f 0x1d3c3c683c9096a) (w 0x3194221813d0f72 0x1b6c37086b9006e 0x3741cb83230232 0xeec04e84d709aa)))) (q (q (q (w 0x14d4260869709c2 0x28bc07980f11796 0x13c04789eb0f7e 0x2022001c003000a) (w 0x337c0014005854e 0xde2488bbc8007 0x80a027c0130f35 0xa7c613408f8686)) (q (w 0xcdc129836a813b 0x3a6118819c8147 0x23a078c1a905b9 0xe84630408f868e) (w 0x32c06c86e481e7 0x676106816c8233 0xe2001c2830005 0x1efa0e6c5a9044a))) (q (q (w 0xec420541f181aa 0x316c4b94283894e 0xffe2a08a4a868f 0x4c21a3c29f068d) (w 0xf9c20641318492 0x106631785ca8827 0x2e5a20dc9851399 0x10fe2d585a7006a)) (q (w 0x120e31181970b6d 0x192224ac6090e65 0x261a24ec64d08be 0xebc2d444c196ce) (w 0x19408944df8c26 0x4cc12486c88a1b 0x5ec1d985a88a3b 0x9448645698bc6))))))) (q (q (q (q (q (q (w 0x167611c81b68b27 0x1be2312c5d71841 0x1362317c5310a42 0x8c457046538b2a) (w 0x1ba663e86108cf7 0x2472376c1451655 0xc3427447018286 0x1cc625486668e27)) (q (w 0x1cce1e583c9178d 0x192a3a2c1991615 0x1bf4375474d8926 0xcd419b8b0a8dd7) (w 0xf1619a83c48ed3 0x28da3cdc01d0569 0x5144ae448f891e 0x1ffe539837e8f97))) (q (q (w 0x3382423c1451801 0x1c2e58c81c90e16 0x16aa079c38701e5 0x1732430c3b30302) (w 0x23dc0f3489f80aa 0x22ee31b85ca83cf 0x339211fc23f0c75 0x22da465cbdb052e)) (q (w 0x67427448b785d6 0x25d445d419d92f6 0x9dc4f348bb8406 0xf5631683d484ef) (w 0xa3246dc5d31741 0x2ae05880ab047a 0x16b211ec0630229 0x18dc500421d843a)))) (q (q (q (w 0x237e3108caa851b 0x1342157c15d055d 0x24dc18580c30a32 0x19c0e340c3854a) (w 0x146627e89f08617 0x272433c55910cd 0x177c26f409d85d2 0x238e34f890e89bf)) (q (w 0xf52430c69310c1 0xe2c49143d58bb2 0x1f8e34d87e28717 0x1e23e9c3870fa5) (w 0xe2465d40799796 0x3d634e80f491e3 0x66a1a3c2ed068d 0xbb41c1419b85da))) (q (q (w 0x1e36680068707 0x29ba241c69d0905 0x1a7c29948f3870e 0x17be34f85ee8a67) (w 0x125247dc38918f5 0xe2439944958be2 0x1cce2f988de8713 0x24fa3f0c1970fc1)) (q (w 0xe1c22248df8d36 0x23f634e8924888b 0x23c2473c38b11cd 0xbac00348f18082) (w 0x23fe1948c56800f 0x11123f0c69d0fc1 0x17c45014445954e 0x243e1cf84d8921b))))) (q (q (q (q (w 0x50c489c071022d 0x247634482e4922f 0x2486253849b001d 0x452159c1610565) (w 0x3d2491c06f0286 0x3543dc49258c3e 0x24de06a87ae9253 0xeda49dc0d50f85)) (q (w 0x1f4a1fdc3fb088e 0x252445d493d8872 0xa9445d435b86b6 0x241416e893f8d1a) (w 0x2414172495d8352 0x4fe09f878c92cb 0x80a4bac29105c9 0x8ec1014977835e))) (q (q (w 0x318c64a83688477 0x25ee18d8c2b0272 0xc3e187831f0e31 0xdb24c2c2950561) (w 0xc6618c82b5040e 0x8f24d9c43907e9 0x50c5fc423d81da 0x27ae2578c3a93cf)) (q (w 0x26a4f8c4c709c9 0x11bc009409b8992 0x18044fb49fd888e 0xa4c0c982d293ef) (w 0xa1c176837a9407 0x28be2a68be2944f 0xb8a525c0d310a1 0x29be0c98a6181de)))) (q (q (q (w 0x14cc30683330401 0x126c2bd4a7581de 0x29be34d8a6e9553 0x3bc53a854109c5) (w 0x2ac609d87c294eb 0x1df40508a9b0c4d 0x2b41108026956f 0x88609d88c2804f)) (q (w 0x1cba566c1b105b9 0x8d41a041f583ea 0xda412e83c48e5f 0x6bc4a64adb86da) (w 0x2b9e03589a0929b 0x234257fc06b1375 0x139a583c6210792 0x13264d086e50992))) (q (q (w 0x16b42d4858d0bd5 0x7241cb860102b6 0x98c0398a370c9a 0x17542d24a3787d2) (w 0x2c3e0c482d49613 0x2c662f987e31155 0x2cae2f885f31915 0x295c39382331095)) (q (w 0x2b6a3f1cb190fc6 0x7c1d6484b861e 0x29d258cc3f707e6 0x34c4bd4b2f8786) (w 0x1b5443186de92f7 0xa5c076816d0df6 0xc6415a822d052a 0xdb41b482b10222)))))) (q (q (q (q (q (w 0x45a076c31b01a6 0x34c07682958f36 0xd0c0ac40ed8636 0x1b455641e783ce) (w 0x318c3e6884a852f 0x1f6c62043438272 0x4e4076479b8786 0x218e03683f481db)) (q (w 0x217c3b086d9073a 0x131c2f984670a8e 0x267c5e5860d09c6 0x1f6c1e180ef0bde) (w 0x1f3433686e0873b 0x6a41748c228cdb 0x171c239863a8ec3 0x1a1c48e84fb048a))) (q (q (w 0x2df2122c6c50d8e 0x13f427945c7873e 0x2524101463b8aa2 0x1a9c35486f30b92) (w 0x18ac56786c30d0a 0x18ea379c34b0d9a 0x2ab64f9899f8d0e 0x2cd64968527110d)) (q (w 0x224c1eb8aad113a 0xc345774aad905e 0x1e9c367815106fe 0xd2c2468491113a) (w 0x1e9c55688788f4f 0x22c45538b2b0496 0x2bba3d3c82f1156 0x296c553c8450646)))) (q (q (q (w 0x22940b18b10955b 0x2a9c3d386f30ba6 0x1732553c82f1156 0x2caa577c3d70bba) (w 0x173a588c8b1091a 0x2ab235fcb790d7e 0x176c3794aad820a 0x3304455882f0f4e)) (q (w 0x17dc2f88aa70ffa 0x17dc55688168bef 0x2da22fbc893105e 0x41441747a78d1e) (w 0x62461a8a149157 0x1a542da85b70776 0x227441785f50be6 0x17dc4498b351156))) (q (q (w 0x24e1cf80928beb 0x13ca2fbc62d14cd 0x140c27c482f8d02 0x299e1308c849157) (w 0x1e62459c18b1165 0x110c3084aa78c02 0x117433a84e0955b 0x180c3244b2b8f06)) (q (w 0x172402c81b2966b 0x2ddc1fb4b638b96 0x3940894b67822a 0x2de60a68ab496e7) (w 0x28b25c5c05905c9 0x1c44374b918a9a 0x153c5544b978f3e 0x2e861cf8b329553))))) (q (q (q (q (w 0x28c61dd861f1461 0x25de2c689770ba1 0x1e764cb879d0fe5 0x153e27e854f139d) (w 0x273e279868b0ba1 0xf8a5d2c68b09e5 0x28725dec46b0026 0x172250ec3910726)) (q (w 0x292a5e3c63507ba 0x180c5bd4a4b8652 0x6c0884b7b8c16 0xf2c530401b822a) (w 0x1c521e5c69f0332 0xb7a5e4cbc315da 0x241408282e503a2 0x45c01e8ade85bf))) (q (q (w 0x285a56fc1250222 0xaba02cccdb00b2 0x7c1c542af864e 0x45c26d84d7007a) (w 0x1042dd4bd98222 0x2fa65a08115007e 0x2ffe4c58aed191d 0x45414c803f1615)) (q (w 0x2e6416882cd0036 0x13ca602c6991572 0xe4c2794c1d8d1e 0x149c3bd4c218722) (w 0x20ec001883c9847 0x28de2488a36984f 0x2bc435a86a30929 0x2a842714c2b8a5e)))) (q (q (q (w 0x3141a84aa18c1a 0xd4608a811701ca 0x56c3398aa70b51 0x2a9e18e82b50562) (w 0x258c40588550fd1 0xc043884c31901a 0xc061e6838b0e82 0x57c592820b0385)) (q (w 0xb4c14c8710879b 0xc0431387370efa 0xd9a180c0030d32 0x191458c4c33863a) (w 0xc3bd4b198c06 0x30f61308b34986b 0x31063c183bf07e5 0xa4c06780e10bf9))) (q (q (w 0x11d423c8c5e8bfb 0x33c41b44798266 0x6641e385bc906f 0x131426b4c478d3a) (w 0x11e62b0847898af 0x18c42b0c3e309f5 0x316e36286c70d0e 0x135a630c46b07c5)) (q (w 0x36c3e34c659312 0xe6430488b88f8f 0x16dc2c785b498e7 0x2e0e28f8b828b1f) (w 0x281263bc5271305 0x13cc6308c7b829e 0x3216224857e98fb 0x18ea645c0d518c9))))))))) (q (q (q (q (q (q (q (q (w 0x14d46324c8d87ae 0x324e23f838a991f 0x3256301839f1691 0x31f6367855118f9) (w 0x1eda214c4b50851 0xc841e24ca78272 0x2be43db4ca995b6 0xe4450a80e50ef6)) (q (w 0x32ae6538af98726 0x13ec2a0899b0ef5 0x2ebc65383930722 0x10c4212842b1956) (w 0x197c54b4cbb820a 0x308c2b685710c8a 0x9741b483110e36 0xe143b680a306d6))) (q (q (w 0x2ebc65d878b194e 0x10c4212842b1956 0xeac2888a968cbf 0x6c4e68571150a) (w 0x1a8438d873b0ef6 0x29ec36287671952 0xe143b68c230da6 0xd746558baf194e)) (q (w 0x18f421884250856 0x39419a83370666 0xe442b184fb0f6e 0x1ac232fc65f0726) (w 0x32ec3c54ca78c12 0x146c35a465f8cbe 0x32ae2988c729953 0x32ee06580d90dc1)))) (q (q (q (w 0x1dea65ec5270ad5 0x13ec072811101aa 0x4ec1c983910ac6 0x1094218842b1896) (w 0xdfc38988089897 0x76e36781db0336 0x18dc00b89730ffd 0x1dbc17885eb146e)) (q (w 0x1edc3bd863d03b6 0x1b1c09186a90cfa 0x1b3c0a78a79069e 0x18ec3b981050f16) (w 0x197c56b8c4b175e 0x13ec218842b084a 0x249c1c983910ac6 0x312c5d781230cfa))) (q (q (w 0x2b5c1c783950c7a 0x1094218842b0cbe 0x20241c1876e83b7 0x243c23d80db10aa) (w 0x166428d86750b02 0x180c1cf86cf126a 0xe7c5d9801702a2 0x2b5c31d87730ef6)) (q (w 0x1094218842b0cbe 0x1edc1c983910ac6 0x244176876e8707 0x31418688090572) (w 0x260c35c815b055a 0x180c3bd852715ee 0x13743db8383175e 0x10c4215865f15ae))))) (q (q (q (q (w 0x76e0ed8771084a 0x10ac0ed8c350ea9 0x2fd21c1c431084a 0xd6c2e4463b8a96) (w 0x176c34286a70d52 0xd6e3658be30c56 0x1c4e334867109cd 0xadc3b7c9b70b59)) (q (w 0x7dc1a68330926b 0x12ac20643318606 0x26de33889528957 0xa7c1738b4714b5) (w 0x26de4db86b094f3 0x17e62c485f91761 0x19b6073866d1095 0x1b4032869b0f35))) (q (q (w 0x17de1ee85f68f37 0x281a425c2611865 0x120c24a4b478ce6 0x33341528202892b) (w 0x11cc23b84f89763 0x2afe03a8abe88ef 0x26b244fc89f1709 0xca415a49ad80ca)) (q (w 0xc544594b8581a6 0xabc06480d71767 0xa4c16988f91256 0xf6c03f840c9257) (w 0xcac30586b880ff 0x304e1498c1297eb 0x15c42b6845d092d 0xeb621c83ac892f)))) (q (q (q (w 0x4f6191813d06d9 0x78260fc54b183d 0x2992619c2ed050e 0x81c15a4a658cf2) (w 0x1b2c59842098412 0x312e0a38548986b 0x330629380f90ae1 0x1e4a398c6170e61)) (q (w 0xf4c0074cc98112 0x11240cf40b98172 0x1b0a1e9c51308da 0xbc2e8446d93da) (w 0x144e1de82d2805f 0x30824f6c0751505 0x3f65c9810301fa 0x2a0e25084ad033d))) (q (q (w 0x333608380ff1011 0x12442c181510f25 0x2e1c4044cd388f6 0x33661e383f499af) (w 0x1ec43c9870f1801 0xdea66ec13502a2 0x22ca11fc6c3047e 0xeec07a4cdf8532)) (q (w 0x338e2b1891899c3 0x33960018563101d 0x2b8c22e870f17b1 0xc341bf81351336) (w 0x1ec440b85270d6a 0x113c10e85e899d3 0x16045e2837f0cce 0x33a44088cdd095a)))))) (q (q (q (q (q (w 0x18c40cf84370c2e 0x19f434286a10d4e 0x33943b18a2d0d8e 0x6e4001880f0696) (w 0x149c36e899a843b 0xc3409a8cdd1022 0x64c1a7837b0702 0x6e410e880305e2)) (q (w 0x339448c421d902a 0x2a2210ec21d0502 0x87610e862b19ca 0x1cfa254c4a91635) (w 0x303c1f145e98c26 0x41427d46dd8d76 0x1b403286da9513 0x303e001880c9637))) (q (q (w 0x1641f04cdd901e 0x99409e4ce599b6 0x126c28c819e99d3 0xc407853b19d7) (w 0x14e2676c449101a 0x112425dc4bb085a 0x1c24074453999da 0x131436c82d305a2)) (q (w 0x135c5a280650cf2 0x203438786990226 0xeec07281051006 0x146c40384f309ea) (w 0x3f400c87b10b62 0x67c23786c08e13 0x15d438486870996 0xf4c23d85390aee)))) (q (q (q (w 0x3374676880b0892 0x2a0c28a8be28a73 0x14e629c83d30aee 0x2f8a384ccc31009) (w 0x14e429d4ced8d9a 0xd3c09886c88a73 0x127c0cf85150a2e 0x1c2437681350f26)) (q (w 0xf4c28d847b0ae2 0x14e440d87b10892 0x16d447881168263 0x1ac44e686090e66) (w 0x136c3388675098a 0x2bc45fa813709ae 0x1e4c282880d0e1e 0x204424d84b5033e))) (q (q (w 0x146c403881b0262 0x14e440a86950892 0x320c40841318f62 0x4c425b84b30f26) (w 0x4c628d847b0f62 0x318402b80950259 0x67c28b85030d76 0xf4c0a28793094a)) (q (w 0x4d42b281310892 0x146c23d85390ae2 0xefc079412d8f62 0x136c1fb84c5078e) (w 0x1ec4387807109ae 0x2a0c3c98505101a 0x205c09688110972 0x14e440a851b08f6))))) (q (q (q (q (w 0x1f9a096c1311016 0x1a541dd85b50e1e 0x2bc45fa87330d76 0x201c282880d18e6) (w 0x202c096881b0a36 0x127e29c88150262 0x11bc252c8c51179 0x15dc24f819f177a)) (q (w 0x14e4098844907a6 0x4c409684490976 0xf4c2ba84ba87a7 0x33742248131025a) (w 0x11bc23584a4825b 0xc8c3878c648263 0x1ccc2da43d38a6a 0xee639b83b888df))) (q (q (w 0x9a24fca8f0b4d 0x9e139814b012e 0x2a22252c10509f1 0xeec2da44bb8ac6) (w 0x141625f867509e6 0xa2625b85e50511 0x5bc1d0802109b1 0x145e1cc89988a2b)) (q (w 0x15aa29cc5d30bed 0x175c628453b88fa 0x4b42bf45778b1a 0xe2c26a412d8b06) (w 0x1b3433345b581b2 0xa9c07f82e08bef 0x1544367812c8e13 0x22f632c8c98825b)))) (q (q (q (w 0x2fe24ccc20d0b3d 0x1a9c5c64a8f828a 0x2cee3668b3a971b 0x15f25decb1b0e9d) (w 0x2c2a226c44d08aa 0x1a542c48b1f17d2 0xc422983b69617 0x180c499890e8063)) (q (w 0x1a2416e4453873e 0x116c59549338d92 0xc0c10b823a963f 0x35c00e88f88477) (w 0x11c417249bb9376 0x176c0d488c10b9e 0x17442c685ec9657 0xeec0e381890b9e))) (q (q (w 0xfa442a83f50c86 0x31aa2f6c0750372 0x98460881c70c3e 0x1e763ce81128c87) (w 0x203c42ac0d30f79 0x1f8e2d887e297f3 0x1aaa628c3db1995 0x241406146ab899e)) (q (w 0x91e12382e498c3 0x3182635c1af1402 0xa7c2c682e50606 0x133434381f90d26) (w 0xb5c15e4c618182 0x5216bc29f0606 0x11441db861b07aa 0xb0c15b85ab0b4e))))))) (q (q (q (q (q (q (w 0x34349858d0186 0x304266868703f2 0xb5c630400d899e 0x284c34980bd001a) (w 0x7f4349858d053e 0xc8c41d400d83f2 0x2f8435380148183 0xb0405e843f0d22)) (q (w 0x16ac2d384510446 0x16340d7820302fa 0x30e0068693053e 0x2f417286bd0d21) (w 0x172c349829f0176 0xb0205ec58d0186 0x1a4c0be85a70446 0x30c14682028187))) (q (q (w 0xa7c2c6800d017a 0x80c2688a50801b 0x10fc30a842d0582 0x60443085a707c2) (w 0x186a05ec6930016 0x169c21f83b50186 0x60443080bd0b56 0x172450081b10722)) (q (w 0x1a4c14f858d0b96 0x31441db40bd801a 0x249c2d381811696 0x1a4426884270c36) (w 0x1a4c14f858d129e 0x7f605e862b001a 0xd421f8c51071d 0x16340be80c30b56)))) (q (q (q (w 0x30e0068693053e 0x21841f041fd83fa 0x31ac2e680570722 0x16340fe81af0c72) (w 0x2f605e800d053e 0x1e1a0fec6931739 0xf7c665428d8706 0x3c316861a856f)) (q (w 0xe3c5a583b50b4e 0x1e1a16bc6930b1a 0x16ac0c081db0c56 0x30c101895f05ae) (w 0xa7c2e685c9035e 0x2f415b800d0d26 0x106430d42d78b1a 0x3c4af8203035e))) (q (q (w 0x6042d585a7076a 0x1a4c14f80c30722 0xf742c682b7001a 0x2b42006c0bd05ae) (w 0x133434883dd0d4e 0x342e983df0722 0x2f6349858d053e 0x2f2061c6191209)) (q (w 0x5f42d640bd884e 0x540618357129e 0x1f244b08397017a 0x3fc26682e50d22) (w 0x1a4c14f858d0722 0xf741ef85c30776 0x174c43e85d71002 0x3a05ec00d0baa))))) (q (q (q (q (w 0x190430c86910996 0x16b459b8357120a 0xa7c2c68961072e 0xf742e183bb0d26) (w 0x1f242ea887d0302 0x342eb85d31002 0x28dc3c640bd817a 0x180435942d78f5e)) (q (w 0x44419187b48607 0xc0e06281350606 0x2ac3ce82d70f71 0xb0406280290606) (w 0x24d411286190896 0x6041da86a10b5a 0x3fc27783910d22 0xb7417282e701ca))) (q (q (w 0x1754349829f0b1a 0x342e185d30bae 0x30c055c0bd07be 0x6041da85ac8187) (w 0xb6461742258d26 0x76c38482d7853e 0x170c2c680c3044a 0x2ac05e83df001a)) (q (w 0x3c26586e68157 0x13343738014817b 0x2f41c840c3853e 0xa7c2c680ab0186) (w 0x2ae1ee83df0d26 0x2f614f82e71431 0x1c944d084c709cd 0x121423f87350e7a)))) (q (q (q (w 0x328c5a28025075a 0x30e34b826112c2 0x1eec06180bd1075 0x21fc42788870776) (w 0x17542c887f510de 0x2ac00685c30bae 0xa7c4c989048187 0xcc01a876e83b7)) (q (w 0x2ec05e83910302 0x10b442d869103b6 0xb744fd82e107c2 0x1754349829f0b1a) (w 0x2f6055800d0b86 0x20f443880751435 0x76e00187f70f7a 0x76c112c0d50f79))) (q (q (w 0x175c2ea81db8006 0x2f417380ab001a 0xc44b40bd8186 0x2f4181c88b0187) (w 0x2ae00685d30156 0x80c4bb81af048d 0x25da05ec0ab053e 0xcb44b98247948a)) (q (w 0xa7c1738b0d1326 0x313a1abc0ab0d26 0xcfa1c1c69302fa 0x1a4c047897302fa) (w 0xb9c5668a45067f 0x16340d885d1053e 0x291c19f43ad8156 0x91a19fc2e70586)))))) (q (q (q (q (q (w 0xcc1968973065e 0xeb419f80bb051a 0x1a4c14f82e706ae 0x2ee055800d0ba6) (w 0xd401982230b59 0xb0c14689ef0302 0xa7c2c68105147e 0x2ec00685d30d26)) (q (w 0xa340838a3e806b 0x174c14f80351486 0x14d45764035801a 0x6465c86fb0dbe) (w 0x27741468207049a 0xaac0c481b1038a 0x2cda0e2c0751162 0xa7c2c881c505ae))) (q (q (w 0x2ec4248003112e 0x175c40087c91116 0x342ea85d310fa 0x222c0018897006a) (w 0x140a01ac00d0ba6 0x13dc0e2c4fb0aa2 0xd4123c0ff099a 0x17544458003112e)) (q (w 0xd6055800d0ba6 0x2ec2ea810503b5 0x262a0edc00d0bae 0xb0418685350e2e) (w 0xb5e349829f0b1a 0x5f40e1818912c9 0x76c16b829f02b6 0x91a0edc03504c2)))) (q (q (q (w 0x91e055800d0baa 0x234c36185510da5 0x1aa417285c10362 0x175c14f80bd120a) (w 0xb5e05d800d0ba6 0xc3419fc937191d 0xb5a1abc00d0bae 0xa7c1ab82c102fa)) (q (w 0xc2eb87f70d26 0x76c3fb8105001a 0x76e00685d70006 0xb5e13089d50f75) (w 0x175c01a81db0fea 0x2b1c4ee41db801a 0xd5e130886f0f76 0xeb629a832318c9))) (q (q (w 0xa7c1ab83d5818a 0xd5c1d687f486af 0x342eb80350baa 0x1fda1abc1db018a) (w 0xf7e3fa8003020a 0x21bc3dd80750225 0xd5c07283df07aa 0x175c2ea81db018a)) (q (w 0x41441e41db801a 0xd5e05d883b0006 0x2f401d82f70e15 0x56c0c0817d051a) (w 0x342e985b1058a 0xf5629a8c8a817b 0xf7e05d883b061a 0xa7c12380bd0581))))) (q (q (q (q (w 0xc41e88450d26 0x20e41ef80751076 0x342eb87ed0baa 0x76c05d803506ae) (w 0x2f625f8a14806b 0x2d3c09d89e9107e 0x1fb40558035018a 0x20f42ea88390bae)) (q (w 0x2ec006883b0006 0x76c3da81db06ae 0x293c534400d8176 0x17342ea8500806b) (w 0x2ae0d8858d020e 0x140205dc3231549 0xd2c172868f038a 0xbd44858a14838b))) (q (q (w 0x2ac0e285010a06 0x17342ea88e1001a 0x2ae14681b10b1a 0x6c643f89cb101d) (w 0x716445870f13d1 0x1be209ec25f0279 0xda435c822d087a 0x76e5e18aed06da)) (q (w 0x1a7c020803f1369 0x1a1435488ba848f 0xeec1f5802e86af 0x166c33a858709ce) (w 0xd6c3f6402f8b3e 0x23421adc83f1092 0xf7e34a8a55184a 0x3a616880e905a5)))) (q (q (q (w 0x1b5465d84c5121d 0x19403686fb0e06 0x20542c6864287c3 0x304461883bb0b66) (w 0x1d40dc83e907ee 0x2052213c26113ba 0x18f430f85ed0b66 0x31fc6508802887b)) (q (w 0x1c540c68cba8897 0x130c2908aed09ae 0x1bec38186ff0e4a 0x201c40b820f18b2) (w 0x1bec3b58628831b 0x4e455244cf82de 0x192411984cf041a 0x98465189dd031a))) (q (q (w 0xfd41d0839915aa 0x63603a83f708fe 0x187c2a883591265 0x200c2d486010c92) (w 0x6342d88c7f0bd6 0x25e440983971022 0x18f41f48ad507ea 0x62403a81b919ba)) (q (w 0x984651815b13ba 0x19341f5843c831b 0x18fc213443d8c92 0x46426184d8884f) (w 0x133e3a087490e4e 0x133c1e885510895 0x2044242847f07d6 0x10f42138b9b0c96)))))))) (q (q (q (q (q (q (q (w 0x6240c683bb0092 0xd7413082f513ba 0x33740018807102e 0x6363d880750372) (w 0x2852213c5b509b5 0x12fc408811301ca 0xeec3d88cdd09b2 0xfbe24683eb07de)) (q (w 0xdcc06580d90db5 0x12141f5842707de 0xf1c3d88807102e 0x2fbc3644373877e) (w 0x26a1f7c6a10cde 0x1a9c5c8409b8d3e 0x112e27e8aa8887b 0x10a2267c4cb0c75))) (q (q (w 0x177c2544429829a 0x4c62af81308953 0x27aa268c69b160d 0x129c67544a38946) (w 0x13be34e8a0289cf 0x30e2290c69b163d 0x1a6c530459f8d3a 0x16d619b8b988b67)) (q (w 0x14121dcc69d0771 0x1d43cd45058cd6 0x17364968bc88b83 0x17f21f2cc7d07c9) (w 0x24b40ed45eb9796 0x17b60dc8a3683b7 0x5222fec4b31869 0xc741cb84d3039e)))) (q (q (q (w 0x134e1d785e8839f 0x19842e5823916c5 0x1b2c3538a2e8bd3 0x56648281588c53) (w 0x172a316cacf1869 0x8e6342894f0472 0x18e636585570ec5 0x1ad231dc00f0519)) (q (w 0x3f2320c6a30a0e 0x13f463d85531242 0x3ac08c46438a32 0x12f234fc117022a) (w 0x1b403286e50232 0x81c2cd44bd8d3e 0x4407f85608d3f 0xb9c04782dc8023))) (q (q (w 0x158658b81c2811f 0x16aa35ec329119d 0xb42373c5d50766 0x239217dc2fb05f2) (w 0x17a2385c58d0baa 0x17240c0817907f6 0x174c39f88db0b1a 0x36408943fb8d26)) (q (w 0x321450245e980d6 0x11242c145538aa6 0x2c6c66c47178afe 0x1314620874f0716) (w 0x253a39ac66b0986 0x113c5c4473d8c6e 0x64c45f473f8812 0x4ec5e9476b8d2a))))) (q (q (q (q (w 0x55604381548edf 0x12aa3c3c17b03d1 0x284414744ab875e 0xe041be821708da) (w 0x1574362428f8696 0x1154056446d8d4e 0x91e01e8246815b 0x227a3cdc6cd1661)) (q (w 0x132c2ad84fb1512 0xebc08e85a48997 0xb6e34082da823b 0x135c26184c501e5) (w 0xa7c170455b89b6 0x14c433a895285c3 0x3545ec479d976a 0x79a401c13b1003))) (q (q (w 0x2b9c08b41e78352 0x2a5c296485b8222 0x21ec2a285430842 0x1fa410e880c8a5b) (w 0x1e1243dc6d10bca 0xffc32541ad835a 0x26cc1fb43ff8ad6 0x1df43bf87271636)) (q (w 0xe5c4b0489f8c4e 0x22fe3928a7c9177 0x260a467c14715c5 0x14d457d48d38592) (w 0x236e3d8880d0c06 0x1c6437c873b0751 0x2e0c54b43a98872 0x4ec2b848e58c06)))) (q (q (q (w 0x22fc3528c0a9217 0x249e3018b830df2 0x2e8a499c62f084d 0x19f43604935948a) (w 0x259665d871892bf 0x326a4bbc08716fd 0x26863bc84210c22 0xb924d9c173186d)) (q (w 0x2d7c65c48c19182 0x139c27b8cd6936b 0x6a446c44e789fa 0x22c0168c3e9397) (w 0x189413d821b0802 0x15c4ae817503c2 0x22e0d488e10bae 0x100613c89e71009))) (q (q (w 0xfe4312c9631019 0x22c405881b0922 0x10040f085db1396 0x17404187b10f26) (w 0x202c4e580e50352 0x9ec42e87928803 0x21b40ef881b0496 0x272c04588130352)) (q (w 0x217607d880884f7 0x202c13d804b0802 0x12c42e427b9396 0x1a5c301802e8803) (w 0x41c32f402f901e 0x258e072802f0e12 0xa9c4048107005d 0x206c4b188051472)))))) (q (q (q (q (q (w 0x56c0b9840110da 0x204c07281a904f6 0xbe4e5808b1016 0x278431b84710d91) (w 0x1a2434682a50406 0x6a4017890501e2 0x26cc42e402f9396 0xbc2ee85e712ba)) (q (w 0xbe0d489cb0116 0x30ba045c3d70d7d 0x3c60d482a701f6 0x1774628868d185d) (w 0x41c66e427b8352 0x24cc406427b84f6 0x17c11a848b08be 0x331c324864d072e))) (q (q (w 0x31401c836b022a 0x50c40388170222 0xccc30f88c08073 0xe4072836b0c92) (w 0x50c2b488130c06 0x92c10c821b1036 0x31340f183770f26 0x9ec4048173010e)) (q (w 0x6a40fc820501e2 0x1ec417588050bba 0x138c4074039805e 0xeec1eb854100bf) (w 0x3c631b894d175a 0x150427883bb00bd 0x3941ab8bad1206 0x6a42ee893f05ca)))) (q (q (q (w 0xea202fc039120a 0x1664240825d04a6 0x180c40886490c8e 0xf5c2c3881309ce) (w 0x206c66e8aef02ae 0xbdc02f861f0c56 0x201c40b80f10406 0xbc175880507d2)) (q (w 0x24fc17280e506ae 0xe448281a90bba 0x2032078c0190016 0x18ac02f41578e96) (w 0x23841dd815683f3 0x177449f82e501ca 0x55e01c89050352 0x92c1328cc903c5))) (q (q (w 0x180c0788649030e 0x17c30f81571026 0xbac40285dd0352 0x7e440d8039005e) (w 0x3fc078865e80bf 0x206c02f880f020e 0x241449f82e503f2 0x20140d485dd0072)) (q (w 0x2cda01cc02f05d6 0x17e0d48905127e 0xdac11a82f90681 0x9940a180370e02) (w 0x17c1028c4d0f26 0xb143d881a9102e 0x202c01782eb100a 0x8441a0405f8072))))) (q (q (q (q (w 0x29c1b5823505f2 0x9940a180370e02 0x1b22053c49100e2 0x3c61ac8563123a) (w 0x3c434785bf09f5 0x17c0d48563185e 0xf4202fc1051036 0xfd41fc874908b6)) (q (w 0x27a078c10b0232 0x243c03683e10cea 0x14617406d822e 0x1e4c02f8ccd00b6) (w 0x6a440b881b014e 0xbac40282c50f62 0x1601c880b005e 0x18942cc896707e5))) (q (q (w 0x204c405890504fa 0x2cac364405b8b0e 0x176c34283bb00b6 0x14071862b03de) (w 0xb92002c0390352 0x16e6668809054e 0x20c0f1893f05bd 0x175c02d817b189a)) (q (w 0x201401b87930aee 0x2c9c30f802f05d6 0x6a40028591193e 0xd6401c880b0b62) (w 0x174c379400599ba 0xe6367843c805f 0x20444028c4b0f61 0x1e942ec85510de6)))) (q (q (q (w 0x67a02dc80d000a 0x1e4c04284ab0996 0x16345f087b10dda 0x204c2ea84e71022) (w 0xf5c005800511b6 0x139c40885271016 0x206c46d88130baa 0x2c40583d700b6)) (q (w 0x13b4669405b901a 0x20442a886cf048a 0x1ec41dd8979168a 0x16c40d818d100a) (w 0x143f48cdd101a 0x20e082824480bf 0x63440285510d9e 0x3374406805b1036))) (q (q (w 0x1292042c0050fd2 0x17c04285030ac6 0x16e66e805b07d2 0x2c0a02fca1f09f5) (w 0x1b2c042c8110a4e 0x1b24350880d0d8e 0x16c59d88050c56 0x29e366821c80b7)) (q (w 0x16e66e856300b5 0x1b2436586a10109 0x29c40285630d8e 0x337400287e90c56) (w 0x38e2b286d2810b 0x204427e818d1015 0x33345c9824501c6 0x143f48cdd00b6))))))) (q (q (w 0x158c042881b100a 0x1334055400599ba 0x1b3c28183d709f6 0x142b18b93048a) (w 0x21440d88db1026 0x203466e805b199a 0xc4113400586b2 0xc8c0ed857080b7)) (w 0x858a5e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,127005875404852),(3,1085473625350676640),(4,100061262823445),(6,127008962437301),(7,119860593524869),(8,569519521387309359252769267859),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,17593863946245),(19,7674764375102714142865),(23,1085494519158808759),(24,13423386765),(25,9002857885867424759941),(26,1080969473349263401),(27,508967235931873297),(28,123709756547255),(33,50581561843748),(39,981897982156013608),(41,1035941177416278159),(44,132506655170695),(45,71334002942205097625886884),(47,619039843300095640392799936662),(54,16783227632360673197199995386305126420),(60,21761550277852453192908804),(61,178283314408939000453610389508),(62,1085473625417883808),(63,70126220870269782511984775),(65,9445813951710079991991),(66,3579073717151499558944),(69,70126220901794979568205974),(70,9445818460806728720560),(71,7121267470701444825254),(72,8412530502476195242009),(73,58830650777673),(76,113260906021007),(77,51682885427219),(78,1040432131384615062),(79,88255311515560969450618884),(80,495452590638030889),(81,508942495712141344),(83,8892199937217837563945),(84,1085494519158989001),(86,66800826302577616448790670),(91,4021845122213212553269),(92,981902929958609095),(93,62126769381408),(94,1013428126947131475),(95,1031430430090764457),(96,12885590077),(97,131955757547605),(111,62129185718337),(116,727944410174865749708068012038),(118,3689740663647176556569),(120,16949401443955463506957058542818992134),(121,262470492295739760873408970758),(122,495452588557656105),(123,688330328327469298499432153106),(124,5704917069),(126,1040453574210543748),(132,56631627382820),(142,604184865318429934631098302600),(144,13745237663752),(145,16779059393),(146,454914145603756037),(150,68010047315142768441163828),(152,1153040266292764879),(158,4362412049),(159,79171347030040),(164,59379802447925),(169,436884902009765913),(170,70125113957525223443341445),(172,842274297670369446),(178,454917444138770437),(181,10773132750418941878276),(182,10773348923201055662084),(183,10773348927599370608644),(199,619041958920279965994392551591),(205,1013416031178530976),(206,722987209224346665920328048644),(207,981897982156111924),(214,13540410107939457957927),(216,117659824472114),(226,131953475846226),(229,34088551882790),(230,594281345004011761899538546821),(231,70126146529278156947759125),(233,6510092336),(234,53332488609824),(235,463906499438460975),(236,1153043561941565590),(243,70126220802706441380372616),(248,123151745458197),(249,140752388079739),(250,1436706559140151340),(253,53330676531248),(254,8892375604550803300525),(255,1564844),(256,140752388079727),(257,12483674284),(260,29140346839060),(270,77380144655273485018759209),(272,436896996301938708),(274,117653516230677),(283,1008905279020638229),(284,9261337509272361509036),(285,12819341489),(286,391835709717291015),(287,5192915901098505925667241630073016),(290,77380107892408975294390422),(291,47832446869511),(292,131957436235919),(295,101167352135846),(299,1013430876397641888),(301,292766964148019217),(310,9224412491528900444350),(315,8892267488468502978696),(321,68010047270111171421732997),(324,9445818464104860688529),(326,131951194325124),(327,633897842784563553898746609808),(330,2213847997219260760069),(331,454903699236659205),(334,5313171253318731956248),(343,29140413947945),(345,238718270792957957),(347,8560329705974398378119),(348,846777897163456660),(353,855785096552554646),(356,59379802185749),(358,34088551759894),(362,105007051751446),(363,62128044646441),(365,950360688592978068),(368,828762948898177174),(369,35666521727382599151853590),(375,1040457421158785193),(381,531458295094239254),(382,2150170653798360943369593620054020),(383,9003096601389706879145),(384,686641072052567967518955442850182695172742986536658976772),(385,16107880560),(387,999917328870719511),(388,32040039506532928642973762),(389,328789163828887559),(391,1819512527936528430),(395,141300197097568),(396,292763115857379348),(408,12819341487),(413,174826644299830),(415,92364681478184),(416,3910993502292410744876),(417,2292174748450641606618551584735238),(418,12953575596),(419,869298644213735593),(424,73751264222569744530874376),(426,10810269459887294103618),(429,69823657301866269429465128),(441,445692570097553141925484748852),(449,8449626711987857039533),(450,80273342496835),(452,262474421489161483201370275844),(453,32039670540121858879045636),(454,8892344059559316725920),(455,108311694327940),(456,109411205955716),(457,116008275722372),(458,124804368744580),(461,508962288800735305),(462,3800461672582050406425),(467,828762948294221974),(469,11953940561512800755716),(470,5704785940),(475,112163609419908),(476,463924641380319239),(478,7248511027),(482,14905446628856175190060),(485,463918594066161671),(486,463926289976598566),(487,12027736546106405347334),(488,12027736550504854511622),(489,12080291905),(490,5704744985),(492,463924642386993193),(495,13503521121745284743238),(496,88557542911920581306949641),(497,1035941177416278150),(498,569520428118567555073467490438),(499,1035945575865442438),(502,1031427681043259561),(503,8191210120284126109766),(509,72846562344937014544482485),(511,75564873997622423430234160),(513,53332488618049),(521,4706088545150464936051577227116678),(522,6789217052028778020901),(524,8892375605650314879142),(525,508966138299514948),(526,9445818460806795624557),(527,6789217052029113639004),(528,15053020595190753755202),(530,112709740839044),(531,262471096758649569837196713990),(532,1013430876867469457),(533,113809252466820),(535,2150098843603716468584700197396484),(536,120406322233476),(537,4362584112),(538,8892330548760299356184),(542,1153045214363394231),(543,73753035317191153793925269),(546,123314603001751481291939888),(549,9445746396616157946057),(550,8302034751047588905101),(553,508962288934920212),(555,132504104698001),(564,52232104517700),(566,17181663422),(567,19608405105157991860214200549266374700),(571,1076479072627450006),(572,968387732090126486),(577,508963389318815791),(580,53331481591825),(583,436889300593090577),(586,2292182187274658793087967571689527),(587,831929559901807477600748306448),(588,152464114598858756501397245106032220438536),(590,62129655373872),(591,604186074354943536044001591337),(593,1013429776952729684),(596,9445818459157327061168),(605,118211594469559),(606,123615801330887424110493721),(608,140753663410348),(612,1012670618657168453513076850692),(615,1013430327178879111),(616,508963389520404559),(617,9003096602489420095689),(623,1085493418036633764),(625,51682885550102),(628,382838957366747161),(629,53332622876697),(631,463901001746030614),(635,972895730301067411),(642,8191327264451435749459),(644,160631556221815460604252907339026142478340),(645,52232909922324),(646,328776518169952263),(647,6778691661),(648,50583642480708),(649,4353918040736436371478),(650,722987209224468274106188791845),(651,436895898602676297),(652,1040455223679312073),(654,75566719199019676841803926),(656,56630687965263),(658,106115691421877),(662,123314603042287726832926752),(665,391851654649405465),(668,1085494519158989007),(669,436900847076106313),(671,436900845800595473),(676,122602056753184),(679,9445746393866841956512),(681,9445746394417134674080),(685,32039928803546089866297350),(688,35665341045685491348062244),(709,869296445055221784),(711,807172572984494191654445105224),(713,3136216737647807332357),(718,1035927981732978822),(719,495452587550883862),(720,7248453692),(721,140753461043263),(724,1062977070777794724),(727,1085495068847775951),(729,3800421130838347137049),(730,292764215503224854),(732,1085489568940482741),(736,255045269985431162929767718921),(738,9445818439364641202336),(739,508962289740324937),(742,1783476034336047136),(756,382828509992763397),(757,2393537284609615506236186422321158),(758,73753330465034202215948305),(759,56630687752199),(762,7181353014),(763,8892393620597372362928),(764,4353895527686773006368),(765,35665710034617308832768041),(766,8892375605650247983280),(767,67076719550524),(770,508962289807368260),(774,495452589698629654),(776,13429734148748914294828),(781,131957301805228),(782,130307430383788),(787,1648379043718479918),(788,132506655138011),(790,8892375605650248040641),(791,262471398990104467996261335084),(796,132506252140716),(797,8855419053362740609158),(800,6376087612),(801,9445773420962701189313),(807,596759340850327303037004316812),(809,3726688205987186515988),(811,8191210109287264649254),(812,55531914371117),(822,153825243599987664419592826916152837070854),(829,3910998008641286930471),(847,486444291670286381),(853,9003029041895120978067),(854,4353895526039653310496),(859,131948912222229),(861,120411020517574),(862,3557179417),(874,1751936540138848260),(875,53332018872340),(876,1769950938648330244),(877,1787965337157812228),(878,69521425968616984666554568),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,73752998423703006441930885),(884,277331515939669825596911108140),(885,2400521),(886,508960090381033489),(887,6107603004),(888,14905446628855839596585),(889,1085495069048840375),(891,125351037149205),(892,262470492037476332793191841836),(894,3219749),(895,3252517),(896,508942496047505425),(898,3350821),(899,3186983),(900,968375087236694163),(901,1040457422434017446),(903,12080291861),(904,1769972931565568044),(905,67625804152854),(906,1783483730447679532),(907,9445746397715736666272),(908,1819512527466643500),(909,1842030525603495980),(914,14352044320389790793794),(915,14499618272979467206722),(916,14942340130748496445506),(917,3187007),(919,4095654600562530762796),(920,77380144830927622167199917),(921,279808000370424893023302664236),(922,144296839372810255352891677163454158020612),(923,531481387455406087),(924,3252549),(925,3318085),(926,138004750196908),(927,70126110248360382553465030),(929,3252551),(930,17614360195764928077432756408097587204),(931,3318087),(934,508967237542346769),(935,14610298737421724516418),(936,6778396717),(937,34156176199688195116933124),(938,981902380337037398),(939,100062068449334),(940,8892371097102147199126),(941,3318097),(942,8265141262350749859990),(943,130857119236286),(944,1040435979809628329),(945,1153054010657661100),(946,3318111),(947,62126769414176),(948,2150098845719631841347876782391300),(949,463909248217456662),(950,80273342496875),(951,53329870921750),(952,1026900988382969956),(953,900800198816596040),(955,277331515718200808123054522372),(957,80273342496852),(960,864771401797632064),(961,531481387455881295),(963,70126146975193350909526149),(964,963850593599782998),(965,819735405523927094),(967,423386197419933721),(972,67077457584181),(973,8892375605649107067056),(974,55531042086985),(979,118211661463735),(980,6510329881),(982,1085494517548261569),(987,80273342496792),(995,3726625148993387438105),(997,436871705521209361),(998,1823994134646661126),(999,968379483134885942),(1000,1153056210285240527),(1001,30225949719762040749342724),(1002,1035908187637710950),(1003,132506252443793),(1004,531472589483352083),(1005,463918595274121235),(1006,531458295094239270),(1007,4353927053983474966566),(1008,56628540219439),(1009,2271884921785777626877429379833922),(1010,391843405828882440),(1011,54432000286740),(1016,1008886589873487968),(1023,77378373754336014845083793),(1024,32039928803546090067722265),(1025,32040113302515872980107289),(1036,454914145604149284),(1039,1076486768202145926),(1040,2150098844208105591415719610859524),(1047,1103503968993730758),(1048,5704704053),(1051,14647097636781151133702),(1059,436871705521192977),(1061,508942496181952553),(1062,1130509071935774868),(1064,32989040254996),(1066,117653515968533),(1068,828762948696899734),(1069,123615875086324776118198292),(1071,32040076422541273222185026),(1072,8560320698774204096645),(1073,328801260268625925),(1074,140753663410351),(1075,120410953269398),(1076,160630891364396463137371789459258297491460),(1085,72846377827940186457538612),(1092,62128782958640),(1098,310774765319159813),(1103,152464945569180218110223820248575415361554),(1107,8187977793),(1109,8265141262350078754966),(1110,855784546662424726),(1113,2150098843603716459575852614696964),(1114,463922444504809545),(1115,9445602263833748308137),(1116,59379802611780),(1117,887249263464357913),(1118,17614319710174790093428444218620420100),(1119,2150158272584468679683760567369732),(1121,391843406298685460),(1122,140753462083795),(1123,423386197889835033),(1124,531458844581601302),(1125,2028451434957481429006789376000004),(1126,1013428127551529110),(1127,436895898468360217),(1128,531485236082286662),(1129,59379802611745),(1130,123709823844545),(1131,1153054011261960364),(1132,101167352037526),(1134,101167352135830),(1135,1012666085185398941849200246788),(1137,47832447107091),(1138,123314603042289926527393858),(1139,17614299395583884019244364937715302404),(1140,1013428677844287638),(1141,833265441161150488),(1142,118779396995075568186834948),(1143,1013428127148458119),(1144,3689691127350883926025),(1145,262473514794756239832910438404),(1146,25994340200031293565616132),(1147,106115355779241),(1148,30240126828564),(1149,262474119257666047147497807878),(1150,144296838723723621971026709771024144056324),(1151,696373),(1152,508942496182009897),(1153,8781695141206178586793),(1154,12819292332),(1155,125351909761048),(1156,1013428677844189334),(1157,53332488618009),(1158,2292182181833754658491396832526342),(1160,67075914219597),(1161,328780366661976081),(1162,454896551270359060),(1163,328798508603834385),(1164,132506050896044),(1165,7121289990348647751840),(1166,1130507972356915350),(1167,3557179428),(1168,1013429776953188485),(1169,292756517445353489),(1170,1076416940488450089),(1171,1260136400224025719063012036413802628241522692),(1172,109956867620885),(1173,2393586796468531014846866354544662),(1174,876636),(1175,508966138299252772),(1176,531458844581601318),(1178,72241804080033096134967464),(1179,92364681314325),(1180,454892702644117542),(1181,126450682994709),(1182,30226134187202777844858884),(1184,8412616123095850721344),(1185,14315123789751604518916),(1186,1080989267109191734),(1187,508960090381426720),(1188,633898146676441616215547707565),(1189,9445818464106941382829),(1191,16845750444),(1192,67077793128493),(1193,454914145604223049),(1194,15905800284),(1195,414377898519330836),(1196,1080989268317151304),(1197,554007629043908630),(1199,140753931976926),(1200,328801260268757017),(1202,2150145887743171632728846970822662),(1204,83015275585556),(1205,8412616117598292582454),(1206,67076383940677),(1207,81919790981188),(1208,9002857885867559002276),(1209,106115557138606),(1210,855784545655636019),(1211,70125667467949770584432773),(1212,4169401049959085973529),(1213,824249995636416537),(1214,50581897388052),(1215,436895897461628953),(1216,14362787959),(1217,59379802611732),(1218,32989308690452),(1219,140752387948716),(1220,6174695484),(1221,50583239688252),(1222,463918595744276548),(1223,454910296977907782),(1224,382843355278901268),(1225,9002839869819446468756),(1226,382835108740366361),(1227,756683907134595081),(1228,486444289657118765),(1229,53332622876704),(1230,62128917159968),(1231,1130527215958171846),(1232,8275500448898905409603325349347372),(1233,4827785482278566801817606686490711),(1234,15973703870),(1235,122606351818844),(1236,7895855029175781105673),(1237,108308070047826),(1238,328793011515498503),(1239,4949482415780776796520441406890021),(1240,531454996156563478),(1242,2028404384167901171741917249060868),(1243,486444291267928137),(1244,137454927200439),(1245,247727118711201797),(1246,3726625148993857298457),(1247,6174507059),(1248,50581561843732),(1249,855785096552300595),(1250,3726571094801937383449),(1251,15973728443),(1252,14905203422929881440260),(1254,67077793423452),(1255,71939609662750368669941926),(1256,9445746397715198877729),(1257,69521425837986203972141206),(1258,4362469401),(1259,8187977788),(1260,8187977781),(1261,9445818464106941358256),(1263,531485236082139206),(1265,77378373754333815486283921),(1266,9445602263833815285905),(1267,328798508603850769),(1268,5704925204),(1270,436895897998401561),(1272,531476439183843350),(1273,1126023616330735799),(1274,140754267414711),(1275,9003042556540749717573),(1276,68916151280401209981665300),(1278,1076480171736342663),(1279,531481386449158182),(1281,4353895502397200211990),(1283,67077793423420),(1284,1071983720074371111),(1285,4362584089),(1286,508946894630821896),(1287,508946894631018513),(1290,1013428127752831126),(1291,132506655170726),(1292,869295895434641574),(1294,8302007728896109232260),(1296,846777897162416149),(1297,8301904132363334844576),(1298,105014636109975),(1299,77380144655278989490167977),(1300,69520355926838176094994600),(1301,463918595878494230),(1302,1153058958460068023),(1304,594281647124804217713315405895),(1305,636364051456599911014700556424),(1306,1022418282630906004),(1309,508966136420106257),(1310,1153056210754740407),(1312,9261364533069014925476),(1316,531485236082286630),(1317,3691421721),(1318,137453852549183),(1321,828762948898226326),(1322,56631627399206),(1323,463926292795432998),(1324,1080943078694789144),(1325,106115154485398),(1326,132507124637873),(1327,1080943081043664937),(1329,138004749754540),(1330,5704687667),(1331,508960088569380905),(1333,1153054010657718444),(1334,1153043558652370966),(1335,3800421130838347161625),(1336,6789217026189180969033),(1337,106115355779217),(1338,9445196884334363467801),(1339,508929300297359377),(1340,106115154485383),(1341,4169401060404647960601),(1343,59380406648868),(1344,454914145604149273),(1345,8892344073304956895284),(1346,508960089911697440),(1347,56826302738913760392159300),(1348,999917328870719671),(1349,2150190453584585897409895756611588),(1350,131399223705648),(1351,436889297707253777),(1352,132504104681649),(1353,14647012062339038109700),(1354,4353927053985890885673),(1355,123314603042287727034376258),(1356,22542136057861),(1357,463926292258414633),(1358,60480052568102),(1359,19042611016973841802141704),(1360,9445858922276820926486),(1361,1085491218207965360),(1362,508942496047636512),(1363,8560320682272401825812),(1365,50583239802905),(1366,13429734148748914237484),(1367,490942942623146004),(1368,126450683093025),(1369,1085495069048881318),(1370,77379554490089514397335697),(1371,118478862856832460708495401),(1372,531458844581371923),(1373,968380035106267314),(1374,118210453495989),(1375,3800358072196287201305),(1376,88520819679252),(1377,53332421550148),(1378,508963389520388169),(1380,8191322747111268819079),(1381,8188166241),(1383,132506654875825),(1385,53332622811168),(1386,454910296508121096),(1387,981897982156210240),(1388,4169419068205819101221),(1389,122105677222655503660146720),(1390,869299193969549462),(1391,262473817100029646079260827668),(1392,3910998008641286946860),(1393,53332018855968),(1394,277330607695589446404865884176),(1396,328785314934104086),(1397,62129185767492),(1398,6174548027),(1400,753723),(1401,1071983720276877513),(1402,7121289990349184696480),(1403,508962289740324900),(1404,8302003187362525380640),(1406,1085498367181308087),(1407,238713322386694149),(1408,6174416941),(1409,8188035137),(1410,25390246441303524251942918),(1412,73753182900152593737654468),(1413,144296839433610434885571216589253932892164),(1415,105014568083478),(1416,131948576776265),(1417,999917878961684551),(1418,30239858483222),(1420,802219301633099083632540696625),(1421,14647043593583743614985),(1422,508960090515644448),(1424,7896107245602079424593),(1425,382828510462550021),(1426,59380540940324),(1428,4353895526039519092809),(1430,860252403705200678),(1431,9445196884334564794393),(1433,59380540940356),(1434,62129789771824),(1436,2324537473809313357832),(1437,1085494518689046718),(1438,8781695141208057897161),(1439,1085494518957662409),(1440,56631627014151),(1441,72846340826363998915141768),(1442,360328107062009881),(1443,62129185456179),(1444,59380406452284),(1446,454914694219014180),(1447,328785314934104084),(1448,4353927053985891082313),(1449,247720521641435143),(1450,4362469408),(1451,22542538678277),(1452,140750239948895),(1453,6107603012),(1454,4353940564784773193801),(1456,968379485417439383),(1458,9445804950009457393862),(1459,549710364953505967435875033096),(1460,118209849516210),(1461,110620881945344067928195118),(1462,62129185620016),(1463,184661330094096391),(1464,9445732866023918813356),(1465,83014805782536),(1466,999917328870326343),(1467,999917328869679127),(1468,9445746397716005175441),(1469,2292182176090692842454464659079174),(1470,508962289740324932),(1472,16845209692),(1473,7248552027),(1474,3557064729),(1475,8560262142083443769477),(1477,7342659925882862485639),(1478,9445813956108596502734),(1479,7969916788280344584325),(1482,118209849516213),(1483,900799095948648457),(1487,1130525566690705558),(1488,486445391383535689),(1490,1022439175701061830),(1491,10810269458237556883522),(1492,5704925209),(1493,17614096554156082120610028742137651204),(1495,1008926177124515936),(1496,7121271975400315388054),(1497,17613609734229285804612571495567343620),(1498,55531914502217),(1499,1035925232349929606),(1500,77380144848956865694474416),(1501,55531042054169),(1502,2150158270771006149771421596925961),(1503,454914145604149268),(1504,508960089374793760),(1505,50581897322528),(1506,77380144799411771564171424),(1507,1044962122311327951),(1509,67),(1510,53327991848980),(1511,53332018405398),(1512,6510256195),(1513,29139205824534),(1514,53332018757657),(1515,1153054010657718447),(1516,262471096758649569834780794900),(1517,5704802357),(1518,77380144799411771899830473),(1519,3910998008641085620268),(1520,1044962122311262409),(1521,1153058959735447774),(1522,1153052361591742654),(1523,1153054010859184318),(1524,35667112162828185403334663),(1525,140753462108350),(1526,35737819324441),(1527,1076425189040603206),(1528,9445602261634255159359),(1529,1153045214162190481),(1530,7584055341),(1531,382841706145816601),(1532,117659824472085),(1533,1130525566757953671),(1534,35738289143833),(1535,17614137148688570892724093505833017390),(1536,184665178586120209),(1537,9445746396616225120464),(1538,2150098845719594947859730302967830),(1539,140751515803838),(1540,8781695141207319584934),(1542,131957301805245),(1543,12080308276),(1545,35737819324452),(1546,122602056712224),(1547,1062977070777794597),(1548,1049465172316979241),(1549,9445818460806795878576),(1550,999917878962077875),(1551,1013430327178879126),(1552,8191327264453851922564),(1553,657599221734318173),(1555,14362869824),(1556,1013428677843796115),(1557,34156176231213392105799726),(1558,8449437548707872800916),(1561,72846340790325854235574436),(1562,8892375605650248040624),(1565,119860593524820),(1566,508967237810921513),(1568,4353895526038445301828),(1569,34155954870293305093595161),(1570,123709488111800),(1571,495452588758982663),(1572,53332018757692),(1577,50581092057133),(1578,119687567288493311217205314),(1579,50583239294995),(1581,5192893615155189132416786092966022),(1582,436900846270357521),(1583,8781650096413811916950),(1585,35735805804564),(1586,50583239622676),(1587,391847256133115929),(1588,454917444139032612),(1590,55531444805705),(1591,5839167513),(1592,62129185521700),(1594,14966071328),(1595,59380138156052),(1596,7084364967106553839670),(1599,463901001410486280),(1600,463904850171043881),(1603,7248248891),(1604,10773132750418941878293),(1606,1040455223410835657),(1607,5704744980),(1608,216195324652494865),(1609,2292174754193703449684779915591684),(1610,508962288934920252),(1611,436884902143983641),(1612,262460819671553603842240454660),(1613,7248502869),(1614,140753462108223),(1617,328789163828871193),(1618,1035941177416278183),(1619,67077793349709),(1620,14832058428),(1621,62128111853641),(1622,62129320009764),(1623,382843355748802585),(1624,6789217026189516513353),(1625,3959857188),(1626,531458844850053158),(1627,2150098845719447346883892655210500),(1628,88255274414892394825711620),(1629,14942245541958624911366),(1630,53332622876752),(1631,490943490231140372),(1632,53332018831392),(1633,436899746759057433),(1634,722987208006830026910370938884),(1635,7248289851),(1639,26391030702085),(1640,508966136890007593),(1642,62129655373895),(1645,132506655170758),(1646,14362771508),(1647,2150098842696874520912291057254404),(1648,896276805898919977),(1649,132505581133996),(1650,8892371100950370828488),(1651,382836208453361669),(1652,7583834129),(1654,1126032413497737409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae1fb8b1b18a9 0x38e115822f0b79 0x203208cc3d31019 0x117424488171002) (w 0x14bc09a856d0ae2 0x20140a587930f62 0x29c3f441438232 0x201440d880d000e)) (q (w 0x6d2003c1430232 0x2374028824305d6 0x1428e8689123a 0x4ac08c88050692) (w 0x1c31e81430252 0x20342a4812e800f 0x4644028349020a 0x1e0038cdd0286))) (q (q (w 0x31d4099810519b9 0x4644028349000e 0x1e3d8813b0286 0x199a028c0870f0d) (w 0x18c40cf861710f6 0x15443b1834b0d8e 0x203c4f986a91522 0x1b4421e8a83181e)) (q (w 0x1c4088119100a 0xbfc5dd8812814f 0x2014368821d0fd2 0x29c405880d0232) (w 0x19f434287630f62 0x303c40789f30aa2 0x201400388110da2 0x244c3c940a78232)))) (q (q (q (w 0x204409a81510e1e 0x203408c8805000e 0x11ba094c7b11016 0x1f9c5fa8af10986) (w 0x201c387853513d2 0x2faa095ccab0d2a 0x201430f834b0d9e 0x4be00388110232)) (q (w 0x2034053812b1035 0x4ae00288151016 0x192c12581291445 0x1c408812b06e6) (w 0x202c4068119100a 0x29c40d812f102a 0x464402834b000a 0x3943878112800b))) (q (q (w 0xd2c3678557048a 0x1417587e900ea 0x202c4068cdd0f62 0x46440280071022) (w 0x2b043d84005814e 0x154409682450e1e 0x464402834b0d9e 0x20440538cdd09fa)) (q (w 0x164068005000e 0x19d41698b770b75 0x1b7a003c679097e 0x8c1d540a7866e) (w 0x1ce454b85110a16 0x15c43b385cd0e36 0x4660518a850ada 0x4a633c84c501ed))))) (q (q (q (q (w 0x1982095c01f1129 0x13ac406412d8c26 0x2042097c7b11022 0x200a0a1c7b10276) (w 0x50c6608ae308ba 0x205c3d8880d0a4e 0x212097c12f1022 0x216320857108ba)) (q (w 0x2e9459e41438646 0x7a402681b682af 0x9f42f0817503c2 0x61e353812282eb) (w 0x156c0c6c0eb0a19 0x1aa447b82f0833f 0xd3c091837f06fa 0x7be06a811283b7))) (q (q (w 0x30120fcc42d1719 0x76a108c369063e 0x3194402830d0d9e 0x2034387853507a6) (w 0x2012002c005025e 0x141e9812f029e 0x11d40294005901a 0x4be519897280a7)) (q (w 0x14a42b6813b0f79 0x62c2b041db911a 0xa2c4d48c7e8433 0x25cc002421d8496) (w 0x12cc2ec862c8457 0x2fe05f8004845f 0x2142121c44112d9 0xc344b9800517f2)))) (q (q (q (w 0x15342aa8754848b 0x16342e981fc84cb 0xcbc13f837e84f7 0xa2e35386c484ff) (w 0x55a152c62b15f9 0x80a0abc3d709fa 0xd6417942a7860a 0x14006884085bf)) (q (w 0xbfe426800485ef 0x7e2182c29b19bd 0x2ab426d43498ab2 0x1a640b1892a86af) (w 0xdde001888a86e7 0x165c1bec4430eed 0x942cb87768753 0xf4e47c898309b6))) (q (q (w 0x232416982310e89 0x14f2200c2930d32 0x23542a986430692 0xddc44b8565062e) (w 0xc0a1a4c14f10fa 0xc0e43e834909fa 0x7c21c80eb05f9 0x15c408b84c50986)) (q (w 0x1b5c5ea899b0222 0xbf609d852901aa 0x222a0eac1d515bd 0x21ac45887c905fa) (w 0x12181c3031142 0x14bc4df434994f2 0x1af2237c6bd0652 0xb9c00244718522)))))) (q (q (q (q (q (w 0x71433c86bc88eb 0xa320e2cabd000a 0x225a244c10701fe 0x7164198377038a) (w 0x79e17585dd03cd 0x71618181c50f91 0x1444bb81550c39 0xbac14385e51772)) (q (w 0x1d8a028c4b30da2 0xf5c5c341558aa2 0x14f422543038bb2 0x1b1c344893486ef) (w 0x1b441a5855113e6 0x12cc27e830300a2 0x108c216837680a3 0xdde06980048607))) (q (q (w 0x1c3c15a444b8222 0x1422587bb0652 0x23a432780e502b6 0x4d41b8873108aa) (w 0x15ec00786870502 0x27cc3638155178a 0xc0c1a58551087a 0x1b4427e805105ce)) (q (w 0x1a5444840518966 0xa0439843038d2e 0x103411783e686e3 0x2c01584230966) (w 0xca448a43e78762 0xddc00187f51106 0x23fc43f43778556 0x177c1f384de8897)))) (q (q (q (w 0x104a1f3c44b06ee 0x2c2f2808703ce 0x12cc1f383b10846 0xc3de400b80a2) (w 0x53c1c641e78f76 0x1440f3800b000a 0x10f45f3800e8017 0x255a028c6d10696)) (q (w 0x2c02843b181b6 0xe5c60b400b838a 0x177c5dc40518c02 0x1d540018c3a87cf) (w 0x1b441a5843d17ce 0x108e2e280048827 0x2e2209c4130389 0x13f407f84f7183e))) (q (q (w 0x133c46680128173 0x287221ec4fd020e 0x104c21e84fd0172 0x41c47740b98016) (w 0x109407f8c288827 0x221207fc4fd0826 0x12209c8910006 0xddc225443d8b72)) (q (w 0x40407d842486ef 0x17941b883a68897 0x121b8c6d105d6 0x1b442548a5b06ee) (w 0x60c26f8376874f 0x140f383a70502 0x1b441b8814f0b8a 0x2c05c80ff0896))))) (q (q (q (q (w 0xf94279400b838a 0x27cc59d868717f6 0xc438834b0aa2 0x299415840b990de) (w 0x60e437832901ff 0x141c685730b71 0x71449480b90306 0x2eda005c00b10de)) (q (w 0x2e61bd8a27159e 0x60e44680031101 0x1f42dc812714b5 0xb9e00281c505ce) (w 0x521b8c4431609 0x25fc44543778d56 0xed400743a78f92 0x112e339879887cb))) (q (q (w 0x26da145c54d0515 0xc8438d44558c06 0x112e22582b08917 0x14b2252c6e50a59) (w 0x24400244a990b6 0x132e301892e8957 0x27c2267c97f0955 0x180c20d44df8a86)) (q (w 0x173c4fe84108837 0x158c07e440f881e 0xb3c02285ea89cf 0xb32022c29305a2) (w 0xc165e582d1060a 0x2eca275c63517c9 0x278a276cbcb064e 0x13b2278c9e50a4a)))) (q (q (q (w 0x2bda276c0cf01c2 0x10562938603082a 0x2a1c27bc30d1891 0x24845c3450d8a4e) (w 0x149628d8aaa8a23 0x103e0258055081d 0x1fb2048c0910fed 0xc8c41e45498646)) (q (w 0x154e009863a8a9b 0x154a048c0911119 0xc1c08a4553802a 0x31c41868a20860f) (w 0x15861cf8c9508a6 0x4522b4c7d3084d 0x1aec2a94573972e 0xaa615483768aef))) (q (q (w 0x2aca1bbc4a70aa5 0x19140e3457b8312 0x193421d87328b73 0xe5c55345bd8c92) (w 0x29e19a80a68b7f 0x15fc253854b009d 0x129e2a784fd0b0a 0x152e0be832f0575)) (q (w 0x153e37087030339 0x15fe24085450ad5 0x1ff43f782fd0f5d 0x1a844aa45858fea) (w 0x4422e2c6c10cc6 0x3943fa87af126e 0x1ebc237800515ba 0x4ec3d745e78696))))))) (q (q (q (q (q (q (w 0x122f3c7eb0bce 0x31bc3fa40338066 0x179a2f5c7f70f5e 0x298c1bf45858b0a) (w 0x31943fd830d0706 0x24dc2278bbb000a 0x1fd429e87f313b2 0x146c34286a10d4e)) (q (w 0x1b1c3d786c509fa 0x1b3c2a885830b02 0xd3c2f585850ff2 0x4c40c3804e8bcf) (w 0x179c36785750892 0x16143fc80030fee 0x265c09b8b668263 0x1a1c02784af0f22))) (q (q (w 0xd3c0918c0708da 0x4c425387f30f5e 0x1b3c00187f70aa2 0x179c23d85850ff2) (w 0x16143fc814f0fea 0x65c0cc8964809f 0x61e2ec8c088263 0x136a224c8eb0009)) (q (w 0x194c4ca44a78b2e 0x12be06d86770cea 0x17f22a3c6410a8d 0x158c26045758bb2) (w 0x16163ed8bbc8983 0x10b621685590db9 0x2902151c2a30009 0x115c3cf45e78cfa)))) (q (q (q (w 0x4e406983188bd7 0x17f628d87d68633 0x120b8c1710009 0xafc00242bb8576) (w 0xb0e1618004857f 0x1215ec2bd0009 0xcbc002432d865a 0xb061608004865f)) (q (w 0x1215cc2b90009 0xbb4002461d8d26 0x5de0bb800485db 0x12174c2e90009) (w 0xa84002429f853e 0x5e60bc80048543 0x120bec17d0009 0xaac17a41818302))) (q (q (w 0xbc615582f085eb 0x12312c9710009 0x264c002462d94b6 0x190652980048c77) (w 0x12321c9e30009 0x2b74002464f946a 0x197e55e80048ca7 0x1203ec07d0009)) (q (w 0x30b40024693972a 0x1aee53880048d57 0x1235fca290009 0x22b400246dd9962) (w 0x1cc663c80048e1f 0x1220fc41f0009 0xaac11b458b8b16 0x10d621a8004846f))))) (q (q (q (q (w 0x121a3c3470009 0xbbc002409d813a 0xfb61f6800485df 0x120cdc19b0009) (w 0x2184002438d871a 0x1d2e3b080048e8b 0x121a8c3510009 0xe0c00247619866)) (q (w 0x7f60fe80048707 0x120d8c2ab0361 0x23c002400d801a 0xaae1fd8004811f) (w 0x12170c2e10009 0x4bc00242db85b6 0x9fe13f8004825f 0x1205cc0b90009))) (q (q (w 0x13c4002427b84f6 0x105620a800487f7 0x12278c50d0009 0x158400240918122) (w 0x162a580048a1b 0x152e0dc810505e1 0x7dc2a5822b1545 0x152e2a889190502)) (q (w 0xdbc41d80c106d1 0x4d434386c50666 0x154427e8bc511d2 0xd7416f45618d96) (w 0xd3c41d42df8372 0x209216fc2df0ec7 0xeec65280f505ca 0x1a1c344861f142a)))) (q (q (q (w 0xb7c5f386c50d8e 0x221436585510ac2 0xb7c2a58b6085bf 0x56c48f42df8372) (w 0x152e2d285a90c3a 0x2dba2b0c2630391 0x1634373478781d6 0x1e461868c648dcf)) (q (w 0x6c20cdc14f0335 0x209c0cd87938526 0x3942ab81d88f33 0x1ac0128b3883b3) (w 0x1e1c26286e10bd2 0x1e9606a8ba909b6 0x7623a9c12b0ea5 0x18742c685ad02fa))) (q (q (w 0x8bc43847af8d9e 0x223c301839f112e 0x53c43f83970f5e 0x37445947af8c02) (w 0x1ebc26a84db098a 0x2bc443f88531126 0x209c0c988910426 0x2a4a3d7c7990fee)) (q (w 0x135c47c812902c2 0x260442987af09da 0x1c64371871510fe 0x209c3cc87f70316) (w 0x4a657882131126 0xc1433c80dd13d1 0x209c449812905a2 0x1e643fb887f1302)))))) (q (q (q (q (q (w 0x89426b41298426 0x209c09482cf0cf2 0x48a094c87f1302 0x14d409486b10d42) (w 0xf543de412990fe 0x323a168c87f044b 0x4a416844ed818a 0xb4629a887e8253)) (q (w 0x225c65d860b0e31 0x2244361862b0f7a 0x135c0c881930462 0x1a8433886a505a6) (w 0xb4435a86b90ce6 0x260441388531126 0x1b3c3cc87f710fe 0x239a371c1290666))) (q (q (w 0x29fc65180cb08be 0x8344c1864d0c92 0x1e9438c445f8426 0x1ef42f482d108be) (w 0x2b3c3aa8897086e 0x8c444884eb0516 0x214c44981910326 0x1e643fb887f104e)) (q (w 0xc341bf824b05f2 0x53c09483330dc6 0x2ea43de42d18d9e 0x209c16882d30cf2) (w 0x26a2168c87f1302 0x1fdc0ec81c704fe 0x209c16882cb0f32 0xccc3de837f0496)))) (q (q (q (w 0x766367814f0252 0x876567821d1121 0x21fc0ec830d0449 0x4a416882c70362) (w 0x164c15a4129904e 0x190c14741b181c2 0x1b3c47f834b08ea 0x18f4094814f10fe)) (q (w 0x62451885a883b3 0x180432583f70cfe 0x17b40e3839702b6 0x28342b08a3b0922) (w 0xfa431e826300e6 0x6e40ec40738372 0x7640cd87f683b3 0xe320cdc87f11fe))) (q (q (w 0x4a40cd889711fe 0x16a2094c87f029e 0x66e3098667088e 0xac206bc0d70565) (w 0x22320ecc30d10aa 0x63c2e742258252 0x18d448186850d16 0x63e1ee855f178e)) (q (w 0xa3e35482a10d21 0x7e2159c49b06ed 0x160c5e282b30a32 0x9c11541f98aa2) (w 0xad632785aa804f 0x1b22163c3110915 0x18d42ee89cf144a 0x1a2c34384f917c2))))) (q (q (q (q (w 0x1b82165c3d709e6 0x2702168c8b30616 0x2122185c0d30652 0x3045fe4329838a) (w 0x19dc1ec437786ba 0x2fbc462438d859e 0x154448488e90776 0x1a7a223c6cb09fa)) (q (w 0x9464c420b8416 0x180c53f841b15e2 0x122e671888a88bf 0x126e35385590d81) (w 0x24222b0c00d0955 0x20e41eb84fd020a 0x1d40f7883a8b27 0x11c078845283df))) (q (q (w 0x21044a0896103de 0x20ec2d884dd106a 0x3c6424859307d2 0xf9442c86190b49) (w 0x22ec4d741ef95ae 0x2da41488683132a 0x3417a883b0b26 0xf96078858d0372)) (q (w 0x1a3c26681ef0725 0xeec50a88670d02 0x163408282b707ca 0x6e4078800d05ea) (w 0x4143d38a1483df 0x6e4078800d05ea 0xadc2e188d8856f 0x3c400682f5020a)))) (q (q (q (w 0x63c0f740f18372 0x23fc04e40f181e2 0x41407887ed1076 0x263c1cd8c92813b) (w 0x211442089f9052e 0x3cc43140f19072 0x131423f84850716 0x153c177418f8986)) (q (w 0x63c1f983970742 0x3a20c7c591098a 0x1bec38386d501ce 0xe841778293033a) (w 0x1fb40c784d9072e 0x6342d88845106a 0x3ca0c7c5910d32 0x11fc073855b0a46))) (q (q (w 0x1d45a2811307ea 0x21140c680f1031e 0xf5c42480d51072 0x3c641d881d0776) (w 0x63e4c18aaf07a5 0x23d20cec9270835 0x19e426282d30772 0x64c34e838c83df)) (q (w 0xccc10080f4856f 0x2d3440c4201856e 0x177c2d242ef873e 0x22da17ac3af0c26) (w 0x7221c6c2870d9a 0x1ddc64d439b80c6 0x149c11243a1882e 0x1b3413a837a844b)))))))) (q (q (q (q (q (q (q (w 0x8cc11a893084eb 0x2c842b842338d32 0xf960be85ac87a7 0x4441898325085d) (w 0x215409a82930562 0x214c44981351376 0xdfa189c8270f7a 0x209c1a78313048a)) (q (w 0xbb436e887e8627 0x21c4094888d0626 0xc4e44b82870d9a 0x1d841bd81710689) (w 0xa1c36682ed0456 0x4240648370864b 0x16244ca859b11f2 0x4dc05243718526))) (q (q (w 0x9a42c7878308ca 0x1b8437287230e92 0x2043d087890166 0x78c02e80870112) (w 0xdc40ad816702d2 0xc4c1f485e5064a 0x23440c481970332 0x26044298589153a)) (q (w 0xa1c0dc87bd104e 0x2244319861f107a 0x209a052c8970c56 0x5d410140b38f26) (w 0x223c05982ed017e 0x20f43158633014a 0x11ec62e40a5912e 0x179414486650f42)))) (q (q (q (w 0x301c2ae8754817f 0x1b1c33289db02cf 0x59e258816682d3 0xdfc0ee82770489) (w 0x5d614381350702 0xf7c08a8a930efd 0x9435683eb07e2 0x214c2c48b33164a)) (q (w 0x198c30088271302 0x225c29f87a102ce 0x77636385410ade 0x5d40ee85e1111d) (w 0x5a42ed889102ce 0x2fc438853f0f42 0x22341a786c70a82 0x1b3414380a50252))) (q (q (w 0x1ef44138897107a 0xbc40ec837a814b 0x1d3c0108a92817f 0x2afc5748b4f08fa) (w 0x177c44888710a3e 0x214c44980910ba6 0x2fa048c5650fee 0x2b4c2b680910526)) (q (w 0x1b3436385410ade 0xd3c09d87bd104e 0x24636686650f7a 0x24444686cd17d5) (w 0x31743d04091869e 0x2fe2a0847b096e 0x21c40b3853f0f41 0x99205fc541017e))))) (q (q (q (q (w 0x1b1c05f888d095a 0x2fe3de86cd069e 0x59e3fb821d104d 0x1ef40b380bf0121) (w 0x2a6403789b48123 0xdfc22b81350f42 0xd3c05080b30456 0x64c2cf80eb01ce)) (q (w 0x187c31586331122 0x2943fb81670122 0x20f43668853104e 0x1afa037c7bd112e) (w 0x1582048c34b08de 0x1ef43fb809108de 0x15043d44091911a 0x2445eb87bd111a))) (q (q (w 0xd2c44b86cd0252 0xd1a048c06f107a 0x2234048838d08de 0x225c41e806f0252) (w 0x15c5c5406f8f7a 0x18540be85a880af 0x9cc04b80ac8123 0x9e0a5822b004e)) (q (w 0x1382052c4890ca5 0x151431083c913be 0x2ce00d84a4815b 0xcfa05fc6cb17cd) (w 0x13e02787f50a92 0xc7406d85bf195d 0x5a62468cbc82cf 0xec20bac47f0c8d)))) (q (q (q (w 0x1120ecc0db197e 0x149c201404581b6 0x130c1cc8ba683bb 0x135c26d802502da) (w 0x222210ec0db0762 0x11f4308856b04a6 0x1c1436f87250ef2 0x145c0a4816d0df6)) (q (w 0x19c435186a50086 0x38418e85910bfe 0x19cc629416d92fa 0x5b618e85ff02da) (w 0x91626d843917b1 0x3122132c96f0581 0x149c18e8149016e 0x9a6313858e816f))) (q (q (w 0x14ea139c0c50581 0x84c4cc427788d2 0x36465d89c88513 0x279c48b8b410627) (w 0x4342618498864b 0x2d04189806d09b2 0x162434a8c410212 0x44c00e873480db)) (q (w 0xf4456a410d89b2 0x1d0404f8001003a 0x130c21087270e0a 0x2b52000c67518d2) (w 0x136a04fc3f908b6 0x24c45243138d5e 0x2b64441409390f2 0x17b4507849114ee)))))) (q (q (q (q (q (w 0xcfe445879f14be 0x135a1a3c39f0f81 0xd1a1b8c9530dee 0x1c620cfc4db033e) (w 0x2b521a3cbcb05a2 0xd1a01fc03f0092 0x1ee21c6c337066a 0x55a1e4c7bb02d2)) (q (w 0xfb402741578bb2 0xfae4a783fe87a3 0x1f243c68a590e99 0xfce47f87ba87db) (w 0x39e07380eb0da9 0x209a075c3a71091 0xd6a1d3c8250006 0x13a1adc83f0aa2))) (q (q (w 0x2fd438c41e983d2 0xfe606686e115e2 0xaf20bcc179009d 0x107a1ffc67d0d12) (w 0x2204441888b0a5e 0x105e0c9859e8807 0x14bc35c857f1855 0x10be30a86628837)) (q (w 0x19920f2c1e5009d 0x18ac6728acf08d6 0x10e62e986cd19b6 0x157c5e3868519d9) (w 0x11961a78b3a88b7 0x12160c1846b8ac6 0xb8a248c5630305 0x17242e583bb0312)))) (q (q (q (w 0xeec2bd42e381de 0x1d7c1998533059a 0xb8e31580ef05c6 0x18ac34284911371) (w 0x89e14082268923 0xda418c822d1041 0x45c088836d007a 0x79a18cc0d30636)) (q (w 0x274c17241e7820a 0x155c1ac81e70e1e 0x5043df8135053e 0x30f2172c13903cf) (w 0x57c1b38cc70e5e 0x180c19182610996 0x4e43e087c50f92 0x155c152800d058a))) (q (q (w 0xb941ac874b009e 0x50409c87be82bf 0x1e7a0afc15f05cb 0x251a24cc7a10006) (w 0x44a252c13b0eae 0x1d3c2ad8b1b0e6e 0x142c5ae84c50732 0x1a543f384d709b6)) (q (w 0x12c6246890a8733 0x300a26cccc30f65 0x53c12b44e18d96 0x145e186826484af) (w 0x145c624451f9316 0x179402745178a4e 0x14ee2b18c208a47 0x12159c4b30565))))) (q (q (q (q (w 0x157c16540058c3a 0x7e627e81f88597 0x9d229fc6991361 0xa7c0474275869a) (w 0x462668010811f 0x1ba20aac6cb02a9 0x187415a45458be2 0xe1e1c388be856b)) (q (w 0x112a056c69b0159 0x19a41f7444b863a 0x4be1ba812e87df 0x23d21bac6091631) (w 0x16245f445499796 0x1e33580068a9f 0x19f431d82a707fd 0x9e402742a78d12))) (q (q (w 0x9f613e804e84f3 0x13a0b9c173009d 0x9bc027417182e2 0xa16142804e84df) (w 0x13a143c287009d 0x175c02743ff8bc2 0x15be2f1804e8abf 0x13a2bdc5db009d)) (q (w 0xbac027457f8bba 0xbb6176804e85d7 0x13a138c271009d 0x22402741d183a2) (w 0x206040804e8113 0x13a0bbc177009d 0x68402742e985d2 0x68e0d1804e8343)))) (q (q (q (w 0x13a0d2c1a5009d 0x6a402741ab8356 0x5ee0bd804e8353 0x13a043c087009d) (w 0x78402741a7834e 0x77e0ef804e83c3 0x6ca027c1e3009d 0x6e40da41b38372)) (q (w 0x6160dc8184836b 0xbc20f1c1b905e5 0x18f42f641b98372 0xbce2f9889e85e3) (w 0x1302139c15b04e5 0x16b432a858f8c2a 0x18743db8abf02b6 0x177c3b9838f072a))) (q (q (w 0xa341ff85d30faa 0x164c5fb87b68b27 0x20c43bd45938ef6 0x163c2d6459b8f16) (w 0x140c55f86d102b6 0x1e042cd861d0f6e 0xe3c1ca878b0b26 0x174c3ea83ff0a76)) (q (w 0x12ec14685df0ee6 0x72a29dc3930722 0x1dec5fb84e915c2 0x81c3f085ab0c3a) (w 0x64c55f8c7f02b6 0x1d41c783950eda 0x81c25d878a840f 0x14ec1c983910f6e))))))) (q (q (q (q (q (q (w 0xe4466d828c840f 0x13f415984088977 0x169430083bc8813 0x13bc0c9861d05a6) (w 0x13ec54480e50f16 0x10245d785270ac6 0x1a5410387730ef6 0xe3c1ca84bb0faa)) (q (w 0x10c421283930722 0x16aa103c53b0856 0x23fc25dc61d02f2 0x14ec3bd8395071e) (w 0xe4c1834207840e 0x266c2a083910f6e 0x11ec206805d0ef6 0x10c42048baf0ae2))) (q (q (w 0xa3429184250856 0xc1e1c783910ee6 0x103629180891685 0x5c0a28c23060d) (w 0x10245d787b7081a 0xa341c787730a46 0x10ac21884250722 0x36c255816a802f)) (q (w 0xa240928bbf0e0a 0x3124293842105de 0x5162c88b5b0a1e 0x12ea183c2410365) (w 0x1aec00b440987fe 0xe7c1918c48881b 0x10ae0018788884b 0x206462482ad177d)))) (q (q (q (w 0x2c92218c39f0a4e 0x13be3db816303b2 0x13bc29dc2070ee1 0x1f1c59f877289df) (w 0x13bc3ea8395051a 0x1722277c53b0f6e 0xe54146862b0722 0x2e8418989bc8723)) (q (w 0x32ba2c7c0db073e 0x36c0ec85970626 0xc4e1cf801683b3 0x1edc25781d90b32) (w 0x12be103877109de 0xe46146857b0721 0x1dec21584af0ef5 0x13be0fc8772895f))) (q (q (w 0x164e14f82e916d1 0x1edc29a8a810a75 0x4d414686d109de 0x4e43c044ef95f2) (w 0x1dec57c87b709de 0x1dc418984f089df 0xe541c7828d0812 0x1dec27787f1095e)) (q (w 0x13c606287908627 0xc4c29dc2070955 0x13bc3f884af09ba 0x14ec17443138f6e) (w 0x1fc426e84af0626 0x14ea189c7b709de 0x13bc3f884dd095e 0x2e0c184453b8f6e))))) (q (q (q (q (w 0x17e436d85cc8b33 0xe443ea459b8a9e 0x51c0ea80cb0b36 0xbb43b88781024a) (w 0x1db41c2853b0812 0x308c1ca838f051a 0x1e2c34c877b095e 0x1edc27787f10626)) (q (w 0x1dc4255840c83ab 0x1dec2578c2309ba 0x7543db84ef0fe2 0xc4e042856c83ab) (w 0x756215820703a9 0x237c3c242078ef6 0xf0c3f183df098e 0xfdc14b85210fb6))) (q (q (w 0x108a14bc5c1176a 0x11d43668351026a 0x1b2c25c8bf286a3 0xe1628088810f3e) (w 0x7921c7c6791195 0x22c48282d902e6 0x354090408b810e 0xc6c14a83188243)) (q (w 0x6cc2bd417381a6 0x18ac34285c90ba2 0x315c370429597c6 0xff427a42d99976) (w 0xbb41bd431989f6 0x9f41388202872b 0x526293814887fb 0x732204c31d10a1)))) (q (q (q (w 0x1da20bdc17b0766 0x7361698931008e 0xece0d482eb1431 0x5d204ac0950369) (w 0x1cf436241758c42 0x15e41bd440d8d8e 0x27fc515442b86f2 0x14ee03181c689df)) (q (w 0x1b222bcc33304d9 0xf6430f8677165a 0xf660c9869d01ea 0x6ae1ed81ab0b9d) (w 0x792052c34b0149 0x7a21edc1e90b3a 0x10ec42f459d84fa 0x167e0ba874e8877))) (q (q (w 0x1aaa2dfc3ef0d69 0x20c444045c182f2 0x9401188f88b87 0x173e18a89848b93) (w 0x95437883c51969 0xb7411d81e08baf 0x176e3ed8b1a8477 0x228441f846b1135)) (q (w 0x1776072897488d7 0x220418680db01fd 0x2ba40d040ff8f7e 0x8ac047813501ca) (w 0xb9c19784230c5a 0x3fe3df863d01fe 0x20a4525832f0981 0xe5207fc7bf01fe)))))) (q (q (q (q (q (w 0x1b622efc287069e 0x1df409a801b16a6 0xccc52e862706fe 0x187c23182350536) (w 0x1dac20b82d3059a 0x6e0c986950c7a 0x1b14100868716e9 0x6c0728563069e)) (q (w 0x215c2e187bf0bbe 0xb722e1c4851136 0x11d414f83490172 0x1540da40b98696) (w 0x2a4414081591762 0xd2c1bd8275050e 0x6d40fb84c082b3 0x177435e41b5890a))) (q (q (w 0xbac0da87bf17a6 0xd2c24280b902b2 0xdfc14084c0836b 0xe3c4404349826a) (w 0x1af45c28b4f02c6 0x6d401d8aff01a6 0x2e40ac82eb0692 0x170c414834b0f7e)) (q (w 0x23a07fc48501fe 0x23e197822b0342 0x20920acc2eb02b1 0x22aa0b1c885082e) (w 0x5c41a241b587c6 0x148c31581aa8693 0xe3e0b881e08357 0x34c07289c30561)))) (q (q (q (w 0x69420c42b18ede 0x64c3ef41a58af6 0x156c33a873687c7 0x106603a811309ae) (w 0xffc30a827d0ccd 0xffc0bc85a88b87 0xfc1e38a548bbb 0x16242878c41084e)) (q (w 0x1a5442289411082 0xf0c14b403f9072 0x6b41ef42978b12 0x2d3a0d6ca5511a2) (w 0x252c11c43df81aa 0x1211cc62b186a 0x5441fd400585da 0x8ac13c837a87f7))) (q (q (w 0x1b1c35486370406 0x9fa2efc2ed0d8a 0xed42f3427f82a2 0x154a0bfc61902fe) (w 0x2852145c4eb0516 0xeec30f80e5118a 0x64c10083e3059a 0x3c10343b58aa2)) (q (w 0x1284007c0150026 0x15ec143879b13b6 0x2852009c62b0c52 0x231414a85d100aa) (w 0x15445f186850c56 0x12b430b8662802b 0xf7414ac00f00ab 0xf7400a44eb802a))))) (q (q (q (q (w 0xaec1b785830a02 0x198c5f1821f0d12 0x18ac25085550fa2 0xa541978281069a) (w 0xa560728aa0802b 0x12bc08380571429 0x185c2fb8c1902fe 0x44343868902aa)) (q (w 0x3c256855113e6 0x4601c834b017e 0x276c33186131831 0x23c1158a910c66) (w 0x2520bfc0b9065a 0x35c4344095812e 0x25e45a8679098e 0x20940048c010f29))) (q (q (w 0x168c166432d8f66 0xdbe0b1861f0f1e 0x87e10d821f03d1 0x1eca257c48d15c5) (w 0x20a44118833094a 0x158c1ac851c894b 0x11cc02b81b4898f 0x13d44dc84f90d1e)) (q (w 0x21e2239c56306b2 0x41c17045539622 0x223a083c2e9034e 0x149c05b887102da) (w 0xf4c44b416d8006 0x20a170c0030a4e 0x1b4c041c56306b2 0x21fa2d1c4a507a7)))) (q (q (q (w 0x2aa0b6c85302da 0x1f6c24681471782 0x1eec44283c31886 0x5b4001886f109e) (w 0x60c613855301d6 0x62427740ab8b46 0xb7407283c301d7 0x2374437888510fe)) (q (w 0x60c18182e106b2 0xa7c2d18c2702be 0x2ae25280ab05d2 0x5040b6c1430ad9) (w 0x13be5e582e18a4e 0x20ec2d1c2fd0f69 0x12be17284ae8bc3 0x12bc2f1c2fd0f91))) (q (q (w 0x12be05585531796 0xeae06c83ab16b5 0x12bc2f2c2fd0f71 0x12be05585531796) (w 0x17a62f785b50685 0xdd4357873b15b5 0xc24444846102ea 0x141c29586d3165e)) (q (w 0x222c53d8147163a 0x12bc43787bb110a 0xdd60558bcb0aa6 0x2f2c1ba88450bc1) (w 0x19b463143758156 0x1efc44e8bcb03e2 0x2fec40f84f2895f 0x141e36286c70d0e))))))))) (q (q (q (q (q (q (q (q (w 0x22844d680a3095d 0xb94439883f0f7e 0x2ac1ba8881107e 0x2f2c293816c8157) (w 0xae41cb84f682db 0xad61ff8179056a 0xdd60a3815f0f65 0x32c06c859b06f9)) (q (w 0x1b22257cb5b1936 0x1a1426081ff0ca2 0x158c25d85dd0122 0x845d544f787fe) (w 0x14bc06083128a57 0x13bc189c141109e 0x178633783b88bbb 0xec463b805109b5))) (q (q (w 0xad2028c52701b6 0x149c17483d109e2 0xad417e881c856b 0x1ed401f83ff00a2) (w 0x211441d88430a4e 0x14605585dd106a 0x59a15ac39709ed 0x20fc2c7889907fe)) (q (w 0xc2c9888c82cf 0x161c30985a68763 0x116622c8c41175e 0x64098829111f9) (w 0x2bb45e1851f09b6 0x108421b8531076e 0xe5c5ad89ad097a 0x13dc1cb845905ca)))) (q (q (q (w 0x1a541ff81790c3a 0x215c44e83b11052 0x21cc001888d0f7e 0x322408640199102) (w 0xc94210806d0e0a 0x2e846348c410c1e 0xe7c2878c6d0b12 0x10b40b380191132)) (q (w 0xc44685030f7e 0x226c439883f0d2a 0x14442b889d1102 0xce200cc0ab0c7a) (w 0x1abc3f3405183ea 0x1b634a8b5d02ea 0xf442e0830d09d9 0x14c50a40ab85d2))) (q (q (w 0x154428e81330d0e 0x75c1dc83f880a7 0x43606e86730cde 0x2f2c29a8c8f114e) (w 0x1f0405587b30f8a 0xc8c3e487c3158a 0x326c2de413187aa 0x634036890d0ab6)) (q (w 0xc8c09841679796 0x193c2d6413191fe 0x1ae406283970c02 0x187429a8c8f1316) (w 0x1124286884102f2 0x156a0bac3d51092 0x14d406a818d00da 0x21041e8881d03af))))) (q (q (q (q (w 0x5d418687b5158a 0x4c442288431092 0xf543dc413191fe 0x4c441c83230262) (w 0x5d608280528263 0x1c043cf8333029a 0xd640ba41f59116 0x5d60fa8369026a)) (q (w 0x1eec0ba8bed1049 0x26b41a141758636 0xcdc02980e50272 0x213c443886f0666) (w 0xddc3cf814d1116 0x1eec3808593104a 0x4c441d81751116 0x4c441d83230032))) (q (q (w 0xfbc50380ec82eb 0xe74412855706b2 0x21fc1e185650f76 0xc74437888b110a) (w 0xb7407280ea81db 0xa7c1b483330586 0x1a5441d82e902be 0xe743dd40eb8786)) (q (w 0x22142b280eb104a 0x21fc00c883b01da 0xc8c098886f02ea 0x3a075c1311076) (w 0x3b636580bf08da 0x66c00784a11835 0x4c636583ff02f2 0x9f430a805b09ed)))) (q (q (q (w 0xf1c213405b82e2 0x2e8462086af035a 0x20ac4b5850f0b12 0xc8418884c100b6) (w 0x1ecc34a83d5061a 0x3ac365863d105a 0x6400185f511fe 0xf520bac8ff0b26)) (q (w 0x6b63dc819b8646 0x1b2c260417582ea 0xe5c1ff809083eb 0x14d44c4898b06e2) (w 0x14ac0cf409183ea 0x2e841778c410d5e 0xe7c2878c6d0b12 0x67e3e28bcb0f82))) (q (q (w 0xc840cf805b0981 0x1b2c3e18091061a 0x1a6447f801901d6 0x6b419183d502ea) (w 0x1ef42a683d48123 0x246001809102eb 0x27d462d81a71239 0x15443658359020a)) (q (w 0x2440758825033f 0x245c13541a78032 0x29c4d6871d0f9a 0x4e44ea8337078a) (w 0x1eec260820506ee 0x3ac365863d034e 0x21bc42788870032 0x34c0fe41a78122)))))) (q (q (q (q (q (w 0x21944c389170d0a 0xffc1c2855713ea 0x29d441282971106 0x69c43f83c30f76) (w 0x244437884f110a 0x3ac365863d0aca 0x16c01f40918032 0x13041ea8535061a)) (q (w 0x309c42187b511fe 0x3ac36580911076 0x2dec2cf40198032 0x1bbc42880cf106e) (w 0x17842ff403f8526 0xfaa01fc293007e 0xde4125827904de 0x414344847280b7))) (q (q (w 0x6425282eb1576 0xe640b440918a06 0x142c036849481d7 0x149c5e58c770fce) (w 0x2b841198c4682d3 0x38402284010a92 0xfc18a8169019e 0x2f2c3e483c91956)) (q (w 0xa4c2938c530aa6 0x2ca42b5403f8d32 0x36c10e87e708fa 0x149c2188c53007e) (w 0xa4c34c8bcb0aa6 0x59c3f0862e807f 0x63403683270ab6 0x1efc11b84e90b9e)))) (q (q (q (w 0x2f2c01f889d1142 0x19d41dc87d2807f 0x135c0ec86090b92 0x36c4c18c5709b6) (w 0x21cc19487b90a4e 0xfe201fc293007e 0x195c11480dd0332 0x16c186822b18ca)) (q (w 0xd3c2b18571026a 0xbb45e587c9091a 0x2f2c2a982fd0a4e 0x1efc0eb83d4808b) (w 0x116022889d1142 0x11443988790bc9 0x2f2c26e835d007e 0x149c5588946807f))) (q (q (w 0xfc44d88af10ee 0x141a01fc0190122 0x1b34022c34f0ac6 0x1ecc05587c080b7) (w 0x1b34281804480db 0x7ca01fc019007e 0xc3419786b5068a 0x14d449681d6808b)) (q (w 0xbb4622409187aa 0xfc00c88ff0157 0x59e1868aa2807f 0x12c20b4c68709e5) (w 0x22043dd888b0a5e 0x140c02d803f10de 0x1b3c041405b8032 0x63652588248107))))) (q (q (q (q (w 0x67c0c641998106 0x6402d87bb0332 0x6402d80ab007e 0x224c11280ea807f) (w 0x2f6c00c87bd01b6 0xc43888971122 0xfc001888d007e 0x2ae001806e80b7)) (q (w 0xd7402d80eb8c7a 0x82202dc03f0032 0x38c4a38267021e 0x1c8462a84450882) (w 0x176c03285430dca 0x1eec62187d900e2 0x2b44c683f7003e 0x213c443835d091a))) (q (q (w 0xac2032c3c31102 0xd3c1758159061a 0x1b343dd8a75104a 0x22041e180651116) (w 0x16c437888510fe 0x16e01f83030032 0x9bc5d8894f0529 0x53c1a5838104f2)) (q (w 0x1eec53a882505d6 0xc43783c30d9e 0x6402d84130252 0x1434447405b807e) (w 0xc176808f07a2 0x1c617e83a680cb 0x224c42987bd00ca 0xc446889710e2)))) (q (q (q (w 0x3ac00c805b007e 0x19600c803f06ba 0xf440c48a571105 0xbb414f808f1432) (w 0xfdc121858481c7 0xf0c24680ad131a 0x2b423382f2815b 0x1f6c26f871309c6)) (q (w 0x3bc2d981970c1a 0x1eec1e180e3104a 0x213c442887f1102 0xc0c032886f110e) (w 0x19600c805b007e 0x2e5c07781370229 0x38c1fd88250932 0x104c001886f0f76))) (q (q (w 0xbb403286cf0252 0x6600c803f00b6 0xfe1498c53031d 0x147202dc3d31039) (w 0x1514225406581ca 0x1e1413440ad8b9e 0x3ae189883a81c7 0x221c0b9410f9102)) (q (w 0x20ec3dd8139109e 0xa8c00b415991fe 0x187401d817b0582 0x20ac473856f02f2) (w 0x31406580d90b36 0x1e54122830d0112 0x2a14376845d010a 0x1d5c0a38ae31336))))))) (q (q (q (q (q (q (w 0xfa45e587b31052 0x5e31e80030bea 0x5a06cc15f02d9 0x5e0ac80190b26) (w 0x36644d80d91059 0x36200bc159002e 0x5e0ac80170d2a 0x2f0c12284af0611)) (q (w 0x3664cd845d01f2 0x1d5c3d984d9028e 0x17d41f48bcb1052 0x5c42ce40f98006) (w 0x44402e80e50c82 0x3e20b6c2e9022e 0x5c0ac80190b26 0x3e62c9882c802f))) (q (q (w 0x3e200bc159002e 0x5e0ac80170d2a 0x56400b85931039 0x7540818318802f) (w 0x1a3c15184bb0e8a 0x1f0a07cc56f0d1a 0x2f2c08c417385fa 0x4662938aed125a)) (q (w 0x22f20bdc3e905ca 0x162457580250906 0x1bfc05185cc831b 0xc843e1816b028e) (w 0x1ae40c68b7d004a 0x2bb40bd8af70c06 0x1efa0bdc527125a 0x640bd818f8336)))) (q (q (q (w 0x2d6a0bdc01702b2 0x15c422e8309056a 0x2f2c0018cc10ada 0x1f041728527125a) (w 0x8c1d041978f92 0x1174184824516b6 0x233c4cd8cc11786 0xc1f48197028e)) (q (w 0x8e293892d1796 0x173438d874301c5 0x11743e185890bf2 0xfa42b685711786) (w 0x149c576892d0006 0x8e01181410d32 0x8c0a381431335 0x147a011cbcb0a4e))) (q (q (w 0x13dc07c83970a6a 0x38e0bc861d0ac6 0x44413580691525 0x1b7c65d871d022e) (w 0xcd410587190e2a 0x1a65e5836906da 0x2a4c00f801d0211 0x1c5465d81170222)) (q (w 0x1a419083110e32 0x1a645e585f90a9e 0x22643df82e50b12 0x227444d88a101c6) (w 0x56400c817b0046 0xe94302401f802e 0x1ae4352818c8047 0x1a657b8603139a))))) (q (q (q (q (w 0x7c42285a3107d 0xae200bc0171796 0x2dc418680c502e2 0x12042a0808517b2) (w 0x1b4c29388cf1336 0xba40af8a850f7a 0x214c4498159053e 0x5c0018c27111a)) (q (w 0x31463b401f8c7a 0xbf2042c4150c06 0x1ef400188531126 0x223400f83a701c7) (w 0x233a00fc0170006 0x1ef40a3852701b2 0x224c429888d003e 0x5c1818c271122))) (q (q (w 0x5e001801907d2 0x180c00fc3230b41 0x434647406d80da 0x36629a88a70646) (w 0x2f2c03687c30f8a 0x1a34132406d82b2 0x18742d485a7072e 0x42600483ac81f3)) (q (w 0x1b207cc60101f1 0x90c399406d8336 0x130c2828af117ea 0x2ea429a84db0ce2) (w 0x210c3da810d81aa 0x13f42a8806d106a 0x1eca036c019002e 0x170c0fa41438b26)))) (q (q (q (w 0x29b458141718d96 0x1f042c4844701ca 0x146c259869902e2 0x1f0c2a886cb17ba) (w 0x640ac81430f92 0x66c42441438f6a 0x426084881c82e3 0x12fc06a896909e9)) (q (w 0x2f740fc81350a4a 0x1b40a181710d96 0x5c00c855109fa 0x1b62a685a0802f) (w 0x186a0a1c88f0c06 0x169c1d78407043e 0x18740bc856f0976 0x5ee0cd87bc82e3))) (q (q (w 0x5e001801702e9 0x45c125805d03d1 0x170418680c506da 0x5d6174817907a2) (w 0x1b2c25985c30981 0x65e00b810e831b 0x113412489a50a79 0x53421480b1015e)) (q (w 0x22425a84fd0aa2 0xda4125879f0666 0x30409c89d519d2 0x6444581970f76) (w 0x16fa057c0171076 0x1cfc1dd83690666 0x30428d8135031a 0x12cc36584e103f2)))))) (q (q (q (q (q (w 0x148c0cb855109fa 0x221441d8019015e 0x14dc1c340af802e 0x1ae401284d10d46) (w 0x221c57584cb140e 0x2c644186030b12 0x53609c80ef0bd1 0x304058856f02e9)) (q (w 0x1eec09c814d104a 0x56400c83e91116 0x221442788871076 0x53600b80af10fe) (w 0x1ec1e2830f04b5 0x1f342da81150422 0x4e463180c701a2 0xfa441280ef0796))) (q (q (w 0x21fc42788871076 0x57c291817480f7 0x104432d86c2818f 0x5dc1dd861f03d2) (w 0x16ec52482a700ba 0x6240d08115040e 0xb74072810101f6 0xa7c27f835911ba)) (q (w 0x5b4062858905d2 0x31c291815f1106 0x27d2063c6950f76 0x31406386cb05fe) (w 0x1ec174815f02da 0x2bc0a685230f76 0x56400b883b110a 0xc44640178032)))) (q (q (q (w 0x2be001812880f7 0x31e142808903d1 0x1e5207dc13f0539 0x2f2c49686ed05fa) (w 0x3e207dc52f01f6 0x14d41ea8983061a 0x31c07d87bf03e2 0xfa40e2856f02f2)) (q (w 0x5c47f82ed0032 0x1f04293806881f3 0x1a63d987c30f8a 0x105433880c50dad) (w 0x149c4a2882b0d62 0x3ec49682fc81f7 0xfa40e280690a5e 0x5c47f82ed0032))) (q (q (w 0x2fd422f40699796 0x22642c484830a6a 0x1a444e889b1052 0x641f481c501f2) (w 0x197c034c01711fe 0xbb4622801711fe 0xf4207cc01711fe 0x23fc0348101811e)) (q (w 0x1a600b80f9015e 0x214c057807100f5 0x3e400187bd1126 0x83435c4071802e) (w 0x180c57b8125033a 0x2a743118621044a 0xd2c14f82dd0312 0x223c2c4802300e2))))) (q (q (q (q (w 0x214c44988910f7a 0x2bc03d80690006 0x71447f82ed01f2 0x8e00c83e9002e) (w 0x1a6440846f0f75 0x1af43dd40718046 0x49601180f98526 0x1eec185851b04ad)) (q (w 0x49441280390566 0x6400b802300e2 0x5e4656888280e3 0x641f481c502b6) (w 0x5c0388023110a 0x2a74311845e824b 0x77c2b781891106 0x1e7c1428089018e))) (q (q (w 0x49429786ed17ea 0x1eec44082ed110e 0x714011888500e2 0x31e00c83e9002e) (w 0xae40f281a30455 0xbb42b7817907b6 0x2c408f841e824b 0x31402e81251106)) (q (w 0x21fc07788c3022a 0xfec3cf8137188a 0x221441280c70d9e 0xbb400c83e9038a) (w 0x8c00b80710f76 0xe1c09d899c8163 0x2bac5928b83004a 0x221c54e86210c06)))) (q (q (q (w 0xa7c50c81890f76 0x8fa063c8830b12 0x9e44a78b710aaa 0x31c44086cf06f6) (w 0x23c0808a190342 0xbb4058834b053e 0x714011888500e2 0x8e00b801907d2)) (q (w 0x7a40f08081036d 0x1c6143852304ea 0x23fc047c0f91049 0x2c400580688163) (w 0x6431e83e911fe 0x1c2058c0170046 0x1b3414383950692 0xfa431e82e705da))) (q (q (w 0x276c2ae800e80e3 0x8ac198863317ae 0xa1c03886cd011a 0x5c01180b10a46) (w 0x10c442040178032 0x6a44bd40199072 0x39405e4023802e 0x23604e87b480e3)) (q (w 0x1444266840f0725 0x14641eb8c8d1212 0x12b4007409d89fa 0x2f8c3428239178e) (w 0x2c631486cb0aa2 0x1ee43e485c70f81 0x126c22d800e817b 0x272063c62b0d9a)))))))) (q (q (q (q (q (q (w 0x303415c40f98afe 0x169c2d5843f08a2 0x16342af81790c3a 0x4960cd883e8203) (w 0xa7c17481a9049d 0x23fc00b84a50253 0x18041cb88b8827f 0x5e430e85a70b56)) (q (w 0x16644cd414d8b1a 0x25142b88481090e 0x1ecc0a38757029a 0x2f2c419881d1052) (w 0x22c1c841598bea 0x6a4384810705ba 0x15fc0ac829f05d2 0x137447f8017027e))) (q (q (w 0x80c15082be8117 0x5e430e81a5087e 0x4fe2bd858d04f6 0x20ac26c847d0289) (w 0x208c3ab814d12d6 0x2f2c40e88290f66 0x8ec31241458bea 0x172c1c8867f02ee)) (q (w 0xba40d48709020e 0xccc5054107853e 0x1a144cd854104da 0x1ecc0a28147167e) (w 0x15ec083881d1052 0x23fc00b808b0c56 0x12340ee408b89ba 0x1da083c8751152)))) (q (q (q (w 0x181c01b816b0dd6 0x263c66a83c108c6 0xe7c04f847f003a 0x229417e87c0806f) (w 0x204043839080ef 0x21e2af814c8103 0x37e29380df020d 0x254c1cf82770001)) (q (w 0x37c43e88a90f3a 0x149c4968bcb09ba 0x1b7c129849c8003 0x19640b586fb0e4a) (w 0x16540128c9b0d72 0x143c57b8b7d0c06 0x149c4968aed0f82 0x1ce447283aa804b))) (q (q (w 0x173438d82450df2 0x28c6608bc30902 0x2f2c0128147119e 0x178c293892d15da) (w 0x24b4043800107d2 0x2f2c47f80170b62 0x21142d140018a4e 0x22c5e58001004b)) (q (w 0x5c29a80868003 0x4943df40a391fe 0x1f02000c00101bf 0x15e2083c7b9084a) (w 0x9f41388c97129e 0x326c30086610496 0x11ec2a0845d0612 0x51c467856d1982))))) (q (q (q (q (w 0x24b42bd862b1796 0x21c08341258a4e 0x39416a40878a4e 0x6242b187590ebe) (w 0x4940438187167e 0x23fc012862b09ba 0x5c000808b1796 0xb84613400181be)) (q (w 0x40c180011796 0x80c15483908003 0x134c37381a517c2 0x163413d81790c3a) (w 0xeca012c1ab0af6 0x24c17e4087853e 0x37e17681008117 0x129406f808b0179))) (q (q (w 0x23fc00080871796 0x11442bb408b802e 0x169c2d5817117c2 0x15fc2c681790c3a) (w 0x21403b40bd87ae 0xfa40e280bd01f6 0x21c5e582ed0116 0x3ee00b88ff0002)) (q (w 0x18ac2bd89db018d 0x2262080c2870d9a 0xbb443980df0a1a 0x408080fb1142) (w 0x260a083c01711fe 0x180c29a841f018a 0x228408380bd1132 0x4176810101f6)))) (q (q (q (w 0x20205ec01711fe 0x186c002821f0546 0x18742d385ab08a2 0x15fc176858d02f2) (w 0x1403b83a6800b 0x22c1f481c5010a 0x40438bcb05da 0x1ec05e801711fe)) (q (w 0x11ec5714077817a 0x121403e879b026a 0xbb403b82870af6 0x647f80170002) (w 0x5c47f800d0211 0xf8404f872480ef 0x1ee010816b0df6 0x4a440e8945003d))) (q (q (w 0x7e00b88ff00ee 0xb4c19980e500bd 0x1a243478189059e 0xb4160804f0522) (w 0x186c10d8223076e 0x169c2d5843f08a2 0x16342af81790c3a 0x5aa016c699002e)) (q (w 0xc8401b802106aa 0x180c2298c711172 0x66c3e0839f192a 0xde07c80931796) (w 0xdc027c19b0f91 0x31c4144807a806f 0x32ac64a8c6d08a6 0xd6c42089410f6a)))))) (q (q (q (q (q (w 0x24c5e58565006e 0x6b441c403781f2 0x7c01680f9006e 0x23fc00b855101f2) (w 0x4a400b401f8002 0x225c0518142806f 0x4fa00fc003003e 0x285c098802503a2)) (q (w 0xc03640258c52 0x1b2c256865d0c02 0x2c401285af001e 0x7c315857b0c52) (w 0x7e00088ff002e 0x1ecc4118bbb1055 0xbb462280ae804b 0x647f8001003e))) (q (q (w 0x7e00080230f75 0x20ec17584711431 0x5c0d487bb003e 0x7e000808f0002) (w 0x235c5b283fd1291 0x15ec3158557138e 0x3aa011c6cb0c52 0x402fc88106ba)) (q (w 0xde4044812e80ef 0xa140a5886f08f6 0x4ec3cf89470ae2 0xd3c2ef852f0dda) (w 0x20ec17687bb0ac6 0x222c00f801700ee 0xda03dc0011102 0xbec6434037803e)))) (q (q (q (w 0x1d44133871f0e22 0x220c3018b6d162a 0x21bc06f848d151e 0x20ec3dd888b110e) (w 0x100c06282208103 0x1eec0778081000a 0x209403b883b05da 0x1ec43f8697006e)) (q (w 0x7c00080171102 0x1c54549834280f7 0xcdc4d6825d0746 0xddc09c89d51692) (w 0xd7442788870182 0x222c3dd8603198e 0xdc412802d1106 0x1ec2a880f910de))) (q (q (w 0xb60008017003e 0xcdc08a82470685 0x1eec07783770272 0x2094445884f110e) (w 0x4016887f006e 0xbb4622807a805b 0x400f802d1076 0x3a408f8b468103)) (q (w 0x1f34441870d083e 0x15cc12380c5000a 0x21fc07781150222 0xfec3cf81370102) (w 0x20ec17686cf0f76 0xdc4128699005a 0x5c2d8888b00f6 0x1600f8001109e))))) (q (q (q (q (w 0x15ec08080b1021d 0xb60008017000a 0xd4c48283fd071d 0xa7c17481a905ba) (w 0x8c03b40378af6 0xb8a011c017000a 0x4d423d8881182a 0x1eec03e879b0026)) (q (w 0x20ec17682870d9a 0x21fc34b857b0046 0x1401b8825005a 0x60008017003e) (w 0x3941dd8b9f0d89 0x320450182010666 0x247404a8098800b 0x41426384790266))) (q (q (w 0x5e2b180048027 0x13e434383bb07b1 0x33c62b401f89ea 0x1b2423b81b48047) (w 0x13e4343868f00ae 0xd64009402d89ea 0xde35285fe8027 0x11fc0794057862a)) (q (w 0x20ca03bcb4512c2 0x293420b407b85fa 0x19403ec193059a 0x70c139850a80cb) (w 0x46418483410462 0x19f434486a1139a 0x150422e848d0d8a 0x15b42b8830d0666)))) (q (q (w 0x1d9c6608aa506d6 0x24b45e8826109ba 0x1b4c0a0852715da 0x20600088ff06ba) (w 0x32c4738b5300b5 0x12042438bd91646 0x12ac2b88591091a 0x137441a87b5108a)) (q (w 0x162c349405b8a4e 0x18c2dc40858f66 0xc244738c9b032a 0x2f6459185910196) (w 0x13742fa80850956 0x15c42438481091a 0x18e293856d17a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(1,712789),(2,633892403429734745747224961065),(3,8191322699277344890918),(4,100061262823445),(5,1013416031312281672),(6,127008962437172),(7,14631420108),(8,40047658884367435376217030410516209705),(9,72544035679068983934582825),(10,23386713761078068962541182172641661565459701801012),(11,77379185086769346858360873),(12,68916151280407807252758581),(13,42540184403733466463499217897699614742),(15,67103352950408151891894313),(17,50583239565331),(18,1026930678417760310),(19,8154397735417671721012),(22,4665508873080836998306668125544598),(23,1085494519158808759),(24,13423386765),(25,9002857885867223064628),(26,1080969473349263401),(27,53332018692155),(28,123709756547255),(31,33853317532964733885784084),(33,50581561843748),(34,9445732870972123086900),(39,131948912222273),(40,32038895686787773938122796),(41,594280740393613590182222889110),(42,77380144857960215316136109),(43,53332018683957),(44,132506655170695),(45,326708294989176370485209112211135649882144),(47,15033073729),(49,35726917171578701154083841351266672672),(50,5071196681653200426500566030934057),(52,15033073717),(54,963875880622014549),(55,117655261069376),(56,1013428126946582551),(57,1031386441974095889),(59,18777495598734823220406382764077760518),(60,21761550277852453192908804),(61,594266229114323104982488334361),(62,9224371892600592211990),(63,70126220870269782511984775),(64,72543814286558821163376705),(65,1080987620057030839),(66,968380026381041688),(70,72544072586067930839965760),(72,4169428078154121404441),(75,1315888263552598450917794662948722706749923353),(77,51682885427219),(78,1044962122244219081),(79,3726625152293264719880),(80,495452590638030889),(82,8855405535415623516212),(83,14352044306644888641580),(84,1085494519158989001),(85,117655261061184),(86,277328794749613409626547912724),(87,123709421002837),(88,1085495069049102551),(89,18777495616066587974885951313184702470),(91,454916894383153205),(92,9445818439364976762932),(93,62126769381408),(95,132506252337342),(96,12885590077),(97,131955757547605),(99,8892375605649576919233),(107,238718270792998917),(108,34156065577774395903451191),(113,963823652343291959),(115,14351864157159685283844),(118,132506252312766),(120,594281042256061550372703436825),(122,495452588557656105),(123,688330328327469298499432153106),(126,1040453574210543748),(127,9445818456409219014752),(132,105565330776118),(134,549710667369576947114198974489),(142,604184865318429934631098302600),(144,46730922041352),(145,16779059393),(149,37936372719621),(150,72846562326921515114274992),(158,4362412049),(164,486442091774746677),(169,436884902009765913),(170,1085491219684319404),(171,72846562322415717403254985),(175,100609676443681),(177,8486321989517352181782),(178,454917444138770437),(179,1085491218207866941),(180,1130525566757953734),(183,10773348927599370608644),(185,69517145797005297981079607),(189,117653516230721),(190,125905692565556),(191,5192893615154672578546726153412660),(192,125905155432500),(194,1026915284114505769),(195,8892402627247341117606),(199,123151745458241),(205,5704785945),(214,109956867620929),(216,46733271146501),(217,819750800901324841),(220,101717039816745),(226,131954348261448),(229,34088551882790),(230,1315888258235118505832915023888285451572887556),(231,70126146529278156947759125),(233,6510092336),(234,80273342496853),(237,1008923970584100949),(241,105565532897321),(243,8486326468375820378136),(247,160630392985017778083933361772729255264260),(248,123151745458197),(252,1153045214095024288),(253,53330676531248),(254,8892375604550803234868),(255,1564844),(256,9445732821486113579049),(268,4353679326865904705572),(275,72846488364282292471103628),(277,106115557081140),(279,1085494518890438849),(286,391835709717291015),(289,8187912261),(291,47832446869511),(299,123709823779009),(310,9224412491528900444350),(317,1085494519158644788),(319,77379554359468629777588276),(321,68010047270111171421732997),(325,9445813956658553520318),(326,131951194325124),(327,1099002567986733108),(335,12282388532),(338,1085494518890610871),(341,72846562344937014544482356),(343,29140413947945),(345,123709689569481),(347,463909248687333417),(349,9002857885867223318580),(350,9002857885867223187508),(351,9002839868169239298100),(352,9002857882567748780084),(355,1842030526073380910),(356,59379802185749),(357,1040450275608486089),(358,34088551759894),(360,551275048163643787629194193084654450524164),(363,62128044646441),(364,122407133819733020384477188),(365,950360687451996212),(367,72846267147483440243965993),(369,596757225156486567041624891417),(375,454910296508047396),(376,9003042494412235284497),(378,9003096601389707141321),(379,8523260553794293334068),(384,686641072052567967518955442850182695172742986536658976772),(386,292185888093213519860820262916),(387,860287595594170409),(388,32040039506532928642973762),(395,141300197097568),(406,819734300642844704),(407,106115557072948),(413,174826644299830),(415,73753330082212290970853401),(416,3910993502292410744876),(418,12953575596),(419,17613751703668870946134825588492484612),(424,73753367196431244547268616),(427,901254202544546668358113001492),(439,42539961269962619352875096949846646806),(441,262473816140663832514251661334),(442,436884901607145505),(446,33853944789817235360546820),(449,8449626711987856973876),(450,8892294523805867081744),(452,262474421489161483201370275844),(453,32039670540121858879045636),(454,17613751721002449606032802926618099716),(461,216195324518277127),(467,14362787894),(468,33853944663714794848952324),(470,5704785940),(474,633893310124099456719575769129),(478,7248511027),(482,14905446628856175190060),(486,463926289976598566),(487,12027736546106405347334),(489,1080987070301208759),(495,382846103252631577),(497,4353927053983474966569),(498,73753182891143743201976372),(499,77380144848955216427032752),(502,8855085734206575550488),(505,434200),(509,9445746381770670088244),(513,72543961901082843571454004),(516,35737819324436),(518,1153048513099579564),(521,15436791910),(523,495452587550908438),(524,19608263128288952725333379084493987860),(525,4169401057655399088174),(526,9445818460806795624557),(529,9445818439364641030196),(530,454916894383218753),(533,68010084109550075327742128),(535,77380144857962414540718253),(537,4362584112),(538,8892330548751776514072),(540,8892371100950370779329),(541,262472306053471627632427253826),(542,1085489568940482612),(554,508962289404780617),(555,132504104698001),(562,132506655113409),(564,52232104517700),(565,8265109680521260826688),(567,6509994009),(570,106115288719412),(580,1080982120351064196),(581,968380034300379220),(583,436889300593090577),(584,8892371099851530100832),(587,831929559901807477600748306448),(590,62129655373872),(591,604186074354943536044001591337),(593,1013429776952729684),(594,1080987069294493750),(595,4021845122214286106644),(596,2292174757820628414908018500771860),(597,8412152194057900466201),(608,140753663353004),(612,1012670618657168453513076850692),(615,68912350773740464171720729),(623,531478088451285014),(625,51682885550102),(627,127008090284164),(629,348489191548199489154535333897286492471469),(631,6510256193),(644,160631556221815460604252907339026142478340),(647,6778691661),(649,4353918040736436371478),(650,722987209224468274106188791845),(651,73751042776026291164971060),(652,1040455223679312073),(656,56630687965263),(658,121501739794457),(662,123314603042287726832926752),(665,391851654649405465),(668,1085494519158989007),(669,216195324652494855),(671,30240126844950),(674,33853944789819433645621292),(675,1576312652513787964),(676,3172948079714691497988),(677,8707908163813707907122),(678,117660629778493),(688,69822218027972258880102425),(692,144296340790617376876372036646594228043780),(698,1085494518890438832),(716,267427088598958166599828865090),(738,77380144857958566250020956),(747,1000291218965268401521208664102),(753,72539681724985153941946423),(755,1130533264211607716),(757,1085473625685524496),(759,56630687752199),(762,7181353014),(765,35665710034617308832768041),(766,132506251829341),(776,13429734148748914294828),(782,16443547700),(788,132506655138011),(790,106115154231348),(791,262471398990104467996261335084),(796,132506252140716),(797,9002839868169843277876),(811,8191210109287264649254),(815,118210453495860),(829,3910998008641286930471),(853,8449437548706731819060),(859,131948912222229),(874,1751936540138848260),(875,53332018872340),(876,1769950938648330244),(879,1751958533056086060),(880,1823994134176776196),(888,14905446628855839596585),(889,1085495069048840375),(894,3219749),(898,3350821),(901,1040457422434017446),(904,1769972931565568044),(906,1783483730447679532),(907,9445746397715736666272),(908,1819512527466643500),(909,1842030525603495980),(916,14942340130748496445506),(917,3187007),(920,7084297404310278815796),(921,279808000370424893023302664236),(931,3318087),(937,279807395427845694397916512297),(940,8892371097102147199126),(941,3318097),(942,8265141262350749859990),(943,130857119236286),(945,12818481216),(946,3318111),(949,463909248217456662),(963,247720521171632135),(967,423386197419933721),(982,1085494517548261569),(997,436871705521209361),(999,968379483134885942),(1004,531472589483352083),(1006,531458295094239270),(1008,56628540219439),(1010,391843405828882440),(1011,54432000286740),(1023,77378373754336014845083793),(1024,32039928803546090067722265),(1036,454914145604149284),(1047,1103503968993730758),(1059,436871705521192977),(1061,508942496181952553),(1075,120410953269398),(1092,62128782958640),(1107,8187977793),(1113,2150098843603716459575852614696964),(1122,140753462083795),(1123,423386197889835033),(1129,59379802611745),(1131,1153054011261960364),(1137,47832447107091),(1139,17614299395583884019244364937715302404),(1142,118779396995075568186834948),(1144,3689691127350883926025),(1145,262473514794756239832910438404),(1149,262474119257666047147497807878),(1150,144296838723723621971026709771024144056324),(1151,696373),(1152,508942496182009897),(1155,125351909761048),(1156,1013428677844189334),(1160,67075914219597),(1164,132506050896044),(1165,7121289990348647751840),(1169,292756517445353489),(1170,1076416940488450089),(1172,109956867620885),(1174,876636),(1180,454892702644117542),(1181,126450682994709),(1182,30226134187202777844858884),(1184,8412616123095850721344),(1185,14315123789751604518916),(1191,16845750444),(1192,67077793128493),(1193,454914145604223049),(1196,1080989268317151304),(1197,554007629043908630),(1199,140753931976926),(1200,328801260268757017),(1212,4169401049959085973529),(1217,59379802611732),(1220,6174695484),(1224,382843355278901268),(1229,53332622876704),(1231,1130527215958171846),(1232,8275500448898905409603325349347372),(1233,4827785482278566801817606686490711),(1235,122606351818844),(1237,108308070047826),(1248,50581561843732),(1250,3726571094801937383449),(1254,67077793423452),(1256,9445746397715198877729),(1258,4362469401),(1259,8187977788),(1268,5704925204),(1270,436895897998401561),(1273,1126023616330735799),(1274,140754267414711),(1275,9003042556540749717573),(1284,1071983720074371111),(1291,132506655170726),(1292,869295895434641574),(1302,1153058958460068023),(1309,508966136420106257),(1310,1153056210754740407),(1317,3691421721),(1322,56631627399206),(1327,1080943081043664937),(1331,508960088569380905),(1333,1153054010657718444),(1335,3800421130838347161625),(1337,106115355779217),(1339,508929300297359377),(1346,508960089911697440),(1349,2150190453584585897409895756611588),(1350,131399223705648),(1353,14647012062339038109700),(1354,4353927053985890885673),(1355,123314603042287727034376258),(1356,22542136057861),(1357,463926292258414633),(1358,60480052568102),(1359,19042611016973841802141704),(1362,508942496047636512),(1366,13429734148748914237484),(1370,77379554490089514397335697),(1371,118478862856832460708495401),(1372,531458844581371923),(1375,3800358072196287201305),(1377,53332421550148),(1378,508963389520388169),(1380,8191322747111268819079),(1381,8188166241),(1383,132506654875825),(1392,3910998008641286946860),(1393,53332018855968),(1394,277330607695589446404865884176),(1398,6174548027),(1400,753723),(1401,1071983720276877513),(1402,7121289990349184696480),(1408,6174416941),(1412,73753182900152593737654468),(1413,144296839433610434885571216589253932892164),(1415,105014568083478),(1417,999917878961684551),(1425,382828510462550021),(1434,62129789771824),(1437,1085494518689046718),(1439,1085494518957662409),(1442,360328107062009881),(1447,328785314934104084),(1448,4353927053985891082313),(1449,247720521641435143),(1450,4362469408),(1451,22542538678277),(1452,140750239948895),(1453,6107603012),(1461,110620881945344067928195118),(1464,9445732866023918813356),(1465,83014805782536),(1466,999917328870326343),(1468,9445746397716005175441),(1472,16845209692),(1479,7969916788280344584325),(1488,486445391383535689),(1492,5704925209),(1505,50581897322528),(1509,67),(1510,53327991848980),(1511,53332018405398),(1512,6510256195),(1514,53332018757657),(1516,262471096758649569834780794900),(1518,77380144799411771899830473),(1519,3910998008641085620268),(1521,1153058959735447774),(1525,140753462108350),(1528,9445602261634255159359),(1529,1153045214162190481),(1530,7584055341),(1535,17614137148688570892724093505833017390),(1545,35737819324452),(1548,1049465172316979241),(1550,999917878962077875),(1566,508967237810921513),(1570,123709488111800),(1572,53332018757692),(1579,50583239294995),(1583,8781650096413811916950),(1586,50583239622676),(1587,391847256133115929),(1590,55531444805705),(1595,59380138156052),(1599,463901001410486280),(1600,463904850171043881),(1606,1040455223410835657),(1607,5704744980),(1608,216195324652494865),(1611,436884902143983641),(1613,7248502869),(1614,140753462108223),(1617,328789163828871193),(1619,67077793349709),(1620,14832058428),(1621,62128111853641),(1625,3959857188),(1627,2150098845719447346883892655210500),(1628,88255274414892394825711620),(1632,53332018831392),(1634,722987208006830026910370938884),(1639,26391030702085),(1640,508966136890007593),(1645,132506655170758),(1648,896276805898919977),(1651,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x18e031865f1059 0x2a741e686a50e65 0x21e49688f3139a 0x2d4023810b00f1) (w 0x191420b80f518fe 0x2d5c0438c9b0c7e 0x64c00386d709aa 0x121c2468bcb0a4e)) (q (w 0x16442b440478926 0x2f645918b530196 0x24b402387c30956 0x15c422e848d090e) (w 0x137402d80630ada 0x4ec3da40478a4e 0x212031c04700b7 0x18c02380798276))) (q (q (w 0x21600088ff0102 0x1b5c1a7811b0cad 0x149c3e18193000e 0x11c03180850276) (w 0x158c04088ff0002 0x136c3228752808f 0x18e246852718ee 0x1f042c6861d1611)) (q (w 0x326c1cb86010c06 0x121c3dc830916b6 0x15b42b8845d091a 0x149c26e8bcb0f8a) (w 0x1292040c8ff008e 0x18045a985a50baa 0x2d6c64d88e7072e 0x15b45ec83090196)))) (q (q (q (w 0x12042438b23125a 0x16442c6861d091a 0x15842558bcb0ae2 0x426e88ff0102) (w 0x18a040c0470a4e 0x18e24086d70986 0x2165ad89f71935 0x119c23489f70c8d)) (q (w 0x2072042c0850612 0x1e4043c7b50ac2 0x11c04084dd06ea 0x26aa03cc00111fe) (w 0x6cc01d807f0716 0x17540c4863716ae 0xb14496870b15e6 0x139c0c080848077))) (q (q (w 0x13741f48cab0a06 0x6ca03fc61d0b1a 0x187c31b83ed1592 0x1fc3dc870b15e6) (w 0xd3c4968bd1026a 0x1e4162814100b6 0x23fc02380810ad6 0x234a02dc5270002)) (q (w 0x149c02d87c10c06 0x180c164405b8102 0x1ee43c6803b0f82 0x1204243849300c6) (w 0x149c02d847b091a 0x11c04080790002 0xec09d80808077 0xd741e9403b8ac6))))) (q (q (q (q (w 0x11c32f883e808f 0x1c5d4405b9052 0x1efc02d80638326 0xec00088ff1136) (w 0x1b2458785d080b7 0x139a03cc68b0d0e 0x16b42ea81810a06 0x22642c6861d0a96)) (q (w 0x136c4e68601072e 0x14d433c86711306 0x23fc02d81f113d2 0x267a01dc5630076) (w 0x15443b5807d0776 0x16e2a8801f01ca 0x103203fc08d1039 0x4344214081868a))) (q (q (w 0x11543e04085906a 0x1ecc3dc800d0a6a 0x20741a780528113 0x2d3c089813901ca) (w 0x1ecc411800900ea 0x154400980008117 0x13f408640138076 0x2f2c3d9882d0116)) (q (w 0xec2a880010026 0xa3c3ff87948027 0x163430e86cf069e 0x1fc18684bf026e) (w 0x323c4f48b4f004a 0x2240048823075a 0x401d88ff0026 0x960af80ba8013)))) (q (q (q (w 0x24012865f00fd 0x23fc01d80130002 0xc340af8aa48013 0xac15f82c103c6) (w 0x102c02581d50052 0x3c03f857d089e 0x242441784cd0566 0x146416586cf183a)) (q (w 0x13f40fc83d7191a 0x23fc00080130012 0x1e32004c03b0aa2 0x187417886a914e6) (w 0xccc3e086c506fe 0x1f0c3dc83b5158a 0x1b3c00086990aa2 0x4c29a80448027))) (q (q (w 0x1f0c06c87b48027 0x20e2012cbcb0f8a 0x940cd88430122 0x1b3c2a88012804b) (w 0x2dcc0294013804a 0x14c07284168113 0xed419986c70c3e 0x222029c6990aa2)) (q (w 0x21dc49d8075069e 0x94367801300a6 0x401d800911fe 0x229c072895a8027) (w 0x1f0c3da8193003e 0x16c0cd8842803f 0x13f40fc86cf003e 0x2434c85510026)))))) (q (q (q (q (q (w 0x241a009c0010076 0x7e1318a3b00e6 0xd1a012c34f04fd 0x323c19b80cd01ba) (w 0x2bc413083231202 0x202029c53517ea 0x14c3da86cf004a 0x1f143dc801f0f1a)) (q (w 0x1c200fc0010aa2 0x66c5d4811301e2 0x4c00f807501aa 0x2416288ff0076) (w 0x66c41c40538002 0x4c00f805300e3 0x14e47f803b0012 0x130c0728b7500ed))) (q (q (w 0x44c4968c57097e 0x35429a8ba90f0e 0xf92039c55100ea 0x25641cb858d0c3a) (w 0x14d44c184db0c02 0x1b3c04080731252 0x242a8801f00a6 0x23fc01d80130002)) (q (w 0xa401582da803f 0x113c205804b051a 0xacc00781e30afa 0xb2c36784f9099a) (w 0x7e41eb8c8d0a32 0xb14009801f09fa 0x154447f80010012 0x2ec3da40098076)))) (q (q (q (w 0x1c200fc1350027 0x2400f813507be 0x2401d814f0002 0x4d40098000803f) (w 0x2ec04240138012 0x13f400481350aa2 0x401d8013003e 0xa0c24481e28053)) (q (w 0x454062805d057a 0x3c18680e50222 0x2a9427c8c1d105e 0x1fc1eb85190596) (w 0x4d42a888ff0052 0x4c00f84fd0012 0x612015c0010076 0x17416d863b0506))) (q (q (w 0x3940888115018a 0x307441785d5001e 0x323428c82cb09f2 0x78c01483d7013a) (w 0x23fc009802b058a 0x2409a85510002 0x4e01d801f09fa 0x2dc433e832f0065)) (q (w 0x53c009401f814a 0x21f2004c03b0012 0x15c2009c8a113da 0x2f54262803d127a) (w 0x1b5c5e681170a52 0x164400983e90d6e 0x13743e484ab1646 0x20cc0af80011142))))) (q (q (q (q (w 0x178c47f80091092 0x2445088b110d6 0x1f2432f807a8027 0x21ac47f88a10026) (w 0x13a009c0091162 0x11d400f40298012 0xa4424831713e6 0x159400488ff053e)) (q (w 0x16a00fc0130aa2 0x13c424402989fa 0x18c3e4402b8012 0x9fc09087aa8067) (w 0xcc4578081069e 0xc5c0e287c900ea 0x154400f88330056 0x400480130aca))) (q (q (w 0x14a4400400991fe 0x2a143de81db1112 0x2234449826102be 0x4e0008003104e) (w 0x18b43de80e5179d 0x4c001888d107a 0xc00488ff104e 0x24071888c8027)) (q (w 0x1ef2009c0130006 0x20f40cd80030012 0x240018013015e 0x2092004c0090186) (w 0xb2009c009008e 0x2c4c4bc401f8a06 0x1eec440886f0a06 0xb600480688057)))) (q (q (q (w 0x2094009883b0cbe 0xb5c44540138012 0x20ea019c0090002 0x2441280330106) (w 0x30453340138026 0x2204000888b06ba 0x4ec08a403b8012 0xac03a80e5008f)) (q (w 0x22043dd856310de 0xae00480011116 0x39431f8ce109f5 0x4ec35881110ae2) (w 0x19429786870d42 0x158c423879f0296 0x4c44087bb069e 0xec41d80011116))) (q (q (w 0x32e2025c009110a 0x2d5c073810b0df6 0x2f7c3058aca809f 0xb4c31186a10532) (w 0x13c0b1807d059a 0x221c44281930096 0x164434c82c5109e 0x137401684ab0ac6)) (q (w 0x222c00988810f76 0xee004803b0002 0x134433811d001d 0x18d431b81b30206) (w 0x2bcc38585d50b1a 0x1874015803b07ae 0x22043dd802d0956 0xb1426e80090002))))))) (q (q (q (q (q (q (w 0x3241c6402b8026 0x20ec130884b0812 0xa4c1578887188a 0x3941b988828077) (w 0xf5c04e89090baa 0x21bc27e805b110a 0xac42788870076 0x1eec06b82c50372)) (q (w 0x400982931116 0x9c1bf403b8012 0xcfc2518a730b02 0xd3c33e86a70d52) (w 0x20ec367814f0246 0xec01585510066 0x9e00487bb0002 0x1e430180351519))) (q (q (w 0x3944418123171e 0x24242ea8687001e 0x323428c82cb01fa 0x16c44283d7013a) (w 0x1544013886f09fa 0x2444580130056 0x30f466240138002 0xb1c66782350462)) (q (w 0x14b425483210e0a 0x98464b814702a6 0x246c186841a804f 0x12a2015c84f0452) (w 0x100a01ac0c50276 0x2bd201dc4750d56 0x92c0a5802b0456 0xd401d815b0386)))) (q (q (q (w 0x3940c487cb0f3e 0xd2c316847505ba 0x1eec013883b053e 0x4c43f8881005a) (w 0x4443884f1116 0x159c653402b8012 0x1ac05983890ce6 0x29bc3c788e305a6)) (q (w 0x137c0c985ef18fe 0x238a01ac69701de 0x8f408a80b3037a 0x221c000813b01de) (w 0x220443f888b109e 0xac41287bb0026 0x23ec264403b8012 0x12e2408487152e))) (q (q (w 0x14bc1828af117bd 0x1ac025864d0c16 0x724651839b0316 0x137c01a803b0386) (w 0xb4013869701de 0xac4128887109e 0x4c43f87bb1116 0xd600480011102)) (q (w 0xb34169829917bd 0xec0df80468077 0x3bc01a825104b2 0x1eec013802b104a) (w 0x213c4438881005a 0x21fc34b80011116 0x1eea013c0090026 0xb64ea802b8012))))) (q (q (q (q (w 0x28b455a86a11951 0xd601386cf0026 0xd4354830d0ffd 0xd2c01386cf145a) (w 0x179c20285a6806b 0x11ec300815b0b06 0x192453b886f1106 0x1e7c19f8b350c96)) (q (w 0x19f434280350c3e 0x155c091814f17d6 0xb441d86cf0696 0x244458027104a) (w 0xac525802b0002 0x5442ab8034805b 0xb4130883b14be 0x2401380011116))) (q (q (w 0x6e45f88c66806b 0x1b3c3dd8035104a 0x98452f883b02a2 0x21fc013802d0496) (w 0x4004888b0026 0x1ae421d84e4805b 0x19c43518cd1093a 0x98419089510c16)) (q (w 0xee4448546806b 0x6243cf8a5f1921 0x1b3c23a8a1907f6 0x209414f80331076) (w 0xb400080270012 0x333c3f240338056 0x1d454f404780d6 0x222401d83cf06c2)))) (q (q (q (w 0x644459809b0fb2 0x1d1c19a82610326 0x3bc01a83c50eca 0x71c12386e08077) (w 0xd41e2803b11c6 0x1a5c130804701de 0x98401a8047060a 0xe0a01ac0ef0d2e)) (q (w 0x163412b8081089e 0x58c441847b0516 0x2fac30f8b350c96 0x3bc162802d0aae) (w 0xcc01a883b0d9e 0x4c43f85650056 0x4443884f1116 0xb619980270012))) (q (q (w 0x182c0c9877d16d5 0x118402486d903d6 0x231c55c8305059a 0x221c023802d0a66) (w 0x44458697109e 0x4c43f803301de 0x2bc2016c02b0012 0x2f7c2ab8b790a36)) (q (w 0x297c12c82510d9e 0xcc01a883b005a 0x4c43f85650056 0x4443884f1116) (w 0x1f92013c0270012 0x9c182806b01a2 0xcc077802d04b2 0x21fc34b88870056)))))) (q (q (q (q (q (w 0x4004888b0026 0x38409589908013 0x2a444c401382c2 0x1c14662402790e6) (w 0x11741a089a10462 0x266c2c883211982 0x54c0a38b2315c6 0x2bb45e885f5099e)) (q (w 0xfc41d4402b8a4e 0x71c5618c9b003a 0x117411883090386 0x2f0c660856d0682) (w 0xac3d9815f0ae2 0x2431e8bd115da 0x13742fa85270002 0x57c5aa402b91fe))) (q (q (w 0x23fc01583a7005b 0xac01688288057 0x269c211402b91fe 0xb600486cd087a) (w 0x11409d84570659 0x20742b187b30d9a 0x5ba019c0090002 0x71c32b820d00d6)) (q (w 0x210c2c881890386 0x158c2b084ab0e62 0xcc01687b50f9e 0x23fc01ac4dd0002) (w 0xccc19d872d0dfa 0x18f405585270056 0x223201dc02b0012 0x20fc366800301fe)))) (q (q (q (w 0xae004802b0076 0x312415784430a89 0xc7414980b70292 0x11e05389428077) (w 0x149c6248aad0d71 0xf340b283008093 0x28454d858914aa 0x2adc023404b8326)) (q (w 0x13619b83350e22 0x152406d8075007d 0x71c0118ce7007a 0x8c15788b30a7e) (w 0x2f2c673829300ae 0x86201ec527125a 0xdf436f87050a2a 0x19cc35287750ef2))) (q (q (w 0x12435c8989199e 0x24b463286b51892 0x31da01fc6990a4e 0x125a029c52706ae) (w 0x1b541688cc100c2 0x1de402980cd0236 0x1bec38187050eb6 0x19ec0e181c702de)) (q (w 0xbe4293892d1796 0x333c26d403f807e 0x8645ef40538256 0x1ae433986a50b2e) (w 0x149c49686b51892 0x129c63b405b8d32 0x2d4169405d8a4e 0x165c56140618536))))) (q (q (q (q (w 0x15c422e85990612 0x70c02e811b1336 0xfc287805b0cf6 0x14c01e892d1796) (w 0x33436c403d8a4e 0x70c0c8833d0e5a 0x2f2c63286b9041e 0x7ac0f6852700a6)) (q (w 0x136a01ec03d0656 0xfe2938c7706fa 0x2431e84dd0079 0x2ac0e9802b0002) (w 0xf6004863d03a6 0x9b430f8a951135 0x16e350866f0d92 0x1ad435985310a89))) (q (q (w 0x158c02d89d680bb 0x4199803d06ba 0x2234191802b0d32 0x3fa015c003007a) (w 0xac41f40638d9a 0xf4001888d00c6 0x274435a402b8012 0x12b4191803d86da)) (q (w 0x1b1435086a7001e 0x19605f86cb0aa2 0x1a619980090056 0x12b4350854d0079) (w 0xccc2ab80ed13ea 0xac00486cb0006 0xc034882706ba 0x1dd4395833a807b)))) (q (q (q (w 0x10dc31e86b30c22 0xc6018822680d3 0x20ac40e82f50bce 0x1ae30b86850cfa) (w 0x243da83f30869 0x210417a883880e3 0x1ac03880750016 0x8c40e181c702b6)) (q (w 0x1a418682f900a2 0x1a84342867d0bea 0x2fc36286a7001e 0xccc365855114d6) (w 0xc004863d00de 0x1a6000802b007a 0x2a7441680b91085 0xbe402882311272))) (q (q (w 0x1a429a86b5061a 0x1a8430f85f50002 0x1544363862b0d8a 0x18f403783330d96) (w 0xac01e80030012 0x1460328008807b 0x7447e8409008d 0x2840e180410cee)) (q (w 0x31fc0c982010b6e 0x2fac30f862b0826 0xccc02888930aae 0x1a645e580090d96) (w 0x5f415d401d8002 0x210c42081e3000a 0x5f40184005858a 0xc630b8c190706)))))))) (q (q (q (q (q (q (q (w 0xc401482f51145 0xa04333837b0372 0xb144eb830d000a 0x1a1433e80010d32) (w 0x1b1c31586a10d12 0x1a9c0078617095a 0x154453580bf0d8a 0x1b2c001863d00de)) (q (w 0xa040b340058012 0x28429a88430d6a 0x187c3508a6b0002 0x154436286c70c56) (w 0x1b2c001863d00de 0x74002c0050012 0xccc0158003007a 0x1b2c2a88a6a803b))) (q (q (w 0x741028638807b 0x1b2020c0090056 0x104c0c981c3041e 0x1041d3855711ae) (w 0x74102803d015e 0xccc01580030d96 0x10cc00ec0090002 0x90c47885ba8057)) (q (w 0x135c26d86710cea 0x70c0e38657055a 0x4c02b8a8b1272 0x4e34a85270046) (w 0x1c0c0c4853b05b1 0x1ed43e780350e62 0x17d4000801300a6 0x4e29388350006)))) (q (q (q (w 0x174c50b8601093d 0x2400080190d62 0x15843da40198a4e 0x19f43508b3f0032) (w 0x210c315826d0ebe 0x441f881d0026 0x4e01580030012 0x149c47f802d0065)) (q (w 0x2400986cd01fe 0x317a009c5630056 0xb3430f83bb01ca 0x660c983e3056e) (w 0x72c02b80231165 0x8e293892d1796 0x3c17a803103f9 0x19f434286a70956))) (q (q (w 0x1b1c36287c30c62 0x210c3668919008a 0x145a018c0090002 0x21044a082ef02b6) (w 0x1ad435886010556 0x19f434486a11072 0x18ac59d826d0eb2 0xc1407280230062)) (q (w 0x11ac293892d00a6 0xc004863d0032 0xac34c8001058a 0x11aa009c01d0026) (w 0x666738c810046 0x4a01ac063107d 0xd6440e40138ac6 0x10cc022c34f0083))))) (q (q (q (q (w 0x1960098047803a 0x16650b8059060d 0x244426a859711e1 0x27a40668673077a) (w 0xadc16781c3000e 0x149c34c8c7f0326 0x1a61a78842800f 0x1ae36688c50eb9)) (q (w 0x3dc16788ed0de9 0x136c26a80b50cf2 0x1d64255806b1282 0x1c034862b00b2) (w 0xb145e580030012 0x1a6400e852700a6 0xc142b180e50002 0x149c00c892d00a6))) (q (q (w 0x4c00e80090c7a 0xac03286990002 0x1e004802b006a 0x1c03781fb1119) (w 0xc00e80090c7a 0x7418f8366800f 0xc9c0214013800e 0x66000815d0a4e)) (q (w 0x2431e803500dd 0x83432b40438006 0x210c39881890386 0xb404387cf0ac6) (w 0x6429380010066 0x2431e806f0086 0x6600380130006 0x81400c83450081)))) (q (q (q (w 0xaba00cc013000e 0x84c35840418526 0x9b401840438d6a 0x158c018c0091232) (w 0x149c004863d00de 0x1a84167819303fe 0x149c02080430ce6 0x4c0038205003a)) (q (w 0x6434c80010006 0x18f4009806f006a 0x1422003c0030012 0x3540298c570cea) (w 0x1a5429a8ba915e2 0x8142fa88351086 0x18ac038861f007a 0x1bc2a886cb0d8e))) (q (q (w 0x400480030c7a 0xcb2009c0070056 0xcbc13f837f026a 0x23fc009843d0502) (w 0x1544365803d0002 0xc31e802b00de 0x4e0238009000e 0x662a884350f69)) (q (w 0x1d44b08a09038d 0x16441c89410f6a 0x1a143158157058a 0xed4002806917c6) (w 0x7400980010d32 0x18f4015806f0aa2 0x2400386cb0006 0x2b3c1a684ea807b)))))) (q (q (q (q (q (w 0x18ac314803d068a 0x1a641da800500d2 0xac0378013058a 0x400180070d96) (w 0x1e00e80090c7a 0x1512009c6f305ed 0x31a00ec3bd1222 0x14c4056402b8c26)) (q (w 0x125c23e89a0807b 0x1241b28cc10ae2 0x1b7c38d875b0eea 0x2f442938aed0e32) (w 0x93412a818f0087 0x97c004863d0b22 0xc2fa80070002 0x35454c803e808f))) (q (q (w 0x1f3c00f83e90276 0xcc01687b50ac6 0x2c04004863d0002 0x11c293859111fe) (w 0xd40238045000e 0x125a00fc009008e 0x1094378875b0282 0xce0218aed0a1e)) (q (w 0x97c00185f50a4e 0x63c01fc255049a 0x1c004863d0002 0x149c01687b4808b) (w 0xb647f84ab0f66 0x11401a80030002 0x125a00fc009003e 0x133c0f3875b084a)))) (q (q (q (w 0x164405b850f0de2 0x954293804315da 0xe9c446825f049a 0xc2fa801f00de) (w 0x1c004863d0002 0x8b401d8bde803f 0x24b467380570046 0xca011c5271602)) (q (w 0x2c04496825f049a 0xa6400e40338a4e 0xda00ec6730cf2 0x741678bdf15c2) (w 0x2c0449681930fc2 0x5ca01ac6990a4e 0x7bc4a940379796 0x1624255804b02ca))) (q (q (w 0x1f8401a85910a1e 0x8c27780370326 0x2431e8527125a 0x434c8bcb000e) (w 0x158c02d40358006 0xccc19a835f00ba 0x7201bc83f04aa 0xb3c23182990c5e)) (q (w 0x2f2c01b83e3056e 0x9543f08193113a 0x31b4394401d907e 0x742878a9b0096) (w 0x64c3f0883f0bae 0x227444d888d00c6 0x2431e8003006a 0x7c34c8bcb000e))))) (q (q (q (q (w 0x11ec096401d8002 0x15042ac856b001e 0xaac015881c803f 0x16442e988ff0026) (w 0xfc037801d0c56 0x2431e8001000e 0x401f802d0006 0xc00380090c7a)) (q (w 0x18045c080308027 0x16413d82ab003e 0x16c412585d30a72 0xb14293801d0c56) (w 0x4c011803300de 0x2431e8001000e 0x8b4572401f8006 0x6ec33c87dd059e))) (q (q (w 0x20644a98c49091e 0x31a015c527073e 0x1ed43dc87ad0bb2 0x7c25587c10056) (w 0x24b4580803300de 0x149c00986990046 0x1c004863d0002 0x32da009c003003a)) (q (w 0xfd40e080671966 0x270200fc0cf039e 0xc740d8801f007a 0x336c00680270776) (w 0x227442b85910ba6 0x18f42358255049a 0x70404f400d8b62 0xe7c40c8c6d17fe)))) (q (q (q (w 0x2cfa00fc50f049a 0x14d400f88730922 0x215c003800d1132 0x2431e846b113a) (w 0x4c446801d0b62 0x9b2006c0010006 0x184c00786a70ab2 0x18ac29c80590556)) (q (w 0x180454985128047 0x161c33081650f7e 0x61c59f84b70312 0x7c38a88730bb2) (w 0x8c44c853515da 0x34414869911fe 0x97c12682550f46 0x2274446846b00c6))) (q (q (w 0x4001801310ae 0x16c4003824b0c7a 0x36004801d0c56 0xfa45d08c190839) (w 0x18a427540138b22 0x760fb86cb0c56 0x1e32011c61507cd 0x1a8402e40278336)) (q (w 0x1b1429a8af10646 0x954126863d06b2 0x1b2c1ae81090aa2 0x40068009000e) (w 0x2f2c29a801e8057 0x9a00fc001000e 0x6b425984fd17e6 0x97c00486cb003e))))))) (q (q (q (q (q (q (w 0xc2fa80070002 0x195a00fc02b001a 0xcd41af83bf0c5e 0x64c1da82010666) (w 0x95412687c30f8a 0x66c34c8bcb0aa2 0x400f80090d96 0x1ee2013c00d000e)) (q (w 0x9c0cd87c30052 0x9e000800d003e 0x3c25685350b89 0x253c12085d107ba) (w 0x2f8c00e86c70d0a 0x92c013862b0c52 0x154400380090d96 0x7e00f82c5001a))) (q (q (w 0x7e00f800302f5 0x1bc47f81210031 0x3400f80030c7a 0x23fc00c80750012) (w 0xc31e806f0002 0x9e004800d003e 0xae3cb843d0f29 0x1b2c40e80251231)) (q (w 0x154447f80270056 0x34001863d00de 0x2d42012c009003e 0x14d406a84190fce) (w 0x4c420842f0c3e 0x55421e88430d2a 0x9c01584b9004a 0x154436580070496)))) (q (q (q (w 0x447f80190bea 0x7c001863d00de 0xcb2009c009001a 0x208c0fc813502a2) (w 0x1bc00086cb103a 0xc004863d003e 0x13145854025801a 0x14944208af11646)) (q (w 0x2f7401181350a36 0x20d4421883903f2 0x940aa800b040a 0x17d447f80190026) (w 0x154436580070496 0x2431e801f00de 0x4e000800d0006 0x1b2c1da83330009))) (q (q (w 0x2431e801f00de 0x1a64000800d0006 0x6403480048033 0x16009800d003e) (w 0x1b1c1a5801d1231 0x4e36585510c56 0x18f403785510549 0x7c004800d0006)) (q (w 0x1ed41dd89608033 0x744a782410ba2 0x4c41c89410032 0x2f8c36385d30d0a) (w 0x92c31580b10aea 0x154400086cb000e 0x2431e801f00de 0xe002800d0006))))) (q (q (q (q (w 0x84026400580be 0x1e7a003cabf169e 0x30409e86b50bfa 0x1b2c1ae89f50d42) (w 0xc00480050002 0x2492006c003104a 0x5840308beb039a 0x304c02084090666)) (q (w 0x213c44382931902 0x2400286cb0006 0x400681930d32 0x1441b180068033) (w 0x21bc19982050f76 0x18f401483b50982 0xc34c8019110e 0x3400480050d96))) (q (q (w 0x187c64e40078002 0x1eec0778417059a 0xc0c9800710fe 0x400480050d96) (w 0xc742fd4007801a 0x85c10a82ba8033 0x18ac4af801d03c6 0x1b2c2ab8be30d12)) (q (w 0x248c2ec8384803b 0x21fc3dd80ef05c6 0x235c1998019003a 0x2214315855717d6) (w 0x341628699000e 0x1594000835d0006 0x1600480050d96 0xccc1dd81690d89)))) (q (q (q (w 0x42a883b50402 0x1e34c80090d96 0x10f421181270c59 0x2436687bb08de) (w 0xc002883b1102 0x13c42385ea801b 0x12ac19785910036 0x137424587bb002e)) (q (w 0x24366884f0c7a 0xc002883b0d2a 0x2d6200cc0010326 0x3bc3c78417069e) (w 0x64c00c887f0f76 0x1b34442800d104a 0x4002883b0012 0x22006c0031102))) (q (q (w 0xc002883b08ca 0x1d8a00cc00d0ac6 0x138a00dc003000a 0x1504342878f1412) (w 0x3bc00d8b3b0d86 0x20ec36688250f76 0x24006862b000a 0x6e001801910fe)) (q (w 0x1eec03a89c506a1 0x1a2443789a30312 0x220c2ec85410d0a 0x1bcc51e8b3b0d86) (w 0x21fc00d834b005e 0x1b34006862b0032 0xc002883b0012 0xa04215400d8002)))))) (q (q (q (q (w 0x122c16f832f0666 0x18f40038017076a 0x1441d80090d9a 0x400188850d2a) (w 0x21fc077836e800f 0x20940c987bb000e 0x20ec44280090d9a 0xc002800d0002)) (q (w 0x5541408010800f 0x3c36684ad02fe 0x4601c834b017e 0x1c5c09a80d3169d) (w 0x2d1429080970a82 0x4443f85010786 0x10dc256817f0f76 0xe41f480bf001e))) (q (q (w 0x1a54003800b0696 0x213c443863d110a 0x441d80090d9a 0x1e0018005001a) (w 0xdcc5f580150689 0x221c41287bb01de 0x18a431586cd109e 0x4c21c888310fe)) (q (w 0x24003822f159e 0xc002883b001a 0x6bc4a740018002 0x1a1434480551346) (w 0x2cec361800f0a82 0x21fc000834b017e 0x18ac56786290026 0x24366800d000e)))) (w 0x180051076 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h60 h62 h64 h76 h79 h81 h106 h123 h126 h127 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1073 85),Z1848,Z2753⟩,⟨⟨Z177,(R Z4115 u106 106),Z177,Z177⟩,Z1223,Z2019,(R u121 Z2933 121)⟩,⟨(R u79 Z555 79),(R u21 Z1462 21),(R (R (R Z2273 u76 76) u106 106) u124 124),Z3493⟩,⟨Z929,Z1657,Z2485,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),Z2812⟩,⟨⟨(R Z374 u136 136),Z4137,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u121 Z1268 121),Z2045,Z3105⟩,⟨(R (R u14 Z693 14) u142 142),(R u62 Z1515 62),(R u62 Z2335 62),Z3547⟩,⟨Z967,Z1727,Z2574,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4071,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1166 85),(R u37 Z1910 37),Z2863⟩,⟨(R u65 Z447 65),Z1339,(R u57 Z2067 57),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R u14 Z793 14),(R (R Z1579 u15 15) u63 63),Z2382,Z3644⟩,⟨Z1001,Z1772,Z2627,(R Z3932 u76 76)⟩⟩,⟨⟨⟨Z147,Z4090,Z147,Z147⟩,Z1200,(R u37 Z1969 37),Z2908⟩,⟨Z479,(R Z1391 u123 123),(R (R Z2191 u44 44) u171 171),Z3325⟩,⟨Z897,Z1609,(R u79 Z2426 79),Z3752⟩,⟨Z1037,Z1813,Z2686,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1078 21),Z1865,(R u62 Z2767 62)⟩,⟨⟨Z186,(R Z4119 u106 106),Z186,Z186⟩,Z1227,Z2026,(R u121 Z2941 121)⟩,⟨Z566,(R u85 Z1493 85),(R u37 Z2284 37),Z3500⟩,⟨Z936,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u101 Z1892 101),(R Z2832 u63 63)⟩,⟨⟨Z400,Z4144,Z400,Z400⟩,(R u121 Z1280 121),Z2049,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u79 Z761 79),(R u62 (R u14 Z1519 14) 62),(R u14 Z2342 14),Z3560⟩,⟨Z971,Z1734,Z2590,Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4075,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z462,Z1355,(R u57 Z2080 57),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z797,(R u79 Z1585 79),(R (R Z2408 u15 15) u63 63),Z3651⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1782,(R Z2641 u123 123),(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z152,Z4094,Z152,Z152⟩,Z1204,(R u37 Z1973 37),(R u57 Z2919 57)⟩,⟨Z516,Z1422,(R (R Z2195 u44 44) u171 171),Z3351⟩,⟨Z903,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2444,Z3757⟩,⟨Z1041,Z1818,(R Z2697 u124 124),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1084 21),Z1869,Z2776⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4126,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1235,Z2030,(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u62 Z1504 62),(R Z2299 u173 173),Z3517⟩,⟨Z944,(R u101 (R u65 Z1698 65) 101),Z2541,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4060,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R u101 Z1898 101),(R u127 Z2840 127)⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2053,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z774 79),(R (R Z1550 u78 78) u126 126),(R u62 Z2346 62),Z3612⟩,⟨Z982,Z1751,Z2594,(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4082 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u101 Z1937 101),Z2887⟩,⟨(R u14 Z470 14),(R (R Z1364 u28 28) u155 155),(R Z2112 u106 106),Z3310⟩,⟨Z823,(R u79 Z1591 79),(R u127 Z2414 127),Z3668⟩,⟨Z1020,Z1791,(R Z2646 u123 123),Z3987⟩⟩,⟨⟨⟨Z159,Z4104,Z159,Z159⟩,Z1215,(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨Z528,(R (R Z1444 u76 76) u124 124),Z2214,Z3382⟩,⟨Z920,Z1644,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u21 Z1050 21),Z1831,(R u37 (R u21 Z2710 21) 37),Z4021⟩⟩⟩,⟨⟨⟨⟨Z35,Z4045,Z35,Z35⟩,(R u85 Z1105 85),(R u37 Z1879 37),Z2798⟩,⟨⟨(R Z349 u69 69),Z4133,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),Z2035,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z677 14),Z1511,(R u101 Z2320 101),Z3524⟩,⟨Z956,Z1723,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3904⟩⟩,⟨⟨⟨Z87,Z4067,Z87,Z87⟩,(R u85 Z1156 85),(R u37 Z1906 37),Z2851⟩,⟨(R u1 Z421 1),Z1335,Z2057,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u14 Z789 14),(R Z1575 u63 63),(R (R Z2376 u106 106) u126 126),Z3635⟩,⟨Z989,(R Z1763 u106 106),(R (R Z2617 u52 52) u179 179),(R Z3928 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1195,Z1958,Z2903⟩,⟨Z474,Z1373,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u21 (R u1 Z849 1) 21),(R u127 (R u79 Z1598 79) 127),(R u127 Z2420 127),Z3691⟩,⟨Z1030,Z1800,Z2679,(R Z3995 u106 106)⟩⟩,⟨⟨⟨Z163,Z4108,Z163,Z163⟩,Z1219,(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),(R Z2221 u123 123),Z3428⟩,⟨Z924,Z1653,Z2480,Z3817⟩,⟨(R u85 Z1062 85),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u101 (R u85 Z2736 85) 101),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4034,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1854,(R u62 Z2764 62)⟩,⟨⟨Z179,(R Z4116 u106 106),Z179,Z179⟩,Z1224,Z2022,(R u121 Z2934 121)⟩,⟨(R u79 Z556 79),(R u85 Z1475 85),(R (R (R Z2275 u76 76) u106 106) u124 124),Z3495⟩,⟨(R Z930 u81 81),Z1658,Z2486,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4053,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),(R u101 Z1889 101),Z2813⟩,⟨⟨(R Z377 u136 136),Z4141,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u121 Z1271 121),Z2046,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R (R u14 Z695 14) u142 142),(R u62 (R u14 Z1516 14) 62),(R u14 Z2336 14),Z3550⟩,⟨Z968,Z1728,Z2583,Z3909⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4072,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1167 85),(R u37 Z1911 37),Z2869⟩,⟨(R u65 Z450 65),Z1340,(R u57 Z2070 57),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z794,Z1580,Z2383,Z3645⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1773,Z2630,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z149,Z4091,Z149,Z149⟩,Z1201,(R u37 Z1970 37),Z2909⟩,⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z1392 u123 123),(R (R Z2192 u44 44) u171 171),Z3326⟩,⟨Z898,Z1614,(R u127 (R u79 Z2427 79) 127),Z3754⟩,⟨Z1038,Z1814,Z2689,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z1866,(R u62 Z2768 62)⟩,⟨⟨(R Z189 u76 76),(R Z4120 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1228,Z2027,(R u121 Z2942 121)⟩,⟨Z567,Z1496,(R u37 Z2287 37),Z3501⟩,⟨Z941,(R u37 (R u1 Z1677 1) 37),Z2511,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4057,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1130 21),(R u101 Z1894 101),(R u127 Z2837 127)⟩,⟨⟨Z401,Z4148,Z401,Z401⟩,Z1288,Z2050,(R u121 Z3150 121)⟩,⟨(R u79 Z765 79),(R u62 (R u14 Z1520 14) 62),(R u62 Z2343 62),Z3606⟩,⟨Z972,Z1735,Z2591,Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z463,Z1358,(R u121 Z2102 121),(R u127 Z3298 127)⟩,⟨(R u79 Z811 79),(R u127 Z1586 127),Z2409,Z3661⟩,⟨Z1017,Z1785,(R Z2642 u123 123),Z3981⟩⟩,⟨⟨⟨Z155,Z4095,Z155,Z155⟩,Z1205,(R u101 Z1985 101),(R u57 Z2921 57)⟩,⟨Z520,Z1425,Z2198,Z3352⟩,⟨Z904,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3765⟩,⟨(R u21 Z1044 21),Z1819,(R Z2698 u124 124),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),Z1870,Z2791⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4127,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1239 57),Z2031,(R u121 Z2981 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u14 Z1506 14),(R u101 Z2304 101),Z3519⟩,⟨Z945,(R u101 (R u65 Z1703 65) 101),Z2547,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4061,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u101 Z1901 101),(R u127 Z2841 127)⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2054,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u79 Z775 79),Z1553,(R u14 Z2347 14),Z3613⟩,⟨(R Z983 u81 81),Z1754,Z2613,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R u101 Z1938 101),Z2890⟩,⟨(R u14 Z471 14),(R (R Z1365 u28 28) u155 155),Z2135,(R (R Z3316 u124 124) u126 126)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u127 Z1592 127),(R u79 Z2415 79),Z3670⟩,⟨Z1022,Z1796,Z2674,Z3989⟩⟩,⟨⟨⟨Z160,Z4105,Z160,Z160⟩,Z1216,(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨Z532,(R (R Z1445 u76 76) u124 124),(R Z2217 u123 123),Z3384⟩,⟨Z921,Z1647,Z2468,Z3774⟩,⟨(R u21 Z1053 21),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4046,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u37 Z1880 37),(R Z2803 u126 126)⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u57 Z1251 57),Z2042,(R u57 Z3013 57)⟩,⟨(R u14 Z683 14),(R u14 Z1512 14),Z2329,Z3525⟩,⟨Z957,Z1724,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨Z88,(R Z4068 u106 106),Z88,Z88⟩,(R u85 Z1157 85),(R u37 Z1907 37),Z2855⟩,⟨(R u65 Z434 65),Z1336,Z2058,(R u127 Z3239 127)⟩,⟨(R u14 Z790 14),(R (R Z1576 u15 15) u63 63),(R (R (R Z2378 u78 78) u106 106) u126 126),Z3639⟩,⟨Z990,Z1765,(R (R Z2618 u52 52) u179 179),(R (R Z3929 u76 76) u106 106)⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,Z1196,(R u37 Z1959 37),Z2905⟩,⟨Z475,Z1384,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3321⟩,⟨Z883,(R u127 (R u79 Z1599 79) 127),(R u79 Z2421 79),Z3694⟩,⟨Z1033,Z1801,Z2680,Z3997⟩⟩,⟨⟨⟨Z164,Z4109,Z164,Z164⟩,Z1220,Z2011,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u79 Z550 79),(R u21 Z1452 21),(R Z2222 u123 123),Z3488⟩,⟨Z925,Z1654,Z2482,Z3818⟩,⟨(R u85 Z1064 85),Z1845,(R u101 (R u85 Z2742 85) 101),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1076,Z1858,Z2765⟩,⟨⟨Z180,(R Z4117 u106 106),Z180,Z180⟩,Z1225,Z2023,(R u121 Z2939 121)⟩,⟨(R u79 Z557 79),(R u85 Z1482 85),Z2276,Z3496⟩,⟨(R Z932 u81 81),Z1659,Z2487,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4054 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),(R u101 Z1890 101),(R Z2827 u63 63)⟩,⟨⟨(R Z378 u136 136),Z4142,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u121 Z1274 121),Z2047,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R (R u14 Z697 14) u142 142),(R u14 Z1517 14),Z2340,Z3557⟩,⟨Z969,Z1729,Z2588,Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u37 Z1912 37),Z2875⟩,⟨Z459,Z1341,(R u57 Z2074 57),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z795,(R u127 Z1583 127),Z2387,Z3647⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1774,Z2632,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z150,Z4092,Z150,Z150⟩,Z1202,(R u37 Z1971 37),Z2910⟩,⟨Z512,(R Z1393 u123 123),(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨Z899,Z1620,Z2435,Z3755⟩,⟨Z1039,Z1815,Z2692,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4039 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),Z1867,(R u62 Z2770 62)⟩,⟨⟨(R Z270 u5 5),Z4124,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1230,Z2028,(R u121 Z2943 121)⟩,⟨Z570,Z1500,(R u37 Z2290 37),Z3505⟩,⟨Z942,(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4058,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1131 21),(R u101 Z1895 101),Z2838⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,Z1305,Z2051,(R u62 Z3167 62)⟩,⟨(R u79 Z772 79),Z1527,(R u14 Z2344 14),Z3608⟩,⟨Z979,Z1737,Z2592,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R u101 Z1935 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z466 14),(R (R Z1362 u28 28) u155 155),(R u121 Z2106 121),(R u127 Z3299 127)⟩,⟨(R u79 Z812 79),(R u127 Z1588 127),(R u127 Z2411 127),Z3663⟩,⟨Z1018,Z1787,(R Z2644 u123 123),Z3983⟩⟩,⟨⟨⟨Z156,Z4096,Z156,Z156⟩,Z1206,(R u101 Z1986 101),(R u57 Z2922 57)⟩,⟨Z521,Z1431,Z2205,Z3373⟩,⟨Z906,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u21 Z1046 21),Z1822,(R Z2699 u124 124),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4043,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),(R u37 Z1873 37),Z2792⟩,⟨⟨(R u79 Z331 79),Z4128,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1242 57),Z2033,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u62 Z1507 62),(R u101 Z2310 101),Z3521⟩,⟨Z946,(R u101 (R u65 Z1704 65) 101),Z2551,Z3902⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u101 (R Z1904 u69 69) 101),(R u127 Z2849 127)⟩,⟨(R u1 Z408 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2055,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z777,Z1554,(R u62 (R u14 Z2348 14) 62),Z3632⟩,⟨(R Z985 u81 81),Z1757,(R (R Z2615 u52 52) u179 179),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1193,(R u101 Z1940 101),Z2896⟩,⟨(R u14 Z472 14),(R (R Z1366 u28 28) u155 155),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3317⟩,⟨(R u21 (R u1 Z842 1) 21),(R u127 (R u79 Z1595 79) 127),(R u127 Z2416 127),Z3689⟩,⟨Z1023,Z1797,Z2676,Z3990⟩⟩,⟨⟨⟨Z161,Z4106,Z161,Z161⟩,Z1217,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨(R Z533 u15 15),(R (R Z1446 u76 76) u124 124),(R Z2219 u123 123),Z3424⟩,⟨Z922,Z1648,Z2472,Z3810⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37),(R Z4023 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4050,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R u37 Z1882 37),(R Z2804 u126 126)⟩,⟨⟨Z370,Z4135,Z370,Z370⟩,Z1256,Z2043,(R u57 Z3014 57)⟩,⟨(R u14 Z688 14),(R u62 Z1513 62),Z2330,Z3545⟩,⟨Z959,Z1725,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3906⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4069,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1158 85),(R u37 Z1908 37),Z2859⟩,⟨(R u65 Z441 65),Z1337,Z2059,(R u127 Z3252 127)⟩,⟨(R u14 Z791 14),(R (R Z1577 u15 15) u63 63),(R (R (R Z2380 u78 78) u106 106) u126 126),Z3641⟩,⟨Z992,Z1770,(R (R Z2619 u52 52) u179 179),(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,Z1197,(R u37 Z1960 37),Z2906⟩,⟨(R u14 Z477 14),(R Z1389 u123 123),Z2170,Z3322⟩,⟨Z894,Z1606,(R u127 (R u79 Z2424 79) 127),Z3696⟩,⟨Z1035,Z1808,Z2683,Z3999⟩⟩,⟨⟨⟨Z173,Z4110,Z173,Z173⟩,Z1221,Z2016,(R u121 Z2931 121)⟩,⟨(R u79 Z551 79),(R u21 Z1456 21),Z2254,Z3489⟩,⟨Z927,Z1655,Z2483,Z3820⟩,⟨(R u85 Z1066 85),Z1846,(R u101 (R u85 Z2745 85) 101),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4036,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1077 21),Z1859,Z2766⟩,⟨⟨Z183,(R Z4118 u106 106),Z183,Z183⟩,Z1226,Z2025,(R u121 Z2940 121)⟩,⟨Z558,(R u85 Z1490 85),(R u37 Z2278 37),Z3498⟩,⟨(R Z934 u81 81),(R u37 (R u1 Z1666 1) 37),Z2488,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1128,(R u101 Z1891 101),(R Z2830 u63 63)⟩,⟨⟨(R Z379 u136 136),Z4143,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u121 Z1277 121),Z2048,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u79 Z757 79),(R u62 Z1518 62),(R u62 Z2341 62),Z3559⟩,⟨Z970,Z1732,Z2589,Z3912⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u14 Z460 14),Z1353,(R u57 Z2076 57),(R u127 (R Z3262 u123 123) 127)⟩,⟨Z796,Z1584,(R (R Z2406 u15 15) u63 63),Z3649⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1775,Z2639,(R Z3935 u76 76)⟩⟩,⟨⟨⟨Z151,Z4093,Z151,Z151⟩,Z1203,(R u37 Z1972 37),Z2911⟩,⟨Z515,Z1421,(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨Z901,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2439,Z3756⟩,⟨Z1040,Z1817,(R Z2695 u124 124),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4040,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z1868,(R u62 Z2771 62)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4125,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1231,Z2029,(R u121 Z2944 121)⟩,⟨Z576,(R u14 Z1503 14),(R u37 Z2291 37),Z3506⟩,⟨Z943,(R u101 (R u65 Z1692 65) 101),(R Z2537 u81 81),Z3898⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4059,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1133 21),(R u101 Z1896 101),Z2839⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2052,(R u62 Z3178 62)⟩,⟨(R u79 Z773 79),Z1537,(R u62 (R u14 Z2345 14) 62),Z3610⟩,⟨Z980,Z1750,Z2593,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4081 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,(R u101 Z1936 101),Z2886⟩,⟨Z469,(R (R Z1363 u28 28) u155 155),(R u121 Z2109 121),(R u127 Z3300 127)⟩,⟨(R u79 Z813 79),(R u127 (R u79 Z1589 79) 127),Z2413,Z3665⟩,⟨Z1019,Z1788,(R Z2645 u123 123),Z3985⟩⟩,⟨⟨⟨Z158,(R Z4103 u106 106),Z158,Z158⟩,Z1213,(R u101 Z1987 101),(R u57 Z2923 57)⟩,⟨Z522,(R (R Z1443 u76 76) u124 124),Z2211,Z3380⟩,⟨Z908,Z1638,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u21 Z1049 21),Z1825,Z2700,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4044,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1104 85),(R u37 Z1875 37),Z2795⟩,⟨⟨(R u79 Z334 79),Z4129,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1245 57),Z2034,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u62 (R u14 Z1510 14) 62),(R u101 Z2311 101),Z3522⟩,⟨Z954,Z1712,Z2560,Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1154 u151 151),Z1905,(R u127 Z2850 127)⟩,⟨(R u1 Z414 1),Z1325,Z2056,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u14 Z788 14),Z1558,(R u62 (R u14 Z2349 14) 62),Z3633⟩,⟨(R Z988 u81 81),(R Z1760 u106 106),(R (R Z2616 u52 52) u179 179),(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1194,(R u101 Z1941 101),Z2900⟩,⟨Z473,Z1372,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u21 (R u1 Z847 1) 21),(R u127 Z1597 127),(R u127 (R u79 Z2418 79) 127),Z3690⟩,⟨Z1029,Z1799,Z2677,Z3993⟩⟩,⟨⟨⟨Z162,Z4107,Z162,Z162⟩,Z1218,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨(R Z534 u15 15),Z1447,(R Z2220 u123 123),Z3427⟩,⟨Z923,Z1650,Z2475,Z3816⟩,⟨(R u85 Z1060 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u37 (R u21 Z2720 21) 37),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4051,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R u37 Z1885 37),Z2806⟩,⟨⟨Z372,Z4136,Z372,Z372⟩,(R u121 Z1265 121),Z2044,(R u57 Z3015 57)⟩,⟨(R u14 Z690 14),(R u14 Z1514 14),(R u62 Z2332 62),Z3546⟩,⟨Z962,Z1726,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4070,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1159 85),(R u37 Z1909 37),Z2862⟩,⟨(R u65 Z443 65),Z1338,Z2064,(R u127 Z3257 127)⟩,⟨(R u14 Z792 14),(R (R Z1578 u15 15) u63 63),(R (R (R Z2381 u78 78) u106 106) u126 126),Z3642⟩,⟨Z995,Z1771,Z2626,(R Z3931 u76 76)⟩⟩,⟨⟨⟨Z146,Z4089,Z146,Z146⟩,Z1199,(R u37 Z1961 37),Z2907⟩,⟨(R u14 Z478 14),(R Z1390 u123 123),Z2188,Z3323⟩,⟨Z896,Z1608,(R u127 Z2425 127),Z3750⟩,⟨Z1036,Z1811,Z2685,Z4001⟩⟩,⟨⟨⟨Z174,(R Z4114 u106 106),Z174,Z174⟩,Z1222,Z2017,(R u121 Z2932 121)⟩,⟨Z554,(R u21 Z1461 21),(R (R (R Z2272 u76 76) u106 106) u124 124),Z3491⟩,⟨Z928,Z1656,Z2484,Z3821⟩,⟨(R u85 Z1068 85),Z1847,(R u101 (R u85 Z2746 85) 101),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
