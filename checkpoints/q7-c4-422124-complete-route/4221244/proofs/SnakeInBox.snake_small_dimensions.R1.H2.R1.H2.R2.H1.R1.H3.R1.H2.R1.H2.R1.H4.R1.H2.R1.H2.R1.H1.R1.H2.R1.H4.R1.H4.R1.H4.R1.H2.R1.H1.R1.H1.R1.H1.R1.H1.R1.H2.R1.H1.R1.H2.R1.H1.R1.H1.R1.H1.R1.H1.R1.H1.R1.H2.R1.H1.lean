import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2080911 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941189333009) (lf 6107603027) (lf 3293521)) (node (lf 7674566190327676371080) (lf 4094124083) (lf 55531914428452) (lf 109964048269376)) (node (lf 6375612439) (lf 106115691421857) (lf 9298240007368015970476) (lf 6375612439)) (node (lf 1384489) (lf 12175328519692063703106) (lf 8389607532) (lf 1384489))) (node (node (lf 11074084997) (lf 132503030849705) (lf 8255168603) (lf 85771570872336)) (node (lf 29139004465157) (lf 35738221977629) (lf 60480052314150) (lf 1925315)) (node (lf 12953329821) (lf 1613893) (lf 62129722499121) (lf 12953329821)) (node (lf 8560118005452542083208) (lf 14027432133) (lf 135255903944894) (lf 8560118005452542083208))) (node (node (lf 11208417415) (lf 434227) (lf 6510338139) (lf 126454307012636)) (node (lf 5838659591) (lf 139100906021021) (lf 132506789159081) (lf 16107044948)) (node (lf 29139809902597) (lf 43435608825863) (lf 811059) (lf 29139809902597)) (node (lf 7315267629) (lf 14966989007) (lf 3178789) (lf 7315267629))) (node (node (lf 13490004101) (lf 9002857885867424759972) (lf 1013431976714764496) (lf 131952670539816)) (node (lf 1286173) (lf 4362592303) (lf 62129722662957) (lf 15301697636)) (node (lf 1026915284316102788) (lf 43985364631620) (lf 16980549813) (lf 1026915284316102788)) (node (lf 7449485359) (lf 101553310987325458780586000) (lf 3178813) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 35737416605737) (lf 14698569875) (lf 3178861)) (node (lf 1204243) (lf 4501284810151336230938) (lf 130307497681061) (lf 125357211287616)) (node (lf 6375858191) (lf 869299194305118384) (lf 62129856897071) (lf 6375858191)) (node (lf 22542538801160) (lf 1925325) (lf 8389492796) (lf 22542538801160))) (node (node (lf 13221798021) (lf 132503030833321) (lf 9224371956933029675162) (lf 109960827043856)) (node (lf 10182836931262867980292) (lf 68723839311901) (lf 9076843046387410583718) (lf 123158724870216)) (node (lf 123708011454621) (lf 46734143692805) (lf 62129655382064) (lf 123708011454621)) (node (lf 483375) (lf 15906480325) (lf 3195139) (lf 483375))) (node (node (lf 40134925950983) (lf 417811) (lf 6376087639) (lf 98967321215016)) (node (lf 14564139159) (lf 106115557073053) (lf 1925227) (lf 15435874390)) (node (lf 55528894275589) (lf 56630687948871) (lf 2056437) (lf 55528894275589)) (node (lf 11879686309) (lf 1712209) (lf 3309861) (lf 11879686309))) (node (node (lf 13490266249) (lf 9002857885867424645268) (lf 1013431976446263456) (lf 109963242962996)) (node (lf 270233571774644236) (lf 516143) (lf 68726792429613) (lf 15772467302)) (node (lf 56628003282983) (lf 43985364615176) (lf 8389615707) (lf 56628003282983)) (node (lf 4228243471) (lf 123709085573265) (lf 3227973) (lf 4228243471)))) (node (node (node (lf 106662426886276) (lf 62126769446957) (lf 46734747664404) (lf 3211631)) (node (lf 10403094675) (lf 1548349) (lf 9003056068993060733092) (lf 131954281152576)) (node (lf 4362346513) (lf 869298094524989600) (lf 132507192058063) (lf 4362346513)) (node (lf 101716705222823) (lf 1794243) (lf 1139548161054572732) (lf 101716705222823))) (node (node (lf 2617319431) (lf 132504104607913) (lf 139103322218701) (lf 92369446043676)) (node (lf 10537312389) (lf 68723570745373) (lf 128108608659657) (lf 131954818023496)) (node (lf 123708011454609) (lf 97926681079912863791333380) (lf 1085498367919587504) (lf 123708011454609)) (node (lf 1532077) (lf 5436465223) (lf 3326211) (lf 1532077))) (node (node (lf 9740205138888510980100) (lf 1482805) (lf 123160269373646) (lf 109962437656616)) (node (lf 828750302433935496) (lf 139100905971885) (lf 1007723) (lf 16912449622)) (node (lf 99517413531813) (lf 98531217821735768159698950) (lf 2056439) (lf 99517413531813)) (node (lf 12684992677) (lf 53331750412305) (lf 3162411) (lf 12684992677))) (node (node (lf 112710479126669) (lf 3355754518) (lf 106993846205060452603936802) (lf 125356405981236)) (node (lf 6936696433977169445004) (lf 1581121) (lf 139104396091621) (lf 16912449643)) (node (lf 3154436103) (lf 128106595147913) (lf 2072827) (lf 3154436103)) (node (lf 12819243183) (lf 132506252353741) (lf 3293511) (lf 12819243183)))) (node (node (node (lf 2483200005) (lf 62126769446929) (lf 47834259308566) (lf 3252619)) (node (lf 1220629) (lf 33539064504349) (lf 56631493189671) (lf 704579)) (node (lf 53328528777233) (lf 811075) (lf 16040911055) (lf 53328528777233)) (node (lf 128105521225897) (lf 5436448837) (lf 137455464202462) (lf 128105521225897))) (node (node (lf 4765048839) (lf 8855301943827497320616) (lf 1008927827197264028) (lf 10469670940)) (node (lf 1237015) (lf 106115557187741) (lf 128108608430249) (lf 15301640276)) (node (lf 811043) (lf 1026932878448541828) (lf 1007715) (lf 811043)) (node (lf 128655344124076) (lf 7449731143) (lf 3178773) (lf 128655344124076))) (node (node (lf 110512261111943) (lf 29140413874196) (lf 53332622835744) (lf 125355600674856)) (node (lf 972878685320429704) (lf 9298023808194401697964) (lf 2056427) (lf 15772418144)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 2056371) (lf 125905424130181)) (node (lf 15906218125) (lf 62128917192777) (lf 3309867) (lf 15906218125))) (node (node (lf 26940249612297) (lf 12416622761) (lf 55531981545509) (lf 131953475846196)) (node (lf 8117414155484147122316) (lf 35738289143840) (lf 139104396091565) (lf 8117414155484147122316)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 2056379) (lf 127005338443943)) (node (lf 16040452263) (lf 132505178546321) (lf 3244363) (lf 16040452263))))) (node (node (node (node (lf 155655) (lf 62125695688745) (lf 5704933395) (lf 3318163)) (node (lf 7674638256168252850316) (lf 8254890043) (lf 59380406452260) (lf 12885590080)) (node (lf 6375858209) (lf 106115691389105) (lf 9298226494919463764140) (lf 6375858209)) (node (lf 26940786663461) (lf 1695949) (lf 68727664902204) (lf 26940786663461))) (node (node (lf 11074117765) (lf 106114751783057) (lf 14967087323) (lf 92368640737296)) (node (lf 46731190509573) (lf 68723839311925) (lf 131407277777063) (lf 16913031292)) (node (lf 15100813469) (lf 46734412161093) (lf 62129789829200) (lf 15100813469)) (node (lf 8560118009301034123400) (lf 14832771277) (lf 1126035162746568894) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 3959857203) (lf 53332690001999) (lf 15771861020)) (node (lf 712727) (lf 106115557138605) (lf 1080992019110461640) (lf 16912449620)) (node (lf 55528894308389) (lf 56630687899719) (lf 679987) (lf 55528894308389)) (node (lf 4094009381) (lf 14966972615) (lf 3195173) (lf 4094009381))) (node (node (lf 11342585993) (lf 9002857885867424759956) (lf 8302034753247350751392) (lf 138549740404776)) (node (lf 33537319477269) (lf 532543) (lf 68727060930637) (lf 15772450916)) (node (lf 1026919682631049348) (lf 360328107062231048) (lf 16443547829) (lf 1026919682631049348)) (node (lf 4228243495) (lf 101553901283135817486237712) (lf 3277117) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 26941055115281) (lf 119860928987282) (lf 3244397)) (node (lf 1543675923) (lf 12819341499) (lf 9003074085041039229124) (lf 126456722931776)) (node (lf 1318945) (lf 869299194305118368) (lf 13503521126143666798638) (lf 1318945)) (node (lf 26391030841352) (lf 1695939) (lf 139104664527069) (lf 26391030841352))) (node (node (lf 7231862348606289805445) (lf 106114751766673) (lf 139103322218715) (lf 9664364560)) (node (lf 10537312403) (lf 33538661785629) (lf 9076870068535266164902) (lf 126457259802696)) (node (lf 12953329809) (lf 55530236715013) (lf 132507192107217) (lf 12953329809)) (node (lf 876591) (lf 15906611405) (lf 3227907) (lf 876591))) (node (node (lf 22541129293829) (lf 12550840499) (lf 6376054863) (lf 105564391079976)) (node (lf 10805747849) (lf 139101174472877) (lf 893035) (lf 876630)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 2007267) (lf 88253503491431971867082756)) (node (lf 12685025453) (lf 53331750412361) (lf 3326245) (lf 12685025453))) (node (node (lf 1155085) (lf 4228276247) (lf 1013430876934635680) (lf 12080283700)) (node (lf 88521223397525) (lf 12953575611) (lf 110016382146554406048989228) (lf 131956831289446)) (node (lf 2751782919) (lf 119310502125765) (lf 8389615675) (lf 2751782919)) (node (lf 7449600047) (lf 132505178595473) (lf 3293509) (lf 7449600047)))) (node (node (node (lf 1409359877) (lf 35737416572945) (lf 5704810516) (lf 3285391)) (node (lf 10403111059) (lf 35738222026805) (lf 9003074083391570215076) (lf 138551351017536)) (node (lf 6509830161) (lf 565315) (lf 132507192058031) (lf 6509830161)) (node (lf 128104984289447) (lf 1925339) (lf 1139548160517701820) (lf 128104984289447))) (node (node (lf 4764803079) (lf 132503030800529) (lf 123709890863261) (lf 98966515908636)) (node (lf 12147990677) (lf 95507501207548606221221916) (lf 128108608659625) (lf 138551887888456)) (node (lf 303139) (lf 125907840344261) (lf 1085498367919390896) (lf 303139)) (node (lf 1925293) (lf 6376005711) (lf 3350935) (lf 1925293))) (node (node (lf 9731907719) (lf 33538661720085) (lf 1843297) (lf 11274977320)) (node (lf 972865490509791368) (lf 139100905971869) (lf 1941739) (lf 125359358771296)) (node (lf 125905692598437) (lf 127007486189767) (lf 2023651) (lf 125905692598437)) (node (lf 11611185293) (lf 53331750395977) (lf 3195179) (lf 11611185293))) (node (node (lf 1140973575) (lf 4161060886) (lf 15504023779) (lf 126455917625396)) (node (lf 8117288054694580748428) (lf 35738356260897) (lf 132507057823949) (lf 16913358972)) (node (lf 6912598055) (lf 8560262142083443769540) (lf 16980599003) (lf 6912598055)) (node (lf 11879702671) (lf 123709085556881) (lf 3342663) (lf 11879702671)))) (node (node (node (lf 4630683653) (lf 91882494582086001678942224) (lf 51682885550102) (lf 3187075)) (node (lf 29139004465171) (lf 68723570860085) (lf 60480052543558) (lf 1597526)) (node (lf 53330676293661) (lf 1614019) (lf 16040911023) (lf 53330676293661)) (node (lf 128104984289417) (lf 7315529805) (lf 137455464202430) (lf 128104984289417))) (node (node (lf 10134560903) (lf 8855234388183685070992) (lf 1135028616763637916) (lf 10469687324)) (node (lf 188435) (lf 139101174472891) (lf 132506789388489) (lf 15435874388)) (node (lf 1351717) (lf 1630279) (lf 1007699) (lf 1351717)) (node (lf 1417261) (lf 7449862223) (lf 3227925) (lf 1417261))) (node (node (lf 9731907717) (lf 32988905898004) (lf 53332622835744) (lf 126455112319016)) (node (lf 972878685320413320) (lf 1564735) (lf 1941613) (lf 131956428636256)) (node (lf 125906229502117) (lf 1646665) (lf 1859763) (lf 125906229502117)) (node (lf 1433647) (lf 53331750363153) (lf 3326251) (lf 1433647))) (node (node (lf 44532435656713) (lf 12953526441) (lf 59930162274341) (lf 138550545711156)) (node (lf 8117414157133615890572) (lf 35738289045536) (lf 139104127590605) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 16846119099) (lf 127004935774343)) (node (lf 16040583343) (lf 132506252353681) (lf 3293515) (lf 16040583343))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416622097) (lf 6107619411) (lf 3309923)) (node (lf 7674638256168252850312) (lf 4228341787) (lf 130307766132963) (lf 12885606464)) (node (lf 6375563287) (lf 106115691323553) (lf 1957999) (lf 6375563287)) (node (lf 26940786647049) (lf 1679555) (lf 8389607484) (lf 26940786647049))) (node (node (lf 11074183301) (lf 132504104607919) (lf 14832853147) (lf 98965710602256)) (node (lf 46732801187861) (lf 35738221912093) (lf 9076870068535266394310) (lf 13422461000)) (node (lf 106113677893777) (lf 55530505183301) (lf 62129789829168) (lf 106113677893777)) (node (lf 8560118009301034107016) (lf 15906513101) (lf 3162371) (lf 8560118009301034107016))) (node (node (lf 1122313) (lf 3557187603) (lf 6510338135) (lf 131951865233436)) (node (lf 5838659591) (lf 106115557138589) (lf 1049465172316979368) (lf 15033172054)) (node (lf 55528088969221) (lf 47833655336967) (lf 67076786634802) (lf 55528088969221)) (node (lf 7315234853) (lf 16040845519) (lf 3227941) (lf 7315234853))) (node (node (lf 13490069641) (lf 9002839869819446395028) (lf 1013431976714764448) (lf 105565196386356)) (node (lf 33537050976269) (lf 4362592303) (lf 68727060930605) (lf 138553766936676)) (node (lf 1368103) (lf 40136872591368) (lf 2023655) (lf 1368103)) (node (lf 3154436111) (lf 123709085573321) (lf 3350935) (lf 3154436111)))) (node (node (node (lf 1597575) (lf 62125695672361) (lf 5704925252) (lf 3309933)) (node (lf 3422724115) (lf 12685107355) (lf 9003074085041039229092) (lf 12885778496)) (node (lf 4362346525) (lf 869299194305052832) (lf 13503516619794991923246) (lf 4362346525)) (node (lf 26391030824968) (lf 1794255) (lf 1139548161054703836) (lf 26391030824968))) (node (node (lf 1105927) (lf 132504104607917) (lf 123709890977949) (lf 9664380944)) (node (lf 12147925139) (lf 68723570810925) (lf 9076870067985174806694) (lf 13422649416)) (node (lf 15100813457) (lf 55531042086981) (lf 132507192107185) (lf 15100813457)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 3252619) (lf 10994736881380318609442))) (node (node (lf 40134926016521) (lf 12148170899) (lf 15101321435) (lf 11274838056)) (node (lf 12416458889) (lf 139101174472861) (lf 909419) (lf 1925206)) (node (lf 88255274378863047984037892) (lf 98530627489893313900199942) (lf 2007251) (lf 88255274378863047984037892)) (node (lf 11879686285) (lf 62127843434569) (lf 3211559) (lf 11879686285))) (node (node (lf 86321394720901) (lf 4161159206) (lf 1859683) (lf 12080300084)) (node (lf 121508719763613) (lf 12953575599) (lf 110016824881924623630434348) (lf 138553901154406)) (node (lf 6912548903) (lf 110514274869385) (lf 8255135803) (lf 6912548903)) (node (lf 4058562945784431820814) (lf 123709085556937) (lf 3211591) (lf 4058562945784431820814)))) (node (node (node (lf 2483101701) (lf 62126769446953) (lf 51682885648454) (lf 3309935)) (node (lf 14161207443) (lf 35738222026781) (lf 9003074085041038983332) (lf 688195)) (node (lf 6510092321) (lf 581699) (lf 16175194319) (lf 6510092321)) (node (lf 97318121808009) (lf 1053962173398220994) (lf 9335178535360133824700) (lf 97318121808009))) (node (node (lf 2617434119) (lf 132504104607889) (lf 139103322218653) (lf 105563585773596)) (node (lf 12147925125) (lf 95509714830349899919622172) (lf 132506789404873) (lf 704596)) (node (lf 319523) (lf 125907571875973) (lf 1085498367650955440) (lf 319523)) (node (lf 1925295) (lf 7449747535) (lf 3178761) (lf 1925295))) (node (node (lf 11342520455) (lf 32988906012708) (lf 6510329936) (lf 11274993704)) (node (lf 972878685320429716) (lf 139100905906333) (lf 1958123) (lf 126458870415456)) (node (lf 99517145063557) (lf 127007083520135) (lf 2023603) (lf 99517145063557)) (node (lf 15906218149) (lf 62128917192781) (lf 3244331) (lf 15906218149))) (node (node (lf 113811198713999) (lf 106115288703145) (lf 1876069) (lf 12080472116)) (node (lf 8117414157133615939732) (lf 35738221944865) (lf 132507057823917) (lf 138554572243056)) (node (lf 6912532487) (lf 7969930299079227113608) (lf 16980598971) (lf 6912532487)) (node (lf 16040468655) (lf 132506252353737) (lf 3162443) (lf 16040468655)))) (node (node (node (lf 4630814725) (lf 91882494649641645491191824) (lf 15101272265) (lf 3219847)) (node (lf 46731190509587) (lf 68723570860061) (lf 60480052543526) (lf 876611)) (node (lf 53330676293649) (lf 1630403) (lf 8855513644349823500462) (lf 53330676293649)) (node (lf 6789194545579406164104) (lf 7315497029) (lf 137455464071358) (lf 6789194545579406164104))) (node (node (lf 11208302727) (lf 8855301943827497320592) (lf 1826911) (lf 123155772080156)) (node (lf 5838659603) (lf 103916399665309) (lf 132506789388457) (lf 876628)) (node (lf 29140078370853) (lf 47834058006599) (lf 1007667) (lf 29140078370853)) (node (lf 3288703013) (lf 6375989263) (lf 3277077) (lf 3288703013))) (node (node (lf 110510650499205) (lf 101716973740197) (lf 6510215200) (lf 11275165736)) (node (lf 102265051635858) (lf 4362592315) (lf 68727060930661) (lf 138553498501216)) (node (lf 125906229436549) (lf 44535120453701) (lf 9224480056518695862450) (lf 125906229436549)) (node (lf 3288719399) (lf 62127843385361) (lf 3178801) (lf 3288719399))) (node (node (lf 2951695233922430500872) (lf 105565532881064) (lf 59380406698052) (lf 12885450816)) (node (lf 2214813719) (lf 35738154827808) (lf 139104127590573) (lf 2214813719)) (node (lf 95668787273862) (lf 647245) (lf 2072701) (lf 95668787273862)) (node (lf 1450033) (lf 8855378520966094717072) (lf 3342667) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 62126769446959) (lf 5839151123) (lf 3342691)) (node (lf 7674638256168252833928) (lf 8254906427) (lf 130307497681093) (lf 123158187999296)) (node (lf 6375858199) (lf 7121298999747529801888) (lf 62129856897103) (lf 6375858199)) (node (lf 26391030841380) (lf 1794253) (lf 68727664902204) (lf 26391030841380))) (node (node (lf 13221666949) (lf 106114751766697) (lf 14698569883) (lf 105562780467216)) (node (lf 46732801122309) (lf 68723839311917) (lf 9076870068535266394278) (lf 13422477384)) (node (lf 123705863938193) (lf 55531042054213) (lf 62129789599792) (lf 123705863938193)) (node (lf 483373) (lf 14832738501) (lf 3187075) (lf 483373))) (node (node (lf 40133315338247) (lf 483379) (lf 6510338127) (lf 704547)) (node (lf 10134634630) (lf 139101174472885) (lf 1080992019110232232) (lf 15301640278)) (node (lf 55528894341157) (lf 56629748359175) (lf 2023669) (lf 55528894341157)) (node (lf 7315365933) (lf 14966972559) (lf 3260709) (lf 7315365933))) (node (node (lf 110512261177481) (lf 9002857884217955877012) (lf 1013431976714698912) (lf 13087703092)) (node (lf 144131132739452940) (lf 516155) (lf 68726792429645) (lf 15435915366)) (node (lf 3154452519) (lf 43985364631560) (lf 2056315) (lf 3154452519)) (node (lf 7449468967) (lf 132506252353743) (lf 3178821) (lf 7449468967)))) (node (node (node (lf 1597587) (lf 35737416605713) (lf 5704925204) (lf 3342701)) (node (lf 5570207763) (lf 12819325083) (lf 8707908163813707907236) (lf 15772155968)) (node (lf 6509830173) (lf 869299194036617376) (lf 16175194343) (lf 6509830173)) (node (lf 97318121824421) (lf 1925327) (lf 1139548161054703804) (lf 97318121824421))) (node (node (lf 1543577607) (lf 106114751733905) (lf 139103053766813) (lf 138548129792016)) (node (lf 99516339626131) (lf 68723570810909) (lf 132506789404901) (lf 15772221512)) (node (lf 15101075617) (lf 55531042021381) (lf 1085498367919587536) (lf 15101075617)) (node (lf 1433773) (lf 1695823) (lf 3293443) (lf 1433773))) (node (node (lf 9740061023700435124228) (lf 12550824083) (lf 15101321423) (lf 13087604776)) (node (lf 14564139145) (lf 103915996946589) (lf 876643) (lf 16107044950)) (node (lf 88255274414894044026257412) (lf 98531217785703672605851654) (lf 2007219) (lf 88255274414894044026257412)) (node (lf 15906250925) (lf 62128917192783) (lf 3309863) (lf 15906250925))) (node (node (lf 95118293082253) (lf 4161159190) (lf 6913040483) (lf 123157382692916)) (node (lf 121508719730837) (lf 105565935583406) (lf 110016824868412175078228012) (lf 16107044971)) (node (lf 56627600613383) (lf 119311039013063) (lf 13946297033705294348346) (lf 56627600613383)) (node (lf 11879702695) (lf 132505178579145) (lf 3227975) (lf 11879702695)))) (node (node (node (lf 4630585349) (lf 62125695639569) (lf 51682885648406) (lf 3342703)) (node (lf 14161240211) (lf 68723839311931) (lf 1892455) (lf 1597524)) (node (lf 35736342732817) (lf 680003) (lf 16175194287) (lf 35736342732817)) (node (lf 128104984289445) (lf 1679437) (lf 1139544861982818492) (lf 128104984289445))) (node (node (lf 4764917767) (lf 7084346957107568115856) (lf 139103053652125) (lf 109961632350236)) (node (lf 99516339626117) (lf 106115557187765) (lf 132506789404841) (lf 15033172052)) (node (lf 417827) (lf 918844288368394372) (lf 1085497268139327664) (lf 417827)) (node (lf 1925307) (lf 6375989319) (lf 3211529) (lf 1925307))) (node (node (lf 13490004103) (lf 32988906012692) (lf 6510329888) (lf 123156577386536)) (node (lf 972878684649324680) (lf 7084401006900703232156) (lf 1925347) (lf 15033262176)) (node (lf 125906229469349) (lf 927851487757353094) (lf 2056419) (lf 125906229469349)) (node (lf 15906349229) (lf 53331750395921) (lf 3260715) (lf 15906349229))) (node (node (lf 113261375774854) (lf 12953526453) (lf 59930162520133) (lf 15772057652)) (node (lf 8117414157133615939724) (lf 35738289143856) (lf 139104396091597) (lf 8117414157133615939724)) (node (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 2056411) (lf 88859811084653856798556166)) (node (lf 12819226791) (lf 123709085524113) (lf 3195211) (lf 12819226791)))) (node (node (node (lf 10000343173) (lf 106114751783081) (lf 15034163400) (lf 3309947)) (node (lf 46732801122323) (lf 35738221977645) (lf 56631426072614) (lf 1925187)) (node (lf 10805813393) (lf 1728707) (lf 1974385) (lf 10805813393)) (node (lf 8560118009301034123428) (lf 5167947789) (lf 137454927200446) (lf 8560118009301034123428))) (node (node (lf 10134610055) (lf 1466419) (lf 53332690034775) (lf 125354795368476)) (node (lf 188423) (lf 139100906021045) (lf 128108474212521) (lf 1925204)) (node (lf 55528357437477) (lf 56630151028807) (lf 811091) (lf 55528357437477)) (node (lf 4094042157) (lf 14027448519) (lf 3326229) (lf 4094042157))) (node (node (lf 11342520453) (lf 6936804533563976614036) (lf 123709890896033) (lf 15771959336)) (node (lf 119859250946194) (lf 4362592315) (lf 62129722662989) (lf 126459138850916)) (node (lf 810742502202318980) (lf 40136939708425) (lf 16980549861) (lf 810742502202318980)) (node (lf 4228259887) (lf 62128917192721) (lf 3244337) (lf 4228259887))) (node (node (lf 2951695242168969052172) (lf 4228358203) (lf 59380406698020) (lf 13087801408)) (node (lf 4228128791) (lf 106115691421873) (lf 8855504637150434525356) (lf 4228128791)) (node (lf 126455515504774) (lf 876621) (lf 68727732019261) (lf 126455515504774)) (node (lf 35737416622121) (lf 5839167571) (lf 3178833) (lf 35737416622121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbe22b7c4d10add 0x1be608686f785c6 0x97e12f854f04d1 0x10322a7c3ff082d) (w 0x6e237dc5810a76 0x164a37ec2eb05da 0x12522c9c5970a92 0x372247c48f0a96)) (q (w 0x105a048c0eb0122 0x90413740eb8a86 0x16322cbc0c3092b 0xffc20746ff8ae2) (w 0xffc06184188e03 0x9e413b864a8e07 0x1c1e237849a8e0b 0x1584384c5710b21))) (q (q (w 0xb442c8470b858e 0x1074352470d8ae2 0x1074353470f8d6e 0x14fc24047118d8a) (w 0x1a0420e86868e27 0x1c5e2b8858e8e2b 0x6e238cc55504c5 0x1afc37e471b844e)) (q (w 0x7a40f2826c8e3b 0x7a6118831083cb 0x96238fc3f508d5 0x13c42c947218482) (w 0x199413d86488e47 0x158433547258e0a 0x176430185fa8e4f 0x6e2394c1ad0702)))) (q (q (q (w 0x934131472b8a2e 0x1cbe11883088e5b 0x1cc62b082c70b21 0x176e0d685b30bb5) (w 0xb1c0a886fd0611 0xb4c2b085908e67 0x1cde2ba81b88e6b 0x19b239cc2db05f5)) (q (w 0x19aa39dc65504f2 0xde239ec6390166 0x6e239fc3770742 0xffc20847418392) (w 0x19bc09786648e87 0x1adc09786828e8b 0x1d2609786848e8f 0x484343474b8d8a))) (q (q (w 0x136c2c9474d8246 0x1d462a184108e9f 0x1cd22ecc5d90359 0xea42974753886a) (w 0x108c1d383948eab 0xf0e234846b0786 0x1d5e11381510349 0x1d6626082310345)) (q (w 0x1d6e09082cd0621 0x16123aec3530d4d 0x13742c4475f855e 0x116608c84588ec3) (w 0x95a2bdc57b0ab9 0x15c42cc47638a86 0x1d9e30c85aa8ecb 0x14023b4c0050baa))))) (q (q (q (q (w 0x1dae245849103aa 0x1db615f82d10371 0xe0400287670bf1 0x1dbe12082548ecf) (w 0x11fa3b8c6190bf1 0x13ec24547738a72 0x1dde14882628eeb 0x6e23bcc24104d9)) (q (w 0x16c216ac2c105aa 0x15dc2ae45b18b66 0x1dee29f847c8b67 0x2bc396477d881a) (w 0x1dfe0a181868e5b 0x12023c0c0a5081d 0xa4418647838286 0x14d40e7852e8f0b))) (q (q (w 0x1e2629785030f0f 0x160a2bcc5790371 0xc9c206478b89ca 0x1e3e1e4845c8f1b) (w 0x16ae2d685ab0009 0x16b612c8543081d 0x14c429a83a50a05 0x19a419386708f23)) (q (w 0x1e5615185848f27 0x6b23cbc39d0b01 0x14f412b47698ed2 0x6b23cac7950546) (w 0x150413645d58baa 0x103c29d85808f33 0x1e7629c847c8f37 0x6e22fcc5f90701)))) (q (q (q (w 0xaf40dc479f856e 0x14ec2c242bd859e 0xd823d0c40d059f 0x8543bf47a3864e) (w 0x1e960e882628eff 0x123d3c4fd0919 0xc1a2d2c5a70b4a 0x13642bc45a78522)) (q (w 0x1ea617182728af3 0x9c23d5c5710b35 0x150c20c47ad8482 0x1be03780828f5f) (w 0x20e12b853d0b09 0x95a3d8c0b901a1 0x1ed615787b3814a 0x103a3dbc2e30ef1))) (q (q (w 0x43c22b47b98132 0x139415685828f77 0xb6614682d88f7b 0x10523dfc06901b5) (w 0xb0c3cf47c18a76 0x9642a0847e8f3f 0x14d41d285308f87 0x1f1e29f849a8f8b)) (q (w 0xc3c18582230f3d 0xc4411586fc8f93 0x72413047cb8616 0x1f360e7858f0ab2) (w 0x8ea3e7c51b0371 0xc3c18581f50396 0xc440e4825e8477 0xb1c379879e8393)))))) (q (q (q (q (q (w 0xae416481b88fa3 0x92c0b082608fa7 0x4a418847d58362 0x1f6609d825e8faf) (w 0x3623edc53f093d 0x89418747dd807a 0x10c41f6846a8fbf 0x1f8e26e85828fc3)) (q (w 0xda23f2c0b304bd 0x7bc18747e787ba 0x1f6e3ed84188fd3 0x7e00f802104bd) (w 0x163a3f5c0990fb1 0xd0c20c47ed89e2 0x1d060f887408fdf 0xc4413182690496))) (q (q (w 0x1fc625684c684d3 0x1fce2a5855b04c1 0x1fd62a5855b04c9 0x123fbc1f50b35) (w 0x159425345b18b62 0xda23fdc4730ff3 0xf7429447fd809a 0x2006237849c8fff)) (q (w 0x1f623d2c7a504c9 0xfec04347d98522 0x2016237849e9007 0x15e42cd48078686) (w 0x18bc10b86f49013 0x18ac10b86c09017 0xfd425a8378901b 0x204621e8464901f)))) (q (q (q (w 0x204e16582bb0371 0x15e2407c355101d 0x20562d0859d0a2e 0x17a240bc2db0b39) (w 0x17a619883810ee2 0xc423b8c4dd09c6 0x124a40cc2c3045a 0x134c2c7481b8aae)) (q (w 0xc2c13182690ab2 0x15442d04269858e 0x74c0b0459f8b3e 0xc741ac45a18046) (w 0x147626a851c86b3 0x102a18ec31d06ad 0xc6c19c431f863e 0xcde18d83368673))) (q (q (w 0x14021abc4d309fd 0x134c281440b89a6 0x13be26584ee89ff 0x13aa276c4cb09d9) (w 0x4d40bb44eb8996 0xcc6189833082ef 0xd421a6c3150699 0xc541a74351862a)) (q (w 0x52e099814a862b 0x14321a7c4cd0a15 0x133c2384501899a 0x536099814c88e3) (w 0x1c32099c133029d 0x9d43ab414f8ac2 0x142e2af87a68a07 0x1f32286c0c30f51))))) (q (q (q (q (w 0xc6c1e1470d85a2 0x1d5e26587708787 0x122d7c5af0009 0x17440d640058b52) (w 0x17462e981ac8b53 0xe020d6c5d70359 0x17dc1c045d38bea 0x17d62fd83808baf)) (q (w 0x11c21c0c5fd0701 0x181423845f78c0e 0x15be30f856e88e3 0x174a2d4c61b0b51) (w 0x18742e145d38c36 0x1630e80048b87 0x175a2e8c61d0ba1 0x18642dd45d78c3a))) (q (q (w 0x171630c85c48b77 0x171a2f7c6190bdd 0x184c0d645c78c26 0x17ae30185ea835b) (w 0x18022f8c6030be1 0x180c2d745fb8c06 0x17d630185f48b5f 0x16fa2e5c5e50b95)) (q (w 0x1a8400845bf8bca 0xe2e1c580108bcb 0x4218dc31b0021 0xe440084385870a) (w 0x17f632780108723 0x42300c6970021 0x1a8c00846038cfe 0x181e34d80108c0b)))) (q (q (q (w 0xe52008c6670021 0x241ca400f801e 0x3600683948013 0x11c21cac1390bed) (w 0x158438641398272 0x17de189875688e3 0x1f0a309c2750e65 0x136c24946198286)) (q (w 0xb8c2cb461b8b12 0x187e02b880e8c3b 0x91612282430ed1 0x9943d2802102c1) (w 0xb8c061826e8c9f 0xd5c0eb85908ccf 0x1a5e12082568cff 0x1ca234dc2a105f9))) (q (q (w 0x120426581c1073a 0x143c29846a188fe 0x7ec17746a3896e 0x1c362b887650b3a) (w 0x1cce22584490be9 0x16323abc21905f5 0xaa437c467f8cfe 0x1e960a182548ee3)) (q (w 0x92c012c02504c1 0x7c40dc87a78faa 0x9a4188830b08e2 0x11fc29c858088e3) (w 0x100c20087668f53 0x1f0e1ec83688ecf 0x12023e6c3d508b9 0x26429f825f0276))))))) (q (q (q (q (q (q (w 0xd5a3eac413081a 0x984407c3ab03aa 0x15442aa858f0b22 0x20763a882568aa3) (w 0x164c2c881cf0e6d 0x207e2b8859c8e6f 0x11c6163856108e1 0x854410c2e305f5)) (q (w 0x92c3d382629047 0x8ac11181b88f4f 0xf3c1ea83808447 0x20960b688008457) (w 0xce2413c44108ad 0x1492414c027074e 0x1032415c4cb099a 0x9ba416c3170626))) (q (q (w 0xeac1ab482f8492 0x20ce2a1826e9063 0x164241ac5750b21 0xf3c22e48378756) (w 0x3400786029073 0x5ac13846038012 0x1b402e80869077 0x1b626e847c80bb)) (q (w 0x16a4159c5e10565 0x13743d442838506 0x20f6223845a8bc3 0x1344141483f8456) (w 0x1602141c5890b02 0x91c2a2484189a2 0x21162b585849087 0x150c1364847853a)))) (q (q (q (w 0x18242764849881e 0x7041cd884b8ba6 0x10043c6484d8996 0x212e265884a909f) (w 0x87610e85a90bb9 0x17fa2eec01b0905 0x13b2428c3e30ba6 0x143c3b248538382)) (q (w 0x215e2a0849e90ab 0x21660ef81dd04e5 0x1622420c4cb1081 0xcb43be485b837e) (w 0xa5c422485d89ce 0x218601b849e90bf 0x218e0f081dd1001 0x126a432c46f08fd))) (q (q (w 0x2182433c3b70776 0xe6c4294861806a 0x21a6287853490a7 0x1772435c46f08f9) (w 0x15642c845dd828a 0x167a436c56104ce 0x1e742c1486f8a1e 0xc6e014831a8f3b)) (q (w 0x21c614b82df05f1 0x216a439c0190311 0xb9417d485b8382 0x21de2b086c290eb) (w 0x180a43cc10708ad 0x133c23e46038d1e 0x14543b2487b8996 0x21fe211843890fb))))) (q (q (q (q (w 0x158416884f90e2d 0xe641cd86fa85a3 0x17d430684ea9103 0x221626d85369107) (w 0x129a443c5690b09 0x1762444c4b50a1e 0x181a445c1ff0412 0x1b340078009001a)) (q (w 0x223e200840c911b 0x2022448c6fd1029 0x202611682250dfa 0x11bc41283b9093d) (w 0x143c3e2449f82da 0x224e2878809096a 0x163a03ac0750109 0x3418d48958aea))) (q (q (w 0x8b411281b88637 0x135426c8598845b 0xb4616886fc912f 0x1e8244cc55904c9) (w 0x160244dc7d50522 0xce41bb489d8ad2 0x7e40be473f8e7e 0x98a0fcc4a9094a)) (q (w 0x14543c44025804a 0x228603880fa913f 0xf2c1b083b708b5 0x21d610288749147) (w 0xbea452c85905f5 0x20b434a486390c6 0x219e433845a914f 0x1832454c0390699)))) (q (q (q (w 0x22ae27583310bd6 0x22b6170817304d9 0x126a457c17504e1 0x219c458c3b50762) (w 0x22ce26d858890cf 0x160a45ac1c50295 0x2cc13148b78546 0x22ee1f284689173)) (q (w 0x18603080b501b5 0x72637e82c30391 0x1632134c56104d1 0xc9c44d48bd89e2) (w 0x159428788089137 0xd961938364917f 0x11bc460c4db08f9 0xc2429687169187))) (q (q (w 0x14b63d585171026 0x14a2462c3d908b5 0x111422b48c787be 0x232e1ef845c9193) (w 0x233640c86fd0615 0x153a467c4450a9d 0xec06d48d18186 0x1fd4248403b81aa)) (q (w 0x16942f3833091a7 0x13d40ad848c8bcf 0x235e222845a91ab 0xe0246cc4730919) (w 0x23761e588db8b7e 0x212a296c2d10a59 0x88c18848df838a 0x86429348e1824a)))))) (q (q (q (q (q (w 0x2396193841291c7 0xbf2473c43f08ad 0x11a2474c2a710b6 0x9d40f448eb87ea) (w 0x23b628b859e83d3 0x119a477c4450f75 0xd4c25248f187f6 0x23d62b2851911e7)) (q (w 0x23de13c815704bd 0x23e62b2850f0b31 0x167a47dc18f094d 0xa8412b48fd889e) (w 0x240612088ff814a 0x240e0ab827504bd 0x163a482c4b103f1 0x13f42af85710596))) (q (q (w 0x242621a8708920f 0x115a485c2d30e11 0x84c17d490d822a 0x244608a82fa921f) (w 0x9042a2491385c6 0x22f62af88bc922b 0x208248bc12f08c9 0x99248cc1110432)) (q (w 0x13c437f491b82ae 0x2643a1491d8abe 0x225627888948e87 0x34a48fc1f10a65) (w 0x76420549218132 0x248e23984908817 0xbda3f6c55f0fd9 0x15dc214492585c6)))) (q (q (q (w 0xa9c3c54927889a 0x24a615182548f17 0x24ae2b882d30fd9 0x123a496c43d08b5) (w 0x604262492f8276 0x24ce28a852e9263 0x14d249ac11b05f1 0x45417c49378a2a)) (q (w 0xdee1fa837a9273 0x158c0ab80ad04c9 0x21f6227887c9277 0x227a0e9c1d302bd) (w 0x9c244fc38307ce 0x3c300493d81d6 0x24fe35f800d0012 0x250605680b50c01))) (q (q (w 0x9c416e808b0ed1 0x9824a1c26d115a 0x1c6a4a2c1570496 0xffc20c471b843e) (w 0x25262b284a4928f 0x143c255c5650955 0x57e014815e9297 0x253604f80a70b61)) (q (w 0x253e1f283ed0019 0x6e24a8c0eb04dd 0x16442c681d70516 0x916122825692a7) (w 0x25561ed811308b5 0x34406a8065083d 0x31441d814c92af 0x17642ea85af0b8a))))) (q (q (q (q (w 0x9540e2858892b3 0xe420c495b855a 0x1fba4aec0c504e2 0x43417c495f87fe) (w 0x12024b1c2a912c3 0x10f420b4965864e 0xa4437c49678b46 0x4d4061827092d3)) (q (w 0x1eaa09ac647026e 0x191e28781378aca 0x25ae1ef811d08b9 0xc3a1d4c3a9066d) (w 0xf6c22e496d825e 0x25c6287879092df 0x9d42b182b71289 0x1e7c37e87de92e7))) (q (q (w 0x1c7a3efc8cd1032 0xa443a7471f883a 0xeb40ec83568e9f 0x164c07d855f1033) (w 0x1efe20e87be919b 0x34a4bac4350b21 0xf04235497780d2 0x25ee19d837692f3)) (q (w 0x207a014c029066d 0xfec234497d85b6 0x10f4486497f825a 0x4e618c81389303) (w 0x102a18cc3190729 0x14844294395875a 0x187e20e861e8817 0x2512429c55f1129)))) (q (q (q (w 0x9e449d48958ac6 0x1486290884c9277 0x227a426c11110e9 0x151c2a84875871e) (w 0x224e2b288928aa3 0x24ea44fc5650b39 0xe24449493b849a 0x14b62b0852c9127)) (q (w 0x1cfe1bb80270e7d 0xc6a4a2c1430e41 0x206407d431b801e 0x21843b448198b26) (w 0x9540ef827f0116 0x1de4138818704b2 0x1da609a816d0482 0x1da40c381bf04a9))) (q (q (w 0x9623b4c16d0482 0x229c12087690026 0x5b40c48825099a 0x52412c476988de) (w 0x179e09a85e69307 0x58407c800701bd 0x10d431a40078b42 0x15cc217873481f3)) (q (w 0xa61d380288b43 0xe9e13f828104d9 0x77c3ccc7990939 0xd0c24d498583c2) (w 0x22e613c88b8930f 0xc9426fc4df08f9 0x179c20643258a7e 0x2f412482709313)))))))) (q (q (q (q (q (q (q (w 0x1e5e3cb840c9317 0x2a24c6c1e70a01 0x263e09a85a50b72 0x1f8a4c8c1bd0265) (w 0x44c31047738ee6 0x13543e74621821e 0x13b23e7c565095a 0x14fc240847d038a)) (q (w 0x1f8e4bc846489db 0x25e605e80c5131d 0x119a2cac4350b29 0x149a4c9c3f10866) (w 0x22324cac1dd03ce 0x4bc23287e1089a 0x265e35386c50e22 0x16124ccc1430bc1))) (q (q (w 0x17cc18a499b854e 0x19fc27e858c8be7 0x1a8609a86a0933b 0x122d2c1350b49) (w 0x4d43b34005826a 0x16c609a85b08ecf 0x16ba2d5c1350b55 0x4d42ec45af826a)) (q (w 0x176e09a85da8bb3 0x16a22eac1350ba9 0x4d42e845a9826a 0x6b609a81ac8ba3) (w 0x1ca2141c1350505 0x4d44454729826a 0x87609a821c9117 0x9124a1c1351285)))) (q (q (q (w 0x4d44a64245826a 0x4d609a8958929b 0x5da4acc42308a1 0x1ca22e7c5af0b9e) (w 0x1952107c851041e 0x6724cfc6c70286 0x25341c049a182ca 0x26962d285b49347)) (q (w 0x269e0a685af0b91 0x14ba4d4c3d90a4d 0xe024d5c4f707de 0xb7444549ad8b62) (w 0x1f5a4d7c2f905fa 0xb6c2cb47d78fa6 0x9660a182589363 0x26ce2b484e70e51))) (q (q (w 0x860d18021033d 0x26d60ec81d701f5 0x95412b8019134d 0x18613b8060934f) (w 0x20a045c08b131d 0xc8c4d649b7814a 0x1034051809d1373 0xd1419e83ff0e02)) (q (w 0x26f638086cc9377 0x134c26c855f0b1d 0x27064d886cc937f 0x120a4e1c1650ef1) (w 0x12bc25349c589ba 0x13540cb88fa938f 0x10c25248fb89ae 0x135c26a89c9894e))))) (q (q (q (q (w 0x273621e88969397 0x273e2fc85ef0629 0x274621e88d10d99 0x924e6c9cd0a9d) (w 0x1afa012c5470aaa 0x2e44468025139a 0xe2400f80b501a2 0x163a00fc393071e)) (q (w 0x9626984d90ac2 0x98c04c89bd0d7d 0x1c0435f438f8aaa 0x10f446849bd8132) (w 0x1b34181838f112e 0x1ec21c7c6bf05fe 0x97c0b089cd032a 0x151c2b186bf137a))) (q (q (w 0x7c0d986cd071e 0x7e17f8303060a 0x9b20b0c16d0315 0x11720cac24102da) (w 0x270433b42ff8226 0x46422e401f803e 0x13544e8859e860b 0x7e00f86bf071f)) (q (w 0x923d8c4e50e51 0x1f460da86f30fa2 0x17ca44bc5650b35 0x251c35f45f38b62) (w 0x272e4e5817c9383 0x57e246815f0915 0x1afa4e5c9cb094d 0x2e44e049cd87fe)))) (q (q (q (w 0x274605e84169383 0x8e23eec0410fb9 0x6d40d984b50972 0xfec29749d3803e) (w 0x10524eac4d309aa 0x15944e549d7939a 0x272e0da84d709aa 0x1abc36683ff0f19)) (q (w 0x272c25786e313a6 0x6d400f81b30472 0x1ce42d149cb8d7e 0x13540fe84d90aca) (w 0x1a3c08a801f0d1e 0x17924ecc6d9003e 0x97c32180b7015e 0xb6c17b82910552))) (q (q (w 0x15943b285a30de6 0x1a3c0fe84d509b2 0x63c0c8817b003e 0x135c26a87f91396) (w 0x129c2a38594815f 0xa840b286f30c86 0xbdc3bc82910546 0x135c26984d509b2)) (q (w 0x2de00f868f03fa 0x136416d85650b45 0x2dc33b418f89aa 0x2be0c789d9015e) (w 0xc9c06887430d99 0x90413780b90d7e 0x1d9437940b78216 0x97c05986430552)))))) (q (q (q (q (q (w 0x135447d80b70cee 0x274c35781990336 0xa4425986e305f6 0x7f44e580af05ee) (w 0x2de00f868f031e 0xa8437985950c85 0x155413086770546 0xa4405b81970a8e)) (q (w 0x1364057819905ee 0x27644e581fd09a6 0x2be00f868f031e 0x2bc19d843d13ad) (w 0x6cc3e740af8d9a 0x252205bc4d7036e 0x135c26a80b70326 0x98a057c0af1396))) (q (q (w 0x2de1488279137a 0x63e00f82e30d1d 0x7f40c780b705ed 0x1a3c2a386cd0aaa) (w 0x187434740b7803e 0x1b3405b8677003e 0x63e1298412816f 0x135426c82db0b35)) (q (w 0x165621a85928327 0xa8415186430de6 0x134c0c982f70522 0x64e00f868f03fa) (w 0x136417780c312cd 0x7c0db81b509aa 0x2de05b86cd139a 0x135634781fd1041)))) (q (q (q (w 0x168e149829f0bb5 0x275436c81fd1225 0x6cc05b82370472 0x2de00f868f036a) (w 0x1f6a028c9a500a1 0x1a3a2f2c34b018a 0x135600f84d5022a 0xcda371c5c50ba9)) (q (w 0x270406843378712 0x7c3ca868e8e87 0x2d419b84928f9f 0xcde26b84d30ac6) (w 0x157c16b80ef0b19 0x19dc3e786f3137e 0x6cc3a18099066e 0x7c26981b709b2))) (q (q (w 0x1abc05786e90686 0x12f411e812d0d9a 0x66c0cb8199097e 0x2dc00f81b50366) (w 0x9b2077c4d50db2 0x1ba40cdc16d10ae 0x7c34782e3015e 0x2bc37486cd0686)) (q (w 0x197c11c84bb0d5e 0x7c0da81b301de 0x2e449040ef816e 0x1afc1ff854f081e) (w 0x1074032897f087a 0x8e426286cd025a 0x2bc0da81b3046e 0x1f9432140af803e))))) (q (q (q (q (w 0xa4415182a90cee 0x1a3c17181fd05ee 0x2bc0cc8197003e 0x3bc26a86d9016e) (w 0x151c0c98676815f 0xbdc148858f004a 0xb8c0fe84d309b2 0x135436c801f0d1e)) (q (w 0x185a00fc0af0de6 0x22d423e40258bb6 0x16a430440af8902 0x5141978480816f) (w 0x5bc1a5880481df 0x65e1e9845c8327 0x16aa0ccc3f708c5 0xbda0d9c5d502d6))) (q (q (w 0xa6c2c14237842a 0xc9c03642398ad6 0x84417b423d88de 0x16c2231c2a7066f) (w 0x17442e644c58072 0xffc3cb417782ee 0xdc41b6848e89a7 0x6d4177838e86db)) (q (w 0x10620dac6bf036e 0x13242a784491376 0x1abc35f83ff0d3e 0xb1432180c3083a) (w 0x4bc00f82770622 0x153c21d8810836f 0x15f435f83930712 0x7c13b8311058a)))) (q (q (q (w 0x1f4406181b7025e 0xe3a00fc6d9036a 0x7c33b86bf1362 0x6d608882f8803f) (w 0x127200fc01f0d99 0x5b44c541b78a72 0xe260b5898e86e3 0x111406180eb0ccd)) (q (w 0xe4e06188ce871f 0x24f200fc01f0d7e 0x7ac24e443b8186 0x7c36644c983c6) (w 0x135619387d4803f 0xc9c3c1853f0819 0x1366194841289af 0x1c4a2a7c2e30929))) (q (q (w 0x270a2e6c78d064e 0x29c2d5464385b6 0xcc01c818a8cbf 0xecc2934315862a) (w 0x740c643bb8776 0xbec07182f68cef 0x220427185288d1f 0x62c01789468d3f)) (q (w 0x25d20b7c16f0696 0xe40c446af85a6 0x1b362b585828d7f 0xc3236cc5230ddd) (w 0xe6422e46e983fa 0x1a4c2b1890a8de7 0x1512389c6890c6a 0x26440c4456f8ade))))))) (q (q (q (q (q (q (w 0x17cc2e4816d02c2 0x26440c547438b5e 0x216c14147cf8312 0x179a3e8c5290406) (w 0x24121afc01706be 0xd2c32d84730aca 0x193432885e7005a 0x178a326c33b0cb2)) (q (w 0x420d6c2b5035a 0x464a78009001e 0xad625a83f506e5 0x6222f1c2970d99) (w 0xd0c0b685e7003a 0xcf44d6435f86be 0x85441546cd8652 0x1f6e00988728fab))) (q (q (w 0x6600980190319 0x1fe626884cf0a89 0x148a408c4b51295 0x1752415c3b10772) (w 0x12ec1b942018402 0x14242bc41d07ea 0x11cc4a4407f80fe 0x4e2439c4af0a1e)) (q (w 0x22d619e83430bea 0xcf445a85f50add 0x15be091871e867b 0x22d610682030ba9) (w 0x123a100c20b0401 0x1a1a105c4f10976 0x1440c440f981f2 0x16ac2ea820103ba)))) (q (q (q (w 0xb942ea48cf914e 0x215c34048fb85be 0x241634386910d12 0xa762b5829d0b0d) (w 0x1a0434587150569 0x62a15ac6870d22 0x3f4144490b80fe 0x229c48540fd81fe)) (q (w 0x61c0b385d48513 0x7960f281ec9217 0x1c820f6c8cf1215 0x1752467c0a70282) (w 0xa1c2a2490b83be 0xa14074428784da 0x80412383a704da 0x1d0c0b6805100f2))) (q (q (w 0x179c1be839f0be6 0x160203cc8a70b56 0xa1613680e98a7a 0x1b321bec27704bd) (w 0x1caa366c323068a 0x154c40a87650516 0x12ec105848b03a2 0x15c43f684f10abe)) (q (w 0x3044a6420b803e 0xc8c36683810832 0x23aa2a9c09f07fe 0x11242a9472b883a) (w 0x10d42b748158896 0x106401986be8adf 0xe7429440c18182 0xeec40a85e90732))))) (q (q (q (q (w 0x74a35fc449014e 0x1140c540238046 0x4f4155825a83a7 0x9c40b685f291d7) (w 0x30c22588150832 0x1fe404f824107fe 0x103445383ff0482 0x257446788d10e02)) (q (w 0x225a490c3ff0482 0x143c4e3493d8a1e 0x16224a3c56508e6 0x5b4250494b84a6) (w 0xcc42f585c892cf 0xbc01a83670f9e 0x41db83b30832 0x1f3c01a84188663))) (q (q (w 0x17a42e483450092 0xcc600083310bea 0x17ae224844b135a 0x1d924bac9470ddd) (w 0x1db44d2c5650a36 0x26f6257848a935b 0x1a2a417c0bd105d 0x15843858709135a)) (q (w 0x1a3c4c749ad803e 0x1a3e45382150032 0x19c433989470cf1 0x1b844ba86e68ce7) (w 0x6c36685f292eb 0x1a3c4ba840d0be7 0x20bc0b2816b02da 0x106445382e30a1a)))) (q (q (q (w 0x1b324bac3ff0186 0x10743198669013a 0x19d42c88917059a 0x11a41f28010937f) (w 0x2743668669083a 0x10c421a842b0c66 0x103400f8675137e 0x19943a2855f0ae2)) (q (w 0x229c1ff866f0ce2 0x40c084807e8023 0xe7c139874300f2 0x1b340b6834b0732) (w 0x1c4c04e89ad0bd6 0x25d400888a70e16 0x11241ff80c30832 0x1c0400d843d0896))) (q (q (w 0x20bc173833c80ff 0x112c2f585e9011a 0x6c06184190892 0x4bc0e4830a8697) (w 0x1b6a389c01f04ee 0x1c4c0ea85551122 0x9dc38b825f04c6 0x7c2b08905058e)) (q (w 0x1a2c10b81609123 0x4b425880450c4e 0xf94234837306ea 0x1a2430186810e2a) (w 0x180e163871286e7 0xdce448842b06e6 0x1bf41318555103d 0x1a1c48382c704ee)))))) (q (q (q (q (q (w 0x189e00f85610da6 0xd2c218832306e5 0x189c19d88a700fe 0xffc06184190022) (w 0x264225844912ea 0x1fe190843d0e02 0x10321b9c6030d19 0x44313837300fe)) (q (w 0x1c0404c843d12ea 0x30c20c84490896 0x251c37a401187fe 0x5ac0b6868f0dda) (w 0xb8c286882f02ca 0x1d0c039807c80ff 0x114317880b0112 0xec06d83f70c0a))) (q (q (w 0x107442b806108d2 0xe64191839f0d66 0x10f4190801b0696 0x106419d844b0132) (w 0x1b9437883ff0186 0x103433d8277025e 0x1b9436e807f0d26 0x1c0445383ff0022)) (q (w 0xee01987ce8023 0xec20c406182d6 0x170c00280c502d6 0x1ce10a85288077) (w 0x1f646889210021 0x1bf203fc4731379 0x7c0dc4089803e 0xd2e00f83c28373)))) (q (q (q (w 0x1e421b9c01f0c25 0x7c16a43c3803e 0xaf600f82bc85ab 0x1e7a301c01f0ed5) (w 0x7c3e94605803e 0x189e00f87888c27 0x204a317c01f0e81 0x7c3b6468f803e)) (q (w 0x1d0600f87c88dfb 0x11c2004c01f0011 0x7c3e54471803e 0x1cde00f87368e87) (w 0x32111c01f0445 0x7c007400d803e 0x1dae00f8808801f 0x14b20e4c01f0391))) (q (q (w 0x7c116452d803e 0x1db600f87de845b 0x22fa168c01f05a1 0x7c4704789803e) (w 0x1e7e00f89528f23 0x253a38dc01f0e35 0x7c18d47c9803e 0x1f2e00f89708637)) (q (w 0x87200fc01f0fad 0x171442c8201037a 0x3040308315048e 0x17b42f986cd12ba) (w 0x80600d83ff0076 0xc5412385c51169 0x1b342f6895d00c2 0x6c1ff803b0be6))))) (q (q (q (q (w 0x24842be80108077 0x1cac33c406191a2 0xa1e12382868b8b 0x186468844500c1) (w 0x16c408d86f30701 0x17ce00d88a7131e 0x1b9c377856510a9 0x210437846f38faa)) (q (w 0x4ce0e281328f9f 0x1a440e2c20d0a4d 0x836344868b128e 0x1b4c36a89470db5) (w 0xc3c0fa86048fa7 0x1f5613b812f0e26 0x1f4e3e987d78b3e 0x176410681c50ce6))) (q (q (w 0x5940b382db05ce 0x262c417835d131a 0x1ccc2f585e90c2a 0x6c04c843d114e) (w 0x24841c984490896 0xffc061841911a2 0x8fc2b18776838b 0x1b84346858704ee)) (q (w 0x132c26886750ff2 0x11cc2588602841b 0x1a2c34085630a3e 0xad63328689056a) (w 0x20bc0b282db0fa5 0x10f445382011316 0xc8c15a84490896 0x4410681c5072e)))) (q (q (q (w 0x106419d809911a2 0xe4c19083ff0186 0xea15ac92100c2 0x112c45387d1013a) (w 0xe6406184190892 0x4410681c5073a 0x248404c88d10726 0x594339403b87fe)) (q (w 0xec10082b51316 0x11240088419041a 0x23441ff80c30896 0xe4c04c88a71242) (w 0x7162b588428077 0xee1ff803b0819 0x3040b785c71321 0xffc054898f0b7a))) (q (q (w 0x18f20b7c8a71242 0x1f5a100c121025e 0x1e414441c98392 0xe641cf81030212) (w 0x17ac13987ef0832 0x263c46883ff0186 0x179449088a70fb6 0xffc206816d1316)) (q (w 0x24841ff820d0076 0x23441c980110132 0x461ff840f1242 0xcc4366835f139d) (w 0x229c49088d107fe 0x1e61b8816e8077 0x20bc139816b0be5 0x5be3b880108213))))))))) (q (q (q (q (q (q (q (q (w 0xb8c286882f0711 0x24841ff840d0036 0x5be0b78011114e 0x1c02106c2e10bb1) (w 0xcc42f9416f82de 0x103c2068399013a 0x24841ff811b08ba 0x10fc22186f1114e)) (q (w 0x440b7807d11a2 0x23419e42b580c2 0xb7420c85e90076 0xad400d89790212) (w 0x103c20686f1114e 0x234421f844307fe 0x5bc490806100fa 0x143c4a4403b8022))) (q (q (w 0x1cc35986f50962 0xec1cc8323073a 0x1064376833b08e6 0x103400d897900f2) (w 0x229c49083ff081e 0x5bc03080110dca 0x1f642c44011856a 0x171201dc4dd0f52)) (q (w 0xaca030c7930e8a 0x11244e740798b52 0xc4c5816d00fb 0x443c6885d114e) (w 0x42646883b707fe 0x9cc09f890b0315 0x5ac0608033048e 0x2a44c785bb12ba)))) (q (q (q (w 0xcbc4bc84190212 0x24841ff840f081a 0x1ca2084c011114e 0x7140f6416f85ce) (w 0x229c2d5847709d2 0x229c2d581ec8567 0xad6158858683db 0xa7423f81ed0a72)) (q (w 0x17e20f6c0c10566 0x16ac42e847b113a 0x27405181ed114e 0x4243c6840d081e) (w 0xa1214ec01107fe 0x38c072828903be 0xa741d983bd0b12 0x229c2d585d502ce))) (q (q (w 0x11e40e2813f11a2 0x27405181ed08f6 0xffc206878d081e 0x2572072c0110212) (w 0x7b423d80e501d2 0x1e34206809d0146 0x441ff8109081e 0xedc03e40e59082)) (q (w 0x2f44c5841902da 0xe45383ff0006 0x229c22584490bf1 0x11240b7407d865a) (w 0x4fc1db831503be 0x3040c9841904e6 0x17bc2d580c502d6 0x229c197800300fa))))) (q (q (q (q (w 0xffc3c6840d065a 0xd5a001c8d10022 0x11842c683f507da 0x1f62b08571029e) (w 0x11c409784450dad 0x209437940bd84ee 0x234421e80bd0d1a 0x19d4266801108ea)) (q (w 0xc37881811242 0x145c302400381ca 0x2f619d84188023 0x103a060c95d1345) (w 0x9044ae885d1346 0x4260e4865681cb 0x25720a7c76d0db5 0x2174060416f8482))) (q (q (w 0x31420c40c18482 0x4bc3dc81088327 0x42600183ff0cae 0xf0c3e5851702fd) (w 0x130401685030eb2 0xe0435485b100d2 0x229c23a885d0f1a 0x4418441c58462)) (q (w 0x28c04e81c48023 0xffc09782010db6 0xc382803b0212 0x7240a741c58132) (w 0xc382803b038a 0x4bc0e4414f8132 0x2640a786dd038b 0x2220a7c0030e0a)))) (q (q (q (w 0xc3c18881c98586 0xa16044830a83db 0x7b410f82270c0a 0x53e0a7870083db) (w 0xffc33180e50c91 0x802072c8a70006 0x11141ff87450f02 0xc4416480888513)) (q (w 0x1b6c118829d861e 0x13744a587a88567 0x103c052863d0566 0x1ac2159c3ff0cde) (w 0x18420643158f1a 0x1e3431b406187fe 0xffc00f8061014a 0xc3c176823108ea))) (q (q (w 0xacc1ff83150462 0x16241298792803f 0x7c26e87a90efa 0xacc23a80990f7e) (w 0x10f41ff8289081e 0x1e34359401f888a 0x103c36e80990f7e 0xffc00f86dd025e)) (q (w 0x112421e814f01ca 0x39413d84450896 0x112c222843d029e 0x13041bd401f8892) (w 0x1c54190806180d2 0x1a1c3c6840d0d02 0x192c1ff803b0d22 0x1ee400187050d26)))))) (q (q (q (q (q (w 0xffc06040e587fe 0x394332840f114e 0x112c224801f0d26 0x234a00fc3ff088a) (w 0xe743d840c18ac6 0x16142c481db0ad6 0x222072c2910c26 0x53e1858311044e)) (q (w 0x10f438284450211 0x1cac32841098006 0x10f422288150cae 0x2943188121114e) (w 0x11e02383668513 0x151409c81730941 0x14942f3857f06ba 0x14140fe869f0a4e))) (q (q (w 0xa442d7859f061a 0x269c14d85d91362 0x9040b7895b0b5e 0x18c409082890cc2) (w 0x42432480a5013e 0x198c207840d0036 0x7c21e800307fe 0xc8430d4109914e)) (q (w 0x240c3fa8291081a 0x1b4c36e81570ac6 0x2640e283ff088a 0x103209cc43d04f6) (w 0x1b6c3df86b1102a 0x2943228121088a 0x9ec45383ff0cf2 0x29410041c58132)))) (q (q (q (w 0x1540bf42018e8a 0xa260d2819f0d46 0x12f4044815309ea 0xbb4118827b0ce2) (w 0x13d425e82888567 0x184c044863f02a6 0x294176823104f6 0x804188830f0566)) (q (w 0x9ec0e28231088a 0x71600f81090272 0x1c0c07289bb0c65 0x1e842c284210896) (w 0x1efc0a786690522 0x9ec453867b0cde 0xa444d8830681cb 0x1afc2fb81fd0b12))) (q (q (w 0x29c1ff840d0aa6 0x1032144c4490896 0x1b743df86b30aa6 0xffc22584490512) (w 0x804072827b114e 0x7c09c81c5088a 0x186a072c1090132 0x1c02084c7f50522)) (q (w 0x42412f40e581ca 0x1fbc34541098ac6 0x1c140ab81088273 0x175417485968213) (w 0x256c2d589a70536 0x199404f824102de 0x1034190801b0212 0x192c33e83ff0132))))) (q (q (q (q (w 0x7c34486930006 0x7e1ff840f01ca 0x98c1b9824b0e35 0x3962b082c704be) (w 0x17f2084c2d10e5d 0xf943e48009001e 0x245c3f084690856 0x4bc3c68651083a)) (q (w 0x71600183ff0cae 0xa26044871b061d 0xace0a782cb0576 0x26407282018402) (w 0xb1c08442bb84f6 0x1474251819c8213 0x6bc11381510a06 0x4242a883570b32))) (q (q (w 0x4bc0658439071a 0x1c5c059814f0756 0x1584163870b01ca 0xaca084c27b0ae2) (w 0xaec2074315825e 0x7c1ff8445038a 0xb3448441c5887a 0x1f5432480a50c62)) (q (w 0x2242cf840f0132 0x196432b855f120e 0xc2215dc00307fe 0x25cc483871b0112) (w 0x42613d82c70212 0x424207827b0401 0xffc0e284450576 0x1c32084c01f087a)))) (q (q (q (w 0xdd20e2c5550496 0x10c422f8339017a 0x1a0438a806900fa 0x1c342b2868b12be) (w 0x98c0ab8155057e 0xffc06181c504ca 0x192c2b08687087a 0x714131407d8006)) (q (w 0x257c34540bd8ac2 0xafc38680c30aca 0x1f43df8681017a 0x1a1c001864b087a) (w 0x14ac40c407d8132 0x164c2a3855f0eca 0x80623385710b22 0x1c3406185650271))) (q (q (w 0x119438a82010582 0x29431a80f90e9a 0x26403e866501f3 0x103c343843d07fe) (w 0x424222801f07fe 0x103c04c80f880fb 0x1114343807d0e4a 0xc1ff801f0212)) (q (w 0x151c38c401f887a 0x3e6151858880fb 0x1acc0ab84bf0181 0x14f412a40c18dca) (w 0x16fc41780a88213 0x4e61c082e30ee2 0xe42d482e104e5 0x806054898f0b72))))))) (q (q (q (q (q (q (w 0x11dc24c85db0631 0x20bc4c5854505c2 0x25e420c8201011a 0x2274443899b0552) (w 0x23622581390842 0x143441784c50831 0x11241c082e30186 0x229c00f81398896)) (q (w 0x1c041ff840d0036 0x134c29e86668403 0xc8404c80c10577 0xffc2068323065a) (w 0x30415d86628183 0x1c0400f80030402 0x944453808c8183 0x1c041ff840d0036))) (q (q (w 0x7c15d801f10be 0xafe25989228403 0x30410082790cc5 0x11ec4d340c18006) (w 0x3e4151895b04aa 0x103c04f816f0482 0xc04683ff081a 0x103c206801b114e)) (q (w 0xaec00f885f07fe 0x10744bb408d803e 0x269c0de82f682df 0xa7c2ec420184aa) (w 0x187433d42bb8526 0x23600f80c1011a 0x4e2060c1090b09 0x103c206832d0036)))) (q (q (q (w 0xb0645383ff003e 0x1202030c41d00c1 0x714132431988de 0x179a0e2c1570ac2) (w 0x11a20c9c64d0326 0x864311812d07ee 0x64c1cc839d0a52 0x194420e820b0cc2)) (q (w 0x196419088a7087a 0x149c10884ee8327 0x15943b285050a46 0xd0c2d5865b0c16) (w 0x1c0c2be835d068a 0xc8c00188a70cc2 0x82c4b487ec8417 0x1d4c318809d0326))) (q (q (w 0xffc32b86590ae2 0x64e00d843d0006 0x18fa0e2c2790389 0x1b4c3a980bd12d2) (w 0x9e41788571038a 0x103404c843d0326 0xffc22282c1081e 0x4e2046c08d003e)) (q (w 0x25ec20c40bd865a 0x19c2064c0b90192 0x229c30e83ff017a 0x234207840d0036) (w 0x19a205ec3ff003e 0xc8c33c833b10ae 0x30c09c87570832 0x42c096862505c6))))) (q (q (q (q (w 0x103400d8321114e 0x2f41ff801f081e 0x64e04684450cde 0x12fc0b780c90f7d) (w 0x14142cf40c980d2 0x19a4191813882df 0x192433781930192 0xc8404c88a70006)) (q (w 0x234207840d0036 0x2f422283ff003e 0xafa00fc01f0c3a 0xa22046c56302ae) (w 0x2f60a782b90592 0x532064c27b0565 0x10740cc41398b82 0x22e42ac86ae829f))) (q (q (w 0x23420c9c56105a6 0x1414383401f803e 0x14dc0fa86fc8333 0x13dc1f789ab0b1e) (w 0x190c32341c58ac2 0x4ec23f420b9022 0xace0fe87388513 0xae614f814704a9)) (q (w 0xbea15fc3dd11c5 0x692160c2e1040e 0x55c4b984bf0e36 0xca619489b88663) (w 0x1b9c193808d0dc1 0x197426784cd130e 0x2361908003003e 0x246a19cc841003d)))) (q (q (q (w 0x21ec20886e10132 0x99414485e6867b 0x23438080990036 0xce43788561067a) (w 0x197434e837f0996 0x92411f86750006 0x7c26784d10a8a 0xe4286408d87fe)) (q (w 0xffc04680c50832 0x1bc43dc80e4811b 0xffc046868d1082 0x7c33a80030cba) (w 0xc32e867504f2 0xffc48a4003803e 0xc00f84cf09a2 0x123c1ca802a8007))) (q (q (w 0xae28984a6803f 0x4611880110b3d 0x6e2046c2d30fc9 0x142c0dc40e589fa) (w 0x12e41aa873e8513 0x22543f982888673 0x6840d281ef0dfa 0x2cc15e825e8513)) (q (w 0xa260ab8288857b 0x124424680270751 0x14240b9849c804f 0xd5e27187b0867b) (w 0xd7e2168433001d 0xdc629483b50a49 0xdce28c85650ec9 0x14a21bfc43d11f1)))))) (q (q (q (q (q (w 0x7440e43898792 0xe7e0f7817e8733 0x2f205bc0b709d5 0x87c18743a98252) (w 0x2f609080bc876b 0x20621dec5c30b6d 0xb7410643ef8462 0xffe0278368841b)) (q (w 0x22220cc1f10e6d 0xf1440f4421920e 0xca21e2c5710b36 0x1d3c30c43298626) (w 0x73c044444b84b6 0x4843ad87170616 0x13e404441cf859a 0x119e323871708bf))) (q (q (w 0x143c323845f0a61 0x104254445f8f12 0x4de28d813688e3 0x4da23bc2410f65) (w 0x4de34782cb0112 0x1dd223cc8530459 0x16419c44998666 0xce628888f280b3)) (q (w 0x392250c4af11b1 0x10dc2c640e58aea 0xe9433f44a389f6 0x16440728592874b) (w 0xe942c640e585aa 0x2e408f80d085ab 0x131610382ba874b 0xc7a267c13d04a9)))) (q (q (q (w 0x62a04bc097084e 0x157c484431f8092 0x53e096814e89a7 0x128a19cc4b50671) (w 0xc5c3b344a38abe 0x13a6453898e89c7 0x142277c3130bcd 0x229c0454051914e)) (q (w 0xcc613a83308117 0x2f20f6c27503d9 0x157c07240bd84f6 0xc4e18985e881cb) (w 0xd5a008c2750021 0x5cc4c242758996 0xd5e0a1876882e7 0x1cb227ac4e31311))) (q (q (w 0x26da281c56105a6 0xc9c208450b855e 0x147641b87168a23 0xdd2012c0250a01) (w 0x22ea1bac0db1052 0x7f44d04501889e 0x151628288248a57 0x10e40f884230b3d)) (q (w 0x13c425d81c50a62 0x1bf428b892b117a 0x1a0e2c5710fda 0x164c436857503aa) (w 0xb4c21a87350b42 0x84410385da800f 0x1bf428b852e8aa7 0x15c40e287ed07ea))))) (q (q (q (q (w 0x7440af41c589e2 0x1dba0afc4730942 0x1e3c29b41d18522 0x6e22bfc2fd03fa) (w 0x161e2b086fd106a 0xbea225c1430895 0x24fa262c2f9098a 0xc422d0c42b0862)) (q (w 0x58a20cc30b0832 0x860cf802103aa 0x1e7a0b1c1f10371 0xa942ec41f18aae) (w 0xaac2ec45b9852a 0x4f409a42ab8532 0x4d645382410286 0x105a023c3dd008d))) (q (q (w 0x101c4e84405880a 0x16ee062883a880f 0xaac04d80a10b5d 0x12862af84a08557) (w 0x260a2dec2410f49 0x4dc23345bf8142 0x170e1e0853288cf 0x1716120816d04e1)) (q (w 0x171e13d80690eb1 0x1796118827b0611 0x106a0afc4af02bd 0x6c417745e78186) (w 0x113447c42ef835e 0x17ae0b688068bd3 0xcae0a2832b0901 0x74a2f7c12f08d5)))) (q (q (q (w 0x30c4a841d383fa 0xdce22783728be7 0x30c33385430fdd 0xc5613d83148bef) (w 0xbea2fec5b9135d 0x17f62fe82e103fe 0x832301c7db1285 0x182e17e82f90422)) (q (w 0x124c2478473098d 0x63419084db0276 0x85c02687fd0a52 0x13040d244c786b6) (w 0x182c16085b88c2b 0x133436c45b98bea 0x26c34b460b8996 0x186e2ab84ac8c33))) (q (q (w 0x15fa144c4bf0511 0x15c427887ed0522 0x188e41987ee8aff 0xc72312c2a112c1) (w 0x18c625284a70086 0x182e37783d90c15 0x18ce33a88b70d19 0x6ca31ac763081d)) (q (w 0xe7427541b382ce 0x47608e845a8c6f 0x129c252804302f9 0x12960fb87e888b7) (w 0x18f62c8829105f9 0x3341bb463f8a8e 0x122424387f506b2 0x157416b8473090a)))))))) (q (q (q (q (q (q (q (w 0x16442c682d5133a 0x3362b98387071a 0xc2b0869b0cd9 0x93400580cc85ab) (w 0xa3416b809101ba 0x15cc1c38591133a 0x15cc31f82d5084e 0x18ec178810b0856)) (q (w 0x2461fa80030246 0x244214854d0c79 0x42c2b986cf0432 0x11841fa800308ca) (w 0x1d2423240918856 0x18b400180910856 0xc215846107ee 0x294150881c8123))) (q (q (w 0x23e443586c8819b 0x163426d88bd0d8e 0xc9c066866d0ac2 0x1a14353863b0d8e) (w 0x48c09683fd117a 0x15cc1c3838d122e 0xc215846508c2 0x205c31240918122)) (q (w 0x1642066c5470e4e 0x18e434180cd12d2 0x11942b989170246 0x165a048c0910856) (w 0x33633586b512fa 0xb9c18a81350ca5 0x26c35a86bd0b2e 0x95431c81db0142)))) (q (q (q (w 0xa44166868f0d2e 0x90406685470b22 0x10ac34187310cd6 0x26742c340cd8ae6) (w 0x1c9c33589a511f2 0xb8c31185970d76 0x114c38783870186 0x24435a85730856)) (q (w 0xb2c2c940cd819a 0xc33640dd89f2 0xc30042198cd6 0xb2e193886a851b) (w 0xb5619d85050fe1 0xb5e4468003127d 0xd6627284dd134d 0xdde4398043128d))) (q (q (w 0x21421c3c2ad099d 0x1a12102c205040e 0x131a103c6830006 0x15a413a438d87ba) (w 0x184c18543fd8ad6 0xc35b41298252 0xa1e14385d0884f 0xd361a684e30bda)) (q (w 0x4fc43281c1030d 0x9c412385d0827f 0xd341a788610c22 0xa8c17b41c18006) (w 0x10a627884a0869b 0x1186458833f06c1 0x86a242c5710fd9 0x27c32f421b8bbe))))) (q (q (q (q (w 0x1226201840e890f 0x40e22a810308b9 0x126a167c2cf081d 0x1e7224dc49d1152) (w 0xc42250c4dd064e 0x233438444c78c5e 0xab40a38108899f 0xa3444641098f7a)) (q (w 0xe161c583850722 0x95412b80a70299 0x181a121c2930486 0x1ad21c5c0ad016a) (w 0x14c3034391864e 0x17c303405b80b6 0x1324431405f80aa 0x44417e44c988de))) (q (q (w 0x8540c344e38426 0x153610a834c89f3 0x37a0fcc47103f1 0xa6c0d940df884a) (w 0x11c61208928884b 0x117422b83b307c5 0x3cc16c80fa87c7 0xb6608c896e81e7)) (q (w 0x11722aec111121d 0x8ec2cd456b9102 0x161e12381b28477 0x115a14ec1210539) (w 0x1a3c23c45d18c42 0x13cc03f4225844a 0x21cc1bb831c88f3 0x100c0d98270863b)))) (q (q (q (w 0x45422e45df8a86 0x11661ef84588c03 0xc4a310c861115d 0xb8c49c43138036) (w 0x6fe0df82fa8c47 0x16743cf81fb0ec9 0xf2c41e41fb8ae2 0x13743bd85108c4b)) (q (w 0x18841ac462f864e 0x26c2c285890a72 0xd6615782410d2e 0x58e14581cb02c5) (w 0x72e2a585471111 0x14e63c5853d070d 0x2352204c4090af5 0x1ed431d457b8ac6))) (q (q (w 0x18f635a866d0da2 0x16240ef839b0e51 0x23a442f82fd05f2 0x1fc014842883bf) (w 0x157c0fd402989e2 0x1134048407f886a 0x7ee2af84988123 0x7120f8c54b03e1)) (q (w 0xb8445241c58976 0x83c0d582048853 0x81618b85de8357 0xe320efc84103bd) (w 0x7cc03b420f8302 0x21a203bc0870102 0x136c497408187ea 0xa8c19080f90182)))))) (q (q (q (q (q (w 0xe544da80f283e7 0x103c420831281e7 0x132c3194313881a 0xe361998478862f) (w 0xbea23cc5770bd1 0x189a24cc2db0222 0x1e2443445df8eaa 0x15e40f784a68bd3)) (q (w 0xe120f7c5650aae 0xc35c40098012 0xb6431646278d8e 0xc36286a70c76) (w 0x18ce095812f0166 0x18fe25883350921 0xa06140827f04dd 0x157c278881b0fd9))) (q (q (w 0x45e08b890e8c87 0x191636480030d75 0x235a0dac2a30369 0x1b42324c3df0226) (w 0xdea325c6c30006 0xaac390434b8696 0x152444c42ab8ede 0x100420183288c9b)) (q (w 0x1572328c413081e 0x12ec1ba455d85c6 0x7641d684fe8977 0xbfe1ef82fe83b3) (w 0x5a628481690939 0xeb626e889d0455 0x166232bc7af04dd 0x13ac44e46598a92)))) (q (q (q (w 0x2a232dc60f0702 0x6642ef465d8806 0x6dc2c041998676 0xbec27581dd03c2) (w 0x23a439482e50992 0x6de2fa860d10e2 0x16020efc1df08b9 0x16a20f0c4550736)) (q (w 0xf64300439b85c2 0x5e00b867689d7 0x67c0d2803d02fd 0x8a425e8153007b) (w 0x1b143dd863a82ff 0x8943d3822c833f 0x89611882c70ac2 0xb1c11282d10611))) (q (q (w 0x1854319422584ee 0x2240a8837d0196 0x7a435a823104ee 0x10f40cf40cb8bca) (w 0xb1409783010022 0x4613b876d0196 0xb5a065c2770ed9 0x1f840f4c0910a02)) (q (w 0xc0620e81e885a3 0xc041c18431132d 0x14ca180c6c506b6 0x14541f3859f02c6) (w 0x10ac218888d089e 0x15c445e84f10fda 0x32e065821882c7 0x116a1c1c2af0d2d))))) (q (q (q (q (w 0x15942878473095e 0x145630282188a03 0x1a5c31d80a50d69 0x180614882cd0bbf) (w 0x23e42c585c312b1 0x15c4233850f0f12 0xfd425a85e888cf 0x10ac218888c8b17)) (q (w 0x33622680cc8b87 0x22322f4c2c70431 0x15ea302c44d089e 0x16722bdc473095e) (w 0x161a2cec5650aee 0xc36042498492 0x185614d88448b0f 0x22aa319c5870d9d))) (q (q (w 0x3042c4847b073a 0x14ec053840d12b6 0x20e12085850106 0x13ba32fc0030d9d) (w 0xe7400e847b005a 0x1e6c20983850806 0x2ac0588721081e 0x203c12f40b18132)) (q (w 0xb1e16387170e16 0x13fa198c0690661 0xc31c439d8756 0x109c36244ef8c76) (w 0x3e204800e8cc3 0x11aa204c44d0b39 0x13743b943f387e6 0x37e06f80f08cc7)))) (q (q (q (w 0x1ca2078c3f50695 0x75c27f434b9102 0x101621f840483af 0x31606283450835) (w 0x229c137824904e5 0xd1628c88fc8493 0xb5a1b1c33b06c5 0xab4212443f8862)) (q (w 0x7243a04425914e 0x29c21241c98e86 0x77417b44ff813e 0x12b40fb817c8ccb) (w 0x18ea334c5190b36 0x22335c6850552 0x10cc1af842d001a 0x3609383f28013))) (q (q (w 0x18bc4e282910fd5 0xcaa1afc3270942 0xcae13782490a82 0x9bc12484e501d1) (w 0x10bc21b82d68493 0x10b6149817687e7 0xb5a007c24f001d 0x113416b424f87da)) (q (w 0xfb600684650fc6 0xe6a21bc16d09f1 0x10cc006439b85ba 0xb161628218801b) (w 0x16ac4d384e70bf1 0x15a404d80a112ba 0x161434b85890a76 0x113612082af12b6))))))) (q (q (q (q (q (q (w 0x11342c283b10f81 0x40424a44a1855e 0x40622a845d0206 0xc32944e787b2) (w 0x194c001865489f3 0x18be04c83828ad3 0x166a040c4b50101 0x862329c517123e)) (q (w 0x93410c40b38166 0x26a408586e8849b 0x1b04282843d118a 0x4dc32387ab103e) (w 0x30c195466d8aca 0x22421081bb0d72 0xd743c1432b85b6 0x106c29186b90a7e))) (q (q (w 0x136c27d8219082e 0xb5c2c987310186 0x10f433084090b42 0x207c33686c10a0a) (w 0xcac32387ab078a 0x1af409b85710aca 0xc54330432b8006 0x18ac2228954882f)) (q (w 0x13e420b80c90256 0x862195c0030656 0x54410c427784ee 0x986130821882a3) (w 0x862132c2650431 0xadc10c426384c6 0xb0e1618218856f 0x862133c2670431)))) (q (q (q (w 0x2b410c425f84be 0x2d605a8218815b 0x86220bc5610431 0x9e410c441b8ac6) (w 0x5560aa821884f3 0x86212ec25d0431 0x55c10c424b8496 0x56e0ad821882af)) (q (w 0x9f20aec15d0431 0xb4c10c427d84a2 0x13e637e821885a7 0x862291c7410431) (w 0x1e9c10c45618fe6 0x9a613482188ac7 0x8622a8c5510431 0x21dc10c464f8c9e))) (q (q (w 0x19be3a982188cdb 0x862296c52d0431 0x23dc10c46718eda 0x19d64a082188ce7) (w 0x86233bc92b0431 0x226c10c46799276 0x19f638982188cf7 0x86201dc03b0431)) (q (w 0x7b410c467f8faa 0x64e0c9821883db 0x86203ec07d0431 0x23410c42bd857a) (w 0x1a263968218811b 0x862003c0070431 0x71410c45038a06 0x57e128815e838b))))) (q (q (q (q (w 0x862010c2510041 0xdf410c42898512 0x8e128802286fb 0x18f218bc251062d) (w 0x944079463d84a2 0x946326821881e7 0x862112c2250431 0x4410c438b8716)) (q (w 0xcc619882188023 0x8622bdc57b0431 0x135410c42c7858e 0x7260e4821889ab) (w 0x260a10cc35f0431 0x1092197c32f0ea2 0x1a5c39080bb0282 0x6321afc4950ef2))) (q (q (w 0x12ec1bc464d842e 0x12ee09783f50e3e 0x264052827704d1 0x7a621881e88d1b) (w 0x9c40ba83730d91 0x19442078543017e 0x170c1d781e90d4e 0x1ad434686b50d96)) (q (w 0xe2a0f4c43509de 0x9dc3288269005a 0x9a6365868d0e22 0x9a2218c4730c7d) (w 0x10d427786b508a6 0x9a60f485c3075e 0xc7a0f4c41d03d1 0x5c4367814d0406)))) (q (q (q (w 0x17d439486430b92 0x194419383230d8e 0x7409d86990d96 0x103c20084130642) (w 0x5340f486a6829b 0x11dc0e182910532 0xebc13480a50b5a 0x1ad421a85c309de)) (q (w 0x5c62298300829b 0x105c2f482770831 0x53430284648387 0xc441f784ee83d3) (w 0x144413d8099014a 0x11f4241853f133e 0x1a9c35a8627064e 0x164c26d81710386))) (q (q (w 0x88c03a4269829a 0x1954107862d07d2 0x9ec06782d70372 0x164420c85730aea) (w 0x1c8c2af84fd0d9e 0x5c435381e904d2 0x9a203ac14d0b26 0x5342c9807509f6)) (q (w 0xb3423b84ee80eb 0x5340e180750522 0x7b203ac12f0d6a 0xea431e40cf825e) (w 0x1d413d80cf0482 0x5360178270819f 0x2240b8c2770615 0x106c239849302b6)))))) (q (q (q (q (q (w 0x1b3c2c586a68387 0x70c36384dd064e 0x1d432586b50642 0x19f20e1c4db025e) (w 0x70c20981e98132 0xe9c141816d0d92 0x69c0d488470536 0x1ad403a864b05e2)) (q (w 0x6a614880cf0caa 0x104c20180a30365 0xbc403c81c3081a 0xa4435a86990d96) (w 0x1b240b381c70352 0x1e6067865502da 0x192c03c84ff06bd 0x33c32a86b500ea))) (q (q (w 0x7a420740798d96 0x1e43bc826d0a86 0x19f203cc2910d6a 0x3a404c826d09fe) (w 0x192c36580790f36 0x33c32a86b500ea 0x26416740798522 0x1d432586b50cfa)) (q (w 0x7d444b86c88353 0x9dc136830f02da 0xbb42c2853d0ace 0x1d432581a90a2a) (w 0x1e40678655025e 0x70e42281b28353 0x1a5c053809f070e 0x6a40e3c2410ef2)))) (q (q (q (w 0x192c34c86cb00f2 0x33c32a86b500ea 0x1b2433f889680f3 0x9c4207816d0132) (w 0x161429e85670a76 0x195435a80750c96 0x6a603c82db019e 0x27c1c381c304e1)) (q (w 0x6a41208697014e 0x1d432586990d96 0x6a606786550d6a 0x1c840a08205081d) (w 0x1b2c13b82ad09fe 0x195435a80750c96 0xa44185827f019e 0x4bc03c82db0352))) (q (q (w 0x9c412082768387 0x6a4148830b0386 0x6a603c82db025e 0x4bc03c82db02e1) (w 0x1c44107864e82e3 0x34406a85470aaa 0x264316823b0d9e 0x9dc20785230ce2)) (q (w 0xa442c285670a76 0x1d4325845302e2 0x33c32a86b5025e 0x6a405c807905b6) (w 0xc3c0e980d081ab 0xb9c17485d882e3 0x2ec0d441c38b5e 0x74c46781c283a7))))) (q (q (q (q (w 0x9ac06a8387017e 0x33c32a80790352 0x192c35a86990d96 0xe6412d407980ea) (w 0xb5424740cf814e 0x149c1b3854b02ca 0x62c190813b09b6 0x19343ff83dd041e)) (q (w 0x147c10b804d0fce 0x123a06ac18106b6 0x6a627985370742 0x113422184a108a9) (w 0xabc453858509a2 0x7a61f2824e83a7 0x83e0d9831f0b5d 0x137427286e30265))) (q (q (w 0x11cc2b281f88267 0x7a438785ee842f 0x114c1b980cd0b42 0xb8c341832b0d4a) (w 0x1d1c38782d0819b 0x114c35a832b0d4a 0x1ae2127c2f10d76 0x1924360425b8632)) (q (w 0x9ae09580ca84d3 0x9fe2a3855504c9 0x100c13686210385 0x5bc4b342838a86) (w 0x7220b7c19b05b6 0x37c07d419b84ee 0x9c206fc1b10592 0x18ea0b5c16b017e)))) (q (q (q (w 0x1a14090874b05b2 0xf4c22085f48363 0x18b20e4c45d08ae 0x42c095845d07b6) (w 0x18ec2ca86d0855b 0xb3e14882a10546 0x24e43b7839b0271 0x7cc3d04139814e)) (q (w 0x4ec13241f38546 0xb4c059826285ab 0xbac263837c8603 0x1c8427f86b4863f) (w 0x195436580c10ef2 0x6cc21288448647 0x5043bc84950176 0x1a6436586550646))) (q (q (w 0x2240dd82db017a 0x1d7433440bd863e 0x1b2402683f30016 0x6540c6881901be) (w 0x18b40fe822d039a 0xc442a3854b133e 0x241c2b886550f22 0x2f436880c9039e)) (q (w 0xc7c175808905b6 0x324483899e8017 0x1ad4052863d0e42 0x2c05ec63b0482) (w 0x1b42005c089063e 0x19544cf835f0842 0x32639082db0d96 0x324113805f0339)))))))))) (q (q (q (q (w 0x2ac09d877902ca 0x22416d80bd0e42 0x39a055c00b0132 0x150c035826f020a) (w 0x103c02d8223010e 0x115c1e483df0c5a 0x18ec367810f08ba 0x2ac0598671015a)) (q (w 0x26435a80790d8a 0x2e17582db0016 0x2c28a82c90179 0x177a005c08905da) (w 0x1ae14885150c26 0x21e0f381eb0ef1 0xed4005806b0615 0x8c03b406b8016))) (q (q (w 0x136c1ef848f0c5a 0xdac28285250a4e 0x23d4253835506de 0x1594258847303f2) (w 0x1eb40b2816d0d92 0x195406d80d10172 0x136c1b6402383fa 0x159425884730952)) (q (w 0x594364813b118e 0x62c0b0818d0c5a 0x2c4011804500ca 0x15f432a863d06b6) (w 0x7f403c86c50482 0xa6c22082748047 0x14a41dd83fd0b0a 0x26a41ec808708aa)))) (q (q (w 0x1a640fe80230d4e 0x8e03c86c500d6 0x76c1fe83cf0205 0x184c2c28589038e) (w 0x1b1401183070522 0x1a6436580790c7a 0x1954120857d0016 0x266436386b500d6)) (q (w 0x5c2011c06b0caa 0x5b404c87ad0172 0xa44055c6c90d2e 0x2c187830b0f12) (w 0xb18caa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,1769950938648330244),(3,76472970819325192528101428),(4,123709890871453),(5,869299743792300118),(6,1013428677172764817),(7,74357940935334443680751763),(8,1085473624410472500),(11,37936372719621),(12,26391030702085),(15,5111761501465224958596606862622853),(16,586853704731351955505675550773),(17,58337459918869650234589237),(18,33551602663459632861003820),(19,73753035317191153793925269),(20,76473561187227784720392392),(21,74357830281905344559308966),(29,6789068420597026693172),(30,70126183868681498664444068),(35,508946894765039623),(40,2656412220204165152772),(44,69823878770930478168055943),(45,80274080735318),(46,62871559003799854209179781),(47,92918531563606),(48,1085491218744901801),(53,869295894494969942),(54,563012082607079492),(55,62870636653085369849487502),(57,508966136890007593),(58,139103321989206),(59,62871743399174749788635270),(60,15101075542),(62,1112492474402766900),(63,9335160512714548953245),(64,1085494518890438832),(65,4612190468319729909813),(67,7449518127),(68,12953575596),(69,1918587497101152796676),(70,1139511871801630772),(72,139103322202328),(75,1728667),(85,4665432111125813908431213177511977),(86,10000425012),(87,88255311515560969450618884),(88,72844901903748560813998133),(89,10537312308),(90,10000310324),(91,277331515939669825596911108140),(96,68723503702052),(98,51682885574663),(100,7121303492345463218196),(101,132504104468532),(102,9335092956511852986431),(103,46733271146501),(106,9076829470707073490961),(110,1139543211641413805),(114,1139536614571491485),(116,8389492787),(117,51682885394454),(119,454917444138770437),(120,596757224935098662196595654792),(121,5111761502976050173704969630416949),(124,68726725025845),(126,4501275802401721557015),(128,6510215221),(129,6510215231),(132,563012082606710829),(139,292768063391244305),(142,436900846270685201),(148,8301904132363334828189),(153,2535581007852476854415173825634308),(154,2150150837085292667578302660231172),(155,139103724642493),(156,17614299425296560176395397174130966549),(159,463926289976598566),(165,10773132750418941878276),(166,27490340904967),(167,1013431976714641553),(168,95119098552372),(170,92919806599220),(171,125905424130100),(173,125905692565556),(174,125905155432500),(175,604187585659801015770145947701),(176,56628070391816),(177,1139543212245655638),(180,508963389318750249),(181,3355779079),(183,122052703469609),(185,6912614447),(187,262474118076930293647676858374),(191,72846267165480795585749161),(199,382843355815911461),(201,1139534412125544500),(202,56629010014249),(203,53331481927712),(204,5111763977345266689931449511764069),(205,106113610686516),(207,123155772063830),(212,8892375604549393973412),(213,152464114477142015958780081212701322723377),(214,307041168638452088749129302044),(216,725126823906115601),(217,262463237744544753136515039236),(218,562985691710398481),(219,20771459326489340990330418213413199904),(220,12483674284),(223,292768064733552672),(224,83818490240791988222528740582297692281824029912121348),(225,32038969473756369778688004),(226,1139543212245458996),(228,122407650382616880071852064),(229,1103514415360712870),(232,12684009508),(233,4612122915423555747869),(235,1135037413527748797),(236,138554371768461),(239,309514329593235973809168154656),(240,563017030140936269),(242,4058562946884010631206),(244,123709689569481),(246,106114214789172),(247,9261337509272361509036),(248,1139535515060002990),(249,8560320643241081315381),(253,9335097462319832735945),(256,16616688747296235092697038377055305734),(258,262468981064588178354757353476),(259,1572928),(261,9335137995814312919093),(262,1819512527936544812),(263,67294317402788548294547841876412743684),(267,8560329707622524846231),(268,55615199897253658359308340),(269,119687788433222472697184272),(270,277330607695589446404865884176),(273,106115355779217),(274,139104395730996),(277,123314603042287727034376258),(278,132504104681649),(283,508942496182009897),(284,68726724976693),(285,5071211539954916488957361105666192),(286,4612194981816908292169),(289,722987209224391705216009207848),(290,2150098844208105591415719610859524),(292,37783101304533468181610500),(293,12550823988),(294,12013690932),(295,1139534413735706708),(296,1130504672546816052),(300,454892702778335252),(301,1026877345527005220),(302,101716839407668),(303,846777896022474804),(304,9002857885867223318580),(305,9002857885867223187508),(306,9002839868169239298100),(307,9002857882567748780084),(308,1080917242722025489),(309,132504104345652),(314,309519165997544756919495245870),(315,12953526324),(316,12416524340),(318,105565532782645),(319,1112490274037334068),(320,4094124054),(321,2150190463256988754161039168552964),(322,869298094524956832),(323,118780872928278789386240038),(324,76473007604735745788543028),(326,80273342496855),(334,106115221553309),(341,32038969428721474224758790),(342,869283245278806089),(345,105015239254048),(346,563017030878732317),(347,106115557187636),(348,454899300049502253),(349,14905446628856040955950),(350,828757999954927668),(351,508967235931873297),(352,62126769430560),(353,106115557072948),(354,106115556941876),(355,626471413208862993689460506676),(357,486445391383535689),(359,8707876559990429294645),(360,1139534415280021664),(361,139100905775156),(362,9002839868168164769829),(363,14631420108),(364,53331213131793),(375,12886466733),(383,7584096273),(384,9335151480773127938100),(386,53331682893841),(393,309515236287632218775406346312),(394,139103321989289),(395,864759856120029237),(396,56631627382820),(397,981897982156251301),(398,1085494519158915272),(402,508962288800735305),(404,262470492295739760873408970758),(405,1139537712270467145),(407,454910295165534213),(408,1031434828539830324),(411,508942496182009901),(412,9076883578784056991945),(414,62129319985199),(418,127008694198462),(421,20771337592412197324946041076980236332),(422,562985691710398512),(423,1648379043718479918),(424,12027736550504854511622),(427,56631627259945),(428,37783101291024869128208413),(433,896260311211343880),(434,454910296508121096),(440,62129655373872),(441,139103724904655),(442,4624936624419614004798506415685768),(443,132506655170695),(445,72846340934460285912645768),(446,869298093182582836),(447,137455128600671),(448,15053020595190753755202),(449,68723033743380),(450,9798992004),(451,562979093835259945),(452,114906549289008),(453,81922609561652),(454,9003096602489420095689),(455,6510272577),(456,55531109163077),(457,6510272597),(458,138554573168781),(462,1135037413527888044),(463,126455716831366),(466,6789108965640204517399),(467,4094124070),(470,1010196855158174859230102298690),(478,2400521),(481,76171219038349435975631020),(482,139104731390142),(497,101553901355192311743774736),(502,8302025743845314240657),(505,139103053660317),(511,653656521952603979257793789956),(514,53332421566486),(515,6308945939),(516,127008694296766),(517,1639378441399312433),(523,16980549684),(525,16443547700),(528,139103590424767),(530,309517048606306346713332465668),(531,15033172055),(532,35737282281494),(534,17614339910880350967769306588158156806),(536,9003051565391755378821),(539,508963387104108580),(541,6308945958),(543,1139534415615705294),(549,9335043348743948935188),(556,508960090515283985),(557,74357719601440902301991080),(559,1139543212447031489),(560,463924642991120452),(561,563012080190865453),(563,9335137995815856611521),(568,68723839246372),(572,132506655138011),(578,139104396026044),(579,14647097636781151133702),(580,5704417299),(583,1062977070777794724),(586,4161183766),(588,105007722922001),(589,98531513046213137300832328),(591,56631627472937),(593,1139548160047816861),(594,869295894897680544),(597,1071984270166769830),(605,596755108982805387624687534216),(610,122105677222655503794348064),(612,463926291318824992),(615,76473413518675958738165908),(617,1139536614907150493),(618,6936804489577269633076),(619,454910296507981865),(620,46734143291397),(623,508962289807368260),(625,35738154770449),(627,62128917127221),(628,1918587496001439842308),(629,62128917127233),(630,110016824881920224040419396),(631,1277980),(634,17614299395583884019244364937715302404),(636,139100905914420),(640,1085494519158653096),(641,1139511871331786804),(645,68725181423645),(646,5839003686),(648,454910297112125460),(650,106115557081140),(654,1139548161054449852),(656,37480722203630075017445425),(661,6789163017631221293095),(662,9335160519309470924852),(668,4612194960922965811241),(674,131398552559657),(678,4612194960923569856553),(679,4362510358),(680,76473671863186975331123252),(681,15089945617330784911409),(686,4362412049),(688,1022420481855488052),(689,73752887558569537844871220),(692,1376296),(693,563003285440143392),(695,1139543211977023645),(700,16845750444),(701,1085494519158644788),(703,76473450466229837445472288),(707,16107044951),(709,1085494518890438849),(715,5838979125),(718,127008492970174),(719,15973728446),(720,1139534415615606868),(721,15089914069593136472110),(722,1751936540138848260),(723,7121298997547969544253),(724,1751958533056086060),(725,1787965337157812228),(726,46732801245204),(727,1823994134176776196),(728,1842008532686258180),(729,9076897086833690296498),(732,2292174755704676234238833056808989),(733,47832111587335),(734,55529364168745),(735,454892702778236933),(737,1139534415615606870),(738,56628405936150),(739,1085478024068276390),(741,3350821),(742,55531042054180),(743,252559716987521837668862312452),(744,85771571437662),(745,14352044320389790793794),(746,1783483730447679532),(747,14499618272979467206722),(748,1819512527466643500),(749,1842030525603495980),(750,486444287844851717),(752,68727060865060),(753,68726725025851),(754,1085473625820594345),(755,6308945990),(756,139101174472756),(757,463926292795433001),(760,3318087),(761,6308945982),(762,14942340130748496445506),(763,56630687899713),(764,14610298737421724516418),(765,3318097),(766,14905446628854698606621),(768,1139516821281095733),(769,17614360195767043513140632423468539910),(770,123710025072726),(771,80273342496854),(773,131948576776265),(778,8389091381),(780,32988905840659),(781,9261373541367915528358),(782,5839003701),(783,1085494518890438791),(784,56631425908743),(785,6510092348),(786,53331616145440),(787,1867876),(791,81922005311517),(792,74357719601440902302253256),(793,1966192),(794,46733271146516),(795,13429734148748914237484),(798,1134992873776128050),(802,1884262),(803,139104396042430),(804,62128917241873),(805,2064508),(808,3911092592480604028934),(809,9224480054870099493039),(811,47833453936662),(812,135256373838046),(813,8275532637153536987395295413813292),(814,83419017873729301931794436),(815,16107044949),(816,1835104),(817,563012082606768164),(818,292768064666460199),(819,5839003698),(821,864776898751414333),(822,134698496589876),(823,1139548159778988084),(824,1085473625417711668),(825,1031427680103465012),(826,81922609545268),(827,1139543212245098548),(828,125905423982644),(829,6788964824609578360884),(830,1013416031648120884),(836,9002857885865813893172),(839,139101174472878),(843,4026966036),(848,2048766033420227578026672261546020),(849,1085497268071956649),(891,4362567712),(892,4362567709),(893,68726725189700),(895,139104597410012),(900,139104597278908),(903,119303454752840),(904,119303454769224),(907,139104597409980),(910,106115691282516),(912,3557064724),(916,262470492037476332793191841836),(921,14942340133497879494722),(925,101710597357608),(926,81919253839900),(931,88517129175104),(933,88517129191488),(943,68727664451613),(944,68727060865084),(946,139104731644126),(949,1108018015457779889),(951,4026966052),(952,8389140509),(956,4161183782),(959,4169419059958408093734),(962,869299193499615293),(963,1085498367650955437),(964,132506654875825),(966,55531042127945),(967,14026547232),(970,68723839246356),(971,563017029335531597),(972,60480052248614),(973,68726725189652),(976,68725181546556),(977,454910296977907782),(981,139104731644094),(982,3557081110),(987,4362510374),(991,8301940157860812161172),(993,508960089106317320),(994,1085498367650930864),(995,60480052420678),(998,62128917159968),(999,2064491),(1005,22542538678277),(1006,972878685790273671),(1019,1126035159524974767),(1021,1071984270167023782),(1023,508966136420106257),(1024,60480052568102),(1025,72846082459336082153635976),(1026,56631627399206),(1030,1080943081043664937),(1036,626470203840285489743847989396),(1039,139104731513022),(1040,4362469408),(1041,62126769381408),(1042,60480052568105),(1043,6510305312),(1045,62129655373895),(1046,696387),(1048,1080994217999442092),(1052,62128917176352),(1055,1010193228122421059865476087840),(1056,1024107),(1059,8389091357),(1060,46733405241364),(1061,307042983687519092713074475052),(1062,4362461201),(1063,55531444805705),(1069,8389009453),(1070,68726255427661),(1071,8389140539),(1075,463924644199129120),(1076,1085495069048963248),(1077,59380540940356),(1079,132506655113406),(1081,132506655170758),(1082,9298244508218461790415),(1084,53330542067735),(1086,1139545961830031567),(1087,1008928926910218396),(1089,2271899778577775274351287710793772),(1090,1085495067505197165),(1091,8389353532),(1093,14905446628855839596585),(1094,119860593524822),(1095,6107603012),(1097,1085494517548261569),(1099,137454927274174),(1102,8389492827),(1103,137454457438398),(1104,66498484090639526938181777),(1105,436892599463739424),(1107,67),(1110,56629211316271),(1113,15905824828),(1120,130298906689604),(1121,130299040931908),(1122,508960090515644448),(1123,508966138030718993),(1124,6510272544),(1125,62128916791313),(1127,46732801286149),(1133,10219973647878851231810),(1134,685850821877394178768682688578),(1135,307042983687519092713074475045),(1138,55531042054164),(1139,53332421566496),(1140,68723839180832),(1141,238715522013962260),(1142,132506050871471),(1143,6510272541),(1144,8892344075504718184593),(1146,1044962122311262409),(1148,137455128600798),(1149,1783483730917580844),(1151,382841706011574301),(1152,46733606690845),(1156,1139544861244358813),(1158,6510329921),(1160,53330676531248),(1161,6510092336),(1164,7583834129),(1166,139104396026076),(1170,4362567728),(1171,1013430877135978650),(1174,122602056712224),(1176,1049465172316979241),(1177,1085497268139327695),(1178,436884902144081949),(1179,1085495067505451184),(1180,53330676531260),(1182,137455128600766),(1185,17614360195767043513140630773060124676),(1186,55528894308372),(1187,132506655170726),(1190,15089819494550180372486),(1192,51682885484566),(1195,8264970095324313059473),(1197,68723033915437),(1201,68723839320093),(1202,454917444139032612),(1204,12684107805),(1205,62128917061649),(1206,1013416031782633648),(1215,1085491220154351761),(1216,14966071361),(1221,5838782483),(1225,8892344075503711551645),(1226,62127776063527),(1231,1026913079789002789),(1235,2028404386586195586886435954900998),(1237,9335137999664684048585),(1240,12818505781),(1241,20771682440423528494610438377968091180),(1252,9076870068535266394247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080911,get4 s2080911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2c14881370155 0x2c436780230da2 0x8e03586550016 0x2ae128827f0475) (w 0x1a9c36484b10ff5 0x61c363804d02da 0x2ac09d8663031a 0x12940fe81f50c5a)) (q (w 0x1b3c005830f0336 0x145414886550ce2 0x1ac01185e90da2 0x1ae005830b0132) (w 0x1ad2005c00b0615 0x1b442c2853b081e 0x1ac00582910bd2 0x4b420f400b8046))) (q (q (w 0x2e402980d101ae 0xb8c2ae826f0c5a 0x57411f824d0c0e 0x19cc12f82630caa) (w 0xbea011c35b0836 0x8fc171826d0a56 0x106c0ab805504c2 0x2cc31d810d0716)) (q (w 0x121436740538046 0x43417182fb042a 0x1b4402986550c76 0xbc401180b30cd6) (w 0xfc30340238522 0x1a2402e80d1010a 0x1b4433580b3023e 0x18b41fc8065038a)))) (q (q (q (w 0x7f410a82130d9e 0x1a9c14882f10836 0x934131403f8046 0x17605980da80a7) (w 0x1c44316863b00ca 0x42c08a8111021a 0x1ae01188210d4e 0xa24059866b0da1)) (q (w 0xa44339867900be 0x195401f806a810b 0xbc401186a7010a 0x344059863a8047) (w 0x8c37b810b021a 0x249201fc67900be 0x31c020819d03fa 0x55c33c805f007e))) (q (q (w 0x251c367403f8046 0x8c17182370083 0x19540b686c902ca 0xb8c05c8273007e) (w 0x62412682d480bf 0x1ae068804500b6 0x102011c0230ded 0x5b40c686c9042a)) (q (w 0x994035813b02ca 0x344022805b049a 0x42c01f86550836 0x43431d403f80be) (w 0xfe011803f0166 0x8c01f81110c59 0x1a14095800a8047 0x2c342403f8046))))) (q (q (q (q (w 0xac444140418046 0xc4c29d85850b02 0xf5c36781c50da2 0x209c17f84470d4e) (w 0x18ec0cf82ad08ba 0x18b4020810b0242 0x1a1403c86c5007e 0x1a6436586b50046)) (q (w 0x4f40e1402388ea 0x90434b82550fb6 0xe1c02581c2807f 0x8d436881610c5a) (w 0xa44186848503fa 0xd5c05d86c7007e 0x5b40ca87ad02d6 0xfe12086990d96))) (q (q (w 0x160c4cf84db02bd 0x15242b3829104aa 0x191c44b830d0da2 0xfc36487890a1e) (w 0x1a9a01fc6550482 0x12d41e484ad06c6 0x1204298853308da 0x4c2ee801b09b6)) (q (w 0x37403c84668083 0x16e36584250da2 0x96402d85650081 0x1404363899f0b7a) (w 0x1b2405d81650a1e 0xbb40ca826f04da 0xfc16d80890606 0x2c120827b0caa)))) (q (q (q (w 0x267c155403f8196 0xbb4136850102ce 0x195434c86cb05b6 0x159c3af40418482) (w 0x10432388970da2 0x143c32a824102d6 0x6bc2b0845a8083 0x14c41e181d703aa)) (q (w 0x6c43538893096a 0x10413b82250046 0x18ec3c485650a1e 0xfc095862d0242) (w 0x1e3c29940418d0a 0xb6c13680e909b6 0x9dc11286d10612 0x1dac2a3856280b7))) (q (q (w 0x9dc011805b045a 0x16240ed89b280b7 0x16c14885150b0a 0x211c400849f0a0a) (w 0x8c36886c7027e 0x1a643658277044a 0x70a02dc65502da 0x2ec155813d0282)) (q (w 0x6543d6816b05d2 0x1b240b6805b0482 0x42c34c86cb0082 0xfc090863b0e96) (w 0x1622020c6550d0a 0x117c02dc6d1055e 0x8c435184b709b6 0x2ec0e1405f8022)))))) (q (q (q (q (q (w 0x5940a387790f5a 0x14c426d802108fe 0x1ae15686a68043 0x16fc31080210982) (w 0x1a6436586c708de 0x44120823104f6 0x48431d805f0d92 0x16a010c6850e96)) (q (w 0x12f429884db09e2 0x8c4090863b0042 0x1792010c6850022 0xf4044813b03a2) (w 0x8c413d84bd02fe 0x48431d805f0022 0x171c0354011807e 0x44363880102ca))) (q (q (w 0x1b2401085050a2e 0x48431d804100be 0x1b3c342803f0e96 0x86459848e8023) (w 0x105201ec4b1042d 0x110c28383490f8e 0x1061ed811c807f 0x6da02dc1bf05f1)) (q (w 0xd424a405f822a 0x256c09c40358ef2 0x1ae15187950482 0x17e220844700bd) (w 0x3e43d0847b0181 0xd3c24d40858546 0x2f6053832e8163 0xd92060c18f0b99)))) (q (q (q (w 0x2bc000801506a2 0xe042eb85cb0bda 0x629f89650802 0x2be1b483b106c9) (w 0x1e2063c42b087d 0x4bc16840d18006 0x9ec2b440d7883a 0x37e21e85e681bb)) (q (w 0x37c18a816f0ad1 0x1e4352824f0686 0xa3206bc0d701a2 0x98c12f824d02aa) (w 0xc13c84170cea 0xa9414a817681bf 0x4342fb850d0852 0x37c01680c30df2))) (q (q (w 0x13bc26a86b50d7a 0x81c31382790326 0x13ba06fc0d70302 0xa4406b86830df2) (w 0x39e06f800305a6 0x39c34286f90c75 0x37c169829101ae 0x39e47286b481bf)) (q (w 0xbdc088840b07fd 0x1416e85b705f2 0x121c04f860f0baa 0x39c12986b5129a) (w 0xe4443583190292 0x229c23788ad0c42 0x90415c81810afa 0x189c06b820701be))))) (q (q (q (q (w 0xe41b240058d96 0xb8433240e78062 0x30445380e70b9e 0xe4405e809f0f6e) (w 0x60435a80d7040e 0x41626d82ce81cf 0x1ad4288853f08fa 0x9041c880e704ae)) (q (w 0x189c06b820701be 0x9041038667000a 0x1c22002c0d701be 0xa4406fc3730b42) (w 0xdcc2d040e7846e 0x39c10341118006 0x17ac32280cd01ae 0xc00285690c4e))) (q (q (w 0x2cc00340e7882e 0x23c421e85f2800f 0x13bc08b862b025a 0x4440738587000e) (w 0x191406680d7040e 0x142b486270bd6 0x35c103861d0006 0x15a406085bc819b)) (q (w 0xdc1b240c1864e 0x83c2d78185040a 0xa542fe85cd0f1a 0x27445382a501c6) (w 0x189c36586f90146 0x35c0028569040e 0x304003863b0826 0x189c06686b5064e)))) (q (q (q (w 0x42c4104005800a 0x229c1208200800f 0x2761738596806f 0x28e2c788310b21) (w 0x722060c2a30ec1 0xcc27440cd8c4a 0xce1b483610026 0x1c5a071c3df0609)) (q (w 0x39e2af84db0c02 0x141432281b30939 0x21fc21c859f0b3a 0x108438b87090756) (w 0x5044cf82990abe 0x16b431a853f0806 0x1b2c31d840f11d6 0x1ad430081810d32))) (q (q (w 0xe9c0d6411180ea 0x1594322816902da 0xfcc20783c50a7e 0x189c09e855f0e12) (w 0x251434b87210192 0x18042be81810d96 0x38417880110d6a 0x53402840c98222)) (q (w 0x584463816d07b2 0x15940fe86450a52 0x108407383c5061a 0x4403a86010d8a) (w 0x90404f80a705e2 0x324052863b0242 0x44c31640e78d6a 0xf041e3845700de))))))) (q (q (q (q (q (q (w 0x16640448303087a 0x19142b28519078a 0xfcc07386c706ae 0x2c03a86c50ae2) (w 0x324052863b0242 0x18ec09084cf0d6a 0x1ad40648099014a 0xbc4008851f0c02)) (q (w 0x13041f3893280df 0x11f4190806080eb 0x58c363807509b6 0x11bc1b9864480c3) (w 0x1860b186c700c2 0x15bc31d82a10df1 0x58c00286a680eb 0x1bfc03a8416814b))) (q (q (w 0x2442e1888d09ee 0x15a203ac0a5083a 0x25fc316855d00c2 0x29420e8075089e) (w 0x4ac465862c80c3 0x1a14008810b0e96 0x1a1413b800a80eb 0x296178807580ea)) (q (w 0x32620b852d058d 0x98a073c1a50ad1 0x98a088c4170bd2 0x15a2089c54b0ab6) (w 0x2b4029411782ae 0x15242ac826280a7 0x1ae401d86c0815b 0x42c464411d8006)))) (q (q (q (w 0x29400186c10196 0x47209bc0a5084e 0x19f405281370a3e 0x98c20d81110c96) (w 0x1fdc184411184ee 0x4da0a4c0890372 0x47209bc67d0a3e 0x174435b411d82b6)) (q (w 0x55e22286b6829b 0x9dc056807d0291 0x192a056c1110496 0x2b40ad80c9023a) (w 0xdf413b807d014a 0x4bc065407d826e 0x4ec38e80aa815b 0x15a4001880d031a))) (q (q (w 0x11416180a50157 0x1f405680db00ca 0x107413b812f0f7e 0x446097819a8193) (w 0x1a9402680cb0155 0x1f416182770c56 0x2942b480c9025e 0x7b408880a50006)) (q (w 0xc05240ab825e 0x23b421e814c8193 0xb1428a808904d6 0x324055807d0586) (w 0x4de0ab8456823b 0xc3c08580a50d6e 0xb0c04480ab04ee 0x1b020a4c07d0192))))) (q (q (q (q (w 0x1adc31c862b08b2 0x88c0fa859f087a 0x1454044811d0292 0xadc16182c50192) (w 0x175203ec0ab00fa 0xba429e8133056a 0x2e4139827105ce 0x12c38785ab01b2)) (q (w 0x5840c38045009a 0x18ac406816d1316 0x7b40cd86c10ad2 0xb406b864b0196) (w 0xc27786750d7a 0x1f40598277114e 0x12e0978453014a 0x1cf4026c8ef0d6d))) (q (q (w 0x12c055c0a50006 0x2ac03e404b80fa 0x15602a85688157 0x32e20e837508d5) (w 0x1aec33a833100b1 0xe2202cc04b00fa 0x1ae4065880d09ba 0x1642b4803d0336)) (q (w 0x93c20e864b01b2 0xd5402b851f04ee 0x12c03e86bb0cea 0x18aa01ec0c90156) (w 0x4ac3a3805784d2 0x32405282f1007a 0x55c22a403d8a3e 0x44402cc6b707b2)))) (q (q (q (w 0x294064803d0d4a 0x1ffc26e86b88157 0x7b42b4880d01aa 0x2ac315851f0aca) (w 0xcac3258059025e 0x1aec052803d0d4a 0x1b0201ec0c90096 0x166064803d015a)) (q (w 0x1adc16c826b0c55 0x1b0439e86a500b2 0x166064807d007a 0x1b0402c861f0099) (w 0x1cf433a86bb007a 0x12c03e80a50192 0x12e0d08568807b 0xc743c483bf0a69))) (q (q (w 0x13625788730a1e 0x1662cd82b30f89 0x1f621183ab1119 0x207c1e2858f0b22) (w 0x19ac3688571082e 0xc31540a58522 0x105c48440ab8c5a 0x15c428e40ad85a6)) (q (w 0x168c41f87288193 0x15a2065c115053e 0x94c20840d58982 0x83424184ed05f2) (w 0x228c2fa884b0c1a 0xae4193888f032e 0x134418b40d98482 0x47620b83008223)))))) (q (q (q (q (q (w 0x92014c55f0051 0x132c05b4025899a 0x52609383ec816f 0x90a099c4cb0265) (w 0x50409a414d834e 0x5061138568826b 0x15a20adc2290ad1 0x87c2b4415182a2)) (q (w 0x57e117856882bb 0x15a20b4c2310ad1 0x12cc2b44171897a 0x61625f856882ff) (w 0x15a20c4c4b70ad1 0x8cc2b4418f8972 0x66e11085688327 0x15a20c8c1910ad1))) (q (q (w 0x19c2b4406380c6 0x1a6034856880cf 0x15a20aac1550ad1 0x5ec2b4417982f2) (w 0x54e0a9856882f7 0x15a20acc1590ad1 0x6742b441a184f2 0x68e0d18568833b)) (q (w 0x9f20bec18102f9 0x3fc43c41818302 0x5b40ca80ff8f5a 0x69606e829c832b) (w 0xca0bec1f702f9 0x23c15480a911ba 0x23943c687a1028a 0x217419385cd109e)))) (q (q (q (w 0xecc44381de8067 0x2a622b808f88ba 0x10ea0a2c1271005 0x66c0dc41a782ca) (w 0xcd400f41ad82b6 0x3541bc401f82b2 0xa7c19b415980d2 0x6c61718236835f)) (q (w 0xfcc0fa80e51031 0xb343d583c5061a 0xd540bd84aa81cb 0x14cc2a280d4836f) (w 0x55412f41bb8a6e 0xe7c02540b5816a 0x56c073415581ce 0x7400d872082b7))) (q (q (w 0x1a5c14d81348037 0xa9c0d9401d8e42 0xe8c32941bf852e 0x13dc064858d09f2) (w 0x237a064c4170ae2 0x11bc165831908c2 0x35428781b68387 0x6240bc802a836f)) (q (w 0x7160b687988057 0x66c23688c10a61 0x71e0c485130056 0x196206bc0d70d05) (w 0x1e1c0f741c98a8e 0xb5a0e6c50f10d2 0x25b20e7c3450812 0xf9c16b41d581ba))))) (q (q (q (q (w 0x6240b488690f8a 0x13120ebc50f08f2 0x209c46285f5020e 0x41e08a8625032e) (w 0xe020efc60b0d59 0x168c1c041e78aa6 0x22b431188270c4a 0x7ae0cb8241114e)) (q (w 0x7ac37581070a9d 0xa4c0654107914e 0xbe445687cd104e 0x41c17186ab0d62) (w 0x4540ef8241114e 0x1a9427586c0820f 0x1a04273869083d7 0x2140354107820e))) (q (q (w 0x29c00d841280d7 0x15b42908368810b 0xbdc1658327015e 0xaec027814d01fa) (w 0x16d42e085d5098a 0x2ec2d285ab0b5e 0x24640ba8495035e 0x22b445387b705c6)) (q (w 0x269a042c241010a 0x6bc15180c10176 0xb8c0428175092a 0x1aa434386db0f6e) (w 0x41c36b86b70daa 0x130a053c241114e 0x3f60ce81a3022e 0x2ec2a183290819)))) (q (q (q (w 0x3f40b2827304da 0x14c1c2802d00aa 0x18940fe8291016a 0x244c31182e3104e) (w 0x105c0ef81a1022a 0x17c37540538c96 0x24340cb845d07b2 0x77c4538053022a)) (q (w 0x1504433872880a7 0x3f40b2826d074e 0xb040fe821105f2 0x244c17187cd104e) (w 0x18c0ef88a7022a 0x1aac0d089190c52 0x29c0f580530d62 0x70a029c661040e))) (q (q (w 0xa8c0544055911e 0x17e02f86aa80c7 0x152053c1710afd 0x1a9c3638197064e) (w 0x147c2be80a70d92 0x4e202ac003114e 0x1dbc34b82fd037a 0x29c06682ba814f)) (q (w 0x1acc37680d9115a 0x147c12080630de2 0x45c15e4063914e 0xbec0b986410dbe) (w 0x196c2ed81db05c2 0x17a053c1a1114e 0x23c15480a70cf6 0x115c42f88410766)))))))) (q (q (q (q (q (q (q (w 0x192c2b588e908ba 0x147c02a80630342 0x1b1a029c8a700a6 0x45402940558cf6) (w 0x17e06482d680a7 0x14c031c38f0d69 0x5d401b4053840e 0x1b1201bc7b705c6)) (q (w 0x14c330408f8006 0x1fc251860480a7 0x1b2c042407f8ae2 0x191410380030d9e) (w 0xde04f8036810b 0x1b3c32287610f2a 0x81c04280030546 0x29e21a8148810b))) (q (q (w 0x21604280030d4d 0x14054c1a10045 0x21402980030c96 0x33605486c68193) (w 0x3243678645047a 0xc35380850006 0x1aec2fb86a4810b 0x21604286b50d06)) (q (w 0x192c064c1630009 0x14c00180850d4e 0x121c0da821a81b3 0xa8c17b8035037a) (w 0x1a5c45682e308e2 0x1a64151851f0482 0x21406c86450006 0xb5c1f3893681b3)))) (q (q (q (w 0x3f60b881170352 0x184363867b0c95 0x1a9c00181a10152 0x214029800301b2) (w 0x1aec2fb86b480a7 0x14e10380530d4a 0xb3409081410509 0x1c82042c0dd034a)) (q (w 0x6c3e180150026 0x1a541ac86388027 0xab4005401b8d86 0xc36286a701ba) (w 0xc00840d980a6 0xd0c0ab85e6820f 0x36435d86b50d4a 0x574044812881b3))) (q (q (w 0x4a606e829d0282 0x1a54094835909dd 0xc17880d70d86 0x1e400186c100f2) (w 0x5a44d881d48273 0x36403c86450272 0x14e029803d00a6 0xb7c06581e705f9)) (q (w 0x20e42fa84c505ca 0x45441388a70f9a 0x1b1436786cb00f3 0x185c05840cb8006) (w 0x219c15d85a30be2 0x1b1c08a846f0992 0xa44151864b090a 0x32c28f835b0c46))))) (q (q (q (q (w 0x1b1436586c900a6 0x48c27740b18006 0xde01b869681b3 0xa8432584d309dd) (w 0x1b1c01b82910546 0x29c05540378006 0x1074480891909de 0x192c00186cf00a6)) (q (w 0x1b3c32280370182 0x142c06c40378006 0x1840ac864b01e2 0xfd4001841d00d2) (w 0x2c4029803701aa 0x187435a4037840e 0xdc058c683014f 0x3660a8815a806f))) (q (q (w 0x137a09cc8390b71 0x2cc1d24149865a 0x16e40f3863b0502 0x1b2c48986f7104e) (w 0x68443380030d32 0x2a4363846f0292 0x1b14103896b0c5a 0x81c36281150006)) (q (w 0x2643cd41498006 0x52201dc03b09ba 0x1b2401b805300d2 0xe9c35041498006) (w 0x39c0d1813b02ca 0xb8c41381fd05f2 0x219c00186991226 0x11bc0d086c50992)))) (q (q (q (w 0x1b2400180a90d8e 0xdc03481150006 0x1b3c06a82070d8a 0x52602980030292) (w 0x22741b8834b0a51 0x28c17780a4829b 0x13bc37c82910aa2 0x81c2b884170cde)) (q (w 0x1622052c0a90342 0x48c02e415b8cd6 0x192c26e815a80bb 0x2a4363851f014a) (w 0x1a40d0805d0006 0x6641bc40a5883a 0x3541fa806106f6 0x2a436380a50d9e))) (q (q (w 0xc103841d00d2 0x14c00181490d92 0xc840104149806e 0xe3c34140218f42) (w 0x5c60a486b50d6e 0x107403481a100b9 0xdc029817100bb 0x16e408d88e682eb)) (q (w 0x1adc08d803f0f9a 0x1ad434a86bd0d06 0x5d431c86bb0d82 0x2464055403f8292) (w 0x12c0aa87dd025a 0x1a43418185022e 0x14c20e80370342 0x544051412d8292)))))) (q (q (q (q (q (w 0x1b0c33682610ae2 0x1be44b1823f0522 0x1a0c09682e30cce 0x5d431c86c10d6a) (w 0x52401b81a1007e 0x12c0218154807f 0x4ec08b825a8087 0xdec0ac83210086)) (q (w 0x1aec0b883f5083a 0x1a401f80d50292 0xde01b81a100a6 0x4ac31d80e30c59) (w 0x19840058121007f 0xdc06e86330006 0x169a021c03701a2 0x4ec0a9876f0112))) (q (q (w 0x19c073404b81ce 0x49402540a382be 0x12e0c2815f00ce 0x37402586490c55) (w 0x10c02980370c66 0x57409d80e680cf 0x38e148868f0ede 0x38c185810b026d)) (q (w 0x108435b806901ba 0x1aec35a80670036 0x14c0c280370c66 0x18e200dc0430d6e) (w 0x4bc09480db0c5e 0x1b0c03480dd083a 0xdc02182f101ae 0x6e00d806780a6)))) (q (q (q (w 0x8e42ed83ad0201 0x21436184dd0212 0xcf435b86950d7a 0x18cc00d86b908de) (w 0x38e02186bb006e 0x17e414c86190b55 0x20e43e688270e52 0x16fc1558147021e)) (q (w 0xcf431080e30c72 0x18cc34a86bd0482 0x1aec00d86b908de 0xf403380430d6e) (w 0xbc4083401b806e 0x10e01b801b0a3e 0x3740d18157034d 0x35435a806780d2))) (q (q (w 0xdc00d816900a6 0x3c425d40438086 0x1a406e841d025e 0x6c029804301aa) (w 0x16c216401b806e 0x244c31181dd006a 0xd63db811505c6 0x192a01bc0cb040d)) (q (w 0x15940bf807f03e6 0x240427780030036 0x192a021c037040e 0x10c36380050182) (w 0xc10386a70d9e 0x7ec16b4005806e 0x249c16b40438122 0x123c04a80930666))))) (q (q (q (q (w 0x7c07980d3070a 0x26409d80090246 0x23fc3ca825509de 0x192c151824100d2) (w 0x107423988f50086 0x6c002818f006e 0x15942548355003f 0x1400d818f08e6)) (q (w 0x10c0bd801e8087 0x7a4235401f8036 0xdcc06380910246 0x30447f864b09de) (w 0x1074120801f0d8e 0xc00d80050d9e 0x2472002c207006e 0xc9c3d0401f8052))) (q (q (w 0x1ac35486d30053 0x18c201bc2a30222 0x14c41f5807d03e2 0x10431681930a6a) (w 0x10f43638327038e 0x1a9c3238765003e 0x1594001864b0d8a 0x7e00d81890a1e)) (q (w 0x7c01b818903e5 0x24e200fc0050036 0xb5c21787090522 0x5941a984ef0396) (w 0xb6c3bc820b1202 0x192c36286471356 0x6c0c4850f0006 0xdc1518082806f)))) (q (q (q (w 0x1428f801f06b6 0xa4363401f840e 0xa8c238813b0042 0xc35380c90c96) (w 0x166c24c862c8043 0x2040e681fd0326 0x143c2b2802107ea 0x140c4801f0006)) (q (w 0x2a002c2070036 0x1b3c06e8085007e 0x14001864b0d8a 0x2c090863c803f) (w 0x37433083930482 0x2e002801f0afa 0x160422a856706fd 0x117c1e484db0c96))) (q (q (w 0x62433088690a62 0x6c00581690a1e 0x1600280d1000a 0xe140dc851b1391) (w 0x2d4089824b02a2 0x2cc08e8503011a 0x2e0d0856505a6 0x124426d83210df5)) (q (w 0x11cc08b841b091a 0x6e41258264803f 0x45c20d802b004e 0x860c484730af6) (w 0xafc0a583bd009d 0x20ac1a083b909c2 0x2bc1e680150f46 0xc940004027864e))))))) (q (q (q (q (q (q (w 0xc9c2e680270f1a 0x1f3445381388003 0x7e0bf801e804f 0x6240cd81790345) (w 0x1b2c34c80008053 0x1a9c06686cf0d0a 0x209c01340018006 0x1b3c005863b0236)) (q (w 0x40c786850d96 0x6c24b80030c96 0xc3634001800a 0x197c0d0803a804f) (w 0x6c000801f004e 0x67a000c661000a 0x15c447c843d0016 0x62400280030c96))) (q (q (w 0xe12005c01b0002 0xac47a81b9001e 0x45c20d838d0862 0x6242b284730af6) (w 0x154353400f836e 0x9e00f80030e76 0xb6c17d88270355 0x117421e83b3113e)) (q (w 0x1b1c08a885d08ae 0x15f43e788a70a3e 0xa42bc835b10be 0xc0d0806901b2) (w 0x624002801f004e 0x81c005801b0002 0x6002803d0cc2 0x2b438489690c75)))) (q (q (q (w 0x6c20b83730b86 0x2e0008003000a 0x7e00180050151 0x1a9a013c73b0431) (w 0x1b1c0028027014a 0x2c32586cf003e 0x2e0008003040e 0x8200fc87d00bd)) (q (w 0x251c07e800f0322 0x56a007c4790aca 0x81c02c810b01ee 0xfc429784db0006) (w 0x24f40ec828f0516 0x73429781ad073a 0xb5c1f887c50f0e 0x7c325800f10ea))) (q (q (w 0x2c287818908f2 0x4002801b0aca 0xd2000c005007a 0x1adc35e801b092e) (w 0x2e0008683000b 0xf7c08c892d103d 0x57c0a0862b0112 0xcac352818f00ce)) (q (w 0x159404286390d6a 0x436086b70036 0x101c2e740218016 0x111421d82e9018a) (w 0x1a5424b80130b2e 0x1782009c0010036 0x12c05186b90276 0x18e406e86490c56))))) (q (q (q (q (w 0x1a9400d818f03a6 0x1b0c35a80010026 0x436086b70042 0x4002400b8016) (w 0x1b0c0e98638800b 0x1a0c0b4845f034a 0x2c0c486b7000a 0x1600086b50036)) (q (w 0x400280a701ad 0x11c0af862a8017 0xba42e781d50072 0x30c2cb87ad05b6) (w 0x1a406d40138d2a 0x28400986a50e1e 0x13bc1c1809b0132 0x1a0c3a380dd0252))) (q (q (w 0x6c24b86b5014e 0x1b0c360800508a6 0x2c2005c0010016 0x6c002800b03ae) (w 0xf434140058002 0x403186b68017 0x14000800b0027 0x37c4b484ee8043)) (q (w 0x1400d8417015a 0x1ae2013c0010042 0xaf41ae811700da 0xe40bb81db132a) (w 0x195c31c8541048e 0x1dc4333850d08c6 0x68435e80c305c6 0x1ad4002801b092e)))) (q (q (q (w 0x1b0435280270d86 0x1dc427740298002 0x9c361802900ba 0x2c0008021000a) (w 0x3aa010c0050002 0xfc413781cd06fe 0x21d416b80c305c6 0x4c23c800f003e)) (q (w 0x8435a81890aca 0x2c000801b000a 0x1a12000c001000a 0x27c244400580de) (w 0xc0ca86c88017 0x8da007c08f0002 0x141416d8525020a 0x4e10a8765103e))) (q (q (w 0x1e5414884d30c95 0x5409e8943048a 0x10dc36384ef005e 0xd5c456890102c2) (w 0x854120816d0b8a 0x1b3c34c86cb0d0a 0x3c00180d10c8a 0xebc13a400f8002)) (q (w 0x2ac0a7800901f2 0xa8c17282df09c6 0x47c450401b8a9a 0x862438244803f) (w 0xf34024834106cd 0xf541d684f4804f 0x139c08085b1079e 0x233c12088a702d6)))))) (q (q (q (q (q (w 0x792014c00b1082 0x59c043820305d2 0x1e4002402b8482 0x400186c50d96) (w 0x14014864a800b 0x1600080030d8a 0xa62af84fb0dfd 0x16bc42682bb09c5)) (q (w 0x634018809f00a2 0x2f43bf84d70896 0x181401486c70286 0xc36586990026) (w 0x34434280c7042a 0x15941b980010006 0x181403880768027 0x1a9c1fb801b00ca))) (q (q (w 0x841d7802d004e 0x23ec055814d04ea 0x138c44382e505be 0x14e42778123069a) (w 0x1b2c34c850b019e 0x4c32582a3042a 0x140688685001e 0x1632f80010006)) (q (w 0x532007c2151225 0x58428480150266 0x118c10a81c5086e 0x4e1718237052e) (w 0x4001800f0d89 0x56001800500ea 0x1a1200dc01909b1 0x400180d11046)))) (q (q (q (w 0x6fc4244021802a 0x92405f80bb0116 0x6c417982150036 0x6e00186cb0d32) (w 0xc06881b10d09 0x16cc18d40278002 0x1234245825d0666 0x3ec07a8395012e)) (q (w 0x11cc25888f50012 0x2cc056841b0046 0x1ec1f040098aca 0x174c0b385ff0316) (w 0x22740398371029a 0x2436384dd10ba 0x9c14882a7052e 0x4c364801b0d4e))) (q (q (w 0x384056864b0042 0x114c3658699000a 0x3443428215000e 0x160008003002a) (w 0x1a1410a810d1041 0x4001801501a2 0x197c00180050c76 0x400786c0800b)) (q (w 0x1ada003c0050d6e 0x2600286b500ae 0xaac04c80e50c71 0x1aec09a85650e42) (w 0x2742e282db080e 0x30c2cb84450056 0x1adc36086950d7a 0x1ad400082410b76))))) (q (q (q (q (w 0x1a0c004812b000a 0x1e00286c3000e 0x10142ed822b0201 0xe1c061802b013a) (w 0x1ad435b80070482 0x435e86950d82 0x3c3414007800a 0x1adc00086c1007a)) (q (w 0x18e2003c007000a 0xb8c05682fb021a 0x35c10a86b50c3a 0x400286c1000e) (w 0x72004c0050d86 0x1ccc20385af0032 0x171435d81cf072e 0x27406182db0bb2))) (q (q (w 0xe1c2dd85970056 0x1b0435a80090482 0x1400086bd0d2a 0x60c0e8400f800e) (w 0x30c16d87ad061a 0x4c435a81fd0b2e 0x3c10a8683101a 0x1c00280010d82)) (q (w 0x9413a8524800f 0x59c0b683b70892 0x118c32b8951048e 0xb8c06186670a1a) (w 0x1a5401e8683042a 0x1436086b50012 0x1622002c0070002 0x702003c7a10c6e)))) (q (q (q (w 0x11bc402813f01de 0x260b68825093e 0x3e002851f020d 0x64209401385c6) (w 0x19742094015802e 0x6ca00bc3270f1a 0x229c3bc86150016 0x1a2a00cc57d0f9e)) (q (w 0xddc0be401b807a 0x2444362401d928e 0x4c002851f0022 0x9041c340218006) (w 0x9603080048047 0x141428781c50c89 0x99a013c001000a 0x61c11f813b0166))) (q (q (w 0x236a014c16d04da 0x1a9c00a8017109e 0x155c1d7885d0672 0x7447c82d70d8e) (w 0xa4322856508f2 0x144c9859f0392 0xd34365810b114e 0x94325866b0552)) (q (w 0xc17b82fb0522 0x84000802705e2 0x2cc00f40158026 0x1814219855d0156) (w 0x192c335834d002a 0x8417b8291004a 0xbc400180130002 0x1428f80030022))))))))) (q (q (q (q (q (w 0x3a43cb80b68027 0xf8c1e5865a802b 0x1c17a856b08ba 0x16a42ed85fb0c12) (w 0x1e416885f0bb2 0x255a00bc11507c5 0x18ec05c809901da 0x24040c085c50d2e)) (q (w 0x7614882f10006 0x24d421e82db11d9 0x19dc27c863b033e 0x121448e8291003a) (w 0x4c00082130c5a 0xa1a00ec0050006 0xd3c07786110506 0x1b1c24f882508de))) (q (q (w 0x1b2c325816d003a 0x7fc10486610d92 0x229c00980050a3e 0x147c00880030002) (w 0x3fa00ec003000a 0x185400580190366 0x15f43e788a7119e 0xcc00b400b90b6)) (q (w 0x222c00385fb10ba 0x229c10981ff10be 0x1e42d857d0f9e 0x1428f80130016) (w 0xf4432d40178002 0x40c10e85db07ae 0x15f43e788a705ce 0x91c00a401990b6)))) (q (q (q (w 0x9b200ac53d0a86 0x5b40b980150032 0xa0c3c6401990b6 0x2174237800901de) (w 0x6c0b681730032 0x1f3c42d800b002e 0x229c00980050a3e 0x74330857d0002)) (q (w 0x15c44c088f8802f 0x3c00b80050c96 0x1c008400f8cc2 0x1428f80010016) (w 0x1b1400780030026 0x24c444240078006 0x2e23a835b0596 0x240dd832d1185))) (q (q (w 0xfec35380810c8a 0x2ac0b180c90c4e 0x84c0ff86cb0c96 0xc00981fd0a3e) (w 0x440008007000a 0x2600180050a3e 0x49c234800d0c09 0x543018650801b)) (q (w 0x5b40b78347067e 0xb8c0138532801f 0x1b1c007860509e6 0x240fe851f0016) (w 0x1a64365820903fe 0x84c05583fb0006 0x191400080050026 0x1dc431d400b800e))))) (q (q (q (q (w 0xc0058711001a 0x84c05583fb0012 0x114c00280130002 0x114057400b800e) (w 0x51442e83270e52 0x1b1c0ad889d0bc6 0x1a9c25784db03b2 0x143c04088690a66)) (q (w 0x242be81fd0016 0x1b2c10481ff05e2 0x2ac1fd80030d32 0x1c00980010426) (w 0x1428f8011000a 0x143435a40038006 0x1e000800302da 0x10f419d861b11f1))) (q (q (w 0x30c0b280eb0cae 0xb8c35a850d0cce 0x1c35d850f0aca 0x1712003c0050006) (w 0x1c341803d0186 0x1aec35a80010006 0xebc39440098006 0x10ec228840503c6)) (q (w 0x10f40618597013a 0x159c2bb802303c2 0x21bc44b86c3087a 0x1af401e89b10c8e) (w 0x400386830d2a 0x14004850f0d6e 0x16f2005c0030d6a 0x1d1c01e89b10f0a)))) (w 0x1ae435a84530d06 0x242c58789009a 0x1c341800b000a 0x10006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h15 h27 h28 h44 h46 h52 h58 h60 h64 h76 h81 h91 h106 h107 h127 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080911 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1188,(R u57 Z2070 57),Z3694⟩,⟨Z401,(R u21 Z1452 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4067⟩,⟨(R u15 Z731 15),Z1635,Z2803,(R u15 Z731 15)⟩,⟨Z989,(R u37 (R Z1888 u5 5) 37),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z989⟩⟩,⟨⟨(R u65 Z64 65),Z1215,(R u37 Z2290 37),Z3896⟩,⟨Z476,Z1512,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4094⟩,⟨(R u76 Z815 76),Z1712,Z2875,(R u76 Z815 76)⟩,⟨Z1039,(R u101 Z1932 101),(R (R u127 Z3262 127) u128 128),Z1039⟩⟩,⟨⟨(R u65 Z128 65),(R u57 (R u27 Z1239 27) 57),(R u15 Z2386 15),Z3954⟩,⟨(R u15 Z530 15),Z1536,Z2692,(R Z4120 u106 106)⟩,⟨Z897,Z1772,(R u57 Z2927 57),Z897⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),Z3488,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z182 76),Z1336,(R Z2482 u128 128),Z4030⟩,⟨Z671,(R u27 Z1558 27),Z2766,Z4142⟩,⟨(R Z932 u81 81),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2979 121),(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),Z2033,Z3598,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1193,(R u121 Z2109 121),Z3810⟩,⟨Z406,(R Z1470 u157 157),Z2574,Z4071⟩,⟨(R u15 Z744 15),(R Z1654 u128 128),Z2813,(R u15 Z744 15)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),Z1221,Z2325,Z3906⟩,⟨(R Z480 u12 12),Z1516,Z2644,Z4105⟩,⟨Z819,Z1727,(R (R (R Z2885 u52 52) u64 64) u184 184),Z819⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),Z3319,(R u21 Z1050 21)⟩⟩,⟨⟨Z151,(R u57 (R u27 Z1251 27) 57),(R u15 Z2395 15),Z4017⟩,⟨(R u76 Z601 76),Z1540,Z2700,(R Z4126 u107 107)⟩,⟨Z903,Z1782,(R u121 Z2931 121),Z903⟩,⟨(R u85 Z1103 85),Z2011,Z3495,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z187 76),Z1340,(R Z2486 u128 128),Z4038⟩,⟨(R (R Z695 u46 46) u142 142),(R u27 (R u15 Z1570 15) 27),Z2771,Z4149⟩,⟨Z943,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z3111 57),Z943⟩,⟨(R u21 Z1143 21),Z2046,Z3635,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1197,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3820⟩,⟨(R u65 Z437 65),Z1500,Z2591,Z4075⟩,⟨(R u15 Z785 15),(R Z1658 u128 128),Z2838,(R u15 Z785 15)⟩,⟨Z1020,(R u101 Z1898 101),(R Z3207 u128 128),Z1020⟩⟩,⟨⟨(R u1 Z91 1),Z1226,Z2369,Z3943⟩,⟨(R u76 Z496 76),Z1520,Z2676,Z4110⟩,⟨Z823,Z1735,(R Z2907 u128 128),Z823⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z3327,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z163 u12 12),Z1288,(R (R Z2430 u79 79) u107 107),Z4022⟩,⟨(R u76 Z612 76),Z1544,(R u37 (R u21 Z2720 21) 37),(R Z4131 u107 107)⟩,⟨Z920,Z1791,(R u121 Z2935 121),Z920⟩,⟨(R u85 Z1107 85),Z2020,Z3517,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2511,Z4042⟩,⟨Z718,Z1606,Z2790,Z4158⟩,⟨(R u27 Z953 27),Z1854,(R u127 (R u121 Z3132 121) 127),(R u27 Z953 27)⟩,⟨(R u85 Z1157 85),Z2051,Z3649,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1202,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3854⟩,⟨Z459,Z1506,Z2610,(R Z4083 u107 107)⟩,⟨Z792,(R u37 (R u1 Z1678 1) 37),(R u127 Z2849 127),Z792⟩,⟨Z1033,(R u37 Z1906 37),(R (R u127 Z3258 127) u128 128),Z1033⟩⟩,⟨⟨(R u1 Z104 1),Z1230,(R Z2377 u106 106),(R Z3950 u106 106)⟩,⟨Z512,Z1529,Z2683,(R Z4116 u106 106)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1763 u106 106),(R u57 Z2923 57),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1970 37),Z3412,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z177,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2459 u46 46) u64 64) u176 176),Z4026⟩,⟨(R u76 Z616 76),Z1548,(R u101 (R u85 Z2746 85) 101),Z4136⟩,⟨Z925,(R Z1817 u107 107),(R u121 Z2941 121),Z925⟩,⟨(R u85 Z1112 85),Z2028,Z3524,(R u85 Z1112 85)⟩⟩,⟨⟨Z370,(R u76 Z1434 76),Z2551,Z4046⟩,⟨Z722,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2794,Z722⟩,⟨Z969,Z1869,(R u127 (R u121 Z3144 121) 127),Z969⟩,⟨(R u85 Z1168 85),Z2056,Z3665,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1189,(R u57 Z2074 57),Z3756⟩,⟨Z403,(R u21 Z1456 21),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4068 u106 106)⟩,⟨(R u15 Z734 15),Z1637,Z2804,(R u15 Z734 15)⟩,⟨Z990,(R u101 Z1889 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z990⟩⟩,⟨⟨(R u65 Z67 65),Z1216,(R u101 Z2304 101),Z3900⟩,⟨Z477,Z1513,Z2627,Z4100⟩,⟨(R u76 Z816 76),Z1723,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u76 Z816 76)⟩,⟨Z1040,(R u101 Z1933 101),(R u127 Z3263 127),Z1040⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),Z2387,Z3956⟩,⟨(R u27 (R u15 Z531 15) 27),Z1537,(R Z2694 u124 124),(R Z4122 u106 106)⟩,⟨Z898,Z1773,(R u57 Z2928 57),Z898⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),Z3489,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z184 76),Z1337,Z2483,Z4032⟩,⟨Z683,(R u27 (R u15 Z1559 15) 27),Z2767,Z4143⟩,⟨(R Z934 u81 81),(R (R Z1841 u52 52) u164 164),(R u121 Z2981 121),(R Z934 u81 81)⟩,⟨(R u21 Z1140 21),Z2034,Z3602,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1194,(R (R Z2112 u106 106) u107 107),Z3813⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2588,Z4072⟩,⟨Z777,(R Z1655 u128 128),(R Z2830 u63 63),Z777⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1894 101),Z3201,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z87,Z1222,Z2358,(R Z3907 u106 106)⟩,⟨(R u76 Z486 76),Z1517,Z2645,Z4107⟩,⟨(R u76 Z820 76),Z1728,Z2888,(R u76 Z820 76)⟩,⟨(R u21 Z1052 21),(R u101 Z1939 101),Z3321,(R u21 Z1052 21)⟩⟩,⟨⟨Z153,(R u121 Z1268 121),(R u15 Z2400 15),Z4019⟩,⟨(R u76 Z602 76),Z1541,(R u37 (R u21 Z2710 21) 37),(R Z4127 u107 107)⟩,⟨Z904,Z1785,(R u121 Z2932 121),Z904⟩,⟨(R u85 Z1104 85),Z2016,Z3496,(R u85 Z1104 85)⟩⟩,⟨⟨Z247,(R u27 Z1353 27),(R Z2487 u128 128),(R Z4039 u106 106)⟩,⟨Z698,(R u127 Z1583 127),Z2776,Z4150⟩,⟨(R u27 Z944 27),Z1846,(R u57 Z3112 57),(R u27 Z944 27)⟩,⟨(R u21 Z1144 21),Z2047,Z3639,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1199,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3823⟩,⟨(R u65 Z443 65),Z1501,Z2592,Z4077⟩,⟨(R u15 Z786 15),(R u37 (R u1 Z1666 1) 37),Z2839,(R u15 Z786 15)⟩,⟨Z1022,(R u101 Z1901 101),(R Z3208 u128 128),Z1022⟩⟩,⟨⟨(R u1 Z92 1),Z1227,Z2370,Z3944⟩,⟨(R u76 Z497 76),Z1521,Z2677,Z4112⟩,⟨(R u21 (R u1 Z836 1) 21),Z1750,(R Z2909 u128 128),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1064 85),(R u37 Z1960 37),Z3328,(R u85 Z1064 85)⟩⟩,⟨⟨(R u76 Z172 76),Z1305,Z2435,(R Z4023 u106 106)⟩,⟨(R u76 Z613 76),Z1545,(R u101 (R u85 Z2736 85) 101),Z4133⟩,⟨Z922,Z1797,(R u121 Z2936 121),Z922⟩,⟨(R u85 Z1108 85),Z2022,Z3519,(R u85 Z1108 85)⟩⟩,⟨⟨(R u15 Z305 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u121 Z2516 121),Z4043⟩,⟨Z719,Z1609,Z2791,Z4159⟩,⟨(R u27 Z954 27),Z1865,(R u121 Z3137 121),(R u27 Z954 27)⟩,⟨(R u85 Z1158 85),Z2052,Z3651,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1205,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3866⟩,⟨Z465,Z1507,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4084 u107 107)⟩,⟨Z793,(R u101 (R u65 Z1692 65) 101),(R u127 Z2850 127),Z793⟩,⟨Z1034,(R u37 Z1908 37),(R (R u127 Z3259 127) u128 128),Z1034⟩⟩,⟨⟨(R u65 Z116 65),Z1231,(R Z2380 u106 106),(R Z3951 u107 107)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1530,Z2685,(R Z4117 u106 106)⟩,⟨Z883,Z1765,(R u57 Z2924 57),Z883⟩,⟨Z1076,(R u37 Z1972 37),Z3415,Z1076⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4027⟩,⟨(R u76 Z617 76),Z1553,Z2753,Z4137⟩,⟨Z927,Z1818,(R u121 Z2943 121),Z927⟩,⟨Z1129,Z2029,Z3525,Z1129⟩⟩,⟨⟨Z371,(R u76 Z1437 76),Z2560,Z4048⟩,⟨Z723,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2796,Z723⟩,⟨Z972,Z1870,(R u121 Z3150 121),Z972⟩,⟨(R u85 Z1170 85),Z2057,Z3668,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1190,(R u57 Z2076 57),Z3773⟩,⟨Z404,(R u21 Z1461 21),Z2568,(R Z4069 u107 107)⟩,⟨(R u15 Z737 15),Z1640,Z2806,(R u15 Z737 15)⟩,⟨Z1001,(R u101 Z1890 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z1001⟩⟩,⟨⟨(R u65 Z69 65),Z1217,(R u101 Z2311 101),Z3901⟩,⟨Z478,Z1514,Z2641,(R Z4103 u106 106)⟩,⟨Z817,Z1724,(R (R (R Z2881 u52 52) u64 64) u184 184),Z817⟩,⟨Z1041,(R u101 Z1934 101),Z3317,Z1041⟩⟩,⟨⟨Z141,(R u57 Z1245 57),(R u15 Z2389 15),Z3957⟩,⟨(R u27 Z532 27),Z1538,(R Z2697 u124 124),(R Z4124 u107 107)⟩,⟨Z899,Z1774,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z899⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),Z3491,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z185 76),Z1338,(R Z2484 u128 128),Z4035⟩,⟨Z688,(R u15 Z1561 15),Z2768,Z4146⟩,⟨Z936,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u127 (R u121 Z3036 121) 127),Z936⟩,⟨(R u21 Z1141 21),Z2042,Z3613,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1195,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3816⟩,⟨(R u1 Z414 1),(R u85 Z1481 85),Z2589,Z4073⟩,⟨(R u15 Z780 15),(R Z1656 u128 128),(R Z2832 u63 63),(R u15 Z780 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R Z3205 u128 128),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z88,Z1223,Z2359,(R Z3908 u107 107)⟩,⟨(R u76 Z488 76),Z1518,Z2646,Z4108⟩,⟨(R u76 Z821 76),Z1729,Z2889,(R u76 Z821 76)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),Z3322,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z160,(R u121 Z1271 121),(R u127 Z2411 127),Z4020⟩,⟨(R u76 Z608 76),Z1542,(R u37 (R u21 Z2716 21) 37),(R Z4128 u107 107)⟩,⟨Z906,Z1787,(R u121 Z2933 121),Z906⟩,⟨(R u85 Z1105 85),Z2017,Z3500,(R u85 Z1105 85)⟩⟩,⟨⟨Z284,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2488,(R Z4040 u107 107)⟩,⟨Z713,(R u127 Z1588 127),Z2777,Z4152⟩,⟨(R u27 Z945 27),Z1848,(R u57 Z3124 57),(R u27 Z945 27)⟩,⟨(R Z1154 u151 151),Z2048,Z3644,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1200,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3824⟩,⟨(R u65 Z447 65),Z1503,Z2593,(R Z4081 u106 106)⟩,⟨(R u15 Z787 15),(R u37 (R u1 Z1672 1) 37),(R u127 Z2840 127),(R u15 Z787 15)⟩,⟨Z1027,(R u101 (R Z1904 u69 69) 101),Z3209,Z1027⟩⟩,⟨⟨(R u1 Z102 1),Z1228,Z2371,Z3946⟩,⟨(R u76 Z499 76),Z1524,Z2679,(R (R Z4114 u106 106) u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1754,(R Z2910 u128 128),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),Z3351,(R u85 Z1068 85)⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),(R Z4024 u107 107)⟩,⟨(R u76 Z614 76),Z1546,(R u101 (R u85 Z2742 85) 101),Z4134⟩,⟨Z923,Z1801,(R u121 Z2938 121),Z923⟩,⟨(R u85 Z1109 85),Z2025,Z3521,(R u85 Z1109 85)⟩⟩,⟨⟨Z336,Z1431,Z2541,Z4044⟩,⟨Z720,Z1620,Z2792,Z4163⟩,⟨(R u27 Z956 27),Z1866,(R u121 Z3138 121),(R u27 Z956 27)⟩,⟨(R u85 Z1159 85),Z2054,Z3661,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1206,(R u76 Z2267 76),Z3868⟩,⟨Z466,Z1510,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4091⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),Z2855,Z797⟩,⟨Z1036,(R u37 Z1911 37),(R (R u127 Z3260 127) u128 128),Z1036⟩⟩,⟨⟨(R u65 Z117 65),Z1232,Z2382,Z3952⟩,⟨(R u27 Z528 27),Z1532,Z2686,(R Z4118 u106 106)⟩,⟨Z894,Z1770,(R u57 Z2925 57),Z894⟩,⟨(R u21 Z1077 21),(R u37 Z1973 37),Z3417,(R u21 Z1077 21)⟩⟩,⟨⟨Z180,Z1316,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4028⟩,⟨(R (R Z665 u69 69) u79 79),(R u27 Z1554 27),Z2764,Z4139⟩,⟨Z929,Z1819,(R u121 Z2945 121),Z929⟩,⟨(R u21 Z1130 21),Z2030,Z3545,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z376 u136 136),(R (R Z1442 u91 91) u124 124),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4065⟩,⟨(R u15 Z725 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2797,(R u15 Z725 15)⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1873 37),Z3158,(R (R Z983 u81 81) u91 91)⟩,⟨Z1182,Z2060,Z3670,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1191,(R u57 Z2080 57),Z3774⟩,⟨Z405,(R u21 Z1462 21),Z2573,Z4070⟩,⟨(R u15 Z743 15),Z1653,Z2812,(R u15 Z743 15)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R (R (R Z3183 u46 46) u58 58) u190 190),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),Z1219,(R u101 Z2320 101),Z3903⟩,⟨Z479,Z1515,Z2642,(R Z4104 u107 107)⟩,⟨Z818,Z1726,(R (R (R Z2884 u52 52) u64 64) u184 184),Z818⟩,⟨(R u21 Z1046 21),(R u101 Z1936 101),Z3318,(R u21 Z1046 21)⟩⟩,⟨⟨Z148,(R u57 (R u27 Z1248 27) 57),(R u15 Z2391 15),(R Z3997 u107 107)⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1539,(R Z2698 u124 124),(R Z4125 u107 107)⟩,⟨Z901,Z1775,(R u121 Z2930 121),Z901⟩,⟨(R u21 Z1085 21),(R u101 Z1999 101),Z3493,(R u21 Z1085 21)⟩⟩,⟨⟨Z186,Z1339,(R Z2485 u128 128),Z4037⟩,⟨(R (R Z693 u46 46) u142 142),(R u27 (R u15 Z1565 15) 27),Z2770,Z4148⟩,⟨(R u27 Z941 27),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3105,(R u27 Z941 27)⟩,⟨(R u21 Z1142 21),Z2045,Z3632,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3817⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),Z2590,Z4074⟩,⟨(R u15 Z781 15),(R Z1657 u128 128),(R u127 Z2837 127),(R u15 Z781 15)⟩,⟨Z1016,(R u101 Z1896 101),(R Z3206 u128 128),Z1016⟩⟩,⟨⟨(R u1 Z90 1),Z1225,Z2365,Z3916⟩,⟨Z491,Z1519,Z2674,Z4109⟩,⟨(R u76 Z822 76),Z1732,(R Z2906 u128 128),(R u76 Z822 76)⟩,⟨(R u85 Z1060 85),Z1958,Z3325,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z162 u12 12),(R u121 Z1280 121),(R u127 Z2416 127),Z4021⟩,⟨(R u76 Z611 76),Z1543,(R u37 (R u21 Z2719 21) 37),(R Z4129 u107 107)⟩,⟨Z908,Z1788,(R u121 Z2934 121),Z908⟩,⟨(R u85 Z1106 85),Z2019,Z3505,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u57 Z2490 57),Z4041⟩,⟨Z716,(R (R Z1600 u79 79) u91 91),Z2778,Z4154⟩,⟨Z946,Z1849,(R Z3129 u63 63),Z946⟩,⟨(R u85 Z1156 85),Z2049,Z3645,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1201,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3825⟩,⟨(R u65 Z450 65),Z1504,Z2594,(R Z4082 u106 106)⟩,⟨Z791,(R u37 (R u1 Z1677 1) 37),(R u127 Z2841 127),Z791⟩,⟨Z1028,Z1905,(R Z3210 u128 128),Z1028⟩⟩,⟨⟨(R u1 Z103 1),Z1229,Z2375,Z3949⟩,⟨Z502,Z1527,Z2680,(R Z4115 u106 106)⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1760 u106 106),(R Z2911 u128 128),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1073 85),(R u37 Z1969 37),Z3352,(R u85 Z1073 85)⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4025⟩,⟨(R u76 Z615 76),Z1547,(R u101 (R u85 Z2745 85) 101),Z4135⟩,⟨Z924,(R Z1813 u107 107),(R u121 Z2939 121),Z924⟩,⟨(R u85 Z1111 85),Z2026,Z3522,(R u85 Z1111 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u76 Z1432 76),Z2547,Z4045⟩,⟨Z721,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2793,Z721⟩,⟨Z959,Z1868,(R u127 (R u121 Z3143 121) 127),Z959⟩,⟨(R u85 Z1166 85),Z2055,Z3663,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1213,(R (R (R Z2270 u106 106) u107 107) u124 124),Z3871⟩,⟨Z469,Z1511,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4092⟩,⟨(R u76 Z814 76),(R u101 (R u65 Z1703 65) 101),Z2859,(R u76 Z814 76)⟩,⟨Z1037,(R u37 Z1912 37),(R (R u127 Z3261 127) u128 128),Z1037⟩⟩,⟨⟨(R u65 Z125 65),Z1235,Z2383,Z3953⟩,⟨(R u27 (R u15 Z529 15) 27),Z1533,Z2689,(R Z4119 u106 106)⟩,⟨Z896,Z1771,(R u57 Z2926 57),Z896⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),Z3420,(R u21 Z1078 21)⟩⟩,⟨⟨(R u76 Z181 76),Z1335,Z2476,Z4029⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),Z2765,Z4141⟩,⟨(R Z930 u81 81),Z1822,(R u121 Z2977 121),(R Z930 u81 81)⟩,⟨(R u21 Z1131 21),Z2031,Z3547,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z377 u136 136),(R u21 Z1449 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4066⟩,⟨(R u15 Z730 15),Z1634,Z2802,(R u15 Z730 15)⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1876 37),Z3167,(R (R Z988 u81 81) u91 91)⟩,⟨Z1187,(R u57 Z2067 57),Z3689,Z1187⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
