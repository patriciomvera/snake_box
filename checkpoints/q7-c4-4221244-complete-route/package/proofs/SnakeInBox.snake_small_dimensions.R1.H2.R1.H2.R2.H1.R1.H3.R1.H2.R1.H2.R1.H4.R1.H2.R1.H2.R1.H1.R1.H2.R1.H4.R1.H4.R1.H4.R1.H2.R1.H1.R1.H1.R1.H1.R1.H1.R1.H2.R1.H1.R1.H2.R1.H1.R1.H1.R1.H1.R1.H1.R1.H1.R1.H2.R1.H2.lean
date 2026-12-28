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
private def s2080910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772450916) (lf 57349) (lf 57349)) (lf 6789194545579406164104) (lf 40136939708425) (lf 16175194343)) (node (lf 13490069641) (lf 26941055115281) (lf 16040714383) (lf 8389607484)) (node (lf 1237139) (lf 8254890043) (lf 549490837693284378) (lf 3318163)) (node (lf 106113677893777) (lf 35738356260897) (lf 61029808365639) (lf 11275165736))) (node (node (lf 2483200005) (lf 1925295) (lf 8560262138234951729288) (lf 62129789829168)) (node (lf 918828892453707908) (lf 106114751766697) (lf 132505178595529) (lf 3195139)) (node (lf 828750302433935496) (lf 68723570860085) (lf 1135030266232520860) (lf 13087408144)) (node (lf 55528088969221) (lf 869299194305118384) (lf 132506789404841) (lf 12885450816))) (node (node (lf 2617319431) (lf 12684992653) (lf 1679437) (lf 811091)) (node (lf 1204243) (lf 483379) (lf 8265082710607389065360) (lf 3326245)) (node (lf 270233571774595084) (lf 106115557187741) (lf 53332622835744) (lf 109961632350236)) (node (lf 1026915284316102788) (lf 55531042054213) (lf 1941739) (lf 15302418532))) (node (node (lf 1122313) (lf 11879702671) (lf 5436465223) (lf 16980549813)) (node (lf 46731190509573) (lf 9002857885867424759956) (lf 14967054487) (lf 3178821)) (node (lf 6375858209) (lf 9298023808194401697964) (lf 15504023779) (lf 15033172003)) (node (lf 26940786663461) (lf 43435608825863) (lf 132507057823949) (lf 138551887888456)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772467302) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 40136872591368) (lf 16175194287)) (node (lf 1155085) (lf 62125695672337) (lf 62127843434569) (lf 1139548161054572732)) (node (lf 14563860629) (lf 12819341499) (lf 14832853147) (lf 3342701)) (node (lf 15100813457) (lf 35738289143840) (lf 60480052314150) (lf 105565196386356))) (node (node (lf 10000343173) (lf 3288703013) (lf 745549) (lf 132507192074449)) (node (lf 95667176464518) (lf 132504104607917) (lf 132505178595473) (lf 3326211)) (node (lf 972878685320429704) (lf 68723839311925) (lf 6510338139) (lf 125353990062096)) (node (lf 88255274378863047984037892) (lf 869298094524989600) (lf 128108474212521) (lf 123158187999296))) (node (node (lf 4765048839) (lf 1433647) (lf 14027432133) (lf 2056437)) (node (lf 3025491222364862709779) (lf 12550824083) (lf 6107603027) (lf 3195179)) (node (lf 103914386186381) (lf 139100906021021) (lf 123710025212121) (lf 126454307012636)) (node (lf 2751782919) (lf 55531042021381) (lf 1941613) (lf 1925315))) (node (node (lf 9740061023700435124228) (lf 16040452263) (lf 7449731143) (lf 8389615675)) (node (lf 10182981046450943836164) (lf 4161159206) (lf 14966907031) (lf 3162439)) (node (lf 4362346525) (lf 4362592315) (lf 59930162274341) (lf 1925155)) (node (lf 26391030841380) (lf 13893181639) (lf 132507057627309) (lf 876628)))) (node (node (node (node (lf 1204359) (lf 16108052592) (lf 1204359) (lf 1204359)) (lf 876589) (lf 119310502125765) (lf 16040714415)) (node (lf 95118293082253) (lf 62126769446929) (lf 62128917192781) (lf 16040845503)) (node (lf 14563860617) (lf 16845889723) (lf 123709890977949) (lf 3252619)) (node (lf 319523) (lf 106115691421881) (lf 1071984270166999206) (lf 12080283700))) (node (node (lf 11074117765) (lf 7315234853) (lf 1794253) (lf 1085498367919587504)) (node (lf 114909770817679) (lf 132504104607889) (lf 132506252353741) (lf 3326217)) (node (lf 120407060603027) (lf 33538661785629) (lf 15101321423) (lf 131951059927056)) (node (lf 125905692598437) (lf 680003) (lf 1049465172316979368) (lf 15772155968))) (node (node (lf 13355786375) (lf 4228243495) (lf 14832738501) (lf 2056419)) (node (lf 10403111059) (lf 32988906012708) (lf 14698569875) (lf 3326251)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1013431976714764496) (lf 138548935098396)) (node (lf 88859811084653856798556166) (lf 125907571875973) (lf 68727060930637) (lf 16913031292))) (node (node (lf 13490004103) (lf 1450033) (lf 14966989007) (lf 16980598971)) (node (lf 10537312389) (lf 106115288703145) (lf 122060287819926) (lf 3162443)) (node (lf 6510092321) (lf 4362592303) (lf 59380406452260) (lf 105564391079976)) (node (lf 97318121824421) (lf 127007083520135) (lf 8855504637150434525356) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 1433773) (lf 128107668906121) (lf 62129856946225)) (node (lf 112711552966797) (lf 97318524493969) (lf 62127843385361) (lf 15973728446)) (node (lf 14563844233) (lf 35738222026805) (lf 139103322218653) (lf 9663963152)) (node (lf 29140078370853) (lf 106115691323553) (lf 132506789404901) (lf 12080472116))) (node (node (lf 13221798021) (lf 15906250925) (lf 1925327) (lf 1085497268139327664)) (node (lf 7674638247921714299016) (lf 1466419) (lf 123709085524113) (lf 3178789)) (node (lf 119859250954395) (lf 95507501207548606221221916) (lf 1827023) (lf 98966515908636)) (node (lf 99517413499013) (lf 1859779) (lf 893035) (lf 688195))) (node (node (lf 11208417415) (lf 7449600047) (lf 14832738445) (lf 1859763)) (node (lf 29139004465171) (lf 103916265447603) (lf 5704810516) (lf 3244349)) (node (lf 2214813719) (lf 139100905971885) (lf 1013431976446263456) (lf 548899)) (node (lf 127005338427527) (lf 1026930679425286276) (lf 110016382146554406048989228) (lf 126457259802696))) (node (node (lf 11342520453) (lf 35737416622097) (lf 16040714439) (lf 2072701)) (node (lf 810733704834072708) (lf 105565532881064) (lf 1777865) (lf 3342667)) (node (lf 53330676293649) (lf 12953575599) (lf 9003056068993060733092) (lf 11274977320)) (node (lf 101716705222821) (lf 15503777927) (lf 62129856897103) (lf 131956428636256))))) (node (node (node (node (node (lf 286725) (lf 131956697071716) (lf 286725) (lf 286725)) (lf 8560118009301034123428) (lf 44535120453641) (lf 132507192058063)) (node (lf 110512261177481) (lf 62125695672361) (lf 8781650092566125265038) (lf 8389492796)) (node (lf 1237127) (lf 4228341787) (lf 14967087323) (lf 3178861)) (node (lf 123705863938193) (lf 35738356162593) (lf 60480052543558) (lf 15771959336))) (node (node (lf 4630683653) (lf 1925307) (lf 8560262142083443769480) (lf 62129789599792)) (node (lf 5301985295) (lf 97318390276241) (lf 114912858284177) (lf 3227907)) (node (lf 972865490509791368) (lf 68723570860061) (lf 1135028616763637916) (lf 109960827043856)) (node (lf 55528894341157) (lf 869299194305118368) (lf 128108608430249) (lf 13087801408))) (node (node (lf 4764803079) (lf 15906349229) (lf 5436448837) (lf 811059)) (node (lf 1543675923) (lf 417811) (lf 8855378520966094717072) (lf 3211559)) (node (lf 88521223397525) (lf 139101174472891) (lf 6510329888) (lf 10469670940)) (node (lf 1026919682362613892) (lf 46734143692805) (lf 1958123) (lf 15436636262))) (node (node (lf 40134925950983) (lf 16040468655) (lf 6376005711) (lf 16443547829)) (node (lf 46732801187861) (lf 9002839869819446395028) (lf 14564253847) (lf 3227973)) (node (lf 6375858199) (lf 9298023808194401632412) (lf 1053968771944571074) (lf 15301640227)) (node (lf 22542605918217) (lf 56629748359175) (lf 132507057823917) (lf 15033172052)))) (node (node (node (node (lf 1106053) (lf 131956831289446) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 43985364631560) (lf 132507191861423)) (node (lf 86321394720901) (lf 35737416572945) (lf 62128917192783) (lf 1139548160517701820)) (node (lf 10805764233) (lf 12685107355) (lf 14967070875) (lf 3211631)) (node (lf 15101075617) (lf 292768064666468384) (lf 131407277777095) (lf 12080144436))) (node (node (lf 11074084997) (lf 4094042157) (lf 12175328519692063703106) (lf 132507192074417)) (node (lf 113261375783055) (lf 106114751733905) (lf 123709085556937) (lf 3350935)) (node (lf 972878685320413320) (lf 35738221912093) (lf 6510338127) (lf 126453501706256)) (node (lf 88255274414894044026257412) (lf 1597507) (lf 132506789159081) (lf 125357211287616))) (node (node (lf 9597689991) (lf 3288719399) (lf 14832771277) (lf 2007267)) (node (lf 10134659219) (lf 1482805) (lf 5704933395) (lf 3244331)) (node (lf 103914654638229) (lf 106115557138605) (lf 123710025212113) (lf 10469859356)) (node (lf 6912548903) (lf 97926681079912863791333380) (lf 68727060930661) (lf 16107044931))) (node (node (lf 9740205138888510980100) (lf 12819226767) (lf 7449862223) (lf 8255135803)) (node (lf 10537312403) (lf 4161159190) (lf 122060287918278) (lf 3211591)) (node (lf 6509830173) (lf 4362592315) (lf 59380406698052) (lf 16107044899)) (node (lf 22542538801160) (lf 127007486189767) (lf 139104127590605) (lf 1925204)))) (node (node (node (node (lf 1597575) (lf 16912449643) (lf 1597575) (lf 1597575)) (lf 876591) (lf 119311039013063) (lf 8855513644349823500462)) (node (lf 112710479126669) (lf 91882494582086001678942224) (lf 53331750395921) (lf 16779165918)) (node (lf 14564139159) (lf 16845856923) (lf 139103053766813) (lf 3187075)) (node (lf 417827) (lf 106115691421873) (lf 1044962122311188646) (lf 123157382692916))) (node (node (lf 13221601413) (lf 7315365933) (lf 1925325) (lf 8892402629997261095088)) (node (lf 114910844559497) (lf 8855301943827497320616) (lf 123709085556881) (lf 3178773)) (node (lf 120409073885339) (lf 68723570810925) (lf 1843423) (lf 138548129792016)) (node (lf 99517145063557) (lf 1614019) (lf 1080992019110232232) (lf 131954281152576))) (node (node (lf 10134610055) (lf 3154436111) (lf 15906480325) (lf 2056403)) (node (lf 12013723795) (lf 32988906012692) (lf 5704925252) (lf 3178801)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 8302034753247350751392) (lf 11274616867)) (node (lf 96218610196615) (lf 125907840311429) (lf 68727060930605) (lf 13422461000))) (node (node (lf 9731907717) (lf 35737416622121) (lf 16040730831) (lf 2056411)) (node (lf 12147990677) (lf 12953526453) (lf 122059885166742) (lf 3195211)) (node (lf 35736342732817) (lf 516155) (lf 9003074085041039229124) (lf 11274838056)) (node (lf 128104447402149) (lf 15503843527) (lf 9298240007368015970476) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 1532077) (lf 8560262142083443769540) (lf 62129856716849)) (node (lf 918820095555379332) (lf 132503030849705) (lf 62128917192721) (lf 137454927200446)) (node (lf 14564139157) (lf 35738222026781) (lf 139103053652125) (lf 92368640737296)) (node (lf 55528357437477) (lf 106115557171377) (lf 128108608659657) (lf 15772057652))) (node (node (lf 7231862348606289805445) (lf 12684992677) (lf 1794243) (lf 1007715)) (node (lf 7674638256168252850316) (lf 434227) (lf 132505178546321) (lf 3195173)) (node (lf 119859250946194) (lf 95509714830349899919622172) (lf 1843297) (lf 105563585773596)) (node (lf 125906229502117) (lf 1613893) (lf 909419) (lf 1597524))) (node (node (lf 13355901063) (lf 4058562945784431820814) (lf 15906480269) (lf 1728691)) (node (lf 46731190509587) (lf 103915996881045) (lf 14967054547) (lf 3277117)) (node (lf 4228128795) (lf 139100905971869) (lf 1013430876934635680) (lf 1597475)) (node (lf 95668787273862) (lf 1026932878448541828) (lf 110016824881924623630434348) (lf 13422649416))) (node (node (lf 13490004101) (lf 62126769446959) (lf 13893165199) (lf 68727732019261)) (node (lf 1237015) (lf 1531963) (lf 15101272265) (lf 3178833)) (node (lf 10805813393) (lf 105565935583406) (lf 9003074083391570215076) (lf 123156577386536)) (node (lf 128104984289445) (lf 8486430125394151096454) (lf 62129856897071) (lf 138553498501216))))) (node (node (node (node (node (lf 286727) (lf 138553766936676) (lf 286727) (lf 286727)) (lf 8560081976655523119240) (lf 44535120437257) (lf 132507192058031)) (node (lf 13490266249) (lf 35737416605713) (lf 1712209) (lf 1139548161054703836)) (node (lf 10805764245) (lf 8254906427) (lf 14832853203) (lf 3244397)) (node (lf 123708011454621) (lf 35738221944865) (lf 60480052543526) (lf 131952670539816))) (node (node (lf 4630814725) (lf 128655344124076) (lf 8560262142083443753096) (lf 62129655382064)) (node (lf 113809185431687) (lf 132503030833321) (lf 132506252353743) (lf 3252619)) (node (lf 972878685320429716) (lf 35738221977645) (lf 1135030266232406172) (lf 9664364560)) (node (lf 55528894275589) (lf 869299194305052832) (lf 132506789388489) (lf 109964048269376))) (node (node (lf 2617434119) (lf 15906218125) (lf 7315529805) (lf 679987)) (node (lf 5570207763) (lf 12550840499) (lf 8855446076609906966672) (lf 3309863)) (node (lf 88521223397517) (lf 103916399665309) (lf 53332622835744) (lf 123155772080156)) (node (lf 1368103) (lf 55530236715013) (lf 1925347) (lf 1925187))) (node (node (lf 40134925950981) (lf 12819226791) (lf 7449747535) (lf 2056315)) (node (lf 46732801122309) (lf 9002857884217955877012) (lf 14967005383) (lf 3293509)) (node (lf 423372451980984342) (lf 9298010295745849426076) (lf 1876069) (lf 15435874339)) (node (lf 26940786663433) (lf 12027628456416746422278) (lf 139104396091597) (lf 15301640276)))) (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 368675) (lf 43985364615176) (lf 16040911055)) (node (lf 95117487743109) (lf 62126769446953) (lf 53331750412305) (lf 9335178535360133824700)) (node (lf 12416458903) (lf 16845873339) (lf 9224371956933029675162) (lf 3285391)) (node (lf 1008911880453062800) (lf 35738289045536) (lf 131407143297191) (lf 13087703092))) (node (node (lf 13221568645) (lf 7315267629) (lf 1695949) (lf 132507191877809)) (node (lf 113261375774854) (lf 132504104607913) (lf 132505178579145) (lf 3178761)) (node (lf 1269787) (lf 68723839311917) (lf 15101321435) (lf 9664552976)) (node (lf 99517413531813) (lf 565315) (lf 1080992019110461640) (lf 126456722931776))) (node (node (lf 10134560903) (lf 4228259887) (lf 15906513101) (lf 2007251)) (node (lf 10403094675) (lf 33538661834789) (lf 1794259) (lf 3260715)) (node (lf 121506840682645) (lf 106115557138589) (lf 123709890961617) (lf 15771861020)) (node (lf 6912598055) (lf 125907840344261) (lf 62129722662989) (lf 16107724912))) (node (node (lf 9731907719) (lf 16040583343) (lf 4058707078566841466894) (lf 2072827)) (node (lf 12147925139) (lf 3355754518) (lf 122060287918230) (lf 3227975)) (node (lf 4362346513) (lf 4362592303) (lf 59380406698020) (lf 16912449571)) (node (lf 26391030841352) (lf 15503794375) (lf 139104127590573) (lf 16107044948)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 483363) (lf 114912455614601) (lf 1974385)) (node (lf 112711552868493) (lf 91882494649641645491191824) (lf 62128917192777) (lf 16779165886)) (node (lf 10805747849) (lf 9224227824150620029082) (lf 139103322218701) (lf 3219847)) (node (lf 811043) (lf 106115691421857) (lf 1071984270166769830) (lf 125356405981236))) (node (node (lf 11074183301) (lf 11879686309) (lf 1695939) (lf 1085498367919390896)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 132505178579089) (lf 3227925)) (node (lf 102265051635858) (lf 68723570810909) (lf 15101321423) (lf 10469269532)) (node (lf 125906229469349) (lf 1630403) (lf 1080992018976014504) (lf 138551351017536))) (node (node (lf 11208351879) (lf 7449468967) (lf 13758931085) (lf 2056371)) (node (lf 7748434236364146507923) (lf 29140413874196) (lf 5704925204) (lf 3244337)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1013431976714764448) (lf 12080021539)) (node (lf 127005338443943) (lf 1026932878649893058) (lf 68726792429645) (lf 123158724870216))) (node (node (lf 92918464454789) (lf 26941189333009) (lf 14027448463) (lf 2056379)) (node (lf 12147925125) (lf 12416622761) (lf 15101272265) (lf 3244363)) (node (lf 53328528777233) (lf 516143) (lf 9003074085041039229092) (lf 13087604776)) (node (lf 97318121824393) (lf 13893165191) (lf 9298226494919463764140) (lf 15033262176)))) (node (node (node (lf 2483101701) (lf 1925293) (lf 7969930299079227113608) (lf 62129722499121)) (node (lf 918828891648401540) (lf 106114751783057) (lf 101553901283135817486237712) (lf 3162371)) (node (lf 14563942537) (lf 68723839311931) (lf 1135030266232520908) (lf 98965710602256)) (node (lf 29139809902597) (lf 106115557105825) (lf 128108608659625) (lf 131953475846196))) (node (node (lf 1105927) (lf 11611185293) (lf 1925339) (lf 1007699)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 132506252353681) (lf 3227941)) (node (lf 1286173) (lf 95509714816837451367415836) (lf 53332689952801) (lf 10469531676)) (node (lf 125906229436549) (lf 46734412161093) (lf 876643) (lf 15033172035))) (node (node (lf 13356032135) (lf 11879702695) (lf 8707854109071898083468) (lf 1126034062429536434)) (node (lf 46732801122323) (lf 6936804533563976614036) (lf 14564352151) (lf 3326269)) (node (lf 4228128791) (lf 139100905906333) (lf 1859683) (lf 13422362659)) (node (lf 126455515504774) (lf 1630279) (lf 110016824868412175078228012) (lf 15772221512))) (node (node (lf 110512261111941) (lf 62125695688721) (lf 16040845519) (lf 8389607532)) (node (lf 188435) (lf 4228358203) (lf 1794139) (lf 3211601)) (node (lf 12953329821) (lf 1581121) (lf 9003074085041038983332) (lf 125355600674856)) (node (lf 128104447385737) (lf 1646665) (lf 13503521126143666798638) (lf 126459138850916))))) (node (node (node (node (node (lf 286739) (lf 15435915366) (lf 286739) (lf 286739)) (lf 8560118005452542083208) (lf 43985364631620) (lf 16175194319)) (node (lf 7379454313395251101828) (lf 62126769446957) (lf 53331750412361) (lf 1139548161054703804)) (node (lf 12416376981) (lf 4501284810151336230938) (lf 16846135515) (lf 3309933)) (node (lf 12953329809) (lf 35738289143856) (lf 56631426072614) (lf 138549740404776))) (node (node (lf 9463472261) (lf 1417261) (lf 647245) (lf 132507192107185)) (node (lf 113811198713999) (lf 106114751766673) (lf 123709085573265) (lf 3293443)) (node (lf 972878684649324680) (lf 35738221977629) (lf 1826911) (lf 123154966773776)) (node (lf 88253503491431971867082756) (lf 869299194036617376) (lf 132506789388457) (lf 12885590080))) (node (node (lf 4764917767) (lf 8707709976289488437388) (lf 7315497029) (lf 67076786634802)) (node (lf 3422740499) (lf 12148170899) (lf 1728595) (lf 3162411)) (node (lf 103914654638235) (lf 139100906021045) (lf 6510215200) (lf 125354795368476)) (node (lf 3154452519) (lf 55531042086981) (lf 2056427) (lf 1597547))) (node (node (lf 40134926016521) (lf 11745419407) (lf 6375989319) (lf 8389615707)) (node (lf 10182836931262867980292) (lf 9002857885867424645268) (lf 14161600663) (lf 3342661)) (node (lf 1318945) (lf 1564735) (lf 59930162520101) (lf 876579)) (node (lf 26940786647049) (lf 12027736546106338197510) (lf 139104396091565) (lf 15435874388)))) (node (node (node (node (lf 1597573) (lf 16107044971) (lf 1597573) (lf 1597573)) (lf 483373) (lf 114912455614661) (lf 16040911023)) (node (lf 112709673787525) (lf 62125695639569) (lf 53331750395977) (lf 1139544861982818492)) (node (lf 14563942551) (lf 12819325083) (lf 139103322218715) (lf 3309935)) (node (lf 303139) (lf 35738154827808) (lf 1071984270166999238) (lf 109963242962996))) (node (node (lf 10000375941) (lf 4094009381) (lf 1679555) (lf 1085498367919587536)) (node (lf 1187857) (lf 132503030800529) (lf 114912724066449) (lf 3211529)) (node (lf 102814874558611) (lf 68723839311901) (lf 15101321435) (lf 15771762704)) (node (lf 95119098552453) (lf 581699) (lf 1080992019110461608) (lf 12885778496))) (node (node (lf 11208302727) (lf 7449485359) (lf 14027432077) (lf 2007219)) (node (lf 14161191059) (lf 33538661720085) (lf 1728659) (lf 3309867)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 123709890896033) (lf 131951865233436)) (node (lf 6912532487) (lf 112713432342661) (lf 62129722662957) (lf 16912449603))) (node (node (lf 11342520455) (lf 16040452239) (lf 14027448519) (lf 16980599003)) (node (lf 99516339626131) (lf 4161060886) (lf 118761350283414) (lf 3342663)) (node (lf 6509830161) (lf 532543) (lf 55531914428452) (lf 98967321215016)) (node (lf 26391030824968) (lf 13490512007) (lf 139104127393965) (lf 16912449620)))) (node (node (node (node (lf 106662426886276) (lf 138554572243056) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 128107668906183) (lf 62129856946257)) (node (lf 112710479093893) (lf 106114751783081) (lf 53331750363153) (lf 16779034814)) (node (lf 14563942549) (lf 1548349) (lf 123709890863261) (lf 85771570872336)) (node (lf 1351717) (lf 106115691389105) (lf 1071983720075411622) (lf 126455917625396))) (node (node (lf 13221666949) (lf 12685025453) (lf 1794255) (lf 1085498367650955440)) (node (lf 7674566190327676371080) (lf 8855301943827497320592) (lf 132506252353737) (lf 3326229)) (node (lf 119857237680274) (lf 68723570745373) (lf 1827035) (lf 92369446043676)) (node (lf 125905424130181) (lf 1728707) (lf 1925227) (lf 13423370312))) (node (node (lf 13355835527) (lf 4228243471) (lf 15906611405) (lf 1859795)) (node (lf 1220629) (lf 32988905898004) (lf 46734747664404) (lf 3178813)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 1013431976714698912) (lf 12885426211)) (node (lf 127004935774343) (lf 918844288368394372) (lf 68726792429613) (lf 125357748158536))) (node (node (lf 110510650499205) (lf 62125695688745) (lf 14966972615) (lf 16846119099)) (node (lf 99516339626117) (lf 12953526441) (lf 1843417) (lf 3293515)) (node (lf 53330676293661) (lf 12953575611) (lf 8707908163813707907236) (lf 109962437656616)) (node (lf 128104984289447) (lf 127007486173319) (lf 1957999) (lf 15772418144)))) (node (node (node (lf 4630585349) (lf 1532079) (lf 8560226109437932765320) (lf 62129789829200)) (node (lf 918828892453732493) (lf 132504104607919) (lf 123709085573321) (lf 3187075)) (node (lf 14564139145) (lf 33539064504349) (lf 1008927827197264028) (lf 105562780467216)) (node (lf 55528894308389) (lf 7121298999747529801888) (lf 132506789404873) (lf 138550545711156))) (node (node (lf 1543577607) (lf 15906218149) (lf 1053962173398220994) (lf 1007667)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 8855446076609906966728) (lf 3309861)) (node (lf 33537319477269) (lf 106115557187765) (lf 6510329936) (lf 13087506460)) (node (lf 810742502202318980) (lf 55530505183301) (lf 1007723) (lf 15033983072))) (node (node (lf 7305658333200028598407) (lf 12819243183) (lf 1695823) (lf 16980549861)) (node (lf 29139004465157) (lf 9002857885867424759972) (lf 14967054535) (lf 3350935)) (node (lf 6375612439) (lf 7084401006900703232156) (lf 6913040483) (lf 688163)) (node (lf 1384489) (lf 56630151028807) (lf 139104396091621) (lf 131954818023496))) (node (node (lf 11342585993) (lf 35737416605737) (lf 14966972559) (lf 68727664902204)) (node (lf 188423) (lf 4094124083) (lf 6376087635) (lf 3293521)) (node (lf 15100813469) (lf 35738356260913) (lf 1892455) (lf 126455112319016)) (node (lf 128105521225897) (lf 44535120453701) (lf 13503516619794991923246) (lf 15301697636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5a440cc36f0711 0xb7432782e69037 0x207607b81b305bb 0x207e33e863d09a5) (w 0x20861bb83790449 0x1a2e34786490d15 0x1a3e1a682f305c1 0xbb2411c53909d5)) (q (w 0x15f2412c5870c86 0x1a4a2bbc5770c96 0x33409a457d8ca6 0xc2c09d48278286) (w 0xbaa414c15102ae 0x19b4342482b8576 0x14c41f484f0905b 0xbd41798770905f))) (q (q (w 0x20ce2af85829063 0x198441ac66d0d11 0x1f5241cc34f106f 0x17a41dc4f709f2) (w 0x19042b7483d87de 0x21062ef8572907f 0x164a421c5a90ae5 0xfb4277484587da)) (q (w 0x21263368686908f 0x6b40da88010449 0x21361f784f09097 0xa84112484f8a66) (w 0x214e3f5882090a3 0x94e12b825305d1 0x1a2a12bc2bb05a9 0x195434348558bbe)))) (q (q (q (w 0x71417448578c9e 0x1e2417b876e90b3 0x1c0437b485b9062 0x217610b842b0d9e) (w 0xb8242fc4c709dd 0xfbc00b4861858e 0x85c35586d090c7 0x2196321856e8da3)) (q (w 0x219e1ad86610d11 0xe32434c6710449 0x3cc3c8486b86ce 0x1124211486d8e86) (w 0x8d4112486f8842 0x21ce2f2868a90e3 0x62c3c448758a36 0xed443148778f26))) (q (q (w 0x21e6156820a90c7 0x21ee0bf817d0f51 0x1432426c52d1099 0x14542a8487d8cde) (w 0x220632284d690ff 0x1a12367c6cf042d 0x4c4286464f8c9e 0x3cc095488389a2)) (q (w 0xd541d4488582fa 0x172c341488782fa 0x222e04081229113 0x49a446c0810251) (w 0x4aa447c0fb01ae 0x19dc32e489181e2 0x224e32282d28cef 0x1a8a44ac66d0d25))))) (q (q (q (q (w 0x2436588978e22 0x15e411f85f29133 0xd64112489b8ae6 0x225c37a489d868e) (w 0xb4244bc42b0012 0x1c4437a489f8576 0x228e31d856c9143 0x15ca452c2c50449)) (q (w 0xc5c1c548a78bd6 0x22ae2f585749153 0x892456c2bb05d1 0x1aa21a4c34906ba) (w 0xb1c06a435d8d56 0x1aae320856a8d53 0xeec2b948af89a6 0x218607788609163))) (q (q (w 0x1972459c19f03d1 0x38c26a48b58cde 0x22e60cf856e916f 0x22ee3d583c10f49) (w 0x10fa45ec4950a8d 0x18dc318846f0bd2 0x8e431748bf876a 0xa341c648c18c6e)) (q (w 0x231633a82249187 0x134a463c49b0a89 0x12142a348c98782 0x23362e4867c9197) (w 0x1a8e35286a30011 0x1a9616a864509a9 0x1f7a467c3170d01 0x19da468c7d70b96)))) (q (q (q (w 0xf043ca48d3899a 0xca434048d58f1e 0x2366223867c91af 0x102a46dc4970e39) (w 0x226410b48dd892a 0xca431f82d29133 0x125420348df91ae 0x1b2e365821691c3)) (q (w 0x19f2471c64305d1 0x15aa472c4d50c7a 0x1bd421548e78c76 0x23a619f82248deb) (w 0x23ae1ab83450449 0x134c476c63d0d01 0x23c61e0840691df 0x22ca479c2a30449))) (q (q (w 0x8ec17048f5851a 0x125424d872291ef 0x23ee045815691f3 0x2247ec5ed0ae9) (w 0x231234ec69f0d3a 0x149c2a1469f8b8e 0x23fe1dd84d2918b 0x1a52480c36f05dd)) (q (w 0xaec17649038cda 0x241e04880ba920b 0x2426169863f0d01 0x12fa485c52709d9) (w 0x5ec05a80bd0126 0x243e03980b6921b 0xb4a488c07f0179 0x245619a891381c6)))))) (q (q (q (q (q (w 0x22b248bc0610815 0x35c26a491986de 0x24760b585429237 0x19f248fc8bb09a5) (w 0xccc33f49218b96 0x22c48749238ba6 0xd861858360924b 0xe3a493c0850255)) (q (w 0xd2c47449298516 0x2446157891091d3 0x15b2495c5c90ae9 0x18c2496c2d50c86) (w 0x2b2497c637089a 0xa74474493184ce 0x2082499c3a70746 0xd3c34383a30bda))) (q (q (w 0xa9c41049358cda 0xb7a49bc3a30752 0x8e43438655046a 0x24ee30782249273) (w 0x13aa49ec53109d5 0x135a49fc4cd0a5a 0xb724a0c3c1107e 0x23a24a1c3a9046a)) (q (w 0x8924a2c34f102a 0xb7a4a3c34106a2 0x252610d82c50382 0x15424a5c19705b9) (w 0xa7c1d3494d8a46 0x1454255855a929f 0x254e2e4868692a3 0x255625285310ab1)))) (q (q (q (w 0x165a4abc07b1121 0x4924acc5f707ba 0xb724adc1290052 0x1264206495d81e6) (w 0x25861dd841c92bf 0xa6014802b05b9 0x1a6a4b1c53309d5 0x35c4a5458d8b1a)) (q (w 0x259e02c81da92cb 0x177c343496984ca 0x21c612f887092d7 0x21c24b6c0510b25) (w 0xea417082e7058a 0x25be2cb85b285cf 0x25c62cb86510d29 0x25ce325865905bd))) (q (q (w 0x25d6325865905c5 0x224bbc45b0141 0x14cc278435d86ba 0x25ee033840c92f3) (w 0x25f618b83670745 0xd8a4bfc4990c49 0x6f41714981843e 0x172431a49838cc6)) (q (w 0x261e2af8584930b 0xb8a4c4c3f10845 0x14cc27648f791ee 0x252e18b894a9317) (w 0xd9c4c6c5f70d35 0xa341458730931f 0x264e2af85869323 0x1fb24cac69f0d29))))) (q (q (q (q (w 0x2d24cbc725051e 0x1c8a4ccc04f00aa 0x8924cdc7df051e 0xd924cec3530686) (w 0x163a1b2c219043e 0xa3c3d9499f8ac2 0x182434f49a18e3e 0x1d224d1c6990d2e)) (q (w 0x1d024d2c80d065e 0x26a63f089a7865e 0xbac4d5c3670d2d 0x1b8a4d6c63f0cca) (w 0x22861e5842b1142 0xea24d7c5cb0ba2 0x15ea4d8c34b0552 0x26d634289b38ca2))) (q (q (w 0xb9c32a85c10d0d 0xb9e1a783a305c2 0x26de3f083c11009 0x26e6018823d0381) (w 0x184a02ac0551261 0xed41fd46138b86 0x158e1dc856287f7 0xf6a1eac3b307a9)) (q (w 0xecc1eb43db8766 0xf661d983d887af 0x17c2417c4f5105d 0x17042f945f18b82) (w 0x17d62e085f48be7 0x1772347c0f30d1d 0x16e42ed45dd8b72 0x17662dc85d88bb7)))) (q (q (q (w 0xf2a0e8c19103a1 0xebc1f243cb875a 0xf9e1d783e687cb 0x17f20d3c18f034d) (w 0x16ec2ff45fd8b76 0x6a60c781a88bff 0x213a0d5c18f0355 0xbcc442484f89ea)) (q (w 0x22ae32f88aa910b 0x249247ec65f11f9 0x197c4da492582f6 0x24e61ac89389263) (w 0x26ba45fc21d117d 0x197c49a49af8b72 0x1a9e3538008926b 0x85a004c6a10011))) (q (q (w 0x1b2410b46a18d8e 0x85e36682168d8f 0x10aa364c6f10855 0x1bdc21546cd8de6) (w 0x10ae37c842a8de3 0x1a82374c7130dd1 0x1c4c36446a18e26 0x1aee38a86ba8d93)) (q (w 0x1b1a004c7150011 0x1c5436646c78e2a 0x1ad638886b48d9b 0x1b8a35ec7110d79) (w 0x1c4437646e38e22 0x85e38682168ddb 0x1bfa372c7010dc9 0x1c0435346f38e02))))))) (q (q (q (q (q (q (w 0x1bc638086f08d4f 0x1ac2360c6df0d81 0x1b7c35b46b18dbe 0x1b7636f86dc8d6f) (w 0x5a36fc7c9002d 0xedc00b4435886a 0xece1d98016876f 0x5a37bc75b002d)) (q (w 0xeac00b46f98f8e 0xed61da80168757 0x5a1dcc3b9002d 0x10ec00b442f885e) (w 0x1bfe3ba80168877 0x5a380c7c1002d 0x1eec00b470d8f6e 0x1c4e3d180168e23))) (q (q (w 0x5a38ac7d1002d 0x1f0c00b475b8f9a 0x1e8e3df80168eeb 0x5a3c6c78d002d) (w 0x1cfc00b47218e42 0x5600a843e802f 0x10fa007c00f087d 0x198449c40138026)) (q (w 0x1cfe1d689ae887f 0x15c23dbc19f1259 0x219416847bb833e 0xca43a847bf833e) (w 0xaf444c47c1864e 0xb4c0ce82bf857e 0xf4421247c385ae 0x18ba3e3c5a5096e)))) (q (q (q (w 0x1a223e4c5e10962 0xb823e6c5f10486 0x195433a88f706c6 0x219615d82d28fa3) (w 0x24b60da82c705c5 0xa4449cc5cb12fd 0x16843008630935f 0x1a5c136837a936b)) (q (w 0xe324ddc66d112a 0x19243e849bd8522 0xca419787388fa3 0x1f363e68684937f) (w 0x270629a84a50aa1 0xb424e1c32f1035 0xae417549c5833e 0x272624280be938f))) (q (q (w 0x272e12f826b0169 0xb144e6c03505bd 0x97c11289499292 0xb9c1d483a3087e) (w 0xb744dc8156939f 0x15b431d867c9373 0x132c264889693a3 0x274e24a840c912f)) (q (w 0x15ba4eac4910a8d 0x190416e89d7832e 0x276626c84d301ae 0x276e22b823f0be1) (w 0xb4a4eec52709e5 0x8e443449df9102 0x1a5a434c68b0d12 0x19844e749e18cda))))) (q (q (q (q (w 0xdbc1c649cf869e 0xb144a482e093c7 0xa9c14e82249293 0x122c248842a853b) (w 0x279e32984ee93cb 0x150a4f4c1cb130d 0x11441ed49eb8a52 0x27be146838e93db)) (q (w 0x27c62dc85bb0c41 0x27ce0c8818f03d1 0x27d61d883ad09a5 0x17724fbc3ed0b2d) (w 0x13624fcc6f10e0e 0x115c2f849fb888e 0xcf410b86da93fb 0x27fe195838e867b))) (q (q (w 0x1a22500c1cb0b0d 0xfa44114a0388ae 0x281e2458546940b 0x3c00980150e25) (w 0x282e04580be9413 0x1032506c0fb09d9 0x1dc05f4a0f8782 0x128c05f4a118116)) (q (w 0x284e0458077001e 0x28562dc85bb0c3d 0x63c0ca856d0ec5 0x151c4f589e4942f) (w 0x286e2e5856a9433 0x16e42df867f1025 0x1b5e36b8338943b 0x151250fc5cb13a1)))) (q (q (q (w 0x288e4f28a218a56 0xe92512c6c90dad 0x16fc33e4a2786ce 0x28ae30e85469453) (w 0xbba516c2c10c8d 0x19a43404a2f86ea 0xba2191c3231463 0x1b32519c4d50c8a)) (q (w 0x1bf624e86fd13d6 0x28d636487030bb5 0x28de2dc822d088a 0x28d251cc4c91191) (w 0x1a843694a358b72 0x1b2437d4295852a 0x203c3e586d3893a 0x28ee11685da8df7))) (q (q (w 0x15b251ec36713c1 0x9a444e4a3f8b7a 0x190c2c34a418b86 0x93412582ee9487) (w 0x291e12682e8948b 0x7aa514c5b91451 0x1a0a524c191031e 0xf1c4574a4b8456)) (q (w 0xc745184a4d8baa 0x29460238586949f 0x294e127824b130d 0x15b252ac6011019) (w 0xf1c44b4a578abe 0x29664fa84d509b2 0x296e233846b0b05 0xba2528c04514a1)))))) (q (q (q (q (q (w 0x180431b4a5d86ce 0x29862af856a94bf 0x298e330834f1091 0x299617286550d11) (w 0x16e451d86d10e11 0x29963308a6494cf 0x163a534c6010d31 0x18042cf8a6b87da)) (q (w 0x29be2af8a5094db 0x28fa538c3170711 0x239c33f4a3f8b72 0x29d601c83b294e7) (w 0x29de18e836b0711 0x1c0253cc02103d5 0x29ee00780150026 0xe32525c22d1495))) (q (q (w 0x18042ca4a7d86e2 0x2a060b1854294ff 0x22ba504c7b11411 0x1a6a541c443088a) (w 0x16f42b54a858cca 0x14a42154a878b72 0x2a2e30388949513 0x2122546c5030a3d)) (q (w 0x19841ac8a8f8bce 0x2a4600a83b486b3 0x2a4e2218445103d 0x2a5637887070bb1) (w 0x1a0254bc6ed0de9 0x9fc3674a998cce 0x195c2c74a9b84e6 0x167c1f6860109e6)))) (q (q (q (w 0x25a4328869a953b 0x180453f8a9d0b1e 0x13242694a9f87da 0x2a8e41089a29543) (w 0xaa414f88211329 0x2a961f98596932b 0x7aa553c3c50811 0x167c54f4aa98396)) (q (w 0x2aae2be84ea953f 0x161a556c2c105d5 0x72c2af89e908d2 0x167c300892e955f) (w 0x2ace30089951563 0x252255ac0110159 0x19c43434ab7861a 0x2aee0098a749573))) (q (q (w 0x299255ecaa10de1 0x124c2a34a6586b6 0xaa414f8224957f 0x170c2e386929583) (w 0x2b1624b87249587 0xb8a1acc3591041 0x2b041d04ac78caa 0x3ec1ee84f29593)) (q (w 0x2b3618b88ee9597 0x172c4574acf93b2 0xfa41f78a9095a3 0x54009875a9523) (w 0xf3c2124ad39022 0x2b5e333867c95ab 0x13c256cc32d071d 0xf6c2104adb87da))))) (q (q (q (q (w 0x9a40ed4add90de 0x158a56fc5930b1e 0xb420d45638b8a 0xf6c20d4ae18846) (w 0x27364e682e095c7 0x2254572c26d0c25 0x3ec1774ae793c2 0xf3c257841c95d3)) (q (w 0xc5c4a94aeb80ee 0x2bb626783b692a7 0x1a52577c09302ad 0x25245644af18c12) (w 0x101c23385449593 0x19944674af3890e 0x29f613c8a7c919f 0xbb2522ca450719))) (q (q (w 0xe3257ac1910326 0x17542b54a5394a6 0x27d43dc4af7877e 0x296e52d854495f3) (w 0x1c1a57dc04907c9 0x2bf62ec83cb0dca 0xba257fc3ef076d 0x2c0e1b68b01839a)) (q (w 0x160a582c1cf05d9 0x296c583c46508c2 0x2c261ee840694b7 0x2c2e2d086010c65) (w 0x1a0a586c32f0e85 0x14dc2754b0f8b92 0x2c4e11881a69623 0x2c56300859f0b1d)))) (q (q (q (w 0xfea58bc3290cfd 0x162e2c58b1988f2 0x148258dc0d10275 0x1dda290c5250862) (w 0x5dc2a145258102 0x2c7e24f8558963b 0x4aa590c0710dfd 0x250a591c07b01ea)) (q (w 0xb9a4a1c8210696 0x177c34242e78cc2 0x3e40088086964b 0x2c9e4ad81250252) (w 0x2652567c3c1159d 0xf042044b298c02 0x25b6027896c9657 0x2122596c5e10c71))) (q (q (w 0x18244ce83a10c4e 0x12542a246279206 0x2cc6039812a965f 0xeda599c49b0c49) (w 0x126c2a34b3580e2 0x2ce603986fe966f 0x2cee2fc83df0b05 0x2cf64d888210745)) (q (w 0x279259fc1671189 0x69c2a389eb0d82 0xc5c5874b418792 0x6f432c82dd0aea) (w 0x2c3e07a86631306 0x2d0e092804d0255 0x2d1634e86e10795 0x1bfa5a3c4950a7d)))))))) (q (q (q (q (q (q (q (w 0x15d25a4c0eb01e2 0x1adc2154b4b8ac2 0x1cc09046b7890e 0x3bc37f4b4d81e2) (w 0x189e1ac8626969f 0x28d25a8c1810e35 0xa443114b538462 0x2d5e1e084d896ab)) (q (w 0xe3a5a7c0f7169d 0x15625acc32d1496 0x13525adc4f5096e 0x64c17444ff89fe) (w 0xc3c4384b5d8322 0x231a438c3a90746 0x13d42a848c782de 0xc5c40c4b5f896e))) (q (q (w 0x2d8e25e855696c3 0xfae30683eb0b1d 0x2d9617a81b505b9 0x28b25b3c6010d25) (w 0x25c41443018602 0x14c424f855296d3 0x7c60f8859096d7 0x2db630385350d31)) (q (w 0x38c5b7c32705a5 0x10725b9c2bb16e3 0x198c4964b7587a2 0x2de60be813696ef) (w 0x2de25bdc3550d15 0x2df6093812b01a2 0x2df25bfc085024d 0xb725bec2f7010a)))) (q (q (q (w 0x2b84571487190e2 0x19b41a9868695c7 0xd9c1754b818cbe 0x2e062f68b809707) (w 0x3c40ab80270245 0x2e162538558804f 0x11de276847709dd 0x150a5c3c07f0241)) (q (w 0xa2c1c64b8982e2 0x2e362fb85829717 0xc4e189830f0d2d 0x16e275805b09d9) (w 0xe325c7c3f509e1 0x15d25c8c36f02e2 0x1642774b938bbe 0x2e5e0bf8554972b))) (q (q (w 0x2e663498ae50d2d 0x191a5cdc63f05d5 0x197c5924b9d8576 0x2e7e329805a964b) (w 0x278a5d0c18b0aa9 0x3e25d1c16d0522 0x2e96094812305e6 0x10725d3c4ab0aa5)) (q (w 0x18e25d4c4ab079a 0x177c4164bab855a 0x40c427482d8cbe 0x2ebe2998554975b) (w 0x3b416384cf01a9 0x21340094bb18202 0x14cc2a8484d905e 0x2ae62ef8ab89767))))) (q (q (q (q (w 0x2e3a5dac25f0c69 0x1ec3e34b8f8206 0xfbc5d4884c8f8f 0x17ca426c0710206) (w 0x15842bc4ba9848a 0x2ee6296887c976f 0x14324b5c65f12d5 0x1a625ddc52f0ce6)) (q (w 0x1a325dec47108e6 0x1ec20e4bbf8cda 0x2f0e1f685949783 0x188a5e2c4cd00b5) (w 0xca41684bc7851a 0x2f2e26788469793 0x2f3625a8093017d 0x2f3e336835b12d5))) (q (q (w 0x1b625e8c4a10c6d 0x65c2bb46b58d6a 0x2f4e0bb83888db3 0xe225eac3fb09d5) (w 0x2f661b38bd782e2 0x13b25edc1671031 0x7b25eec4cd0a6e 0x13342764bdf838a)) (q (w 0x2f8e0bc89bc97c3 0x4a25f2c4b70849 0x17243124be780e2 0x197c4204be98d1a) (w 0x2fb612a85fc97d7 0x1a2a5f7c0850849 0x133c4c54bf18612 0x6d407682e297e7)))) (q (q (q (w 0x2140944bf58cc6 0x2fe6299869297ef 0x6fa5fdc5351515 0xca41c44bfd847a) (w 0x2b8422983da97ff 0x543884c018836 0x300e3f58013001e 0x13c427683f915d9)) (q (w 0x6d416282de95db 0x214614b8850980b 0x1cea603c039037d 0x3941ae4c0986b6) (w 0x13345dc4c0b81ba 0xc241124bb98a1e 0x303634486850486 0x2b4e408800f15a5))) (q (q (w 0x2c4215fc2bf05a5 0x3b41734b11899a 0x125c0b78544981f 0x304e11886829823) (w 0x305613784810c25 0x304e1998c1305a1 0x1bc03c892d0ded 0x305e27c875c925b)) (q (w 0x306619781690711 0x15ba60dc28d13e5 0x6540c78c1d8782 0x3b407a86f6983f) (w 0x308e50f87629843 0x29b2612c5330ec1 0x3c37b4c278ac2 0xc444b582b49853)))))) (q (q (q (q (q (w 0x894037806d1292 0x10fc12f8103174a 0xe8c61080f301ea 0x62c17383a9181e) (w 0x19843b482f3069e 0x4c2f28848856b 0x11e410f83470c26 0x26ec44a8aed178a)) (q (w 0x19843b4853312f2 0xad615a81030016 0x262c23c84cf1851 0x3a173c76912f2) (w 0x43437b855908e6 0x145428782e70202 0x22544f0826d181a 0x19843b485330cda))) (q (q (w 0x14cc4f042e7856a 0xb8411f88a48623 0x9b444e884905ba 0x1da4299889513c2) (w 0xb9c15a8c210cc2 0xb9e32d82e2856b 0x1bda21fc5f10d0d 0x22960078013002a)) (q (w 0x240a15ac4f70569 0x1ac403549498c02 0x303e1b78b5c8d63 0x2b22614c2f30eae) (w 0xd3c1d0896b055a 0x2b2661486610ed2 0xd9c564836f0ead 0xe82564cb5d0cda)))) (q (q (q (w 0x306c1388757069e 0x2b243b58c2913e6 0xe3a60dcb5d06ce 0x1d5c39a81771456) (w 0x212418b834f06b6 0x6540c7856d0b92 0x1d84564876b0cc2 0x301442842b5856a)) (q (w 0x303c3ab834f0742 0x306c3a982b50ec6 0x19843b48b5d06ce 0x5e42a342b59852) (w 0x15845354a2b8936 0x306e22983d69593 0x1a6c614c65309e5 0x30b624b85469857))) (q (q (w 0x24b410381d511d1 0x198c2ce8b65036a 0x1da43af8acf0ec6 0x1d5c17982b50eda) (w 0x30841f6875d181e 0x61c38c4c2f87f2 0x3ec03080670242 0x64c0c882ed1492)) (q (w 0x1c66607875705e6 0x1d746108c2f0ea6 0x1d82617c3ed07f2 0x149c27b84050a7e) (w 0x1d7c27984ef09b2 0xbb452480d701f6 0x30c60c981910e32 0x15e43b585e107ad))))) (q (q (q (q (w 0x6d458784950aea 0x14fc331859d0ac2 0x1db43af8c1f0ec6 0x303c3ab82f3056a) (w 0x30c43a9852707fa 0x16745874c33985e 0x1bdc3af8c1f0ec6 0x30cc27981030202)) (q (w 0x1d5c17982b50eda 0x30bc6188753181e 0x30c627b8962961f 0x30bc6188b0f0ec1) (w 0x24b6610892c961f 0x59c0c585430ec1 0x40429386f71646 0x13e442384eb0206))) (q (q (w 0xbcc6178b0f0eba 0x4a37bcc0f0eae 0x1c4278886f08fa 0x23a41708c210206) (w 0x1da42c7859304d2 0x1934607875705e6 0x1bdc26686570cb6 0x1daa587c3ed09f2)) (q (w 0x2c3c2cf859b1846 0x2c3e15a876d031e 0xb8c38c81b50ea5 0x2b3c3b184d501ae) (w 0x1db4607875705e6 0x1d7c587875d056a 0x1bdc326865b098e 0x2c3e07d84f28def)))) (q (q (q (w 0xbc4331833f1809 0x16a4042820a9847 0x308c42881b505e2 0x30be3b48c0f0eae) (w 0x1a6c3b08527168d 0x6442c383dd1862 0x196c37b8765032a 0x9a461082e30caa)) (q (w 0x1d5c178866303a6 0x30bc3ae81b5181e 0x198c037892c9867 0x24b6607875705e2) (w 0x24b410082651865 0x308c42882f1036a 0x30ce3b48c0f0eae 0x1d8429383ff0a7d))) (q (q (w 0x30c427984d90b0e 0x17406b865b0ebe 0x7745b282df00b2 0x24b41008c3311d2) (w 0xbc433181950322 0x1d5c6118851036a 0x1bdc3b28769181e 0x82a617cc2f0eba)) (q (w 0x30bc3b585a7125a 0xbc40da8c2310a2 0x24b660787570ed2 0x1840938719182d) (w 0x2cfc3b047199492 0x13e4426812909e2 0x1d7c26c84010eba 0xf7438c80d71842))))))) (q (q (q (q (q (q (w 0x3ec524858700c2 0x6543b4819115ea 0x1bdc3b2892d0ea6 0x1c66607875705e6) (w 0x26c44748821129d 0x1324323492d967a 0xf9437586cd0cce 0x140c9875f0782)) (q (w 0x285c2ea87670eb2 0xad43b6818f0ade 0x6542c3858508d2 0x1bdc3b287190ec6) (w 0x181c5e842b58322 0x1c664f987528def 0x17c23acc44d0ae5 0x249a3b3c45b048a))) (q (q (w 0x64c16a492789f6 0x253e15a8755031e 0x48a4d8c6091339 0x1ad407449f3810a) (w 0x83400380030676 0x11c42ad4003842a 0x8362428544800f 0x1d4a10ac2390be1)) (q (w 0x48c17b80611492 0x1e409546b5824a 0x3ec57a4a4985ee 0x303c3ab817d0d6a) (w 0xb5406b80e30e6a 0xad43aa818f0326 0x1da445246b58ebe 0x22960808bca8ed3)))) (q (q (q (w 0x95a48bc3dd122d 0x307c3b14af581ae 0x2cfe01c83d6967b 0x1a2c2ba85730a36) (w 0x5f41d24bcb8cbe 0xc5c138837f0eae 0x19445e5437f86ce 0x18942e486871797)) (q (w 0xc5c39a8b5d06fe 0x64c16a82d101c6 0x307c3b1865f031e 0x13dc3b084950ebe) (w 0x1d5435a84f90eba 0x25aa3b0c76b056a 0x1cd416883171796 0x1d842ef894f01c6))) (q (q (w 0x1d7c3ae8c1f0ec6 0x63c0c986b509f2 0x18e23b0c2b50eaa 0x211a3b5c5e50962) (w 0xdfc38c4bcb89f2 0x1cd43b18b5d0b3a 0x1d7c3ae80e3183e 0x64c16886b509f2)) (q (w 0x253c15a8755031e 0x14e43b447198ec2 0x212434984570a6e 0x161418b85f70d12) (w 0x63c0c9819105a2 0x19b415a8755032a 0x1ad23b4c7190eca 0x1da432f85ad09f2))))) (q (q (q (q (w 0x22b235ac7190ec2 0xad43aa8191147a 0x1da62d38b3c8e33 0x12f60c484bd0ab1) (w 0x1c644a7c5271711 0x1d4c1bf81e8947b 0x64407187690e6a 0xb4416a86b50ec2)) (q (w 0x64c15a8755031e 0xc09f85428ed3 0x149c51e8b5d0ed2 0x1db416882d50e32) (w 0x64c15a8755031e 0x11a437483e48007 0x28ec2c385850e06 0x1d940f4856f088e))) (q (q (w 0x167c3a98763142e 0xc3ae85ab0b4a 0x6540c780050322 0x1db435a86150ec2) (w 0x161aa88748007 0x1db438c80031849 0x6561bf8b5c8007 0x64c5ae897d05a1)) (q (w 0x5f415a8755031e 0x1d4c0ca81e886ff 0x644168837f05ee 0x1d5448a8735031e) (w 0x303c3ab8193056a 0x2ea2001c75f0006 0x13e4452418f88b6 0x64e27a8b6a8323)))) (q (q (q (w 0x1f1a0cac65f1571 0x198c60242b589f6 0x1ad617a8bf486ff 0x28da374c66d0fa1) (w 0x5b453e47198c3a 0x1d4e27c884c8e6b 0x2b623aac5b913f1 0xb1c35a4757850e)) (q (w 0x1d762198ab28d6b 0x95a313c6610c4d 0x225c269475f833e 0x1024247848700c6) (w 0x1d8600180e5080e 0x2aea3b1c55f1171 0x1d9c0ab4765802a 0x22623b4c68b0ecf))) (q (q (w 0x93417e80c314a2 0xbb40f482d505a2 0xc0e582bb115a 0x7a411582d08edb) (w 0x1db60e582bb0eda 0xaec3b6801b05a9 0x27a42dd876d95f2 0x1f1e2af81cb03d6)) (q (w 0xce607280e10671 0x2d123e8c1a505a9 0x146439d484d8006 0x19bc28988669133) (w 0x2296229868a90cf 0x81c105825d11e5 0xba2479c1b506fe 0x16124fcc2fd05fe)))))) (q (q (q (q (q (w 0x93c1268a1791c6 0x28ee4008a7a946f 0x12f629984f70979 0xb5251ec64109a9) (w 0x2c07c4a7b8c86 0x17342b54a7d8022 0xefe32083bf1567 0x134a55cc4cd09e5)) (q (w 0xb0c1764abb909a 0x2d1646c84d2967b 0x39a2ffc2550bfd 0x2d76001869d0d66) (w 0x2cc25b5c2290355 0x3b40924b3181ea 0x9a41004ba98202 0x2fd6307859497a3))) (q (q (w 0x30160b5816f0e2d 0x24ee2cb85c31275 0x126c3ee829d0e45 0x125c3ef4c0f892a) (w 0x8c42ed4c178936 0x307e320856f0ad6 0x4c00780150e41 0x1c2aa4c218e5e)) (q (w 0x309628c868c800f 0x155a617c53309e5 0x188a619c4b10a2e 0x287a61ac24b04aa) (w 0x8b43aa4c37833e 0x1a0261cc61f0c46 0x1742784c3b865a 0x1442784c3d80b2)))) (q (q (q (w 0xfb449f4c3f809a 0x12cc253800e9883 0x1f0e00187c29887 0x2234ec0030d39) (w 0xc44b40098006 0xd76001835c912f 0x1a9a351c0030d45 0xc36746a78006)) (q (w 0x1b4600186d08d9f 0x1a82365c0030d95 0xc36346a18006 0x85e00182168d8f) (w 0x217252cc00314b1 0xc54d485d8006 0xa5600182949537 0x299a19ec0030679))) (q (q (w 0xc15f4a678006 0xe0018c0a857f 0x1b1635386c503a1 0x1b3a564c59b1591) (w 0xa1442e4c0b8d4e 0x125c3994c458da6 0xc2154c478fc2 0x312e34e86ac9893)) (q (w 0x31360d486a70d7d 0x1e8a627c4950c45 0x1fdc00a800f0026 0x1794256862e98a3) (w 0x31561ae842a98a7 0xe241c783691535 0x136416788ec98af 0x316e0c083a498b3))))) (q (q (q (q (w 0x317617686430b09 0x11444524c5f8396 0x1a2c337851e914b 0x67c16a4c618d0e) (w 0x26c64d8890298c7 0x55a327c6550c9d 0x48a632c2450486 0x20f2633c103187e)) (q (w 0x31a60818c3d187e 0xb4416980211899 0xa7404680b4989b 0xbcc5914c6b80e6) (w 0x86410f835e98db 0x222e27c888a843f 0x225a637c0c316b9 0x38c4844c71890e))) (q (q (w 0x115c226855298e7 0x31de122809e98eb 0x136263cc3bd18a9 0x14643a68c7b81c6) (w 0xf042e0868b18fb 0xac461b881098ff 0x9c40f780670e5e 0xe4c63f8815033e)) (q (w 0x24e463e8814986f 0x308426188110ab6 0x30dc3c182ab055a 0x10cc13883fd0782) (w 0x24e61cc843d0872 0x170c61bc5a314d5 0x67c3524c7d8b8a 0x165a63ecc7d0f06)))) (q (q (q (w 0x2740a74c7f83b6 0x49436f808101a2 0x1d344ab8b430256 0x10cc10e80d701c6) (w 0x24e43ee8c7d013b 0x24e61cb83990726 0x170c640c59b14d5 0x320e49c88010b8a)) (q (w 0x130c642c5330ab1 0x1642643c4390866 0x19c2e285c317be 0x321c2cc82ad0f06) (w 0x10e421982711842 0x320c3ee8399087a 0x165a49cc9391002 0x3ec0944c83838a))) (q (q (w 0x2cc643c2bb05d6 0xe5c49c8c8506ce 0x149c56140b38732 0x303c644c53f1273) (w 0x28ea607c2231022 0x19c3178599141e 0xac461084c1092e 0x17042e18783181e)) (q (w 0x10f4219843918a2 0x125c6444a0f8fba 0x314450782ab1842 0x1f7421e84330872) (w 0x31f46408800941f 0x170c0598a0f013a 0xe4c1cc83970b8a 0x2ce19a874c813b))))))))) (q (q (q (q (q (q (q (q (w 0x200204ec09d0fd5 0x7a40cb819f0aee 0x16442c781c50822 0x10462e285c10b86) (w 0x31f44b480d70241 0x106451d87eb0b2e 0x1e0c208859b082e 0x10f421c84330b86)) (q (w 0x170c1388c370b8a 0x2741cc83970b8a 0x16440e288ac8823 0x18942e588010b3a) (w 0x9c41b385c50b86 0x10e41558c210932 0x10443ee8433087a 0x2b0a20bc2ad1022))) (q (q (w 0x1a2c3f58a0f0a92 0xe4c2e08417102a 0x15c2208c411013a 0x19c0f744178b96) (w 0x283e1588c210a93 0x170c2cb84df1585 0x2b0e0f681c50b8a 0x3ec0f18af50241)) (q (w 0x18415d82eb115a 0xe5c1b382711586 0x10443c1809d0732 0x10462cc8590813b) (w 0x17142e181fb03e1 0x164402e858e83e3 0x2b0e2e285c303f7 0x19140cb891b05b9)))) (q (q (q (w 0x7dc3c182e903d2 0x303e3cd8271038a 0x2b0c60783f90b2d 0x1fac1b385c50b86) (w 0x198456788149587 0x10cc21e86631476 0xfb451dc7dd0872 0x197406786de981f)) (q (w 0x17142e389cd05c2 0x165c0fb81da819f 0x171411085c3181e 0x7dc5358a3a83ef) (w 0x1fac1cb85c50b86 0x2b0c067809d0f36 0x2743cd83970726 0xfe442c8596819f))) (q (q (w 0xae41b385c50b86 0x138c63f41f7819e 0xb74090812b03e2 0x171411085c301ea) (w 0x7dc36f83930052 0x2743cd80cf058e 0x1a4a04ec3970732 0x484067c12b09c2)) (q (w 0x170c2e3802901ea 0x1e0c50785b283e3 0x15ec0da8573032e 0x9c456788010cc6) (w 0x170421e84390866 0x2743ee83970b8a 0x171c330868683ef 0xf5c0fb44e38b82))))) (q (q (q (q (w 0x7c421984f90fd6 0x138c40a83970732 0x72c0f641f78726 0x184037878310b3) (w 0x2ea436f81030252 0xe5c13881f103ee 0x27440483930732 0x7de0e582e883e3)) (q (w 0x28ee1b38a0f8576 0x321a561c0fb1055 0xd9c51d878300de 0x2744048399072e) (w 0xfea607c1f10f36 0x40409484ef010a 0x10e42e386870c9a 0x2cc1694c378b82))) (q (q (w 0x3ec09280d701d6 0xaec61b881505d6 0xe4c1cc839706ce 0x1b7c0f8879b013a) (w 0x32c09540b3981e 0x283c3c143938252 0x27440483670166 0x2e0a059c1f10f36)) (q (w 0xe5c1cc895b01f6 0x7c43cd82bb0166 0xe5e51d88088167 0x12644adc16f0a8d) (w 0x28ec27b87f69477 0xe5e1cb87829477 0x1e6c04e8811055a 0x28ec6104c0f83e2)))) (q (q (q (w 0x13e41cb87dd0556 0x7c43cd80b3181e 0x27421e84390866 0x2ce32684f2813b) (w 0x21620f8c1750a8d 0x13e4276439780ce 0x28ee1dd84d88873 0x1b7a607cc5909a5)) (q (w 0x30de1c981290206 0x2742e185c70d29 0x31662e9885c813b 0x138a63ec5cb1665) (w 0x138e1108815128a 0x15ca63fc5cb0c41 0x1b7a603c575180e 0x2002640c0ed01ea))) (q (q (w 0x3ac1da4c878782 0x32260bd812301e2 0x1362645c5330aa5 0x14cc34d4c8d859e) (w 0x5c43fb85c30b8e 0x8bc119856c991f 0x8841bd8c8e9923 0x9c41b7838d0446)) (q (w 0x2fe204ec09d0f62 0x1b425fcc5c30b8e 0x81a647c319064a 0x108a649c0790366) (w 0x16c5ea4c958102 0xf941ae86ee992f 0x326e196885c9933 0x1d8a64ac4f91929)))))) (q (q (q (q (q (w 0x312c03547638782 0x327635e86ca9897 0x290c1744c9f834e 0x1745ca4a438396) (w 0x32862fd885c972b 0x2cc436f806d186d 0x1d3261bc1871752 0xc5c1c34ca3869a)) (q (w 0x329e26384d4994b 0x15aa654c05707f5 0xb42589c56f1626 0xb041744cab857a) (w 0x29be53786a6995b 0x2a6a657c6a10e05 0xf242b74cb18d4e 0x123c2a34cb38342))) (q (q (w 0x32de25c8552996b 0x32e636581c90d45 0x197c3464cbb85da 0x32fe1468386997b) (w 0x330633483210cfd 0x286a2eec4450bb9 0x15ea661c55f0782 0x3316400884b0cc6)) (q (w 0xcb4663c287070d 0x170432f857a9993 0xeec6624ccb8b8a 0x74436386c2998b) (w 0x1b0e1468ca483a3 0x494094806f1901 0x33360e282ee994b 0x1fda667c16d0711)))) (q (q (q (w 0x8a416847f797f2 0x334631d858497f3 0x2f2669c1770a8d 0x16840ee4cd58102) (w 0x22b266bc20b0402 0x161266cc38703c2 0x1fda66dc25104b2 0x33763d8836f17ae)) (q (w 0xe1c45681e105a1 0x328c1cf4cdf8576 0x1fdc04e816702ea 0x328e3fb854305e6) (w 0xd34670c91d0e99 0x328c3978187073e 0x338e17987f7013a 0x1fdc445816f0e5d))) (q (q (w 0x57465d4ce582ce 0x16dc06e837306ea 0x1e0c3f582bb0f8a 0x170c31a4cbb8f36) (w 0x339e242809d0b82 0x1f7439781871115 0x339c40884950936 0x338c3fb8cbb0a8a)) (q (w 0x165a65dc0d706ce 0x72c34d880909d2 0x171c07d896705da 0x1e0c2e282210b86) (w 0x6740cc8cba99cf 0xaec4328ce705a2 0x33741b38ce30f36 0x33144774cbb8f06))))) (q (q (q (q (w 0x13e44a287dd159e 0x1cbc0c38c37073e 0x88c11087eb1946 0xd9c04e85c50b82) (w 0x328e66e8cbb05ee 0x331603f8c110e5d 0x33940908ce98fba 0x33ae06b87f702ce)) (q (w 0x2e1a5bfc4f916fd 0x1f7424b872f030e 0x1fdc675854516fe 0x8025c3c0d705ee) (w 0xbb436f81c500f2 0x27407d81030202 0x21941688197170e 0x337465d82f70576))) (q (q (w 0x2ec25c3cca30f36 0x1ec0be86df0272 0x88c093812500e2 0x328e27c82f3087a) (w 0x3cc3a681750a85 0x13e461b872f1946 0x200261bc2f30fee 0x23741e088110b32)) (q (w 0x165c2c883dd0812 0x170c0e281cb1012 0x138a65dc7f70b8a 0x33ae174863f0d02) (w 0xfe40c38c810241 0x18403385970e5e 0x7140e58cbb1012 0x2e1c2e285c319d6)))) (q (q (q (w 0x337461b87dd05e6 0x175c3674ceb8fd6 0x260c353867f1002 0x71c0e484e30032) (w 0x1b7c15c82c10586 0xbac5cd82ef1902 0x33ac07d81030202 0xbcc5c387c50b6e)) (q (w 0x212a675c78319ba 0x35c08c820116ae 0x88604e82230442 0x88e3fb81670a85) (w 0x125c35a8c870819 0x1fc037872f0dbe 0x212e3fb806100f2 0x150c4cc81750e5d))) (q (q (w 0x3204110874d0142 0x212c09080f501e6 0x87461b87dd194a 0x88c179809d0866) (w 0x33a050c7f70fd6 0x40464086df00f2 0x33ac11180a10206 0x33742e185c705e6)) (q (w 0x1f7446e8810819f 0x20041ee83ed0b32 0x67c0f185970b22 0x283c16881c51012) (w 0x17142e182bb115a 0x1e6c3c18b870fee 0x33a4100421d819e 0x35c0e2819716fe))))))) (q (q (q (q (q (q (w 0xaec43288ad05a2 0x1e6c5c387f7013a 0x337410e82f7019e 0x33c3cd8b871586) (w 0x72c4fb8808819f 0x8762e285c3038a 0x1fdc0b885430fed 0x1cbe1e089d88443)) (q (w 0x22e2408c36f141d 0x212e0cf83c114f6 0xf0445c864109a5 0x88611087b09173) (w 0x3ec3d8c36f1055 0x1fdc0798ce09333 0x18465d81ea93ef 0x65c3c182230242))) (q (q (w 0x33c18b82f305ba 0x8844fb8ca30fba 0x28411049f78fd6 0x87417740a193ee) (w 0xd9c2718acf0fba 0x20043c18ce30fd6 0x1b7c16e81bd0366 0x3ec08181011902)) (q (w 0x33c18b82f30142 0x27451340a18442 0x88411180cf062e 0xcd465e881489c7) (w 0x10cc2e3874d0a3e 0x1fdc29d85c1087a 0x138c456443d862e 0x876050879b043a)))) (q (q (q (w 0x14fc26a83bd18e1 0xf5c6658815181e 0x16dc219821d0fba 0xf40ce81970f8a) (w 0x10f407880eb0dbe 0x35c16a819f1002 0x2843cd87f70576 0x33942a1421d819e)) (q (w 0x14fa10ec7f7043a 0x95c1ee8761080a 0x32ec40481e30b2e 0x138c4568a0f038a) (w 0x16dc2e1821d0fba 0x1e6c3fb87c50b8a 0x1db40f5421d8142 0x1faa16ac19f0abe))) (q (q (w 0x339a10ec783043a 0xaec07d82eb06ce 0x876050879b043a 0x802219c4f917ed) (w 0x35c12b8197198a 0x48221ec7f7013a 0x10cc3ee843d198a 0xe7c1b388ad038a)) (q (w 0x1fdc17b809d0446 0x2843cd80cf062e 0xe7a21ec221043a 0x27417583670446) (w 0x87417b80cf062e 0x10f415d80fb0442 0x20fa04ec0a10f36 0x33e46480a18782))))) (q (q (q (q (w 0x27210ec1791715 0x13e44f9409d9272 0x88e07286a28443 0x10f623584630c45) (w 0x134a271c02503dd 0x146453245b7878e 0x170e1a78c088b83 0x171628885171411)) (q (w 0x203a2e3c6690cfd 0x2dac0f646df8c3e 0x1004426474d83d6 0x85c36d4761803e) (w 0xd5441a42178676 0x167c25b841a8db7 0x1e0e03887148edb 0xbcc079834d1371))) (q (q (w 0x177c2d286388f37 0x171e18e85c68f8b 0x1e6a3eec28d13e1 0x6c53c479b82fa) (w 0x6c01081ee8fd7 0x20062cf8a7e8fef 0x202623084690c3d 0x267a40ac2750d95)) (q (w 0x1b2a41fc5990c02 0x205249cc28304ee 0x14643a048158502 0x22643d449b98faa) (w 0x27ce1908caa9133 0xc1e0ae8159060d 0x96a4fbc27f13fd 0x67412b425384a6)))) (q (q (q (w 0xc14323425b81ca 0x18fc33e430585d2 0x27fe17982dc8c8f 0x2ff2513c03f03d5) (w 0x29e62bd8a658062 0x29ee0cc833105ad 0x10425b5c6010d29 0x1622208c5610c02)) (q (w 0x19442b94b878396 0x2ff62cc857297ef 0x1e543cb84110f39 0x303e20888169813) (w 0x2ff261bc28d0c49 0x2744104bfd8ac2 0x89604e82249043 0x23aa1a4c09d0691))) (q (q (w 0x27444d48eb813a 0x23a604e88e89137 0x24d24a3c09d128d 0x2744ce4935813a) (w 0x227604e889c933b 0x3a499c09d1265 0x2744e7400f813a 0x24de04e8936939f)) (q (w 0xa72434c09d10d1 0x274009429d813a 0x5604e80148027 0x284a4cac09d1329) (w 0x2745514a13813a 0x250e04e89429547 0x2b02313c09d0c4d 0x2744964ac1813a)))))) (q (q (q (q (q (w 0xd6604e8358925b 0x2a42594c09d1651 0x2743a94a91813a 0x21c604e88708ea7) (w 0x2142606c09d1819 0x2744794851813a 0x310e04e8c4291e7 0x31aa3b2c09d0ec9)) (q (w 0x2744d84c6b813a 0xc161608304813b 0x6aa4d8ca291025 0x19a45164c718462) (w 0x65c13881e8945b 0x5f40c587449903 0x328e007878c990f 0x1b3a652c6630d1d))) (q (q (w 0x30e46074cab86da 0x7140e585ff101a 0x204c378870f100a 0x27444a586828bff) (w 0xfc0f6470f8b96 0x1b5e35086d69297 0x20da607c0150e29 0x4c3ba483786b6)) (q (w 0x23a261cc00f002a 0x118c2034cbb8c12 0x32ec1d0446788ce 0x32f61a588209977) (w 0xe8a662c3a70752 0xa844748ccb9042 0x2082662ccc5052e 0x33761d383a906a2)))) (q (q (q (w 0x328a670c6690dad 0x338e00a8ca38026 0xe8c1d482a11041 0x339e0718c8699cb) (w 0x33a600780150dfd 0x33ae4108851074d 0xd0e67283530686 0xb144dd4ced8316)) (q (w 0x33c6045803a99df 0xb42679c3290d05 0x16745db4cf58c7e 0x3c0098c0e976f) (w 0x31341148386981f 0xc943674cf785a2 0xcbc39b4cf98632 0x249e0bf892699f7))) (q (q (w 0x15ba67eccf50d01 0x17dc34c4cff8abe 0x340e59b871c9a03 0x5fc0c489bd0e2d) (w 0xd446754d0582ce 0x135a1a0cce50682 0x3c43d14ceb8786 0xa941124d0781d6)) (q (w 0xbdc1a14d098536 0x343635c81a89a17 0x343e0c5817f0e75 0x1c6c3bb84fb196d) (w 0x344623c8692996f 0x1082689c5131411 0x17dc4194d158b56 0x18e4131889c9a2f))))) (q (q (q (q (w 0x17942568c530d0e 0x182431a4c538cc2 0x346e33385009a33 0x21aa68ec24b05d1) (w 0x68c168486b84e2 0x12645aa4d1f864a 0x348622383ca96ab 0x348e0bf81890e2d)) (q (w 0x188a674c01319d1 0x9ec1c64d258bf6 0x21441054d2786da 0x34a60da8c230b52) (w 0x34ae0e9806f0401 0x2fe263cc3c318f1 0x2b041d24bf98456 0x249e07989269a5b))) (q (q (w 0x15dc697c18f0075 0x34ce1e7841c9a63 0x149c4c64d358956 0x34de2ae8592931b) (w 0x30b2302c6050b21 0x32ec34c4d3982f2 0xeec4774cbb855a 0x25761ad895c9a77)) (q (w 0x8922f6c5ed0449 0x22741bf897311fa 0x16a4103820b04ba 0xe7a1bfc1b5010a) (w 0x239c49048fd8302 0x1e4037871491cf 0x3cc47582dc9a7b 0xd1c1a789ba9a7f)))) (q (q (q (w 0xdc60d4d4185ba 0x161260dc5790aea 0x35162fd8d43839a 0x1c7262cc5d118b1) (w 0x145c00a4d478312 0xd543c44d498a22 0xe4c3c64d4b8e72 0x11943104d4d92ae)) (q (w 0x9b41a44d4f8c4a 0x2c262428b089aa3 0x15da6a9c60d1129 0x328a6aac5e1079a) (w 0x338a651c5111a92 0x15da6abc50f0a2a 0x35662d481b707a2 0x7726adc02513bd))) (q (q (w 0x82c1038d5d84ba 0x358613886229abf 0x82a6b1c47b0839 0x17626b2c2ab0b3a) (w 0x12c42ad4caf995e 0x5f44a383a89acf 0x35ae0b383a89ad3 0x302a1a0c17d0681)) (q (w 0x32740d44d6d839e 0x1aee35d86ae9adf 0x2cca6b8c485080d 0xda46554b338522) (w 0xf345fb86849957 0x85a5fbc65f0bd6 0x185c4194d73845e 0x344e28d8d129aeb)))))))) (q (q (q (q (q (q (q (w 0x25ea6bbc27103dd 0x67c2b64d79892e 0x2e044104d7b8abe 0x26526bfc6971afb) (w 0x11f44f04d818c56 0x31e26c1c66d0d2a 0x29ec3e14c79875a 0xe8c11c88208f87)) (q (w 0xd540be88871092 0x29ee11d81be910f 0x164a6c2c48b0a7d 0x17dc3184d8780b2) (w 0x1d9425086389b13 0x15cc3378ac1079a 0x197c5c947658aea 0x65432887649727))) (q (q (w 0x1d962ef865f12d6 0x2eda6c5c60f1205 0x184a5dbc3d1036e 0xaec4894d8d84c6) (w 0xd4c4108d8a9227 0x16943b24d8b933a 0x1f1625b87c48ecb 0x5400780130e19)) (q (w 0x16f45ce87989b1f 0x6545604b9d8b7e 0x229e1e688a69b23 0xdfe3b8883106fd) (w 0x14326c9c5e70449 0x365632686490266 0x301e60382350ae9 0x240a5a5c5991695)))) (q (q (q (w 0x1a9c67c4d978c26 0x17b633885ec9b33 0x366e2f5851b0d09 0x1a2a3e6c44d0f99) (w 0x17b61a486890bda 0xd7a6cbcd831b2d 0x1f34342435f8612 0x367613d8cf88f9b)) (q (w 0x1172650c5f91941 0xf3428d84af0126 0x6641684d9f8bd6 0x23ee07888fa9b43) (w 0x7b26d1c50b0275 0x116c63b4da580c6 0x310627a8c4098ef 0x355255cc5371571))) (q (q (w 0x13e46344d558b4a 0x324e17a8c9298d3 0x366a493c2f5124d 0xec444b4d9b8cbe) (w 0x299e1168a66912f 0x21325aecaf916b9 0x2be4625484d875a 0x31be57c8c6e9897)) (q (w 0x34a21d7c3af0ec1 0xbc4662476185e2 0xd0617b8340998b 0x22822f6c65f0bd9) (w 0xbc465d43ad875a 0x31662dc8c589143 0x28da650c5bb1941 0x67c3e34a37839a))))) (q (q (q (q (w 0x2aee44b8aba8f8f 0x21822ffc7cf0bfd 0xeba430c66106b6 0x61c63543af8086) (w 0x31ce19a8c7298d7 0x364a65dc3c109ad 0xd24344868b0ce2 0x128430586369a53)) (q (w 0x1a1c10a83a88c17 0x18de2288684842b 0x21026d3c6510d19 0x127c00748418b4a) (w 0x280c4244da98956 0x36ae2fb89e89407 0x1a626d6c1cb1015 0x18c428f825f0a06))) (q (q (w 0x2c942ef85a518a6 0x25ac44e8609179e 0x1cc0914c538cda 0x36c62fb8b869b5f) (w 0x36ce3a080e30f1d 0x273a6dac0e30e91 0x1b424e7c18b05e6 0xf5a6dbc28704f6)) (q (w 0x18ba6dcc40f0892 0x25ac25b889d0c12 0x314e2ef866d18a6 0xe3c13888cb0c71) (w 0x5400783b89b77 0xc646264dbd8026 0xf2c5504dbf841e 0x370e2978ad29b83)))) (q (q (q (w 0x1a126e2c0850fbd 0x362c41a4dc78cde 0x1e743db88029b93 0xe246ce838c8f6f) (w 0x97e12f82249b3b 0xcae18d832b0d9d 0x372e18f83310d9d 0x2fa618b838517d1)) (q (w 0x2d8a6e6c2bd05a5 0x220c00a4b638306 0xcc01680b69b9f 0x1a7435980e89ba3) (w 0xa4438d4dd395f2 0x120402f4dd5851a 0x21921fbc3f70b2e 0x11cc0094dd7864e))) (q (q (w 0x37c3534dd98892 0x27126e5cdcb01b2 0xc5c4e24ddb8576 0x377e06f87d09bbb) (w 0x378615d81cb05d9 0x378e39584970fb1 0x2761a988210139 0xdea6f2c49b0e51)) (q (w 0x27126f3c2190436 0x254e15d8d7b12a6 0x15ba6bdc52f16cd 0x108a6f4c1a1078a) (w 0x127c2a84deb8942 0x37be05c871a9bdb 0x1da26a9c5351aa5 0xbdc6764df181ae)))))) (q (q (q (q (q (w 0xb560e582d499db 0xe3262bc32b18ad 0x315e62b836d04e6 0x37ce52b81e1130d) (w 0x10722e1c5c31a95 0x1046254d4b8102 0xe241438caa9beb 0xf144e94df7871e)) (q (w 0x1f7440743c580ca 0x15dc2b085b28fbb 0x17240cb8df98af6 0x25ec31281ef0776) (w 0x25ee1fe828f00ce 0x37ee25784a319d1 0x1bc46fb8d270655 0x37f6138838e8657))) (q (q (w 0x1b7e2dc85bb0dbd 0x37da6ffc0d910c9 0xcaa6fbc6f119f2 0xc9c1c44e0193aa) (w 0x25ac18b8dba9c07 0x15ca6ddc66d0bbe 0x154a702c44d0892 0xc40df4e078312)) (q (w 0x1284256800e837f 0x14d629a8dc29c13 0x2b7a6dfc2bd1b7d 0x30c6e94dc38cb2) (w 0x30dc2b481ee9c17 0x383624a828d13a6 0x1472707c3c115a1 0x13d42754e118a12)))) (q (q (q (w 0x125436f4e138a66 0x2c5c3d746df901e 0x16ec2c24e158f32 0xf045434e178b7a) (w 0x180e301899e950f 0xeca4cfc64d09d5 0x16ec2c14e1995c2 0x224c26a45bd8b7a)) (q (w 0xe8418a8ac09127 0x32e60e38cb89c37 0x151270ec4470bb1 0x1740ed4e1f82f2) (w 0x4d2710c5910b1e 0x388e068830b028e 0x91411f88270075 0x103c20a83b50436))) (q (q (w 0x197c275805b0be2 0x34471186890d16 0x10c42668bb909da 0x15542a884b70cde) (w 0x16c1fd440f8a1e 0x13345b38c96882b 0x15442aa81890986 0x10c4287866f086e)) (q (w 0xc9c4ef440f881e 0x193460645f181c6 0x325e1a9868a904f 0xfa42754e238bce) (w 0x24c41a981be9c4b 0xf342f5845d0d16 0x14c46f641bf8956 0x37b61e08a609263))))) (q (q (q (q (w 0x389629884f51c49 0x25be1ee85f712dd 0x2c7a0dfc515037d 0x1db2713c4f50a62) (w 0x2b4c61c83b31522 0x13d40098015001e 0x3e4043812a9c53 0x13ac32b85969c57)) (q (w 0x38be32b84ea9c5b 0x14c42ac84731129 0x40c0808e2b001e 0x145427b818b164e) (w 0xfea593c50f0a32 0x184a715c46f0026 0xe44239864d151e 0x2254275882106f2))) (q (q (w 0x62c2ac8e2b13c2 0x2c9c287851509ee 0xedc4b143918a66 0x540078963876a) (w 0x143c28a84f70026 0x2ebc1c88d53164f 0x2eba1c8c4f70316 0x13aa5d7c4f70316)) (q (w 0x54718c3b5076e 0x129c2a58c430026 0x152e287851509ee 0x321627b818b1909) (w 0x32145d7854b0721 0x152e2988b848723 0xe444e782f31269 0x14b420743918316)))) (q (q (q (w 0xe466768390939f 0x384a5c2c2970401 0x5400983b71522 0xe444a88e27001e) (w 0xe460c584f7139e 0x2546339866d0a39 0x2ebe30683f30b1d 0x33b62e985cb1899)) (q (w 0x38ce5ac8a4f0d95 0x203a23fc47f0155 0x2043c74e3593e2 0x1742084e378e3a) (w 0xccc6d04e39907e 0x9e413d86d29b43 0x23bc5278c9a84f3 0x38ee32d84ea9937))) (q (q (w 0x33863418ce10cf9 0x316271ec49912f5 0xe8a71fc6690cce 0x390e0c28e41928e) (w 0x1c9a722caf710b9 0x338a723c6230932 0x2a7c724c5390a6e 0x106c5ca8e189c97)) (q (w 0x2e561f6819109f2 0x1b1a70cc6ed0d95 0xf9444b86eb060a 0x295c11681e89c9b) (w 0xb043634e4f8336 0x17f4528870b05da 0x31c64c46c79c9a 0x216417782e90086))))))) (q (q (q (q (q (q (w 0x32660e58a3719b6 0x1562726c329070d 0x14cc44a4e5189ee 0x39561468c7e9ca7) (w 0x395e58383df080d 0x13c23e1c0e30f85 0x19b44b54e598a72 0x2e9e28b8ba69cb7)) (q (w 0xa4a72ec51b1069 0x88417c42938daa 0x3741114221824a 0x73c1f185888447) (w 0x397e26584d48dab 0x398629f81610a8d 0x1352731c46f07f5 0x14ac29f4e6591da))) (q (q (w 0x39a62998e509ccf 0x39ae1de85d1103d 0x160a1f2ca9707c9 0x29ca54bc58515f6) (w 0x13aa539c5cb0782 0x14cc1db83b509ee 0x2bec0b88c5095f7 0x39b621784350876)) (q (w 0x27ac2958aad10b9 0x149c27980fb13aa 0xed41d586f9165e 0xe3413d8287076e) (w 0x10d457d8c511cda 0x832556c43b085e 0x13e4275841d0a4e 0xecc5568d8f0106)))) (q (q (q (w 0x2f8c39083b7076a 0x39b41c6828d0dfe 0x10bc21a8afb18a2 0x2862556c36f0876) (w 0x1bb454b4be38da2 0x13e46a54e6d8dea 0x125424d8d8f0e42 0xed41d9843b090a)) (q (w 0x14fa737c42f086a 0x14cc6288e6f0a4e 0x39c621d842f086a 0x6d433a893b0b65) (w 0x23dc171889b0cba 0x7143c68663126a 0xbac17782b90576 0x424089810f1cc2))) (q (q (w 0xee430a8e6f09f2 0x10d45568a090766 0x3ec275842f0876 0xedc1da8e7109e6) (w 0x23dc27b8c5091ef 0x13ac217843b086a 0x23de1db83b51ce2 0x2b9c1a185b515bd)) (q (w 0x1c343888e0f0e2a 0x1c0427c8113021e 0x28241dc861511ee 0x10bc21d8435155a) (w 0xed473884eb09e6 0x68c67a4343876e 0x338247bc9230666 0x1894525824f070a))))) (q (q (q (q (w 0x107a33dc67b0c3e 0x1d6444d4923895e 0x18f446447598836 0x3940d4489b8cfa) (w 0xc6415e82d105a6 0x157c66d8a52857b 0x24a60bc8928926b 0x180a050c0a109a5)) (q (w 0x11d405a460387e6 0x6060c08a53817e 0x393266dc28d03d1 0x11f42784e4d851a) (w 0x361c56f447d88f2 0x24f61f9893c9b0f 0x18d2737c2f516fd 0x8b41c744498892))) (q (q (w 0x3440a74e718466 0x142409d40cb8196 0x4ee1908cb881a3 0x3386670813f0d05) (w 0xcde19b85d30d05 0x12725e4c2bb1791 0x12762a3854308c6 0x5460a8836102ad)) (q (w 0x30b201ac0351491 0x5cc1c7436182ea 0x14b45f04a49865e 0x1db61f6876c9ce7) (w 0x151a5c5c16d1715 0x4042774e759526 0x2a441f4800e9cef 0x11c42258ce29523)))) (q (q (q (w 0x129c67144718a06 0x145c5b445038966 0x3c40914b698862 0x39ee13780ac9cf3) (w 0x39f608181010f19 0x1ec2518d631249 0x275452d8e6c9ac7 0x274c03183e69cdb)) (q (w 0x338a73fc49511e2 0x140a740c4a50962 0x140e2aa855b0a5a 0x14442a5851719c5) (w 0x1552281c1830a06 0x152e4aa8c331946 0x130a651c3dd1065 0x24c46714e838896))) (q (q (w 0x181c02580ac9263 0x90431a80bb017e 0xe9c41083790486 0x12e15881870752) (w 0xe8205dcc3f076d 0x32e26c6c6951b1a 0x5f466e4e858582 0x3a1e1ee8b8699bb)) (q (w 0x18926c4c5c91b11 0x2e0c1d24e898506 0x2ca45588e4a9707 0x300465187949563) (w 0x24bc31c85f70bc2 0x12b40ef8ab10f2e 0x1e4c43b8e689803 0x32643634e4b86fa)))))) (q (q (q (q (q (w 0x27a42c38aaf1cd3 0x1e542af8e4f1966 0x1e2c2208c010b4a 0x13e41fe86150f32) (w 0x77c55887970396 0x17dc1ee8aaa9803 0x2aae0e589e91326 0x338c2fb8e871621)) (q (w 0x16942f186f70c62 0x2ac43cb8aab0f2a 0x2aae7248aa303be 0x392455582a91545) (w 0x261c6aa87949557 0x26540f485f7032e 0x72c5558c0104e2 0x77c27c8ab10f2e))) (q (q (w 0x1e5c1cb871c9557 0x2ac61388b290562 0x18d45d286091569 0x24c047845b1cfa) (w 0x61c25a80bf017a 0x10b403080670e3a 0xb041b982e8811f 0xf041e1874c956b)) (q (w 0x1b2c14a86bd1af2 0x7ac51b8229156a 0xdf43cc81cb10b2 0x18d42e488ae956b) (w 0x1e5446a840d090a 0x1e5c300892f0b32 0x2ac40478615156a 0x12c4725408f8f1e)))) (q (q (q (w 0x256c38e4ab58f26 0x13fa600c485096a 0x1a7418185010186 0x28dc11486a10d92) (w 0x1d3442c81eb0d72 0x1e643c583c30802 0x1a8a181c3df0396 0x135c37a87eb0186)) (q (w 0xf7c17483031542 0x1b54321863b0c82 0x72c2c28c5d0b12 0x18d42fb86010f2e) (w 0x1e643c587950bc2 0x18042d843038882 0x116c31a85018c72 0x61c025811f017e))) (q (q (w 0x15941e08d790e3a 0x2ad40478c010606 0x2aac3c78ab103be 0x27a46c48dec8097) (w 0x1e3c0ef87970b62 0x261444d408f8aca 0x19cc3cf8ce30952 0x23c3008b67112a)) (q (w 0x1e3c1e08d790e3a 0x18042cc86308607 0x38ac58782ee8953 0x15f431a83670ce6) (w 0x2ae23a6c6990d26 0x162467180fb07ba 0x1d342fb860718ba 0x178c25487970396))))) (q (q (q (q (w 0x19cc74044a99c92 0xc0c5b387931c96 0x2a8c2548795011e 0x1e3c558804b1c92) (w 0x30142a1404b9556 0xc0e2568b2c811f 0x12a614f899d1b21 0x2ff2164c2c901a9)) (q (w 0x3924276474d8bc2 0x2c445e283fa9137 0x2aae2408e7a930b 0x1e22558c52b0855) (w 0x11c444a4ab582e2 0x5ac2a34b0f88e6 0x300639c8485165b 0x1e4c2258ce30a26))) (q (q (w 0x338a587cb0f1aae 0x13aa6c4c49f1882 0xfb428e850509f2 0x2c3c22584711b12) (w 0x39ee21b851c9b23 0xd46b24e87897e 0xbb201ac07305ee 0x359632284cb1972)) (q (w 0x1a9c65c8a2f0d9d 0x18c6b284d501b6 0x102c3ca80350ede 0x1e24191833711e2) (w 0x39f41ee80191386 0x1ce45f084eb01f6 0x130c28885050f22 0x12143cc878b19c6)))) (q (q (q (w 0x1e7c3ce844b08e2 0x15346c8878f161e 0x15842cb40358a9e 0x18940e285690f2a) (w 0x19c0f681ef12be 0x14163ce876f051e 0x19a413e82891c89 0x2484312863b0cce)) (q (w 0x16742c7427d8b96 0x1e2c13e87950ac2 0x11cc22f84850f32 0x1414253871d08de) (w 0x11cc23784a70e3a 0x1e7c3ce8485006a 0x3a1c6c8878f161e 0xd66c88b0f0896))) (q (q (w 0x3a0413ec50716cd 0x151a144c03508e2 0x9f428e445f82e2 0xd4587844b0512) (w 0x26fc40d403588e2 0x1c744ad879284fb 0xa2624284bb096e 0xa24283846f1731)) (q (w 0xd4238844b1522 0x127c5888ce28513 0x141627c82890896 0x1c7458884a319c5) (w 0x14143c9854702de 0x112c24284f90512 0x3374025885a8513 0x2ad4158837d0f22)))))))))) (q (q (q (q (q (q (w 0x141624285471802 0x14ec2828e7b0981 0x13061448b0f0896 0x2c42282ca7d18cd) (w 0x141628289bf9cc6 0x15342a58e810512 0x13043c9854f08e2 0x144428244c1806a)) (q (w 0x153c01a828908e2 0x152e2be88228a0b 0x14146718e2b08e6 0xd4144844b08e2) (w 0xa24260844b1d0e 0x15347434035961e 0x112c14484c1006a 0x11bc2a54035961e))) (q (q (w 0x16ac5f7428988e6 0x13065288b0488e3 0x36ea282c99d0ec9 0x20bc6ab454f82f2) (w 0x153c3c94765964a 0x1c7433887890eca 0xabc68482ad1cfa 0x153e2d285df1ab2)) (q (w 0x13bc338c3dd1401 0x5c46dd476589f2 0x1d9473e82b50f26 0x15843cb876f0b4a) (w 0x153c60386570aba 0x1e242d285df0cbe 0x16946dd44a98952 0x153e25487c50f26)))) (q (q (q (w 0x12a43e281710f25 0x1f1601183ac8ecb 0x371a2a7c7650a9d 0x18e43058ce3006a) (w 0x153c3c485050606 0x197c2ef85a50952 0x273c5fb89308953 0x35f46c1450589ea)) (q (w 0x182e67187890a9f 0x150c2938dc915cd 0x1e2425485c302d6 0x10dc32f88350cbe) (w 0x14143c98bf70c16 0x134c3e284d48a0b 0x1d9648e87388c17 0x149c72489318a36))) (q (q (w 0x1e243368d7f133b 0xe443c945058a0a 0x14163c48505145f 0x6fc4e7854f19c5) (w 0x14142d4878909ea 0x39246cd8764837f 0x14163368d7f0a4e 0x6fe0df87930f12)) (q (w 0x275473686410c15 0x370c5db83428c17 0x2ae432e805901a6 0x18344538ce3099a) (w 0x2b242b0859b0b26 0x12a43ce865f07da 0xfa45cc40d38cda 0xe3430d85468ecb))))) (q (q (q (q (w 0xd9c462869a914f 0x19b42a3861b071a 0x6fc2fb8e530f26 0x1e4c0b884a90f3a) (w 0x186e0df85f71ca6 0x5dc2a3848b0c15 0x1e2c27e85130e72 0x186c2b283fd0f32)) (q (w 0x12a43ce81bf0f22 0x182a528c0d30f2e 0x5dc2a3848b13d6 0x29446718d9f0e72) (w 0x15941fe87990f16 0x28ac38e87910c36 0x1e5c254879d037e 0x182e27c8a0501a6))) (q (q (w 0x904293835f0d35 0x1ce422e81770a86 0xf346cf84af0d1a 0x19b41be865f0bd6) (w 0x190c1754241837e 0x3ec1b383dd0b06 0x392444d869b09d6 0x186c27c860b0482)) (q (w 0x6fc3368a2b0e3a 0x34c3cb84a90f3a 0x1dbc0b888c28483 0x128c64a83670b52) (w 0x39246718a910d36 0x6fc3368a2b0e3a 0x90426684a90f3a 0x8c06d8df49137)))) (q (q (q (w 0x134c14681ef03d2 0x1ce43b7819709aa 0xf346cf88430af6 0x131c32b889b0bd6) (w 0x1c743c883fd0482 0x1e740df865f1456 0x38dc05c42418952 0x10b422c861304c6)) (q (w 0x34c60a871d07fa 0x2ea421c0350952 0x3924548841d00ee 0x133c26983bb1086) (w 0xd4528860b098e 0x28ac38e879109f2 0x904254879d037e 0x28ac1fe8e3680ef))) (q (q (w 0x2ee254879d037e 0x122c0b38e710ea9 0x2f1c05e86210922 0x13f43b78263051a) (w 0xfa454885a90c26 0x15943c5841d084a 0x28ac38e861b09f2 0x90460a879d037e)) (q (w 0x19e405d84a901a6 0x2ec242845e8177 0x6fc3c884d30776 0x13ac1ee85828177) (w 0x2ec2c1c4c70c82 0x1e5c30d84f91c92 0x87c34640bb81a6 0x10b42f58d9f0c26)))))) (q (q (w 0x1c7412080770176 0x19b41be865f1456 0x34c254879d037e 0x59c4de8d4680ef) (w 0xc441b38ae51c4e 0x6fc03b87931ca6 0x1de06984a90f3a 0x1c7205dc0710839)) (w 0x5b43c987390a06 0x69c17102d2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1139543210634780829),(3,1013430876934627488),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(19,66498889919009148548333701),(20,846777897163235461),(26,121510062096436),(37,8892199937217837563945),(42,13825794191),(45,122060287918215),(59,1139536613296472116),(71,85771571437662),(78,139104395731133),(80,454910296508104740),(89,134705074192534),(93,7969930299079227113607),(101,6936696433976968110220),(103,55531042054180),(104,121508518387858),(105,972876479921029153),(157,20771337532983820851159295846537904132),(168,5111711971772587458231506138464396),(192,62569032400989367489888392),(199,138554573168781),(200,15503794323),(201,1013430876330598560),(202,1139543212245352635),(211,10773132750418941878276),(212,10773348923201055662084),(213,10773348927599370608644),(232,262474118076930293647676858374),(248,53331682893841),(251,56629009989673),(253,1071984270166999175),(262,114905475432480),(266,42041906573286160531265475046471565472),(267,307041168638452088749129302044),(270,436884902143926289),(272,65289410715097701914165396),(273,14647097636781151133702),(274,12483674284),(297,4058562946884010631206),(299,3557064724),(301,46732801286149),(303,105015844151468),(316,17614096561584327188257083269163917359),(318,810733703222796317),(324,122060287910095),(329,119687788433222472697184272),(330,277330607695589446404865884176),(334,106115355779217),(346,1085493419378811013),(350,722987209224391705216009207848),(351,2150098844208105591415719610859524),(356,7748474768760792842387),(362,477438192128532521),(366,846777897163456660),(371,9002961468658854166676),(384,53881573187643),(385,8892375604549394178224),(386,53881573171238),(387,4501275802401721557015),(392,16980385982),(393,14899699867),(401,8389091357),(405,2292174755704676234238833056808989),(411,68727060406301),(412,782403796863485137507091390469),(414,307041168527758110209454997532),(416,12953395357),(417,80273342496881),(420,139100905914525),(428,1139543209829458101),(430,1842008532686258180),(431,7084410015749225414812),(432,53331213131793),(434,1135011022027219100),(447,76473007604740144639770664),(456,16980385985),(457,972878685320405128),(459,463910897015136273),(469,80273342496835),(470,262473514794756239832910438404),(471,3689691127350883926025),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(479,508962288800735305),(482,4169419077551936315397),(485,11953940561512800755716),(490,125358017413317),(491,112163609419908),(492,125357748953220),(493,125358017388676),(498,262470492037476336092599304198),(499,1468229558850871302),(501,1044962122311262409),(507,69823804943402543954854023),(509,1035941177416278150),(519,1139534415682822360),(520,132506655170726),(522,69521425955102886645530823),(523,563012082606833700),(533,15053020595190753755202),(535,112709740839044),(537,905324691513933974),(538,113809252466820),(540,122059885191318),(541,120406322233476),(542,62128782958640),(543,626473226745220430661223415980),(548,8892402629995449065648),(559,6510215233),(563,52232104517700),(568,8892303535410215682217),(571,118761350357142),(574,131406136729750),(575,122607224619151),(590,101553901355192311743774736),(606,16175079569),(608,56631425908743),(625,310774765319159813),(639,52232909922324),(640,596759340961165404463147909288),(642,9335083931726653431860),(656,138553499295900),(658,756684461185761320),(666,1080987620593991792),(676,328789163828871185),(677,1071978771602071750),(679,139103590539457),(689,15436906723),(699,1062977070777794724),(702,15973728467),(705,999917871914868819),(709,1076488417469587590),(710,9224412490427845296295),(731,55531042127949),(734,7181492294),(736,9335065910730000933012),(737,1139514613868953628),(738,8302030241949530955840),(739,68726725025851),(748,13429734148748914294828),(749,13429788193594314162220),(750,13429788191944442781740),(758,1139536614571491485),(760,382843356084346909),(761,1135039063399170220),(762,1135037413527748780),(766,1648379043718479918),(767,5111474259476429985772735637561383),(769,1085495069049135311),(770,8892375605650314879142),(787,1139543209829400757),(795,9335178535360133701829),(803,8389492787),(807,139104060407987),(824,109408319979561),(827,9003029041896664555698),(829,2535605767862188480719440989921308),(837,139104060407996),(839,1098984424098644125),(846,1751936540138848260),(847,16845750444),(848,1751958533056086060),(849,1787965337157812228),(850,46732801245204),(851,1823994134176776196),(852,7748447747163028619411),(853,59380406575172),(856,15089760920264280948740),(858,125906229469331),(859,685850821877394178768682688578),(861,2400521),(862,3252517),(864,3350821),(865,851242456342577193),(866,252559716987521837668862312452),(867,83818490240791988222528740582297692281824029912121348),(868,14352044320389790793794),(869,1783483730447679532),(870,14499618272979467206722),(871,1819512527466643500),(872,1842030525603495980),(873,2271892346101135253292025345753104),(874,60480052338695),(875,262462633392378466706752110620),(876,1062977070777794597),(877,1139544860908855453),(878,3350845),(879,131948576776265),(881,3252549),(882,3318085),(884,9261130317297867784340),(886,3252551),(888,14942340130748496445506),(889,3318097),(890,14610298737421724516418),(891,1085495067438293168),(892,80273342496875),(893,594245072100710509292062048272),(894,18611342116591660544963595480997298192),(895,756685010740740136),(896,1026900988382969956),(902,900800198816596040),(903,6789217052029919043685),(904,80273342496852),(905,864771401797632064),(906,1134987379439861884),(908,37480722203630075017445425),(912,657604719426961424),(919,6936804533558808584265),(922,4362461201),(927,309519165997544756919897989124),(934,9003096602489420095684),(937,125909182521479),(939,563012080190726176),(940,41875631369449486008200264007363903684),(941,1080944183911415920),(942,1085494517548261569),(943,55528894308372),(944,8449514115399096279176),(945,3800484189480675614761),(946,9224453027224081735879),(947,594282856124500891624589729940),(948,626470203840285489743847989396),(949,9335137996365679403184),(950,8892371098751481749700),(954,1035908187637710950),(961,9298064316948259307644),(966,810728206269186100),(973,8412706195644597207197),(977,1008886589873487968),(984,4362510358),(987,72543961702884874863845396),(989,486444289657053225),(991,454900949786730537),(992,1134992872366907445),(993,2150145887743245451231439786057734),(994,262473514794756239832910438421),(995,56631627259945),(996,8892402627798036652237),(998,76473782561672415852331217),(1000,454892702778163205),(1006,131948576514089),(1013,22542538678277),(1019,26391030702085),(1024,1085494517279801510),(1028,62129655373895),(1032,56629211340841),(1034,14610298719827592028177),(1036,4362567712),(1037,4362567709),(1038,6936804533563372576901),(1039,68726725189700),(1040,12953575596),(1041,118761350357190),(1042,56629546762262),(1043,9335178522164316332206),(1044,66498963579883003948712076),(1045,4161183766),(1046,139104396026076),(1047,123708951306390),(1048,101716972797992),(1049,60480052568134),(1050,139104597278908),(1051,139102986346653),(1052,139102986444981),(1053,14563409992),(1054,7416338797642285908103),(1055,132506655170758),(1056,76473561187226685007274180),(1058,1044962122311213222),(1059,1040450275272892566),(1060,139104597409980),(1061,3726625148993387438100),(1062,30225949719762040749342724),(1063,123708548235399),(1064,106115355779241),(1065,106115691282516),(1066,1139543212245614780),(1067,139104060145843),(1068,56628070391816),(1069,101709120962600),(1070,262470492037476332793191841836),(1071,118760544583763),(1072,1139511872942481555),(1073,110514274451588),(1074,4026966036),(1075,139102919237789),(1076,9335151500565008490670),(1077,105015239254048),(1078,81919253839900),(1079,8560262140434176327816),(1080,58337607600939420448153748),(1081,1139543211641512124),(1082,1139543210634739869),(1083,810736450055700532),(1084,72846340790327503502999688),(1085,88521222914112),(1086,9335052421375286984858),(1087,9335065933273479381197),(1088,46733808001044),(1089,9224371956933029240979),(1090,972883634532098184),(1091,1139544859096842397),(1092,68727060865084),(1093,905311496099233937),(1094,7969898764533436170385),(1095,972878683708776469),(1096,7969822190145429897349),(1097,46733271146516),(1098,16980492510),(1099,32039670540121858879045636),(1100,9335047902374241239068),(1102,139100905971886),(1103,4026966052),(1104,8892330548760904376489),(1105,67627213692964),(1106,139101979844796),(1107,4169464113547673321504),(1108,851216067862069280),(1109,9335097462319832735908),(1110,4161183782),(1111,59380406591556),(1112,9003074085041039228997),(1113,454892702644117542),(1114,9335151503865624019122),(1115,46734747541533),(1116,454910296507981865),(1117,8412616123095850721344),(1118,62128917127200),(1119,72846562326915467196104877),(1120,1085498367650955437),(1122,14966071328),(1123,62128917299217),(1124,55531042127945),(1125,14026547232),(1126,15905824890),(1127,16845873277),(1128,8855464086055177527368),(1129,1099002568590713010),(1130,8412616116498780954676),(1131,68727664549941),(1132,68727664648261),(1133,6641476438213530296372),(1134,508960089106333704),(1135,68723839246356),(1136,508960089106333764),(1137,6644285478),(1138,68726725189652),(1139,563012083076866116),(1140,106115557138606),(1141,103915996954781),(1142,8389287996),(1143,68725181546556),(1144,454910296977907782),(1145,574473396168393918636818047112),(1146,4169419059958408093734),(1147,563012082606710829),(1148,900799097895395409),(1149,8117414157133615865989),(1150,58337681405931764137042065),(1151,13221142610),(1152,4362387478),(1153,16980492478),(1154,3557081110),(1155,62870636653085369849487502),(1156,68723503702036),(1157,118761349890143),(1158,4868332964281059952613237246247048),(1159,7674566190327676371077),(1160,8892267485169968095374),(1161,46733271146525),(1162,562996686222671901),(1163,109410601533513),(1164,4362510374),(1165,9999917138),(1166,6510329885),(1167,8412616123095850827840),(1168,68727664943205),(1169,70125261608051102956265608),(1170,936835043887792261),(1171,1013420429225042077),(1172,436884902009708561),(1173,9003056068993060470893),(1174,1085473625417883808),(1175,1085498367650930864),(1176,76472712474842761089761332),(1177,7121298997548305088657),(1178,463926291318824992),(1179,869298094524858513),(1180,14610330271413866733609),(1181,8523413684433733386406),(1182,1040455223477944527),(1183,123709756735686),(1184,454910296507842580),(1185,7121303501147932459156),(1186,869298644079460476),(1187,106115557081245),(1188,139104396042430),(1189,216195324652478471),(1190,623989790068521253647259631772),(1191,14966071361),(1192,138003743482060),(1193,76473782561597090781634601),(1194,1085491219751624864),(1195,7969898764533436227717),(1196,1040455769877504071),(1197,6510215185),(1198,1139511872942538909),(1199,508946894630821896),(1200,7969930299079226622021),(1201,1013428673213153412),(1202,846777897162416149),(1203,95668787273879),(1204,105014636109975),(1205,1139548160853319868),(1206,1044962122310688903),(1207,594281647124804217713315405895),(1208,1071983718196297894),(1209,1022420481855627428),(1210,1022418282630906004),(1211,1067447680156934276),(1212,123709555261590),(1213,4949502223727066353872110811947025),(1214,869295893890195517),(1215,508966136420106257),(1216,9298023808193663434908),(1217,8449437547608159715461),(1218,8486502193434690437320),(1219,60480052568102),(1220,70126220906302428157116551),(1221,123709555359894),(1222,137451705065567),(1223,137453852549183),(1224,1080943079768596521),(1225,56631627399206),(1226,132507124637873),(1227,1080943081043664937),(1228,10133970997),(1229,8855337954475728314409),(1230,9335056925522051997748),(1231,134705074340038),(1232,8855301925678172479529),(1233,132506050871468),(1234,9298194926832661831741),(1235,7379400259749999550525),(1236,9298059818841827450941),(1237,16779034687),(1238,14899175446),(1239,4612194980715517452305),(1240,2064491),(1241,9261364533069014925476),(1242,1085497268071956649),(1243,9298185943824139460677),(1244,9335047906772287815708),(1245,139103120654522),(1246,508942496181780497),(1247,8486488680986071072902),(1248,1085491220020134095),(1249,8389140509),(1250,454896551270432809),(1251,12012994582),(1252,6493974569610130817105),(1253,7047444454062500708488),(1254,9002857885867424759941),(1255,139103322202328),(1256,68726725320740),(1257,508960089106317320),(1258,62128917159968),(1259,90716488089668),(1260,6936804533558808584260),(1261,1080994217999442085),(1262,115462009700447),(1263,382843355748802580),(1264,16980361406),(1265,4362469408),(1266,123314603042287727034376258),(1267,138003206422678),(1268,60480052568105),(1269,6510305312),(1270,125359158239364),(1271,508942496047636512),(1272,7584178224),(1273,68723436593188),(1274,696387),(1275,292758717542432797),(1276,4094124070),(1277,59929088598036),(1278,1080994217999442092),(1279,869298094323564692),(1280,56631426072617),(1281,1139548161054449852),(1282,118761350357193),(1283,62128917176352),(1284,981897982156210240),(1285,62870636594536924620849285),(1286,122060287918103),(1287,56629010014249),(1288,62871559003799854209179781),(1289,539803519761609985081052635269),(1290,7584178256),(1291,60480052248614),(1292,15053052129185513357344),(1293,563012082607079492),(1294,16912310332),(1295,68727060865060),(1296,53331683303456),(1297,1010193228122421059865476087840),(1298,144294678971646624732480153884450944811036),(1299,184668477859225607),(1300,1024107),(1301,62128917061649),(1302,68726054076475),(1303,1139516820677197876),(1304,8389099579),(1305,46733405241364),(1306,307042983687519092713074475052),(1307,6912614447),(1308,55531444805705),(1309,13221142548),(1310,6644473876),(1311,7181475876),(1312,1139542110049312935),(1313,56629546958889),(1314,292768063793922070),(1315,27491079413798),(1316,562985690770677777),(1317,8389009453),(1318,68726255427661),(1319,8389140539),(1321,7637744768020833730696),(1322,1135039613288546406),(1323,59380540940324),(1324,32040260844939413081341956),(1325,463924644199129120),(1326,12818202662),(1327,1085495069048963248),(1328,59380540940356),(1329,139104060186805),(1330,98967322140813),(1331,37480832969660160073408558),(1332,132506655113406),(1333,1071984270166999241),(1334,132506655146185),(1335,122407539720160235898421252),(1336,103908211408928),(1337,4612194980716322824252),(1338,108312969494662),(1339,68723839295520),(1340,604186074244249544311061151885),(1341,851279296895164548),(1342,98966516703367),(1343,1085495069048881318),(1344,53330542067735),(1345,55531042119757),(1346,130856783429755),(1347,58830650777673),(1348,123314344747337198137344066),(1349,139104395968719),(1350,1008928926910218396),(1351,1139544862318100653),(1352,119860459282631),(1353,68725181653069),(1354,2271899778577775274351287710793772),(1355,12027772588649064546376),(1356,8389353532),(1357,14905446628855839596585),(1358,1085494518689112214),(1359,1085494518689112232),(1360,6107603012),(1361,132506050896044),(1362,1071983720075485350),(1363,454903699236519941),(1364,56627600588808),(1365,16040190086),(1366,657599221734449217),(1367,56631627472937),(1368,123314344747337198942650434),(1369,508962289807368260),(1370,864790091011620897),(1371,75869098218849482701185192),(1372,14698463382),(1373,17614299395583884019244364937715302404),(1374,122407650328573684744749122),(1375,53331481591825),(1376,132504104681649),(1377,10133946421),(1378,648571678293106761),(1379,9261364504478491115668),(1380,130857387729097),(1381,122059884126231),(1382,103912238129220),(1383,6789217039383924482121),(1384,563012082606972996),(1385,1080983771162443888),(1386,70125667467949770584162437),(1387,8389492827),(1388,562985690770808864),(1389,1040453574210429078),(1390,70126110225834137407783044),(1391,8560329705973257404550),(1392,8560262142083443769477),(1393,70126110225837986101665990),(1395,1139542662556926158),(1396,10133946406),(1397,7969916788280344584325),(1398,1040453574210011268),(1399,66498484090639526938181777),(1400,137455128264879),(1401,436892599463739424),(1402,9999654948),(1403,563005485335814217),(1404,67),(1405,123704857116804),(1406,277331515718200808123054522372),(1407,950370035649626244),(1408,56629009989679),(1409,56629211316271),(1411,56631426162767),(1412,114912320364612),(1413,8892393620047616409769),(1414,702630266984210493),(1416,14698610886),(1417,88255311515560969450618884),(1418,1085494518957547718),(1419,563017030878896181),(1420,1076486768202145926),(1421,119859250946199),(1422,53332622712861),(1423,8302034751047723458720),(1424,7416347802642181816360),(1425,7969898764534845538437),(1426,1139548160853319900),(1427,139103322218702),(1428,132506654875825),(1429,454910296508121096),(1430,6510215197),(1431,508960090515644448),(1432,7969822201690503389317),(1433,508966138030858257),(1434,950370032092782724),(1435,62128916791313),(1436,6198763614035793461288),(1437,508963389319012425),(1438,2550317075),(1439,112163609419941),(1440,1260136400224025736392056744787298702562992160),(1441,972878685320413319),(1442,563017029335531597),(1443,62128917299273),(1444,756691059061342248),(1445,9003096605238333579428),(1446,6789122481387224572037),(1447,6678478045741919027240),(1448,7121199905710507622416),(1449,307042983687519092713074475045),(1450,508967235931873297),(1451,55531042054164),(1452,68723839180832),(1453,1085491220154228896),(1454,1918587496001439842308),(1455,1085491220154384585),(1456,12684107808),(1457,8892344075504718160017),(1458,1031427680908943508),(1459,137455128600798),(1460,68009641239055373968752773),(1461,137455128600766),(1462,132506252337342),(1463,292763116192899092),(1464,382841706011574301),(1465,46733606690845),(1466,69218973103236599478550661),(1467,8449437547607555735699),(1468,981890832444645522),(1469,1139540462862344349),(1470,65894427067766771864002708),(1471,905324691513852052),(1472,139103590424749),(1473,7121289985949593649174),(1474,58337459986447837458366600),(1475,60480052314153),(1476,6510329921),(1477,35738288988177),(1478,131398552535110),(1479,122060287893639),(1480,6510092336),(1481,9335137996365948010660),(1482,8560329697177835741351),(1483,1013431976714764445),(1484,1126031863674814670),(1485,8254898198),(1486,12080472146),(1487,138003609223303),(1488,1013431976714764481),(1489,7583834129),(1490,534848433545741432216198643844),(1491,68010268680581851062206621),(1492,972878686729797779),(1493,8892393620597372362921),(1494,15101141127),(1495,127558852821199),(1496,12147966099),(1497,123709823844560),(1498,8892402629995650343087),(1500,139103322202266),(1501,1013430877135978650),(1502,14027448510),(1503,1139544861982818492),(1504,7969930299079227113605),(1505,1071984270166794406),(1506,122060489293959),(1507,508967236401635369),(1508,68723839246372),(1509,127007687516310),(1510,72845344589573134576918664),(1511,1139543212245295261),(1512,72240106916522971331068040),(1513,436884902144081949),(1514,69521425955102886645530758),(1515,53330676531260),(1516,105009870544956),(1517,10805059644),(1518,14698610838),(1519,91812442480648),(1520,122060489293974),(1521,279806488991681349564315828256),(1522,72846340934460285912645768),(1523,7969898764533436170375),(1524,5132068673496107380231658717814817),(1525,9335137996365948010692),(1526,1648379043718479911),(1528,1139540462862327995),(1529,123709554868371),(1530,1044962120431952038),(1532,29140413980717),(1533,139104395993295),(1534,9003096605238333579460),(1535,562985691710398496),(1537,119860593524820),(1538,85771571437601),(1540,6641575525653079162932),(1541,262463237744553761983627837444),(1542,9335178535359059845294),(1543,1135026966690889852),(1544,53332622778385),(1545,68723033915437),(1546,131957436235919),(1547,1080973868241920017),(1548,68723839320093),(1549,73753035317191153793925269),(1550,454917444139032612),(1551,110016824881920224040419396),(1552,981897982155816976),(1553,1031430430090764457),(1554,76473782561670216627486877),(1555,132506655170761),(1556,138003609075862),(1557,1071978770393972886),(1558,53331213156369),(1559,123709152608406),(1560,15101214918),(1561,8892344075503711551645),(1562,62127776063527),(1563,508966136890007593),(1564,1035947774888738918),(1565,68727664549933),(1566,122060287565959),(1567,122060287320199),(1568,127008694296777),(1569,1013429776952729733),(1570,1248986025796747394734326425294449235749904430),(1571,9298059812248247607377),(1572,2150158272886700134584118252052486),(1573,2656412220204165152772),(1574,2028404386586195586886435954900998),(1575,508967237542551600),(1576,1008926177124515936),(1577,9335137996365947805877),(1578,262470492037476332790507159556),(1579,14905446628854698606621),(1580,309519165997544756919495245870),(1581,7121298999746992775313),(1582,60480052051990),(1583,60480052076566),(1584,76473561164705936614850716),(1585,454892702778335252),(1586,8744747577974843482260),(1587,999917875270680711),(1588,122059280728199),(1589,7121280977100065587333),(1590,7969898769482647863429),(1591,1918587497101152796676),(1592,10773389486384832880644),(1593,68725181423645),(1594,8744770122914773704864),(1595,130302598054029),(1596,262470492295739760873408970758),(1597,46733808017437),(1598,4612194980717127925777),(1599,563012083211083824),(1600,97317852356646),(1601,1071983720075411495),(1602,15101198529),(1603,106113677393948),(1604,65289336770478926436827270),(1605,1013430876934635680),(1606,382843355815911461),(1607,15089914069593136472110),(1608,55531914371117),(1609,1044934630695026821),(1610,1044949476249747601),(1611,1139540462862344365),(1612,2089330849000532121624190774484996),(1613,20771337592412197214256570535516839982),(1614,1319612968828518444),(1615,262460819671553603842240454660),(1616,279808000370424893023302664236),(1617,109408789782629),(1618,1031430429688086685),(1619,14160666644),(1620,1035941177416278159),(1621,1819512527936544812),(1622,4161232934),(1623,277331515939669825596911108140),(1624,2150098845719447346883892655210500),(1625,454917444138770437),(1626,53331481927712),(1627,557140121178733820759165435920),(1628,262463237744544753136515039236),(1629,454910297112125460),(1630,106115691421877),(1631,508942496182009897),(1632,68726724976693),(1633,4612194981816908292169),(1634,106115020169376),(1635,508942496182009901),(1636,563012080190865453),(1637,869298094524956832),(1638,11207688214),(1639,35738289143825),(1640,67627347927078),(1641,53331683188765),(1642,7674750854956036792462),(1643,596742716017293198644078510214),(1644,2398355985748044619813),(1645,508942494772543524),(1646,106115221553309),(1647,292768064666509353),(1648,2535568627543840082374364917669909),(1649,981897982156111924),(1650,869298094524932256),(1651,7121168344774156394517),(1652,981897982156013608),(1653,382851053202341893),(1654,20771479616315401206964439781539463174),(1655,1139532764401803443),(1656,59243416400319521383055493),(1657,68726725025845),(1658,67623992074276),(1659,16616688747296235092697038377055305734),(1660,14905446628856040955950),(1661,6198808639032118452264),(1662,68723503702052),(1663,56631627382820),(1664,14899724399),(1665,6641476447010696888352),(1666,8301759974836074430492),(1667,1008892638194090080),(1669,139101174309024),(1670,14315123785353289572356),(1671,123705863176220),(1672,137453853335751),(1673,9335047910077265846336),(1674,72845750530553640209686664),(1675,131398552559686),(1676,1085497266528452783),(1677,563001636575395866),(1678,34088216305711),(1679,454899300049502253),(1680,11953981107103586623492),(1681,123705862881296),(1682,508963388110798895),(1683,62126769430560),(1684,9335151512112028041373),(1685,6789194548878142374023),(1686,8892199942722309013664),(1687,623994324093648022934819766405),(1688,5111761501465224958596606862622853),(1689,65289669028073076425818245),(1690,68010047270111171421732997),(1691,1044962120431878243),(1692,53331213426705),(1693,108310284640316),(1694,1135000024628928636),(1695,828761848916770973),(1696,9335052401581527171220),(1697,60480052543535),(1698,62129319985199),(1700,1013431426018943123),(1701,7969930299079227113617),(1702,4381498181901782785244854370746420),(1703,62129655373872),(1704,1139542110183596189),(1705,139103724904655),(1706,1085493418036633764),(1707,9335065932723052249140),(1709,3136216737647807332357),(1710,126455716831366),(1711,70126183868677649702387846),(1712,97314363261008),(1713,65289632116567778966773893),(1714,2150145892881401568039396918345732),(1715,8892344074404938490016),(1716,869295894964846749),(1717,869298094524989473),(1718,2150190453584585906418744278794244),(1719,262473513614020486333089488900),(1720,114903864623172),(1721,307041168638452088749129244700),(1722,4169455109649369538630),(1723,97309530816520),(1724,436889300593090577),(1725,1126032413497762011),(1726,139103590424767),(1727,1139548160047956161),(1728,132506789093553),(1729,16980238526),(1730,62128917299279),(1731,8560329705973257404567),(1732,69823768058942489934331956),(1733,139103724642493),(1734,619042563678297136745300852920),(1735,981897982156275784),(1737,1139543212782207150),(1738,9039904516195933970589),(1739,1139542662556663982),(1740,2150098845719558045365482201071620),(1741,1139548160047816861),(1742,122105677222655503794348064),(1744,562979093835259945),(1745,122608030015634),(1746,328789163828887559),(1747,9335151509363719110844),(1748,1013429776953188485),(1749,131398552559657),(1750,1080990361922641959),(1751,7969714098256210960517),(1752,131398552305705),(1753,7379508363184359145493),(1754,8486204891529061244949),(1755,15089945617330784911409),(1756,114912321380484),(1757,76473450466229837445472288),(1758,124809201172684),(1759,247607957531442167461206704134),(1760,97926681147474005497282564),(1762,1080956828496298056),(1764,1139544861647274177),(1765,262463237855265752723526688774),(1766,32989308690452),(1767,75566055071188231870718099),(1768,7674732831760427630725),(1769,3099179116718851145732),(1770,756683909819277361),(1771,35737684910100),(1772,1076480171736342663),(1773,55529364168745),(1774,851235858467405865),(1775,454892702778236933),(1776,56628405936150),(1777,8486403073003550941265),(1778,8412363878087015538769),(1779,12886466733),(1780,454917443333464069),(1781,72846340893922941464002696),(1782,486445391383535689),(1783,515036255277526834930159779856),(1784,626470203840285489743847989269),(1785,4058770141607484596265),(1787,18777495598732707710884520402788663328),(1788,604187283428337088971148689572),(1789,8043721778971679006760),(1790,97311141625888),(1791,32988905840659),(1792,2292174757820739149429402396524573),(1793,292768064196575261),(1794,9003056068993060839629),(1795,8302034753247350751377),(1796,1085487370991116421),(1797,3099179117818564100100),(1798,34155881083305463906639880),(1799,563012082606973001),(1800,1135030266232406171),(1801,123709152633030),(1802,7084360440965059412075),(1803,7181492262),(1804,1472735356159115308),(1805,619042864544620918604867977370),(1806,13429734148748914237484),(1807,436900846270685201),(1808,8781695141208057561256),(1809,1139543211641413805),(1810,123709152682185),(1811,123708951306400),(1812,68010121061592715355881574),(1814,8781690632659956973734),(1815,124809469690054),(1816,999917874331041924),(1817,14610384314609864917024),(1818,16107003952),(1819,810723254305456144),(1820,132506655170695),(1821,122060287819955),(1822,604187283169807904524934127633),(1823,37783470270965980770877486),(1824,7121298997547835326621),(1825,8301904132363334828189),(1827,67705159069679699609854000),(1828,122609238179892),(1829,936854837445525556),(1830,4612194960923569856553),(1831,463926289976598566),(1832,123709957996704),(1833,16980492513),(1834,4612194985665198825513),(1835,463924642991120452),(1836,118761148956822),(1837,139104396026044),(1838,1139544859902181533),(1839,5704417299),(1840,6510215231),(1842,68725181480980),(1843,6510215247),(1844,686641072052567967518955442850182695172792525032847097860),(1845,563012081533165641),(1847,905323042246410388),(1848,59927746158624),(1849,123709756735638),(1850,563003285440143392),(1851,118761350283411),(1852,7969714102104635801733),(1853,1135030266232430796),(1854,98966181019700),(1855,54168332993090831429802088365734527017),(1856,8892344073304956895284),(1857,8855432565811024822416),(1858,262463237486290336104581316612),(1860,508966136889843753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080910,get4 s2080910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c1028a750841 0xe34138828d0ede 0xdbc17781c501a6 0x64473e810300f6) (w 0x6fe07d83ed09f2 0x73c16082c31815 0xa1c13d82ef05d6 0x641b780d3071a)) (q (w 0x1e643c584f91cfa 0x6fe0df879701f6 0x1e5a10fc53315cd 0x114c31b42419066) (w 0x12a632684e5083a 0x2f2c2778ca30f2d 0x6fc27c80770f2a 0x182e01a87cc8a07))) (q (q (w 0x12a2309c07b1669 0x193433680770c16 0xf741f682408c17 0x338c309860b09e2) (w 0x11f428184cf099a 0x185403b87950bee 0x20ca120c1bf09f2 0xf741f68797114e)) (q (w 0x1e5434d84f106ce 0x6fc27c866d00ee 0x209a120c8c50482 0x20bc4c58d5704da) (w 0x9043c98e530622 0x6fe0df866d09f2 0x6fe0df84f901a5 0x184c120c91b0245)))) (q (q (q (w 0x59c3c884cf098e 0x23fc6b1450389f2 0x2bac0b58ce30e72 0x139c0b7871d1cfa) (w 0x1334263850309ba 0xa9c21f44dd8f22 0x128c20e83db1426 0x2a44681817d06aa)) (q (w 0x194c30a807719c6 0x13e426e84cd0c9a 0x6fc3c484cf0c26 0x3c457f841c87b7) (w 0x1a343b38453089a 0xd540be83db0a36 0x6fc3c4861500ee 0x184c27c864d0ca6))) (q (q (w 0x39f45d243db899e 0xe6c434443f899e 0x338c28f812b014e 0xcc01b8dd1017e) (w 0x126c20e871d079e 0x9042738547090a 0x19340df8789087e 0x137429d84cd098e)) (q (w 0xf6c267861309f2 0x61c68140378f22 0x13740df8789006e 0xde0df8789145e) (w 0x1e22053ca0519c5 0x29a120c1bf0722 0x39245cc40a7806e 0x10dc588861507da))))) (q (q (q (q (w 0x1a2a053c0a70cde 0x149c1a985ef1262 0x17dc4818ae71042 0xf741f687971066) (w 0x1e2430a80770f2a 0x9043c9842d037e 0xf6e2938ae686a7 0x106c20e80850b5d)) (q (w 0x146c452868b089a 0xf6c48e87390b86 0xd4c21681bf0c2a 0x9043c980a700ee) (w 0x9c462d871c87b7 0x17dc30f86210936 0x17242f788211206 0x362c39c851b0d16))) (q (q (w 0xf6c2758527123a 0x1e4c01b81bf0f12 0x13e405383530482 0x13d46ab8550806f) (w 0xdc3ce8793096e 0x1e5468b8894814f 0xfb43cb83dd00ee 0x9060b78542837f)) (q (w 0x1c7429385330f26 0x16ac5d54353837e 0x275c10243db8ede 0x10fe04182af0b56) (w 0x157c21f81c51325 0x16ac04184250776 0x1e5c1ee80770f2a 0x1e741a984bb07da)))) (q (q (q (w 0x20e0df84df006e 0xfb43cb855f0ce1 0x20c3b780770f2a 0x2fec29980a680ef) (w 0x20e01b879d0f26 0x133c22886130839 0x1dc58884eb19c6 0x267a053c4f9006a)) (q (w 0x1dc0538c0d09f2 0x19b444a89e104da 0x1a2c6ca8d9280ef 0x21d467185131a52) (w 0x12c1ed40a78692 0x20a0dfc0370f3a 0x6fc3c481710a86 0x392425685e50f22))) (q (q (w 0xdc3ce80770a4e 0xac462d40778106 0x1e7454580768107 0xde03b8539006e) (w 0x181c03bc5391129 0xf0c01084d6837f 0xef426943538356 0x10fe2cc860287b7)) (q (w 0x14cc2078e810aa1 0x2f5a207c4f71aae 0x28d445744dd86de 0x5dc2a3848f090e) (w 0x179c345809d0f12 0x21f41898225044e 0x1e3c30a878b09fa 0x2784606864d006e)))))) (q (q (q (q (q (w 0x19e433688950c12 0xe2c550871889cf 0x5dc2a38487115e 0x1a2c18b809d0f12) (w 0x1ce42738ce30bca 0x27843048367014e 0xdc3c7878b112a 0x13743c4438b8cf2)) (q (w 0x17943458317013a 0x1e4446a838b1c92 0x1e5401b840f0f26 0x13cc08784ea8717) (w 0x33943268ca3021f 0x2a8c3b7885b151e 0x17dc3c4804b013a 0x19b45b38797112a))) (q (q (w 0x2845508b5289cf 0x151c231848f115e 0x1ce427381770a86 0x267444a8609014e) (w 0x1e4c1c5879111aa 0xdc3c7878b081e 0x28630a86790f2a 0x101c206804307cd)) (q (w 0xe2e243853e814f 0x49a273c0751415 0x30b43c7450381f2 0x182e1a087388c07) (w 0x4408180f90241 0xd42aa40f98016 0xbdc07c40358ab2 0x3e6305813d00de)))) (q (q (q (w 0x2c00881030a05 0x182c09e806f05ee 0x140c27c86028a07 0x59c43b81870e3a) (w 0x2a3a07cc37d01f2 0x13ba281caa3013a 0x9f439c460387f2 0x186e299803484fb)) (q (w 0x327a31bc52910b9 0x8bc2b8466f9922 0x1d56115838c8ce3 0x22523b3c6731731) (w 0x19b434b8c0d04da 0x209e0c185528f9b 0x2b2421c4871441 0xc3c12f486984d6))) (q (q (w 0x229e26f869a9137 0x5fc00680f116d1 0xcc22a83d69187 0x1e3c079874091ab) (w 0x172c3558cba91ff 0x130467646ab8782 0x36434086830c76 0x24c619a82bb10ca)) (q (w 0x97e184823704bd 0xbba4cec5610b69 0xe0e42c81cb0706 0x19da4ebca7908b9) (w 0x2c343d344d189a2 0x1d6e1a1875a8cef 0xea45ac4cd1169 0xf4c2bd4a0b81ee))))) (q (q (q (q (w 0x1d6a510c663037a 0x2682077c0ef01ee 0x5b439349a19322 0x29463848e1c945f) (w 0x1f4c3f089150e81 0x1e1c48a873694f3 0xf0445749158ef2 0x2b962648d1a9517)) (q (w 0xecc3ad859f0841 0x111442e4aff876a 0xe3c1c48683049a 0x325a582cb59149e) (w 0xb1c1a14b0d8bde 0xb7433181bd05c2 0x264c5f68832961f 0x146432f87cc966b))) (q (q (w 0x2eae267878c974b 0xcb41c3822d0cfd 0x11fe135847e976f 0x23ea5f6c21b18d5) (w 0x169418148fb82f6 0x2fbe2678e768607 0x2ada3b6c4f50ed9 0x14e41444ab78c92)) (q (w 0x2da60068b688513 0x152a5fbc4ab1b11 0x1694629454b8a72 0x29161b68a449803) (w 0x33aa109c21304f1 0x13e4110427981ca 0x12a632984a88443 0x38ca109c2131889)))) (q (q (q (w 0xec46b24c079452 0x30360bb8e008763 0x2c1233dca150cf5 0x77c71e4a159452) (w 0x2dc13080ac960b 0x172436c40b7817e 0xca41dd8cf319fa 0x54411d81568db3)) (q (w 0x31940a8423b94ca 0x28a43e24151831e 0x38520c7c4d309aa 0x97471047c58b72) (w 0x35ea532c6330b22 0x9742c84c2d8ce6 0x1d6a622c6510d3e 0xf347144c53801e))) (q (q (w 0x15fc3b6843f1882 0x8644c0476d8c2a 0x14cc4cf87cc9303 0x291e52381e898b7) (w 0x319608081030f45 0x31ae17f82fd05d5 0x21162b0859b1089 0x25aa648c0f513fd)) (q (w 0x26ce32f85df1366 0x299264bc53300b5 0x163c0de81b51b72 0x16645fe8b4b0ac2) (w 0x14c42a94b4b8cc6 0x12ac1fd44a7894e 0x10b42a88b9f09d6 0x12c410f4c9f8ca6))))))) (q (q (q (q (q (q (w 0x146421685330aa2 0x14c414485509947 0x14644e78ca31872 0x40406a4ca389ee) (w 0x2a441f783b50262 0x333e1948cce8263 0x31ac11985d11449 0x1622512c6810cfa)) (q (w 0xb4a675c25104b2 0xb4e15d82eb12fa 0x15624bec2890ab1 0x267a681c5550896) (w 0x26dc2064415882a 0x345e63c84089a13 0x303a68dc3dd0811 0x1ec73c4d298962))) (q (q (w 0x106c2288ae29a8f 0x35660e588249aaf 0xc3415b862b0d29 0x80411b825f06c6) (w 0x6cc16e89811926 0xdbc666837d01ea 0x22a416e42378f6a 0x36ac40642b786de)) (q (w 0x1ba42998b670d26 0x6f440289bd102e 0x8dc3c3828b056e 0x1ccc0b380fb06de) (w 0x5fc0c587b50312 0x8de27b80f50256 0x1c5215bc4f915b5 0x248a1b1c0f501da)))) (q (q (q (w 0x1ec3c1462b879a 0x227c6e582568f07 0x1cc03687149153 0x26061f68c949247) (w 0x2b6e08181010e29 0x134c406864503ed 0x1b4c40b8443153e 0xe34293852b051a)) (q (w 0x5c44f585470a86 0x8743f087cf1026 0x1fbc1b781f78f0e 0x207456d8e6e8da7) (w 0x23cc402481d81e6 0x124c54185ab0e66 0x14ac6068213102e 0x1d4418d8b1d0a8e))) (q (q (w 0x27ac1c68317103a 0x204c0b8836f09ba 0x1f8404287ef0f9e 0x2762369c6d3103b) (w 0xff43f78805136e 0x14ac63c48f3862e 0x132c58e803d09b2 0x3d448d87510e2a)) (q (w 0x1ad45b280d701e6 0x27ac1c4831711e6 0x1fbc409817106de 0x2766067880491e7) (w 0x1c540e58e391019 0xb8415c82c705d2 0x65c4ec8663037a 0xc5c14682dd102e))))) (q (q (q (q (w 0x5c41b784dd071a 0x1fbc36988f30f0e 0x14ac3784b658f6a 0x5c462b8b1d196a) (w 0x3cc48d87510992 0x1b4c479878716ca 0x1ed43f787cf1026 0x31ac115833c8da7)) (q (w 0x5c41c68a450712 0x2aac71648f386de 0x2494406853107d2 0x22c0e281cb016e) (w 0x2e2c39982ef0972 0x1fec493817f0f0e 0xb2c409813d11e6 0x1ec08180fb09f2))) (q (q (w 0x32e225cc36f15b6 0xc6c17782eb0586 0x204c3c3881b13ee 0x24960b4836f0f9e) (w 0xbd411b86d30ff5 0x1ec25c8751124a 0xdf407d8adb0032 0x150c42787fa8973)) (q (w 0x13c4293843302ce 0x13e4076871507de 0x10ce07a8adb05ea 0x2b84105862d14d5) (w 0x1cca493c5ab1abe 0x151c3da849b030e 0x59c17a8817103a 0x249c1f68d5e903b)))) (q (q (q (w 0x1fec4ba881d0b56 0x40c56d82370366 0xff417a8e6f0256 0x10ce219808509f2) (w 0x2b1a40ec2f50da5 0xe5466249278c92 0x1a4c29987fb103a 0x19341734ac78d2a)) (q (w 0x25141ce8bd085cf 0x4ac11b87fb103a 0x2b1c69e8715024e 0x2b1e17a82dd124e) (w 0xc2c0a3850b0271 0x4043548ba909da 0xbd417382dd158e 0xc2e24a8b2c828f))) (q (q (w 0x2b1e17a8cc50da5 0x34f462386b51a11 0x10cc3f0806100fe 0x311c2a346b58fde) (w 0xe745e8869496cb 0x20744a2839517a3 0xbd416e8ac7124e 0x1fec563811d103b)) (q (w 0x2d920a3c14709ee 0xbd43698167030e 0x1ad409049458866 0x6cc56d82f5128a) (w 0x13dc4c546b5828e 0x1c5426786b50ff6 0x51e0a381b315b6 0x20740cb81b513b1)))))) (q (q (q (q (q (w 0x13dc3fd84330fc2 0x51c081806f024e 0x205a0a3c7ef05ea 0x325a35ac7e1117a) (w 0x3b438a80d7194e 0x1fbc0a3811701ea 0x1ad240ec9450ff6 0x1d44369892d02d6)) (q (w 0x4a427b87fb01e6 0xbd407a8adb103a 0x10cc0a380ed1a7a 0x13242658c78828f) (w 0x2f9a219c4d909aa 0x1c5235ac10309f2 0x311c0f8481d8056 0xcfc09c49458e66))) (q (q (w 0x133c3548b0f194a 0x1b44918363058e 0x2ae4331897b0e66 0x23744e983dd136e) (w 0x1fbc0a3878700c2 0x1aa640b849507fa 0x3cc2a3816b0ea1 0x205c24a86a90242)) (q (w 0x2c72354c6d3125a 0x246c3a884c71216 0x1ed43f780f30236 0x32e40f5490b85e6) (w 0xd4c06d80e1080a 0x1af426484ff1542 0x299c36586f11516 0xc6c243849504e6)))) (q (q (q (w 0x32d41c689f718ae 0x2c740bb8bd30a8e 0x31ba18dc7cf1026 0xcf463589f9008a) (w 0x1354139827f0786 0x14f41c4838d09a6 0x1a8c032840c92f7 0x3f407f86f518f2)) (q (w 0x25ec47985290a56 0x1ed418d87cf1026 0xb2c3c386a905e6 0x25ee3f7814707b6) (w 0x31e40328d1b09e5 0x25ec2958897098e 0x32d407e80ff0a4e 0x5c447989eb1712))) (q (q (w 0xbcc3da831b1026 0x1fbc0a387870d52 0x2d1c40b46a98596 0x2e243da82f3125a) (w 0x14a429586f491e7 0xb0c35183db11e6 0xbac00c81c90c8a 0x1aa407d8adb05de)) (q (w 0x51c3c387cf1026 0x17fc0f446a98fde 0xa0c74482310b9e 0xbcc4968817092a) (w 0x14ac3da8cb510ba 0xdd41b981610a52 0x1e1c3e7881306de 0x17fe3fd86a9028e))))) (q (q (q (q (w 0x1ed439982f31265 0xd9c2ff836f1822 0x1c522ffc7fb0d52 0xbcc63686b51752) (w 0x216440646a989f2 0x1843c1828b0322 0x242c44581230e66 0x1aa43da86d30972)) (q (w 0x1fec2ff87e109f2 0x2fca2ffc1470f0e 0x48a369c4f70202 0x1e0c27b884f06c6) (w 0x1ed425c85ff0da6 0x2d7426a44b98d52 0x19141618019124a 0xdbc17782eb0392))) (q (q (w 0x3a0a354c7870f6a 0x24b45988943177a 0x1aa41798ba1190a 0x3ec0818adb06c6) (w 0x14cc0a384f70596 0x1aa63f784b90bfe 0x194c299847d0d25 0x17fc27b86a91316)) (q (w 0x2cac51088048f07 0x319c0308923010e 0x1f8436981470246 0xf744c586570972) (w 0x1e0c6078c7512f2 0x13dc29986a91ce6 0x131c48d85ff0fde 0x1fbc27b86a91316)))) (q (q (q (w 0x207417344b98bfe 0x17fe2768c3f099e 0x12e456d810b046d 0x1aa61b78b8a846f) (w 0x2d9c2be8db11019 0x194c1ee89bd102e 0x14cc4c589790e66 0x1e1c25c81670312)) (q (w 0x1e0e3da836f028e 0x5ec3a8831b03ed 0xb2c1b7821d0e66 0x1ed43f784b90f0e) (w 0x43411b41f7828e 0x1fec27b87830972 0x23142ff41f783ee 0x1fec1798167024e))) (q (q (w 0x8de25c81f70316 0x149c1f78c470a81 0x246c26384ed09de 0x1fec0c3816706c6) (w 0x1fbc25c81f70316 0x34cc6234237846e 0x14e42a08c0f090a 0xc6e29384e90a6e)) (q (w 0x356440683ed1289 0x260a1b1c99f07ba 0x102c4db83dd1c76 0x1f8462380671af2) (w 0x1ccc17981470f0e 0x7dc0c587fb030e 0x1a5a2a0c7ef0972 0x38ec32982e1072a)))))))) (q (q (q (q (q (q (q (w 0x356440645ff89d6 0x15042ff83dd07da 0x414085831b06c6 0x1e1c11b80fb15b6) (w 0x61c179814702ce 0x62c3fd817d0ea2 0x2d920a3c4b903ee 0x61c0b3814709f2)) (q (w 0x12e40fb818b0ff6 0x72c208880c828f 0x190446441f7838a 0x27ac558423795ee) (w 0xd8e13f8ad88637 0x12e6122845b0be9 0x1a0c71f852b1b09 0x126c4ad45418d02))) (q (q (w 0x316417f82ea8beb 0x14ac0af85290cfa 0x151c29f81610cf6 0x188a17fc78b0a82) (w 0x35322a0c53f131a 0x1e3c71b84f90d6a 0x1e4c43b80348f07 0xa461488a48903b)) (q (w 0x2322446c1871119 0x1e444788469112e 0x30dc5e380630b9a 0x1e6424a8e0d078a) (w 0x23ce3cf80370f1e 0x242e3c483910f3d 0x78c3cb8d370add 0x39fa0f1c1c50396)))) (q (q (q (w 0x225c37683051942 0x159c62784690dea 0x17342e780cf03ce 0xf14550878b0f32) (w 0x101c1ee81e300c6 0x242c3c989d3092a 0xdc2da878f0782 0x77c30a85650f3e)) (q (w 0xdc3c783c1115e 0x34c1c641e38f3e 0x23cc3c984f706de 0x34e3c881e3051a) (w 0x2f7c71641e39c1e 0x31fc20e85f700c2 0xa342e588af0776 0x14cc5fb84f507da))) (q (q (w 0x78e06981e30f1e 0x19942fb894f0d25 0x78c3c9892118fe 0xa3406987970f22) (w 0xc1667088e483c7 0x126c4578e3712c1 0x1e3c1f684f91c96 0x1e243cb85cb1516)) (q (w 0x12143c880d303c6 0xfb427c841c878b 0x2b443c78e370776 0x12143c88e0f0936) (w 0x172c1e286248acf 0x13dc30d43c581a6 0xa3c38e81870adf 0x186e0f18789078a))))) (q (q (q (q (w 0x1e4c2b383050a8d 0x1e5c2e587990c36 0xa0c13b80d303c6 0x31fa0f1c791078a) (w 0x1e42182c5cb1be6 0x199c3348ca1078e 0x66c530878b1242 0x78c18285cb14ae)) (q (w 0x2b5c4f240d381a6 0x19a449041e38b96 0xc162e58ad710ba 0x6842ae8c8303d5) (w 0x192434943c59bd2 0x105632684148acf 0x217230dc44d0aed 0x20464448f38a56))) (q (q (w 0x2b52485c4f107de 0xfbc548878d095a 0x13c45f084cf0c26 0x10b473d492189da) (w 0x24963688a509247 0x1c2421585d915ad 0x25ee0328aa6928b 0x25ec03283dd0789)) (q (w 0x16362c684f2878b 0x1e4a2a2c1710a89 0x149c299897b9712 0x39d44798b88931b) (w 0x27660b889eb14ee 0x27de0df882d0141 0x92c1278cd10cf9 0xdc449a838d0bb2)))) (q (q (q (w 0x1c1c53b8b5910ba 0x13e44854a498de2 0x236e46d85469217 0x36ba528c5ab1241) (w 0x28542a34aa781e2 0x1622558c32f142b 0x33ac1c6824b049e 0x1dbc0258790849f)) (q (w 0x2b1e0b382208097 0x11c370824f0d41 0x39d45ac884d0796 0x1e6407d80c3158e) (w 0x1e3c3c48791149e 0x30ec36340c381ae 0x11a42c0863f168a 0xbbc6ac82ed06da))) (q (q (w 0x134c3f580c318ba 0x1e443c4879909aa 0x2b2c2c340c38396 0x1914263864105da) (w 0x157c7278e68849f 0xf1c4f48aaf1326 0x135426980c30fd6 0x2a7c3cb81cb049e)) (q (w 0x18543c587990f1e 0x1e243c8876f131a 0x5dc63783828187 0xf8c1ff84010a8e) (w 0x19f461d89248707 0x161c321863b1606 0x232426987eb0706 0x1e640e5824f09aa)))))) (q (q (q (q (q (w 0x2ff21c1c791149e 0x1a6c3248665119a 0x16642b08e2104ca 0x134c3ca8c090776) (w 0x180430a87911192 0xdb435045878f2e 0x32e438182e9124b 0xf0e1e183c11c3a)) (q (w 0x158441f8b0914c9 0x2172563c6010b32 0xba41b6838115e6 0x1e5452683c51972) (w 0x30ec2e483c3158e 0x132426588ed0cfa 0x18042c386450c7a 0x263406183830f2e))) (q (q (w 0x293c30a878b0f32 0x30e3c4876f0f22 0x137418b896b0141 0x30c3cf866d037e) (w 0x12e3c9804b0f12 0x1e3c061c49508bd 0x5e43c14383806e 0x8c1e543c382ce)) (q (w 0x1b8c4f28aa109fe 0x151c3ab8c070da2 0xf0c69389d50a86 0x270c52787390186) (w 0x1e2c3cc83830f3e 0x1e243c9879d01a6 0x1dbc025879105f2 0x1b440b08a188707)))) (q (q (q (w 0x19f4119837505fa 0x1e7c3c587990d02 0x24e20b0c78f006e 0x8c21e83cb0dc6) (w 0x19a426a84d3031e 0xbfa1e1c63d0cce 0x9dc30e854702d6 0xbfe01b879f0ede)) (q (w 0x1cfa00fc01f09c5 0x188c29e801f13d6 0xf0c33e852b05fe 0xdc3cf879901a6) (w 0xbfe3b7879d0f1e 0x7140e588450f2d 0x213430c894a89c7 0x1354269802305fe))) (q (q (w 0xba417786450586 0x1e641e1867d02c2 0x1e3c27180370f3e 0x1dbc3ce80d30f2a) (w 0x239409f867a82c3 0x2a4c2e8867d0d06 0x18f40c7413f9cea 0xbfe56b818f8cfa)) (q (w 0x1afc36486e51b81 0x7a400e8c710d72 0x122c17f861d03da 0x138c09f81610a7e) (w 0x1e643c780370f3e 0x1e7406987950f16 0x14a429f413f8ede 0x2e6c5124161892a))))) (q (q (q (q (w 0x1e64730815f02d6 0x14ac29f85470f16 0x1e7c24a853f02c2 0xe0c1be813f0a0a) (w 0x12c3ce80d30f2a 0x12e3b787930f22 0x1024247801b112d 0x178431940d3880e)) (q (w 0x5860bb8ab0827f 0x150c17fc16b0c15 0x25ec3c487930096 0x2842d38dba8707) (w 0x2863c9804b037e 0x12a1e1c8bd0f1d 0xf0c3c944e38682 0x2d644ec43c38f3a))) (q (q (w 0x1e641e180370f3e 0x1e7469387910f16 0x1e4c39c84e30f12 0x2a845228c9a8787) (w 0x11c449083bb01f6 0x1e2c3cc84f90b56 0x121473a85270096 0x2843cf854708c6)) (q (w 0x138c3c487910786 0x11c61c187930e72 0x2f84278847b19c5 0x13ca282c3830a4e) (w 0x149c23d80a51756 0x2b2052ce7d0706 0x2ae442e80570492 0x24c0528ce309fa)))) (q (q (q (w 0x244427380bf1cfa 0x1c7403f817b055e 0x118c238878f092e 0x2d6473a8547090a) (w 0xf0c050879f149e 0x1e6439c84e30f12 0xe0c02587930f16 0x9144bb40578f22)) (q (w 0x13e46548ab8848b 0x1e7a1e1c50519c6 0x27dc3c484719386 0xf0c04a84591546) (w 0x149c05282451616 0x244402b813d0706 0x12c03f82af017e 0x151c2318ab0812b))) (q (q (w 0x2843cf832f1532 0x77c3c5885b014b 0x1e4c02b83830096 0x2540178120848b) (w 0xabc03f8245017e 0x2843cf40958096 0x2540c387891386 0x1e2c052409580ae)) (q (w 0x2863c980570706 0x149c02584f914a1 0x168452f40a58706 0x25446d43c3855a) (w 0x232c052878f0f26 0x6bc66b40958f26 0x86404a8e7d00f2 0x1e2407c82ad1546))))))) (q (q (q (q (q (q (w 0x149c02582450142 0xbc3c640958706 0xaac1c9812b017e 0x1c7471b84f9030e) (w 0x121424a849b0f1e 0x12c07c82f70f26 0x1e2401b84708143 0x151c24a80a10f1e)) (q (w 0x1e4c02b80950f3a 0x12c17f8792806f 0x1e4c01b8ab5006e 0x103a025c56f006f) (w 0x5fc13e879f037e 0xda02bc0370096 0x15c3c4409589ee 0x2867178a6a80af))) (q (q (w 0x15c1be88770095 0x9f2025c0370a76 0x25440e803502fe 0x15e01b85330a76) (w 0x1d9a052cba30e39 0xe4401b40f9886e 0x29202bc0570f3e 0x1e2404a80350312)) (q (w 0x12c299879d00ae 0x71c5234035806e 0x12e179892c806f 0xcd44324057806a) (w 0x296067883a812b 0x6be6aa8c810605 0x2d5a122c8e90069 0x308c01a427d81c6)))) (q (q (q (w 0x130407e86a685ff 0x1afc35082c105d6 0x8a401281a70d72 0xe0e2af856d0ad6) (w 0x24ea207c34f0069 0x19cc34b447187f2 0xfb427a80a088f7 0x217413d8a948143)) (q (w 0x101c4ac862289c7 0x14162e587ba89cf 0xd22b6c1030c05 0xb0c742456f8dd2) (w 0x14d458f8ad28b0f 0x174629b80f88a6b 0x28c20eec26503b9 0x14dc56946038642))) (q (q (w 0x19ee1288d728c17 0xbb41758c6b116e 0x13c427580fb098e 0x31ac33d46bf8576) (w 0x2bf233dc2ed05d6 0x1a0c2b486e5888e 0x3942698c1319fa 0xaec34089090c7a)) (q (w 0x1c7640b87ed0dd3 0x32e43538a2705d9 0xdc06e80e50d9e 0x1ce615d819f0ebe) (w 0x136431e88d90795 0xb3c0ce86e309aa 0x72c42c81eb102a 0x1cc43ad81911016))))) (q (q (q (q (w 0x48c445806100e2 0xcd43a787df1a8e 0x1f2c19083330e72 0x21144054767901e) (w 0x3ec17681c50396 0x200c15d87df0ece 0x1f2c19083330e72 0x88c12b4739901e)) (q (w 0x5f439c47678d96 0x1c743f683350e9e 0x1ce63ef84f9102e 0xbdc6e284f90255) (w 0x5f43ef87390f0a 0x205c38e83350e9e 0x15a401e884c8e73 0x1d6c2658447004a))) (q (q (w 0x95c26a88e509b2 0x1dbe06b80eb01e2 0x1364012856915f9 0x1ce23c1c25711ca) (w 0xcd43a787ed0ede 0x1d6a38ec8170e3a 0x13e40c883ed0176 0x197c6d389d68177)) (q (w 0x2ec40582d51006 0x113c04b8b7d0f0a 0x55c0a9845508b6 0x1d3c0be83550a36) (w 0xb2c40780d701c6 0x1eda0a9c43109f2 0x2dec6cd87850b92 0x146c0be8d0b0cda)))) (q (q (q (w 0x1ce6293891c88b7 0x13e440783ed0d7e 0xbb41288d6c8d7f 0x22da3c4c2bb1056) (w 0x1ce4276478b90be 0x1afc405878901f6 0x136426384cb004a 0x116c3a7831f116e)) (q (w 0x54c12b8865045e 0xb2c3e5880f06fa 0x2a420a9c4f90cf2 0x3ec3c5845b8ba2) (w 0x1afc012880b0f12 0x1364265822f063e 0x38c45b825710ca 0x13e433c87cb101e))) (q (q (w 0x48c038875a8d7f 0x2c44569478b9a8e 0x1d6c40183ef0a9e 0x13e406b80eb0ebe) (w 0x1e360be8d0b0f0a 0x13e40c8845b17dd 0x351c3c6878a88b7 0x116e22d817d09f2)) (q (w 0xd9c4f08d830c15 0x1d3c22d80fb1056 0x1fb41be81530d7e 0x2b4a0a9c7df0e3a) (w 0x1fe464284ab0ba2 0x2c4222dc3ed07d2 0x12ac29a460b89f6 0x182c27d818b190a)))))) (q (q (q (q (q (w 0x1f7c0a987f908b6 0x2ea435a875a82a7 0x2d0c3ad445b9646 0x62c27d845a8a6b) (w 0x1f7c0a9803505e6 0xbcc27c845a8c17 0x54c01a87df0d7f 0x208434f83148e3b)) (q (w 0x4045bf478d844a 0x2314278478f81da 0x13e41f781030f23 0x1e5613486948f27) (w 0x249c10088e9072a 0x1d6c07a81b313fe 0x59c3fc878f0f26 0x1f7c6e2803505e2))) (q (q (w 0x1e5e38e860b02a6 0x13e4082850b17c1 0xc540a180cd026e 0xb1416e82df0c92) (w 0x50e3c9875a819b 0xbc40b387f90f1e 0xe7442880cd0366 0x1f7c17887970732)) (q (w 0x1c743058153006a 0x28040b188e2819b 0xfb440581cb1ab2 0x150c29385ff07ba) (w 0x17fe331878502ce 0xd407a80ed0285 0x17fc0a1c1670ff2 0xd43fc84f905e6)))) (q (q (q (w 0x20e44ed82dc8bff 0x150a1a7c34f1092 0x175418dc6d10636 0x65c01b89d10bae) (w 0x203c17082dd0572 0x1fe440b83230f96 0x2abc40547938e9e 0x1b4434a842b0c1e)) (q (w 0x175c2ea86650cce 0xe5434186810492 0xc8c3c9831711d2 0x1f2c407834f102e) (w 0x5f43a782f302ce 0x2cd440547939006 0x267c38583dd07da 0x39d4293852b0d9a))) (q (q (w 0x205c3f6854313d6 0x203c0a187930cc2 0x59c3fc80350f96 0x1e142ff880309f2) (w 0x54c305871d019a 0x6e464840cd8fbe 0x54e54884f28287 0x1d62268c4d10029)) (q (w 0x17fe2b083ed07a2 0x3a25fc473097d 0x113c25f43d387a6 0x182e2598ce8897f) (w 0x3a38ec0d1029d 0x21723acc5170a22 0x38440a747939526 0x1e662e588e68f2f))))) (q (q (q (q (w 0x10842ca8dd90845 0x1e7e08084ec8f3b 0x24da3dbc1030eb5 0x161c17747bb830e) (w 0x1d1a2c3caf905d6 0x2ab240ac7e516e2 0x14540078013002a 0x21de3db8aec903b)) (q (w 0x156c003852f0c15 0x1552003c1890aaa 0x14be39d8d0f0b8a 0x4ee57c83330275) (w 0x404576455b85a2 0xa429a460b90ee 0x2214079834d1752 0x32f4499453582fa))) (q (q (w 0x39409d4877926e 0x25b44c448d981ba 0x228e4518b1691b7 0x1de2471c51b1051) (w 0x2b82473c7770782 0xb0462c48e99b52 0xfc44b684209213 0x248600783b69223)) (q (w 0x1e72496ccfb0f0d 0x1dc2026c04d00b2 0x4c629479d925a 0x145c6a48511126f) (w 0x24de00a89369297 0x13c2413c4b3104d 0x25924acce2f1b0e 0x29cc3558417062e)))) (q (q (q (w 0x183403b44178782 0x1aae60b873080ef 0x134626880131241 0xbac2c385d30c8d) (w 0x144c28d89369243 0x25b618c81d092cb 0xbb2255c4ab126d 0x2ffa2adc2bb0ab6)) (q (w 0x344420a497786de 0x253220ac649133e 0x2e64349842d08e6 0x5fc291494d81f2) (w 0x10dc21685510ab2 0x26262e587aa92f7 0x24924c6c1cb19b5 0xd3401a492586d2))) (q (q (w 0x275e29b8ce8869b 0x22524ecc2891295 0x208e29c882308f2 0x12540c3845b0eed) (w 0x5ac2fa85470e36 0x276e3c2837d1062 0x1a0426a83390d45 0x18fc32280c701fe)) (q (w 0x1dfc0e682e905de 0x1b743688a9f06ea 0x1bd42158777044e 0x14a429584971546) (w 0x151c73a871b0a4e 0x12c0b381870a86 0x31cc01a832313b6 0x31e1be87810ee6))))))))) (q (q (q (q (q (q (q (q (w 0x1df41f688e7115d 0x35fc2818b110ba2 0x172422b8a8d0a3e 0x14ec53188390cc2) (w 0x20aa281c66d0ef2 0x22dc1b384c7141a 0x5ac2a1852713c2 0x31c3c38503006a)) (q (w 0x1dda063c13d0ef2 0x1df2281c4f9117a 0x24540718b8116ae 0x61c02580350576) (w 0x4f42a384970e36 0x5ac28187851546 0x13e43bb45038e72 0x31e06387790a06))) (q (q (w 0x17dc6a283830c41 0xd9c3be88950abe 0x153c29c877f0f0a 0x33a403b81bf1b06) (w 0x20e443385c90a36 0x1e043b982cb14c6 0x5ec15389068707 0x17d424084730e36)) (q (w 0x14e43c28821112a 0x144c67481bf1b06 0x10e43bb45038a36 0x187c415849501f6) (w 0x22544f085f706ce 0x126c5a883a490cf 0x17dc310861f04e2 0x33a458688211206)))) (q (q (q (w 0xd443385390a6e 0x1a2c2e4864d0706 0xe0e28186db06aa 0x179c2f289d71545) (w 0x1a2c1c18785037e 0x1b5a1c1c3550a06 0xbac415867f0582 0xf7455c80fb135a)) (q (w 0x1df44c38833039a 0xdf43c085c90bc6 0x1a5c1b38aa3044e 0x1a4c2fb8b670efe) (w 0x15943cd45038ce6 0x91c0a2804a8cff 0xd4433f877d0376 0x143455180350552))) (q (q (w 0x1e1c2818673099a 0x256a0a2c7370706 0x1ddc38d8503892e 0x46c0ab84f90122) (w 0x3ec66e817d09da 0x1a5c1b381451056 0x1cdc1a884cd0ce6 0x55a08dcaa30552)) (q (w 0x33740be885b15ea 0x264123819706fa 0x2a8c15485e906a2 0x14c05441458f0a) (w 0x120c31a84b90302 0x54c25085a50832 0x86437b8a051522 0x181c2be8aa30552))))) (q (q (q (q (w 0x2c6c084815480a7 0x18d42f185b08153 0x54e23783f3117e 0x55611e883105bd) (w 0xd40aa80a90a95 0x54c27980fb1056 0x192432a836700a6 0x181c2be86930d32)) (q (w 0xdf408d814519d2 0x1cdc1a8821b0706 0x14e3c28aa30552 0x2a629d844b0a39) (w 0x1a4c31a86651199 0x121c1ef846c8237 0x1b2c4a280a30a56 0x95c4f982230006))) (q (q (w 0x65c2b281bb006a 0x18e412387790b62 0x11042f480990daa 0x181c3008ce90efe) (w 0x1ddc054811b0bee 0x1e143c387810ee6 0x20ac42d40a3844e 0x39840b3815f0752)) (q (w 0x5161be85470a7e 0x225c54b8a2d1c31 0x73c0e6814508c2 0x33fc4c388330792) (w 0x1de43be81970abe 0x17a404c8303048e 0x17dc3038ce90882 0x89c1c187870f02)))) (q (q (q (w 0x1dfc1fe82a906a2 0x1e1c054811a8133 0xe0c0518a9f0132 0x1e1455182a906a2) (w 0x216c5618bdc8133 0x28e1be8cdd09f2 0x10cc1ee80d309a5 0x3f424384f318f2)) (q (w 0x20ac36a814501f6 0x3374051885b0eee 0x1a4c1b3877f0bee 0x141c3bc869716ce) (w 0x14c04c84fd099a 0x1e0455183510552 0x14e3c2873706fa 0x1ddc2438c490865))) (q (q (w 0xac404980bf0102 0x564242871b15ca 0x1dcc2a1853f02de 0x3fc0be84410f02) (w 0x149204ccce90ef2 0xac404980bf090e 0x1b3c38d8ae50de2 0x304c0b7815b090a)) (q (w 0xdd43bc85430a7e 0xaec04c882b06e6 0x1dcc0be804b006a 0x11041c187870f02) (w 0x149c29c853719d2 0x12e39b878500a6 0x151c730815f1055 0x26624a80538a7e)))))) (q (q (q (q (q (w 0x24c09840a38eee 0x319c27580b71422 0x37ec040876f140a 0xa7405183fd09f2) (w 0xe0c3c385f50e36 0x19cc329817d0c2a 0x192434780350cea 0x2d2054c7790caa)) (q (w 0x26ac41540d39556 0xff43b7888b01f6 0x1c6c05486150146 0x1e1c0be87790bea) (w 0x57c17540a38706 0x14fc2a38e610572 0x1ddc3be8495194a 0x216c35f80f30e1e))) (q (q (w 0x1e1c1be80a3006a 0x28e0be86150706 0x44081876f0f15 0x1afc04080b7006a) (w 0x1c6c3bb809309f2 0x14fc2fa8485092a 0x33a43bc817d0c2a 0x28c29385390a6e)) (q (w 0x1cdc1c187870096 0x273401a404b818e 0x12c299877a8147 0x1dec0c28e508153) (w 0x12c3bd85330096 0x12c27b877a818f 0x4c44ec85548263 0x61430a80c70152)))) (q (q (q (w 0x1dea054c04b0ef6 0x21da063c04b190a 0x130c63980351062 0x143c2e887871882) (w 0x1534225828919d2 0x2a439b861506fa 0x2a6025877b018e 0x14cc05484f70aa9)) (q (w 0x62c3bc804b0ef6 0x26fa054c04b0ef6 0x12c46748c2d178a 0x13dc0c58c8512aa) (w 0x1e14025877b0a66 0x12dc64240c78152 0x1dec0548785018e 0x167c5e1404b8096))) (q (q (w 0x31e06b80948153 0x4aa098c4cf0dfd 0x1e7440d414585f2 0xd20a9c7370ee2) (w 0x1dc406b80f311be 0x40459c41558096 0x606092812b1686 0x255467485151acd)) (q (w 0x33a4258887e830b 0x1dc211ec533037e 0x2ed434a43518096 0x3cc01a43838c12) (w 0x10dc29b898481e7 0xb1e16380348833 0x33d2179c2f30069 0x39c41c78b170452))))) (q (q (q (q (w 0xa24642446d864a 0xd5e1ab803488df 0xd20dcc1b90069 0xb7c01a41ad835a) (w 0xb8e171803485bf 0xd2170c2e10069 0xd2c01a433f867e 0xb9617280348697)) (q (w 0xd216ec2dd0069 0x3b401a40f781ee 0x3d607a803481db 0xd2241c6610069) (w 0xbc401a44a18cc6 0xbd617a803485e3 0xd20d9c1b30069 0xb1401a42d985b2))) (q (q (w 0xd161a28034858b 0xd21a3c3470069 0x6ec01a41b5836a 0x6f60de80348377) (w 0x70a17cc2cb05f1 0xb6c01a41c38596 0xd6e1ad803485b7 0xd225cc8850069)) (q (w 0xa401a44fd91d6 0x141e44e80348053 0xd2292c9830069 0x25cc01a454b9266) (w 0x15564ba80348a9b 0xd21b2c2cb06c9 0x20e401a45b196ee 0x198652080348bc7)))) (q (q (q (w 0xd2331c9430069 0xd6401a46278c4e 0x19fe5a7803486b3 0xd2347c8710069) (w 0x2f3c01a46d59762 0x1bde5d480348db7 0xd23cdcb310069 0xb2c53e4831959e)) (q (w 0x219e63680349073 0xd22e0c5c10069 0x228401a470f8e1e 0x21de677803490e3) (w 0xd23b0c7610069 0x20dc01a487f998a 0x221669f8034906f 0xd244bcd410069))) (q (q (w 0xdfc01a489d92ba 0x2186430803486ff 0xd2450c2cb1b65 0xb2c1af48bf9802) (w 0x23364ff803486bf 0x29ea110c2cb0441 0x2adc01a48eb8596 0x8ee165823a920f)) (q (w 0xd23e2c2cb0f89 0x288401a49159416 0x250e1658b9c9267 0xd2077c0ef0069) (w 0xb2c0a84955961e 0x256e5a5803482a3 0xd20a3c1470069 0xb9c01a4927924e))))))) (q (q (q (q (q (q (w 0x1afe35f803485cf 0xd222dc45b0069 0x1e3c01a41438286 0xd3e1a780348f1f) (w 0xd2397c72f0069 0x105c01a45358a6a 0x5161658144806b 0xb2e1e488810fa1)) (q (w 0x7ba1e4c4f70831 0x20e45a14417851e 0x95c46c81ea8833 0x1cfe00f873e9073) (w 0x1a9a440c2f30745 0x1874367840b07c2 0x1a0434186691c7e 0xdcc1ba86ce92bb))) (q (q (w 0x356c16b49738d4e 0x25bc2bb42d781ca 0x188c205864b038a 0x7b41dd81970b92) (w 0x105c4bf8499160a 0x1854147806712be 0x33c2205c1df07fa 0xe6c68c495f81e2)) (q (w 0xb1432e439b928e 0x127c255496f8cea 0xb141a282e48957 0x12ac62080f8868b) (w 0x3e6299855916b6 0x2ea4bac5550af1 0x1a6a05dc3ed1782 0x18342d18e2d12d2)))) (q (q (q (w 0x195c32984f107d6 0x1a9a1f5c3ed09d6 0x31c24b4ccb91b4a 0x174e2e585d3193a) (w 0x1eca4c1c5611b0d 0x14545484985819a 0x33fc3f249ab8a1e 0xf745c6857c937f)) (q (w 0x13d429989791316 0x31dc499809e939b 0x15540be81870696 0x1ec1e888cd0076) (w 0x24ce17981bd10ce 0x1f924ebc18700ad 0xc5c1cd89c50bc2 0x20c25a8cdd0576))) (q (q (w 0x1c943a182b113ae 0x300c2a1816f02d6 0x14cc29b85390fc6 0x1fb455188530a4e) (w 0x19cc29b86928107 0x13c408682e28563 0x1e6a1cdc99f1c76 0x14cc4be479b8312)) (q (w 0x23944fd878290a7 0x5d60ba8abe8f07 0x25f65488deb1411 0x132c17484c112e5) (w 0x34045c349d98c8a 0x55a4edca4306ce 0x56c175471d8e3a 0x3fc176415982b2))))) (q (q (q (q (w 0x112c5d0415b8392 0x1ea24f2c533190a 0x48a4fbcba30bea 0x27ee03884f90206) (w 0x27fe07880eb085d 0x176c19d86dd0e11 0x33dc19281d08677 0x14a437841d19b7e)) (q (w 0x282e2a38543091e 0x227c492c9251a19 0x18c2506c0e517ae 0x23ba318c90304be) (w 0xb8236cc3290db2 0x2762508c35b01e6 0x9644564a218c82 0x172c6b7425584aa))) (q (q (w 0x1a0460986830cd2 0x289616382e084b3 0x3492513c1ad1041 0x166c4c14a2d84ee) (w 0x1e141b38b6c9307 0x1e7414881730712 0x387a148c7370ee2 0x12ac2a84a31892e)) (q (w 0x12c5c487709483 0x291e26384d6948b 0x294632f85330f99 0x14cc5cc84f7193d) (w 0x13dc2a84a63885a 0x15fc2998a630962 0xf244e08ce894c7 0x14cc2bf8b5f09ee)))) (q (q (q (w 0x14cc27b8b9694d7 0x13dc003871a94f7 0x17446748a7b0522 0x1e1c2bf8a6314d6) (w 0x2a6442e400794a2 0x1dec02580068523 0x25da522ca45000f 0x3dc0ab416d82da)) (q (w 0x1f2467440f78116 0x10fc2cc8601185a 0x1dc45c4877a92ef 0x29143bf804b12ee) (w 0x20ac0de8cf094c7 0xeec1b7815302aa 0x2f741ee80fb080e 0x154c0398c431622))) (q (q (w 0x13dc33c85330c16 0x2d1c3bd818906fa 0x29143bf8a630f0a 0x121464541558eee) (w 0x1dec27b818902aa 0x298c3bb8785168e 0x29ae5d1871a82ab 0xd44531878502aa)) (q (w 0x29146e4877e82ab 0x29ee0aa87870cbe 0x298c3c28171165d 0x298e53d87710eee) (w 0x1e1c5318a510ef5 0x29443c3415582aa 0x12ac46d8ade94c7 0x158462084f50eda)))))) (q (q (q (q (q (w 0x2b7a3b6c3ed0b36 0x186c2624a7b8022 0x37ec2398e090056 0x13161e88ae10842) (w 0x1bfc4888dd911b5 0x166c2b08a7b098a 0x13e43b683ed1592 0x29143bf8155098b)) (q (w 0x186c4c18ab88c37 0x29143bf815507da 0x13346c384f282ab 0xfb42cd85610a4e) (w 0x23ba262c155098a 0x187c1c285c91162 0x1e1424a8c4f0a8e 0x158436c84a10c02))) (q (q (w 0x17dc3bc87870eee 0x1db6542867c8c37 0x256c1dd88e10f09 0x12843b685c90ae6) (w 0xf7471082650db2 0x1dc430d858f0b22 0x1ddc2b081550a4e 0x12c3bc8787098a)) (q (w 0x55429387cc8edb 0x182a3b6c76d0cbe 0x54c2f984f71186 0x554293804b14a2) (w 0x22c63bd81db0432 0x22c246dc4890c3d 0x15842c881fb0eda 0x22c63b6877b12ee)))) (q (q (q (w 0x102424c80611bdd 0x9741338785080e 0x7ec3bb81db14ca 0x36e42c783dd0b22) (w 0x15d41dd88d50072 0x163c26288b10ae6 0x99434d42678ac2 0x1644133864903b6)) (q (w 0x15840aa852703f6 0x3c40c084c284cf 0x182c2a988c305f2 0x18045d784f702fe) (w 0x1e1c63987370096 0x149c3bc84a10cbe 0x1dec262856102aa 0x15d2458c2670eda))) (q (q (w 0x182c07881510476 0x12c30084f702fe 0x1dec2b081550a4e 0x19e445882670eda) (w 0x298c3bc8c730e6e 0x35c20a8c76d0ef6 0x6242bc85530776 0x182c38d83dd037a)) (q (w 0x1e1427b8b5512b2 0x54402586010ee2 0x1dec13385f71162 0x15840aa85270eda) (w 0x154a0a8c4c50eee 0x624305893f1886 0x16640aa852709ee 0x117c3b8423b82a2))))) (q (q (q (q (w 0x3032133c4950096 0x1dec39b89eb0a56 0x1e040b3818902f6 0x22f43c2476d8ee6) (w 0x13143bb81510b32 0x22c6025877102e2 0x25bc09a82d911f5 0x1334339850d0cba)) (q (w 0x182c2a98c430f36 0x22c43bd84f70da6 0x15840aa85270eda 0x1dc40a885990f0a) (w 0x16643c28a6b0096 0x4d6025877102a2 0x12c3b88ba30f09 0xfe45a4818085b3))) (q (q (w 0x8ee11d84f70312 0x60630580f10301 0x349c30f846b1bed 0x1a345f483db0b92) (w 0x13cc3c38653098e 0x21941fc83170652 0x35c0848b4909fe 0x1cdc29387730f02)) (q (w 0x42624a877916e6 0x11ae03681030241 0x245c5a6813109e5 0x42423589990242) (w 0x1cdc293876d0302 0x1e1424a877916e6 0xb6438d823b0ef6 0x4d417c8b730e6e)))) (q (q (q (w 0x1ddc0a8859902aa 0x12c3b88779098a 0x1dec5ec86968213 0x1cdc194871b0476) (w 0xbe45b9878705b2 0x42432484a10cbe 0x5442cc81550a4e 0x42602587710ef2)) (q (w 0x101a098c4f71c0d 0xe3209ac3bd091e 0xe220a8c179050a 0x381454841818eaa) (w 0x15e40158421084a 0xf4426686570c9a 0x188c4c7838c8477 0x1c6c6ea877b02f2))) (q (q (w 0x1e142428dfb0956 0x8ec2d28764898b 0x55429381090ca6 0x8ec2d284c51782) (w 0x1dc40aa852707a2 0x8ee26686530096 0xedc1f7810309e1 0x55429384cf0476)) (q (w 0x5244e382e48477 0x25c67486730a1a 0x149c25081bd122a 0x3c441583d102aa) (w 0x1bfc03d80fb140a 0xdbc02d84ed0202 0x12c3b881550a4e 0xae417241498476)))))))) (q (q (q (q (q (q (w 0x3d41c482eb062e 0x5a470184a1037a 0x1bfc1b781490e6e 0x16c02587710202) (w 0x149c11d84ed01f6 0x2a5202dc4f902aa 0x16cc11883db0c2a 0x33cc4768cfd1532)) (q (w 0x1dcc3c083290db2 0x1ddc3bc87870aca 0x8ee0b88a488293 0x1dc43b987810a52) (w 0x2d72262c7870096 0x136426583e30036 0x123c09a8161081a 0xef621483bd07b6))) (q (q (w 0x5241de80c30989 0x1dfc0aa87730f0e 0x1ddc02587710212 0x1e120a4c77900b6) (w 0x1ddc41684298186 0x12c3b8805b0292 0x1dfc00381550a56 0x270c3b840078212)) (q (w 0x214a02dc7370096 0xe240b3810989ee 0x143c674831106ce 0x1c02d87870a2a) (w 0x196c08680a28293 0x208c23e88530dfe 0x13dc5c78e530da6 0xc5c19380a38a62)))) (q (q (q (w 0x33a402587710292 0x1e1c32f85150a1e 0x16e003873700b6 0x4220a4c1bd05c9) (w 0x145c2888ce902fe 0x10ca02dc00700b6 0x1e0406b867f007a 0x11441541098ef2)) (q (w 0x304c5064045915a 0x55619488df0576 0x176429f827b0879 0x1a843648709090e) (w 0x33cc0d486b90d82 0x199c3348cfd07b6 0xca42b286810c7a 0x304a21ec8df01ca))) (q (q (w 0xca4340843d0c7e 0x1dcc3c0804b0ee2 0x16c3bd87770ef2 0x16c26e877a887b) (w 0x1dec2148776898b 0x1b5437f442980b6 0x14740de81fb0a12 0x16643a685790c36)) (q (w 0x1c33c877b0852 0x158421e84a100b6 0x235422887968853 0x131418b84290a42) (w 0x34e438d817b01e6 0x14843bd8777087a 0x10a602d80070cf2 0x1316294852b0475))))) (q (q (q (q (w 0x1dcc3c0852b077a 0x15ca1decb890ef2 0x19444a8845708a2 0xef430a85b31732) (w 0x10a43bf8b890a4e 0x10f425080071246 0x16c3bd86790eee 0x99c3c243bd86a2)) (q (w 0xef43c386db04cf 0x10a63bb805b0ef6 0x25ac2ef83830a0d 0x151c24284950f0a) (w 0x1dec214873702ee 0x1e1c336877700b6 0x10a60258771077a 0x12c3b88b730ef1))) (q (q (w 0x33a40df8266887b 0x10f439b85130a36 0x16c3bd80070852 0x16e1de87870eee) (w 0x3032133c2230865 0x2dcc45f87850a52 0x5dc2a1854708c6 0x1dcc3c087370a42)) (q (w 0x1de429d805b000e 0x2e3c0a486fe877b 0x2a446748bef1c76 0x144c28d835b09f2) (w 0x3cc250805b000e 0x2e44271818e8293 0x39d45ac8a4f0a52 0x118c29e81490f0e)))) (q (q (q (w 0x15943b987810a4e 0x1de41de805b07fa 0x2a420a4c45f1712 0x1e1c5ee84f10a36) (w 0x1e040aa84f91332 0xef402d80070aca 0x2e2429381490ef2 0x1444674414986a2)) (q (w 0x5243bd80070a2e 0x1bfc1e88bc0831f 0xef624f882f0202 0x145428789ab19d2) (w 0x1dec3a984f5000e 0x54a214c05b0292 0xef20a9c4290096 0x145c288818f1522))) (q (q (w 0x1dec27a875302a6 0x1e003805b0292 0x145c2888e2719d1 0x12dc16c405b82fe) (w 0x33a42968cb70aa6 0xff408086ff16d2 0x5fc02d819309f2 0x1b4c37f405b9692)) (q (w 0x5fc27c805b1a8e 0x33cc5a0405b975a 0x172c5688a1f0eae 0x2bac674414982e2) (w 0x149c38d860b07d6 0x2c443c285430bea 0x20da0a9c3ed09f2 0x63e27c895705f2)))))) (q (q (q (q (w 0x27ec35a82f901e5 0x5243c3818f0dfe 0x1e043c2804b0ee2 0x1dec003877d0ee6) (w 0xb660c8877900b6 0x195c6de84ad1729 0x2c444008a6d0a72 0x167c1f684f9153e)) (q (w 0x2b7216cc2d9077b 0x13e40038bef1642 0x20cc30b85448853 0x1e1c0c7842907ba) (w 0x1dec3bf877d0b96 0x1e14025877100b6 0x10f616c80070b5e 0x10841f78b490289))) (q (q (w 0x2ccc1dd871b0102 0x13e4003877d14c2 0x5163b8805b0ef6 0xfbc37f84cf0f3d) (w 0x1e1c293818f0852 0x1df40a285cb087a 0x1e14025877f09f2 0x51616c80070b5e)) (q (w 0x51441b81490f0d 0x1df43b987810f0a 0x1de402d877b000e 0x2e220a2c04b0ee2) (w 0x20dc3c38a4d098a 0x1dfc3be87730f02 0x16c3bd800705b2 0x185402587710ef2)))) (q (q (q (w 0x15a467e42d9828a 0x10a61948cf311de 0x14dc5e288830dfd 0x21d41c18348887b) (w 0x33a422fc4ad0bca 0x19b40df818f087a 0x51416c84290f0e 0x1df43bc804b0ee2)) (q (w 0x1e120a2c4f9000e 0x17f454b418f966e 0x2a0c36686eb0e16 0x1cd44f58a5b0a8e) (w 0xb661de877f0abe 0x1dc438d818f0c2a 0x5140b3817d02f6 0x1df43bc87730f02))) (w 0x16c3bd83fd000e 0x28b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,1139543210634780829),(3,15369306152),(4,1769950938648330244),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,37936372719621),(19,66498889919009148548333701),(20,846777894210412596),(26,55615199897253658359308340),(27,27490945146916),(34,4161183751),(37,12953387048),(38,574474001738252496559116836999),(41,6510215221),(42,13825794191),(43,132504104468532),(45,1013420428352528424),(59,16980435151),(65,869289293599375401),(71,85771571437662),(74,68723033743380),(76,62128917127221),(78,139104395731133),(80,8781695141207990845641),(81,626471412655366093136145580072),(82,977336650919747620),(83,12027736547206319644740),(84,1085498367583789222),(89,134705074192534),(91,62871743399174749788635270),(93,8855477605655723450564),(97,62128917127233),(99,81922005311517),(101,6936696433976968110220),(102,131954348261448),(103,55531042054180),(104,121508518387858),(105,72239811696543703319511174),(118,10000425012),(119,1080950232232017972),(121,10537312308),(122,10000310324),(123,66497856775238581174181940),(124,123709555286176),(132,50780677372532800467927080),(135,122059885166753),(141,8892402622299068825725),(152,1013431976714698897),(154,436895898267099206),(157,309517048606306346713332465668),(159,72846562326921515114274992),(161,869298093786439732),(162,990902430215675944),(163,16912449588),(164,2535581006945598197921993600802856),(168,436884902143959057),(169,72544072477955694883307552),(170,309517050045350567037282721832),(172,3355713563),(173,3355779079),(176,37782510936674313209126941),(182,68723839246353),(186,53331481567249),(192,35738289020960),(194,626470505961050937153329299496),(200,15503794323),(201,1013430876330598560),(202,1139543212245352635),(211,10773132750418941878276),(212,10773348923201055662084),(213,10773348927599370608644),(214,95119098552372),(215,8892362080556102787110),(217,92919806599220),(218,125905424130100),(220,95118829854772),(221,125905692565556),(222,125905155432500),(223,16980517071),(225,1026913085091250229),(232,9683585821446271112730386102020535652054009528326),(238,126456656355462),(241,1010196855158174859230102298690),(248,53331682893841),(251,9298244506562213519399),(253,1071984270166999175),(262,114905475432480),(265,152464114477142015958780081212701322723377),(266,42041906573286160531265475046471565472),(267,307041168638452088749129302044),(270,436884902143926289),(271,1139542662556950734),(272,7416455896730692649013),(273,14647097636781151133702),(274,12483674284),(283,563005484463398985),(285,20771459326489341248638879541058093121),(286,76473450434698600726724648),(288,6510329873),(290,106115557081140),(295,122052703576102),(297,4058562946884010631206),(298,7449518127),(299,3557064724),(300,20771479608885947324254806158543724548),(301,46732801286149),(303,12819341489),(307,982956430863109539381197053958),(316,382851053202612229),(318,454910296507981853),(324,14497226959),(328,2535563667321644988466722431680556),(329,119687788433222472697184272),(330,277330607695589446404865884176),(334,106115355779217),(344,1949915),(346,1085493419378811013),(347,127008492822678),(350,722987209224391705216009207848),(351,2150098844208105591415719610859524),(354,12550823988),(355,12013690932),(356,7748474768760792842387),(357,454910295165534213),(361,7121271962747810267156),(362,477438192128532521),(363,46733271146501),(364,180355972021268803142171644696034605740677402538016785),(365,103914923008052),(366,846777896022474804),(367,9002857885867223318580),(368,9002857885867223187508),(369,9002839868169239298100),(370,9002857882567748780084),(371,950360687451996212),(376,106115288604724),(377,12953526324),(378,12416524340),(380,105565532782645),(383,1031430430090666036),(384,53881573187643),(385,1085493418036633776),(386,2535581006945598112348652878282796),(387,4501275802401721557015),(389,62128917127197),(392,16980385982),(393,14899699867),(397,262472607583828641704283832352),(401,8389091357),(405,2292174755704676234238833056808989),(411,68727060406301),(412,782403796863485137507091390469),(413,2515296122367639835612800574914588),(414,307041168527758110209454997532),(415,106115557187636),(416,12953395357),(417,80273342496881),(418,9002853371271070253108),(419,139100906020916),(420,139100905914525),(421,106115557072948),(422,106115556941876),(423,626471413208862993689460506676),(424,11274813480),(425,722987209224468274106188791845),(427,103915459944500),(428,1139543209829457972),(429,139100905775156),(430,1842008532686258180),(431,7084410015748688412725),(432,53331213131793),(433,562985690569449504),(434,1135011021691519029),(447,76473007604740136787935272),(449,1126032413833167023),(453,53332622827593),(456,16980385985),(457,972878685320405128),(459,463910897015136273),(461,67103352873854658701066292),(469,80273342496835),(470,262473514794756239832910438404),(471,3689691127350883926025),(472,262468981064588178354757353476),(473,108311694327940),(474,109411205955716),(475,116008275722372),(476,124804368744580),(478,132506654941352),(479,508962288800735305),(481,1085494517749522601),(482,8781690566129905639429),(484,126458938482888),(485,11953940561512800755716),(489,1031444175261311109),(490,125358017413317),(491,112163609419908),(492,125357748953220),(493,46734747738185),(498,262470492037476336092599304198),(499,1468229558850871302),(501,1040453574210478281),(507,69823804943402543954854023),(509,1035941177416278150),(517,1031386441974095889),(519,139101174472756),(520,132506655170726),(522,1103508367442903240),(523,508929300297293832),(524,7969822190145362780213),(532,563005484463300661),(533,15053020595190753755202),(535,112709740839044),(537,3911092592480604028934),(538,113809252466820),(540,122059885191318),(541,120406322233476),(543,132506655170767),(548,8892402629995449065648),(557,8855410043413364736052),(559,9335178533708785852573),(563,52232104517700),(565,828750302299693191),(566,562985691106353184),(567,123709555335361),(568,8523413677835724046471),(571,118761350357142),(573,14899962046),(574,131406136729750),(575,122608365469839),(577,16980549684),(590,101553901355192311743774736),(592,16443547700),(595,8302025743848468381841),(596,626465065462789748402316451976),(597,1080987620258488521),(604,972883632921313332),(606,16175079569),(607,8855513638850856026253),(608,56631425908743),(610,2535578531065593414143236869996609),(616,604183051523804589621272600754),(622,6510092348),(625,148380726276937133354443399985792811409452),(627,571996608583481896766594908208),(638,103915527053364),(639,52232909922324),(640,596759340961165404463147909288),(641,6510157841),(642,4612194980715181809705),(643,139100905914420),(658,8449437545956878884916),(663,68010268680582400213254172),(666,8855410039015318200372),(672,9224227782912893386800),(676,328789163828871185),(677,7121298997546895679540),(678,1022420481855488052),(679,139103590539457),(682,1022418281489924148),(685,309517048311104395588531273732),(689,15436906723),(691,16443621598),(694,127008090243207),(695,9261130317296189997108),(699,1062977070777794724),(702,15973728467),(705,999917871914868819),(707,3910988990995329368068),(709,1076488417469587590),(710,75566387121590955981201558),(728,8449437541009076674612),(731,55531042127949),(734,7181492294),(736,9335065901383682261044),(737,1139514613868953628),(738,8302030241949530955840),(739,68726725025851),(744,16108011739),(745,2535581007852476854415173825634308),(749,13429788193594314162220),(750,13429788191944442781740),(753,139102986444852),(758,1139536614571491485),(760,382843356084346909),(761,1135039063399170220),(762,7584096273),(767,5111771407403501718994232312144005),(769,8389091381),(770,8892375605650314879142),(773,1080990919061864580),(777,116011966808201),(787,1139543209829400628),(789,70126147069782688925884552),(792,9335137999664952705213),(795,2150175607069564678944540112306220),(803,8389492787),(807,139104060407987),(816,1139542110049198132),(817,7121303501146523074612),(823,17614319710174790093428444218620420100),(824,486444289657118765),(827,864776898751397949),(829,307041168638452084350478680086),(837,139104060407996),(839,58337607600927875240460340),(846,1751936540138848260),(847,16845750444),(848,1751958533056086060),(849,1787965337157812228),(850,46732801245204),(851,1823994134176776196),(852,4362412049),(853,8855337954478413062225),(856,15089760920264280948740),(858,110513267933319),(859,685850821877394178768682688578),(861,2400521),(862,3252517),(863,1080974424440832052),(864,3350821),(865,851242456342577193),(866,252559716987521837668862312452),(867,83818490240791988222528740582297692281824029912121348),(868,14352044320389790793794),(869,1783483730447679532),(870,14499618272979467206722),(871,1819512527466643500),(872,1842030525603495980),(873,1843347),(874,10335969332),(875,262462633392378466706752110620),(876,8560320643241081315381),(878,3350845),(879,131948576776265),(881,3252549),(882,33853944789817235360546820),(884,4612190468319729909813),(886,3252551),(888,14942340130748496445506),(889,3318097),(890,14610298737421724516418),(891,972878685320405044),(892,80273342496875),(893,594245072100710509292062048272),(894,18611342116591660544963595480997298192),(896,1026900988382969956),(902,900800198816596040),(903,6789068420597026693172),(904,80273342496852),(905,864771401797632064),(906,1134987379439861884),(908,37480722203630075017445425),(910,56826376431345253139759244),(912,657604719426961424),(919,6936804489577269633076),(924,14966071325),(927,2535581007851886648687804327264297),(937,125909182521479),(939,563012080190726176),(940,1013431426018943109),(941,131951194325124),(942,1085494517548261569),(943,55528894308372),(944,8449514115398290702388),(945,3800484189480675614761),(947,2150145887743171664255145149235206),(948,626470203840285489743847989396),(949,9335137996365679403184),(951,72541342125621964941361205),(954,1035908187637710950),(961,37783064316475226951352340),(964,2150190453584585937943940529537028),(965,594276508267553501820363112594),(966,7121289987050045800602),(967,905324691513827380),(968,972886381230301216),(969,20771337592412197324946041076980236332),(970,137451705589927),(972,68727060865092),(973,8302007711853611884596),(974,9298023796647515365416),(975,122060287918227),(977,1008886589873487968),(984,4362510358),(987,131951529967748),(989,106115490054289),(991,454900949786730537),(992,1134992872366907445),(993,2150145887743245451231439786057734),(994,864759856120029237),(995,56631627259945),(996,8892402627798036652237),(998,139104597295324),(1000,454892702778163205),(1006,131948576514089),(1013,22542538678277),(1019,26391030702085),(1028,62129655373895),(1032,56629211340841),(1034,8412417914133369233458),(1036,4362567712),(1037,4362567709),(1038,76472860120873842840051777),(1039,68726725189700),(1040,12953575596),(1041,139102718148815),(1042,56629546762262),(1043,68010268698602297154052241),(1044,66498963579883003948712076),(1045,4161183766),(1046,139104396026076),(1048,6788964824609578360884),(1049,60480052568134),(1050,139104597278908),(1051,139102986149940),(1052,309517049491786097645614039048),(1053,14563409992),(1054,7416338797642285908103),(1055,132506655170758),(1056,76473561187226685007274180),(1057,53331616145440),(1058,127008962584742),(1059,1040450275272892566),(1060,139104597409980),(1061,3726625148993387438100),(1062,30225949719762040749342724),(1063,123708548235399),(1064,106115355779241),(1065,123709555335328),(1066,1139543212245614780),(1067,139104060145843),(1068,56628070391816),(1069,101709120962600),(1070,262470492037476332793191841836),(1071,118760544583763),(1072,1139511871331786804),(1073,110514274451588),(1074,4026966036),(1075,7969898769481238356020),(1076,113262516625542),(1077,105015239254048),(1078,81919253839900),(1079,8560262140434176327816),(1080,8892330548760904278068),(1081,1139543211641512124),(1082,1139543210634739869),(1083,1139532764401786932),(1084,72846340790327503502999688),(1085,88521222914112),(1086,9335052421375286984858),(1087,106114214789172),(1088,869299194304921652),(1090,828757999954927668),(1091,1139544859096842397),(1092,68727060865084),(1093,905311496099233937),(1094,7969898769482849108113),(1095,972878683708776469),(1096,7969822190145429897349),(1097,46733271146516),(1098,16980492510),(1099,9335052401580386189364),(1100,9335047902374241239068),(1101,105015240130715),(1102,1139511871801630772),(1103,4026966052),(1104,7379400237759766896661),(1105,4612172462716843630628),(1106,139101979844796),(1107,1126030763290583230),(1108,32038969428721474224758790),(1109,9335097462319832735908),(1110,4161183782),(1111,59380406591556),(1113,454892702644117542),(1114,1139544861311721650),(1115,46734747541533),(1116,454910296507981865),(1117,8412616123095850721344),(1118,62128917127200),(1119,1139543212245458996),(1120,1085498367650955437),(1121,123708816728197),(1122,14966071328),(1123,62128917299217),(1124,55531042127945),(1125,14026547232),(1126,869298093182582836),(1127,16845873277),(1128,8855464086055177527368),(1129,1099002568590713010),(1131,68727664549941),(1132,309517049491786097645614063637),(1133,508967238280798281),(1134,508960089106333704),(1135,68723839246356),(1137,626463553899457148871869874316),(1138,68726725189652),(1139,900812291229392936),(1140,70125999554385140944257157),(1141,851272699623800885),(1142,8389287996),(1143,68725181546556),(1144,454910296977907782),(1145,2150175607070007400802309141545004),(1146,4169419059958408093734),(1147,563012082606710829),(1148,900799097895395409),(1150,58337681405931764137042065),(1151,900801843922632732),(1152,4362387478),(1153,16980492478),(1154,3557081110),(1155,9261292448533921988660),(1156,309519165997544756919495188526),(1157,999909628732162193),(1158,4868332964281059952613237246247048),(1159,7674566190327676371077),(1161,46733271146525),(1164,4362510374),(1165,9999917138),(1166,6510329885),(1167,8412616123095850827840),(1168,37783101304533468181610500),(1169,138553499295951),(1170,262473513872351464558688509956),(1171,1130504672546816052),(1172,436884902009708561),(1173,9003056068993060470893),(1174,9297915703653281800232),(1175,1085498367650930864),(1176,37783101291024869128208413),(1177,69218973071707000684978228),(1178,463926291318824992),(1179,131956026753228),(1180,14610330271413866733609),(1181,8523413684433733386406),(1182,1040455223477944527),(1183,123709756735686),(1184,454910296507842580),(1185,7181320245),(1186,8275532637153536987395295413813292),(1187,106115557081245),(1188,139104396042430),(1189,1080987620459790493),(1190,623997346519030679877415796892),(1191,14966071361),(1193,76473782561597090781634601),(1194,69217939977452939333476404),(1195,7969898764533436227717),(1197,8892402629997194158132),(1198,1393950400151763934008890606231998172577726468),(1199,7231862353554427674757),(1200,7969930299079226622021),(1201,1013428673213153412),(1202,1139542661952815261),(1203,95668787273879),(1204,67294317402788548294547841876412743684),(1206,17614339910880350967769306588158156806),(1207,1099002567986733108),(1208,1071983718196297894),(1209,32038969473756369778688004),(1210,604184865318294815094921658420),(1212,123709555261590),(1213,9298172445126060277967),(1214,4888635184552708069900811089543232),(1215,508966136420106257),(1216,1044962121103253649),(1218,131948912115776),(1219,60480052568102),(1220,8412580057467071602752),(1221,123709555359894),(1222,508963387104108580),(1223,137453852549183),(1224,1080943079768596521),(1225,56631627399206),(1226,132507124637873),(1227,1080943081043664937),(1228,10133970997),(1229,8855337954475728314409),(1230,8855486621102590460072),(1231,134705074340038),(1232,1080969473349263401),(1233,132506050871468),(1234,9298194926832661831741),(1235,7379400259749999550525),(1236,9298059818841827450941),(1237,1139534415615566023),(1238,14899175446),(1239,4612194980715517452305),(1240,2064491),(1241,9335137994714465665188),(1242,1085497268071956649),(1243,9298185943824139460677),(1244,9335047906772287815708),(1245,139103120654522),(1246,508942496181780497),(1247,1026877345527005220),(1248,1085491220020134095),(1249,8389140509),(1250,454896551270432809),(1251,12012994582),(1252,6493974569610130817105),(1253,7047444454062500708488),(1254,1013420427144126562),(1255,139103322202328),(1256,68726725320740),(1257,508960089106317320),(1258,62128917159968),(1259,132504104345652),(1260,2150190463256988754161039168552964),(1261,122052703469609),(1262,115462009700447),(1263,382843355748802580),(1264,16980361406),(1265,4362469408),(1266,123709555318977),(1267,138003206422678),(1268,60480052568105),(1269,6510305312),(1270,125359158239364),(1271,508942496047636512),(1272,7584178224),(1273,68723436593188),(1274,696387),(1275,123158188138513),(1276,4094124070),(1277,110511657222279),(1278,1080994217999442092),(1279,112710479159430),(1280,56631426072617),(1281,1139548161054449852),(1282,118761350357193),(1283,62128917176352),(1284,981897982156210240),(1285,122407650382616880071852064),(1286,17614299425296560176395397174130966549),(1287,56629010014249),(1288,9335151480773127938100),(1289,539803519761609985081052635269),(1290,309514329593235973809168154656),(1291,60480052248614),(1292,15053052129185513357344),(1293,563012082607079492),(1294,16912310332),(1295,68727060865060),(1296,262474421304676022566395363332),(1297,1010193228122421059865476087840),(1298,9002857885865209913396),(1299,869299742785708084),(1300,1024107),(1301,62128917061649),(1302,508963388110790697),(1303,1008885487811174433),(1304,436900845800923153),(1305,46733405241364),(1306,307042983687519092713074475052),(1307,6912614447),(1308,55531444805705),(1309,13221142548),(1310,6644473876),(1311,7181475876),(1312,72543851211630997967405257),(1313,56629546958889),(1315,116004181540884),(1316,20771459326489340990330418213413199904),(1317,8389009453),(1318,68726255427661),(1319,8389140539),(1321,7637744768020833730696),(1322,1135039613288546406),(1323,59380540940324),(1324,32040260844939413081341956),(1325,463924644199129120),(1326,12818202662),(1327,1085495069048963248),(1328,59380540940356),(1331,37480832969660160073408558),(1332,132506655113406),(1334,132506655146185),(1335,122407539720160235898421252),(1336,103908211408928),(1337,4612194980716322824252),(1338,108312969494662),(1339,68723839295520),(1340,9298059818841827352626),(1343,1085495069048881318),(1344,53330542067735),(1345,55531042119757),(1347,58830650777673),(1348,123314344747337198137344066),(1349,59380406591561),(1350,1008928926910218396),(1351,1139544862318100653),(1352,119860459282631),(1353,68725181653069),(1354,2271899778577775274351287710793772),(1355,12027772588649064546376),(1356,8389353532),(1357,14905446628855839596585),(1358,1085494518689112214),(1359,1085494518689112232),(1360,6107603012),(1361,132506050896044),(1362,1071983720075485350),(1363,7969714102104635875461),(1364,56627600588808),(1365,16040190086),(1367,56631627472937),(1369,508962289807368260),(1372,14698463382),(1373,17614299395583884019244364937715302404),(1374,122407650328573684744749122),(1376,132504104681649),(1378,648571678293106761),(1382,103912238129220),(1386,70125667467949770584162437),(1387,8389492827),(1390,70126110225834137407783044),(1391,8560329705973257404550),(1393,70126110225837986101665990),(1394,563001636575420442),(1395,1139542662556926158),(1396,10133946406),(1397,7969916788280344584325),(1399,66498484090639526938181777),(1400,137455128264879),(1401,436892599463739424),(1402,9999654948),(1403,563005485335814217),(1404,67),(1405,123704857116804),(1407,69823435981488475943780484),(1408,56629009989679),(1409,56629211316271),(1410,73753330465034202215948305),(1411,56631426162767),(1412,114912320364612),(1416,14698610886),(1417,88255311515560969450618884),(1418,1085494518957547718),(1420,1076486768202145926),(1421,119859250946199),(1422,53332622712861),(1426,1139548160853319900),(1427,139103322218702),(1428,132506654875825),(1429,454910296508121096),(1430,6510215197),(1431,508960090515644448),(1433,508966138030858257),(1437,508963389319012425),(1438,2550317075),(1439,112163609419941),(1442,563017029335531597),(1443,62128917299273),(1449,307042983687519092713074475045),(1450,508967235931873297),(1451,55531042054164),(1452,68723839180832),(1454,1918587496001439842308),(1455,1085491220154384585),(1456,12684107808),(1457,8892344075504718160017),(1459,137455128600798),(1461,137455128600766),(1462,132506252337342),(1463,292763116192899092),(1465,46733606690845),(1466,69218973103236599478550661),(1468,981890832444645522),(1469,1139540462862344349),(1471,905324691513852052),(1473,7121289985949593649174),(1474,58337459986447837458366600),(1475,60480052314153),(1476,6510329921),(1479,122060287893639),(1480,6510092336),(1481,9335137996365948010660),(1482,8560329697177835741351),(1484,1126031863674814670),(1485,8254898198),(1487,138003609223303),(1489,7583834129),(1490,1139536614907429021),(1491,68010268680581851062206621),(1495,127558852821199),(1497,123709823844560),(1499,563017027993190445),(1500,139103322202266),(1501,1013430877135978650),(1503,1139544861982818492),(1507,508967236401635369),(1508,68723839246372),(1509,127007687516310),(1510,72845344589573134576918664),(1512,41542289843806469263247130123075592328),(1514,69521425955102886645530758),(1517,10805059644),(1518,14698610838),(1520,122060489293974),(1521,279806488991681349564315828256),(1522,72846340934460285912645768),(1525,9335137996365948010692),(1526,869289845570257029),(1527,14497136787),(1528,1139540462862327995),(1530,1044962120431952038),(1532,29140413980717),(1533,139104395993295),(1534,9003096605238333579460),(1538,85771571437601),(1541,262463237744553761983627837444),(1543,1135026966690889852),(1544,53332622778385),(1545,68723033915437),(1546,131957436235919),(1548,68723839320093),(1549,73753035317191153793925269),(1550,454917444139032612),(1551,110016824881920224040419396),(1552,981897982155816976),(1554,76473782561670216627486877),(1555,132506655170761),(1556,138003609075862),(1557,1071978770393972886),(1558,132506655138011),(1559,123709152608406),(1560,15101214918),(1561,8892344075503711551645),(1562,62127776063527),(1564,1035947774888738918),(1566,122060287565959),(1567,122060287320199),(1568,127008694296777),(1569,1013429776952729733),(1570,9261337509272361509036),(1572,2150158272886700134584118252052486),(1573,2656412220204165152772),(1574,2028404386586195586886435954900998),(1575,508967237542551600),(1576,1008926177124515936),(1578,262470492037476332790507159556),(1579,14905446628854698606621),(1580,309519165997544756919495245870),(1581,1139534415548580038),(1583,60480052076566),(1584,76473561164705936614850716),(1585,454892702778335252),(1586,123155436830816),(1587,999917875270680711),(1588,122059280728199),(1589,4094124054),(1591,1918587497101152796676),(1593,68725181423645),(1596,262470492295739760873408970758),(1597,46733808017437),(1598,4612194980717127925777),(1602,15101198529),(1603,106113677393948),(1606,382843355815911461),(1607,15089914069593136472110),(1610,1044949476249747601),(1611,123709555359879),(1612,2089330849000532121624190774484996),(1613,20771337592412197214256570535516839982),(1616,279808000370424893023302664236),(1617,1139537164662710374),(1621,1819512527936544812),(1622,4161232934),(1623,277331515939669825596911108140),(1624,2150098845719447346883892655210500),(1625,454917444138770437),(1626,53331481927712),(1628,262463237744544753136515039236),(1629,454910297112125460),(1631,508942496182009897),(1632,68726724976693),(1633,4612194981816908292169),(1635,508942496182009901),(1636,563012080190865453),(1637,869298094524956832),(1639,562985691710398481),(1641,53331683188765),(1642,7674750854956036792462),(1644,2398355985748044619813),(1646,106115221553309),(1647,292768064666509353),(1650,869298094524932256),(1651,7121168344774156394517),(1652,981897982156013608),(1654,20771479616315401206964439781539463174),(1659,16616688747296235092697038377055305734),(1660,14905446628856040955950),(1662,68723503702052),(1663,56631627382820),(1665,1013431976446238880),(1666,8301759974836074430492),(1667,1008892638194090080),(1669,139101174309024),(1671,123705863176220),(1673,9335047910077265846336),(1674,72845750530553640209686664),(1675,2150158272886700121075516044279814),(1678,34088216305711),(1679,454899300049502253),(1680,11953981107103586623492),(1681,123705862881296),(1683,62126769430560),(1684,76171218979794942963597436),(1685,6789194548878142374023),(1686,8892199942722309013664),(1687,623994324093648022934819766405),(1688,5111761501465224958596606862622853),(1690,68010047270111171421732997),(1692,53331213426705),(1693,108310284640316),(1697,60480052543535),(1698,62129319985199),(1699,7969898751339095310469),(1701,7969930299079227113617),(1703,62129655373872),(1704,1139542110183596189),(1705,139103724904655),(1707,70126110248360382553465030),(1708,56629546786838),(1710,126455716831366),(1712,97314363261008),(1716,869295894964846749),(1717,869298094524989473),(1722,4169455109649369538630),(1723,97309530816520),(1724,436889300593090577),(1726,139103590424767),(1727,1139548160047956161),(1728,132506789093553),(1729,16980238526),(1733,139103724642493),(1734,619042563678297136745300852920),(1735,981897982156275784),(1739,1139542662556663982),(1740,2150098845719558045365482201071620),(1741,1139548160047816861),(1742,122105677222655503794348064),(1744,562979093835259945),(1745,122608030015634),(1750,1080990361922641959),(1751,7969714098256210960517),(1754,8486204891529061244949),(1755,15089945617330784911409),(1757,76473450466229837445472288),(1764,1139544861647274177),(1766,32989308690452),(1767,75566055071188231870718099),(1769,3099179116718851145732),(1771,35737684910100),(1773,55529364168745),(1774,851235858467405865),(1775,454892702778236933),(1776,56628405936150),(1777,8486403073003550941265),(1778,8412363878087015538769),(1779,12886466733),(1782,486445391383535689),(1784,626470203840285489743847989269),(1785,4058770141607484596265),(1788,604187283428337088971148689572),(1790,97311141625888),(1791,32988905840659),(1796,1085487370991116421),(1797,3099179117818564100100),(1799,563012082606973001),(1801,123709152633030),(1803,7181492262),(1805,619042864544620918604867977370),(1806,13429734148748914237484),(1809,1139543211641413805),(1810,123709152682185),(1815,124809469690054),(1816,999917874331041924),(1818,16107003952),(1820,132506655170695),(1824,7121298997547835326621),(1825,8301904132363334828189),(1827,67705159069679699609854000),(1830,4612194960923569856553),(1831,463926289976598566),(1833,16980492513),(1834,4612194985665198825513),(1835,463924642991120452),(1836,118761148956822),(1837,139104396026044),(1838,1139544859902181533),(1839,5704417299),(1840,6510215231),(1842,68725181480980),(1843,6510215247),(1844,686641072052567967518955442850182695172792525032847097860),(1845,563012081533165641),(1849,123709756735638),(1850,563003285440143392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de43b9878105b1 0x18541fe80070efa 0x25941f48d56831f 0x5240a987870b5e) (w 0x1e040b88547090a 0x1c3be87790ee6 0x51402d877b09f2 0x1bf20a2c3510f0a)) (q (w 0x1e042a38a83160e 0x1dfc2af87790ee6 0x63c1de80070efa 0x1dc430a83fd02e2) (w 0x1dec0a281498096 0x4cc4dd405b80b6 0x1334099c53710fa 0x35c17241458a26))) (q (q (w 0xfac2d78ae2831f 0xb661f4842d000e 0x10c01084cb16b9 0x2d5c46480cf080e) (w 0x30943bd849513a6 0x4f43bc835b0906 0x1c3be877711ce 0x119c5188068887b)) (q (w 0x88c00486f50d5e 0x17345508b5701ba 0xc446a8868a893f 0x127a284c5191ca6) (w 0x127e24a84070086 0x127c165c0e50595 0x10f4284877b13a6 0x17242e587870cda)))) (q (q (q (w 0x1de447387730f02 0x1c3be805b0eee 0x1de4545804b0ee2 0x1c3be805b0eee) (w 0x21d42898ce8887b 0xc5c26e449f906a 0x12c3b8849f0a13 0x127e21e8785037e)) (q (w 0x143e02585090ee1 0x21d467485130265 0x6fc24f864d0a1e 0x4ce025843d0f0a) (w 0x1b241c5c4670715 0xcb401081a70d72 0x23bc52684d9019e 0x2a8409987870852))) (q (q (w 0x1dcc3c0804b0ee2 0x1ddc003877d11ce 0x19c2099c77900b6 0x3234067449f8466) (w 0x176c11187048a1f 0x13dc4e781848a23 0x17540c2c78702fe 0x10f43c280070efa)) (q (w 0x32ea28ec1330ef6 0x29c32086ef0006 0x10346f6856b0086 0x1dcc28e8a83080e) (w 0x16c47387770ef2 0x29e21380070efa 0x42406781970b81 0x1de453085d50f0e))))) (q (q (q (q (w 0x1df402d88e70eee 0x109c099877b000e 0x394c52687868213 0x1c3be87790c02) (w 0x109c084877e884f 0x1dec21e8785014e 0x132451a40a78266 0x4264ef84d70652)) (q (w 0x134c26488ed1469 0x4261188109059e 0x1b04589802109b1 0x395c0848aa10856) (w 0x1e042af8a6119fe 0x239c3bb87790ee6 0x16c21e80070efa 0xf9c5954427814e))) (q (q (w 0x2c4c000801d0a3b 0x10ac36686c10dd6 0x63208c1d0992 0x118620684611655) (w 0x1a7401f804105d9 0x118400e81a70d72 0x30742b582310002 0x1e0432286410996)) (q (w 0x239c3bb87790ee6 0x109c05380070efa 0x239c3bc84d300b6 0x29e02d80070efa) (w 0x1de4213c32911dd 0x16c003877d11ce 0x10f43c28185014e 0x16e1a881330ef6)))) (q (q (q (w 0x1e1c3ce89ad0d01 0x8f2053c0fb00b6 0x157c4e680a7139e 0x13d42998a9f0efe) (w 0x29e003877d0096 0x25bc469851509a1 0x18044dd87cd0ac6 0x2fec729848310ee)) (q (w 0x1e7447741338a66 0x1dc42f881330f0e 0x239c02d87370096 0x29c3bc80070efa) (w 0x8c40b08a348097 0x121c24780cf1542 0x1ddc4738a8b0a8e 0x1de4003877d0ee6))) (q (q (w 0x52402d873702ee 0xd4430a804b0ef6 0xf746ba88ae8097 0x16bc2128c950776) (w 0x1c3be87790efe 0x20402584850f0a 0x1ddc38d815309f2 0x5dc2a384950936)) (q (w 0x12c3c2805b0e6e 0x1e1c4968888814f 0x1e1402d80070efa 0x11cc16c41498096) (w 0x20742a841538096 0x394c4e781530956 0x13d43c285330292 0x54e02580a70ef6)))))) (q (q (q (q (q (w 0x13d429989cf1481 0x141c051881c82c3 0xc444e7826d0f9a 0x120c3c285331ca6) (w 0x239c2f884f70292 0x16c39b81530096 0x1dec3bc80070efa 0x12cc0984007814e)) (q (w 0x1e00383508097 0x1a02dc51510e5 0x2a1c3ff40a385ee 0x6cc16e40a78fb6) (w 0x65c4d9413185e2 0x2be44b486ce8293 0x1040248b2a82a7 0x1c2878dda8083))) (q (q (w 0x79c23040498782 0x79e18c8cb8830b 0x8f657c82bb19ed 0x13ca16cc18719a9) (w 0x1a22089c4eb0226 0x282178c68713fa 0xca444440a18b3e 0x10f618b854c86a3)) (q (w 0x18da259c8431415 0x2bdc268c5431086 0x6c0218b5c8a1f 0x150228ac40d080e) (w 0xbdc43c45218d3e 0x14b663d874e85ef 0x14ba0f8c49b03e1 0xeec584453189ee)))) (q (q (q (w 0xfb4709453d8aa6 0x154e1e98d308a8b 0x147a2b5c60f06f5 0x206a2e0c42d086e) (w 0x281462845cd864e 0x29cc3ea43d587aa 0xf5430483cf0ff2 0x1fc43f186950a6e)) (q (w 0x9141ca81470d2e 0xb9c4938317081e 0xbcc095803905ba 0x189c1a7403981ea) (w 0x382420e434f8906 0xf5406787d487ab 0x1fe455184e90a6e 0x65c0dc87f1143e))) (q (q (w 0x107466187d48373 0x183c3fc84e90fe6 0x113c34a86090d2e 0xd2c1228395013e) (w 0x6e416e89270076 0x1fc401c834f028e 0x4ac0c384b90fc6 0xe607a82f3024e)) (q (w 0x14dc10085b30aa5 0x1844134860f0c12 0x1a01dc6950d2e 0xe5401d409f8416) (w 0xb742078245073a 0x24cc29281bd0caa 0x3d4179812b0072 0x6e620587f08073))))) (q (q (q (q (w 0xfec1d3810b09dd 0x1a54308860f04c6 0x249c1a582451042 0xac014807b05ce) (w 0xe607a82f30072 0x1c9c3fc88310371 0xbcc08e807300ae 0x6f46978df88373)) (q (w 0x23bc3f883bb0942 0x3d417980571062 0xea105c147062e 0x1a043f88665037a) (w 0x33c3f8403b9062 0xea292c197089f 0x1c0dc820b073a 0xc5c27c80f505e6))) (q (q (w 0x51c1a58821048a 0x80449387948077 0xec0d98079052e 0xbcc1a582451042) (w 0x6f4227403b81ea 0x3d401d88cd032e 0xd3c0de88cc8077 0x3d4179803b081e)) (q (w 0xe63f180391076 0x249c29986630d2d 0x62c27b812b0056 0xae17980f50072) (w 0x1bdc01cc0570eb5 0xee27b82f30316 0x6e6241840f05c1 0x1e8c076868f0da9)))) (q (q (q (w 0x82e179802b0076 0xcdc0cb895d03dd 0x12842d882e3000e 0x1c3c73287f101c2) (w 0x1d1412480570ff2 0x82c18b834d048a 0x1bdc090883b00c2 0x3043fa8c6515f2)) (q (w 0x3b416381b9028e 0xec3f182f30f46 0x142c23d420b8056 0x113e19f83950272) (w 0x7045bf88310fa9 0x1fc44668c6505e6 0x4e40528bdc8383 0x12843f881c10436))) (q (q (w 0x113c46682e1032e 0x31941be820b10f6 0x6e40a386d50fc6 0xec3d180ed058e) (w 0x2122015c2f30056 0xee20785e308ae 0x296229844d0839 0x1a54134826f00bd)) (q (w 0xb7c08a8245072a 0x196c32682f305ce 0x1fe420b80068373 0x49c304806100de) (w 0x9141ca82db0d2a 0x65c0c3872705e6 0x70448d82e08383 0x193432d84c70372))))))) (q (q (q (q (q (q (w 0x40c17989e709de 0x152400341b98fc6 0x9c411a878d052e 0x192432a82df032e) (w 0xb1456041c185e6 0xe840e08d8d1c36 0x39940a341c185e6 0xea105c317081e)) (q (w 0x6b4100403b8906 0x20841cc8a43000e 0x35c10581c106ce 0x1743ea87f3024e) (w 0xfbc1fa83f900a2 0x2f745bc81b907ba 0xac081801105e6 0x460c387270fc6))) (q (q (w 0xbcc1ca8a2705b9 0x1c0338aa880bb 0x61c393805d0373 0xbcc1ca82dd032e) (w 0x2ac32b83f680bb 0x17c23f826b021e 0x7aa0e0c3f90206 0x7140eb800700ce)) (q (w 0x1743f981c10417 0xb740cb81870e4e 0x20ec01582f3072a 0x176008811d022e) (w 0xb740cb83c119fd 0x6d40dc41c185e6 0xb740cb81c10fe2 0x249c34a41b985e6)))) (q (q (q (w 0x1fe40f58609032e 0x19c0e581ed051e 0x34ac0da85248383 0x9141ce81c1000e) (w 0x1c9c17987f30372 0x9bc4b841b9830e 0x70612281d900be 0x8d6325865905c1)) (q (w 0xfdc2cb826f0155 0x65c11a820b00be 0x1c9c17981c105ba 0x1740dc83f9030e) (w 0x4441d8117023a 0x4601587e30206 0x15c5fa899d1275 0x1761a5833f048a))) (q (q (w 0xb741cf81971aed 0x1bc027800700ba 0x17e179812100c2 0x51c055c8310fe1) (w 0x2e120dcc4830942 0xb6c0ec805d00de 0xfe402f8881048a 0x17608182f30d6a)) (q (w 0x1a9c19183370d9d 0x3994070805f81b6 0x1d1412480570ff2 0x103c1a68245028e) (w 0x7063fa8af9062e 0xa7416281b905bd 0x7a403381970e4e 0x9c417981cb10b2))))) (q (q (q (q (w 0x82e39787f083b3 0x764003885105fe 0x1743f981c1073e 0xbcc35a87d5007a) (w 0xbcc672405d8fc6 0xb8406b84328383 0xba415c87f50372 0x1c0e58a4307be)) (q (w 0x1ad43ea803d0382 0xea20dcc36705e6 0x48403081ef04e2 0x20820e0c10305e6) (w 0x35c4a087f10376 0x1ad43ea81970382 0x1a442cb41c185e6 0x196c17484f3038a))) (q (q (w 0x40c25082df0572 0x82c2a683f906ce 0x1f540dc87f30382 0x1f8c02e82f30d6a) (w 0x6e467280068373 0x6d400341b985e6 0x6e20e0c7f1036b 0x20820dcc02b0022)) (q (w 0x4402e81b90696 0x14cc61f40118056 0x440c584f70252 0x46179802b0206) (w 0xae326865b05c1 0x46c51b86010e55 0x150c19185270d9e 0x1cb438b84b31496)))) (q (q (q (w 0x121447c84970e62 0x2a2202ec2710a8e 0x5d42a38543091a 0x5d613a83230da2) (w 0x1f6c39187410502 0x59c0be818700ba 0x8c690405d95f2 0xc5c73288ef0d06)) (q (w 0x1f4c38787d712aa 0xd0c49c80ed0dc6 0x266c066806d00e6 0x1f6c3a080570646) (w 0x133c4ee41b985e6 0xd0c29f83dd0202 0xea20ecc49511ba 0xba431f8681062e))) (q (q (w 0x9c4179824b049a 0x9ae02b874e8417 0x1cc0ec82950646 0x1841be80af00da) (w 0xd8414a41d99496 0x26c41be826b0646 0x151a135ca4b0cf2 0x76413588f9180a)) (q (w 0x6e433c89b10416 0x1c1798cdd00ba 0x15c29a405d84e2 0x1afa0dcc2f302fa) (w 0x5d439541d980ae 0x292c33c89b10e92 0x9141ca8af082eb 0x7ac0cb88cd124e)))))) (q (q (q (q (q (w 0x2be41de81750396 0x13e40dc800705e6 0x13b20bac1d902ce 0x5d43ad84cf118a) (w 0x7640b3810b022a 0x13e4040807b00c2 0x176008805d00e2 0xcfc3ba81390da9)) (q (w 0x2f7417388cd108e 0x6e40ec810b022a 0xbcc03d84f900e2 0x68473287e480e3) (w 0x19a41188cb90fee 0x128450e86810d06 0xb1c46682e3062e 0xbcc57c80c101da))) (q (q (w 0x1d6a085c1970cf2 0xa42043c08713ae 0x19a41188463088a 0x1a0434185430a8e) (w 0xc5c1a68a1d180a 0xbcc57c802900e6 0x42c04340298cf2 0x21640cb80710052)) (q (w 0x1840f781ed038e 0x4641734029800e 0x150c2938c3f09e6 0x2332038c0510206) (w 0x1c2043c0f3069a 0xbcc014806d180a 0x1c0f78197010e 0xa6008805d00c2)))) (q (q (q (w 0x17607682c705c5 0x1072030c34b0285 0x40427c839b14ea 0x31f43f2406d8206) (w 0x151a038c725132e 0x42e066870f1bca 0x61c08580611545 0x13e4499886702ce)) (q (w 0xbcc00883fd01ea 0x13e44338167118a 0x232c20e410b8022 0x5c1da83b302d6) (w 0xa427c84b90216 0x42e08181010022 0x3b408ac8630f21 0x22340938c0501ea))) (q (q (w 0xbcc27c84b90216 0x3872085c0290022 0x46626c8b4716ae 0x21b20a1c16b11fd) (w 0x2a520bac0110e72 0x6e65a38b57090e 0x8cc26a84c90286 0x2be447285b9088a)) (q (w 0x3994293853f0a86 0x11140dc414381ae 0x50c0ba41b98a7e 0x1f620a1c0110216) (w 0x13cc1ee83f91402 0x6e4295843282eb 0x2be401e810302ea 0x132432084c70b72))))) (q (q (q (q (w 0x1c820bac23309aa 0x1d6c386836113ae 0x18f43408175002e 0x35c00888e509aa) (w 0x5d607980ed01ea 0x15c3e9830b0fd9 0x21b41b08725030e 0x440a181750fa6)) (q (w 0x151a0a1c10b000e 0x59c0bac187158a 0x125473089208373 0x1c4400c80610106) (w 0x48407d81010206 0x1f4c3f482f30372 0x241c2a041b9800e 0x55c40180d1092a))) (q (q (w 0xc40de8271029e 0x15c1a68087073e 0xc603082f31042 0x21e3a3830b1005) (w 0x1a0c1dd85c91bf1 0x6f4466831711de 0x15c01880870942 0xc601c82f31062)) (q (w 0x3342fa854b0e45 0x1c3403080571042 0x48408081030062 0x1aaa018c1b905e6) (w 0x8fc280403991f2 0xaa416e811b0376 0x121401c8aa30696 0x61c2a185470a4e)))) (q (q (q (w 0x50c179803102ce 0xa600880290216 0x85403081170c15 0x27846bf8821069e) (w 0x170449b8a8d0ba2 0x178c336803b110e 0x51c241840f0c4e 0x4429d82f30052)) (q (w 0xc6293808e8053 0x151a043c537026d 0x452047c1670072 0x184466810b820a) (w 0x59c4108395035a 0x61c04784f90f1e 0x42a08ac2f310fe 0xbcc3c7816701ea))) (q (q (w 0x2f44122410b89f2 0x1d6c0d98131124e 0x4540858b7f0206 0x61c047878f010a) (w 0x2b72047c2f310fe 0xbdc3b081b310c6 0x1e3c27c80850b56 0xc4551410b85e6)) (q (w 0x6b4018c9d70682 0x45c61e4115811e 0x21c41ca81dd05ba 0x15c0b385430a4e) (w 0x45417b82010b42 0xa404782ad05e6 0x140c39041158022 0x19d45b541178e1a)))))))) (q (q (q (q (q (q (q (w 0x11dc09c83fb06ee 0xd0408e8bef17ba 0x40426786d500ae 0x454037807f022e) (w 0xa4008808f0216 0x15c030803080af 0x460088029011e 0x13ba014c0ed1449)) (q (w 0x196c16f403190c6 0x186079846a80af 0x2e3c3058b9f1731 0x14401584ee811f) (w 0x1a015c103024e 0x11d4056405180de 0x8641538bed017e 0xe7a037c073030e))) (q (q (w 0x11d443480ad06ca 0x1a05fc0b5017e 0x2543fd40ed840e 0x13e40c88afe8217) (w 0xecc1da8d14822b 0x24bc62841178eb6 0x2e0a08ec43f0b32 0x1acc0748c8701fa)) (q (w 0x27cc06783350d42 0xaec631819f0fea 0x18d2074cddb062e 0x17bc71181318896) (w 0x240c0df882118a2 0x4de30082b11652 0xf1401b8da101d1 0x2d9a074c19f0576)))) (q (q (q (w 0x4e629c8baf0ca2 0xf0c2d0844d18a2 0x18041588b29136a 0x13cc4b385968287) (w 0x2d9c2be83790ca2 0x180429c83f314d2 0x1c07480108373 0x4743f881370ff6)) (q (w 0x31443ae87d51652 0x180415881430372 0x476225862e81d3 0x4de53683ed1c5d) (w 0x50e34a886b125d 0x91a0dcc19f1145 0x13dc23741bb8552 0x1140108e0a837b))) (q (q (w 0x32c38e41d99056 0x24610d83570122 0x32e0ab8b6301dd 0x1e8a077c171145d) (w 0x19b4501415782e2 0x14dc29c893683bb 0x323c511885c840f 0x238a105c171064a)) (q (w 0x169c5f542158862 0x21427c8116847f 0x9162cf8ade822f 0x1c0427c80490e19) (w 0x241407d84ee848f 0x363c1228c390396 0xee43ad82470092 0x10ec21a83b7076a))))) (q (q (q (q (w 0x1c440038701085e 0x91e25d8d4a8093 0x276464c85b70d8d 0x32cc4f48a01155e) (w 0x1be41a187111c9e 0x1c0e583fd0756 0x91461c87010abe 0x10d43ad83b9076a)) (q (w 0x2102122c42f0876 0x45c122426b8cbe 0xee41d9871504d6 0x16ac00341178eb6) (w 0x10ec08b8d8e848b 0x396a137c435085e 0x197c2ef857b11d6 0xecc1dc875b047e))) (q (q (w 0x126024823f8e2a 0x342c0b388c5021d 0x9d638a83b7076a 0x307c1c482cf09ad) (w 0x28d43838cab0ae2 0x2a8465a8af30de2 0xa0615d8d1f0782 0x12413a871302ae)) (q (w 0x1be41a1823f0e02 0x14ec13787110756 0x12457d87a28093 0x32d451a8a8a8093) (w 0x55c1b788430302 0x1c4438083ab0686 0x12dc255423f8f46 0x9d6673801084df)))) (q (q (q (w 0x2a9a14ec5bf0f89 0x145c41342a782f6 0xb8629c83ea85b7 0x3e2179c07312bd) (w 0x120c50840f989ea 0xbfe27b89e485ef 0x35fa19fc37915e1 0x13e422d43418cda)) (q (w 0x2ee27c80ba8697 0x25d21a6c5b9195d 0x2c037434f8942 0xd5e2dc8a9480df) (w 0x174a1b0c0e50fa1 0x8cc19d43658b72 0xdde410847a8677 0x12a2107c20f0579))) (q (q (w 0x166c2ff42bd89b6 0x8b611684e2872b 0x3ca1cccaf912e5 0xa84003439d8ede) (w 0xa8e15180068543 0x1a152c2a5000d 0xa5c00341ad835a 0xaae1558006852f)) (q (w 0x1a156c2ad000d 0x167400343bd8b4e 0xf162d480068787 0x1a1f5c5a1000d) (w 0xabc00343f58b46 0xa6e14d8006855f 0x1a14cc299000d 0x7d400341ff83fe)))))) (q (q (q (q (q (w 0x1fe03f800683eb 0x1a042c085000d 0x1d4003407980f2 0x6ce0d9800680eb) (w 0x1a0e9c1d3000d 0x75c00341d583aa 0x6c60d8800683af 0x1a0dbc1b7000d)) (q (w 0x7e4003407d80fa 0x7f60fe800683f3 0x1a0f9c1f3000d 0x80c00342f585ea) (w 0x80610080068407 0x1a104c209000d 0x77c0ed4007840a 0x70e0ef81c283b7))) (q (q (w 0x16d2102c1df0565 0x77c2d742b383be 0x77e0ef82f887ef 0x1d6a17cc6151609) (w 0x1c5402480110266 0x1c4c550823e881f 0x1c441e080490022 0x103c08b870d0e02)) (q (w 0x8fe0248010822f 0xba407e82c11961 0x194031836f05de 0x1be40e581e903d6) (w 0x65c135870d0756 0xef411f87130af6 0x177c2b98bfd0eea 0x120c1dc83b30eb6)))) (q (q (q (w 0x12608b80490e2a 0x44718894f0e25 0x258c07d8c51120a 0x10bc1db83b509de) (w 0x63a08bc4350876 0x72c08b418f832e 0x30bc3d141178eea 0x8fe1db83b51712)) (q (w 0x2414135c15d1501 0x105e0e58a0f081f 0x2e240ab8cb50989 0x314420b80110e26) (w 0xd0c1d586f909ee 0x12421a843b085e 0x166408b870d0eea 0x55e3ad85a5077a))) (q (q (w 0x106e27a826f0835 0x10c625081b50af1 0x1dd2222c83f0ee9 0x121c4f5883f0476) (w 0x1be40b88547091e 0x1243ad83430756 0x30c43d1423b876a 0x8ee1db83b50476)) (q (w 0x8ee11d80110e25 0x45c27b841718a1 0x15fc21a843b085e 0xed43ad84450476) (w 0x1c4c1568208822f 0x1c4448286d9038a 0x13cc08980fb0222 0xed4024875b09d6))))) (q (q (q (q (w 0xecc0ab8431076e 0x28c66e41118772 0x8fc00b87130227 0x124270871118e6) (w 0x28c38940178a4e 0x20ac0e2836f0412 0x5c27780fb120a 0x304439082af00fe)) (q (w 0xecc21881110a4e 0x45c6188c510772 0x10d421d83b702ae 0x5e3ad83b5085e) (w 0x38c439085270481 0x106c27c8c51048e 0x10bc1da875b0766 0x4460ab84350876))) (q (q (w 0x44608881170e19 0x45e27c80850841 0x55c08880170e1a 0x45a00bc3b50766) (w 0x1d6c1d9870d048a 0x395c0844111876a 0x13e44a784ea8213 0x4438983b5076e)) (q (w 0x44416a8700822f 0xff437c8117002e 0xee41da8b150eea 0xab408941178eb6) (w 0x8ee13281da82af 0x10c211fc1170e19 0x20c40884241877a 0x1c0417a80490e22)))) (q (q (q (w 0x1d6c1d983b90482 0x1aa425e8c20848f 0x10d421d842f0eb6 0xd0e12380110e26) (w 0xcbc07386b70a29 0x232447781a1018a 0xf040678a3916ae 0x1e8c11f80c5949a)) (q (w 0x1c4437c83ab0686 0x4438982470092 0x68600b870081cf 0xfc1cc40e781ce) (w 0x23642ad88ad047f 0x274467e82331072 0x67c35280e501ba 0x1c4402486f90342))) (q (q (w 0xb3c5ab41a181ce 0x91e1e080cf11de 0x12408880170e02 0x5e0d080e70e22) (w 0x1d6c30083b50b1d 0x1263ad83eb0772 0x151c2318a991429 0xfaa0d0c54301cf)) (q (w 0x19442c7859703b6 0x1a9a1a1cb670c02 0xa6c11243ab9cbe 0x77c04242a5854a) (w 0x34c21d9c1250246 0x108a1dac1b707a2 0x236a1dcc085048a 0xc94663441b8bf2))))))) (q (q (q (q (q (q (w 0x1fe41b78cbe864b 0x5ec5d187268843 0x26641d9442f90f6 0x17b43b4443586fa) (w 0x360c1d2896504c6 0xb22131c3551206 0x3964628412f825e 0x1ea2164cbdd1522)) (q (w 0x10ee63980111386 0x1a6a222c44b0d15 0x28042fb864314ba 0x1652227c1cb170e) (w 0x2e21f8c3f103ae 0x824212805508aa 0x12bc2168245055e 0xb2409480b9831a))) (q (q (w 0x196c0184455810a 0xb7416f80f5020a 0x13945cc40318052 0x42a22dc65307d2) (w 0x443a287e301c6 0x11be15780ee8217 0x29c223acb6f0e89 0xbd409582dd02ce)) (q (w 0x11d223bc0f50366 0x366223ac0d71a0e 0x6cc16e447f81fa 0x133c431448f81ea) (w 0x4a40288d06892f 0x35740764125824a 0x106c37a44a9813e 0x1be046806e8837)))) (q (q (q (w 0x2363f18c730e89 0x1fcc00882bb1601 0x9401182568957 0x12e61908dcc8047) (w 0x1e40fe805d002d 0x3bc4f141fd80a2 0x2a6c6558cac81df 0xcb465c44db84fe)) (q (w 0x3a43f944e3863a 0x1112272c7f90f52 0x31442f2862f0c62 0x19b45b386010a6e) (w 0x137c20f444580ee 0x14dc628441f884a 0x1dc32f834103ba 0x20ec58844df9b16))) (q (q (w 0x9d413187448a03 0x67c63188a901ae 0x7142c983f502b6 0xbac482836706ea) (w 0x137c3f887f50f7a 0x2f2a131c2bb07da 0x192c01d826301f6 0x140462881dd0c9a)) (q (w 0x362c03b83fd07da 0x1d144b2876884c7 0x136406b80e304ea 0x1f8c280c7f10782) (w 0x137e26f8d8b00ee 0x63e65d818f1839 0x38c35288a50291 0x197c2ef87e318c2))))) (q (q (q (q (w 0x56c1cc41498e8a 0x28c6d08503941e 0x251c14f8379074e 0x38c13a80dd0e8a) (w 0x219416880210fc6 0x3a43f987f50576 0x863fd8011062e 0xe640ce87eb04ad)) (q (w 0x72c5078da104eb 0xa7e07e80ff0576 0x3a43f987f502ae 0x28c1d0408d811a) (w 0x20ac6f08367055a 0x4407487f3011a 0xe0a010c7fb0042 0x77434285070896))) (q (q (w 0x236241866d0bca 0x278418481950ac5 0x2d9c43b89bb116a 0x120c0468c510a6e) (w 0x55e3fd81bf0cda 0x2d9c1b38a0f0fe5 0x656336853713c2 0x1fc21d3cb730fc5)) (q (w 0x21d46cd83171bb6 0x65462883a70e8a 0x6fc33687a902ae 0xfac22241578ff6) (w 0x176c6f687d4832b 0xe0c1118705095a 0x1f8c18b834910ca 0x314422085e510ea)))) (q (q (q (w 0xaec2608d1f028a 0x19b430a87bd0e8a 0x1fcc2af87a9037e 0xe9c3fd8157032a) (w 0xd220cac7a90fe2 0xef431887450c12 0x6542ef8e5b16e6 0x1fec3f181570f52)) (q (w 0xe9e72d8562832b 0x141c50486090561 0x111604e81bf011a 0x1cec18b89130f4d) (w 0x2740df882d1a26 0x2ae2222ce5b088a 0x1e7a285c3fb0202 0x133c29b850b09f2))) (q (q (w 0x109229ac57f0a4b 0x15065f783fb010a 0x13e42a4c8bb09b1 0x1cec071857f0a82) (w 0x2d5c3d245418f4e 0x1e9c0718541048a 0x14d4504808d0896 0x344c39d84450f56)) (q (w 0x179408e4535837e 0x18041f582b11412 0x6fc4f685350f5a 0x1a2a29ac017088a) (w 0xac450485e50c62 0x152e0df860107d6 0x38c00b8a3b0a81 0x15222a0c7a70e76)))))) (q (q (q (q (q (w 0x1cec0718541095a 0x6fc31886090692 0x1e9c04685e50f5a 0x38c0b581408a83) (w 0xd2422e873b0112 0x1e9c2f286090c52 0x395c2154089862e 0x277c07f8aa10006)) (q (w 0x27fc06a812d02ca 0x1c7c0b78c7b0e76 0xd9c12f8635096a 0x13cc29380891206) (w 0xfec1ec88bb0202 0xc5c2a082450f4a 0x2343d3868b0c9e 0x133c0df84410bca))) (q (q (w 0x157c3d787a1002e 0x2263d5854b0f5a 0x1434304831306f5 0x282429b82b113c2) (w 0x6fc33685350112 0x2262228017099e 0x3560cf80e30d49 0x19b429b8b670a49)) (q (w 0xc5c6ed4141837e 0x1e9c06a873b10ea 0x2240a08a09011a 0x5c22281bf0f56) (w 0x295c19d8dda8113 0x8944a482fb0e92 0x70c0cf81bb1042 0x395c51a41418e8e)))) (q (q (q (w 0x33c4578aa10346 0x1d040b2c3c10abe 0x18e430082450e92 0x1cf40a082ad0c6a) (w 0x1104336833f0e8e 0x1164225803b000a 0x43a0a0c5e50d16 0x28c1d083a90d22)) (q (w 0x18d431c82450b16 0xb34281410f855a 0x224c19886a5033a 0x38c06a87ff0ffa) (w 0x20844a480c10282 0x116401d81c30376 0x20c00b85e50d16 0x116408781c30376))) (q (q (w 0x179401d868b0896 0x27400b84cf088a 0x12ec16c403b8112 0xaa40e181bb0136) (w 0x2f742098ab88137 0x26c12286390202 0xaa42f385130a16 0x2d9c55183591c46)) (q (w 0xec00a853713c2 0x22419f809d015a 0x11140df866d002e 0x27841b3882a8077) (w 0x1ec1ea408981f6 0x13a4270800f079e 0x26e0df80890a6e 0x386c18a810d1a59))))) (q (q (q (q (w 0x2740028857010e 0x21e2f289e10cda 0x1eb43d381650f49 0x110404380ad8f56) (w 0xd9c4f08537001e 0x340df809b05d6 0x3607d82bb15f2 0x1f6122807d083d)) (q (w 0x2743d589530f59 0x13b4007864d03ba 0x21e0df866d17c2 0x1f643fe84c71191) (w 0xfec0e584f30fce 0x6fc04384f9115a 0x2b2043c9e106ce 0x193422081dd013a))) (q (q (w 0xfec55c84f3001e 0x382456a40ad837e 0x13e41228be1001e 0x6fc0438079015a) (w 0x283c3d6408795f2 0xd9c34886351b02 0x1406a8748815b 0x2e1c3d687e70ffa)) (q (w 0xf7405689030bee 0xf3c03e83d5084a 0x179403d84f91c12 0x1f60df8537001e) (w 0x11c0cc80fd0731 0x9c45c38c5f03d2 0x72c31786390bee 0x395c5a940ad941e)))) (q (q (q (w 0x3062af8ded19fe 0x35434583eb0239 0x43e2f2873b06be 0x146c43a8ddd0a95) (w 0x1e9c6f382bb021e 0x23430089490f56 0x2ca4098868a821f 0x4c2f2810f013a)) (q (w 0x4760df86010562 0x1a940d28a5b14b1 0x1ff2098c16b0abe 0x22ec5304141941e) (w 0xe0c22084ad0bb6 0x1c140a283490026 0x244c0d182230e76 0x1a2c18b889f10ca))) (q (q (w 0x1eb43d0803d0cda 0x5960df87ab023a 0x27844dd830f0a19 0x179400984cd0a6e) (w 0x5960df866d02ca 0x1a8c36582551a85 0x68c4498e5f063e 0x157c15d825706c2)) (q (w 0x38c09841bb81c6 0xf40b28d130e76 0x1eac08e87ad0f5e 0x15ea08ec1bf088a) (w 0xfc2098c5e10892 0x27a0b2c2450c02 0x74c0278225035a 0x127c0ad8510809f))))))))) (q (q (q (q (q (q (q (q (w 0x67c42585710f7e 0x24bc2cc8805136e 0x29b460787e10882 0x1a5453486510a72) (w 0xac459482bb0f9e 0x22e43f041c38c02 0x104405482a9900a 0x18040e1837903b6)) (q (w 0x19c39941db8022 0x18d40cb84b503d6 0xc0c2f081310fc2 0x19243288539181e) (w 0x265415886950d32 0x18b413c80ac80cf 0x17841d287e11b02 0x303c0be8947035e))) (q (q (w 0xf7445b8ab90ea2 0x181c2c285890c82 0x3ec03385f70c12 0x22b440283671bc2) (w 0x76c40681cb05aa 0x1812056c8130022 0x14b2098c3eb03aa 0x4410c82a11ad2)) (q (w 0x5f429641af8146 0x28c0d788210746 0x6be1e080111172 0x6bc1aa827d0e9d) (w 0xbc20d7c0111006 0x76e1bd8de70612 0x5a13cc1cb142d 0x133c634861316ea)))) (q (q (q (w 0x2e4c3b58b3e84fb 0xc3432882a50ae6 0x197c2ef8855164a 0xe443d342a5877a) (w 0x26ec2268bf0859b 0x182c4e78551001e 0x2c9c18884f70722 0x34a16cc53300ee)) (q (w 0x76a03ac00b00ea 0x9b433681bd04fa 0x2c9c24088230512 0x13d4299899f1ca6) (w 0x34e18881611356 0x1c4a0b0c4b11411 0x9b642d848f0052 0xf245d989c11a51))) (q (q (w 0x27040b0427d89ee 0x58627b83c91766 0xa263a887c11225 0x15da178c4a512f5) (w 0x2f5217dc3bd036a 0x5a181c533192e 0x12a215ac2b50ea6 0xf3c2918be1021a)) (q (w 0xfbc4318be514ea 0x14cc12283b9010a 0x5fc36984b709ea 0x10fc3e48c0e8613) (w 0x5fc619430d8b32 0x13dc1788751181e 0x3112189c7ef01c6 0xc563008a5f1182))))) (q (q (q (q (w 0xcee2e882ff126d 0x24dc261806f06ed 0x13dc64282ff0c16 0xcea037c533037a) (w 0x4c00b433b837a 0xf24007c00f002a 0x5617f8013837a 0x17dc07d857d185d)) (q (w 0x276c13c82ef07ba 0x80a0dec5330396 0x1294007404f809e 0xfac1568a5f125e) (w 0x30ba19fc601185a 0x15f41a1859700b2 0x14cc5b386510c02 0xd0e2f4863480b3))) (q (q (w 0x1641f9800f0962 0x2f425f80b480b3 0x17dc60a862304e2 0x1bc40b18d9c816b) (w 0x210c65a89eb165e 0x1e400b40bd82e2 0x1f6a1afc0510693 0x36dc21543618dbe)) (q (w 0x210c647842a86ef 0x2be458184dd13d6 0x1ec21c1ccb50576 0x2be41c1880b017a) (w 0xe0e18c820a817b 0xe2458189d513d6 0x2f41b787d90fbe 0x5c41b082bb15f2)))) (q (q (q (w 0x1f4c06187ec817b 0xe660af853e8723 0x85e1b98375042d 0xe8e3d280990f65) (w 0x10a40aa40bd817a 0xf5619484dc82ab 0x3941ecc02309b1 0x19ac38c840c87e3)) (q (w 0xe1c6f683c108c2 0x33e4034820f060e 0x1ab435c86cb1b3a 0x3f434e86a30d4e) (w 0x2e8c0e7882b064a 0x2c0c57c891906de 0x3132107c2bb07e2 0xc94194835101fa))) (q (q (w 0xdbc10781cf1056 0x1f543d487f91232 0x2f43fa87e30fe6 0x16b205ec2bb15f2) (w 0xc1e1008209036a 0x3f43228c7909a5 0xc1c0e282ef05d2 0xa400b803d00a2)) (q (w 0x210c1388317091e 0x2e4426e836f13d6 0x120c1b082f502e2 0x1314405403d828e) (w 0x2e2465a8547092a 0x249c349405182e2 0x2be4028803c87f7 0x296c42e403d86c2)))))) (q (q (q (q (q (w 0x71417489f90c86 0x9c41438389060e 0xdbc4ea89eb1a4e 0xd8457c81711722) (w 0xbd45d1872300fe 0xe4401e87df0fb2 0x184136403d817a 0x5ac38f85c30e76)) (q (w 0x120c2a385f502ce 0xfea030c49505ea 0x1cec03f80b501e6 0x59c0b5871f036a) (w 0x151c2fa87ab0a4e 0x1840a38831168e 0x1e943d9849505ea 0xf605e803d0f4e))) (q (q (w 0x19140c781c105bd 0x71417482b90c86 0xe3418b8271060e 0x1e8a030c7d50712) (w 0xd6c430846b091e 0x59c0b4874501e6 0xdbc17a848300c2 0x1fe45d1872700fe)) (q (w 0xb8c07d89c680c3 0x6d421780f30242 0x270c3f887450942 0x1fc0308147006a) (w 0xbd41b78ba30e4e 0x1f8c3d487d50ff2 0x13aa01ec0bd007a 0x1a643298b9f1632)))) (q (q (q (w 0xd1c1d340618d2e 0x133443b89bb0cba 0x120c046800f0a6e 0x68205ec66d037e) (w 0x13143ec418f8652 0x9b65e6800e8383 0x514157807f02f6 0x29c14087470e52)) (q (w 0x6fc33c8af90c2a 0xb8e1de8dba850f 0x2dcc1718d39050d 0x3c5b08874850f) (w 0x6fc1438741028a 0x2832143c0bd16e6 0x227c432838f0452 0xabc03f826c860f))) (q (q (w 0xc1c2598cf884db 0x1f8440682811606 0x185415d818f1026 0x6d444242af95f2) (w 0xe3451b87490ffa 0x2514368824906da 0x702124c2f515f2 0x39c19782491062)) (q (w 0x150c5278a2908c6 0x51c73a8b590a8e 0x185414382af05ea 0x9b20e0caf9007a) (w 0xa744094249828a 0xb741dd8acc84db 0xa1e1de81b5069e 0x29820e0c1710381))))) (q (q (q (q (w 0xe341ff831914ce 0x17dc1b388330712 0x150c293889513c2 0xb8c3f28cb50a8e) (w 0xaec58186790c2a 0x1c941248742855f 0xabc0b3817902ee 0x1f4c01e80bd037e)) (q (w 0x27a0bcc1c10fce 0xd1414d804f0692 0x1741de80f3110a 0x13e0da82f50942) (w 0x6863dc86770341 0x24d45278b590a1d 0x68402787e50abe 0xf540b887b90fd2))) (q (q (w 0x1f9c01e81790fde 0xea0bcc1c10fa6 0x2ae408180bd001a 0x110409a8a0907ba) (w 0x22ec3d58aa10182 0x185433c81bf088a 0x1e9c3d687a1007a 0x1302006c1790f4a)) (q (w 0xd5c133867d0c76 0x30615d8c130dea 0x32d42a3848713d6 0x91c3d787a10c2a) (w 0x7062438e66826b 0x14a124c52915c9 0x70412480c11526 0x91c09a82bb02b2)))) (q (q (q (w 0x1ebc3d0803d0c2a 0x343da87a50f5a 0x3992060c1790f4e 0xa1c06b8c1b087a) (w 0x1eac1de81b50942 0xf406082f51062 0x343da87a50f4e 0x29bc3c4400d82f2)) (q (w 0xe241b48cab124a 0x3065e4832908da 0x24641b781cf0479 0x237c06e83290aca) (w 0x157c0848dec826b 0x4d43f883c1149a 0x1ef430a81951792 0x270c3a241098f52))) (q (q (w 0x51c055804f809e 0x1ea408482f5017a 0x343f187d50fe6 0x18440ed400d807a) (w 0x14cc5d2403d882a 0xd9c682874e8157 0x87c18880ab10a6 0x204c10740ab89ee)) (q (w 0x2ae5b980ab102e 0x87c188803d1ca5 0xf627b85330cda 0x29c01e820f102d) (w 0x22da055c00d0156 0x1f344118899098e 0x14cc27b821f082a 0x3429d80ab0f6a))))))) (q (q (q (q (q (q (w 0x1d246da8dd68157 0x2ac3d6880d1946 0x34ec17940ab801a 0x24dc5c78afb036e) (w 0x48a05ec4f705b6 0x3040b381099332 0x237c06e80d715f2 0x2f45d1872a826b)) (q (w 0x202c3a488890ffa 0x13dc1e4835f026a 0xb5c63985330da6 0x2ac006829d0652) (w 0x20ac1288258817b 0x35c09180fb120a 0x13dc16b889f10ca 0x246a09ac2bb06be))) (q (q (w 0x13dc4c58123098e 0x95a0bcc6d306be 0x1b2c35c82230352 0x9440e780190d42) (w 0x40c482882b15f6 0xccc190817901f6 0x330c6398d0f026a 0x1ebc3d687b30da6)) (q (w 0x3457c80ab017a 0x146423985568157 0x2f6299821f1ca6 0x26e20bcca3d1675) (w 0x14ec41d8c5b16e6 0x87c72984790f4a 0x5fc09a41a98fc2 0x1d043ef87db0da6)))) (q (q (q (w 0x1e940d4832918e6 0xe6a055c00d0156 0x11e423e81b5020a 0x87c729803d10a6) (w 0xf629984f7028e 0x2bea09ac0ab001a 0x5fc633812b00f2 0x6a617a84f701e6)) (q (w 0x1c5c02584a7126d 0x12e27b8ba31a46 0x10b406b82e70605 0x6d402585231cca) (w 0xf2427b86790e8e 0x14cc36981a905ea 0x23c57d404b9386 0x330c0258317091e))) (q (q (w 0x14cc36982f509ee 0x76e4e1874e811f 0xd404789a50095 0x1b4c17a81a903b6) (w 0x14cc09a86790156 0x5e4219404b801a 0x17242aa857a811f 0x23bc34180d70776)) (q (w 0x1eac0da84a11cca 0x1ecc42d803d006a 0x6d42508056826b 0xd457d87ab192e) (w 0x1b4c27b803d091e 0x4d418b87b310b6 0x12e055800d0096 0x1b4c0d4881b0e81))))) (q (q (q (q (w 0x3405585330f4a 0x6a44d340578096 0x14cc3d286d3007a 0x34055804b00ae) (w 0x26645ed81228097 0x13dc1af886501ae 0x26f439240578da6 0x2f41b381670306)) (q (w 0xc9c3f787430622 0x2ae3f680570652 0x1b4c0d4881b0e85 0x12c3d380ab0a66) (w 0x6a433b40bd801a 0x2f429986d3007a 0x12c3d3800d0156 0x12e5fd8b26807b))) (q (q (w 0x105418980ab8f9a 0x219429984f70792 0x1a2a05ec00d007a 0x4d60df85e7164e) (w 0x3c112830f1771 0x6fc02d81350c12 0x3a02dc3111ca6 0xf2413e82f10a2e)) (q (w 0x16c3e0853309ee 0x3401e80bd062e 0x5fc681800e817b 0x14cc27b83c905e2) (w 0x1c5c1b38cce826b 0x13dc25e813500c2 0x5e663985330cf2 0x8a41118ccf0525)))) (q (q (q (w 0xf20c1c387008a 0x2f605e800d02f2 0xdbc5e483290305 0x6fc59382a482f3) (w 0xf400681470266 0x20c43a34133817a 0x9041c4832f1352 0x340c5d9816708a2)) (q (w 0xc0c00786570962 0x4d403082f106ce 0xf427b83c905ea 0x19e40068533017a) (w 0x2c9c3e640bd8266 0x2ae29980aa8267 0x19dc3a181730711 0xd9c05587ef026a))) (q (q (w 0x12f420a80610e4a 0x3401e853309ee 0xbec48f40bd817a 0x114422b8c73098e) (w 0xbc4291873b0606 0x105405587b5026a 0xf427b83c902c2 0x2f43d3800d0a66)) (q (w 0x5f41508cca801b 0xf6051811306aa 0x2ae3a280990e9d 0xa8405ec1c50405) (w 0xd9c41085ad115a 0x4405189e10682 0x36346be850082e7 0x5cc2938539123a)))))) (q (q (q (q (q (w 0x244c12b8317032e 0x4405180ab01c6 0x1b42055c03d0cda 0x190418f83311a8a) (w 0x22dc0b589131432 0x1f543ed89850e82 0x4457c837d0156 0x1d22055c00d007a)) (q (w 0x1fcc40587d90616 0x2ae006803d0156 0x1fec40b80990fc1 0x2ae00680110156) (w 0xf8c07f81cf1049 0x88c676841a82e7 0xaec54c886501ba 0x17e413386ca8307))) (q (q (w 0x1c9c24c862304aa 0xc8419982710556 0x80e73587f50306 0x12ac3658223011d) (w 0xc84101839f06ce 0x1fd40c183170666 0x2be40518e6b0132 0x2882047c01102e6)) (q (w 0xc8436783db039a 0xc62686a7128a 0x304c21980dd01ca 0x1fe440782470382) (w 0x23a0c1c2bb15f2 0x5cc0c18099190e 0x1482047c01118e6 0xe7c13882a1052e)))) (q (q (q (w 0x398404589c88307 0x3ec080882b002e 0xaac03f846b0242 0xe740be85f50e46) (w 0xdf43ea89850e82 0x80e0088c730146 0x23c3f980991015 0x3400880ab0406)) (q (w 0x2ae48e8748811f 0x80e3a884450e8d 0x151c21983ff0b79 0x37b410180e309b2) (w 0x27ac65a8843146a 0xea44108167044e 0x83e30a837d0742 0xc5c04e89130ea1))) (q (q (w 0xd9c022820e8453 0x151a107c2290742 0xf1c479423d9bc6 0x13642a1831f0fae) (w 0x1d0422289eb10ca 0x83c3ed87e11142 0x59c1be823d039a 0x89c1b388ad0752)) (q (w 0x83e11483a11042 0x1fec0a481bb0fe1 0x83c64387f50fe6 0xea41b38187008a) (w 0x2be400882290742 0x23c15680a319ba 0x35ac73a4149801a 0xc6268945062e))))) (q (q (q (q (w 0x91c0b9843301ba 0x304c3a4874b0382 0x185415d8c7314f2 0x28c66e8af90022) (w 0x19e4006808f055a 0x52433c80210292 0xf62047c00d011e 0x27402d41498446)) (q (w 0x3400a808e841f 0xf45968742811f 0x1f4c3f187ed092a 0x95a114c00d011e) (w 0x8c4e9801d0036 0x374c25c86ca847b 0x89c07e81cd0d46 0xd9c410882b115a))) (q (q (w 0x1ee44988742839b 0x73472042418fde 0x5f40898173052e 0x1fbc11e8241027a) (w 0x1fa400680a30452 0x1f9c3e987e30f72 0x13aa0e6c08f0fda 0x5d41d442298ca6)) (q (w 0x36462a4175813a 0xcd404a8a9901be 0x210c65a81750fde 0x44c3a1816b02e6) (w 0xab43dc87e90146 0x1f4c3f3800d039a 0x34008808f0fc6 0x2242006c00d002a)))) (q (q (q (w 0x2084721401582fa 0x28c66e82a1052e 0xe4c35a8116811f 0x3a04ac4f912ae) (w 0x19b40df814508be 0x2960528bbe81b3 0x13bc29c864d126e 0x5345ee886309e2)) (q (w 0x41407580f10296 0x266409340df89f2 0x25427c80df81be 0x44c5d187328227) (w 0x205a089c09502f6 0x13e40c7811301be 0x37e04a816715f2 0x5ec3d985f50e3d))) (q (q (w 0x37e06f8113812a 0x3ac431885f1285 0xc641d98d470416 0x2754415838901f6) (w 0x13e40b8836f13d6 0x2594052411795f2 0x13bc29c864d126e 0x2f74431831709e2)) (q (w 0x41c07580f110ca 0x1d2052c4f901ae 0x1a6c24285f71ac2 0x1d61f484e9016e) (w 0x284c25181ff1929 0x85403a8b11126e 0x19b427c80850116 0x45a03ac10113f6)))))))) (q (q (q (q (q (w 0x3ae00682bb1606 0x20ac05280fb0441 0x203c0aa836f102e 0x3404280df01d6) (w 0xe7405287b481d7 0x27dc38f410787fa 0x1ecc0068075022f 0x1e241118e5e80eb)) (q (w 0x1d43da8c130d96 0xdd41b981cf0032 0x20ac482801706ce 0x8844fd80fb0202) (w 0x2be407587af020e 0x3404280df0576 0xe24396838280eb 0x27541b78ba313d6))) (q (q (w 0x2be415d8b0301d7 0x524353410782ce 0x3f418c8cf90d96 0x54441580450712) (w 0x41c407873106de 0x59c15d8af91606 0x41c08b87b2820f 0x88203ac07502f6)) (q (w 0x45e3d681079332 0x59c0bd8d2701d5 0x55440680a5022e 0x1d43d6880b100e) (w 0x2be4006808501be 0x27541c1838880eb 0x1d2c0b8836f13d6 0x2dcc3a787491606)))) (q (q (q (w 0x302a06fc2bb15f2 0xc7c0118d450982 0x397c26c86410662 0x1cec07188b71226) (w 0xaec3d787ad0f66 0x2be403a80df01d7 0x1ad405287fa80eb 0x10d406b847511be)) (q (w 0x1fe45b98745085e 0x13e404280750f52 0xeca03ac2bb001a 0x1c07d819715ea) (w 0x2464138882b038a 0x13e40428b9106de 0xc640cb876681bf 0x1141c481c5000e))) (q (q (w 0xdbc48c8271050a 0x59c0bd87331722 0x5544068b0301be 0x9b415d8af9010a) (w 0xaec609878281bf 0x3fc2318c48822f 0x39d42a3854313d6 0x1e2407d83b302ce)) (q (w 0x45c06b80dd01ca 0x1eb43748c130642 0x36413680df0f6a 0xaec57c84f907fa) (w 0x1a9a06fc2450c2a 0x205407e8cf90596 0xb8c41580450712 0x5543a8817106de))))) (q (q (q (q (w 0x2dcc3a4874b1606 0x21a08bc2bb15f2 0x111401d809b00fa 0x1cec63987b5023a) (w 0x185400680df022e 0x5e446f403b80ea 0x1fcc3d481951606 0x2be403a86150076)) (q (w 0xddc1c7403b8576 0x36741b8836b0416 0x2be44ea8a070de2 0x714100407593d6) (w 0x1ccc07d890a80fb 0x205c1b78ba31056 0x14cc43288df0f82 0x5fc083408781a6))) (q (q (w 0x41a04dc0d30ea2 0x30657c80c102ce 0x27ec1e283b50221 0x36d41a8817f0ffa) (w 0x39404d80c11016 0x9b404380d701ba 0x1b4c04283fd01a6 0x5b4144408796e6)) (q (w 0xee40bf8d231356 0x21c25b8b5f0ab2 0x21e27a853316e6 0x15641dc89ab0611) (w 0xea04dc4b716be 0x322043c00d010e 0x4b400c87890996 0x24fc5dd80fb10c6)))) (q (q (w 0x64c49b84cd1ce6 0x3892060c2bb09ea 0x3042e284d5098e 0x1e8443284b90666) (w 0x14cc27a8ba70f5e 0xdcc60987888183 0x39411080fb1056 0xaec06080d701ba)) (w 0x1ed4639873b1a1e 0x1eb43d787a101a6 0x13d4299809b0da6 0xee043800d0076))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1182078347511054426516982791776305240282136616),(1,15089819494550180372486),(2,1139543210634780829),(3,8560081975006121230376),(4,1769950938648330244),(6,15436677160),(7,14631420108),(8,1581108),(9,1035951623045185729),(10,7969862735736215765125),(11,9798992004),(15,37936372719621),(16,1135039612282478688),(17,4630945797),(19,66498889919009148548333701),(20,1098981675520647220),(21,7969840217737474924596),(24,604180028581962659653469085748),(26,55615199897253658359308340),(27,27490945146916),(28,1080973871396167761),(29,1035933473116168232),(30,139101174210600),(32,454910296507867143),(34,4161183751),(36,1040411787265081384),(37,139104395993309),(38,574474001738252496559116836999),(39,596756318203430577777850875944),(40,594280736703773826448227844161),(41,6510215221),(42,13825794191),(43,1013345654313230376),(44,596759038545229554765824114861),(45,139104395993276),(46,1098979475155214388),(47,20771479608893503590224719761700339716),(48,1035949974583050430),(51,5111763979158692245282593580589094),(54,4503209975822841623761515900370996),(55,1080990919263060161),(56,594280132941925871125227274281),(58,4169441595549536395296),(59,16980435151),(60,9195003944),(62,6789194542828612812839),(63,9731907624),(65,869289293599375401),(66,13490004008),(68,139103120318517),(70,139104395829300),(71,123708011421736),(72,52291945363584463420923956),(74,7416419867934143348833),(76,62128917127221),(78,139104395731133),(79,8560118009300698333224),(80,8892402627248012378313),(81,12953526312),(82,626470202844003666733405634613),(83,125357748215893),(84,1085498367583789222),(85,1035913683048079454),(86,623994624701510202936127037481),(89,134705074192534),(90,39881687938962874232937166036769054800),(91,62871743399174749788635270),(92,328069424477174746983609059757500413313064),(93,1080990918122217668),(94,8560118009300697546791),(95,343036697214103452595040042334695627735093),(97,62128917127233),(98,20771337619650505114234685604294459433),(99,81922005311517),(101,37389040621133212299008146839539073076),(102,131954348261448),(103,55531042054180),(104,121508518387858),(105,139104328884425),(106,454910295165706269),(108,1139543210366337181),(115,37782510959185714209062944),(116,1085494518823264352),(117,594280739175862705709136740405),(118,8560118003803140194344),(119,123154966519856),(121,10537312308),(122,10000310324),(123,66497856775238581174181940),(124,15101141152),(132,7969714097155893370933),(133,1135030264352964704),(135,76473450461725695311085632),(137,594271974463796640024302985280),(138,1040442023969079428),(140,901253295407433074170342506516),(141,8892402622299068825725),(146,554662426383232034517465956392),(151,7748474770410060284051),(152,1085494518957334568),(153,1139544861244637390),(154,9298244507118748631197),(155,1085494518689235145),(156,132506722296015),(157,309517048606306346713332465668),(159,72846562326921515114274992),(160,8486529149601176789033),(161,75566756128542119843864608),(163,16912449588),(169,2150116174764008209491517925113860),(170,37782843009596685596139560),(171,8892339555405973422121),(172,3355713563),(173,3355779079),(176,72846267147486190030553152),(178,1085494517279285288),(185,6912811015),(192,35738289020960),(193,3914975527546003480671046788055080),(194,250089580524227990205176815653),(200,15503794323),(202,8892339555405973422133),(208,58034195288656483138936864),(211,10773132750418941878276),(212,8302034718608035577896),(213,10773348927599370608644),(214,95118829191208),(215,76473413554707501314383945),(216,125905692565544),(217,90718635196456),(218,125905154768936),(219,125905155432488),(220,4612172462716843630633),(221,262474421894980840124959662086),(222,123701970845737),(223,16980517071),(224,6510207049),(225,41875570499925965880005442489245147177),(232,9683585821446271112730386102020535652054009528326),(233,96218475716648),(234,127005338427432),(235,127004801294376),(236,3099332256699643035669),(237,1080949680865411137),(238,139104597156028),(239,105565531840553),(241,1010196855158174859230102298690),(243,17613609744134619507625035638522396676),(248,62128916766737),(249,128104313167912),(250,97317987360808),(251,9298244506562213519399),(252,101716705189928),(253,1071984270166999175),(254,9003060547847702609960),(256,6789194543930004275240),(257,8892033273246306009116),(258,8855301943827497320489),(259,16107954380),(260,8560118009300832550952),(262,114905475432480),(263,139104395993281),(265,152464114477142015958780081212701322723377),(267,37480611406062145702821916),(270,436884902143926289),(271,1139542662556950734),(272,7416455896730692649013),(273,14647097636781151133702),(274,12483674284),(276,138003609223366),(278,18112881625602677411431079099828224049),(282,1022420481855356980),(283,563005484463398985),(285,105014568730665),(286,508960089106194437),(287,32038858707711989729271812),(290,132506789158952),(291,563005484463366197),(295,122052703576102),(297,4058562946884010631206),(298,7449518127),(299,3557064724),(301,46732801286149),(303,12819341489),(305,626470203950983975733654454357),(309,6510075927),(310,138551350878261),(311,123709689569481),(314,262462330865712601427471384582),(316,60480052248617),(320,168798665334911977894654571285288371789856),(328,2535563667321644988466722431680556),(330,277330607695589446404865884176),(331,106114751782952),(332,97318524297256),(334,105561505751093),(335,4612163456616295112727),(336,106114751766568),(337,97318390079528),(339,972863841242325125),(340,76170739251807350461734953),(341,106114751537192),(342,132504104607784),(344,1949915),(345,1080992018976014377),(346,1085493419378811026),(347,127008492822678),(350,76472786288856054103613576),(351,2150098844208105591415719610859524),(354,12550823988),(355,12013690932),(356,8265114234705067294816),(357,55531041890309),(358,139103321096256),(361,7121271962747810267156),(362,477438192128532521),(364,139104328933601),(366,846777896022474804),(367,9002857885867223318580),(368,127008090218697),(370,9002857882567748780084),(376,9298244504369768366287),(378,12415565864),(379,1139511872741154868),(380,9003042494412235284497),(383,15101173953),(384,53881573187643),(386,2535581006945598112348652878282796),(388,623994626066979145289011830824),(389,62128917127197),(390,623994626362154076465786470524),(392,16980385982),(394,1130536013192290512),(397,262472607583828641704283832352),(401,8389091357),(402,508942496181952557),(405,2292174755704676234238833056808989),(411,68727060406301),(412,782403796863485137507091390469),(413,131956832215233),(414,307041168527758110209454997532),(415,1085494518890373160),(416,139103590662337),(417,8892402614602286104749),(418,9002853371271070253108),(421,1080974423836852276),(422,33853944789819433645621292),(424,563012082606809141),(425,722987209224468274106188791845),(427,277331515718263861816842534956),(428,1139543209829457972),(429,139100905775156),(430,1842008532686258180),(431,9799016488),(432,131954817982561),(433,562985690569449504),(434,309519165997400627436425879556),(447,76473007604740136787935272),(453,53331616145476),(457,972878685320405128),(458,623995533130305763731901587589),(459,463910897015136273),(460,53331682926615),(462,8855144302444087517256),(465,8855337980865685225525),(469,14942245541958289244164),(470,262473514794756239832910438404),(471,3689691127350883926025),(472,262468981064588178354757353476),(473,65289410715086706126782517),(475,116008275722372),(479,508962288800735305),(481,128108608659496),(482,128108474212392),(484,126458938482888),(485,11953940561512800755716),(489,1031444175261311109),(491,112163609419908),(493,46734747738185),(498,262470492037476336092599304198),(499,1468229558850871302),(501,132506789404712),(504,5704687621),(506,128108608430120),(507,1080992019110461481),(517,1031386441974095889),(519,53330542239782),(520,132506655170726),(523,56631358824489),(524,7969822190145362780213),(528,8855446014478036467753),(531,562996687229427765),(533,15053020595190753755202),(535,1008894837754044512),(536,8560320698773867495464),(540,122059885191318),(541,1008875042450874397),(542,1022418281489211444),(543,132506655170767),(546,139104396025920),(551,1126021959546093609),(554,40047537167622661223500538155562172456),(557,1080990368567730375),(560,3726625152293264719880),(563,52232104517700),(566,562985691106353184),(567,8892339547155676332065),(568,8523413677835724046471),(570,67705343631688330218217522),(571,65287012372592513161527336),(573,14899962046),(575,2150098845719558045365482536615940),(577,16980549684),(583,846777893941313576),(587,116011967242372),(590,101553901355192311743774736),(591,55529901105197),(592,16443547700),(596,70126183868674899044253736),(601,14942340134596451516448),(606,16175079569),(608,56631425908743),(616,2150175601326982523293919311396896),(621,14905446628855235551270),(622,6510092348),(623,626470203950983971329098194997),(625,2535563663694461678724768524812292),(626,1008867896028037184),(627,571996608583481896766594908208),(638,103915527053364),(639,52232909922324),(642,4612194980715181809705),(643,139100905914420),(644,12684369985),(650,24181209923200708931395602),(654,807167736949093264021692416006),(663,68010268680582400213254172),(664,8302034745549157564444),(670,557140121178950014990145552457),(674,127008694223049),(679,139103590539457),(689,15436906723),(691,16443621598),(693,1076487317421023418),(694,127008090243207),(695,9261130317296189997108),(702,15973728467),(705,999917871914868819),(707,3910988990995329368068),(710,75566387121590955981201558),(737,1139514613868953628),(739,68726725025851),(742,4362510365),(744,16108011739),(750,13429788191944442781740),(761,1135039063399170220),(762,7584096273),(769,8389091381),(773,1080990919061864580),(789,70126147069782688925884552),(803,8389492787),(816,1139542110049198132),(823,17614319710174790093428444218620420100),(829,307041168638452084350478680086),(846,1751936540138848260),(847,16845750444),(848,1751958533056086060),(849,1787965337157812228),(851,1823994134176776196),(852,4362412049),(856,15089760920264280948740),(861,2400521),(862,3252517),(864,3350821),(865,851242456342577193),(866,252559716987521837668862312452),(867,83818490240791988222528740582297692281824029912121348),(868,14352044320389790793794),(869,1783483730447679532),(871,1819512527466643500),(872,1842030525603495980),(873,1843347),(875,262462633392378466706752110620),(878,3350845),(882,33853944789817235360546820),(886,3252551),(888,14942340130748496445506),(889,3318097),(890,14610298737421724516418),(893,594245072100710509292062048272),(903,6789068420597026693172),(924,14966071325),(927,2535581007851886648687804327264297),(939,563012080190726176),(940,1013431426018943109),(941,131951194325124),(942,1085494517548261569),(943,55528894308372),(945,3800484189480675614761),(965,594276508267553501820363112594),(969,20771337592412197324946041076980236332),(972,68727060865092),(973,8302007711853611884596),(975,122060287918227),(987,131951529967748),(989,106115490054289),(993,2150145887743245451231439786057734),(995,56631627259945),(1006,131948576514089),(1013,22542538678277),(1019,26391030702085),(1028,62129655373895),(1032,56629211340841),(1036,4362567712),(1037,4362567709),(1039,68726725189700),(1040,12953575596),(1042,56629546762262),(1044,66498963579883003948712076),(1045,4161183766),(1048,6788964824609578360884),(1051,139102986149940),(1054,7416338797642285908103),(1057,53331616145440),(1058,127008962584742),(1059,1040450275272892566),(1062,30225949719762040749342724),(1063,123708548235399),(1065,123709555335328),(1068,56628070391816),(1069,101709120962600),(1070,262470492037476332793191841836),(1072,1139511871331786804),(1073,110514274451588),(1074,4026966036),(1078,81919253839900),(1079,8560262140434176327816),(1082,1139543210634739869),(1083,1139532764401786932),(1090,828757999954927668),(1092,68727060865084),(1093,905311496099233937),(1095,972878683708776469),(1098,16980492510),(1099,9335052401580386189364),(1101,105015240130715),(1102,1139511871801630772),(1103,4026966052),(1106,139101979844796),(1107,1126030763290583230),(1108,32038969428721474224758790),(1109,9335097462319832735908),(1110,4161183782),(1113,454892702644117542),(1114,1139544861311721650),(1115,46734747541533),(1116,454910296507981865),(1117,8412616123095850721344),(1118,62128917127200),(1119,1139543212245458996),(1121,123708816728197),(1123,62128917299217),(1124,55531042127945),(1127,16845873277),(1128,8855464086055177527368),(1131,68727664549941),(1135,68723839246356),(1138,68726725189652),(1140,70125999554385140944257157),(1142,8389287996),(1143,68725181546556),(1144,454910296977907782),(1146,4169419059958408093734),(1147,563012082606710829),(1150,58337681405931764137042065),(1152,4362387478),(1153,16980492478),(1154,3557081110),(1156,309519165997544756919495188526),(1157,999909628732162193),(1158,4868332964281059952613237246247048),(1159,7674566190327676371077),(1161,46733271146525),(1164,4362510374),(1166,6510329885),(1168,37783101304533468181610500),(1169,138553499295951),(1172,436884902009708561),(1173,9003056068993060470893),(1175,1085498367650930864),(1179,131956026753228),(1182,1040455223477944527),(1186,8275532637153536987395295413813292),(1187,106115557081245),(1188,139104396042430),(1189,1080987620459790493),(1190,623997346519030679877415796892),(1191,14966071361),(1197,8892402629997194158132),(1200,7969930299079226622021),(1202,1139542661952815261),(1206,17614339910880350967769306588158156806),(1212,123709555261590),(1214,4888635184552708069900811089543232),(1215,508966136420106257),(1216,1044962121103253649),(1218,131948912115776),(1219,60480052568102),(1220,8412580057467071602752),(1221,123709555359894),(1222,508963387104108580),(1223,137453852549183),(1224,1080943079768596521),(1225,56631627399206),(1226,132507124637873),(1228,10133970997),(1231,134705074340038),(1232,1080969473349263401),(1233,132506050871468),(1236,9298059818841827450941),(1238,14899175446),(1239,4612194980715517452305),(1240,2064491),(1247,1026877345527005220),(1249,8389140509),(1250,454896551270432809),(1253,7047444454062500708488),(1256,68726725320740),(1257,508960089106317320),(1258,62128917159968),(1260,2150190463256988754161039168552964),(1261,122052703469609),(1264,16980361406),(1268,60480052568105),(1269,6510305312),(1271,508942496047636512),(1272,7584178224),(1274,696387),(1276,4094124070),(1277,110511657222279),(1283,62128917176352),(1284,981897982156210240),(1287,56629010014249),(1292,15053052129185513357344),(1293,563012082607079492),(1295,68727060865060),(1300,1024107),(1301,62128917061649),(1302,508963388110790697),(1305,46733405241364),(1307,6912614447),(1308,55531444805705),(1311,7181475876),(1313,56629546958889),(1315,116004181540884),(1316,20771459326489340990330418213413199904),(1317,8389009453),(1318,68726255427661),(1319,8389140539),(1321,7637744768020833730696),(1322,1135039613288546406),(1323,59380540940324),(1324,32040260844939413081341956),(1325,463924644199129120),(1332,132506655113406),(1334,132506655146185),(1339,68723839295520),(1340,9298059818841827352626),(1343,1085495069048881318),(1345,55531042119757),(1351,1139544862318100653),(1353,68725181653069),(1355,12027772588649064546376),(1356,8389353532),(1357,14905446628855839596585),(1358,1085494518689112214),(1360,6107603012),(1361,132506050896044),(1362,1071983720075485350),(1365,16040190086),(1367,56631627472937),(1369,508962289807368260),(1372,14698463382),(1373,17614299395583884019244364937715302404),(1374,122407650328573684744749122),(1387,8389492827),(1390,70126110225834137407783044),(1393,70126110225837986101665990),(1395,1139542662556926158),(1396,10133946406),(1397,7969916788280344584325),(1399,66498484090639526938181777),(1401,436892599463739424),(1404,67),(1416,14698610886),(1421,119859250946199),(1422,53332622712861),(1428,132506654875825),(1430,6510215197),(1433,508966138030858257),(1438,2550317075),(1442,563017029335531597),(1443,62128917299273),(1450,508967235931873297),(1451,55531042054164),(1452,68723839180832),(1454,1918587496001439842308),(1455,1085491220154384585),(1459,137455128600798),(1461,137455128600766),(1462,132506252337342),(1465,46733606690845),(1469,1139540462862344349),(1475,60480052314153),(1476,6510329921),(1480,6510092336),(1482,8560329697177835741351),(1485,8254898198),(1489,7583834129),(1495,127558852821199),(1499,563017027993190445),(1507,508967236401635369),(1508,68723839246372),(1517,10805059644),(1518,14698610838),(1521,279806488991681349564315828256),(1532,29140413980717),(1538,85771571437601),(1544,53332622778385),(1545,68723033915437),(1548,68723839320093),(1549,73753035317191153793925269),(1550,454917444139032612),(1555,132506655170761),(1556,138003609075862),(1557,1071978770393972886),(1558,132506655138011),(1562,62127776063527),(1568,127008694296777),(1569,1013429776952729733),(1573,2656412220204165152772),(1574,2028404386586195586886435954900998),(1575,508967237542551600),(1578,262470492037476332790507159556),(1579,14905446628854698606621),(1580,309519165997544756919495245870),(1583,60480052076566),(1585,454892702778335252),(1586,123155436830816),(1587,999917875270680711),(1589,4094124054),(1591,1918587497101152796676),(1593,68725181423645),(1613,20771337592412197214256570535516839982),(1616,279808000370424893023302664236),(1617,1139537164662710374),(1625,454917444138770437),(1626,53331481927712),(1628,262463237744544753136515039236),(1631,508942496182009897),(1632,68726724976693),(1636,563012080190865453),(1641,53331683188765),(1644,2398355985748044619813),(1647,292768064666509353),(1663,56631627382820),(1665,1013431976446238880),(1671,123705863176220),(1673,9335047910077265846336),(1675,2150158272886700121075516044279814),(1678,34088216305711),(1679,454899300049502253),(1681,123705862881296),(1683,62126769430560),(1688,5111761501465224958596606862622853),(1690,68010047270111171421732997),(1698,62129319985199),(1703,62129655373872),(1705,139103724904655),(1708,56629546786838),(1724,436889300593090577),(1726,139103590424767),(1733,139103724642493),(1739,1139542662556663982),(1741,1139548160047816861),(1744,562979093835259945),(1745,122608030015634),(1750,1080990361922641959),(1751,7969714098256210960517),(1754,8486204891529061244949),(1764,1139544861647274177),(1767,75566055071188231870718099),(1769,3099179116718851145732),(1773,55529364168745),(1775,454892702778236933),(1776,56628405936150),(1779,12886466733),(1784,626470203840285489743847989269),(1785,4058770141607484596265),(1790,97311141625888),(1791,32988905840659),(1796,1085487370991116421),(1799,563012082606973001),(1801,123709152633030),(1803,7181492262),(1806,13429734148748914237484),(1809,1139543211641413805),(1818,16107003952),(1820,132506655170695),(1827,67705159069679699609854000),(1830,4612194960923569856553),(1831,463926289976598566),(1833,16980492513),(1834,4612194985665198825513),(1837,139104396026044),(1838,1139544859902181533),(1839,5704417299),(1840,6510215231),(1842,68725181480980),(1844,686641072052567967518955442850182695172792525032847097860),(1850,563003285440143392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d425b83090ab1 0x21e2998b5f0096 0x219406b8bdb0441 0xeca04dc7a71332) (w 0x29627c8129014a 0x5ec060cba30e49 0x2963f687a7014a 0x26c05283290fdd)) (q (w 0x2144cc85cd0e86 0x29601d800d0f4e 0xc9c3f780d90e85 0x29404d87a70652) (w 0x1d201dc03b001a 0x5dc0d0409b82e2 0x141a052c7a70e86 0x27c01880ed04ba))) (q (q (w 0x21424183c5036a 0x5a06cc2f509f2 0x2184247802b8056 0x37e17a80f306b6) (w 0x22d2072c537126d 0x3c29b810790ee 0x6fc45f808d0ac6 0x6cc00b41118906)) (q (w 0xbd408181010952 0x2a5c30c8a56822f 0x1d1c37681970abe 0xc5c19586f50062) (w 0x2e4440c89eb140e 0x120c27c8af907fa 0x18541a5816713aa 0xd2c06c84f901be)))) (q (q (q (w 0x1f208ec61505ea 0x295c4c38271032e 0x16e42dd89f10ffe 0xd2c06c811d00fb) (w 0x47604282f50c2a 0x218c257896119fd 0xc401482c9032e 0x63423b831718ca)) (q (w 0x13e4042836f1036 0x1fc43a282f50696 0x120c27c80df023a 0x185417a834b01b2) (w 0x27ac503832a823b 0x201c3a4812d93aa 0x37c0b3811d0fe6 0x13e40a382f50696))) (q (q (w 0x185457c803b001a 0x349c3ab8be2823b 0x2be417a834b02ce 0x293c33c89b10c2a) (w 0x946a2866e828b 0x632012c55f1436 0x10bc16483ef0c56 0xbd41a581170952)) (q (w 0xf1430a808509f2 0x1a0a0a4c145036a 0x172c2e38a57004a 0x1fd43f981490fe2) (w 0xec006811d028a 0xbd406c834a804b 0x51c088880301b3 0x151c54186fa823b))))) (q (q (q (q (w 0x63452d80af13d6 0xbd41a580df02ce 0x202c2af83fd09f2 0x2be0a3811d0222) (w 0x27c0b383171bf9 0x13e417a834b0062 0xf140da84a1010a 0x13fc1ab40df9006)) (q (w 0x151c5ac88e508c6 0x59c06b8e750a86 0xbd408b8129024e 0x91457c808509f2) (w 0x27ac52440df81be 0xbd41a5816714b6 0x19e44d8880b0abe 0x125c276411d949a))) (q (q (w 0xbd408b848f09e2 0x39c18b808509f2 0x47412285430a4e 0x45c09440e795f2) (w 0x51604284f905ea 0x47412280e702ce 0x2be05780df15f2 0x45c09380f308a9)) (q (w 0x91404284f905ea 0x3401280af0ff2 0x99410040258076 0x65c018850704be) (w 0x17dc30b869b14ae 0x151c29386ed152e 0x296c4f585430dea 0x1eac0b3855f13aa)))) (q (q (q (w 0xdfc04284f90696 0x1eb43d783fd10b6 0x1ed4241866d0c2a 0x37e1e38ab2815f) (w 0x2be3d48af9015d 0x134c34083390795 0x160c31d855f09aa 0xcdc1918ca1152e)) (q (w 0x1b84376817b0e76 0x1bd4293871f0dba 0x281c2fa8a190d92 0x59c4ea854313d6) (w 0xff442d84f90696 0x2bc30a87ad0f5e 0x25f2057c7a915f2 0x49c5ee80f30172))) (q (q (w 0x21427c8145022e 0x2bc3d9824510b6 0x9601d800d004a 0x348a057c0d30019) (w 0xd2c05ccba31386 0x340a3861505ea 0xec0128615015e 0x353c3c9862481cf)) (q (w 0x213c00b411795ae 0x41636980f5020a 0x6a4082856f1299 0x14cc42d86d30696) (w 0xec057800d09ea 0x39e012861501ce 0xec0068111015d 0x1b4c0d481da815f)))))) (q (q (q (q (q (w 0x2bc0a380870a66 0x1eca057c00d0076 0x39c00680af010e 0x74c2544025804a) (w 0x21417a888501da 0x341e281b5015f 0xa401540e78076 0x13e417a80f3091e)) (q (w 0xec006835b0906 0xbd40bd834a8057 0x1fbc2e58b330e4a 0x3407387e50056) (w 0x1f8c3f687a70076 0x2c420e402b804a 0x26fc0f983bb107a 0x218c0cb810315ba))) (q (q (w 0xc5c0148031002e 0x6341b7881b08ee 0x21427c82f50696 0xac3a180d90906) (w 0x1f9c3d3803b001a 0x2943f74031804a 0x1f8c01580310163 0x624060402b804a)) (q (w 0x1e9c01d82f50696 0xac00680250fda 0x40c08080168057 0x3cc05781270366) (w 0x91404284f905ea 0x294006803b0056 0xec01581110fde 0x943f18025001a)))) (q (q (q (w 0x96006802b010e 0x5404a8c650249 0x13e4051808502fa 0xa5c1348208802b) (w 0x19b46be8d970d2a 0x116c3cf88628057 0x149c212842307a2 0x13e42a38543090a)) (q (w 0xc60068085078a 0xaac05f802f002d 0x301420c812b0726 0x42c018802f82ce) (w 0x21427c80150056 0x3401283c50146 0x95c07e867a8057 0x130400186a310ca))) (q (q (w 0xb2c2af842b0dea 0xaec3a389eb140e 0x32842c1400393aa 0xc7c19884c90a4e) (w 0xc48988b70a86 0x35c169400393aa 0x59c094812b01f6 0xc61be86790006)) (q (w 0x1d1c2af8d450609 0x151c6398c130916 0xbc15d89d50006 0x1f427c837d0062) (w 0x94051800d010a 0x157c26081ba8007 0xaec00187450fe2 0x2be41fe80cd00fa))))) (q (q (q (q (w 0x5405180850056 0x112001c00d004a 0x20344f08a5906ce 0x31cc293852b034a) (w 0x36d43a4891d04ae 0xc3f988070ffa 0xac012800d002a 0x3a001c0250676)) (q (w 0x19b42a785d11b36 0xbe29b800e802b 0x197c2e881dd001d 0xb3c47240318a9e) (w 0xaac47e403b943e 0x94001801080fb 0x4ac06387428007 0x28c27d818b011e))) (q (q (w 0xdf416687ef010a 0x21e00680250006 0x78c029402b8056 0x172c47b8cc10da2) (w 0x1ee43f4803d0fde 0x1f942af8d450fc6 0xff401280cd0056 0x23e00187e7001a)) (q (w 0x1bd418f8dff0d45 0x281c4ea89eb10ba 0x377c45481a302d6 0x3514260808f0e86) (w 0x3343dc87e90576 0x1f942af800d07fa 0xc3f187e70056 0x940088087004a)))) (q (q (q (w 0x95c44782ec8007 0x27c1048197038a 0x91415d808509f2 0xc00680a3055a) (w 0xe0128011004a 0x29c03a88bd0f49 0x96053809a801b 0x37426580fd0191)) (q (w 0x10c03486af0012 0x101c4e9815902de 0x1e9445d83f1092a 0x2615d800d004a) (w 0x1ecc40181710501 0x2605380090fbe 0x30d403484890a39 0x1a7436286ef0d5a))) (q (q (w 0x10441580fd06ba 0xb2c48c836f1746 0x1ea43f887f9001b 0x5541d140258faa) (w 0x941e180a70012 0x2657c83c30afe 0x2aaa012c3610135 0x1542c8859307f2)) (q (w 0x9404c87a48057 0x1140c0896c804b 0xdbc5c884dd0496 0x1ecc020c91902e2) (w 0xc01283610afe 0x7e432f892a804b 0x9ec09087fb0c42 0x74448684750652))))))) (q (q (q (q (q (q (w 0x1fc2fb83f9189a 0x16442c980fb01fa 0xc9441580450e4e 0x24641b78ba3038a) (w 0x1fd415d857f0056 0x15842b287f9085e 0x2dcc3a28561175e 0x343f8402b8f52)) (q (w 0x1f543d487f90056 0xc2bf8009004a 0xf4c2bc400995f2 0x364c58bdd0c9a) (w 0x13dc30581b71332 0xf0c5d780090a66 0x1d42012c0030ac2 0x422015c74706a2))) (q (q (w 0x2dcc015817f01e2 0x13dc30582d906be 0x205a015c5330da6 0x200c16c83c1084e) (w 0xc012802b0fbe 0x14f469840258012 0x714078894b0b26 0x31cc482873b1a1e)) (q (w 0x6dc00687b501f6 0x13dc30582d906be 0xf0c5d785330da6 0xb643da400d8ac2) (w 0x3445d87ab0f32 0xc01287a50f66 0x21bc49b40098012 0x21427c8b1105c2)))) (q (q (q (w 0x24006c3ed07ea 0x1341db40098006 0x15144bc88e9099e 0x9627a8c4107da) (w 0x2420881c51231 0x11bc0a1402b8006 0x6fc158800f125e 0x204c02040458cda)) (q (w 0x18042bf80450ff6 0x23ba020c00307d6 0x5543ea87f10782 0xac0208329053a) (w 0x9ac174402b8012 0x10440e282bb120a 0x2822020c0030012 0x1ed40df810f0562))) (q (q (w 0x1eac123804d8c02 0xac3d287a90082 0x3822015c0030012 0x13e45ca81151622) (w 0x2a40b283eb010a 0x29b432b83ed0c02 0xc004802b0083 0x2ebc258800e8057)) (q (w 0x14cc5b38651062a 0xfac0158055985a 0x4a2004c0030012 0x1a7c34d88a709d2) (w 0x28c1cf82a103ea 0x16442c781d5128e 0x6bc40b402b82fa 0x7c43dd872280eb))))) (q (q (q (q (w 0x1ce43a7407f8e82 0x1d401e80858682 0x21e0048099102e 0x77429b89650a3d) (w 0x362c32f83411b92 0xf403f408f80ee 0x1f7c3f08d8b0146 0xf60048003010e)) (q (w 0x251c03e803900a5 0x1fe051802b0c1e 0x22b415081b10179 0x1fc043c3671042) (w 0x200c1e185610146 0x264639874f048e 0x1fe01e80090006 0x251c0c1807d0071))) (q (q (w 0x5f4051802b0c1e 0xf0c04383c30ac2 0xec44440398146 0xe43ef87d711a2) (w 0x19e403f8a790fbe 0xaec0048003007a 0x1f41388e468073 0x17dc3078947073e)) (q (w 0x15840be80a30056 0x28c1e180870786 0x31cc3a28e0f0fe2 0x1fe43ea84df0ff6) (w 0x3400480030072 0x4e4007402b8006 0xfac49786010562 0xac01cc2ad0c02)))) (q (q (q (w 0x1ba015c0090006 0x9201dc33f001a 0xec015402587ea 0x122004c0030012) (w 0xb140d681f308e2 0x218444e848f046a 0xbd41ad80f305ee 0x89430781fa8057)) (q (w 0x8d416281ad0092 0xbdc430889d091e 0xf617a835b01e6 0x15e42e483bb103d) (w 0x15840da84a10aea 0x234158800e80fb 0x39444b407f837e 0x6d45d78c1b1156))) (q (q (w 0x21e24185610786 0x200c3a3849519a5 0x5dc09640958fae 0x65c067809f8e82) (w 0xac04a80a715f2 0x2417a8147010e 0x139a051c003001a 0xb7a057c4950782)) (q (w 0xa642838225058a 0x9c405787230546 0x123a057c4830402 0x75c0ea80490a0e) (w 0x28ac051805d015e 0xac04a848303fa 0x2417a8147010e 0x202ec003001a)))))) (q (q (q (q (q (w 0x5dc65a84d315e6 0x28e3ef874f0782 0x1d0418083c10001 0x20640c0832b10ba) (w 0x349c1b789eb140e 0x1742ae80df02e2 0x2be42bf80950146 0xbd40068087014e)) (q (w 0xc00481470056 0x1e94185873a80bb 0xac006805d0f66 0xae0018009028e) (w 0x2d540d386bb00d1 0x20241f084690b9e 0x1184244801d11e2 0xefc000405d8782))) (q (q (w 0xf04067805d1192 0x1ea43fc87d50fe2 0x2be42bf802b00bb 0x340a38087014e) (w 0xae001800905ea 0x198424780290091 0xbd42c7859303ae 0x10f440c40298906)) (q (w 0x157460e8171032e 0x125447883dd0052 0x27c001800905ea 0x2be42bf80950146) (w 0xbd40068087014e 0xa60018009007a 0x14fc1df84670001 0x1eac45d84951192)))) (q (q (q (w 0x15fc01487b30f4a 0x3404380a715f2 0x174001800905ea 0x51c04380a70056) (w 0xc2bf82f5001a 0x1f2014caf90012 0x30c3eb402b8786 0xf617a80f30e1e)) (q (w 0x20c42e589a90d05 0x19e417a803d012a 0xf041c58000807b 0x1f7c40182371192) (w 0x19e44d88af9007a 0xc2bf802b001a 0xac3d540018012 0x343d2403d9c1e))) (q (q (w 0xc00087b3007a 0x11ea000c0290012 0x86410d853706f6 0x2ebc22985f3126e) (w 0x6d425085750862 0x2400185610786 0xd201ec0290cf2 0x1f5401e87f105ea)) (q (w 0x43fc80290012 0x51a000c003001a 0xf6300802980fe 0x8b436786471a39) (w 0x12cc4218e7516b2 0x5c41b789eb1722 0x1765278af90fae 0x2e4429582130a8d))))) (q (q (q (q (w 0x20c40b88b8913d6 0x293c57c805d149a 0x26c4015861505ea 0xf4020860100fe) (w 0x1eac42d883080bb 0x17402087a50056 0xc0008009007a 0x1fc02787fa8057)) (q (w 0x13e00180090c02 0x163c0ea84fd0469 0x1761f5860114fe 0x1fc3fd82f51061) (w 0x1f5402787f10c02 0x1ea400180090002 0xc00080410056 0x4ca000c0090022))) (q (q (w 0xae29984831aa6 0xc0048001028e 0x14cc36981a88083 0xd9c07d858c809f) (w 0x196c0e282e905da 0xb9400382b90caa 0x8e412183d7005a 0x15e460d84530be6)) (q (w 0xf0c0da84a10aea 0x1eaa003c0030ac2 0x76c3d9402d9032 0x1e9201ac2f5006a) (w 0x59c01680351032 0x1e4247812b062e 0x13dc027860b01ea 0x1c012853305ea)))) (q (q (q (w 0x14cc012802b0082 0xb600080090006 0xb401ac3eb00a9 0x2400880010006) (w 0x2604c87d28003 0xc3f687e3001a 0xdbc0ec402d8002 0x4f43f788df1792)) (q (w 0xfac30080450162 0xe400087a70fc6 0xa016c003005a 0x15a020c02d05b2) (w 0xc01d87a70652 0x1043f7802d0002 0xc01680350002 0x3406187d2805b))) (q (q (w 0x1f8c00087ed0006 0x443d3400d8002 0x4016800d006b 0x13dc3cd860a801b) (w 0x1fb44d7872505ea 0xac3f780070fca 0x3429980250fa6 0xd40008003005a)) (q (w 0x892003c02d0002 0x4c42678101025e 0xb7411a8049035a 0x142407982f5091e) (w 0xbd4079805d07f2 0x1543f180390f4e 0xc016800707d6 0x1f8c01c80a50002)))))))) (q (q (q (q (q (q (q (w 0x1fc3f783eb00aa 0xc01680070c02 0x26c6d640018002 0xe00087dd1232) (w 0x400188110fe5 0xf7461486968007 0x37844ed836701f6 0xfdc2124007941e)) (q (w 0x364528081095e 0x9608980810e3d 0x40ef8163118e 0x283c6f080990f4a) (w 0xc57c87ad01d6 0x27ac1f2402d8002 0x11c04c815d140e 0x3c2fb8441170e))) (q (q (w 0x385c1b385391206 0x72c5078de1000e 0x1d2201ac5d115f2 0x22e40b587fd002a) (w 0x2b8a01cc035117a 0xfdc21683e908e6 0xee1a08ae7112a 0x1cac00a83550019)) (q (w 0x2474463800f0e92 0x13e401d85270a72 0x174401a80390fb2 0x212006c001005a) (w 0x26143b18803002a 0x4006880b0f66 0x248c414400d8006 0x5c04580b70ba2)))) (q (q (q (w 0x20444589fb0202 0x1214395817d073a 0x14c2fa87490fb2 0x20343d68c730132) (w 0x40068003082e 0x194c1ee844e801b 0x397a016c4ed09e2 0x105c405403581ba)) (q (w 0x1f0a006c001001a 0x56c1ba8745062e 0x1ef43fd80150062 0x1fcc50782bb0fea) (w 0x1fcc3fa829e802b 0x37843e387f1002a 0xc00687f30f52 0xa7c6f040038002))) (q (q (w 0xc2998006801b 0x3ec01640158002 0x393201dcde10073 0x328c406804186de) (w 0xcec3d68b730e92 0xc00080151016 0x56429821e8007 0x1c0c5e385dd0c41)) (q (w 0x66434c86a10bee 0xb441b3837106d6 0x1161468cbf138a 0xafa024c17b15dd) (w 0x1f7404d404f8446 0x3f40a940578002 0x71c41583250632 0xaec48c836f008a))))) (q (q (q (q (w 0x1f541f8828d0fba 0x15c0008003056e 0x11600080411332 0x23d468f80dd03cd) (w 0x2be43af8ddb0596 0x1b0c346405d8576 0x259432f85eb06de 0x1fec3a287f10cda)) (q (w 0x14e40078b7300ae 0x43ee805d0a6e 0x10600080450082 0x373c55c83f9002d) (w 0x25946f84045926e 0x5f43eb80770ebe 0x1e943a08d8b011e 0x22415b40578002))) (q (q (w 0x104001809900ae 0x67424a884c80bb 0x136401a805313aa 0x38c0b580d504ae) (w 0x112034c2bb02b6 0x20a2022c9370ce6 0x3c404b80bb0896 0xb84305800f079e)) (q (w 0xfb427c81911622 0x1ed40be80990fc2 0x4034805d0ea2 0x1e9202ec0410006) (w 0x960ef873b004a 0x122c24881e31575 0x56c04c805306ba 0x28a412d82bb15f2)))) (q (q (q (w 0x402e8053806a 0x137c13187d480bb 0xdd412940778f52 0xaec0e3825504ee) (w 0x1a8c30186ca80f3 0x1e403ecaf9006a 0xaec6d0825b02b6 0x1fd403b87fb00f3)) (q (w 0x4001805d00ef 0x2dec38b405d8082 0x2ec257844d0896 0x15e6c58057114a) (w 0x15b41dd80d7148d 0x13e405b841d13f6 0x204257809307da 0x1d4439987e102fa))) (q (q (w 0x231c04c802500ae 0x104000800300d2 0x14e429b800f0a4e 0x1dc000805300ba) (w 0x9600080030082 0x337a020c08f00e9 0xdbc0e3882b08fe 0x14e15d815b1232)) (q (w 0x205c3d980411309 0xc000825b00a6 0x106012880f0f96 0x1f465c83751159) (w 0x180c609815b006a 0x1f2c00082bb04b6 0x960128041101e 0x1060c580f900dd)))))) (q (q (q (q (q (w 0x2be440980530f69 0x9b403c40578032 0x182c020800100ae 0x14cc00182d909ee) (w 0x640294057804a 0x10430587b300bb 0x203c3e5853309ee 0xc012800100ae)) (q (w 0x961468b908007 0x8bc4fc85fb0679 0x5a44c681cb04f2 0x2e441c68cbf0fe6) (w 0x43ee828d06de 0x9400040578006 0x3dc632804480d3 0x1be2418e5d12ca))) (q (q (w 0x8940f481970689 0xaca03ac1c504ca 0x1d42ca85970ac2 0x18341f986991bce) (w 0x3cc241801100de 0x1dc27c82e080ef 0x1d1472e820700de 0x32fc0b38169062e)) (q (w 0x120c077836f071a 0x1a40018001051a 0x15e001814700ae 0x373c07b87b71571) (w 0x39743368d13126e 0x120c008873b02f6 0x3f428a40698b86 0x10041b3858709ae)))) (q (q (q (w 0x2d40f5869b00ca 0xbdc172811f032e 0x120c01684f30cb6 0x113c1ee81cb049e) (w 0x1be0bd80f30cda 0x72c177898f18bd 0xa0c03789a080ef 0x3cc172819703d2)) (q (w 0x1ebc24185c30e76 0xf74279865b0396 0x13e43d28495089e 0x19b403b80fb005a) (w 0x2cb400887a90f5a 0xb427c87a5092a 0x1ea4336807701f6 0x1cea037c0110f5a))) (q (q (w 0x120c00885c31cba 0x1e62938207123a 0x443d4814700de 0x1be00180570002) (w 0x379c03a8aa512c9 0x17dc2e486990d1a 0x120c3368c4f0c4a 0x3dc0224075892a)) (q (w 0x11639d85c31a26 0x165c0e2839905dd 0x3984022860d07e6 0x1c7c0bd8e5d0a8e) (w 0x1bc000856105f2 0x1cec0a385c30906 0x4402b87a9092a 0x195c5d740458006))))) (q (q (q (q (w 0xf7438f84f300d2 0xacc45d88f11af2 0x40a380450f56 0x1ea43d2849500de) (w 0x116001801100ae 0x1d41418e610b0d 0x1bc3d780010ac2 0x1cec07981470b86)) (q (w 0x15c3d487a5092a 0x6407d80030022 0x1140808103002e 0x1a641878b1a80eb) (w 0x22c21b860d029e 0xf7438f806902f6 0x1eac45d88f11af2 0x404081801700ea))) (q (q (w 0x43d28495008a 0x51c2e1806f0f52 0x15c008873b01e6 0x344c41b40458006) (w 0x1cec02284f905c2 0x15c00181470022 0x2bac007404580de 0x13e430582e11622)) (q (w 0x12543d2806987da 0x5ac0f885470e3e 0x15c03787a9008a 0x1ea403c80030022) (w 0xc008814700ae 0x27ac1b88c58808b 0x118c34b86650cfa 0x150c2a383670a4e)))) (q (q (q (w 0x293c4fa828d071a 0x1be63784d480af 0x7403ac365022d 0x9e44c688590bf6) (w 0x2da03cccc9051a 0x5c402b407d93f6 0x134a042c0450002 0x276c12783dd12c2)) (q (w 0x1c7c27c80810396 0x121424a849b0f4a 0x2cf2043c0010022 0x2be402f8b5d18de) (w 0x216430c86468113 0x11c0218c5f05da 0x93c26a87eb0112 0x21c51681cb13b6))) (q (q (w 0xc00887ad0f5e 0x11e04280450002 0x14fc730815f05dd 0x1214040807c810f) (w 0x24c5a3853f0f4a 0x5bc39d871f01e6 0x59c293801102d6 0x149c29c82070a86)) (q (w 0x11e0018085008e 0x126c3d280690e3d 0x4402b8547092a 0x11c02280010006) (w 0x136430e873e80af 0x1354264849511ca 0x242433e40698916 0x14ac4d682eb186a))))))) (q (q (q (q (q (q (w 0x57c29480871cc2 0x2da03ecaf90a7e 0x27ec30582e10066 0x35c27c80bb0102) (w 0x126c03487a50e3e 0x5c403e8485092a 0x11400080030022 0xce02b8167008e)) (q (w 0x2044fd8aeb0229 0x1c7c1f684f900af 0x1a406b81710f4a 0x59c5a3853f0936) (w 0x81c29380110a86 0x400180470066 0xc7403a4033808a 0xa344f78d27065a))) (q (q (w 0x32fc18e8078808f 0x1a41c0842080d3 0x263442c801d008e 0x1ef400887a9051a) (w 0x400187f30fea 0x1a4a00ec033008a 0x195416286970ad6 0x161c07e84e2808f)) (q (w 0x71442287d500ca 0x287c0f481ef0fe2 0xdbc14687f50f7a 0x1fc42fb8e5480cb) (w 0x19203ac4a10ace 0x3cc18b82e5032e 0x11c3a28cc9197e 0x1ea403a89c306de)))) (q (q (q (w 0x11400180010022 0x1b2a00ec033003a 0x11e2c3837306ea 0x1a203ac0b305c9) (w 0x1ef400887a906de 0x368a03cc7f30fea 0x1fc203ec2c5058e 0x1f417284a11c1e)) (q (w 0x19405d81970faa 0x1240a784510896 0x3cc2178093062e 0x3bc3a28cc9197e) (w 0x1ea4146843b06de 0x7403c82070022 0x400180450066 0x19d4187869a803b))) (q (q (w 0x53c3ac80d10c1a 0x22c00585330196 0x19cc49e800e8017 0x272c34d40338ca6) (w 0x22c00584fd0c1e 0x3d4369853300e6 0x2e27b88c30066 0x11662082e1001d)) (q (w 0x1e9200ac02b0029 0x1aa414787ad072e 0x1cac07d82a680cb 0x1f7466480690b0e) (w 0x1e600c8af906de 0x294c48782610409 0x1cc04580911886 0x1e43d6871f005a))))) (q (q (q (q (w 0x441e4800f00ca 0x3cc633875b1186 0x1f6369853309ee 0x1dc1ee86531c25) (w 0x1e2042c5331ab2 0x3ec04287ad1746 0x1d6c008807d0f16 0x14cc27b80f318ce)) (q (w 0x102c4c440798da6 0x1f635487a512fe 0x9c27883f30eb1 0x32fc2c3831701f6) (w 0x6427b836f1992 0x1c7c022807c804f 0x2c4d08e35004e 0x51c000801100f2))) (q (q (w 0x319c3ad88c3002a 0x14cc27b800301e6 0xb2013c01d0da6 0x161a022c1cb15d2) (w 0x1e61b787dd1992 0xdbc3ee80690e91 0x17ec02f40699386 0x3ec26a8c5f01c2)) (q (w 0x5cc0e5802d049e 0x1eb43d787a50e76 0x3ec6d7408780d2 0x270c5d180790e2e) (w 0xa3c03e40898032 0x32e403181ea80fb 0x1af406d805f0356 0x11c1ba84d51c1e)))) (q (q (q (w 0x48c07d89210762 0xcdc03e871f00e6 0x1ebc3d2873b0646 0x182c00c80f50112) (w 0x11e57c8011010e 0x14cc01680fb0109 0x18e03487ac80bf 0xb8403d8d35126d)) (q (w 0x18c30583ed1882 0x44299804700be 0x1d22023caf909ee 0x1161b78c19008a) (w 0x1a8c30c804310b1 0x191c00c86cb0b0a 0x1d6c1ba86430586 0x40c177882505da))) (q (q (w 0xb4191833701f6 0x1eb43d7873b0396 0x11a021caf9008a 0x400a8147004e) (w 0x5600e84f70006 0x17dc1b382790e55 0x394c18880d300ca 0x400180110056)) (q (w 0x9e00e80150312 0x62405c807d0e3d 0x1ec137806c808b 0x1141f68c41056e) (w 0x51c021860b01ea 0x400a817f004e 0x1b4c00180110a66 0x2af200ac01d09ee)))))) (q (q (q (q (q (w 0x7a40f584db0802 0x13cc32d82e5032e 0xf6c07d83dd07be 0x81c1278077089e) (w 0x72c40787cb1cba 0xd6c241866d01e6 0x9e01c8076803b 0x12401cc6a90e61)) (q (w 0x9c29c820712ca 0xd6c00e87df09f2 0x1f7a00ec0f30cda 0x1fe440787cb00a2) (w 0x76405801d102e 0x276c01383dd0451 0x7427c894f004f 0x7640587b30ff2))) (q (q (w 0x134c22189eb0de1 0x151c2938463049e 0x1d3c0bb8b1d18ae 0x1f2c40581cb003a) (w 0x763d987f9101e 0x79407e83e71a2d 0xb044fc8c6b02b6 0x32d437a885d0dda)) (q (w 0x1374421827304fe 0x1f7c5c8817113d6 0x1fe4021c80f0f96 0x5400e857f0f66) (w 0x15a022c0030002 0x24dc5c8899102f6 0x13e41f682e11622 0x1ecc3fc80f3008a)))) (q (q (q (w 0x40018015003a 0x2c441e78936808b 0xfb417080bb0c16 0x1214021804789f2) (w 0x5dc58e85470a4e 0x742bf80450e9e 0x543d987f90006 0x7600180110002)) (q (w 0x13dc01680fb1201 0xb640581cb0a66 0x182c0bf800b0071 0x74016853309ee) (w 0x76c0008003002a 0xc016802b102e 0x1ecc000801d002a 0xe0018011002a))) (q (q (w 0x1fb2005ccb509a1 0xc3f18001004a 0x374c11e87d2802b 0x3ec07e88a9056e) (w 0x20ac0cf8c63038e 0xd9c3f287e7115a 0x1fa44f08341000e 0x1fb40ad87e30f72)) (q (w 0x1e9c00882bb0002 0x1fb200ec003002a 0x1f92012c0030132 0x1d7c42383170062) (w 0xc44580d710ca 0x13e40c380110002 0x13a45758016805b 0xaf401681010206))))) (q (q (q (q (w 0x1f4c27c8081095e 0x1f8c4638725004a 0x1fb400a87a70022 0x7410385270006) (w 0x2600487ec803b 0xe5400784af00e1 0xb84305899f1622 0xec3f3804707da)) (q (w 0x9627c87ef0fda 0xeec1e685050fc9 0x12bc00687e70176 0x149c10388c70e4a) (w 0x1f8c3f48009004a 0x43f6801d0fde 0xc00a87a70022 0x72c07e82748013))) (q (q (w 0xaec0ad8a0f1bc2 0x182c02e87a6801b 0x13dc01d87e70082 0x2429987b90fd2) (w 0x1f9a00ac0010006 0xac2fb836704f2 0xc3f78e530622 0x7600a80090002)) (q (w 0x6415380fb00f1 0x1d0c4368c67002e 0xdbc3928c190312 0x13dc00887a70d52) (w 0x5400485330da6 0x400187ed003a 0x1fec4a487f28007 0x2dac46783a48013)))) (q (q (q (w 0x37465c40159652 0x1d7c4598d1f002f 0x6615d825b15f2 0x27840df808d005d) (w 0x23bc70e8682803b 0x393c65986c6804b 0x27a4557855f1326 0x13c365402b8396)) (q (w 0x2be41ba837302b6 0x11143ff402d8576 0xb2017c0031026 0xb6017800104b6) (w 0x85c36780e30755 0x96c57c837502b6 0xbc01682fd0576 0x28fc00b402d8002))) (q (q (w 0x67c3af88b305fa 0xdbc57c802d1bb6 0x201200bc00104b6 0x4101887503ee) (w 0x5bc625402f8006 0xbc24f83c10a86 0x38c18b81c9001e 0x149c29c853701ba)) (q (w 0x95c44f81e903de 0x5c11381991346 0xdbc001800104b6 0x740a3401786ce) (w 0xd9c0018017005f 0xd412d823e802f 0x24140f682bb1b42 0x180c01a8da11972))))))))) (q (q (q (q (q (q (q (w 0x26c457c825b0576 0xd4c01b40318cf2 0x1c2437286a10d82 0x1fdc31f86690e06) (w 0x23bc012868311da 0x19e44d88e650d02 0x134c25983ca8073 0xec454986e102d6)) (q (w 0x398435086cf0dae 0x26c457c837504d6 0xe601c82fd0cf2 0x7e00f87f709b1) (w 0x3984356848d00d5 0x7bc35082910392 0xf042b4803703d2 0x23bc341863f0cd2))) (q (q (w 0x19e44d88af90d02 0xc6a01bca4d003e 0x2be41ba86d702d6 0xe4526803705fa) (w 0x7c01886791362 0x1b9c24686b08063 0x398420283cb075a 0x72401bc6791362)) (q (w 0x111c11881e903de 0x7c4778a990d06 0x398454980368073 0x7bc56b881f0392) (w 0xe4117823303d2 0x175c4e84037803e 0x185401880370336 0x5c1b780010006)))) (q (q (q (w 0x1fc404e8e5a802f 0x2400e82d5032a 0x1fd400080030ff6 0xc61b787a88013) (w 0x5c00486790042 0x51a00bc3670006 0xad40304007800e 0xbfc36984f70f56)) (q (w 0x19cc00786990c02 0xc5b685330d2e 0x27a417f87ac806f 0x1a6430085f70002) (w 0x14cc34b8673001e 0xde01b800316da 0x5e1b3801706de 0x1ba01ccb910011))) (q (q (w 0x21640e5803f049e 0x3ec615403b803e 0x290c17785f707ba 0x28ca01fc1cb04f2) (w 0x3fc07e8c6f1972 0x2e443fa801f0b0e 0xe4194832f063a 0x2be40008017070e)) (q (w 0xfc52a86988073 0x14055404193c2 0x1ed2002c80d0f5a 0x283c00289490386) (w 0x149c00186150002 0xbc29b8539001e 0x400180090082 0x180c01a8cb88083))))) (q (q (q (q (w 0x19e44d88af9115a 0x11600887ac8087 0xfc00f804314d2 0xe402080010006) (w 0x96c021403f802e 0x16042018e68808f 0x72c13c8a4308ca 0x1e92027caf910b2)) (q (w 0x239407981191116 0x2d7439d871f0e0e 0x3fc0b5816f0d4e 0x150c0b38af901fa) (w 0x54028c0fb0a4e 0x161c0b3804f008a 0x26c400f85430a7e 0x400b80030c2a))) (q (q (w 0x3c22085270cf2 0x1ea200ac5370a72 0xfc02380150042 0x401c80410cf2) (w 0x8ea00ac0170006 0x1d201cc4111c72 0xf7407d82b9032e 0x290c17782e903d2)) (q (w 0x2d5c3ea403f8396 0x3f407f890b16ba 0x1fc400f858701f6 0x3cc01f87f30072) (w 0x1fd418b801501de 0x55c19787450652 0x41c3800306fa 0x18d201fcb91002e)))) (q (q (q (w 0x1240a784571136 0x3c07984b50126 0x14dc34880ef1bce 0xcbc3a2803f0a72) (w 0xc5c5c881570652 0xdf41c6838702ce 0x400a80170006 0x193421c87d8807f)) (q (w 0x2a8c0a08a8f1172 0x20343d68445013a 0x3ec0008a0f0006 0xfe405640499056) (w 0x22542be804d09e6 0x3ec02486010072 0xc30a80011056 0x22542fb82788093))) (q (q (w 0x400881470f5a 0xf60018049007a 0x18d42258e230551 0x13441089950bd2) (w 0x71400280390152 0xc0008a0f115a 0x14dc348800f0052 0xc01e85270a72)) (q (w 0x134c2b483ae800b 0x36c31f8647168a 0xba40f4824f09aa 0x21640e58a430076) (w 0x7045268c548053 0x1eac07e80ff1542 0xee57c88bb0f4a 0x11401c8a9d0022)))))) (q (q (q (q (q (w 0x19e44d880030052 0x400b8005003e 0x12141a1402981f6 0x14fc0078821132a) (w 0x14e429b869100a2 0x7c2c380290a4e 0x1433c80471362 0x400a80170006)) (q (w 0x283c1ac403d807e 0x1ea42728021008f 0x400a803f007a 0x5600b80030c2a) (w 0x55a00cc3190031 0xe341c3832d02e2 0x5c001800106fa 0x14020403d802a))) (q (q (w 0xfe15d8da0800b 0x10634082330cf9 0x1260018b6b0089 0x1a4401c80a90075) (w 0x12401480451042 0x2e6c17481c50396 0xfc020863f0cca 0x89c00b8005003e)) (q (w 0xc01e80150422 0x283c00e401f8002 0x1ea427280211042 0x54113803d003e) (w 0x5c00186150002 0x201400c8146802b 0x204c3008c2d061a 0xc5c02d81bd101a)))) (q (q (q (w 0xc00b8001070e 0x4d43a44019802a 0xcbc18b805b01f2 0x14cc6818032803f) (w 0x14cc5b384f70053 0xc0de8019003e 0x541c3838d02ce 0x58200cc0170002)) (q (w 0x83c0258b6716be 0x14c200fc5330cda 0x4a01dc53305fe 0xec687852f01f2) (w 0x4e29984f705e2 0x13dc178803b0065 0x4a019c53316ce 0x1eb4008880d18e6))) (q (q (w 0xca009c003003e 0xce00f87b518e6 0x13b4014810d1061 0x1ed42be8b6709ee) (w 0x180405087a5003e 0x1eac01980030a66 0xdc00980390053 0x6400b8001037a)) (q (w 0x162019c003002a 0xcc4108b2906f2 0xdc0098601185a 0x400a8019037a) (w 0xd3200ac0170006 0x251200bc647168a 0x39d42a3849d090e 0x1bcc3818025070a))))) (q (q (q (q (w 0x293c36786a10da2 0x1a44083401993ea 0x120c046807f001e 0x760a381bf003a) (w 0x2012c1710939 0x201c02940339022 0x457c825b0066 0x1fc30485068067)) (q (w 0xc01981471cb6 0x96c57c80528067 0x201a01dc001006f 0x16e42dd87ff1be6) (w 0x400a803b007b 0xc0198563003a 0x2fe4016401d86fa 0x190c0a3802d802a))) (q (q (w 0x1ed403385f70b0a 0x1594222880d03ee 0x141b380030002 0x8ac10b4033803a) (w 0xaec0168ddb01aa 0xf40178001002a 0x5400283670066 0xb6001801d0002)) (q (w 0x243fd8367008d 0xc01687f302ae 0x32e420740098002 0x96c30180350086) (w 0x292c33c89b115f2 0x29340628024805b 0x293c54d80190de6 0x26c457c828b04e6)))) (q (q (q (w 0xb400cca4b0cf2 0x40018615002a 0x124c2468944804b 0xdcc73082950da2) (w 0x292c33c89b115f2 0x19141608016805f 0xbc17440178c7e 0x292c0e58a37002e)) (q (w 0x32cc4ec88c8805f 0xbc526855f0056 0x9402281cb146e 0x18544d88a4b005a) (w 0x457c80150006 0x5c17440258cf2 0x9fc51b81cb0062 0x28e437840178f52))) (q (q (w 0x5c5268aaf0056 0x72c51b87a909b6 0x943fa87f30042 0xc30a80090cf2) (w 0x260008af9002a 0x17941c2820d0c69 0xd9c293800f19be 0x252403f88950562)) (q (w 0x5e3008271037e 0x5c4098037028d 0x400480150006 0x1ed40e18146804b) (w 0x9400283671292 0x400180090c2a 0x140748156800b 0x1600480030002))))))) (q (q (q (q (q (w 0x14fc0078485027d 0x19f2012c5270a6e 0x942e486970cca 0x166421f803912b6) (w 0xb4004860104e2 0xc0008015000a 0xae00887aa804b 0x27e4174824d0529)) (q (w 0x23bc6bc81e10c8a 0xbe1e080cf1192 0x2c445ca84ad001d 0xfb427c865705c2) (w 0x1e942cf80a914da 0xac01780110c02 0x26c45258019004a 0xc30a8001005a))) (q (q (w 0x1433c8009002a 0x28e40c28c9a8033 0x293413983c1019e 0xca40188cd8804b) (w 0x1433c80211792 0x15fc001861509ca 0x8600c80010012 0x3c33985370d2d)) (q (w 0x10fc01c895b0bc2 0x12ec4c0402b8c02 0x1fc401287d50b3e 0xa2c39380210056) (w 0x643de87f509ca 0x5430a8001000a 0x1600180090afe 0x180472984bd0e65)))) (q (q (q (w 0x54000828b003a 0x1a004c003000a 0xc0048533003e 0x162003c001000a) (w 0x6610c8601185a 0x2a8c00c80071019 0x24299801f0f6a 0x1400a82710006)) (q (w 0x13dc013872a800f 0x14cc0008003097a 0x1400a80010516 0x3c258811a8013) (w 0x1a7c132859707e6 0x2d9c00c86990ca2 0x9c40048601185a 0x14cc00a80070006))) (q (q (w 0x9c0094007800a 0x1400385330002 0x2a8a004c00509ee 0xa4009c5330032) (w 0x5413880550b32 0x240028003000e 0x17dc1b38278800b 0x2a003c89513c2)) (q (w 0x2e440b8800984e6 0xb044858bb70fa6 0xba439280fb0c7e 0x1fa41b7821d05de) (w 0x2c43f781cb0f72 0xdf40028001000e 0x143f387e3129e 0x18cc2e481b8800f))))) (q (q (q (q (w 0x1f4c613859f0fca 0x12d41b882710016 0x3c2368389071e 0x14e429b817114ee) (w 0x1c30087b90fd2 0xca449487250006 0x2e00280010fc6 0x235a00ac0171721)) (q (w 0x33641b386970cca 0x1fbc0058bc90652 0x143f18003002a 0x4da005c001000e) (w 0xd8c004401589f2 0x1f4c0b88b9114ee 0x1fbc3dc87e9002a 0x1c001860100fe))) (q (q (w 0x1400087e30016 0x1e00287e3129e 0x1c35484bd0e49 0x1e00180050002) (w 0x89c3f4800d0021 0x1c3d380010106 0x1f9c0018615000a 0x8c2044009800a)) (q (w 0x165c09d801b07ba 0x71407e8ddb0ebe 0x1f4c456882b0fca 0x1fbc32883670072) (w 0x22545b38699002a 0xc30080010fd2 0x1400387a70022 0x304425a87248017)))) (q (q (w 0x1d742f487d30c6a 0x2ca42938539001e 0x20c00586010562 0x243f186150002) (w 0x1400387a70006 0x2459480128003 0x1c3d380010006 0xa)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4143,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1036,Z1822,(R u127 Z2837 127)⟩,⟨(R u76 Z185 76),Z1194,(R u101 Z2000 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u107 (R u76 Z542 76) 107),(R u21 Z1456 21),(R (R Z2299 u46 46) u173 173),Z3756⟩,⟨Z817,Z1609,Z2606,Z4028⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1068 85),Z1868,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z298 u69 69),Z1219,Z2043,Z3319⟩,⟨(R u76 Z612 76),Z1507,(R Z2378 u106 106),Z3905⟩,⟨Z899,(R Z1654 u128 128),Z2680,Z4065⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1110 85),Z1905,(R u57 Z2926 57)⟩,⟨Z406,(R u57 (R u27 Z1248 27) 57),Z2059,Z3496⟩,⟨(R (R Z697 u46 46) u142 142),Z1529,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3949⟩,⟨(R Z932 u81 81),Z1726,(R u101 (R u85 Z2736 85) 101),Z4088⟩⟩,⟨⟨Z141,(R u85 Z1158 85),(R u37 Z1959 37),(R u121 Z2979 121)⟩,⟨Z477,Z1337,(R u107 Z2203 107),Z3632⟩,⟨(R u15 Z734 15),Z1548,(R u121 Z2516 121),Z3999⟩,⟨Z990,Z1772,Z2791,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1040,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u127 Z2841 127)⟩,⟨Z247,Z1198,Z2017,(R Z3207 u128 128)⟩,⟨(R u76 Z595 76),(R u85 Z1475 85),(R u101 Z2311 101),Z3817⟩,⟨(R u76 Z821 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4035⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1077 21),(R u37 Z1875 37),Z2891⟩,⟨(R (R Z347 u69 69) u79 79),Z1223,Z2047,Z3327⟩,⟨(R u76 Z616 76),Z1513,(R u15 Z2386 15),Z3910⟩,⟨Z906,(R Z1658 u128 128),Z2689,Z4070⟩⟩,⟨⟨(R u1 Z104 1),Z1129,(R u101 Z1932 101),(R u121 Z2931 121)⟩,⟨(R Z429 u137 137),(R u121 Z1280 121),(R u57 Z2070 57),Z3519⟩,⟨Z705,Z1536,Z2462,Z3954⟩,⟨(R u27 Z944 27),Z1732,Z2753,Z4094⟩⟩,⟨⟨(R Z162 u12 12),(R u85 Z1168 85),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨(R Z481 u12 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u107 Z2214 107),Z3642⟩,⟨(R u15 Z780 15),(R u27 Z1554 27),Z2560,Z4006⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u107 Z1796 107),Z2795,(R Z4118 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1048 21),Z1846,(R u127 Z2852 127)⟩,⟨Z287,Z1202,Z2025,(R u127 Z3257 127)⟩,⟨(R u76 Z600 76),(R u85 Z1488 85),Z2359,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),Z1633,(R Z2642 u123 123),(R Z4039 u106 106)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1083 21),(R u101 Z1891 101),(R Z2907 u128 128)⟩,⟨Z388,Z1228,Z2051,Z3359⟩,⟨Z651,Z1517,(R u107 Z2413 107),Z3914⟩,⟨Z922,(R u37 (R u1 Z1677 1) 37),(R Z2697 u124 124),Z4074⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1140 21),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),Z3525⟩,⟨Z719,Z1540,(R Z2482 u128 128),Z3959⟩,⟨Z959,Z1754,Z2767,Z4100⟩⟩,⟨⟨(R u76 Z176 76),Z1182,(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨(R u76 Z496 76),Z1431,(R (R u107 Z2221 107) u123 123),Z3661⟩,⟨(R u15 Z787 15),(R u15 Z1561 15),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4019⟩,⟨Z1016,Z1801,Z2802,Z4133⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1060 85),Z1864,Z2863⟩,⟨Z293,Z1214,Z2030,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨(R u76 Z606 76),Z1501,Z2371,Z3898⟩,⟨Z894,Z1640,Z2674,Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1106 85),(R u101 Z1896 101),(R Z2911 u128 128)⟩,⟨Z402,Z1235,Z2055,Z3488⟩,⟨(R (R Z668 u69 69) u79 79),Z1521,(R u127 (R u107 Z2425 107) 127),Z3944⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨Z465,Z1315,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3601⟩,⟨(R u15 Z725 15),Z1544,(R Z2486 u128 128),Z3989⟩,⟨Z981,(R Z1762 u106 106),Z2776,Z4107⟩⟩,⟨⟨(R u76 Z181 76),Z1190,(R u101 Z1996 101),Z3158⟩,⟨(R Z510 u106 106),(R (R Z1442 u91 91) u124 124),(R u107 (R u76 Z2258 76) 107),Z3670⟩,⟨Z797,(R u127 Z1588 127),Z2591,(R Z4023 u106 106)⟩,⟨Z1026,(R u107 Z1811 107),Z2812,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4144,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1037,Z1825,Z2838⟩,⟨Z186,Z1195,Z2009,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u107 (R u76 Z547 76) 107),(R u21 Z1461 21),(R u101 Z2304 101),Z3810⟩,⟨Z818,Z1614,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4029⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1073 85),Z1869,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z320 15),Z1220,Z2044,Z3321⟩,⟨(R u76 Z613 76),Z1510,(R Z2380 u106 106),Z3906⟩,⟨Z901,(R Z1655 u128 128),Z2683,Z4066⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1111 85),(R u37 Z1906 37),(R u57 Z2927 57)⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1251 27) 57),Z2060,Z3500⟩,⟨Z698,Z1530,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),(R Z3950 u106 106)⟩,⟨(R Z933 u81 81),Z1727,(R u101 (R u85 Z2742 85) 101),Z4090⟩⟩,⟨⟨Z151,(R u85 Z1159 85),(R u37 Z1960 37),(R u121 Z2981 121)⟩,⟨Z478,Z1338,(R u107 Z2205 107),Z3635⟩,⟨(R u15 Z743 15),Z1550,(R Z2537 u81 81),Z4001⟩,⟨Z992,Z1775,Z2792,(R Z4115 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4150,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2842⟩,⟨Z284,Z1199,Z2019,(R Z3208 u128 128)⟩,⟨(R u76 Z596 76),(R u85 Z1481 85),(R u101 Z2317 101),Z3820⟩,⟨(R u76 Z822 76),(R (R Z1630 u64 64) u160 160),Z2626,Z4036⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1078 21),(R u37 (R Z1888 u5 5) 37),Z2892⟩,⟨(R (R Z350 u69 69) u79 79),Z1225,Z2048,Z3328⟩,⟨(R u76 Z617 76),Z1514,(R u15 Z2391 15),Z3911⟩,⟨Z908,Z1659,Z2692,Z4071⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1130 21),(R u101 Z1933 101),(R u121 Z2932 121)⟩,⟨(R u65 Z434 65),Z1288,(R u57 Z2074 57),Z3521⟩,⟨Z709,Z1537,Z2463,Z3955⟩,⟨(R u27 Z945 27),Z1735,Z2764,Z4095⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1169 85),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨(R u76 Z486 76),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R u107 Z2217 107) u123 123),Z3644⟩,⟨(R u15 Z781 15),(R u15 Z1556 15),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4009⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1797,Z2796,(R Z4119 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4158,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1052 21),Z1849,Z2855⟩,⟨Z288,Z1205,Z2026,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨(R u76 Z601 76),(R u85 Z1493 85),Z2365,Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),Z1634,(R Z2644 u123 123),Z4041⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1085 21),(R u101 Z1892 101),Z2908⟩,⟨Z398,Z1230,Z2052,Z3412⟩,⟨Z654,Z1518,(R u127 (R u107 Z2414 107) 127),Z3916⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R Z2698 u124 124),Z4075⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1141 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨(R u65 Z446 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3545⟩,⟨Z720,Z1541,Z2483,Z3981⟩,⟨Z968,Z1757,Z2768,(R Z4103 u106 106)⟩⟩,⟨⟨(R u76 Z178 76),Z1187,(R u101 Z1987 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u76 Z497 76),(R u76 Z1432 76),(R (R u107 Z2222 107) u123 123),Z3663⟩,⟨Z791,(R u27 (R u15 Z1565 15) 27),Z2588,Z4020⟩,⟨Z1019,(R u107 Z1808 107),Z2803,Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1062 85),Z1865,Z2869⟩,⟨(R Z295 u69 69),Z1215,Z2031,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u76 Z607 76),Z1503,Z2375,Z3900⟩,⟨Z896,Z1643,Z2676,Z4045⟩⟩,⟨⟨Z87,(R u85 Z1107 85),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨Z403,(R u57 (R u27 Z1239 27) 57),Z2056,Z3489⟩,⟨(R (R Z670 u69 69) u79 79),Z1524,Z2435,Z3946⟩,⟨Z927,Z1712,(R u37 (R u21 Z2716 21) 37),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1154 u151 151),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨Z466,Z1331,(R u107 Z2197 107),Z3602⟩,⟨(R u15 Z727 15),Z1545,(R Z2487 u128 128),Z3990⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1763 u106 106),Z2777,Z4108⟩⟩,⟨⟨(R u76 Z182 76),Z1191,(R u101 Z1997 101),Z3167⟩,⟨Z512,Z1447,(R u76 Z2267 76),Z3689⟩,⟨(R u76 Z814 76),(R (R Z1600 u79 79) u91 91),Z2592,Z4025⟩,⟨Z1028,Z1814,Z2813,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4146,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1038,Z1831,Z2839⟩,⟨(R u76 Z187 76),Z1196,Z2011,(R Z3205 u128 128)⟩,⟨(R u76 Z592 76),(R u21 Z1462 21),(R u101 Z2307 101),Z3813⟩,⟨Z819,Z1620,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4030⟩⟩,⟨⟨(R u1 Z45 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1870,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z333,Z1221,Z2045,Z3322⟩,⟨(R u76 Z614 76),Z1511,(R Z2381 u106 106),(R Z3907 u106 106)⟩,⟨Z903,(R Z1656 u128 128),Z2685,Z4067⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1112 85),(R u37 Z1908 37),(R u57 Z2928 57)⟩,⟨(R u1 Z415 1),(R u121 Z1268 121),Z2061,Z3505⟩,⟨Z699,Z1532,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3952⟩,⟨Z936,Z1728,(R u101 (R u85 Z2745 85) 101),Z4092⟩⟩,⟨⟨Z157,(R u85 Z1166 85),(R u37 Z1961 37),Z3105⟩,⟨Z479,Z1339,(R u107 Z2207 107),Z3639⟩,⟨(R (R u15 Z747 15) u143 143),Z1551,Z2541,Z4003⟩,⟨Z995,(R Z1787 u43 43),Z2793,(R Z4116 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1045 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u127 Z2849 127)⟩,⟨Z285,Z1200,Z2020,Z3209⟩,⟨(R u76 Z597 76),(R u85 Z1482 85),Z2325,Z3823⟩,⟨(R Z827 u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1080 21),(R u101 Z1889 101),Z2895⟩,⟨(R (R Z352 u69 69) u79 79),Z1226,Z2049,Z3351⟩,⟨Z618,Z1515,(R u107 Z2409 107),Z3912⟩,⟨Z920,(R u37 (R u1 Z1666 1) 37),(R Z2694 u124 124),Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1131 21),(R u101 Z1934 101),(R u121 Z2933 121)⟩,⟨(R u65 Z437 65),Z1293,(R u121 (R u107 Z2102 107) 121),Z3522⟩,⟨Z710,Z1538,Z2472,Z3956⟩,⟨(R u27 Z954 27),Z1750,Z2765,Z4096⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1170 85),(R Z1983 u167 167),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u76 Z488 76),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R u107 Z2219 107) u123 123),Z3645⟩,⟨(R u15 Z785 15),(R u27 Z1558 27),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4013⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u107 Z1799 107),Z2797,(R Z4120 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1053 21),Z1851,Z2859⟩,⟨Z289,Z1206,Z2028,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R u76 Z602 76),Z1496,Z2369,Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),Z1635,(R Z2645 u123 123),Z4042⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1103 85),(R u101 Z1894 101),(R Z2909 u128 128)⟩,⟨Z400,Z1231,Z2053,Z3415⟩,⟨(R (R Z665 u69 69) u79 79),Z1519,(R u127 Z2416 127),Z3941⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R Z2699 u124 124),Z4077⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1142 21),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨Z455,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3547⟩,⟨Z722,Z1542,(R Z2484 u128 128),Z3983⟩,⟨Z969,(R Z1759 u106 106),Z2770,Z4105⟩⟩,⟨⟨Z179,Z1188,(R u101 Z1988 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u76 Z499 76),(R u76 Z1434 76),(R u107 Z2254 107),Z3665⟩,⟨Z792,(R u27 (R u15 Z1570 15) 27),Z2589,Z4021⟩,⟨Z1021,(R u107 Z1809 107),Z2804,Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1064 85),Z1866,Z2875⟩,⟨(R Z296 u69 69),Z1216,Z2034,Z3317⟩,⟨(R u76 Z609 76),Z1504,(R Z2376 u106 106),Z3901⟩,⟨Z897,Z1646,Z2677,Z4046⟩⟩,⟨⟨Z88,(R u85 Z1108 85),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨Z404,(R u57 Z1242 57),Z2057,Z3491⟩,⟨Z671,Z1525,Z2444,Z3947⟩,⟨Z929,Z1723,(R u37 (R u21 Z2719 21) 37),Z4085⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1156 85),Z1957,(R (R u121 Z2945 121) u123 123)⟩,⟨Z469,Z1335,(R u107 Z2200 107),Z3604⟩,⟨(R u15 Z730 15),Z1546,Z2488,Z3993⟩,⟨(R (R Z988 u81 81) u91 91),Z1765,Z2778,Z4109⟩⟩,⟨⟨Z183,Z1192,(R u101 Z1998 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u21 Z1449 21),Z2276,Z3690⟩,⟨(R u76 Z815 76),Z1606,Z2593,Z4026⟩,⟨Z1031,Z1818,(R Z2830 u63 63),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4148,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u127 Z2840 127)⟩,⟨Z190,Z1197,Z2016,(R Z3206 u128 128)⟩,⟨(R u76 Z594 76),(R Z1470 u157 157),(R u101 Z2310 101),Z3816⟩,⟨(R u76 Z820 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4032⟩⟩,⟨⟨(R u65 Z62 65),Z1076,(R u37 Z1873 37),Z2889⟩,⟨Z336,Z1222,Z2046,Z3325⟩,⟨(R u76 Z615 76),Z1512,Z2382,Z3909⟩,⟨Z904,(R Z1657 u128 128),Z2686,(R Z4068 u106 106)⟩⟩,⟨⟨(R u1 Z103 1),Z1128,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z420 1),(R u121 Z1271 121),Z2064,Z3517⟩,⟨Z700,Z1533,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3953⟩,⟨(R u27 Z941 27),Z1729,(R u101 (R u85 Z2746 85) 101),Z4093⟩⟩,⟨⟨Z160,(R u85 Z1167 85),(R u37 Z1969 37),(R u57 Z3111 57)⟩,⟨(R Z480 u12 12),Z1340,(R u107 Z2211 107),Z3641⟩,⟨Z777,Z1553,Z2548,Z4005⟩,⟨Z1001,(R Z1791 u43 43),Z2794,(R Z4117 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4154,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1046 21),Z1845,(R u127 Z2850 127)⟩,⟨Z286,Z1201,Z2022,(R Z3210 u128 128)⟩,⟨(R u76 Z598 76),(R u85 Z1487 85),Z2358,Z3824⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2641 u123 123),Z4038⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1081 21),(R u101 Z1890 101),(R Z2906 u128 128)⟩,⟨Z353,Z1227,Z2050,Z3352⟩,⟨Z650,Z1516,(R u127 Z2411 127),Z3913⟩,⟨Z921,(R u37 (R u1 Z1672 1) 37),(R Z2695 u124 124),Z4073⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1133 21),(R u101 Z1935 101),(R u121 Z2934 121)⟩,⟨(R u65 Z441 65),Z1305,(R u121 (R u107 Z2106 107) 121),Z3524⟩,⟨Z718,Z1539,Z2476,Z3957⟩,⟨(R u27 Z956 27),Z1751,Z2766,Z4099⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1171 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨Z491,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R u107 Z2220 107) u123 123),Z3651⟩,⟨(R u15 Z786 15),(R u27 (R u15 Z1559 15) 27),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4017⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u107 Z1800 107),Z2799,(R Z4122 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4163,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),Z1852,Z2862⟩,⟨Z291,Z1213,Z2029,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨(R u76 Z604 76),Z1500,Z2370,Z3896⟩,⟨Z883,Z1637,(R Z2646 u123 123),Z4043⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1104 85),(R u101 Z1895 101),(R Z2910 u128 128)⟩,⟨Z401,Z1232,Z2054,Z3420⟩,⟨(R (R Z666 u69 69) u79 79),Z1520,(R u127 (R u107 Z2420 107) 127),Z3943⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),Z2700,Z4080⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1143 21),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨Z459,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3598⟩,⟨Z723,Z1543,(R Z2485 u128 128),Z3987⟩,⟨Z972,(R Z1760 u106 106),Z2771,Z4106⟩⟩,⟨⟨Z180,Z1189,(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨Z502,(R u76 Z1437 76),(R u107 (R u76 Z2256 76) 107),Z3668⟩,⟨Z793,(R u127 Z1583 127),Z2590,Z4022⟩,⟨Z1022,Z1810,Z2806,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1066 85),Z1867,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z297 u69 69),Z1217,Z2042,Z3318⟩,⟨(R u76 Z611 76),Z1506,(R Z2377 u106 106),Z3903⟩,⟨Z898,Z1653,Z2679,Z4048⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1109 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨Z405,(R u57 Z1245 57),Z2058,Z3495⟩,⟨Z683,Z1527,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3948⟩,⟨(R Z930 u81 81),Z1724,(R u37 (R u21 Z2720 21) 37),Z4086⟩⟩,⟨⟨Z139,(R u85 Z1157 85),Z1958,(R u121 Z2977 121)⟩,⟨Z476,Z1336,(R u107 Z2201 107),Z3613⟩,⟨(R u15 Z731 15),Z1547,(R u57 Z2490 57),(R Z3995 u106 106)⟩,⟨Z989,Z1771,Z2790,Z4110⟩⟩,⟨⟨(R u76 Z184 76),Z1193,(R u101 Z1999 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u21 Z1452 21),(R u37 Z2287 37),Z3694⟩,⟨(R u76 Z816 76),Z1608,Z2594,Z4027⟩,⟨Z1033,Z1819,(R Z2832 u63 63),Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
