import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2079309 : Store4 := (node (node (node (node (node (lf 57349) (lf 128105521225897) (lf 114912724066449) (lf 3227973)) (node (lf 110511187370119) (lf 132503030800529) (lf 6376087639) (lf 15771861020)) (node (lf 1677910035) (lf 12819316910) (lf 1080992018976014504) (lf 15772336214)) (node (lf 2214830105) (lf 119310502125765) (lf 9224480056518695862450) (lf 2214830105))) (node (node (lf 2483101701) (lf 1925307) (lf 46734814781461) (lf 3211615)) (node (lf 113809185431687) (lf 32988905898004) (lf 15101321433) (lf 15771959336)) (node (lf 83573018345606) (lf 46734412161093) (lf 139104396091621) (lf 16913358972)) (node (lf 811043) (lf 1794255) (lf 8389607532) (lf 811043))) (node (node (lf 1543577607) (lf 8707709976289488437388) (lf 123709622509769) (lf 92368640737296)) (node (lf 3422740499) (lf 12416516248) (lf 9003074085041039229124) (lf 1597524)) (node (lf 7969714099905612644488) (lf 1026932878448541828) (lf 16040911023) (lf 7969714099905612644488)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 3162371) (lf 125905424130181))) (node (node (lf 1122313) (lf 1450033) (lf 123709890977949) (lf 10201235480)) (node (lf 29138736029701) (lf 8389107765) (lf 9076870068535266164902) (lf 123158724870216)) (node (lf 103914654638229) (lf 118210990497927) (lf 811091) (lf 103914654638229)) (node (lf 1384489) (lf 62128917192783) (lf 3309861) (lf 1384489)))) (node (node (node (lf 286727) (lf 8560118009301034123428) (lf 132505178546321) (lf 3211591)) (node (lf 92919001325701) (lf 434227) (lf 15101321435) (lf 15301640227)) (node (lf 204823) (lf 393248) (lf 2056427) (lf 126458870415456)) (node (lf 2214797329) (lf 8560262142083443769540) (lf 2023655) (lf 2214797329))) (node (node (lf 4630814725) (lf 4094042157) (lf 5704810516) (lf 3244397)) (node (lf 44533509398541) (lf 9002857885867424759972) (lf 15101272225) (lf 13087703092)) (node (lf 18143619768329) (lf 55530236715013) (lf 8855504637150434525356) (lf 18143619768329)) (node (lf 29139809902597) (lf 1679437) (lf 16980549821) (lf 29139809902597))) (node (node (lf 4764917767) (lf 3154436111) (lf 123159866687688) (lf 9664364560)) (node (lf 14161207443) (lf 549472143847866394) (lf 9003074083391570215076) (lf 15033983072)) (node (lf 7969822190145161560200) (lf 43435608825863) (lf 62129856946225) (lf 7969822190145161560200)) (node (lf 1368103) (lf 7449747535) (lf 3252619) (lf 1368103))) (node (node (lf 40134925950983) (lf 7583703087) (lf 139103322218653) (lf 126454038577176)) (node (lf 46732801187861) (lf 68723570810925) (lf 128108608659625) (lf 131954818023496)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 2023669) (lf 8117414157133615939732)) (node (lf 26391030841380) (lf 62128917192777) (lf 3162411) (lf 26391030841380)))) (node (node (node (lf 1597573) (lf 8560118009301034107016) (lf 1728595) (lf 3195211)) (node (lf 110512261177481) (lf 12550840499) (lf 14967070935) (lf 11274838056)) (node (lf 5838675991) (lf 581699) (lf 62129722662957) (lf 126459138850916)) (node (lf 88521223381137) (lf 8560262142083443769480) (lf 8389615707) (lf 88521223381137))) (node (node (lf 11074084997) (lf 7315365933) (lf 47834259308566) (lf 3211631)) (node (lf 6493974569610265067656) (lf 9002857885867424645268) (lf 15504023779) (lf 123157382692916)) (node (lf 17593863929864) (lf 97926090784102505085681668) (lf 62129856897071) (lf 17593863929864)) (node (lf 55528894275589) (lf 14027432133) (lf 1958111) (lf 55528894275589))) (node (node (lf 13355786375) (lf 12819243183) (lf 6376087635) (lf 15771762704)) (node (lf 1220629) (lf 1548349) (lf 60480052543558) (lf 1925187)) (node (lf 119859250954395) (lf 56630687948871) (lf 62129789829168) (lf 119859250954395)) (node (lf 6912598055) (lf 14027448519) (lf 3178761) (lf 6912598055))) (node (node (lf 22541666230281) (lf 3288670225) (lf 1135028616763637916) (lf 92369446043676)) (node (lf 99516071190675) (lf 103916399665309) (lf 132506789388489) (lf 15301640276)) (node (lf 1318945) (lf 44535120453701) (lf 2007219) (lf 1318945)) (node (lf 97318121824421) (lf 101553310987325458780586000) (lf 3309867) (lf 97318121824421)))) (node (node (node (lf 106662426886276) (lf 1532077) (lf 14698602707) (lf 3178833)) (node (lf 86321394720901) (lf 33538661720085) (lf 6510329936) (lf 117659019165736)) (node (lf 712727) (lf 1630403) (lf 68726792429613) (lf 15772467302)) (node (lf 123156108116112) (lf 1679555) (lf 16980598971) (lf 123156108116112))) (node (node (lf 13221666949) (lf 15906218149) (lf 9076798002144061571222) (lf 3187075)) (node (lf 7674638256168252833928) (lf 311318) (lf 59380406698052) (lf 131953475846196)) (node (lf 119309428007063) (lf 125907571875973) (lf 16175194343) (lf 119309428007063)) (node (lf 99517413531813) (lf 13758931085) (lf 2072801) (lf 99517413531813))) (node (node (lf 11208417415) (lf 11745419407) (lf 14967070875) (lf 92369177608216)) (node (lf 46731190509587) (lf 68723570860085) (lf 60480052314150) (lf 16912449603)) (node (lf 144131132739452940) (lf 98531217821735768159698950) (lf 8892402629997261095088) (lf 144131132739452940)) (node (lf 127005338443943) (lf 8781650092566125265038) (lf 3326229) (lf 127005338443943))) (node (node (lf 79791760533807327459983364) (lf 91882494582086001678942224) (lf 6510338139) (lf 117658213859356)) (node (lf 99516071190661) (lf 139100905971869) (lf 1080992019110461640) (lf 16912449620)) (node (lf 6509830169) (lf 40136872591368) (lf 2056403) (lf 6509830169)) (node (lf 101716705222821) (lf 114912858284177) (lf 3277117) (lf 101716705222821))))) (node (node (node (node (lf 155653) (lf 128104984289417) (lf 123709085556881) (lf 3293509)) (node (lf 84122371432581) (lf 1080961229026328744) (lf 6376054863) (lf 131951865233436)) (node (lf 1677910035) (lf 4094042145) (lf 1941739) (lf 131955757547606)) (node (lf 53328528777241) (lf 119311039013063) (lf 16980549861) (lf 53328528777241))) (node (node (lf 4630585349) (lf 128655344124076) (lf 5704925252) (lf 3318163)) (node (lf 113811198713999) (lf 103916265447603) (lf 15101305041) (lf 131952670539816)) (node (lf 117657878806662) (lf 55530505183301) (lf 132507057823949) (lf 138554572243056)) (node (lf 1351717) (lf 1925327) (lf 68727664902204) (lf 1351717))) (node (node (lf 2617319431) (lf 1433647) (lf 123709622509721) (lf 98965710602256)) (node (lf 10134659219) (lf 1531963) (lf 9003074085041039229092) (lf 14362001475)) (node (lf 7969822190145161576596) (lf 1630279) (lf 8855513644349823500462) (lf 7969822190145161576596)) (node (lf 125906229436549) (lf 1695823) (lf 3187075) (lf 125906229436549))) (node (node (lf 13745036271623) (lf 3288719401) (lf 139103053766813) (lf 117657945423896)) (node (lf 46730922074117) (lf 4094009373) (lf 9076870067985174806694) (lf 125357748158536)) (node (lf 121506840682645) (lf 127007083520135) (lf 811059) (lf 121506840682645)) (node (lf 26940786663461) (lf 53331750395977) (lf 3326245) (lf 26940786663461)))) (node (node (node (lf 9518817198302440767492) (lf 8560081976655523119240) (lf 8855446076609906966728) (lf 3227975)) (node (lf 110511187370117) (lf 3959857203) (lf 123710025162959) (lf 15435874339)) (node (lf 5838675991) (lf 4026925088) (lf 1941613) (lf 15772418144)) (node (lf 53328528744465) (lf 7969930299079227113608) (lf 2023639) (lf 53328528744465))) (node (node (lf 2508919334607006007301) (lf 7315267629) (lf 1761367) (lf 3309933)) (node (lf 44532435656713) (lf 9002857885867424759956) (lf 8302034753247350751392) (lf 109963242962996)) (node (lf 17593863946260) (lf 55531042086981) (lf 9298240007368015970476) (lf 17593863946260)) (node (lf 55528894308389) (lf 5436448837) (lf 16980484317) (lf 55528894308389))) (node (node (lf 4765048839) (lf 7449468967) (lf 123159866687640) (lf 117657408552976)) (node (lf 12013756563) (lf 12819341499) (lf 9003074085041038983332) (lf 15301640259)) (node (lf 102814874558611) (lf 56630687899719) (lf 62129856716849) (lf 102814874558611)) (node (lf 3154452519) (lf 6375989319) (lf 3293443) (lf 3154452519))) (node (node (lf 22541666164741) (lf 3288703017) (lf 139103053652125) (lf 15771828248)) (node (lf 46732801122309) (lf 68723570810909) (lf 132506789404873) (lf 138551887888456)) (node (lf 8117414155484147122316) (lf 7896134315035445444742) (lf 2056437) (lf 8117414155484147122316)) (node (lf 22542538801160) (lf 53331750363153) (lf 3195179) (lf 22542538801160)))) (node (node (node (lf 1204359) (lf 483373) (lf 5839167571) (lf 3244363)) (node (lf 110512261243017) (lf 12148170899) (lf 14967038159) (lf 13087604776)) (node (lf 188435) (lf 680003) (lf 68727060930637) (lf 15772450916)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 8389615675) (lf 123705863938201))) (node (node (lf 13221568645) (lf 15906250925) (lf 119311441748167) (lf 3285391)) (node (lf 7674566190327676371080) (lf 409638) (lf 1876069) (lf 125356405981236)) (node (lf 88520954929301) (lf 97926681079912863791333380) (lf 62129856700463) (lf 88520954929301)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 1958079) (lf 88253503491431971867082756))) (node (node (lf 10134610055) (lf 11879702671) (lf 8255168603) (lf 131951059927056)) (node (lf 15944596496403) (lf 4094124085) (lf 60480052543526) (lf 1925315)) (node (lf 119859250946194) (lf 56630687883271) (lf 62129789599792) (lf 119859250946194)) (node (lf 6912532487) (lf 16040730831) (lf 3211529) (lf 6912532487))) (node (node (lf 40134926016521) (lf 7583703081) (lf 1135030266232406172) (lf 98966515908636)) (node (lf 99516339626131) (lf 139100906021045) (lf 132506789388457) (lf 15435874388)) (node (lf 2214830105) (lf 40136939708425) (lf 2023635) (lf 2214830105)) (node (lf 128104447402149) (lf 101553901283135817486237712) (lf 3326251) (lf 128104447402149)))) (node (node (node (lf 1089541) (lf 1925293) (lf 14430134419) (lf 3211601)) (node (lf 95118293082253) (lf 32988906012708) (lf 6510329888) (lf 123156577386536)) (node (lf 5838659591) (lf 1728707) (lf 13429734148748914294828) (lf 131956831289446)) (node (lf 303139) (lf 1794253) (lf 2056411) (lf 303139))) (node (node (lf 13221798021) (lf 12684992653) (lf 9076770979996205891734) (lf 3219847)) (node (lf 1543675923) (lf 101716973658265) (lf 59380406698020) (lf 138550545711156)) (node (lf 119307817394325) (lf 125907840311429) (lf 132507192058063) (lf 119307817394325)) (node (lf 125905692598437) (lf 15906611405) (lf 1974497) (lf 125905692598437))) (node (node (lf 13355901063) (lf 16040452263) (lf 14698569883) (lf 98966247473176)) (node (lf 46732801122323) (lf 68723570860061) (lf 9076870068535266394310) (lf 16913031292)) (node (lf 270233571774644236) (lf 118211393167559) (lf 1007715) (lf 270233571774644236)) (node (lf 127004935774343) (lf 1712209) (lf 3178789) (lf 127004935774343))) (node (node (lf 79791760605864921497911300) (lf 97318524493969) (lf 53332690001999) (lf 123155772080156)) (node (lf 99516339626117) (lf 851282596235411612) (lf 1080992019110461608) (lf 123159664394326)) (node (lf 270353) (lf 43985364631560) (lf 1859795) (lf 270353)) (node (lf 128104984289445) (lf 123709085573265) (lf 3350935) (lf 128104984289445))))) (node (node (node (node (lf 286725) (lf 128105521160329) (lf 132506252353737) (lf 3342661)) (node (lf 92918464454789) (lf 1080961229026328720) (lf 12913153249393756520526) (lf 138548935098396)) (node (lf 47830433718291) (lf 491568) (lf 1958123) (lf 138552827412566)) (node (lf 2214830097) (lf 128107668906183) (lf 16980549813) (lf 2214830097))) (node (node (lf 2483200005) (lf 1417261) (lf 5704925204) (lf 3178861)) (node (lf 113261375774854) (lf 101716973740197) (lf 15101304993) (lf 138549740404776)) (node (lf 1253401) (lf 55531042054213) (lf 139104127590605) (lf 1253401)) (node (lf 29140078370853) (lf 1794243) (lf 8389607484) (lf 29140078370853))) (node (node (lf 4764803079) (lf 3288719399) (lf 119311441666201) (lf 13087408144)) (node (lf 10403111059) (lf 4094124083) (lf 8707908163813707907236) (lf 14362894422)) (node (lf 7969822186296669536392) (lf 47834058006599) (lf 1974385) (lf 7969822186296669536392)) (node (lf 810742502202318980) (lf 5436465223) (lf 3195139) (lf 810742502202318980))) (node (node (lf 22541666164743) (lf 62125695688745) (lf 139103322218701) (lf 123155503644696)) (node (lf 46732801155093) (lf 8389107757) (lf 132506789404901) (lf 126457259802696)) (node (lf 6936696433977169445004) (lf 127008023109831) (lf 679987) (lf 6936696433977169445004)) (node (lf 26940786663433) (lf 62128917192781) (lf 3211559) (lf 26940786663433)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 8855378520966094717072) (lf 3342663)) (node (lf 92919001391241) (lf 483379) (lf 15101321431) (lf 16107044899)) (node (lf 1677910023) (lf 1597507) (lf 68727060930661) (lf 131956428636256)) (node (lf 6509830169) (lf 8560226109437932765320) (lf 16577781975) (lf 6509830169))) (node (node (lf 9463472261) (lf 4094009381) (lf 51682885648454) (lf 3342701)) (node (lf 44533509398537) (lf 9002839869819446395028) (lf 1859683) (lf 12080283700)) (node (lf 13745371906056) (lf 46734412128261) (lf 1957999) (lf 13745371906056)) (node (lf 55528088969221) (lf 7315529805) (lf 16980484285) (lf 55528088969221))) (node (node (lf 10134560903) (lf 495422350444249102) (lf 123159866572952) (lf 123154966773776)) (node (lf 14161240211) (lf 12685107355) (lf 1892455) (lf 15302418532)) (node (lf 120407060603027) (lf 47833655336967) (lf 62129722499121) (lf 120407060603027)) (node (lf 2751782919) (lf 7449731143) (lf 3326211) (lf 2751782919))) (node (node (lf 40133852209157) (lf 3288702993) (lf 1135030266232520908) (lf 131951596797976)) (node (lf 83417800140907063963435012) (lf 68723570745373) (lf 132506789404841) (lf 14362001492)) (node (lf 8117414157133615890572) (lf 8486430125394151096454) (lf 2007267) (lf 8117414157133615890572)) (node (lf 26391030841352) (lf 62127843385361) (lf 3244331) (lf 26391030841352)))) (node (node (node (lf 1597575) (lf 1342104577880981538) (lf 6107603027) (lf 3293515)) (node (lf 7379454313395251101828) (lf 12550824083) (lf 1843297) (lf 109962437656616)) (node (lf 5838659603) (lf 811075) (lf 68727060930605) (lf 131956697071716)) (node (lf 123705863938193) (lf 1486237360290627650) (lf 8255135803) (lf 123705863938193))) (node (node (lf 11074117765) (lf 12684992677) (lf 9076798002144061571270) (lf 3342703)) (node (lf 7674638247921714299016) (lf 409622) (lf 55531981545509) (lf 126455917625396)) (node (lf 101715094462613) (lf 125907840344261) (lf 1648379043718479918) (lf 101715094462613)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 1126035162746568894) (lf 88255274378863047984037892))) (node (node (lf 11208351879) (lf 16040468655) (lf 6376087579) (lf 138548129792016)) (node (lf 29138736029715) (lf 4094124061) (lf 495452590436827174) (lf 16107044931)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 62129655382064) (lf 1286173)) (node (lf 88859811084653856798556166) (lf 13893165199) (lf 3293453) (lf 88859811084653856798556166))) (node (node (lf 40134926082057) (lf 62125695639569) (lf 1826911) (lf 109961632350236)) (node (lf 86321931657349) (lf 103915996946589) (lf 128108474212521) (lf 1925204)) (node (lf 270365) (lf 44535120437257) (lf 2023603) (lf 270365)) (node (lf 101716705222823) (lf 123709085573321) (lf 3178801) (lf 101716705222823)))) (node (node (node (lf 872488965) (lf 1532079) (lf 14698569875) (lf 3293521)) (node (lf 112710479126669) (lf 32988906012692) (lf 53332622835744) (lf 125355600674856)) (node (lf 118207768879251) (lf 1859779) (lf 13429788193594314162220) (lf 138553901154406)) (node (lf 319523) (lf 1925325) (lf 2056379) (lf 319523))) (node (node (lf 7231862348606289805445) (lf 15906349229) (lf 9076798002144061472918) (lf 83572547584016)) (node (lf 3422724115) (lf 12416614568) (lf 55531914428452) (lf 13423370312)) (node (lf 119309428007061) (lf 1026932878649893058) (lf 132507192058031) (lf 119309428007061)) (node (lf 99517145063557) (lf 14832738445) (lf 16980517089) (lf 99517145063557))) (node (node (lf 13356032135) (lf 12819226767) (lf 9224371956933029675162) (lf 13087473688)) (node (lf 15944596496389) (lf 4094074925) (lf 9076870068535266394278) (lf 13422461000)) (node (lf 103914654638235) (lf 127007486189767) (lf 1007699) (lf 103914654638235)) (node (lf 95668787273862) (lf 53331750412361) (lf 3195173) (lf 95668787273862))) (node (node (lf 84122371432583) (lf 132503030849705) (lf 6510338135) (lf 125354795368476)) (node (lf 702645114753925252) (lf 1135011022429913260) (lf 1049465172316979368) (lf 125358687682646)) (node (lf 6509830161) (lf 43985364615176) (lf 1859763) (lf 6509830161)) (node (lf 128105521160357) (lf 123709085556937) (lf 3178821) (lf 128105521160357))))) (node (node (node (node (lf 155655) (lf 6789194545579406164104) (lf 123709085524113) (lf 3162439)) (node (lf 110510650499205) (lf 1466419) (lf 123710025195735) (lf 13422362659)) (node (lf 1677910023) (lf 491552) (lf 1925347) (lf 125359358771296)) (node (lf 6509830173) (lf 128106595147913) (lf 16443547829) (lf 6509830173))) (node (node (lf 4630683653) (lf 3288703013) (lf 46734747664404) (lf 3195245)) (node (lf 1187857) (lf 6936804533563976614036) (lf 15101272273) (lf 12080144436)) (node (lf 18143619768341) (lf 46734143692805) (lf 139104127590573) (lf 18143619768341)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 8389492796) (lf 55528357437477))) (node (node (lf 2617434119) (lf 7449485359) (lf 123709622395033) (lf 109960827043856)) (node (lf 12013723795) (lf 8254890043) (lf 9003056068993060733092) (lf 15033172035)) (node (lf 7969822190145161576584) (lf 56630151028807) (lf 62129856946257) (lf 7969822190145161576584)) (node (lf 1026915284316102788) (lf 6376005711) (lf 3227907) (lf 1026915284316102788))) (node (node (lf 40133852209159) (lf 3288719377) (lf 123709890863261) (lf 125354526933016)) (node (lf 46731190509573) (lf 8389107741) (lf 128108608659657) (lf 15772221512)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 67076786634802) (lf 8117288054694580748428)) (node (lf 26940786647049) (lf 53331750395921) (lf 3309863) (lf 26940786647049)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 8855446076609906966672) (lf 3162443)) (node (lf 110511187435657) (lf 417811) (lf 15101321423) (lf 98967321215016)) (node (lf 47830433718279) (lf 565315) (lf 62129722662989) (lf 138553498501216)) (node (lf 6509830161) (lf 8560262138234951729288) (lf 2056315) (lf 6509830161))) (node (node (lf 10000343173) (lf 7315234853) (lf 51682885648406) (lf 3162479)) (node (lf 114909770817679) (lf 9002857884217955877012) (lf 6913040483) (lf 117659824472116)) (node (lf 17593863946248) (lf 55531042021381) (lf 62129856897103) (lf 17593863946248)) (node (lf 55528894341157) (lf 7315497029) (lf 9335178535360133824700) (lf 55528894341157))) (node (node (lf 11208302727) (lf 11879702695) (lf 1794139) (lf 126453501706256)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 61029808136231) (lf 15436636262)) (node (lf 102265051635858) (lf 56629748359175) (lf 62129789829200) (lf 102265051635858)) (node (lf 6912548903) (lf 7449862223) (lf 3350935) (lf 6912548903))) (node (node (lf 40134925950981) (lf 7583703085) (lf 1135030266232520860) (lf 138548666662936)) (node (lf 86321931657363) (lf 95509714816837451367415836) (lf 128108608430249) (lf 15033172052)) (node (lf 2214813719) (lf 1646665) (lf 2007251) (lf 2214813719)) (node (lf 26391030824968) (lf 62128917192721) (lf 3260715) (lf 26391030824968)))) (node (node (node (lf 1597587) (lf 1433773) (lf 5704933395) (lf 3342667)) (node (lf 9887797121270329483268) (lf 1482805) (lf 53332689952801) (lf 11274977320)) (node (lf 188423) (lf 1614019) (lf 68726792429645) (lf 138553766936676)) (node (lf 123705863905425) (lf 1695949) (lf 2072827) (lf 123705863905425))) (node (node (lf 13221601413) (lf 11611185293) (lf 8191327264458147414166) (lf 3252619)) (node (lf 7674638256168252850312) (lf 3355754518) (lf 59930162274341) (lf 15772057652)) (node (lf 119307280507029) (lf 112713432342661) (lf 1648378493358686254) (lf 119307280507029)) (node (lf 88255274414894044026257412) (lf 15906480325) (lf 2072817) (lf 88255274414894044026257412))) (node (node (lf 13355835527) (lf 12819226791) (lf 14832853147) (lf 85772107743256)) (node (lf 46730922074131) (lf 8389107771) (lf 56631426072614) (lf 16107724912)) (node (lf 2213753419977885646860) (lf 98531217785703672605851654) (lf 16175145137) (lf 2213753419977885646860)) (node (lf 96218610196615) (lf 16040714383) (lf 3178773) (lf 96218610196615))) (node (node (lf 79790579942186610048679940) (lf 7583703057) (lf 53332690034775) (lf 10469670940)) (node (lf 99516339658901) (lf 139100905971885) (lf 132506789159081) (lf 16107044948)) (node (lf 270361) (lf 43985364631620) (lf 2056419) (lf 270361)) (node (lf 128104984289447) (lf 132505178595529) (lf 3244337) (lf 128104984289447)))) (node (node (node (lf 1409359877) (lf 1925295) (lf 981902380672499858) (lf 3342673)) (node (lf 112710479093893) (lf 29140413874196) (lf 6510215200) (lf 126455112319016)) (node (lf 118207768879239) (lf 1613893) (lf 13429788191944442740780) (lf 16108052592)) (node (lf 417827) (lf 1695939) (lf 2072701) (lf 417827))) (node (node (lf 1105927) (lf 15906218125) (lf 9076798001593970114710) (lf 85771570872336)) (node (lf 5570207763) (lf 12416614552) (lf 59380406452260) (lf 688195)) (node (lf 6789122479188201341064) (lf 918844288368394372) (lf 16040911055) (lf 6789122479188201341064)) (node (lf 125906229469349) (lf 15906480269) (lf 16913400032) (lf 125906229469349))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 139103322218715) (lf 109961363914776)) (node (lf 46731190542357) (lf 4094074909) (lf 9076843046387410583718) (lf 117661166649416)) (node (lf 103914386186381) (lf 127008023060679) (lf 1007667) (lf 103914386186381)) (node (lf 126455515504774) (lf 62127843434569) (lf 3227941) (lf 126455515504774))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 6510338127) (lf 126454307012636)) (node (lf 1237015) (lf 1135011022429847708) (lf 1080992019110232232) (lf 126458199326806)) (node (lf 794657) (lf 114912455614661) (lf 1728691) (lf 794657)) (node (lf 128104447385737) (lf 132505178579145) (lf 3195205) (lf 128104447385737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac2392c175060d 0x6f4153c2a70ae2 0x104c21742b181f6 0x16842ae84228e4f) (w 0x1cae277838c8e53 0xa24396c0e50539 0x162c24984348e5f 0x1cce072812a8e63)) (q (w 0x1316262856d0995 0x54a265c1110255 0x1cd60b3816d059a 0xad239bc565085d) (w 0x1cee08c87398512 0x10e239ec4130849 0x15cc21e473f8b16 0x122c1ad8437886e))) (q (q (w 0x1d0625784d0887b 0x1d0e37084450df5 0x1d0c22184470dbd 0x17e1b0805e8e87) (w 0x13023a2c5610979 0xd7c26f474789ea 0x1d2e1af843a8e93 0x6e40df87130445)) (q (w 0x1d3e1b084368e9b 0x9241594751891a 0x1d4e144829e8493 0xe542f886230c29) (w 0xa4c1554755842a 0x1d661b080188eaf 0x17ce10a85cf0be5 0x1d6e34c82bb0d5d)))) (q (q (q (w 0x1d7633b80f70d59 0x1d7e1c783b10721 0x1d623b0c413084d 0x121c3a747598632) (w 0x1d8e2b284268e9f 0x11722f8c5f10429 0x169a0a6c41d029a 0x23c0a0441d8a1a)) (q (w 0x1d9e07a81488ecb 0x17b43b4c6370b8d 0x8e4295476b8016 0x88a3b6c4c1098e) (w 0x184a179c2f305ee 0xbde1ca800b0ed2 0x13023b4c6370c25 0x1494261476f8a4a))) (q (q (w 0xa542cc85808ee3 0x1dce14482b28b33 0x33a2e6c5cf0b99 0x166c2c045cf8526) (w 0x1dde2b084b88eeb 0xc7c26047798846 0x1d5a3bec4230ef7 0x6ac0f4475781e6)) (q (w 0x1e060d584bc8eff 0xc223c1c3e9093d 0xc94211478584e6 0x1e2606f86728f0f) (w 0x16823c5c3db093d 0x171c005478d8a16 0x159421245c78b92 0x1d41bc45c9853e))))) (q (q (q (q (w 0x1aac19286b28f1f 0x1e4e17085a48f23 0x1d4a3cac3af0b41 0x1dac10a479781ca) (w 0x1e662af829c8ed7 0x1e6e3c982e101ca 0xb843cc479d8d1e 0xfa41bb47938f26)) (q (w 0x17b62f682148f33 0x16823cfc5630565 0x12e23d0c4250aba 0x184c1ca47a38ab6) (w 0xbd417882228c27 0x1e962ae85a485eb 0xc941bb47a78846 0x1eae13f82228f53))) (q (q (w 0xa7a3bfc2730efd 0x3943c447ad81ca 0x1ebe04c816c8f13 0x2a3d8c5270985) (w 0x10c22e0c5c30b82 0x11d424d45c38222 0x1ed6086812e8f67 0x4c23dbc5650861)) (q (w 0x6ac0f547b981c2 0xa742af85a48f77 0x1efe23a873e8f7b 0x2c405b809d0815) (w 0x20c059440b8322 0x1f0e04680b68f83 0x10923e2c06106f5 0x14342d047c781a2)))) (q (q (q (w 0x1f0604c87c08f93 0x52217ec2cd05f9 0xa043e147cb8126 0x1f361e884aa8f87) (w 0x2923e7c50b0985 0x1d40f647d184b2 0x1f562b084d08fa7 0x10d23ebc5410445)) (q (w 0x121c21a47d98916 0x18ec2ff47db8832 0xa9a3eec61b0bff 0x22c3b347df8346) (w 0x14b41a184e28ecf 0x1f8e07b82a68fc3 0x10d23f2c31f0715 0x3443ef47e7891a))) (q (q (w 0x95c02c81dc8fd3 0x1fb61a584308fd7 0x13fa3f7c05109bd 0x15f415447f189c6) (w 0x15f415647f38ada 0x173400547f58ada 0x1fde2c484dc8b9b 0xdf23fcc48d086d)) (q (w 0xfb42aa47fb80e6 0x1ffe25784d28ffb 0x1cfa400c3630721 0xb443ef4803891a) (w 0x9cc13886528fbf 0x201e25784d6900b 0x3f6009800d01f9 0x19fa404c4b109b5)))))) (q (q (q (q (q (w 0x19d2405c71d05ce 0x1da4300480d85ce 0x1c5a3b4c333072a 0x48a407c6eb064a) (w 0x1543e848118526 0x150e282854280ab 0xdaa1b6c31906d9 0xc5c19e436b8632)) (q (w 0x107e18d841e867b 0xcfa1a0c3170681 0x110421e433f862e 0x14a62818528887b) (w 0x752295c5030a55 0xc3c19941d5833a 0xd5618883548667 0xd5a1acc31106b1))) (q (q (w 0x66c0d943578622 0xcc618783308367 0x6da0dac19b0369 0x11043a841b78336) (w 0x1dc62c187708ea3 0x1f023d8c5830f61 0x46415c47c18322 0x172e2e5800a8fa3)) (q (w 0x852005c5c50015 0x17ac10a45c58bd2 0x8562f782148bd3 0xe522f5c60f0729) (w 0x18541ca45ef8c22 0xe5630b83948c1f 0x18ba303c6390c0d 0x18e42e246118c72)))) (q (q (q (w 0x17ae31c85ea8b8b 0x189a2eec63b0bb9 0x18ec00546158c76 0x17a631d85e88017) (w 0x177a2f7c63b0bdd 0x18dc30045df8c6e 0x182e31b860a8c03 0x175210ac6330429)) (q (w 0x188c30145d58c46 0x185e311861c8c07 0x183a2e5c6230b95 0x17ec2f1460f8c46) (w 0x17662fd85d88bc7 0x622fdc6d30031 0xc6c00c439f873e 0xc5e18b80188637))) (q (q (w 0x62186c30d0031 0xc7400c43198632 0xe661cc8018863b 0x621d2c3a50031) (w 0x1b3400c461d8d26 0x189e35e80188c47 0x62317c6c10031 0x1b5c00c46338db6)) (q (w 0x18e636280188c6f 0x6231dc6cf0031 0x1b2400c465d8cba 0x1aa635480188d27) (w 0xe9a00cc6450031 0x441d34017802e 0x5600a83a68023 0xe9e16f82e10d09))))) (q (q (q (q (w 0xa72322c1190569 0x14343fe46bd8512 0xebc3aa46c184ee 0x1b1625d84bd0456) (w 0x19ca364c2770611 0x1c92366c2e105ce 0x6ac14d46cf85ce 0x1b5e14382b48da7)) (q (w 0x2c236dc18d0f05 0x1682058c25104ba 0xbda128c4bb0ab6 0x10a212ec417082a) (w 0xfa41be481381be 0x205e1f2849e902b 0x158415381a30979 0x2066214842301a2))) (q (q (w 0x7a240dc7630539 0x6343c2481d8392 0x208608185c6903f 0x208e1f083e50729) (w 0x126a412c1cf0ffd 0xa343b5482788f2 0x20ae01f831c9053 0x20b6189830f0845)) (q (w 0x147e307862b0a3d 0x38c06b810d0b99 0x4aa417c131025e 0x1732418c10301ae) (w 0x20c4417806b00ca 0x20ce14782b4905f 0x40409548358206 0x20de2b282b48203)))) (q (q (q (w 0x85617782150bf1 0xcc2177c109025d 0x17e625c84bb035a 0x1cc241cc2e30615) (w 0x34c2e5483b86b6 0x20fe1f0849e907b 0x2e2420c0990171 0xaa421c099010e)) (q (w 0x6b403580e3065e 0x19603287b48057 0x66c0d084bb0d11 0x211e4138822908b) (w 0x212608481e7025d 0x2082423c847093d 0x42415a4821821a 0x213628684b89097))) (q (q (w 0x1272427c50d04a1 0x214e411885188fe 0x21562d085911045 0x169242bc28d0acd) (w 0xb6e16d88598b26 0x170242dc58b0b69 0x4bc0f5819d008e 0x1c407180d7096e)) (q (w 0x10541f984250846 0x189431585eb0c2e 0x126c1d683c70a3a 0xaca42ec82d093e) (w 0x17aa42fc4250aca 0x21861f98619104e 0x218e413810705ed 0x187a177c07105dd))))))) (q (q (q (q (q (q (w 0xb041534865905e 0x17ac312851c90cf 0x21ae11583ad10d3 0x2174436c4150f0d) (w 0xf1c416822b10d6 0xfca42ec49f0936 0xf1c195827110ca 0x20b4422849f0936)) (q (w 0x5e442e8779064a 0x17ac30c485d903e 0x21be36a886587e6 0x17fc2f783150bf1) (w 0x147218ac3f30c36 0x11e418a45f98456 0xfcc30d86150bf2 0x12fa18ac36f078e))) (q (q (w 0xc541d583ad1092 0xcc42e68604862b 0xc52302c30f004e 0xc5624f849b05de) (w 0x185609781e5056d 0x5e442e881f0629 0xc44187878e862b 0x8ac23c88688f1f)) (q (w 0xca417b48498f1e 0xb4443381a3097e 0xbde0928107060e 0x21c6282825b05e5) (w 0x2124422847905ed 0x4c409780d10176 0x1b7403a83e30f1e 0xc541e3881f03c2)))) (q (q (q (w 0x5e424f849b10ba 0xc562b184d685ef 0x7aa424c2450571 0x169a42ec19d0336) (w 0x146628c88738452 0x21d628b832b0ef1 0x1d5243bc2d710b1 0x20b424f83c7104e)) (q (w 0x13ac2ac487990ee 0x14d426a868b0a72 0x1864303861106aa 0x142c03a83f30d0e) (w 0x684346884510ba 0x98c43c819d0012 0xf1c1ed851904c2 0x218a004c875093e))) (q (q (w 0x4bc42e802b01ae 0x2403880a90262 0x127c1e3882d10ea 0xeac3d185a08013) (w 0x11e43aa402b8a2e 0x17c430b83f30f1e 0x21dc24f802b078e 0xcc43ee83f28153)) (q (w 0x68442e84bd00ea 0x98c05480050336 0x127c01583c70a32 0x5e400482ef02f2) (w 0x126a002c2f7103e 0x16002800982f2 0x1ffa054c04909ad 0x4c20cdc247048a))))) (q (q (q (q (w 0x12ea035c06b01c6 0xcac12e41a1895e 0xbbe41684250852 0xbde1e583cf09a1) (w 0x12e2054c0470151 0x17cc31644d5895e 0xd7c26d45198bf2 0x181e29c84eb0bf3)) (q (w 0xe32308c4af0151 0xb4418346878812 0x1a3603a837a8d17 0xc5a3c7c7a30b45) (w 0x1d409847dd8076 0x211616b8306903f 0x1bc242ec02503d5 0x146c2d04863800a))) (q (q (w 0x21ce115887290f3 0xe542b283ab0845 0x20bc08488270c2a 0x1a2424d849f078e) (w 0x1443181790d96 0x16d429c85be800b 0x162c29c84e08c2b 0x1600283088d13)) (q (w 0x1b2e1d583ad0ef1 0x12417c58f0b69 0x634184400582f2 0x21ee00b831890c7) (w 0xeb61d583ad0e51 0x21f6307862b0a35 0x16923b5c2e50ed5 0x9ac2f8487f8b22)))) (q (q (q (w 0x5431c488184c6 0x220e38080170022 0x136a442c0a50169 0xd7c29c843f0af6) (w 0x15dc2da488789d6 0x1a2444384db0fd6 0x1a261af858d0a72 0xde2443c4150845)) (q (w 0x13ac34448898652 0x222e14682b48d13 0x12bc41283cd09ad 0xf1c24d488d839e) (w 0x224600a87dc911f 0x1552449c8870c1d 0xf9c24f48958a1a 0x3fc1a1843e912f))) (q (q (w 0x206416887a69133 0x227628687789137 0x21ee1ad836110f5 0x1c7c00b80150c6d) (w 0x2286411849e913f 0x1682451c3370725 0xb9418548a58b22 0x22a61af8436914f)) (q (w 0x22ae3af8341071d 0x137c26d825b03b9 0xe440198388915b 0x22c61a08388915f) (w 0xe2a459c0ff0571 0x22d604383370802 0x5b245bc41b0635 0xf2c24e48b9813a)))))) (q (q (q (q (q (w 0x178c0d948bb86ee 0x22ee1ee88ba917b 0xc2245fc2670611 0x66c18448499092) (w 0xc8c28b84b88337 0x230641686be8a2f 0xd5217bc2f70939 0x180c31548c38096)) (q (w 0x127a462c51b0666 0x744159488f911e 0x23260e982b6918f 0x17c42f685cb1042) (w 0xf241e284d09197 0xdda17bc2f7119b 0x14e42ac48cf8686 0x9b418548d189da))) (q (q (w 0x2356173867691a7 0x6ca46bc4910869 0x162c30348d9845e 0x236e08482b88c0f) (w 0x237619780e30851 0x11ba46fc2e10b45 0x126a237c4730736 0x20430e4473830e)) (q (w 0x22c07c814891c3 0x226e192889a91c7 0x1fba472c32506f1 0xfa424e47ef809e) (w 0x23a6041814891cf 0xc6a475c3ef0aa9 0xfbc24f48ed8102 0x23c6041861c91df)))) (q (q (q (w 0x23ce297834709a1 0x127c41385e31045 0x1c9a47ac32f0366 0x46439348f788fa) (w 0x50c026814891f3 0x23f63fa84c691f7 0x23fe2e085fd0665 0x1872480c3e90931)) (q (w 0x1272481c0ef01ea 0x12c4261490588fa 0xf742ec8394920f 0x3d4041813e9213) (w 0x2436257884c9217 0x243e0d985df0c25 0x154a488c78b0719 0xc94214491384ee))) (q (q (w 0x245e23b849a922b 0x246617288730615 0xad441a81d11051 0x114421248298572) (w 0x6740cf82b288a3 0x67e0c6812a833b 0x162429f835d09b5 0xaec0df82a686bb)) (q (w 0x215e16388569237 0x1cd23e6c48b0f99 0xfd4255491d813e 0x16342fc491f8916) (w 0xc4c18884309243 0x24960f884dc9247 0x3a4493c2df0539 0x512495c2891253))))) (q (q (q (q (w 0x16343a5492d8126 0x22c645788b08e97 0x3d40b6802d0281 0x24be144884a805b) (w 0xc22498c17f0935 0x16c21c493384e2 0xd9c21b405b886a 0x24d60bf830886cf)) (q (w 0xad249bc0590875 0x5ec36449398abe 0x5ce0b9812a9277 0xff4255493d81be) (w 0xff419a838a927f 0x250e0bb83069283 0x3443b0494585a2 0x251e08f87508ec3))) (q (q (w 0x3c4149841b019d 0x1d3c00a4949823a 0x47c1b3474f887a 0xd844a0874e86cf) (w 0x14aa3a7c081023e 0x12c42634941847e 0x12242cd845c9297 0x253e2cb85ae929b)) (q (w 0x13824a8c08b0715 0x16a4a9c58d06be 0x9cc2a949558832 0x2566170829a92af) (w 0x13123a5c41b0e95 0x61c183495b8346 0x257e1b6843492bb 0xc1a4b0c17f060d)))) (q (q (q (w 0x124421c496382e2 0x7240f649658832 0x25a620c843892cf 0xe4a4b5c18f0d91) (w 0x2040a3496d880a 0x16bc285855492df 0x25ce049839292e3 0xab24bac41b1005)) (q (w 0x25de2c381bf01e2 0xc1a11bc2370389 0x5c317497985c2 0x25ee37a80150022) (w 0x10dc21c8369116d 0xa4415448b78b1a 0x104c218497d837e 0x26062c484da92ff))) (q (q (w 0x14e4270c58909c1 0x71601d81c49307 0x261606d80eb0b99 0x261e1fa83fd0029) (w 0x227a39bc7370569 0x235a44fc71f0022 0x127246bc58b0832 0x10ba0bec3eb02fa)) (q (w 0x169a4c4c4130216 0xf5c2a1498b845e 0x262c14d498d84be 0x12c218498b85d2) (w 0x12f24c7c11b056e 0x11d42174991864a 0x15fc15649938b6a 0x17e625885f8932b)))))))) (q (q (q (q (q (q (q (w 0x127a4cbc3b7067d 0x3fc21f499987d6 0x76c1b184de9337 0xefc11f8528933b) (w 0x1f2e22387ca933f 0x12724d0c0930281 0x63418549a387b6 0x269e1a1838e934b)) (q (w 0x1f123a5c11d0e95 0x3443a947c58686 0x26ae01d833e9353 0x25024d6c4751261) (w 0x11143a54941877e 0x247e220891e8e97 0x25da4bec58712f9 0x153443549778576))) (q (q (w 0x21ae0bd88be8a9b 0x229a3a7c4450e9d 0x162430a48bf84de 0x25de14989768c2b) (w 0x1e024d7c1ab0ea5 0x37441e4781895e 0x5c448483d833a 0x26c64cf816c9123)) (q (w 0xa7a4d9c1cf0ee5 0x67447f41b18362 0x84412787aa853f 0x1eae0df897d041a) (w 0x134a47fc2c50565 0x26d6123879f8f3e 0x18124dbc5610849 0x674098812f0176)))) (q (q (q (w 0x26e628784b88c0b 0x10fa191c5610646 0x108a4ddc58b0832 0x1e5421149bd853e) (w 0x1694013876a8f2b 0x1dae0ce84250846 0x6742e085d701d9 0x23a607c88e88baf)) (q (w 0x26fe08e80f10285 0x162427185050fad 0x12e4117851c8faf 0x175a28ec561097a) (w 0x46e08881150236 0x1094214832704b9 0x16ba4e0c19d0a26 0x123421f49c388d2))) (q (q (w 0x154a4e3c58b138b 0x16924e4c2450496 0x62446949cb85ca 0x134028843691a7) (w 0x16341af87da939b 0x42c240842e939f 0x27463068356885f 0x2c071832d084d)) (q (w 0x12c1ab86090bde 0x12042e182b9106a 0x67408584130e4e 0x1cb6145872c865b) (w 0x274e20183fb0021 0x42c4eac177025d 0x1b160ce86c493af 0x2a2e0c19d0b81))))) (q (q (q (q (w 0x67412e400b833a 0x17360ce85cc84bb 0x172a2e3c19d0b8d 0x6742f845cb833a) (w 0x17ce0ce85f28be3 0x17122f6c19d0bd9 0x6742f445c5833a 0xbbe0ce82ee8bd3)) (q (w 0x22023aac19d0ea9 0x67410a4881833a 0x14660ce8518842b 0x232a410c19d1041) (w 0x67441448cb833a 0x6760ce89849053 0x179e2e585e703a9 0x17c22fcc4e70bf1))) (q (q (w 0x9b43aa49858b96 0x72410349d990ca 0x27762e085d093b7 0x172c2f049df80f6) (w 0xfa42a949e1836a 0x4400a869293c7 0xe524f2c70b002e 0xfa43b449e78b9a)) (q (w 0xadc2b184d293d3 0x1434264866693d7 0x15c62be85710a16 0x8fe11f823d02d9) (w 0x27b608f89cd0281 0xa6c14e802513c1 0x85c10e82fa93c3 0x17b408385c693df)))) (q (q (q (w 0x1d96222876493e3 0x184a4f9c0bb0bad 0x1ef24fac47b08ee 0xecc25549f781d2) (w 0xc844f343bb8776 0x13044d584c293f3 0x26ae2838503073a 0xdaa4fdc1c909c5)) (q (w 0x143425f49fd80a2 0x280627284dc93ff 0x141c28281fb1249 0x137402e84da924b) (w 0x281628385051407 0x281e068873d0de9 0xaca504c1cf03d9 0x30c0a44a0b839e))) (q (q (w 0x73c46d40c3828e 0x283e28a8754941b 0xcfa508c7270de9 0x1435b4a138072) (w 0x27462e689d0942b 0x132250bc97f0de9 0xe742c382a71426 0x1542509c5070a06)) (q (w 0x1c8438f8a198a1a 0x281650281dc9437 0x287615b85650b85 0x71626181c50981) (w 0x1bd2502ca0509b9 0x3fc50b4a1f8826 0x13ac2778282942f 0x10b2510c21f0436)))))) (q (q (q (q (q (w 0x3bc18c4a23943e 0x28960c8814101ea 0x141c28285891409 0xf1c4f34a05843e) (w 0x28a62098786944f 0x86c14185571409 0x9841844a05843e 0x28b63858a2b82fe)) (q (w 0x87c389874d0985 0x28be28385030442 0x1a0407d80f30bf5 0xc1416882e7054e) (w 0x28b413085b90e42 0x28140f881f503b6 0x44441b85c283e3 0x14140f887f683eb))) (q (q (w 0x15a44e141f18a0e 0x724390868109ba 0x1dcc16882e105be 0x140c2828509060a) (w 0x7c435b82610a0e 0x1d8438041f1945a 0x12ac3358443027e 0x1ea41bc83db0252)) (q (w 0x3fc23486f5064a 0xb7c15a87210d02 0x4a60b8828905c2 0x19ac1b481f50e01) (w 0xac407980f70632 0x16e439047618686 0x1d8434082e70fef 0xd0c09486b7054e)))) (q (q (q (w 0x141c282892509c6 0x8040fb8203145a 0x1c4c1848a210dce 0x7c418282d109d2) (w 0x1a02094c261140a 0xb8416f87211386 0x15a42ba82a90d6e 0xc14168812903f6)) (q (w 0x140c28481f10402 0x4a65168a0504c2 0x7c61a184751445 0x1d861b487010252) (w 0x98424689350e15 0xe8c3b0836b0252 0x88410d87d68ec3 0x7dc4c048378a0e))) (q (q (w 0x28142838505106e 0xd7c0f8870083ef 0x4a60fb87610252 0xb4415d8a070555) (w 0x270c1408a1a83e3 0x1c2c3288681099e 0x6340c481810572 0x7c433581f50222)) (q (w 0x28bc184830505a2 0x1c6413085030a12 0x162c38085750252 0x1cec35b41f18ad2) (w 0x162c38081f103eb 0x7de24684aa83e3 0x1414284848d0b69 0x1d860bf870b099f))))) (q (q (q (q (w 0x142418081191325 0x20de110821f0a0a 0x19ac492c1770611 0x1c0450f88369327) (w 0x8c425d483783e2 0xc043b04a05845a 0x9841848221043e 0xc120f8c83703e2)) (q (w 0xb742f9476184c2 0x3dc17f483785a6 0x88410d82a9055a 0x286e047839085ff) (w 0x287e1aa85cd0c19 0x286a510c2e50ea9 0x16ec5164a1b888a 0x87c10d81f10506))) (q (q (w 0x1e64ee807883e3 0x6cc4eec5df0bd9 0x186c45285ee9447 0x15541d588cd07e2) (w 0x12bc13086d10972 0x1c4c28681290e32 0x1c84053836f09ea 0xe761ce833e8c37)) (q (w 0xe42218811027d 0xbfc1ce800d11d2 0x161c26485b9032e 0x284a17fc5070a06) (w 0xbfe17f866b128a 0x1d821ceca17027d 0x13e417f86b705c2 0x80c0fd82010c36)))) (q (q (q (w 0x1c7c14282830e42 0x87c10d85570b72 0x28ac38581f10252 0x73c18a82b28253) (w 0x7ee0b8830883e3 0x24da101c07503dd 0x17cc31a428580ba 0x1c041a586e685ff)) (q (w 0xa6a18ac443088e 0x14c43aa45578346 0x2046072881a8c37 0x109249bc2d10609) (w 0x15c1b64a138822 0x28ae0728914942f 0x236625e88d90971 0x1562516c28d0565))) (q (q (w 0x4a428185050f16 0x28be335818d0e3e 0x28c6335879b0de9 0x237448c890f0979) (w 0x6343688325110e 0x12bc17b86f50a2e 0x1c7c0f084f30e26 0x18b443c490f831a)) (q (w 0x98c3aa85f30b22 0x1b4448c88770612 0x12cc24f83e307ba 0x28c448786a109fa) (w 0x6341b784cd145e 0x1e2c46844fd8cd6 0x21e60c681290a06 0x26041ed83430d19))))))) (q (q (q (q (q (q (w 0x141c28185050ab2 0xa2c4f8468d8252 0xc2c122829b04d6 0xb843dc87bb0356) (w 0x4c409780bb0da2 0x275c00247bb80ea 0x1c4c3dd88d18d6e 0x1a8403a868d09ca)) (q (w 0x63427e871910f2 0x189227ec66b0e3e 0x16ec385468d8b8a 0x13f638f84fd0f77) (w 0x1c2c43cc18d093d 0x13dc2ac83db080a 0x1b9c09485030a0a 0x1e6c3028780921f))) (q (q (w 0x23440c6812f0c22 0xb8450a46058e26 0x164424d85a508ee 0xbdc302807110ca) (w 0x13c438984af0056 0x141443c83db0ab2 0x1c7c09486d10a06 0x2412015c18d0dce)) (q (w 0x181c2ac870107b6 0x634015871909d6 0x4a428385030a0a 0x1c7c48786a10dce) (w 0x6b419784bc8057 0x13f401587ba80e3 0x1c7a015c66b0e3e 0xae01587210b6e)))) (q (q (q (w 0x12aa27ec3e3093d 0x7342e34605880e 0x9cc18247818bda 0x23460bb866a8f77) (w 0x1c62267c58b099d 0x9cc4c94905839e 0x1732487c6a10056 0x2842082c105021e)) (q (w 0x2132087c66b0222 0x13224c9c4af064a 0x1d36389874d0b0e 0xb944f8c26f0609) (w 0x87c18084ce9423 0x285638584cf8442 0x19ac004810f0e02 0x1fde3fb870a821f))) (q (q (w 0x35c07180450b8d 0x44426585c3025e 0x43c368841313ea 0xc042da4a2f8cd6) (w 0x1414284858b1463 0x43c23a8221043e 0x63440b8a2f0e02 0x1fde3fb802b0cd6)) (q (w 0x44402280431439 0x1fde3fb86f4943b 0x1d32517c04b0b99 0x2294443850d063e) (w 0x141c2818221043e 0x140e01587f7121e 0x171c30989390f29 0x170c09783cb143a))))) (q (q (q (q (w 0x1b4406b80e30222 0x1adc2818413021e 0x2344265866b0fee 0x1792087c66b0e02) (w 0x43c37a44cb8bd2 0xb842ab8206821f 0x4bc0e48061057e 0x23441448111056e)) (q (w 0x4a4380810f052e 0x28543fb890f0cd6 0x4a626581d4821f 0x167c0eac5450b7d) (w 0xac3fb810f092a 0x43e13989368057 0x1e52265c61112fd 0x16ec38f45038826))) (q (q (w 0x1840f682730aaf 0x26aa2f2c6a10392 0x13fc4c987130b0e 0x1c7c37a86e70e32) (w 0x19ac2c48a308cd7 0x141428485bb0942 0xac2238221043e 0x155a250c5b90e42)) (q (w 0x17ec4bb87130d82 0x1fc04680890ca2 0x72415c45578056 0xd0c18a87190fae) (w 0x155c09f839d01fe 0x281c25484a10576 0x111c37385b90e42 0xac28382210436)))) (q (q (q (w 0x1f5c1c384dc862b 0x19441388a090e32 0x884282821b011e 0xe1e030802b0a0e) (w 0x16ec33589fd0fad 0x141c1d182210436 0x1c6210dc5e50856 0x19442c482711412)) (q (w 0x179410d808f070e 0x86e350802b00c2 0xe1e0c986cf0d01 0x281c015821b0282) (w 0xaa10dc5b90e42 0x138c4824387870e 0x14242da87eb0572 0x3fc35085070a0a))) (q (q (w 0xe8e0e782b8873b 0xd0c1ce85890e32 0x1a84393897f08ea 0xc5410d86f501fe) (w 0x155c373421b8e16 0x86c15d81490f96 0x16e43908a07070e 0x7d4385802b062a)) (q (w 0x7d60bd83068057 0x1c2c01584cf0e01 0x86e2ad84d28057 0x1cda18ac187093d) (w 0x23da1c3c47d0232 0xe7601586f50232 0x128618281e30ee5 0xc143b981e30535)))))) (q (q (q (q (q (w 0x111449644a98512 0x5fc24d802a899f 0xc9c214402b8056 0x155e07f87388a0f) (w 0x17963c383250e89 0x24ca2fdc2e712b9 0x142442d4651831e 0x11d41ce87010a0a)) (q (w 0x88410f83010056 0x87e22289a08057 0x154a110c0eb0b8d 0x1b221cec3cf078e) (w 0xa40f745058312 0x17341a984308a13 0xcac211466b820a 0xd4e1a984ca8d03))) (q (q (w 0xe3c1c684050895 0x10be21783948897 0x18341ca886d06ad 0x28a44e843578b9a) (w 0x132e06b80e30796 0x10ba196c34d0659 0x170c1e5866b0d02 0x38c08887270826)) (q (w 0x132a217c73d01ae 0xf2c39e842f065a 0x44439384130b86 0x164c2d1432d9182) (w 0x132e1d5849e885f 0x19403a8a0d13a1 0x112a2d1c17713ae 0x38c2d1444b89e2)))) (q (q (q (w 0xf2c491873d01ae 0x2624209810b0862 0x8c1b9829e8b47 0x1a8c13b85548d03) (w 0xeac1d7844b00f6 0x2c34086950ba6 0x275c030804506e6 0x1a44092842b063e)) (q (w 0x35c071832d0d3a 0x42c21883430e7a 0x104c21185a30826 0x112e2dc86b0865b) (w 0x19942d1c5b90cdd 0x13ac20283888d43 0x1b4604086328d6f 0x279a217c2d7085d))) (q (q (w 0x21721a2c327068a 0x940f746e7803e 0x13ac4c146f5803e 0xf141e6854e8e03) (w 0x101427883888e17 0x12c44c04713888e 0xb2238cc4e50a72 0x9ac41c416f82de)) (q (w 0x926124824c8593 0x6a607581a90ea5 0xd12126c55f0b41 0x15521a2c321069a) (w 0xd411b434d875e 0xe5211bc4c9006b 0x28021a6c823069a 0x1c7e2c484b10a72))))) (q (q (q (q (w 0x20ca390c4e50981 0x1c7c35c4115822a 0x2742393c6b30d6a 0x73c2118027068a) (w 0x23043e88115039a 0x1cf420981190862 0x15523a2c4810906 0x1d1447c474d84e6)) (q (w 0x1c8625887208e8b 0xbd2111c02b0445 0xac3b642f58056 0xbce01582f28edb) (w 0x52008c02b0021 0xac00b40158056 0x1fde015887a802f 0x261a3a7c02b0e9d))) (q (q (w 0xac3d548338056 0x20e601589d28f57 0x6da015c02b1121 0x44354485d845e) (w 0x9443ef85a690f7 0x8fc29442518a1a 0x5b42db85af077e 0x1f7e00b8632877f)) (q (w 0xff41fa88330022 0x165c2c283be9067 0x5431d43bf85f2 0x1962448c011002e) (w 0x263a196c745065a 0xf1c1bb48d18512 0x23440ce48f78796 0x127c40b89e8920b)))) (q (q (q (w 0x161c47e490f861e 0x5c00a887a91fb 0x2784113834c90f7 0xa24468829b033a) (w 0x67606d87450826 0x248e00880170c39 0x171a482c4131209 0x35c410812f143a)) (q (w 0x27d41ca89050cb6 0x11dc23d83ab092e 0x454076492d804e 0x24e604c803c926f) (w 0x10c24bfc2e10b4d 0x4bc4c3c5cd008a 0x104c0c680d7020a 0x6fc27a88fc820b))) (q (q (w 0xa6a47ec7170dd6 0xc0c0ce49898abe 0xe520cec905069a 0x20b443c81050756) (w 0x1cf42098423004e 0x42c4c389d6820b 0x19ba085c41301ae 0x42c08a80ed0d9e)) (q (w 0x42e46083950bb2 0xa5c21180270906 0x27421a6c73d0826 0x108c50e83731052) (w 0x261e20984311396 0xe3427b85050e45 0x1bac2e8883300f6 0x18450e83730b82))))))))) (q (q (q (q (q (q (q (q (w 0xd0c088831f025e 0x14442aa45058b86 0x187c1f8882904de 0x1c74391866b06a6) (w 0x2441c6872b09ee 0x12cc3c3880f1066 0x170c1a18111063e 0x35c28281890caa)) (q (w 0x108c39e80270e1e 0xd321a9c4130e8a 0x176449b434d8902 0xae22ecc3950d9e) (w 0x10c408a85d70096 0x176443f82e70236 0x28bc21845d98906 0xe5408c87d1022a))) (q (q (w 0x187e2418481022b 0x104c21180271182 0x157c322466b8e7a 0x34447e85038a06) (w 0x108c190832b063e 0x140c35248fd8826 0x1cf43a2866b11fa 0x146c1b885528cd7)) (q (w 0x18a412589d106ae 0x12c2e3876b1052 0x261c09783030572 0x114c452887f1396) (w 0x4942ec4115822a 0xa5c460834d06af 0x1cf42098423004e 0xabc2be84c6869b)))) (q (q (q (w 0xd36281834c8bb3 0x13d441980910719 0x1dae274894a8c53 0x18a4375834b0e3a) (w 0x1c5c32a81bf0b0e 0x113c28283530312 0xc7c14b88c10216 0x11f43878423004e)) (q (w 0xf2c1a1873d01ae 0x1a9415d866f0b86 0x104c1a6866b0e8a 0x15f44a282ae8217) (w 0x6fc2c384f5098e 0xcac19087170dd6 0x1a9415d866f0216 0x108c18f866b069a))) (q (q (w 0x1d14209873d01a2 0x4400a87de8217 0xa6c25b89e08697 0xa244bf82e11316) (w 0x108c21280db11a2 0x44408a434d8826 0x196c24180d70b86 0x104c2128423004e)) (q (w 0x1d141a6835710ee 0x109421180271182 0x446281810b0826 0xc1208ac4471341) (w 0xd3614d89e1044e 0xd4e16982dd0be1 0x42c088873b0d75 0x44617386708217))))) (q (q (q (q (w 0x1ac21abc1930f95 0x1692241c66501ca 0x9c30f45039312 0x104c21284230656) (w 0x11dc08245059182 0x1b5c157410588f6 0x61c32b811b05f2 0x42c2c28297121e)) (q (w 0x141433381bf1182 0x109401380d1065a 0x11dc23d84130846 0x13cc29084c48237) (w 0x19b408d86a08a43 0x6fc211831f0a42 0x167c19685050cce 0x176208dc4130216))) (q (q (w 0x1b840df82f909ea 0x16e42c287070cf6 0xc7c21280d1068a 0x120408584130846) (w 0x37c08288c10b86 0x46c209842501ae 0x12f208dc32d0a0a 0x16e434d432d895e)) (q (w 0x1322290c745068b 0x6fc48d87f50b5a 0x1c1a2e1c2bb0b0a 0x34429085c30b72) (w 0x14142128423063e 0x46c085841308fa 0x6742db866c8237 0x196c48283950656)))) (q (q (q (w 0x11dc4968105093e 0x109421188c108f6 0x39435c41058826 0x3a432d419d8cda) (w 0x187a074c7890cae 0x16e424144778656 0x104c08d8425020a 0x269c21841058216)) (q (w 0x1aca085c0ff0272 0x230439d841308ee 0x46c2128423004e 0x1c4c35541398826) (w 0x10c419086b90686 0x190c08c861f0d92 0xc7c4608171032e 0x104c2128423004e))) (q (q (w 0x11f43588139020a 0x42c3e544318236 0x42e04984f5022a 0x42c35583210c3d) (w 0x1d1434786b10862 0x9c18f80d11182 0x104c08d84250846 0x1cec09c847d020a)) (q (w 0x42e23e86b0820b 0x35c2e68063025d 0x3d4349411581c6 0x111c302411b81de) (w 0x104e32086950273 0x12ea082c10511f1 0x91415944318346 0x11f62dd872288ef)))))) (q (q (q (q (q (w 0x6bc14d44838b72 0xfb448941af85ba 0x64c0cb863e8a0b 0x170e00a89228a43) (w 0x27e22ecc2690611 0x38c2e6461f864e 0x8b40da462981ae 0xd5e07b83568cd7)) (q (w 0xf2389c31f0719 0x137239ec4c51282 0x63c4cc453d8a7a 0x1f2e17c87e28e8b) (w 0x25f43f987b10445 0x834108824f05e6 0x1e8e3d187c88f63 0x1f7e044807f0c65))) (q (q (w 0x1f8e07b82f5054d 0x265a3d8c1bf0f61 0xe626384c30072 0x1fd629881d109a5) (w 0x5a414c513141d 0x1aa2419c46108ce 0x277a468c7670186 0xf242a848fd8086)) (q (w 0xf6c46743c98aaa 0x2416033812c919f 0x77a487c0291035 0x12d421341df849e) (w 0x1a36346851a9227 0x1cca491c18b11dd 0x74c4c2492d82ee 0x17762ee85d2926f)))) (q (q (q (w 0x23aa4a2c3db06ed 0x151c3a048eb84ee 0x187e187861e9297 0x1daa4bec05909bd) (w 0x189a3b5c3390382 0x261e00b8011002a 0x19ae3cb866b0e5d 0x130a3b7c3350edd)) (q (w 0x241a0e2c1c5046a 0x172c1a9490789ca 0xb2e16582fa9313 0xbee07f8191027d) (w 0x186a4c7c26906a5 0x2741e0461b8a5e 0x149419a846b0802 0x6960d2829a932f))) (q (q (w 0x107a3d7c0f50f5d 0x7b2066c0cd08b6 0x11044e7406980d2 0x116e24889ba883f) (w 0xd5a2fcc58d0bf1 0x65c09c43578576 0x976189825c8273 0x175a189c22b0a31)) (q (w 0xc3c14f45199182 0x1e64608078853f 0x1a022ebc8c113e5 0xc3c3b443118622) (w 0x1a06084892c861f 0x26f23b4c1d11369 0xbe43ab492d84ba 0x11418849998b0a))))) (q (q (q (q (w 0xbae17589f68623 0x424d0c325084d 0x14da4d3c3fd07ea 0x9844ed42ff85fe) (w 0x61c0c686568a6f 0x26d60c4812e9357 0x5024ddc1cf0e35 0x37c33849bd8106)) (q (w 0x9a42f949cf8cb2 0xec419f49d184de 0x16ac3be437f86fe 0x4418e45ab8b06) (w 0x27823bec015002e 0x221a4e9c21305a6 0x263c18449d78666 0xb8c2f8498f860e))) (q (q (w 0xc0c4b849db85aa 0x89c185497185a2 0xc1a4f3c2dd0542 0x53400b49e9831a) (w 0x9cc13b864093e7 0xec41e9801493eb 0x1b4e14486d293ef 0x27e614481cf056d)) (q (w 0x27f610b82190601 0xca60d683290979 0x1fb2500c0b50c81 0x1fb608c86450aca) (w 0xc22503c9db060d 0x1ffa506ca0704c6 0x1e20f1c1a103c6 0x740ab40798086)))) (q (q (q (w 0x13fa0abc0dd0262 0x68c26484c50962 0x15540f7831f0a16 0xdbc13a80730ff6) (w 0x10041fc85c284eb 0xc1c2ec89da8ff7 0x98418547ff8c1e 0x283e02185c693b7)) (q (w 0x28563078353060d 0xc1a50ec8170ffd 0x13d43d84a2985be 0xecc1d884c08f63) (w 0x28c60cb84aa945f 0xfde1fb83ff0021 0x274a302c1950c09 0x15f445649d38516))) (q (q (w 0x1741b54a338aea 0x8521b5c4db09ba 0x13bc4ce4a35940a 0x16ba2b9c57b0ae6) (w 0x16b40e2499d876e 0x28de192889c838b 0x10d251cc45708d9 0x202251dc48d0882)) (q (w 0x15bc21a453b8a76 0x28f645783169013 0x237a3c0c1cb0f01 0xebc28d4a3f8a16) (w 0x136c02e81dc9483 0x4143574a4389ba 0x4143174a458d5a 0x292619284d4948f))))))) (q (q (q (q (q (q (w 0x224418b87f70d6d 0x5400b8011113e 0x4144bd48918882 0x15ec271489f9106) (w 0x10d24bdc58d086a 0x541b64a4b8af6 0xc6c3f34a4d87a2 0x162c21a47e78632)) (q (w 0x15a62b48808949f 0x2602404c58b1475 0x4aa51dc53f06ca 0x17b2528c12f003e) (w 0xbba529c91910ee 0x237409581310082 0x131c019820a85df 0x23c3554a558382))) (q (q (w 0x17438f4a578c86 0xba40d24a598e32 0x104011825c834b 0x4ac0988429084a) (w 0x10c02284d694b7 0x1846308812f14bb 0x99e133826910c9 0x28863d388771441)) (q (w 0x4bc14680431309 0x212415a82b914a2 0x15fc21a4a5f906a 0xc6c21a45758aea) (w 0xfb413a4a618632 0x157c51f84c484eb 0xb84150829d0346 0x298e08286ee947f)))) (q (q (q (w 0x2996249849110f5 0x11141c482851479 0xa161af858d0e96 0xd543048a2d0bd1) (w 0x68411581e8947b 0xa342f44a67834e 0x14d40548631056e 0x287a2f4c105147a)) (q (w 0xae415980450182 0x3060e787691412 0x12aa50fc2e10609 0xd1c1bb4a3d8806) (w 0x14942644a69919a 0x29b6249843694d7 0x26c249fc467127d 0x11ac2db85af0a4a))) (q (q (w 0x17de2fb82789363 0x87e0a1821f0579 0x1092110c0db0441 0xf441b64a6f882e) (w 0x29c63d2842487a3 0x29ce19085130e51 0x134e26988c309a1 0x1e3a461c0df14e1)) (q (w 0x19723c7c50d064a 0xc64527844302ee 0x2792527c48d0636 0xe7c1d28a4f02fe) (w 0xb5c3194a4f8732 0x9bc13485ed0b72 0x19c2e38309060e 0x4ac06b80e3025e))))) (q (q (q (q (w 0x189c31784430cba 0x271c4048a6101fe 0xc6c18c830d091a 0x1d5253ac58b149e) (w 0x205c413847f1116 0x239c23a843f01fe 0x162c18d8319061a 0x293c184826904de)) (q (w 0xe641cf8a7513ca 0x11d44d1488b874a 0x297a4d1c4350716 0x111432e8109061a) (w 0x222c4c380911346 0x162c18d8319062e 0x1874137896b0032 0x2794527830904e6))) (q (q (w 0xe941cc839f14ea 0x211e2f988469117 0x261e06b80e30b95 0x268e309860b09a5) (w 0x220a527c4430241 0xe641d2888b148e 0x121c02d488b873e 0x29d6200838c948f)) (q (w 0x15b42bb83b51339 0xa7407581b48aef 0xa2e169828b0536 0x267607880f90c71) (w 0x29de041807d0c71 0x29e603f80890c71 0xc0d985dd00f5 0xd9429d4003800e)))) (q (q (q (w 0x14ee13981e8800f 0x22b250fc273143d 0xd943ec497d92fa 0xaec26747d98b1a) (w 0x8c4115830a899f 0x29ee03387b48463 0x1e0253ec45702a5 0x14542d34a7f85b2)) (q (w 0xa244ac42ed85da 0x126c1e383f292b3 0xbf40b643f3893e 0x614185416782ce) (w 0x121c4b4418585ce 0x1ade1af86b685fb 0x127a499c17b1265 0x47421d4a81875a))) (q (q (w 0x63452b865a9507 0xd6c0084a85831e 0xfec43d47f78fee 0x119c48e4a878806) (w 0x3d40a0491d8736 0x97e12f80a49513 0x2a2e08f811d0d51 0x268a546c24d056d)) (q (w 0xc6a4d1c81705ee 0xa343c049cd939a 0x30606085e8951f 0x1a067c295019d) (w 0x148c39040078b1a 0x2a46532873e852b 0x2a4e46b895506d9 0x171a12fc3d704bd)))))) (q (q (q (q (q (w 0x29121ebc06d00ce 0x5fc24f4a958886 0x21ea54cc3db152f 0x11b254dc3f5083e) (w 0x2a5c3584a9d8742 0x1c9254fc4a307b6 0x13dc4b946cd8d9a 0x3a40c08a5a92e7)) (q (w 0x2322550c6730cb6 0x12b42d548c98152 0x9c18745ab8ac2 0x3fc0bc812e9547) (w 0x196c1c8843700c2 0x1092552ca451436 0x1584551c4231546 0x108a553c8171346))) (q (q (w 0x1dac44547138e26 0x160402c80c71466 0x1dbc43d841908b6 0x12c427384df0a7e) (w 0x1ae42c1835f0bf2 0x165c522858b0b6e 0x1dae0e488da818f 0x28ce52284450cb6)) (q (w 0x35c18887b5053d 0x205c52d8423004e 0x13442b1884a8623 0x21ec20883c30622) (w 0x12cc1b7845b087e 0x162c356865b031a 0x16dc35c84410d62 0x1dbc53280c70d6a)))) (q (q (q (w 0xc4652284450b06 0x73c0e980d713bd 0x27ac528812b025e 0xdbc353831101fe) (w 0x25ac32d818d0d5a 0x291422284410d62 0x31c35a85b70d72 0xc6452a868e8623)) (q (w 0x1544065826104e6 0x16042d5850b08ba 0x10cc3fb84d10982 0xc441a183610702) (w 0x160c3b78a651466 0x162c2db86b90d5a 0x31c35a8597148a 0x12b441389a28197))) (q (q (w 0x6341b7842b0d4e 0x111422086b10cb6 0x1ad42db86b9148a 0x1e143474311818e) (w 0xc4406584f50703 0x1ae4222865b031a 0x291422086b10b6e 0x854162884a8197)) (q (w 0x5544f4886304de 0x1ad429785311542 0x205c065852d0bf2 0x1ac4356865b031a) (w 0x1ae45228441088a 0x127a065c59f0b6e 0x1ac4188c3090a96 0x5fc2db86b90b72))))) (q (q (q (q (w 0x2a9a219c5b90d62 0x19cc0c3849f07c2 0x10ac353844f08c6 0x10cc259836f148a) (w 0x1ad42db86b90d5a 0x209c553454b818e 0x19cc0c3849f07c2 0x1a9c2a5887b132e)) (q (w 0x10cc259836f0856 0x1ae44b586430d5a 0x20ec06386b50b6e 0x16d22d5c0cb148a) (w 0x126c11d84750596 0x16bc33983c1030e 0x149419a89970802 0x165c522858b0b06))) (q (q (w 0x13442b182b48477 0x2a4421a80ff0686 0x32c2d5823b14ca 0x190c522858b0866) (w 0x1ad42db86b912d6 0x5fc3c2423b818e 0x2a9427a868f0597 0x299443d87f707f2)) (q (w 0x1ae44b586430196 0x291411d84190b6e 0x1e2406c80788f6b 0x9cc0f781e9004e) (w 0x1a3c0d184250846 0x265c3a384c90ce6 0x15ec3da8525066a 0x1ab41b7823b0822)))) (q (q (q (w 0x1ae42c1896b0c86 0x295c05a40798b6e 0xef42a180e904aa 0x1ab41b78397132e) (w 0x16dc063898d0c86 0x21c4e640e9953e 0x3a453287f70716 0x106c2128423063e)) (q (w 0x2a7c2a585ab0822 0x190c35680cb148a 0x1e42db86b912d6 0x2a14048838081d3) (w 0x1ae44b5864306de 0x8c428f423b8b6e 0x15441f283e102e2 0x9541398957016e))) (q (q (w 0x13d42a1844f0d1e 0xe2c1c9835b0fee 0x10cc06584b30d4e 0x263435c896b0c86) (w 0x8ec2db80c700f2 0xc7c54c859f148a 0x1342118c6ad0846 0x10442b084350686)) (q (w 0x10cc0658a650462 0x31c35a8a450b16 0x150c4f785ae8197 0x32c1cb8525132e) (w 0x25ac321807901d2 0x16dc35c85970b06 0xe2a03cc44b018e 0x1dac10740c78102)))))))) (q (q (q (q (q (q (q (w 0x13bc130865b057e 0x190c139868f0122 0x32e32d892504ee 0xe3a074c17f0895) (w 0x1a3c277820b0fba 0x3a4184826104e6 0x47c04582b90392 0x32c222874b1516)) (q (w 0x32e07f8a4506be 0x74c146828f1309 0x9bc13482b9056a 0x2a2c00d80e90612) (w 0x1ad407f8a450d4e 0x143c19842318196 0x174c0d084bd0bfe 0x277c03d80031062))) (q (q (w 0x12bc0978a510c22 0x1acc07f836f0d4e 0x8c432d80cb0d6a 0x9cc13b826f00f2) (w 0x2494118865b02ee 0x82a001c2310cb6 0x1d040e485490862 0xd7c35a84af09ae)) (q (w 0x2a4421f83850686 0x162c03c86b314ca 0x2441308003148a 0x9dc32182730d1e) (w 0xcbc2a484d480f7 0x159c20a825d1346 0x55410a82c7058a 0x12bc17b86111542)))) (q (q (q (w 0xdbc522842b0d4e 0x1e409286ad0d66 0xc24134826f0b3e 0x15dc2d889208197) (w 0xd7c277872b087e 0x32c22542318b16 0x100411886b50477 0xc522807b0752)) (q (w 0x190c139868f0122 0x1ee168830904ee 0xc6a118c3a90475 0xd7c2b9872b066e) (w 0x24420082310d6a 0x9dc32182730d1e 0x291403d841b0612 0x13bc29f89208463))) (q (q (w 0x1ac440b80cb0d6a 0x1064118887b087a 0xc522807b0af6 0xc1c18482730d1e) (w 0x32e04588ec80f7 0xd7c35a83110e81 0x1e435984370686 0x196c0018a45088a)) (q (w 0x3a422587b300f6 0xc2db86b88007 0xc9c01284268007 0xc842114079836e) (w 0x1e272800680f7 0x21020dbc3dd0931 0x1b343394085810a 0x8ee23c87548463))))) (q (q (q (q (w 0xc2212aca051445 0x65425542c78452 0xe061ee88508623 0x64c00780f51239) (w 0xdc1dc833e870b 0x14343bb89a08753 0x843a943bd864a 0xf02070c7b901c2)) (q (w 0x8c1984237846e 0xf0644586368663 0x70c008833b14d5 0x3ec01e44318b0e) (w 0x70c19d84c88867 0x604098444b8b0e 0x273c538418180ea 0x3cc07d83c08a3f))) (q (q (w 0x1984082866281e7 0x152e08286988a87 0x5ec32645738d2e 0x16c63168a408b57) (w 0xe3a2ffc3250ef1 0xc6418b83c109d6 0xaac149888a8c6f 0x1b3615385870386)) (q (w 0x1eba395c41b0d51 0x160c3b747478322 0x1dbe20c8a468ed7 0x1ada3bbc41b1505) (w 0x3c48e46b78882 0x1ebe1fe8a9a8f13 0x26c20e2c5a90389 0x111410f45a98b2e)))) (q (q (q (w 0x99e13389d8843f 0x9d23dac1871439 0x94c052427583c2 0x1aea129c0b90166) (w 0x256a3dcc66f01ca 0xc7c4bf85030a16 0x8d40b647dd85c2 0x59a01ac03502ce)) (q (w 0x290a11ac941047e 0x8fe2ac84dd049e 0xf02420c2e514bd 0xcd444848518022) (w 0x133435b8007083e 0x43431446b78a8a 0x402448c131025e 0x1b403385cd0c52))) (q (q (w 0xce426340679122 0x47c349406d89ce 0xb1415a4101823a 0x12c42738748858b) (w 0x123402d47498b1a 0xdfc11f48ed8b16 0x163426d81c3037e 0x139439089070962)) (q (w 0x41437949078b0e 0xfec24584aa923b 0x247648e86fe92b7 0xa0a0fac2e103e9) (w 0x1c1210cc219043a 0x110c141c6f9020a 0x263630f8378930b 0x2a224d1c34306f1)))))) (q (q (q (q (q (w 0xed445849b18116 0x20d42e048b18712 0xcb401288d90bb6 0x24fc3fb49cd895e) (w 0x5c4364847c93b3 0x52423ec1970caa 0x22a2364c98501f2 0xb744ee48a9888a)) (q (w 0x3e40788632930b 0x287619a8a7493df 0x18ca368c08b0da1 0x286a511c08300fa) (w 0x4743194a3386be 0x15945054a47823e 0xeac34484230e3a 0x11fc13988650e46))) (q (q (w 0x127c24d830908ea 0x1c1436c817f104e 0x1a9432886eb020a 0x133a52ac6f91417) (w 0x1c1407b82b1148e 0x1c5a158c6f9020a 0x1b2c27b86550f56 0x1ed4133872307ce)) (q (w 0xb54239849f08fe 0xc2416882b10d0a 0x1b640bf8961104e 0x295437580930df2) (w 0x1c5c40788188563 0xf9e168836f0df2 0xfc214847f0c3d 0x1a14319841708e6)))) (q (q (q (w 0x34407b80f90f8e 0xb441f389771236 0x1be40bf8827060e 0x133e2f2871687cf) (w 0x18cc0e78a590e39 0xaac14382930566 0x68c26785870386 0xb4413982a70e46)) (q (w 0x1a940bf89610612 0x133e37c82b107ce 0x11cc27e847f0c1d 0x1a1420a817f141a) (w 0x1a9426780f70f8e 0x1be436c82b107ce 0xb1411482148563 0x5fc1848849060e))) (q (q (w 0xd6c12f897a87cf 0x94c3e0871d0916 0x101c04c81c9039e 0x1a9449986550572) (w 0xf9c38783570326 0x3fc222829702aa 0x1c14523808b023e 0x1e02129c6f9020a)) (q (w 0xb5415c82b5051e 0x1b6435287250592 0xac4387435782ea 0xd5c15d86c9099f) (w 0x6c04582530d0a 0x41438280ff148e 0xaec15842538df2 0x2652407c70f0f57))))) (q (q (q (q (w 0x1b2440748198ade 0x1b2615d87df0c66 0xb340ae845902a1 0x4742e789bf0e7e) (w 0x1be408287050d92 0x54615d8819054e 0x5440aec443101d 0x54637c81050e0a)) (q (w 0x1eac38784431005 0x6f452386330836 0x1be4082870502a2 0x1fc0ae814482a3) (w 0x1c1415d8151023e 0x23b20a8c6f9020a 0x34408287051426 0x4ec07c80f10c66))) (q (q (w 0x1eac38786f902a2 0x51c22184ce8277 0xaec07c8a470276 0x1c140a880f10fbe) (w 0x187a09dc6f9020a 0x10a42128415082e 0x47c222896e82a3 0x10443df847282bb)) (q (w 0x3dc09e87c70d0a 0x4f637c81050e0a 0x39c1ba878103d5 0x1144443807901b2) (w 0x183c2ff85df082a 0xfa413183130bda 0xb2450682d507ba 0x257424f84fd0612)))) (q (q (q (w 0x1e636c8473030e 0xb1447f80470bad 0x98c1358327042a 0xc1c1848423084a) (w 0x1bc1be42c9892e 0x45c309861f0b8e 0xf9c23c847f0226 0x1e409286d90592)) (q (w 0x4ec03d82970d4a 0x268c21f42c98df2 0x974208861f00de 0x45c23a82c908fe) (w 0x209c49884fd0226 0x1c142c5817f07ce 0x4ec3528079020a 0x184a12ec2970df2))) (q (q (w 0x1ec498847908fe 0x7342b2828f0b8e 0x291c15c82b50036 0x1c1436c825d01fe) (w 0x1be409d86a5020a 0x282438e425d8e1e 0x18436882710e96 0x4f43b281410caa)) (q (w 0x1bac22282b104a6 0x414382870f04ba 0x4f609d86f90d4a 0x976221811d12e9) (w 0x110c3a889ef0281 0x1c1409e825d0da2 0x94e12986f9020a 0x4941ab85190849))))))) (q (q (q (q (q (q (w 0x7342b2828f0036 0x291c35282b9056a 0x1c1409d829701fe 0x2822158c6f9020a) (w 0x504241806104e6 0xd9c1b289ef0e3a 0x1fe4246813b0d4a 0x1c1409e84430562)) (q (w 0x1c5a164c6f9020a 0x288c04a88e50896 0x4ec0a089ed00c2 0x15ec12986eb04ba) (w 0xeec3fc83431006 0xac417e82c90696 0x1c14221848d0b16 0x1f1c09e86f9020a))) (q (q (w 0x110c15888030822 0x4f437c81050e0a 0x282a09ec47d012b 0x19540c8868500f2) (w 0x25435282970ca2 0x1c3a03cc13b0df2 0x1c7203cc079027a 0x2560e481cf0e3e)) (q (w 0x4ee28b85610f0d 0x234209ec26b114d 0x1aac52b844502ba 0x1dbc1b3887a84a7) (w 0x21ec1b687da8563 0x61613b81848593 0x1aec13980e90611 0x25ea166ca3701d3)))) (q (q (q (w 0xe2c296806112ce 0x14343bc831f1432 0x1ebc220835f04e6 0xb343558a45091a) (w 0x151435685bf01d2 0xb3607486b50b3e 0x78e28681e31431 0x164c30d832b0d59)) (q (w 0x135435387c90b22 0x78c28681a1034e 0x2152074c0e9059a 0x27ec0f541a78a1a) (w 0x78e19481ad095a 0xb22166c7b70569 0x2a1c20183fb0ede 0xbf64c385f08593))) (q (q (w 0x1d52189c3b30989 0x23c512432988fe 0x228a1a5c43706c2 0xd843fb86a907fe) (w 0x10dc4b4841b0196 0xe5c54e40cb8872 0xdb62f985b086af 0x18b41ca851b1149)) (q (w 0x18e03185c687cf 0x78a1fdc06f1111 0x1be1fd806f0686 0x16fa0f1c17f0939) (w 0x24c435843fb8b2e 0x116623a848d0897 0x211454083291261 0x2242194c17f104e))))) (q (q (q (q (w 0x20c41ca861307ae 0x91c10d85a088fb 0x66c184851b048a 0x18ac42289190eaa) (w 0x11141a5421b8c1e 0x13f41c0847c8697 0x3d44de447d904e 0x91412384d88907)) (q (w 0x5e423e42478612 0x13240e084fe88fb 0x87c32d449d8982 0x1712267c171031a) (w 0xccc02485fd048e 0x133c5408919053e 0x1ab443b80ff0176 0x1b9c15c80d10d56))) (q (q (w 0x73c35684250846 0xadc44c84d68093 0x2ee2b284110ac2 0x201c2578a670181) (w 0x1243738825111a 0x1ad40e780bb084a 0x151435386ab0d12 0x1a3c22c858b0856)) (q (w 0xe8a024ca450d5a 0x21e424f81870bae 0xdb2060c34f06e2 0x156c46385a11396) (w 0x1b9c06084d70ac6 0x2ec21287870846 0x3063568877039e 0x15ac2c7878d0e41)))) (q (q (q (w 0x12c452182570b6a 0x1acc393831f09ca 0x151435687870846 0xaca14fc6b50a72) (w 0x133e193836d8f02 0x12c438c88cf047d 0xdb226bc53909ca 0x133c26b86b300de)) (q (w 0x105c2d089cb0a16 0x14e414f85650aba 0x116402480c10d6a 0x29142a286a70b16) (w 0x12634786ad10ee 0x1ac402485b70d75 0x1be1f48a968093 0x196a060c0030d56))) (q (q (w 0x5c40c6818f04a6 0x1144013833284a7 0x17cc3008823110e 0x126c24f88bf14a6) (w 0x94c14fc5d9102e 0x1b3c43b867300de 0x3a435380c10d76 0x291415e86b10d72)) (q (w 0x12634780490d5a 0x2a8a060c0230a11 0x2294074c5a10aba 0x42c47c86ac84a7) (w 0xc23e86aa8217 0x1ac4356865b0d4e 0x15941af87128667 0x10c4f582b70d6a)))))) (q (q (q (q (q (w 0x24b427a810d025e 0x1a9c28685470d66 0x1e0c355809107b6 0x38c02489230c86) (w 0x127c1e38a5b01ae 0xccc35d8a810896 0x42c35786b10d5a 0x281445e436d8cb6)) (q (w 0x94c2ad884f034e 0x38c1b685a10b4e 0x127c3c183c714b6 0x1240f086a71502) (w 0xccc35d865b0896 0x196c0bc86b10d5a 0x5e435842538d62 0x454432436d8cb6))) (q (q (w 0x11e423e8109072a 0x2a0424f83c714b6 0x1ab435d825306da 0x1ac4353865b0666) (w 0x1e0c35541158896 0xca2129c6b90d62 0x94c00186bb1232 0x1ae42ec86ad0d4e)) (q (w 0x212451042538d62 0x32c18f80ff110e 0x1a9c22284f712e6 0x2a0423a858b0092) (w 0x1aec24f83c707b6 0x45435682530b6e 0x112c358810b0d5e 0x284395843e8197)))) (q (q (q (w 0x112c23a858b07aa 0x45408586af1516 0x15c12180a48143 0x21ec227845b0eaa) (w 0x2e4545809d0142 0x64414087c3010a 0x1aac1f58643011a 0x127c1ed83c70196)) (q (w 0x1aec43b89191502 0x1a9c33982530b6e 0x1ab422580490d62 0x12608586af022a) (w 0x16dc02bc6cf0d75 0xc02b40858092 0x1ae424f83e90d56 0x5fc3588049010a))) (q (q (w 0x1262dd80038d62 0x2102042ca950005 0x2764a1810902ee 0x297a050c10d1209) (w 0x1a9c052c1771422 0xdea065c0490d72 0x1aa41a1801b141e 0x2a1c2f689550fb6)) (q (w 0x190c4e4828f051a 0x24ec15c82b51422 0x129c065865b04ba 0x123435387af0d56) (w 0x1ae4522858b0006 0xb22065c3db0092 0x29142c58003080e 0x42c49d86428217))))) (q (q (q (q (w 0x129c02480cb0d72 0x130c19e40cb8006 0x22bc295803d0af6 0x7e410087310ad2) (w 0x2e41ea82bd04fe 0x3d404c87c10292 0xac443d86a90106 0x12ac118846708c2)) (q (w 0x124042825d032e 0x29142c58003091a 0x29432d403d8b3e 0x12435c86a7007a) (w 0x24ec35c403d8196 0xf601e86430092 0xc01e85b90d75 0x296084865a807b))) (q (q (w 0x13fa05cc1090079 0x1db40a18141040a 0xc7c3c880d106ca 0x119c211842510f6) (w 0x1fe40c986ad0092 0x15bc2c5848d12d2 0x214401857b0822 0xc522803d01fe)) (q (w 0x51c0fe868e8093 0x18403984c10992 0x190c1dd83b10d66 0x2a1c43d87a906f6) (w 0x12425587cd07b6 0x25a42b7857b0686 0x2140c988030ff2 0x12342dc80b90cb6)))) (q (q (q (w 0x3fc356836f0b16 0x1260018a45007a 0x21600181930149 0x1aaa052c44113b1) (w 0x27643fc40498092 0x214024844112d2 0x29142c58003091a 0x15a01ec03d01fe)) (q (w 0xf433980030b72 0xf61ea8a168007 0x126244848f1105 0x1f5a02bc1031195) (w 0x9a443e408586d2 0x7743f840b98eaa 0xddc3f085528197 0x4561478a8e8217))) (q (w 0x21620fec0e11041 0xebc462420185b2 0x140c2d384b7040b 0x157407584231316) (w 0x8c614485a50f7a 0x94e2f682210ea5 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1474612),(2,8412530502476195242009),(3,1085494519158989007),(4,6510329881),(5,1769950938648330244),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(21,981897982156251301),(22,544758906216522944908151144581),(26,623988277361495025147052269716),(28,73753035317191153793925269),(30,126457260597391),(36,1013432526067826774),(42,13825794191),(43,2089251614792576989872121348022276),(45,9076798002144061571207),(47,64987179143083960426365063),(49,119988322679569562680238084),(50,22542136057863),(51,15089819498399343575065),(52,328789163828887559),(53,382828510462550021),(54,73752998423703006441930885),(55,7584096329),(56,454917444138770437),(60,138550613057660),(61,46734747738185),(66,69823804979442337566736519),(74,9298244506562213519399),(78,8389148697),(80,40133852299271),(82,557140121105158536195325821085),(84,56631425687559),(88,7047444454062500708488),(92,2211030262009598127979744792551468),(93,9076798001586788524070),(96,37936372719621),(97,7969822190145161552008),(99,65289669010057028514816135),(101,40878629238020926460356527550859903110),(102,14363025563),(103,7748474768760792842387),(112,29139205824517),(116,309517654508228849155351085128),(121,1080963426908545158),(126,85772108734599),(128,8265109703064537825376),(130,712789),(133,4990044759106894406187790411268144),(135,12684501033),(136,756690507694317608),(138,2435199925502664302596),(141,8264848494286016135264),(148,30829748429675369062522886),(156,8302034753246343667857),(157,563005484463398985),(158,68722496970784),(166,9224371956933029240979),(168,382848854179086342),(171,2213753419977885687813),(174,7933005276386017091719),(179,623988277361513036796581281932),(183,4501275802401721557015),(185,15944596504596),(190,53332622778385),(192,328785314732777492),(194,68727060275217),(205,56631627210784),(206,8855247886883912065045),(207,53327991848980),(208,59380540940324),(210,562979093835259945),(211,123315045795672892948226114),(212,46732801286149),(215,55528894382125),(216,454892702778163205),(217,10773132750418941878276),(218,10773348923201055662084),(219,53332622827593),(226,76473118411324068698947752),(234,16913268849),(239,126455716831366),(241,6510329936),(248,6912786473),(250,8389042193),(251,8302025743849005645984),(253,1318960),(254,14647012061239996260375),(256,8389091381),(257,328789163828871193),(258,33853944789817235360546820),(266,37478951172067865758367772),(268,131953946140840),(269,309518863544728924378358104096),(271,64987179206139853506003092),(272,14647097636781151133702),(273,12483674284),(280,4612190468319729909813),(282,623994324093756118122775158932),(283,40546241087151246336802813209816236200),(285,240189082487614006131475988524),(287,4990069521537040652818874308886696),(291,56629546836000),(292,495423450023059494),(294,8389492787),(296,6789217052029919043685),(297,210469756094599316736512917510),(298,2048766024654777453000669905854468),(302,123709487784083),(303,16040190086),(307,2271852729299684337516471992664113),(314,73753330465034202215948305),(321,16913186940),(322,574474001627545014367587459225),(325,88255274563521079140515880),(330,9003096602489420095684),(335,2535581005132061840497117808246816),(339,846777897163456660),(354,4094124054),(355,4094009376),(357,7584096297),(358,5839044630),(365,8389091357),(373,68725181423645),(374,68727060406301),(375,3726625151740757090324),(377,139100905971886),(378,103915996954781),(379,463924644199129120),(381,55616380669044203415732247),(382,210469756094567790438334504966),(383,4095636594410358423596),(390,80273342496835),(391,30226466255621554296102916),(392,68010268698602297355378833),(393,8560320689428623818916),(394,6510215197),(395,108311694327940),(396,109411205955716),(397,116008275722372),(398,124804368744580),(401,508962288800735305),(406,56631627382820),(408,11953868503918762827785),(415,112163609419908),(416,125358017388676),(418,139099495989288),(421,67103315993873461336522897),(422,247607957346947703477079523334),(425,222105442885678),(426,12027664488512367419398),(427,138553499295951),(428,12027736550504854511622),(430,1044962122311262409),(435,8191327264457945718919),(437,609138438975003871660595593416),(447,114912321380484),(448,53331616145440),(450,1013422626637553797),(451,794711),(458,1837518131225526338),(460,112709740839044),(462,62128782958640),(463,113809252466820),(465,6912548886),(466,120406322233476),(467,138548934582325),(468,13423386765),(470,68725181653069),(478,4612194980716322824212),(479,76472970796814341418229908),(480,131951194325124),(484,62129655373872),(488,1035942826683719814),(491,14647043593583743614985),(499,1010196855121254336839125844012),(505,101553901355192311743774736),(507,1085487370991116421),(509,16846291168),(517,39881383643390443131807643919503704200),(521,4564091872696187459703615619661840),(526,68727060865084),(527,1040455223679312073),(535,8389492795),(536,76473007717344430653874309),(537,59244043621148172366184581),(539,999917878962077846),(542,1013428127551529110),(552,52232909922324),(557,120410953269398),(567,138553499295900),(569,6510329885),(571,3355844655),(574,436895897998606361),(577,65287897924442826694860933),(590,4949502225844974456960681499984005),(592,32988905938981),(596,4026966057),(610,1062977070777794724),(613,53331481894944),(617,98531513046213137300832328),(618,59380540940356),(624,1071984270166769830),(638,53331481927712),(641,68723503702052),(642,62129789542417),(643,46734143291397),(651,563005485335814217),(652,15717068780756244143063044),(654,110016824881920224040419396),(655,50780640492581291259559976),(656,1013398437112283152),(660,1080994217999302828),(661,1135039063399170220),(667,6789163017631221293095),(669,62125158744100),(670,74357830281905344559308966),(673,14362542104),(677,117659019157544),(678,37480722203630075017445425),(683,1237045),(692,1103503968993730758),(696,485326600881513494463178973208),(697,14362673192),(698,999917878962077875),(699,1139535514053419196),(716,76473634987712128386293907),(721,123705259687960),(724,76473561025074554004021396),(725,123154966773793),(736,1751936540138848260),(737,981897982156013608),(738,213858904293420),(739,1787965337157812228),(740,46732801245204),(741,1823994134176776196),(742,1842008532686258180),(746,3318029),(747,15717068780757343856017412),(748,7583686688),(750,2400521),(751,3252517),(753,3350821),(754,55531042054180),(755,252559716987521837668862312452),(756,152464945508352798455702035837418232709158),(757,1751949738305486914),(758,217707194990636),(759,1769964136814968898),(760,222105241501740),(761,224854020571180),(763,119687788433222472697184272),(764,1071983720276877513),(765,8389402653),(767,59380406591561),(768,3252549),(769,3318085),(770,68010268698602296885616785),(771,1085494518957662409),(773,3252551),(775,1824007332343414850),(776,3800484196624749502471),(777,1783474935697080386),(778,9298285040065083850942),(779,3318097),(781,279808000370424893023302664236),(782,756685010740740136),(783,27203967239142594794635270),(785,1026900988382969956),(787,900800198816596040),(788,15089819494548301324294),(791,80273342496852),(793,1134987379439861884),(795,69823435981488475943780484),(796,963850593599782998),(797,1035908187637710950),(802,712754),(808,6509895697),(814,684627416702812184),(821,88255274563517779733061636),(832,5704687641),(835,72846340826363998915141768),(836,8892371097102147199144),(837,1548320),(838,33853944789819433645621292),(841,1008886589873487968),(848,83571205996568),(859,8892371100951109099721),(862,4026966036),(864,563012082606874641),(866,2048766033420227578026672261546020),(869,55531042119757),(870,69217939977471082215030897),(871,1024029),(873,55529364168745),(875,1466390),(877,62128917127193),(890,26391030702085),(896,1085494517279801510),(901,62129655373895),(908,132506655170758),(911,132506655170726),(914,491549),(916,68726725189700),(918,382838957635182617),(919,46733271146521),(920,972895731106570438),(921,382835107532316694),(922,66498963579883003948712076),(923,6308945942),(924,434198),(925,712757),(926,5111761501465224958596606862622853),(927,999917878962176150),(928,60480052568134),(929,977365238222078024),(930,6510157841),(931,8117414155484079988869),(932,1040457422434017446),(933,1040449724912705683),(934,62129655382057),(935,8449622213886123122823),(937,3557064724),(938,27203708975714514577506348),(939,9002857885867424587923),(940,968384434159108228),(941,7896039713597162946600),(942,689132662241525788),(943,8560262140434176327816),(944,1450044),(945,46733808001044),(947,65289410679057909577621637),(948,6912614447),(949,9335097462319832735945),(952,9335097462319832735908),(953,434214),(954,9076897086833690296498),(955,9076770979995400216723),(956,59380406591556),(957,9003074085041039228997),(958,124809201172684),(959,508962286787174438),(960,19949416044134857900703748),(961,62128917127200),(962,7583637536),(963,55531042127945),(964,8301958159064376705157),(965,14026547232),(967,4612194980716322824252),(969,8389042196),(970,563017029335531597),(971,46732801245209),(972,508960089106333764),(973,68725181423641),(974,6641584539998018142233),(975,7382818854),(976,68726725189652),(977,563012083076866116),(978,8389287996),(979,68725181546556),(980,454910296977907782),(982,382835108740366361),(984,76473007604735746594119816),(985,14966071328),(986,4169401059305471885341),(988,9297969744653746610197),(989,7583793193),(992,7674552683927042113669),(994,109410601533513),(997,9334881263145278742681),(999,9003056068993060470893),(1000,712742),(1001,328789163828887577),(1002,60480052420678),(1003,8523413684433733386406),(1004,8523409190731657134287),(1005,9076811514592278274246),(1006,1044961016020508725),(1009,6789217066326187810969),(1010,7969930299079226622021),(1011,74357239914028590353662084),(1012,846777897162416149),(1013,105014636109975),(1014,6912925769),(1015,9076843046387410083975),(1017,1022420481855627428),(1018,62129319985199),(1019,981902929958609095),(1020,1013428677844189334),(1021,8043721778971679006760),(1022,508966136420106257),(1023,34155475169369098710941725),(1024,70126220906302428157116551),(1025,1013428677844287638),(1026,131951059410985),(1027,56631627399206),(1028,1013428127752855750),(1029,1135033560404377661),(1030,900805695770263613),(1032,382843355748802585),(1033,46733807820825),(1034,508960089106317320),(1035,62128917159968),(1036,950360688592978068),(1037,382843355748802580),(1038,91812442480676),(1039,328785314934104084),(1040,1787965337627713540),(1041,15053052124237241393218),(1042,60480052568105),(1043,6510305312),(1044,309519165997544756919495245870),(1045,124804368728071),(1046,696387),(1047,1108016365116571771),(1048,46731391868947),(1049,1013431426018943123),(1050,204819),(1051,224854221955118),(1052,1013429776952729733),(1053,972895731106570441),(1054,14942159953224739758086),(1055,62128917176352),(1057,62871559003799854209179781),(1058,8389091360),(1059,34155733369733038169489440),(1061,409625),(1062,563012082607079492),(1063,68727060865060),(1064,8855419053362740609158),(1065,123314603001751481359024160),(1067,53881573187643),(1069,1126030763626258622),(1070,10773389486384832880644),(1071,5704564756),(1072,2271870060460234332840320580190224),(1073,6509953049),(1074,277325772619590373231991210000),(1075,6936791015617329299604),(1076,307042983687519092713074475052),(1077,385041),(1078,55531444805705),(1079,594245072100710509292062048272),(1080,1139542110049312935),(1081,8389009453),(1082,68726255427661),(1083,1024059),(1084,6510215193),(1086,277331515718263861816842534956),(1087,8389353532),(1088,222105241526313),(1090,515045322516465967765447049350),(1091,6107603012),(1093,80273342496881),(1094,56631627472937),(1095,6510207008),(1097,14942245548559117615170),(1098,563012082606932016),(1099,53331481591825),(1101,6789217039383924482121),(1102,563012082606972996),(1103,119861130412236),(1104,15053052124237241270304),(1106,8389492827),(1108,8523395679382079217814),(1109,70126110225834137407783044),(1110,74357498236005667501834374),(1111,8560262142083443769477),(1112,70126110248360382553465030),(1113,1237030),(1114,7969916788280344584325),(1115,8523395679932774531204),(1116,66498484090639526938181777),(1117,436892599463739424),(1119,68727060406304),(1120,67),(1121,562996686692261913),(1123,6912622639),(1124,56631425908743),(1125,2089251614792576989872121347981316),(1126,56631426162767),(1129,32988368936977),(1130,85770296262717),(1131,120411020517574),(1132,88255311515560969450618884),(1133,311321),(1134,55531041660933),(1135,68727664902197),(1136,60754721230774898969837608),(1137,65289410679069454651039877),(1138,454910296508121096),(1139,508960090515644448),(1140,65288783476248604302254213),(1141,62129655521297),(1142,1013428677844287623),(1143,62128916791313),(1144,50780529785106249844572200),(1145,508963389319012425),(1146,153824413319315172265636871674366985019424),(1147,52232104517700),(1149,7969822190145161560199),(1150,178283314409033577145766584324),(1151,4094124070),(1152,62128917299273),(1153,6198813158030546354216),(1155,72846562344937014544752821),(1156,83721692082031871786557506),(1157,55616491367525793297211525),(1158,563012082741321796),(1159,3136216737647807332357),(1160,70125114020586610859188256),(1161,3726688205987186515988),(1162,55531042054164),(1163,53332421566496),(1164,8388976672),(1165,8449455562006065258644),(1166,15436791910),(1167,8302025743298712903840),(1168,8781695141208057897161),(1170,393241),(1171,29140413816852),(1172,46732801359901),(1173,5704687645),(1175,434201),(1176,794718),(1177,335889),(1178,794672),(1179,255035597508841480335642476548),(1180,59243416400319521383055493),(1181,925713),(1182,46731190542358),(1183,68010268680581851062206621),(1184,138554573168781),(1185,491545),(1186,114903864623172),(1187,1013428127148482695),(1188,968373436022988947),(1189,4169455109649369538630),(1190,1013430877135978650),(1191,1139544861982818492),(1192,65289669010057028514816133),(1193,8781695141207319584934),(1194,9076798003793396162695),(1195,62129789599785),(1196,8389042212),(1197,68010194893611054184792209),(1199,4990042282019735149658621567631494),(1200,794684),(1201,1318972),(1202,1108005919353659542),(1204,9076798003793396162710),(1205,7584096273),(1206,72846340934460285912645768),(1208,626473226745130295438434869281),(1211,1031423831812808851),(1212,8389042208),(1213,71939609662750368669941926),(1214,74357498236005667501834391),(1215,8389492789),(1216,1071984270166999238),(1217,1085495069048881318),(1218,1319588229816950830),(1219,14942245541958624911366),(1220,19949526765134444174032900),(1221,68723033915437),(1222,222854899623056137107407962118),(1223,222108932546592),(1224,454917444139032612),(1225,4612194981816908292169),(1227,9335083938325132976273),(1228,1139511872942481555),(1229,9076798001593970114583),(1230,7896021699202881994838),(1231,131957302001805),(1232,454910297112125460),(1234,53330340872217),(1235,1013429776953188485),(1236,9999654948),(1237,85772108308513),(1238,1826913),(1239,55528894308372),(1240,65289410570969868984828037),(1241,6912647209),(1242,13745371881480),(1243,6644473876),(1244,508962289807368260),(1245,1080990361922641959),(1246,65287897906426778783719557),(1247,65289927187903518518485139),(1248,2535581007851702181247616786006022),(1249,76473782561670216627486877),(1250,9076811512392852226198),(1251,1013428127752831126),(1252,62127776063527),(1253,8389607469),(1254,2089338273618231838357694670086150),(1255,6198808653876867432469),(1256,224857711657009),(1257,30225580726324976785965062),(1258,1677901832),(1259,97926681147474005497282564),(1261,11878760480),(1262,161082346160172),(1263,178283314408939000453610389508),(1264,2028404386586195586886435954900998),(1265,508967237542551600),(1266,1008926177124515936),(1267,29140078297108),(1268,6510051353),(1270,67103352950413652806238343),(1272,7583793197),(1273,75566055071188231870718099),(1274,92368641335345),(1275,1076480171736342663),(1276,56628405936150),(1278,1564845),(1279,563012082606833700),(1280,515036255277526834930159779856),(1281,9076870068535266394247),(1282,55531914371117),(1283,222104436080669),(1284,56628070391816),(1286,222104100536349),(1288,8389533741),(1290,27203708975714514241962016),(1293,70125630574459423940616337),(1294,70126147069782688925884552),(1295,68727060471849),(1296,309512213788584212968776417326),(1299,235235811283878431184983736324),(1300,3557031965),(1301,454910296507981849),(1302,483366),(1303,9003056068993060839629),(1304,68010268698602297355346065),(1305,70126220901798828529885329),(1306,307039658735556167475313098780),(1307,563012082606973001),(1308,1135030266232406171),(1309,1044962122311327951),(1310,68010268698602297154076817),(1311,8560320682276428357652),(1312,13429734148748914237484),(1313,74357719601440902301991080),(1316,486445391383535689),(1317,9076820523440800456902),(1318,8486484173537817460935),(1319,8302012232496072245382),(1320,17593863946245),(1321,217711691284512),(1324,132506655170695),(1325,3136297815085148217364),(1326,56631425572871),(1327,297261766809952278),(1328,74357129233564148096352388),(1329,15033172055),(1331,463926289976598566),(1332,463924642991120452),(1334,972895730905170070),(1335,5704417299),(1336,68725181480980),(1337,563012081533165641),(1339,7895895594564756512854),(1340,7895967656007152246870),(1341,40134322102279),(1342,121508518387858),(1343,2535464626979718775365527431954436),(1344,563003285440143392),(1350,68726724804630),(1353,609136020754375712235035672776),(1355,794704)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2079309,get4 s2079309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2079309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf02158c1050e05 0x11143a5835f018e 0xb262c58964818f 0x238c4df815d0781) (w 0xeac0868a2685b3 0x4c420b84150046 0x204c24d812b093e 0x60e0c180df084a)) (q (w 0x2362177c88f05dd 0x41433b43298bc2 0x1e433743338cf2 0xdb653186fa867b) (w 0x68419683af0661 0xdee169872c8663 0x237a19dc33b0021 0xaaa14ec29d0abe))) (q (q (w 0x1400143af85ea 0x3441d789ce800b 0x119c2308010875f 0xeee3cd80048763) (w 0x5921eac3ad0ea9 0x14343d143eb9472 0x13844fb83908897 0x47421c4459871e)) (q (w 0x122608f83c08873 0x230415a81150571 0x122624488b6822b 0xba646082e914fd) (w 0x1226244811d116d 0xba606d80eb05d1 0x1a5a247c7ef1001 0x22ba264c695064a)))) (q (q (q (w 0x1fbc1c744cf934e 0x44435244d786c6 0x13402c84588223 0x1366173867888b3) (w 0x602284c01510a1 0x118428440df81be 0x14220c0c4671066 0x100c1884509802e)) (q (w 0x292c4be84368623 0x16c608489d48b1f 0x1fa22e7c99b025d 0x1e3c1de89ff05a2) (w 0x145412645e1864a 0x14222fec2b5022a 0x4a2321c46308d6 0xff4284465b85a6))) (q (q (w 0x19ce18f8a3e87fb 0x184a29dc1cf0a75 0x20c423f886500c6 0x126c24f847d104e) (w 0x4bc5408a5102f2 0x1a5a031c1790212 0x1a5a0bcc69108fa 0x74c17e468f820a)) (q (w 0x132c52d41d183a2 0x196433889cf1026 0x132e275895285fb 0x1eb2353c41b0c39) (w 0x3942b185611226 0x1aae0728a5a8d53 0x17d444b88a104f1 0x91c2f985c50eaa))))) (q (q (q (q (w 0x2114348847f08f2 0x522123c1770d3e 0x4443924279857a 0x1e4c00145f58ce2) (w 0x23c2356c0d101ee 0x50c0a488fb023a 0x3de07b80028d5f 0xe861d084911525)) (q (w 0xa149c2930005 0xaa400141b98372 0xab615680028553 0xa155c2ab0005) (w 0xa9c00142af855e 0x3ee07d8002854f 0xa078c0f10005 0x161400140f981f2))) (q (q (w 0x161e2c380028b0b 0xa15dc2bb0005 0xa8c00141bd837a 0xa9615280028547) (w 0xa148c2910005 0x6fc00142f185e2 0x70e0e18002837f 0xaf215fc297057d)) (q (w 0xbe400142bd852e 0x1ac614b879c85f3 0xa17ac2f50005 0x1fcc00142f385e6) (w 0x1ad643380028d67 0xa35cc8710005 0x252400146bb9236 0x1b464bb80028d93)))) (q (q (q (w 0xa373c8e90005 0x94400147139136 0x67614b819c84a3 0xa1dfc3bf0005) (w 0x1f2c00147218fc6 0x1cae3ab80028e4f 0xa396c9990005 0xa5c0e247518f62)) (q (w 0x87e14b821e838b 0xd20b3c29702cd 0xa5c3dc4035852e 0x10ce21980028eaf) (w 0x8da218c4310005 0x3cc0014237852e 0x1b36366800281e7 0xa11ac2970469))) (q (q (w 0x1e40014765920e 0x1db640c800280f3 0xa19ec33d0005 0x267400142d985b2) (w 0xebe1d780028edf 0x9e2001c5e10005 0x1d8c0d84279852e 0x15943d641b1865e)) (q (w 0x8e0118021084e 0x1b214bc4430741 0x16ec381406d8962 0x3ac48782a08bc3) (w 0x16241fd85b48ec7 0x1674148858087f7 0xff61fa83fc8f1b 0xbc614882f1055d)))))) (q (q (q (q (q (w 0x31e1af8951018d 0x13bc4bd87eb0b69 0x15e421b835d0a7e 0xd7c2c684350af6) (w 0x1e0403485ca8f23 0x14544ee885c80d3 0x16244be479d8a1a 0xb9c2d247a38962)) (q (w 0x1eb629f83fa8f57 0x1ebe22f84650fed 0x1b9a3d8c32d0de1 0x188424246e7832e) (w 0x45c15b44858bde 0x47c0a041cd839a 0x4a2310c081088a 0x1ede4e9834d05ba))) (q (q (w 0x126c1f184790c1d 0x211430d47b9893e 0xb843ee87a68f7b 0x1f0e0d182ac8f7f) (w 0x1f1e17c80f70555 0x1122125c24b0ee5 0x1f409f8145032e 0x24cc15a864b01fe)) (q (w 0x70c14382930c72 0x1aec15382ab0d32 0xc22224c36f0b0e 0xaa414382b30a6e) (w 0x1dbc2c381bf00fe 0x112407b867902ea 0x9cc2db87028a6f 0x1a6433c81750612)))) (q (q (q (w 0x3dc26c87050a6e 0x18e2224c2d10892 0x210c09f80b700a6 0x136407b81910e56) (w 0x102404785b70e0a 0x9cc13887030c96 0x1b7c168858704c2 0xa4c15540b78892)) (q (w 0x1cae07b81488a6f 0x1d0c3258679011e 0x5c40bf817b02ea 0x1d0e22483090dbe) (w 0x1d4407b84d90e09 0xb4435d86d114f2 0x1a6405b87428d77 0x2de22486df0d76))) (q (q (w 0x5d409f80f70cf1 0x29e405b830702e2 0x1d8410344498da2 0x29e4224812300b2) (w 0x48e05b81bf0da2 0x1eec224c71f0e05 0x73c37f81c9016e 0x3fc15c81230d32)) (q (w 0x7ac14987c28d77 0x1b4609f806114ee 0x112205bc0b7060d 0x73c0f786ff04e6) (w 0xab436881a30392 0x4fc0308a770526 0x5c409186990b0e 0x5d433c41238d76))))) (q (q (q (q (w 0x48e05b812301ee 0x2dc091817b0c95 0xe240408318816f 0x139c3d140818726) (w 0xd443ea842c8247 0x2d21a8c47b0a5e 0x2432c442d84c2 0x1a5c088851e8893)) (q (w 0x256c2e1447b8d4a 0x110c09c81970742 0x28f41d0c48d0b16 0x190423d8443032e) (w 0x12343528671030a 0x23b41e88434830b 0x12ac27f8a2f0af6 0x162c2218193127e))) (q (q (w 0x1a4404e43d1891a 0x1d5235dc6590a3f 0xf4435d46d190fe 0x16ec35186a5030a) (w 0x1334498869b0b72 0x147e28f86a487a3 0x5ec3de47058b72 0x1a8c34883fd089e)) (q (w 0x1cd401b849c82f7 0x1cc4481861d0af6 0xa5c2068a4d06ce 0x142c28a851302f6) (w 0x27d41ed85530aaa 0x64c1d084ab0c82 0x1c1432c844304ba 0x16ec351818507a2)))) (q (q (q (w 0x162c2dc86a5099a 0xde498869b091a 0x110409c860508f5 0x19cc4084139891a) (w 0xe820bdc2e101ca 0x5ec32c84430622 0xbac33885bb09fe 0x161c0fa86410272)) (q (w 0x133434b848d006e 0x24c434d85b90d4a 0x196201bc6970a96 0x3ec0b641398e0a) (w 0x634473417b8132 0x1a5435181390d36 0x16ec34d43118cb2 0x196418880090743))) (q (q (w 0x16ec498869a8013 0x1ce40e189388623 0xddc18f85f50d5a 0x235c164834301fe) (w 0x122425580831072 0x15cc221859f091a 0x1a8c480869b032e 0x1a5401b869f0622)) (q (w 0xf6c0fb43d18012 0x1a6c221819707a2 0x2434a86a31202 0x1902004c3110ae6) (w 0x1a8c00481f79276 0x240435140098622 0x1a941a286950622 0x16e435240098012))))))) (q (q (q (q (q (q (w 0xff424788ac8623 0x12c420f84410d6e 0xd161af858d09ce 0x4e2c680131159) (w 0xfdc0188313081d 0x22bc1c787fb07a6 0x27dc24743138672 0x4c189861d09ae)) (q (w 0x17e42c684e70962 0x170a009c34506be 0x1122189c76b1476 0xd1434d8013088a) (w 0xdc34f80090ae6 0xd14091845a868b 0x1a7c004857306be 0x25f421f4009806e))) (q (q (w 0x163425884750832 0xc4a01bc35f09ce 0x2401b84e70962 0x10441d784248247) (w 0x25f4160843f0afe 0x48c35286b10b0e 0xdc00984450cb2 0x17e43a4835f04b6)) (q (w 0x12c4004847509ce 0x1e9a009c6970b1a 0x153c181850b0ef6 0x1a8c1f489e3093e) (w 0x12c43df85870a72 0x14b434b86a50d2a 0x48e41785a0806f 0x1d9418f87990d45)))) (q (q (q (w 0x161c091850b0982 0xd0c52182570f7e 0x11d401b84db09ba 0x1a542c684b10012) (w 0x48e34b86a50026 0x142c4a781c505e5 0x150435183e90a9e 0x1a54258852d0a72)) (q (w 0x71609185830026 0x16dc1fd82571485 0x12c426e800908ea 0x163424a8123038a) (w 0x110c1c284888247 0x16e409c85f50a56 0x77410b800908ea 0x137450181230d36))) (q (q (w 0x1a6c2dd858d0962 0x18450041c58246 0x1a8c1bb837907da 0x77411f824f04b2) (w 0xd0c26e8a030d2a 0xea401d837f09b6 0x71426084c3063e 0x163425884db0026)) (q (w 0x77412b85b48077 0x280c26e803b0ad6 0x1634258800908ea 0x3d4357840c8077) (w 0x12242558385057a 0x28ec09c84430326 0x1a9417586710a72 0x11d434b85870b06))))) (q (q (q (q (w 0x1a6c00984b10012 0x130a0e2c03b0246 0x122407a8235006a 0x14e409c84430326) (w 0x1a6c258800908ea 0x167c0e2803b0246 0xc4434b82eb0ce2 0x251201ac1230d36)) (q (w 0x65c26384ab063e 0x122432083430386 0x1a8c22185050b1e 0x71401a85390272) (w 0x48c34d803b0a5a 0x1634258800908ea 0x12aa01ac0130d2a 0x65c24487db1072))) (q (q (w 0x2423a81390886 0xee01a84e50b1a 0x19c4413847f0f69 0x5c40cb81910d36) (w 0x1e0c35141238d22 0x4c34a803509ca 0xa8c3a341c582fe 0x11742c0878d029e)) (q (w 0x20e437384190b36 0x110c12e84890956 0x11d409181c50d36 0x1a8c2c684b10012) (w 0x1a6a0a7c03509ca 0x1a5432c813902f2 0x53c0fb41c58026 0xd427286a3038a)))) (q (q (q (w 0x71649d86a2829f 0x65c1b489030d5d 0xee09c803b0886 0x4e624480f50d5d) (w 0x17642a783cf1429 0x16bc4b8807b0a16 0x10fc35285790822 0x1af41b482d105c2)) (q (w 0x34409b890308a2 0x19c42c684750d22 0x4de1f486971256 0x1f603e811f027d) (w 0x1f1448586a7087d 0x4dc03e8557027e 0x163423a81230272 0xfa434b892b0ce2))) (q (q (w 0x5e432c41238d46 0x190401d869b0246 0xaf44958671038a 0xd42728009029e) (w 0x4e34b80130d2a 0xec091c9610d35 0x71433882e10c82 0x160c15e892b0d4a)) (q (w 0xd427280130b0e 0x1cb433840138d2e 0xee2218a30806b 0x4de19083e306ed) (w 0x4e60c7826d0611 0x1fda0a7c2c7060d 0xc41c78393145e 0x10642bd856f098e)))))) (q (q (q (q (q (w 0x63c18441798672 0xff432089f50d36 0x10c20fbc6a30ff6 0x1aea10bc525046e) (w 0x1a942df8185070a 0x15ec1ad87f7042e 0x13c40fb86a30672 0x4c20c856f02f2)) (q (w 0x19644da8640842f 0x3fc030808b010e 0x7dc10b84370716 0x11d419c817909e2) (w 0x277a0bcc4190012 0x297c0978a5104da 0x19640bb88310612 0xd8421b80ff023e))) (q (q (w 0x106c0bc831b007e 0x2423a86970d22 0xd4352417986de 0xb0404e8681127a) (w 0x1a5c348811d0cb2 0x91c34d403581fe 0xc2c46986a50e0a 0x24e416882f90c82)) (q (w 0x39403081c30d6a 0x4ac097867101a2 0x19640048177127a 0xd0c07f80130d2e) (w 0xd430e8339086a 0x11d40bc805b0e7e 0xaba0fbc58b0012 0x166c22e815f0dae)))) (q (q (q (w 0x70c219809f0b86 0xce400484750b0e 0x3fc41d80f50e72 0x1cfc01a861d0116) (w 0x2423a858b00b6 0xaba04fc17903ee 0xc1c15a82d1050e 0x28a42c381c301f2)) (q (w 0x7dc04f867102ea 0x162c02d80350c3a 0x11d40bc873f01fe 0x21e432c40358012) (w 0xd422284410d36 0x27e2db86a480b7 0x57e1f283ad0d46 0x108c097856114b9))) (q (q (w 0x38c314830f1042 0x57c1ca861314b6 0x12cc348847900b6 0x1a6c0c6836f0012) (w 0x1a5c22286590882 0x16e009869f006a 0xd4220847f0d35 0x21f201ac05b0012)) (q (w 0x13fc117807b0a8a 0x25fc3d2850310fe 0x12cc34882e10f7e 0x16e34a86970d4a) (w 0x11e4097c17f0435 0x5e6352869102bf 0x21e41a7801f0a31 0x17ec1be8429082e))))) (q (q (q (q (w 0xc8403d83e3026e 0x4dc0378178826f 0x1a7c00486a500b6 0x1a5c01a86950026) (w 0x5e603786a280b7 0x16c34a81f78b6e 0x16e004847f006a 0x161c26085bb09fd)) (q (w 0x16942d082e10a16 0x16c34d85b90d4a 0xc7c10bc0350026 0x134447b855b095a) (w 0xd434a80130d3e 0x8de00483cb079e 0x8fe02d87050d35 0x196428c825d1055))) (q (q (w 0x70c2b380bd047e 0x142c10b84c5095a 0x22943ee831f064e 0x10542298451110e) (w 0x6145398155090a 0x8dc2dd86a309fe 0x16c34d85b90d4a 0x10ac00980350d2a)) (q (w 0x152c00486970d22 0x1b3c33840098d2e 0x70c26240138622 0x1b4444382e1063e) (w 0x14c428585151052 0x19044fa85050ffa 0x1a5c53988770d22 0x16e0e182ae806b)))) (q (q (q (w 0xaf42b4857505ea 0x1f04357803d0146 0x1a9434f84ff006a 0x187448183c308d2) (w 0x128c245836704ba 0x11842e185bb0d46 0x64c221800908ce 0x1a54009868f0d32)) (q (w 0x32c12c83d8806b 0xd9451d853f09c6 0x16ec25180350962 0x122c22183670b16) (w 0x11842e1868f0d32 0xd6004801308ce 0x2401ec4690a3d 0x4e00980350cb2))) (q (q (w 0xd63b980470e71 0xe72023c2e112c1 0xf7428d849904d2 0x178c2e285eb0c5a) (w 0x1ec4bf81b50bb6 0x15742c885930a06 0x3ac17084b30b4a 0x157c4c540bd8f26)) (q (w 0x1a4417085a5017a 0x4c34d86950d2e 0x32e0098122817b 0x4c34d81790d29) (w 0x115c364861c8247 0x11b40e1836b1406 0x139414a84c7006e 0x167c1ab869b0246)))))))) (q (q (q (q (q (q (q (w 0x161c32c80130012 0xfaa01bc4b1017a 0x48e23783a9076a 0xb440918589006d) (w 0x19040c880f70196 0x1a6c34a80bd0e8a 0x4c004859f08de 0x11fc09740378cb2)) (q (w 0x1a4409b80cb88f2 0x1a7c0ea89310d2e 0x167c34a80bd006e 0x1a4423e80130d36) (w 0x1a5c34a80130d36 0xdc0fb86a4806f 0x4e34a80130d36 0x296a01bc5b70d45))) (q (q (w 0x1ed205ec4290756 0xf1c2db86a308f2 0x11bc0c3849b093e 0x125400486910ce2) (w 0xd9c02d861c8247 0x1fdc2e187770aea 0x11ac17c858b088a 0x4c004857308c6)) (q (w 0x3a202dc0f70b0e 0x21dc23c89350172 0x16c3528a811232 0x1a4423a83c7092e) (w 0x48c009836f0966 0x23f202dc9310d2e 0x16c446d8309015a 0xf1c05e80d701c6)))) (q (q (q (w 0x16c32c818d0936 0x1a5c009836f0d22 0x11ac3fb405b952e 0x155c35282c9086e) (w 0x2432c8047088a 0x15cc02d81230026 0x2b407280bc815b 0x11d40bf849f078e)) (q (w 0x16e498805b0d2e 0x1a5c33881111185 0x11842e140ad8b3e 0x16c34d800908ce) (w 0x117c21e85c281d3 0x5cc35280ff08ca 0x2433889cf015a 0x1a3c34c86970cb2))) (q (q (w 0xf4009805b0d36 0x196402d869b0012 0x187419c8950807b 0x48e1fa843d023a) (w 0x119422f87af0b86 0xf43a784410012 0x1a3c34c805b0d36 0x48a09bc5f50026)) (q (w 0x119c23080e90fee 0x110401e874f026e 0x16c34d868f0d32 0x1a8a004c0090026) (w 0xe2c18f844b0b76 0xd9c08e861d0116 0x1fdc1fa843d0916 0x119c23086a50b86))))) (q (q (q (q (w 0x1114004869d08d2 0x12ac20281c48027 0x1e242e184870826 0x11141b7811d0c3a) (w 0x240c0c98013123e 0x26c412e861c8027 0x251c0c984450026 0x22fc4bf88f48027)) (q (w 0x5fc286889d109e 0x1e4445a85c2807b 0x25ac23a86410912 0x111446b86a30936) (w 0xaf41df405b86be 0x22e22280f50ece 0x18840ae82bd01ed 0xf4352808b0c3a))) (q (q (w 0x2434e86910d46 0x1d2c34b80130d36 0x1df41ff828481d3 0x1c0430384930af6) (w 0xd7c222868911ae 0x3a6074812389d6 0x243bb88e11155 0x151c0f14137888a)) (q (w 0x22c09b83430e82 0x1a7c34e850d0d4a 0x1a8c2c580130d36 0x5ce074800909f6) (w 0xe3c1b0890304f1 0x23ac18f8641011e 0x1114004869d09aa 0x10e20bcc0130d36)))) (q (q (q (w 0x4dc1b0861d0836 0x5cc35284750116 0x111434e81790a1a 0x13ec351858b0d3e) (w 0x1a92045c0e90012 0x22c07b83bf007a 0x2434e86910d46 0x22e34b80130d36)) (q (w 0x1a9443a80cb1261 0x1a7434880f7077e 0x1a6c00480e90d3e 0x22c2a286970026) (w 0x1e9c25b850281d3 0x27c09bc2e112fe 0x1a7434b808b01d2 0x23bc351408b8012))) (q (q (w 0x5ce29a84d281d3 0x1b2c2f786090c62 0x21ac41382f7093e 0x5e6091869f095e) (w 0x64432080e90a8a 0x1a5c348808b02e2 0xdbc21580090d3a 0x5e2045c0130d36)) (q (w 0x2434e86970d22 0x3a62a2836f0856 0x13ec321835b1161 0xf6c01e805b0d4a) (w 0x1a5c348817f093e 0x1a6c22280090d3a 0x22e351808b0026 0x127c36588cd10c1)))))) (q (q (q (q (q (w 0x1a7c25786970d22 0x48c0bcc0090d3a 0x15141b7817f01d2 0x4c34d808b01d3) (w 0x5e444b80ca8027 0x126c23a86890d3e 0x1a440c6854506de 0xe840098659013e)) (q (w 0x1e4427d88b08117 0x119c23081810fee 0x1234220808b0012 0x12ac4fa81fa813f) (w 0x22c351809f0c0a 0x1a9204fc48d0882 0x101c4fa85b9112a 0x2434e809f07b6))) (q (q (w 0x1a6a04fc08b0d46 0x4c32c809f10f2 0x344157412387b6 0x134c2a381a082f3) (w 0x18a435a860d0346 0x127c52d86ab01a2 0x12bc30888170d22 0x634004869d0d2e)) (q (w 0xf0c1b7842b0cb2 0x1d541618300830b 0x19040518269104e 0x25ac1ec814f10c6) (w 0x61434f87ad0a7e 0x1a8c40b81230d22 0x27c34d818d0116 0xd6c1e180130cb2)))) (q (q (q (w 0x28c35582f88147 0x1a8c34b88170786 0x27c34d818d0116 0x27a2051c0130cb2) (w 0x394177418585a2 0x63434b80090d3a 0x87410c88848387 0x34043839b02a6)) (q (w 0x8e40e38529001e 0xbbc06886b502d6 0x25ac2d78641133e 0x28c32181850b0a) (w 0x1a5c0c6869d0b2e 0x1a6c09180090386 0x196404586a3013e 0xf435287b30026))) (q (q (w 0x1a4404f869b031a 0x196434b80090d3a 0x4e04586a30026 0x11401284170a31) (w 0x1e1c2f286db06ee 0x1a6c1f48815122a 0x1a5c17c85851386 0x1a7434a84c902aa)) (q (w 0x5f403b403d8012 0x2c30985d311ee 0x245407280db0442 0xddc022850f110e) (w 0x3ac0d8400b87d2 0x1a6c40a800b010f 0x1a942cb803d0b72 0x1324348850b0a1a))))) (q (q (q (q (w 0x1a7400986950d2e 0x1a5434b85ff0012 0x2e004869d0026 0xda01ec2d112c1) (w 0x23dc0db40378016 0x940d985db0bd6 0x21d421485e505ca 0xdc35281370f4e)) (q (w 0x1a742648691110e 0x1a5c00986950012 0x22e2de86a4806f 0x1a5c2dc88750d49) (w 0xdc34d80090d3a 0xb8420a8868813f 0x21a2051c81b084e 0xa6421184150f4a))) (q (q (w 0x10a2051c22f0146 0xe542f188d9004a 0xcb453480a3110e 0x1a5c34884af09aa) (w 0x2434e84c90d2a 0x48e04f80130016 0x8409bc35911c9 0x178c30488d90002)) (q (w 0x264420a83950bde 0xf1447240018ac2 0x10c15b415386fa 0x6cc2ed85c10082) (w 0x8bc00081530042 0x158420b89910972 0x10ac34b86910aca 0x2434e84c90d2a)))) (q (q (q (w 0x108c0098123013e 0x2434e84c90d2e 0xb843d340418026 0x1a742648697013f) (w 0x22c02080130012 0xdc34d800b0d46 0x21a2005c6970a96 0x1794443822f0bf6)) (q (w 0x17fc24f83dd07c6 0x1a7434886950992 0x19c40c386970012 0x3a432c40138016) (w 0x4c2db86a5015a 0x2c2a285bb0d36 0x1de2009c68f0d32 0x286c18f83431296))) (q (q (w 0x1a5c34f84fb0726 0xf6c35180090d3a 0x1a64222808f0026 0x190417e805b0d1e) (w 0xfa41f783e10d2a 0x19c434b8187093e 0x1a8c34786990016 0x44420e40378026)) (q (w 0x2c004869d0d4a 0x1a6c2dc80130d46 0x100c01d4009806e 0x230403485f08017) (w 0x10c02588e48027 0xee0f38152806f 0xd32020c2d30f01 0x1072021c8c10512))))))) (q (q (q (q (q (q (w 0x1104302405b85c2 0x19940c0865f091a 0x1d5441183c307be 0x9dc134863d0be6) (w 0x230430d85510a9e 0xb4435940698a8a 0x2b61c087b88117 0x3a624d83810475)) (q (w 0x11428c41118a2e 0x7e1be8377003e 0x116081810d0b81 0x1c92091c35f1011) (w 0x844004416b85be 0xedc1d9838a82fb 0x15b42be82aa830b 0x6de38987068363))) (q (q (w 0x172c16d82ed0be1 0x6fc00440d981b2 0xaaa0e1c707037f 0xab20e2c56f0afe) (w 0x14da0e3c0f10526 0x1d6421d40f181e2 0x1440e2843a83ab 0x22028c11f028a)) (q (w 0x834004407f80fe 0x11143a58636838b 0x3ee07d82ae83c7 0x1624303835f1495) (w 0x40c08689de83cf 0x3ca086c12b0262 0x19920fbc16d0b76 0x16aa106c17f02ee)))) (q (q (q (w 0x5fc349421182fe 0x18f40c6864c842f 0x6240c786648433 0x230404e86f88313) (w 0x12442498508831f 0x20dc4298754843b 0x2211bc17f05ba 0x16dc1e0423989ee)) (q (w 0xa64213423b8c66 0x18ac25f851d060e 0x13f445d860f10d2 0xa240d78325110e) (w 0x91e20283fc847f 0x862024c48d0091 0x64424141898312 0x96624987908433))) (q (q (w 0xb6213bc5850f8d 0x162c14b4279888a 0x31e22280c6852b 0xa2a14bc2e10539) (w 0x8ac05c42138426 0x8e07180228173 0x22115c4af0c21 0x6e4004427f84fe)) (q (w 0xa2e27980088373 0x2214ec4e90011 0x13b400442a389ea 0xb1e2778008856f) (w 0x22140c2810011 0x9ec004427d84fa 0x236046800884f7 0x22048c0910011))))) (q (q (q (q (w 0x22400440938126 0x6f60de80088113 0x220ebc1d70011 0x76c00441d983b2) (w 0x6ee0dd800883b7 0x220e0c1c10011 0x7fc00441f983f2 0x7ce0f9800883ff)) (q (w 0x2215dc2bb0011 0x81c00442098412 0x83e1078008840f 0x772004c20b0011) (w 0x78416041dd83c2 0xb060f085008417 0x9d20f0c1e10579 0x273421442758a8a))) (q (q (w 0xc1c1148a5e857b 0x26b453042d98612 0x162c3f389e50b16 0xb6e1cf83a50732) (w 0x271a0bcc1a302f1 0xc6c18c844d0242 0x85c27e80ca85bf 0xb7c22189e51262)) (q (w 0xe941cc888b061a 0x189c31d823b073e 0xf0427884e505b6 0x1104123838885b7) (w 0x161c0df84c685bf 0x1c64097863a85db 0x127c1f183dd104e 0xf04445830d02fe)))) (q (q (q (w 0x10d217ec3190476 0x162c02489c7149e 0xbf434980498856 0xbf61cc831b0632) (w 0xe6418d83190091 0x18bc03189e48093 0xc3417e862705be 0xc6411d83171116)) (q (w 0xb6c1cf83a50732 0x1e2c04043018cba 0xb7c22289e5042e 0xc6418b82fd0c4e) (w 0xb6c1cf83a50732 0x24c1c740818602 0xc6c2e74217888a 0xf0411c82170cba))) (q (q (w 0x162c18b83190c4e 0xe34030849b08ea 0xb7c4f2849f07b6 0x8e41cc839f074a) (w 0xc5c18c86270782 0x8e4048868685b7 0x640c582da85fb 0x279410b865d05fa)) (q (w 0xc5c313823905be 0xe941cc83190782 0x29a40514019873e 0x11144d684348147) (w 0xc6c08286390b16 0x7720c5c62f0632 0x62c31341dd84ae 0xb6e14582ec842f)))))) (q (q (q (q (q (w 0x18bc44f87130031 0xe7c1d283990476 0xc7416d86230576 0xf0216fc3c1062e) (w 0x242400f42ed8b76 0x6b405f82e701da 0x21b448a87870f4e 0x2fe43a83250bca)) (q (w 0xc341768693042e 0xb7c092823b0c5e 0x6b6082863881db 0x3b431182178102) (w 0x85c31740ed8c5e 0xba43b942178c46 0x85c0d585c90a06 0x85e076862f0476))) (q (q (w 0x17943d382991229 0x640408623064a 0x3b431781ad0476 0x6ac3cb40ed842e) (w 0x188a0d5c0ed0cba 0x136a0d5c1ab0102 0xc741e085390632 0x1e5c25b8428842f)) (q (w 0xc9400c429981ca 0x197435482990972 0x20431181ab01da 0xf0415b82168033) (w 0x6600c862e8357 0x6b210bc5890355 0x1200cc62f0032 0x1a4c21580190102)))) (q (q (q (w 0x206076865d0092 0x8ac0cd85c714a5 0x18ec2c681aa8533 0x63417780d70532) (w 0x20416d862311ba 0xc7418b83c1061a 0x124349862f0032 0x20611d80ed0cba)) (q (w 0x6b631781ab835a 0x24a0c4c1890261 0x50e0a1814103c2 0x7860e083390e79) (w 0x8ee04982390721 0x193216dc2dd13e1 0x50a16fc1911276 0x52c06742e98aae))) (q (q (w 0x1fdc53689e4819f 0x76c270414b8592 0xee405a42ed86c6 0xa04107839300aa) (w 0x66420083970472 0x2d6049814b028e 0x3e4099857f03a9 0x75607882a70552)) (q (w 0x1a2a140c9270cf5 0x52415382fd82e2 0xc0607c81bd0576 0x46e068811b0501) (w 0xa9a140c1131311 0x1d62185c0f9037a 0x77c0e2430d8836 0x9c3a941df82fa))))) (q (q (q (q (w 0x71c0d640278052 0x7fe03f808903fe 0x2202108c2110611 0xb943c0430f945a) (w 0x5e44c8431185ae 0xe0c22d41799342 0x1419e43138592 0x8e429c82ec862f)) (q (w 0x88c0dc817c85db 0x14f2027c1d7009e 0x1e7a18cc2b703b2 0x9c4504431d839e) (w 0x1584054407380e6 0x1d4096842502a2 0xa2c0df84c48153 0x1234476895e8643))) (q (q (w 0x28ac38b43278b16 0x82219cc6f90cde 0x440d6404f809e 0x263a008c017002a) (w 0x13f441380158c1e 0x90200bc17f0702 0x8260dd809b04fe 0x160c29381bb0985)) (q (w 0x1fc04480188377 0x1b7c23e86ec8033 0x11f419e42418d86 0xe521a2c6d90dd6) (w 0x20dc1ca434d93a2 0x231c4b088270702 0xd3e27e82891182 0x23041a780170e35)))) (q (q (q (w 0x8de1698236802f 0xc1c4638817104e 0x5c37286e9069f 0x5e0bf82891182) (w 0xd5e36e806f0ded 0x3ac013c0270851 0x16542a6837c81d7 0xc14524832502a6)) (q (w 0xd4c03b821302de 0x17442ed85ed131e 0x44c2e085c70b96 0x24ec0e9873905b6) (w 0x3ac46388c10ee6 0x44c4f0416f8512 0x1ce416d82e100b6 0x1c343b9816f03a6))) (q (q (w 0x5c37787090dc2 0x5e14481251182 0x81c10781bf09f1 0x159430f84228427) (w 0x72415c82b30226 0x20401f807f0426 0x984168830b01e2 0x24d44b088270702)) (q (w 0xcf42c282bb02fe 0x32c38d4081824a 0x24c427e849f07d2 0x206460808102fe) (w 0x205430780210651 0x264428788f3110e 0x1bf42578a49064a 0x20437f8703016e))))))))) (q (q (q (q (q (q (q (q (w 0x20608282bb1182 0x23fc2b182f70ea9 0xc1c10981c90566 0x209c2ec826104de) (w 0x23040bf8935102e 0xaec49d8647011a 0xd5c04086e90dca 0x70c1544081802e)) (q (w 0xa1c2b1856502f2 0x98410981c90566 0x1b84183830905a2 0x1f4185869282f3) (w 0x19ec07b82f90e5a 0x16140bc817102ea 0x23453186fb0576 0x1f6386893b0c9a))) (q (q (w 0x4fc15680ff0dad 0x161c0df82df01ee 0xc36787070cf6 0x1934046807d00f2) (w 0x1b8438682bb1276 0x5e00b80810dde 0x1e0a03ec92f0cc1 0x19b2040c017041a)) (q (w 0x5c460808108fa 0x230408482d88103 0x70e07189d682f3 0x197c109c18d02f1) (w 0x297a040c0170102 0x230449a810904de 0x198437b8109831a 0x20600b8081055b)))) (q (q (q (w 0xb6610681790cc9 0x1b9200bc0170102 0x2b41a940818196 0x1bac38e88c712c2) (w 0x32e460828912f2 0x19fc38881bf0e41 0x17cc12183090ed2 0xca615d88c107ce)) (q (w 0xb9c19487130101 0x126c43b83c7060e 0x1e45408919093e 0x15142db80cb0576) (w 0xc82040c8c1002e 0x1bf2065c50b063e 0x5fc04043218e26 0x90612086628103))) (q (q (w 0x19ba194c5b7002d 0x1bac460897908fa 0x15a1abc20d12f2 0x1ccc07088c713ce) (w 0x19bc38e875706f6 0x15e14488c112f2 0x15c0c680470cdd 0xca4040835680af)) (q (w 0x2294065866686af 0x19a4097886d110e 0x23042a280630a8a 0x127c24d83c71502) (w 0x38c14c82048197 0x35e44388a501ae 0x1b9432f812f14b6 0x127c24d83c70196))))) (q (q (q (q (w 0x23042a28a811232 0xca41ab8345041a 0x6b2040c081002e 0x9f4027817d0112) (w 0xa2c07b872105e2 0x6fc15d8587038e 0x32e46a8306809f 0x66c43b89190221)) (q (w 0x32c02786f1095e 0x1be4023817f0d7e 0x1b7437980170652 0xe1c37640e38102) (w 0x81610986608223 0x1c3a040c08101c6 0x74c02140e38b6e 0xb8425980438ee6))) (q (q (w 0x29220e9c79301b6 0xc9443a84af0146 0x38c4ac81d30e0e 0x19ea051c6c70a8a) (w 0x6dc027c04f0d9e 0x28c15d85b700f2 0x1b1c04e40a38e12 0x28c2db870f0cca)) (q (w 0x5c04086ef0dc2 0x16e40b78722802f 0x1c72040c017024a 0x5c04080a38b72) (w 0x5be2ab81408103 0x1e4c068897902e2 0x6de12e84430032 0x1e4c0e9c0db0085)))) (q (q (q (w 0x1c0c48e841d0427 0x5c08282e1036e 0x3440b740818102 0x9f600c84430d7a) (w 0xdec39789850cd5 0x12cc2dc866f01d6 0xa2c2dc83388517 0x5c0518289118e)) (q (w 0x16e414140a38102 0x9a429985528517 0x176c2f585c507be 0xa5c150822f036a) (w 0x1e3c53980e506f6 0x21fc460871b0cd2 0x264c02141b585c2 0xb843c980db033a))) (q (q (w 0x28c1708763036a 0x26dc47940438102 0x28e2dc86ea8103 0x1b7c12e819304f9) (w 0xb841758675020a 0x6d43cd865e836b 0x10e00b80430146 0x5e2051c5b900f1)) (q (w 0x28c2d1817782ee 0x6d615d80b682f3 0x8be0218179002d 0x27b40a480890091) (w 0xaec22180f70326 0x2c4ad850884fb 0x110c49d85210c7e 0x3443b683268017)))))) (q (q (q (q (q (w 0x2c2388a71072e 0x110c2cf867d037e 0x97413e82bb052a 0x51a14bc6cf091a) (w 0x12408f807f094a 0xb44173830b0016 0xa542218993052e 0x123412e827d0576)) (q (w 0x12636786828017 0xc005880b052d 0x97415d827d0092 0x1234117859f0086) (w 0x156c479400b802e 0xc142d28877069a 0x19b453986691182 0x232406c407f90fe))) (q (q (w 0x39c2af855b118e 0x1a6452806881b3 0x3cc040803f1381 0x1584479403f81a2) (w 0x17c444384230c1e 0xa1c2b888c7063e 0x195c034803f055e 0xb4417282e705ae)) (q (w 0x6fc2c38a7300fe 0x19b433489930cce 0x230404e403f9182 0x261c1eb813080ff) (w 0x176453d85f10bda 0x2040a840e79182 0x74415c40818142 0x39c4608081024e)))) (q (q (q (w 0x20617282d7106a 0x10c005807f007d 0x250c331400b845e 0x1c0c4c986fd036a) (w 0x6d43318081020a 0x1c0c48e89930dfa 0x10c082822f0016 0xfe1ba84268017)) (q (w 0x97413e87250ce9 0x197a040c6df091a 0x41402180811286 0x2032040c00b002e) (w 0x123412e80a304fa 0x39e0bb865e8143 0x2c36f80810142 0x2e00b81050086))) (q (q (w 0x3442ab89630281 0x97422180190d7a 0x2064a186608087 0x16e437c40438086) (w 0x10e02182e10143 0x97413e87250ced 0x5c0058043091a 0x2352040c00b0102)) (q (w 0x123412e80a304fa 0x198403f80a08147 0x5c02180810146 0x1fb436e407f8016) (w 0x2c03f86ed0de6 0x17da005c0170b76 0xd4113822103ea 0x5e4ac82e1060a))))) (q (q (q (q (w 0x198a03fc1770679 0x884013408182ee 0x30c0ae818a804f 0x253a051c4450ece) (w 0x15bc28480c3830a 0x1d6421b843b0926 0x3d40b081630592 0x11142c5813301de)) (q (w 0x4cc2ab81448267 0x54605184450267 0x6440a8893b0ca9 0x4cc39141518146) (w 0x5c4222897902a2 0x8dc18340a38146 0x5fc099c827102e 0x30a0b0c8c102a3))) (q (q (w 0x124c2b785090c86 0x1d6416884370876 0x3bc07a86bd0592 0x11142c580d1026a) (w 0xa2446381608187 0x30c07f821e81df 0x3bc02387230e72 0x3be00580930146)) (q (w 0x5c44608289069d 0x17b401385ca826b 0xc1c08982d306a6 0x194c09c8739006a) (w 0xa2446088c7026a 0x9e077819102e2 0x4ca077c557043d 0x30c07781710bb2)))) (q (q (q (w 0x9c38d80470e3a 0x230400580930146 0x19fc4638150804f 0xa24460892b0d06) (w 0x30c3874027804e 0x34408d879302ba 0x24ac33d82df05d2 0x111404980270e1a)) (q (w 0x50a013c2890016 0x2407f81a31352 0x1dcc13087390392 0x28e2228093126a) (w 0x2416981a304a5 0x9b401a83070392 0x195449a877304c2 0x231c05181710322))) (q (q (w 0x230404980470e3a 0x28e11c85b70512 0x24ac02385b70d09 0x28e013800b0146) (w 0x38c46380170f25 0x9c2a280a30e12 0x5200bc2891182 0x209c4608817107e)) (q (w 0x277c43585f0802b 0x279c08380230b96 0xdec39988310262 0x230400a866d033a) (w 0x16dc02b402382fe 0x9e005836f0046 0x15e46081fd0255 0x5c013892f0cc9))))))) (q (q (q (q (q (q (w 0x195407f834a802f 0xe9c391893b0e72 0x16e424686bd0f26 0x1a140c980ee804f) (w 0x5c407740a38b72 0x9c06880a312f2 0x2c00b85bb1256 0x16c1708212804f)) (q (w 0x16e4334866d0cde 0x5c44bc40a3925e 0x9c2dd80a281df 0x258c10f4017802e) (w 0x9e2ab86bd01a2 0x11140a380c30285 0x30e49d86488147 0x28e37b80a30322))) (q (q (w 0x9c05182e10df1 0x24c2ab816b0cee 0x17b406a80568147 0x27a416e82d31196) (w 0x63414485d901c2 0x2c37b80a30cc2 0x5c37786f30d7e 0xb842db86f880af)) (q (w 0x25e437c4027804e 0x9c330818d0b6e 0x5c00586ef00ae 0x5200bc0170086) (w 0x1bec381801582fe 0x18d40b94027820a 0x15e2db82828087 0x1bec013896105c2)))) (q (q (q (w 0x1af2051c017020a 0xb8414540d583a6 0x16c14540d581aa 0x1c0c48e80d501c3) (w 0x5c05185bb020a 0x35629382088147 0x32e33b81870195 0x5c083c73b0dd9)) (q (w 0x93c17940178146 0x6fc0be81d5038a 0x111404985850546 0x1440d540a38576) (w 0x3dc17c872d0616 0x87442d412b8576 0x354111825704b6 0xa8c0df8009132e))) (q (q (w 0x230a06ac0910b2e 0xeb40af413385ce 0x4d624f849b078e 0x4740ef81bd0355) (w 0x4ba09cc2bb023e 0xeb448c80bd01ae 0x68206bc49b078e 0x68c25784d30a92)) (q (w 0x184c0ea867d0c16 0x209c41f82d10ffe 0x4141b78935060e 0x205c2c284451182) (w 0x4ac2a2827902e2 0xaec13c80a3088a 0x1f94196412f8a8a 0x52c0d187590802))))) (q (q (q (q (w 0xb4408081d501e2 0x162c39281990602 0xaec13c84450126 0x4ac09787070cf6) (w 0x9e40518585088a 0x4be2c585450576 0x209c0a1c83f0ffd 0x1c2433f8151902e)) (q (w 0x9e40958171025e 0x2c22280790576 0x1514460858b002e 0x4c4010810c825f) (w 0x152425c415d9182 0xd54257832f09a2 0x44c08b86670b9a 0x182c16182c501aa))) (q (q (w 0xe5430987550cae 0x9a440b82d10ffe 0x20fc31e82610452 0x24d40bf8307104e) (w 0x2304082836f02ee 0x4bc005896b0a8a 0xb6400b807f002e 0x5dc33440d5825e)) (q (w 0x211a06ac12f01aa 0x9e40b885d9117e 0x21dc2a288c10576 0x21dc460829e825f) (w 0x57e097836f041a 0x213401487f504a9 0x17645294161895e 0x19a40d9818d0bbe)))) (q (q (q (w 0x58444e802905ca 0x57c427850d0b4e 0x662097c877025e 0xb7c0a58361143a) (w 0xaec13c813903be 0xa8c2a28093088a 0x52e09782d9037e 0x10bc0d081610b4d)) (q (w 0x1c240a587070a1a 0x5c00580d5025e 0xaec051827881ab 0x4be0bb866c8147) (w 0x162c2db87150146 0x1b2c437414b80fe 0xbdc0538827093e 0x9e409581710332))) (q (q (w 0x162c1b784450576 0x29e2db871b095e 0x215c15e842105dd 0x29c097412b946a) (w 0x4aa053c14b0b6e 0x8ac0cd88c10306 0xcf44f484af031a 0x29e0a580a70e3a)) (q (w 0x5f40b882d113b5 0x111415d827903aa 0xa8c0df85870126 0x21f2095c7150cda) (w 0x24643d083c708a2 0x344540849b093e 0x4e40a3814502e2 0x230404984450576)))))) (q (q (q (q (q (w 0x83446081348297 0x4ac11c814b0cd2 0x86a095c1770b16 0x9e40b882f7104e) (w 0x1c6c33684af0576 0xc3439f413590ea 0xaec09c830b086e 0x10a0a5c093088a)) (q (w 0x66c52985f30c16 0xb440a58669095e 0x246423a83c7060e 0x4141b7849b093e) (w 0x230409a823910ee 0xaec09c81468087 0x5c41068093088a 0x230409a82390086))) (q (q (w 0x10e05381770256 0x4e40a280f70169 0x8e404984450576 0x354021870d05b2) (w 0x26e2021c0170016 0x3dc17d40a78656 0x1ffc1a68679058a 0x1b0c49a8307104e)) (q (w 0x29c15d82f7020a 0x192c0da86fd095e 0x5fc08286fb12d6 0x1e8205ac1050df6) (w 0x356128850d01a2 0x2c04080930169 0x10c08286ff002e 0x72447f86c4816b)))) (q (q (q (w 0xc1c0be820f0346 0x1b0c49a882704c2 0x1bec0cd82f7020a 0x6d437e84af0576) (w 0x5fc08286ff020a 0x8e437d80170126 0x41402180b50e06 0x15c381412b8016)) (q (w 0x35c43c4135820a 0x4ac331818d026a 0x1bfc36186fb016a 0x414005836f0086) (w 0x24ec36785208087 0x151415d8279016b 0xe4423080a481af 0x101c0488605032a))) (q (q (w 0x24ec31e40a58882 0x29c2095c2a3014a 0x3663d582e701b2 0x14342178a1100d1) (w 0x195c095866710ea 0x123406b866901b2 0x16e4005833d1182 0x1552034c0170086)) (q (w 0x35e45283c907aa 0x122034c17700d1 0x1234336825d04fa 0x5c2dc833d0b76) (w 0x1b5404e872281b3 0x1a42dc80d90b76 0x13642d340698086 0x4ae0c9872a81b3))))) (q (q (q (q (w 0x16e4141850d01b1 0x4ac08281b50dfa 0x36622380930576 0x1a404081050bc2) (w 0x5c00581050086 0x7140eb81de8087 0x1a604982bb0e42 0x198209ac09d0a85)) (q (w 0x6fc03481398212 0x1bdc00b800b0546 0x6b20a3c0430dde 0x3dc18580f100a2) (w 0xbe42c284450576 0x162c00b800b0272 0x9e2028c0430dee 0x198209cc2bb0322))) (q (q (w 0x192409c814b813a 0x14437c850d11d6 0x5c00581470de2 0x10c37786f70d7e) (w 0x153c25687ce80a3 0x4e61f0852f05ee 0x55c0ad826f012d 0x25e0c38817134a)) (q (w 0x4c4086801d02b1 0xabc14388ca803b 0x7406880d301ba 0x25c16882e305aa) (w 0x61c2ec8a070baa 0x4e43ff849b08aa 0x28c330881712d6 0x1afc1b782a3037e)))) (q (q (q (w 0x762c281870dee 0xc7c02f80af0715 0x47c45587b103e6 0x75407687590346) (w 0x1c9418082d101e2 0x111415d82790332 0x19dc00e85850126 0x2c2c586ef00a2)) (q (w 0x17e02186f3002e 0x20f4098815d0661 0x17c330896b0456 0x1bc40cd8a070c06) (w 0x5c005836f003a 0x1bcc37b858b0d7e 0x1bbc0288677030e 0x32c37c401d8086))) (q (q (w 0x1bbc028801d00bf 0x65c061401d8086 0x1bdc00b82bb04f2 0x14600e800b0086) (w 0x1bdc15180a50185 0xb941478936812f 0xa44a1884b11b6 0x24343fa84bb085e)) (q (w 0x25c37884af0a1a 0x1bdc37c848d0d7e 0x19dc46a8724812f 0x1be40288661012e) (w 0x1bcc005801d0b72 0x474076401d8086 0x1a40a281bd023e 0x24c22282bb01ee)))))))) (q (q (q (q (q (q (w 0x5c00e8239040a 0x1be406580430016 0x1bbc021801d0b6e 0x7600e85bb0086) (w 0x14637683870ddd 0x4aa034c01d0086 0x25e22380930576 0x25c051c1770cc1)) (q (w 0x10c00b800b00d2 0x1ffc0c38916814b 0x1bbc0c38351102e 0x1bdc00e86ed0d7e) (w 0x10c05286770de6 0x19dc36780a0803b 0x76021801d014a 0x1760e2805d03bd))) (q (q (w 0x1740d181bf0f61 0x111c4b6823b063e 0x10c3798069080a 0x2c049801d0472) (w 0x10c05180170576 0x1c540bf823e8017 0x4da00bc0150dd2 0x17444e4807707be)) (q (w 0x17342e085e70c1a 0x24ec01b87390226 0x1c3400ec0870ee6 0x5a01bc6e10e0e) (w 0x133401b829d008e 0x5e460829d0856 0x137426f836904bd 0x53c32d403780aa)))) (q (q (q (w 0x24d44b08245006a 0x1334021c77302fe 0x160c3e740558016 0x4fc387855103f2) (w 0x102c08d82e104d2 0x14b41b489e10f6e 0x137c07f8113011a 0x1ce401a864d09ba)) (q (w 0x1dcc49d81c905b6 0xb7c14484cd006e 0x28ec25884b30e1a 0x24ac33d85890962) (w 0x17400e870680bb 0x15437086650e1a 0x230400584cd002e 0xac200bc1770856))) (q (q (w 0x5c1b68017002a 0x15bc19d84c6802f 0x7042ab88030592 0x278202ec4430912) (w 0xea40b38225006a 0x36c0d18235098a 0x1e4c4ac82e101a2 0x16e40c0866f01de)) (q (w 0x5c144892b0cae 0x2c14e84b31182 0x28ec00b848d00ba 0xd600584b1053a) (w 0x16e33e805b0d09 0x16c0c980f502dd 0x12242dc80191256 0x66246825d0886))))) (q (q (q (q (w 0x6432f801d0ccd 0x664608105099a 0x16e4192809f0e45 0xd400c86e90e2a) (w 0x6634080170016 0xa742dc87bf0505 0x7600c80170016 0x7401ac0e10df9)) (q (w 0x5c08280190e06 0x85c0e0806c802f 0x4411184190b32 0xb1c3b585830376) (w 0x1d240ec81db0962 0x9643af85088033 0xb1c049844511ae 0x8c332401d86be))) (q (q (w 0x622011c01d06de 0x1dca02dc0610122 0x16c0e2805d8392 0x39416387530346) (w 0x5c00e82bf0046 0xc6a011c0270016 0x1fe4267841b08b2 0x110420f835f0246)) (q (w 0xcd44a6889e804f 0x85c26280c9018a 0x64c0f082350282 0xccc06881a30302) (w 0x24c49487930536 0x16e414182e10512 0x9c22384b106ba 0x2c00b82c70046)))) (q (q (q (w 0x162426f836300b7 0x5c00582c70962 0x1840ed805a80c3 0x9c38180350016) (w 0x4140058017058e 0x1e6c14140358046 0x2c16380270b72 0xb1c01380350cc6)) (q (w 0x8c082800b002e 0x5c02e871e802f 0x10c38740238016 0xd600584cd0b6e) (w 0x1b8438383250f4d 0x8c01a82e1008e 0x1742654023802e 0x2c00b85390046))) (q (q (w 0x78c46b83f6806b 0xadc0498445050a 0xd7c29c84cb05da 0x8c2021c6070af6) (w 0x8c1b7805705c2 0x16ec01a80170a8a 0x28dc3334017802e 0x9e16380268047)) (q (w 0x6e40f98085042d 0x1c9c18581b10522 0xbe407b82770e5a 0x16b415340358576) (w 0x12c40df84c30072 0x150450140478b0a 0xa440dc82170446 0x1cb4393830b0362)))))) (q (q (q (w 0x162417c80f704ee 0xd7400c405b8576 0x6616385890962 0x154401b83db0859) (w 0x253c285899f0a9e 0x24841ae852d0c86 0xbe42c282c70b12 0x1ca201bc0190122)) (q (w 0x130c263850b063e 0x17625881bf0b0e 0xc52023c29d008d 0x1b8c38a867d07d2) (w 0x19d40c3815080c3 0x23040d185e500d3 0x1e4023803500c2 0x2c00e80170576))) (q (q (w 0xfa4192810a80db 0x88c14882a8810b 0x191c13f827b05e6 0x16141038261010a) (w 0x85c179830a810b 0x71c04281db03b2 0x7fc2c4896b00da 0x11c01a80610b0a)) (w 0x7400b82bb00f2 0x22ec000406d8016 0xc940c384fd0846 0x42c6e90d06))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1137475493492223004383340240037940552171683880),(1,55615199897253658359308340),(2,8412152194057900466201),(3,1085494519158989007),(4,8560081975006121230376),(5,1884200),(8,14631420108),(9,180756776931144553109288796164),(10,7584096309),(11,5704687656),(12,9335092958719467135016),(14,8855477605105497481256),(15,198092471690860207566194122770),(17,68914380091244352195076120),(19,1040455223410761768),(21,981897982156251301),(22,544758906216522944908151144581),(26,626468088330759093544011857960),(27,344405636849659504829594179297640345665576),(28,73753035317191153793925269),(29,250089580524227990205176815653),(30,1548385),(31,3136315832235188191241),(32,163426523259972372121021202436),(33,8892371093252916584488),(34,1751936540608749572),(35,76473081517821627292090408),(36,131951865340016),(39,596756318203556694512416227368),(40,15034138708),(42,6509994024),(43,16174989436),(45,76473118420293332385562664),(46,70126220964803585795063848),(47,138548934877268),(48,8855464086057257828449),(49,4612190474917672140825),(50,22542136057863),(51,15089819498399343575065),(52,7379400253154607562818),(53,382828510462550021),(54,39881566234599010191381357128338546728),(55,7584096329),(56,454917444138770437),(57,56629748113425),(60,138548733771828),(61,46734747738185),(62,10201235509),(63,16912449588),(64,14362542166),(66,2676361675639429328006822371334020630260908072),(67,55531041890309),(68,84121834528808),(69,1022418281489211444),(72,110510650499112),(74,9298244506562213519399),(75,8301940143016330559528),(78,8389148697),(80,15100510292),(81,1245268),(83,508962289807433805),(84,31132976152890137733439508),(86,1824011180298485792),(88,7047444454062500708488),(90,1013398437113077873),(91,8449572657244570042420),(92,269901155030468521481902440497),(93,9076798001586788524070),(94,3136311326983541956628),(95,2535551293663981850755284316004376),(96,37936372719621),(99,72544072541028086879649945),(101,85770296369236),(102,14363025563),(103,7748474770410060284051),(106,6788964831207721967668),(107,2535581007549470672292516418928684),(108,557137702626050736867791765544),(111,382846103252607001),(113,132506184548448),(115,13423018056),(116,240183339905458355510675079200),(117,5704687621),(118,84122438516868),(120,9002857885865545457716),(121,1080950232232017972),(123,86321931657268),(124,84122639835188),(125,73751411773994998611091508),(126,85772108734599),(128,8265109703064537825376),(130,712789),(131,14361985077),(132,7584096281),(135,12684501033),(136,14362091604),(138,24192007454724),(145,1040455223410835657),(148,30829748429675369062522886),(151,16107372656),(153,68725181227033),(154,117657945743426),(157,563005484463398985),(158,68722496970784),(161,34155733477829326173110301),(165,83571273007170),(166,9224371956933029240979),(167,368672),(169,3726625152293264719880),(187,25),(188,15100510260),(189,66497856775238581174181940),(192,1080987620459790493),(193,436895897528541209),(199,16912121881),(207,53327991848980),(210,562979093835259945),(211,123315045795672892948226114),(212,46732801286149),(213,80273342496853),(215,55528894382125),(216,1022420481855356980),(217,10773132750418941878276),(218,8449572640197643239464),(219,8302003191210211450920),(220,95118829191208),(223,125905154768936),(225,802215371960107053033738936341),(230,3355779079),(236,127005338427432),(237,127004801294376),(238,105014568730665),(241,69823399088004176815374468),(243,8892371097102214422729),(248,6912786473),(251,557139515535196362285444546612),(253,1318960),(256,8389091381),(257,328789163828871193),(261,12416385065),(262,15033630753),(264,15033565232),(266,37478951172067865758367772),(267,1040411787265081384),(268,7969700589106730508421),(270,131956362371276),(273,12483674284),(288,963880281621405782),(291,123709689569481),(292,495423450023059494),(293,7449518127),(294,8389492787),(300,1040450275608486089),(302,123709487784083),(307,2271852729299684337516471992664113),(314,9003042494412235284497),(320,19949526765134444509577220),(321,16913186940),(329,12013690932),(334,128108608659496),(338,101716839407668),(339,846777896022474804),(340,9002857885867223318580),(341,9002857885867223187508),(342,131951596675156),(343,9002857882567748780084),(344,131955757547605),(347,132506789404712),(349,101715093651496),(352,1080992018976014377),(354,4094124054),(355,128108608430120),(357,7584096297),(358,5839044630),(364,15033630816),(365,7583735853),(376,9002853371271070253108),(378,103915527053364),(380,139100905775156),(382,1548449),(383,4095636594410358423596),(389,6936804518167793008680),(391,222104637480998),(392,37781367107917011245744132),(393,986406529921523862),(395,76170738909518935441702953),(396,9076883578784056729640),(398,7382818857),(400,564565342234447604378088579124),(401,508962288800735305),(409,14362574876),(414,138546787024920),(415,112163609419908),(416,125358017388676),(421,67103315993873461336522897),(428,12027736550504854511622),(430,1044962122311262409),(438,15034138720),(448,53331616145440),(450,1013422626637553797),(451,794711),(458,1837518131225526338),(465,6912548886),(472,1013431426018943109),(477,68913383840948738905677849),(478,4612194980716322824212),(480,131951194325124),(484,62129655373872),(499,1010196855121254336839125844012),(505,101553901355192311743774736),(509,8855509139100526166206),(527,1040455223679312073),(539,999917878962077846),(557,120410953269398),(569,6510329885),(571,3355844655),(574,436895897998606361),(580,72544072572557683256926340),(592,32988905938981),(596,4026966057),(613,8892402627247341117606),(624,1071984270166769830),(638,53331481927712),(642,62129789542417),(643,46734143291397),(644,131956026753228),(660,1080994217999302828),(661,1135039063399170220),(669,62129319518244),(683,1237045),(699,1139535514053419196),(706,16980549684),(707,16443547700),(724,76473561025074554004021396),(738,213858904293420),(739,1787965337157812228),(741,1823994134176776196),(747,15717068780757343856017412),(748,7583686688),(750,2400521),(754,55531042054180),(756,152464945508352798455702035837418232709158),(757,1751949738305486914),(758,217707194990636),(760,222105241501740),(761,224854020571180),(766,563012078579924996),(768,3252549),(771,1085494518957662409),(773,3252551),(775,1824007332343414850),(777,1783474935697080386),(778,9298285040065083850942),(779,3318097),(784,7933005263191407755399),(801,1139542661952815261),(802,712754),(808,6509895697),(838,33853944789819433645621292),(848,83571205996568),(860,1139542110049198132),(864,563012082606874641),(870,69217939977452939333476404),(871,1024029),(873,55529364168745),(877,62128917127193),(883,68010047175509187411091508),(890,26391030702085),(901,62129655373895),(905,6788964824609578360884),(911,132506655170726),(912,6789185535630768283700),(923,6308945942),(924,434198),(934,62129655382057),(938,27203708975714514577506348),(941,7896039713597162946600),(942,689132662241525788),(946,72846562344937014544752692),(948,6912614447),(950,950360687451996212),(952,9335097462319832735908),(953,434214),(954,9076897086833690296498),(959,508962286787174438),(960,19949416044134857900703748),(962,7583637536),(963,55531042127945),(966,9076897086833086128180),(967,4612194980716322824252),(970,563017029335531597),(973,68725181423641),(974,309519165997400627436425879556),(979,68725181546556),(980,454910296977907782),(989,7583793193),(1000,712742),(1001,328789163828887577),(1003,8523413684433733386406),(1004,8523409190731657134287),(1023,34155475169369098710941725),(1026,131951059410985),(1027,56631627399206),(1035,62128917159968),(1038,91812442480676),(1039,328785314934104084),(1040,1787965337627713540),(1042,60480052568105),(1043,6510305312),(1044,309519165997544756919495245870),(1046,696387),(1055,62128917176352),(1058,8389091360),(1062,563012082607079492),(1063,68727060865060),(1067,53881573187643),(1069,1126030763626258622),(1071,5704564756),(1078,55531444805705),(1081,8389009453),(1082,68726255427661),(1083,1024059),(1084,6510215193),(1088,222105241526313),(1091,6107603012),(1094,56631627472937),(1097,14942245548559117615170),(1102,563012082606972996),(1106,8389492827),(1108,8523395679382079217814),(1113,1237030),(1114,7969916788280344584325),(1116,66498484090639526938181777),(1117,436892599463739424),(1120,67),(1131,120411020517574),(1133,311321),(1151,4094124070),(1160,70125114020586610859188256),(1162,55531042054164),(1164,8388976672),(1170,393241),(1173,5704687645),(1176,794718),(1177,335889),(1178,794672),(1181,925713),(1183,68010268680581851062206621),(1184,138554573168781),(1191,1139544861982818492),(1194,9076798003793396162695),(1195,62129789599785),(1196,8389042212),(1200,794684),(1204,9076798003793396162710),(1205,7584096273),(1216,1071984270166999238),(1217,1085495069048881318),(1219,14942245541958624911366),(1222,222854899623056137107407962118),(1224,454917444139032612),(1237,85772108308513),(1238,1826913),(1239,55528894308372),(1241,6912647209),(1245,1080990361922641959),(1246,65287897906426778783719557),(1250,9076811512392852226198),(1252,62127776063527),(1253,8389607469),(1270,67103352950413652806238343),(1273,75566055071188231870718099),(1276,56628405936150),(1278,1564845),(1282,55531914371117),(1284,56628070391816),(1286,222104100536349),(1288,8389533741),(1295,68727060471849),(1296,309512213788584212968776417326),(1305,70126220901798828529885329),(1309,1044962122311327951),(1312,13429734148748914237484),(1321,217711691284512),(1324,132506655170695),(1331,463926289976598566),(1335,5704417299),(1342,121508518387858),(1344,563003285440143392),(1350,68726724804630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2079309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x19d442b83250001 0xc1c0a787ff0eaa 0x5fc2ec8827107e 0x21403684ad014e) (w 0x230421584cd00c2 0xd415d801d008e 0xd6005801700f2 0x14140d985dd00ed)) (q (w 0x1c2c1a483cd0a22 0x54c1ef80210f52 0xc8c000406d864a 0x1b62f2806d0f0e) (w 0x1c343708707064a 0x10ac266803500ef 0x1e402381251182 0x2c00b82bb003a))) (q (q (w 0xc2c0788216806b 0x136c26f81db0d72 0xc1a046c5850576 0x26440bf81a30116) (w 0x1ea41a1808d095a 0x5c15d858907d2 0x18404280690016 0x11c460842b099a)) (q (w 0x5c02d82bb003a 0x11c01a80770016 0x49415d801d00f2 0x10ac00b800b099a) (w 0x11f433340359182 0x1b2023c8c10dc6 0x2304030c3250db6 0x1a621584cd01ce)))) (q (q (q (w 0xe52036c29d008e 0x221c45d806709fa 0x1ba43368325031a 0x2304023806d00cf) (w 0x482036c2d9053a 0x12444aa8969001e 0x28ec3b88509067e 0x162425881bf098e)) (q (w 0x1a4033400f8b0a 0x3c16c88c1008e 0x5c01a844d00da 0x3e00b807f0016) (w 0x22023c1090ccd 0x8cc09081b903b6 0x1244189814d0a52 0x10043218509129e))) (q (q (w 0x16142cb82c707f2 0x3ea033c09105f2 0x15dc25e83410346 0x12b4033838d063e) (w 0xd404880370afa 0x642c2835f058e 0x5c17c800b001e 0xdc0bb863c806f)) (q (w 0x2c00c896b008e 0x244200cc035001e 0x11e31e80378122 0x11c0c180370c7d) (w 0x50a01bc8c1063e 0x195a023c8171182 0xdc443804702ee 0xd7c16380191356))))) (q (q (q (q (w 0xd4007800b12d6 0xd416c8035025e 0x172007c01700fe 0x9a41e44019853a) (w 0x6cc2ed85eb0b8a 0xa445285a7140a 0x213c44e850d096a 0xa643b866710ea)) (q (w 0x1d5430081a70385 0xf8452985f3017a 0x21e42ec8a811232 0x21dc4608029031a) (w 0xd62cf85be8053 0x11415a400f801e 0x27433240378bb6 0x1762db807e808b))) (q (q (w 0x2e42f8824d08ed 0x2b41c08a811232 0x1b8c0bf8827126a 0x127a033c8771182) (w 0x209c49a847f04ce 0x1c4c0bf80699262 0x21dc460806710ea 0x19e00c85450576)) (q (w 0x417383dd003d 0x1e1c48a87a7082e 0x197c33383250276 0x151446080628003) (w 0x13340338000803f 0x600c88c10856 0x21d4460820d00d1 0x41b780430cce)))) (q (q (q (w 0x151400c8877003e 0x2c007801700ba 0x72446d86648003 0x1c3c38f804f00bb) (w 0x13e00580170b6e 0x26040ec82f50361 0x18e15b85391306 0x16dc38782bb0e25)) (q (w 0x1b840278707008a 0x3c2db870f1182 0x172022c001002e 0x402284cb0086) (w 0x6005800f0a72 0x3e38186c300c1 0x3c37e81b50481 0x11a007c1050dbe))) (q (q (w 0x16c33c8187104e 0x3c04082c70e06 0x2c26681050506 0x1bf2007c001002e) (w 0x41438186df00c2 0x10e26688c10032 0x352022c1050df9 0x11415880290576)) (q (w 0x3c021836f0032 0xdb400080170016 0x402b400f8002 0xc8436f4029801e) (w 0x10c3ad86628087 0x7e00c8105003e 0x1bf40bf887500d1 0xdbc43b88c10a8a)))))) (q (q (q (q (q (w 0x5c00c801f020a 0xa4005800f0002 0x5e4000c00106da 0x724159400f802e) (w 0xcc1578009050e 0x14ac119823d067e 0x130c2638039076e 0x12c414e81bf0b0e)) (q (w 0xbf40a440098016 0x122407c80890616 0x6624682bb0886 0x7e33680030ccd) (w 0x6409781770045 0x24013801901ce 0x2c01385b9001e 0x2007c001002e))) (q (q (w 0x27433140198b72 0xa0c3618017036a 0xda011c1050032 0x940d986630ac6) (w 0xb942f2875b0972 0x1e3c0018325077a 0x4d2012c50d0d86 0x5c01286df01b2)) (q (w 0x1c0c01186fd0d86 0x41400780190506 0x600085bb0002 0x3e00080550ddd) (w 0x6dc00740178b72 0x400b86f9020e 0x1b72007c00100fa 0x1bdc005801d00de)))) (q (q (q (w 0xab400086ef0002 0x402880010dde 0x110c3738488802f 0x1b0432480a30576) (w 0x1be400486f10dee 0x123401386dd0b72 0x4005800f002e 0x662dc80168013)) (q (w 0xdc40df884d0de1 0x4a412189c90e42 0x19dc2b1828d0096 0x19143e88a11059a) (w 0x133415d81190d9e 0x24376800f0016 0x1bdc36e80190df2 0x63c330401d8002))) (q (q (w 0x400c801d0047 0x25c3678332803b 0x6437c801d0046 0x40048017001e) (w 0x47406782228013 0x85c0dc83190836 0xaec18582a70362 0x18c1b4803d01ee)) (q (w 0x16ec37782bb01ee 0x2c2c4800f0012 0x32c35f814b0002 0x16dc37c85bb0dde) (w 0x1bbc08880010012 0x600485bb0002 0x26ea004c20d0611 0x2e0008773002a))))) (q (q (q (q (w 0x400589b30e11 0x10dc1a181f08017 0x5e06d8a6e801f 0x3a00cc9b30001) (w 0x1c7200ec9f901fe 0x6438d85b9143e 0x22e2005c00b0002 0x44c00940198322)) (q (w 0x72c39c82db05a6 0x3ac13987730f76 0x400588a90dc2 0x102009c557002a) (w 0x21c3bf81af01b6 0xa2446089af0da6 0x149408785ae8047 0x1c1c2cb86430b06))) (q (q (w 0x24ac00a870f0cf6 0x8c24884930022 0x40098a1f0002 0x116c1b481aa8027) (w 0x14242cd850913e6 0x92c13282488047 0x17b2012c2890396 0x230400b85c70402)) (q (w 0x6940d481cd004a 0x5416c40258512 0xa0425440138026 0x7343b981cb0e72) (w 0xa60d480278512 0x4e00986d50002 0x400d88c1004d 0x123400584430912)))) (q (q (q (w 0x16e4009400b8026 0xde13989248067 0x2c00080330cde 0x9a012c001004a) (w 0x19b2013c4890036 0x16e4391800b0f36 0x1bea005c013004a 0x4e082800b002a)) (q (w 0x4c2dc8a1f0505 0x2c158800b0002 0x23fc29882148017 0x14ec0e7831d045a) (w 0xc243dd870902ea 0x2c0008273126a 0x5616580008027 0x190c0bd81010045))) (q (q (w 0x8e2c280f70b52 0x88c0f481a305e1 0xb02012c1c904ae 0x9427084e30962) (w 0x14fc1b283fb13fa 0x3dc2c2858b0046 0x942228258804b 0x3dc2d4821d0046)) (q (w 0x5c40ba82d10cf6 0x161410883090f76 0x54005800104e6 0x4e00580790026) (w 0x400982730011 0x4e3c280008013 0x14c4010879d01ad 0x9cc18e853b1412))))))) (q (q (q (q (q (q (w 0xd400440159422 0x188445a81e28013 0xb5c00a4021811e 0xb3c42d40158f76) (w 0xec453e853f0b3a 0x3424681f702ca 0x1f64008400d8132 0x216a011c5790b36)) (q (w 0x3417a85410162 0x97424680830132 0x110c1c2802301f2 0x193c07f8218801b) (w 0x23045088015022a 0x27b41e089330036 0x974246844301ee 0x10dc1b283b08047))) (q (q (w 0x45416880ff005a 0x6c2218a110f76 0x16e419e80010046 0x3dc4f683c1024a) (w 0x97424684430016 0x22cc00740238012 0x19fa012c1cf001f 0x26f2016c6cf002a)) (q (w 0x24ec2fe863f01fe 0x122407c801b0d9e 0x92016c8c1005a 0x12340164033891a) (w 0x16e419e80230886 0x2400581250002 0xb62dc80088047 0x8c01680b50679)))) (q (q (q (w 0x8e004800b024a 0xb613989250679 0x24fc20f82590a11 0x5433440358882) (w 0x23041398925005a 0x242dc80010016 0xfc0f7402d8046 0x14b40d180d112ae)) (q (w 0x104442d82a90556 0xe613985790afe 0x138a01ec0f30d99 0xaa42d981a3103a) (w 0x9cc2c5857f0072 0x1f5c04d80b28073 0x14c02c804d094e 0xe43c689c5086a))) (q (q (w 0xf41b4848d0b16 0x400487bb05a2 0x2c2c3802d0962 0x7c2c382750c7a) (w 0x1254005865f0d42 0x4011820b0012 0x7c01b8000803f 0xb4004848d006a)) (q (w 0x19bc17387ba803f 0xd62dc80010cae 0x1eea01bc0df0d09 0xf04081801b0622) (w 0x34407e8293025a 0x43c46082a70552 0x161c3e982030346 0xc099867d04e6))))) (q (q (q (q (w 0xd42dc8075006e 0x82c0058009003e 0x19d2001c0010046 0x16e400186eb0266) (w 0x24011801f006a 0xbc018876c8007 0xed41c5804d0782 0x91c008820b0956)) (q (w 0x107c12c84370836 0xc220835f0246 0x12340058001005a 0x1e12001c0230012) (w 0xe000800302e2 0x7ac18783731125 0x15fc15781a303d2 0x3fc1a18347087e))) (q (q (w 0x2ec1d181f100f6 0x194c0c885a9043a 0x73c36a858b00e6 0x2617c858501ee) (w 0x6400fc9330ca5 0x94249821d0c86 0xbe400486e9088a 0x2638d85bf01ee)) (q (w 0x108c1d588270c1d 0x127c23a83c70176 0x1a0c0c38473141a 0x162c38d81cf0012) (w 0x2632004c70d0daa 0x7340f2811306b2 0x182c14688ff058a 0x9ac27e86130eaa)))) (q (q (q (w 0x209c4b0838104c6 0x66374893502fe 0x133438686d50856 0x2c00080030012) (w 0x20140c880208047 0x96446b8509126a 0x3dc011844506be 0x2c00180090e1a)) (q (w 0x1b5400c40218002 0x235c19b85088033 0xd7c12c80c70912 0x11d41ed8019088a) (w 0x1a0c0c38473093e 0x2c00484cd0042 0x4001870d0856 0x3a004c003025e))) (q (q (w 0x3e0e7848d0886 0x660328987103d 0xae41e681270151 0xc3c00c831d03e2) (w 0xca00cc1cf0fa6 0x6437440218882 0x1c6c007866d0042 0x3400f400f8daa)) (q (w 0x123422184890326 0x2c0018009001e 0x16e439180490002 0xc09780090006) (w 0x41416586fa8007 0x141a004c0010006 0xc4442f400d8dea 0x17f408b81130bae)))))) (q (q (q (q (q (w 0x1b0c3dd8273001a 0x1eec000400d820a 0xcd43ba802a801f 0x33426184c1054a) (w 0x6040b681691282 0x2dc25884e706ba 0x162407b85b90b0e 0x7b405583f08033)) (q (w 0x35c2f581cb0c32 0x21d4452874d0792 0xb5c00c86fd0a1a 0x1b7c00782d105ca) (w 0x4c00a86ff001a 0x2c0aa85b90506 0x198c0fd84950d86 0xc082800904e6))) (q (q (w 0x5d418440098002 0x2433c800104e6 0xac40bb81050006 0x13f407440038006) (w 0x416586f68013 0x1bca005c0030dde 0x1afc221801d004e 0x4001800b091a)) (q (w 0x282006c00300fa 0x17f2007c00b0006 0x3b400d821901fe 0x65c33b875d13da) (w 0x110c49986490d9e 0x34005848d04ba 0x400186f7001e 0x1542005c0030146)))) (q (q (q (w 0xf2c24082ff1052 0x1cdc14681cb039e 0x19143e88a11059a 0x3c35f82730232) (w 0xc37b800b0dda 0x29042d340038002 0x299c2f4400b8f4e 0x209444684af100e)) (q (w 0x1bd4214400d839e 0x38c001400f8182 0x1e0442f4013926a 0x45408b81130bae) (w 0xb5c1068125001e 0xc1400982e105ce 0x3e46080010612 0x1dcc10080170f01))) (q (q (w 0x29640ee40139182 0x16dc18b40158e3e 0xb940bf80e2802f 0x3c0018309060a) (w 0x1a32007c0030b76 0xf9a00cc24d0f2a 0x2a0424f83f307ba 0x185c312800b0606)) (q (w 0x21dc2f885c50be6 0x5fc1f9400b905a 0x446080288037 0x261c081819e803b) (w 0xc3a00fc8c10b96 0x194035801f012a 0x742db833d031a 0x7e000800f0006))))) (q (q (q (q (w 0x400f801d002d 0xc07181050006 0x21cc0d48012802f 0xeec05f801a8027) (w 0x2c30b84b310ea 0x9c413188771102 0x4c43981051182 0x40018545001e)) (q (w 0x159414680188017 0x1da40e782b30abe 0x21b4307401384d6 0x4c43a888d001a) (w 0x1c240e78769061e 0xc2a280170016 0x3600088c1001e 0x2882005c00b002d))) (q (q (w 0xc942f2886d0076 0x1282009c87504c6 0x5c00cc95905c2 0x124430a401b8002) (w 0x1d9429180110b36 0x1e29c8007002a 0x199428588211519 0x12b4519855900e2)) (q (w 0x132c30384090392 0x4c2f686e109d6 0x6c003870710ee 0x9c4131826b0c9a) (w 0x167c00586c70df6 0x9840008105002e 0xc0068539001e 0x2c2dd80028017)))) (q (q (q (w 0x2613180088017 0x272c36e893502fe 0x3fc2af828d0696 0x194415c82b30c92) (w 0x17c37c81cf0d7e 0x2c00080030b6e 0x3446d8660801b 0x26b400081cf0016)) (q (w 0x44400586f30dde 0x1be2006c00b0dde 0x2c00185b70032 0x11140f3400f8002) (w 0x211409e80088023 0x4436e817f126a 0x1433086f90d7e 0xc37685b7000e))) (q (w 0x4377800f001a 0x2c37789ad0016 0x16ec00586ef070e 0x6) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h27 h28 h32 h44 h46 h52 h53 h58 h60 h64 h81 h91 h106 h127 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u32 (R u27 (R u15 Z1559 15) 27) 32)
  have u96 := (R u32 Z1606 32)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2079309 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1033,Z2050,Z3635⟩,⟨Z176,Z1227,(R u15 Z2395 15),Z3956⟩,⟨(R u15 Z513 15),(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z2699 u124 124),Z4128⟩,⟨(R u32 Z789 32),Z1846,(R u121 Z2945 121),(R u32 Z789 32)⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1073 85),Z2126,Z3752⟩,⟨Z333,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u128 Z2467 128),Z4029⟩,⟨(R (R Z559 u79 79) u91 91),Z1723,Z2790,Z4159⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1128,Z2254,Z3900⟩,⟨(R u1 Z420 1),(R (R (R Z1445 u91 91) u96 96) u124 124),Z2588,(R Z4082 u106 106)⟩,⟨Z613,(R Z1763 u106 106),(R u127 Z2850 127),Z613⟩,⟨Z925,Z1957,Z3317,Z925⟩⟩,⟨⟨Z141,Z1182,Z2359,(R Z3929 u106 106)⟩,⟨Z473,(R u32 Z1513 32),Z2645,Z4105⟩,⟨Z709,Z1800,(R u57 Z2926 57),Z709⟩,⟨Z989,Z2019,Z3495,Z989⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1037,Z2056,Z3644⟩,⟨Z181,(R u57 (R u27 Z1239 27) 57),(R u127 Z2411 127),Z4001⟩,⟨(R u27 (R u15 Z518 15) 27),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4134⟩,⟨(R u32 Z794 32),Z1865,(R u127 (R u121 Z3036 121) 127),(R u32 Z794 32)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1078 21),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3813⟩,⟨Z369,Z1336,(R u128 Z2480 128),Z4037⟩,⟨Z570,Z1728,Z2802,Z570⟩,⟨Z897,Z1905,(R u128 Z3197 128),Z897⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1141 21),(R (R Z2270 u106 106) u124 124),(R Z3907 u106 106)⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u157 157),Z2592,Z4086⟩,⟨Z617,Z1772,Z2863,Z617⟩,⟨Z936,(R u37 Z1961 37),Z3322,Z936⟩⟩,⟨⟨Z151,(R u32 Z1191 32),Z2371,Z3933⟩,⟨Z478,Z1518,Z2677,Z4110⟩,⟨Z720,Z1811,(R u121 Z2930 121),Z720⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2028,Z3517,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1041,Z2064,Z3663⟩,⟨Z186,(R u121 Z1268 121),(R u127 Z2420 127),Z4020⟩,⟨(R u27 Z522 27),(R u37 (R u1 Z1672 1) 37),Z2766,Z4141⟩,⟨Z814,Z1869,(R u57 Z3111 57),Z814⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1085 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3820⟩,⟨Z400,Z1340,(R u121 Z2516 121),Z4041⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1734,Z2813,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z903,(R u101 Z1932 101),(R u128 (R u127 Z3245 127) 128),Z903⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1157 85),(R u37 Z2287 37),Z3913⟩,⟨Z459,Z1500,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4092⟩,⟨(R (R Z668 u69 69) u79 79),Z1782,(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z668 u69 69) u79 79)⟩,⟨(R u27 Z954 27),(R u101 Z1985 101),Z3351,(R u27 Z954 27)⟩⟩,⟨⟨Z158,(R u32 Z1199 32),(R Z2380 u106 106),Z3943⟩,⟨Z488,Z1532,Z2685,(R Z4116 u106 106)⟩,⟨Z777,Z1819,(R u121 Z2934 121),Z777⟩,⟨Z1016,Z2033,Z3524,Z1016⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1062 85),(R u121 Z2102 121),Z3689⟩,⟨Z284,Z1305,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z4024⟩,⟨(R u27 (R u15 Z531 15) 27),(R u101 (R u65 Z1698 65) 101),Z2771,Z4149⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1890 101),(R u121 Z3138 121),(R (R Z827 u79 79) u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1109 85),Z2219,Z3866⟩,⟨Z405,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4046⟩,⟨Z601,Z1754,(R u127 Z2837 127),Z601⟩,⟨Z920,(R u101 Z1938 101),(R u128 (R u127 Z3293 127) 128),Z920⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),(R u101 Z2317 101),Z3922⟩,⟨Z466,Z1507,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4099⟩,⟨(R (R Z693 u46 46) u142 142),Z1791,Z2908,(R (R Z693 u46 46) u142 142)⟩,⟨Z969,Z2009,Z3420,Z969⟩⟩,⟨⟨Z163,Z1205,(R u15 Z2386 15),Z3951⟩,⟨Z499,Z1545,(R Z2694 u124 124),(R Z4122 u106 106)⟩,⟨(R u15 Z784 15),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z2940 121),(R u15 Z784 15)⟩,⟨Z1026,Z2044,Z3602,Z1026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1034,Z2052,Z3639⟩,⟨Z178,(R Z1230 u96 96),(R u15 Z2400 15),Z3957⟩,⟨(R u27 Z515 27),(R u32 Z1620 32),(R u101 (R u85 Z2736 85) 101),Z4129⟩,⟨Z790,Z1849,(R u121 Z2977 121),Z790⟩⟩,⟨⟨(R u1 Z39 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3756⟩,⟨Z336,Z1315,(R u128 Z2475 128),Z4030⟩,⟨(R (R Z564 u79 79) u91 91),Z1724,Z2791,Z4163⟩,⟨Z883,(R u101 Z1896 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z883⟩⟩,⟨⟨(R u1 Z91 1),Z1129,Z2256,Z3901⟩,⟨(R u65 Z434 65),Z1447,Z2589,Z4083⟩,⟨Z614,Z1765,Z2855,Z614⟩,⟨Z929,Z1958,Z3318,Z929⟩⟩,⟨⟨Z146,(R u32 Z1187 32),Z2365,Z3930⟩,⟨Z474,(R u32 Z1514 32),Z2646,Z4106⟩,⟨Z710,Z1801,(R u57 Z2927 57),Z710⟩,⟨Z990,Z2022,Z3496,Z990⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1038,Z2058,Z3645⟩,⟨Z182,(R u57 Z1242 57),Z2413,Z4003⟩,⟨(R u15 Z519 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2753,Z4136⟩,⟨Z795,Z1866,(R u127 (R u121 Z3037 121) 127),Z795⟩⟩,⟨⟨(R Z61 u130 130),(R u21 Z1080 21),Z2170,Z3816⟩,⟨Z371,Z1337,Z2483,Z4038⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1729,Z2803,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z898,(R u37 Z1906 37),(R u128 Z3198 128),Z898⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),(R (R Z2272 u106 106) u124 124),Z3908⟩,⟨(R u65 Z449 65),(R u85 Z1475 85),Z2593,Z4087⟩,⟨Z650,Z1773,Z2869,Z650⟩,⟨(R u27 Z941 27),(R u37 Z1969 37),Z3325,(R u27 Z941 27)⟩⟩,⟨⟨Z155,(R u32 Z1193 32),Z2375,Z3935⟩,⟨Z479,Z1519,Z2679,Z4112⟩,⟨Z722,Z1813,(R u121 Z2931 121),Z722⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2029,Z3519,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1046 21),(R u57 Z2067 57),Z3665⟩,⟨Z187,(R u121 Z1271 121),(R u127 Z2425 127),Z4021⟩,⟨(R u27 (R u15 Z524 15) 27),(R u37 (R u1 Z1677 1) 37),Z2767,Z4143⟩,⟨Z816,Z1870,(R u57 Z3112 57),Z816⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1106 85),Z2198,Z3823⟩,⟨Z401,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2541,Z4042⟩,⟨Z592,Z1735,Z2816,Z592⟩,⟨Z904,(R u101 Z1934 101),(R u128 (R u127 Z3246 127) 128),Z904⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1158 85),(R u37 Z2290 37),Z3914⟩,⟨Z460,(R u32 Z1501 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4094⟩,⟨(R (R Z670 u69 69) u79 79),Z1785,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z670 u69 69) u79 79)⟩,⟨(R u27 Z956 27),(R u101 Z1987 101),Z3352,(R u27 Z956 27)⟩⟩,⟨⟨Z160,(R u32 Z1200 32),(R Z2381 u106 106),Z3944⟩,⟨Z491,Z1533,Z2686,(R Z4117 u106 106)⟩,⟨(R u15 Z778 15),Z1822,(R u121 Z2937 121),(R u15 Z778 15)⟩,⟨Z1019,Z2034,Z3525,Z1019⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1064 85),(R u121 Z2106 121),Z3690⟩,⟨Z287,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z4025⟩,⟨(R u27 Z532 27),(R u101 (R u65 Z1703 65) 101),(R Z2776 u53 53),Z4150⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u127 (R u121 Z3143 121) 127),(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1110 85),Z2220,Z3868⟩,⟨(R u1 Z408 1),Z1434,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4048⟩,⟨Z604,Z1757,Z2838,Z604⟩,⟨Z922,(R u101 Z1939 101),(R u128 (R u127 Z3298 127) 128),Z922⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),(R u101 Z2320 101),Z3923⟩,⟨Z469,Z1510,Z2641,Z4100⟩,⟨(R (R Z695 u46 46) u142 142),Z1796,(R u57 Z2923 57),(R (R Z695 u46 46) u142 142)⟩,⟨Z972,Z2011,Z3488,Z972⟩⟩,⟨⟨Z164,Z1214,Z2387,Z3952⟩,⟨Z502,(R Z1547 u96 96),(R Z2695 u124 124),Z4124⟩,⟨(R u32 (R u15 Z785 15) 32),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z2942 121),(R u32 (R u15 Z785 15) 32)⟩,⟨Z1028,Z2046,Z3613,Z1028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1035,Z2054,Z3641⟩,⟨Z179,(R Z1232 u96 96),(R Z2403 u63 63),Z3959⟩,⟨Z516,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4131⟩,⟨(R u32 Z791 32),Z1852,(R u121 Z2979 121),(R u32 Z791 32)⟩⟩,⟨⟨(R u1 Z43 1),Z1076,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3810⟩,⟨(R (R Z352 u69 69) u79 79),Z1316,(R u128 Z2477 128),Z4032⟩,⟨Z565,Z1726,Z2796,Z565⟩,⟨Z894,(R u101 Z1898 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z894⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1130 21),Z2258,Z3905⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),Z2590,Z4084⟩,⟨Z615,Z1770,Z2859,Z615⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3319,(R Z930 u81 81)⟩⟩,⟨⟨Z149,Z1189,Z2369,Z3931⟩,⟨Z475,(R u32 Z1515 32),Z2674,Z4107⟩,⟨Z718,Z1808,(R u57 Z2928 57),Z718⟩,⟨Z995,Z2025,Z3500,Z995⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1039,Z2060,Z3651⟩,⟨Z184,(R u57 (R u27 Z1248 27) 57),(R u127 Z2414 127),Z4009⟩,⟨(R u27 Z520 27),Z1659,Z2764,Z4137⟩,⟨(R u32 Z796 32),Z1867,(R u121 Z3039 121),(R u32 Z796 32)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1081 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3817⟩,⟨Z372,Z1338,Z2488,(R Z4039 u106 106)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1730,Z2806,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z899,(R u37 Z1908 37),(R u128 Z3199 128),Z899⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1154 u31 31) u151 151),(R (R Z2275 u106 106) u124 124),Z3909⟩,⟨(R u65 Z450 65),(R u85 Z1481 85),Z2594,Z4088⟩,⟨Z651,Z1774,Z2875,Z651⟩,⟨(R u27 Z944 27),(R u37 Z1970 37),Z3327,(R u27 Z944 27)⟩⟩,⟨⟨Z156,(R u32 Z1196 32),(R Z2376 u106 106),Z3936⟩,⟨Z480,Z1520,Z2680,(R Z4114 u106 106)⟩,⟨Z723,Z1814,(R u121 Z2932 121),Z723⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2030,Z3521,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u57 Z2070 57),Z3668⟩,⟨Z190,(R u121 Z1280 121),Z2435,Z4022⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1678 1) 37),Z2768,Z4144⟩,⟨Z818,(R (R u37 (R Z1888 u5 5) 37) u53 53),(R u57 Z3124 57),Z818⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1107 85),Z2217,Z3825⟩,⟨Z402,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2551,Z4043⟩,⟨Z594,Z1750,(R (R Z2830 u53 53) u63 63),Z594⟩,⟨Z906,(R u101 Z1936 101),(R u127 Z3263 127),Z906⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1159 85),(R u37 Z2291 37),Z3916⟩,⟨Z462,(R u32 Z1503 32),(R (R Z2617 u52 52) u179 179),Z4095⟩,⟨Z671,Z1787,(R (R (R Z2885 u52 52) u64 64) u184 184),Z671⟩,⟨Z959,(R u101 Z1997 101),Z3378,Z959⟩⟩,⟨⟨Z161,Z1201,Z2382,Z3949⟩,⟨Z496,Z1543,Z2689,(R Z4119 u106 106)⟩,⟨(R u32 (R u15 Z780 15) 32),Z1831,(R u121 Z2938 121),(R u32 (R u15 Z780 15) 32)⟩,⟨Z1020,Z2042,Z3545,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1066 85),(R u121 Z2109 121),Z3694⟩,⟨Z288,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4026⟩,⟨Z542,(R u101 (R u65 Z1704 65) 101),(R Z2777 u53 53),Z4152⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R u127 (R u121 Z3144 121) 127),(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨Z87,(R u85 Z1111 85),Z2221,Z3895⟩,⟨(R u1 Z414 1),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4080⟩,⟨Z607,(R Z1759 u106 106),Z2839,Z607⟩,⟨Z923,(R u101 Z1940 101),(R u128 Z3304 128),Z923⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1169 85),Z2325,Z3927⟩,⟨Z470,(R u32 Z1511 32),Z2642,(R Z4103 u106 106)⟩,⟨Z700,Z1797,(R u57 Z2924 57),Z700⟩,⟨(R (R Z983 u81 81) u91 91),Z2016,Z3489,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z172,Z1215,(R u15 Z2389 15),Z3953⟩,⟨(R Z507 u106 106),(R Z1548 u96 96),(R Z2697 u124 124),Z4125⟩,⟨(R u15 Z786 15),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z2943 121),(R u15 Z786 15)⟩,⟨Z1030,Z2048,Z3632,Z1030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1036,Z2055,Z3642⟩,⟨Z180,Z1235,Z2409,Z3993⟩,⟨(R u15 Z517 15),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4133⟩,⟨(R u32 Z793 32),Z1854,(R u121 Z2981 121),(R u32 Z793 32)⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1077 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3811⟩,⟨Z353,Z1335,(R u128 Z2478 128),Z4036⟩,⟨Z566,Z1727,Z2797,Z566⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z896⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1133 21),Z2267,Z3906⟩,⟨(R u65 Z446 65),(R u21 Z1456 21),Z2591,Z4085⟩,⟨Z616,Z1771,Z2862,Z616⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z3321,(R Z932 u81 81)⟩⟩,⟨⟨Z150,(R u32 Z1190 32),Z2370,Z3932⟩,⟨Z477,(R u32 Z1516 32),Z2676,Z4109⟩,⟨Z719,Z1809,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z719⟩,⟨Z1001,Z2026,Z3505,Z1001⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1040,Z2061,Z3661⟩,⟨Z185,(R u57 (R u27 Z1251 27) 57),(R u127 Z2416 127),Z4017⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),Z2765,Z4139⟩,⟨(R u32 Z797 32),Z1868,Z3105,(R u32 Z797 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3818⟩,⟨Z388,Z1339,(R u57 Z2490 57),Z4040⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1732,Z2812,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z901,(R u37 Z1911 37),Z3209,Z901⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),Z2276,Z3911⟩,⟨Z455,(R u85 Z1487 85),Z2613,Z4090⟩,⟨(R (R Z665 u69 69) u79 79),Z1775,(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z665 u69 69) u79 79)⟩,⟨(R u27 Z945 27),(R u37 Z1972 37),Z3328,(R u27 Z945 27)⟩⟩,⟨⟨Z157,(R u32 Z1197 32),(R Z2378 u106 106),Z3938⟩,⟨Z486,Z1525,Z2683,(R Z4115 u106 106)⟩,⟨(R u15 Z725 15),Z1818,(R u121 Z2933 121),(R u15 Z725 15)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2031,Z3522,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1060 85),(R u57 Z2074 57),Z3670⟩,⟨(R Z270 u5 5),Z1288,Z2444,(R Z4023 u106 106)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u101 (R u65 Z1692 65) 101),Z2770,Z4146⟩,⟨Z821,(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127),Z821⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1108 85),Z2218,Z3854⟩,⟨Z404,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2560,Z4045⟩,⟨Z595,Z1751,(R (R Z2832 u53 53) u63 63),Z595⟩,⟨Z908,(R u101 Z1937 101),(R u128 (R u127 Z3292 127) 128),Z908⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1166 85),(R u101 Z2311 101),Z3918⟩,⟨Z463,(R u32 Z1504 32),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4096⟩,⟨(R Z692 u142 142),Z1788,(R u128 Z2903 128),(R Z692 u142 142)⟩,⟨Z968,(R u101 Z2000 101),Z3412,Z968⟩⟩,⟨⟨Z162,(R u32 Z1202 32),Z2383,(R Z3950 u106 106)⟩,⟨Z497,Z1544,Z2692,(R Z4120 u106 106)⟩,⟨(R u32 (R u15 Z783 15) 32),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2939 121),(R u32 (R u15 Z783 15) 32)⟩,⟨Z1022,Z2043,Z3547,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1068 85),(R Z2112 u106 106),Z3696⟩,⟨Z291,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z4027⟩,⟨Z547,Z1712,(R Z2778 u53 53),Z4155⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),Z3158,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z88,(R u85 Z1112 85),Z2222,Z3896⟩,⟨(R u1 Z415 1),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4081 u106 106)⟩,⟨Z612,(R Z1760 u106 106),(R u127 Z2849 127),Z612⟩,⟨Z924,(R u101 Z1941 101),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z924⟩⟩,⟨⟨Z139,(R u85 Z1171 85),Z2358,Z3928⟩,⟨Z472,(R u32 Z1512 32),Z2644,Z4104⟩,⟨Z705,Z1799,(R u57 Z2925 57),Z705⟩,⟨(R (R Z988 u81 81) u91 91),Z2017,Z3491,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z175,Z1220,(R u15 Z2391 15),Z3954⟩,⟨Z512,(R Z1550 u96 96),(R Z2698 u124 124),Z4126⟩,⟨(R u32 (R u15 Z787 15) 32),Z1845,(R u121 Z2944 121),(R u32 (R u15 Z787 15) 32)⟩,⟨Z1031,Z2049,Z3633,Z1031⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
