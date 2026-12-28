import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (lf 155655) (lf 8254906427) (lf 69826572574823) (lf 85772107743256)) (node (lf 5570224147) (lf 8486430125394151096454) (lf 69827243532351) (lf 16643981347)) (node (lf 981886983952629915) (lf 123709085524113) (lf 3522869) (lf 138553901154406)) (node (lf 1532067) (lf 105784551419033653416149022) (lf 3359079) (lf 1532067))) (node (node (lf 4630585349) (lf 16980091037) (lf 1657386792662171696) (lf 86871887822876)) (node (lf 1677893637) (lf 1794253) (lf 3350935) (lf 138550545711156)) (node (lf 1843359) (lf 47834326425623) (lf 3547567) (lf 1843359)) (node (lf 4228243495) (lf 193520556818512) (lf 3375473) (lf 4228243495))) (node (node (lf 13355786375) (lf 1515697) (lf 2089209) (lf 10940039198)) (node (lf 47830836387863) (lf 5436465223) (lf 3375385) (lf 16644595832)) (node (lf 3557072901) (lf 136904298930329) (lf 3293521) (lf 3557072901)) (node (lf 1080961229026328720) (lf 1612349146651181094) (lf 3506553) (lf 1080961229026328720))) (node (node (lf 110511187370119) (lf 1630279) (lf 8523833435) (lf 1335363)) (node (lf 963857191810515078) (lf 62127843418185) (lf 3162411) (lf 15772336214)) (node (lf 3288653833) (lf 1826911) (lf 3211615) (lf 3288653833)) (node (lf 103366241058964) (lf 1007723) (lf 3506559) (lf 103366241058964)))) (node (node (node (lf 1204357) (lf 33539064504349) (lf 69826572574767) (lf 98966247473176)) (node (lf 84672462880915) (lf 1477224663142154308) (lf 1720444884831944766) (lf 17046683683)) (node (lf 12684861595) (lf 8855378520966094717072) (lf 3473719) (lf 16643981419)) (node (lf 4094042157) (lf 140202833862875) (lf 3506535) (lf 4094042157))) (node (node (lf 78582687194285503361908741) (lf 4228341791) (lf 1085498367919587536) (lf 13087506460)) (node (lf 3557007381) (lf 1925327) (lf 3482023) (lf 14362001475)) (node (lf 1253521) (lf 1540278906820018198) (lf 3408201) (lf 1253521)) (node (lf 7449600047) (lf 1013431976714764496) (lf 3482023) (lf 7449600047))) (node (node (lf 13745036271623) (lf 581699) (lf 2089175) (lf 117658348077086)) (node (lf 2080563219) (lf 7449731143) (lf 3490073) (lf 117661166649416)) (node (lf 94569074278532) (lf 1794139) (lf 3424597) (lf 94569074278532)) (node (lf 417811) (lf 136905372803303) (lf 3375485) (lf 417811))) (node (node (lf 42333143965709) (lf 47833655336967) (lf 68727732019261) (lf 14362001443)) (node (lf 1261021641035644936) (lf 53331750363153) (lf 3309867) (lf 139652339056726)) (node (lf 162730942447624) (lf 53332690001999) (lf 3375457) (lf 162730942447624)) (node (lf 4228177943) (lf 8389533805) (lf 10939924496) (lf 4228177943)))) (node (node (node (lf 1335431) (lf 68723570810925) (lf 110621361578709332567638062) (lf 123155503644696)) (node (lf 1677893651) (lf 8560262142083443769540) (lf 3162371) (lf 109963242962996)) (node (lf 10551960982613777399822) (lf 6107619411) (lf 3391803) (lf 17046683755)) (node (lf 7315365933) (lf 140202833862815) (lf 3244397) (lf 7315365933))) (node (node (lf 11074183301) (lf 8523341855) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 99516071190661) (lf 1679437) (lf 3178761) (lf 15435874371)) (node (lf 319523) (lf 123709622509769) (lf 3162443) (lf 319523)) (node (lf 7583703087) (lf 7315431461) (lf 3506547) (lf 7583703087))) (node (node (lf 4899020807) (lf 1630403) (lf 3080313) (lf 15771877406)) (node (lf 5838659591) (lf 16040845519) (lf 3359007) (lf 15772221512)) (node (lf 319495) (lf 14967087323) (lf 3359063) (lf 319495)) (node (lf 1387141674136125476) (lf 136355549880550) (lf 3473789) (lf 1387141674136125476))) (node (node (lf 9961593105863934074886) (lf 98530627489893313900199942) (lf 1711436586065690684) (lf 15435874339)) (node (lf 153933305774088) (lf 123709085573321) (lf 3211569) (lf 131956428636256)) (node (lf 483375) (lf 69825498701855) (lf 3490145) (lf 483375)) (node (lf 170428463366166) (lf 68727060930605) (lf 117657408552976) (lf 170428463366166)))) (node (node (node (lf 873787397950718084) (lf 12685107381) (lf 62129856946225) (lf 131951596797976)) (node (lf 15944596496389) (lf 876635) (lf 3252619) (lf 12080472116)) (node (lf 1302685) (lf 22817685524) (lf 3326269) (lf 139654083887216)) (node (lf 1433647) (lf 1843297) (lf 3244399) (lf 1433647))) (node (node (lf 2617434119) (lf 17114325151) (lf 811091) (lf 136349911810076)) (node (lf 1677910035) (lf 15906513101) (lf 3293455) (lf 1597547)) (node (lf 1368227) (lf 119311441666201) (lf 3342667) (lf 1368227)) (node (lf 11216124826914795126800) (lf 195720318058532) (lf 3408249) (lf 11216124826914795126800))) (node (node (lf 40133852274697) (lf 4899512325) (lf 136904768684216) (lf 139648580960286)) (node (lf 87421443301511) (lf 62127843434569) (lf 3408169) (lf 139651399532616)) (node (lf 6912532487) (lf 139103322218701) (lf 3490135) (lf 6912532487)) (node (lf 846777897163456660) (lf 1925227) (lf 3383707) (lf 846777897163456660))) (node (node (lf 44533509398541) (lf 127007486189767) (lf 16980345020) (lf 1335403)) (node (lf 50029859676187) (lf 123709085556937) (lf 3391797) (lf 15435915366)) (node (lf 1532077) (lf 69825364418639) (lf 3391845) (lf 1532077)) (node (lf 16711622809) (lf 139104396091597) (lf 131951059927056) (lf 16711622809))))) (node (node (node (node (lf 286727) (lf 94905178124558541550665754) (lf 62129856897103) (lf 86871619387416)) (node (lf 10134659219) (lf 1646665) (lf 69826438225983) (lf 16644333688)) (node (lf 1286173) (lf 132505178546321) (lf 3359031) (lf 139653412798566)) (node (lf 1053944579064430754) (lf 105785658228184424664121374) (lf 3408231) (lf 1053944579064430754))) (node (node (lf 2483200005) (lf 139100905971885) (lf 1657386792661942320) (lf 10469269532)) (node (lf 3556974613) (lf 1925325) (lf 3416479) (lf 139650057355316)) (node (lf 1286297) (lf 52232641372183) (lf 3211591) (lf 1286297)) (node (lf 3154436111) (lf 193520556818512) (lf 3408241) (lf 3154436111))) (node (node (lf 10134610055) (lf 104466222612656) (lf 2040039) (lf 98966650126366)) (node (lf 1677910023) (lf 6376005711) (lf 3408153) (lf 16912449603)) (node (lf 434213) (lf 136903761928345) (lf 3342673) (lf 434213)) (node (lf 434227) (lf 1612345298024710182) (lf 3539321) (lf 434227))) (node (node (lf 110511187435657) (lf 47834058006599) (lf 8523833403) (lf 1597603)) (node (lf 1253401) (lf 62128917192781) (lf 3195179) (lf 131955757547606)) (node (lf 3288637449) (lf 53332690034775) (lf 3293535) (lf 3288637449)) (node (lf 4228276263) (lf 1941739) (lf 3539327) (lf 4228276263)))) (node (node (node (lf 1335429) (lf 68723570860085) (lf 69826438291535) (lf 13087473688)) (node (lf 1220629) (lf 1477220814650114056) (lf 1720444884026638398) (lf 17046986878)) (node (lf 1302559) (lf 712787) (lf 3506487) (lf 16644923512)) (node (lf 7315267629) (lf 123710025162959) (lf 3539303) (lf 7315267629))) (node (node (lf 10000343173) (lf 8523341883) (lf 1085498367919587504) (lf 109961632350236)) (node (lf 3556941829) (lf 1794243) (lf 3514795) (lf 14362894422)) (node (lf 1843353) (lf 1540282755446259734) (lf 3424585) (lf 1843353)) (node (lf 91277957943850287122137102) (lf 843875) (lf 3539313) (lf 91277957943850287122137102))) (node (node (lf 1140924423) (lf 680003) (lf 1892567) (lf 123155906297886)) (node (lf 5838659603) (lf 7449862223) (lf 3522841) (lf 123158724870216)) (node (lf 1368103) (lf 6376087635) (lf 3473749) (lf 1368103)) (node (lf 1482805) (lf 132506789404873) (lf 3391869) (lf 1482805))) (node (node (lf 9887797121271134789636) (lf 56629748359175) (lf 208915598884972) (lf 14362632278)) (node (lf 153933305790484) (lf 62127843385361) (lf 3326251) (lf 126458870415456)) (node (lf 162730942431240) (lf 69825498701911) (lf 3408225) (lf 162730942431240)) (node (lf 170428463464486) (lf 7584194637) (lf 98965710602256) (lf 170428463464486)))) (node (node (node (lf 1597575) (lf 68723570810909) (lf 140203907735783) (lf 126454038577176)) (node (lf 29139004465171) (lf 7969930299079227113608) (lf 3187075) (lf 117659824472116)) (node (lf 10551960982613777367054) (lf 5839151123) (lf 3178813) (lf 17047576702)) (node (lf 15906250925) (lf 122610245099679) (lf 3309933) (lf 15906250925))) (node (node (lf 1543577607) (lf 11732696719070832476190) (lf 1007715) (lf 10469859356)) (node (lf 702645114753925252) (lf 5436448837) (lf 3211529) (lf 15436636262)) (node (lf 417827) (lf 136904298930391) (lf 3195211) (lf 417827)) (node (lf 3288702993) (lf 195720318304324) (lf 3539315) (lf 3288702993))) (node (node (lf 1677795333) (lf 1613893) (lf 3080313) (lf 131951999451166)) (node (lf 84023517438318590189256710) (lf 8781650092566125265038) (lf 3490079) (lf 131954818023496)) (node (lf 843815) (lf 122060556427418) (lf 3408215) (lf 843815)) (node (lf 1387141674136125460) (lf 131957033582792) (lf 3506557) (lf 1387141674136125460))) (node (node (lf 9961593105864873598982) (lf 98531217785703672605851654) (lf 208915598770236) (lf 15436374118)) (node (lf 7969822186296669536392) (lf 132505178595529) (lf 3309873) (lf 136354475212896)) (node (lf 876603) (lf 69825364451415) (lf 3514795) (lf 876603)) (node (lf 1396149972701069334) (lf 8389501005) (lf 123154966773776) (lf 1396149972701069334)))) (node (node (node (lf 1089541) (lf 12685058221) (lf 62129856716849) (lf 136349643374616)) (node (lf 29139004497941) (lf 12175328519692063703106) (lf 3260675) (lf 15772057652)) (node (lf 1302681) (lf 186922480205844) (lf 3211583) (lf 138555109113976)) (node (lf 3288719399) (lf 193520556818512) (lf 3285391) (lf 3288719399))) (node (node (lf 4764917767) (lf 1144019321196232862) (lf 811059) (lf 138548935098396)) (node (lf 47830433718291) (lf 15906480325) (lf 3522833) (lf 16107044931)) (node (lf 1351717) (lf 136903762043033) (lf 3178833) (lf 1351717)) (node (lf 16174686383) (lf 1892455) (lf 3424633) (lf 16174686383))) (node (node (lf 4899086345) (lf 630853) (lf 8523849851) (lf 12080021539)) (node (lf 118208171548823) (lf 62128917192783) (lf 3424553) (lf 123159664394326)) (node (lf 126455515504802) (lf 139103322218653) (lf 3539287) (lf 126455515504802)) (node (lf 103366442524836) (lf 893035) (lf 3408255) (lf 103366442524836))) (node (node (lf 10035244958226898321416) (lf 127008023060679) (lf 139104060407996) (lf 1925283)) (node (lf 10404224882845128286226) (lf 132505178579145) (lf 3424565) (lf 15772467302)) (node (lf 1925293) (lf 52232641437727) (lf 3424613) (lf 1925293)) (node (lf 4228358203) (lf 139104396091565) (lf 136349106503696) (lf 4228358203))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685107355) (lf 62129856897071) (lf 10200834072)) (node (lf 10403094675) (lf 44535120453701) (lf 1720444884832075870) (lf 16912449571)) (node (lf 1279055281468424204) (lf 132506252353681) (lf 3408183) (lf 16107044971)) (node (lf 1417261) (lf 105785658223678075989245982) (lf 3424615) (lf 1417261))) (node (node (lf 4630683653) (lf 139100905971869) (lf 1657386792527724592) (lf 10940022812)) (node (lf 29139004465157) (lf 1695939) (lf 3449251) (lf 13422362691)) (node (lf 1286289) (lf 1540282755446358086) (lf 3227975) (lf 1286289)) (node (lf 7449468967) (lf 23623114832) (lf 3441009) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 1597507) (lf 2040023) (lf 13087522846)) (node (lf 47830433718279) (lf 7449747535) (lf 3424537) (lf 16913031292)) (node (lf 303109) (lf 1008925627905540248) (lf 3375445) (lf 303109)) (node (lf 3959857203) (lf 1612349146650951718) (lf 3187075) (lf 3959857203))) (node (node (lf 684626317392527492) (lf 56630151028807) (lf 8255135803) (lf 13422362659)) (node (lf 13745439023113) (lf 53331750395921) (lf 3244331) (lf 136353804124246)) (node (lf 162730942447652) (lf 69825498701915) (lf 3318163) (lf 162730942447652)) (node (lf 4228276247) (lf 1958123) (lf 83572547584016) (lf 4228276247)))) (node (node (node (lf 1597573) (lf 68723570860061) (lf 69826438291503) (lf 109961363914776)) (node (lf 15944596496403) (lf 1477224663142154248) (lf 14093884496544365527102) (lf 12080144436)) (node (lf 52231030431767) (lf 745555) (lf 3522871) (lf 16912449643)) (node (lf 4094009381) (lf 123710025162911) (lf 3178861) (lf 4094009381))) (node (node (lf 11074084997) (lf 4228243487) (lf 1085498367919390896) (lf 117658213859356)) (node (lf 99516071190675) (lf 1925339) (lf 3547567) (lf 15033172035)) (node (lf 1843345) (lf 14430036119) (lf 3457353) (lf 1843345)) (node (lf 1450033) (lf 7315677253) (lf 3359091) (lf 1450033))) (node (node (lf 1677795335) (lf 811075) (lf 2039929) (lf 126454441230366)) (node (lf 2080563207) (lf 14966989007) (lf 3244315) (lf 126457259802696)) (node (lf 385063) (lf 8255168603) (lf 3490133) (lf 385063)) (node (lf 33538661834773) (lf 136904835915977) (lf 3416479) (lf 33538661834773))) (node (node (lf 25840603766799) (lf 56630687948871) (lf 1711436586065690684) (lf 15033172003)) (node (lf 1261021641035644936) (lf 62128917192721) (lf 3457327) (lf 15033262176)) (node (lf 385069) (lf 53332690001951) (lf 3440993) (lf 385069)) (node (lf 170428463464470) (lf 7584194605) (lf 13087408144) (lf 170428463464470)))) (node (node (node (lf 1335443) (lf 68723570745373) (lf 1974385) (lf 10201423896)) (node (lf 1946329107) (lf 8560262138234951729288) (lf 3195139) (lf 123157382692916)) (node (lf 10671579287) (lf 5570600981) (lf 3244349) (lf 136355548954736)) (node (lf 15906218149) (lf 140202699514015) (lf 3342701) (lf 15906218149))) (node (node (lf 4764803079) (lf 17114325179) (lf 1007699) (lf 15771861020)) (node (lf 1237015) (lf 7315529805) (lf 3244301) (lf 876611)) (node (lf 811043) (lf 123709622509721) (lf 3244363) (lf 811043)) (node (lf 7583703085) (lf 195720318304292) (lf 3252619) (lf 7583703085))) (node (node (lf 40133852209157) (lf 5167980613) (lf 3080313) (lf 136350046027806)) (node (lf 87421443301523) (lf 1712209) (lf 3522847) (lf 136352864600136)) (node (lf 6912532487) (lf 139103322218715) (lf 3424599) (lf 6912532487)) (node (lf 1387137825643986964) (lf 136355080093896) (lf 3539325) (lf 1387137825643986964))) (node (node (lf 927837191354318991) (lf 98531217821735768159698950) (lf 16980476124) (lf 876579)) (node (lf 1269787) (lf 114912858284177) (lf 3326257) (lf 138553498501216)) (node (lf 10994736881380318609442) (lf 52232909938719) (lf 3539297) (lf 10994736881380318609442)) (node (lf 12416622745) (lf 8389500973) (lf 126453501706256) (lf 12416622745)))) (node (node (node (lf 1409359877) (lf 12685058205) (lf 62129722499121) (lf 138548666662936)) (node (lf 1946361877) (lf 1695949) (lf 3293443) (lf 131953475846196)) (node (lf 15100797081) (lf 22817570836) (lf 3277119) (lf 139654620758136)) (node (lf 4228259887) (lf 193520556818512) (lf 3309935) (lf 4228259887))) (node (node (lf 4765048839) (lf 1564849) (lf 679987) (lf 139648446742556)) (node (lf 17044108140551) (lf 15906611405) (lf 3277079) (lf 16107724912)) (node (lf 3557138469) (lf 136904298930377) (lf 3244369) (lf 3557138469)) (node (lf 16174686381) (lf 61029808136231) (lf 3449251) (lf 16174686381))) (node (node (lf 4899151881) (lf 565253) (lf 8389615707) (lf 12080930868)) (node (lf 118207768879239) (lf 53331750412305) (lf 3457321) (lf 126458199326806)) (node (lf 3288653861) (lf 139103053652125) (lf 3490139) (lf 3288653861)) (node (lf 103366442524820) (lf 909419) (lf 3441023) (lf 103366442524820))) (node (node (lf 1543675923) (lf 118210990497927) (lf 2089087) (lf 16107044899)) (node (lf 120407194837147) (lf 132506252353741) (lf 3473717) (lf 131956831289446)) (node (lf 1433763) (lf 69825364418591) (lf 3457381) (lf 1433763)) (node (lf 4094124083) (lf 1080994218401956012) (lf 138548129792016) (lf 4094124083))))) (node (node (node (node (lf 1106053) (lf 1548349) (lf 69826572574799) (lf 10939990040)) (node (lf 10403111059) (lf 44535120437257) (lf 1720444884832075838) (lf 16912769148)) (node (lf 10537361557) (lf 8265082710607389065360) (lf 3424567) (lf 16108052592)) (node (lf 3288703013) (lf 123710025195735) (lf 3457383) (lf 3288703013))) (node (node (lf 4630814725) (lf 1564735) (lf 132507192107241) (lf 98966515908636)) (node (lf 1946329093) (lf 1794255) (lf 3457285) (lf 13423370312)) (node (lf 1843357) (lf 1540282755446358038) (lf 3342663) (lf 1843357)) (node (lf 4228243471) (lf 15101305049) (lf 3457393) (lf 4228243471))) (node (node (lf 1122313) (lf 565315) (lf 2089191) (lf 109961766567966)) (node (lf 5838675991) (lf 6375989319) (lf 3473689) (lf 17047249022)) (node (lf 3557072901) (lf 1117015867454570648) (lf 3391829) (lf 3557072901)) (node (lf 483379) (lf 1071984270166769830) (lf 3219847) (lf 483379))) (node (node (lf 24740957921293) (lf 56630687899719) (lf 2072701) (lf 13423108168)) (node (lf 1261021641035644936) (lf 62128917192777) (lf 3260715) (lf 138552827412566)) (node (lf 162730271342600) (lf 53332690034719) (lf 3342687) (lf 162730271342600)) (node (lf 3422871575) (lf 1941613) (lf 86871082516496) (lf 3422871575)))) (node (node (node (lf 1204359) (lf 33538661785629) (lf 110620845065368920025317422) (lf 117657945423896)) (node (lf 29138736029715) (lf 1477224663142137864) (lf 140203706269886) (lf 13087703092)) (node (lf 10551960982613777399830) (lf 679955) (lf 3359035) (lf 16913358972)) (node (lf 7315234853) (lf 140202833862863) (lf 3195245) (lf 7315234853))) (node (node (lf 13221568645) (lf 8523341871) (lf 1085498367650955440) (lf 123155772080156)) (node (lf 99516339658901) (lf 1053962173398220994) (lf 3383707) (lf 15033983072)) (node (lf 303139) (lf 999917878962077846) (lf 3490121) (lf 303139)) (node (lf 3288719377) (lf 6644342821) (lf 3391859) (lf 3288719377))) (node (node (lf 40133852209159) (lf 1614019) (lf 3080313) (lf 10604077086)) (node (lf 5838725143) (lf 16040714439) (lf 3522845) (lf 13422649416)) (node (lf 6912598055) (lf 12765696389844703002650) (lf 3539285) (lf 6912598055)) (node (lf 33538661720085) (lf 136905372803273) (lf 3441021) (lf 33538661720085))) (node (node (lf 43432789811215) (lf 56630687883271) (lf 208915598884924) (lf 15033720928)) (node (lf 153933305790472) (lf 101553901283135817486237712) (lf 3178801) (lf 15772418144)) (node (lf 385059) (lf 69825498701903) (lf 3473761) (lf 385059)) (node (lf 170427658059798) (lf 68727060930637) (lf 109960827043856) (lf 170427658059798)))) (node (node (node (lf 1597587) (lf 11658617006051033448476) (lf 62129856946257) (lf 15771828248)) (node (lf 3556941843) (lf 8560262142083443769480) (lf 3227907) (lf 126455917625396)) (node (lf 10671595665) (lf 22817685572) (lf 3277117) (lf 138554572243056)) (node (lf 15906349229) (lf 9371954918371161129118) (lf 3211631) (lf 15906349229))) (node (node (lf 2617368583) (lf 17114325167) (lf 1007667) (lf 131951865233436)) (node (lf 17044108140563) (lf 7315497029) (lf 3244303) (lf 1925187)) (node (lf 1351843) (lf 136903762043081) (lf 3293515) (lf 1351843)) (node (lf 7583703057) (lf 195719646969892) (lf 3375481) (lf 7583703057))) (node (node (lf 1677860873) (lf 598085) (lf 3080313) (lf 138549069316126)) (node (lf 118207768879251) (lf 53331750412361) (lf 3375401) (lf 138551887888456)) (node (lf 6912598055) (lf 139103053766813) (lf 3473751) (lf 6912598055)) (node (lf 1387141674136010772) (lf 136355549880520) (lf 3359103) (lf 1387141674136010772))) (node (node (lf 1187857) (lf 118211393167559) (lf 16980476092) (lf 1925155)) (node (lf 32437673631771) (lf 132506252353743) (lf 3375413) (lf 139653010145376)) (node (lf 1433773) (lf 69825364451359) (lf 3375461) (lf 1433773)) (node (lf 16711622837) (lf 110016824881924623630434348) (lf 15771762704) (lf 16711622837)))) (node (node (node (lf 2483101701) (lf 16980091061) (lf 1657386792662171728) (lf 139648178307096)) (node (lf 29138736029701) (lf 1679555) (lf 3326211) (lf 136351522422836)) (node (lf 1302673) (lf 1761367) (lf 3350935) (lf 139654889193596)) (node (lf 7449485359) (lf 23623114846) (lf 3342703) (lf 7449485359))) (node (node (lf 10134560903) (lf 12685090993) (lf 1666398938913718322) (lf 10603487262)) (node (lf 2080579607) (lf 1695823) (lf 3326231) (lf 16643981379)) (node (lf 368677) (lf 123709622395033) (lf 3260753) (lf 368677)) (node (lf 16174686353) (lf 1612349146651181126) (lf 3473785) (lf 16174686353))) (node (node (lf 79791760533807327459983364) (lf 112163408068740) (lf 8389615675) (lf 548899)) (node (lf 711652314142883974) (lf 53331750395977) (lf 3522857) (lf 14362173526)) (node (lf 2617548809) (lf 1008927827197264028) (lf 3162463) (lf 2617548809)) (node (lf 101167217803412) (lf 876643) (lf 3473791) (lf 101167217803412))) (node (node (lf 3422740499) (lf 127008023109831) (lf 69827243663423) (lf 16107462768)) (node (lf 837756402579759250) (lf 132506252353737) (lf 3506485) (lf 136354877866086)) (node (lf 1925295) (lf 69825364353055) (lf 3539301) (lf 1925295)) (node (lf 8254890043) (lf 1957999) (lf 139647641436176) (lf 8254890043))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15b2390c2670649 0x1222391c4c50b7a 0x1c9e118872588b6 0xc5a394c30b064d) (w 0x152c395c46b086a 0x15f425284a90b9e 0xfa412b83b90af6 0x8d411b81828e5b)) (q (w 0x8de21a8488846b 0x74a397c5cd0af1 0x772398c1c30146 0x1542399c21d03ea) (w 0x10ec0f747358bb2 0x12ac2c3850b0786 0xcac2ab85590952 0x140a254c26702a6))) (q (q (w 0x1ce626087378bb2 0x28c0e180eb03da 0x1cf61b887268e77 0x15ac39fc5cd0b95) (w 0xe7c3a1c46b0e83 0x123a3c3f30e8b 0x7aa3a4c04d00a6 0x13940ba822f029a)) (q (w 0x1d2e00284970932 0x121a3a6c0c701d5 0x21407f474f8802 0x1cd42604085820e) (w 0x122421b81ec820f 0x12ac2ee850b0ea3 0x1d4e2aa8559094a 0x7b23aac43d064d)))) (q (q (q (w 0xc2c18c47578386 0x1d6e2ec85d68eb3 0x35606a80d90031 0x3661c58277065d) (w 0x195a3aec09b03a5 0xefa3afc6f50242 0xd0436547618756 0xcfc36a47638686)) (q (w 0x18423b1c7630de6 0x1d8c30d860d067a 0x175c2ec85b68ec7 0x17642a2476588a6) (w 0x48432a47678aa2 0xf3c38c47698de6 0x1dae22c84410db2 0x192a3b6c5c70a65))) (q (q (w 0x11e23b7c12b0236 0x17642b44771843e 0xe8c3bac5d70ee7 0x12bc2d6843e8eef) (w 0x1de62de84fa8b5b 0x1dee36583390db5 0x1dec19a833f0d91 0x11613e8044867f)) (q (w 0x1dee2c385a90aad 0xeda3bec73709ed 0x17342a3477f8872 0x15423c1c56b0f03) (w 0x15cc2b847738ee6 0x1e1e2de85488f0b 0xcba3c4c4350909 0x48c310478b84fa))))) (q (q (q (q (w 0x1e3e2ec85c88f1b 0x1a7a3c8c3cf08b1 0x7aa3c9c6910686 0x7aa0d1c1a70346) (w 0x70c0ea41a78a06 0x1e5622286e88a07 0x17642d047978882 0x114c25585c08b43)) (q (w 0x159429b45718ae2 0x1e660ba829b09d2 0x1b543cdc4450d91 0x1e7e13e80188f3b) (w 0x13ae0ba84a109d5 0x1e8627c85cd0b71 0x1e9628187a388a6 0x12fa3d3c22508f1))) (q (q (w 0x173427c44bf8942 0x1a0c36080188f53 0x1eae1fc847a8d83 0x15cc27f435d86ba) (w 0x1ebe0ea87ad8a9a 0xd0c37247b18636 0xcec36447b38672 0x152a3d9c7b30daa)) (q (w 0xedc18d857d0b52 0xc743c183a48f6b 0x1ee62b9854c8f6f 0x1e7a3ddc12b0d29) (w 0x4ac36d479f84a2 0x1efe1f3847a8f7b 0x16e23e0c5bd0b75 0x17642c047c38f02)))) (q (q (q (w 0x12223e3c5770f8b 0x13a40ba47c988c2 0x16862d085d689d3 0x113a2ebc35b0f4d) (w 0x8dc19347cb8f86 0x190432280188f9b 0x36c06e80d70c8b 0x1aac06a86488f9f)) (q (w 0x173a06ac7cf0cd6 0x16f42e747798ef2 0x1f460e181d08f9f 0x165e14d876d0b2d) (w 0x16f42aa47d3881e 0x14aa3ebc5dd0fab 0x1f662b6852b8b7a 0x1f761d187db851a))) (q (q (w 0x141e2ee85bd0a0d 0x17923efc48903d6 0x16d424b47e180b6 0x1f9600284e50fc7) (w 0x14d226dc5bd09b5 0x1f8e14d80050fc6 0x11ba3a1c7430735 0x11ba3f3c4a30b96)) (q (w 0x10cc1da47418e82 0x1fae1b583248fd3 0x3f607e835706a5 0xeda3f6c1c303d5) (w 0x1dd424447ef8286 0x127e250849e8fe3 0x15e418b84390765 0x1dda250c4a30a8e)))))) (q (q (q (q (q (w 0x15622bcc73d06e2 0x1fce28587778ae6 0x11aa3fac14302c9 0x10e418d47f788b6) (w 0x1fee05483188ff3 0x1eda3fec45b08dd 0xee23dbc2e904ae 0xb9c1d147ff8286)) (q (w 0x12bc2b4839e9003 0x1d041cf48038aa2 0x20163f981ee8e83 0x14ba403c73f0985) (w 0x12b4265452f8ae6 0x202617683a28997 0x189a405c257062d 0x1e1c2e7480d813a))) (q (q (w 0x11bc21a8318901f 0x129425585cf0a9a 0x12255c4fb09fe 0x69a27dc499092e) (w 0x152418c41a7895e 0x74c2e7843d094a 0x1b62252c4ab08de 0xfa423544af84ae)) (q (w 0x15360a181d48a93 0xc2c18c87670fd5 0x204e21e83189023 0x13e627c854703aa) (w 0x20561b588030fd5 0xa2a40bc05701dd 0x95c348481980ba 0x2076275859e9037)))) (q (q (q (w 0x137a40fc2b708d5 0x12b428644df895a 0x208e05185029043 0x5d2256c4ad0a01) (w 0x27407845018fca 0x1f663ec83a48fcb 0x5d2255c4ab03a5 0x10ec0f544e589ca)) (q (w 0x209e4078318904b 0x10d4235482988d6 0x15142e4882b8632 0x20be21983b2905b) (w 0x60a29ac5350535 0x10d423748318432 0x128c2a385cb062e 0x169e2d485a69067))) (q (q (w 0x20d61d284250ade 0x14a241bc2570511 0x137c0b348398e5e 0x20f604e862a9077) (w 0x75241fc72f09b1 0x8c439d48418146 0x16a4296473b817e 0x2032421c4c70a5b)) (q (w 0x210c078480d8146 0x3c439183a4908b 0x7c2391c05705da 0x1e042614847817e) (w 0x124c24880049093 0x124e11888468923 0x212e25185470631 0x131c26ec5a909b9))))) (q (q (q (q (w 0x213e4028328909b 0x214618c884901d5 0x2102429c8490631 0xe7a42ac12f0266) (w 0x15c2f8485786c2 0x216e06180ee90b3 0x126424b8749000a 0x28c0a184f8892f)) (q (w 0x13162de84c48933 0x17c227cc30b0fd5 0x3c402b8749823e 0x1cec25186490986) (w 0x7ba24cc0a30932 0x172c235485d8386 0x27c07844a38946 0x217e21b846e8b97))) (q (q (w 0x195a430c5d909ad 0x7e422c4863819e 0x84c05484aa90cb 0x103c09a881c90cf) (w 0x73416281a9087e 0xf6c0c884170416 0x11bc1cd84850e4a 0x15a42ee85b108d6)) (q (w 0x17642de85730b92 0x20442a885550ab2 0xdac22d830b09f2 0xa6c3b68560839b) (w 0xca22acc3850aab 0x20c22d8c1f30fe6 0x1684210421b8436 0xd04432476d890a)))) (q (q (q (w 0x20c626f8164903b 0x754432c43b0769 0x1d64407846e90d3 0x16c2407c2130152) (w 0xefa2d8c231019e 0x1212435c3290872 0x3e43cc486d8802 0x168421140f981ee)) (q (w 0x1ca43eb848c8b43 0x21c63e7857a90df 0x21ce02e80570bdd 0x21d610f870f0435) (w 0x1602429c85301d1 0xf04236878f8f1e 0x11ba43bc3ab07d2 0x1dec1944827904e))) (q (q (w 0x5e40a481da90f3 0x3a642180e890f7 0x762421c5cd0b05 0x20e4145487d8276) (w 0x102c20687989073 0x220621c83c290ff 0x10842d2c5bd0b49 0x21da441c3c10b0a)) (q (w 0x220a43bc45b0802 0x220e1d5840107d2 0x7ca393c37d0e4d 0x1774284848d086e) (w 0x16142c385bd0b52 0x10ec28681f2910b 0x22142f183c10a42 0x8c4067837d0e4e))))))) (q (q (q (q (q (q (w 0x221644283c08a1b 0xed22bdc5bd0af5 0xfd409f847110e2 0x1b441e7870690e3) (w 0x22261f38476910f 0x151a2c3c5a90b0d 0x206c18d45479086 0xf0a421c2830616)) (q (w 0x854438488b82a6 0x1606430858090e3 0x15f2036c06d01f1 0xf2422c40f98b52) (w 0x1f3e3e785ba8afb 0x116c430c44f08de 0xc9c39a85b6911b 0x1ca2447c30b089e))) (q (q (w 0x1d9439248918fae 0xac01681d89127 0x113c3e183188057 0xdf444887268f87) (w 0x22c18c4895819e 0x1d643b38728912f 0xa3a44cc37d0ecf 0x127c002489b85d6)) (q (w 0x227602d828e893f 0x194a286c4010a19 0x151418b489f819e 0xf022a8c5510bb2) (w 0xc2c3e148a18756 0x16962d285ba9147 0x386004800701c1 0x11e40ca835907f9)))) (q (q (q (w 0x21f22ddc1db08ee 0xeac1e1487d840e 0x1c5a453c267114b 0x16122fec5fd036e) (w 0xbac2f245858b7a 0x135629084d48b7b 0x1b5a2f2c33d0f21 0x4e40ad48a984ae)) (q (w 0x56e12882808273 0x36212fc24f04bd 0xf8c1fe40d98662 0x52609b81488503) (w 0xfda1fec0af0e65 0x92413843f787b6 0x9d6124827484e3 0x1042139c24904e5))) (q (q (w 0xf74207441187ba 0x6060c0887a881f 0x1d2a399c3dd10fd 0x1274002474b825e) (w 0x125624a8004893b 0xa2002c49b0009 0x13840ba4029894e 0x129e27181748937)) (q (w 0x6aa0bac4e702e9 0x143c10141ab89da 0x80e288820289c3 0xa6a271c5310535) (w 0x14dc14d44e78a66 0xa6e29c829a89db 0x10fa1a7c55d069d 0x16cc21f450f8b5e))))) (q (q (q (q (w 0x13462ec84d0887f 0x80a270c5d909c1 0x173428742038b9a 0xa62d480288a1f) (w 0x13220d5c5a90355 0x15cc26944c98ae6 0xd3e2b9834e89a7 0x12ea267c521099d)) (q (w 0x17142af44bb8a42 0x126e2e2849a8a23 0x163a271c5c509c5 0x171c24a45218b8e) (w 0x129e2e384a6892b 0x1492273c5c709cd 0x166c29f45258b6a 0x162cd80048a63))) (q (q (w 0x12e20bac59b02e9 0x15942a044b98aca 0x14de2b285628a67 0x13b224ec5650939) (w 0x147c28c44ed8aca 0x13d628f84f48a33 0x62152c2a50031 0x1ae400c424f849e)) (q (w 0x91612280188a3f 0x62128c2510031 0xaac00c429f853e 0x14e635380188557) (w 0x6229fc6c50031 0x1af400c45418d8e 0x157e35580188abb 0x622b1c6b30031)))) (q (q (q (w 0x1abc00c45658c16 0x163e34780188ae7 0x622cdc5ed0031 0x5c15740198c52) (w 0x16a633182ae802f 0xaba006c00d055d 0x19ec2d440138026 0x147e33c851e855f)) (q (w 0x14e2122c6610489 0x1a1c29f45398cce 0x150634585408a7f 0x157a2aec67f0ab9) (w 0x19cc2b1455f8cd6 0x159630385648ac7 0x163a2b9c66f0ae5 0x17a42cd458f8cba))) (q (q (w 0x6631280188b37 0x1b022d4c14310d1 0x1c2c0068013002e 0x15ec43281d08b5f) (w 0x11b42ea85cf095a 0x7b22d9c14307d2 0x11e22dac5e31042 0x176a0cbc281032e)) (q (w 0xfa422d87270946 0x11443d081d28947 0x62c15b87988b8b 0x171e1da83b707b6) (w 0x173634e84010d2d 0x44a0cbc19708e9 0x44c037810f00da 0x43e07c83b480db)))))) (q (q (q (q (q (w 0x16cc0e8843309fa 0x16cc21b83e90286 0xc601881da8b67 0x10cc23541818302) (w 0x1766397873f076a 0x17a6187830d0fc5 0xc722f6c845051d 0x274305c0f11092)) (q (w 0x198e3ec828e8c53 0x19ee1f582e31069 0x10e40ec813b076d 0x1a3e18e83170116) (w 0x1a3a0cac1950501 0x17a2347c7810e5e 0xaf40ca46a7809a 0x65623b847903b6))) (q (q (w 0x129625284370955 0x53e0a781550a01 0x13ea0c0c18103b9 0x54c1e044ab8172) (w 0x13a2355c3ab0802 0x7a41158165027e 0xd943e446af845e 0xb6c171829a8d67)) (q (w 0xdbc1f5829a8d73 0x1acc35c83a3084a 0x2e424f849d0d5e 0x3c40758053009a) (w 0x5a40f480ec8d5f 0x1b16241839a8d7b 0x7c2363c3eb083d 0x3c2393c0ed02c2)))) (q (q (q (w 0x54c45047a18132 0x1f661b3839e8f93 0x211607781e902d1 0x1d4611880bf0ea1) (w 0x514434c1c70a01 0x108a43dc16703d6 0xf7421046c58d8a 0x4bc0b2487f87b6)) (q (w 0x91c18b48ab8262 0x24428048ad8496 0x1af409f814502a2 0x3f235ec16b02d2) (w 0x11841a740fd8726 0x133429a80fb06ca 0x24402685e909f6 0x1abc35e809d0142))) (q (q (w 0x132c1158231045e 0x137c45585b70eb6 0xb8c16d887f0b86 0x1e142df85a70d8a) (w 0x132c42240fb8b82 0x27418c434f89be 0x15d42d586c48727 0xd3e02b82ed069e)) (q (w 0x3c418c80530d4d 0x204c0f644cd813a 0x1a9e2f483168b57 0x28404880c3093d) (w 0x3aa357c0f101de 0x127a35ec0b90122 0x1abc362c053009a 0x1ae41d246af8d7a))))) (q (q (q (q (w 0x22b4422c6af0d7b 0x169c45586b310fe 0x137c3c0875b0f0a 0x16dc2e085bf0996) (w 0x22be22b85c30b72 0xd943598775073d 0xfac203829a8d67 0x15bc2d384250846)) (q (w 0x15be35788450d72 0x127c0e380b903d9 0x4fc0a8814d09d6 0x22c60b58169028a) (w 0x22ce05c81c903d9 0x1b1645986c51161 0x1cdc2b686bd09ba 0x15bc26084c7098a))) (q (q (w 0x13742df456f8d66 0x22ac35ec4570d67 0x169422b48b18d02 0x3ea2d2c70910fe) (w 0x115c2dc8781115a 0x22d61b2839e81f7 0x17fa07dc0fb115d 0x1334224863d024a)) (q (w 0xeca457c2db05c6 0x22de123824d1112 0x132c1d282ed115d 0xebc28748b98f0a) (w 0x3bc0b5816903ce 0xed41f684e89177 0x10ec0e3814d02be 0x39424e81ed03e2)))) (q (q (q (w 0xd3405088bb009a 0xc341cf8319062e 0x22cc1d286af0d72 0x170c26f84cb1042) (w 0x22dc2e087850f02 0x39622b85b90e5e 0x2de04880b701d5 0x17043c088b90b85)) (q (w 0x115c2dc872f116e 0x215e42b848e916f 0x17043c280e5044e 0x11dc1f3842107fe) (w 0x1ba422b85bf0b4e 0x22c42d280fb116e 0x3ee08f85fa81cb 0x8c41a785a58caa))) (q (q (w 0x1afc38486810ade 0x1d6c11b8318869f 0xe7c2b585690f02 0x1e0439b85aa8adf) (w 0x2fc07584c30982 0x22de224871c8b57 0x39607286e5069e 0x22c1a7c13b03c1)) (q (w 0x136c26280f102d6 0x136e05f80ee898b 0x23605c808d01d5 0xe9245cc3ab1115) (w 0x22ee33d84cd05b6 0x7aa072c21f01c9 0x95c14748bd886e 0x7ba460c05d117f)))))))) (q (q (q (q (q (q (q (w 0x54443448c382a2 0x1c9c0f881ed0142 0x10041df47279166 0xb8c1d248698756) (w 0x28412e8028918b 0x3ba014c14500a6 0xe92463c04d017a 0x232622b85c10f0a)) (q (w 0x232e09781350769 0x3c40f283150a1d 0xed41d9816301de 0x21141f083df090e) (w 0x232420d841d1196 0x1cbc2e184cb116a 0x1e142db875b0b72 0x3ba0f2c4570b82))) (q (q (w 0xe142e380bf02c6 0x22bc0b9829907be 0x1e140d881b7073e 0x1abc2b382db0b82) (w 0x794464841d1196 0x16e43c0872f115a 0x39422b85c30996 0x2f402985e882e7)) (q (w 0x3c418c82db05c6 0x192404e83a501d6 0x17c4092811f0c5a 0x5cc33486a90dbe) (w 0x170c26580e5036e 0x17043c285b90f02 0x30c255417388ae 0xa6602e80ee83cb)))) (q (q (q (w 0x1bfa18ac0bf03d9 0x13043e286ab0896 0x1c2434088b5108a 0x8c439344ab8d7e) (w 0x47c32a4567817e 0x208426585670e4f 0x6d40d884ab0aea 0x17ec35f87090d02)) (q (w 0x5cc37288b7036e 0xfa41d940e581ca 0x5ce123824d0d86 0x126c123c513042d) (w 0x13ac35c44ab83fe 0x11ac1d2845d03fe 0xfa42ec456788e6 0x17f4092863a915f))) (q (q (w 0x4bc45786848bfb 0xf84235870c916f 0x13342fe48cd87b6 0x1c341d282db05c6) (w 0x1e042e184cb082a 0x1cbc0b985c10f0a 0x17f622b85b9116e 0x11ac1f0845d0d71)) (q (w 0x1abc2fe83a5083a 0x1e1439f85c30996 0x22dc39781730b82 0x17f607284570b72) (w 0x11740ff84e3048d 0x11cc23582db05c6 0x22bc1f4813f084a 0x147245bc87f0e7e))))) (q (q (q (q (w 0x5d60fd823302ea 0xa6c21182cb0745 0x195a28ec87f0d72 0x1abc28e87d90232) (w 0x132c33d88bb0c76 0x5cc2e087850f02 0x137c45585b90e5e 0x16fc2d3887f0b86)) (q (w 0x133445b451d88ae 0x14741d282db05c6 0x1e143c084cb0396 0x16e439781730b82) (w 0x170c26f88ab01ca 0x16fc2d385fd10fe 0xf84255417388ae 0x11aa255c47308d6))) (q (q (w 0x159e2b3851d87c2 0x2234237845d0ab1 0x159c20e83a48bfb 0x83422f846e883b) (w 0x133409286388acf 0xb6c17184cb0f0e 0x10741d285d50b9e 0x6c435f87090d02)) (q (w 0x1c6c0db85fb036a 0x12ac0b187e4883b 0x15ac265873f115e 0x1a040e5841d0aea) (w 0x3940b9871b07d2 0x1aba0d8c1b50362 0x1ae434088af0986 0x6d635f870908ba)))) (q (q (q (w 0xc642a784cb0d5d 0x6d409f8217013a 0x7fc21a86810396 0x117435c851908e6) (w 0xfa441a870908d6 0x17ea0dac71b0d7e 0x1e1445d8639024a 0x173c2e984cb0f0e)) (q (w 0x20d417681b50baa 0xfa435f87090d02 0x6c407281730e36 0x6740cf848681cb) (w 0x4c401c849082e7 0x2441d880ef02ce 0xc6418b80570142 0x138c299830d05de))) (q (q (w 0xb0c1fb858d0b26 0x22b41d2839f056a 0x132c0c581b187b6 0x16e43c085c309be) (w 0xa0c22b85c10f0a 0x7fe1fd8476836b 0xbbc20ec6af0a85 0x150e357829a8a33)) (q (w 0x22d41b881190c9e 0x2f605e87e28b27 0x46405f84490cb1 0x146402b80ef0b26) (w 0x17043c285c30996 0x164e161825b08ae 0x10762e184cb0839 0xa0c3c088ad0b25)))))) (q (q (q (q (q (w 0x6d4250872f1196 0x3941d2839f0b72 0x18ee22b85c10f0a 0x19ee31988b50a85) (w 0x27433d84490c79 0x1074177805701e2 0x17043c285c30996 0xe7c31d841d8586)) (q (w 0x22b42e08785074a 0x1cbc46582830f02 0x3940da84a104b6 0x13c20dac4570b72) (w 0xad40dc83f70a42 0x16341fb45218316 0x62c15a863b89c6 0x95c2c9467b87b6))) (q (q (w 0x22b439788cb0942 0xe7c1d285b90f02 0x164e22b85c10f0a 0x164c12b825b0839) (w 0x87c44488cb0942 0x16e43c088ad0e5e 0x17043c2839f074a 0xc34405441d88ae)) (q (w 0x62c33d81b10b27 0xe941cf82c3115a 0x128420e88a88363 0x132c07281b50362) (w 0x16e43c085c309be 0x6c622b85c10f0a 0x5ca0dac3db0c75 0x10760ce819b117a)))) (q (q (q (w 0x18ee0dc849b09dd 0x19ee17784e30a75 0xfda35cc22b03d5 0x71c35c43f78316) (w 0x1f960b081ee8d73 0x20d6265882101de 0xf0a43fc3df0769 0x2f42ac48898876)) (q (w 0x6e427a829a817b 0x5cc0c483db07e6 0x22341b2836f08d6 0x66c0f844f588b6) (w 0x7f428748a9833a 0x197c35a824d0c76 0x13d40b981890496 0x13d639f845b111a))) (q (q (w 0x147235ac19d03d5 0x15c27a451d87b6 0x1abc098812f02ce 0x137c26588ad0536) (w 0x16dc3ad87810b86 0x1e141d282c30a3a 0x11ac1f983650b82 0x115c2dc873f08b6)) (q (w 0x4c4097816689eb 0x13d607284f4916f 0xfcc186880b05dd 0x1444299846b070a) (w 0x18ec27784f308be 0xe16161851d0372 0x14461fa818908e5 0x145c12b853105dd))))) (q (q (q (q (w 0x13341868217062e 0x170c26585590bfa 0xe94161873f0a3a 0x1e0445685c10f0a) (w 0x128228bc4570b72 0x145a298c3f304b6 0x14443c0838502e2 0x17043c283a50e7e)) (q (w 0xe1622b85b90a62 0x5c412b82171065 0x144c29d81b905de 0xe143ec84e309de) (w 0x14742e184cb099a 0xe94161873f0a22 0x1e0445685c10f0a 0x5c622b85b90a62))) (q (q (w 0x174279853305dd 0x5c40b788b70372 0x1cfc28885c309be 0x17043c283a50586) (w 0x5c622b85b90a62 0xeb40b381e70b59 0x117418683170762 0x27404880bd0956)) (q (w 0x3c407788b70052 0x5c402b8079035e 0x16fc2db88ad0a62 0x1e042e184df0996) (w 0x16e439f85110a3a 0x17043c283a50586 0x20bc235402988ae 0xa203cc3f30566)))) (q (q (q (w 0x6c407281cb09ea 0x115c2e08785073e 0x5c601d83c2817b 0x6c60cf819b1141) (w 0x79e02980a101e1 0xc6418e825b0bd1 0x2443f14385915a 0x5c601c81708957)) (q (w 0x3bc266c4cb0b85 0x14841da44e388aa 0x20d445481630876 0x13be265882101de) (w 0xeca279c44b0e05 0x1740b344f58756 0x13be02b84ee8a27 0x121228bc21f03c1))) (q (q (w 0x115a290c3e107ba 0x104c24744cd899a 0x14ee02e828c8a67 0x11b22acc3db10fd) (w 0x17f63f483f50312 0x216a3f1c3fb0291 0x8c0b347e9809a 0x2440408318905f)) (q (w 0x514029816a8103 0x216e29785c0906b 0x21d610f868710e9 0xcba43fc6bd02d5) (w 0xd8419748bb816a 0x24427d853c917b 0x13402b838505de 0xad425048cf915a))))))) (q (q (q (q (q (q (w 0x98445e48d18566 0xec423548bd816a 0x17a429a8317069a 0x5a4040803909f6) (w 0x147446780ef02d6 0xd3616188ad03ce 0xb0c45680570a31 0x1e141d2839f11a2)) (q (w 0x132c2dc87810b82 0x1ea28cc4570b86 0x53403582ef00e6 0x12d425b853d017e) (w 0x4fc01c809d09f6 0x5ac0b480f10102 0x146445681e701de 0xe941cf88d10586))) (q (q (w 0x137c25d87810f0a 0x170c2dc85c10996 0x2f407284571162 0xf6c01c85e880d7) (w 0x3bc0b488ad062e 0x132c26f87810942 0x170c2dc88d105ae 0x182c05084570cc6)) (q (w 0x17412b887f025e 0xeca035c0bd00d6 0x121a039c3db07be 0xd3c0b2407b88c6) (w 0x2f62c385be8103 0x88c0ff42ef88aa 0x88e00b825083ff 0xd3e15982b50e55)))) (q (q (q (w 0x1a9a25ac59f081d 0xb5c16f828b0076 0x1e040f388c104ae 0x3bc2e0852f0b72) (w 0x115c2e184cb00ba 0x12ee3e486dc896f 0xe7c23e81cb0051 0xa622b85c10f0a)) (q (w 0x1e401484b70699 0x1cfc3c2839f074a 0x132c26f87810e5e 0x115c2e185b90b82) (w 0xa636f86a90cd2 0x123c22383ff0975 0x34009855e80f3 0x3ba1a6c6e1002e))) (q (q (w 0xe5432480bf09de 0xd841a8839d069a 0x1cbc3e2878500f2 0x16e42db85c10996) (w 0x7fc11a84550b86 0xaf4370866b0dc6 0x1b9c3b8821f08ee 0x8d41778078896f)) (q (w 0x1e6370866b03fe 0x137c075808b0101 0x170c0a980bf0996 0x192422384550dba) (w 0x1e41a8834d072a 0x1dc423b82bd096e 0x1b8c01486e7043e 0x19a446885428053))))) (q (q (q (q (w 0x132c2dc86df0d52 0xd941d282c30b86 0x115c2e08785073e 0x1ac07280290dd2) (w 0x1ae1f9829a8053 0xc5a03cc7db0749 0x22cc24b4081861a 0x95441084cb0a6a)) (q (w 0xe94331857504b2 0x16040b4439580ba 0x1c7422486e4892f 0xa3a25dc029096f) (w 0x17f2277c4c70a5a 0x1cfc397818b030e 0x147612b828a8a33 0x54c1db883f02cd))) (q (q (w 0x8bc275453d8756 0x11ac36283f50456 0x131c39f873709ba 0x131e22d84c30982) (w 0x1f2429287e904e9 0x120c29a84cb0f8a 0xe5412a85750ad2 0x17403c8663074a)) (q (w 0x59a03cc36506de 0x1a0403c42758b02 0x1b5425d86bf0e12 0xba407d43958052) (w 0xdc432a86d5072a 0x12221cac0290976 0x54c0b345818eb6 0x15b429588c08bfb)))) (q (q (q (w 0x1674207452b873a 0x10dc038848d0972 0x7b401b8153029a 0x1cdc3ad81130926) (w 0x2fc07784c109a2 0x95c31440378462 0xdc39340718c72 0x14ac17482d70bf6)) (q (w 0x1b5402e84bb072a 0x1aa01bc0e50052 0x1cfc046846b093e 0x1ae2ba856b0996) (w 0x1aa046c05701f5 0x132c07887e90132 0xacc314406b8aea 0x18e403583a50cf6))) (q (q (w 0x1c243408077022e 0x150a035c2830d7e 0x132c39f846b07e6 0x1c2434085750ad6) (w 0x28430541138d7e 0x2e406184fb04ba 0x7b2159c6bf0d02 0x22a4274822b038e)) (q (w 0x130426387370a32 0x13b415980ef0986 0x1c2434085350536 0x1ac2fd42b38d7e) (w 0x44c1d282b305ca 0x9d41e1406b88b6 0x30c24f8271028a 0x44e0a983ab0172)))))) (q (q (q (q (q (w 0x9d60f884830f91 0x3bc26087370f8a 0x149408942b382a6 0x21ea089c5350536) (w 0x1f2420e81870906 0x1f143ad84c502ce 0x15a42b6882109be 0x2e40a983a50aea)) (q (w 0x3ea1cac2b30186 0xacc089839505ca 0x1c6c10f844b0dfe 0x1afc384868100d6) (w 0x1b941b2836f0506 0x23425b83710caa 0xa425b83710caa 0xf0a035c03701ca))) (q (q (w 0x54c1d587c90592 0xf0c2938270811b 0x132c3e286af011a 0x54c1d585750ad2) (w 0x3bc39c849281cb 0xe5616a839c81f7 0x1fa207dc0bf01f5 0x15d407284b98996)) (q (w 0x112c37f839f0977 0xa0c37286bf0d02 0xa603580370052 0x16ba01bc27b052d) (w 0x1cf2035c2f305f6 0x1c7a262c4930a0e 0x1282263c65706e2 0x79c27d44d187ce)))) (q (q (q (w 0x1d020f3c8c7016e 0x20842c5450788b6 0xdbc1b285348a33 0x69e0d384d68a57) (w 0xeac0a984970785 0x5a442680ee892f 0x16ae04e85aa8a87 0x394357c2e50749)) (q (w 0xd9415980c30226 0x39625d839f06de 0x44e0de81bb0305 0x8d20c1c13703b5) (w 0x111401441bb83fe 0x1e1445a8844837b 0x11ac2ea85d30996 0x116c03c874283ff))) (q (q (w 0xe762b5839c8567 0x12ee34782071065 0x17ba362c3e90941 0x60a2f7c647023e) (w 0x88a393c625043a 0x1572111c27704fa 0x157638380170026 0xbe14b802f0521)) (q (w 0xc62395c20708e5 0x77239cc39f0f06 0x1e3c23540318062 0x1d0e1f4845b0d56) (w 0xed4450815d0841 0x1dd424244218b4e 0xa4a3c7c39f0eeb 0x116c24247db84be))))) (q (q (q (q (w 0xec441d85748fd3 0x1e4331839f0566 0xe64071834480f3 0xa0c07242b3837a) (w 0x47c2f880570566 0x1b740a984c50c92 0x19a422c84430f2e 0x7dc0de86df0d52)) (q (w 0x2fc32440e58052 0x192417487488567 0x110437484c500f2 0x54c36f86a90cd2) (w 0x1b741e786c900ba 0xa40de80e50792 0xc43f181da80f3 0x1b9c10f803188ee))) (q (q (w 0xa40fb81bd00f2 0x1aa433481fe80f3 0x1b8c22d83e90dbe 0xa43cb81bd00f2) (w 0x7fe10f819481cb 0x7dc03c80e50dce 0xeca014c029037a 0x9c203cc25507e6)) (q (w 0x5640f740e5807a 0x974050831c8aeb 0x1d2621a88608cc7 0x17022b8c571073d) (w 0xba41d148338f0a 0x100422d876c9077 0x1f7613387dc8edb 0x1dce1cf8773064d)))) (q (q (q (w 0x9962018265077d 0x1ca241fc4010915 0xc40ca4845819e 0x1d0421a87728063) (w 0x21ee2318488832b 0x20ce22788330735 0xe7a43fc8810e41 0x101c24247f18fe2)) (q (w 0x63e0c781b49103 0x226a454c77b0785 0x1f14435489b80b2 0xbfc218486b8e6a) (w 0x22c612b831c8863 0x1dca463c3ab0769 0x121a467c3630622 0xc623b2c45b0eca))) (q (q (w 0x4cc0f548d38696 0x31c19448d58262 0x16e43c088ac91af 0x1cdc2db48d988a6) (w 0x18a602e862891b7 0x2a43fd87ad03a5 0x237e1b6877291bb 0x236435f48e1819e)) (q (w 0x238e2dc845491b3 0x1152472c7cb062d 0x924445485b90b6 0x15fa126c7c5049a) (w 0x7dc0ee48e7895a 0x23ae0e1831491d3 0x5aa476c50f0a09 0x9342a248ef89b2))))))))) (q (q (q (q (q (q (q (q (w 0x143a126c8ad0d62 0x8c447546b18386 0x87c2f285ba915b 0x110c12645bb83ee) (w 0x23c646d8452849b 0x2362479c43703da 0x70c0e9424d849a 0x23d6118889291b3)) (q (w 0x22606b80ad0111 0x202a1a9c38706a5 0x87c01848f78f02 0x184166829291f3) (w 0xe5a166c0dd065e 0x8940f043978542 0xbc15d825e844b 0x1d540f7402f8522))) (q (q (w 0x99c0af828a91f7 0x8bc3cc48fd914e 0x116c3a248ff8456 0x240622d878e8e8b) (w 0x240e04b80ab093d 0x3400980170ac9 0xd541a949058c2e 0xbc417c801286a7)) (q (w 0x1c1c006855c920f 0x116c109846e8abb 0x242e108846e9213 0x1274461c0d11185) (w 0xf4194490d89d2 0x16dc410873503de 0x9ca487c0d10b86 0x1ddc39449118582)))) (q (q (q (w 0x133407549138a16 0x229c3bd832a922b 0x21e41e1477b84ce 0x245e1b8839e90f3) (w 0x4d409882670785 0x246e12b83b69233 0x247609a812f0e5e 0x144a48fc4010781)) (q (w 0x144e35e812f0262 0xc9a490c5d90b71 0x15c07847898f12 0x19941e7867c9247) (w 0x4c41e089190802 0x236c0f74925826a 0x4cc09888db88aa 0x9ec1e18670924f))) (q (q (w 0xcc41c6832f04c2 0x2fc3e286690c7e 0x249c2db80b5018e 0x181409a813108aa) (w 0x144c33249298256 0x144e09586051252 0x144c34086770b75 0x19de06381ee8b77)) (q (w 0x135c39b84450cd2 0x16ec332805d02ce 0x181409781330262 0x144e28986810256) (w 0x24642c4877709f1 0x201439445bb84ce 0xd0c30280c71253 0x19c41b585bb0cca))))) (q (q (q (q (w 0x111422186890cd2 0x4cc09884590882 0x144c2ddc66d03ee 0xf0420d83a49257) (w 0xf341e786710cfa 0x59c455805d0cca 0x142c26e85870f0a 0x4c406381ef0a12)) (q (w 0x19b409a812f0266 0x1a2220dc92b0a26 0x18fc118892b8882 0x24b620d86050236) (w 0xdb4496891303e5 0x181408d863f019e 0x19b409981310836 0x111433441f38a26))) (q (q (w 0x19b20f9c1f30837 0x19a43028513037a 0x6f406388da837b 0x4c40f986810c0a) (w 0x1a020dec1f50266 0x7ce0f9851388aa 0x22ac0d6821f0485 0x235411384df037a)) (q (w 0x6f60f985c31042 0x7ce34080c7124d 0x16b2336c2b70511 0x244e09a81330616) (w 0xfa448985770769 0x24aa489c135025e 0x6f4342891308b6 0x1812489c4450cd2)))) (q (q (q (w 0x137c45b805d0256 0x199433889190b16 0x244c33e85e50886 0x143a45bc4450cd2) (w 0x4d4099892d8616 0x22de0fb88b6925f 0x15dc3e289251255 0x19c433e83e9076a)) (q (w 0x4d409783cd079e 0x111433481bd0d0a 0x24ae3c08758924b 0x18fc063811b0c09) (w 0x4cc09881ef019e 0x162c41084450cd2 0x19f41e486711232 0x199422286691226))) (q (q (w 0x24742c14913924a 0x4d4098891e9233 0x244c45b85ba923b 0x116c1b584848b77) (w 0x95c25d88e2916f 0x244e2dd851291c7 0x247e1f4892108a1 0x18fa0f9c5bb03e5)) (q (w 0x249c067863f8236 0x7cc30285bb0d02 0x143a0f9c44b0cd2 0x148c273845d061a) (w 0x4cc18f825704e2 0xfcc33a865f0006 0x16e439783b71196 0xb240de8685025e)))))) (q (q (q (q (q (w 0x16dc3e283c30782 0x7cc33881351226 0x165c20840038262 0x197c0b7845b08ba) (w 0x232c1f483f30cea 0x6f434285b90e5e 0x1f141e183c10592 0x19c409a89130b6e)) (q (w 0x19a4497813103e6 0xe48985b90006 0x110c344891d0ce1 0x4c433b41358882) (w 0x2464453416f8266 0xf3c1e486650ce2 0x1df40b741bd8262 0xc32d812f1046))) (q (q (w 0x7ce3d1885482df 0x1efa1e4c0030cb6 0x48c3114597840e 0xf2430287fb0b77) (w 0x1a04001865b0616 0x188e10382428793 0xf2634087cb0791 0x74411381ad0c45)) (q (w 0x137c25688d51156 0x196c09781331042 0x162c09a46238006 0xf240de867d0c46) (w 0x99c2d8863e826b 0x1a2433883430cca 0x4d422c84410886 0xf2418581330262)))) (q (q (q (w 0x18140fc816f0c0a 0x11e2098c3c902de 0x1eb418c413586b6 0x4c6098841a82df) (w 0x4cc0ea80a90b75 0x4be001865b025e 0x1ea42dc81310a25 0x7cc340412f825e)) (q (w 0x1814001865b0262 0x8841ae4003825e 0x4c60a187a4825f 0xb7c16b80510d4d) (w 0xc05582890516 0x4ce1d587ee80a3 0x6f643987e10c19 0x7ec03e81710a01))) (q (q (w 0x5940ea81d1033a 0x137c25687ed03de 0xc0a981c31042 0x5940c481d083e7) (w 0x70c26f84ad03e6 0x69c0b2418982a6 0x1f240a981b10352 0x5c403e849c834f)) (q (w 0x7541db81ef004a 0x135c3d4872f0e6e 0xeac12681c309b2 0x1f600181530286) (w 0x12b40c4801d03a9 0x10fa0d8c24d0386 0xfdc24e845d061e 0x171c01082b70832))))) (q (q (q (q (w 0x6c42bf83b7076a 0x1f40b38165006a 0x934274849b0b1a 0xeac0a983c3011a) (w 0xf740a181c3034e 0x10fa03ec0030f92 0xadc0da845f0bd2 0xc3421f41a78006)) (q (w 0x62c03e81a708ca 0x15fc1db83b50832 0xf74046824d0362 0x59c01a81650f92) (w 0x69e1d581530786 0x13ac2cf83e9081d 0x99c0fd822f0322 0x1484235846f04c6))) (q (q (w 0x174c1928725090a 0x15143dc87350eb6 0xc1858257062e 0x7ce0a381d4836b) (w 0x81c18c87ad03ad 0xd5c3d3426388ee 0xb5e2a388a68517 0x3e41abc8fd076d)) (q (w 0x15142a587c50a5a 0xd761d5830b1016 0xf2639b873511f5 0x106618980bb0651) (w 0x106e0ea88e7076d 0x3ac083c1070e51 0x10dc21e882688cb 0x7ec0fe81ea8a03)))) (q (q (q (w 0x144e41283c083fb 0x3b20cfc19f033a 0x10e43e14521818e 0x139c2b083828a8f) (w 0x158613383288707 0x10e412a83eb0765 0x32c0e481ee84ab 0x11541e485b68b1b)) (q (w 0xba4464459f818e 0xdc41b686e88b77 0x19241b586588bd3 0x8c43e645e98bd2) (w 0x166a302c0cf06fa 0x17dc009800d002e 0x18fe21a88808c47 0x247a32dc72f0b51))) (q (q (w 0xe4069465f8286 0xcba332c1ed03d6 0x122a01fc03f0082 0xfb43cc40418b42) (w 0xc1db83b5056e 0x8c406781f0856f 0x11841b984848917 0x3041ba83268b43)) (q (w 0x19c647984868cd3 0x127c33ac52704e5 0x3ac01a80a10cef 0x235c00180b701de) (w 0x170c2db84cb0e6a 0x2de060830b08aa 0x24433b84b90b85 0x16dc39a88d70142))))))) (q (q (q (q (q (q (w 0x1e6225cc0030616 0x19de001837306f2 0x1cca250c4a10b71 0xc0a7467d8006) (w 0x171e00185c6829f 0x12248c0030921 0xc24a40058006 0x127e001849e892b)) (q (w 0x127227dc00309f5 0xc274449d8006 0x1b6001806c89d3 0x1392275c00309d5) (w 0xc24d44e58006 0x129e00184a68937 0x1e621c2c0030709 0xc31d46818006))) (q (q (w 0x79e00181e68c77 0x5d2255c0030955 0xc0f241758006 0x1a1600188fe83cb) (w 0x2432344c0031205 0x127427440038006 0x103c27d85988d4f 0x124624884b0881f)) (q (w 0x12c622084430e05 0x15ca2ccc0c708c9 0x1bbc00b800d0026 0x1e6624f829a8e67) (w 0x1f140f7843b0781 0x170c2db87a79042 0x1f223dfc45502a6 0x153205ec455017a)))) (q (q (q (w 0xfcc34047c38386 0x16f430647cd88ba 0x10dc43345bd8c32 0x20e41d947e1901e) (w 0x112c0ad832e8fdf 0xda41b18534901f 0x70c06381ec904b 0xdf40608326904f)) (q (w 0x215612b831a9073 0xf8c1f282ff0851 0x17dc0df87068853 0x52e0a587f490e7) (w 0x228a440c14302d5 0x149413948ab8116 0x20c42e148cb8a6a 0xf8c23b483188aa))) (q (q (w 0x23f61b581b491ab 0x1acc0b448ff88b6 0x1fb2359c15308aa 0x19f4243490382a6) (w 0x211e0a98846921b 0x116c3a749138ca2 0x246605181308e9f 0x19f232dc7a90cb5)) (q (w 0x2476243872506ee 0x77a48fc3f10d01 0x50c34d81f51156 0x22ae0d688310276) (w 0x1b840a9859f0c2e 0x1c2c247844906c2 0x8f61f2823d0882 0x5a22cfc1530b3d))))) (q (q (q (q (w 0x245c328492182a6 0x113c2e087850236 0x622492c23d0e26 0x137c3e28143106a) (w 0xa42e185b70d36 0x6b4492890508a2 0xab41d586b707b2 0x21a20c4c2a30552)) (q (w 0x1c1c1e8829704c2 0x17dc36881bf0602 0xeec023805700ba 0xcc4177823d0e26) (w 0xa5e226805d0da2 0x1acc14b812b0c2d 0xd340d681890dde 0x62615182a9055a))) (q (q (w 0x744115819100f9 0x1cdc3d481c31206 0x1cbc1da84d70f8a 0xa5e1d5814309b2) (w 0x592180c23d0e26 0x6b40a1830102a6 0xab4222834c8603 0x62438582a30552)) (q (w 0x220c0da88868313 0xdac23a870f08b6 0xaa4151873306be 0xff409583e3055a) (w 0x1c4c0a984590312 0x23520dac1ad047a 0x1ace0bf870f10ea 0x221c133805d092d)))) (q (q (q (w 0xa8c22c81b5120a 0x220c0c482ad0552 0x54c11e87130d66 0x9d41e441b5835a) (w 0x5a426b87370f8a 0x9d60a980c700ae 0xd0c39988fd0da1 0x6d413a86170682)) (q (w 0x220c38381bf0c46 0x6b40a986b308b6 0x1c4c15682a90546 0x24b20dac189047a) (w 0x13ec2728463038e 0x22841e1840d04de 0x4fc41087c50b1a 0x170c2dc85b7028a))) (q (q (w 0xf640a984551062 0x1c4c0d683ab0d6e 0x6d43858189047a 0x54c14b8164836b) (w 0x6d434d83418286 0x6d611e8713035a 0x9d40a9888310e5 0x7d446a89050e1e)) (q (w 0x6d411f83010d36 0x6b411e87130312 0x62615682a90546 0xab4151833d06bd) (w 0x8f622186fa836b 0x48432842758312 0x125e06383c88603 0x5a241ac0c70655)))))) (q (q (q (q (q (w 0x12e41c2486980ae 0x1adc1ec805d00a6 0x77a25cc5b90f02 0xa11fc1e1047e) (w 0x209c09e808f0456 0x8c11f869b0386 0x5ac290813b0116 0x6b40a8814d0972)) (q (w 0x132c41086b707b2 0x1c4c22a85c309be 0x1c2c0c486fb088e 0x223c385402384ea) (w 0x8a047c0c704ea 0xab4482808f06f2 0x111c38982a30552 0x12e2011c1890df6))) (q (q (w 0xde40118169009a 0x170c26f81ad011e 0x1bec223871308aa 0x241413a870b0312) (w 0x8e15182a9055a 0x1bec011844b0699 0xa8c15482ad0312 0x23e014869a8047)) (q (w 0x20aa0b5c49f0ce9 0xc5a11fc73f0f02 0x1c2a25cc2570616 0x62437d84550886) (w 0x20ae02d88808ceb 0x20aa439c3cb0da2 0xab40df8623035a 0x1c3a415c2a30552)))) (q (q (q (w 0x10a423b8733039a 0xf8c0af81d1040e 0xa8c15482ad095a 0x20ac368844b0dc2) (w 0x62437d85c309be 0x1c4c45581c304c2 0x112c37083c7088e 0x8c221870b1102)) (q (w 0x19d42e184df07ca 0x52c0d681890df6 0x19d42e184df035a 0x11dc32f870e8297) (w 0x70c0a181d1040e 0x110c385814b0e0e 0x12b40c486fb07c6 0x12520a5c6750b86))) (q (q (w 0xf1e02f84b3012e 0x6b40df88730c45 0x1bec15682a90546 0x50c0e842ad8312) (w 0x170c26f87f48853 0xab414183d68967 0x19d42e184df0296 0x57c281801d078e)) (q (w 0x1dc25680e30d6e 0x5ec0e084b302a2 0x170c26f82ad02fe 0x6b401186750296) (w 0x170c26f81ad1102 0x21d20a5c2750cea 0x7720afc2070ffa 0xc2c0af817b912e))))) (q (q (q (q (w 0x111c22587130dc2 0x1e0439f81f502fe 0x52c33a869b0b72 0x8e0c486fb0046) (w 0x7c20a5c1cf0639 0xed20bfc8a50646 0x1a020c4c18d0322 0xdac3ee41c18352)) (q (w 0x9c424f852684eb 0xc8e133887e855b 0xc8a02fc49100bd 0x11241b086e102a6) (w 0x7aa1e3c3e5091e 0xf5e41087c51112 0x20840a9817f0b3d 0x5fe2db87c50b86))) (q (q (w 0xc8e39a87c50645 0x8f2202c4050d01 0x75c27b87c50d56 0x185c31a809b0286) (w 0x1acc0fc82210d36 0xf94011842b0e0e 0x1c4c46a820707c6 0x1f211ec70f0882)) (q (w 0x82c0a188c70f8e 0x12461f485b30422 0x7dc34d84430df6 0x11b622d846c8967) (w 0x10ac38384b30479 0x8f61f183e50046 0x99c22088150e25 0x1bbc37086d10616)))) (q (q (q (w 0x207419d83430df6 0x12ce11e84590886 0x31c43584f70e61 0x1c4c37082670802) (w 0x1bec22084450da2 0x1a6c2218207036a 0x1acc46a84750442 0x8c21587070e1e)) (q (w 0x8f422c83e307ca 0x31c44888b6836b 0x1c4c370840106d6 0x110c37d8441088a) (w 0xf94011842b0e0e 0x12cc30b81b507c6 0x21ac2bb83b28b3f 0x10041f483ab04ae))) (q (q (w 0x110437d871304ce 0x8c21587070886 0xcf436883e307ca 0x8f422c83330dc2) (w 0x1bbc19986e1018e 0x12cc30b81b50b3e 0x221a0dac23d08b2 0x13dc3e283230d56)) (q (w 0xdac0a1815303a2 0x1bba11ec1c3036a 0x110c37d823d0256 0x1b842208713040e) (w 0x235410f869b088a 0x74c185816e847b 0x70c11e86170136 0x18d434d84450dc2)))))))) (q (q (q (q (q (q (q (w 0x2354110821f040e 0xb5402e8274847b 0xf943838887085a 0x9d60da802307c6) (w 0x1614463815d0781 0x1db42ed85dd0e5e 0x1f142bd842082bb 0xeac2e485cf0ba2)) (q (w 0x12ce12b835c8843 0xc1c13a81290c2d 0xf94383842d079e 0x8c1f182a90546) (w 0xe6422186fb036a 0x110438984450dc2 0x17742c287c884eb 0xdac13a840110da))) (q (q (w 0x111437084430df6 0x1c3c220871308b6 0x14bc1464275847a 0x17dc1e1805b0b12) (w 0x99c16a830502a6 0xf943838887085a 0xeac0da802307c6 0x54c286830080b7)) (q (w 0x1b8413a86ef00b6 0x110c22287130df6 0x16e11e870f0882 0x1a020dac36b0735) (w 0x1aaa11ec3ed07d6 0x1d542da42758f8a 0x14bc46043018ea6 0xf2c36884550b82)))) (q (q (q (w 0x10ac02d870b07d7 0xf8c1f2842d05aa 0x99c370457b8046 0x17dc02c8449051a) (w 0x23a2cfc6d105aa 0x59c0778143018e 0x23e18185f700ae 0xf1c11382391225)) (q (w 0x1cd43e2808f0da2 0x16dc41084cb09be 0x8c21684550b86 0x16c38583e307ca) (w 0xf1e2bd86fb02a6 0xbfc182885b0b3d 0x15ec37d83c70dde 0x8c1f183e5085a))) (q (q (w 0x185a1e3c05b0e16 0x10ac02d870b07d6 0x1c1c1f2842d05aa 0x23a1f5c02307c6) (w 0x22cc24a408f82a6 0x9c31d84f10456 0x9ac0c3819f0372 0x14ec0b48167051e)) (q (w 0xc1c03b815300ba 0xaa4151808f0da2 0x10b416a86b707b2 0x137c26588210df6) (w 0x14bc2db87c50b86 0xf94011844f0b82 0x1c1c1e3871307c6 0x1de02d870b0dde))))) (q (q (q (q (w 0x22fa047c1e509c9 0xb5422a85c10a5e 0x17dc02c805b0e16 0x10b417f86d1060a) (w 0x1dc01183e307ca 0x8e30b870707d6 0x3aa03bc36b1069 0x2e43a541878172)) (q (w 0x7140e841b98186 0xdbc2058484838b 0xaa604880ec8547 0xc1e0a2825d076d) (w 0x5560aa826f1149 0x236216fc2df0749 0x81c11086350136 0x119c359869b11aa))) (q (q (w 0x116c39f8548878f 0x16e41e3870f07b3 0x8c22b85c3095a 0x8e02d870b0c2e) (w 0xf1e272815109f5 0xf8e0a984470df5 0xfae063873511f6 0x10ae0f881530df5)) (q (w 0x208422483eb0dc1 0x185c22b85c30b6e 0x16c38580230e26 0xf94113848e87d7) (w 0xfac1b080230e26 0x111c063842a87cb 0x1c4c1f284490dc2 0x115c2e188210046)))) (q (q (q (w 0x8e02d870b0c2e 0x2ee05d80c5093d 0x21b21f2c4490dc1 0x62c20f43eb88b6) (w 0x1bbc09580228857 0x13c608d8650890b 0x1d6c39a80230c0a 0x1c2c38984570b6e)) (q (w 0x10cc1e0453b80b6 0x167e200886d0af7 0xdb406783e30791 0x8c27885b7090a) (w 0x16c385853b089e 0x6840d483c087c7 0x1e141cf84848a77 0x16c38584570b82))) (q (q (w 0x144143839a80b7 0xeac0d8816680a3 0x95c3bf41b18286 0xf8e1f183e4850f) (w 0xf8c389837109e1 0x8e011805b090a 0x5a202dc0ab09f5 0xf8e1398035007a)) (q (w 0xf9616582c30845 0xca2242c0d1093d 0x2ee05d849f04de 0x1fa2278c25b062d) (w 0x1e0425c45b58592 0xf743cc44b98b72 0x17460a987c90b1a 0x28416384b902d5)))))) (q (q (q (q (q (w 0x13407644b98122 0xf601e81668bef 0x316062804d0652 0x71c28d86690465) (w 0x12540d484830536 0x1f2405d84f103de 0x20840a9815502fe 0x1f142dc87810b86)) (q (w 0x1ca418588d7058e 0x11542db8735018e 0x2ee45180910142 0x19dc0bfc51b0465) (w 0x2dc0ce84f1094e 0x7c40e38169027e 0x243c02680c504d2 0x208405d84b902a2))) (q (q (w 0x16e43c085c309be 0xc2c46b82c71146 0x16dc39a80c70e52 0x8740f040b788aa) (w 0x2dc2ac86330276 0x934451808b013a 0x2ee22a85b90e5e 0x31608c81270c95)) (q (w 0x28c34c868d016d 0xa4205bc0bb1146 0x7441740bb8796 0xf841ef85ac82d3) (w 0xa460d784e48467 0x1844253c1210c05 0x1cd405b88450973 0x21143b784550b6e)))) (q (q (q (w 0x146e22a85b70e6a 0x1d2a302c22b10f5 0x146a30bc1c3027a 0x6cc148451b8ae2) (w 0x66c02f81668523 0x93427d84e50522 0x71610581c48337 0x9340a7819b02c9)) (q (w 0x66e20887c8829f 0x8060f582010b59 0x762208c43708d5 0xd401e462383ea) (w 0x18ce0198166807b 0xf601e83290072 0x9ca2c8c4fb0b21 0x8c11a463582a6))) (q (q (w 0x86e011821a846b 0x4a006c0230019 0x8c00b40138046 0x44e0118112802f) (w 0x88a0ddc0230375 0x8c48342238046 0x19460e385ac8047 0x17c0b086b90521)) (q (w 0x8020b0c24d09f6 0x9cc1944201838e 0x14ce11c85328ceb 0x12e2328c45f0ca1) (w 0x4ac31744b98ede 0x342c746778246 0x176443e84728d37 0x91e24d82468bb3))))) (q (q (q (q (w 0x1a1434082290705 0x32c2e886748707 0x674274449b8002 0x71c0f8813f07c6) (w 0x54401e81550652 0x126c27d80d1121e 0xd8c41284ed0a4a 0x170c26f882106d2)) (q (w 0x11542db87c50e6a 0x126e1ba84b886d3 0xca40a982c71196 0xc2c00080cb0b1a) (w 0xdd429a4001849a 0x96c12684b906f6 0x67424d838286eb 0x7c409f82c707c6))) (q (q (w 0x54401e81550652 0xdd429284fb01a2 0xda400087c509be 0xc5c12d824d04ba) (w 0xc2c2dc87811016 0x170c41085b70e6a 0x605b851b08aa 0x4ac327836d0dd9)) (q (w 0x2dc30a851b0236 0x46431b40018002 0x16e439f85d8816f 0xa220aac3e9089e) (w 0x1a6a0cec2c70586 0x19da144c0170026 0x1e321b4c7bb0152 0x10dc0e843758236)))) (q (q (q (w 0x1844051869486f7 0xdee1bd846e8707 0x203430080a90c11 0xee61f483b887c7) (w 0x3400b80130031 0x13b61b5839e8937 0x146e04880a1093d 0x13c2204c409090d)) (q (w 0x2ac35345d18f02 0x27430d45d9812e 0x27430f46758c72 0x274308469b8c7a) (w 0x1e1427646b38c5e 0x188404e860289db 0x1ae60c882468d6f 0x1ddc2c385e10b3d))) (q (q (w 0x210a368c7290aae 0xdb439442d785ae 0x22a446b46e1819e 0x1bee49585048ddf) (w 0x121a383c4fb1049 0x1a14486470b886e 0xfbe1f7891e8e1f 0x11aa389c1a5090d)) (q (w 0x13bc077474b8ba6 0x1d4e060889889df 0x1d9a1a8c35106bd 0x232a1afc5e90116) (w 0x1ca41948379006a 0xc2c261855301da 0xebe1d7831a86f3 0x1a020d0c1a102e9))))))) (q (q (q (q (q (q (w 0x105c41447558ace 0xe6c185845b116e 0x15143c0875b0ad6 0x105e1b5830b0632) (w 0xe6a1d2c2ed0749 0x1e623b6c3190f06 0x16ba3bfc26f04da 0x213a3c1c35506b2)) (q (w 0x15823c6c15904de 0x154612b830b0aa2 0x1d9a2b0c36b0ecd 0x1f140d347678146) (w 0x106c27b825d0f77 0x50c1d5829703aa 0x50430b47c78386 0x1f7640283268c2f))) (q (q (w 0x59c0d3851902c1 0x70c0a18341052e 0x3443c6416182a6 0x2ac04b81610f1b) (w 0x5860e1830b0f8e 0x185c0ea805102cd 0x240c2c6878d0456 0x1e04296856902a6)) (q (w 0x1cd441084df095a 0x1fac2ad85530aae 0x99c0e1830b06d6 0x54c2d884b880a3) (w 0xc2c0b0826700a2 0x1ec2028c1c3049a 0x184a0b0c14304ae 0x1ebc18c41d58886)))) (q (q (q (w 0x110c31845b18286 0x70c18585b08f1b 0x2a4091878c8b63 0x14602881d50b62) (w 0x7560a88269109d 0x1eea134c2e91139 0xed42bf857709be 0x16c60e183ab0286)) (q (w 0x3e446383e704c5 0x98e18c81430a96 0x1443c6c4410c3d 0x1104091863c8f5f) (w 0x98c25847bb8152 0x1443d787bb0616 0x80639b820080a3 0x98e304821f11d1))) (q (q (w 0x64c121811b0475 0xf3c140817702f2 0x1a443c982bd08b2 0x1134474847908ee) (w 0x16843bf419383f2 0x1ddc2ef83690fd6 0x160c2c485870ba2 0x173434e830b0d56)) (q (w 0x29c22c83cf0d46 0x1a5c3488793012a 0x64c110821f0c4e 0x22c13181f90886) (w 0x256028824d089a 0x1824053c1f711f1 0x151413a869c8327 0x1e4c22c8319079e))))) (q (q (q (q (w 0x113401886970d22 0xa060fc830b0886 0x7e414080310d45 0xf0442585828503) (w 0x11641e783ab0b9a 0x1a44351879302a6 0x110c140821f0d2e 0xc2c04a819303f2)) (q (w 0xd5a04ac051089a 0x155c397852d0b0e 0x206c3f583ab0aa6 0x99c141830b0d2a) (w 0xa0c40d835c8503 0x110c0fc81dd0d2e 0x1a5c095828086af 0x110c1ab821f0d46))) (q (q (w 0xd7434b426384c6 0x7e414180311036 0x54c16b42818886 0x110c140821f0d2e) (w 0x254131808b0326 0x1ca2028c44100a2 0x31c3b340958196 0x98e06084648327)) (q (w 0xdac18580c70ee5 0xc6a16bc0510503 0x1ea43dc837904b6 0x50c0b0882309fe) (w 0x70c06380a30616 0x28c0c983730f8e 0x21420b0c051049a 0x31c1858135101a)))) (q (q (q (w 0x64e0908642826b 0x4d4110880d0ea6 0xb5c02880a70d2a 0x5bc411413582c2) (w 0x586051830b0286 0x152c25680f90b51 0xdb4131416f8a9e 0x58405386a28443)) (q (w 0x14609a80510882 0x4d60e186fb03dd 0x5bc18c4263818e 0x75c2cb85a882df) (w 0x13416d84aa83af 0x3bc1d188c5116a 0x15a42ad84cb0142 0xb5e1b587290e6a))) (q (q (w 0x1232131c0a304c5 0x176c19383c103d2 0x5ea0f4c5530b06 0x1ac434c821f03ee) (w 0xc2c1b581e90f02 0x1c441ef83dd07c2 0x5ee22186f90882 0x193c1be823110dd)) (q (w 0x4ac30a80c70242 0x1104388817b0dda 0x14602883e107ba 0x19520bdc1230c71) (w 0x5443ee41e98236 0xc1c0d342db81a2 0x142439784dd0b0e 0x70c0a183ab0a0a)))))) (q (q (q (w 0xd5e18588e08637 0xd7608d86f30caa 0x14430d83698256 0x1f143ad859e86e7) (w 0xdce000837286f3 0x46437982210ca9 0x132c4914221824e 0x47c3fd85fb0a9e)) (q (w 0x88431c87530caa 0xdca110c0a30616 0xd1c01743a382c2 0x16bc23b85d704f2) (w 0xa2c1e5812f00d6 0x49c16b86f280d7 0x38c33a86bf0e12 0xc7c33a806b0e2a))) (q (w 0x2142035c0c701c6 0x1ac06382798616 0xe8c34f86ff0daa 0x1c72035c37300a2) (w 0x14437f806b088e 0xd7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,991319),(1,51509734987504993403814789031726825476),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(17,1013429776953188487),(20,99512312578073),(21,846777897163235461),(23,8744801644813093511366),(24,139100838887605),(27,70126220906306276918108296),(30,12618906059741294002183),(31,999917878961578119),(32,38387564232372776082063408),(34,64987179143083960426365063),(40,16980582487),(45,14647012061239258005510),(47,178283313818643190094904737796),(53,9334899244004522254408),(54,389300641935232441916208542080267184160785),(56,9150287688077404217352),(57,23891632196),(59,12618144956902162350105),(60,1603350193397932105),(61,1720444884026376251),(62,1612345295340216364),(64,22817759300),(66,102265185853589),(68,968373436022988947),(70,24025817167),(71,262463237744553761984097738756),(74,188022797295635),(83,16980582581),(91,131952066560028),(93,72846304000435343800713412),(94,8121073767),(98,10536878110),(106,689133764974657566),(108,1013428127551529110),(112,117658348609669),(114,12027664488512367419431),(116,1481698022776799240),(124,3481957),(125,571978045477560328),(126,1139531116677685405),(131,154487692648470),(135,233653469462564),(137,132503634845858),(151,139104395829405),(152,8120606740),(153,195719982514229),(154,391842307189686292),(156,15436464295),(164,11544076420),(165,1531261260795387941),(167,402911936794601760948778519102306039939076),(170,6789217052029919109233),(173,1035941177416278150),(174,7768477352751669581534781240000606),(175,1711471774397743231),(176,5838905369),(180,162730271219717),(181,252563344724350999821138575364),(183,59379131260948),(184,1612345298024325127),(185,1720444884831576111),(186,38085074311364760144543774),(189,136349710483484),(191,14462814841979846115358),(192,103366643876021),(193,103366442524835),(195,153933305774099),(196,195719646912557),(199,307042983687519092713074475045),(201,123707138146334),(202,4612122919274128310294),(203,139104328843468),(205,110629920931010478137262126),(206,1477232909882040388),(207,13209264929288661360678),(208,38085074311364760010285086),(209,170427658133519),(211,108209781791900849223794692),(213,128452426897000134244352014),(216,130879429175164154931486758),(218,1585336894333050960),(220,421971238626495623837598853285390089117700),(221,9408979020801566482594),(222,109961364504585),(224,2251609936497372893390938420232236),(226,1387177408666705956),(230,38388006918203397829607477),(234,3210102804130436399111),(235,107605762279583057193500692),(242,1787965337627713540),(243,1788082988123414553),(244,136349710483486),(249,1387137825643855877),(254,170428396429350),(255,139104328548533),(256,1860040527677186086),(257,126035017979635242799349786),(269,103915996954786),(272,9150157083689150226457),(273,65894390187793823386845316),(274,1139510222534189204),(281,227056332455986),(282,140200551743650),(283,1720444882952806462),(286,279807396018195551250484248622),(287,229256563884052),(290,80273342496835),(291,32038784983802034472189980),(294,67),(295,887298196832829572),(296,896305396087570564),(298,1603343595321532489),(303,13691822212),(305,47832312889369),(306,13208377720165357969481),(308,1477234008990973969),(312,12027664488512367419398),(313,12027736546106405347334),(314,227057674887271),(316,47830433710100),(320,69825498636313),(323,195718640377892),(324,981897982156111924),(325,139102919237789),(328,1783483730447704081),(331,163286000394293),(332,153936527040534),(333,15053020595190753755202),(335,923326993851793540),(337,14093884496543895789647),(338,932334193106534532),(340,1261021641035636744),(341,986377388634980484),(342,212949263467218831024366600196),(343,119860593524899),(345,963857187447447575),(347,59152937987186879314823747241695887396),(358,534855084371945943980223701127),(365,423386199231971335),(367,193520556679241),(375,2941049),(384,14130777969297078075414),(387,23891558405),(394,1396149972701011993),(397,20871700533),(401,15237474527328594370598),(415,977365238222078024),(416,69825901010992),(422,981902380337037398),(423,1711554783766782029),(424,1008928926910218396),(425,1139534415481462938),(427,6510272543),(430,1117015863158833239),(431,76774685463643161533014038),(436,136349710483543),(441,16979255320),(442,10267901980),(444,15237582624166085640230),(445,14020912673427993042980),(449,1008905282778824725),(450,12544263394565292081156),(457,186922479886361),(458,193528073035870),(459,9371954918370355814558),(462,228704928907344),(466,193521630584849),(471,1531278304634773524),(476,1603350194404491300),(483,262463237744553761985037221892),(484,1860038328989302806),(491,15976740411108122673190),(492,229256698241137),(497,98966516727829),(498,1657386791655301168),(501,14093884498193834369118),(503,2535581007852476998544656895000622),(507,13429788193594314162225),(510,12147990681),(514,18777597050402363529304283675741339692),(516,14093884496544566591535),(519,2271904729128194831414527776571396),(520,208915598770227),(523,4686036006804564664340),(524,1540278906014343187),(525,3615868112362147184660),(526,1720545490481061935),(528,1715933587817988199),(532,169328817643570),(533,13577312605486631493677),(536,8892393620598513279152),(543,1945622115810689074),(562,423386195406536724),(566,1711437685778645052),(578,15089828501747421822980),(581,1396185709312000031),(584,68727060881461),(585,1396185706023608345),(586,1769950938648330244),(587,1860038328989302809),(588,963840145017446425),(589,981897982155915292),(590,1823994134176776196),(591,1842008532686258180),(592,25300926532),(593,572025879736803359),(594,68723503702036),(595,123705258917912),(596,463922444504735766),(598,3547445),(599,139651399532613),(600,16711139430),(601,6912925769),(602,15053047628335000698926),(603,136347898544214),(604,6442696728),(605,1878102211830980676),(607,3350807),(610,4686035998004511760409),(611,9372080983420290474079),(612,3514649),(613,3547417),(614,2302073),(615,3547421),(616,27986337860),(617,3514655),(618,3547423),(621,153933708468232),(622,3481897),(623,3547433),(624,124826092160020613624643610),(625,66522131382280),(626,1783483730447679532),(627,14499618272979467206722),(628,1819512527466643500),(629,1842030525603495980),(630,235853767778391),(631,2951807851951399550984),(632,22817685581),(633,139652406165606),(634,195720318345284),(636,1540300898059345990),(637,1787965337157812228),(640,68723503685652),(641,169328347742228),(643,572025878663118908),(646,38388006967746292265304095),(647,1878068121400131634),(648,208915598286893),(649,13209264933140576059430),(651,139100368961684),(652,2941239),(653,1842008533156143110),(654,180324806475784),(655,80273342496875),(656,1261055726097432584),(658,3252551),(661,119688342092277903713206338),(663,3514697),(664,27985420365),(665,1148550411634589855),(666,14610298737421724516418),(667,3318111),(668,900800198816596040),(669,1612345298024652847),(670,56629412528136),(671,1134987379439861884),(672,1143994578694602878),(673,216193674512613384),(675,8120983572),(676,208915598884977),(678,169328347856916),(680,56630687899670),(682,12950091770787864870978),(684,23891632164),(686,1080983771162443888),(687,963850593599782998),(688,572010484828651540),(689,1035908187637710950),(690,684627416702812184),(691,208915598368797),(695,572010485298741268),(696,8120967262),(697,1008886589873487968),(698,1396172512689307655),(700,572025878663004191),(701,1612356293946564646),(702,1121528813870317752),(704,1860056473280430142),(706,3449191),(707,3481959),(710,170430141087763),(711,810728206269186100),(712,1643850149081956356),(713,22817759305),(716,51682885181460),(717,657604719426961424),(722,136347495153680),(723,3481969),(725,34086941073433),(726,1860053722890649650),(727,1117012568181407864),(728,59380540547076),(729,68727060529205),(730,14093884498192559104071),(733,66526963638289),(734,8855337958878606925848),(738,544968543817842708),(739,7220780482351403536133221339480100),(741,1261037034399662085),(742,8855473082259450224692),(744,27985068109),(747,139103321890973),(748,262463237744585288282276012038),(754,1121528813467541688),(756,1144031963700273247),(758,2951807851951399534600),(759,109955994861584),(763,1261021641035644935),(766,162734633418760),(770,210015244501051),(773,37385073229832),(779,6287861445940965769256792995545094),(785,846776246755074196),(788,40136738054169),(793,1333086382838702087),(794,12027628456416746201094),(797,33853833920188962826453008),(799,14093884491595489370191),(802,711649014467035166),(808,1860055372158091323),(813,229255422582804),(815,68727597834293),(817,22817218565),(818,767606847874518218509843103762),(820,12617982821817683009561),(822,12101555048698482335814),(824,14093884495994609451030),(826,1116978479696379925),(827,10268442652),(829,2271892346101135253292025345753104),(830,314470321470415540720478142508),(832,262470492037476332793191841836),(834,314468809833471633322033012780),(836,1842008535035191302),(839,1878104411056021572),(845,1144000077460652053),(851,262463237744553761983627837444),(853,196821105123431),(855,193520556679185),(857,1008892088639291413),(858,1396143375564267558),(859,711654513232298005),(860,32947139568993738032529436),(862,2433145),(864,1116972980930379896),(866,229256563925060),(867,1657386792661942349),(872,38387564200847579160035350),(880,188022998622239),(887,31133455808773400576704537),(899,2150175607069896720337864199553028),(901,1720444884026376243),(903,519972560624343503778511660765192823193644),(905,14093884496541143916583),(912,12618036868861838114889),(913,508960085884698641),(914,1720444885033271358),(915,101167217795100),(916,188022797295638),(917,208919893876844),(918,68727060635684),(919,3416421),(920,169328817643545),(921,1008926177124515936),(922,3383639),(923,3383607),(924,53332622852116),(925,69822545387545),(926,1720444885033295903),(927,3416445),(928,563017030140936252),(929,69827377897575),(930,572025879401341022),(931,563017030140936269),(932,68727597588540),(933,235303877951596),(934,153937466564628),(935,14093884498193834369086),(936,14094708658023879139353),(937,572004983512440852),(938,63140865363454452459210161562113638429),(939,170428463489046),(940,22817726484),(941,3383679),(942,11363464594523139842073),(943,138546787385374),(944,196819964190790),(945,977347096280104984),(946,572025880273862718),(948,136347495694366),(949,9187451427390395121736),(950,436900846405025812),(951,10268442654),(952,16980345013),(953,436900846740586518),(954,1589840495638331486),(955,3514711),(956,3121461),(957,3800452665382795526166),(958,2548021),(960,3416405),(961,9335169517714511872120),(962,3514721),(963,3449173),(964,115465033918161135642271766),(965,8191327264457543041159),(966,136899399237656),(967,572024230268117086),(968,1121528812863561912),(969,8006697660043565269044),(970,139654687866966),(971,16711139414),(972,262470492037476332790507159556),(973,136902620135496),(974,109959216545864),(975,7933005284632488460420),(976,1261023840260128773),(977,2531449),(978,66524010545172),(979,15976740414958627766294),(980,3416373),(981,1139543211641512124),(982,2793781),(984,3025572302003441532948),(985,977365239832690760),(986,441397848022745108),(987,53331213058065),(988,3514709),(990,117658012614742),(991,66527836299286),(992,3449209),(993,20669964308),(994,3383655),(996,24025874535),(997,2793593),(998,2535605766653262652100361742303276),(999,3121529),(1000,169328817643556),(1001,2271904730338006202848682145497134),(1002,3449175),(1003,3137879),(1004,193520556793887),(1005,65289669023569476798447748),(1006,3468379744108309430294),(1007,4686022485557972975654),(1008,68725315641373),(1009,1139543212782035076),(1010,1396143375564062729),(1011,229256563998780),(1012,1720444885033402462),(1014,170428463489062),(1015,3984938112821618049032),(1016,572024229395677246),(1017,2810167),(1019,208915733127276),(1020,186923621056532),(1021,186922480082973),(1023,195720318058549),(1024,1585329197751713865),(1025,23019135070),(1027,3121433),(1028,1585329197751713809),(1029,22817685577),(1030,98966515687445),(1031,67103352950438944727810182),(1032,572010484829044756),(1033,22817431572),(1034,572010484829143110),(1035,153933305790481),(1036,1477220814650114073),(1037,109963242938420),(1039,1711436586065436741),(1040,3547447),(1041,169328347742233),(1043,1396163717401845785),(1044,563017030879035412),(1046,226507784814612),(1048,66523675017252),(1049,66526963810384),(1051,180325276262470),(1052,12618144951404268347417),(1053,1585320401457192977),(1054,900805692213108757),(1055,14093884491596093440062),(1056,1387137825643986969),(1058,188022797295647),(1059,1396172513494687769),(1060,2793753),(1062,2433305),(1063,3210102802481169088534),(1064,45081654640660),(1065,369308914816286728),(1066,186922480246804),(1067,1585407272540422241),(1068,963849490866053129),(1070,170427859386390),(1071,208915598377011),(1072,68727665008700),(1073,1134993975838171159),(1074,195720317919268),(1075,68723033915421),(1076,1333091880531075089),(1078,14093884496544566927454),(1080,563017030207643677),(1082,103915996954748),(1083,4686036006804967096358),(1084,31133455808773400576704534),(1090,314470019238996675755539480598),(1093,196819494387782),(1094,69827377963068),(1097,572025880273731646),(1098,69827377684511),(1101,12101573059248096747537),(1103,1080950779504418839),(1104,196819964190758),(1106,196819494158374),(1107,1612345297286537254),(1110,1396185707030241305),(1111,229256563925028),(1112,22817611796),(1113,170428463259667),(1114,193522570109019),(1115,14093884498193632993367),(1116,24025817158),(1117,999917878962077719),(1118,972895723387936791),(1119,180325276262408),(1120,180325276262425),(1121,170430141186055),(1122,193521630584909),(1123,195720318345252),(1124,8120967248),(1126,25503432811),(1127,53332421566486),(1128,27985059917),(1129,186923352809492),(1132,169328817643540),(1133,66523809234966),(1134,369328158350393373),(1135,436896998113927190),(1136,53332153090079),(1137,828761845628084297),(1138,8120844356),(1139,2924853),(1140,136901815607444),(1141,1396149972902338585),(1142,1400686560898859058),(1143,228701640097800),(1144,2547833),(1145,67628085788694),(1146,572025880273731615),(1147,27985068105),(1149,12618969113984703447062),(1151,572025878663061577),(1152,572025879535558750),(1153,170431215026229),(1154,981897982155882520),(1156,1711437685778194461),(1157,1711436586065240109),(1160,12027736547755672788998),(1162,66522131382292),(1163,193522570108959),(1164,8120606745),(1165,195719647010852),(1166,519972560685230346670207241320874834755615),(1168,162734633517064),(1169,153933305774097),(1172,423386197084389398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac10f82210d3d 0x111c38e837300a2 0x98a035c0510dfe 0xdcc34f822182a6) (w 0x46433a426380a2 0x122c32a859901c6 0x144394855b1042 0xb5e0a98373018e)) (q (w 0xf021d1c1270ce9 0x20843e281f10906 0xeac18c854f0a8a 0xe8c0a980c70616) (w 0x38c16b836b0de6 0xa4a16bc05106e6 0x98417a8167008e 0xf0c2fd82530276))) (q (q (w 0x161c40b831703c2 0x130426b85450876 0x1ca41e487dd0aae 0x16bc1a380c702a6) (w 0x22c33a828b0bae 0xaf4071830b063e 0xa2e2cc877108ee 0x1bcc1b681190ca9)) (q (w 0x151215ec6750746 0xbd618c854f0f4e 0x7c428584c90e99 0xbd41ff848f044e) (w 0xc2c1458361057a 0x1c740a980c701c6 0xdcc028826305ae 0xa2e0a986d084c7)))) (q (q (q (w 0x14436a826300d5 0xdcc110806a84c7 0x144131821f0d3e 0x130c07740518002) (w 0x31c02e830b11ee 0x240a028c37300a2 0x154c01e406b8636 0x130c491403d89b2)) (q (w 0x98e3f983268443 0x65e23a82b9032d 0x74215cc4030809 0x3440ea41d1827a) (w 0xaf6188866883ab 0x5aa02fc24d00bd 0xf6c1f7416b8492 0x8f61ed823c85af))) (q (q (w 0x67a15cc3dd0571 0x50c0d3419f82ae 0xade2ac82b6834f 0x237a17ac09d0ea5) (w 0x17429043478182 0xe8e1a1845886e7 0xf7e3e284dd034d 0x5ae203840102d5)) (q (w 0x213a1f0c5190785 0xfbe06386ef0876 0x100e303809d0c49 0x122a202c83d0c19) (w 0x98e1be80cf04c6 0x120e309809d0c61 0x75a246c0170c89 0x75e0a187a90e5e))))) (q (q (q (q (w 0x174255c4cd01e1 0x70616481c08a33 0x83e104820f09d1 0x9340e1813d0005) (w 0x8bc0a687ec8007 0x12d627584b48a43 0x83c04980a50939 0x83e0e184288127)) (q (w 0x161c2a680a5034d 0x141428487a909ba 0x54c46d40a58386 0x205a296c0c70386) (w 0x16436a4597818e 0xc4414d45998bf6 0x5dc0bc823a8b3f 0x12b40b4854c8477))) (q (q (w 0x16c4463857f09be 0x5a60a981c30286 0x213c0f7843907c1 0x229a1f0c3ef087a) (w 0x9641db45a182a6 0x31c1f04259828a 0xeda1f0c153076f 0x6c22d4c15304ce)) (q (w 0x15640d8c4df02a6 0x69434045598286 0x92412583248b63 0xc960a983788493) (w 0x1efa0c1c1830cb9 0x25424243798802 0x5140b242498492 0x121602987a0828b)))) (q (q (q (w 0xeca2ebc0530b95 0xbbc3b04669804e 0xbcc17d800c85df 0xbee2c085b685e7) (w 0x1ed22c0c2570d89 0x50c12b841b087a 0x1afe3e784508d63 0x3aa039c25700e5)) (q (w 0x28c07546c5821a 0xf1e0a683c68da3 0x11c207bc0f70405 0x84c05481d30ef2) (w 0x80e1be884483a7 0x195402888950e35 0x81408480fe88e3 0x2452043c115010e))) (q (q (w 0xbfc0cb4109817e 0x56a08ac3550752 0x21c07f832f001e 0xd4c2258479040a) (w 0x484153860f010f 0xd54093811500a2 0xa9c04340ff8256 0x21e1aa81270242)) (q (w 0x1b2402c82570bd9 0xf8c07f80870be2 0xb541828771024e 0x4ac02883550752) (w 0x4b41844087822a 0xa841538115010e 0x1a4a043c3550752 0x14437240ff80a2)))))) (q (q (q (q (q (w 0x56e12b87ee822b 0xd320cbc0510cd5 0x23c40f8420580a2 0xe1c04342a18462) (w 0xa9e05a8378810f 0xe343228231108d 0x37a184c12b0aca 0xc2419783538242)) (q (w 0x4ac22585630662 0x11142d7430991e2 0x88c2a082a50612 0x1f6a184c331010e) (w 0x8c009838b007e 0xcc404382230612 0xabc1a980d8807f 0x21c095803f0022))) (q (q (w 0x75c282403f8662 0x195434f81d7915a 0xd6409584450c36 0x49c09583e30242) (w 0xf42157c3590ee2 0xfe4157844d0896 0xcc41ac8475005e 0x23ba157c27d05f2)) (q (w 0x20340db865b0286 0x1c6430f86a30bfe 0xfe41498047055e 0x1dc423a83e70576) (w 0xbe41ac812b04fa 0xabe1988127025a 0x2104398818d00d9 0x141428587a909a6)))) (q (q (q (w 0x145c2c781c3115a 0x6409b80bf0462 0x147c2a086450b36 0x2cc157829f0aca) (w 0x484096812706c2 0xac41ac82f90752 0xcc4095824d007e 0xabe00b800d007f)) (q (w 0x3aa158c00701bd 0xeda184c0ef003a 0xe121a9c15904de 0x198c07580f10066) (w 0xfac200815c86f3 0x7420aec3e90756 0xb8c36341d18422 0x1ac421c8854870f))) (q (q (w 0xede225866a871b 0xe8a0cbc445032d 0x149427243a3879e 0x62c0b2427184e2) (w 0x170c26f813f118e 0xab223ac5b90e5e 0x7c40f5803500fe 0x54c0cf853b1242)) (q (w 0xe0203fc4df1042 0xb1c340419f8aaa 0x16e04b805a855b 0x9ae0ac826b0789) (w 0x6c21e2c30f0631 0x11542e185b70f8a 0x46c30341b18cf2 0xc6c0f744798c82))))) (q (q (q (q (w 0x134e06781530386 0x134c28bc4450abd 0x11e4008800b002a 0x11e40d886c088f3) (w 0x6c600880150016 0xe8a23cc0010cd5 0x4ac30344d383f2 0xc6410387488aab)) (q (w 0x19063a483188bdb 0x77c0c1808b0bd9 0x16e43c0865d026e 0x7d434385ed889e) (w 0x1b1e30381b10cba 0x1bbe32e821f0305 0x1a0c22284b30cd5 0x181c0fa86ef0d8e))) (q (q (w 0x172237dc1b10cba 0x19fc345815f04ea 0x1bec33384d30882 0x1bbc36386830306) (w 0x5f40d8865d03ea 0x1f142ac415f8c0e 0x170c2dc85b70e5e 0x155433741b188aa)) (q (w 0xb9c2c0839c8aab 0x1b022acc0510d0e 0xb9c419467f8002 0x1b1c22286828d8f) (w 0x2c00a85590abe 0x8ac03d45598022 0x8ac117823c80f7 0xe3211ec487083e)))) (q (q (q (w 0x58c147438d8146 0xfa429485a3084a 0x95c17385810e5a 0x58c0cb868682c7) (w 0x95400e879882c7 0x198440588b1061e 0x1e04040872f0cf2 0xd42ac819d0b72)) (q (w 0x1704297828f106e 0x95c0b186c108ae 0xb9c008800b002a 0x19cc1e68458806b) (w 0x58e303815f03f2 0x67622782750b6d 0x28c20182250cb9 0x89607181370116))) (q (q (w 0x3961e080e5077d 0x89401481310b1d 0x44005801500a2 0x19740fa86ee844b) (w 0x2a4091862484ab 0x89430382550262 0x4400a800b0d82 0x188c32f858e844b)) (q (w 0x8943438137040e 0x5436086070116 0x55213ac0110016 0x9d42d9865d03ea) (w 0x5400586c10c0e 0x22c11286870022 0x554000802882ab 0x4400a800b0d82))))))) (q (q (q (q (q (q (w 0x5560aa80a30cba 0x8fe229823f0b71 0x894343815507d2 0x4400a800b0d82) (w 0x189410e88e882ab 0x22c04f80990cba 0x4dc39581da844b 0x3b4063851684eb)) (q (w 0x2c0aa865b0986 0x12121dfc0150022 0x9d439385d50996 0x8941df865d03ee) (w 0x43a112c15500a6 0x21940f9410f8866 0xefe0a387a90e5e 0x27c1df84c30bad))) (q (q (w 0xf060fb86ee877f 0x89434383bf0cba 0x72c1e0422582aa 0x1a1a1e0c155077f) (w 0x8941e0840387d2 0x31c1db8672844b 0x13240b380ed02a6 0x7cc27e84ff09ba)) (q (w 0x14c0a3809f0386 0x2c00a82250b1e 0xf7c27e40ed8022 0xeda0a3c1c309ee) (w 0x51c41141f380a2 0x163c0f985630286 0x440058015077e 0x28c185816e83e7)))) (q (q (q (w 0x5be0b48673076e 0x9d404588070e99 0x4dc0fb802903be 0x8940b7858e844b) (w 0x540f986870806 0x3b40aa80110016 0x181c1a1816281db 0x199c0aa80ed02c7)) (q (w 0xa5c0b34035806a 0x7cc22080530d16 0x158c24881530d0e 0x14e0a181630886) (w 0x4400581f70b1e 0x5402940ed802a 0x21da029c0110016 0x1104103868b02a6))) (q (q (w 0x158c029865d03b6 0x65c22c8687079a 0x2c00a833d01da 0xd433781370022) (w 0x19ac133815a80a7 0xf4c02e84590666 0x14e41dd815f0756 0x3b6008800b002a)) (q (w 0x105407684430ce5 0x65c34383e900a6 0x208a076c0350cde 0x5560a1838d0f5a) (w 0x7dc0fc858f0aca 0x54029853901da 0x782029c0110016 0x4dc43a82550166))))) (q (q (q (q (w 0x2c23381cb02fa 0x1f2c32040ed802a 0x81c02986c1013a 0x2c00a80110032) (w 0x17b209bc0ed0d0e 0x72c09b860703ea 0x5400880530d82 0x3b607686870016)) (q (w 0x5400580530cfd 0x4b42cd41378022 0xd433784ab00ae 0x5400580530d82) (w 0x2c00c809d0022 0x60a00cc011002a 0x72c00c860703ea 0x49c337401981da))) (q (q (w 0x1b0200cc019006a 0x642c780530cbe 0x3b600880150016 0x4409b84490abd) (w 0x15520adc0150016 0xe342c74163806a 0x54008800b0a72 0x19bc0768687007e)) (q (w 0x11442dc8781006a 0x157c00c815b02c6 0x2c02986c1026e 0xe52008c011002a) (w 0x8c406a401586c2 0xc942db4019863e 0x112c360856308ae 0x8f201ac361088a)))) (q (q (q (w 0x2004240836506de 0x16fc3ad87850b4e 0xb9c20085b70b82 0x1b0429c8563089e) (w 0xcec19c844b0e66 0x6401a832f066a 0xaac1528251048a 0x166a00cc011053e)) (q (w 0x8c432283a5023e 0x1b0422b85c10f0a 0xa141774035888a 0xb8416c819f0102) (w 0x1e0418f82450a3e 0x1272029c4570b72 0xe0206ac0910142 0x354469854704ca))) (q (q (w 0x108c0c584e90a6e 0x14e41358053083e 0x169c01a87330662 0x16dc2df87810f8a) (w 0x91428f84570b72 0xa7c15582a5063e 0x1594117822b0022 0x100422286c10032)) (q (w 0x66118844b0ac6 0x4412882a7065d 0x1114360801906c2 0x158a00cc44b0ac6) (w 0x16dc00c844b064a 0x6622286c108a2 0x152201ac31f0051 0x112c2b1405388b6)))))) (q (q (q (q (q (w 0x3b600c84870802 0x112c0f581530ac5 0x170c41084370032 0x111436080ed08a6) (w 0x111422786c08033 0x6600c85dd0f82 0x6600c84490a81 0xa9400c80010699)) (q (w 0x3b600882ab053e 0x152a09bc2050a7d 0x43e18c8829021e 0xa9407684410b5d) (w 0x56e00882ab053e 0x1f1435584430ac5 0x150422d85490b92 0xaac07685af02b6))) (q (q (w 0x4dc008829f054a 0xa7c15282ab0032 0x212442a40118022 0x16e200cc30b06e6) (w 0x3400840ed87b2 0xbe401180170aba 0x1cfc42f84288023 0x1cfc1bd40238f52)) (q (w 0x84c46e41378f52 0x1cbc143831682b7 0x54c42e41638f02 0xb3c168832e82df) (w 0x60e02e85fc82fb 0xf1a0cbc3ab0835 0xfc423941f38416 0x50c0cb4205842a)))) (q (q (q (w 0x8961a788c8832f 0x3211ec36b0a0d 0x23b2111c22304ee 0x9160e4858d0626) (w 0x21b206dc0db0c85 0x1494273852b08c2 0x4fc15b42558a46 0x1a8422280fe84cb)) (q (w 0x9d6222869284d7 0xa1641085850a25 0xa1e08c83710c85 0x64a14fc2eb09dd) (w 0x1a4c185815304c6 0x12aa0c9c697088a 0x18242f583e300ae 0x98e095812d024e))) (q (q (w 0x1082152c30b0e71 0xfa422186970b9a 0xd1a153c26b0d3a 0x71c1e342ab8616) (w 0xb3e220869e856f 0x23ea168c1b710d1 0x178c2ee88210faa 0xc0c21783ff116e)) (q (w 0xf3c40b85eb037e 0xa2c24b869d0982 0x9ac221869702a6 0x31c16786a306d6) (w 0xa2e34f81f90c12 0x9ac14588ff0d21 0xa2e34f82cf0d46 0x91e115822f048d))))) (q (q (q (q (w 0x15a41fa875b0912 0x116c1cf87450e82 0x9ac16786a30d32 0x1a7c145827485b3) (w 0xfcc0fe870e84eb 0x177c235846f07ea 0x160c2c388210e7e 0x1772145c45b0b16)) (q (w 0xa1624385e3050a 0xdbc16b82a708d5 0x8bc115868d06ca 0x1a74135845b050a) (w 0x1a740a9826b02ba 0x57616786a30d3e 0x177c2c982a30515 0x22842c185870f02))) (q (q (w 0x1a340ae87910d22 0x1a7c135845b0d32 0x54c16786a304ea 0x1c84124859e82bb) (w 0x15dc3bb825900f2 0x1684191877b0b12 0xeac222869306d6 0x173420587910d22)) (q (w 0x1a341dd815302ba 0x9d434f826b0d32 0x1a5a03cc2cf0d46 0x1e634f80790886) (w 0x1c92072c25501c9 0xb6434f415d8602 0x206c3148627050e 0x23fc349833b0c12)))) (q (q (q (w 0x1e416786a304d6 0x1a4a12ac2830d3e 0x1e4c19b86090502 0xb3c35182550d22) (w 0x57203cc0790d3e 0x64a0aec36b018e 0x1a5416786a30886 0x403cc69f00f2)) (q (w 0x64c22486928327 0xe6a12ac6a30327 0xb54464425985ba 0xc3c1e381ee84eb) (w 0x1f1445c4281887a 0x1a5c130844f0b6e 0xdc406d832e850b 0x23cc17d40db86c2))) (q (q (w 0xa1e11880bf08a6 0x23220b8c1710ae9 0x71c270428b85da 0xf8c0848642854f) (w 0x1a7c09586090242 0xb3e093846704d6 0xe6a143c371050d 0xd842b842d586de)) (q (w 0x3941b7832485af 0x112435185cd070e 0xa0c18f86990d1a 0x1f141d580ff082a) (w 0x16fc2d385b70eb6 0xb3c34a869708ae 0x396233826b0d3e 0xf8a14ec29d072d)))))))) (q (q (q (q (q (q (q (w 0x112c07242d98232 0x9ec14240e581fe 0x119c135869f01fe 0xb3e1678694850b) (w 0xb3a06dc33901b5 0x119c135869f0ae2 0xb9e1f1837885c3 0x170c265869901fa)) (q (w 0xdbc22785b90f02 0x36c30483710c86 0xa14167825505c2 0x119c135869f01fe) (w 0xa2409782e681fb 0xdbc06d860901fa 0x16e4265878105c2 0x1a6412a844f0b86))) (q (q (w 0x119c135869f01fe 0xb3c14280e50d3a 0x79402484e281fb 0x244295867b09f6) (w 0x132c464837911a2 0x1e0433183650b86 0x1a6434684550b72 0x39407e82bf0506)) (q (w 0x119c135869f059e 0xb3c14280db0c12 0xb8407f84490d46 0x36e21c880a8093) (w 0x7b40f881c70b61 0xe7c1b286850eca 0x3f6295839e81cb 0x172c04f801f0f49)))) (q (q (q (w 0x183c04d862c81ff 0x9ae028860e84ab 0xa1643380a90a01 0xa2612b84a108ad) (w 0x11e2167c1fb0d71 0x19b211ac2350892 0x16e439f87f7056a 0xb8622785c10a5e)) (q (w 0xb9e39281a90fd1 0xb3a142c2130509 0xf7425a42cf87b6 0x69e0e181a685d7) (w 0x9e20b1c25702c5 0x16414f42ef813a 0x92e125828080b3 0x3c407780c30a35))) (q (q (w 0x127c28d818681e3 0x13e0788055009e 0x1d7202ac6b502c9 0x7420d40f18426) (w 0x1f440b381470042 0xeac0e18153052e 0x21c4315401d8286 0x9bc24e83fd09d2)) (q (w 0x161c18381c70786 0x1424206872f0a1e 0xdf424588850a0a 0x9143238231019e) (w 0xc2c36b845b023a 0x1e740a983ab00a2 0x1b6422686a50d9e 0x1a4422186cd0882))))) (q (q (q (q (w 0x40c20282788043 0x436a41038c1a 0x49c081862a823b 0x79c15e85348207) (w 0x142c29884c90eee 0x38c08141878a0a 0x16d2060c6470182 0xb0c3f44103858e)) (q (w 0x3a444d41e7858a 0xa060e187b081d3 0x16a414fc4450dcd 0x69a15ec12b0c3a) (w 0x14143d4854d013e 0x27e284858709ba 0x54c1cc848b0ebd 0x110438f84450dce))) (q (q (w 0x17943558716858b 0x110438f82bd0dae 0xaf616285090b0e 0x7dc35081c3013d) (w 0x4ac30e82c5057a 0xb162218700857b 0x438d42bd857a 0x4d2180c2bd05f7)) (q (w 0x1ca209ac0c702a6 0x13dc12e87350492 0xb6c344854d0f62 0x9260a181c30616) (w 0x17a181c25d028d 0x17e0b38165036e 0xbea191c11b10c5 0x163424f42c5858a)))) (q (q (q (w 0x174439b83070536 0xc2c26184c10e5e 0x5fa17dc3ab02a6 0x16340f884950a76) (w 0x54c39b87c50402 0x146c18c417f8756 0x5fc2a284f10536 0xdac1b182fb0612)) (q (w 0x9b41a980c706da 0x5fe0a9830b07de 0xed40b283ed07ed 0x14ec2ca84e9027e) (w 0xc240f8849f093a 0x15dc41085d10b0e 0x7240e384c109ae 0xf242ad85530aae))) (q (q (w 0xeac0bf87290fba 0x1b0c38680c706a6 0x54c18086f50616 0x17c1fb417f858a) (w 0x13a409f83b502ca 0x161c24e81f10a76 0x155c0e481c71042 0x12a439487dd0ab6)) (q (w 0x5fc0a986c30e1a 0xc2c2a284f109ae 0xb141d58577060e 0x5fc08d861c827f) (w 0x7242c8416590c6 0x1b0c0b287dd027e 0x15dc18381530616 0x21e209fc2c50756)))))) (q (q (q (q (q (w 0xf22068c26f01a2 0x5fc30e813f0646 0xb140a983ab01a2 0x46c32b413f8616) (w 0x5fc30e813f06da 0x140a09fc3010dea 0xa7a049c7d10126 0x1b9a0b2c71b027e)) (q (w 0x15c20bfc13f0892 0x46c37a817f098e 0xc520b2c1650256 0x95c305417f8462) (w 0x13c14d426f80ba 0x164c46088190582 0x132c3c085310a5e 0x11542e185b90b82))) (q (q (w 0xa409386da809f 0x27431680a30d26 0x12fc332426f84de 0xc34187829b0d0a) (w 0x98c03c429f887a 0xfd40c4846c84c7 0xb9a0c4c73f0e5e 0x113403c42c586d6)) (q (w 0x3b6076845480f3 0xad61cd82b508d5 0x190c2f583711075 0x190a173c11b0252) (w 0x1824143851905b2 0x114c2e0878505ce 0x12434880790d3e 0x392024c1930d46)))) (q (q (q (w 0xd94346853503ca 0x1e434f86990ae2 0x1a7c2b8836f0cc6 0x89434f40e580f2) (w 0x39439f878100f2 0x1e143c085c31042 0x11bc23581910b82 0x114c2dc873f08b6)) (q (w 0x1822072c0790d3e 0x1cf432180e50236 0x16dc3ad80490d42 0x1a540c986a308a6) (w 0x11d2024c0790d3e 0x1e634287d302a6 0x1862024c2630091 0x44a072c637013a))) (q (q (w 0x3ca0c9c21f0302 0x95c070802b0f66 0x8dc18b814908aa 0x1e043ad87c10476) (w 0x15ac2b4856d03b2 0x89c2b7839f0116 0x1b6c08d85e90dd2 0x64c12181bb0256)) (q (w 0x38633581f5043e 0x53441084df00a9 0x8e418a864880ab 0x216449041bb844e) (w 0x1220dfc1ad037e 0x27448a41d98436 0x2fc093862d0437 0x4ac30781210c92))))) (q (q (q (q (w 0x8ee13786c8846f 0xd3210fc21f0091 0x3f2131c389071e 0x115c2e0878505be) (w 0x132c0f2829881fb 0x115428c85c30132 0x1e8c398409981fa 0xa660e482b681fb)) (q (w 0x7e438c83a30db1 0x194c1d18646856f 0x46c32342d983f2 0x110415b82df912a) (w 0x1ecc028813f0686 0x29431542e7889a 0x90c11381230fda 0xd040d6801d040e))) (q (q (w 0xb7c3ce42fb82a6 0xbec02480a70dae 0x7e42be86cd089a 0xb9c0fc86d30ed6) (w 0x18dc05287ec85bf 0x6b41218123044e 0x54c00e8341040e 0x7e422c83cd0dfa)) (q (w 0xb9c22082b709a6 0x85423741ad85be 0xdc422d824d00da 0x13542bc82e50462) (w 0x1cf42ed873f0bc6 0x21c4138888a85cf 0x1f241d5840d0ace 0x1614173889f019a)))) (q (q (q (w 0x176c2ee82dd0e7e 0xb6431b873d0af2 0x46c09186f10bf2 0x1c5c22d812b0252) (w 0x12422186fd03fe 0x134c38281f9035a 0x6b622082b705be 0x1b9a0fcc45b0fe1)) (q (w 0xef403b4271827e 0x15341818196856f 0x15c31d41978386 0xb7e05184a485b3) (w 0xc9c11986c50341 0x209c108856103de 0xc2c0e188d9018e 0x153c25684cb1042))) (q (q (w 0x28c3ac85450e6a 0x8ce0a188228343 0xb62173c0510931 0xf6c0c5852103fa) (w 0xa5c04f801d02ce 0x70c0a181690682 0x28c0cb401d82a6 0xf242608596813f)) (q (w 0x242a0c5c36b018e 0x53a0fec1d10ef2 0x1f7c12280ab0456 0x54c1d58197052e) (w 0x10fa0a7c1c30286 0x10a40ba846900aa 0x2ac0f78147019e 0x65c18d806b07ea))))))) (q (q (q (q (q (q (w 0x50c0a983ab02d2 0x6d2067c1c30616 0x9cc48882c90eea 0xb6c293814f039a) (w 0x9340e1824903fa 0x51e1b5845b0616 0x1b7422382e70dd1 0x11140518051032e)) (q (w 0x5d61f381d2829f 0x192408c89090c59 0x111c37441b5915a 0x1cdc2ea86dd036a) (w 0x28c27b84ad032e 0x5840a181c31082 0x53e222814f04e2 0x1a9a0dac36b0549))) (q (q (w 0x84410581a90076 0x1dcc04b80ab0fe2 0x205422d823d1202 0x736185836b036a) (w 0x187c22380cf0c25 0x183c135813f039a 0x11343c883370ec6 0x33e3068615049a)) (q (w 0x49c21881750c01 0x5d40a3861082eb 0x116c0e183cf0c2a 0x183406782410f1a) (w 0x1872067c1ad029e 0x53c18f80cf04d6 0x111430740cf835a 0x33e0d6814f019e)))) (q (q (q (w 0x8f4045820711d1 0x187c09f8147836a 0x1104307826b0ec6 0x113430684450f22) (w 0x22c13c414f83ee 0xbbc317417583ba 0x51c0638175043a 0x7dc13885e5029e)) (q (w 0xbbc31e4147863e 0xd7c0ee4175818e 0x31c0ba821d0232 0xc7c0a781470dee) (w 0x1440fb84410bca 0x62c36541478092 0x5d632385ef0242 0x3ec365812d0379))) (q (q (w 0x54c36b8175098a 0x110c366814f014e 0xd1409080c081f7 0x3ec3b5831f029e) (w 0x1240fb81ad028e 0xa436d40c1819e 0x1e6c22285e501f7 0x1240fb814f0182)) (q (w 0x165a060c1ad019e 0x194c2fc836d020e 0x21440728119024a 0x33e30c80c70616) (w 0x1dac31b82f50ca5 0x1bc419e81270242 0x30430c86d3019e 0x1b8a067c1f7035a))))) (q (q (q (q (w 0x3040678147888a 0x33c0b08048819f 0x51c06081ad0c32 0x112437141478182) (w 0x7438c414f8a5a 0x7637e8715029e 0x82407f81b901d5 0x170c26588210386)) (q (w 0x3fe0e7818d08a6 0x10340ab841d0355 0x21820a7c22f0346 0x720abc20b08be) (w 0x586223801d828e 0x22b20bac0010dc5 0x1c64090865311e2 0x14422586e28317))) (q (q (w 0x1c5c48480b68347 0xa1c32985b90e7e 0x1bc438a84530346 0x740b087190316) (w 0x11ca00ec1470e2a 0x239439f81370762 0x218422984350b72 0x2de0a387150e2e)) (q (w 0xf1c24e863303dd 0x15404b80ab09d2 0x20840e181430262 0x1c1422985c309be) (w 0x2dc108820b0d76 0x2de0a387150e2e 0x1e9411f83b10639 0x4de22985b90f02)))) (q (q (q (w 0x1a020b0c1230c6d 0x20842df814f0546 0x96c2db875b0b86 0x112c37e84490e32) (w 0x10d4186818d0412 0x1fec3d288d9063a 0x70c35d87050152 0x170c25680510dc6)) (q (w 0x58422985b90f02 0x51c38a80b70c32 0xd8447a40b7803a 0x4ac30c414f865e) (w 0x7600e80b70de2 0x245205bc2310b55 0x48432980bf01ca 0x1c540958619024e))) (q (q (w 0x5d438a40e5828e 0xd430c4161828e 0x7402481610236 0xcba00ec0e50de2) (w 0x245c38c403585ae 0x11442e087850892 0x1bc40b0801d0ca6 0x760a3871501ca)) (q (w 0x39613b838b05a5 0x18b20b0c6bf0fed 0x1e1448b41758002 0xa6a0c5c44f0b82) (w 0x59430e41a386ce 0x6d602886dc8357 0xcaa0dcc2bd0de9 0x14431641cd9006)))))) (q (q (q (q (q (w 0x3e406d891a83a7 0x36e27f87b909fa 0x22dc394803b02d5 0xa0201dc36b09f2) (w 0x154a07cc6b10872 0x50c07c416b8fce 0x68409f40f984ae 0x28c00c41a180a2)) (q (w 0x74402a84e483ef 0x202c06d81c50a9e 0x75402d81c30286 0x153447383b880b7) (w 0x10cc23740db8286 0xc5c012803a83ab 0x1cd43ad8787012a 0x105c18585c90b9e))) (q (q (w 0x176201dc8ff06d6 0x15446181d1038a 0x36c2bf8821095a 0x70c1f4824d0ffe) (w 0xa640f840958286 0x17a06dc24d03da 0xf412e8097078e 0x43c108820b09b2)) (q (w 0x50c2d988af012a 0xf6185824d07d2 0x17e126821103e5 0x70c126805b01f1) (w 0x58c294405b8616 0x4a42f8409584d2 0xee01d805281f3 0x17e04b80ab00bd)))) (q (q (q (w 0xaca087c09d1051 0x87402441c5818e 0x7f60f382d483e7 0x2102105c2770599) (w 0x12b421d8439075e 0x28c2dc87810b86 0x2be05780488423 0x1220fac1f50091)) (q (w 0x77c02441db83b6 0x7760ee804883bf 0x12210cc2190091 0x2b402441e183c2) (w 0x2c60588048815b 0x122015c02b0091 0x1a3c02441818302 0x9163b88048843b))) (q (q (w 0x122014c0290091 0x23a402440318062 0x22604480488493 0xe0a134c8e30091) (w 0x72c1f142738396 0x29e05380488397 0x122070c0e10091 0x33c02441938326)) (q (w 0x7fe0ff8048819f 0x12213cc4bb0091 0x71448a404981f6 0x11c438e40fb8dca) (w 0x30c2fb42818dca 0x1c94165819e8187 0xa3214bc45b090e 0x59a081c1e70206))))) (q (q (q (q (w 0x13a202fc7a500be 0x12f40698229045a 0x1e92002c005093a 0x3ea055c0ab0282) (w 0x38c093812104aa 0x148404740d3889a 0x1fb411581c303de 0x13740c18141027a)) (q (w 0x8cc27b84fd0e6e 0x1b7435486df02a6 0x9540cb408f8886 0x110c36e80e3024e) (w 0x4c006848c81f7 0x461788010801b 0x247201bc331006d 0xd64111418388b6))) (q (q (w 0xf5c2db41e786aa 0x1a143b242298b86 0x1fdc1b281910cfa 0x11442dc873f111a) (w 0x4fe028813e8457 0x7bc0f581710009 0xf420b8c43d061e 0x94c149829505e6)) (q (w 0x174434083490102 0x23403f81710402 0x20843c087c5114a 0x170c2dc85b708ea) (w 0xeec00d828308aa 0x8a200dc3ab02a6 0x5d431c407f82a6 0x54406681ee82eb)))) (q (q (q (w 0x50c12b853c83df 0x8a61cc87bc8287 0x1b7407080a51205 0x102052c6e50886) (w 0x10620082ed036e 0x1b8c09180a50c59 0x1b7411486db0082 0x8c407c86e50886)) (q (w 0x1e5c11486db06e2 0x1b92020c6e50dce 0x30437140a58882 0x17c440483a105d2) (w 0x42c2f486e50252 0x10439e85e10f0a 0x8a436d80a50dd2 0x10408d86488083))) (q (q (w 0x4cc01281a68083 0x1b72012c1c30a9a 0x2a409840a58922 0xf9c13a842c81f3) (w 0x90c11381eb0822 0x170c41080e10dce 0x7d422885b90e7e 0x604089410b8082)) (q (w 0x42e0fa866b0216 0x11bc23981990f99 0xffc085820703b2 0x1f142b388a1011a) (w 0x11d42dc85b70e7e 0x1b7c07086e708a2 0x54c02086a90cd6 0x4f40a08004811b))))))))) (q (q (q (q (q (q (q (q (w 0x7bc11680c90126 0x2084256890310ba 0x2340e184510b86 0x1b7c22386dd02a6) (w 0x46c32480e30d52 0x104091862d0f7a 0x1e1442b40058dc6 0xa2046c4570b82)) (q (w 0x208404681bb0386 0x23630784570b86 0x71440b812d0be1 0x170c265848f0722) (w 0x23436d860f08ae 0x36c33483b4811b 0x8e40c2843b038a 0x23411382350376))) (q (q (w 0x170c2dc88210e5e 0xf9c30786df08ae 0x1e1400a408d885a 0x98a00ac4550b82) (w 0x123c00a86db05fa 0xc144758048802b 0x205c2e185f11042 0x19240e284cd08ae)) (q (w 0x183c00a82270472 0x1b7435e81be802b 0x54046410b888e 0x1b7200ac60f0216) (w 0x541ff8413017a 0x30200ac0050dc6 0x54372808d84de 0x1637180050c1e)))) (q (q (q (w 0xa1c31681190c91 0x1b9406986db0132 0x5635486df011e 0x95446c80ff0a05) (w 0x12b432481190c5a 0x114c36d85c3050e 0x38c35486df01a6 0x5600a81470dca)) (q (w 0x1b92046c08d0dc5 0x540468049046e 0xdac3c440158dd2 0xc9a024c75b0e6a) (w 0x23e3e98311018e 0x266161842b07c9 0xe63f680390ead 0x2f63c0814b02c5))) (q (q (w 0x30614782c10a39 0x3aa069c0bf0435 0x170c26581270d36 0x1c7432c80bf08aa) (w 0x1124090844501c6 0x3ac02886e881d7 0x42e220811481ff 0x42c089c051046d)) (q (w 0x9aa075c0eb01fe 0x42e22480ff8256 0x3ac085812b0c3d 0x7b40f388ba81d7) (w 0x121c1b084370752 0x16dc410875b107e 0x100419884510b86 0x180c11884450c36))))) (q (q (q (q (w 0xa0c00e80110242 0xcc4043860701d6 0x1eaa008c0ff0256 0xcc4043822303ce) (w 0x20c0a481e08217 0x39402180df0012 0xbc482842701b2 0x42c23b83fb07f2)) (q (w 0x4417f806b043e 0x48419880870c0e 0x3fc09584b90462 0x184a008c0eb0732) (w 0x4ac008802f8896 0x196c282401181fe 0x28c2558769115a 0x9ec1498047048a))) (q (q (w 0x4407583990886 0xaec1ac82f907ce 0x5a432640438662 0x10c12280a303ae) (w 0x44075812106b2 0x21c157404387ce 0x194149406b8662 0x4b401f825f001e)) (q (w 0xcc403582f104ee 0x2600482b0801f 0x1ac06c8121001e 0x38c075847d0086) (w 0x1df418a400f8022 0x70c3b487310462 0x81c10f844501fa 0x44075839908ee)))) (q (q (q (w 0xfe089800f801e 0x454008805101f5 0x454053800f007e 0x12e2007c00f007e) (w 0x240c01740118462 0x208413583990022 0x184a008c12b0b86 0x4430f8447004a)) (q (w 0x170c25684df0256 0x16dc3e285b90e5e 0x95c0e5831c8023 0x460088454804b) (w 0x184c09681bd0285 0x3c306861b0886 0x1b52008c12b0022 0xfe008800f02aa))) (q (q (w 0x554221809f0d99 0xfe008800f007e 0x17142dc82570179 0x4405181c308aa) (w 0x1a1401c4043807e 0x9c186838504b6 0xafc126831d0632 0x1e940e185c5031a)) (q (w 0x16e43c085c31042 0x1b3c22486d908aa 0xfc08980110146 0x52008c043001e) (w 0x144114860f000a 0x1cec30d4015882a 0x1c741cc87690256 0x5422280150892)))))) (q (q (q (q (q (w 0x81c0e588d8802b 0xd641fc812f08f6 0x5422a85c3095a 0x95c10883b2804f) (w 0xe62dc872f0c8e 0xe201fc0730d9d 0x3c23d83e70212 0x12b439882070146)) (q (w 0xe600a84550b86 0xe41aa81090019 0x48405180150022 0x9609380248023) (w 0x1e0400780110c1a 0x9c00a84550b72 0x95c02c40118256 0x1c542fd8769017e))) (q (q (w 0xe6409684450daa 0x186a008c011001e 0x460088015888a 0x18342dc87810049) (w 0x4448c800f08aa 0x44c07d86e48023 0x4ac008826b00a2 0x95c05f80e88023)) (q (w 0x1c542fd85990cea 0x9630d86550daa 0x32013c0110489 0x1e0c24d890501a6) (w 0x21c09584450716 0x36013835906b6 0x4c00b80df101d 0x5e1ea842e8027)))) (q (q (q (w 0x1f8c23b403982fa 0x16610f804383c2 0x87c01c82410061 0x111422580590106) (w 0x3400982f70022 0x4ac043802706b2 0x2cc0214039801e 0xd6c008821f0072)) (q (w 0x64a01cc12b004e 0x5f413f80170482 0xe40058009065e 0x3c006801305ee) (w 0x21c00884450256 0x12aa004c02706b2 0x484004400b813a 0x18342de88be8013))) (q (q (w 0x2fc35b400d837a 0x14bc00684e30956 0x940de84550b82 0xd6c222812b001e) (w 0x4840138009025a 0x260088245074e 0x144004823b04d5 0x1e2a004c00f0256)) (q (w 0x37418f86d50f66 0x1d6c38987ec801b 0x4fa007c22f0e6e 0x4942f8401191fe) (w 0x110c04f86dc8027 0xa422680410c1e 0x1134020860f0db6 0x48c13540178012))))) (q (q (q (q (w 0x4c405480a30c5a 0xdfc0378110804b 0x4a414585f0804f 0x10437480050f7a) (w 0xe61b78258800b 0x20c445a841d0b8d 0xa7c32885ad0532 0xec408f85f10072)) (q (w 0x1fdc3248191075a 0x93422d818b111a 0x170c41086df01c6 0x16dc3ad873f0e5e) (w 0x97429885c10f0a 0x10422785b904f2 0x17c2021c00503ea 0x46c09485e91012))) (q (q (w 0x1b9c07086e308fa 0x113c2e087850086 0x1b6a021c041000a 0x10e0208043046e) (w 0xfcc1bf83770fa5 0x1d940a9814d07d2 0x1bb4150816111ea 0x111437940598462)) (q (w 0x77202cc24d00b2 0x1640b28065843e 0x3cc05a811b0c96 0x1bda02cc0b103ea) (w 0x16602c806b8892 0x7d402c802d03bd 0x8742dc402d8162 0x16610f825708aa)))) (q (q (q (w 0x7d4134406f83ea 0xcec379806f02ca 0x10c016806f867e 0xa9c340402d8256) (w 0x9c082806900ce 0x17542e484d5099e 0x1bdc22d823108de 0x4040cc83490892)) (q (w 0x19bc103821903b2 0x17cc0ee80f50dda 0x46c3b786770252 0x22403281650246) (w 0x7d42b980ad049a 0x9e021802d0256 0x1e003825f0415 0x1114379814f0edd))) (q (q (w 0x1d6c0c1402d81ba 0x16dc118820d042a 0x1b2c227888d05c2 0x1bac016826104fa) (w 0x19dc3b7824d0896 0x912016c4450de6 0x19e197829d06a2 0x16637980590d95)) (q (w 0x59402c827d00cd 0x3740fa847d005a 0x1ac08d8123088a 0x10c0378043004e) (w 0x16ec2ff40278256 0x16ec323402d8db2 0x4a4016873d0bce 0x11442db875b0236))))))) (q (q (q (q (q (q (w 0xe7c16e81a2805b 0x159c27586af1192 0x11240164059835e 0x19e0af8672805b) (w 0x18c42fa80590c99 0x1662888467119a 0x1a62ff873d0bcd 0x48c16e87550c79)) (q (w 0x1c4411287d91192 0x1cfc3c0824d0e7a 0x1e142db875b0b72 0x8aa035c4510b82) (w 0x164112839f0ace 0x112c01c812306ea 0x6bc03586590c9e 0x1e0412680690366))) (q (q (w 0x17043c285b90e7e 0x46c22885b70eb6 0x10c01680630892 0x1cf43264039804e) (w 0x46c224844b0e06 0x137c2db875b1242 0xe402384510b86 0x13ca01cc0270086)) (q (w 0x6a02cc64d0316 0x9342248059065a 0x2334071811b089a 0x119c22885b90e7e) (w 0x9c02180390672 0x93c13a82928037 0x38c033801b04a2 0x35c01380390672)))) (q (q (q (w 0x10c225804301ba 0xce413d80348037 0x19c3cf803480b3 0x3cc05880ad00b2) (w 0x7d407183390036 0x6e01c80270086 0x9340c581fd053d 0x16dc3ad85c31042)) (q (w 0x6c016403588a6 0xc200dc0270086 0x6c0b281f5043e 0x95c10e839c8037) (w 0x1cf432a402d85d2 0x17243ad80318236 0x116c103803988de 0x9e42ed873c80b3))) (q (q (w 0x854036406384ae 0x17ec23782e50462 0x135439f87850742 0x17840948639016a) (w 0x48c07985e30bb6 0xdc403187b30062 0x164015811b0caa 0x9c0fa824d08b6)) (q (w 0xae058801b0e12 0xac0b281f500c9 0x7d40ed402b8162 0x11422581388063) (w 0x46c14e800700ea 0x1edc36a87b3001a 0x22c05686c101ba 0x17ec02180270732))))) (q (q (q (q (w 0x1c74015814902ee 0x37436040078036 0xb43d9400d81ae 0x46c32a837101e6) (w 0x3401381f5000e 0xac2fd80310086 0x252003c01b0e3a 0x7d40ee400d84ae)) (q (w 0xb408d8084805b 0x1b5403086c10112 0x5240bc8007001a 0x1c7401580310276) (w 0x6c2fd80270086 0x59422d8038800f 0x1c740038207043e 0x111409480270036))) (q (q (w 0x1e02184490086 0xb8c2e982050571 0x1f1422e845f0af6 0x20b4414876d0f72) (w 0x7a2006c30b0eb2 0x1a00dc00706da 0x128c326402786d2 0xc60a9850c8057)) (q (w 0xe637b83570cb1 0x1c37b88950c95 0x116000871c8087 0x1c220800106b9) (w 0x238432c40598256 0x1c1858043047a 0x16410f8165040e 0xb6016812b0236)))) (q (q (q (w 0x192a021c0010de5 0xe40458031082e 0x11040ff81650236 0x105409581f5000e) (w 0xfa40064031805a 0x1bcc31c81530036 0x22c003824d0002 0xb4018812b015e)) (q (w 0x7a2006c007027e 0x1d642a287350dc2 0x6b4016808b0de6 0x4003812b0506) (w 0x1dba006c00d000e 0x151439a872106fa 0xb404588110eb2 0xc40d682670616))) (q (q (w 0x110437b401b800e 0x11042f440398256 0x1c84003831f0236 0xe43ac85450e6a) (w 0xc2c016808b0036 0x6e01881ad000e 0x6c006811d000d 0xdb400081e8801b)) (q (w 0x1d642a287350e42 0x1c185802d0116 0x6c021800d0036 0x9a006c0070256) (w 0xaa00dc0070002 0x110406787030236 0xc7c0da81650506 0x3400d8443000e)))))) (q (q (q (q (q (w 0x80c090864c804f 0x151439a84410e06 0x6c221808b0eb2 0xae003800d005a) (w 0x59401388ff0d99 0x1bac003831f036a 0x6c221800d0056 0x1e006801b0962)) (q (w 0x3622186f900b6 0x1be4006803d0359 0x36221800701c6 0x6b40068491000d) (w 0x6c259800c8037 0x6e2228040801b 0x6a006c44d001a 0x36006844d027e))) (q (q (w 0x1b7200dc22f0811 0xa0c0a340278886 0xb601d813e8057 0x1f4a018c15901a1) (w 0x504001403987ba 0x2174086839e8007 0x23a01dc1531206 0x22dc03b82b50592)) (q (w 0xf622d836b058a 0x184a01bc2ff006d 0x8da02cc443001a 0x754445405b8002) (w 0x13dc25687c50baa 0x1d6c385831480c3 0x8c42e185b71042 0x34021406388a2)))) (q (q (q (w 0xca416383268087 0x1fa429d82ac80cb 0xeac33e84870ec2 0x15c005406788b6) (w 0x1a608c864a8017 0x1b42021c0430db5 0x10c308406b817e 0x14422480248087)) (q (w 0x17043c2803a804b 0xee22b85c31042 0xa14028c1230c61 0x1ac01d87010c26) (w 0x115c2e184cb004a 0xa1408c86308077 0xec0d887010c9a 0x25c1e24025804a))) (q (q (w 0x940d886ea8077 0x94224805a804b 0x55c2724025888e 0x1b6126803b09f6) (w 0x11f400280290c1d 0x422486db004a 0x72418785ac800b 0x112402d8004804b)) (q (w 0x70c02a8092800b 0x16e22885c3095a 0x193400380bf0c25 0x1ce0e181d080df) (w 0x1d6430819108d5 0x1aa03bc27b0175 0x204c2a6406b8986 0x884041c7a90f02))))) (q (q (q (q (w 0x186c051811f0bf6 0x1954041806a810b 0x1ae30d80a3010a 0x5ba041c05701cd) (w 0x65c37f40858efa 0x21e22586390152 0x21a044c12b00d5 0x13ea043c06b0246)) (q (w 0x21a047c0cd0192 0x4fc3724087888a 0x1f5c1f54093810e 0x256185837d1072) (w 0x1c5204bc16b0e51 0x116c04b409f8b66 0x1b9404bc71d06d6 0x27c04940a7810e))) (q (q (w 0xdac299871c813f 0x1ea410740ad86c2 0x2b437f816f0a0a 0x21c372836d0caa) (w 0x1b940a98928815b 0x111c37f81c3010e 0x24c04f80ad014e 0x1f443028002813f)) (q (w 0x2084256875b001e 0x116c23785d50b92 0x21c372870906d6 0x3e030820e8007) (w 0xfd4190820100f9 0xeac00784f70b06 0x54c107802302d2 0xc38e84470dfe)))) (q (q (q (w 0x24c04386e50196 0x84c0bd4003813e 0xe001806b0126 0xe00180890de5) (w 0x1b62007c0090e35 0x3430c40238b52 0x1ae006860080c3 0x84c02082df0c1d)) (q (w 0xc04380170dce 0x56a044c13f00fb 0x1f418580a90a02 0x1aa03ec0890426) (w 0x21c31680030342 0x214078406b80fa 0x1bac0e180c7027e 0x10c36d862f0886))) (q (q (w 0x1ae001808700d6 0x1cdc0b781210389 0x1b7404d88d909ee 0x5c37382130886) (w 0x6e203ec003010e 0x2161cc80030012 0xdcc366408980d6 0x13fc39b84c902de)) (q (w 0x26c06388d909ee 0x84c001844300fa 0x183a03ec06b0112 0x21c3f080938082) (w 0x1ae035807d010a 0xc22180870149 0x216248805880fb 0xa0c00e87e100f9)))))))) (q (q (q (q (q (q (w 0x4d2035c08900d6 0x18b400686010396 0xc2218631010e 0x5c373400d80d6) (w 0x5e0018087027e 0x4a011c0230e05 0x21c36d80a30e46 0x1ae0d08013801a)) (q (w 0x1ac37582730269 0xc22180e30026 0xc04280168027 0x68403040138026) (w 0x1bc404386e30006 0x49c00640138026 0x1054046400d8026 0x4e0438003001a))) (q (q (w 0x1cd402482b70791 0x7dc009401786d6 0x3420a8003028e 0xc25980588027) (w 0x51c04380130126 0xe001800d082a 0x1872006c0090dcd 0x1438f40138012)) (q (w 0xf7445b86ec8093 0x1ae002865880c3 0x1bda03ec0050ded 0x12602480050012) (w 0x1ba2042c9190005 0x243654087800a 0x236002863c8113 0x24e40f83f309e9)))) (q (q (q (w 0x12b43e181270395 0x184400184510b86 0x62c301409b810a 0x26c07c86010232) (w 0xc04280050c3e 0x118c10480f6810b 0x7b402d80c90c2e 0x9340e1823103de)) (q (w 0x11442e188210b72 0x6c4001405b8006 0x1be402d80508137 0x21404d864d0e06) (w 0x46c2258003000a 0x1d6c0814051810a 0x16e2e0852f0b6e 0x21407c812303a5))) (q (q (w 0x21602882710006 0xcc02f81cf026d 0xec1e3806d10ba 0x55c0558521111a) (w 0x208412686df0dd2 0x142dc878109be 0x2142e184ad00e6 0x4001805108a2)) (q (w 0x5c01e40038006 0x1cd42dc873f049a 0x17043c285b70eb6 0x18d200bc0c708a6) (w 0xc4c2c6841900ca 0x31c126852509f6 0xe6403080168067 0x5e22985b70eb6))))) (q (q (q (q (w 0x10dc2bd847f03d5 0xc003860e8077 0xb3c276874a807b 0x31c0ae8097045e) (w 0x146001845b08fa 0x87a02fc003042d 0xc01440618006 0x19600182488053)) (q (w 0x82036c003048d 0xc0f940218006 0x1e001800680e7 0x36a001c00300dd) (w 0x22f403f406f811e 0xec3ad848903e2 0x1f142e1882102a6 0x2432b403b8b6e))) (q (q (w 0x5341bf840e80ff 0xc2433888b302a2 0x2fc11884930ea2 0x1d6c2e184cb1042) (w 0x1b52042c4530b6e 0x1b5204bc6e50b52 0x1b5a010c60d0042 0x2e415440898112)) (q (w 0x27e22286fe8137 0x1bca013c0270dc9 0x21c372407d80fa 0x186c002861e810f) (w 0xb4442680828147 0x49c09686750bf6 0x2142052c0bf01c6 0x29e18580e30cea)))) (q (q (q (w 0xa5a046c21b0119 0x2a63c085930a62 0x16e429881890d01 0xdfc18a81c70876) (w 0x19c40d2875106ee 0x8c42db875b017e 0x114c2e188210926 0xa4402584fa8157)) (q (w 0x20c40b3841d0c76 0xeb40128651078e 0xd418b825d0762 0x14c40b0854900ea) (w 0x185412681ab08b6 0x170c26f8821000e 0x1d6c2dc873f0f02 0x11542e087850b6e))) (q (q (w 0x134423b40258052 0x80433e403584b6 0x1f2423a83ab02e2 0x170c410824d02a6) (w 0xc1c45a85b70f8a 0x16e439780290756 0x12e22a85c10f0a 0xba056c081031d)) (q (w 0x16e430a80350096 0xa422a802500c2 0x194402f4025800e 0x2040f283ad0a2a) (w 0x224c14b80db0696 0x198c235807500da 0x1e042e18821111a 0x116c2db875b0e7e)))))) (q (q (q (q (q (w 0x11542dc85310156 0xec402a84e8805f 0x21201ac43d093a 0x314025c231108e) (w 0x208400386110d5a 0x99202ac4550b86 0x101c1bb843b038e 0xc2406d88f30812)) (q (w 0x8c40318751062a 0x170c2658821017e 0x16dc3ad85b90e5e 0x1ab402a806908aa) (w 0x15600386110dda 0x1ab4025811f0c95 0x17cc22a85c31042 0x1c308862f0016))) (q (q (w 0x9743fc83068017 0x7243f2809a80bf 0x13a4272849d03ca 0x6c03d809907ca) (w 0xe1421a863f080e 0x30c005805f0632 0x1bb435680550d66 0x132c41080070c22)) (q (w 0x16e439787810b86 0x16fc2d385b70eb6 0x1b6a005c02508aa 0x2e005803d0052) (w 0x2c30d80290de5 0x6e222800b800e 0x10436d80290c1d 0x2e005844d0036)))) (q (q (q (w 0x7340fd82150381 0x6543a381f90f1e 0x6e22d836b119e 0x960d4824d00f1) (w 0x186a020c13f0015 0x14202ac0070002 0x5c12687090036 0x2c0208055018e)) (q (w 0x5c0088146802f 0x46005802d0016 0x51a00bc0010015 0x1bcc22186eb0aa2) (w 0xc7c02180c7002e 0x1d3a00bc00b0022 0x1d6c2d688a103c6 0x4fc22d830b0f8a))) (q (q (w 0x110c37584010756 0x4400580010de6 0x17240294011802e 0x5c005813f0022) (w 0x4604986808017 0x23c28e801f1235 0x71c0f581ed077a 0x24c0c480670a6a)) (q (w 0xdfc3b2845b0756 0x2084118889306ee 0x16e439f872f0b86 0x14bc2db875b0f8a) (w 0x184a00bc4510b82 0x2c198844b0076 0x5cc0a2806e8037 0xe429a816d029a))))) (q (q (q (w 0xfcc0b0401f8462 0x6c00b860c805b 0x1d941bf8377003e 0x1854126823111ea) (w 0x170c26f882108b6 0xb422885b70eb6 0xf4003800b0026 0x4e003800b094e)) (q (w 0xf400980070029 0x2084126804a8027 0x1fa00ac4510b86 0x2c00980150242) (w 0x18c1ee80aa802b 0x1dc0014017849a 0xc34125825300ce 0x2741c98567063a))) (q (w 0xe64017866300ea 0x1cfc3c085c31042 0xcc42db875b0f8a 0x14c422d800b05fe) (w 0xe12684510b72 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(1,40047354588785028829001995915035852825),(2,2089081),(3,153),(4,2072801),(5,1835135),(6,123709420437590),(7,136354542354552),(8,4237626170582975963849135824278823711900287020),(9,69826505261080),(10,572025330518065238),(11,572025880273215513),(12,47833654960148),(14,16107044936),(16,1013419875374792728),(17,9371981927318366642201),(18,7646782891200676840242962284249151),(19,117655798071382),(20,6510264345),(21,16711753840),(23,2576175541247500674389032311160857),(24,463924643528065031),(25,983027765787542167515941617668),(26,589387172388648925087337192310112528678916),(27,72846340961486832418758792),(31,23892394091),(34,139654620758103),(36,69277555040352),(39,37783396452444696660688921),(44,16710942744),(45,13909417057454456905736),(47,195735886921733),(49,572023680511762457),(50,16711647380),(53,86869875302430),(56,9150287688077404217352),(57,1548445),(58,1711436586065797165),(62,136354475262048),(65,1261021641035644945),(67,136353804173398),(68,109959485063240),(70,702630819222724630),(74,38388006967746292265246745),(75,9150548940839411572761),(79,126458266583142),(81,136349643423768),(82,74961702391434258371829785),(83,9150287688078343741462),(84,567654461237099623503499872892873379135518),(86,6896326308225255409190482934775845),(91,69821068976153),(96,1477224113386323976),(97,153933305774087),(106,1823994134646661126),(118,69827377963121),(131,154487692648470),(135,4612235516961058168857),(159,1015895),(163,16711024712),(177,27984994340),(186,136353804419100),(191,1396185706828914713),(195,770036487278471087828353933337),(196,1878070871991271469),(205,110629920931010478137262126),(206,69827109462119),(207,2150173131189928875084353894891550),(283,123709420413014),(287,68727597793300),(294,67),(320,1144050659156541560),(324,8121057353),(328,1783483730447704081),(341,53332152672281),(373,33854018585804027250196524),(375,47830702170134),(425,56630687506439),(457,186922479886361),(482,22817177619),(496,56630687875097),(562,423386195406536724),(568,1116979577530286167),(577,1035913686403563541),(585,1396185706023608345),(599,139651399532613),(601,6912925769),(603,136347898544214),(612,3514649),(613,3547417),(621,153933708468232),(663,3514697),(664,27985420365),(673,216193674512613384),(691,208915598368797),(707,3481959),(713,22817759305),(715,153937466564625),(722,136347495153680),(724,56630687899673),(808,1860055372158091323),(826,1116978479696379925),(845,1144000077460652053),(880,188022998622239),(899,2150175607069896720337864199553028),(919,3416421),(922,3383639),(923,3383607),(927,3416445),(929,69827377897575),(941,3383679),(948,136347495694366),(953,436900846740586518),(960,3416405),(970,139654687866966),(1012,1720444885033402462),(1040,3547447),(1059,1396172513494687769),(1064,45081654640660),(1065,369308914816286728),(1120,180325276262425),(1122,193521630584909),(1128,27985059917),(1146,572025880273731615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xd200dc1210015 0x8fc1e2831d00ea 0xe4c2b380c300be 0x6c001401f813a) (w 0xc090864e8007 0x4c0058015002e 0xa2405681628007 0x17446080c111a2)) (q (w 0x2c1cc808904ae 0x16e43c0824d0026 0xc22885c10a5e 0x62400882ea802b) (w 0xddc0d2843b038e 0x124c0bf83dd06fe 0x2084126806311ea 0x16e439f872f0b86))) (q (q (w 0xba008c45b08a2 0xfc126800b0732 0x11442dc80130e5e 0xfc00f8003002a) (w 0x1cfc001801508b6 0x16e426587810e5e 0x93400984510b86 0xc11b800a8007)) (q (w 0xc141801c8007 0x940cf87e8802b 0x16c05485930a62 0x1aec1cc801100ba) (w 0x1e0400986d30e0a 0x11442db875b0b72 0x2c0048717002a 0x4b42fd40038006)))) (q (q (q (w 0x211c28584c90106 0x2fc07181270cea 0x27a008c1210caa 0x8c400880158896) (w 0x4c00581210caa 0x2a001c4450006 0x2dc3244011824e 0xc008862d0026)) (q (w 0x4001c00b0242 0x4c23880028027 0x41c07740138036 0x119402680d4802f) (w 0x12cc0104017802e 0xc00580590056 0x19200fc013089a 0x64045848300e6))) (q (q (w 0x51c07184430b52 0xe00f80030026 0x112c3804013833a 0x4c005800d0012) (w 0x4c222800e8027 0x3b4006c00b001a 0x1d0c001400f8006 0x3400780150027)) (q (w 0x3c0098026802b 0x4006c00d002a 0x4e09f800c801f 0x3418f801b0501) (w 0x162007c00f08fa 0x3c00180130e86 0x18c404a8620802b 0x43a00cc00d0006))))) (q (q (q (q (w 0x3400880190616 0x110c00a83e908b6 0x4840098003001e 0x14c42b540038016) (w 0x1a6c11f400b918a 0x111c37f400d8006 0x4618f8097001f 0x187a009c5a90051)) (q (w 0x1c0a00ac003000e 0x4e00186f70026 0x66001802900f9 0xf84423826d030d) (w 0x161c2ce819a8037 0x6c2ab8017045a 0x9b406386e106da 0xca00bc00307c2))) (q (q (w 0x1cd432882910142 0x13042a188530e6e 0x31c185859700ae 0x49c05f808c8037) (w 0x400c812100d6 0xa0c20a81470146 0x12dc00fc0070006 0xc1418415028e)) (q (w 0x5c00d85a48043 0x7c3848153049a 0xeac1858031027e 0x10540a380a30042) (w 0x5e00380030506 0x7c00b81270de5 0x5e1418415028e 0x31c00b82ef02e9)))) (q (q (q (w 0x51c0518021063e 0x1c0018283082a 0x11c26d806a802f 0x6401b84cb0242) (w 0x41e585c3010e 0x28c38e870308a2 0x5c1418415028e 0x3a00fc0070006)) (q (w 0x51c00b801f000a 0x3200bc283082a 0x6402483e9024e 0x7438e80010052) (w 0xc0518283002e 0x45c32a4001800e 0xd4c00d85fb0556 0x1bcc0a982830756))) (q (q (w 0x28c00c813f0e12 0x1c0018001000a 0x28c00c80c7014e 0x1c0018001000a) (w 0x740528768801b 0x54c0518283002e 0x4002800d0732 0x1c1a006c0070006)) (q (w 0x2c3b980910142 0x2e09f830b10a2 0x4002800d001d 0x3600187948003) (w 0x2a007c0010882 0xd4c0638711049a 0x7400084430e06 0x3c00a8283002e)))))) (q (q (q (w 0x1a6c428400b8006 0x31c00586f7024e 0xc007830b002a 0x60008441000e) (w 0x1c00a84410145 0x110c02240078006 0x1b6437b80130052 0x2e00180070002)) (q (w 0x1c00080110031 0x2c220800b000a 0x1c7c027871c8017 0x93438886d9095e) (w 0x4003800b0012 0x49c00540098006 0x1b54003805d00e2 0x160008009000a))) (q (w 0x1c00080230019 0x110400180050886 0xa 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h20 h27 h28 h32 h42 h44 h46 h50 h52 h58 h59 h64 h80 h96 h106 h114 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1462 21),Z2811,Z3918⟩,⟨(R u1 Z421 1),Z1814,Z3227,Z4011⟩,⟨(R Z668 u69 69),Z2055,Z3570,Z4152⟩,⟨(R u85 Z1069 85),Z2404,Z3784,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u96 Z1542 96),(R (R Z2881 u52 52) u64 64),Z3940⟩,⟨(R u42 Z474 42),(R u101 Z1891 101),Z3328,Z4048⟩,⟨(R u96 (R u80 Z813 80) 96),Z2185,Z3620,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u21 Z1140 21),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3826,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u80 Z1649 80) 96),(R u123 (R u121 Z3026 121) 123),Z3962⟩,⟨Z519,(R u37 Z1959 37),Z3432,Z4098⟩,⟨(R u20 Z897 20),Z2268,Z3694,(R u20 Z897 20)⟩,⟨(R Z1231 u84 84),(R (R Z2616 u52 52) u59 59),Z3863,(R Z1231 u84 84)⟩⟩,⟨⟨Z176,Z1765,(R u57 Z3117 57),Z3991⟩,⟨(R Z564 u91 91),Z2023,Z3517,Z4128⟩,⟨(R u20 Z995 20),Z2382,Z3752,(R u20 Z995 20)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u37 (R u21 Z2720 21) 37),Z3885,(R (R Z1339 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1506,Z2815,Z3923⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1839 u44 44) u52 52),(R (R Z3234 u59 59) u64 64),Z4015⟩,⟨(R u80 Z700 80),Z2060,Z3577,Z4156⟩,⟨(R u21 Z1078 21),Z2411,Z3791,(R u21 Z1078 21)⟩⟩,⟨⟨Z61,(R u27 Z1565 27),(R Z2906 u128 128),Z3948⟩,⟨(R u42 Z478 42),(R u101 Z1896 101),Z3335,Z4083⟩,⟨(R u96 (R u80 Z820 80) 96),(R (R Z2194 u44 44) u59 59),Z3653,(R u96 (R u80 Z820 80) 96)⟩,⟨(R u21 Z1144 21),(R Z2482 u128 128),Z3830,(R u21 Z1144 21)⟩⟩,⟨⟨Z146,(R u37 (R u1 Z1672 1) 37),(R u123 (R u121 Z3037 121) 123),Z3971⟩,⟨(R u27 Z524 27),(R u37 Z1970 37),Z3437,Z4104⟩,⟨(R (R Z932 u84 84) u114 114),Z2276,Z3710,(R (R Z932 u84 84) u114 114)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2678,Z3873,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z262,Z1774,Z3167,Z3997⟩,⟨(R (R Z587 u16 16) u44 44),Z2029,Z3524,Z4132⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2387,Z3758,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩,⟨(R u27 Z1358 27),(R u50 Z2764 50),Z3899,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1518,Z2830,Z3931⟩,⟨(R u42 Z463 42),Z1865,Z3317,Z4038⟩,⟨(R Z748 u16 16),(R u57 Z2076 57),Z3591,Z4160⟩,⟨(R u21 Z1085 21),Z2418,Z3813,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u27 Z1572 27),(R Z2911 u128 128),Z3954⟩,⟨Z499,Z1905,Z3351,Z4089⟩,⟨(R u21 (R u1 Z842 1) 21),Z2254,Z3661,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u20 Z1189 20),(R u50 Z2560 50),Z3840,(R u20 Z1189 20)⟩⟩,⟨⟨(R u20 Z151 20),(R u101 (R u65 Z1698 65) 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3976⟩,⟨(R u27 Z532 27),(R u101 Z1998 101),Z3460,Z4109⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z2304 101),Z3716,(R u27 (R u20 Z944 20) 27)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2695 u84 84) u114 114),Z3877,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R Z323 u5 5),Z1787,(R (R Z3183 u46 46) u58 58),Z4003⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2042,Z3546,Z4137⟩,⟨(R u21 Z1050 21),Z2392,Z3762,(R u21 Z1050 21)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2768,Z3908,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1527 96),Z2863,Z3936⟩,⟨Z470,(R u37 Z1885 37),Z3322,Z4044⟩,⟨(R u96 (R u80 Z806 80) 96),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3604,Z4164⟩,⟨Z1129,Z2435,Z3821,Z1129⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1589 96),(R u57 Z2926 57),Z3958⟩,⟨(R u27 Z515 27),(R u101 Z1934 101),Z3388,Z4093⟩,⟨(R u85 (R u65 Z868 65) 85),Z2258,Z3670,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1206 u32 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3859,(R Z1206 u32 32)⟩⟩,⟨⟨Z159,(R u50 Z1728 50),(R (R Z3104 u122 122) u128 128),Z3980⟩,⟨Z543,Z2017,Z3509,Z4113⟩,⟨(R u27 Z956 27),Z2369,Z3722,(R u27 Z956 27)⟩,⟨(R Z1335 u89 89),Z2700,Z3881,(R Z1335 u89 89)⟩⟩,⟨⟨Z369,Z1797,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4007⟩,⟨Z622,Z2048,Z3564,Z4148⟩,⟨(R u85 Z1062 85),Z2399,Z3776,(R u85 Z1062 85)⟩,⟨(R u96 Z1439 96),Z2793,Z3914,(R u96 Z1439 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1470,Z2812,Z3919⟩,⟨(R u65 Z434 65),Z1818,Z3231,Z4012⟩,⟨Z671,Z2056,Z3572,Z4153⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2406,Z3786,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1544,(R (R Z2884 u52 52) u64 64),Z3941⟩,⟨(R u42 Z475 42),(R u101 Z1892 101),Z3331,Z4049⟩,⟨(R u96 (R u80 Z815 80) 96),Z2188,Z3644,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u21 Z1141 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3827,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z125 65),(R (R u96 Z1654 96) u128 128),(R u123 (R u121 Z3027 121) 123),Z3964⟩,⟨(R u27 Z520 27),(R u37 Z1960 37),Z3433,Z4099⟩,⟨(R u50 (R u20 Z898 20) 50),Z2269,Z3696,(R u50 (R u20 Z898 20) 50)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z2618 u52 52) u59 59),Z3864,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨Z185,Z1770,(R u57 Z3118 57),Z3992⟩,⟨Z565,Z2025,Z3519,Z4129⟩,⟨(R u20 Z1001 20),Z2383,Z3755,(R u20 Z1001 20)⟩,⟨(R u27 Z1352 27),(R u101 (R u85 Z2736 85) 101),Z3886,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1507,Z2823,Z3927⟩,⟨Z459,(R (R Z1842 u44 44) u52 52),(R (R Z3236 u59 59) u64 64),Z4016⟩,⟨Z724,(R u57 (R u42 Z2067 42) 57),Z3578,Z4157⟩,⟨(R u21 Z1080 21),Z2413,Z3792,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z63 65),(R u27 Z1566 27),(R Z2907 u128 128),Z3949⟩,⟨(R u42 Z479 42),(R u101 Z1898 101),Z3337,Z4084⟩,⟨(R u96 (R u80 Z822 80) 96),(R (R Z2195 u44 44) u59 59),Z3654,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1154,(R u57 (R u50 Z2490 50) 57),Z3832,Z1154⟩⟩,⟨⟨(R u20 Z147 20),(R u37 (R u1 Z1677 1) 37),(R u123 (R u121 Z3039 121) 123),Z3972⟩,⟨(R u27 Z528 27),(R u37 Z1972 37),Z3439,Z4105⟩,⟨Z936,(R u37 Z2287 37),Z3712,Z936⟩,⟨Z1288,Z2679,Z3874,Z1288⟩⟩,⟨⟨(R Z272 u5 5),Z1775,(R (R (R Z3179 u46 46) u58 58) u64 64),Z3998⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2030,Z3525,Z4134⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2388,Z3759,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u50 Z2765 50),Z3901,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1519,Z2837,Z3933⟩,⟨Z465,Z1866,Z3318,Z4040⟩,⟨(R Z749 u16 16),(R u57 Z2080 57),Z3598,Z4161⟩,⟨(R u85 Z1106 85),Z2421,Z3816,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1577 u32 32),(R u57 Z2923 57),Z3955⟩,⟨(R Z507 u106 106),(R u37 Z1906 37),Z3352,Z4090⟩,⟨(R u21 (R u1 Z847 1) 21),Z2255,Z3663,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u20 Z1194 20),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3841,(R u20 Z1194 20)⟩⟩,⟨⟨(R u20 Z155 20),Z1712,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3977⟩,⟨Z534,Z2009,Z3465,Z4110⟩,⟨(R u27 (R u20 Z945 20) 27),(R (R Z2325 u105 105) u125 125),Z3718,(R u27 (R u20 Z945 20) 27)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2696 u84 84) u114 114),Z3878,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R Z326 u5 5),Z1788,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4004⟩,⟨Z615,Z2043,Z3550,Z4138⟩,⟨(R u21 Z1057 21),Z2394,Z3763,(R u21 Z1057 21)⟩,⟨(R (R u27 Z1367 27) u59 59),(R u50 Z2770 50),Z3909,(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1537 96),Z2869,Z3937⟩,⟨Z471,(R u37 (R Z1888 u5 5) 37),Z3323,Z4045⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3608,Z4165⟩,⟨(R u21 Z1130 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3823,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1605 u91 91),(R u57 Z2927 57),Z3959⟩,⟨Z516,(R u101 Z1937 101),Z3399,Z4095⟩,⟨Z883,Z2259,Z3689,Z883⟩,⟨(R u96 Z1217 96),Z2594,Z3860,(R u96 Z1217 96)⟩⟩,⟨⟨(R u20 Z160 20),(R u50 (R u42 Z1729 42) 50),(R u57 Z3106 57),Z3983⟩,⟨Z545,Z2019,Z3510,Z4124⟩,⟨(R (R Z984 u84 84) u91 91),Z2371,Z3724,(R (R Z984 u84 84) u91 91)⟩,⟨(R (R Z1336 u89 89) u122 122),(R u37 (R u21 Z2710 21) 37),Z3882,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨(R Z374 u16 16),Z1799,(R (R Z3210 u122 122) u128 128),Z4008⟩,⟨(R Z639 u5 5),Z2049,Z3566,Z4149⟩,⟨(R u85 Z1064 85),Z2400,Z3778,(R u85 Z1064 85)⟩,⟨(R u21 Z1449 21),Z2794,Z3915,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1481 85),Z2813,Z3920⟩,⟨(R u65 Z437 65),Z1819,(R (R Z3232 u59 59) u64 64),Z4013⟩,⟨(R (R Z695 u16 16) u46 46),Z2057,Z3574,Z4154⟩,⟨Z1076,Z2408,Z3787,Z1076⟩⟩,⟨⟨(R u1 Z44 1),Z1545,(R (R Z2885 u52 52) u64 64),Z3942⟩,⟨Z476,(R u101 Z1894 101),Z3333,Z4079⟩,⟨(R u96 (R u80 Z817 80) 96),(R (R Z2191 u44 44) u59 59),Z3645,(R u96 (R u80 Z817 80) 96)⟩,⟨(R u21 Z1142 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3828,(R u21 Z1142 21)⟩⟩,⟨⟨Z139,Z1659,(R u123 (R u121 Z3028 121) 123),Z3968⟩,⟨Z521,(R u37 Z1961 37),Z3434,Z4100⟩,⟨(R u50 (R u20 Z899 20) 50),(R Z2271 u106 106),Z3707,(R u50 (R u20 Z899 20) 50)⟩,⟨(R u57 Z1242 57),(R (R Z2619 u52 52) u59 59),Z3866,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z188 u84 84),Z1771,(R u57 Z3124 57),Z3993⟩,⟨Z567,Z2026,Z3521,Z4130⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),Z2385,Z3756,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩,⟨(R u27 Z1353 27),(R u101 (R u85 Z2742 85) 101),Z3895,(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1510,Z2824,Z3928⟩,⟨Z460,(R (R Z1843 u44 44) u52 52),(R Z3237 u59 59),Z4036⟩,⟨Z743,(R u57 (R u42 Z2070 42) 57),Z3579,Z4158⟩,⟨(R u21 Z1081 21),Z2415,Z3810,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u27 Z1570 27),(R Z2909 u128 128),Z3951⟩,⟨Z488,(R u101 Z1901 101),Z3339,Z4085⟩,⟨(R u96 (R u80 Z823 80) 96),(R u123 Z2216 123),Z3656,(R u96 (R u80 Z823 80) 96)⟩,⟨Z1182,(R u50 Z2547 50),Z3833,Z1182⟩⟩,⟨⟨(R u20 Z149 20),(R u37 (R u1 Z1678 1) 37),Z3052,Z3974⟩,⟨(R u27 Z529 27),(R u101 Z1986 101),Z3445,Z4107⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z2290 37),Z3713,(R u27 (R u20 Z941 20) 27)⟩,⟨Z1294,Z2681,Z3875,Z1294⟩⟩,⟨⟨Z308,Z1782,(R (R Z3180 u58 58) u64 64),Z3999⟩,⟨(R (R Z589 u28 28) u44 44),Z2031,Z3540,Z4135⟩,⟨(R u21 Z1044 21),Z2389,Z3760,(R u21 Z1044 21)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u50 Z2766 50),Z3905,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1520,Z2859,Z3934⟩,⟨(R u42 Z466 42),Z1868,Z3319,Z4041⟩,⟨(R u80 Z751 80),(R u42 Z2126 42),Z3601,Z4162⟩,⟨(R u85 Z1109 85),Z2428,Z3817,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1583 96),(R u57 Z2924 57),Z3956⟩,⟨Z512,(R u37 Z1908 37),Z3375,Z4091⟩,⟨(R u21 (R u1 Z849 1) 21),Z2256,Z3665,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u20 Z1195 20),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3854,(R u20 Z1195 20)⟩⟩,⟨⟨Z156,(R u50 Z1724 50),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3978⟩,⟨Z539,Z2011,Z3467,Z4111⟩,⟨(R u20 Z946 20),Z2358,Z3719,(R u20 Z946 20)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2697 u84 84) u114 114),Z3879,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R Z350 u69 69),Z1791,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4005⟩,⟨Z618,Z2044,Z3551,Z4139⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2395,Z3764,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u96 Z1432 96),(R u50 Z2771 50),Z3911,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1538 96),Z2875,Z3938⟩,⟨(R u42 Z472 42),(R u101 Z1889 101),Z3325,Z4046⟩,⟨(R u80 Z810 80),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3610,Z4166⟩,⟨(R u21 Z1131 21),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3824,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 (R u80 Z1640 80) 96),(R u57 Z2928 57),Z3960⟩,⟨Z517,(R u101 Z1939 101),Z3427,Z4096⟩,⟨(R u20 Z894 20),Z2266,Z3691,(R u20 Z894 20)⟩,⟨(R u96 Z1223 96),Z2613,Z3861,(R u96 Z1223 96)⟩⟩,⟨⟨(R u20 Z161 20),(R u50 (R u42 Z1732 42) 50),(R u57 Z3111 57),Z3984⟩,⟨Z547,Z2020,Z3512,Z4126⟩,⟨(R u20 Z990 20),Z2375,Z3739,(R u20 Z990 20)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u37 (R u21 Z2716 21) 37),Z3883,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),Z1800,Z3211,Z4009⟩,⟨Z648,Z2051,Z3568,Z4150⟩,⟨(R u85 Z1065 85),Z2401,Z3780,(R u85 Z1065 85)⟩,⟨(R u21 Z1452 21),(R Z2802 u114 114),Z3916,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1500,Z2814,Z3921⟩,⟨(R u65 Z443 65),Z1831,(R (R Z3233 u59 59) u64 64),Z4014⟩,⟨(R u80 Z698 80),Z2059,Z3575,Z4155⟩,⟨(R u21 Z1077 21),Z2409,Z3789,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1553,Z2886,Z3944⟩,⟨(R u42 Z477 42),(R u101 Z1895 101),Z3334,Z4080⟩,⟨(R u96 (R u80 Z819 80) 96),(R (R Z2193 u44 44) u59 59),Z3651,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u21 Z1143 21),(R u80 Z2474 80),Z3829,(R u21 Z1143 21)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1666 1) 37),(R u123 (R u121 Z3036 121) 123),Z3969⟩,⟨(R u27 Z522 27),(R u37 Z1969 37),Z3436,Z4102⟩,⟨(R u50 Z903 50),(R Z2272 u106 106),Z3708,(R u50 Z903 50)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2643 u113 113),Z3868,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z261,Z1773,Z3158,Z3994⟩,⟨(R (R Z586 u16 16) u28 28),Z2028,Z3522,Z4131⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2386,Z3757,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R u27 Z1355 27),Z2753,Z3897,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1517,Z2829,Z3930⟩,⟨Z462,(R (R Z1844 u44 44) u52 52),(R (R Z3261 u125 125) u128 128),Z4037⟩,⟨(R Z747 u16 16),(R u57 (R u42 Z2074 42) 57),Z3589,Z4159⟩,⟨(R u21 Z1083 21),Z2416,Z3811,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u27 Z1571 27),(R Z2910 u128 128),Z3952⟩,⟨Z497,(R u101 (R Z1904 u69 69) 101),Z3341,Z4086⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2218 u105 105),Z3658,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u20 Z1188 20),(R u50 Z2551 50),Z3835,(R u20 Z1188 20)⟩⟩,⟨⟨Z150,(R u101 (R u65 Z1692 65) 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3975⟩,⟨(R u27 Z531 27),(R u101 Z1996 101),Z3458,Z4108⟩,⟨(R u20 Z943 20),(R Z2299 u46 46),Z3715,(R u20 Z943 20)⟩,⟨Z1305,Z2690,Z3876,Z1305⟩⟩,⟨⟨Z309,Z1785,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4000⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2034,Z3545,Z4136⟩,⟨(R u21 Z1049 21),Z2390,Z3761,(R u21 Z1049 21)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2767,Z3906,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1521 u32 32),Z2862,Z3935⟩,⟨(R u42 Z469 42),Z1869,Z3321,Z4043⟩,⟨(R u80 Z805 80),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3602,Z4163⟩,⟨(R u85 Z1111 85),Z2432,Z3820,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z100 1),(R u96 Z1588 96),(R u57 Z2925 57),Z3957⟩,⟨Z513,(R u37 Z1911 37),Z3385,Z4092⟩,⟨(R u85 (R u65 Z862 65) 85),Z2257,Z3668,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u20 Z1201 20),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3858,(R u20 Z1201 20)⟩⟩,⟨⟨(R u20 Z158 20),(R u50 (R u42 Z1726 42) 50),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3979⟩,⟨Z542,Z2016,Z3508,Z4112⟩,⟨(R u27 Z954 27),Z2365,Z3721,(R u27 Z954 27)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2699 u84 84) u114 114),Z3880,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z353,Z1796,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4006⟩,⟨Z621,Z2045,Z3563,Z4140⟩,⟨(R u85 Z1060 85),Z2398,Z3775,(R u85 Z1060 85)⟩,⟨(R u96 Z1433 96),Z2777,Z3913,(R u96 Z1433 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1539 96),(R (R Z2880 u52 52) u64 64),Z3939⟩,⟨Z473,(R u101 Z1890 101),Z3327,Z4047⟩,⟨(R u96 (R u80 Z811 80) 96),Z2170,Z3613,Z4167⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3825,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1643 96),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3961⟩,⟨(R u27 Z518 27),Z1958,Z3430,Z4097⟩,⟨(R u50 (R u20 Z896 20) 50),Z2267,Z3692,(R u50 (R u20 Z896 20) 50)⟩,⟨(R u96 Z1228 96),(R (R Z2615 u52 52) u59 59),Z3862,(R u96 Z1228 96)⟩⟩,⟨⟨Z163,(R (R Z1763 u106 106) u114 114),(R u57 Z3112 57),Z3989⟩,⟨(R Z559 u91 91),Z2022,Z3515,Z4127⟩,⟨(R u20 Z992 20),(R Z2377 u106 106),Z3750,(R u20 Z992 20)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u37 (R u21 Z2719 21) 37),Z3884,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z420 1),Z1808,Z3226,Z4010⟩,⟨(R Z665 u69 69),Z2054,Z3569,Z4151⟩,⟨(R u85 Z1068 85),Z2402,Z3783,(R u85 Z1068 85)⟩,⟨(R u21 Z1456 21),Z2806,Z3917,(R u21 Z1456 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
