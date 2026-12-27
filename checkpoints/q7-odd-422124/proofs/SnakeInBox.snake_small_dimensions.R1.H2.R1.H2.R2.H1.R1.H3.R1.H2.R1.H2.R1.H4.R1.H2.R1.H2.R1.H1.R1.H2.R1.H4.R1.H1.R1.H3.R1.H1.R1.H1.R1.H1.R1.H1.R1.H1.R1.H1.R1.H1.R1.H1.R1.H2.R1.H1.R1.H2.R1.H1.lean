import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 9664225296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 434213) (lf 14027448463) (lf 1666398938913718322)) (node (node (lf 95118293082253) (lf 15436374118) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 136903762043033) (lf 140204511707358)) (node (node (lf 99516339626117) (lf 16644923512) (lf 99516339626117) (lf 99516339626117)) (lf 4228341787) (lf 140202699579551) (lf 3424565)) (node (lf 981886983952621714) (lf 581699) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 9463472261) (lf 10201096216) (lf 9463472261) (lf 9463472261)) (lf 3288637449) (lf 7583965201) (lf 3080313)) (node (node (lf 927837191354310790) (lf 12080472116) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686289) (lf 16846119067) (lf 3449251)) (node (lf 84023517438318590189256710) (lf 68723570745373) (lf 123709890961617) (lf 3309885)) (node (lf 34636831121435) (lf 127008023109831) (lf 62129856897103) (lf 3244397))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 1925307) (lf 679955) (lf 8389615707)) (node (node (lf 936845489248239752) (lf 16107044931) (lf 936845489248239752) (lf 936845489248239752)) (lf 29140480991253) (lf 53332690034775) (lf 3424537)) (node (lf 1261021641035644936) (lf 103915996946589) (lf 1612349146651181126) (lf 3195211)) (node (lf 122606218043535) (lf 1695949) (lf 131407143362735) (lf 3424627))) (node (node (node (lf 1677795333) (lf 10604077086) (lf 1677795333) (lf 1677795333)) (lf 15906349229) (lf 1540282755446259734) (lf 139104664527069)) (node (node (lf 1946329107) (lf 126458870415456) (lf 1946329107) (lf 1946329107)) (lf 3422871575) (lf 105784551419033653416149022) (lf 3424553)) (node (lf 50029859676187) (lf 17114325167) (lf 16644907238) (lf 3473751)) (node (lf 10625756950164884652056) (lf 14832738501) (lf 132507192107185) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 98967120789636) (lf 16040845519) (lf 2007219)) (node (node (lf 112711552966797) (lf 16107044899) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 136354006220952) (lf 1148555359906676926)) (node (node (lf 17044108140563) (lf 17047576702) (lf 17044108140563) (lf 17044108140563)) (lf 12685107355) (lf 9371954918371161129118) (lf 3359031)) (node (lf 10477894764999764770828) (lf 1630403) (lf 8389500973) (lf 3424613))) (node (node (node (lf 11074117765) (lf 126454038577176) (lf 11074117765) (lf 11074117765)) (lf 162730942431240) (lf 123709085573265) (lf 3080313)) (node (node (lf 82208726765350394861289480) (lf 138550545711156) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1080961229026328720) (lf 139103053766813) (lf 3547567)) (node (lf 118208171548823) (lf 12685107381) (lf 123709958062288) (lf 3350935)) (node (lf 52228882915351) (lf 1035941177349128326) (lf 69826438291535) (lf 3285391))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 14698569875) (lf 17114833147)) (node (node (lf 5570207763) (lf 16912449603) (lf 5570207763) (lf 5570207763)) (lf 1387137825643986964) (lf 69825498701911) (lf 3277083)) (node (lf 119309428007063) (lf 9298010295745849426076) (lf 131407277777095) (lf 3342667)) (node (lf 999903581552459918) (lf 1695939) (lf 1974385) (lf 3375481))) (node (node (node (lf 139273) (lf 138549069316126) (lf 139273) (lf 139273)) (lf 3288719399) (lf 122610110881991) (lf 1139548160517701820)) (node (node (lf 1677893637) (lf 136354475212896) (lf 1677893637) (lf 1677893637)) (lf 170427658059798) (lf 123710025195679) (lf 3162411)) (node (lf 10404369013426501148690) (lf 1144019321196232862) (lf 893035) (lf 3391835)) (node (lf 319523) (lf 15906480269) (lf 132507057856689) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (lf 843815) (lf 6510223439) (lf 1859795)) (node (node (lf 25840603766799) (lf 16912449571) (lf 25840603766799) (lf 25840603766799)) (lf 7583703087) (lf 12765696389844703002650) (lf 3227907)) (node (node (lf 47830836387863) (lf 138555109113976) (lf 47830836387863) (lf 47830836387863)) (lf 16845856923) (lf 1585320401457250336) (lf 3506487)) (node (lf 121506572230805) (lf 13222035588) (lf 132507057627309) (lf 3359079))) (node (node (node (lf 7231862348606289805445) (lf 136349643374616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 132505178579089) (lf 136904835801273)) (node (node (lf 97316511015053) (lf 15033172035) (lf 97316511015053) (lf 97316511015053)) (lf 3557187603) (lf 139103053652125) (lf 3178773)) (node (lf 711652314142883974) (lf 139100906021045) (lf 7315677221) (lf 3342663)) (node (lf 86441664369572614550765582) (lf 180325276237832) (lf 140203907735783) (lf 3408241))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (lf 7315365933) (lf 22817685524) (lf 17114816699)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 134702859460757) (lf 69825498701855) (lf 3490079)) (node (lf 828746454143238280) (lf 69823216705567) (lf 1071984270166999238) (lf 3391829)) (node (lf 53328528793629) (lf 1925339) (lf 62129722499121) (lf 3473785))) (node (node (node (lf 79174032212100) (lf 548899) (lf 79174032212100) (lf 79174032212100)) (lf 4228243495) (lf 122609976533143) (lf 69827243663423)) (node (node (lf 3556941829) (lf 15772467302) (lf 3556941829) (lf 3556941829)) (lf 16711622837) (lf 140202833862863) (lf 3309867)) (node (lf 102814874558611) (lf 12685090993) (lf 1941739) (lf 3244383)) (node (lf 1368227) (lf 6376005711) (lf 1085498367650955440) (lf 3473791)))) (node (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (lf 95668720124038) (lf 7583965261) (lf 16980582645)) (node (node (lf 113810124972175) (lf 13087703092) (lf 113810124972175) (lf 113810124972175)) (lf 11216124826914795126800) (lf 14832853147) (lf 3318163)) (node (lf 5838659603) (lf 68723570860085) (lf 193520556703776) (lf 3522875)) (node (lf 990895282651873428) (lf 5839052807) (lf 1080994218401956012) (lf 3506535))) (node (node (node (lf 4764803079) (lf 10940022812) (lf 4764803079) (lf 4764803079)) (lf 1433763) (lf 1080978823360118928) (lf 1121530463204868280)) (node (node (lf 792713258540826760) (lf 876611) (lf 792713258540826760) (lf 792713258540826760)) (lf 12148170899) (lf 9298167940976811278492) (lf 3293463)) (node (lf 18143619768329) (lf 16980091061) (lf 23891640356) (lf 3457353)) (node (lf 105014032031887) (lf 647245) (lf 140203907735727) (lf 3506545))) (node (node (node (lf 1677795335) (lf 13087522846) (lf 1677795335) (lf 1677795335)) (lf 15906250925) (lf 52232641372183) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 9002839869819446395028) (lf 69825364418639) (lf 3293473)) (node (lf 972878684850651272) (lf 11732696719070832476190) (lf 1071983720075411622) (lf 3539285)) (node (lf 18143888220177) (lf 7315496973) (lf 1657386792661942320) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 14362632278) (lf 42333143965709) (lf 42333143965709)) (lf 12819243183) (lf 999917878962077846) (lf 1720444884831944766)) (node (node (lf 99516339626131) (lf 139653412798566) (lf 99516339626131) (lf 99516339626131)) (lf 1531963) (lf 122610245099679) (lf 3309873)) (node (lf 120407194820755) (lf 12752224432) (lf 1941613) (lf 3408225)) (node (lf 3557138469) (lf 7449862223) (lf 1007667) (lf 85771570872336))))) (node (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (lf 303109) (lf 14966972615) (lf 2056437)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 136904298930329) (lf 140204511707326)) (node (node (lf 702645114753925252) (lf 16912449643) (lf 702645114753925252) (lf 702645114753925252)) (lf 8254906427) (lf 140202699514015) (lf 3473717)) (node (lf 1286173) (lf 680003) (lf 68727060930605) (lf 3539297))) (node (node (node (lf 10000343173) (lf 13087473688) (lf 10000343173) (lf 10000343173)) (lf 162730942447652) (lf 62128917192721) (lf 3080313)) (node (node (lf 1187857) (lf 15772057652) (lf 1187857) (lf 1187857)) (lf 16174686381) (lf 9224371956933029675162) (lf 3457285)) (node (lf 87421443301523) (lf 11658617006051033448476) (lf 1013431976714764496) (lf 3326269)) (node (lf 34636831121431) (lf 118211393151111) (lf 62129856897071) (lf 3342701))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 1053944579064430754) (lf 6107619411) (lf 8389615675)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 69825498701915) (lf 3473689)) (node (lf 1261025489527685128) (lf 139100905971885) (lf 1612349146651181094) (lf 3244363)) (node (lf 855771350710796430) (lf 1679555) (lf 140203773255855) (lf 3506547))) (node (node (node (lf 73733) (lf 15771877406) (lf 73733) (lf 73733)) (lf 15906218125) (lf 12617996332616565440534) (lf 1139548161054703836)) (node (node (lf 3556941843) (lf 15033262176) (lf 3556941843) (lf 3556941843)) (lf 4228177943) (lf 105785658223678075989245982) (lf 3457321)) (node (lf 50031738740763) (lf 17114325151) (lf 136355549880550) (lf 3490135)) (node (lf 10625756950164884652048) (lf 13758931085) (lf 132507192074449) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 9664552976) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 16040714383) (lf 2056419)) (node (node (lf 918828892453707908) (lf 16107462768) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781505959783715618958) (lf 136354476007576) (lf 3162371)) (node (node (lf 1677910035) (lf 136355548954736) (lf 1677910035) (lf 1677910035)) (lf 12819325083) (lf 1843297) (lf 3408183)) (node (lf 10478020867438799962132) (lf 1728707) (lf 110016824881924623630434348) (lf 3457381))) (node (node (node (lf 13221601413) (lf 10201423896) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 132505178595473) (lf 136905641238745)) (node (node (lf 82209907356971112272592904) (lf 139650057355316) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1466419) (lf 139103322218701) (lf 3383707)) (node (lf 118207768879239) (lf 12685107357) (lf 123709823844560) (lf 3547567)) (node (lf 52228882882575) (lf 5436399625) (lf 69826438291503) (lf 3309935))) (node (node (node (lf 10134610055) (lf 131951865233436) (lf 10134610055) (lf 10134610055)) (lf 7315267629) (lf 981902380672499858) (lf 16980599003)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 53332690001951) (lf 3440925)) (node (lf 119307280490633) (lf 1564735) (lf 128108608413863) (lf 3178833)) (node (lf 999903581552427150) (lf 1794255) (lf 62129856946257) (lf 3408249))) (node (node (node (lf 204809) (lf 139648580960286) (lf 204809) (lf 204809)) (lf 4228259887) (lf 122610110881943) (lf 9335178535360133824700)) (node (node (lf 3556974613) (lf 138553498501216) (lf 3556974613) (lf 3556974613)) (lf 170428463366166) (lf 123710025162959) (lf 3195179)) (node (lf 87421711769747) (lf 12819341497) (lf 909419) (lf 3440987)) (node (lf 417827) (lf 8707854109071898083468) (lf 1085498367919587536) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 6912598055) (lf 7583965263) (lf 1859763)) (node (node (lf 9961593105863934074886) (lf 16912769148) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288702993) (lf 14967087323) (lf 3252619)) (node (node (lf 1677910023) (lf 139654620758136) (lf 1677910023) (lf 1677910023)) (lf 9224227824150620029082) (lf 193520556818464) (lf 3522871)) (node (lf 121506572230797) (lf 1630279) (lf 139104127393965) (lf 3408231))) (node (node (node (lf 1105927) (lf 138548666662936) (lf 1105927) (lf 1105927)) (lf 1417379) (lf 132506252353681) (lf 136905574121688)) (node (node (lf 114908697059469) (lf 15033983072) (lf 114908697059469) (lf 114908697059469)) (lf 483379) (lf 1135030266232520908) (lf 3227925)) (node (lf 963857191810515078) (lf 139100906021021) (lf 23891640418) (lf 3375433)) (node (lf 87421577519247) (lf 22012280840) (lf 132507192058063) (lf 3441009))) (node (node (node (lf 13356032135) (lf 10940039198) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 22817685524) (lf 9372081034554964132026)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 6936804533563976614036) (lf 69825364451415) (lf 3522847)) (node (lf 972861642219094152) (lf 4228243487) (lf 1071984270166999206) (lf 3424597)) (node (lf 18144022437905) (lf 1053962173398220994) (lf 1657386792662171728) (lf 3506553))) (node (node (node (lf 83572078723204) (lf 1335363) (lf 83572078723204) (lf 83572078723204)) (lf 7449468967) (lf 999917878962176198) (lf 69826438225983)) (node (node (lf 83417800140907063963435012) (lf 131956831289446) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136901614280857) (lf 123710025097375) (lf 3326251)) (node (lf 120407060603027) (lf 104466222612656) (lf 1958123) (lf 3318163)) (node (lf 1466531) (lf 7449747535) (lf 1085497268139327664) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 10200834072) (lf 2483101701) (lf 2483101701)) (lf 3288653861) (lf 62128917192781) (lf 16712114357)) (node (node (lf 113810124955783) (lf 117659824472116) (lf 113810124955783) (lf 113810124955783)) (lf 11879702673) (lf 14967070931) (lf 3326211)) (node (lf 2080563207) (lf 68723570860061) (lf 123710025212121) (lf 3178813)) (node (lf 990895282651873420) (lf 6912794631) (lf 1135037413930401964) (lf 3539303))) (node (node (node (lf 2617368583) (lf 98966515908636) (lf 2617368583) (lf 2617368583)) (lf 1532079) (lf 1728595) (lf 136904768684216)) (node (node (lf 936828446616682632) (lf 1925187) (lf 936828446616682632) (lf 936828446616682632)) (lf 837768498751226002) (lf 1135028616763637916) (lf 3326231)) (node (lf 18143619751945) (lf 12684992669) (lf 1892455) (lf 3490121)) (node (lf 122606218076303) (lf 745549) (lf 132507191861423) (lf 3539313))) (node (node (node (lf 1677795335) (lf 117658348077086) (lf 1677795335) (lf 1677795335)) (lf 11611185293) (lf 1540282755446358086) (lf 208915598884924)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857884217955877012) (lf 52232641437727) (lf 3326241)) (node (lf 1269787) (lf 12819325087) (lf 136905372803303) (lf 3359063)) (node (lf 53328528777241) (lf 14832771277) (lf 1657386792527724592) (lf 3375485))) (node (node (node (lf 86321394720901) (lf 15033172003) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 999917328870719638) (lf 1720444884026638398)) (node (node (lf 86321931657349) (lf 16107044971) (lf 86321931657349) (lf 86321931657349)) (lf 4228358203) (lf 140202699612319) (lf 3326257)) (node (lf 837756402579759250) (lf 12752191664) (lf 8389533805) (lf 3440993)) (node (lf 3020201989) (lf 14027448519) (lf 811091) (lf 86871082516496))))) (node (node (node (node (node (lf 1204357) (lf 117657408552976) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 16040714439) (lf 2007267)) (node (node (lf 112711552868493) (lf 1335403) (lf 112711552868493) (lf 112711552868493)) (lf 12819226767) (lf 136354476007638) (lf 140204511576254)) (node (node (lf 810733704834072708) (lf 16913358972) (lf 810733704834072708) (lf 810733704834072708)) (lf 94905178124558541550665754) (lf 9371954918371161194702) (lf 3506485)) (node (lf 33537319477269) (lf 811075) (lf 62129722466349) (lf 3375461))) (node (node (node (lf 11074084997) (lf 117657945423896) (lf 11074084997) (lf 11074084997)) (lf 162730271342600) (lf 101553901350691461298487312) (lf 3080313)) (node (node (lf 44533509398541) (lf 131953475846196) (lf 44533509398541) (lf 44533509398541)) (lf 132503030833297) (lf 139103322218715) (lf 3482023)) (node (lf 118207768879251) (lf 11658900734477227884572) (lf 123709958095064) (lf 3211583)) (node (lf 52229017165847) (lf 127008023044231) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 10134560903) (lf 126454307012636) (lf 10134560903) (lf 10134560903)) (lf 1417261) (lf 14698602707) (lf 8523833435)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125476) (lf 53332690034719) (lf 3522841)) (node (lf 1261025489527668744) (lf 139100905971869) (lf 1612345298024710182) (lf 3260747)) (node (lf 999886538786652302) (lf 1794253) (lf 8855513644349823500462) (lf 3539315))) (node (node (node (lf 1677860873) (lf 131951999451166) (lf 1677860873) (lf 1677860873)) (lf 8707709976289488437388) (lf 122610110882003) (lf 1139548161054703804)) (node (node (lf 29139004497941) (lf 15772418144) (lf 29139004497941) (lf 29139004497941)) (lf 170428463464486) (lf 123710025195735) (lf 3506473)) (node (lf 10404224882845128286226) (lf 140200551866527) (lf 16644964585) (lf 3539287)) (node (lf 1335331) (lf 15906611405) (lf 132507192074417) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 15771762704) (lf 1335431) (lf 1335431)) (lf 385063) (lf 8781650092566125265038) (lf 2056403)) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 1794139) (lf 3187075)) (node (node (lf 17044108140551) (lf 138554572243056) (lf 17044108140551) (lf 17044108140551)) (lf 16845889723) (lf 53332689952801) (lf 3424567)) (node (lf 10478020865789331144716) (lf 1859779) (lf 139104396091597) (lf 3506533))) (node (node (node (lf 11074183301) (lf 15771828248) (lf 11074183301) (lf 11074183301)) (lf 483375) (lf 132506252353741) (lf 136905641238713)) (node (node (lf 82209907429036952849072140) (lf 14362001475) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 434227) (lf 123709890863261) (lf 3293455)) (node (lf 118208171532435) (lf 16980091067) (lf 1859683) (lf 3211591)) (node (lf 52231030431767) (lf 22012362822) (lf 110620845065368920025317422) (lf 3342703))) (node (node (node (lf 13355835527) (lf 136349911810076) (lf 13355835527) (lf 13355835527)) (lf 4094009381) (lf 2785362) (lf 16980598971)) (node (node (lf 5570224147) (lf 17046683715) (lf 5570224147) (lf 5570224147)) (lf 1387141674136010772) (lf 69825498701903) (lf 3522845)) (node (lf 119309428007061) (lf 4228341791) (lf 127008828350631) (lf 3244369)) (node (lf 18144022470681) (lf 1925327) (lf 62129856946225) (lf 3424633))) (node (node (node (lf 84122371432583) (lf 12080021539) (lf 84122371432583) (lf 84122371432583)) (lf 3288719375) (lf 119311441649815) (lf 1139544861982818492)) (node (node (lf 1946329093) (lf 139653010145376) (lf 1946329093) (lf 1946329093)) (lf 1396149972701069334) (lf 140202833862871) (lf 3244331)) (node (lf 102815008792731) (lf 12819341489) (lf 876643) (lf 3490139)) (node (lf 811043) (lf 1695823) (lf 1085498367919587504) (lf 3408255)))) (node (node (node (node (lf 873787397950718084) (lf 139647641436176) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912532487) (lf 62128917192783) (lf 1728691)) (node (node (lf 87420906365063) (lf 17046986878) (lf 87420906365063) (lf 87420906365063)) (lf 7583703085) (lf 14832853203) (lf 3260675)) (node (node (lf 5838675991) (lf 139654889193596) (lf 5838675991) (lf 5838675991)) (lf 1548349) (lf 1585320401457250336) (lf 3359035)) (node (lf 846763051944411276) (lf 5839118407) (lf 1135039063399416012) (lf 3424615))) (node (node (node (lf 1543577607) (lf 139648178307096) (lf 1543577607) (lf 1543577607)) (lf 1532077) (lf 1080987069898670284) (lf 136905574121656)) (node (node (lf 97316511015049) (lf 15435874371) (lf 97316511015049) (lf 97316511015049)) (lf 417811) (lf 1008927827197264028) (lf 3211543)) (node (lf 1253401) (lf 12685058221) (lf 195720318304292) (lf 3408201)) (node (lf 105014032031895) (lf 180325276237832) (lf 132507192058031) (lf 3457393))) (node (node (node (lf 7305658333200028598407) (lf 98966650126366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 2785300) (lf 2072701)) (node (node (lf 10403111059) (lf 14362173526) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759972) (lf 52232909938719) (lf 3178785)) (node (lf 972878684850667668) (lf 8523341871) (lf 1044962122311188646) (lf 3473749)) (node (lf 53328528793625) (lf 1679437) (lf 1657386792662171696) (lf 3539321))) (node (node (node (lf 1155085) (lf 1597603) (lf 1155085) (lf 1155085)) (lf 7449600047) (lf 999917878962176150) (lf 1720444884832075870)) (node (node (lf 86321931657363) (lf 136354877866086) (lf 86321931657363) (lf 86321931657363)) (lf 16711622809) (lf 140202833862815) (lf 3178801)) (node (lf 120409073885339) (lf 104466222612656) (lf 1925347) (lf 3342687)) (node (lf 1859747) (lf 6375989319) (lf 1007715) (lf 3539327)))) (node (node (node (node (lf 2483200005) (lf 10939990040) (lf 2483200005) (lf 2483200005)) (lf 2617548809) (lf 7584096337) (lf 16980549813)) (node (node (lf 113811198828687) (lf 123157382692916) (lf 113811198828687) (lf 113811198828687)) (lf 16174686383) (lf 14967070875) (lf 3350935)) (node (lf 5838725143) (lf 68723570810925) (lf 123710025212113) (lf 3244349)) (node (lf 990895282651824268) (lf 56630687883271) (lf 1957999) (lf 3178861))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 712787) (lf 2056315)) (node (node (lf 936845489248256140) (lf 1597547) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 1135030266232406172) (lf 3375385)) (node (lf 10330320810210796666888) (lf 16980091053) (lf 61029808365607) (lf 3539273)) (node (lf 122608365592731) (lf 745551) (lf 140203773452495) (lf 3359091))) (node (node (node (lf 73735) (lf 123155906297886) (lf 73735) (lf 73735)) (lf 15906218149) (lf 1540282755446358038) (lf 1711436586065690684)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 9002857885867424645268) (lf 69825364418591) (lf 3375401)) (node (lf 17044376608787) (lf 17114325179) (lf 136355549880550) (lf 3408215)) (node (lf 53328528777233) (lf 15906513101) (lf 132507192107241) (lf 3391869))) (node (node (node (lf 95117487743109) (lf 15033720928) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 136904298930391) (lf 14093884496544365527102)) (node (node (lf 99516339658901) (lf 16108052592) (lf 99516339658901) (lf 99516339658901)) (lf 4094124083) (lf 140202699579599) (lf 3375413)) (node (lf 981871590655615122) (lf 12617973936) (lf 7584194637) (lf 3473761)) (node (lf 368677) (lf 14966989007) (lf 811059) (lf 10939924496))))) (node (node (node (node (node (lf 1335429) (lf 123154966773776) (lf 1335429) (lf 1335429)) (lf 94569074278532) (lf 13893165199) (lf 2007251)) (node (node (lf 112710479093893) (lf 1925283) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 123159866687640) (lf 140203706269886)) (node (node (lf 1237015) (lf 17046683755) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 8265145767599913156766) (lf 3522869)) (node (lf 33537050976269) (lf 1614019) (lf 8389501005) (lf 3391845))) (node (node (node (lf 10000375941) (lf 123155503644696) (lf 10000375941) (lf 10000375941)) (lf 162730942447624) (lf 132506252353743) (lf 3080313)) (node (node (lf 44533509529617) (lf 136351522422836) (lf 44533509529617) (lf 44533509529617)) (lf 16174686353) (lf 123709890977949) (lf 3514795)) (node (lf 87421443301511) (lf 11658900734476825231388) (lf 123709958095056) (lf 3277119)) (node (lf 52231030448159) (lf 963883583311200390) (lf 69826572574767) (lf 3244399))) (node (node (node (lf 11208302727) (lf 10469859356) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 14430134419) (lf 8523833403)) (node (node (lf 1812111379) (lf 16644595832) (lf 1812111379) (lf 1812111379)) (lf 1387141674136125460) (lf 53332690001999) (lf 3244315)) (node (lf 101715094462613) (lf 139100905906333) (lf 1612349146650951718) (lf 3293515)) (node (lf 999903581552459926) (lf 1925325) (lf 9372026984762365821102) (lf 3252619))) (node (node (node (lf 1677860873) (lf 136350046027806) (lf 1677860873) (lf 1677860873)) (lf 1433647) (lf 119311441748167) (lf 1139548161054572732)) (node (node (lf 1946361877) (lf 131956428636256) (lf 1946361877) (lf 1946361877)) (lf 170428463464470) (lf 140202833862875) (lf 3522857)) (node (lf 10404368998033204142098) (lf 140200551768223) (lf 1925227) (lf 3359067)) (node (lf 303139) (lf 14832738445) (lf 132507057856721) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 131951059927056) (lf 1597575) (lf 1597575)) (lf 319495) (lf 1712209) (lf 2056371)) (node (node (lf 17043571204103) (lf 16644333688) (lf 17043571204103) (lf 17043571204103)) (lf 3288719377) (lf 6376087635) (lf 3195139)) (node (node (lf 2080579607) (lf 139654083887216) (lf 2080579607) (lf 2080579607)) (lf 12550824091) (lf 193520556818512) (lf 3473719)) (node (lf 10478020867438799912972) (lf 112163408068740) (lf 139104396091565) (lf 3539301))) (node (node (node (lf 13221666949) (lf 131951596797976) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 123709085556881) (lf 136905641107641)) (node (node (lf 82209907429036952849055752) (lf 14362894422) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 139103322218653) (lf 3522833)) (node (lf 118208171532423) (lf 103916399665309) (lf 843875) (lf 3227975)) (node (lf 86441664369572614550798358) (lf 180325276237832) (lf 110621361574202983892762670) (lf 3375473))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 7315234853) (lf 22817685524) (lf 17114816731)) (node (node (lf 10134659219) (lf 17047249022) (lf 10134659219) (lf 10134659219)) (lf 134702859493557) (lf 53332689936415) (lf 3359007)) (node (lf 119309428007049) (lf 8523341883) (lf 131407143297191) (lf 3375445)) (node (lf 18144022470673) (lf 1794243) (lf 62129856716849) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 12080930868) (lf 84122371432581) (lf 84122371432581)) (lf 7449485359) (lf 118211661586583) (lf 2089087)) (node (node (lf 3557007381) (lf 15435915366) (lf 3557007381) (lf 3557007381)) (lf 12416622745) (lf 123710025162911) (lf 3260715)) (node (lf 120407194837147) (lf 12819308721) (lf 1007723) (lf 3211615)) (node (lf 1351843) (lf 5436465223) (lf 1085498367919390896) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 6510223437) (lf 1126034062429536434)) (node (node (lf 96217938927759) (lf 12080144436) (lf 96217938927759) (lf 96217938927759)) (lf 7583703057) (lf 16846135515) (lf 3293443)) (node (lf 2080563219) (lf 33539064504349) (lf 1585320401457250336) (lf 3391803)) (node (lf 990878240020267148) (lf 6912925767) (lf 1135039063399415980) (lf 3457383))) (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (lf 1925293) (lf 1008921229322190992) (lf 136905573990584)) (node (node (lf 114908697059465) (lf 15436636262) (lf 114908697059465) (lf 114908697059465)) (lf 12550840499) (lf 1135030266232520860) (lf 3277079)) (node (lf 18143619768341) (lf 12685058205) (lf 23891558436) (lf 3424585)) (node (lf 122606218076311) (lf 22012362760) (lf 140203907735759) (lf 3482023))) (node (node (node (lf 1122313) (lf 10603749406) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 1761367) (lf 208915598884972)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759956) (lf 69825364451359) (lf 3244321)) (node (lf 972878684850667656) (lf 8523341855) (lf 1071984270166769830) (lf 3490133)) (node (lf 53328528793617) (lf 7315529805) (lf 13577312605488510795824) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 14362001443) (lf 24740957921293) (lf 24740957921293)) (lf 11879702695) (lf 972895731106496662) (lf 1720444884832075838)) (node (node (lf 99516071190675) (lf 138553901154406) (lf 99516071190675) (lf 99516071190675)) (lf 136351858458776) (lf 140202699612375) (lf 3211569)) (node (lf 102815008776339) (lf 12752224440) (lf 2056427) (lf 3375457)) (node (lf 1351717) (lf 7449731143) (lf 1007699) (lf 83572547584016)))) (node (node (node (node (lf 9592469058911473827845) (lf 98966247473176) (lf 9592469058911473827845) (lf 9592469058911473827845)) (lf 3288653833) (lf 6510223377) (lf 2039929)) (node (node (lf 927837190414786694) (lf 126455917625396) (lf 927837190414786694) (lf 927837190414786694)) (lf 132503030849681) (lf 14698569883) (lf 3416479)) (node (lf 5838659591) (lf 68723570810909) (lf 123710025179345) (lf 3277117)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 69826572574823) (lf 3195245))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (lf 1532067) (lf 745555) (lf 8523849851)) (node (node (lf 936845489248256136) (lf 1925315) (lf 936845489248256136) (lf 936845489248256136)) (lf 33538661834773) (lf 1826911) (lf 3408153)) (node (lf 1261025489527685140) (lf 16980091037) (lf 61029808136231) (lf 3162443)) (node (lf 105014031999119) (lf 12175328519692063703106) (lf 140203773452463) (lf 3391859))) (node (node (node (lf 1677795333) (lf 126454441230366) (lf 1677795333) (lf 1677795333)) (lf 12684992653) (lf 1540278906820018198) (lf 208915598770236)) (node (node (lf 1677893651) (lf 139652339056726) (lf 1677893651) (lf 1677893651)) (lf 4228276247) (lf 69825364353055) (lf 3408169)) (node (lf 32437673631771) (lf 12819226783) (lf 16108036326) (lf 3424599)) (node (lf 53328528744465) (lf 14027432077) (lf 132507192107217) (lf 3416479))) (node (node (node (lf 112709673787525) (lf 15435874339) (lf 112709673787525) (lf 112709673787525)) (lf 12819226791) (lf 123709622509721) (lf 140203773386943)) (node (node (lf 99516071190661) (lf 16643981419) (lf 99516071190661) (lf 99516071190661)) (lf 8254890043) (lf 122609976598687) (lf 3391797)) (node (lf 981886983818403986) (lf 1597507) (lf 7584194605) (lf 3490145)) (node (lf 3557072901) (lf 16040730831) (lf 679987) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dea48bc39708b5 0x246e36089198f9e 0x2476075813f0a26 0xb4e169860905b9) (w 0xd5c48fc63f0cf1 0x248e21e845c9243 0x249632b85f70899 0x1a8435287e10eaa)) (q (w 0x15ec29c87890f16 0xd741b08242924f 0x24ae2fb86789253 0x1ec4496c7df0f0d) (w 0x1aac3ad8460925f 0x132c498c1430d7a 0x19b430186689267 0xab407582c68cd3))) (q (q (w 0xcdc17782d68cdb 0x24de27e8472926b 0x1ccc49cc7eb0eb5 0x15142fe82e89277) (w 0x1a9435387970e22 0x1a9623087610ec6 0x1c2249ec3970422 0x250635e893f8fd6)) (q (w 0x3ac156813f05ce 0x251626889209287 0x1de44a3c7df0fb9 0x144c4a5c6571293) (w 0xd5410682e4929b 0x1a4434986ed045e 0xa2404f494f8002 0x254e2cf867692a3)))) (q (q (q (w 0x6024aac60d0d01 0x65c0ce89578612 0x256e49c86bc92b3 0x257633c85f905cd) (w 0x1a8435387ef0e22 0x11724afc75f0ec6 0xab417349618bfe 0x113a4b2c11d12c7)) (q (w 0x4a423a4967887a 0x25ae3f587e892d3 0x196c33c896d8fb6 0x25c631f84dd12df) (w 0x25ce09181270029 0x10f44bac11d08bd 0x13744af845c92ef 0x1ec24bcc43d023a))) (q (q (w 0x174c32b897b928e 0x25fe07282c692fb 0x260630d861d1221 0x260e1ad835f0485) (w 0x1f224c2c52f0a81 0x261e31287e90fd6 0x1d3a4c4c6490ccd 0x1b2a4c5c75b0fd6)) (q (w 0x1d02365c7010f9e 0x18744c4498d8fb2 0x1fac3bb498f8672 0x11424c9c7e91323) (w 0x1ef430049959316 0x13d429247bd8d56 0x26663e78700932f 0x14044cdc3630d09))))) (q (q (q (q (w 0x1e5c3db8760933b 0x268649f86fc933f 0x1d424d1c5fb0a6d 0x269e3bc89a58fbe) (w 0x1dfa4d4c9910eb5 0x186431b49ab8f02 0x26be3e78752935b 0x19924d8c4ef08e9)) (q (w 0xab416449b38c92 0x26de3f587ae936b 0x26e630d86191151 0x1f4a34cc6990d71) (w 0x1ae63bf86250d4e 0xefc37887730e8d 0xce4333477f845e 0xd8c1bd49bb8c3a))) (q (q (w 0x8bc34e86f2937b 0x26fe30384768de7 0x270637f87df0f95 0x27164da89c38c4a) (w 0x14da4e3c3630395 0x187433349c98bfa 0x193412149cb868a 0x25a62808968939b)) (q (w 0x90a35dc69d0d75 0x1f7c37f49cf84a6 0x223c463801493a3 0x274e3038666918f) (w 0x12c44eac58d0cd1 0x1d5c3c0870493af 0x11444edc2c913b3 0x1e2c3db875493bb)))) (q (q (q (w 0x278629b845113bf 0x114a4f1c9a70a31 0x279e16589e58bfe 0x1d5a4f1c9e308a9) (w 0x1f3c3e649e98f02 0x27b64d287ca93d7 0x11e24f7c2590485 0x1fac3c849f189de)) (q (w 0x19e24fac78513e7 0x192c25149f78c8a 0x27ee25483d293f3 0x14a2378c6f1045d) (w 0x26dc3f449fd89ea 0x26de24c85248fd3 0x272a4ffc7e90ced 0x5cc2514a01895e))) (q (q (w 0x27b431041738892 0x271e27a89c68893 0x562501c92b08b9 0x216400a4a0581fa) (w 0x4ac092885990a6 0x25cc42d4a078252 0x25ce5038879115e 0xaea504c33f06f9)) (q (w 0x7c417882190476 0x26664cc87e09417 0x197a506c7cf0fc1 0xab41624a0f8af6) (w 0x9fc13b83729423 0x1bfc3ef86de9427 0x141250bc223142b 0x72c0e18403093a)))))) (q (q (q (q (q (w 0xefc4c687a48a0b 0x1f3c3af47a58b5a 0x1f3c39b4a198fde 0x1a0250ec77b1437) (w 0x1f3c3864a1f8c92 0x19e4172870d8fde 0x288e03487f69443 0x1bb4512c7c70d21)) (q (w 0xd0c1214a278002 0x28943a14a298662 0x195a512c3bf0002 0x252c2874a2b8fb6) (w 0x1a7c3ee865a9297 0x28be4a4865a945b 0x26443844a318a32 0x28ce2fa85349323))) (q (q (w 0x1cd251ac4c908b5 0xeb451bc7510fbe 0x5bc25484a29473 0x28f615682e49477) (w 0xcce19983470485 0x14da1a3c4b113f5 0x264c33c49fb8402 0x1a6e34e869a947f)) (q (w 0x14ca34ec2b901b5 0x1e1c2268a418bf6 0x194a521c69f0ea2 0x18e450586170942) (w 0x72c06a846d08de 0x143a237c0530392 0x251426887f31356 0x291e3c08762948b)))) (q (q (q (w 0x8041114a498e22 0x113c06381649497 0x293e1008926949b 0x1142528c63f0cad) (w 0x192c30b4a538bf6 0x295e077844e94ab 0x19341e985930485 0xccc33486670c96)) (q (w 0xcfc1bc4593868e 0x164c52cc27f04ee 0x296e3a7844c8b27 0x116c52ec75b0d56) (w 0x297e21e83930992 0x298630d82f10c69 0x152c31a82f1103d 0x1f6c31f865a94c7))) (q (q (w 0x1c2419f86ab1066 0xd5c0e882e5102e 0xde40e583151032 0x13441ab8a2094cb) (w 0x107c4f14a678c7e 0x29ae100853894d3 0x145a536c5ed0af2 0x1e14536882f083a)) (q (w 0xb9438486ab0eee 0x72c40c84d106ae 0xa0413f827714ca 0x82c0f882ad0432) (w 0x11a4236854f00a6 0x152c52f88250c66 0x146252fc83514c6 0x17ec4fd49499292))))) (q (q (q (q (w 0x1a843a98789089a 0x297c30d881f0fc2 0x299613b821894c7 0x15e42bd882f0bda) (w 0x14c53181f10cae 0x20cc31f854f0a96 0x297e41a8a5f0c32 0x1a0c531c27f0431)) (q (w 0x7c4537c60314db 0x298c3434a7180a6 0x29c4319846914e7 0x100c23483a694e3) (w 0xe2410c827f0d0e 0x153c52f805303e2 0x86253ac54b0c66 0x29e60298a7783e2))) (q (q (w 0x29bc53a4a7b84fe 0x297c2a7805303e2 0x29b63248a6c94bf 0xde2537c5ff0899) (w 0xc541bc4a7584ee 0x29fe21e845a94fb 0x180c3198469090d 0x152c2858a7b0d06)) (q (w 0x107428c4a7b8a9e 0x7c453d8a729503 0x144a539c54f00a6 0x9642f54a7b945e) (w 0x180c3194a838be2 0x2a16343868308d2 0x2a0e2f58a830b35 0xba2543c6510485)))) (q (q (q (w 0x4444994a899492 0x2a2e3c0873a9267 0x1aa43624a8d8dca 0x1f9c547c1450d8b) (w 0xa342bc85ec9523 0xdec19d89829527 0x17b44524a9586fa 0x20ea54bc5790af6)) (q (w 0x26bc3f04a9981ce 0x2a7632b84551537 0x196c54fc5f7089d 0x1a8435387e10eae) (w 0x2380c7010e0a 0x113a348c6930d22 0x1f842ff86a10ea6 0x1a4e380865b058e))) (q (q (w 0x1c14353875708a9 0xab410082c91543 0xeba552c0eb1547 0x297a553c455146e) (w 0x15ec32b4aa9954a 0x2ab610082c89557 0x10f4227898b1469 0x2ac64f282c8955f)) (q (w 0x29d2559c6ff0ea2 0x28dc1d94a7584fe 0x17c41ee859a956b 0x29844554ab78bda) (w 0x14cc1788a969573 0x113411385fb051a 0x1a9c3a887870dca 0xecc39a873b0d3e))))))) (q (q (q (q (q (q (w 0x71a3c3c20b00d6 0xe4c3c34abb82da 0x2aa452f854f0a96 0x2a5c14682268f0f) (w 0x1a9c3ee86e50cae 0xecc39a873b0d3e 0x186c455806b0c7e 0x82c1c987870c6a)) (q (w 0x297c539854f0a96 0xc5432d46e59552 0x1e1e17888aa8e77 0xb92539c0650285) (w 0x1a84384875314de 0x1d4e3ed87e10d56 0x1eb254bc06b0765 0x24643704aa98de6))) (q (q (w 0x1b9e35486e68dc3 0xb94389c6a90e25 0x2af620e83b49233 0x3ac4da4abf80d6) (w 0xa040b682429583 0x76c0e581c71076 0x1aa43834ac383e2 0x1c1e50982188d53)) (q (w 0x512509ca27045d 0x15e432b4a2781ce 0x2b1e50e8518958b 0x1152380c701058d) (w 0x10741d64a399472 0x1bb6376822e9593 0x113a565c5fd05c9 0x2b3e32b8acd9536)))) (q (q (q (w 0x2b4622785f70cad 0x14ca569c74f0fb6 0x1d0c1df4ad58bea 0x2b5e19482428e87) (w 0x2b661a0832f0485 0x1f7422685f70cb5 0x1ed23eec69f0ea2 0x2b6e3be87b58f6e)) (q (w 0xeb256ec5190bb6 0x107456fc519143a 0x14c0f88a7095c3 0x7c453285f094e3) (w 0x76c2c9885095c7 0x2b8a2c9c90903e2 0x2b8456f890f081e 0x29c448a86190b26))) (q (q (w 0x152c02983930712 0x185a2c9c3a10a9e 0x24b439a4a0b9416 0x2b7e54583ac94e3) (w 0xb22570c92d0dbd 0xd5c4a14ae581d6 0x1edc39c4ae7821e 0x2a62574c6c30e73)) (q (w 0x35c15d4a9981d6 0x2bb6574814495d7 0x2bbe34f875108a9 0x2b0e0ea8ac310a9) (w 0x145c26881cb10a9 0x1cdc350877b1586 0x1a8620e806b157a 0x3ac0358aed1579))))) (q (q (q (q (w 0x72c19f88369587 0x2b0c0ed81d514ea 0x8f4140827f0d42 0x11b417882190462) (w 0xe4c319863508d2 0x164c2a5805303e2 0x1a8630c8a5f0dca 0x18d2561c10f05d5)) (q (w 0x7fc4a74aed8c32 0x2bce0e5886495e3 0x7545794af595ce 0x2bce17888a515ea) (w 0xd1c54c806b154d 0xe241788aeb0946 0x86411e823b0726 0x185c325805303e2))) (q (q (w 0x103c2c683d30c96 0x11b45798ae30bda 0xe842a7838908d2 0x9fc140823d0c32) (w 0x14c0f8821904ee 0x1b942c986a115da 0xd1e2a5854d14be 0x50a350c5f90cf1)) (q (w 0xd1c3194ae39282 0x18ca1a3c6190a96 0x152c30c834708ce 0x119e4d286be868f) (w 0x1a2e346868b0001 0x8641188277156d 0x153c2a5805303e2 0x2b0a346c90d120a)))) (q (q (q (w 0x11bc4348af386ae 0x9fc39986ab0e12 0x1ac55e823b0502 0xe4c31c84690432) (w 0x152c029820b03e2 0x24142c9866f0a9a 0x934578446f8d1a 0x2b041a7810b0226)) (q (w 0x1bfc17282e90cda 0x1cd4355869f0e12 0x1ac55e82ad0e66 0xe4c23782f11152) (w 0x232444889030416 0x28e2237c5930d1a 0xe4c23789b901d6 0x26e2237c68d083a))) (q (q (w 0xd1c237454d8402 0x1c1a1a3ca5f0dca 0x7c40ed884f066e 0x164e19b884e88df) (w 0x4fc06e80e705ae 0xba415582f108de 0x1aac35386bd0e22 0x45422f875b0ec6)) (q (w 0x10f4029820b0726 0x11be1a388dd14be 0x2b0422f89390df9 0x1b8a31cc43d022a) (w 0x1b8e361868d8f6e 0x237410083930c71 0x297c23788a9068e 0x18e6544845e88df)))))) (q (q (q (q (q (w 0x26e437fc115055a 0xe4c46e843d08de 0x11be1a38a5f0416 0x4fa383c577150d) (w 0x201251cc44f08ce 0x299c42d4a8780ca 0x2bd6089814295e3 0x24ca237c6e508dd)) (q (w 0x80455946e583aa 0x1f3c360493381d6 0x2ace32486828d83 0x28d2532c1f114c9) (w 0x2acc3c34af7887a 0x1a9c38882eb0696 0x45437f845f0ec6 0x29b446f46a7887a))) (q (q (w 0x18d410581f10d4e 0x2a6422746a78c32 0x1d6c355874f14b2 0x72a37fc43d15ee) (w 0x4fc2898107097e 0x1a7c42d86bf0ef2 0x3ac0ed893315ce 0x1a7c52c88408d3f)) (q (w 0xa0413f86ff1136 0x18d40f882f10432 0xd1c23786a70c32 0x153c2a580530726) (w 0xab4174434794be 0x1a7e2ff82e888df 0xba2353c2010449 0x11d2355c6ab0e12)))) (q (q (q (w 0x2f237fc107097e 0x2ba40a147878102 0x2a5c54686a69267 0x2a3c3c14a5980d6) (w 0x29b617a863494bf 0x26e4574c3470a96 0x2ee03780ba95f3 0x1b7257dc0ef155d)) (q (w 0x2bfe3848afd8fd6 0x21a24bcc35712f1 0x14144344b01823a 0x1a0c31c8107023a) (w 0x82c10c828104fe 0xab4029839303e2 0x180c285854f11ba 0x186446e843d15f2))) (q (q (w 0xbd431d428195d2 0x152c14084810a0b 0x3bc3804281868e 0x3440e24ae9863e) (w 0x2c0e38982ec95f3 0x2aa2582ca4f121d 0x9d430085ad03da 0x172c18c82bf07e6)) (q (w 0x19d448f856904a2 0x1f0c32b865b0a1e 0x1e043ed87770fde 0x1d7c3b187eb0f9e) (w 0x10f457b8aaf0eb6 0xc3c30b42bf8c7e 0x132415f475f8622 0x1d8e1568a66857f))))) (q (q (q (q (w 0x374083805702a1 0x259c2308abd1553 0x1f3c3a8875b0e6e 0x1ddc3bd87df0fd6) (w 0x1d4620e850f0ef2 0x1dbe1df898d0edd 0x292422f498d89c6 0x1f945554a4985da)) (q (w 0x2af619a8ad6955f 0x229256bc92711b1 0x1d4626482bf0ea2 0x1d4444d820115ad) (w 0x1d4624083930a76 0x1d463a88b051155 0x2b5e33a87e90ba9 0x2a143438403074d))) (q (q (w 0x1d42582c389150b 0x17c417a86350c36 0xe2424083a707f6 0x14c13f8b050a0a) (w 0x153c1a38a7904ee 0x1412140c2810a96 0x141647683478906 0x7c42828a631609)) (q (w 0x9fc542450580a6 0x14c1c481f10432 0x29623a8c54f0a96 0x82c41a8ab90726) (w 0x153c14085050ea2 0x1fac3c245058a96 0x14d22a7c7090a97 0x1d4616487098bfa)))) (q (q (q (w 0x2922515c57b1455 0x17b2524c357023a 0x89a52cc5f107ba 0x27fc2ea4a6380d6) (w 0x2a16239889a93ff 0xdec1bb829b1579 0x2c1607389669573 0xddc1be82a11251)) (q (w 0x18da584c337160f 0x94c16a4b0b88fa 0x2c3612c86650c1e 0x1dfa587c59f0ce9) (w 0x17620b0c15f02c2 0x119c09e47e98fd2 0x2c4e3e787ee9623 0x67258ac55b0c69))) (q (q (w 0x9541544b178102 0x2c661bd837704fa 0x114251bca37076d 0x2c460e680e71622) (w 0x1e2258dc61b1615 0x13ac2394b1d941a 0x11142728472963f 0xdf412982d29643)) (q (w 0x2c9627686849647 0x2af2593cafd0eb5 0x113a594c339120a 0xcec1214b2b8e9e) (w 0x13d43424b2d8656 0x4f6362813c965f 0x18fc566cacd0cb5 0x81c16a4b3181ce)))))))) (q (q (q (q (q (q (q (w 0xb4a599c235056e 0x29c41d94b3583ee 0x16a42d5877e966f 0x2cee2fd85449673) (w 0x175459ec7cf0f65 0x134c3bf4b3f8f2a 0xf5c2c1834f06aa 0x175433b867507e2)) (q (w 0x1f3c3d787ef0bb2 0x151c3c887950fd6 0x1ebe2cf863f0422 0x55a59fcb3f0a85) (w 0x15ec59f4b41808e 0x24825a1c52f0b3e 0xa741bd4b4589ba 0x3bc18f89e6968f))) (q (q (w 0x1e263e7878893cf 0x7f432e8b1d0a69 0x277c2994b498b12 0x2d362bc86649697) (w 0x116a589cb130f29 0xa8c4c14b4f8ec2 0x1e5a5a8c37706fa 0x109c29447978f6e)) (q (w 0x2d56277852896a7 0x2d225abc2110a89 0x13ac2944b498642 0x12b42954b59884e) (w 0x2d76253852496b7 0x2bf43c84b5f89ca 0x23c0488a128f23 0x6bc0d8815f02ba)))) (q (q (q (w 0x15ec32c408f839e 0x5761c985588123 0x21a20afc34b123d 0x2bf646e891509ba) (w 0x2d8629c8b1d0cb9 0x279e3aa870313cd 0x1e2a5b1c9d908a5 0x8c0aa4b658f6e)) (q (w 0x156c31d4b6782ae 0x1cde59e873696d3 0x260c13bc27706f5 0x260a5b5c335157a) (w 0x2db61bb837d0542 0x260c14d80970515 0x2db419a8abd16d6 0x199c30782d68517))) (q (q (w 0x183c5a6853896d7 0x2d3616e82d703ee 0x16645b7c25906f9 0x2dc6332866707ca) (w 0x1e042fe87050595 0x11343c5875713f6 0x8044f380ef0f6e 0x1e2e50687cc8eaf)) (q (w 0x18fc506c6210cb6 0x2dd649c87c896e7 0x2dde1cb862108c2 0x10f43108b7508b9) (w 0xc4e0b6831296f3 0x247a50cca191245 0x941694b7b930e 0x5b40cc40238046))))) (q (q (q (q (w 0x18844f6844e96fb 0x9fc027821893db 0x14dc2a5875a8433 0x152e297839708be) (w 0x273a3adc0dd05a5 0x28645a249cf84f2 0x113a50cc11d09ba 0x1242aa4b4581ba)) (q (w 0xb7415b89ce96ff 0x176a16ec37d05ae 0x195a4bdc65712f6 0x248a5c0c44d1536) (w 0x1a0a4c5c9671316 0x2e162ac8b838c16 0x14aa5c3c421076d 0xd5c4b84b8987ba))) (q (q (w 0x1a6e34d800092e3 0x62c0c7807702c1 0xa1c2f74077839e 0x25ea0b0c29d06f6) (w 0x1a41db418b8c7e 0x2e3604b81ca9717 0x2e3e21e8a5d08b9 0x150a5c8c5790bdd)) (q (w 0x10f44f64b938a5e 0x1f3659e87cc972b 0x4ca59ec4ed08e9 0x2cd25cbc0050006) (w 0x147c3404b35862a 0xe5c29785448a3f 0x15e431e86649733 0x15e431e866a9737)))) (q (q (q (w 0x1fdc14b882e973b 0x2e863838682973f 0x2e8e40982971219 0xdea598c43d1661) (w 0x1f3c3ca4ba59306 0x2e9e21087f68f2b 0x90a5d4c27d0e0d 0xd225d5c33d065a)) (q (w 0x15621a4c2310476 0x1cac3694bad8b3a 0x1a142dc87068da7 0xd2c3424baf8d0e) (w 0x2ec62fc863d05ce 0x2ece19a82a306f9 0x1c1c12183650d09 0x183c2b88664976b))) (q (q (w 0xce41bb82d705ba 0xa412d820685bb 0x25462058950976f 0x2eda10cc1f10431) (w 0x7cc15d4bb783de 0x194e2bb86528577 0xea22e2c5730b89 0xe241d343a98712)) (q (w 0x112e1c5844a874f 0xe421c7c387071d 0x15cc2e34387870e 0x16562b885948723) (w 0x165a2ccc5710b31 0x15c42cd45978ae2 0x81e0f782068b37 0x2baa104c1ef0411)))))) (q (q (q (q (q (w 0x7bc4e745c7861e 0x24d607e8934939f 0xe7a2c5c5690b15 0x15ac2d7439f8702) (w 0x16b62b585ac8b5f 0x2c32502c2ef1409 0x8fc5994aeb8686 0x2c362b58b38847f)) (q (w 0x253a599c61d1699 0x1a5c000494f83ce 0x1a3e34780008d2f 0x7a000c6950001) (w 0x1ba4117401f8d46 0x1a8e375822e8d2b 0xc12117c6ef045d 0x1c5c18246e98e2a))) (q (q (w 0xc1638c83048dd7 0xefa377c73f077d 0x1d141df47158e82 0x1c663a383be8e2f) (w 0x12421dfc749077d 0x1da4248473f8ece 0x1d163b684908e83 0x1802248c76b0921)) (q (w 0x1f0430047478f7e 0x1d9e3e286008e93 0x1b3a300c7c30c01 0x1fac37446cf8fd6) (w 0x1cfe3f5873e8dd3 0x1d02375c7df0dd5 0x1f7c3a347418fbe 0x7e3db801e8e8f)))) (q (q (q (w 0x1b423a4c7cf0e91 0x1e043a246d18f02 0x1b3639586cc8e8b 0xc12357c72b0d5d) (w 0x1f5c34a43058e56 0x1bbe3eb86ee8d2b 0x1a3a395c7d90f3d 0x1f64351468f8fb2)) (q (w 0x1c563ec87148d47 0x1cba359c7c70d65 0x1ea4000472f8f8e 0x8be3d4822e8003) (w 0x1ab238bc7a90e2d 0x1dcc36c46ad8ee6 0x1a5e3b986968db3 0x1c8a38cc7730e31))) (q (q (w 0x1ca436d47238e52 0x1bee39486fa8db7 0x52394c8bf0029 0xe2c00a43c98792) (w 0x1da645e80148717 0x521bfc37f0029 0xe3400a43898712 0xf0e1e18014871b)) (q (w 0x521e7c3cf0029 0x233c00a476b9196 0x1dce46180148edb 0x523c0c8af0029) (w 0x208c00a479f916e 0x1ede45980148f53 0x523dfc8990029 0x20fc00a47c19006))))) (q (q (q (q (w 0x4e00983d2802b 0xf4a3e1c87507a5 0x3c1e940098012 0xf4e44387c2801f) (w 0x171a394c8870e51 0x22143b445c783e6 0xdfe439837e8ed3 0x1daa1c6c1f50719)) (q (w 0x22543b6476b9126 0x1dce44587728edb 0x1e7a3c0c8790f01 0x20743d4479f9102) (w 0x1ede43e87b68f53 0x1f023dfc86f0f7d 0x20e400a47c18ffa 0x1f0e30e8aea802b))) (q (q (w 0x1d423abc31f0ead 0x272416247518402 0xabc50947c58402 0x24b43e242b18562) (w 0x4c46347c593a2 0x1f1e4808009001e 0x8a23e7c92d0a69 0xb123ebc54d00d2)) (q (w 0x1f8435487890e12 0x8042bd86590fce 0x1f7e38982e68fb3 0x13c400747eb8fea) (w 0x98433347fd89ce 0x270416348038b32 0x20fe15688238c46 0x21d6452859f113d)))) (q (q (q (w 0x148a401c8030cc5 0x248a44cc4f1084e 0x1f342ed48af92be 0x2ea2459c4210c42) (w 0xddc342868704aa 0x22de280836306f6 0x17d43818b650a69 0x15ec10087d9058a)) (q (w 0x22fe1b0837a917b 0x1f663ec85f91179 0x30245ec59d0ced 0xaac17348c384c6) (w 0x233e1c98abe9197 0x270613c82850171 0xadc4e4c02d05a9 0x9e41218abf847e))) (q (q (w 0xb741be83770f86 0x2ce65db819c95d7 0x251c29a85f50cad 0x10fc5124b4d925a) (w 0x39c22a4ba98882 0x2eee20e83b69773 0x39c4f14bbd80d6 0x2efe233845493c7)) (q (w 0x2f0e0738bc1828a 0x14da563cac7076d 0x3742fd82d303ee 0x16625e2c455089a) (w 0x24b45e24bc784ba 0x1645d44bc9934a 0x2f1e1f28bc69797 0x143c10c84bf08f5))))))) (q (q (q (q (q (q (w 0x1994305860d0ab2 0x176c2ec85790b3a 0x199c12c89cc979b 0x17e438049cd8cd2) (w 0x192434247018d26 0xce430e8aea979f 0xb412e820697a3 0x199c30782d505ae)) (q (w 0x2afc16b402d8cd2 0xa6c1214abf856e 0x42c3484bd38542 0x167c108854297ab) (w 0x7f43784bd78a5e 0xd54171834f0446 0x27de26189f697b3 0x2f6e20a841b077d))) (q (q (w 0x176c266857d077d 0x2f644fb8bdb0a2e 0x164085869b0d2e 0x2f660a2813f00be) (w 0x14345ed86450e7d 0x14c4338874697bb 0x3245ee85db0bb2 0x1bcc3788697018e)) (q (w 0xb6c15582e7069e 0x7f4101820f041a 0x4dc114822703ee 0x502063c0dd0276) (w 0x143a064c22705c6 0x32c0b346718ce6 0x2f7632286748197 0x2f7e28685cf17b6)))) (q (q (q (w 0x19cc38c857d0ba5 0x2f7c28784cd0986 0x2f7e1a786f30de2 0xbac2fe821b0a6d) (w 0xa4409b8bdf05ce 0x183423b4bdf852a 0x50410f82ea97c3 0x2f6c2618bdc97c7)) (q (w 0x191c3794bdd8b9e 0x27dc2e78bdb0cee 0x2f961088b928b9f 0xc4a5f3c4c50a25) (w 0x2f4c3268be9856e 0xb8c1134beb86f2 0x12fc3404bed8286 0x43c4ae4bef8b3a))) (q (q (w 0x15942a94bf186ae 0x82c10d85350a5a 0x2fd61598a1297e7 0x17242ce85cd17e5) (w 0x174c5cd86768b9b 0x176433985169737 0x106c5d4844e97e7 0x19c42ec4bf7882a)) (q (w 0x32402f805917ee 0x1d12063c9a5018e 0x2f6c21f8645149a 0x19c611786f30d92) (w 0x17c02c813b17ed 0x15a42b585d4949b 0x7a40f3822297ef 0x2fee1c1844c97f3))))) (q (q (q (q (w 0x80c10780df1425 0x8a411380c903fa 0x13e42228a3a97fb 0x4b406d4a3b8c96) (w 0x3e40b582b9088e 0x130c322874497ff 0x1a44363874302ca 0x3a406f80591752)) (q (w 0xd545ec8bfd01ce 0x25ac362834f06ae 0x1f543738bf90f92 0x2fcc20d841517ee) (w 0x1f4c4d587d10f6a 0x1b9c3628bec97b3 0x3006073844e97db 0x2fce3c187bb17e5))) (q (q (w 0x10745f9806b17d9 0x113c02f8bca97db 0x1d125e5c0e7028a 0x2ff45ed83010606) (w 0x83c1068ba90d36 0x32411380e901be 0x143420a841b149a 0xc0609b82e68193)) (q (w 0x24ac2fc8745889e 0xb6a5f9c50d0cf2 0x232e06e81371196 0x300e101857d1449) (w 0x83c46581410216 0x1874114822703ee 0x27941734c0597f2 0x301409c813b13cb)))) (q (q (q (w 0x2fcc2ed85d90b4a 0x1ed45fd89f717ee 0x1b1437389a512d6 0x1f2c3e487d10e26) (w 0x113a602c6290faa 0xc140b38c07887e 0x1bc436483270c8e 0xb8434b80010e42)) (q (w 0x83446581410216 0x7dc0fe8203041e 0x195415e8229044e 0x1c4c0ea81db0c3a) (w 0x169460143058d8a 0x27dc2ed85d90216 0x232c4b587b50282 0x7dc107874f0eaa))) (q (q (w 0x1ac1148227060a 0x223430e87130d8a 0x1132601c8c511fe 0x80c1078c099752) (w 0x1a6a605c229044e 0x50c07480df0226 0x37c09f4c0d828a 0x16434d4c0f8216)) (q (w 0x303c6068c1180be 0x303e5ed8518981b 0x2fdc5fd8c13981a 0x26ac3da8bf913ee) (w 0x1b1437389a512d6 0x1f2c3e487d30fa2 0x144a60ac6290faa 0x305e26189f71326)))))) (q (q (q (q (q (w 0x17642be85a5077d 0x2f6c3be87b50bb6 0xb9a60ccc0d1826 0x1bcc34d82b30216) (w 0x80c0fe820f041a 0xb9a60dc229044e 0x307e0858c1d856a 0x304660f8c111835)) (q (w 0x24fc3bd8c0f0d1a 0x306435e86c30d82 0x7f43384c17982e 0x19ec11486470b4e) (w 0x76c2868a4d0cf2 0x1a343e8467183aa 0x2fe460dc6291833 0x1f343144c21911a))) (q (q (w 0x1baa3e6c8ff17ee 0x17fc2fb832702ce 0x1c8437886c9077a 0x1a5c00085af08a2) (w 0x844107820d1196 0x8a411381f70406 0x269430e8655057a 0x59e60887ad183e)) (q (w 0x1f243e580c717b1 0x1f5437386c50e26 0x1f443da87d31356 0xc9e6028c14818f) (w 0x269430e8bfb018d 0x144a063c6290f96 0x31c19343bd8986 0x2f3a063c7cd1842)))) (q (q (q (w 0x2fac40a43278a02 0x2254484885110d6 0x176c2bc89b30dd7 0x7540ef8bfb0192) (w 0x3261a5861d03b6 0x12fc2628bcf0dd5 0x106c5ed8bcb0a26 0x26ca20acc0d082a)) (q (w 0xe1446685330af2 0x146421184148dd7 0x1b9c362834b0192 0x232c22a40c99356) (w 0x1056526822903ee 0xfe4271813b180d 0x15fc287877502ce 0x10542ed85d91822))) (q (q (w 0x1bac4d281db03aa 0x11320b3c61d125a 0x30345ed8415887e 0x1b1438981670a32) (w 0x26ac4d287d50dce 0x1bac3e887b50fa6 0x187431487cb125a 0x37c084813e82cf)) (q (w 0x1f5406481668213 0x1f443da87d3134a 0x18a43e5892d0dd6 0x30843e680c70c3a) (w 0x1b9c0358304818f 0x32646288ff111a 0x59e5f98aff0ce1 0x167c47a88cf1799))))) (q (q (q (q (w 0x1e0c39e834b1736 0x1c42182c7f50f76 0x1fd41828bf302ce 0x23fc446861d0192) (w 0x219c5f5834b118a 0x20440ed884d03aa 0x326447890103be 0x300c60889f717b5)) (q (w 0x1d3c38986e712d6 0x2fac1a580c90eb2 0x77c42688671022 0x223444781db03aa) (w 0x326462890111fe 0x59e33283e50b31 0x32460b80c917d9 0x32646288ff111a))) (q (q (w 0x26944b5892b089d 0x144c182c7790eee 0xde41b1886689c7 0x13dc3e3467183aa) (w 0x2acc5e784090dd7 0x12a40c081948f9b 0x39c16d884d0572 0x2792465c61d01ba)) (q (w 0x1afc35e89a5127e 0x232c467c10f027e 0xd2c1b188cb90ce 0x98c12c86710f9a) (w 0xf942cc823504ba 0x244c32489b30cce 0x172406388db0192 0xef460740c78c3a)))) (q (q (q (w 0x14041b18bce8193 0x2e6e0878142949b 0x2f361ab84d10cf5 0x2f6638986e71821) (w 0x1f345f5c3e50ccd 0x1f1a3e6c6491366 0x31a5f6c4ff09f2 0x2e7433a40c78672)) (q (w 0x2fce2fc82e4973b 0x1c4c5efcbdf08a9 0x26ac4b5892d0faa 0x2fec3e887b50fa6) (w 0x18a43e487cb134a 0xba409c822497ef 0x1c4c0f481eb03ce 0x1f545fb81398dce))) (q (q (w 0x143433a4bf78c52 0x15a42b7856b0ba6 0x301603583b69807 0x1f443da8c0317ed) (w 0x2fde31487c912d6 0xb9c074820f17e9 0x2f8e60f8be305d6 0x2424004800f0ed9)) (q (w 0x300e09b845497eb 0x2f8c603c34b06f1 0xa54148828d1806 0x26945fd86c50e26) (w 0x18a43ea81390f96 0x305e1b18378982b 0x2fdc60a890710c2 0xce406381d5051a))))))))) (q (q (q (q (q (q (q (q (w 0xd461a8867890c3 0x80c02f80e9003d 0x1640868142803f 0x30564d5851897ef) (w 0x14ca610c6290fa6 0x26ac5404c238ada 0x309e31487d3184b 0x44c5ea486190c2)) (q (w 0x30a6035814297ab 0x2f742e7834f0de5 0x2f7608782e68b9f 0x1ecc5ef86711225) (w 0x2694496896b0efa 0x1ccc39c8a1b0e26 0x1074602873d0e6a 0x231447f888d051a))) (q (q (w 0x173447a46718672 0x25ac1728bd70cee 0xd3c496893f13e6 0x1afc35e86470566) (w 0xef40648c130de6 0x23fc44682950522 0x173c60240c9918a 0x1ddc3bd896b1436)) (q (w 0x223414a82910192 0x32633888c511fe 0xd74131825d1195 0xf942cc834b06c6) (w 0x244c4c489b30f9a 0x18742e486710192 0x1b4c0d740c98672 0x1c4c4b5895c877b)))) (q (q (q (w 0x236a2e6c7830eee 0x31e06388610192 0x2324064c57b0a65 0x18fc04845cf870a) (w 0x1ece38d83228ce3 0xbfe17f88618d2a 0x240a465c57b1699 0x2f7e2b4856f0cae)) (q (w 0x83c07480df0d21 0x190c174844f0dda 0x2182609c5f90bee 0x2f8c609865b05f6) (w 0x1f4c5458bbc90c3 0x8bc3934be38c52 0xbfa393c2fb06b2 0xbfe32f86570ade))) (q (q (w 0x11e2609c56f0cad 0x190c32d4c2b89fe 0x2ef218dc31b185b 0x76c17f87e11436) (w 0xa442bd888d057a 0x31c5f18911052a 0xbfc1108a26977b 0x1de436289471196)) (q (w 0xaf45de8a810f06 0x2f8c488857b111a 0x289e14a8291018e 0x4ec17f820d044d) (w 0x2694465844f03fa 0x17543dd87b10dce 0xd8c28086890b3a 0x18f42fb863f1226))))) (q (q (q (q (w 0x76c2bd888d0cae 0x2fa2465c1d510ce 0x10742ed4bbd86ba 0xaf446587e30f6a) (w 0x107456e48cb8af6 0x24442bd88db1196 0x4b409788c69197 0x31c5f188ca97d3)) (q (w 0x9bc33b40c7944e 0x18f445e48cb84d6 0x17e42fb8744917b 0x1f2c4d287d50e26) (w 0x289e2c789b28e8b 0x3012617c10d1449 0x30c631487d31516 0xa642c5872b0ded))) (q (q (w 0xbaa395c24b07ae 0x1cac13582691806 0x1f2c4d287d50e26 0x18a43e58c311486) (w 0x1e742c5472b83be 0x92c1eb879d8dde 0x2fec20a8c338ad2 0x290c28c851307e2)) (q (w 0x1f2c4d280c70e56 0x1cae31487d31356 0x232a3cec5690f39 0x2fce135826917e6) (w 0x30d614c86950de9 0x22f633288bd0bdd 0x162a3a5c6ef0e95 0xe0454b4c378496)))) (q (q (q (w 0x30ee2b685349873 0x263261ec5fd0a89 0x1bec1df4c2f985e 0x15a42c38c3f8532) (w 0x133432b88cb0492 0x310631f8b730986 0x310e135826905d5 0x2fec1258c0310c2)) (q (w 0x1d1413582fe90c3 0x251c32f86570492 0x15a443047458f96 0x1c4c15e81390e8a) (w 0x251c4d287d50d8a 0x4e60ed86290f96 0xe1461a82fd0e8d 0x9241c188711172))) (q (q (w 0x18fc5b98c411196 0x80c1124745928e 0x22e613582e490e3 0x1d12601c5691825) (w 0x7a40f3822500ca 0x1b145fd83bf181a 0x25ac4d287d50dce 0x14641f88c030f92)) (q (w 0x161c26187d31356 0x1f2c4a3863f0cae 0x79c11247458c52 0x31c3a24c1383d2) (w 0x1624124865e8e8b 0x311620a898c9883 0x14641f889471806 0x26945fd87d31356)))))) (q (q (q (q (q (w 0x290a623c6290f96 0x1f2c6238c498b0e 0xc8c3ee4c478c52 0x1bd438d8299045a) (w 0x2f2c6238be70dde 0x310460187d50d8a 0x26ac28c83f1128e 0x31244d28bfb0fa6)) (q (w 0x304a116c6290f96 0x1b9c11686ef80d6 0x30ba116c6290faa 0x304c00f80df082a) (w 0x19405281450286 0x1f445fd8c49045a 0x26943ea86e70d8a 0xfc43e589471806))) (q (q (w 0x18a43e989ab0a32 0x2962d885ee803f 0xaf409c8745003d 0x144a00fc72b018e) (w 0x26ac395801f0272 0x151200fc6290fa6 0x9a45c94139807e 0x16c447b422d84de)) (q (w 0x17c07481448deb 0x1d165b287d08e57 0x4e22c9c3390b25 0x1b143ea4139807a) (w 0x30be31381431797 0x311e48a850110d1 0x14ca625c34b05c9 0x80c29c4c4d8a5e)))) (q (q (q (w 0x187419c89b2989f 0x44c085868e98a3 0xb6c307866698a7 0x19d262ac61d0672) (w 0xba262bc56f0ad6 0xa6415986f718a6 0x9b40d84c53986a 0x2f2c314426d84d6)) (q (w 0x316e2d8868698b3 0x30ea62ec06b0769 0x92432c4c3b8ad2 0x2b5432c4c5f8b12) (w 0x3186035814495ab 0x317a631c41f076d 0x16457a4a339466 0x317e00e822495eb))) (q (q (w 0x8a2066c0cd089d 0xba2632c20300be 0x1b8c1144c67843a 0x2a2c3e94c69828a) (w 0xce44498b2898d7 0x31b625f8b7a9653 0x3152637cc1b0451 0xf5c5214b399672)) (q (w 0x21a4623899a98e3 0x1045124c73922a 0x10fc2208c710822 0x89c2268c050766) (w 0x1f4c37389a51516 0x289603587d50f96 0xb9a63ac4cd0cf1 0xa9c4874c7785f6))))) (q (q (q (q (w 0x15a45124c79902a 0x1f2c4d28a4317f6 0x31bc0f382030c4e 0x308a00fc01f00d6) (w 0x191c33b4a258ad2 0x31ee08782e89847 0xd0e30e8343144d 0x10ac0e281930179)) (q (w 0x4bc04a800f09fe 0x26421580bc8327 0x16cc1d0840c98fb 0x103627f80990856) (w 0xde263fc3d71249 0x32061b18baf0546 0x992641c7ad0b59 0x1e02642c0810b1e))) (q (q (w 0x235c0098009001e 0x32261a78322990f 0x145c50eca1d076d 0x323624584749917) (w 0x1a42647c1010329 0x21c617186ed10e2 0x2ad61c98ab50899 0x122c23a84790876)) (q (w 0x324e0358ac69923 0x325625884a90f8d 0x24ce1db810f1265 0x146420f8417187d) (w 0x24fc3bd8c411886 0x1afc35e86c1128e 0x43c26284cf0286 0x1e642078c14987f)))) (q (q (q (w 0x15842c88be50be6 0x16c432787c711ea 0x1a145d7859d0b6e 0x30fc43383630d0e) (w 0x1ac46288ff111e 0x244c14684bf1216 0x30fe4948bae982b 0x103c2bc80a511e9)) (q (w 0x89c28c86570422 0x24fc346877b1762 0x1af436186c1128e 0x89a052c1430d7e) (w 0x23d41088be50f22 0x2923c8c59d0b62 0x1a1c1b18867021e 0xa8c0358c150f22))) (q (q (w 0x240448984bf187e 0x31c00f890b111e 0x2941a18910814b 0x240444784bf187e) (w 0x31c00f890b1226 0x1b0c39c83b6814b 0x92c1238a329763 0x28ce4a3892d0497)) (q (w 0x1bdc0d781630e29 0x28cc61a8299069a 0x144420f8411082e 0x1b04367877b04da) (w 0x43c0a186bf0d7a 0x30fc19a837882c7 0x58c433850106c6 0x23fc446888f051a))))))) (q (q (q (q (q (q (w 0x242c03588c51202 0xa744948ba082c7 0xe842ac426d8546 0x1644305864f0f8e) (w 0x24044478c3f0d02 0x2e861c983b28def 0x1f1c2c88929170a 0x17bc37b84f709fa)) (q (w 0x82c108840f11ea 0x1ce43bd82270a22 0x9b436186c10d1a 0x1b0644789010f22) (w 0x219c28083630d0d 0x1e443608143021e 0x58e485806b02c6 0xce41a189290f99))) (q (q (w 0x2940b189111302 0x236c480888f1226 0x296063801f1216 0x28cc4b58bf30531) (w 0x1cf439a87330e26 0x24fc621829882c7 0x50c35f86bd1466 0x14dc57082248d83)) (q (w 0xe7c37bc52f0422 0x44c34882030766 0x1bec0b186c10216 0x105c3a183bf0e5e) (w 0x58e0358c93083e 0x16241a783550de5 0x24fc34686571822 0x1afc35e86c3128e)))) (q (q (q (w 0x105c1df8c0d0c7e 0x133426181631926 0x31c46288ff111a 0x21c20b1c0a5003e) (w 0x42c2c48275069e 0x50c32b8675123e 0x1b9c4a3896b15ea 0x1e0c3bc87770d8a)) (q (w 0x223431f81630a26 0x7c03588c511fe 0x122c2394163814a 0x17bc30685610a92) (w 0x260c2c786650be6 0xa34649840f06f2 0x2404447850b026a 0x244419c898111b6))) (q (q (w 0x12fc063890b02c6 0x7c05284d110ce 0x163c3fa88bc8d83 0xde41a5898317b2) (w 0x105c40883bf054e 0x1b04649840f083e 0x133426184d110ce 0x240447f888d111e)) (q (w 0xce44c080a5118a 0x7c48581631222 0x25ac33c46c1818e 0x1f3610882248f23) (w 0x1dec438ca1b1809 0x1eac2d648bd8a22 0x17e4049867d0d5a 0xb9c01d8211041a))))) (q (q (q (q (w 0x24fc4b581b115e6 0x43c0a186bd0d9e 0x2f0c426403b86ae 0x16cc3e384b10127) (w 0x17cc2f7864b0ac2 0x260c2c786650cd2 0xa9c01d886706f2 0x103c20f84111022)) (q (w 0x260419c86c1117a 0x1ac05281631222 0x7c4858901111e 0x2b8c175403b818e) (w 0xbac3398be4814b 0x6c6153837882c7 0x2bca356cbc90ef1 0x90a360c1431282))) (q (q (w 0x19342aa85510506 0x19a4333858f0c16 0x1b0608786c08d9f 0x251245ec00b0141) (w 0x302a4a0caf30e1a 0x26946248a4310c2 0xf6c05e4861928e 0x67424c81b30966)) (q (w 0x2fa4080807b032a 0xcdc28586551922 0x28ec4eb87c69467 0xcdc2068a331222) (w 0x32144c14ae3854e 0x7dc519891106f2 0x223c57188f50dee 0x28ce15383371202)))) (q (q (q (w 0x2540dd8c8f00e5 0x20c21880bd0182 0x4d40358a3317da 0x219c40882a7066e) (w 0x76c0ea81df109a 0x7c46d890b0076 0x134448a401f818e 0x15e4521403b90d2)) (q (w 0x28a42c78664818f 0x1440984a338486 0x1cac3484ae388e6 0x29ea5eccbf70212) (w 0x182c2a94bf78c7e 0x302e2ad85b10d02 0xa04340860b0aa1 0x302e2ad8c0b0b62))) (q (q (w 0x2eba606c7130f35 0x130c3a14c1186ce 0x2b8429b4c15899a 0x79c0f68c13190b) (w 0x24240098bf4991f 0x1d3c0b2873e97eb 0x113436483bf182a 0x2ea4000869b0d22)) (q (w 0x1624629822682cb 0x1b0c521893f0d1a 0x59457a86bf0d7a 0x104420b80df01d2) (w 0x18fc5638bc1083e 0xd541a786c11786 0x2334280885682cb 0x1b8e37181428e7f)))))) (q (q (q (q (q (w 0x16bc2ea4ac7844e 0x32462bd85da98a7 0xa2c55c82871579 0xa74121428b96da) (w 0x107c6454c978546 0x15dc34089089933 0x7cc0f782d49937 0x7dc3ad8bc0993b)) (q (w 0x327e42f875b8dee 0x43c0a18bc90d7d 0x325c1be4c9f993e 0x186c1788c9d1943) (w 0x326e2b98c9a9947 0xbc430d8abf1945 0x30fc4284ca39936 0x328c19b83351072))) (q (q (w 0x328e64d806b1786 0x1ac650875b11e1 0x1d4a3adcabf193a 0x18fc108865b02ca) (w 0x164c4228847107a 0xc540358bc3191e 0x2a4432d4165866e 0x5960b2875a8ea7)) (q (w 0x18d42ad85c91946 0x1d6e00f861b05e2 0x327a548c3431251 0x327465089090a02) (w 0x183c16c4c9f957e 0x1a0c0fb80dd1943 0x24a437b85b91782 0x211442488390486)))) (q (q (q (w 0xcdc194833510a2 0x156c0358bc3193e 0x7c30d82f10c6a 0x18d42ad81650eb6) (w 0x7c178861b0b92 0x1d6e396839e82cb 0x41c64fc39308f5 0x50c1d986151947)) (q (w 0x37435f873505ae 0x32960358bc11792 0x514653c91b0a2d 0x212c20e8c929953) (w 0x324e19b806b1786 0x3292655cbc31095 0x7c178861b1926 0x1ab42894c9382ca))) (q (q (w 0x322a356ccab066e 0x12fc03586ad083a 0x7c17881651926 0x1b14373886082cb) (w 0xedc39e87350e26 0x1ac0ed850d099a 0x218650e850e8d5b 0x7f42c4824916c1)) (q (w 0xd3c1aa8bfd186a 0x1afc36f87ed0cf2 0xc543ee4a1d8c7e 0x32245104b619792) (w 0x2ea41df820f0e46 0x162407485ff087e 0x290c2088455089a 0x15ec5214a218fba))))) (q (q (q (q (w 0x322619b82d297fb 0x322e5e487351809 0x143447d8a1d1219 0x1cd46028c39083a) (w 0x1ac0ef8bc9191e 0x26946248a209927 0x18fc3568a1d10c2 0x1ab603581df03b6)) (q (w 0x1fea50ec92d0a65 0x214c43588371612 0x22dc63c4a2190c6 0x30fa584cc9d06fa) (w 0x214442488390a02 0x17245108b09066e 0xa9c1be4b099766 0x20dc3fd8337194b))) (q (q (w 0x32b6153880c9957 0x32be64e837d16a2 0x20f40358c8f0d59 0x32bc19b8593108e) (w 0xaf42e48b091956 0x1ab60ef81d503b6 0x22dc40a89090515 0x20e419b8c9c9613)) (q (w 0x28865848a20991f 0x20dc5e883371925 0x7540ef8a2110c6 0xa2c4074a2183b6) (w 0x10746454b0991fa 0x301439a8bfd0b26 0x323c5108b09083a 0x76c0ef82f10d5a)))) (q (q (q (w 0x59600f861b02ca 0x23f4009800f0ee5 0x176c56d85148d5b 0x288632086568a2b) (w 0xf4a584c16f0329 0xe341c481f314aa 0x15441418a7694ab 0x269c22a4c8b8aaa)) (q (w 0x1b8637082269927 0x17124e4c9c905ad 0x2f3c50f8cab850e 0x2fae5f589b2995f) (w 0x1752571cae308e9 0x1ed429a8b930436 0x32ce223838a9963 0x18da65ac63f0ce9))) (q (q (w 0x32e630d8cb785e2 0x2f265dc0830339 0x216a14fc29f012e 0x121c31b4cbd821e) (w 0x186c2858135197f 0x7e00f82f102ca 0xe7a660c1f7124d 0x19c6314cc38e62)) (q (w 0x331631e873a98c7 0x1132663c5870a65 0x332e3c68cc993d2 0xeb2666c21505d1) (w 0x8405e4ccf8702 0x133c28b4cd1817e 0x335627b847299a7 0x115266bc9eb0c49)))))))) (q (q (q (q (q (q (q (w 0x17dc5064cd981d2 0x337635c851299b7 0x19bc2a885050aa5 0x337e20283a88a0b) (w 0x11c41d34ce18a92 0x602238c0510806 0x120431b4ce381aa 0x12f41e284b699cb)) (q (w 0x12f64d587d2896f 0x107c28b4ce78a26 0x840454ce983be 0x25f2010c0bd017e) (w 0x2b5a675c59f0c7e 0x27fa56bc59f0c7e 0x2c8a4ffc57b0c7e 0xb72591c929066a))) (q (q (w 0x2c03842dd8c3a 0x2d9c0aa8157020a 0x33be3f9867a99db 0x1a02678c5b104d9) (w 0x1241d44cf399c2 0x11d423b84eb19eb 0x11fc09489b099ef 0x3c00480709363)) (q (w 0x2dfa67cc433085a 0x11c2ac4b7f808e 0x2eb65d6867a99f7 0x26a628989a908b9) (w 0x56267eca2d0fd9 0x49c0ab4cff80de 0x167c33d4d0180da 0x176456d85189a07)))) (q (q (q (w 0x2ecc494837695b7 0x341e08e89229a0b 0x34260aa804502b1 0xe5c48b8bef0a81) (w 0x25264a4865e97df 0x143a685c6470cf1 0x343631084bd897a 0x2cec48b4d0f8996)) (q (w 0x34461b183769677 0x344e2a882810aa5 0x245c2cf8a4719dd 0x3ec037815099df) (w 0xcac5e98a949a2b 0x28fe51f85129a2f 0xdf268cc24f0f39 0x14bc0644d1b97a6))) (q (q (w 0x347e4cf85449a3b 0x2cb268bcd1716d9 0xd8c1bb868704fa 0x2f4c1b94d21952a) (w 0x34960338b869a47 0x1142693c7330769 0x14bc29a4d299696 0x18fc4c386769a57)) (q (w 0x123e247844e930f 0x34b60f481eb05c9 0x1892697c11508bd 0x18825bacd2f16ea) (w 0xc2c4e74d318e8a 0x2fea699c37d06ee 0x18943e58d35934a 0x34e631f88c89a6f))))) (q (q (q (q (w 0x2f0a69dc93f0f91 0x30e269ec1cd00d6 0x11443aa8c398e72 0x22c269fc38301d6) (w 0x34fc4104d418a4a 0xbc444b4d4385ea 0x2a5a6a1cd431a8b 0x7540a186c30e72)) (q (w 0xe040b78857021e 0x2084035847d1162 0x76c5e14d478902 0x1ac6a3883d1787) (w 0x11f424088b11042 0x76c5df813e9a8f 0x20f46a08bbf81ce 0x41c09a813102de))) (q (q (w 0x126424e847501aa 0x12742924d49893e 0xd5c0d74d4b8932 0x251426887f50da6) (w 0x1b4e679863a835f 0xab40378a05112d 0x7443a38801107a 0x18fc0d787ed03ae)) (q (w 0x232436988cd128a 0x215c6a588b1135a 0xdfc6a488210252 0x11d4239810701aa) (w 0x56c1c283831a8e 0x350c24e849f0942 0x1b4e362813e835f 0xbc418a866d112d)))) (q (q (q (w 0x33ce30c89ad0cce 0x76c41e816f10ad 0x30e43b04d4783aa 0xe041c18c399a5e) (w 0x352e07584509a93 0x257e26e895f08c5 0x22b26a6cd350eb9 0x2d5c45a4d4f9a92)) (q (w 0xeb420e88c10ab6 0x1e5c39c83850702 0x35443aa8bfa9aa3 0x23344cd88569aa7) (w 0x24e422f8a35023a 0xe0c1c08bfb0e9e 0x6bc456849d0942 0x208424188b11aab))) (q (q (w 0x35020d7c1af1a9e 0x126424e81af1aaa 0xe0c1c08d2e835f 0x355624185249a83) (w 0x355e52b89d9058d 0xa240e54d5981de 0x7444d44d5b8d0e 0x18926aec11d0996)) (q (w 0x34dc4624d5f8f92 0x1cd20d7c1af1ac3 0x1f2c3134d359a6a 0x2b261c08ac89ac7) (w 0x1d1631187450a65 0x25d26b2c4330a4d 0x72a4bac3830702 0x16c4340409d813a)))))) (q (q (q (q (q (w 0xef61de87649acf 0x257a043c08712b1 0x256608e83830702 0xe0c1c083bd08c5) (w 0x257e02b83b2877b 0x16dc6b4c4f10d0d 0x25d66a689749ad7 0x35b6009800906fd)) (q (w 0x25d442b4d6f884e 0x11242264975915a 0xc2419b817e9ae3 0x35d61c289fa9ae7) (w 0x2d5a6bbc33f0cd1 0x35ba6bcc3850702 0x34cc1694d6f885a 0x276279809c9a67))) (q (q (w 0x1a1a6bdc9f31af1 0x1d926bec5b70a06 0x132c1de47df8fbe 0x2d946ba43bd823a) (w 0x35fe1c1844d0eaa 0xe141c1863d0f79 0xbc40808d329b03 0x27226c1c33f0b8e)) (q (w 0x36045954d8585e2 0x2cae156838301d6 0x36146c0cd7f112d 0x186445d833f1b06) (w 0x360e69b88c506fe 0x2ab26c3c4290a51 0x362622987590d52 0xab441e838301de)))) (q (q (q (w 0x3636354878e9b17 0x256c09f4d8f8592 0x36146c588969b23 0x360c0bf830f0612) (w 0x231430c81af06fe 0x100c23b4d839a6e 0xbd41bb4d8b88ea 0x20f469e88211b27)) (q (w 0xc2c0bb817110ae 0xbd4241815482e3 0xdf413c89ee9a7b 0x27be45d887306ee) (w 0x34fc44b4d9585ea 0x20844f782f11a7f 0x186433281711b2a 0x27be179889682e3))) (q (q (w 0x118a6cac2f305ad 0x4540ed80e51b22 0xbd41788821112e 0x225a6c8c3830702) (w 0x13246c882d715f6 0xb5a57dc6190702 0x2cac4104d9185e2 0x2bec4588d3d1b2f)) (q (w 0x364444b8649119a 0xbd46cb4afb8c32 0x12046cb4d99935a 0x20f457d88ad1b32) (w 0x35c6c8889701aa 0x2f7257dc61901a2 0xbd46724d97855a 0x365c3a3870a9b33))))) (q (q (q (q (w 0xe141c18d991042 0x1d726cdc2ad0c32 0x47426e84630e8e 0x215c1ab8d9b115a) (w 0x225c1568afb02d6 0x18f432488cd1b22 0xe141c1838102e2 0x35e06b80d10c32)) (q (w 0xab40b8c3831ab1 0xcfc19c883d112e 0x23146c180d7062a 0xab43de40d79a6e) (w 0x35ee6bd874e95f7 0xe846c1cbfb116a 0x22d26cdc4fd08f6 0x11ec1d08d9d9af2))) (q (q (w 0x25ac4a2885709fe 0x23345fd874f13e6 0x251442b4d9b9b36 0x24dc23988cd036e) (w 0x368630d8d849b3f 0xaac1568315112e 0xe0c31f87bd0cb6 0x150445a4da3870a)) (q (w 0x2334343859d0b7a 0x11ac09881b51b46 0xdfc1c283810902 0x1f943a789f301aa) (w 0x23146cd8bfb13d2 0x35c46488b11a6e 0x2b8c0da86869b4b 0xc2c3444da781aa)))) (q (q (q (w 0x25a40c08da98622 0x369e06a81af1b4e 0x10146d38da31199 0x1f946d28d9f08e2) (w 0x2fec3a789e912d6 0x22c46cd80d506fe 0x34dc46280d71192 0x1d1c15688969b37)) (q (w 0x361618a8d849b3f 0x1f94156865b112e 0x2fec3a789e90f7a 0x1ce46674da38c7e) (w 0xd8c0c04ccf8eaa 0x13f4342830b1b4b 0x23326d3c4470c1a 0x111c1c58da71b46))) (q (q (w 0x21cc6cd86070c2a 0x23140d783850706 0x22b406b88c91a6e 0x361630d8d849b37) (w 0x36141bf80d11b21 0xab418a88970c36 0x18fc3de865b0556 0x1d3c46483850706)) (q (w 0x173a6c2c9e90fca 0x2fec6d1c75516ca 0x23046058d9c9b4f 0x1d3c4f98da71b3b) (w 0x23026d5c8b117f6 0x36ac4664dad8b9e 0x5526d5cbfb1b0a 0x36c62408daf85ea))))))) (q (q (q (q (q (q (w 0x144c06881d51042 0x26943bc818119c6 0x36b26d9c85717f6 0x1a0c31d83750bca) (w 0x144a6d6c48105ea 0x36b44108db583aa 0x36cc18483110616 0x1d545b288570a12)) (q (w 0x22c45fd89a50ef2 0x361439f4dad897e 0x2fec6d58dad033e 0x186c6ca473f915a) (w 0x6bc6cd873e9b0b 0x1cfe06b8d37118a 0x1ce44f98ac91b39 0x233453f84bf0eaa))) (q (q (w 0x2fec3a7893915ee 0x2314458873f0702 0x22ec6b7473f9a6e 0xc4418586849adf) (w 0x338c0688dae9b2b 0x1132671c4830302 0x333e2078383199e 0x120c6ca8ce313fa)) (q (w 0x13d4276897493fb 0x35469e497593fa 0x1ef452d49fd81a2 0x361452dc897055a) (w 0x60407d830f0612 0xe141c189fd06fe 0x27f40be4ce38c7e 0x2d9c1bf49fd99c6)))) (q (q (q (w 0x6dc69e82f501a2 0x14a2068c48313fa 0x23340688483199e 0x1502068c8c912ea) (w 0x2bec3c241b79626 0x186c4bac5cf112e 0x2c3a4fec3850706 0xe141c0859f036e)) (q (w 0x6bc06841b78c7e 0x1cfc06b8d37118a 0x6be5458a9681a3 0x2c4e6bc8afb8f32) (w 0xbc46cf4ccf8702 0x18fc1c283830f26 0x4ec6144ce39af2 0x269439c84510766))) (q (q (w 0x1d943ae87610d8a 0x11f4456845b022a 0x296a6cdc3830702 0x156c6cd86330c36) (w 0xe0c25f8ccf116a 0x22b252dc63f070a 0xe0461cc47d1872 0x156c3194ccf8706)) (q (w 0xe0c17889749b37 0x25d6464863f070a 0xe0c1c0811508c5 0x215c1ab8d969b3b) (w 0x1c4c6ce88ad09de 0xab43008767148e 0x12fc31f83850706 0xe0c15686008ecf))))) (q (q (q (q (w 0x2652300c63f070a 0x11f44568d4101d6 0x8046c749958706 0x34fc4104d8f9aea) (w 0x2cda6cfc0d11a7f 0x156c46085cf00d6 0x2c4c45a4dab8702 0x18ca589c3811b56)) (q (w 0xe0c1c08b131872 0x3444108d9f0c36 0x34dc46280d70e7e 0x11146d2868481a3) (w 0x2b8a06bcd950c1a 0x13b406b8b3d025e 0x11f409a80d10016 0x11cc02884748e7f))) (q (q (w 0x10b4213800e95c7 0x2302589c8bb0a52 0x11145858b1312ea 0x2c4e23e8ae30c0e) (w 0x23044ba89fd1615 0x232431f8b1314b6 0x1cfe068873f119a 0x25d66bf801f112d)) (q (w 0x1cfe22b873f1162 0xbcc08284ad0a49 0x354c458815702a6 0x111402483a3001e) (w 0x2c45d8ae308f2 0x296e240812b0006 0x55c4608cf90a55 0x3c67181b7095a)))) (q (q (q (w 0x13bc27588cd02fa 0x4ac00588bb09da 0x6de24e84bf0902 0x296c0db8d531161) (w 0x248442b41b79192 0x25ac27684ef119a 0x173c6a987851162 0x6dc45a855b1182)) (q (w 0x20844648a5b097e 0x225a0dbc0d10e7e 0x5046ba80dd05b6 0x1cf439a86c5125a) (w 0x2084035873f8766 0x296e1c081070256 0xe04035810f0e7d 0x8fe179823e8e7f))) (q (q (w 0xab46c780dd1b61 0x1cfc410823f112e 0xc3c184820714b6 0x2c42b8181046a) (w 0x6dc30c80d10006 0x35443aa844c847f 0x8fc27788b1061f 0x594410423f8706)) (q (w 0x115c23e84811162 0x60411a82068e7f 0x11e430a812f14b6 0x296e001800b15c6) (w 0x1cfe240873f1a7d 0x11e452d812f12ad 0x6dc30c800b047e 0x8fe39f80d1074a)))))) (q (q (q (q (q (w 0x8fc24f849d15c5 0x199211fc0d10e7e 0x19aa4abc6190612 0x5fc1a282db0322) (w 0x183430a844512ae 0x2b8c44b81f70af2 0x1cfc6ba85370a66 0x64630c800b070a)) (q (w 0x26b24abc3a308f1 0x2cac44b4a5b85ea 0x3c2588cf305e2 0x2c4e45d885709fe) (w 0x2c4c63d82ad1a89 0x20845dc883d135a 0x2082589c21114b6 0x12745898481152e))) (q (q (w 0x26944968a8b0322 0x1e4c3cc87130d52 0x22d41c08d790f36 0x64606881b7047e) (w 0x11ea0dbcd7b17f5 0x1cfc319423f825e 0x181c3194b138c0a 0x1554027873f08ee)) (q (w 0x6dc45a83a51626 0x173a0c8c0d10322 0x10b41ee88c10cd2 0x1d74184892d0a56) (w 0x118c0c0817d095a 0x12fc24e84f50ffa 0x2c1c188bb0702 0x6de08388ad01a2)))) (q (q (q (w 0x3a231c9b70301 0x1a1c24c83db07fe 0x118c0da85250a52 0x2c45d81b71b2a) (w 0x271a0dbc19101a2 0x1494256800f0136 0x365400588bb02fe 0x2c6ca8463136e)) (q (w 0xaa41bc409b81a2 0x1a0c2d8852b085e 0x8ec18483110616 0x6040be84ad046a) (w 0x22ec24e84f50ffa 0x6dc04d417d8016 0x174a04dc0d102fa 0x15ec20e8533125e))) (q (q (w 0x2f3c34388c90b3a 0x5f660588c1070a 0xbd458341b786c6 0x208440085bf165a) (w 0x12846a381d70d02 0x215c0c0817b077a 0x36540be81b70696 0x2c0ad88bb10e6)) (q (w 0x22c40c888ad01a2 0x35445a7409b8136 0x29fa068c3830702 0x26c25f83811a9a) (w 0x34ba04dc191115a 0x1ac0bdc3b31276 0xe0c1c082f31042 0x186469c89fc82fb))))) (q (w 0x5f46c041b78c6e 0x3324300417d836e 0x186c30c88971192 0x5f4460855b0c66) (w 0x22b41c1809b119a 0x9b8322 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,99512312578073),(16,62871669684270893469147278),(17,846777897163235461),(22,9335151500565008548021),(29,9372080983420290474079),(59,3166850110876437549465608523531967169692860433),(67,544759511306613043529272934533),(71,3189150858733221330172583010611119795462086660),(72,1711436586065731644),(73,9150287688074652753928),(77,1121523315305046083),(78,8301967182757513912470),(82,2287567419519688425480),(93,7674534665130284777605),(99,3416301),(100,195721459277922),(101,10404368998033204142103),(102,186918520389651),(104,9187527940753156923459),(107,9408839394920808800402),(132,1261025489930362899),(156,1612345298024325127),(158,15975024496765919461384),(174,1071983720075149383),(175,1720480069539831902),(176,1085497266528518319),(177,108210298408848794958741526),(178,968373432197234713),(179,76473782561672415382306988),(184,301774163939835933),(185,9224371956933029240979),(189,391858252255797256),(197,4686036006805302804528),(200,136903627333699),(201,328071086113613716819413016002284074705031),(215,28790276121),(216,132503903371409),(259,11544076420),(260,12080947332),(268,12819161239),(278,196819493986351),(279,14794766160564486242338),(287,8191322758108935348359),(293,1711563579859542061),(310,9408924975959656243362),(315,104465954103463),(320,1121523314164293729),(325,8633904988344181579921),(335,8892267488468435869836),(344,2150098842092411620113824656441348),(349,102266662445202),(351,38388006918203397829607477),(361,846777897163456660),(366,1139511872942522516),(383,940872212773482898478650900508),(384,11437260576366824464405),(386,1589840493758890004),(391,1121524406830121027),(393,75564874335441879278280861),(397,208915598368797),(403,1148557007630352543),(409,9335106447525364908189),(417,1148557009375109293),(419,136904768757913),(420,1135011022027219100),(424,14093884496543291498527),(447,80273342496835),(451,1613956),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(455,13691822212),(456,1144046262788145326),(463,12027736550504854511622),(467,117661570228358),(468,126457663250566),(479,15053020595190753755202),(481,923326993851793540),(484,932334193106534532),(487,986377388634980484),(489,119860593524899),(518,8892371093253319286929),(522,2785371),(548,2793593),(549,119861130453138),(563,2793753),(567,170427859386390),(568,14966907031),(583,186923352809492),(584,15495814512753716641818),(603,138553499295900),(606,207264452165712),(625,4685909895567288565780),(642,9408961004756541432034),(650,34156139337734041719144480),(655,9408965508355698925777),(677,463918595878191126),(678,136905640345637),(679,2924855),(709,13429788193594314162220),(713,103915996545052),(714,138554573168844),(715,138554573168812),(716,131957301805228),(717,138554371571884),(726,13503521126143398363182),(727,13503584176538181550126),(738,1080995317645164718),(739,12081062043),(742,1589840493758890006),(743,195729982103619),(796,3210102802481169088534),(809,1144052860663316666),(820,139104060407996),(822,169328817643545),(824,1711437685778686012),(837,14351864145614343290884),(838,3481897),(839,14499438098204019703812),(840,14647012050793696116740),(841,563017027657572372),(842,14352044302795457003554),(843,14942159955973048942596),(844,3318039),(845,15089733908562725355524),(846,7748447747163028619411),(847,170429872652310),(848,1720444882952634419),(849,14499618255385133416482),(850,3800452665382594199574),(851,162731277991944),(852,3547445),(853,227052506890262),(854,8855419053362740494448),(855,3547409),(857,3252501),(860,2891897),(861,3350807),(864,4685644149102332813320),(866,3547417),(869,2531613),(870,3547421),(871,42041784871399085144496792393500557474),(872,3514655),(873,1950076232515371028),(876,3318049),(877,3350817),(880,194067023839240),(881,1337586683192983560),(882,3579060201952221798408),(883,3547433),(884,124826092160020613624643610),(885,77078171589914098054824056),(886,14610298719827390726178),(887,19864510489),(888,14905446625006743552034),(889,15089914065743839068194),(890,9408974517205159870566),(891,6912507912),(893,3350833),(895,972895731105652759),(896,68723503702036),(899,1148555905367113890),(900,195720317919268),(902,3137847),(905,3547447),(906,14499618272979467206722),(907,14794766178158820032578),(908,14942340130748496445506),(913,3350845),(915,311992928758700115104102629406),(916,129202415255684),(917,153933775577093),(919,3252551),(923,3023177),(924,3481929),(925,208919893876858),(928,15385134048311459332122),(929,14610298737421724516418),(930,8121057378),(931,1878068121400131634),(932,1896082519909613618),(933,12433582936723997425730),(936,1603450799382765588),(937,37783433138744718346321928),(939,68724980097053),(941,14462706768234515324934),(943,1099002567986733211),(945,4686035998005518450719),(947,68010305173205642186760217),(948,80273342496875),(949,1134987379439861884),(950,1143994578694602878),(951,12950091770787864870978),(953,1080944183911415920),(959,2150158270771006118241827568320546),(960,963850593599782998),(963,7674638263315883761806),(964,3449189),(965,3121529),(968,1860056473280430142),(970,3449191),(971,3481959),(974,307042983687519092713074475052),(975,1035908187637710950),(978,2271904730338006202848682145497134),(980,684627416702812184),(983,21104030014092485154287791127778426914),(985,14314948152665208881180),(986,3481969),(987,1008886589873487968),(990,1860053722890649650),(991,810728206269186100),(992,657604719426961424),(993,1139511872942645421),(994,27984887861),(995,1117012568181407864),(998,162734633418760),(999,229255422951460),(1003,10921594022641766105105),(1004,68727060529205),(1006,27985420348),(1007,188570405322774),(1012,1724940787072499760),(1013,210560637878294),(1022,9408893443614701092999),(1025,9335178535360402260172),(1041,544968543817842708),(1055,66524480446484),(1068,711649014467035166),(1072,53332622835720),(1080,28253487129),(1082,8855473082259450224692),(1100,9408924968811891458255),(1111,572008835561537558),(1113,544997684566949905),(1115,1148536114828820639),(1116,1396143375564267558),(1118,927837191354343567),(1119,140200082014383),(1121,8744693536429454794888),(1123,1116972980930379896),(1125,1720444884831576111),(1127,279240771163594772),(1163,1540287703718486098),(1164,238048428572710),(1165,2892057),(1166,3579091717803831664662),(1167,1720444885033271358),(1168,1720444885033271327),(1169,188022797295638),(1170,208930027315308),(1171,8389533732),(1172,1148546560659128482),(1173,1720444882952806462),(1174,3416421),(1176,28412966809682178847457288),(1177,360305564456263688),(1178,1098977826827378841),(1179,9408812373322977894598),(1180,3383639),(1181,2810185),(1182,56631157776406),(1183,3383607),(1184,4686035998004511760409),(1185,279252316102795286),(1186,1720444885033295903),(1187,3416445),(1188,4612172460518827065376),(1189,4612235516962065334352),(1190,4612235516962065334304),(1191,421971238626495623837598853285389619216388),(1192,131401304367238),(1193,14093884496544566927422),(1194,140203706269907),(1195,8191327264457945694343),(1196,572004985928663071),(1197,2810137),(1198,14094708658023879393302),(1199,22012829766),(1200,1540282755446104086),(1201,170428463489046),(1202,1396163717401845791),(1203,22817726484),(1204,9408812373322977501337),(1205,3383679),(1206,3137917),(1207,4686036011752165457980),(1208,572025877991751711),(1209,689133764974657566),(1210,53332085858329),(1211,188022327394335),(1212,8523538463),(1213,4612235519711582486576),(1214,4612235519711716933712),(1215,11363464594523139842073),(1216,134702322122872),(1217,1053947327709200543),(1218,196819964190790),(1219,572025880273862718),(1220,1148557009576755388),(1221,51682885156884),(1222,2555846082063747991168796903096350),(1223,140204712886453),(1224,2892087),(1225,3137889),(1226,9187491977925023408153),(1227,1148541614803320991),(1228,3121461),(1229,140204511576223),(1230,140204511518879),(1231,2941271),(1232,2548021),(1233,23891435556),(1234,3416405),(1235,2892117),(1236,3579091736498884837398),(1237,3514721),(1238,139104932790456),(1239,3449173),(1240,1013428127752511641),(1241,1148557009576886460),(1242,169328347742228),(1244,136905640345652),(1245,139104999932085),(1246,140200082014367),(1247,1103500670391599254),(1248,860283745827127432),(1249,2531449),(1250,66524010545172),(1251,1148541610709139598),(1252,9002857885867424759941),(1253,1139548159443640477),(1254,626471412987466033258678304930),(1255,1053947328648847525),(1256,3416373),(1257,1139548159443886268),(1258,1139543211641512124),(1259,1139543210634739869),(1260,2793781),(1261,1535756613347213332),(1262,369324309858254868),(1263,2924885),(1264,53881572982804),(1265,436893146467770393),(1266,1531394301769203732),(1267,1909594965038891037),(1268,3514709),(1269,3449209),(1270,8120844308),(1271,1121498022309027892),(1272,8302007728899599098006),(1273,3383655),(1274,2941285),(1275,1720444883154198590),(1276,9335052421375286984858),(1277,23891558453),(1279,4686036006805436874800),(1280,1139548159779184797),(1281,115465033918152339079282710),(1282,972877035851686024),(1283,968358042658701342),(1284,139100570386589),(1285,5071218968805295596035046741524614),(1286,68727665008700),(1287,208915598811196),(1288,169328817643556),(1289,2150098843603384418178676142686212),(1290,2531625),(1291,169877768028196),(1292,69827377684511),(1293,3449161),(1294,27985281122),(1295,140204713033950),(1296,208915598770267),(1297,83572547584009),(1298,2916459),(1299,9408979022454189424813),(1300,9335106447525834768546),(1301,226507784929393),(1302,229256563998780),(1303,194072191909948),(1304,4612235510913610252320),(1305,5132068673496882688476591332638882),(1306,12618144956902162448454),(1307,22884777992),(1308,369312763308326932),(1309,1139531116677685405),(1310,170428463489062),(1311,4686022487209387999264),(1312,23891640403),(1313,3416172),(1314,572025878663004191),(1315,3514711),(1316,38386604875566957466009631),(1317,162731278073894),(1318,140204712845471),(1319,8389533749),(1320,208915733127276),(1321,22817824788),(1322,5132053807939250390002940544860292),(1323,186922480082973),(1324,1085498367650930864),(1325,139104932790425),(1326,2809938),(1327,1589788262325714952),(1328,16712007861),(1329,162730942447641),(1330,11879637126),(1331,4686035998005317124127),(1332,53328461594641),(1333,23891640373),(1334,136905574121625),(1335,2785331),(1336,2924873),(1337,1261025489527685137),(1338,12617900199),(1339,11678310534),(1340,13356089511),(1341,4612235510914549776416),(1342,12752126013),(1343,188022797295686),(1344,193521630584864),(1345,76171219038350535755956428),(1346,67103352927916547201744948),(1347,963849490866053129),(1348,188569599918102),(1349,3514697),(1350,2695465),(1351,1950076232515354632),(1352,77078356138430072796651682),(1353,1085498367650144305),(1354,8633904985595402510493),(1355,22012280857),(1356,98966515687445),(1357,3121493),(1358,68727664902164),(1359,22818021396),(1360,2531348),(1361,434196),(1362,434201),(1363,43985162895368),(1364,828746445619372041),(1365,208915598884977),(1366,169328347856916),(1367,235303877951601),(1368,1531393201653710868),(1369,140204713033918),(1370,13355335688),(1371,76171219038350535755694252),(1372,8633932011592488337553),(1373,8191210155471250104470),(1374,1053946228801650850),(1375,1098981675722277045),(1376,169328347742233),(1377,1396149971895705625),(1378,208923115102330),(1379,1771058585455820980232),(1380,180327491051587),(1381,170430946590758),(1382,563017029134024724),(1383,563017030879035412),(1384,1711554783767003156),(1385,226507784814612),(1386,1711563579860025404),(1387,38388006967749042118574128),(1388,8633927506343123763357),(1389,4169459609949052469280),(1390,4169450602749797728288),(1391,28790358086),(1392,2924841),(1393,999917878962176135),(1394,1387137825643986969),(1395,571986291881926681),(1396,68723033915421),(1397,76473561155678944808575138),(1398,139104932921528),(1399,3416084),(1400,529886094070053533516959203366),(1401,1396185706023608345),(1402,153933775577095),(1403,1540300898059345990),(1404,8191070523541165334670),(1405,24092655641),(1406,9372081014208897974367),(1407,2548009),(1408,1134993975838171159),(1409,1950092726867640342),(1410,186922815430681),(1411,9408893423271118389393),(1412,8080520668436440973452),(1413,1121530462735098040),(1414,2576140873485644109582156943425570),(1415,14093884496544566927454),(1416,3025405655621411454984),(1418,1121530463808970936),(1419,8117414164280441471121),(1420,1080995314960629904),(1421,1121520016703291573),(1422,3121509),(1423,8302007728900404797638),(1424,1013430327178879174),(1425,77077654936947802003226772),(1426,1148555359034204350),(1427,2810153),(1428,103915996954748),(1430,1053946228331790493),(1431,1148555359033999519),(1432,4686035992508430000153),(1433,13135221294553368010900),(1434,828761847171096613),(1435,23958437896),(1436,9335043396581295628436),(1437,108211478892378172974219302),(1438,9408852906269715611798),(1439,34156213174254881468710950),(1440,7969822193993452273799),(1441,4686036006804966998054),(1442,22818234450),(1443,132503903338671),(1444,563017030207643677),(1445,22885007458),(1446,229256563884068),(1448,8892384589207250944159),(1449,1085491220154351823),(1450,1013428677844271263),(1451,196819494387782),(1452,1085491219751690447),(1453,1013428677374484637),(1454,1013431976647655581),(1455,1013430327178879133),(1456,229260523905149),(1457,20737310740),(1458,3481957),(1459,972878684850667653),(1460,1121528813870317752),(1461,76473561092628550025388180),(1462,8633923004391958503569),(1463,130304745865389),(1464,76473782561672416254722232),(1465,69827377963068),(1466,544983389171138585),(1467,544992186069606422),(1468,66526762426390),(1469,572025880273731646),(1470,8117414171977157157012),(1471,1044962122310688903),(1472,68727664902226),(1473,140203706310846),(1474,9408911461310067622054),(1475,180327490396168),(1476,1067476821510652109),(1477,22012362769),(1478,8191210148874180280465),(1479,6308945942),(1480,1085498366040080493),(1481,196819964190758),(1482,8120885268),(1483,117658348609669),(1484,196819494297638),(1485,1261025489930362888),(1486,7748506940007408914998317124788318),(1487,1080947483116707864),(1488,22013337608),(1489,1135039057157390385),(1490,8633904985596073623711),(1491,684626315781480472),(1492,262468376417292007190525165572),(1493,1139539361270186146),(1494,945856013818933400168695578686),(1495,9408924967160610390178),(1496,18858246152),(1497,132503500660909),(1498,77077655076553892289593503),(1499,1351821),(1500,22817251353),(1501,180327491051528),(1502,77078245219249011094184093),(1503,53328260309014),(1504,17593863929864),(1505,53328260309000),(1506,1603468396938592437),(1507,131957301944485),(1508,229260792365237),(1509,3088665),(1510,1720444884026662943),(1511,140204712902846),(1512,1139539360934699170),(1513,1053944579265675409),(1514,14647012050794166018052),(1515,196821105123431),(1516,119996218070689492190355481),(1517,123314603042287727034376258),(1518,1396149972701011993),(1519,25503432811),(1520,1130522268155822230),(1521,66528037576729),(1522,24025874535),(1523,1585320401255530527),(1524,9150553421901131186296),(1525,9408979025752925774012),(1526,9150589481488032718968),(1527,886468440694874761752350482514),(1528,14094708658023879139353),(1529,1720545490481061935),(1530,1144034165945630846),(1531,4686035998008270094368),(1532,19864616995),(1533,2785347),(1534,27985420401),(1535,968373436358566035),(1536,186922479886361),(1537,25502392427),(1538,22012362777),(1539,12617908287),(1540,841831266126312759961069862916),(1541,9408961006405741690977),(1542,2941239),(1543,1010265461698437987236273733664),(1544,77077913330971473979130015),(1545,19864510472),(1546,119688342092277903713206338),(1547,140200350449823),(1548,3088681),(1549,2433145),(1550,170428463235091),(1551,170428463259667),(1552,66526963695648),(1553,1720444884026376251),(1554,235852828254240),(1555,66528037576736),(1556,153933775577110),(1557,7969961827575153287318),(1558,208915598377019),(1559,544953148775776264),(1560,8120827929),(1561,307042983687519094362476134449),(1562,277330607474187983474303189008),(1563,13429788193594314162225),(1565,23891632164),(1566,1612345296145506342),(1567,9408924973759827640482),(1568,208915598286893),(1569,170427591024662),(1570,6896331258171507348485471969230878),(1571,9298163434072474353694),(1572,27985420365),(1573,170437120507942),(1574,23891640423),(1575,23891640325),(1576,140204713017525),(1577,7464832944337904382840132078010414),(1578,1139531664151838868),(1579,210015244607582),(1580,2302073),(1581,1148550411634589886),(1582,180325276237849),(1583,1333086381831946245),(1584,153933775577108),(1585,180326416719889),(1586,162730942341125),(1587,1396143374758756361),(1588,1771049578256566222856),(1589,3088713),(1590,1004372544281583678),(1591,66523675000840),(1592,27985059917),(1593,9298285031262413357086),(1594,14093884496543492988990),(1595,1396149423549333526),(1596,1144011620587798544),(1597,1396143374825938969),(1598,8892262985418564313228),(1599,1711554783766782029),(1600,9408924967160476090527),(1601,15053047628335000698926),(1602,19932135460),(1603,981902380337037398),(1604,828761848245624980),(1605,1044962122311188614),(1606,74961665957369359581249686),(1607,1098979476296196124),(1608,1657393389933035568),(1609,2891796),(1610,9335169515514481582200),(1611,1085496165540438178),(1612,436900843049066504),(1613,15772401790),(1614,1098981675520925859),(1615,999917328870326343),(1616,9261364504478491115668),(1617,999917328869679127),(1618,132503769120913),(1619,1265564827913945120),(1620,29319919473846178935898120),(1621,1080995317645164735),(1622,132506923180048),(1623,9408979020254428250318),(1624,1052357245388019490694873538658),(1625,968389929234120836),(1626,1720444885033402462),(1627,136905573990581),(1628,16711876789),(1629,8117490733720443977873),(1630,963857187447447575),(1631,9187577550176100221080),(1632,11073986673),(1633,15053002578593220976646),(1634,208924055150717),(1635,195721459155021),(1636,3514450),(1637,2924626),(1638,1396172512689307655),(1639,1121520016836550681),(1640,936845489248256133),(1641,12986944721041146249247),(1642,9408825884671951388870),(1643,3448953),(1644,22817218565),(1645,68727597588540),(1646,66526963810336),(1647,131407076188294),(1648,131407277514886),(1650,1121530462063755417),(1651,207264452165664),(1652,1585320401456799761),(1653,4686036006805302992976),(1654,65288783471742805651669136),(1655,38387564200847579160395838),(1656,9408924973760431661218),(1658,126457663250569),(1659,69521536635570077949935753),(1660,72846414721437680799432841),(1661,8781690634857771769991),(1662,210564866326588),(1663,7969822186296535294085),(1664,7969822189595405721735),(1665,14093884491596093440062),(1666,77077913385021817138618530),(1667,188022797295647),(1668,972878684850651271),(1669,1720444882952634427),(1670,66526963810384),(1671,544988887064903711),(1672,140200350515359),(1673,9187550532977523703905),(1674,6789108968389319204997),(1675,8633904977898619773073),(1676,307042983687519092713074475045),(1677,8633923005492946550929),(1678,195721459277927),(1679,1544791303614152742),(1680,77077655076559389176619165),(1681,70729171056982813226320017),(1682,180327490461713),(1683,226504764604424),(1684,59380205240340),(1685,195720318345252),(1686,20804255779),(1687,1540278906820018201),(1688,2924665),(1689,8633923004393233539220),(1690,2695235),(1691,991299),(1693,3088695),(1694,1121520012542263444),(1696,188022327369753),(1697,16711622723),(1698,136901613346868),(1700,5839020057),(1701,186922480082969),(1702,2809923),(1703,14361845785),(1706,1121520017173348505),(1707,3025536273206422511636),(1708,369328158350393373),(1709,9408839381174497566870),(1710,436896998113927197),(1711,3375225),(1712,2031683),(1713,3407993),(1714,1085491220154384529),(1715,1148555360108077278),(1716,1148548761964372158),(1717,1148550411231813822),(1718,8634058124478225891395),(1719,8892344073304956518467),(1720,991314),(1721,981888634763567250),(1723,139104060407965),(1724,24025817155),(1726,1148550410023714975),(1728,1474627),(1729,1884227),(1730,9187325324955051303060),(1731,1013431976446255249),(1732,45083533918228),(1733,972895731106570390),(1734,2924853),(1736,9187577530382676279444),(1737,136901949882521),(1739,1396149972902338585),(1740,136905573982361),(1741,1121530463808970968),(1742,1540282755446235161),(1744,1121499673456427141),(1745,187483644895299),(1747,16912359491),(1748,1148548761762881691),(1754,1585320401456848921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c424189951041 0x186444b88c9057e 0x29b20bec3810c36 0x142c264848701a2) (w 0x346456853b02fa 0x120c0becd491041 0x34645680d11162 0x18d20dbc3831a95)) (q (w 0x120c17988b1061e 0xe0c30d8d4f1042 0x2b2453889fa857f 0xc261c2855b1182) (w 0x16c45fd8da31181 0x29b430286190a0a 0xc2624188b10612 0xc46341860b0a09))) (q (q (w 0x34bc3ae89a5036d 0xafc44b83091042 0xe0c1c080d1119a 0x29c42e740d1915a) (w 0x644068809a836f 0x3464d2844c8137 0x6463408cab0d09 0x360a15fc61b1b21)) (q (w 0x34ec312409b8136 0xef62fc82e70613 0x11ea04dc09b1ac1 0x18344e943a38746) (w 0x12862f0837888c7 0x19a2300c60d15c5 0xab4163473f9712 0x54c1778104925f)))) (q (q (q (w 0xd5c5bd499582ae 0x274e19b8198936f 0x36a4fec00f1add 0x49407b82b9088e) (w 0x29b60078d6c81b7 0x27f621388bb13f9 0x2bca536c8bb14d9 0x9e42f74a718e26)) (q (w 0x255e09589569593 0x29b24fcc4e513f1 0x1a1a589c4e509d6 0x5c2595c3fd07fe) (w 0x2d3e41e8171863e 0x2e2625584ad1192 0x5c261cc35705cd 0x116a0b8c8c9055a))) (q (q (w 0xbcc58588ad1a9a 0x20f40b888970c36 0xe0c1c084ab095a 0x32ae2958529097e) (w 0x3672671c4ab0a55 0x233427688ad1a9a 0x148c46484bf0ece 0x20841568ce31712)) (q (w 0x1d9e69b88c51956 0x22b45c4c2f11615 0x114c3a789391a82 0x14ac256883d01ce) (w 0x186c65588210706 0x34dc4628767112e 0x34dc6a188c48ecf 0x34dc46286371957))))) (q (q (q (q (w 0x33cc30c8da699e7 0x2d3a679cd37118a 0xd5c42b4b4f894e 0x148c25f84e90cfa) (w 0x18fc3a487ef169e 0x16cc2d88a6d119a 0x232454182ad0b3a 0x18cc30d8619112e)) (q (w 0xe141c188bb0ab6 0x34e630d86368e93 0x1e4c49689fb112e 0x1d2445a8cab1af2) (w 0x23141c28cf31182 0xeba3a4c7671a6e 0xe043a4840f1a6a 0x111457143af80d6))) (q (q (w 0x18dc0b889ee8ecf 0x23120b8c4a7107a 0x20840b88d371aaa 0x195469b88c5075e) (w 0x82c2ac88b4907b 0x1b9c4f982271af2 0x1a41d8873d0e66 0xfec4608801052e)) (q (w 0x29b44fe842907fe 0x1d242078381107a 0x1a40db83b0907b 0x27f421488c11002) (w 0x1954207838114da 0x5c41d78820836f 0x20f430586110946 0x1d240db86550136)))) (q (q (q (w 0x2d3a0b8cd37118a 0x186c2518897055a 0x6dc0b886030c0e 0x1d2469b88c50136) (w 0xec406887348137 0x29b4214880100d2 0x103c1c18381094a 0x26c46487490a4a)) (q (w 0x215c1ab89588137 0x29b427384e9119a 0x26c58983fd115a 0x27ec6a2409b8e92) (w 0x24b42e789ad070a 0xe0403483b10e6a 0x23042078d37118a 0x26c2178801085a))) (q (q (w 0x333c410409b8e92 0x34dc462809b0906 0x5c608382e68137 0x36020dbc61b1b01) (w 0xc3c0db863505e6 0x6de04d88b10706 0x10c4187c0830181 0x5f60db817c870b)) (q (w 0x25d21d7c4670281 0x208404d88b102fa 0x1acc38e409b836e 0x6de03d819482fb) (w 0x3582233c3a908e5 0x111423a409b8136 0x1ace2ad8aec8b9f 0x149a38ec4ed0d01)))))) (q (q (q (q (q (w 0xd1416d4749897e 0x20864b082e89003 0x11e423a83a51965 0x12b40418196907b) (w 0xe5c10e83b290af 0x16c42ab48b59732 0xd3c1aa877e9183 0x253631f894c919b)) (q (w 0x1a6a3a2c57b0e89 0x1ea24acc0e301e2 0x20b4004800f0026 0x27be0678af892eb) (w 0x27e6252844513f1 0xb9a4fec30b02fd 0x24e449f811512c2 0x29b6183824292c3))) (q (q (w 0x2be6333866304c2 0x1ab647e80090d59 0x2c4e17387130eb1 0x3352158c2b1058d) (w 0xc7432d4b4f888a 0x107c0eb85169957 0x182c19f86648a2f 0x93c32f4cb38c0a)) (q (w 0xa2420585c4999f 0xc7466782c48513 0x248a667c94713a2 0x47466ac711148e) (w 0x316409f4cf392ca 0x152e21e854a9a6b 0x144a352c3970d49 0xe5c2a24d3789a2)))) (q (q (q (w 0x14d269fc1ed03d2 0x18da6a0c92d0af6 0x306c3774d438906 0x7b40f385368ddf) (w 0x2f2e5e581449a8b 0x2baa6a3cb4d0f95 0x220c0f282ef0672 0x185416c4aeb8c3a)) (q (w 0x189c69d82e89a93 0x304e02b8c129a97 0x206a6a6c5990cc9 0x353e57586ef8dde) (w 0x2c2c43b811505d1 0x89436e893f05e2 0x79c0f581e900d6 0x2234575881b0c3a))) (q (q (w 0xbc45e84aeb9a9e 0x206a0f2c88303ca 0x59443d4883803e 0x59643b881b15d6) (w 0x206c0b281151a95 0x7ac0f481e5111a 0x2bae2d88ab282cb 0x22320b2c2ef02c9)) (q (w 0xdd20f2c1e50c4e 0x5945fc828d0672 0x1c4c696834b0dce 0x33920b2c1e50faa) (w 0x11ea0f2c61b05e6 0x35463448d4f8c1a 0x18dc22b84811105 0x21ea441c61b05e2))))) (q (q (q (q (w 0x186c17888831616 0xd2c146837a90f7 0x1c4c3738d2d17f2 0x34b41a5837a9107) (w 0x79c6a0870a9aa7 0x26944b34d6183da 0x3741468bf90dbe 0x41c17881511aa6)) (q (w 0x7a417481151036 0x354e43d887703d6 0x15c1128d410dbd 0x79c0f48d611aa6) (w 0x7a60b2889103da 0x1c4c3738c131aa5 0x156c43f8d3f0f36 0x21ec43b81e91112))) (q (q (w 0x7b63e786de83d3 0x358a0f4c1e914c1 0x1f5431347cf96c2 0x15ec6a3862290ef) (w 0x224417787ce90f7 0x1bbc0f4888d02ca 0x11ea0b2c1e9111a 0x24a45a341e9820e)) (q (w 0x1bbe6828bb3157a 0x154c43fc405074d 0x22461468bf89113 0x16625a3c5b10a09) (w 0x2fe60ce83e904c6 0x22441bc4c138cd2 0xc543738d2d0696 0x18943ea86a9058a)))) (q (q (q (w 0x22340b2886d03ce 0x22346af81eb127e 0xdd618a837483d7 0x2eaa446c4af0ccd) (w 0xff429548918b72 0x18d430285049a0b 0x2d1a696c55b0b62 0x2d946a24b478ab6)) (q (w 0x206c0f38ac10e06 0x220c0b2886d05ea 0xdf20b2cd450f1e 0x15c11241e7851a) (w 0x21b62198b549037 0x28220b2c16503d5 0x12ac39f41eb851a 0x220e18a82c48e7f))) (q (q (w 0x10cc2944d3f8d52 0x275e19f89d69a83 0x185a6a2c31506f9 0x1d7c2e3816f0ca6) (w 0x1d7e30c89b28b8f 0x30ca6a3c2a7182d 0x19245f545d18ba2 0x30ce17882dc97d7)) (q (w 0xb267cc42719f1 0x76c4f1402d8c3a 0x28ce30e8a3293c7 0x33ba06bc0d901ad) (w 0x8044e24cef8992 0x104402e8c089aa7 0x3c41d683b3082e 0x14bc4fd4c0982ca))))))) (q (q (q (q (q (q (w 0x288e0358a229abf 0x1f2a6b0cd311abd 0x13c43404d6381a2 0x284a6b6c6030b7a) (w 0x9ac17d80c50272 0xba411182c9058a 0x1c4c37386a9147a 0x284e0b28211055a)) (q (w 0x284c11182490589 0x84415686e70d52 0x8042978c848493 0x92400c82c89427) (w 0x321604d82ad0d52 0x35be642878f0a6d 0x14bc1088a13044a 0x35d65f2856b0402))) (q (q (w 0x8945f2856b1add 0x16b26b7c52f0422 0x94437987ad0af6 0xe541cb82fb06aa) (w 0x19d462b86570cb6 0x25ac3f2845b123e 0x11343a789e91272 0xc8a6bcc165087a)) (q (w 0x11326bdc0f101da 0x360621e8d7f946e 0x17d46c1c5fb1701 0x364610882e89b1f) (w 0x365632584a91395 0x2d9445ac8b50a6d 0x1d3c3aa89f30e72 0x3676297843d089a)))) (q (q (q (w 0x208649f89391041 0xe5c0a0895b1a5d 0x14da4adc11500d6 0x2b326cfc2c91b1a) (w 0xb92566c5f90bfe 0x150a6d1c2fb05fa 0x9bc1358acb9596 0x10742bd894884df)) (q (w 0x14bc1cb85409293 0x369e08a81409b4b 0x36ae19f84af1825 0xb9a4f6c5fb13d9) (w 0xc0824dad9a76 0xe5c22f4daf8016 0x17ec2be85329b63 0x36de222847a9b67))) (q (q (w 0x36e608c82b505d1 0x59434586b101e5 0x33fe07f8cfe8d63 0x36ee09280f702a9) (w 0x36f626884cb11bd 0x36f442d84c910d5 0x36fe2df85569b7b 0x47426e83571405)) (q (w 0x370626e89b69407 0x370e3fd81dd106d 0x370c0e881d70ff1 0x2400987c09b87) (w 0x14926e2c80d001e 0x13b423d4d059a0a 0x10b425685269b8f 0x9a413985d89b93))))) (q (q (q (q (w 0x2cbe1b18b2e84d3 0x21ea3a8c92d0ea1 0x97c5364dcb8402 0x7140cb8199050a) (w 0xf40904197838e 0x11e2536c2e705ca 0x19ea6e6c0450092 0x47417547e98fd2)) (q (w 0xef433b4dcf86ae 0x189456f87d29ba3 0x10bc214800895bf 0x375652187ca9ba7) (w 0x1da047c165011d 0x5943d7407782ca 0x2c360b28b0c8f5f 0x2345c1650d15))) (q (q (w 0x594347400182ca 0x2ea60b28ba88d1f 0x1a4234dc1650d35 0x59434b469182ca) (w 0x1bc60b286f08d2f 0x1bb2379c1650de5 0x59434a46ed82ca 0x1a8e0b286a28d2b)) (q (w 0xbfa117c165045d 0x5943bf42ff82ca 0x30d60b28c348eff 0x1c9a5ecc16517b1) (w 0x5945ea472782ca 0x23360b288cc97ab 0x2562158c1650561 0x124c283416582ca)))) (q (q (q (w 0x375e20785f292b3 0x376607a80fb118d 0x1e9a6edc6970de1 0x204a6eec5ad0d22) (w 0x11f44d64ddf883e 0x378e20e85d89bc3 0x1eda6f2c4c90cf5 0x23940098009001e)) (q (w 0x37a634d83be9bcf 0x37ae25884a912e9 0x25d26f6cb2d06f9 0x2acc6f7c4930812) (w 0x26cc4c783e5187e 0x207454883390c3a 0x11521a1c343105a 0x37bc5e74df181ba))) (q (q (w 0x26cc4c783e51566 0x150a6f7c3390c3a 0x1c4c4f982e90bfa 0x8443ea87c91be7) (w 0x4745bc4df58c4e 0x4742658b789bef 0x37e66f783631032 0x129450f84f112e9)) (q (w 0x263c1f28df9104e 0x37e619c861d1366 0x287c24984fd12e9 0x20c4178837c9bf7) (w 0xf946fd88251bf2 0x37bc4948259131e 0x18744d9882d103a 0xbc45b84df98672)))))) (q (q (q (q (q (w 0x2dc632483390c3a 0x209c40b81d1184d 0x206441784a51b2a 0x8445cf8b3e984f) (w 0x102c41480bd0a5e 0x309c4ba85bd07fe 0x37e42ce8b711062 0x24a41b1825904c6)) (q (w 0x15e41a1882f1bde 0xce44c789b307ca 0xd0e40e882d0c3a 0x1994334864b0969) (w 0x2dc61568aac967f 0x11543aa8b651abd 0x22464488ab2973f 0x14aa5d3cba7105d))) (q (q (w 0x9840ce4c2788fe 0x2cdc2994def84c6 0x4ac6e68152966f 0x20f41d484789bf3) (w 0x2f4c03e80b89bf7 0x314358407d80de 0x131c26087429bfb 0x37fe21e844c898f)) (q (w 0x241431f857b1539 0x23f42b885770cca 0x37430d8a610ab6 0x2a761b7836d05a6) (w 0x10f408e8b1308a1 0x379a589c86311ae 0x11f4700c975003e 0xf341e384570902)))) (q (q (q (w 0xd8c5898e0387a2 0x2a7415580dd1212 0x23f466082d505a6 0x199431b855b120a) (w 0x15c42bb861b14c2 0x2a761b6836f0696 0x2c4e156811505cd 0x11441a587590e26)) (q (w 0x120c4ba80eb1983 0x10f41e883cd078e 0x381e52789049c0b 0x156c31588fd0cca) (w 0x15c42b985771a26 0x381446b4e098aea 0xdb470488e508fa 0x1ca2704ca9d1146))) (q (q (w 0x55c07d80f500a2 0x1ac2ac882d02b2 0x8a4424820b00ae 0x2d9437389e71496) (w 0x15ec1008a6b0f1e 0x26b42ad890511fa 0x2a744518e090c76 0xdbc2ba8573051a)) (q (w 0xb242fe89fa93cf 0x1d643aa86a916ca 0x212407789fb88aa 0x8042b88669095e) (w 0xa9c6e588fc953b 0x1b9c1148069101a 0x21de43b8201051a 0x1f2c35489a51561))))) (q (q (q (q (w 0x29dc2ac4ab18faa 0x292c10585529c13 0x1f5437385651c17 0x15d42b9828d0c52) (w 0x8a2706c9e71202 0x1a410083b7151a 0x38341538dc5083e 0xf1c1e68de7051a)) (q (w 0xa9c47e4e0d87a2 0x2a747064e0f901a 0x29fc46b4a9d86da 0xe4c64d84bf08d2) (w 0x261c2e586569c1b 0xe4c1da8e0d0c7e 0xd2c2ba85730ab2 0x279c43b89009c1b))) (q (q (w 0x242243bca9d120a 0x8041144a9d98da 0x154c029855098db 0x25d2708c5750ae6) (w 0x235c0ab843d16ea 0xe4c1d2804900a2 0x2dd61e883cd078e 0x7dc64389bf05a9)) (q (w 0x1b9c1758223022a 0x25d431387d50e26 0x82c023821902ae 0x15cc1468b750ab2) (w 0x15d41e883cd078e 0xb4a10cc9010696 0x88c2ff81f7168a 0x1c4c37389a505ca)))) (q (q (q (w 0x82c31387d50f96 0x2dd648088a3051a 0x544709c0dd1729 0x12402888d70912) (w 0x8645ba8559074a 0x24041a585750ae6 0x1f3c48242199146 0x1ca25bac9010c3a)) (q (w 0x272416b861701a6 0x2dd2069c5750aee 0x279c43b88a306de 0xdbc1b6821901a6) (w 0x34e4f388771146 0xb4a10cc237040d 0xc10cc2191c26 0x8fe1d2823e9393))) (q (q (w 0xda425f89c9190e 0x90411e866f16f6 0xd2c1e883cd078e 0x18a448c87d49393) (w 0x15cc1d285590416 0x235a48cc9010aea 0x12fc43189191bee 0x27244848c9b06c6)) (q (w 0x279c480836f0696 0x21dc45186150556 0xdb43048665120a 0x246606985710aee) (w 0x5440ac846d1c11 0x15d411e857301fe 0x1ac706446d8046 0x261c1fc82730b5a)))))))) (q (q (q (q (q (q (q (w 0xd8c3d3890916f6 0xb9c431820b17aa 0x24e45458bdd05ca 0x1f243e98713128e) (w 0x22ec31387d50f96 0x2414155853b0696 0x15dc1b686090cca 0x246439480170ae2)) (q (w 0xf341e889750572 0x34c4f38901078e 0x11d24e4c8771146 0x218c0838363153a) (w 0x1f543898bdd05ce 0x25d44e4834b0c4e 0xf441e683c708da 0x199448286150556))) (q (q (w 0x15c42bb836d0c12 0x34c15c89190e52 0x279c48088771146 0xe9c2ac40d386de) (w 0x2464069887794ee 0x15d41e6823d0ae6 0xb4c0fb854a81a7 0x1a041b4454b81fe)) (q (w 0x152c643812908d6 0x3fc0a88159020e 0x8f42b985770046 0xf441e683c70482) (w 0x24041b787ce88d7 0x15dc30e86648a97 0x12042a549198ae2 0x152e1b68919120a)))) (q (q (q (w 0x218a4e4cb951201 0x279e1b184bf1a0e 0x1ef433b853d05c9 0x326a29ec96b0c7e) (w 0x24e429e890913ce 0x18843ea87c90e26 0xb5c155843d0696 0x34c478836f1c26)) (q (w 0x2464482854b11ae 0x35e229ec90106da 0x2a7631f89e78992 0x242464d83630a0d) (w 0x247a5bac3d1079a 0x132457b8a470fe6 0x120c6f3839716ea 0xf441e683c70a7a))) (q (q (w 0xdb448c89050696 0x34c478854b11ae 0x384c10382d28a7b 0x235c29e861b1202) (w 0x23c423582370a96 0x14f61b6836f01a6 0x34c478846b0431 0xb5210cc36f06da)) (q (w 0xdbc69c454b840e 0x30641134d078a7a 0x15c1088c198c4e 0x36ec394812b02ae) (w 0x341c4808219190e 0xf1c146846b0a7a 0xdb41b783d1079a 0x56210cc0d311e2))))) (q (q (q (q (w 0x89a235c157019e 0x15c1088a3d15fe 0x2684164453d851a 0x37410089a185ce) (w 0x14f40ab8159020e 0x34c478834b055a 0x14f61b782191146 0xb22683c6190cc9)) (q (w 0x285e1568211142e 0x1c4c6fbc2111479 0x23c41a586270faa 0x10f46778b749c1b) (w 0x120c2408de711ae 0xd2c1e883cd078e 0x385621e8d7099df 0x19da4afc95f02a1))) (q (q (w 0x107c6c04e17961a 0x12046f388d700d2 0x371470689010906 0xf341e388fd054e) (w 0x86445180d307a2 0x38344804e198a7a 0x228c29e8e1919de 0x86606988f10432)) (q (w 0x383a29ec2111585 0x261c113859f00ca 0xa341b189090422 0x189c3ea86e70696) (w 0xf341e8821912ea 0x2b0e06988f1078e 0x1c4c561853d10c5 0x25d41a586270faa)))) (q (q (q (w 0xf1c1e683d10432 0x254a561c0d311e2 0x3ac6a949538c7e 0x386648c88a31c1b) (w 0xf4410c897506da 0x14f270dc3c7079a 0x387631387d50e26 0x2b0e70d8ac31209)) (q (w 0x1d424ffc59f13fd 0x365c38580eb13a2 0x24041a58a611146 0x25d41b188631586) (w 0xf1c1e683d10432 0x1d44069855e8ea3 0xd2c14689ff1212 0x15ec2e480d311e2))) (q (q (w 0x15c42bb8d068ea3 0x228c6d0854a93ff 0x24fc1728df70556 0x8dc10882270dba) (w 0x285a11bc0650696 0x186c451820101d6 0x23f41538dc5046e 0x25d41b7828d0ea2)) (q (w 0xf1c1e683d10432 0x27fc48280d311e2 0x34e1b68ac31202 0x50210cc1d30285) (w 0x1b140a0423781d6 0x152e2c1877e86db 0x15dc2b980d30d05 0x285e10882268ea3)))))) (q (q (q (q (q (w 0x285c47e80691959 0x1f2437389f317ae 0x242414686210faa 0x284c1114ac38ea2) (w 0x228c656c2110402 0x368614682f11a0f 0x380270dc28d1959 0x321c30d81e51616)) (q (w 0x38061e383cd07a2 0x36847008e1b1145 0x35e26d0cac31202 0x2ca44ff4d798c7e) (w 0x2082700c23d120a 0x1b7449f89f302c6 0x84408a8065044e 0x120c4f38de682c7))) (q (q (w 0x371469c8163105a 0x18fc5a188fd054e 0xf1c14682111c02 0x1d4448483d1079a) (w 0x2b0c48049e79b42 0xcfc25a49e793ce 0xa344f38d069587 0x8445a18e0e93cf)) (q (w 0x24644ba890502c6 0xdc470d88a305de 0x1d444848da113ce 0xf441e683c7051a) (w 0x2414594891882c7 0x27445604751847a 0x228c10082290dbe 0x279e14682f11233)))) (q (q (q (w 0x279c31b861b1231 0xdda48cc06b051a 0x34c31f8091062a 0xb124f3c6df128e) (w 0x8041568229142a 0x27fc4518315142b 0x280a5a1c9051c02 0x1f6c431893912d6)) (q (w 0xc546b980910386 0xddc31f80d307a2 0xe9c0058051009a 0x15644518e0311ae) (w 0x89c114820b0402 0x24643188b4313ce 0xa342ad88fd00d6 0x58c4788575079a))) (q (q (w 0x15cc06986831212 0x384453240918aee 0x15d42b980910aa6 0x1f4a048c16311e2) (w 0x89a0d7c627035e 0x82c531491980ca 0x1b9c2ba828d0ab2 0x58c47886270faa)) (q (w 0x25d404889010ae6 0x279e1e383cd07a2 0x383a5a1c01f1145 0x2a5a683c41d083e) (w 0x2a2c4f38d398726 0x24448086270fa6 0xf1c1e683d112ea 0x251c4d28ad08123))))) (q (q (q (q (w 0x2b467088a7693cf 0x36861a38d131bcd 0x15c42bb86190cc5 0x383e24189ac9c07) (w 0xc5430d87d91145 0x26b41bb8637120a 0x252a708c2f50906 0x380a70dc57b0c7e)) (q (w 0x386c48289ff1586 0x38446f38d070992 0x36842ad890911fa 0x15dc31389010d06) (w 0xf441e683c70ae6 0x58c47880d30aea 0x341c4bd4ac38122 0x38442bd863f1bce))) (q (q (w 0x242447e89ad120a 0xbd46d0855b0902 0x15cc2bb828d0d06 0x321c04880d30aea) (w 0x23c41e383cd07a2 0x189c4804e0382c6 0x31b2561cac31c06 0xa9c6e2828d00d2)) (q (w 0x38461e383cd07a2 0x15d42b9828d1c15 0x1f54373816311e2 0x8041624e0b9586) (w 0x382c70885649c37 0x382e56187d50dce 0x1f2c4d28dff1c05 0x24226ffce0b1586)))) (q (q (q (w 0x15cc2bb8a030d06 0x2b4656885529407 0x380e07b80ff0e51 0x382e028804d0395) (w 0x54407e80f702fd 0x71c0e5809f016a 0xf441e68241047a 0x27e04882ef01a6)) (q (w 0x11a45b38dbb0711 0xbbc4438129013e 0x27e1e683a70122 0x27e04f8dff1145) (w 0x1f2449c896b1405 0x218c06988d71586 0x12ec292409f813e 0x2d9c19c833708e2))) (q (q (w 0x11fc6dd838908da 0x27c1e883c7110e 0x228c177816311e2 0xeb204fc0911bfe) (w 0xe4c04f88e51a0e 0x27e56187d31516 0x25dc25f8e0b10c5 0x2b0c3e4893914fe)) (q (w 0xe9446b839301a6 0x27e0b188f1013e 0x1f2a05ac04f14ed 0x37456180d395de) (w 0x29dc027804702a2 0x37fc45182ef0ab2 0x2442ba823d0ae6 0x24604f816311e2))))))) (q (q (q (q (q (q (w 0xb9204fc04f1681 0x1f24389896b0d42 0x140434441638faa 0x9341288534874f) (w 0x11b6094815088d3 0x11c62b985770e39 0x9e0cd80270331 0xb9229ac3971675)) (q (w 0x1a8638989f3187a 0x14d238ec06b0451 0x1eb229ac93913e6 0x168c3bf47ad8de6) (w 0x15cc1b5868292ef 0x23c2501c57713fe 0x1bf44f98bd715a2 0x21240728201059a))) (q (q (w 0xbd419f88a3105a 0x23f42ba823d1c02 0x15c42b980910bda 0x280c48489ff062a) (w 0x27d46ba4a03920a 0x29de1008d2b13eb 0x15d411e857315a1 0x29de2bd8a769587)) (q (w 0x23c2568c9f317c9 0xbc44518ac314ee 0x15dc27a86809587 0x18fc32c4b3b8ae6) (w 0x23f45618a029683 0x15c42b980910bda 0x23c4677837a9407 0xf441e683c71b42)))) (q (q (q (w 0x2442f688fd0aea 0x280c31d85710ae6 0x280c57689049587 0x3ac6a2870095db) (w 0x280c0488a611146 0x1c06561882d15da 0xf441e384830969 0xf1c5dc882c878f)) (q (w 0x3bc166870513d2 0xc5442486370402 0x15dc2b88663067e 0x27fc19c88a30c32) (w 0xf1e21e8b62859b 0x11341e8cd8f1695 0x15ec6cc88d7087a 0x280e380855b11fa))) (q (q (w 0x7c561c457090d 0x1f62576c82d0a16 0x2bb44518b639a8a 0x23f404886371406) (w 0xb3448287010ab6 0x2bb614b818a9407 0x27cc5f78af71211 0x10f4226874f1272)) (q (w 0x15dc6cc88d7072e 0x2dd43414af78a5e 0x2dd62b985771212 0x1ccc4b5815f06f5) (w 0x17bc1cb840f18ba 0x2442b8857311fa 0x86c2a1415f8992 0x1fbc49687951a56))))) (q (q (q (q (w 0x167c5878ad70fda 0x18fc264815f0af6 0x14bc285845716ea 0x1e5619b884882bf) (w 0x1c2c5df88a31792 0x7545ee810f1286 0xd2c30b88630556 0x326c34184650a02)) (q (w 0x15d42b985771212 0x2bdc416815f11ae 0x241450188f10c6e 0x10746754465859a) (w 0x24b46af49438af6 0x301400f87351146 0x250c47e85ef081e 0x2bdc416815f08ca))) (q (q (w 0x241404885710ae6 0x57e50188f1059a 0x1f8c4f987891961 0x119629787db0fc2) (w 0x1c042ad8a4f11f9 0x153e2a78df69407 0x92256bc34b1abe 0x1e3c3c280f113e6)) (q (w 0x159c6af8201173e 0x280c478852f1176 0x24140af861b1146 0x2c44424415f859a) (w 0xdf4451811d066e 0x1a0c59d8e0510c6 0x2442b985771212 0x120c416806b087a)))) (q (q (q (w 0x228c59887948493 0xdec1be8e05062a 0x2c2c46b80910492 0x241431b8483105a) (w 0x9260af88e5059a 0x2442ad8b6311f9 0x228c16689050e02 0x1bda3cac2490c36)) (q (w 0x8044068a0380d2 0x15cc47e85ef0866 0xdea406c0910ae2 0x153c6954af78122) (w 0x15ec57b834b0402 0x228c3ca88f1101a 0x57c47282490c36 0x143a0afc2cd120a))) (q (q (w 0x2f5a124c41d0992 0x2a6c22642cd93e6 0x1e561cb87ae8a9f 0x1ebe0948b671079) (w 0x12fc47281d51239 0x43c17888a31936 0xbd4416836310c6 0x15dc0af89090d06)) (q (w 0x3354589480d8ae6 0x43c406847111ae 0xd8c451882d10c6 0x326c25f82f105ea) (w 0x57c48486830696 0x1a9a406c5730aee 0x228c509c2111426 0x23c4035815f05e2)))))) (q (q (q (q (q (w 0x20b438088fd0ab6 0x76c61287049537 0xcfc18a8849058a 0xab454d882d13fe) (w 0x57c17888a30402 0xbc44518a9b1c0e 0x34fc4ff4af782be 0x29dc5eb89050f36)) (q (w 0x228c10082ad101a 0x2ee253bc15f05e2 0x2124162870513d2 0xab44ff833f062a) (w 0x57c17888a30402 0x18fc49f8a2a93ff 0x5c41e4a2b901a 0x235c37884ef0d2e))) (q (q (w 0x2c4c107820d020e 0x28ac51e82e7183e 0xc741bc834b06d2 0x24143ec83150632) (w 0x23c457b88e513fe 0x90411e888714ee 0x18c404888bb0ace 0x2a6c416866f0e02)) (q (w 0xbc445182ad101a 0x1341d4470182be 0x57c17a8700809b 0x2404618882c82bf) (w 0x15cc2f7840f02be 0x1c06048857111fa 0x1bb2406c40f1809 0x2a2c1db488797aa)))) (q (q (q (w 0x4fa47ec6270fa6 0x31ac1da49ff8216 0x2dca515c3930c4a 0x57c4808a77862a) (w 0xabe15782c49537 0x2bde26685a90ce9 0x5023a5c74b0849 0x80c29b4b1381be)) (q (w 0x2cee20b85189663 0x24ba5b1cbd5027d 0xcfc4248b7581ca 0x1d444518e19062a) (w 0x2fbe0af89010caa 0x2aaa612c20f0d35 0x2fbc482863f128e 0x18a43ea86a90f96))) (q (q (w 0x57c480882d0e02 0x2fbe5b989048e03 0x144a618c5a50bb1 0x83c3484c3d9356) (w 0xd2c3414c6b8dda 0x235c2b9857712c2 0x20b431487c908e2 0x240447287011212)) (q (w 0xd2c3434cb182be 0x12fc38089090ae6 0x12fc3808c9a99ab 0x4dc5ca4cb19962) (w 0xe9c46b4b7996f2 0x144c0ea886316f2 0x57c48085730aee 0x240431487d31356))))) (q (q (q (q (w 0x36d443143a782be 0x1c0448483a706c6 0x20b431487d31356 0xe9e0af89011962) (w 0xd8c3444b7999aa 0x15cc2bb84cb10c6 0x365c5a14b95897e 0x2e54344836310c6)) (q (w 0x15dc1d384bf16f2 0x1c4c38089090ae6 0x32c441686290faa 0x1bb21d3c15f1202) (w 0x18fc58747018b4e 0x2d0e2978744905b 0xdca5bccbd505cd 0x18fc048834b0e76))) (q (q (w 0x21da39dc3a705de 0x15d41e6823d0ae6 0x5440248cfa879b 0x24042ba85731c26) (w 0x21de1d382ef02be 0x2e560af8e131201 0xf3622b88770799 0xf3447883970765)) (q (w 0xe9c177815100ae 0x16243bf43cd972a 0xdf418a8659198e 0xbac2fe82b304e6) (w 0x134c1e6810705ce 0x1cec5bd867707f2 0x18fc04888bb0ace 0x2a2c49687d50e26)))) (q (q (q (w 0x25ac1d382ef0fa6 0x188c3e589470f92 0xf363a8815f1202 0x12fc277892110c5) (w 0x2d9c6e687288e77 0xdea43bc3a702ae 0x1cec43b812906d2 0xf3446b847f1b76)) (q (w 0x188c3e4896b05de 0x244120823d0ea2 0x57c480866f074e 0x1cee2578d76879b) (w 0x240243bc15f1391 0x228c156815f1046 0x181c4d84823879a 0xde433283691363))) (q (q (w 0x21dc46b8823062a 0x15dc39d884901de 0x2442b88241047a 0xe9c1e688a30cde) (w 0x1f543548e1a8483 0x208e15686230ae3 0x21de451815f1202 0x27260af8e151201)) (q (w 0x15c3788bf30451 0x38c07881530d2e 0x22ec2b380dd0586 0x1f543738713074e) (w 0x240431187c912d6 0xd5c4314b9582be 0xe9c083812905ce 0x54c107881a97e7))))))))) (q (q (q (q (q (q (q (q (w 0xe9c06e82c3172a 0x240431187d50dce 0x1aa410089b502be 0xab45f983a708fe) (w 0x228c31187d50e26 0xc640af8901079a 0x272446b865b063a 0x18fc31187cb128e)) (q (w 0xf344518241120a 0x9060af890111ca 0x235a161c4330bdd 0x90448489c908e2) (w 0x17d42a1424191ca 0x29f21e6c59f161e 0xed2238c34b0122 0x84429a43b580d2))) (q (q (w 0x239608f86909037 0x150e13882750a85 0x241653680010d6d 0x1a2428081d110c5) (w 0x2a6c42489090a26 0x26ac1b98b29066e 0x15cc2bb86290fa6 0x57c4808091047a)) (q (w 0xbbc4e488d70482 0x208c451423d874e 0xd2c0af8901047a 0x218e5d08558847b) (w 0x15cc105821111e2 0x196c3a849b58aea 0x1f5438982e50bf2 0x54254dc7cb128e)))) (q (q (q (w 0x15c2ac83a51c06 0x82c10889b511e2 0x8f42ba85731536 0x1f4c54583a705de) (w 0x235c0af89010c52 0x16243784a9b9392 0x1d4400b86970cb2 0xacc15a820d041e)) (q (w 0xb9c1de82eb0e52 0x4ac0928713128e 0x2a6c3ea87cb020e 0x235c45d85670c52) (w 0x24041d3823d1392 0x339a11ec87702be 0x1d4232cc62903a2 0x57c48082ef0f9e))) (q (q (w 0x3745564729874e 0x189c3ea86a9055a 0x21de20e850e8ea3 0x302211ec4710479) (w 0x8742ac89c50726 0x37dc10589b511e2 0x159c2b9823d147a 0x1f5438988bb0aea)) (q (w 0x1f4c54587cb134a 0x57c48082410c4e 0x89211ec7291146 0x11c6100852f190a) (w 0x12fc2b985770d11 0x2441bc4567847a 0x38c26889048123 0x18c10e82c91936))))) (q (q (q (q (w 0xd2c51e820f136a 0x27241d381351176 0x1c4c156823d097e 0x1f4c54587d50d52) (w 0x57c48082410c4e 0xc5419f8bee847b 0x8f42b380911212 0x1ca4451815f1202)) (q (w 0x21240778b708123 0x189c3ea86a90122 0x57c48087291146 0x57e07886908123) (w 0x32d211ec11f0d35 0x136422d824187ee 0x13663248a00874f 0xd622b3c0590281))) (q (q (w 0xce401643598e4a 0xc94117871e8ae7 0x320419d8bae8aeb 0x1c9617b83768aef) (w 0x20d440b84d91065 0x1bc226cc81f104e 0xce41be47298566 0x20cc1a188349093)) (q (w 0x6462f4343903e 0x6400e82289147 0x15bc2b687bc9177 0xa3e14786ec91af) (w 0xd42424c2ef1091 0x94419243518c8e 0xc9649685390f8a 0x253a478c34f1a15)))) (q (q (q (w 0x1d0a480c2ad03f2 0xbec33c49098c8a 0xa4437646478c8e 0xa4c14749b5852a) (w 0xa4e18c82ae851f 0xabe17283030f79 0x195a181c2ef02a1 0xd8c57549c98bf2)) (q (w 0x2a6e44f88a510aa 0x211a5cac2ef05a5 0x89a5f7c8e3095e 0x19cc2a34bf380ae) (w 0x1a0a2a3c2111bee 0x46460e4c5f8b62 0xbbc5918376983b 0x2444944c818122))) (q (q (w 0x90e04882429253 0x2a524c1c0911305 0x24455b4a958122 0xcce0488332956f) (w 0x2af256cc09115b1 0x2445964abd8122 0x2a0e0488a82965b 0x273a5a8c09116a1)) (q (w 0x2445b649cf8122 0x2e960488ba496db 0x28a25d5c0911755 0x2445da4a298122) (w 0x2ae60488ab8976b 0x2f42004c0910011 0x2445834bd18122 0x273604889cc960f)))))) (q (q (q (q (q (w 0x3a5e9c09117a5 0x244009400f8122 0x1ff604887fc8027 0x9b2367c0910d9d) (w 0x244519426d8122 0x64e04881929467 0x2c8a61fc091187d 0x24467c4b238122)) (q (w 0xa2e048828a990b 0x1bba64bc091192d 0x24454846ef8122 0x326e0488cf09523) (w 0x34ca658c0911a45 0x24468b4cd58122 0x33be0488d2099cf 0x2be2678c0911a35))) (q (q (w 0x2446e94af98122 0x65e048819699f3 0x1f267dc0911bd9 0x244448407d8122) (w 0x22461238c348123 0xaba683c2b30f79 0x77428c42af8566 0xdec13e8abc9a17)) (q (w 0xdda68bc2ef1902 0x190c6834d1b866e 0x34860c2865e9a0f 0x1efa691c28d0445) (w 0x2cd432f4d338012 0x1a543d94b35969a 0x35d664e8bd09a7f 0x1daa6c7c3390c3a)))) (q (q (q (w 0x3c3cf4da18026 0x2cd26dac0090026 0x15ec31087cb128e 0xfd41f883ac966b) (w 0x37b619a89289ba7 0x4c6ffc00f1a65 0x187464782dc9c03 0x380e6778854991f)) (q (w 0x1a6a018c07b0061 0x3c6d04e0581c2 0x3ac44e4da18012 0xd9c6ad4e07904e) (w 0x205c077881e9ab7 0x16743434e0b9532 0x384e6ad8bb49c23 0x90a70cc57b0a71))) (q (q (w 0x6740cc808102da 0x10143404e1f8666 0x2acc2048506880b 0x3c00a4e21979e) (w 0x1d02711c0090026 0xce45b547418c82 0x3a434d4b6b8c3a 0x169c33b4e2581be)) (q (w 0x13a42798e009c4f 0x38ae06e81509c53 0xde2716c4270a4d 0x267c5cc4e2f992e) (w 0x22242aa499f9b62 0x213407388309113 0x214407388349c63 0x210c07388269c67))))) (q (q (q (q (w 0x20dc07388189c6b 0x38e60e888669c6f 0x9d471dc2511a7d 0x38fe29685549c7b) (w 0x39060918127118d 0x1f1a721c5b50aa5 0x10bc3e34e45894e 0x1c1c5de4e478852)) (q (w 0x347c6974bbd8486 0x34be219852a9a3f 0x38b2724c4f30f8d 0xf742934e4b89e6) (w 0x13ee27d87c69c9b 0x2cca2a7c54f0cb5 0x16643af4b339996 0x332c29b475f97d6))) (q (q (w 0x39464d3844c9c9f 0x394e22689a70491 0x19da1b6c36d0ec9 0x233470b4e558bf2) (w 0x152e2c0854a9c2f 0x4a091c1230f7d 0x113272bc4a7095a 0x17d45574b4b9696)) (q (w 0x15ec2268b4b13d2 0x266e4cd8854955f 0x19da72cc33f1075 0x5bc3e34e5b84e6) (w 0x176c1f985d49cbb 0x2ec65d881429cbf 0x287a5dacc111769 0x12b47224c118b7a)))) (q (q (q (w 0x139c27887c69c8b 0x13ee28184fa9cc3 0x2ada51cc1d91471 0x398e596833b0b72) (w 0x266e25f84cb1335 0x129c72b87fd1a65 0x395c6ff47fd895a 0x12ac7004d33894e)) (q (w 0x3746944dff894a 0x399e2ce85569ccb 0xa260e582890d11 0xeb2734c16b118d) (w 0x9c43934e6b8e6a 0x1462736c2e90e4f 0x2aea737c1df0846 0x269c287436586ca))) (q (q (w 0x10b429549a7889e 0x39ce0e988109ce3 0x1d6273ac4ad12e9 0x15e46eb4a8f951e) (w 0x399e1c98e669baf 0x154a3efc7df1245 0x71a73bc59d0a5a 0x17f41654e799cba)) (q (w 0x12ac3e342cb93c2 0x27641654e7b894a 0xe7431c42cb88a2 0xd2c53e4215842a) (w 0xbec1268574873b 0x276624185288aeb 0x36c273ec43d14b9 0x214252ec43d14ba))))))) (q (q (q (q (q (q (w 0x167450f4db181de 0x1e4c53f8da5097e 0xe5c21e80d10eba 0x41c39a895e9b4b) (w 0xe5c21e8a5d01a2 0x39fe075898a92bf 0x39fc25f8cc10d09 0x3306075843d0c92)) (q (w 0x1172480c1ff1201 0x2bfc6fb4a899512 0x852740c34b044e 0x30241644215823e) (w 0x36e410a834f1202 0x269439c82111bee 0x1d743b087130d52 0xab421e8a350eca))) (q (q (w 0x151c22d4215872e 0x151e49f893913e6 0x15c42181eb044d 0x3bc06e8e2b1a7a) (w 0x302613c89cc83d7 0xcfc2578a9506ee 0x20747038819102e 0x1d3c22780ef03d6)) (q (w 0x292408385470dba 0xe5c10a82110c72 0xaf404d8619087a 0x10f46c441eb855a) (w 0x223236ec2ad042b 0x2aa41144a49867e 0x1d6438986e705ce 0xddc146834b089a)))) (q (q (q (w 0x210c100833f1412 0x3bc156843d1c1e 0x12bc58a8c129553 0x381c7058829067e) (w 0x186436e80dd1552 0xab46c44aa9857a 0x332666487049b73 0x34436f4e2b887a)) (q (w 0xc541be828d0452 0x54402b8e2b058a 0x80406e82ad087a 0x18642858cbf020e) (w 0x24044414e2b88ae 0x83c38986a906ee 0x2a241a5834f0eca 0x38c71587df1246))) (q (q (w 0x10f455484c90dba 0x7ae0f582ad0136 0x20ba441c6a916e1 0x121c319855b1ca6) (w 0x2aa621e84570a16 0x34142e086310aa5 0xfa4121897514ea 0x674305864b0c9a)) (q (w 0x1cec257888d1bde 0x382c19f8aa91c0e 0x207415e861901ba 0x7ae0f582f51052) (w 0x170610783990c71 0x154410583930c71 0x7ac6c44aa98aa6 0x6520f5c2ad087a))))) (q (q (q (q (w 0x1e146af40298052 0x10f40f583970a8e 0x1d7438d832483d7 0x1f7c491868b069e) (w 0x3bc156843d0b82 0xc9610080e301e2 0x394a2a3ce510a1d 0x1a45c3471b887a)) (q (w 0x381e20f8b8a96e3 0xd8c25f8cf31031 0x19243418a1f0696 0x17742de855e9c57) (w 0x37ac24386331c56 0xcfc4d98989111a 0xaf430c84571c16 0x7ac41a86dd0c92))) (q (q (w 0x17962f2826c9c57 0x15f408384c71245 0x17429c81510d22 0x360473e8b6500ae) (w 0x1134100841d0eaa 0x131e21e855b121e 0x23b4263895f11f1 0x18d407180f101ba)) (q (w 0x131e17a8e0f0c32 0x257e2bc8ccb14d5 0x16fc3414ccb9366 0x211441c8bab1252) (w 0x3946324833d067e 0x369472886191995 0x131e077843d098e 0x124c34085dd0321)))) (q (q (q (w 0x2fac4c484b50796 0x177632486191366 0x36964f085fd1b11 0x394630c843d1995) (w 0x394418a82010595 0x17a42af42cb887a 0x18d44d985dd1412 0x177617a8e0f0c32)) (q (w 0x26c71584c70db9 0x24fc15741eb83d6 0x131e5b78598855f 0x207c178881d17a1) (w 0x1ce43cb88b49c57 0x14bc3ae8761125a 0xe5c21e889d146a 0x227c2ad88a48ec3))) (q (q (w 0x1d8644e87610e36 0x28d619c88b59156 0x260a728cd9d113d 0x35d445a4e538f86) (w 0x28d430c86350c32 0xbd430c86351c1e 0x35d245ac1eb1c56 0x2dbc3af4a358672)) (q (w 0x18644d985dd1a5a 0x9f41bd45dd85ea 0x35d64948b6f8d06 0xcf419c886f1756) (w 0x19241a182f50bba 0x7ac32a88b50cde 0x22d608c892283d7 0x276e07789db14ad)))))) (q (q (q (q (q (w 0x29ca43fc87f1915 0x45473f4a5783be 0x19340b389cc9c1f 0xde45e9829b0542) (w 0xbc4707876082cf 0x115c24389ad0c66 0x142c0f581350c32 0x2f4c1bc47618992)) (q (w 0x39f61788cbe9c57 0x39f444f81151279 0x39fe285813508ae 0x85251ac2f11469) (w 0x248a10ac2ad01d6 0xbc45e8436d86da 0x3a1617889ac9d07 0x390a743c89d090e))) (q (q (w 0x304c6f7824314ea 0x12bc39d860b0c9a 0x21bc54c833f111a 0x37430c82f10c62) (w 0x3a266d58a98911b 0x2c5407380dd191e 0x3a22446c619111a 0x26b431982f10ab6)) (q (w 0x223606e8619111a 0x45403583af12cd 0x267a446c88d075f 0x267e44f8211022a) (w 0x267c17883391665 0x227a4cfc0dd087a 0x22344cf8a3512b6 0x186421e84571d0e)))) (q (q (q (w 0x7ac3b08215026a 0x223610a81ea8ec3 0x137626e83570fbd 0xafa4adc1151981) (w 0x183c32488ab0672 0x17241b18166933f 0x59e4378a9b10aa 0x24a402b840f1185)) (q (w 0x38840a1851106de 0x1ffc0b3819f03aa 0x24e4362877714ae 0x2a6422e84a90eca) (w 0xbc4455899b10de 0x454285843d08ae 0x267c30c86670cca 0x115c29d8cbf01ba))) (q (q (w 0x59e28581350c32 0xbc4455899b1cfd 0x59c30c80dd133e 0x32fc0f58761111a) (w 0x7ac09a861908ae 0xce454c41678a16 0x59e0f58167067e 0x230e45588951d05)) (q (w 0x115c73e899b1315 0x230c324850b0c32 0x22343b0813502ce 0x29220b3c1eb022a) (w 0x2a641d7499f8c32 0x28d4324889d133e 0x1d840f586191186 0x315a0b3c88d02ce))))) (q (q (q (q (w 0x13244918a470fe6 0xddc12c892883d7 0x96619f8a091366 0x96442380ef0595) (w 0x59c30c888505ea 0x228419c85dc84b3 0x7ac483825984b2 0x256c41542cb82ce)) (q (w 0x59c16581eb120e 0x7ac73e88a083d7 0x59c30c84570596 0xb0411441eb8a16) (w 0x1fd43f686e70e8e 0xa341a580570cfa 0xcfc504837702a2 0x15bc06e80ef108e))) (q (q (w 0xbd4694856d0ad6 0x13242b68569087a 0xb2e08a882a8583 0x7ac08381670582) (w 0x10f47328b328583 0xbc419c856d0ad2 0xb060b382c11142 0x241c08a82591055)) (q (w 0x7ae0b381eb0582 0x2b0212cc48314b5 0x1bf4385814118ce 0xab446b87470d7a) (w 0x10f4075856d0ade 0xb2a160c2591056 0x2fbc5b542cb84b2 0xbc469480dd01ce)))) (q (q (q (w 0x20ac2b68569087a 0x22822b6c8e304b2 0x238c165856d0582 0x24a20b3c16703d6) (w 0x178455441eb8b1e 0x11a4326852d0cca 0x1a5c1628c970de2 0x38c354892d06f2)) (q (w 0xd3c1aa820f01e2 0x262c3b2875d0696 0x132449187df1512 0xb0610082ad087a) (w 0x7ae57581eb1365 0xb2e1d9893b14fd 0x1f1c29685b30aa1 0xe4c36784a91c9e))) (q (q (w 0x41c0a980570596 0x142c26482c1090a 0x275c06e820108ae 0x213419f81eb1226) (w 0x229c21e8db901de 0xb0670a888f05de 0x192c3e384031c59 0x23a425786670d9e)) (q (w 0x213419f89d70582 0x26c21e8db901de 0x20c417788a7111e 0xd2c25042c19c2a) (w 0x132425487df1aee 0x16c42d989130f8e 0x275c19f843d1552 0xde41898c968597)))))))) (q (q (q (q (q (q (q (w 0x2dfc55a8c8a8807 0x1214083815300ae 0xab422b850b0596 0x36e4077884d01ba) (w 0x385417788a7087a 0x11742ef87488597 0x392c72e44a19552 0x24e4250811d10ce)) (q (w 0x6642bc8a6b0f0a 0xb2c47484af0e76 0x3bc426833f13ae 0xb043028db901ba) (w 0xbbc45382ad087a 0x29aa160ce151062 0x1b9c5b28229186e 0x36043ac8755082e))) (q (q (w 0x59402b87a3089a 0xc94083811f02a6 0x115c28584c9090a 0x10f46dc80dd0402) (w 0x12fc67988668597 0x149c1a58983064b 0x17a42c785e706f2 0xcfc44784af0e76)) (q (w 0xd2c1b183248943 0x244c3248aeb1ace 0x213425088e90596 0x17241608db901de) (w 0x229c04d8655087a 0x59c70a883105de 0x54c0838aa88583 0x36043e380570b7a)))) (q (q (q (w 0x332c25484b10c0a 0x1c6c06e89131826 0xcfc2428db9083a 0x115c28589db109a) (w 0x229c10082ad087a 0xb2e70a890b05de 0x2132192c3c70591 0x36e406e80ef1b56)) (q (w 0x229c21e82cb11d2 0x159470a883105de 0x59c70a88f50582 0xb2e08e84dc8583) (w 0xb9a1e3cbd1114d 0x15c083822915fe 0x5640aa828d0696 0x213419f8a0906ee))) (q (q (w 0xab46c489db01ba 0x142c2428e15087a 0x20c41e3820108ae 0xb040b38e15111e) (w 0x6641858c96878f 0x282425783771826 0x374077884d067e 0x23a45e888a71b72)) (q (w 0x3854447843d078e 0xb2a160c2c102ce 0x82413243c7855a 0x9962ce85ec8413) (w 0x2aca250c1650e61 0x1de428744dd8b7e 0x59c70a88fe8adb 0x3bc5cf42c18582))))) (q (q (q (q (w 0x1a343cb8d6e8adf 0x355a2eec2010e1e 0xc54077843d055a 0x63c03c80768bbf) (w 0x1e66ce82c080ef 0x13720c7c2bd05ed 0xb065d5833d1252 0x143425f852911d1)) (q (w 0x50c6028923081e 0x34435f87350eba 0x4d422b8489087a 0x1e40b3811500d6) (w 0x163c12140799c2a 0x5bc04487c682cf 0x19aa044c199033a 0x399a26ec64b0952))) (q (q (w 0x1c3468145e18416 0x2a345dd45e99bee 0x1c362d089768cd7 0x112a3a4c1f90589) (w 0x89a06cc0d9093e 0x47c2e0444b80ba 0x127e30c8bea823f 0x2ea22e0c4f71b6d)) (q (w 0x26c358475d8706 0x1d8604d8dfc8d63 0x1d7a3d1cad91779 0x1c03e475f8c32) (w 0x1ebe27787ae80fb 0x1c322a5c5690a95 0x84c137470d8ad6 0x9be1b185768427)))) (q (q (q (w 0x1eba2bbc2011add 0xcfc73147af88fe 0x22360358da68fbf 0x199c334864d02cd) (w 0x1a342bb41678666 0x131c332433393e6 0x15de2748e48898f 0x230e3ac86a10e9d)) (q (w 0x1af246bcc0d0a89 0x1eb42d746ab8d56 0x1eb6322877e8b5f 0x45468f85fd0c71) (w 0x207407388389277 0x18741988abe9073 0x19ae33582288663 0x22aa0a9c06f02a5))) (q (q (w 0x3bc422495b9b62 0x12bc59c4977913e 0x10b42bb499f868a 0x363a4edc52b0a4a) (w 0x15dc2934a3585de 0x2a6e0b581949493 0x2aa641480e71089 0x199a55ac01310b1)) (q (w 0x48a57fc60b0c0a 0x139c3564123824e 0xde414d89cc962b 0x297e0358a5e939b) (w 0x1ac599cc590289 0x59c14e83789673 0x2640e54b6b867e 0x176a5d4c4f316ff)))))) (q (q (q (q (q (w 0xdf25dec24f048e 0x90a5f7c3771812 0x19142484c0984f2 0x30de15385f08923) (w 0x1ffa62bc33f17dd 0x1e1c4c14c5983b2 0x5cc0094c6786de 0x323e221845c82e7)) (q (w 0x176c2ec85850e01 0x16163a189b50832 0x1c061aa820d1479 0x32fe14b8069044d) (w 0x386a641c6f31905 0xbd441a4cc1855a 0x7ae16081ea9997 0x352a68fc3fd0bdd))) (q (q (w 0x2022694c2ad0422 0x110c1df4d57883e 0x8c411a83689adf 0xcf449480909aef) (w 0xba42fd88d68123 0x24ec2ff86398c72 0xbac6068be491af 0x2f3c50f834b0b3a)) (q (w 0x139c6b3493b8422 0x2e661088b989b13 0x35a26bec3631af9 0x7645394d6986c2) (w 0xe5c08a88d694e7 0x170c6b448d78422 0x72406a817e8b87 0x244401417f8396)))) (q (q (q (w 0x2fca401c6491312 0x13c46084989851a 0x304606e8c1297e7 0x11c6373821108e1) (w 0x1dfa6b4c29d1755 0x97c0104d8f84e6 0xe0c22d4021817a 0xce472c445b8702)) (q (w 0x36c61468c069b4f 0x37d264ecc9d10dd 0x1b40a84db78b3e 0x37f60318bba9b73) (w 0x8f622d88b50479 0x239222dc2030445 0x10b44ba41198232 0x23962788b14916b))) (q (q (w 0x2f23c8c7910f91 0x12642594b1587d2 0x6541ed85211c43 0x2782724c0c1033a) (w 0x27861008d9f0bfe 0x1da23c5c78b0c45 0x367e00780090026 0x11ca725c4811359)) (q (w 0x12ac6cf4e4f8c0e 0x8346354d9f894a 0x17562bd85d498d7 0x29e62a98a790aa1) (w 0x2e9472cc329192d 0x24425d2cbb316a2 0x397643380791432 0x2772731c4f519dd))))) (q (q (q (q (w 0x9fc13b4e6583fe 0x9fe252852484ef 0xea2733c10f1a69 0x41c0a04e7d95c6) (w 0x3a0e0ec8b329cff 0x3a1e2c7833d0cd1 0x236a744c0791135 0x99c03b4e8b80f2)) (q (w 0x86203bc3151756 0x1e443c421980ca 0x3a3e03c8c869d1b 0x416082807102b1) (w 0x156213bc2770169 0x3a4e2398e918c22 0x3a564538b9f11e9 0x3a5474bc0d30c4d))) (q (q (w 0x34ee69d8a3c9d2b 0x229274cc0dd1d29 0x256c50988a71b6e 0x56402b8e9512ee) (w 0x9dc7498a1f1d32 0x13ac29483fb07fe 0x494082800916b2 0x378467681070256)) (q (w 0x129425784ab08fe 0x542b7879e820b 0x9de092812b0f7e 0x256e1fd800f0751) (w 0x8443ea83571605 0x36d431382ad140e 0x39ec6ff800917ea 0x25de08384a50956)))) (q (q (q (w 0x189c4858cbf1021 0x1c3c49f868d0f92 0x2c0e156821105d2 0x23e431383571b59) (w 0xab458188f510be 0x22946db889e9607 0x2d6458188ab114e 0x4a408382f512ee)) (q (w 0x1294294895b08f2 0x1712581c47f0956 0xdac1ff8607144e 0x287c239892906c2) (w 0x14a44ad8b03179e 0x41425284ab08fe 0x25dc0388994944f 0x13b400780130012))) (q (q (w 0x12ac23f8a2709d6 0x41417a84a5095e 0x1c4c61c8bf492ef 0x1f540838a0709da) (w 0xab4313899508e6 0x2403883890716 0x39ec6ff800f0026 0x129425784ab08fe)) (q (w 0x352a503c10505ea 0x1b2c03b4a27855a 0x219c07781cf058e 0x289c47f884d1022) (w 0xbaa03bc315055a 0x229c42a83570612 0x29d404d80771156 0x4a4749820b016a))))))) (q (q (q (q (q (w 0x14a423c83ff020e 0xfb427583a117e6 0x41417a8977140e 0x330203bc47f095e) (w 0x2e2c6e24309862a 0x1aa454583090e7e 0x341431387d50fa6 0x18646cc4309881e)) (q (w 0x242c14b8a148d97 0x1cfc2168069062a 0x1b2c18487c71022 0x14942728d05184e) (w 0x93c3d6430988fe 0x8a41a886790b4a 0x1b9c4b588b30fd2 0x1f543e48267052e))) (q (q (w 0x1a43138bab114a 0xf5439f842d06ae 0x229c70088550ffe 0x13bc18488a11156) (w 0x103c25f84e509da 0x1dc61385251a0a 0x1de365847f0136 0x309c4378e01085e)) (q (w 0x11fc29284e51a0a 0x82c4b58bac8f5b 0x17a40b187c91b6a 0xe3442c862706ae) (w 0x4c5fa83d30712 0x10bc67c86ad001e 0x1eb41848d2f1c8e 0x12fc27284ed09de)))) (q (q (q (w 0x11fc61385251a0a 0xe2c23943098d96 0x4c1e985e98712 0x10a428e8cf9001e) (w 0x1eb625284ab08fe 0x83c08b8317129d 0x7e451e82e7125e 0x2ac438986a903fe)) (q (w 0x3bc1ab86270faa 0x388c5fa8859055a 0x367c00780130012 0x2d5427584ed1cf6) (w 0x1b2c23f809b0a52 0xc5e25284af0956 0xffc50f8e931605 0x4140f883d307f6))) (q (q (w 0x11fc28e87ad00ee 0x1de18484a50956 0x14a418b84eb1bfd 0x1de23f830900ee) (w 0x1da082c4eb1b0d 0x139413f4077946a 0xc260838db684ff 0x11dc18bc4ef0261)) (q (w 0x2f844df86628a3b 0x11dc24d85088f5b 0xc7c5ba449b88f2 0x253e2768bce8a13) (w 0x260a4bbc2f5114d 0x8ec1544a07867a 0xc743a44a27846a 0x1f846988ad48e93))))) (q (q (w 0x120c5b44a3599ae 0x196c320854a9563 0x302c48a46418636 0x278652989e095ab) (w 0x294e0f881f50aa9 0x2c0e27e84f71c01 0x15625bacde11d19 0x2e625d5c1f503e2)) (q (w 0x11fc2944bad981a 0x7c4006888897eb 0x1dbc270488983ea 0x30362768a1e8edf) (w 0xab407180f11209 0x120b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(15,99512312578073),(16,62871669742819887648219278),(17,846777897163235461),(19,990895282651873413),(20,6936718951975306297477),(22,1139531664621764789),(24,59243416400319521383055493),(29,9372080983420290474079),(38,126457663250575),(59,139103322169497),(60,2072663),(62,6862968002277859770501),(67,544759511306613043529272934533),(68,5030582337589516297595148469174392),(71,389300641935207681905832873525591345864708),(72,1148557009375174818),(73,9150287688074652753928),(77,67),(78,8301967182757513912470),(79,972878685790216327),(82,2287567419519688425480),(90,11678310551),(93,7674534665130284777605),(99,3416301),(100,195721459277922),(101,10404368998033204142103),(102,186918520389651),(104,3416146),(105,3088404),(107,1148539965200294043),(108,14363025563),(109,968373436022988947),(130,1013428677844263057),(132,1261025489930362899),(140,1787976885251268612),(143,47834259144711),(145,6641544022998964535348),(156,1612345298024325127),(158,15975024496765919461384),(169,7969682573058819367045),(174,1071983720075149383),(175,14647012061239258005510),(176,1085497266528518319),(177,1697926884815781926),(178,1842008535035191302),(179,76473561187221733714968733),(184,170434436251698),(185,75566055071188231870718099),(189,391858252255797256),(190,2597141),(191,67103426624814251014062222),(197,4686036006805302804528),(199,136351858229301),(200,9408965509455546138830),(201,40047476325349842108685269237264162951),(203,549711874340248885204465402004),(215,8120746009),(216,132503903371409),(219,6936682921528617214085),(242,136903627546777),(243,12617973809),(244,999917328870719511),(245,9408979022454189777058),(246,163284725284900),(259,11544076420),(260,71333560143779537659986052),(265,1612459097813557295),(266,5838905369),(268,1261024939771871249),(278,196819493986351),(279,1806001728584532012),(283,1261037034399776776),(286,15090976935049859096580),(287,8523395679382683246727),(288,14093884498192559104071),(289,102266259734690),(292,1585336895406874711),(293,1711563579859542061),(300,139104932864153),(306,1085497268139065455),(308,1657386790648406055),(310,1148550412103983266),(311,9408924967158731235485),(315,69521167538526577755349124),(319,1139534415481471191),(320,1121523314164293729),(324,631424986754742959875395149974),(325,828761848111423633),(327,1783483730447704081),(329,1387177408666705956),(335,8892267488468435869836),(343,1860040527677186086),(344,51177427936563469212387987540404125700),(349,102266662445202),(351,1121499673456427156),(352,1148557008704086178),(353,8892402629996791070865),(357,69824827244575),(358,227057674887271),(361,846777897163456660),(366,1139511872942522516),(383,114852565035825549130694684),(384,11437260576366824464405),(385,815235655261126792),(386,1589840493758890004),(388,680113370842407015),(391,7674768869354344947848),(392,9408961004756541431998),(393,75564874335441879278280861),(395,68010305569537258440245382),(397,208915598368797),(402,391842307995107348),(403,1148557007630352543),(408,139100771778741),(409,233673937707061),(417,684616420914790424),(419,136904768757913),(420,1135011022027219100),(424,1720444882952609823),(428,14462814841979846115358),(434,9408839379524156366998),(438,3468379712770348843016),(442,104465954111549),(447,80273342496835),(450,8892253978219175354504),(451,1613956),(452,896305396087570564),(453,950348591616016516),(454,124804368744580),(455,13691822212),(456,1144046262788145326),(462,11811676221),(463,12027736550504854511622),(465,8191322758109539254407),(467,115465033918169381509677135),(468,126457663250566),(471,5838675988),(474,180325276237841),(478,67628085788694),(479,15053020595190753755202),(481,923326993851793540),(483,69824827269151),(484,932334193106534532),(486,115465624213973144219402278),(487,986377388634980484),(488,22885146732),(489,119860593524899),(513,619042864433931441464321237149),(514,1148555358832812231),(518,8892371093253319286929),(522,2785371),(548,2793593),(549,162730942447623),(557,162730942447621),(561,139102986592444),(562,1715933587817988199),(563,69521425955105635693084806),(564,195719646912557),(565,972878684850643080),(566,7932928701447986643080),(567,170427859386390),(568,1950255458347180085),(583,186923352809492),(584,15495837030751853494298),(589,628941247772833425907936116886),(591,1148557009912176828),(592,1472713365590810630),(603,138553499295900),(606,207264452165712),(611,76473782561672414241456312),(620,45943830283361617287807000),(622,9335151509363181977757),(625,4685909895567288565780),(637,9408956492908697215096),(642,9408961004756541432034),(644,1387177408263856153),(650,34156139337734041719144480),(651,1585320401456848913),(654,4564094347369074429997190690783366),(655,9408965508355698925777),(666,1860043277261791270),(670,1396172513494687769),(673,1612345298024652847),(675,53332622852176),(677,309519165997544756919495245870),(678,136905640345637),(679,68727664689212),(691,1261021641035644935),(694,228704928907344),(695,6912647197),(696,207261968801842),(697,139102986371253),(698,37480611401557445557133340),(699,9150598493085333971064),(706,8032745365302539742121615679832122),(709,13429788193594314162220),(713,103915996545052),(714,138554573168844),(715,138554573168812),(716,131957301805228),(717,138554371571884),(726,13503521126143398363182),(727,311994441502579288907440308268),(736,1148538315932745878),(737,140202833731759),(738,1080995317645164718),(739,5152356034860137990009735825563803),(742,1589840493758890006),(743,999919528296767638),(744,37480722203630075017445425),(746,1657393389933281328),(750,20871700533),(751,103909687730205),(752,1044962114592628775),(754,1148550411768438946),(756,67103352950414751847989380),(768,1130525566757953671),(796,3800421130838011592726),(800,7707625168553632251807081982967837),(803,1720444882952626235),(809,1144052860663316666),(812,544988887534264349),(820,139104060407996),(821,508960087428333576),(822,169328817643545),(824,1711437685778686012),(837,1751936540138848260),(838,3481897),(839,1769950938648330244),(840,1787965337157812228),(841,563017027657572372),(842,1751958533056086060),(843,1823994134176776196),(844,3318039),(845,1842008532686258180),(846,7748447747163028619411),(847,170429872652310),(848,15976740411108122673190),(849,1769972931565568044),(850,463922444504449046),(851,162731277991944),(852,3547445),(853,154484739457046),(854,1080983771162443888),(855,3547409),(856,15717068780756244143063044),(857,1139547611097522360),(860,2891897),(861,3350807),(864,4685644149102332813320),(866,3547417),(869,139104932782233),(870,3547421),(871,5132053817309384844316887846715554),(872,3514655),(873,1950076232515371028),(876,3318049),(877,3350817),(878,5838905364),(880,194067023839240),(881,1337586683192983560),(882,3579060201952221798408),(883,3547433),(884,124826092160020613624643610),(885,77078171589914098054824056),(886,1783483730447679532),(887,1148550408480137378),(888,1819512527466643500),(889,1842030525603495980),(890,9408974517205159870566),(891,6912507912),(893,3350833),(895,972895731105652759),(896,170432825565231),(899,1148555905367113890),(900,195720317919268),(902,279808000370424893023302664236),(905,3547447),(906,14499618272979467206722),(907,14794766178158820032578),(908,14942340130748496445506),(909,69826572460119),(910,162730942431257),(913,3350845),(914,1116997173810462872),(915,38085074311364760010285086),(916,1819512526996881452),(917,153933775577093),(919,3252551),(923,3023177),(924,3481929),(925,139104060448925),(927,1139534415280054460),(928,15385147559110341443610),(929,14610298737421724516418),(930,68727597834338),(931,1878068121400131634),(932,1387177408264028205),(933,2271892347914856037619194541916176),(936,10000212021),(937,37783433138744718346321928),(939,68724980097053),(941,14462706768234515324934),(942,3911083585281550499844),(943,9408979025202901385388),(944,15717068780757343856017412),(945,4686035998005518450719),(947,999919528296767623),(948,80273342496875),(949,1134987379439861884),(950,1143994578694602878),(951,2150173131189928875084353894891550),(953,1080944183911415920),(959,262470492037476332793191841836),(960,963850593599782998),(963,7674638263315883761806),(964,3449189),(965,3121273),(968,1697926886695092286),(970,314474553079791145835634901040),(971,3481959),(974,307042983687519092713074475052),(975,1035908187637710950),(977,77075699505508196780597405),(978,2271904730338006202848682145497134),(980,684627416702812184),(982,76473265944738765915865238),(983,69823768085953089964859545),(985,14314948152665208881180),(986,3481969),(987,1008886589873487968),(990,1860053722890649650),(991,810728206269186100),(992,657604719426961424),(993,1139511872942645421),(994,27984887861),(995,1117012568181407864),(998,162734633418760),(999,101167217483897),(1003,10921594022641766105105),(1004,68727060529205),(1006,27985420348),(1007,77077913376015167102664861),(1012,38387564232372776082063408),(1013,210560637878294),(1022,631417430341140528743518019636),(1024,76473560916982665657426068),(1025,9408979022452780269730),(1030,22013419545),(1037,227056064118871),(1040,1860038328989302806),(1041,8120664117),(1046,14093884498193834369118),(1052,89620667891733),(1054,69823657410009289765077124),(1055,66524480446484),(1060,139100369059993),(1067,8301958157414907936913),(1068,711649014467035166),(1072,53332622835720),(1073,12102136096073541009416),(1078,8892344072205847748753),(1080,28253487129),(1082,8855473082259450224692),(1083,193521630584926),(1085,68727597834276),(1087,8818588629355476992134),(1089,29058572308),(1091,262463237744553761984097738756),(1092,127558852722851),(1094,153937466564628),(1096,33853833920188962826395664),(1100,9408924968811891458255),(1105,162730271219717),(1111,572008835561537558),(1113,544997684566949905),(1114,72846082648514208631816216),(1115,1148536114828820639),(1116,1396143375564267558),(1117,162730942308357),(1118,927837191354343567),(1119,140200082014383),(1120,9408924972660920205478),(1121,1535784102480298022),(1123,1116972980930379896),(1125,1720444884831576111),(1126,314468809833471633322033012780),(1127,279240771163594772),(1131,6912925721),(1138,9408920465212465315952),(1144,210015244501051),(1150,8120827912),(1152,6287861445940965769256792995545094),(1154,6287759922768338575444726450921478),(1156,119688342168844044039979074),(1163,1540287703718486098),(1164,1333091880531075089),(1165,2892057),(1166,3579091717803831664662),(1167,1720444885033271358),(1168,1720444885033271327),(1169,188022797295638),(1170,208930027315308),(1171,8389533732),(1172,140200551743650),(1173,1720444882952806462),(1174,3416421),(1175,169328817643540),(1176,28412966809682178847457288),(1177,360305564456263688),(1178,1098977826827378841),(1179,9408812373322977894598),(1180,3383639),(1181,1148557008099401750),(1182,56631157776406),(1183,3383607),(1184,4686035998004511760409),(1185,572025879736934497),(1186,1720444885033295903),(1187,3416445),(1188,563012082338332704),(1189,4612235516962065334352),(1190,4686036004055785652256),(1191,1148557008301646014),(1192,131401304367238),(1193,14093884498193834369086),(1194,140203706269907),(1195,8191327264457945718919),(1196,8265145769249180598430),(1197,1035947775090065607),(1198,14094708658023879393302),(1199,15905472565),(1200,1860038328989499417),(1201,170428463489046),(1202,1396163717401845791),(1203,22817726484),(1204,9408812373322977501337),(1205,3383679),(1206,3137917),(1207,4686036011752165457980),(1208,572025877991751711),(1209,689133764974657566),(1210,981897982155882520),(1211,833264897378680884),(1212,8523538463),(1213,4612235519711582486576),(1214,4612235519711716933712),(1215,11363464594523139842073),(1216,134702322122872),(1217,105014904504479),(1218,196819964190790),(1219,572025880273862718),(1220,162739600302118),(1221,51682885156884),(1222,2555846082063747991168796903096350),(1223,140204712886453),(1224,2892087),(1225,3137889),(1226,65287750332474188973015172),(1227,1148541614803320991),(1228,3121461),(1229,77078245183170730280017972),(1230,140204511518879),(1231,1139534412930850964),(1232,2287634983410441830420),(1233,23891435556),(1234,3416405),(1235,436900846405025812),(1236,3579091736498884837398),(1237,3514721),(1238,139104932790456),(1239,3449173),(1240,1103505618193604761),(1241,1148557009576886460),(1242,1783487581959700529),(1243,572025880273731615),(1244,136905640345652),(1245,139104999932085),(1246,140200082014367),(1247,1103500670391599254),(1248,860283745827127432),(1249,2531449),(1250,66524010545172),(1251,1148541610709139598),(1252,208915598770227),(1253,1139548159443640477),(1254,76473561092629649805295761),(1255,105015844151461),(1256,3416373),(1257,990891434361176212),(1258,1139543211641512124),(1259,139104395829405),(1260,1121520017173250201),(1261,74962293160181413769896056),(1262,369324309858254868),(1263,2924885),(1264,22817447956),(1265,53331682893849),(1266,1531394301769203732),(1267,229256563884052),(1268,3514709),(1269,3449209),(1270,8120983572),(1271,999886538451083406),(1272,8302007728899599098006),(1273,3383655),(1274,23958708277),(1275,1720444883154198590),(1276,1139534415481462938),(1277,3557064724),(1278,981889732597473426),(1279,1261025489527668755),(1280,1139548159779184797),(1281,6912507921),(1282,972877035851686024),(1283,1139515721770090655),(1284,139100570386589),(1285,5071218968805295596035046741524614),(1286,68727665008700),(1287,208915598811196),(1288,169328817643556),(1289,6912647176),(1290,32988905996296),(1291,162734633517064),(1292,69827377684511),(1293,3449161),(1294,27985281122),(1295,140204713033950),(1296,208915598770267),(1297,10201726985),(1298,2916459),(1299,131953946140816),(1300,1139514621721690274),(1301,109409527791624),(1302,229256563998780),(1303,194072191909948),(1304,4612235510913610252320),(1305,76473782548131927001776290),(1306,68727597793340),(1307,22884777992),(1308,3025396646222932115473),(1309,1139531116677685405),(1310,170428463489062),(1311,4686022487209387999264),(1312,23891640403),(1313,3416172),(1314,572025878663004191),(1315,3514711),(1316,74961702841846459052318840),(1317,162731278073894),(1318,140204712845471),(1319,8389533749),(1320,208915733127276),(1321,127558852591779),(1322,5132053807939250390002940544860292),(1323,1261061223655587857),(1324,1085498367650930864),(1325,139104932790425),(1326,6912925718),(1327,194065949990932),(1328,16712007861),(1329,162730942447641),(1330,11879637126),(1331,4686035998005317124127),(1332,53328461594641),(1333,23891640373),(1334,767606847874518218509843103762),(1335,2785331),(1336,1950128460190179353),(1337,1261023840260243473),(1338,12617900199),(1339,103912372674681),(1340,1071984270166999214),(1341,4612235510914549776416),(1342,12752126013),(1343,188022797295686),(1344,193521630584864),(1345,9298244511517264969932),(1346,67103352927916547201744948),(1347,963849490866053129),(1348,3468379744108309430294),(1349,3514697),(1350,2695465),(1351,1535745066797269000),(1352,9408979020801566482594),(1353,1085498367650144305),(1354,828759099332354205),(1355,22012280857),(1356,98966515687445),(1357,6936691930377139413132),(1358,69827377766487),(1359,22818021396),(1360,2531348),(1361,434196),(1362,434201),(1363,43985162895368),(1364,1035913686403563541),(1365,208915598884977),(1366,169328347856916),(1367,8389533778),(1368,9187564043226247004313),(1369,140204713033918),(1370,65894058146376852752597022),(1371,9298244511517264707756),(1372,855785096418181265),(1373,8191210155471250104470),(1374,103915996954786),(1375,1098981675722277045),(1376,169328347742233),(1377,123159866179671),(1378,208923115102330),(1379,1771058585455820980232),(1380,8892402629995650343087),(1381,13209264933140576059430),(1382,68723503685652),(1383,563017030879035412),(1384,27716862055),(1385,226507784814612),(1386,623997044324473766311457947745),(1387,12818636853),(1388,851279847053607069),(1389,4169459609949052469280),(1390,4169450602749797728288),(1391,8120827974),(1392,2924841),(1393,999917878962176135),(1394,1387137825643986969),(1395,571986291881926681),(1396,68723033915421),(1397,1148557009375518910),(1398,4686036006805302804497),(1399,3416084),(1400,529886094070053533516959203366),(1401,1396185706023608345),(1402,153933775577095),(1403,14093884496543895789647),(1404,76473782561661418252648610),(1405,24092655641),(1406,9372081014208897974367),(1407,139103456428220),(1408,1134993975838171159),(1409,9408843898519966613556),(1410,186922815430681),(1411,1148521271421845649),(1412,8080520668436440973452),(1413,1121530462735098040),(1414,314470321470415540720478142508),(1415,14093884496544566927454),(1416,3025405655621411454984),(1417,1261021641035636744),(1418,8744693552372574724238),(1419,8117414164280441471121),(1420,1080995314960629904),(1421,1121520016703291573),(1422,3121509),(1423,8302007728900404797638),(1424,1013430327178879174),(1425,9408699766287916875924),(1426,1148555359034204350),(1427,2810153),(1428,103915996954748),(1429,140201759989950),(1430,103915527094429),(1431,140204511600799),(1432,23891558405),(1433,544953148775759880),(1434,6789217052029919109233),(1435,59380205142024),(1436,66522601168916),(1437,193520556679200),(1438,9408852906269715611798),(1439,76473561164705936614850716),(1440,1711437685778645052),(1441,68727597834343),(1442,22818234450),(1443,1148554810352263394),(1444,563017030207643677),(1445,7248560210),(1446,229256563884068),(1447,1148538315999994054),(1448,1085470876638658719),(1449,1085491220154351823),(1450,1013428677844271263),(1451,196819494387782),(1452,1085491219751690447),(1453,1013428677374484637),(1454,1013431976647655581),(1455,1013430327178879133),(1456,229260523905149),(1457,119996218070688392208875524),(1458,3481957),(1459,972878684850667653),(1460,1121528813870317752),(1461,76473561187221734788710557),(1462,846777895888347281),(1463,1148555356685140143),(1464,22012633105),(1465,69827377963068),(1466,1139547610023395491),(1467,544992186069606422),(1468,119997324875349309134151684),(1469,572025880273731646),(1470,8117414171977157157012),(1471,8191286718314182787217),(1472,68727664902226),(1473,140203706310846),(1474,9408911461310067622054),(1475,180327490396168),(1476,1121530462735098037),(1477,22012362769),(1478,8191210148874180280465),(1479,6308945942),(1480,1085498366040080493),(1481,196819964190758),(1482,846776246755074196),(1483,117658348609669),(1484,24025817175),(1485,1261025489930362888),(1486,7748506940007408914998317124788318),(1487,6912647188),(1488,22013337608),(1489,1135039057157390385),(1490,1085468677414076575),(1491,1080947483116970008),(1492,8301967182756440096913),(1493,130857387475107),(1494,20871700567),(1495,9408924967160610390178),(1496,360305564053585928),(1497,132503500660909),(1498,9408924967159402348703),(1499,1351821),(1500,22817251353),(1501,180327491051528),(1502,1657386790648389669),(1503,53328260309014),(1504,17593863929864),(1505,53328260309000),(1506,1603468396938592437),(1507,131957301944485),(1508,229260792365237),(1509,1697874653382606856),(1510,1720444884026662943),(1511,140204712902846),(1512,139100570427554),(1513,102266460979345),(1514,1787965337627713540),(1515,196821105123431),(1516,14647975838707079176217),(1517,123314603042287727034376258),(1518,1396149972701011993),(1519,25503432811),(1520,1130522268155822230),(1521,66528037576729),(1522,24025874535),(1523,1585320401255530527),(1524,9150553421901131186296),(1525,1148557009576632508),(1526,9150589481488032718968),(1527,9335151500565008548002),(1528,14094708658023879139353),(1529,1148557008704381135),(1530,1013431976379154585),(1531,4686035998008270094368),(1532,8855504629451168391316),(1533,2785347),(1534,27985420401),(1535,968373436358566035),(1536,186922479886361),(1537,25502392427),(1538,22012362777),(1539,12617908287),(1540,860289795288826018),(1541,9408961006405741690977),(1542,1148557009174143191),(1543,1010265461698437987236273733664),(1544,9335133486166498844693),(1545,9335133486166498844820),(1546,119688342092277903713206338),(1547,140200350449823),(1548,66523675017224),(1549,2433145),(1550,170430141284371),(1551,170428463259667),(1552,66526963695648),(1553,1720444884026376251),(1554,1842008534095642628),(1555,1013430876867526809),(1556,153933775577110),(1557,7969961827575153287318),(1558,208915598377019),(1559,544953148775776264),(1560,13577375657530682368048),(1561,1139547607070425236),(1562,33853833920188962826453008),(1563,1085498367650955409),(1565,23891632164),(1566,235851754487840),(1567,1148550411030200482),(1568,208915598286893),(1569,170427591024662),(1570,6896331258171507348485471969230878),(1571,9298163434072474353694),(1572,27985420365),(1573,170437120507942),(1574,23891640423),(1575,23891640325),(1576,140204713017525),(1577,7464832944337904382840132078010414),(1578,1139531664151838868),(1579,9335151500564739932317),(1580,6641476413471297085465),(1581,1148550411634589886),(1582,180325276237849),(1583,1148555360108077246),(1584,153933775577108),(1585,180326416719889),(1586,162730942341125),(1587,515040789376629770735007703182),(1588,1771049578256566222856),(1589,32038969451238373051219972),(1590,162731278073864),(1591,66523675000840),(1592,27985059917),(1593,9298285031262413357086),(1594,14093884496543492988990),(1595,1396149423549333526),(1596,1144011620587798544),(1597,1396143374825938969),(1598,8892262985418564313228),(1599,1711554783766782029),(1600,9408686253838492180628),(1601,277332120402588641210264829996),(1602,1085491219885858953),(1603,981902380337037398),(1604,828761848245624980),(1605,1044962122311188614),(1606,74961665957369359581249686),(1607,1540282755714834454),(1608,1657393389933035568),(1609,2891796),(1610,9335169515514481582200),(1611,132503634845858),(1612,436900843049066504),(1613,1148550411634221218),(1614,1098981675520778292),(1615,999917328870326343),(1616,9261364504478491115668),(1617,999917328869679127),(1618,132503769120913),(1619,1265564827913945120),(1620,29319919473846178935898120),(1621,1711436586065240109),(1622,6912647216),(1623,9408979020254428250318),(1624,7010609527006506008721),(1625,139104060465309),(1626,1720444885033402462),(1627,136905573990581),(1628,16711876789),(1629,8117490733720443977873),(1630,963857187447447575),(1632,20670021685),(1633,15053002578593220976646),(1634,208924055150717),(1635,195721459155021),(1636,2531410),(1637,1144051206965936152),(1638,1396172512689307655),(1639,1878069767647412269),(1640,936845489248256133),(1641,12986944721041146249247),(1642,846777897163382932),(1644,22817218565),(1645,68727597588540),(1646,66526963810336),(1647,131407076188294),(1648,131407277514886),(1649,1139534415280079053),(1650,1121530462063755417),(1651,828751402549616785),(1652,1585320401456799761),(1653,4686036006805302992976),(1654,65288783471742805651669136),(1655,9408839377875090268317),(1656,846778996876394641),(1657,423386197889818655),(1658,126457663250569),(1659,69521536635570077949935753),(1660,1013429776952729733),(1661,828759100137685149),(1662,210564866326588),(1663,7969822201690033627269),(1664,7969822189595405721735),(1665,14093884491596093440062),(1666,123709823844559),(1667,1860055372158091323),(1668,972878684850651271),(1669,1585320400517308433),(1670,66526963810384),(1671,544988887064903711),(1672,140200350515359),(1673,9187550532977523703905),(1674,6789108968389319204997),(1675,77077839399883288928788628),(1676,307042983687519092713074475045),(1677,104465954152605),(1678,195721459277927),(1679,8892402629996657107120),(1680,14020088505348523270165),(1681,162739599491108),(1682,180327490461713),(1683,226504764604424),(1684,66527366127638),(1685,195720318345252),(1686,1148554810352263352),(1689,68010231742057156204273716),(1690,544953148775776276),(1691,1585336894332600351),(1692,22013337625),(1693,207262103019558),(1694,1121520012542263444),(1695,32038784983802034472189980),(1696,1085491220154351761),(1697,1121530462734844057),(1698,12349472829),(1699,1148550408748392593),(1700,9002961468658854166676),(1702,76473782561672414241456300),(1703,1130525566690705558),(1704,77077802650529023699435670),(1705,8120606740),(1706,1121520017173348505),(1707,1035907085978312785),(1708,369328158350393373),(1709,1148539962515513494),(1710,436896998113927197),(1711,23891599413),(1712,8121016373),(1713,3088466),(1714,1085491220154384529),(1715,1148555360108077278),(1716,1139543209560907938),(1717,1148550411231813822),(1718,1148552610657870031),(1719,123314344702294604793872450),(1720,991314),(1721,981888634763567250),(1722,9408965478665529163938),(1723,139650795937950),(1724,69827377741911),(1725,11658617006050496389125),(1726,140203907473567),(1727,5503582216),(1728,5839126536),(1729,68727664902243),(1730,9187325324955051303060),(1732,9408965510005369086171),(1733,972895731106570390),(1734,2924853),(1735,2251609936497372893390938084573223),(1736,170431214927894),(1737,136901949882521),(1738,139102919237789),(1739,1396149972902338585),(1740,136905573982361),(1741,1121530463808970968),(1742,843863),(1744,1135026966690889852),(1745,170428396429350),(1746,45083533803540),(1747,139100904914972),(1748,1148548761762881691),(1749,1139542662220849300),(1751,98966516703367),(1752,12616982577),(1753,195720653725773),(1754,1035947774888738918),(1756,6789090952341408063623),(1757,7969961814929628668051),(1758,1144031963700273247),(1759,9408884439712303276198),(1760,572025880273674271),(1761,711654512695975969),(1762,981897982155816976),(1763,9408852905719624155286),(1764,1085491220154261661),(1765,68727597834293),(1766,999917878961578119),(1767,1396185709312000031),(1768,14093884495994609451030),(1769,22012485711),(1770,3088492),(1771,1085495065357164625),(1772,9150292209824074612856),(1773,262463237744553761983627837444),(1774,2271904729128194831414527776571396),(1775,1134986279256858705),(1777,1657386792662081584),(1778,14093884489946423287870),(1779,1008926177124515936),(1780,262470492037476332790507159556),(1781,9335047910074916995096),(1782,1148522921024987298),(1783,1067474069576982676),(1784,2785429),(1785,15976740414958627766294),(1786,66527836299286),(1787,170431215026229),(1788,8191327264454321799303),(1789,549710667369995814319500083332),(1790,180327491051525),(1791,9335065932723052249140),(1792,981897982156111924),(1793,631416522207745108246769598494),(1794,15089733905814147612676),(1795,22012502033),(1796,8781690634857772073094),(1797,98966516727829),(1798,8120606745),(1799,51682885410841),(1800,140202632265839),(1801,9408839371278020501654),(1802,991319),(1803,519972560624343503778511660765192823193644),(1804,195721459277860),(1805,169328817643570),(1806,544992183921664025),(1807,626464157218677831915835392145),(1808,1135030266232406171),(1809,981897982155915292),(1810,1842008533156143110),(1811,14093884496544566591535),(1812,8302039248048468779060),(1813,855787295776981137),(1814,1085491220154384591),(1815,1085471976418918562),(1816,1116978479696379925),(1817,1144000077460652053),(1818,1008892088639291413),(1819,711654513232298005),(1820,9150296695278269636637),(1821,32947139568993738032529436),(1822,274855635860932423614562992156),(1823,1044962120431878243),(1824,9150301217023463555192),(1825,8892375605650314879142),(1826,9150598491985956544632),(1827,9150598490336890331256),(1828,5111704542923278284822045606903944),(1829,1139547609352306841),(1830,1067476821644902605),(1831,1103503968993730758),(1832,126455917502516),(1833,76471605575623301466964127),(1834,1720444884026376243),(1835,1013431426018943123),(1836,1085471426193268898),(1837,14093884496541143916583),(1838,1116979577530286167),(1839,1657386792527716400),(1840,9408956494009484279928),(1841,9408852888673972379805),(1842,369324309858123781),(1843,544953149178454036),(1844,74959267587872811111186552),(1845,27917942854),(1846,6287858970060776531540951024517142),(1847,1585329197751148561),(1848,1085491220020134093),(1849,9150233644879191466009),(1850,68010231796101449700802584),(1851,1044962118283944035),(1852,5030587289350263811487800436637816),(1853,9335169517714511872120),(1854,69521425955105635693084871),(1855,1261090910469521416),(1856,7047120136058947551240),(1857,4464242683972142899208),(1858,139104932790453),(1859,139104395952301),(1860,139102583685172),(1861,139104865665144),(1862,16980295843),(1863,1139530566855147724),(1864,1071983719068778662),(1865,71939609662750368669941926),(1867,991252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354261cc3f50efd 0x32fe0e584070816 0x113a0afc0e302bd 0x27cc2384cd78882) (w 0x34be3ea87c908e3 0x30824fac9f51abd 0x11ea698c50f034e 0x1a1c30685b70752)) (q (w 0xfec1d44d4b8d0a 0x367e70a88789b0f 0x21bc17787cf10dd 0xc5466d4dad903a) (w 0x36b44494db7889e 0x336e66d844e9b5b 0xb6464e80dd1b6d 0x36de43781ef03e6))) (q (q (w 0x32726d6c9f51b59 0x378643783390c3a 0x223c0f28d9d10f1 0x20741778de11b5a) (w 0x143a6d6c9f510de 0x13b45fa4e95899e 0x10745fe856c97eb 0x1e474cc8930adb)) (q (w 0x3a7670a88c69d37 0x283a74fc41d1a19 0xc542878779128e 0xbc46f08c9d1126) (w 0x223c20e886f0c36 0x324c2874c9d9d3e 0x324e64e841d01d6 0x20742408a5b1d31)))) (q (q (q (w 0x1e0474f888f1926 0x3400380111d36 0x308e1a78c2294b7 0x26944f0c0eb13c1) (w 0x301400f87350f7e 0x1ea400680070022 0x4400387810d96 0x5744404c93801a)) (q (w 0x25f467583ad0b3a 0x2ff42bd863f0e6a 0x7c42648c931126 0x57652d841d03ea) (w 0x1ec42ed8221076d 0x2ff4493857b0e6a 0x43c5df41f1883a 0x293436588590f52))) (q (q (w 0x3a3400680070022 0x224c3af833f002a 0x17240ae889503e2 0x3400380110466) (w 0x36cc00c8de882bb 0x21cc22684550882 0x269420a892d110a 0xe452d8dd30f96)) (q (w 0x1f4c54583b7075a 0x440ae88c70c52 0x57620e800d000e 0x24920f8c3550a95) (w 0xb343e441f58b02 0x200443742338c42 0x7cc06e80eb1072 0x21ba2c0c13503de))))) (q (q (q (q (w 0x160607585810c3a 0x1d7e43782ef1bc1 0x200631289e70f95 0xbc46f048398af6) (w 0x2492493c86f124b 0xccc3814925857a 0xe5c59b43338dfa 0x1ac31d847d10f2)) (q (w 0x14ec6d6852f0abe 0x222423e863a93cf 0x37416c886e9113 0x1afc5b2814114d6) (w 0x7cc2268a430eaa 0x10f408a806b03de 0x11f431587a910f2 0x2dd4449857b0906))) (q (q (w 0x34003815d10fa 0x31ac691462b8022 0xc6407880e306fa 0x28441648749062a) (w 0x1e3c37386a9055a 0x186c3df820114d6 0x2204444862b0c6e 0x221443985c913ce)) (q (w 0x21f45ba88930af6 0x34003801102ba 0x21ce55287a88c57 0x18ac17882f50f7e) (w 0x18ae00680070022 0xb6a442c3db0a49 0x7cc594875f0206 0x195415e823903de)))) (q (q (q (w 0x40e00880070c3a 0x39c11cc44919b5 0xc5431588c70ebf 0x1c008800d002a) (w 0x36da444c1031126 0x222440e82ef0892 0x3431588c7057a 0x40c44980070022)) (q (w 0x18ac59a88c68893 0xb440068011000e 0x40c4498449059e 0x1c3158e9c859f) (w 0x2252168c00d0022 0x2aac528863d165e 0x11260ae887d0af6 0x224c31087cb128e))) (q (q (w 0x214c31588c70206 0x440068015039a 0x2ce44634103800e 0x3400880070c56) (w 0x1c00a80e70206 0x2e52081c00d0022 0x2694081881d1be2 0xb3c0f786210f96)) (q (w 0x44003862b118e 0x15ec51a4103801a 0x1c31588c7059f 0x2722444c00d0022) (w 0x20e446349e78af6 0x3400880070c56 0xd5c592889494b7 0x214a44acbdd0696)))))) (q (q (q (q (q (w 0xb6c30188950892 0x251c52d80dd13ce 0x18a43ea87cb0e26 0x57443e81ef03e6) (w 0x4418a862b118e 0x7ce444800d000e 0x11ec1ee83fb14a9 0x43c42984ef0a4e)) (q (w 0x18340358141020e 0x1c0088a010e76 0x1b1430e84af001a 0x224c2c086250faa) (w 0x40c0ae887d03e6 0x44003862b118e 0x3f464441f3801a 0x7cc0f7881d05de))) (q (q (w 0x18ac4638d9f0206 0x40e0068011000e 0x207403b8dcb1125 0x40c3df815d10fa) (w 0x18ac46382d10f02 0x5760068011000e 0x3400389e10f7d 0x188c3e589a50022)) (q (w 0x18ac463810302ba 0x40e0068011000e 0x1e7a0aec47d08e5 0x16742cf820b0ab2) (w 0x11ec0838dd105d6 0x40c1c58389071a 0x11fc09489f083e7 0xf765f38c0e85a3)))) (q (q (q (w 0x25cc23f84d11bcd 0xe241e7847b0bd2 0x115c1c583c30792 0x379c74f88c68893) (w 0xf3c1e4847f0902 0x18ae25f81030786 0x222622b835712e5 0x40c1c5838908ed)) (q (w 0x222423d862b1112 0x18ae081838b0712 0x222606f80e90d2d 0x379c277830908f5) (w 0xf241c5838917c6 0x1ea408183c3079e 0xc261ab88590c56 0x15542a882830721))) (q (q (w 0x13bc0ae85648507 0x7c55287be8aab 0x21642aa8de7112b 0xe2c1e183cf06ae) (w 0xa0c31587a908ae 0x40c1c483c90cde 0x7a141c5c9071a 0x186c2ae455588ae)) (q (w 0x15745c485628abb 0x1e7a2aec2830b92 0x1f1a2b1c2830612 0xf242ae856314c2) (w 0x157608183c3079e 0x18ac2b1c5550f51 0xf0c1e4855d1bce 0x17a22aec103079e))))) (q (q (q (q (w 0x40c58784bf0916 0x142c141879f0c56 0x26944b580eb153e 0x187c31087cb0f92) (w 0x15743df862b0f52 0x18644a1876a93c3 0xf241e789e10f8e 0xa0c3cf81030786)) (q (w 0x57423e851c9287 0x379c315838b0712 0xf3c1e183c91286 0xc24463451d8206) (w 0xc26141879f0a3a 0xaec11a832d1a99 0x1dac587863d0c2e 0xe342e484bf105a))) (q (q (w 0x1574141879f0716 0x25ac08183c30612 0x11ec0838d908613 0xe2c1c4893f0612) (w 0xab408182830f3e 0xf32184c55d0f7e 0x1c3c38987970fea 0x42c4808ae4879b)) (q (w 0xdfc3b482e90226 0x1ac11b451d855a 0xe2423d8107046f 0x12fc1e6482d8716) (w 0x1bf4108851d105a 0x1ea41a783090d7a 0x1efc141879f0c56 0x1faa141c1030aba)))) (q (q (q (w 0x1dac3df891f055a 0x41c09886cb03ca 0x11f425f84ef08ee 0x40c1c5838902ba) (w 0x282c4d643098506 0x1dac31e85590c32 0x247c33c879f0b3a 0xe241c68d030cf6)) (q (w 0x1efa1e6c1030716 0x147617882e7055a 0x1dac2aec63f1555 0x1c4c4a3851d135a) (w 0x41c1e687f50fda 0xa0c1c5838908ee 0x12042b143cd8206 0xf241848de7079a))) (q (q (w 0x147608183cf0786 0x3ac20e83050a1d 0x12043d4851d0f7e 0xc246f38283079a) (w 0x40c1e783c30792 0x258c577870a860b 0xcdc71143cd81d6 0x147606e80e705ae)) (q (w 0x158e19c83290ca5 0xf3c329830d06ed 0x273c1be430d8206 0x1934329c3770c57) (w 0x185c2b182d5061a 0xbc430d838b071a 0x131a186c103079e 0x158e178861b0b92))))))) (q (q (q (q (q (q (w 0x260c0da82570335 0x1e0a0daca9506ee 0x39bc03380e7027a 0x6d43e0801503be) (w 0x41c2b184b30516 0xf3c1e183c91bce 0x25220dac2f10206 0xcdc3b5801503b6)) (q (w 0x183c0da83150672 0x1ea41e687bf061a 0x11ec2248859020e 0x379c18284bf09a2) (w 0xf241c583890612 0x19bc08183c3079e 0x8443cf40158506 0xa0c25f81f2836b))) (q (q (w 0x231c31287d50e26 0x82c0b141f3802a 0x19ec3cf859d0ab2 0xe3431281f31a06) (w 0x5446382830712 0x188446341638206 0x58c3f789eb002a 0x12d419f84c6802b)) (q (w 0x543b685c91006 0x58e08183c3079e 0x388c23d8cef0261 0x1dac2b689e3097e) (w 0x4d41c5838902c6 0x543b6841d0a16 0x40c1e183cf0792 0x322c318847682c7)))) (q (q (q (w 0x1a0c28085c50262 0xaec11d835d0d0a 0x172430b816305e2 0xf241c58389071a) (w 0x4d400a876d0206 0x754087891c82c7 0x7ce25f850110b2 0x7cc4168bfd0d7d)) (q (w 0x1dac08182f10f7e 0x543b681630c92 0x11ec45b81308477 0x1db4081838b0712) (w 0x1b4a12bc135002a 0x1e0c0ea810f0a3a 0x7cc28788590f7e 0xf2412b84bf0a02))) (q (q (w 0x1db408183c3079e 0x183c11d841d002a 0xd8c098416382c6 0x1efc0f9847b0d0a) (w 0xe240b186030c36 0x543b681350716 0x13b40ae41638206 0x8ee25f856c83e7)) (q (w 0x392c240876b0bd2 0x379c0b1897505ea 0xf241c5838903e6 0x1db408183c3079e) (w 0x12fc25e4163802a 0x1db42768de7083a 0xf3c1e183c9002a 0x58c46386270206))))) (q (q (q (q (w 0x32bc2b28c8a83e7 0x17243e58bfd0ed6 0x7cc0b183c9071a 0x543b681030712) (w 0x560b188c70c4e 0x58e2bd843d1701 0x546438e8f0ed6 0x40c1e783c30792)) (q (w 0x95e2fa8b4a83e7 0x321c21e857b03e6 0xf3c00a8e8f0ed6 0x5608183c90786) (w 0x7ce20e8bfd1cd5 0x2b8a141c4eb15c5 0x17dc12b42bb89ca 0xc160878a5684af))) (q (q (w 0x1e02184c2570cad 0x52186c06f00da 0x35621c5c6ad0012 0x156c2f843cd863e) (w 0x12d64d1844c8893 0x8a225ec9a5125a 0x844237451d8dc6 0x30420080b88ac7)) (q (w 0x8441cb86388173 0x102620484728b8b 0x2c7a30bc06b0f99 0x44c61746398742) (w 0x3540ca467b80b6 0x12640c040cf819e 0x1b8e18c8c6a8da7 0xc8619085830cbd)))) (q (q (q (w 0x173a3e6ce6d05cd 0x382c5e047eb89ca 0x200e63f8c208fdf 0x229c40f81db1665) (w 0x24060928476905b 0x380248ec4c917ed 0x124c1fe894387b6 0x268e4d88ce49293)) (q (w 0x103c4d18d811135 0xbd421987ff00d2 0xbd45588e509363 0x120c4d88b551136) (w 0x27862bd8b809363 0x10f44d888a50c7e 0x268c44d80791152 0x350c3018b2e9347))) (q (q (w 0x268e17a89a31156 0x278e21784291c01 0x27c645486cb1d11 0x21e1e284ad010d) (w 0xf1600280fb1a66 0x3384500ce4f1135 0x350c30186811b3a 0x227c1a380030906)) (q (w 0x367444d4a0b9562 0x227c50584ed14ab 0x23c3ff4a0b9562 0x1c4405086d10176) (w 0xf941758b4902c2 0x8441ab883b07ce 0x225c27583c51c02 0x41c00b80031142)))))) (q (q (q (q (q (w 0x268c42a848316ce 0x18fc558889f0a5e 0x27c417a8a0b1156 0x23e2498949097e) (w 0x119a05dc9a3172d 0x33945ac808f0c0e 0x2d9c0018ab10176 0xda2047c2f50906)) (q (w 0xdf41bd8349060e 0x22ac368c18b051a 0x11cc1e28ce10d02 0x2e5c32a80030c72) (w 0xd1c31b86030c0e 0x268c17a848316ce 0x27c404788a50af6 0xd1c2af89d9081e))) (q (q (w 0x2ec5b343c5811e 0x25b455540bb8906 0x282e31f896d9242 0x252405d8bf51156) (w 0x23c45283c5097e 0x27c417a89a310aa 0x2ee2328aaa811f 0x14ca1e2c35710a9)) (q (w 0x2aac3f087891b06 0x27c4232c57b0c7e 0x2a7e0348d8094b7 0x103c67c889b0ffe) (w 0x149429584e709da 0x23c2418a5b1156 0x2b967388e0094b7 0x22944d8897910a9)))) (q (q (q (w 0x1394572497994b6 0x25e444d89b189d6 0x296c452808f0906 0x1a024bcc08f1aaa) (w 0x10b42f18e010c9e 0x2b92577c8990a46 0x22ac44c8aef09ce 0x23c52d88a512f2)) (q (w 0x2e3a047c483068e 0x2c643414899823a 0x296e2ad8e5092f3 0x19744bb8315160d) (w 0x113412b89e90fca 0x95e2bd843d10de 0x13b442a88991135 0x197625f88ab09ea))) (q (q (w 0x18fc52d89e11149 0x115c744843d1152 0x8445d68dce9133 0xd1c44c865c93c3) (w 0x9dc67b81569133 0x229213bc4830ab6 0x2154047827712da 0x181c31d863f09de)) (q (w 0x12fc32e82f50c6e 0x38042568dff1152 0x226c241849309d6 0x278444d42779132) (w 0x156c700889f09ca 0x215450588a5085a 0xd1c68289a30a56 0x9dc32e84bf0906))))) (q (q (q (q (w 0xd1e6aa827793e2 0x180c34083ff0871 0x2bb4455465d9a86 0x103c2bd87ff0cba) (w 0x9dc45289d907b6 0x19bc368465d868e 0x276420789a30af6 0x2802368c2771152)) (q (w 0x64434082570a92 0x120c31d861f1a86 0x19744f184970852 0x9dc452834713b2) (w 0x64436888aa8323 0x276432e89e3094e 0x2294454834704ee 0x111c31c419185ea))) (q (q (w 0x255c319855f0f7e 0x64430c8dff1d12 0x9dc0478483068e 0x95e09287be8323) (w 0x3394303847515c6 0x295413b808f0906 0xbd40c88ab1113e 0x6460958256811f)) (q (w 0x25f43d885f51439 0x2f0a12bc57b0ba6 0x12a4700427780d6 0x227c70585bd068f) (w 0x287c087893b119e 0x1b2c1a5881f03aa 0xd8457c8a4d10aa 0x3a2424f8b030c92)))) (q (q (q (w 0x22a44378929067a 0xffc294465d9372 0x197444e847d1bfe 0x2be424f8b03143e) (w 0x21bc4948361067a 0x22a474486491372 0x4fc56886bc8cbb 0x227c70581cd021e)) (q (w 0xb0419f8da7103e 0x2acc2ce886f0d96 0x2c0c24f832710aa 0x22a4744865d179e) (w 0x127e0fe8536827f 0x197645484571d11 0x17c452c842b1c01 0x20c218829e8da3))) (q (q (w 0x16ee36885bb1c02 0x20f4097812d0bd1 0x1ac5478bb88da3 0x20ec09a8e0b03b6) (w 0x1ec4365881e8f63 0x226632e889b1152 0x2eec49dc05d073d 0x89a4abc41d075a)) (q (w 0xa34105853315c2 0x17c42ab85790a5a 0x17ae2ad85eb1a26 0x16d40b384b1068d) (w 0x17aa1a3c86f0b66 0x290c1c98735101a 0x14b46598579166e 0x22642ad83471a26)))))))) (q (q (q (q (q (q (q (w 0x22a46cc881f00d6 0xd1e32e889b1372 0x11542f5c1370d3d 0x15641058a811afe) (w 0x107452185791966 0x1cd44d2873d0e26 0x22645dd87390efa 0x22a46cc881f00d6)) (q (w 0x229432e889b1372 0x12c470083a1068e 0x290c2bc866909ba 0x60c6d38bbb0e6a) (w 0x22946cc881f00d6 0x197444d8899068e 0x17aa34fc8a91372 0x12f46bf84550436))) (q (q (w 0x1ee43be8de31502 0x2a2c39c8713134a 0x1ac602873d0e6a 0x226c4dc8d99103e) (w 0xd1c452841d0cba 0x18ca1a3c69f0b3a 0x17ae1a3855f1372 0x207c60282cd0e65)) (q (w 0x229420e85eb0902 0x197444d813f1156 0x89a166c347113e 0x1cd43738a431526) (w 0x30dc3ff45eb8e7a 0x3014703840f0d3f 0x8445f2859d0bd6 0x10442e845eb80d6)))) (q (q (q (w 0x89c20a8c4d180a 0x1b9c4d2892d1516 0x17ac3cd87930f32 0x227c44b86310422) (w 0x207c03582cd068e 0x174632e889b0902 0x144454a84d110a9 0x15e4332864d192e)) (q (w 0x1ce4496877d189a 0x77c20f8e070e6a 0x369c2e88ca50ffe 0x4fc45589b910de) (w 0xd1c44f88990306 0x120440f88a9059a 0x1eb2288c65d1136 0x13fc70084b10b1a))) (q (q (w 0x15122e8ca3b08f2 0xa622f5c52f15f6 0x174437c810714ae 0x115442a822d1112) (w 0x26944f98af3044e 0x1ccc38986c50dce 0x172444b873d0e6a 0xe4c03586f703fa)) (q (w 0x8b610885eb0736 0x260c3c78a7110a9 0x21bc2bc858f0a66 0x18342048e008ba3) (w 0x174433284dd0bde 0x103c3ff82a706f2 0xe4c1168c051c0e 0x275c40f82110bd6))))) (q (q (q (q (w 0x14444d68da712ee 0xd1c44f852f059a 0x197444d88990306 0x22ac4dc88a90c3e) (w 0x37fc572413f827e 0x3802116c27f16b2 0x1fba166c427085a 0x3a46344347895e)) (q (w 0x41462c44098406 0x13762578dff1076 0x278c42a81d30ffd 0x1374292852b09de) (w 0x24cc42a44dd84fe 0x149429584ef081e 0x11f403584dd068e 0x23c40f80791136))) (q (q (w 0x4fe454813f113a 0x149429584e513c5 0x13762568e00868f 0xd1e1a384a7020a) (w 0x1492288c64f13c5 0x17465ac8dc91a66 0x2e6a32ec9b10a49 0xb345aa8855039a)) (q (w 0x1be6047881f0fd6 0x1eb60478143103d 0x76442a886d0ffd 0x1be408387ad039a) (w 0x137237cc08f103e 0x2d642e8865d09ca 0x17464d28bb889bb 0x137441d86f90d7e)))) (q (q (q (w 0x1376047881f00d6 0x13bc4558a0b10a9 0x229409f84bf09da 0x11cc21d8d7e8cbb) (w 0x1494256843907f6 0x1ffc210865d0a52 0x23c40f806b068e 0x103c2944347914a)) (q (w 0x1f844d78bb88cbb 0x207c09f863f1556 0x22941a3883b011e 0x1a0428885288df3) (w 0x12b470583ae8a23 0x226c70089e30a56 0x144427684f109ce 0x1446047881f1156))) (q (q (w 0x21543d6c1d31761 0x1fbe08a806b09ea 0x207c406c06b1b01 0xfec4a1486d811e) (w 0x193c0ae85290a4a 0x2266276868112aa 0x2264210886d1135 0x22ac45285110ffe)) (q (w 0x366c3028b4690db 0x1eb621087ac9267 0x103c32e87fd0a55 0x444588883b1b02) (w 0x35b43018b2f10aa 0x10f4047881f00d6 0x19747058aa68ffb 0x13b40ae8393068e)))))) (q (q (q (q (q (w 0x181c03587fd1136 0x576047881f1266 0x4fc31f857b0175 0x2ee44f85c910ea) (w 0x278c1a3c3db0871 0x15242928529169e 0x18cc26e855f0b7a 0x10e623e889909da)) (q (w 0x5747278ae319bd 0x226427684390c0e 0x14f442a415d88fa 0x229221cc34b06c6) (w 0x2ee23e80bb09ba 0x207a26ec47d09b9 0x2ec44d808f11ae 0x1a450b40bb913e))) (q (q (w 0x19760328a168a93 0x2823fec59d04ad 0x2f406085b70086 0xd84130825f0bde) (w 0x26f41be837b1252 0x2a2c5c54261854e 0x2f9413087990ffe 0x2266437859d0bc6)) (q (w 0x4fc301823b0d01 0x18d43028d128477 0x339c42a49438ab6 0x1ffa4b6c7ff03aa) (w 0x20ec0eb833b160e 0x215408e8d5d1352 0xddc43783631252 0xd845b749a3887a)))) (q (q (q (w 0x268c44e49ad8c06 0x226c43789ad165a 0x215410c87fe9363 0x1b144d88e63160e) (w 0x26b459689230eca 0x226c40f811510de 0xefc60e869a9363 0x1024624893f041e)) (q (w 0x19435f86bd014a 0xa343ff81d30432 0x33ec67884db09aa 0x33bc1a5835d10aa) (w 0x4544d884bf0d0a 0x4fc4508897103e 0x226c4d68b2d0c06 0x26a2204c86f114e))) (q (q (w 0xd8c42a81d7023a 0x2c1c1bb899b0ffe 0x2cb4204808f113a 0x21bc301843d135a) (w 0x380a204c89b114e 0x21bc4d184bf0996 0x4443d688a489ab 0x1ac088c7ff0bca)) (q (w 0x207c583837d10aa 0x135444e808f1cc6 0x1356453863510de 0x21540358bd30221) (w 0x23c731881f06f6 0xd8419588a70c6a 0x44643784d5165a 0x25e40eb863d14f5))))) (q (q (q (q (w 0xdec5e985e50ffe 0x229c31a813f0996 0x2cb41b0832b062a 0x44444e886f09aa) (w 0x1eb6517850e89b7 0x22944bc84230c7a 0x33bc3ff85e5097e 0x136c42a8ce7152a)) (q (w 0x2cb41b08111113a 0x102431a84d5062a 0x226c453813f10de 0x295c2118ca68223) (w 0x1074406440983be 0xde226ac81f1136 0xbd426a44db965a 0x1f6a26ac8a70222))) (q (q (w 0xe1a31ac7e71be6 0x20c1f5819d005e 0x139c70089e3095a 0x1c1c15485970d0a) (w 0xbe09f865510de 0x108469287370bad 0x16f401782a10ffe 0x172417a881f0b3a)) (q (w 0xde4146813f0af6 0x21b2188c311005f 0xc44318866f005e 0x44426a889d0b92) (w 0x74c498402f914e 0x12fc27a839310aa 0x1ffc3438b8500ca 0xbc14d85bf14ea)))) (q (q (q (w 0xbd440f811506f2 0x227445381111136 0x103c3f7402f89aa 0x12b4288852b0ffe) (w 0x193c2828e010c62 0x170c34186870c16 0x21bc0178b2d0b7e 0xbd440f889b0cde)) (q (w 0x135444e88a70222 0xc461598c6a805f 0x80c49f8bdd183a 0x86428e80a50d7a) (w 0x45414b806503a6 0xbac1888bdc870f 0x80c0f68c6487d7 0x2f7460e83eb0bfa))) (q (q (w 0x1410441ed822a 0x129c25681810b2a 0x1c220c0c19d032a 0xbac5ee81ed0436) (w 0x1afc35e892d127e 0x1ac0c080dd0282 0x9141c387ff0102 0xd741b1892910aa)) (q (w 0x225c1a5836b06de 0x45432a886f1142 0x44444d82f5103e 0x172426a889d0af6) (w 0x227a0c0c8a7027e 0x60401781ed91ae 0x44417a881f1136 0x147c224402f914e))))))) (q (q (q (q (q (q (w 0x16c464d89330c16 0x21bc46b889f168e 0x44417a881f1136 0x60601788a5114e) (w 0x141c131849d0335 0x305c2f6894907fa 0x156c55b84490fbe 0x21bc2d88c0b1936)) (q (w 0x7b444e813f0caa 0x207c01788a50302 0x229c44d811105ea 0x446280826e805f) (w 0x326c2ad8a591605 0x227443785b11816 0x318c61a418182ba 0x1ce430b8227048e))) (q (q (w 0x1b0c1a683530d1a 0x8440358c29014a 0x227c2e488a1021e 0x44442a81d50302) (w 0xbc0ae889d10de 0x22fc67d40a5914e 0x120431d85e50337 0x21bc052881f12ee)) (q (w 0x11d2052c02f114e 0x1eec25f871302e2 0x25ec2ed85150bf2 0x2f4c3ff842303ae) (w 0x22dc42a834b06ba 0x1204303815d113a 0x22940178ce50af6 0x66c146813f014a)))) (q (q (q (w 0x5c643788a712ee 0x1a0c1bb827d1659 0x3394301819b02e2 0xbc453886f12ee) (w 0x1ffc087840882e3 0x12fc2808bd310aa 0x21bc34186870ca2 0x57444e80a5114a)) (q (w 0x229c0b8881f005e 0x77c2118ada83db 0x1ee2104c59d114a 0x21540ea85d5187a) (w 0x194434284bf0a02 0x167410487ff17a6 0x294452886f03da 0x4fc017815d113a))) (q (q (w 0xa340b8881f114e 0x39bc48d830483db 0xd8c5e988550ffe 0x229443781ed06ba) (w 0xbc0ae889d014a 0x7b60b8881f114e 0x57444e81d51851 0xbc0b8881f021e)) (q (w 0x1e0c5404209914e 0x29445282090d8a 0xbc0ae889d03aa 0x2960b8881f114e) (w 0x227c10886350cb5 0x2cb46ad85bf020e 0xde431e859d062a 0xd8c28086850d0e))))) (q (q (q (q (w 0xbc43780a510aa 0xbe0f688a7027e 0x10c42f18b030d01 0x312a052c86f04c2) (w 0x1cf434185ff0e26 0x1a470388991afe 0x84405287ff083e 0x1204672863b0c06)) (q (w 0x60444f8277103e 0x57444e802f1076 0x1ff411d40a5914e 0x2a020b8c41d027e) (w 0x207c70581db14be 0x294452817119ca 0xbc41d815d113a 0x83c35540a5914e))) (q (q (w 0x5c62ff8af50226 0xbd440f802f0f61 0x229c0ae889d014a 0x294446889a814b) (w 0x2a6458287590d8a 0x29444d802f1076 0x6066968e50805f 0x25dc0c08aaf1149)) (q (w 0x229c09f802f103e 0xbe052889b087a 0x12ea052c2971231 0x157409f418187b6) (w 0x22ac54e813e83db 0x34fa104c8a7005e 0xb9a11dc34f06aa 0x1fd438982eb0622)))) (q (q (q (w 0x196c2c4823b123e 0x18fc45088970cae 0x25ac11d867884c7 0x253453d87770b12) (w 0xba2182c63f0a26 0x22921c3cc6b14de 0x8a414682950892 0x7f42c48d2b113e)) (q (w 0x143c2ce840f070e 0x1e244d58cb511e2 0x1c4c373896b135e 0x1f9c3ed87e10fca) (w 0xc1409d813704c6 0xbc45588a1112e 0x3a406f80e7027e 0x4ee45382f5103e))) (q (q (w 0x18fc2bd841d1295 0x33443df4263827e 0x11cc09781c1025a 0xb7c33c41c188ee) (w 0x1b144b587bd0282 0x10ec22987590e9e 0x17ac42a83930382 0x18fc108852f1282)) (q (w 0x82444d802f1156 0x207c035813f0276 0x2b4a0e0c8a705ea 0x16742bc8cb512d6) (w 0x4fc2ad84490be6 0xe1e453802f1156 0xa9c1c381c1113d 0x4ec207841f0ffe)))))) (q (q (q (q (q (w 0xbd440f806b10c2 0x98c452413b914e 0xbc45588a70276 0x2aac6cd88a48277) (w 0x10ec22641c1827e 0x26bc50d8d3908e6 0x4ec25f81c10fc2 0x22ac31f82091136)) (q (w 0xbd440f813f005e 0x8ec33b41c1914e 0x12f43ee896b03fa 0x167439a873304ee) (w 0x18b47278d131a72 0x18fc45081c10c0a 0x226c09d84bf027e 0x229c17a881f0412))) (q (q (w 0x23320e0c02f1156 0x368c70b42638b12 0x195c32d85890b0e 0x1e5c38989470fe2) (w 0xe1e31f879b0f26 0x41c17580d10e15 0xe4c23984790876 0xe1c5f285450ce6)) (q (w 0x4fc45088970a5e 0x13340e0889f0422 0x226c09d84bf0986 0x229c01788ab0412) (w 0x105457b83868277 0x1e4c3cb89a50fe2 0x18fc45088971726 0xbc45588a7027e)))) (q (q (q (w 0x269420a41c18422 0x376a104c793070e 0x2d942c482b51662 0x1d545c087bd055e) (w 0xe1e20a843f0e9e 0xbac66382631899 0x1d643aa871316ca 0x2cc43ae42638a5e)) (q (w 0x1c2c4968c4907d7 0x98c22685ff05d2 0xe6c23b8107070e 0x181c10485450726) (w 0x18fc45088970c6e 0x826297813f0422 0x331c48b823d1add 0x1e643c28a471662))) (q (q (w 0x13245cc85350d4a 0x16ac29782091136 0x225c10881c10b52 0x4ec453813f1142) (w 0x16b20e0c02f1156 0x225c38c87ab0192 0x32609f8cc71142 0x3245b287e31555)) (q (w 0x3262d2813f0c7e 0x82631f86731295 0x8241728bfd0e15 0x10742d380c90bfa) (w 0x252a064c13f0af6 0x15ec31f80c90986 0xbc455841d027e 0x227c2ce8943114a))))) (q (q (q (q (w 0x326453813b0382 0x250c45281f3027d 0x4ec0e0889f0b3a 0x2a12104c393114e) (w 0x18442b684bf0992 0x32410582090ab2 0x22ac2ce8943114a 0x4ec0e0889f005e)) (q (w 0x2292064c8a7027e 0x82609f857b16d2 0x2da4452841d12f9 0x70444f80c90412) (w 0x4fc01788ab0c7e 0x2ada064c13b114e 0x4ee596833b0b6a 0x1ffa0e0cb2d1075))) (q (q (w 0x196c67483150362 0x1fb43f989471356 0x4fc01788ab0c7e 0x39c11d4209914e) (w 0x107c4a68ca904a2 0xc540d887ff03be 0x82433c806b1142 0x4fc31f82f5103e)) (q (w 0x8f601788ab114e 0x1eb4207841f0d3d 0x82465a859d047a 0x324318813f0c7e) (w 0x22ac45382f5103e 0x1cac5ea4209805e 0x105c2868c151852 0x25c0b781c8847b)))) (q (q (q (w 0xa9c0d88b2d0b76 0x77c3ff426390de 0xe1e0ed883b04c6 0x14643bd8a1b18c5) (w 0x2a643a9439b883e 0x1ffc0d88263062a 0x134442a83870736 0x18c431f8209097e)) (q (w 0x4fc01788ab0192 0x229c17a881f00d6 0x98e2bc82648413 0x251c4b586570cee) (w 0x99631f86bf0d7a 0x31f40ca816f1c01 0x382c60a808107aa 0x5143958bd501ba))) (q (q (w 0x1ac45088971852 0xe1e2688855103e 0x5bc63384311c01 0x260c0408c7d0372) (w 0x30120dcc36f10de 0x37422a87550e72 0x20ec04081b9032a 0x260c1b5838703b6)) (q (w 0x8f443784d110aa 0x8241a5836f04ca 0xbd440f813f0c62 0xbc45580c9114e) (w 0xe6a0dcc8971142 0x207c0dc87ff03be 0x143a0dcc8a705ea 0x251c4d586571bae))))))))) (q (q (q (q (q (q (q (q (w 0x6e448f87ed0fe6 0x18c4104834b06de 0x32401788ab0c7e 0x25b20dcc8a7027e) (w 0x22844308305083e 0x226c240881f10de 0x4fc01788ab153a 0x82641d88a70192)) (q (w 0x2a545a8829d1659 0x8242688855047b 0x207c03582771076 0x21bc54e889b0902) (w 0x32401788ab027e 0x1f820dcc1b9114e 0x7b620e81ed10e2 0x207a104c2950bb5))) (q (q (w 0x2a7444d848103da 0x6e4452813f0192 0x326453802f1156 0xbc4558d79027d) (w 0x14c53241b9914e 0x3802029c5510aa6 0x137444e41ed8b66 0x11f437c88a70192)) (q (w 0xbc45580c9113a 0x3642e34265914e 0x226c31f816281b3 0x22ac452813f04ca) (w 0x2a0a0b1c8a7005e 0x382c6e484a703da 0x1ce41d984590282 0x1d643aa85270d8a)))) (q (q (q (w 0x12fc6c0844d081e 0x195440f806b087a 0x226c0dc808f027e 0x2ec0b1855b04ca) (w 0x2274453802f1156 0x2ee70a802f8192 0x1ffa0b1cbf51139 0x326c153889f0a92)) (q (w 0x22f20dcc86f051a 0x17bc4ca85010b72 0x2141f48191187e 0x30405f808300fe) (w 0x15c03487ff0862 0xf0405d889b10de 0x216306868480ff 0xd3442a89690a02))) (q (q (w 0x7b615982e50696 0x91c0f68e071869 0x84450b82250426 0x1f5437387131142) (w 0x1f4c54587c913e6 0x17ba0f6c02f0c4e 0x16c41db840f018e 0x226c2e481ed113e)) (q (w 0x1f4c54587cb0176 0x1f5437381b900fe 0x58a03fc02f0c4e 0x1ffa0f6c89d085a) (w 0x1582132c4311c0e 0xfa42f785f30b62 0x1ffc130814f0182 0x7b403f82651c0e))))) (q (q (q (q (w 0x2a2c05d889b10de 0x1f5437381b90fa6 0x22ac017861f0c4e 0x2f941318c4c80ff) (w 0xc220f6c89f0ac2 0x22a4700842b1722 0x16c46b38a1f0c9e 0x187c70387ff03da)) (q (w 0x98e1c985c084c3 0x22740b1864f0599 0x2c0c0f682611ace 0x27cc54581b900fe) (w 0x1f4c373892d128e 0x189c3ea87cb0f92 0x226c455802f0c3e 0x10e41bd407f8176))) (q (q (w 0x1f5438988ab05ee 0x187c03f881f0c4e 0x1ffa0b1c02f113e 0x58c14682a70cba) (w 0x227c31387d50dce 0x58e017807f103e 0x227442a81d519b9 0x207c25f84ed0a02)) (q (w 0x226c455802f00fe 0x7041be41b98176 0x21540878c2f039a 0x1a1c118836305ee) (w 0x16c403581b9187e 0x1fc40f81631936 0xbc30f886f1156 0x2d3c3b383a880ff)))) (q (q (q (w 0x6e626783be82c7 0x706030805b0d21 0x11fc0f6ce151135 0x5e40b584b884c3) (w 0x1b43df8123038a 0xf6c4a480b700de 0x326064889c816f 0x6442238a2b08f5)) (q (w 0x21540648d0f1136 0x1bc03680b70f7e 0x227402b8949081e 0x369c17b8b6c816f) (w 0x7540ed87ff10aa 0x2274437881f03be 0x11ec21d8d708193 0x48e1fd89490252))) (q (q (w 0x21540b5c4d11a19 0x32444e840f0246 0x1dc74440c98c3e 0x5e65268e888247) (w 0x30840bc80c91155 0x326744850b081e 0x207c08381d91a69 0x11e441d8e0b0ffe)) (q (w 0x1484257842905a2 0xfec4a480c9113a 0x4f43ea40c99d12 0x41c31081cf00ce) (w 0x20ec70587ff103e 0x12bc214812308f2 0x3a241fd89490a42 0x2274207816a8247)))))) (q (q (q (q (q (w 0x287c45541238246 0x48e4a483ff0246 0x32609180c910a9 0x11ec1c9840f0759) (w 0x1f4c42a8a8b0252 0x103c610862103a2 0x20ec24a8e891292 0x22741ed8e010952)) (q (w 0x3082091c0c91bfe 0x20ec091881f03b6 0x38046ff84a9113a 0x3261ed840f0192) (w 0x10d4091c3cb0965 0x1f4c5458c5c827b 0x110463582e882d7 0xe4c56f41798bfe))) (q (q (w 0x125470a889b08e6 0xf6c4a4840f1c02 0x2a2c5c341918a42 0x229403486290fa6) (w 0x4f40c884290ffe 0xed20c8c0c907b6 0x18841c987d31516 0x125470a889b08e6)) (q (w 0x148421982cd0ffe 0x9960c88949081e 0x2914166cd671155 0x1882182c12910aa) (w 0xe4c182881f02d6 0xf3a0b5c5cf08e6 0x2cc0ca80f501f6 0x4a423d81c5074a)))) (q (q (q (w 0x26ac28784d110aa 0x2dcc31083150fa6 0x5ac245849910de 0x64444e8497092a) (w 0x187c20789491152 0xf6c25983cb086e 0xb3413280c9096e 0xf6c13284b3092e)) (q (w 0x7b44a481910192 0x113c2fb8aaa81eb 0x14404a81c482d7 0x3744f240519b0e) (w 0x9440ca823b0323 0x2dcc528807b062a 0x4b409788ab079e 0x14423c8b4f020e))) (q (q (w 0x10ac70084990916 0x75441d87ff10aa 0x228409a81db03be 0x187c1ed894910de) (w 0x251c4d287d50e26 0x308428586210f96 0x103c06488a901ea 0x2cb46f88e48825b)) (q (w 0x71c23c82850166 0x21540948051038a 0x2dc07a894910de 0x126440f850b0192) (w 0x144268807e80a3 0xa9c1ed842b1c02 0x142c06484b680a3 0x143c3e589a500a2))))) (q (q (q (q (w 0x103c31087d31356 0x48c21b4051825a 0x3241ed850b00a2 0x2ce6d78df880a3) (w 0x1f4c545840f1715 0x14444e84330ffe 0x382c22a40518c42 0x2cc70589ec816f)) (q (w 0x2ce1c98d870a82 0x22ac5b9839d12a5 0x176414680b3169e 0x7d418d83210e1a) (w 0x225c24684a71076 0x251c4d28949081e 0x1f244b589f30f96 0x229431087d10f6a))) (q (q (w 0x22a407a889f00a2 0x255449b40b38192 0xc546d885d88247 0x22ac5b9887512a6) (w 0x38044ad83ff0246 0xf6c4a4840f0166 0x1f443da87c912d6 0x227c02888a50c42)) (q (w 0x4f406488a901ea 0x2ce064805107b6 0x14405985210279 0x1460f680c907b6) (w 0x2ce1ff83fb0245 0x32624081290b9d 0x1e42028c051005d 0xd5c0878625077a)))) (q (q (q (w 0x48e09c8ccc81eb 0x8614d80970041 0x3d2096c4ed195d 0x133428740f589a2) (w 0x17fc2208a6c8273 0x77e705882c827b 0x287a132c2f716a1 0xc162db82cd89fa)) (q (w 0xe1e26684110a1d 0x19542e488970f3a 0xe7c0908d908737 0x1a6c34787310d6a) (w 0xeb400e84d10072 0x110422a850f076e 0xee42268c710bfe 0x14dc299824f0736))) (q (q (w 0x1c4c7448457112e 0x26ac545892d0faa 0x1f2c4d284150fa6 0x195409f88a70c42) (w 0x19d41fb83ac849f 0x11321cdc4cd0822 0x2694127839d8bf6 0x4fc45386210f96)) (q (w 0x24ec1db424f8caa 0x38f465a43b5875a 0xbec4a3896b0cae 0x2dec5b987cb0f92) (w 0x14921dcc63f0c42 0x1132028c52900a2 0x11da1f4c0e90eba 0xa9c16143fd874a))))))) (q (q (q (q (q (q (w 0x102615380c08587 0xee221ac24d0a71 0x363a1dcc51303b6 0x261c17382eb0566) (w 0x10de1dc84c3119a 0x18843e989ab0771 0x13942758e008773 0x2be41438a1e8873)) (q (w 0x334a224c6490d0a 0xa1405044538822 0xa1e143839088b3 0x21e00280fb010d) (w 0xae01583e3071d 0x15ec1c7ca4108a1 0x55a1c8c92d134a 0x95460443e38252))) (q (q (w 0x33d423b4255860e 0x288c0a0448d9b16 0x20940728840892b 0x125e53987fe81cb) (w 0x222a24cc0150ee5 0x40424c44b98206 0x1e441244d581f2 0x2ba40778acc89bb)) (q (w 0x237457488408a0b 0xf3621e83cc8a0f 0x1436486884b11b2 0x229a130c261114d) (w 0x375431441ed83da 0x145621f87408a23 0x5fa28ec2fb1c75 0x5fe51382a904f6)))) (q (q (q (w 0x2fa093c1271b71 0x1a420787c1054e 0x2a2c1d983ad00ae 0xe8405086270fa6) (w 0x22042d88bab0726 0x3400380111b5a 0x6ba050c1031116 0x222c2d88bab0726)) (q (w 0x387444041038206 0xd841a580a10206 0x2866cf836310a6 0xfa422a41039252) (w 0x29441eb83ac84f7 0x1f4c54587cb128e 0x9d465a42a98c42 0x5b40e443e9923e))) (q (q (w 0x14d630c8e8a8a3f 0x3222a0c2f11635 0x249461940c989f2 0x1f611a807c89f3) (w 0xaea2a4c4af1ac9 0x111c48042bb888a 0x2ce27e80b28aa3 0x315a047c08f04c1)) (q (w 0x140c65f4261895e 0x141618f85048a07 0x320a28ec5690a39 0x12e470945538ad6) (w 0x125609a84948ad3 0x39922caca530d9d 0x26c482459781e2 0x5e61c181788b53))))) (q (q (q (q (w 0xe0e41980eb1151 0x38922d5c64f1b11 0x16d60a281430226 0x16c34d8e2513fd) (w 0x88a02dc5b500c2 0xfcc2a940619172 0x143c58682750b96 0x25fa13acb7b196a)) (q (w 0xbf463b4553863e 0x16d607f8b9485fb 0xcce10083331421 0x5022ddc2f11a35) (w 0x2d5202fc05f01d2 0x119a2e1c4ef110a 0x119e30683c10c02 0x32d2120c3f50481))) (q (q (w 0x23721f9c3f307e2 0x18da2e3c47f1c2a 0x4fc4dc82f385e6 0x173e17a88328b97) (w 0x1a042e78ce10c75 0x368459087670c9e 0x14944ec83db0166 0x173e419847d09da)) (q (w 0x193c342834b119d 0x149429483db0976 0x13b423e884f039a 0x2cc29445d581d6) (w 0x149425384ad1b42 0x17542edc4ed08fa 0x176e2ed84ba8bab 0x150463985d502b9)))) (q (q (q (w 0x176c32785cf0cde 0x576276847d0a4a 0x57429283db0a51 0x393a0aec47d09da) (w 0x16fc38345cf9cfa 0x213c077898a8bab 0x57446e852b095a 0x368425f85cb020e)) (q (w 0x176e24184f109ce 0x204c5c58a8d0fad 0x103c216842f1746 0x368417a86370bb6) (w 0x176e24184f109ce 0x2d7442780ef1b49 0x14941ff83db1b42 0x237421e85cb13b2))) (q (q (w 0x180c340854d02ba 0x176c17a84830c6e 0xc9615683248bb7 0x15342e5815d11ba) (w 0x120c0aa80dd0c6e 0x36820aec2f50bb6 0x3242e18b5507f6 0x3692168c48305a2)) (q (w 0x2e1a2e1c9b90a9a 0x1a431b87d7151a 0x10bc4868ba31026 0x176e17a8483085a) (w 0x10a42f1ca9f1025 0xb4446e85db1b42 0x103c2f145db881e 0x2db42ef88a88bc7)))))) (q (q (q (q (q (w 0x224c17a85e30516 0x2d7442782d111ba 0x176e24185db09d2 0x3bc4c5810719d9) (w 0x12fc16888dd1152 0x13cc6d084ad109e 0x176c29589d909d2 0xaf42e545df8906)) (q (w 0x18da2efc4830bbe 0x12b442780ef0b86 0xb4417a88dd087a 0x276427484f31b42) (w 0xb4624185db0a56 0x224c168828b027d 0x2372168c2f50bbe 0x21a40ae8915078e))) (q (q (w 0x15344fd45c385a2 0x3dc45485c31616 0x170e241815501ba 0x11dc1d28b670ed5) (w 0x120c5858607091a 0xd5c45745c38b86 0x237457e88691602 0x57448a85c30bb7)) (q (w 0x176c48a45c385a2 0x8a22efc2d102ba 0x1c3c2ad868d1746 0xab437b82e711ee) (w 0x15343b5806f06ae 0x177c58581250b96 0x15c2e18107008a 0xb44434815d122a)))) (q (q (q (w 0x2682022c4830c76 0x55c0ac810701ba 0x172c2a68357055a 0x21a40ae89151616) (w 0x176c022848305a2 0xbd4168815d122a 0x5762ce8a82808b 0x32da168caa51371)) (q (w 0x20cc552813f1372 0x273c169454d808a 0x16ee2dd837d157e 0x374073884f0b26) (w 0x2a9409f82f1075e 0x153423e88dd05a2 0x128a022c0451066 0x2442168c16f094e))) (q (q (w 0x153602284a39c2a 0x170e07f80f70ed5 0x151e21e841d0a8d 0x172e2a6871b11d5) (w 0xd2c1b1896510d1 0xb1418a82f506ee 0x128c3b287130d52 0x8047078833055a)) (q (w 0xbd468845db922a 0x28522efc915062a 0x66c0a8828d00ae 0x245444985df05ea) (w 0x374077884f020e 0x248c58082ad13ba 0x383c41982010bb6 0x20ca2edc4a3087a))))) (q (q (q (q (w 0x128c5608e1b0bbe 0x23ac2658869055a 0x33242ed82010a9a 0x172e454843d0b96) (w 0x22a22edc2011151 0xbd45a845dd8bba 0x224c2f1c3150bbf 0x15c17a81508bd7)) (q (w 0x2844381868d044a 0x17ae19280dd0bd6 0x41c08a8b011066 0x243425185dd05d2) (w 0x22a415682110b96 0x132456a45db8bb6 0x128c2a688eb097e 0x24542ce8de48993))) (q (q (w 0x29fc1c988c10aae 0x1534475893912d6 0x155e26484a30ab6 0x155c37e85e30589) (w 0x128c4498b0105c6 0x364a2abc20b055a 0xb9c162834b062a 0x248c3b287130d52)) (q (w 0x128c19283830aae 0x22a447b84c9055a 0x41c2f58b00864b 0x10f425183251512) (w 0x13247078833055a 0x172c48685db11ee 0xc9645482011152 0xc941c1c55b14c1)))) (q (q (q (w 0x2ca2264c4a311ee 0x245455c8b0706c2 0x1a43bc88130492 0x10742268d81134a) (w 0x23ac21e889305e2 0x243425183250a9a 0x2afc65842498992 0x9266ce8248864b)) (q (w 0x2f2251c5c702a9 0x1b43b543e787ce 0x4943b544c980de 0x180c650454d8256) (w 0x171e3038d488aaf 0x5442648e071025 0x2694545845501ba 0x2c31087cb0fa6))) (q (q (w 0x172e12488dd0256 0x55431380dd01a5 0x4ac2e588eb08fe 0x34e177824911ba) (w 0x128c0ac80250a99 0x943b545cb88fe 0xec0948bff02a2 0x164c5ca85cb11d6)) (q (w 0x170c12488dd109e 0x30822c9c2ef01a6 0xa2c4098ddf03ba 0x164c17788930076) (w 0x164e53782e68077 0x41c094886906ae 0x237401d88eb0946 0x1c4c06985c30492)))))))) (q (q (q (q (q (w 0x188c3e589a50faa 0x257201dc2ef122a 0x4a443485cb86ae 0x24ac22645db820e) (w 0x1f2c4d283570bbb 0x178e31187c912d6 0x25ac3e589a50bb9 0x89a2eec6230f92)) (q (w 0x1a441078225048e 0xa7c03a818d01da 0x1b2412281690486 0x5a63a187170efe) (w 0x5a40ad843f0921 0x5dc4278cb1062a 0x30c223869d17fe 0x107420b84c9121a))) (q (q (w 0xe1c287840f1bbe 0x21a42ee834b06aa 0x54447580570bc6 0xec47885db0946) (w 0x1b344b589ab05de 0x1f4c4f587130dce 0x240c31187d50f92 0x92446e88931192)) (q (w 0xee06985c3122a 0x30e48680571775 0x1bbc0618df102a1 0x2a2c3e589a51126) (w 0xbbc01d86210fa6 0x34e08385928187 0x26943ea87130186 0x822061c6210f96)))) (q (q (q (w 0x1bbc486841d0afe 0x133c59d877f05de 0xd4c1a681a7098a 0x26ac44988c91206) (w 0x18843e887b50fa6 0xeb20adc0c30076 0xf5420b8da104c6 0x374a0b4c24911ba)) (q (w 0x5de31087d31516 0x21a409480570605 0x31120c6c24911ba 0x4a4281816902ee) (w 0x2324481815b10d2 0x269412488dd0cde 0x18843e98a8b0f96 0x23ac061834b0076))) (q (q (w 0x10ec5d0847a82b7 0x2542e18d71031a 0x18843e98a8b1bbe 0xd2c43481290396) (w 0xec3378c470186 0x26ac287824911ba 0x2ae20b4c6210fa6 0x5a428b881305de)) (q (w 0x26ac061834b02b6 0x23ac44986210fa6 0x2c8c59583468187 0x14945fa86ef19fe) (w 0x4ac2a685c305de 0x30c276847f1126 0x56e12488dd0076 0x14945fa89350301))))) (q (q (q (w 0x181c30a84ed08fe 0x11fc0ad87eb167a 0x92446e803b0186 0xec0f289108077) (w 0x237201dc24911ba 0x30e488824903ca 0x2e1a0adc35717b9 0x201446c83910e6a)) (q (w 0x2afc1be8cf1192e 0x186c0358879066e 0x4d42448aa51136 0x12bc1a2802c82d3) (w 0x2a9444d816911ba 0x216a016c135090e 0x7640e688050516 0xbc401688411782))) (w 0x226c244806b10f2 0x16ea016c135154a 0x5a619b861b05e2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,80273342496881),(15,99512312578073),(16,62871669742819338093822097),(17,846777897163235461),(19,990895282651873413),(20,6936718951975306297477),(21,1613965),(22,977398772655136788),(23,12080578612),(24,59243416400319521383055493),(29,138550613057660),(34,138555177050236),(38,126457663250575),(40,1013431976446033972),(41,1071984270166999217),(45,1842126183651868697),(47,153933305790469),(48,11438314418680568791076),(59,139103322169497),(60,2072663),(62,779206857906569349),(63,132503231774772),(66,140202632437950),(67,8301958157964865118341),(68,5030582337589516297595148469174392),(71,1013429225250824244),(72,1148557009375174818),(73,9150287688074652753928),(77,67),(78,8301967182757513912470),(79,972878685790216327),(80,140200551669881),(82,1333127614658977809),(89,1148536666665394383),(90,11678310551),(91,186929057595544),(92,932341889620869256),(93,12080308276),(97,1135006622168350840),(99,3416301),(100,1121516718168203417),(101,10404368998033204142103),(102,186918520389651),(103,846763051743076492),(104,3416146),(105,186937781706814),(107,1148539965200294043),(108,5152356034860138008024134335045787),(109,968373436022988947),(114,7895909108658213396501),(122,572023679639347225),(129,140200551743609),(130,1013428677844263057),(132,1261025489930362899),(136,9408924963310440538269),(140,1787976885251268612),(143,47834259144711),(145,13209264929291949719559),(147,6789117975588439728263),(150,77078356133924276428005582),(156,1585336894332993615),(157,623994626140793125587750502557),(158,93702007797193945397837848),(159,136901278269492),(169,7969682573058819367045),(173,1396185706828914713),(174,9298244508217119441007),(175,1787965339506745350),(176,1085497266528518319),(177,77077507502626044578029774),(178,1842008535035191302),(179,76473561187221733714968733),(180,136901345648788),(181,1711554783767044116),(184,45631880241159),(185,75566055071188231870718099),(188,93695662103708045326598148),(189,391858252255797256),(190,2597141),(191,4868328016147311339566397887053968),(197,4686036006805302804528),(199,136351858229301),(200,1531394307608002582),(201,40047476325349842108685269237264162951),(203,549711874340248885204465402004),(205,1148519071861719197),(215,8120746009),(216,132503903371409),(218,1035908187637710887),(219,6936682921528617214085),(220,1010191112170186333738192355359),(224,1787965337627672585),(239,614072666903500026133371658248),(242,136903627546777),(243,12617973809),(244,999917328870719511),(245,9408979022454189777058),(246,136353804615732),(248,2576175538829759688598220408610874),(249,68727060832326),(250,1711554783767044173),(259,11544076420),(260,1657386792527724589),(265,1612459097813557295),(266,5838905369),(268,1261024939771871249),(278,76473450434697501148086324),(279,1806001728584532012),(281,69827109462119),(283,153935184863254),(284,68727597400084),(285,38387305766268417840873500),(286,1085468676138983581),(287,8523395679382683246727),(288,1720444885033148487),(289,102266259734690),(292,16912449623),(293,1711563579859542061),(295,76473450231986581729083416),(298,105016045478050),(299,68727060938832),(300,139104932864153),(304,9335151503313519001757),(306,74962292993526233700753560),(308,1657386790648406055),(310,1148550412103983266),(311,9408924967158731235485),(314,34897276695314462599498226707761518870478205698092),(315,6509797401),(317,12544263394569050333190),(319,1139534415481471191),(320,1121523314164293729),(321,8302007728900404797575),(323,1144046262788145343),(324,631424986754742959875395149974),(325,828761848111423633),(327,1783483730447704081),(329,1387177408666705956),(335,8892267488468435869836),(340,572025880273592390),(343,1860040527677186086),(344,51177427936563469212387987540404125700),(349,1013430327178879111),(351,1121499673456427156),(352,1148557008704086178),(353,1085498367919530129),(357,69824827244575),(358,1148557009174061263),(359,68727597834300),(360,75566165760667020611018909),(361,846777897163456660),(366,1139511872942522516),(377,1121530462130839705),(382,170428396429334),(383,114852565035825549130694684),(384,11437260576366824464405),(386,1148557009375387855),(388,25502392428),(390,7895895594564756512854),(391,7674768869354344947848),(392,32038969419713175659626500),(393,75564874335441879278280861),(395,68010305569537258440245382),(397,208915598368797),(400,1711436585461194781),(402,73751485606018286450131089),(403,1148557007630352543),(408,139100771778741),(409,6912704565),(417,684616420914790424),(420,1135011022027219100),(424,1720444882952609823),(428,14462814841979846115358),(434,9408839379524156366998),(438,3468379712770348843016),(442,104465954111549),(447,80273342496835),(449,136905372786869),(450,8892253978219175354504),(451,193522570109007),(452,896305396087570564),(453,8855419053362740609158),(454,124804368744580),(455,195735887642644),(456,229256563925012),(461,14094789722819051397199),(462,2785379),(463,12027736550504854511622),(465,8191322758109539254407),(467,115465033918169381509677135),(468,126457663250566),(471,5838675988),(474,12102532341912853676110),(476,314474553374939047716922490905),(478,67628085788694),(479,15053020595190753755202),(481,923326993851793540),(482,810734802868625460),(483,69824827269151),(484,932334193106534532),(486,562997785734299677),(487,986377388634980484),(488,22885146732),(489,119860593524899),(494,1010265461698437987234662842399),(497,7969961814928152273032),(499,8154397742013869072526),(500,1720444885033271343),(501,107598309096844021423767558),(505,1720444885033164879),(510,8523368657784918950023),(513,619042864433931441464321237149),(514,1148555358832812231),(516,1085481869137510536),(518,8892371093253319286929),(522,2785371),(538,195720318001197),(539,263425989096815415171259742253127200318507624280825878),(540,8302039254097393516596),(548,9408979022452914618530),(549,162730942447623),(553,1585320400450224159),(556,927846537203146886),(557,162730942447621),(561,139102986592444),(562,8523849841),(563,9261301474976778084557),(564,195719646912557),(565,972878684850643080),(566,7932928701447986643080),(567,170427859386390),(568,1950285694916943925),(582,8486475169637499846793),(583,186923352809492),(586,1261087062178840596),(587,84631448849437513258049558),(588,131951194325124),(589,628941247772833425907936116886),(591,23891558445),(592,1472713365590810630),(602,23893540900),(603,138553499295900),(604,1966243),(606,3416100),(611,76473782561672414241456312),(618,1080963426908545158),(620,45943830283361617287807000),(621,855780697901908125),(622,139102583455768),(625,4685909895567288565780),(636,139104932503700),(637,9408956492908697215096),(642,8389042205),(643,9298122869237550063666),(644,1387177408263856153),(646,76171182036733108272144434),(648,991340),(650,1878069770399211546),(654,4021673968383801278492),(655,8191210155471250104462),(666,139104664338552),(670,1396172513494687769),(672,136904298913973),(673,1612345298024652847),(675,62128917299287),(676,9335137992517186986129),(677,309519165997544756919495245870),(679,68727664689212),(680,972895730300821651),(681,11363757328498918924313),(682,118209647484953),(683,1130504673687797908),(686,208915733127281),(689,170431214952470),(691,1261021641035644935),(692,9408920463559774953622),(694,68727060832350),(695,6912647197),(696,207261968801842),(697,139102986371253),(698,37480611401557445557133340),(699,9150598493085333971064),(704,139099159863317),(706,8032745365302539742121615679832122),(709,13429788193594314162220),(714,626471413245774517128526348476),(715,45083533918213),(716,131957301805228),(717,138554371571884),(724,767548818549692457379233439750),(725,1148550411634614491),(726,13503521126143398363182),(727,311994441502579288907440308268),(730,846776246755074181),(736,1148538315932745878),(738,56630687711254),(739,950360688592978068),(741,14094708658023879139350),(742,1589840493758890006),(743,74055192953587822306672846),(744,27984633881),(746,9408970012505484394658),(751,9187564019582518943897),(752,1044962114592628775),(754,1148550411768438946),(756,67103352950414751847989380),(768,1130525566757953671),(779,162734633418777),(789,860290895404531877),(796,8523409190731657134287),(800,7707625168553632251807081982967837),(803,1720444882952626235),(809,103366576767141),(812,544988887534264349),(820,139104060407996),(821,508960087428333576),(822,169328817643545),(824,1711437685778686012),(829,66522601168903),(837,1751936540138848260),(838,3481897),(839,1769950938648330244),(840,1787965337157812228),(841,563017027657572372),(842,1751958533056086060),(843,1823994134176776196),(844,3318039),(845,1842008532686258180),(848,15976740411108122673190),(849,1769972931565568044),(851,162731277991944),(852,3547445),(854,1080983771162443888),(855,3547409),(856,15717068780756244143063044),(857,1139547611097522360),(860,2891897),(861,3350807),(864,4685644149102332813320),(866,3547417),(869,139104932782233),(870,3547421),(872,69823657410009289765150852),(873,995397782834733202),(876,3318049),(877,3350817),(878,5838905364),(880,194067023839240),(881,2535563663694314068745031096877060),(882,3579060201952221798408),(883,3547433),(884,124826092160020613624643610),(885,77078171589914098054824056),(886,1783483730447679532),(887,1148550408480137378),(888,1819512527466643500),(889,1842030525603495980),(890,9408974517205159870566),(893,3350833),(895,972895731105652759),(896,170432825565231),(899,1148555905367113890),(902,279808000370424893023302664236),(905,3547447),(906,14499618272979467206722),(908,14942340130748496445506),(910,162730942431257),(913,3350845),(914,1116997173810462872),(915,38085074311364760010285086),(916,1819512526996881452),(917,153933775577093),(919,3252551),(924,3481929),(925,139104060448925),(927,1139534415280054460),(929,14610298737421724516418),(930,68727597834338),(931,1878068121400131634),(932,1387177408264028205),(933,2271892347914856037619194541916176),(936,10000212021),(939,68724980097053),(941,14462706768234515324934),(942,3911083585281550499844),(943,563016477901561881),(944,15717068780757343856017412),(945,4686035998005518450719),(948,80273342496875),(949,1134987379439861884),(950,1143994578694602878),(951,2150173131189928875084353894891550),(959,262470492037476332793191841836),(960,963850593599782998),(963,7674638263315883761806),(964,3449189),(965,3121273),(970,314474553079791145835634901040),(975,1035908187637710950),(977,77075699505508196780597405),(978,2271904730338006202848682145497134),(980,684627416702812184),(983,69823768085953089964859545),(985,14314948152665208881180),(986,3481969),(987,1008886589873487968),(993,1139511872942645421),(994,27984887861),(995,1117012568181407864),(998,767560909431238121950898536470),(999,101167217483897),(1004,68727060529205),(1006,27985420348),(1012,38387564232372776082063408),(1024,68727597793300),(1025,114860497212376374477168672),(1037,227056064118871),(1040,1860038328989302806),(1041,8120664117),(1052,68727597834260),(1054,69823657410009289765077124),(1055,66524480446484),(1060,139100369059993),(1067,8301958157414907936913),(1068,711649014467035166),(1072,53332622835720),(1073,12102136096073541009416),(1081,684627416702812213),(1083,193521630584926),(1085,68727597834276),(1087,8818588629355476992134),(1089,29058572308),(1090,1013431976446271693),(1091,262463237744553761984097738756),(1092,1823994134646661126),(1096,33853833920188962826395664),(1098,5387052824447534415897),(1105,162730271219717),(1113,544997684566949905),(1114,72846082648514208631816216),(1117,162730942308357),(1121,1535784102480298022),(1123,1116972980930379896),(1125,1720444884831576111),(1126,314468809833471633322033012780),(1127,279240771163594772),(1131,6912925721),(1138,9408920465212465315952),(1144,210015244501051),(1150,8120827912),(1156,119688342168844044039979074),(1166,4686035998007800332320),(1167,1720444885033271358),(1168,1720444885033271327),(1169,188022797295638),(1171,139104932356148),(1172,140200551743650),(1173,1720444882952806462),(1174,3416421),(1175,169328817643540),(1177,1148554810352263384),(1178,1098977826827378841),(1180,3383639),(1182,56631157776406),(1183,3383607),(1186,1720444885033295903),(1187,3416445),(1191,1148557008301646014),(1192,131401304367238),(1194,140203706269907),(1195,99143944994498490449707086),(1196,8265145769249180598430),(1197,1035947775090065607),(1199,15905472565),(1200,1860038328989499417),(1201,170428463489046),(1203,22817726484),(1205,3383679),(1207,4686036011752165457980),(1208,572025877991751711),(1209,689133764974657566),(1210,981897982155882520),(1212,9408965509452861472912),(1216,134702322122872),(1217,105014904504479),(1218,196819964190790),(1219,572025880273862718),(1220,162739600302118),(1221,51682885156884),(1222,2555846082063747991168796903096350),(1223,140204712886453),(1224,2892087),(1225,3137889),(1226,65287750332474188973015172),(1227,1148541614803320991),(1228,3121461),(1230,140204511518879),(1231,1139534412930850964),(1234,3416405),(1235,436900846405025812),(1237,3514721),(1239,3449173),(1241,1148557009576886460),(1242,1783487581959700529),(1243,572025880273731615),(1245,139104999932085),(1247,1103500670391599254),(1248,860283745827127432),(1249,2531449),(1250,66524010545172),(1251,1148541610709139598),(1252,208915598770227),(1253,1139548159443640477),(1254,76473561092629649805295761),(1256,3416373),(1257,990891434361176212),(1258,1139543211641512124),(1259,139104395829405),(1261,74962293160181413769896056),(1263,2924885),(1267,208915598811187),(1268,3514709),(1271,999886538451083406),(1273,3383655),(1274,843829),(1275,1720444883154198590),(1276,1139534415481462938),(1278,981889732597473426),(1281,6912507921),(1282,972877035851686024),(1283,1139515721770090655),(1284,139100570386589),(1286,68727665008700),(1287,208915598811196),(1288,169328817643556),(1289,6912647176),(1290,32988905996296),(1291,162734633517064),(1292,69827377684511),(1293,3449161),(1296,208915598770267),(1297,10201726985),(1298,2916459),(1299,131953946140816),(1300,1139514621721690274),(1302,229256563998780),(1304,4612235510913610252320),(1305,76473782548131927001776290),(1306,68727597793340),(1307,22884777992),(1308,3025396646222932115473),(1309,1139531116677685405),(1310,170428463489062),(1311,4686022487209387999264),(1313,3416172),(1314,572025878663004191),(1316,74961702841846459052318840),(1317,162731278073894),(1318,140204712845471),(1319,8389533749),(1320,208915733127276),(1324,1085498367650930864),(1326,6912925718),(1328,16712007861),(1329,162730942447641),(1331,4686035998005317124127),(1332,53328461594641),(1333,23891640373),(1334,767606847874518218509843103762),(1335,2785331),(1338,12617900199),(1339,103912372674681),(1340,1071984270166999214),(1342,12752126013),(1347,963849490866053129),(1348,3468379744108309430294),(1349,3514697),(1352,9408979020801566482594),(1354,828759099332354205),(1355,22012280857),(1356,98966515687445),(1357,6936691930377139413132),(1358,69827377766487),(1360,2531348),(1361,434196),(1362,434201),(1364,1035913686403563541),(1365,208915598884977),(1366,169328347856916),(1367,8389533778),(1370,65894058146376852752597022),(1372,855785096418181265),(1373,8191210155471250104470),(1374,103915996954786),(1375,1098981675722277045),(1376,169328347742233),(1377,123159866179671),(1378,208923115102330),(1379,1771058585455820980232),(1380,8892402629995650343087),(1381,13209264933140576059430),(1383,563017030879035412),(1387,12818636853),(1388,851279847053607069),(1389,4169459609949052469280),(1390,4169450602749797728288),(1391,8120827974),(1392,2924841),(1395,571986291881926681),(1397,1148557009375518910),(1400,529886094070053533516959203366),(1401,1396185706023608345),(1402,153933775577095),(1407,139103456428220),(1410,186922815430681),(1411,1148521271421845649),(1412,8080520668436440973452),(1413,1121530462735098040),(1414,314470321470415540720478142508),(1417,1261021641035636744),(1418,8744693552372574724238),(1419,8117414164280441471121),(1422,3121509),(1424,1013430327178879174),(1425,9408699766287916875924),(1427,2810153),(1430,103915527094429),(1431,140204511600799),(1432,23891558405),(1433,544953148775759880),(1434,6789217052029919109233),(1436,66522601168916),(1437,193520556679200),(1439,76473561164705936614850716),(1440,1711437685778645052),(1441,68727597834343),(1442,22818234450),(1443,1148554810352263394),(1444,563017030207643677),(1446,229256563884068),(1448,1085470876638658719),(1449,1085491220154351823),(1450,1013428677844271263),(1451,196819494387782),(1452,1085491219751690447),(1453,1013428677374484637),(1454,1013431976647655581),(1455,1013430327178879133),(1456,229260523905149),(1457,119996218070688392208875524),(1458,3481957),(1459,972878684850667653),(1460,1121528813870317752),(1461,76473561187221734788710557),(1462,846777895888347281),(1463,1148555356685140143),(1464,22012633105),(1465,69827377963068),(1467,544992186069606422),(1468,119997324875349309134151684),(1469,572025880273731646),(1470,8117414171977157157012),(1471,8191286718314182787217),(1473,140203706310846),(1474,9408911461310067622054),(1478,8191210148874180280465),(1482,846776246755074196),(1483,117658348609669),(1486,7748506940007408914998317124788318),(1487,6912647188),(1488,22013337608),(1490,1085468677414076575),(1491,1080947483116970008),(1492,8301967182756440096913),(1495,9408924967160610390178),(1496,360305564053585928),(1497,132503500660909),(1498,9408924967159402348703),(1499,1351821),(1500,22817251353),(1501,180327491051528),(1502,1657386790648389669),(1504,17593863929864),(1506,1603468396938592437),(1507,131957301944485),(1508,229260792365237),(1509,1697874653382606856),(1510,1720444884026662943),(1511,140204712902846),(1512,139100570427554),(1513,102266460979345),(1514,1787965337627713540),(1515,196821105123431),(1516,14647975838707079176217),(1517,123314603042287727034376258),(1518,1396149972701011993),(1519,25503432811),(1520,1130522268155822230),(1522,24025874535),(1523,1585320401255530527),(1524,9150553421901131186296),(1525,1148557009576632508),(1526,9150589481488032718968),(1527,9335151500565008548002),(1528,14094708658023879139353),(1529,1148557008704381135),(1530,1148541614467711129),(1532,8855504629451168391316),(1533,2785347),(1535,968373436358566035),(1536,186922479886361),(1537,25502392427),(1538,22012362777),(1539,12617908287),(1541,9408961006405741690977),(1542,1148557009174143191),(1544,9335133486166498844693),(1545,9335133486166498844820),(1547,140200350449823),(1548,66523675017224),(1549,2433145),(1551,170428463259667),(1552,66526963695648),(1553,210015244632123),(1554,1842008534095642628),(1555,1013430876867526809),(1557,7969961827575153287318),(1558,208915598377019),(1559,544953148775776264),(1560,13577375657530682368048),(1562,33853833920188962826453008),(1564,2150170653798176453410861072367660),(1565,23891632164),(1567,1148550411030200482),(1568,208915598286893),(1569,170427591024662),(1570,6896331258171507348485471969230878),(1571,9298163434072474353694),(1572,27985420365),(1573,170437120507942),(1574,23891640423),(1575,23891640325),(1576,140204713017525),(1577,7464832944337904382840132078010414),(1578,1139531664151838868),(1581,1148550411634589886),(1582,180325276237849),(1583,1148555360108077246),(1584,153933775577108),(1586,162730942341125),(1589,32038969451238373051219972),(1590,162731278073864),(1591,66523675000840),(1592,27985059917),(1594,14093884496543492988990),(1596,1144011620587798544),(1597,1396143374825938969),(1599,1711554783766782029),(1600,9408686253838492180628),(1602,1085491219885858953),(1603,981902380337037398),(1606,74961665957369359581249686),(1607,1540282755714834454),(1608,1657393389933035568),(1610,9335169515514481582200),(1611,132503634845858),(1612,436900843049066504),(1613,1148550411634221218),(1615,999917328870326343),(1617,999917328869679127),(1618,132503769120913),(1621,1711436586065240109),(1622,6912647216),(1624,7010609527006506008721),(1626,1720444885033402462),(1628,16711876789),(1629,8117490733720443977873),(1630,963857187447447575),(1632,20670021685),(1633,15053002578593220976646),(1634,208924055150717),(1635,195721459155021),(1637,1144051206965936152),(1639,1878069767647412269),(1642,846777897163382932),(1643,22817177619),(1644,22817218565),(1646,66526963810336),(1647,131407076188294),(1649,1139534415280079053),(1656,846778996876394641),(1657,423386197889818655),(1662,210564866326588),(1663,7969822201690033627269),(1664,7969822189595405721735),(1666,123709823844559),(1667,1860055372158091323),(1668,972878684850651271),(1669,1585320400517308433),(1674,6789108968389319204997),(1675,77077839399883288928788628),(1676,307042983687519092713074475045),(1678,195721459277927),(1679,8892402629996657107120),(1680,14020088505348523270165),(1682,180327490461713),(1683,226504764604424),(1684,66527366127638),(1686,1148554810352263352),(1687,207265056219189),(1688,12987052816778119340063),(1690,544953148775776276),(1691,1585336894332600351),(1693,207262103019558),(1694,1121520012542263444),(1695,32038784983802034472189980),(1696,1085491220154351761),(1697,1121530462734844057),(1698,12349472829),(1699,1148550408748392593),(1701,631422266302677912840251293830),(1703,1130525566690705558),(1704,77077802650529023699435670),(1705,8120606740),(1706,1121520017173348505),(1707,1035907085978312785),(1709,1148539962515513494),(1710,436896998113927197),(1711,23891599413),(1712,8121016373),(1713,3088466),(1714,1085491220154384529),(1715,1148555360108077278),(1716,1139543209560907938),(1717,1148550411231813822),(1718,1148552610657870031),(1720,991314),(1721,981888634763567250),(1722,9408965478665529163938),(1723,139650795937950),(1724,69827377741911),(1725,11658617006050496389125),(1726,140203907473567),(1727,5503582216),(1728,5839126536),(1730,9187325324955051303060),(1734,2924853),(1738,139102919237789),(1739,1396149972902338585),(1740,136905573982361),(1741,1121530463808970968),(1742,843863),(1744,1135026966690889852),(1745,170428396429350),(1747,139100904914972),(1748,1148548761762881691),(1749,1139542662220849300),(1750,10939588632),(1751,98966516703367),(1752,12616982577),(1753,195720653725773),(1754,1035947774888738918),(1757,7969961814929628668051),(1758,1144031963700273247),(1759,9408884439712303276198),(1760,572025880273674271),(1761,711654512695975969),(1762,981897982155816976),(1763,9408852905719624155286),(1764,1085491220154261661),(1765,68727597834293),(1766,999917878961578119),(1768,14093884495994609451030),(1769,22012485711),(1772,9150292209824074612856),(1774,2271904729128194831414527776571396),(1777,1657386792662081584),(1779,1008926177124515936),(1781,9335047910074916995096),(1782,1148522921024987298),(1783,1067474069576982676),(1786,66527836299286),(1787,170431215026229),(1789,549710667369995814319500083332),(1790,180327491051525),(1794,15089733905814147612676),(1795,22012502033),(1796,8781690634857772073094),(1797,98966516727829),(1798,8120606745),(1800,140202632265839),(1802,991319),(1804,195721459277860),(1805,169328817643570),(1806,544992183921664025),(1807,626464157218677831915835392145),(1808,1135030266232406171),(1809,981897982155915292),(1810,1842008533156143110),(1811,14093884496544566591535),(1812,8302039248048468779060),(1813,855787295776981137),(1814,1085491220154384591),(1815,1085471976418918562),(1816,1116978479696379925),(1817,1144000077460652053),(1818,1008892088639291413),(1819,711654513232298005),(1820,9150296695278269636637),(1823,1044962120431878243),(1824,9150301217023463555192),(1825,8892375605650314879142),(1826,9150598491985956544632),(1827,9150598490336890331256),(1830,1067476821644902605),(1831,1103503968993730758),(1833,76471605575623301466964127),(1834,1720444884026376243),(1835,1013431426018943123),(1836,1085471426193268898),(1837,14093884496541143916583),(1838,1116979577530286167),(1839,1657386792527716400),(1840,9408956494009484279928),(1843,544953149178454036),(1844,74959267587872811111186552),(1849,9150233644879191466009),(1850,68010231796101449700802584),(1851,1044962118283944035),(1852,5030587289350263811487800436637816),(1853,9335169517714511872120),(1855,1261090910469521416),(1856,7047120136058947551240),(1857,4464242683972142899208),(1858,139104932790453),(1859,139104395952301),(1860,139102583685172),(1863,1139530566855147724),(1864,1071983719068778662),(1865,71939609662750368669941926),(1866,1585320400517718047),(1867,991252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755172 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x310c05389e70531 0x89c11282e9048e 0x2f5437d805b041e 0xfbc3a183bf0d22) (w 0x2a2c20a8c05152e 0x1b9c4d289471892 0x1f2c3e987130d8a 0x5a446d86270faa)) (q (w 0x7c468899f11ba 0x37403588d5115a 0x3ac44d80df01d2 0x2f020bbc0e71082) (w 0x3a5c46d418180d6 0xb4552889b1d0a 0xfaa016c8dd02ee 0x2e920c6c5fb198e))) (q (q (w 0x43c46d885b05e2 0x1a3a131c8790c4e 0x80c1cf872d0216 0x23642bd8539189a) (w 0x2a5c1f7803f04c6 0x2d943e58141180a 0x1d544d286c50e72 0x1ac45684550eb2)) (q (w 0xb6552889b005a 0x331a01fce251985 0x5dc0164263873a 0x233435d8a6c805b) (w 0x17fc21f8441077e 0x6e65f381b882ef 0x24b42c484691681 0x75c28c4299928e)))) (q (q (q (w 0x187c01743038846 0x4fc28888a6868b 0x15e439d80b6868f 0x26947448077068e) (w 0x229c45486270f96 0x38fc29b40b7827e 0x82c108821d113e 0xabc3868956843b)) (q (w 0xfdc3a1875d0e5e 0x12f411085311bc6 0x225c450857d0afe 0x1f443da87c908ae) (w 0x1746fe89a5082a 0x107456f8393043a 0x2a2c05b889d1776 0x189c3e5892d0fa6))) (q (q (w 0x22a42b288a71d12 0x1f2c521813f0b92 0x2de09f88a70c4e 0x4fe5bd84ef0789) (w 0xbc10ec57b0a21 0x28845ed402f816e 0x74c5ec40b78af6 0xabe30385ce8443)) (q (w 0xd1e1848b1d1899 0x18fc528851d0cb5 0xf162d3854a873b 0x38921f5c66f00fd) (w 0x7040a28143021a 0x114c08483bf0e86 0x54a084cbe71676 0xf5c32b410d81f6))))) (q (q (q (q (w 0x77c6d341458a1e 0xbdc42a8b51067e 0x21bc09a806b01ea 0xd1445383eb1156) (w 0x3d61f588ab049e 0x11520a9c1770899 0xedc01c80630d62 0x113420b82a90882)) (q (w 0x1f54389889702a6 0x25143e98a8b134a 0x944450823b18ea 0x1f2c4a3865b0cae) (w 0x18943e4896b0c7e 0x1152031c345114e 0x251c4d28803030a 0x22841c3806302a6))) (q (q (w 0x26943ea8713112e 0x251422b87d31356 0x195c12887c912d6 0x1f2c4a3863f0cb6) (w 0x229c1f588ab0c4a 0x18e454889d068a 0x225c3a18bd5086d 0x229c45083b90986)) (q (w 0xee42668cd9068a 0x54e1a288a71142 0x17fc22a823b0601 0x228440180d103b6) (w 0x251c4d28345114e 0x1f54389815304a2 0x9443e989ab134a 0x251c31f865b0cae)))) (q (q (q (w 0xd1445386250f96 0x22ac07a88a900c6 0xd140f6889d07d6 0xba4651854480c7) (w 0x3d62ff843b0bf6 0x22920a9c5830411 0x18e031802f805e 0x4220e0c2410f49)) (q (w 0x11fc028410983aa 0x229c70a889b09da 0x8b20edc063068a 0x77e0318e8908fe) (w 0x18a047c08f00c5 0x125c41d41ed8a4e 0x16344eb859d0586 0x2dec2fc88a90cfa))) (q (q (w 0x21541ab810f17ba 0x7b425f84ef0872 0x1f2438986c512d6 0x1fc03186270faa) (w 0x7020f6c345114e 0x2ddc1f483d50886 0x38a422e8461196a 0x25ac42a8527097e)) (q (w 0x22a43e48dc11272 0x226c7448627022a 0x172444b88a103da 0xd14453807f00c6) (w 0x1ffc03388fc8383 0x18c0e0840f0866 0x226a0e0c345114e 0x2f7205dc0bb027e)))))) (q (q (q (q (q (w 0x1f2c38989a514de 0x1fc1ab86250faa 0x159a09fc345114e 0x2a6474b41ed8226) (w 0x229c0e08063095e 0xc5413241c1868a 0x704454863f141a 0x4d4437813f10aa)) (q (w 0x1fe1a288a700fe 0x23c02884bf0175 0xd1445381df1152 0x207c03181db1156) (w 0x74c617405180fe 0x1c84191406380ce 0x14401740679112 0x136203804c805f))) (q (q (w 0x14642580e7105d 0x1fe43c82ef0515 0x23e0ca816d1961 0x270405f83df0115) (w 0x2af419a8255050a 0x237c6de84e28117 0xd2c06e82ef160e 0x21e407b830d0116)) (q (w 0x3fc03f885b03a2 0x350c07e884111a2 0x21e455c861b05de 0xce41bb407f85de) (w 0xddc72c837a8117 0x2fe55f8c968177 0xbbc30e83391092 0xce430e80be827f)))) (q (q (q (w 0x4fa05fc33906fa 0x1b9c030413f90f2 0x2d4a030c20d0e26 0xbbc37741c189e2) (w 0x77e077892e83b7 0x24ba0edc1db005d 0x285a104c0ef063e 0x8b614682a7150e)) (q (w 0x189a127cabd005d 0x347c4ac42559a76 0x326c6b383630cc2 0x192457581eb0b62) (w 0x99619c802e83d7 0xa0e15d8283001d 0xde2154c6910b09 0x19b2180c3350542))) (q (q (w 0xd7c59643459386 0xa844c1851e8773 0x13f437543d797a6 0xc4615a831087bf) (w 0xa34199cd450665 0x92446e43e9995a 0xfde1008ac087d7 0x100e30486030805)) (q (w 0x32aa09dc3710275 0x34a21b8c7491332 0x13a41684407821e 0x10de3218a0c85a3) (w 0x73469a44398632 0x111e15e87248887 0x1f2a229ce151215 0xb4a234c6250ba2))))) (q (q (q (q (w 0xce44d9898f178e 0x1bcc0dc8cdc8923 0x125e1f2859a8373 0x2f2a251c78b14a1) (w 0x201431280e700ca 0x124c29544c39082 0x385446f44938a52 0x138e70a88408993)) (q (w 0x51413a81a10a29 0x13445bd86470a26 0x26ac3e4896b0c7e 0x251c52882510fa6) (w 0xba0a2c6210f96 0x2cb45be41a19466 0x20ca13ac29d192e 0x8142da44f18076))) (q (q (w 0x145603c88d28a07 0x17c228bc07911a1 0x11f413f405380a6 0x11602288ea8a3b) (w 0xe4c25f843b08e5 0x14c6217852a8a4b 0x2aba2a2c0690cd5 0x7ce2b681f30a4a)) (q (w 0x2ee2292c12f07f9 0x21021e8c57b07a2 0x2d9425a454d80f2 0x12d638289e90e06) (w 0x62a2b3c05702b1 0x1b4c0ca45938af6 0xa9404c87868b37 0x12b425380088b4f)))) (q (q (q (w 0x170e55288348b77 0x173e5a385b11705 0x124e2498e750a55 0x2d941db805d0319) (w 0x2abc48745d18e72 0x237c21e80790492 0x1b7446f45db8706 0x6522eec5db005e)) (q (w 0x18437645e39c42 0x12d414987590e92 0x57c1568201089a 0x241c04d85eb823e) (w 0xab421e80790492 0x237c2ee85db005e 0x341c3a486f08bb7 0x1e3c3c286a900c2))) (q (q (w 0x18610082ad0a6e 0x15c70c8ae10d4d 0x332c5b48159121e 0x37407180f118d6) (w 0x12d455687490526 0x80455285c30902 0xab42ed89070136 0x245436585c28bbb)) (q (w 0x176a2e1c5db0bba 0x17762e1802f0a82 0x170c01781e50bb5 0xbc2aa85da8c13) (w 0x20d42ee88ed0b86 0x130464745558c12 0x2ab46c68e188983 0x140436845c38402))))))) (q (q (q (q (q (q (w 0xb9401e85a88bb7 0x248201ec2ad05ce 0x1c2c3f682ed0dfe 0x31ac35342ed86ae) (w 0x5643a4829300ae 0x38c07886e70d52 0x29ac2e1878f01ba 0x79401782ad0402)) (q (w 0x26c47188e70af6 0x31b22d4c2f516d2 0x386c02b831503ce 0x37437386a902b2) (w 0x80470c85c30f1e 0x45c0788c6a83cf 0xb9c55687490526 0x26c38986a9147a))) (q (q (w 0x12622eec201055a 0x154423b86098256 0x177439e83b10726 0x1554407835700d2) (w 0x309c276840f085e 0x1ab425680871aaa 0x23ec425886516be 0x12e43d7850503ce)) (q (w 0x150401782ad16d2 0xbd458586070c72 0x57c4da40878b52 0x31ac3538a4b00ba) (w 0x1b9c35487490526 0x14e407180f10f1e 0xab404d857b0b86 0x22d424945518402)))) (q (q (q (w 0x2d7c2a8882f16b2 0x15040178505102e 0x21e043882b104e 0x21c240847d104d) (w 0x210c11e885c810f 0xbc2aa8757078e 0x21f42ad8a611a5a 0x239a2d4c43d05ea)) (q (w 0x10f441385a9155e 0xba2d4c08711a2 0xab40f345c38aa2 0x79e31b861b005e) (w 0xbc0f3882b0aa1 0x170a0f3c6370c36 0x79c17a82f11056 0x3c216849283cf))) (q (q (w 0xd7c53c887f0b66 0xf1c40c82d10806 0x180c30286070276 0x24cc6cd88170aaa) (w 0x209441785050ab6 0x124e32a82f5103a 0xa3463684bd0dbd 0x170e02b8201152a)) (q (w 0x23946b68b5d0d59 0x3541e388570aaa 0x2e5c099886500e2 0x34f468481590b86) (w 0x20bc551850d01ba 0x2da431b84b911b2 0x35632a82ad0926 0x354099ccb9005d))))) (q (q (q (q (w 0x3562d4808703ce 0x14844ba85b300a5 0x3640cc84a7095a 0x206411e862f0276) (w 0x14b45a38555078e 0x38c705869700c2 0x2a8c2cb811f01ba 0x156c530802f055a)) (q (w 0x207441586550136 0x14e2418825087a 0x10f40298aaf105d 0x21c06a8483104a) (w 0x1b2c28b40538b52 0x36ac705406184b2 0xbc6cd8aa301ba 0x186426e854108fa))) (q (q (w 0x14c0228061104e 0xb9c18882ea80a7 0x186c17940618136 0x3561c983b0810f) (w 0x1b8a06cc6091079 0xb1409dc09b063a 0x364092883c83cf 0x26c2f58aa281b3)) (q (w 0x1cd212cc43d055a 0x1f62179ce07097a 0xe9424d431186ea 0x1fec67f897310b2) (w 0xbc6dd8593052e 0x142c432841d0622 0x70a188c66f08ae 0x36ec6b984990086)))) (q (q (q (w 0x70e0948b6707c6 0x3740e18693005d 0x4a41b98155062a 0x12045b483110192) (w 0xc4631f805305ea 0xdd648f88830fe9 0xe9429280471d21 0xdd40178dbb0932)) (q (w 0x55406c80dd097e 0x12e409483e316ce 0xdd60f98864808f 0x2da41a58287008e) (w 0x14c33782f50902 0xa1e2408374808f 0xa342bd841d0315 0x70c192880e8317))) (q (q (w 0x2184017841f0c36 0x15c06484b91546 0x4a40aa80dd07c6 0x12fc0c5848105ea) (w 0xa1c0948b6701b2 0x2da425c80470622 0x11e02982f50902 0xe8414381291855)) (q (w 0x12045b48053008e 0x2f14017404785ea 0x196c18a85dd0193 0x269449689471806) (w 0x25141ab87f50fda 0x18fc02982f5008e 0xd5c0e88a3e808f 0x2c1c40740d989a2)))))) (q (q (q (q (q (w 0x12f418a87351c0e 0xbd410084b5058a 0xbc15681f30972 0x2da40238555010e) (w 0x11e02982f50902 0x1cd406e85671775 0xbc10084bd1546 0x2da402380c3121a)) (q (w 0x14c30f86cb0902 0x8042a2404785ea 0x24d4678802f100a 0x12c4263860f0c9a) (w 0x282419f828d17de 0x2a8a061c8d910f2 0x2db46de418b81de 0x1de45b8850f100a))) (q (q (w 0x107443c8bc90e6a 0x1fc40241c38cde 0x1cd42aa8b710922 0xbc19c8bc90386) (w 0x2364061854d0316 0xfac30c80790d66 0x30e02382f500a6 0xc241fc85d10fc5)) (q (w 0x15ec2b68aaf04ae 0xe0c46c81c3883a 0x7ce029804711aa 0x8f409d8af10aa9) (w 0x210407180f11a5a 0x62c55188d91982 0xab41008551096a 0x21e446a81f3005e)))) (q (q (q (w 0x11e02382f500a6 0x14c6968a9d0aa9 0x2ae20f9c04705ea 0x96401782579bda) (w 0x1ce4703880f160e 0x10f42aa844d0eaa 0xbd402988fb153a 0x7ce0f984b9008e)) (q (w 0x2aba12bc257160d 0x7cc0238287887a 0xa1c41740478186 0x20cc54e85551266) (w 0x142c22b8079090e 0x70a061c04700a6 0x11c41780531056 0x7ce17885728387))) (q (q (w 0x374705833f1825 0x20cc0f9802f1546 0x255a0f9c0470386 0x2eec1f6805d0942) (w 0x12f470587351bd6 0x26c15e82011546 0x288c14588188623 0x1de42878bbb09a2)) (q (w 0xc9620e881d0e6a 0xbc419283391791 0x7cc188802f0686 0x14c29d81c31066) (w 0x70e023882f0186 0x1c047038c351495 0x1c2c36f87350276 0xdc425e8cc10526))))) (q (q (q (q (w 0x804156863f096a 0x7ce55180f101c6 0x59c57f82811c85 0x156c30c833f0b2a) (w 0x24a46f785ec82cf 0x15542e785b11936 0x382c0b3883303e6 0x20744158aa301ba)) (q (w 0x156c530802f0b92 0x59e02980470386 0x302c52c84f70965 0x156c28585b11936) (w 0x38c078813a8503 0xa040f985548527 0x172440e882b1066 0xbc061882500a6))) (q (q (w 0x11c0e1855b14c2 0x10ac2f840c382ce 0x381c2d987f7054e 0x12f470587351bd6) (w 0x59c06182011546 0x70c2ad8a61005e 0xba023c04700a6 0xd9c0e440539b0a)) (q (w 0x2043d140c3812e 0x1820b3c0c3032a 0x45465e41c380be 0xa06007838a8393) (w 0xc462568e57094e 0xeba140c0130501 0x192c747432581ce 0xb362de82cc86cf)))) (q (q (q (w 0x201c5b88bc90e69 0xbc430d8abf19e2 0xcdc1c188e70972 0xf444214371805e) (w 0xbc1c188e706e2 0x394c42e4375808e 0x2f040e6808b06fa 0x1ac1ba80450672)) (q (w 0x4d41b88e351086 0xe0c25c82f1008e 0x2abc0284339805e 0x4d41d780dd02d2) (w 0x2f44022843d008e 0xbc17883830972 0x11c19c8541005a 0x7c0234051805e))) (q (q (w 0x4d4561802f00a2 0x1442858133008e 0x1842c189c880a3 0x1c8c191413385ce) (w 0xce6530802e82d3 0x1fcc32b81f10ced 0x7c631f809b0fca 0x2bd43958e2516c5)) (q (w 0x308c0f843718136 0x7c63a7896b13d2 0xdd625484b10501 0x11e0288aa5008d) (w 0x1c4c35481e705d1 0x10bc2934051855a 0x393c20282ae83cf 0x18ea157c4ed0c06)))))))) (q (q (q (q (q (q (q (w 0x14c21c1c0470abe 0xcdc017438b895a 0xf1e17886ee8763 0x28e2178c2f1005d) (w 0x2f4a1e8c43d01ce 0xd6c18943e38ca2 0x552189c337056e 0x18f4562435b8252)) (q (w 0x422202c6810bde 0x1f4c4d587d50d8a 0xa9c187442b8c4a 0xcdc1a2802e861f) (w 0x325c60b4345862a 0xdec19b82f6885f 0x43c03142f786f2 0x5160a28b7280c7))) (q (q (w 0xcde1bd8d6906ed 0x1a0a09cc3f30271 0x2ed2243c5b91592 0x3f401744918a02) (w 0xf2c27b816281fb 0xae615c802e82c7 0x2fd2177c2ef005d 0xd0401744938166)) (q (w 0x816102802e8683 0xba24dc935005d 0xb6401742d585aa 0xb5e16b802e85b3) (w 0xba194c329005d 0xb6c0174335866a 0xb4e169802e85b7 0xba080c101005d)))) (q (q (q (w 0x3dc01740f981f2 0x3fe07f802e81ef 0xba250c61b005d 0xadc01744a98c3a) (w 0xcbe197802e856f 0xba258c981005d 0x272c01744b3940a 0x145e56c802e8a1b)) (q (w 0xba292cbb3005d 0x1f0c01740238046 0x1516514802e8a63 0xd222a6cab9005d) (w 0x2ffc0174349857a 0x156e55f802e8aab 0xba16ec2dd005d 0x263c01745679792))) (q (q (w 0x164e62a802e8ae7 0xba00fc01f005d 0xa2c01745959646 0x16a6377802e8517) (w 0xba2e1ca91005d 0x274c01742bf857e 0x174666a802e8b9f 0xba2eec9bb005d)) (q (w 0x13e401740db81b6 0x7960f2802e89f3 0xba2f5cd95005d 0x1f3c01745ed9b76) (w 0x186e15e8dae8c13 0xba30ecc81005d 0x345c017462d966a 0xaf615e8e0a8c5f))))) (q (q (q (q (w 0xba318c7a3005d 0x267c017463597a2 0xcc6198802e8c6f 0xba323cba5005d) (w 0x1504017465d972a 0x135626a802e8a83 0xba01dc03b005d 0x171c01745578aae)) (q (w 0x16d62da802e8b8f 0xba278c4f1005d 0x2ec01740bf817e 0x4fe09f802e8177) (w 0xba03fc07f005d 0x22c01743018602 0x140e281802e8117 0xba330cc51005d))) (q (q (w 0x95c0174087810e 0x19ae5b0802e84af 0xba0b3c167005d 0xc4c01743c7878e) (w 0x58e23f8162805f 0x244a0dfc1bf08b1 0x4ea189c8db1cba 0x24bc4e2811703fe)) (q (w 0x342222cc963147a 0xd9c333461b8c36 0xbbc16e43679a0a 0x209474b80dd01de) (w 0x12bc271887908d2 0x7144f789fc8ccf 0x96c15c82da8cdb 0xdbc4c189fd017a)))) (q (q (q (w 0x96e5d48099038a 0x130e40281d90985 0xbbc244873f06cd 0xd9e254826517de) (w 0x18943e5892d14d5 0x15e430f887906ce 0x138a339c6670cd2 0x19cc18a833f03be)) (q (w 0x1f54354866706ce 0xd9e43c861f0c4a 0x41c0e484f50ad1 0x247c1fc876e8ccf) (w 0x1822339c63f0cee 0x884412869385de 0x1b1445688d50e86 0xb0c40283f90faa))) (q (q (w 0x236431f86770b3a 0x1f2c4a38a510af2 0xd9c1f5891f09ae 0x88631287c912d6) (w 0x694056821f0155 0x17fc17382e50356 0x88463f80d107b2 0x26943ea86af0e26)) (q (w 0x16741618805123e 0x18fc3e4896b0cee 0x251c528857911b2 0xd9c1f586250f96) (w 0x1dc40748b788157 0x34427084550bfe 0x19ca056c9a50776 0x209405680d1882a)))))) (q (q (q (q (q (w 0x2ac42d8b5105de 0x22b443c88d50a16 0xc544d287d50e26 0x23643e589470cb6) (w 0x25ac33b891f07f2 0xfac31f86250f92 0xa4c6a940ab86ce 0x1c4c46a80ab147a)) (q (w 0xfac31f865b0faa 0x18943e5894706ce 0x65403a80a88157 0x71c046814700d2) (w 0x201414683770a3e 0xde464b816d054e 0x5340cc408d90f2 0x321c21684ad16b6))) (q (q (w 0x78404684f309d2 0x63c283813502da 0xfac28582ad0a0a 0xde464b885b06ee) (w 0x130c412408d90f2 0x23411d82ef0306 0xde434a82a70daa 0xd5c1aa834f06ee)) (q (w 0x187c46c80ab0696 0xc543ea86af11aa 0x18fc32d8a5104a2 0x1f2c4a3836707d6) (w 0xd9c1f5855d0c4a 0x23631287cb128e 0x180c307825305b5 0x2cbc60b842f0ad2)))) (q (q (q (w 0x187441281c909ea 0xbf4083845501ba 0xfac43c82f90632 0x26943ea871306ce) (w 0x23426486250f96 0x3b463540a9862a 0x34fc22684550882 0x1f2c4d288ad11aa)) (q (w 0x83412880a90c4a 0x4f40ff8bd48157 0xa4c22c844f138a 0xd9c1f588ad0156) (w 0x26943ea86a90e26 0x1a6437686250f96 0x94446a820d0de2 0x35ec22740ab8152))) (q (q (w 0x2ac17380610bfe 0x2354106822f0e3e 0x1f2c4d287d50e26 0x2ae12880a90c4a) (w 0x2094073811300cd 0x17fc22780dd0c3a 0x2ac51e82e505d6 0x1c4c456887904a2)) (q (w 0x18943e589a50faa 0x2a418a808d0992 0x209459781c880cf 0x37417282930c3a) (w 0x20044e4863d077a 0x21e446a80670cae 0x1f54389836707d6 0x132431287cb128e))))) (q (q (q (q (w 0x265a033c315011a 0x2a641281c90912 0x2a4205842f0621 0x72c271868706ca) (w 0x7243af84f506c6 0xfac43c861f104a 0x41c04684c906ce 0x187406e82388153)) (q (w 0xd9c1f588790152 0x2dba054c08d0992 0x196c412863d05de 0x93c27183610ebe) (w 0xfac43c80a90762 0x18943e5894706ce 0x2a6033808d0992 0x1d24055c43718d5))) (q (q (w 0x28f449780f101c6 0x1f543548713055a 0xef450640ad8c4a 0x235403380ad0152) (w 0x19e1b383eb115a 0x236444485830de1 0x1a0c31785b1104a 0x84413880dd11a6)) (q (w 0x190c174844f041e 0x197c2fc863d0bee 0x22b443c88d50cb6 0x1f54389836707d6) (w 0x18943e58947134a 0x19c1a5808d0992 0x1d2405582e88153 0xab449780f101c6)))) (q (q (q (w 0xfac45688d50152 0x1f54354871306ce 0x5e422740a98c4a 0xc7414989c503fe) (w 0x1f2c4d287d50e26 0x9345a640ab8c4a 0x2ee469f40ad84a2 0x2ac1778825015a)) (q (w 0xd9c1f588d504e2 0xbec31287cb134a 0xd2c054831506ee 0x1a2c3d940ab80ce) (w 0x89c1118059049a 0xbbc412805f1802 0xba42ff82ad056a 0xddc1bc828d0156))) (q (q (w 0x22b4054831505f6 0x1f5437386c50e26 0xd2c31287cb134a 0xc04543405980ce) (w 0x1b9c2e48667044e 0x16417186250faa 0xbbc4128379051a 0x1324033834b06ee)) (q (w 0x8b446940a9811a 0x209405488d91936 0x21e41bb837905de 0x132431287d50dce) (w 0x2a6033834b011a 0xbbc2a685a912f1 0x1d7c32d88250c7a 0x2a418a83b109c6))))))) (q (q (q (q (q (q (w 0x251c1b383eb10f2 0x23426486250f96 0x542054c0670696 0x1bc2055c37b1312) (w 0x1adc090834d06a6 0x38aa000c0010d2e 0x356c1b28951165a 0x216c27a89c70d0e)) (q (w 0x41c43c80330236 0x4d41a28446815b 0x38c06641218c3e 0x16431287cb134a) (w 0x7fc4e240cd8152 0x334000815181e2 0x141c3a480ad0242 0xd2c02c82df0152))) (q (q (w 0x1aa404684c900ce 0x22b446a86250faa 0x1dba02cc36707d6 0x3ec0184067891e) (w 0x23607384428063 0x221a054c24500c1 0x2b615682e90e02 0x234c381868d0c2d)) (q (w 0x3361788201008e 0x8040668ac105e1 0xd3c05640cd85e2 0x2b60ff81f9147a) (w 0xc5419f80e5058d 0x31344ef8bb881cb 0x39207dc6650af2 0xab409a80fb1542)))) (q (q (q (w 0x1a34056861681cb 0xfdc37e8703127e 0x234c45688d50422 0x192407240ad808e) (w 0x98442080ad11be 0x234c30f88790a6a 0x2b606680eb008e 0x39639f8d050501)) (q (w 0x3ee00780091569 0x48615b832f05b5 0x247c3f689470ce1 0x86010824e8357) (w 0x30e0b380c30a2d 0x59e635844b0d2d 0x35920f0c0dd0281 0x1f2210fc4e7094e))) (q (q (w 0x1a02110c7d50d42 0x922116c64f09ee 0x48c000422f80f2 0x17fc22082e905ca) (w 0x88610882208247 0x27cc1a58e111309 0x95a124c7c90442 0x166c0ce425385de)) (q (w 0xb7e11a833b04e3 0xb8e107811b05d1 0xbe6276888517e9 0x33606682f51049) (w 0x2d4218ec29b06e5 0x21a197c337140e 0x234c1f480878906 0xcde46d80cd008e))))) (q (q (q (q (w 0x2f321a2c57b068d 0x11521a3c50f1326 0x251c32080af030e 0x168c2d086af134a) (w 0x2b7403487830ef2 0xa5c211851915b6 0x9e45138242815f 0x99403f837d0a62)) (q (w 0x21e427c808b027e 0x2362045c8db019a 0x11c46988ad015e 0x20140ee808b11ba) (w 0x236c19b88d100fe 0x216c20f8a44827f 0x4fc1e385df11be 0x237419b88d110f2))) (q (q (w 0x236c03f88050116 0x11c1a288d280ff 0x61e15b8652827f 0x33403f82bf0cba) (w 0x33f44a2407f91b6 0x260c46f885b0c7e 0xc5446e887906c2 0x20140ee80ae84f3)) (q (w 0x9e405d854d11b2 0x234402388d3115a 0x237446d80cd066e 0xcd443c824f0116) (w 0x11c469856f00fe 0x325c1be407f91b6 0x128424d83b1056e 0x1a47408376815f)))) (q (q (q (w 0xa9c64b88050656 0x9e61088879051a 0x66c46e876311bd 0x84405782791412) (w 0x21e446c823d10b6 0xcdc468804711a6 0x1fc42088db019a 0x237c3b1885a815f)) (q (w 0x28240cd8a9511ba 0x33419b88d110f2 0x234c108807f1082 0x234a03fc8db008e) (w 0xa3446d8047195a 0x4fc057407f80fe 0x1fc04588dd11b6 0xd74315865c80ff))) (q (q (w 0xa340348c6e8117 0x33c41be8201100a 0x1fc045835d10f2 0x1fc0778d528117) (w 0x1d4404540af9082 0x6a40c440cd80fe 0x3042ff807505ce 0x2014227830d17a6)) (q (w 0x108c38986cd134a 0x33743ea87cb081e 0x23640e886211842 0x3f42d480f71082) (w 0x37402c88d1019a 0x1fc1a588790116 0x1d61b1885b06ba 0x1d4127833b015d)))))) (q (q (q (q (q (w 0x1fc43c810306c2 0x22e6e5807e80eb 0x2ae23781070155 0x3743ea87130dce) (w 0x234c41f86230422 0xdec1bb8c9b062a 0x2be03f807510f2 0x234c06e82110155)) (q (w 0xddc18a82c1107e 0x23743ea87130dce 0x2bc46c808b0c46 0x1fc46f807510f2) (w 0x2ae2ab89788117 0xc541328a0f11b9 0x236431187cb128e 0x237c43c808b0b52))) (q (q (w 0x237c03a837700fe 0x305c18a882280eb 0x234a045c8791936 0x76c03f808b1ac2) (w 0xc542b8408b90f2 0x234c64d83790c46 0x2be15688791ac2 0x14b420780d50ab1)) (q (w 0x313c2bc85370bde 0x1640f540c18032 0x235409d88dd1d0e 0x330455680c110f2) (w 0x45c10585b10402 0x37dc17382e511a6 0x1c4c354892d1516 0x188c3ea87cb0fa6)))) (q (q (q (w 0x2bc1a5810306de 0x21e40ed8075055a 0x1fc045885b0cde 0xb4412408b91b2) (w 0xf9a045c08b015f 0x93c010829b012e 0x30673085288043 0xb6a01cc0390d35)) (q (w 0xd42066c341040a 0x74469b40d589a2 0x4fe20e85d28277 0xed201ec0eb0079) (w 0xaec1d440eb8e5a 0x256a0c4c47d1642 0x1834239852308ce 0x11c1e581888353))) (q (q (w 0xac1f085e28313 0x233409e41eb896e 0x10fc38a86b508d2 0xbe326802e827b) (w 0x10d2075c71501d5 0x57c3d0420584a2 0xfbc1d942798b16 0x43c046429b876e)) (q (w 0xc3625589d48577 0xcdc195c07900b1 0x5fa1a2c07700f2 0xcb419f833d17a6) (w 0x2064197837706f6 0x5fe40e834b06ae 0x10ec13082bd08a1 0x11ea130c81d0c0e))))) (q (q (q (q (w 0x37dc414832d8742 0x5fc4b1810704c2 0x1c4c26e84eb0796 0x63c3e589a50faa) (w 0x20a20bfc61f068a 0x5fc41a8bf31abe 0x5fe3e5892d068a 0x189a130c2bd08a9)) (q (w 0x288c509417f82fe 0x11c23e8829020a 0xd140bf84dd1062 0x63c197417f954a) (w 0x1f1c0238db4831f 0x1e419b80ae865f 0xcde27287c6815f 0x213440889d70a92))) (q (q (w 0x5fc57381cd03a6 0xcf605780771062 0xd462768929179d 0x1dc19e818f10cd) (w 0x39ec74383511226 0x63e057888f02fe 0x10b419ecaa512e9 0x338c0bf833c86a3)) (q (w 0x63c23e851d06a2 0x2be0bf80af00ee 0x19a418a82bd125d 0x1aa4255858d13ae) (w 0x63e05786270faa 0x20a215ece0d015d 0x90c6268a751c86 0x5d42bc8aff0bce)))) (q (q (q (w 0x98439d833f0a4e 0x129427289f91d0e 0x5fc15e881d12ea 0x189c3e5892d134a) (w 0x2bc0c7832b015e 0x157c31940af868a 0x20c423e80470c32 0x205a0bac0af154a)) (q (w 0x63e18a833f03be 0x14cc2fd8b4517f1 0x77e334857904c2 0x24b44d280af0956) (w 0x1f54354818f0f96 0x12940ef42618c4e 0x5fc0c782610502 0x26943ea86a9015e))) (q (q (w 0x2be31387cb125a 0x5fe2558e4d0cd1 0x2be0ba8e0d015d 0x1e419580ad11b5) (w 0x2b61a280af09ba 0x2be5d4866d04b5 0x183427586390351 0x63e5e0883082eb)) (q (w 0x396056826501c9 0xe242f4831717c1 0xa0c004801307a6 0x18340ba80e50b1a) (w 0xd1413285dd0cd2 0x3ea072c27f015a 0x39ec71189750576 0xd14056854109d6))))))))) (q (q (q (q (q (q (q (q (w 0x39425584af04fe 0xf4c0988dfa81f7 0x4c600780090026 0x4c20bac5610be1) (w 0x9fc1a280fb16b2 0x3a0a07dc0e50956 0x3714511813181ce 0x10cc73d8e2312ea)) (q (w 0x150407d8b5516b2 0x12bc13f8345015a 0x23f207dc0e50956 0x3a4c47a41a99446) (w 0xa5c563820b0422 0x2134485881103b2 0x288c08381a91062 0x103c1ff83fb08f2))) (q (q (w 0xd14056854116aa 0xa0408284eb095e 0x394255827f01f6 0x7341ab88ce8353) (w 0x219c4898e3103bf 0x2cc47e8831109a 0xeda059ca23081e 0x14a212dca23174e)) (q (w 0x2b42a083450166 0xa0408284eb095e 0x394255827f01f6 0x18dc71840b38352) (w 0x2fa423d40e581ba 0x183408087c707f6 0x18dc2f5817f0a4e 0x213427784af0a1a)))) (q (q (q (w 0x63c0e981d910ce 0x20c4035826501ca 0x150440883450a82 0xa1458a40fb815a) (w 0x13bc27583690f8e 0x19341b78e470a4e 0x177433489cd0c96 0x223c25482650ae6)) (q (w 0x41c05741058a82 0x1b1443381410132 0x11544268759039a 0x129428d85211cf6) (w 0x3940c78105095e 0x20c403580fb0c6a 0x15042548265111e 0x2660598345015a))) (q (q (w 0x84422a832d1551 0x10ec17382e5020e 0xd2c057c44d0bfe 0x1c4c059851b095e) (w 0x189c3e589a50faa 0x1bc2072c099068a 0x12f207dc09b02ce 0xd541a780fb03fa)) (q (w 0x110422a8e331176 0xde4146844d015e 0x24b451280e5129e 0x1f2c38986e7134a) (w 0x2b413286270faa 0x146c2578099068a 0x11a471140af8166 0x12ac25280af12ea))))) (q (q (q (q (w 0x2be04c8345095e 0x14cc2c985fb1689 0x3a1c2c68009040e 0x19a42bc85dd0c96) (w 0x26941c740b384ca 0x15e431387cb125a 0x2b413280af0cd2 0xd5c71b40e58132)) (q (w 0x5fc25f84ef0cf2 0x39406e86371c66 0x15cc1a280b30502 0x1774325863d04ca) (w 0x24b44d280ad015e 0x189c3e4896b0f96 0x38b42cc40b38132 0x164c12e84eb0782))) (q (q (w 0x2bc132866901ba 0x1252072c0b3015a 0x10a41fd825b03d2 0x177430683450a4e) (w 0x1f5436280ad015e 0x26431387d31516 0x38b407280b309d6 0x26605780b309d6)) (q (w 0x1e404c802d09b9 0x1041d94099868a 0x28f201bc0370083 0xd5449f896b1cb6) (w 0x2be54e822e815b 0xedc1d680190071 0xe60f5819c8033 0x1d2059c4231a15)))) (q (q (q (w 0x1fa03ac2ef0cde 0x237a072c2ef0c12 0x9942b3407580ea 0x18843e580e511ba) (w 0x23a2072c07f05de 0xbbc0ac410583ca 0x251c176416781fe 0xb64108865b0556)) (q (w 0x23a402384a111c2 0x5fe2e3863f16e6 0xec0bf8d7511d9 0xc541328335049e) (w 0x59c01280230aae 0x1c177835b10ba 0x159c3e5416781fe 0xbbc132817f8c4e))) (q (q (w 0x63c349803a831f 0x59c24088e9031f 0x1654342416781ca 0xa6c0c641a989da) (w 0xb8c0c6c907089a 0x1c4c5b9886b14de 0x1f2c49689a50faa 0x7a631387d31516)) (q (w 0xb9c03085fd1691 0x1c2a0f5c8ff002e 0x18fc1ab81eb145a 0x7a44898867109a) (w 0xec418a80570a82 0x942ab81a90046 0xec1ad8107000e 0xb7423f815502b2)))))) (q (q (q (q (q (w 0xbbc00380ff02ce 0x3504038415581ca 0x26520b3cb7b097e 0xd2c0b384b301a6) (w 0x1c4c4d28a7706ee 0x126431087d50f96 0x150446380770076 0x34e23f82ef0bda)) (q (w 0x40c62d8dad0f3d 0x231c09a84ed03b6 0x17b424c85250a82 0x1db20b3c47f05de) (w 0x11fc2f6816701a6 0x182401d40d385de 0x12a413282d682cf 0x3dc2e880da8353))) (q (q (w 0x3940aa80d30f6e 0x18b447340db85de 0xc545b988ed03b6 0x6a401d887d01b6) (w 0xbbc3db80f70572 0x414072815501a6 0x34e072815501a6 0x9942b983e51365)) (q (w 0x184c16b40db8952 0x15946df40f78c0a 0xec5b988ed03b6 0x23a418a8265049e) (w 0x18540fb82d4820b 0x52c1fe82290c0e 0x59a0aac12b00ae 0xbbc1bb41678952)))) (q (q (q (w 0x93c10b810483d3 0x79400683a503d2 0xc6c19086f0820b 0x3b407089470d2e) (w 0x239c31082390f96 0x99c5b988ed03b6 0xec4127803b1086 0x238c04d831504ca)) (q (w 0xadc0b382d481c3 0x1a40fb880717a6 0xbbc1088a170446 0x18843ea86e7051a) (w 0x41447080e106e6 0x23a41778033001a 0xbbc0bf40e183ca 0x11da076c1e511d2))) (q (q (w 0x15430880f70296 0x15609583a50ab2 0x23b2076c0ed01c9 0xcd401d892916e6) (w 0x384076831504ca 0x3407281e511d2 0x2dcc0c640e181a6 0x26944968a8b00ae)) (q (w 0x3b631387cb0fa6 0x321429583e502c1 0x244c1ab81ab1216 0xc5412780ed10ce) (w 0xa741be40ed8a82 0x167c02a88f481ef 0xa5c21087e90b3a 0x26fc2ad40559216))))) (q (q (q (q (w 0x15407b85250486 0x2044433891306ae 0x10c036809f0a82 0x13ac00780ed0092) (w 0x12fc27784e509da 0xec09581571b9a 0x34019807708fe 0x55447c404385de)) (q (w 0x15c5bd8c1b142e 0xddc1be834b051a 0x13b4275800f01da 0x373425f84ef09ca) (w 0xec684812b02ae 0x34019807708fe 0x34c070804305de 0x36b4440403381ca))) (q (q (w 0x3f41d8865c8087 0x15619a85028093 0x26c0a2813902ed 0x1f244b587d50e26) (w 0x364487409f8c4a 0x131a069c84b10ca 0xa2a06dc64901b6 0x107c51840e185de)) (q (w 0x11b4037881103ba 0x3b44a2886681db 0x213432d87db12d6 0x3fc17783150762) (w 0x1fb44a240f78c7e 0x11b443381058cd6 0x39417780f70046 0x3de07f818f0066)))) (q (q (q (w 0x326209cc9c10639 0x4e440881d700d2 0x2edc236886709a2 0xcc42da80230486) (w 0x15407b803b04ca 0xcc07282ef01fe 0x29a2011c18f111e 0xb4c42680dd03ba)) (q (w 0x63c01982ef0092 0x49409588c68093 0x1240fb82f280ab 0x1260c788110066) (w 0x196c3f08a1b1c0d 0xc54132803b0c7e 0x63c48988110092 0x12fc47840498066))) (q (q (w 0x2d2466381cb0efe 0x1e244c180970736 0x1cd43f685fb087e 0x1f742a787e110ce) (w 0x99c31f865b020a 0xcd4127803b109a 0x26c18a82650762 0x3de44788ff05de)) (q (w 0x3264d787890191 0x63c024888f01c1 0x107405f890a81c3 0x1344082850f0076) (w 0x159c3bc80e110ce 0x8c02a804901ee 0x394177888f1226 0x3940f2818f0066))))))) (q (q (q (q (q (q (w 0x28c40768e388047 0x17dc5574049883a 0x213417780ff0092 0x2042024c1e51216) (w 0x7440ee8867171a 0x154342863d1462 0x30fc485841d0092 0xcd4494824f062a)) (q (w 0x7941d8884d111e 0x242a024c2650076 0x12425f856d03b6 0x223c01982650076) (w 0x63c072802303ca 0x79444781da8067 0xec25880da8093 0x15ec18440db85de))) (q (q (w 0xbbc06487e101b6 0xcc02481e51216 0x8e072818f0046 0xce44782ef0a99) (w 0xc5401181dd1239 0x24441d8884d1226 0xcc408404984ca 0x223c19a89830092)) (q (w 0x19740f7861c8067 0x239c31f80d28093 0x385418940c9921e 0x14c01180d388ae) (w 0x119448940db8092 0x14c01d8e151216 0x12401182ef0352 0x12632e82ef030e)))) (q (q (q (w 0x8c4768a1910b9 0x38670a891280a7 0x191c32982b701b5 0xbbc32e81ef0092) (w 0x36e70a888e8093 0x94c18940e58516 0x8c22b8e15111e 0x21c01182ef01ca)) (q (w 0x8a4593892281cb 0x1a1c0fb828d097e 0x76c055806906f6 0x93c08e83610c5e) (w 0x223c43383131022 0x21c02482ef1c2a 0x3b6072802308ae 0x1a448584211b01))) (q (q (w 0x385444788110c8e 0x21c17780e501da 0xbbc1bd40e58046 0x2ac012807081db) (w 0xa745e98d0902b2 0x223c127892901da 0x124194833505de 0x8c22b80e5090a)) (q (w 0x157a012c0231c2a 0x93c19c8047053a 0x10c49482ef06f6 0xcd409a8025008e) (w 0x73c40340258092 0x1c66e1885d1086 0x23a4023879511c1 0x260c1bd828d1c2a))))) (q (q (q (q (w 0x23b4471897110ba 0xc5417780230136 0x942e484b9066a 0x124132803b01ca) (w 0x2cc3ee87788157 0x2ac54e8851102a 0xec1d883150046 0x2ae024802504ca)) (q (w 0x2ce4288d5d10d5 0x36f4059863f12dd 0x2172076c43d08ae 0xd2c07688ed12e2) (w 0x2ac145854d01db 0x8c17785c90972 0x99401d83b1062a 0x2ae01280e50092))) (q (q (w 0x32415380ed06f5 0xec1d8831505de 0x94072804904ca 0x36a064c0230156) (w 0xa2c6d68881008e 0xbbc01181350192 0xce01988e88193 0x2ec48780af11cd)) (q (w 0x2ee02380431306 0x4d405d8e150065 0x12419a82ef0046 0xce055802501ca) (w 0x10f4029891d0165 0xec1d883150046 0xcc038802504ca 0x1241d880e50192)))) (q (q (q (w 0xce70a88e8804b 0x12614b857b1165 0x7c2029cd9d0045 0x2b3c6bc84d3078a) (w 0x24e421e831b074e 0x27a43f2874f12d6 0x242c117863f12ce 0x26c48983130c8e)) (q (w 0x213444780dd08ae 0x3854177802501fa 0x2dc440840718046 0x1c40ed82531216) (w 0x3744b387550e72 0x8c70a8025111e 0xea043c08700e3 0x8c22b8515153a))) (q (q (w 0x11c029808711c2 0x342c404403b80e2 0xec47c82531aae 0x26943bc808711c2) (w 0x11c021884512ce 0x37407e805300e2 0x9609a8023004a 0x367402388ef04b2)) (q (w 0x14e15685c48077 0x1c6092848d08d5 0x21e2e482f50705 0x187c01d807f0902) (w 0x2ce10082f28157 0x15bc3fc40bb804a 0x205431d85e50336 0x2ac05d8809101e)))))) (q (q (q (q (q (w 0x11c02182f5004a 0xec03f8481026a 0x2b5c42240ab8c3e 0x94153819b06f6) (w 0xbd409a80470086 0x1fc24082f50706 0xcca05dc61f0076 0x9405d88f918f2)) (q (w 0x28e05182f5008e 0xec03f8481010e 0xe0a043c0ab0c3e 0x187c01d807f0902) (w 0x2e7c3cf40bb85ea 0x102420081be8193 0x3245b3806f00fa 0x1c6038824304be))) (q (q (w 0xdec3038349060e 0x2ec1538d9906fa 0x21c0c180ef0c36 0x10c17a80250156) (w 0x120432a8135008e 0x1f630f803b00fe 0xd24183861b00e1 0xdec0c180ef0c0e)) (q (w 0xa9c0518d9906fa 0x10c17a80250b92 0x120432a8135008e 0x1c630f803b00fe) (w 0x17940cd85051085 0x9409a8043055e 0x366402380bb0c76 0x1fc24082f500fa)))) (q (q (q (w 0x280a021c61f0076 0x10c47c88150402 0x9402380bb00e2 0x12b42168c268087) (w 0x6245ac832f00e3 0x14144fa88e1108a 0x1fc2408025008e 0x7ca01dc61f0076)) (q (w 0x172401d89f511de 0x2ec0218025008e 0x1e3c23887848077 0x1b2c47b89031abe) (w 0x9401d822f00fe 0x12f201dc61f008e 0x189c3e580438402 0x21e02388e900fb))) (q (q (w 0x182c23d80b50ab1 0x316c6b3895506c2 0x28e2d884fd0742 0x8c4038063104d) (w 0x2ae2f780870862 0x30fc1b1859110ba 0x23a464d845718b6 0x8b40518de7008e)) (q (w 0x210a05ac87d0b62 0x43c61781cd05ee 0x21c011882700d6 0x326c22b804711d2) (w 0x2d4280885d10fa 0x40c2c880aa8047 0x2d4280885d0046 0x115c11680a31bce))))) (q (q (q (q (w 0x326c02388e90b62 0x474410402390fa 0x8c70a88d0810f 0x39a2051c04711d2) (w 0x24a41bc4095812a 0x2d623f84928157 0x9c205dc3551c4d 0x8d41a08081019e)) (q (w 0x6746b284d48193 0x201470a8810819f 0x39604c87b681b7 0x9401d807d118d) (w 0x16046a9801e81db 0x223c552892681ef 0x8bc07687a901ee 0x3de3b580990f6e))) (q (q (w 0x1f43e386cb10e5 0xf0c3b583cf1d1e 0xd0a07bc0f70792 0x10c418740fd804a) (w 0xc6037803081ff 0x16ba037c47f05f1 0xe0401f41058ad6 0x4962b587a4807f)) (q (w 0x2010c3b10041 0x3dc01240018136 0x1dac03c801e8257 0x39407b812b0f52) (w 0xacc61a40798ed6 0x1f54389806318f6 0x1aa450840e58c4e 0x3b443940f78faa)))) (q (q (q (w 0x11c6ce879e8257 0x15043db4139918e 0x231c09c8781003e 0x4e609580ed0f52) (w 0x4e40768c2f0f51 0xd54073839c828b 0x14ec6a581558eda 0x4ac07687a900f2)) (q (w 0x55e1a584ef0932 0x55c3cf8c5b02a9 0x189c59987cb128e 0x4e403c812b0932) (w 0x43c42c84ef020e 0x3b43d4834b028a 0xb942ff8d62828b 0x4e431387d50e26))) (q (q (w 0xe344314155828a 0x1f4c2ce8a8b036a 0x4e403c8625130e 0x5160aa820b028a) (w 0xe220abc21102a9 0x16c42ac86870142 0x1db427681570f3e 0x4e41c68499028a)) (q (w 0x1ea2050c1550416 0x28605080ed00d6 0x29c113820f04f5 0x1054602829b0e96) (w 0x1b9c035850b1892 0x2a2c3e589a50faa 0x1da41bf86270fa6 0x1e407687a9002a)))))))) (q (q (q (q (q (q (w 0x225200ac1390142 0x1ea400a87b708ae 0x385409c407981da 0x382203cc0790f02) (w 0x2866b385b10c16 0x183c30181010199 0x11c01d8828819b 0x174020822481db)) (q (w 0xcda020c7350dbe 0x1754342405d89d6 0x385402c41398d0e 0x51618a819880b3) (w 0x16742fe8c4b0d11 0x24fc4f9898516ae 0x39545ee41558422 0x1f543e4871312d6))) (q (q (w 0x2dfa0abc62306ae 0xec019415989fe 0x58635183588067 0x59e22f83f508b9) (w 0x4160a981050ba5 0x261465a85431871 0x18fc2978b0d0cee 0x23b401188e082a7)) (q (w 0xb8c000402391ce 0x21743a485631bee 0x38c421833b0922 0x24bc162801d01de) (w 0x189c3ea87130d52 0x238443e88e3055a 0x4d418a84570146 0x38d4733401d804a)))) (q (q (q (w 0x1244421885d039a 0x209c43e83350762 0x2172077c8eb003a 0x210c19d8491080e) (w 0x1f5435480ef0a12 0x21f400e88270c4e 0x7605188e111d6 0x34a4087811110b9)) (q (w 0x238443e85531086 0x1f5435482ad0146 0x228c4e240ef8c4e 0x37dc3a4800103fe) (w 0x1b9c38982ad0422 0x46c31387d50d52 0x238c088885d022e 0x115c05188e110fa))) (q (q (w 0x5dc104884282ef 0x158c31387d50d52 0x189c3ea871301de 0xde2077c0a311c2) (w 0xbac2ce834b04da 0x189c3ea87131bea 0x183464f41778422 0x14041b186850492)) (q (w 0x5dc083810f10ba 0x3bc01288270c4e 0x7405188e110fa 0xf6c243401d91d6) (w 0x16345f586630a8a 0x13c2077c4a90c92 0x132c043417f803e 0x8141718278830f))))) (q (q (q (q (w 0x80455185390f8a 0x1f543e58713125a 0x13f46d083d50c4e 0x8b415688c918b6) (w 0x189a0c4c3eb0b62 0x1f401240f781ee 0x1c4c1088aca831b 0x63e3e489f30faa)) (q (w 0x2400780130029 0x21a20cdc4ab094a 0x6a647b88331c3a 0x4aa0d5c10f0385) (w 0x58c0048013001e 0x2112037c06f016a 0x2d647b88290a12 0x4ae21385b702e9))) (q (q (w 0x41c0b1c9551b8d 0x63c17583930b3a 0x1c4c27682110492 0x86440441758faa) (w 0x1e20dac82910be 0x26009800f0012 0x2842ac804f1b8d 0x359c30585b112aa)) (q (w 0x16442f7400f89da 0xe84004842d0027 0x1c4004400f801e 0x2342027cb5916be) (w 0x42443440338066 0x11ca038c8c909e2 0x1a1c306860119be 0x37401c40a18d0a)))) (q (q (q (w 0xac3ee8455062a 0x104474a402b934a 0x12bc1ff85268073 0x426276812d181a) (w 0x72c306804d1b8d 0x4bc096c4ed0512 0x163c0cd8668837f 0xc2c4fc41c3860a)) (q (w 0x70c2dc80090486 0x253c6068305061a 0x73e2db84048387 0x75e327844505a1) (w 0x75c0048427039d 0x520ebc4ed1b92 0x560088007001a 0x70a0cdc19b0891))) (q (q (w 0x1a2200ac0150122 0x183423940918b3a 0x1c00680788387 0x13dc00440078022) (w 0x46126865e801b 0x3372019c033104d 0x66a0d1c1a3035a 0x66e27684a917e6)) (q (w 0x41c1c98d4f0d09 0x37dc2b182490696 0x5520d6c7d50e26 0x11d423c860d0726) (w 0x76e0718cd682ab 0x314a0aac10702a9 0x57c15841dd9cbe 0x17041d2807883cb)))))) (q (q (q (w 0xa04327828102e6 0x37d41a5809082e7 0x18a43ea871305d6 0x15e428840918422) (w 0x20ca0f4c07d0cc2 0x6340f488eb003e 0x305a0f4c45700fa 0x30e061816d17a6)) (q (w 0x69417541eb8762 0xc8a0f7c50f1a62 0x7f432182e31c0a 0x80c555865f1392) (w 0x1c8c41c857b10f6 0x1c4c415809b07ba 0x26ac3e589470faa 0x28820f8c6210fa6))) (q (q (w 0x251c0f8898d0af6 0x30841f887cb0836 0x26c4158cdd0c42 0x7a40c684570cde) (w 0x115c03e801f00fa 0xacc2a589c883e3 0x133c0d2826905ce 0x143c0f78d31098a)) (w 0x1f2c4a387d50e26 0x1f443da87d31356 0x1ef8c52 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2150148362716039230853623876468740),(3,163),(4,14631420108),(6,1148540514956067020),(7,42374031015687955969321513118195892397),(8,1711436585125650469),(9,8892402614602286104749),(10,1148557009375469783),(12,15090913876957085212690),(14,77078319244936429429530720),(15,53332085735449),(16,66800826230512325762359348),(17,8265109688218513358944),(18,1253428),(19,990895282651873413),(20,6936718951975306297477),(21,15385719587738387456125),(22,14362001433),(23,1139513520733528116),(24,7231862353554964619397),(25,123159664394264),(27,22012026887),(28,193520556695583),(29,2039961),(30,11437368669356293341205),(31,30830781591473527273463814),(32,27917582343),(33,3416117),(34,138555176222816),(35,2040039),(36,68727597834257),(38,15436669071),(39,8892344072205847732377),(40,1072093856863950729423712567300),(41,56630687735830),(42,9150553418602596302968),(44,15101247609),(45,1842126183651868697),(46,9150598493086072537208),(47,153933305790469),(48,11437458741348236705796),(49,66522534060049),(51,56494339993990114379676901928931147796),(55,9408875429215654322229),(56,871594421762151387638786695220),(58,963854441353232436),(59,139103322169497),(60,9798992004),(62,991285),(63,117658012811350),(66,140202632437950),(67,1860038328989302815),(68,5030582337589516297595148469174392),(69,140202094755926),(70,544952599288422422),(71,3854123345765153847044826094248076),(72,9408965499552625647638),(73,9150287688074652753928),(74,614066320079854074670892482680),(76,2072801),(77,67),(78,8301967182757513912470),(79,479138676654715256081992935714119160791064),(80,9408875427566454497470),(81,1148550411634606176),(82,1333127614658977809),(84,11437760506713734299652),(85,1148521270885056674),(86,1860056473280094255),(87,8523620439),(89,6509994001),(90,93096586305253282469953589),(91,1010273924621928677555189719106),(92,932341889620869256),(93,1720444884832100399),(95,1139543209225240628),(96,77078171598921847199596664),(97,5172564151134109650074719742992436),(99,3416301),(100,52291871576608168582717492),(101,10404368998033204142103),(102,1130498624762978356),(103,4564091872696925315951371637276724),(104,520007951421190367810294682867008625164318),(105,139654621020247),(106,1720444883153936415),(107,1148539965200294043),(108,572024229395161117),(109,136353804320784),(112,139654620758103),(114,2454448892648994254375866140450841),(117,6652892824117005601132842364534850),(118,16710942744),(119,9408979020802505850932),(122,108210298836752332747333670),(123,66524480446500),(124,86321663205428),(125,732892541931203421037553401860),(126,69277554475032),(127,1085480220675416200),(128,86321663090740),(129,140200551743609),(130,61147043699235356224753855194479411246),(132,77078356133924276428005533),(134,7969700589106730508421),(136,9408924963310440538269),(140,1787976885251268612),(143,47834259144711),(144,9002853371271070253108),(145,3992255358286323781031142260859408628232421380),(146,277332120254960645426268094510),(147,6789117975588439728263),(149,77078171670987138959794352),(150,631421964071236519981839802518),(152,544951499508293640),(153,940928126220104126147932110852),(156,9408879931164336685218),(157,1585336894332592157),(158,3456788389321366008293090227172887762286395421),(159,1657386792662171745),(162,990878240020267069),(168,8120606725),(169,520010942184180883871266988864324699111468),(170,124830999714605933121036311),(171,572023680511762457),(172,7933032301282249064593),(173,1396185706828914713),(174,9298244508217119441007),(175,1787965339506745350),(176,38085074311363110877102110),(177,77077802664043672013160598),(178,1842008535035191302),(179,1540278906820091926),(180,15089711403761010049052),(181,1711554783767044116),(184,45631880241159),(185,347127895785017110528660897176065921958020),(186,13909993573191468769342),(187,77077913177841936399917078),(188,93695662103708045326598148),(189,391858252255797256),(190,2597141),(191,1134975282328551476),(192,2147688468),(195,1860039978256744479),(196,42374254129621235081712982981370880031),(197,434205),(198,1253497),(199,207265324654654),(200,1531394307608002582),(201,40047476325349842108685269237264162951),(203,549711874340248885204465402004),(205,77078356093389130331078708),(208,76473782548131926531915828),(209,544988885453889559),(212,76170812849647856730972222),(213,93702081674230686703411225),(214,13909993571542201327669),(215,8120746009),(216,132503903371409),(218,84633293586950262295937046),(219,6936682921528617214085),(220,479137679348293204735733350187209536569375),(223,631421964071236519981839802503),(224,1148550411231887567),(225,1130525566757953734),(228,117658347577367),(231,940911507770219998541604323453),(235,7707947071653752940025418695811197),(237,22817447955),(238,911234490275623093608414314542),(239,571974197052645396),(240,1261089810957910024),(242,65969186535447612725714265696922288132),(243,1013431976714674321),(244,1148541064711209081),(245,631416521395993790661992259636),(246,153933305774087),(247,309521583996789465064424087583),(248,77077286110118079688876064),(250,1711554783767044173),(258,23891255341),(259,11544076420),(265,1612459097813557295),(266,5838905369),(270,8389599345),(271,9408924968811823866001),(272,207264854622270),(279,1015895),(281,69827109462119),(283,153935184863254),(285,38387305766268417840873500),(286,1085468676138983581),(287,8523395679382683246727),(288,1720444885033148487),(292,1697997262150230086),(293,1711563579859542061),(298,66524614664230),(299,1148519070922055732),(305,195735887781965),(306,16980090932),(310,1148550412103983266),(311,9408924967158731235485),(314,72845897996400045136781460),(315,6509797401),(317,12544263394569050333190),(320,131956026753228),(323,8389533783),(325,828751402549518388),(327,1783483730447704081),(329,4612163433526550913045),(332,1878070871991271469),(333,22012354568),(335,8892267488468435869836),(340,500916747894229259462245959275080339996676),(347,12550823988),(351,1121499673254854708),(352,1148557008704086178),(353,1085498367919530129),(357,69824827244575),(358,1148557008704299215),(359,68727597834300),(365,9002857882567748780084),(367,6383285104566225485964),(369,170427658002439),(376,16711622708),(382,170428396429334),(383,114852565035825549130694684),(384,104465215660084),(385,1585329197751197713),(386,1148557009375387855),(392,1080987620459790493),(402,5838708761),(403,1148557007630352543),(410,12684992564),(412,16712007732),(419,4685968444013859700767),(434,9408839379524156366998),(438,3468379712770348843016),(440,1842190519443390489),(442,1139542661952815261),(450,8892253978219175354504),(451,193522570109007),(453,1013428677172764817),(456,229256563925012),(463,12027736550504854511622),(465,8191322758109539254407),(471,5838675988),(472,12684861492),(474,12102532341912853676110),(476,860291443549528221),(478,67628085788694),(479,15053020595190753755202),(486,562997785734299677),(488,391829112177737745),(491,67101913865684573723173006),(495,9408956492909435781240),(497,1148555905568358545),(505,1720444885033164879),(513,74055598637826859120976029),(516,1085481869137510536),(518,8892371093253319286929),(522,2785371),(533,4464589500728956149785),(540,68727597391925),(553,136355548889175),(557,162730942447621),(561,139102986592444),(562,8523849841),(564,8120410137),(567,170427859386390),(587,138554371711148),(588,131951194325124),(591,23891558445),(593,69827377963116),(596,16980549684),(602,2531364),(606,3416100),(608,1540284404982276118),(620,45943830283361617287807000),(621,855780697901908125),(632,138546787024920),(637,9408956492908697215096),(648,991340),(655,8191210155471250104462),(670,1396172513494687769),(672,136904298913844),(675,62128917299287),(677,309519165997544756919495245870),(680,68727060906037),(682,968361341596360756),(691,229260792365108),(692,9408920463559774953622),(698,37480611401557445557133340),(699,9150598493085333971064),(706,8032745365302539742121615679832122),(715,45083533918213),(723,72845455409656312242610321),(724,1148550408479981620),(725,1148550411634614491),(726,13503521126143398363182),(733,1013431426018943109),(737,9408979020801566326836),(741,14094708658023879139350),(742,1589840493758890006),(743,990878240020267060),(749,77077544369090391585316996),(752,1044962114592628775),(757,139102919041076),(779,162734633418777),(792,77075441242078467832651828),(803,1085468676138983476),(812,544988887534264349),(821,229260523446324),(825,519972560685190730473846523740230540312606),(829,66522601168903),(838,3481897),(839,1769950938648330244),(840,1787965337157812228),(851,162731277991944),(852,3547445),(860,2891897),(864,4685644149102332813320),(866,3547417),(873,995397782834733202),(876,3318049),(877,3350817),(880,194067023839240),(882,3579060201952221798408),(883,3547433),(884,124826092160020613624643610),(886,1783483730447679532),(888,1819512527466643500),(889,1842030525603495980),(890,9408974517205159870566),(896,170432825565231),(899,1148555905367113890),(905,3547447),(908,14942340130748496445506),(910,162730942431257),(915,38085074311364760010285086),(916,1819512526996881452),(917,153933775577093),(919,3252551),(924,3481929),(929,14610298737421724516418),(930,68727597834338),(931,1878068121400131634),(932,1387177408264028205),(933,2271892347914856037619194541916176),(941,14462706768234515324934),(942,3911083585281550499844),(944,15717068780757343856017412),(951,2150173131189928875084353894891550),(959,262470492037476332793191841836),(986,3481969),(995,1117012568181407864),(998,767560909431238121950898536470),(1006,27985420348),(1024,68727597793300),(1037,227056064118871),(1052,68727597834260),(1054,69823657410009289765077124),(1083,193521630584926),(1085,68727597834276),(1092,1823994134646661126),(1096,33853833920188962826395664),(1117,162730942308357),(1121,1535784102480298022),(1123,1116972980930379896),(1125,1720444884831576111),(1126,314468809833471633322033012780),(1131,6912925721),(1144,210015244501051),(1156,119688342168844044039979074),(1172,140200551743650),(1173,1720444882952806462),(1174,3416421),(1180,3383639),(1182,56631157776406),(1183,3383607),(1186,1720444885033295903),(1187,3416445),(1191,1148557008301646014),(1194,140203706269907),(1199,15905472565),(1200,1860038328989499417),(1205,3383679),(1217,105014904504479),(1219,572025880273862718),(1221,51682885156884),(1224,2892087),(1230,140204511518879),(1234,3416405),(1235,436900846405025812),(1237,3514721),(1243,572025880273731615),(1256,3416373),(1259,139104395829405),(1261,74962293160181413769896056),(1268,3514709),(1273,3383655),(1274,843829),(1275,1720444883154198590),(1286,68727665008700),(1288,169328817643556),(1290,32988905996296),(1291,162734633517064),(1298,2916459),(1306,68727597793340),(1307,22884777992),(1309,1139531116677685405),(1310,170428463489062),(1313,3416172),(1314,572025878663004191),(1316,74961702841846459052318840),(1317,162731278073894),(1318,140204712845471),(1319,8389533749),(1326,6912925718),(1329,162730942447641),(1331,4686035998005317124127),(1342,12752126013),(1348,3468379744108309430294),(1349,3514697),(1357,6936691930377139413132),(1361,434196),(1362,434201),(1364,1035913686403563541),(1365,208915598884977),(1367,8389533778),(1373,8191210155471250104470),(1391,8120827974),(1397,1148557009375518910),(1401,1396185706023608345),(1410,186922815430681),(1412,8080520668436440973452),(1417,1261021641035636744),(1419,8117414164280441471121),(1430,103915527094429),(1431,140204511600799),(1432,23891558405),(1436,66522601168916),(1439,76473561164705936614850716),(1441,68727597834343),(1446,229256563884068),(1449,1085491220154351823),(1461,76473561187221734788710557),(1465,69827377963068),(1469,572025880273731646),(1474,9408911461310067622054),(1486,7748506940007408914998317124788318),(1488,22013337608),(1495,9408924967160610390178),(1496,360305564053585928),(1500,22817251353),(1502,1657386790648389669),(1504,17593863929864),(1511,140204712902846),(1513,102266460979345),(1515,196821105123431),(1516,14647975838707079176217),(1518,1396149972701011993),(1519,25503432811),(1522,24025874535),(1524,9150553421901131186296),(1526,9150589481488032718968),(1528,14094708658023879139353),(1533,2785347),(1536,186922479886361),(1537,25502392427),(1538,22012362777),(1539,12617908287),(1544,9335133486166498844693),(1547,140200350449823),(1548,66523675017224),(1551,170428463259667),(1552,66526963695648),(1554,1842008534095642628),(1558,208915598377019),(1559,544953148775776264),(1560,13577375657530682368048),(1562,33853833920188962826453008),(1565,23891632164),(1567,1148550411030200482),(1568,208915598286893),(1570,6896331258171507348485471969230878),(1571,9298163434072474353694),(1572,27985420365),(1574,23891640423),(1581,1148550411634589886),(1582,180325276237849),(1583,1148555360108077246),(1584,153933775577108),(1586,162730942341125),(1589,32038969451238373051219972),(1592,27985059917),(1606,74961665957369359581249686),(1608,1657393389933035568),(1610,9335169515514481582200),(1611,132503634845858),(1613,1148550411634221218),(1615,999917328870326343),(1618,132503769120913),(1624,7010609527006506008721),(1629,8117490733720443977873),(1632,20670021685),(1634,208924055150717),(1639,1878069767647412269),(1644,22817218565),(1646,66526963810336),(1657,423386197889818655),(1664,7969822189595405721735),(1674,6789108968389319204997),(1676,307042983687519092713074475045),(1678,195721459277927),(1680,14020088505348523270165),(1682,180327490461713),(1683,226504764604424),(1687,207265056219189),(1695,32038784983802034472189980),(1699,1148550408748392593),(1704,77077802650529023699435670),(1705,8120606740),(1714,1085491220154384529),(1717,1148550411231813822),(1720,991314),(1723,139650795937950),(1726,140203907473567),(1727,5503582216),(1728,5839126536),(1739,1396149972902338585),(1742,843863),(1745,170428396429350),(1748,1148548761762881691),(1752,12616982577),(1753,195720653725773),(1763,9408852905719624155286),(1764,1085491220154261661),(1768,14093884495994609451030),(1769,22012485711),(1772,9150292209824074612856),(1774,2271904729128194831414527776571396),(1781,9335047910074916995096),(1786,66527836299286),(1787,170431215026229),(1795,22012502033),(1798,8120606745),(1800,140202632265839),(1802,991319),(1805,169328817643570),(1807,626464157218677831915835392145),(1815,1085471976418918562),(1816,1116978479696379925),(1818,1008892088639291413),(1824,9150301217023463555192),(1826,9150598491985956544632),(1838,1116979577530286167),(1849,9150233644879191466009),(1851,1044962118283944035),(1852,5030587289350263811487800436637816),(1855,1261090910469521416),(1859,139104395952301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755172 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c0fe864302d1 0x15ec43d8aab016e 0x26945fd81d103de 0x18a43e589471806) (w 0xa440c28d3e816f 0x200432f81fd0c86 0x15ec43d8aab1922 0x251c60187d10f6a)) (q (w 0x7a40f886290f96 0x15ec690416980fa 0x1fdc06e81eb102e 0x20640b484231072) (w 0x1f2c4a38007016e 0x7c40c681e90c52 0x115c03e801f00fa 0x7c05b881882d3))) (q (q (w 0x140401286b90a26 0x115c03e8169097e 0x3d46b840b783d2 0x1c4c4f981698422) (w 0x7ae31087d50f92 0x1bb20f7c0b711c2 0x7c6030834d06a6 0x8ac14a858303b9)) (q (w 0x2f6408787a703e2 0xf8c40341dd8e56 0xec4024868506f2 0x7c642e8363000e) (w 0x7740f88e351671 0x22c40f4807d0cde 0x1c4c0f7853b11c6 0x1f443da87d50d8a)))) (q (q (q (w 0x2dc0c688270c42 0x7c65d0847283bb 0x11d441e80d7036d 0x7c4081808481af) (w 0x1ac0f080d70192 0x209c003861f0916 0x210c403807d0762 0x67c0e6810f03a6)) (q (w 0x1f4c54587d50d8a 0x6340ee88270c42 0x201a042c0b703de 0x176c02481010186) (w 0x2174003861f0916 0x634042807d0762 0x2160f480b703de 0x6340428e3502d5))) (q (q (w 0x18843e589a5128e 0x42042c0b703d2 0x4638e80fb0af6 0x4414a8179155d) (w 0x37c099834d06a6 0x1b9c389806b0282 0x43c02f87cb128e 0x4631487d50d8a)) (q (w 0x15ec43d81fd05fd 0x17c046813306a6 0x1c4c3628947021e 0x209c31487d50f96) (w 0x214280885d004a 0x1f40f480b711c6 0x1b4c2de8da8810b 0x13b406781950b76))))) (q (q (q (q (w 0x58a001c07b0006 0x2de27685bd0742 0x322061c1030271 0x2d0c41940cf83c2) (w 0x38446fa40d79052 0x37e0d488f70696 0xb3c0fe82fd1a7d 0x1c4c531871d041a)) (q (w 0x3ee31187d50dce 0xa541bc834b00c1 0x1c4c51280fb051a 0x188c3e5892d0faa) (w 0x17c06f83b10306 0x1f40cf80d7021e 0x188c3ea86c509da 0x37e0c680850212))) (q (q (w 0x3ee47b806b142d 0x8440ba8db114c5 0x4ce3ea86e710be 0x9f403c80cd0c61) (w 0xd8c60b81bf0d0e 0x35c0998555165e 0x1f400380df0762 0x424311818d09da)) (q (w 0x26406b40df810a 0x2340b4884481af 0x1c4c27680d7021e 0x188c3e489f30faa) (w 0x42673f812c811b 0x167409681071be9 0xd2c6008687106e 0x13b4108817501ea)))) (q (q (q (w 0x1f2c4d287d50e26 0x4b631187c913e6 0x2aa403583630211 0x23406b812d10be) (w 0x188c3ea86c5031a 0x5ca046c0df010a 0x13b405b831103ce 0x140808002816f)) (q (w 0x41c0c880c88007 0xd2c1b18003016e 0x1243fb80c98602 0x1c4c285866f09b2) (w 0x188c3e589a50faa 0x3492024c3b10306 0x35e31187d31516 0x1c4c06b80c91025))) (q (q (w 0x188c3e589a50faa 0x15942f040c98762 0x10845318c5d0bb2 0x1f54373861f052e) (w 0x1f443da87d31516 0x4bc6e340d78c46 0x18340668499074a 0x1fea06fc555165e)) (q (w 0x33a008c80b0022 0x4400180b7020e 0x1b1403580c901ae 0x37c1d886230faa) (w 0x1841a583008007 0x30c00180488023 0x2340cd818d09da 0xe003807d010a)))))) (q (q (q (q (q (w 0x1c0cd821d1065 0xd8c0d588368093 0x211c3fc83010696 0x327c0d740b7848a) (w 0x30040a0843b020e 0x1ac06b80b701ce 0x1f54362871309da 0x30c31187cb134a)) (q (w 0x2340c684ed0092 0xc003807d010a 0x1260aa80908007 0x92402483930385) (w 0x7c41740498f92 0x115c03e88e7004a 0xec460b40858006 0x3004072884b10ca))) (q (q (w 0x3d41468213048e 0x23ec1088617142e 0x1c4c012882f00d6 0x1f2c4d287d50dce) (w 0x23631387c913e6 0x18c02f8011101d 0x9441788fb021e 0x189c3ea86c50e26)) (q (w 0x4c44074011848a 0xd8c06f83011096 0x23cc061801110ca 0x94417806b011a) (w 0x1c001808509da 0x7c412400380fa 0x234403e866f00ea 0xc02c8e150006)))) (q (q (q (w 0x23ac57588e08007 0x317c66283788023 0x44442240599936 0x23dc193885e80c7) (w 0x2160718c6a80eb 0x2f3c18280ef0019 0xbec61d8084801b 0x33041008d531496)) (q (w 0x1f5435486e70136 0x54431287cb125a 0x7e410280f6810b 0x18943e5892d010a) (w 0x214006817e810b 0x1724003822f0116 0x2042c34b0006 0x76c0a880351c1a))) (q (q (w 0xab43a487cb134a 0x89c31287d50d52 0x76c3a48c6b08de 0x26c0a882ad0872) (w 0x1f5435486e70e26 0x251c32a8bdf134a 0x1152000c6250f96 0x26943ea86e71176)) (q (w 0x1f2a01ac6250f96 0x6e2046c6250fba 0x26c1a98d3f03a2 0x314174409185f6) (w 0x5f407940b7856a 0xfc462240c38646 0x30c0c28cdd1842 0x2443938455016e))))) (q (q (q (q (w 0x312400f808d05f6 0x26943ea87130136 0x19545ef87d31356 0x431287cb128e) (w 0x16245a64001806a 0x18943e5800103fa 0x6042866f08ae 0x17240008e150115)) (q (w 0x34bc00640018006 0x8bc475801111a2 0x238c3128003000e 0x21600e88d08023) (w 0x400886551c2a 0x13c2000c34b0006 0x1b9c47b81ad01f6 0x23627686230faa))) (q (q (w 0x251c32d82a314f9 0x1c5d786230f96 0x22c27686850c7a 0x2460018e150b92) (w 0x13b434385b1011a 0x38542e4808b129e 0x61a580030002 0x16741c981071aa1)) (q (w 0x8440c7822105d6 0x1a1a046c7d50e26 0x2de5e7808d0dea 0x1d44eb86591089) (w 0x624623407591ee 0x19bc6fb807515d6 0x2425f80030b92 0x1c203ac4f709fa)))) (q (q (q (w 0x140403a800d1206 0xc0038011016e 0x26ac3ea86c50e26 0x31aa038c6210fa6) (w 0x26c12a843903b6 0x251c32a8bdf134a 0x20a203ac6210f96 0x1d462d8025003e)) (q (w 0x19bc0468023006a 0x188470a80030b92 0x1d2046c00100e2 0xeac11040c382a2) (w 0x3163ea86e7142e 0x217c012810f1051 0x18406280590193 0x1c5ef80350a1e))) (q (q (w 0x1f5438980010006 0x1f4c4d587cb128e 0x140425f86550c42 0x195404680c3003a) (w 0x166000800300e2 0x1f400f866f01f9 0xd8c06440719c2a 0x944aa8c8c811b)) (q (w 0x187c0f5808d0b62 0x4a062c1070006 0x24081826d081e 0x13f427b867f0a1e) (w 0xd403080c5097e 0x1c432a80c317be 0x1640008003000e 0x1f2c4a387d50e26))))))) (q (q (q (q (q (q (w 0x4e31087d31356 0x7401acdf70b85 0x1f5438980130046 0x1c33780590c42) (w 0x22c00080030b92 0x4e70a80030b92 0x195a02cc2ad0e91 0x30fa061ca0d04a2)) (q (w 0x33e00180c5800e 0x33c2808c5f0191 0x40c00185c90116 0x18f41de82e50422) (w 0x1c402c80c30bf2 0x385400982450002 0x251c3ea86a90e26 0x32064c6210f96))) (q (q (w 0x8c00e81031bee 0x18843ea87130192 0x19bc00982450116 0x400185c9000e) (w 0x193c004400d9c2a 0x4e2768d6b0d0a 0x188c2768091016d 0xc70a85c90116)) (q (w 0x365c0378828803b 0x18402f882880df 0x217c037808d004a 0x23bc0818363048a) (w 0x326c1b0800e80df 0x1bc2d885ab0206 0x5d438986c5003a 0x3404586230faa)))) (q (q (q (w 0xc2e480071c2a 0xc6461640018002 0x23ac1a58034801b 0x1c03888e10022) (w 0x18943ea87130006 0x11bc0d181608023 0x76c03a8c6b04d6 0x1c4c04d81510872)) (q (w 0x19545ef89a50faa 0x18943e589471882 0x11a4031885e803b 0x1c01288290856) (w 0x113201ac09b0006 0x14bc00f8b310246 0x7404580350422 0x17243378bdf1882))) (q (q (w 0x1c4c04d80010006 0x251c49689a50faa 0x18943e489f30f96 0x195404286551c2a) (w 0x460018e150022 0x4400180710145 0xb941358c34803b 0x381c10d85ff1b46)) (q (w 0x269425e844d0fba 0x251c5458bdf1882 0x1f543e587d30e26 0x400185c90c4a) (w 0x234200ec01d0caa 0x19bc70a801d0046 0xc008853b0b92 0xd2c19a83788023))))) (q (q (q (q (w 0x41468175035a 0x172404584ed187e 0x188c0038e150006 0x16ac007401d8022) (w 0x23da007c2310b62 0x5461f800f003a 0x1724003808b09da 0x3854000828d0006)) (q (w 0x73c00440158022 0x8e6b2821f095a 0x124050834b00dd 0xc2e4808b09da) (w 0x1b1438980111c2a 0x301c0ba40358faa 0x13b44148c3f0676 0x5d41a580128093))) (q (q (w 0x4e276885f1b92 0x1b140da83b102ed 0x75c009810f0faa 0x1243e58947002a) (w 0x22c314803508fe 0xa340088e150b92 0x18e00380030002 0x8dc03184330045)) (q (w 0x75c0248013021e 0x54000828d000e 0x251c3ea86c509da 0x18a401a847f0f96) (w 0x385400185c90116 0x3d422640138022 0x13b441482110047 0x1f2c4d287d50e26)))) (q (q (q (w 0xd423f87c913e6 0xc2e4808b0c52 0x242024c0111c2a 0x2aa405a8141011a) (w 0x4c024806b003a 0x5432a803508fe 0x385400185c90116 0x18a43ea86a90d8a)) (q (w 0x3c61f40138022 0xa34007c00709da 0xc2e4808b0002 0x600980111c2a) (w 0x22001c1bb0329 0xa9410f8dc90256 0x4e09783a28023 0x1f244b58b9d027d))) (q (q (w 0x72a00ac7d10f6a 0x4a465d828109fe 0x1c51d8e1f012e 0x740ac8374803b) (w 0xb2200ec33f0252 0x2daa01ac2c70aea 0x1260038e871306 0x30fa031c35f06f1)) (q (w 0x1c74389d707be 0x714026847a80df 0x327a026c44502de 0x11fc0274071893a) (w 0x25ac01a892a809f 0x1e0c3bb80ad0d52 0xab44d3850f0bee 0x1d65528830806b)))))) (q (q (q (q (q (w 0x260a042c0071251 0x1c383408b800e 0x2460038b2c811b 0x68204bc00717a5) (w 0x1c64b40a1800e 0x2b600385a88147 0x32c205ac0071935 0x1c41e40b7800e)) (q (w 0x33e00381968193 0xb0206fc00704dd 0x1c71740e5800e 0x2fe00380be81cf) (w 0x23a077c0070479 0x1c13a408f800e 0x3d600383d681e7 0xee207bc0070805))) (q (q (w 0x1c14540fb800e 0x40e003825681fb 0x82084c0070c8d 0x1c0554021800e) (w 0x44600381108157 0x2132003c00709b5 0x27d447a41238316 0x4b626883468257)) (q (w 0x1a414b86e10605 0x4c66808dd8825f 0x1ba099cbed1cf1 0x231a037c305192a) (w 0x1a42093c1271a2a 0xf208bc11b022e 0x115c0218aa30e16 0x204406e801c807b)))) (q (q (q (w 0xf41a580b31546 0x760cf80750246 0x242c00e84651221 0x161200ec8e91226) (w 0x1ed40af80d513ee 0x1ddc3be811b12d6 0x169428785cd006a 0xd5c09684d1148a)) (q (w 0xd620e88ff118a 0x244c01a801d10cd 0x242c47481230306 0xd65278910803b) (w 0xf600e890b149a 0xb341ba8c111545 0x356091812b01ca 0x21dc25f8c9f0759))) (q (q (w 0x1c3c38887391356 0x10ec2208c6b05ca 0x1074164844f03fe 0xab466789a513a2) (w 0xefa072c947001a 0x21dc01c84c50032 0x1c3c38887391356 0x31ac51e812d883a)) (q (w 0x7d407280f101c6 0x26944a38ccf001a 0x69417340e5855a 0x1c2c3bc88770a32) (w 0x2042078c2ad083a 0x7dc6358031025e 0x231422782c90882 0xc600b82ad11fe))))) (q (q (q (q (w 0x38c635812d05d5 0x41c02a80170062 0xac072800d03ea 0x27444d28947199e) (w 0x1d447f88c501e2 0x244415688e90246 0x5e44c88038801b 0x10fc0ff877f022e)) (q (w 0x1bb4156844f0592 0x57c09682e2802f 0x7d4376801701c6 0x27444d28947199e) (w 0x69c28c4017855a 0xd4c00b877910ee 0x23fc462800d069a 0x35448888e9083a))) (q (q (w 0x242c00e803d10ce 0x5e0948132801b 0x2c2200ec0b311d1 0x22c11f80811bb2) (w 0x1f1c00b844501f6 0x24454d401797da 0x52c0a7829f024e 0x5c1c284310106)) (q (w 0xae094840d054e 0xac018c0b31021 0x48c474812b00ea 0x244001402b801a) (w 0x1b414f80bd1bb2 0x3241c284310106 0x1034153810d002e 0x7440840038252)))) (q (q (q (w 0x4ac091802b0006 0x19f2001c075001a 0xed42d684171212 0x118c03840178f4e) (w 0x32543e383ad0332 0x41c00b83ed0822 0x59438082e70e62 0x1cd43f680dd02be)) (q (w 0x10c55180410e16 0xab41ab84d10402 0xcfc4eb806f1226 0x14ec47f88c508ae) (w 0x5e09185c90256 0x251c22a82930cb5 0x251431f87ed134a 0x102200ec2ad14ce))) (q (q (w 0xed40408057081e 0xe439880ab0d4e 0x59440883150526 0x1b7c39a87790082) (w 0x2a8c05984b51422 0x244c05a82010086 0x23fc4628457003a 0x2444091812b0a76)) (q (w 0x340018867002e 0x1544488400391d2 0x1d400188ff00ee 0x1d4001804f1216) (w 0x27d441440038246 0x1152006caa5008e 0x340014017946e 0x305c3288096801b)))))))) (q (q (q (q (q (q (q (w 0xec006401d933a 0x8bc46d40038006 0x109c524400d8006 0x372473c402b8782) (w 0x2141b58b168073 0x80425a8e1a807b 0x14c46d4041855a 0x206c69340438006)) (q (w 0x13e20f8069072e 0xc46d80af1225 0x10740348d7e80a7 0x43404a4055887a) (w 0x3d202bc1cb038e 0x1ec0ca8c170366 0x204402b81471c82 0x142c18a848500aa))) (q (q (w 0x104006831f109a 0x14c1b180751216 0x151c00188db097e 0x156485800311b6) (w 0x8341ca854b0209 0x21c3da84c108c2 0x21dc3bb877d1272 0x132c02bc11d127a)) (q (w 0x19bc462805510ce 0x104006831900a6 0x242c20e800311b6 0x2c46ec808e80ab) (w 0x2dc07a83650096 0xc4036c36306e6 0xc46d84cb10ce 0xc7c4268055097e)))) (q (q (q (w 0x10418a8053001a 0x1214098406f80ea 0x1b427d8083011e 0x142c00183630062) (w 0xc7c4268053062a 0x15403a8041001a 0xc402b88668063 0xc64029866f118a)) (q (w 0xc46d8041001a 0xc6037890b083a 0x12fc26580df10cd 0x204402788f480ab) (w 0x13e60b8d47016a 0x2d41bc834b19e5 0x219c08e804311ea 0x21340188055009e))) (q (q (w 0x236c029800d063e 0x3602083150006 0xd2018c16f019d 0x242c00688e90132) (w 0x15dc01887c6806b 0x1bb418a81e48063 0x1641a5834f06f2 0x1d9438986a905ce)) (q (w 0xab4544845d041a 0x32a020c22f087a 0x1c1437489e9082a 0x18fc1a78e1b0dfa) (w 0x10408c86c70596 0xf344268dc9097e 0x231447f811f045e 0xc46d843d0b2e))))) (q (q (q (q (w 0x10e156800d11d2 0x1a4021828f1429 0x372425f80410232 0x47c11783cd109a) (w 0x10f42cb88c511fe 0x34474800311b6 0x6f41bc4041855a 0x37240208315028a)) (q (w 0x213401580f30062 0x236c11782ad079a 0x10600688e90006 0x10e051836f1575) (w 0x10f42d9895f0bdd 0x1132027c00311b6 0x14e1cb843d1186 0x14c1a5809d000d))) (q (q (w 0x10c02788f50422 0x3bc722851b0a42 0x3447483cd109a 0xc46d822f055a) (w 0xc407f8810800f 0x534003802b0082 0xf3442680ef029e 0x8bc156800d11d2)) (q (w 0x1e00188db00ea 0x12b4722857716a5 0x524003403193b6 0x244c06980ef0062) (w 0xf34426803500ea 0x8bc156800d11d2 0xe2003c00311b6 0xc627a83631afa)))) (q (q (q (w 0x10540b382630e85 0x1443ac87650f1e 0x80455180e302be 0x165c11788ff118a) (w 0x236c21e82ad023e 0xc443340398006 0xd401c8107023a 0x8bc15683cd109a)) (q (w 0x34474800311b6 0x2644884007800e 0xc601d882e801b 0x23e201ac07f1049) (w 0xc016403991ae 0x3674076403b842a 0xec01a80070083 0x133433a40038006))) (q (q (w 0x1f400140078b4a 0x4e27f80128007 0x20ca01ac0991205 0x643ba403b8132) (w 0x10543b784e10832 0x2a2c3e589a51ba6 0x3bc42f40198fa6 0x4476404f908a)) (q (w 0x14e053822680a3 0x238a02ac00111bd 0x161c6264035806a 0x9041f98ade80af) (w 0xb9c106872880b3 0xd4c379406985d6 0xefc38c8069069a 0xc08140698136)))))) (q (q (q (q (q (w 0xc012882480db 0xbe001802e80df 0xb6a038c00305e1 0xc25440758006) (w 0x1ee00182b680ef 0x155203ec00304c9 0xc2b3407f8006 0x23e00180a0810f)) (q (w 0x2b200fc003003d 0xc15f40918006 0x27600185ce812b 0xce2050c0030bd5) (w 0xc3b040ab8006 0x2c6001823a815b 0x13c2059c0030a81 0xc05f40b58006))) (q (q (w 0x2f600180f8816f 0x3f205fc0030cd5 0xc1d840c98006 0x33e00181008197) (w 0x82069c0030211 0xc09040218006 0x96001802481ab 0x33206fc0030601)) (q (w 0x70472240038006 0x38e08b8060819b 0x3772067c0cf00f1 0x307c107820d09be) (w 0x2bcc5f8805f1ba2 0x1b14389810f06ae 0x18943e4896b0faa 0x6c40108d6481cb)))) (q (q (q (w 0x84c44840218866 0x318430b822703b2 0x1d3c36286e713e6 0x17fc1598c010eb2) (w 0x84403588ff05ca 0x3c646b88da81db 0x17dc1de80ad089d 0xacc15440ad8306)) (q (w 0x17c60f820f07f2 0x2fc45ee815709ae 0x1c4c087835715e6 0x1f244b587d50d8a) (w 0x3ce31087d10f6a 0x30c2022c0451221 0x19ec44440f58826 0x3e636c81e31672))) (q (q (w 0x3ee14a82910de1 0x78c3a382e1185d 0x1d743a186d70c8a 0x2ef40fd84190d22) (w 0x298c107820d0de2 0x1f2c07d80f50e3a 0x1f443da87d50dce 0x3cc07c806b0c46)) (q (w 0x3d60858b1281e7 0x23a207dc0b31061 0x15446d405180a2 0x20c4000883480ab) (w 0x1a142df808c81fb 0x19ca042c0850d0e 0x2364d284151892 0x114207fc5b30ac1))))) (q (q (q (q (w 0x2f40674101807e 0x312414c877e817b 0x2f7415985fd0f96 0x9cc5f884d709be) (w 0x1f244b5810f1ba2 0x1f543898af306ae 0x27c22640cf8c4a 0x2d431f8c490186)) (q (w 0x251c4d280251056 0x189c3e989ab0f96 0x2cc4056409f803e 0x172c33c811b0bea) (w 0x1f5438984d106ae 0x25ac3e5892d134a 0x1e2056c6270f92 0x23c0c9808b0006))) (q (q (w 0x275c02480e700c6 0x28ec03f807d00ee 0x1132024c02f012e 0x37ac00a40639b66) (w 0x3ac1f684cd0b4a 0x20bc5eb841d00c6 0x381c20a87f70092 0x20ac04d80ad1032)) (q (w 0x1f2c49689a5004a 0x1f4c54587c913e6 0x1f403b801f0c4e 0x31c59f4015813e) (w 0x3462024c07707aa 0x12f41c38063882a 0x269404d80490a22 0x27c03e86550f96)))) (q (q (q (w 0x189c3e989ab002a 0x1de2be8a428093 0x17dc2bf80070279 0x1dc4d2844d1486) (w 0x5440b813b0092 0x1c4c012882b0136 0x1f244b587cb0faa 0x7c31387d31356)) (q (w 0x30c05880d0800f 0x25ac4a389a516e6 0x3124067863f0f92 0x60c00ac6270f96) (w 0x238c012882711d6 0x1152024c0071162 0x9402480979c6a 0x1c31387cb134a))) (q (q (w 0xd5c29e80e48093 0xc0098078813f 0xd7c045808f0c1a 0x217403f802f01ce) (w 0x275c0508009013e 0x9441388b111ce 0x1f431387d50e26 0x1842fe849e8007)) (q (w 0x43c1ab8bdd00be 0x24b43ea86c50e26 0x3092009c6270f96 0x78c03280a501ea) (w 0xefc3a186db06e2 0x209c035829a805f 0x189c3e98a8b004a 0x1e420a802e80f3))))))) (q (q (q (q (q (q (w 0xc0098cd900ee 0x209c47188b10306 0x1f5437386c5004a 0x25c31387cb134a) (w 0x1f2c4d280250092 0x2342001c0070c4e 0xe001806f003e 0xc418801f11d1)) (q (w 0x21c39a4003804a 0x20bc65287f71c0e 0x7c065802500e2 0x381c06487f6800f) (w 0x2fc06c87351032 0x2d2017c0250c7e 0x20bc40b802f016e 0xc003802500e2))) (q (q (w 0x8443604007803e 0x217440381d3005f 0x238406580ef194a 0x94413806b008e) (w 0x1c00188e700e2 0x76406488068093 0x209c0ef8bc110ba 0x210c413806b004a)) (q (w 0x1c402480251c6a 0x2aa003c003000e 0x1724024c0470abe 0x2bc001c003000e) (w 0x1de0148206800f 0x238203cce150005 0x1e4474804714ba 0x1c22b8033022a)))) (q (q (q (w 0x6c29b40038006 0xb9c29f81170766 0x54c3a182b305ca 0x261c29780570532) (w 0xd5c5bd84d709be 0x1f2c49687d50e26 0x2a2c3e4896b13e6 0x38a003c6230fa6)) (q (w 0x8ac10688cb08b6 0x6e1ab81250e86 0x6a019c5870945 0x261c26f84d7000e) (w 0x20ac04d8357136e 0x1f5437387130c7e 0xcc31187c912d6 0x1e01280030076))) (q (q (w 0x105402c80c31199 0x25ac0198007011a 0x1f2c3e489a5128e 0x20ac04d850b0c46) (w 0x94001803b0c7e 0x1c01280fa800f 0x12f2003c00300de 0xa6c638851100c6)) (q (w 0x26c003806b180a 0x1f4c54587cb134a 0x142c00a401b8c46 0x24b4512809b0006) (w 0x6c31187cb000e 0x188c3e589a51772 0x2640224015800e 0x6e001850b002a))))) (q (q (q (q (w 0xecc2ff83ef0201 0x269449f873902b6 0x83c35f86bd0d86 0x1b040a1802f1762) (w 0x56a017c10f00d6 0x269449f84510bfe 0x43c0a086bf0d7a 0x674041805c8067)) (q (w 0xee06584330a4e 0x125c16180ff0be5 0x6c46bb803b1c8a 0xc219866f0196) (w 0xcc06e8e31054e 0x219c01781d31022 0x6c0358655026a 0x222017c015000e))) (q (q (w 0x312413d40338056 0x15840ae403b934a 0xecc01f853b17ca 0x109c01d87350f26) (w 0x22c0198e4507da 0x41c089804306f2 0x34c03588ff0caa 0xce06e8dc90196)) (q (w 0xfbc22681710075 0x1b0c4d287390766 0x1ac0a18bb10d7e 0xfc0198180807f) (w 0x38c45e0403391fe 0xce03581350066 0x2f45f4823f0099 0x11140b7809d004e)))) (q (q (q (w 0x3724065802b0012 0x8443ad400989de 0x26c63282270d1e 0x29c2d38810804f) (w 0x10c1bc808b004e 0x3d40f683b3020e 0x1b1437387390282 0x115400b87590eaa)) (q (w 0xae1f680cb00d6 0x5b406a802917d1 0xde407b80a30086 0x14c3a540298196) (w 0x1ce420a820f180a 0x2694624803b0d1a 0x914030870b0e1e 0x4dc014834b0116))) (q (q (w 0x109c01580dd01d2 0x142c0048e4507da 0x34c03588ff0136 0x1092004c4ef0066) (w 0x11143a684bb07aa 0xfbc1cf847b0e5e 0x7b41d981070726 0x1ce41a580ed0282)) (q (w 0x846b287130d8a 0x5c40887590eaa 0x213471881d91772 0xbc27780330012) (w 0x4d4001850b00d6 0x6c32a8015000e 0x1c01680030166 0x54059890a800f)))))) (q (q (q (q (q (w 0x1e00388d90006 0x841a580a90115 0x5670a80068013 0x5e00a80251061) (w 0x6e00a8e5d000d 0x147a014c07700e9 0xdb425f80430096 0x5b401480dd017a)) (q (w 0x28c151806500f6 0x3dc0d8837901b6 0xa606580d308ae 0xe541cc803b0e15) (w 0x1ac074817b00c2 0xd2c0458245075e 0x244408a88ff0052 0x10f4001801b0132))) (q (q (w 0xa600b8007002a 0x204425f805f0011 0xf444c587130d8a 0x21347188b050eb2) (w 0xc08a801b0052 0x4d400a88ff000e 0x1040034009802e 0xaac04a40158012)) (q (w 0x2aa402780cb0596 0xebc192807101ba 0x2409a804711ae 0x1a004c015000e) (w 0xc200ac00908a6 0x5402388f311ae 0x14e2003c0070012 0x1a004c1fd0afe)))) (q (q (q (w 0x26405a40158466 0x17d405d40178006 0x1f244b580f30de2 0x1f54362806b01ea) (w 0x1c00980f90c46 0x19a00dc0030a16 0x11a400d88f10032 0x2414d80f50832)) (q (w 0x4c0358c0501ae 0x172400b809911ee 0x26943ea86c50136 0x1f4c54587cb125a) (w 0x188c3e4896b006a 0x54001850b000e 0x24024800c8013 0xe00180070b92))) (q (q (w 0x8bc0018465000d 0x1afa001c00708ca 0x17f43e640078722 0x15ec51a8745040a) (w 0xd2c5c240098006 0x1af40c389610416 0x1b942d881430726 0x219c47a81d50996)) (q (w 0x4e22b81c901e2 0x20d200ac8d7003d 0x23e200bc003004a 0x5600188ed002a) (w 0x66001801f00a1 0x6e000838b0181 0xc48980cd0a55 0x7c05988ec8053))))) (q (q (q (q (w 0xae001801711be 0xb603880910abd 0x3f4017c0ab008e 0x5e0018025002e) (w 0x5400f804701c1 0x56001801711da 0x107c0098d471021 0x21346bf890b0196)) (q (w 0x9dc117843d050e 0x5c474801900d6 0x2aa009c0150002 0xbc0094019805a) (w 0xdc0134013802a 0x1b9c70a81af1832 0xa6c3ea86c501ea 0x1ac31187d31516))) (q (q (w 0x560018913002e 0x7e00b810f00d1 0xe4400f81370011 0x5412580a70e96) (w 0x301414d83bf00b6 0x251c6248a8b082a 0x1c4c36289a5125a 0x188c3ea87cb0fa6)) (q (w 0x241c48a891300d6 0x4c04c850b0136 0x39ca004c003002e 0x43c007803f0022) (w 0x44406288670546 0x447f800d002e 0x3e009800909da 0x175c1058e7711e9)))) (q (q (q (w 0x1ee45318c4d0a66 0x1cd454586e7125a 0xa5c2108d250e7a 0x242c2bd8565002e) (w 0x4c0048001001a 0x27cc4f480228023 0x1e3c3c2878d0e26 0x13b400682111a3a)) (q (w 0x4007890b0026 0x1c0f040158012 0x1ac009800d01ba 0x1e00b80090002) (w 0x1400580730171 0x1c01e82df1c8a 0x21406f82a10102 0x219c087801511ea))) (q (q (w 0x44408806d003a 0x5c065800f1216 0x4c00484ed0002 0x41c2b44005804a) (w 0x1b1401080df0282 0x2044433875906c6 0x24c0ec81cd08aa 0x13b4002884d1c62)) (q (w 0x400b806b0026 0x36a002c0250012 0x103c014801b0022 0x12241d78e311b02) (w 0x4035800500aa 0x9400b80130012 0xe401540018006 0xc0008047002e))))))))) (w 0x80470032 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h20 h27 h28 h32 h36 h42 h44 h46 h50 h52 h58 h59 h64 h80 h96 h106 h114 h123 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3904,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 (R u20 Z898 20) 50),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z287,Z4004,Z287,Z287⟩,(R u85 Z1167 85),Z2259,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z502,Z4157,Z502,Z502⟩,(R u21 Z1461 21),Z2427,Z3566⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),Z2767,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3926,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u20 Z1001 20),(R u36 Z2030 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z352 u69 69),Z4044,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1222 96),(R u101 Z2322 101),Z3333⟩,⟨Z534,Z1520,Z2472,Z3603⟩,⟨Z727,Z1808,Z2812,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1073 85),(R u57 (R u42 Z2074 42) 57),(R u57 Z3111 57)⟩,⟨⟨(R Z405 u80 80),Z4095,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1296,Z2383,Z3434⟩,⟨(R (R Z589 u28 28) u44 44),Z1543,(R (R Z2615 u52 52) u59 59),Z3663⟩,⟨Z768,(R u101 Z1889 101),Z2851,Z3837⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3975,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3201⟩,⟨⟨(R u42 Z466 42),Z4134,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u27 Z1355 27),Z2404,Z3510⟩,⟨Z622,(R u96 Z1588 96),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3721⟩,⟨(R Z800 u32 32),(R u101 Z1936 101),Z2889,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z933 u84 84) u114 114),(R u101 Z1998 101),(R u121 Z2934 121)⟩,⟨⟨Z293,Z4009,Z293,Z293⟩,(R u85 Z1171 85),(R (R Z2273 u100 100) u106 106),(R Z3263 u123 123)⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,(R u85 Z1481 85),Z2432,Z3572⟩,⟨(R Z693 u46 46),(R u101 (R u65 Z1698 65) 101),(R u50 Z2771 50),Z3778⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3933,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),Z2046,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z374,Z4048,Z374,Z374⟩,(R Z1231 u84 84),Z2365,Z3339⟩,⟨Z545,(R u96 Z1527 96),(R (R Z2486 u80 80) u128 128),Z3613⟩,⟨Z737,(R Z1814 u100 100),Z2823,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨⟨(R u1 Z415 1),Z4099,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1312 u28 28) u58 58),Z2388,Z3446⟩,⟨Z601,Z1551,Z2626,Z3670⟩,⟨(R Z774 u80 80),(R u101 Z1894 101),Z2859,Z3858⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z3979,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R u21 Z1130 21),Z2201,(R Z3208 u128 128)⟩,⟨⟨(R u42 Z474 42),Z4138,(R u42 Z474 42),(R u42 Z474 42)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2412,Z3517⟩,⟨(R Z644 u5 5),(R Z1605 u91 91),(R u37 (R u21 Z2710 21) 37),Z3735⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),Z2898,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 (R u20 Z945 20) 27),(R u36 Z2016 36),(R u121 Z2942 121)⟩,⟨⟨Z308,Z4013,Z308,Z308⟩,(R u20 Z1189 20),(R Z2299 u46 46),Z3321⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,(R u85 Z1493 85),(R (R Z2457 u44 44) u46 46),Z3578⟩,⟨Z704,(R (R (R Z1762 u100 100) u106 106) u114 114),Z2795,Z3784⟩⟩,⟨⟨⟨Z87,Z3937,Z87,Z87⟩,(R u85 Z1060 85),Z2053,Z3098⟩,⟨⟨Z382,Z4085,Z382,Z382⟩,(R u57 Z1245 57),Z2375,Z3412⟩,⟨(R Z559 u91 91),Z1533,(R u50 Z2548 50),Z3651⟩,⟨Z749,(R (R u36 (R Z1841 u34 34) 36) u52 52),Z2837,Z3827⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1085 21),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),Z4124,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1333,Z2392,Z3465⟩,⟨(R Z612 u80 80),Z1569,(R Z2641 u123 123),Z3708⟩,⟨Z781,(R u101 Z1901 101),Z2875,Z3862⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3989,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u21 Z1140 21),Z2214,Z3226⟩,⟨⟨(R u42 Z479 42),Z4149,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1433 96),Z2416,Z3524⟩,⟨Z650,(R u96 Z1643 96),(R u101 (R u85 Z2736 85) 101),Z3753⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),(R Z2910 u128 128),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z983 u84 84) u91 91),(R u36 Z2023 36),(R u121 Z2973 121)⟩,⟨⟨Z335,Z4037,Z335,Z335⟩,(R Z1206 u32 32),(R u101 Z2311 101),Z3326⟩,⟨(R u27 Z528 27),Z1507,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3596⟩,⟨(R Z720 u80 80),(R u36 Z1774 36),(R Z2802 u114 114),Z3791⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3942,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1065 85),(R Z2060 u100 100),(R Z3102 u123 123)⟩,⟨⟨(R Z400 u80 80),Z4091,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1271 121),Z2379,Z3428⟩,⟨Z570,(R u96 Z1539 96),(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58),Z3656⟩,⟨Z764,(R u37 Z1873 37),Z2841,Z3831⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3968,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1106 85),Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4129,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1338,Z2399,Z3473⟩,⟨(R Z617 u80 80),(R Z1577 u32 32),(R Z2646 u123 123),Z3715⟩,⟨Z788,(R u37 Z1915 37),(R (R Z2884 u52 52) u64 64),Z3868⟩⟩,⟨⟨⟨Z262,Z3998,Z262,Z262⟩,(R u85 Z1157 85),(R Z2221 u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z491,Z4153,Z491,Z491⟩,Z1447,Z2421,Z3550⟩,⟨Z657,(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2753,Z3759⟩,⟨(R u20 Z894 20),(R u37 Z1972 37),(R u57 Z2925 57),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 (R u20 Z899 20) 50),(R u101 Z1995 101),(R u121 Z2931 121)⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,(R u85 Z1168 85),Z2268,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z507 u106 106),Z4158,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u21 Z1462 21),Z2428,Z3568⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),Z2768,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3927,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),Z2031,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,(R u96 Z1223 96),Z2325,Z3334⟩,⟨Z539,(R Z1521 u32 32),(R Z2482 u128 128),Z3604⟩,⟨Z730,Z1809,Z2813,Z3817⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,Z1305,Z2385,Z3436⟩,⟨(R (R Z590 u28 28) u44 44),Z1544,(R (R Z2616 u52 52) u59 59),Z3665⟩,⟨(R Z771 u80 80),(R u101 Z1890 101),Z2852,Z3840⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3976,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u85 Z1112 85),(R Z2196 u59 59),(R Z3205 u128 128)⟩,⟨⟨(R u42 Z469 42),Z4135,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u27 Z1358 27),Z2408,Z3512⟩,⟨Z634,(R u96 Z1589 96),(R (R Z2698 u84 84) u100 100),Z3722⟩,⟨(R Z801 u32 32),(R u101 Z1938 101),Z2891,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨⟨(R Z298 u69 69),Z4010,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1180,(R (R Z2275 u100 100) u106 106),Z3317⟩,⟨⟨(R u27 Z515 27),Z4162,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1487 85),Z2435,Z3574⟩,⟨(R Z694 u46 46),(R u101 (R u65 Z1703 65) 101),Z2777,Z3780⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3934,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),Z2047,Z3092⟩,⟨⟨Z375,Z4049,Z375,Z375⟩,Z1235,Z2369,Z3341⟩,⟨Z547,(R u96 Z1529 96),(R (R Z2487 u80 80) u128 128),Z3620⟩,⟨Z742,(R u36 Z1825 36),Z2824,Z3824⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3957,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1080 21),(R Z2112 u106 106),(R u121 Z3137 121)⟩,⟨⟨(R u1 Z417 1),Z4100,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1313 u58 58),Z2389,Z3454⟩,⟨Z606,Z1553,Z2630,Z3689⟩,⟨(R Z775 u80 80),(R u101 Z1895 101),Z2862,Z3859⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z3980,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,(R u21 Z1131 21),Z2203,Z3209⟩,⟨⟨(R u42 Z475 42),Z4139,(R u42 Z475 42),(R u42 Z475 42)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2413,Z3519⟩,⟨Z645,(R u96 Z1633 96),(R u37 (R u21 Z2716 21) 37),Z3737⟩,⟨(R u21 (R u1 Z847 1) 21),Z1957,(R Z2906 u128 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z954 27),(R u36 Z2017 36),(R u121 Z2943 121)⟩,⟨⟨(R Z323 u5 5),Z4014,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u20 Z1194 20),(R u101 Z2304 101),Z3322⟩,⟨⟨(R u27 Z520 27),Z4166,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1496,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3579⟩,⟨Z706,Z1765,Z2799,Z3786⟩⟩,⟨⟨⟨Z88,Z3938,Z88,Z88⟩,(R u85 Z1061 85),Z2057,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z383,Z4086,Z383,Z383⟩,(R u57 (R u27 Z1248 27) 57),(R Z2376 u106 106),Z3415⟩,⟨(R Z564 u91 91),Z1536,(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3652⟩,⟨Z761,(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),Z2838,Z3828⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3962,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),(R (R (R u42 (R Z2142 u34 34) 42) u46 46) u58 58),Z3155⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1335,Z2394,Z3467⟩,⟨(R Z613 u80 80),(R u27 Z1570 27),(R Z2642 u123 123),Z3710⟩,⟨Z782,(R u101 (R Z1904 u69 69) 101),(R (R Z2880 u52 52) u64 64),Z3863⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3991,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u21 Z1142 21),(R Z2217 u123 123),Z3231⟩,⟨⟨Z480,Z4150,Z480,Z480⟩,Z1436,Z2417,Z3525⟩,⟨Z651,(R u96 (R Z1653 u80 80) 96),(R u101 (R u85 Z2742 85) 101),Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),(R Z2911 u128 128),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3920,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z990 20),Z2025,(R u121 Z2976 121)⟩,⟨⟨Z344,Z4040,Z344,Z344⟩,(R u96 Z1216 96),(R u101 Z2313 101),Z3327⟩,⟨(R u27 Z529 27),Z1510,Z2462,Z3598⟩,⟨(R Z721 u80 80),(R u36 Z1775 36),(R Z2804 u114 114),Z3792⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3944,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1066 85),Z2064,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R Z401 u80 80),Z4092,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1282 u91 91),(R Z2380 u106 106),Z3430⟩,⟨Z576,(R u96 Z1540 96),Z2594,Z3658⟩,⟨Z765,(R u37 Z1875 37),Z2842,Z3832⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3971,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1108 85),(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,Z1339,Z2400,Z3475⟩,⟨Z618,(R u96 Z1582 96),Z2678,Z3716⟩,⟨Z790,(R u101 Z1933 101),(R (R Z2885 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨Z284,Z3999,Z284,Z284⟩,(R u85 Z1158 85),(R Z2222 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z496,Z4154,Z496,Z496⟩,(R u21 Z1449 21),Z2424,Z3551⟩,⟨(R Z665 u69 69),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u50 Z2764 50),Z3760⟩,⟨(R u20 Z895 20),(R u101 Z1985 101),(R u57 Z2926 57),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3908,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u101 Z1996 101),(R u121 Z2932 121)⟩,⟨⟨Z289,Z4007,Z289,Z289⟩,(R u85 Z1169 85),(R (R Z2270 u100 100) u106 106),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z510 u106 106),Z4159,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1470,Z2429,Z3569⟩,⟨Z683,(R u37 (R u1 Z1678 1) 37),Z2769,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),Z2035,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z369,Z4046,Z369,Z369⟩,Z1224,Z2358,Z3335⟩,⟨Z542,(R Z1524 u32 32),(R (R Z2484 u80 80) u128 128),Z3608⟩,⟨Z731,Z1811,Z2814,Z3820⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1076,(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨⟨(R u1 Z408 1),Z4097,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1310 u28 28) u58 58),Z2386,Z3439⟩,⟨(R (R Z591 u28 28) u44 44),Z1545,(R (R Z2618 u52 52) u59 59),Z3666⟩,⟨(R Z772 u80 80),(R u101 Z1891 101),Z2855,Z3841⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3977,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1128,Z2197,(R Z3206 u128 128)⟩,⟨⟨Z471,Z4136,Z471,Z471⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2409,Z3514⟩,⟨(R Z639 u5 5),Z1595,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3724⟩,⟨Z830,(R u101 Z1939 101),Z2892,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 (R u20 Z941 20) 27),Z2009,(R u121 Z2940 121)⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,Z1182,Z2276,Z3318⟩,⟨⟨Z517,Z4163,Z517,Z517⟩,(R u85 Z1488 85),Z2444,Z3575⟩,⟨(R Z696 u46 46),(R u101 (R u65 Z1704 65) 101),Z2793,Z3782⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3935,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1050 21),Z2051,Z3093⟩,⟨⟨Z377,Z4083,Z377,Z377⟩,(R u57 (R u27 Z1239 27) 57),Z2370,Z3388⟩,⟨Z551,(R u96 Z1530 96),Z2488,Z3644⟩,⟨Z743,(R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52),Z2829,Z3825⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3958,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1081 21),(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u46 46) u58 58),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z421 1),Z4101,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1314 u28 28) u58 58),Z2390,Z3458⟩,⟨Z607,(R u27 Z1565 27),Z2636,Z3691⟩,⟨Z778,(R u101 Z1896 101),Z2863,Z3860⟩⟩,⟨⟨⟨Z172,Z3983,Z172,Z172⟩,(R u21 Z1132 21),Z2205,(R Z3210 u128 128)⟩,⟨⟨(R u42 Z477 42),Z4140,(R u42 Z477 42),(R u42 Z477 42)⟩,(R (R u27 Z1367 27) u59 59),Z2414,Z3521⟩,⟨Z647,(R u96 Z1634 96),(R u37 (R u21 Z2719 21) 37),Z3739⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,(R Z2907 u128 128),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3917,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z956 27),Z2019,(R u121 Z2944 121)⟩,⟨⟨Z331,Z4016,Z331,Z331⟩,(R u20 Z1195 20),(R u101 Z2307 101),Z3323⟩,⟨⟨(R u27 Z522 27),Z4167,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1500,(R (R Z2459 u46 46) u64 64),Z3589⟩,⟨(R Z718 u80 80),(R u36 Z1770 36),(R Z2800 u114 114),Z3787⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3939,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1062 85),(R Z2058 u100 100),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z385,Z4089,Z385,Z385⟩,(R u57 (R u27 Z1251 27) 57),(R Z2377 u106 106),Z3424⟩,⟨Z565,(R u96 Z1537 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3653⟩,⟨Z762,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2839,Z3829⟩⟩,⟨⟨⟨Z139,Z3964,Z139,Z139⟩,(R u85 Z1104 85),(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u46 46) u58 58),Z3158⟩,⟨⟨(R u65 Z443 65),Z4127,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1336,Z2395,Z3469⟩,⟨(R Z614 u80 80),(R u27 Z1571 27),(R Z2644 u123 123),Z3712⟩,⟨Z784,Z1905,(R (R Z2881 u52 52) u64 64),Z3864⟩⟩,⟨⟨⟨Z247,Z3992,Z247,Z247⟩,(R u21 Z1144 21),(R Z2219 u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,(R u96 Z1439 96),Z2418,Z3545⟩,⟨Z654,(R (R u96 Z1654 96) u128 128),(R u101 (R u85 Z2745 85) 101),Z3757⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),(R u57 Z2923 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3921,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z992 20),(R u36 Z2028 36),(R u121 Z2979 121)⟩,⟨⟨Z346,Z4041,Z346,Z346⟩,(R u96 Z1217 96),(R u101 Z2317 101),Z3328⟩,⟨(R u27 Z531 27),Z1518,Z2463,Z3601⟩,⟨(R Z723 u80 80),Z1785,Z2806,Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),(R u57 (R u42 Z2067 42) 57),Z3105⟩,⟨⟨(R Z403 u80 80),Z4093,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,(R Z2381 u106 106),Z3432⟩,⟨(R Z587 u44 44),(R u96 Z1541 96),Z2607,Z3660⟩,⟨Z766,(R u37 Z1879 37),Z2849,Z3833⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3972,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,Z1340,Z2401,Z3508⟩,⟨Z619,(R u96 Z1583 96),(R (R Z2695 u84 84) u114 114),Z3718⟩,⟨Z792,(R u101 Z1934 101),Z2886,Z3874⟩⟩,⟨⟨⟨Z285,Z4000,Z285,Z285⟩,(R u85 Z1159 85),Z2255,(R Z3237 u59 59)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R u21 Z1452 21),Z2425,Z3563⟩,⟨(R Z666 u69 69),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u50 Z2765 50),Z3761⟩,⟨(R u50 (R u20 Z896 20) 50),(R u101 Z1986 101),(R u57 Z2927 57),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3909,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1997 101),(R u121 Z2933 121)⟩,⟨⟨Z291,Z4008,Z291,Z291⟩,(R u85 Z1170 85),(R (R Z2271 u100 100) u106 106),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,(R u85 Z1475 85),Z2430,Z3570⟩,⟨Z688,(R u101 (R u65 Z1692 65) 101),(R u50 Z2770 50),Z3776⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3931,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),Z2045,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z373,Z4047,Z373,Z373⟩,(R u96 Z1228 96),Z2359,Z3337⟩,⟨Z543,(R Z1526 u32 32),(R (R Z2485 u80 80) u128 128),Z3610⟩,⟨Z734,(R Z1813 u100 100),Z2815,Z3821⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3955,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z411 1),Z4098,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1311 u28 28) u58 58),Z2387,Z3445⟩,⟨Z594,Z1546,(R (R Z2619 u52 52) u59 59),Z3668⟩,⟨(R Z773 u80 80),(R u101 Z1892 101),Z2856,Z3854⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3978,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1129,Z2198,(R Z3207 u128 128)⟩,⟨⟨(R u42 Z472 42),Z4137,(R u42 Z472 42),(R u42 Z472 42)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2411,Z3515⟩,⟨(R Z640 u5 5),Z1599,Z2700,Z3733⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),Z2897,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 (R u20 Z944 20) 27),Z2011,(R u121 Z2941 121)⟩,⟨⟨Z305,Z4012,Z305,Z305⟩,(R u20 Z1188 20),(R u37 Z2287 37),Z3319⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1490 85),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3577⟩,⟨(R Z697 u46 46),(R (R Z1760 u100 100) u106 106),Z2794,Z3783⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3936,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,Z3094⟩,⟨⟨Z379,Z4084,Z379,Z379⟩,(R u57 Z1242 57),Z2371,Z3399⟩,⟨Z556,Z1532,(R u57 (R u50 Z2490 50) 57),Z3645⟩,⟨Z747,(R (R u36 (R Z1840 u34 34) 36) u44 44),Z2832,Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1083 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1327,Z2391,Z3460⟩,⟨Z611,(R u27 Z1566 27),Z2639,Z3707⟩,⟨Z779,(R u101 Z1898 101),Z2869,Z3861⟩⟩,⟨⟨⟨Z178,Z3984,Z178,Z178⟩,(R u21 Z1133 21),Z2211,Z3211⟩,⟨⟨(R u42 Z478 42),Z4148,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1432 96),Z2415,Z3522⟩,⟨Z648,(R u96 Z1637 96),(R u37 (R u21 Z2720 21) 37),Z3752⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),(R Z2909 u128 128),Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,Z981,(R u36 Z2022 36),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z334,Z4036,Z334,Z334⟩,(R u20 Z1201 20),(R u101 Z2310 101),Z3325⟩,⟨(R u27 Z524 27),Z1506,(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨(R Z719 u80 80),(R u36 Z1773 36),(R Z2801 u114 114),Z3789⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3940,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1064 85),(R Z2059 u100 100),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,(R u121 Z1268 121),(R Z2378 u106 106),Z3427⟩,⟨Z566,(R u96 Z1538 96),(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58),Z3654⟩,⟨Z763,(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),Z2840,Z3830⟩⟩,⟨⟨⟨Z141,Z3967,Z141,Z141⟩,(R u85 Z1105 85),Z2170,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1337,Z2398,Z3471⟩,⟨(R Z616 u80 80),(R u27 Z1572 27),(R Z2645 u123 123),Z3713⟩,⟨Z786,(R u37 Z1908 37),(R Z2882 u52 52),Z3866⟩⟩,⟨⟨⟨Z261,Z3997,Z261,Z261⟩,(R u85 Z1156 85),(R Z2220 u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z488,Z4152,Z488,Z488⟩,(R (R Z1444 u84 84) u91 91),Z2420,Z3546⟩,⟨Z656,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R u101 (R u85 Z2746 85) 101),Z3758⟩,⟨Z883,(R u37 Z1970 37),(R u57 Z2924 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R Z61 u34 34),Z3923,(R Z61 u34 34),(R Z61 u34 34)⟩,(R u20 Z995 20),(R u36 Z2029 36),Z3052⟩,⟨⟨(R Z349 u69 69),Z4043,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1218,(R u101 Z2320 101),Z3331⟩,⟨(R u27 Z532 27),Z1519,Z2466,Z3602⟩,⟨Z724,Z1791,Z2811,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3948,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1069 85),(R u57 (R u42 Z2070 42) 57),(R u57 Z3106 57)⟩,⟨⟨(R Z404 u80 80),Z4094,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1294,Z2382,Z3433⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 Z1542 96),Z2613,Z3661⟩,⟨Z767,(R u37 (R Z1888 u5 5) 37),Z2850,Z3835⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3974,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1110 85),(R (R Z2194 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u42 Z463 42),Z4132,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u27 Z1353 27),Z2402,Z3509⟩,⟨Z621,(R u96 Z1587 96),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3719⟩,⟨Z795,(R u101 Z1935 101),Z2888,Z3875⟩⟩,⟨⟨⟨Z286,Z4003,Z286,Z286⟩,(R u85 Z1166 85),Z2256,Z3257⟩,⟨⟨Z499,Z4156,Z499,Z499⟩,(R u21 Z1456 21),Z2426,Z3564⟩,⟨(R Z669 u69 69),Z1659,(R u50 Z2766 50),Z3762⟩,⟨(R u20 Z897 20),(R u101 Z1987 101),(R u57 Z2928 57),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
