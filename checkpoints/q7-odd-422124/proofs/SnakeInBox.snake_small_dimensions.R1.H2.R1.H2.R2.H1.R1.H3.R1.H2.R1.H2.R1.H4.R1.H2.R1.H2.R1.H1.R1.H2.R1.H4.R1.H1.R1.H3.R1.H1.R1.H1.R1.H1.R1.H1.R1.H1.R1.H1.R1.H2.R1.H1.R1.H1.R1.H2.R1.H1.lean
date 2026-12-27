import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2754818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107724912) (lf 57349) (lf 57349)) (lf 7449485359) (lf 123709085556937) (lf 17114783959)) (node (lf 112710479093893) (lf 136351858458776) (lf 16846119067) (lf 3244301)) (node (lf 119309428007063) (lf 12752224432) (lf 6913040483) (lf 3195235)) (node (lf 1466531) (lf 1695949) (lf 69826572574799) (lf 10469859356))) (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 14430134419) (lf 8523833403)) (node (lf 936845489248256136) (lf 68723570860085) (lf 12839492374438240419868) (lf 3244321)) (node (lf 120407194837147) (lf 4899512325) (lf 56631426072614) (lf 3309947)) (node (lf 843815) (lf 893005) (lf 8855513644349823500462) (lf 15771877406))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 135804653084887) (lf 139105000063164)) (node (lf 1946329107) (lf 12685058205) (lf 69825364353055) (lf 3195197)) (node (lf 103364630364308) (lf 98531217821735768159698950) (lf 131957033582792) (lf 136349106503696)) (node (lf 483375) (lf 6375989263) (lf 1085498367919390896) (lf 16107462768))) (node (node (node (lf 4899086345) (lf 16108052592) (lf 4899086345) (lf 4899086345)) (lf 9002857885867424759956) (lf 136904298930377) (lf 1148555360443547838)) (node (lf 1237015) (lf 11732696719070832476190) (lf 122609976598687) (lf 3162443)) (node (lf 999903581552459926) (lf 40136872591368) (lf 68727060930637) (lf 1925272)) (node (lf 7315234853) (lf 62128917192783) (lf 2023651) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 123709085556881) (lf 136905641107641)) (node (lf 96217938927759) (lf 8254890043) (lf 1024091) (lf 3227925)) (node (lf 828746454143238280) (lf 565315) (lf 55531981545509) (lf 3178861)) (node (lf 6778363941) (lf 1695939) (lf 69826438094895) (lf 138548935098396))) (node (node (node (lf 2483200005) (lf 14362173526) (lf 2483200005) (lf 2483200005)) (lf 3288702993) (lf 679957) (lf 16980598971)) (node (lf 1812127763) (lf 68723570810909) (lf 53332690001999) (lf 3227941)) (node (lf 981886983952629915) (lf 109964384813188) (lf 135805189808295) (lf 86871082516496)) (node (lf 95668720124038) (lf 14027432077) (lf 62129789829200) (lf 139648580960286))) (node (node (node (lf 11208302727) (lf 1925220) (lf 11208302727) (lf 11208302727)) (lf 12550840499) (lf 9076798002144061571270) (lf 69827243663455)) (node (lf 3557007381) (lf 16980091037) (lf 140202833862875) (lf 3277119)) (node (lf 18144022421519) (lf 118210990497927) (lf 893035) (lf 10604445726)) (node (lf 1925293) (lf 16040730831) (lf 1007699) (lf 17046986878))) (node (node (node (lf 110511187370119) (lf 16913358972) (lf 110511187370119) (lf 110511187370119)) (lf 4228276263) (lf 1117015867454570696) (lf 3162371)) (node (lf 2080563207) (lf 17114325167) (lf 9371954918371161129118) (lf 3293515)) (node (lf 53328528793629) (lf 128106595147913) (lf 68726792429613) (lf 17046896766)) (node (lf 11879686309) (lf 62128917192777) (lf 2056403) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 12819243183) (lf 132505178546321) (lf 1121531563521802424)) (node (lf 927837191354310790) (lf 12819341499) (lf 1024097) (lf 3277079)) (node (lf 972878684850651272) (lf 1614019) (lf 55531914428452) (lf 3244399)) (node (lf 55528894341157) (lf 1925339) (lf 140203907735783) (lf 10603749406))) (node (node (node (lf 11074084997) (lf 138552827412566) (lf 11074084997) (lf 11074084997)) (lf 11879702673) (lf 52232641372183) (lf 2072701)) (node (lf 10403094675) (lf 11658900734477227884572) (lf 53332689936415) (lf 3244331)) (node (lf 1946378261) (lf 56630151028807) (lf 9076843046387410583718) (lf 13087408144)) (node (lf 3288637449) (lf 1695823) (lf 62129655382064) (lf 1597603))) (node (node (node (lf 11208417415) (lf 17046683748) (lf 11208417415) (lf 11208417415)) (lf 29140480991253) (lf 9076798002144061472918) (lf 69827176546398)) (node (lf 99516071190675) (lf 139100905906333) (lf 123710025162911) (lf 3227973)) (node (lf 52231030431767) (lf 7896134315035445444742) (lf 1941739) (lf 1245251)) (node (lf 1532067) (lf 13893165199) (lf 679987) (lf 117659824472116))) (node (node (node (lf 110511187435657) (lf 138554572243056) (lf 110511187435657) (lf 110511187435657)) (lf 4161159206) (lf 1794139) (lf 3252619)) (node (lf 10256777031044682629126) (lf 1144019321196232862) (lf 53332622835744) (lf 3342673)) (node (lf 1297089471455674396) (lf 8560262142083443769480) (lf 139104396091565) (lf 98966515908636)) (node (lf 11611185293) (lf 101553901350691461298487368) (lf 9224480056518695862450) (lf 819267)))) (node (node (node (node (lf 1597587) (lf 15772221512) (lf 1597587) (lf 1597587)) (lf 11745419407) (lf 712787) (lf 2056315)) (node (lf 97316511015049) (lf 16845856923) (lf 1024077) (lf 3293467)) (node (lf 10404368998033204142098) (lf 1613893) (lf 61029808365639) (lf 3252619)) (node (lf 1368103) (lf 663629) (lf 140203907735727) (lf 123155906297886))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 51682885550102) (lf 68727664902204)) (node (lf 14161240211) (lf 16980091067) (lf 69825364451359) (lf 3178801)) (node (lf 1946329101) (lf 56630687948871) (lf 132506789404873) (lf 9664495632)) (node (lf 3221520392) (lf 6375989319) (lf 132507057856689) (lf 1335396))) (node (node (node (lf 1122313) (lf 136354877866086) (lf 1122313) (lf 1122313)) (lf 29140413874196) (lf 123709622509721) (lf 572024230268092478)) (node (lf 99516071190661) (lf 69823216705567) (lf 140202699612375) (lf 3211591)) (node (lf 122606218076303) (lf 40136939708425) (lf 1941613) (lf 15033630816)) (node (lf 3288703013) (lf 8781650092566125265038) (lf 2007267) (lf 12080472116))) (node (node (node (lf 112709673787525) (lf 139654889193596) (lf 112709673787525) (lf 112709673787525)) (lf 12416622745) (lf 8255135771) (lf 3350935)) (node (lf 118208171548823) (lf 12685090993) (lf 15101313232) (lf 3211615)) (node (lf 417827) (lf 745551) (lf 1135037413930401964) (lf 117658213859356)) (node (lf 15906218125) (lf 132505178595529) (lf 17114800375) (lf 1925187))))) (node (node (node (node (node (lf 155653) (lf 16643981379) (lf 155653) (lf 155653)) (lf 4228243495) (lf 132505178579145) (lf 16577781975)) (node (lf 9961593105864873598982) (lf 1531963) (lf 1126021967331868826) (lf 3211535)) (node (lf 119307280490633) (lf 12752191664) (lf 106993846205060452603936802) (lf 3228003)) (node (lf 1859747) (lf 1679555) (lf 69826572574767) (lf 15771861020))) (node (node (node (lf 4630585349) (lf 123159664394326) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 14698569875) (lf 114248139091603012690067514)) (node (lf 936845489248239752) (lf 68723570860061) (lf 1826911) (lf 3293473)) (node (lf 120407060603027) (lf 6778626117) (lf 60480052314150) (lf 3342715)) (node (lf 6912532487) (lf 630797) (lf 9372026984762365821102) (lf 131951999451166))) (node (node (node (lf 4765048839) (lf 139653010145376) (lf 4765048839) (lf 4765048839)) (lf 3557187603) (lf 122610110881943) (lf 1139548161054703804)) (node (lf 3556941843) (lf 16980091061) (lf 105784551419033653416149022) (lf 3244349)) (node (lf 103364630364300) (lf 118211393167559) (lf 136355080093896) (lf 138548129792016)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 1085498367650955440) (lf 16644333688))) (node (node (node (lf 9740205138888510980100) (lf 16643981419) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 9002839869819446395028) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 2080563219) (lf 12819325087) (lf 140202699579551) (lf 3195211)) (node (lf 999903581552459918) (lf 43985364631560) (lf 68727060930605) (lf 16107372656)) (node (lf 4094009357) (lf 53331750395977) (lf 2023635) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 17046683715) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 132505178579089) (lf 136904835801273)) (node (lf 113810124972175) (lf 8254906427) (lf 745501) (lf 3326229)) (node (lf 972861642219094152) (lf 581699) (lf 59930162274341) (lf 3244397)) (node (lf 3557072901) (lf 1794255) (lf 110620845065368920025317422) (lf 139648446742556))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 7583703085) (lf 565269) (lf 17114816731)) (node (lf 3422740499) (lf 68723570745373) (lf 69825498701911) (lf 3309861)) (node (lf 981886983818403986) (lf 112163408068740) (lf 9076870068535266394310) (lf 10939924496)) (node (lf 3288653861) (lf 15906480325) (lf 62129789829168) (lf 12080021539))) (node (node (node (lf 13355786375) (lf 16107044964) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 8191327264458147414166) (lf 69827243663423)) (node (lf 3556941829) (lf 103915996946589) (lf 123710025195679) (lf 3326271)) (node (lf 34636831121431) (lf 127007083520135) (lf 909419) (lf 1245219)) (node (lf 1433763) (lf 14027448463) (lf 1007667) (lf 12080144436))) (node (node (node (lf 84122371432581) (lf 17046683755) (lf 84122371432581) (lf 84122371432581)) (lf 4228276247) (lf 1008925627905540248) (lf 3187075)) (node (lf 47830836371463) (lf 17114325151) (lf 1843297) (lf 3342667)) (node (lf 53328528793617) (lf 8560262142083443769540) (lf 110016824881924623630434348) (lf 86871887822876)) (node (lf 12685025453) (lf 53331750363153) (lf 2056371) (lf 14362894422)))) (node (node (node (node (lf 1335431) (lf 13422592072) (lf 1335431) (lf 1335431)) (lf 11879702671) (lf 132506252353681) (lf 9187586568371679461560)) (node (lf 1187857) (lf 12685107355) (lf 794653) (lf 3162395)) (node (lf 1269787) (lf 1630403) (lf 486444291670442020) (lf 3285391)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 132507192058063) (lf 13087522846))) (node (node (node (lf 13221568645) (lf 139652339056726) (lf 13221568645) (lf 13221568645)) (lf 16174686383) (lf 51682885648454) (lf 8389615725)) (node (lf 14161191059) (lf 11658900734476825231388) (lf 69825498701855) (lf 3260715)) (node (lf 1946378253) (lf 43435608825863) (lf 9076870068535266164902) (lf 109960827043856)) (node (lf 3221536804) (lf 5436465223) (lf 132507192107185) (lf 13423108168))) (node (node (node (lf 13355901063) (lf 15435915366) (lf 13355901063) (lf 13355901063)) (lf 33538661720085) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 99516339626131) (lf 1564735) (lf 140202833862863) (lf 3260741)) (node (lf 3468267126628559306774) (lf 8486430125394151096454) (lf 1958123) (lf 1597592)) (node (lf 1925307) (lf 16040845519) (lf 67076786634802) (lf 123157382692916))) (node (node (node (lf 900799099506311300) (lf 139654083887216) (lf 900799099506311300) (lf 900799099506311300)) (lf 4161159190) (lf 778331) (lf 3260675)) (node (lf 87421443301523) (lf 12819341497) (lf 123709958062288) (lf 3178845)) (node (lf 1297089471455674384) (lf 8560262142083443753096) (lf 132507057627309) (lf 10469531676)) (node (lf 15906218149) (lf 101553310987325458780586000) (lf 16980582645) (lf 1597540)))) (node (node (node (node (lf 873787397950718084) (lf 131954818023496) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452263) (lf 745555) (lf 8523849851)) (node (lf 792713258540826760) (lf 9224227824150620029082) (lf 630813) (lf 3326235)) (node (lf 10404369013426501148690) (lf 5167980613) (lf 61029808136231) (lf 3187075)) (node (lf 385063) (lf 7315529805) (lf 140203773452495) (lf 10604019742))) (node (node (node (lf 1543577607) (lf 15772418144) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328720) (lf 423386199232135190) (lf 139105000128748)) (node (lf 7748434236364146507923) (lf 103916399665309) (lf 69825364418639) (lf 3244337)) (node (lf 4093878293) (lf 56630687883271) (lf 136904835915977) (lf 126453501706256)) (node (lf 385069) (lf 7449731143) (lf 132506789224625) (lf 15436374118))) (node (node (node (lf 1140924423) (lf 138553901154406) (lf 1140924423) (lf 1140924423)) (lf 32988905898004) (lf 136903762043081) (lf 140203773386943)) (node (lf 99516339626117) (lf 4228243487) (lf 122610245099679) (lf 3227975)) (node (lf 122608365592731) (lf 44535120453641) (lf 68727060930661) (lf 1245284)) (node (lf 4094042157) (lf 1712209) (lf 2007251) (lf 15772057652))) (node (node (lf 95118293082253) (lf 16711622837) (lf 14967070931) (lf 3178761)) (node (lf 118207768879239) (lf 104466222612656) (lf 123709958062288) (lf 3318163)) (node (lf 811043) (lf 876623) (lf 1957999) (lf 123155772080156)) (node (lf 1433647) (lf 114912858284177) (lf 16712130791) (lf 1597547))))) (node (node (node (node (node (lf 155655) (lf 16644595832) (lf 155655) (lf 155655)) (lf 3154436111) (lf 114912724066449) (lf 2039929)) (node (lf 87420906365063) (lf 4228358203) (lf 794715) (lf 3244303)) (node (lf 119309428007061) (lf 12617973936) (lf 59930162520133) (lf 3309923)) (node (lf 1351717) (lf 1794253) (lf 69826438291535) (lf 131951865233436))) (node (node (node (lf 1409392645) (lf 14362116182) (lf 1409392645) (lf 1409392645)) (lf 3288719377) (lf 981902380672499858) (lf 17114833147)) (node (lf 1543675923) (lf 33538661785629) (lf 53332690034775) (lf 3178789)) (node (lf 120409073885339) (lf 6778560517) (lf 128108608413863) (lf 10201726992)) (node (lf 6912598055) (lf 14027432133) (lf 1974385) (lf 136350046027806))) (node (node (node (lf 9597689991) (lf 15435874404) (lf 9597689991) (lf 9597689991)) (lf 483379) (lf 119311441649815) (lf 139104597409980)) (node (lf 29139004465157) (lf 12684992669) (lf 105785658228184424664121374) (lf 3277117)) (node (lf 103364630315148) (lf 127007486189767) (lf 136355549880520) (lf 139647641436176)) (node (lf 1433773) (lf 4058707078566841466894) (lf 1085497268139327664) (lf 16912449571))) (node (node (node (lf 84122371432583) (lf 16644923512) (lf 84122371432583) (lf 84122371432583)) (lf 9002857884217955877012) (lf 136904298930329) (lf 1148553160883421374)) (node (lf 47830836371475) (lf 17114325179) (lf 140202699514015) (lf 3244363)) (node (lf 999903581552427150) (lf 43985364615176) (lf 62129722466349) (lf 16644243576)) (node (lf 7315365933) (lf 62127843418185) (lf 2023603) (lf 13422362691)))) (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (lf 4058562945784431820814) (lf 132506252353737) (lf 1121531563521933528)) (node (lf 113811198828687) (lf 8254873627) (lf 8389353501) (lf 3211543)) (node (lf 972878684850667668) (lf 680003) (lf 59380406698052) (lf 3342701)) (node (lf 6778429477) (lf 1925327) (lf 110621361578709332567638062) (lf 10940039198))) (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 7583703057) (lf 5503483924) (lf 17114816699)) (node (lf 3025491222364862709779) (lf 11658617006051033448476) (lf 53332690001951) (lf 3162411)) (node (lf 981886983952621714) (lf 1630279) (lf 9076870068535266394278) (lf 98965710602256)) (node (lf 2617548809) (lf 13758931085) (lf 508967238280806448) (lf 12080930868))) (node (node (node (lf 11208351879) (lf 16643981412) (lf 11208351879) (lf 11208351879)) (lf 837768498751226002) (lf 9076798002144061571222) (lf 69827243532351)) (node (lf 10182836931262867980292) (lf 139100905971885) (lf 123710025162959) (lf 3350935)) (node (lf 52229017165847) (lf 127008023109831) (lf 876643) (lf 1335448)) (node (lf 1532079) (lf 14966972615) (lf 811091) (lf 13087703092))) (node (node (node (lf 110510650499205) (lf 17047576702) (lf 110510650499205) (lf 110510650499205)) (lf 3422871575) (lf 1117012018962432152) (lf 3195139)) (node (lf 5838725143) (lf 140200551866527) (lf 6510338129) (lf 3178833)) (node (lf 53328528777233) (lf 7969930299079227113608) (lf 110016824868412175078228012) (lf 10469269532)) (node (lf 15906250925) (lf 62127843385361) (lf 1859795) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 8855446076609906966728) (lf 1121531562716496056)) (node (lf 2951623176328392572936) (lf 12819325083) (lf 8389402701) (lf 3195163)) (node (lf 17044376608787) (lf 1728707) (lf 59380406452260) (lf 3309935)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 132507192058031) (lf 109961766567966))) (node (node (node (lf 11074117765) (lf 15033204832) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 51682885648406) (lf 8389615677)) (node (lf 10403111059) (lf 12685107381) (lf 69825364451415) (lf 3309867)) (node (lf 4093878299) (lf 56630687899719) (lf 9076870067985174806694) (lf 117657408552976)) (node (lf 2550431752) (lf 6376005711) (lf 132507192074417) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 32988906012708) (lf 123709622509769) (lf 69827176415294)) (node (lf 86321931657349) (lf 4228341791) (lf 123710025097375) (lf 3293509)) (node (lf 3468267126628559306766) (lf 8486466157489704943750) (lf 1925347) (lf 13423018056)) (node (lf 1053944579064430754) (lf 14966972559) (lf 2023669) (lf 12080414772))) (node (node (node (lf 9887797121271134789636) (lf 138555109113976) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3355754518) (lf 1007707) (lf 3293443)) (node (lf 118207768879251) (lf 12819341489) (lf 123709958062288) (lf 3277149)) (node (lf 303139) (lf 647245) (lf 139104127393965) (lf 13087506460)) (node (lf 12684992653) (lf 101553901350691461298487312) (lf 16712114357) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 12819226767) (lf 679955) (lf 8389615675)) (node (lf 936828446616682632) (lf 1548349) (lf 1024029) (lf 3178785)) (node (lf 87421711769747) (lf 55530505183301) (lf 60480052543558) (lf 3219847)) (node (lf 6912598055) (lf 630853) (lf 140203773452463) (lf 126454441230366))) (node (node (node (lf 4764803079) (lf 131956428636256) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 119311441748167) (lf 1139548161054703804)) (node (lf 1220629) (lf 139100906021021) (lf 52232641437727) (lf 3260721)) (node (lf 2213753419977885646860) (lf 98530627489893313900199942) (lf 136905372803273) (lf 15771762704)) (node (lf 483373) (lf 5302181903) (lf 1085498367919587536) (lf 1335403))) (node (node (node (lf 4899020807) (lf 139653412798566) (lf 4899020807) (lf 4899020807)) (lf 6936804533563976614036) (lf 119311441666201) (lf 1148555360443678942)) (node (lf 702645114753925252) (lf 8523341871) (lf 140202699612319) (lf 3293511)) (node (lf 855771350710796430) (lf 43985364631620) (lf 62129722662989) (lf 15436284006)) (node (lf 7315267629) (lf 53331750412361) (lf 2007219) (lf 131953475846196))) (node (node (lf 112710479126669) (lf 136901614280857) (lf 14967070875) (lf 3211529)) (node (lf 118208171532435) (lf 104466222612656) (lf 15101264080) (lf 3342687)) (node (lf 1351843) (lf 876635) (lf 69826572574823) (lf 10469802012)) (node (lf 3288719399) (lf 132506252353743) (lf 16712130775) (lf 1925315))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16912449603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468967) (lf 132506252353741) (lf 136905641238745)) (node (lf 113809185431687) (lf 4094124083) (lf 8389402715) (lf 3178773)) (node (lf 119309428007049) (lf 1597507) (lf 59930162520101) (lf 3342691)) (node (lf 3557138469) (lf 1925325) (lf 69826438291503) (lf 136349911810076))) (node (node (node (lf 4630618117) (lf 126458199326806) (lf 4630618117) (lf 4630618117)) (lf 7583703087) (lf 680005) (lf 16980599003)) (node (lf 3422724115) (lf 68723570810925) (lf 69825498701915) (lf 3195173)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 131407143297191) (lf 85771570872336)) (node (lf 6912532487) (lf 15906513101) (lf 62129722499121) (lf 138549069316126))) (node (node (node (lf 10134560903) (lf 876644) (lf 10134560903) (lf 10134560903)) (lf 417811) (lf 122609976533143) (lf 2089087)) (node (lf 1946329093) (lf 16980091053) (lf 123710025195735) (lf 3326269)) (node (lf 1302559) (lf 127008023060679) (lf 1925227) (lf 10470227996)) (node (lf 1532077) (lf 14966989007) (lf 1007715) (lf 16912769148))) (node (node (node (lf 110510650499207) (lf 16912449643) (lf 110510650499207) (lf 110510650499207)) (lf 9002857885867424645268) (lf 136903761928345) (lf 9408965512754617893054)) (node (lf 5838659603) (lf 12819226783) (lf 9371954918371161194702) (lf 3260747)) (node (lf 18144022470673) (lf 128107668906183) (lf 68726792429645) (lf 16912679036)) (node (lf 3984766962290204639244) (lf 62128917192781) (lf 2056419) (lf 13423370312)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (lf 11879702695) (lf 123709085524113) (lf 1121531563521933496)) (node (lf 927837190414786694) (lf 4501284810151336230938) (lf 794701) (lf 3227927)) (node (lf 972878684850667656) (lf 811075) (lf 59380406698020) (lf 3211631)) (node (lf 6778298373) (lf 1794243) (lf 110621361574202983892762670) (lf 98966650126366))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 11216124826914795126800) (lf 1761367) (lf 9372081034554964132026)) (node (lf 10134659219) (lf 11658900734477227950108) (lf 69825498701903) (lf 3195179)) (node (lf 1286173) (lf 47834058006599) (lf 8781695141208057757862) (lf 9664225296)) (node (lf 3288653833) (lf 15906480269) (lf 62129789599792) (lf 1335363))) (node (node (node (lf 13355835527) (lf 16912449636) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 9076770979996205891734) (lf 69826438225983)) (node (lf 86321931657363) (lf 139100905971869) (lf 140202833862871) (lf 3178821)) (node (lf 52231030431771) (lf 127008023044231) (lf 1007723) (lf 12080840756)) (node (lf 1925295) (lf 16040714439) (lf 811059) (lf 109963242962996))) (node (node (node (lf 110511187370117) (lf 136355548954736) (lf 110511187370117) (lf 110511187370117)) (lf 4228177943) (lf 1117015867454455960) (lf 3227907)) (node (lf 5838659591) (lf 140200551768223) (lf 6510338081) (lf 3211601)) (node (lf 1297054836638056464) (lf 8560262138234951729288) (lf 139104396091597) (lf 10940022812)) (node (lf 12684992677) (lf 62128917192721) (lf 1859763) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 13422649416) (lf 1335443) (lf 1335443)) (lf 12819226791) (lf 1728595) (lf 1121530463204868280)) (node (lf 2951695242168969052172) (lf 12550824091) (lf 8389402653) (lf 3277083)) (node (lf 32437673631771) (lf 1859779) (lf 1892455) (lf 3342703)) (node (lf 94569074278532) (lf 5436448837) (lf 140203907735759) (lf 117658348077086))) (node (node (node (lf 11074183301) (lf 126458870415456) (lf 11074183301) (lf 11074183301)) (lf 16174686381) (lf 47834259308566) (lf 8389500989)) (node (lf 12013756563) (lf 12685107357) (lf 52232909938719) (lf 3326251)) (node (lf 2214830101) (lf 47833655336967) (lf 136905372803303) (lf 123154966773776)) (node (lf 3221536776) (lf 7449747535) (lf 132507057856721) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 131956831289446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 32988906012692) (lf 136904298930391) (lf 69826371108926)) (node (lf 99516339658901) (lf 8523341883) (lf 140202833862815) (lf 3342661)) (node (lf 122606218076311) (lf 1646665) (lf 2056427) (lf 14362542166)) (node (lf 1417261) (lf 16040714383) (lf 2056437) (lf 126455917625396))) (node (node (node (lf 86321394720901) (lf 139654620758136) (lf 86321394720901) (lf 86321394720901)) (lf 4161060886) (lf 745499) (lf 3326211)) (node (lf 87421443301511) (lf 12819308721) (lf 15101313240) (lf 3342685)) (node (lf 319523) (lf 745549) (lf 1080994218401956012) (lf 109961632350236)) (node (lf 15906349229) (lf 123709085573321) (lf 16980549813) (lf 15436636262)))) (node (node (node (node (lf 1409359877) (lf 138551887888456) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 14698602707) (lf 8523833435)) (node (lf 936845489248256140) (lf 33539064504349) (lf 8389238813) (lf 3211553)) (node (lf 102815008792731) (lf 6778593349) (lf 60480052543526) (lf 3277179)) (node (lf 319495) (lf 7315497029) (lf 131407143362735) (lf 10604077086))) (node (node (node (lf 2617434119) (lf 136354475212896) (lf 2617434119) (lf 2617434119)) (lf 434227) (lf 122610110881991) (lf 139105000128700)) (node (lf 29139004465171) (lf 12685058221) (lf 69825364418591) (lf 3178813)) (node (lf 86321998758028) (lf 98531217785703672605851654) (lf 136355549880550) (lf 131951059927056)) (node (lf 876589) (lf 7449862223) (lf 1085498367919587504) (lf 1925283))) (node (node (node (lf 4899020805) (lf 16107044971) (lf 4899020805) (lf 4899020805)) (lf 9002857885867424759972) (lf 136903762043033) (lf 1148555360443678910)) (node (lf 810733704834072708) (lf 8523341855) (lf 140202699579599) (lf 3342663)) (node (lf 999886538786652302) (lf 360328107062231048) (lf 62129722662957) (lf 1245291)) (node (lf 4094009381) (lf 62127843434569) (lf 2056439) (lf 136351522422836))) (node (node (lf 112711552868493) (lf 16711622809) (lf 14698569883) (lf 3178765)) (node (lf 963857191810515078) (lf 12752224440) (lf 1859683) (lf 3162467)) (node (lf 1368227) (lf 12175328519692063703106) (lf 62129856897103) (lf 126454307012636)) (node (lf 4228259887) (lf 123709085573265) (lf 17114783975) (lf 16107044931))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ca311c54f0c45 0x12a4219487b866a 0x1774133487d8672 0x186c32a425d84ba) (w 0x10d2440c2df10ff 0xba40ea48838832 0x172432a488585ca 0x19142eb8640910f)) (q (w 0xb0413c82608c83 0x180426f84488c8b 0x222e25988809113 0x70c16e819b04e1) (w 0x1c33786710d62 0x223e110808e911b 0x22462f285ef0a59 0x1972449c57d0ca5))) (q (q (w 0x4b244ac5e30bd2 0x225e09f81450526 0x195444cc5cb04e5 0x135426583929137) (w 0x227e2e88434913b 0x3b4450c23f04e5 0x3e4300844c9147 0x3cc07b801a914b)) (q (w 0x22a60768436914f 0x12fc21a48ab8832 0x1142456c41901da 0xd0c225c44b0bc6) (w 0x177c31d4451899a 0xb8c17381d4915f 0x22ce280851c9163 0x22d623384651021)))) (q (q (q (w 0x22d441f84631039 0x22e62308758916f 0x22ee45b87650eaa 0x185245ec6250c7d) (w 0x1b8a30ac6170baa 0x17dc45e46178e3a 0x13da460c2c3117f 0x117441148c389ae)) (q (w 0x118c40748c59022 0x1442462c8c508b2 0xa3408d48c78b9a 0xd1c227411b88f2) (w 0x11e62f98610851b 0x1942464c4d10899 0x210a465c4330b92 0x18f2466c82108c6))) (q (q (w 0x1c7434a48cf8c4a 0x234629e86148d2b 0x234e3e784670fbd 0x816104820504e1) (w 0x1dea104c40d09f9 0x96246ac77708c6 0x156432148d7847e 0x17d42f987e091b3)) (q (w 0x1ad437d86e891b7 0x184246ec1c306fe 0x207440788df8bfa 0xef41e188ca91c3) (w 0x232e1a4801a8787 0x238e2fb82c30c7d 0x1ada472c2eb0605 0x59235bc1c30cf2))))) (q (q (q (q (w 0x173c28848e785d6 0x23ae31481d491d3 0x1a3a452c4e31149 0xe941b8468f8e32) (w 0x7a40ea43a586de 0x1f0c402801a91db 0x23be2ed863e900b 0x20ba478c56f0c81)) (q (w 0x203a479c45d08ce 0x23ce479881d08be 0x1d9a47ac55b0eb5 0xc4c46548f78922) (w 0x23e62ac86409197 0x112a47dc4190859 0x187c32a48fd89a2 0x2406313848291ff))) (q (q (w 0x70a481c5d10859 0x17e430846b58d6a 0x108c0918482920b 0x108e26b88e68247) (w 0x6a473c0d70221 0x3d43c6c78d0f26 0x1e5a3c9c0f901f6 0x1e4c3da87eb114e)) (q (w 0x241e1648304914f 0x24261a68345101d 0x952485c0710215 0x83c17d490d847e) (w 0x354088490f842e 0xf3423e84e69223 0x1c3a0aec16502ba 0x244e2c5837f0c2e)))) (q (q (q (w 0x1c9248ac6250cb9 0x1c64337491780c2 0x246e00386b11233 0xdfc00389190dc9) (w 0x247638c86e49233 0x10ca48fc5c70a1d 0xc7c3ad49218956 0x120e09084829247)) (q (w 0x752492c23f04e1 0x144215ec2bd05a2 0x19e433b42d1831a 0x19e62e6850c8cef) (w 0x752493c18d0365 0x189c31483930aea 0x24a615e86410c7e 0x85c10782c90601))) (q (q (w 0x23dc3b0817f1252 0xc4c306846b068a 0x10bc29284eb0bf6 0x23da494c4930e8e) (w 0x24a6494892b8be6 0x24b62fa827b0c1d 0x17ec307827b0e9d 0x124c3a3492f8a4a)) (q (w 0x24ce0c685149263 0x5943a482df04e1 0x8fc0d48219042e 0x111402a819902fe) (w 0x24a43ab860d087e 0x1da449785250bf6 0x85c0d449299256 0x6a249ac65f125f)))))) (q (q (q (q (q (w 0x24e602a893782fe 0x1540bf86251269 0x149c2fd892911ee 0x24d614e83009253) (w 0x183249dc4190865 0x199432f843f0bae 0x18b631681d4927b 0xc1418182c51161)) (q (w 0x25061f784f0927f 0x19be338866f000d 0xc02338c18d1049 0x15e24a1c217041e) (w 0x15e62df85c3074e 0x1f524a2c11f02c1 0x25263e78947863e 0xd7248dc91b0385))) (q (q (w 0x1ac40e1494b87d2 0x25362e782708d63 0xdfa4a7c5c70a19 0xad40ea46e58dca) (w 0xb2c15d81d492a3 0x254e18f835c8577 0x9824aac90304b1 0x2dc12641ef83de)) (q (w 0x255e03b8144849b 0x1dda4acc2c90ed5 0x17ec307495b8926 0x257e2e5865492bb) (w 0x19a63358669000d 0x236c335c18d109d 0x258e160878892c3 0x197a316c5570c59)))) (q (q (q (w 0x106449049658c4a 0x25a6249877092cf 0x1e8a4b5c23f04e9 0x4740a0496d85be) (w 0x1a4e38d869292df 0x26c050807d0829 0x25c613f860e882b 0x25ce49485250bf6)) (q (w 0x1e9a4bac06b0139 0x5743d3497781da 0x197c21b80e101da 0x5fc0d48219042e) (w 0x17ec4188055065a 0x10642eb84eb0a4e 0x5764b985f31062 0x117c10cc27f0c29))) (q (q (w 0x576494852502ba 0x17c2494c46706a1 0x18e24b9c299052e 0x1be24bcc563054e) (w 0x25d230bc37f0c2e 0xafc4a8497580ee 0x576248815c92a3 0x175c1e689290c19)) (q (w 0xc4c49e865f0cca 0x86623282189253 0x24bc494497b9086 0x24a602a817f12f6) (w 0xf3430688b906a1 0x24f432f86650bae 0xc4c0bf81a9042e 0x149c29285fb00aa))))) (q (q (q (q (w 0x574494876902ba 0x14962fd85250a4e 0x143a293c4d109e9 0x16fa45cc2590b9e) (w 0x11aa494c5c3074e 0x2542497c34d068a 0x24f618182ff0462 0xbfc18282351109)) (q (w 0x237e22b88de92fb 0x18f42f581e904bd 0x15f4328497f83da 0x260e03d81449303) (w 0x8ea4c2c59d03a9 0xc0c17f821503d6 0x26262fa88de930f 0x262e20f84c70891))) (q (q (w 0x231e18f88c70859 0x263618281e904b9 0x263e161886912a1 0x264615b82c503a9) (w 0x147a4c9c4d70cc1 0x65c12f49958a02 0x9724cbc1c70492 0x161c46e4999830a)) (q (w 0x1734290499b8b0a 0x267e29d8612933b 0x15f44d0c1a10a45 0x269625f88809347) (w 0x13f24d3c2330605 0xd6c2d749a98802 0x26ae30d865086b7 0x1f343ed889d0f1d)))) (q (q (q (w 0xc1411b88b0913b 0x252421649ad85fe 0x14824d7c3570832 0x133427d49b18342) (w 0x131c27b49b387fa 0x24460378910936b 0x13f24dbc55b0c71 0x12fc3d349b987b6)) (q (w 0x4324ddc83110f2 0x18524dec10f005e 0xfb41b249bf8a6e 0x83c18149c180c2) (w 0xc1411a88b0841f 0x17ac13049c385fe 0x10b405e89c58c7e 0x236646c8514938f))) (q (q (w 0x99c13081850bd6 0x26764ce84369393 0x9724e5c11f0535 0x502017c02f0062) (w 0x1440d449cd823e 0xcd421b41a9842e 0x23b610888ec939f 0x23b24e8c04b0a61)) (q (w 0xc1413082670492 0x274e2be89aa84cf 0x13f24eac6030a69 0x19dc00349d7874e) (w 0x276603083648cef 0x3fa0f7c1ef04c5 0x18fa4edc00b0012 0x17d430889dd8bbe))))))) (q (q (q (q (q (q (w 0x266614e899893bf 0x190a4f0c5010a41 0x26aa4f1c5590c32 0x8b43b149e5897e) (w 0x22c1ec49e78e4a 0x27ae316865e93d3 0x27b63a1822d10e1 0x27be206853906e1)) (q (w 0x1c924f8c8b10605 0x85431649f387da 0x27de25184f693eb 0x27e616382b903a9) (w 0x194a4fdc57b0a69 0x118446849fd8c36 0x27be1a589ee93ff 0x199433085990c59))) (q (q (w 0x9cc16986609403 0x1b42501c5cb0c32 0x1b46193837f123a 0x247615f82370609) (w 0x99c2f585510c79 0x99e16182ff04c2 0x198e33185df0cc9 0x19963c2849d10e1)) (q (w 0x281640f831f109d 0xd601a81f1032d 0x6a20f8c3d7111d 0x5f401a41a982fe) (w 0x18be2ab862e806b 0x16821aac31306a9 0xc4c1a945a18aa6 0xd46189835086a7)))) (q (q (q (w 0xcaa212c3150849 0xc44194432b8622 0x114622a84508653 0x15da2d1c5530b45) (w 0x5f40cb45778aa2 0x223e2f98960832f 0x23b2126c2970499 0x35c32248ed82fa)) (q (w 0x15b62a4856c8c8b 0xc9a2b5c5490ad5 0xc2c19e43278612 0xd061858340867b) (w 0x163219fc30b067d 0x152c2c7458d8a96 0x162e2a5858a8b1f 0x652281c54d0a05))) (q (q (w 0x9e4473419582ea 0x2586166897e91cf 0xf0a0e8c1d1132d 0x152c4cd43c38976) (w 0x265e2fb89c692ff 0x22324cdc5f71391 0x19d4003488d82ea 0x19b633680068ceb)) (q (w 0x70a003c673000d 0x1abc0e146738d5a 0x70e35981c28d5b 0xdfa357c6e106fd) (w 0x1b9c1bf46b38dc6 0x1b8e374837e8dc3 0x140a1bfc6eb06fd 0x1c1c28146e78e06))))) (q (q (q (q (w 0x1bae38085028dd3 0x140a380c7050a05 0x1c7c31145038dfe 0x1c0e39186228dff) (w 0x19ca311c7210c45 0x1c6c35746738e36 0x140e38d85028d5f 0x1b02353c71d0d4d)) (q (w 0x1c7433646c18e3a 0x1ab638e86ac8cdb 0x1baa359c71d0d65 0x1c6434446eb8e3a) (w 0x1aa638c86a88d13 0x1b9a36dc7190db5 0x1c4c36946e78e32 0x1af638986bc8da7))) (q (q (w 0x70a003c713000d 0x1c4c37041c38e26 0x1a6637d86988dc3 0x1b52351c6fb0d45) (w 0x1bec36e46d58df6 0x19d637d86748dbb 0x1b2a371c6fb0dc5 0x1b3434d46cb8d9a)) (q (w 0x1a2e366868a8d37 0x6a363c6cd0d8d 0xe2400d46cd8ffa 0xc5618a801a8713) (w 0x6a188c3110035 0xc1c00d46fb8ff6 0xc4e189801a860f 0x6a18bc3170035)))) (q (q (q (w 0xe3c00d43838706 0x1c163f9801a871f 0x6a383c7e70035 0x203400d47139012) (w 0x1c6e400801a8e33 0x6a38ec7eb0035 0x1d4c00d471f8fee 0x1c8e3f7801a8e43)) (q (w 0x6a3a9c7cd0035 0x1dd400d47318e62 0x6600c83928037 0xe4a3bac7b10725) (w 0x541c9400f801e 0xe4e3df8774802b 0x932366c7bf0d99 0x1ef437d424d8302))) (q (q (w 0xc1e3d783068df7 0x1ba218bc183062d 0x5ec38046e982f6 0x140e0bd85028e03) (w 0x1b9a375c17b0dd5 0x1ee4382417b82f6 0x1c163d987068dcf 0x1c62383c7c70e25)) (q (w 0x1f0438d47138f92 0x1c6e3da871c8e33 0x1c8238ec7bb0e3d 0x1edc391471f8e9a) (w 0x1c8e3d687528e43 0x6a395c72b0e61 0x17dc4b0401b8ede 0x1d4e0c688b88e63)))))) (q (q (q (q (q (w 0x1dd60c688e904a9 0x246a3d8c06913dd 0x62c3e6c2430482 0x65a3f3c25b04ae) (w 0x7be13181ef0062 0x3c00a80191009 0x1840dc47eb90ca 0x1fbe2f9888f103e)) (q (w 0x523f9c0ed04e5 0x18fa3fbc4c909a6 0x95a3fdc57703ee 0xcd43eb47fd847e) (w 0x12dc37148018f9e 0x1fec31d4809897a 0x20361f685b08ff7 0x198c0f5c1eb13e9))) (q (q (w 0xbac18182ff0cc2 0x952432c60109c6 0xba4181488f831a 0x26dc2e5888e9173) (w 0x258601b825e91d3 0x7544e3c1d10492 0xc1417f87310422 0xd40a2473184ce)) (q (w 0x106c48c403584ba 0xfa41b24919883a 0x27be48182569393 0x190431f81ed11d5) (w 0x6740d1891a91d7 0x27d631286608347 0x1cc616185f70e61 0x98401b81f3032d)))) (q (q (q (w 0x190431f85eb04be 0x9244e38260806f 0x8d411881d483e7 0x15f40d0851e8463) (w 0x129c47f49c78a02 0xf841f3837e940f 0x2a6054811887cf 0x2652504c5e9089d)) (q (w 0x9244e54a0b8342 0x283618082310c52 0x6ca507c6190c7d 0xdfa508c17702ea) (w 0x107c2414a13890a 0x2ea50ac62709b6 0x474125842101fa 0x124c3be40fd81a6))) (q (q (w 0x28661a38534942f 0x9ca50dc4930f15 0x2f42164a1d848e 0x180427189f4943f) (w 0x288e30089f49443 0x174a512c4d90fd5 0xbac5114a278a0a 0x7a40cb4a2989c6)) (q (w 0x1864251865483d3 0x28b628089b09457 0x28be16f84b30cad 0x1942444c3431111) (w 0x172c13849e393c6 0x28ce0cf82749463 0x21b400780150e25 0x1dc03680a2946b))))) (q (q (q (q (w 0x28de111830080db 0xc0251cc5590b51 0x15f428e4a3b85d6 0xb6432a4a3d8a02) (w 0x28fe47c850c85b3 0x50a520c4930ef1 0x156c2864143825a 0x213a522c8071487)) (q (w 0x29143f84a478922 0x26da522c309061e 0x12443c44a498c36 0x70c3644a4b8926) (w 0xc02364c28505c2 0x13842254a4d85a6 0x29463008666949f 0x294e0ff82010ca5))) (q (q (w 0x29560ff82010cad 0x295e35787090ad5 0x29662a481dd0736 0x294a52bc54914ad) (w 0x28c60ff81fd1462 0x1ae611786730d71 0x112252dc02b0a29 0x15aa52ec603068e)) (q (w 0x15342874a5f83ba 0x298e2e7852094c3 0x29960ff81fd04ed 0x6d2533c1ff04e1) (w 0x1482534c17702ea 0x164442d4a6b8082 0x29be280850e94db 0x29aa4b1c2c312c5)))) (q (q (q (w 0x138c3d34a6b807e 0xe6e1cd8a5e94e3 0x9c2538ca7110f1 0x14042864a7385a6) (w 0x296e0c78a5a94eb 0x29de1ce83a10a29 0x29e613285eb0c7d 0x1c3253dc5f70586)) (q (w 0x29f62a48a5f0d6e 0x29fe2a7854b0ca1 0x2a0643388c110d5 0xdfa541c3a10a19) (w 0x29e2542c485091e 0x16443314a798bee 0x2a261a3852a950f 0x18ea545c5910a72))) (q (q (w 0x15a428a4a8d8ab2 0x13c41db8650951f 0x15245304a91895e 0x253e4a7863894c3) (w 0x174a549c6370a29 0xa40da4a958a02 0x6400a86e6952f 0x1f1c4c74a99801e)) (q (w 0x1644299498f8586 0xb4c32a4a9b8c02 0x2a7e251844a953b 0x61428a4aa181c2) (w 0x3841968a9e9547 0x2a961428272953f 0x2a9e2a4854d0a19 0x1442554c6210ca5)))))))) (q (q (q (q (q (q (q (w 0x15c44674aab89fe 0xc4a166c5f7059a 0x8dc1804aad8032 0x1b92557c2eb1402) (w 0x2ace1a08ab18db6 0x1c6a45fc2cf117d 0x20ac00c800f002a 0x2ade2b88640956b)) (q (w 0x164422985ed0a55 0x199a55cc539068e 0x2ae429581a90bce 0xd1c30185911536) (w 0x2ae64428a009537 0x8dc119888513d5 0x2aee18f836093d7 0x6d255ec2330601))) (q (q (w 0x14e454d4abf8342 0x2b0644a84489537 0x1482561c2390601 0x6842808a0b0776) (w 0x14e42c88928958b 0x2b1e2c889eb1253 0x14c4295821b03a9 0x18fc2b885e70c52)) (q (w 0x440484ac98c82 0x14e41a383709597 0xfe420187ea959b 0x1e9c2598878959f) (w 0x19742f3852c95a3 0x14aa569c5370b22 0x16440ae865d0bce 0x1b92569c53715a6)))) (q (q (q (w 0x14ca56ac4af094e 0x28d2484c5931212 0x75251ac86d0032 0x21b256bc2370466) (w 0x97a56cc5570cba 0x2b6256dc18102fa 0x12444344ad98aa6 0x216a56fc63d15bb)) (q (w 0xb344424ae18922 0x2b8e2f58262859b 0x21c2572c4930f09 0xfa42784ae78922) (w 0x2bae160825c95d3 0x2b6a576c2390e79 0x2ab2577c76f0582 0x1c62556c3430692))) (q (q (w 0x2bc64308019002a 0xdba579c3470895 0x24da57ac3a50656 0x86e298852b0436) (w 0xce1b8803306d5 0x21e257bc32b06d5 0x25841304af98922 0x2bee10f85a092c3)) (q (w 0x9da57eca23122a 0xc5257fc44b01c2 0x9ec3084b018842 0x512582c5f51607) (w 0xee42784b0780fa 0x1432584c3dd06ba 0xc52585c31d0ace 0xd743f24b0d8692))))) (q (q (q (q (w 0x13c2587c30b0612 0x136422444b18962 0x2a2e3008a8a9623 0x191c29585250a59) (w 0x111c1a845258bf2 0x4b2223c053079a 0x117c3084b13816a 0xfdc27d4b158bfa)) (q (w 0xd5258cc4d5162f 0x156c2d54355879a 0x1bc06c81109637 0x221415f898c963b) (w 0x99e2fb8266931b 0x27aa58fc4a30865 0xd4a590c5ff0b22 0x3e44644b238096))) (q (q (w 0x1244e848c988b2 0x2c96024853493a3 0x233a4fdc9fb0cad 0x16644fc82fd0b66) (w 0xfbc2d84b2792ca 0x2cae03483149653 0x113c22683cd06a5 0x43a596c5fd0842)) (q (w 0xcc428e4b2f81ee 0x15f432b451d8afe 0x2cce10a823a9663 0x2cd648e888505fd) (w 0x44259bc0ed1105 0xc9a59cc10d008e 0x195259dc6690d9e 0xbac17f4b3d8c42)))) (q (q (q (w 0x14ac0ae852c967f 0xadc118893e9683 0x2d0e2c08650856f 0x160419783c30789) (w 0xade15b89c28787 0xbfc33182151321 0x267a4e1c93f05d6 0xc7c288499f88b6)) (q (w 0x2d1e20684fa968b 0x5e41384b4988aa 0xa544764b4b82ee 0x10b25a6c30505fe) (w 0x1dca5a7c309061a 0x12fc21d4b518926 0x14dc4d887f48877 0xc2c1ae83e90ffe))) (q (q (w 0x13da5a9c30f0612 0xb245a84b5588ca 0x8840b24b518c7e 0x5ac4a04b578cc6) (w 0x201c2408b5096b3 0x15640c6851296a3 0x1fc418783090c82 0x2d3c06487730592)) (q (w 0x201c5a885f70f96 0x12743b945138922 0xf6c2318b0e96a3 0x1fb423e84f909ee) (w 0x1fc2289c7510a26 0xc3c18485590a1a 0xc3c184850c96b7 0x2d7e20984f896bb)))))) (q (q (q (q (q (w 0x22a25aec55b16b9 0x14aa454c30d0616 0x164432e4b61868a 0x20444b4b638bfe) (w 0x2d962668b16912f 0x10ea544c6031511 0x10ee076830d0616 0xc24185805906c1)) (q (w 0x165c269866296cf 0x64007830696d3 0x2db6301844e96d7 0x2dbe187830905a1) (w 0x11a421984a309f1 0xc34302830b0fd2 0x2dce164864096e3 0x124c403877316b6))) (q (q (w 0x2dd63f68b5b8922 0xd741ed8b7108b2 0x2dc6184830b06ae 0x27d416485d50c7d) (w 0x1e44251862505d6 0x10cc403880b0ee6 0x124449084931152 0x118c22e87ed0fd2)) (q (w 0xc341858b710fca 0xc1c037811096e3 0x2ddc5b387e496ef 0x2dde0868111016a) (w 0x26c2146c6030519 0x1fc25bcc30f0616 0x2ddc13c87cb16de 0xc241868a1f16e2)))) (q (q (q (w 0x2d365a6825c96ef 0x1d425bdc4910fd9 0x13943314b7796ee 0xcc57b44e58b2e) (w 0xc3430c85d295ef 0x8444754b7d861e 0x18a4096893f05fe 0x17cc3fc87af0c7e)) (q (w 0x8fc5be4b7f8592 0x2e0613f875096fb 0x2ddc401851316fe 0x2e0e1ff84fa96ff) (w 0x4ac14982990c7d 0x200c2f9851316fe 0xf34227429996ee 0x11940864b7f889a))) (q (q (w 0x10da5c3c27f170b 0x18fa5c4c30d0616 0x9f41304b8b8be6 0x2e3e13d8260971b) (w 0x17cc5c78b7d0f95 0x2c5205bc0b1016e 0x2dc5c54b7d84fe 0x119c1188072816f)) (q (w 0x22c408683030212 0xb24163827f0252 0x4a614987f90f5e 0x14ec5c8c5fb0c19) (w 0x2c400581289727 0xa643a880b7016a 0x2de5bb88030a26 0x201a094cb790fe9))))) (q (q (q (q (w 0x43214cc0b716f6 0x17d45c64b7b84fe 0x1e4445487e8971b 0x22a65aa84d7099e) (w 0x2e5605880b5170d 0x1f2c5cbc23f0ba5 0x35414b8293171a 0xc345ca8307025a)) (q (w 0x49a14bc61b061e 0xc1a093c297172a 0x2e1c13f80b1137a 0x2d54232812702ae) (w 0x144c40388a91016 0xa6405b8b771006 0x17ec29b860c8163 0x14dc52287fe816f))) (q (q (w 0x2c43a841278252 0x1124029844c8163 0xa6607d8750852f 0x1f2a0e8c27d03a1) (w 0xa4c3a881d116de 0x2c40048011025a 0x49e3f881270be6 0x49c2688b530fd9)) (q (w 0x1d42093c53b0fca 0xa6422541d188be 0x744058834f024e 0x11fc23e8296824f) (w 0x17f405881d1024e 0xa6613f8478824f 0x1832093c1270251 0x107c00a45138bb6)))) (q (q (q (w 0xe94227844b078e 0x1442fe845b06e2 0x74430643a58092 0x113a454c5d90bfa) (w 0x14c402881d10a26 0x2de43fa834f1152 0x49e2fe80b1024e 0x1f920e8c051089d)) (q (w 0x2912289c53b16a6 0x17ec5c086110be6 0x17644e88af48feb 0x2429d834b0c1a) (w 0x27dc49d434b8bf6 0x17cc40384910fda 0x1fd43ff85370c1a 0x17ec09387e90616))) (q (q (w 0x22a623287508feb 0x201c24889d18fda 0x144c4b849f78be6 0x27dc2fd84eb08d6) (w 0x119c3a8451393a2 0x49e09387f50a26 0x144e32e8afb0cc1 0x277a3fac5f5171d)) (q (w 0x274613d89718586 0x2e5a093c1270251 0x23ba094c30f061a 0x9e413348ef8bd2) (w 0x2dc458f84f693bf 0x49c401830d0616 0x27de3a88b5b0fda 0xa4c522c9d70c81))))))) (q (q (q (q (q (q (w 0x1344266812d002a 0x116400887f908fa 0x1fa43a8845909ee 0x2d6c3f680b113ee) (w 0xc3450f810a825b 0x2e243f442938612 0xa4a4fbc0e101f6 0xa4e5b389f716e2)) (q (w 0x13f427b84010fed 0x4a24fbc4630ff2 0x1f2c4fb880b0c36 0x1f94231806911ce) (w 0x9e406f41298526 0x2d4206fc10f0216 0x100427a41298252 0x201c09487508527))) (q (q (w 0x200c5ad87ed025a 0x13e2058c0b1024e 0x2dc43a8412789ae 0x4b64dc8b0e8253) (w 0x34412584210175 0x4a410440bb81ea 0x2daa096c129025a 0x24024fbc7f9002a)) (q (w 0x2f45a74901898e 0x2d744ef880695f7 0x1fc409687ff0f5e 0x1fa2096c75115f6) (w 0xf1c21989f7098e 0x13dc27e84a30752 0x27da3a8c30d0616 0x4fa3d7c4c7099a)))) (q (q (q (w 0x4a457d80b10ea2 0xc34064842c8163 0x2c43b941298612 0x2c609687cb0252) (w 0xdb2094c2df04e5 0xd1c299412d80de 0x10ec3c847518c06 0x27dc26484cb1016)) (q (w 0x13dc3d783c70fd2 0x1841af443b89fa 0x1f941ed83090616 0x10ec204872f0802) (w 0x2c440188a909fa 0x17f422d86108163 0x10ee210828c8617 0x17f410d83a50a61))) (q (q (w 0x4321d2c53b068e 0xf1c1b6472f81ae 0x3ec22580690ee7 0x1ebe06b81408f23) (w 0x2dd23f2c9370a59 0x107c22640b18162 0x200e034810e8fe3 0x1432405c3db09f1)) (q (w 0xe1427448a9951a 0x2a36267865c93ef 0x2c0257dc89f04e9 0x180c225844d069e) (w 0x2c3e03e813e9603 0x17ec23385f30c25 0x2c7e20c84368c27 0x14b4297860306a1))))) (q (q (q (q (w 0x2d46239837e969f 0x17fc2994b538742 0xb7446e4b5b8b22 0xfec4f44b5d85ae) (w 0xc2e2fa830a93d3 0x2d9e06180cb0ced 0x3c00a80190e3d 0x107c4804b6b8ec2)) (q (w 0xfdc20080149203 0xa4614881d496df 0x2dc631f863b03ee 0x2bc6430800f15e1) (w 0x2c423e6c7cd04ad 0x13c2588c601083e 0x3bc5194b7582d6 0x1682519c6b50cea))) (q (q (w 0x10da110c22107ae 0xf5e07782750086 0x273a2d0c3b3067d 0xcb421c4b778832) (w 0x2de623089048873 0x86a5c0c4651209 0x17fc4b24b898c06 0x1d2a5cac591171f)) (q (w 0xb0c17e4b9984f2 0xb4c5cc8a110446 0x9f458a42fd9696 0x17a42294b158bea) (w 0x11325cdc6671733 0x10642e94b9d8bd2 0x2e8615f8884973f 0x4225d1c5ff0cc1)))) (q (q (q (w 0x9d453480e100b2 0x5de13c817902ee 0x5dc06b849d0ed9 0x5de3a582fd0f8a) (w 0x24744a88885134d 0xf3c1a842fd966a 0x1db61118a108e97 0x9523e2c5910a49)) (q (w 0x118430649a78c6a 0x29a623182089423 0x15da47cc29d11f1 0x2cd60a283af03f2) (w 0x1db41804ba58c82 0x95414e8b4b05a6 0x5e40bb87ab02ea 0x5de2cc89f882eb))) (q (q (w 0x14920bcc3c709f9 0x14dc2c8860f0bb2 0x149629b87c4878f 0x10ea3b6c4cf09ed) (w 0x1174146443b81ea 0x1f1620984fa8f57 0xc125a5c2c911e1 0x18bc2f84ba7853a)) (q (w 0x9364b9824d0242 0x5ea317c30f0e01 0xc3c374417b861e 0x140e18785028dd3) (w 0xe6a187c30f0dd5 0x17fc1e3439b8b4e 0x10ee22e843a878f 0x2b4a375c4630f61)))))) (q (q (q (q (q (w 0x17ec5a047018bfe 0x267e2fd899e8f63 0x2d92569c5f90cc1 0xb043d74b4188aa) (w 0x184e29d86128f5f 0x29625a9c54916a5 0x445964a598b4e 0x27762ea89dc965b)) (q (w 0x2bf2563c5ff158d 0x17dc01b4afd8c02 0xf0e25d83c29753 0x14be29785e10a65) (w 0xf0a299c387158d 0xb2450643c387be 0x28360c688d68bc3 0xf7402e8b671425))) (q (q (w 0x5d41ae836107c6 0x284e28082d087c7 0x24ca48bc9170ea9 0x246a47cc77511f2) (w 0x7fc14280a514d6 0x9d40d9825904aa 0x5d40d0823f124a 0x6cc0ed82549237)) (q (w 0x246e0d0823f1236 0x8fc48d801f04b1 0x282c2a5891b8162 0x2b1e28081a1036a) (w 0x19dc5d5c6e90ba5 0xcdc19a80e704d6 0x2c4219843510fe 0x64c12c4bad82ea)))) (q (q (q (w 0x2cee0ba8b3a8327 0x19025d7c1a104e9 0x2d9c5424bb18756 0x11b25d9c175085a) (w 0x2ed627b84f9081a 0x2ede142828704e1 0x7fc4a6c94d0a3d 0x18945d14bb98402)) (q (w 0x2a664248a989747 0x13125ddc2c91749 0x14325dec6b30df2 0xc762e6831d0aba) (w 0x2efe300841f08a5 0xdfa5e0c57d0b55 0x5d433b8bc38912 0x39c1238274978b))) (q (q (w 0x19a434380cc978f 0xed41b14bc982ea 0x6525e5c32f1276 0x8a41fa4bcd83b2) (w 0x34408643f58456 0x247c4db4bcf81ea 0x1ca40b6876a923f 0x5a40b5872682db)) (q (w 0x154c4c2416d82da 0x1cca394c5ff0a6a 0xfa41f788190462 0x3c00c872a8e67) (w 0x13da4c2c73d002a 0x3bc5e4417982f2 0x133c2294bd181ce 0x101c27c4bd38c02))))) (q (q (q (q (w 0x2d0e2e48b4297ab 0x2ad24c9c2eb1325 0x231427b89a90992 0x24ca5ebc80f1046) (w 0x2f662ad87530856 0x50410e81f50521 0x4fe0b0815f027e 0x9cc138803f01e1)) (q (w 0x11c025844a82bf 0xe7c2af88dc808f 0xa460ba85110a1e 0xe7e30183471315) (w 0x2f6e16f80ed04ed 0xcfa44cc8990ca5 0x12ec46e4bdd8dbe 0x3a5efc175096a))) (q (q (w 0x13c25f0c40907fe 0x5d44bf4be38732 0x1f9e0ba87e692ff 0x19a20d1c1750345) (w 0x5d4003466982ea 0x19b60ba866c800f 0x19da48cc1751231 0x5d4337467782ea)) (q (w 0x19d60ba86748cdf 0x1ada35ac1750d69 0x5d435846b782ea 0x19ce0ba86728d63) (w 0x70a356c1750d59 0x5d446e41c382ea 0x1ae60ba86b891bb 0x1b2253ec17514f9)))) (q (q (q (w 0x5d45ae46c982ea 0x1f360ba87cc96bb 0x28ca5b3c17516cd 0xf7446e417582ea) (w 0x33c06a88049467 0x2f9e33a86b497cb 0xcdc2c5866f0e21 0x2fa643d89210776)) (q (w 0x19ea5f5cb6706fd 0x12ec32b467b8cd2 0x2fbe22b847897db 0x21725f8c3e90b5d) (w 0x1c825f9c5f90bf6 0x20ec00c800f002a 0x2fde33b837e97eb 0x147a5fcc9910609))) (q (q (w 0x2fee0d082750b9e 0x2ff60d282dd1249 0x25925ffc18d04b1 0x27cc3aa417782ee) (w 0x116427e49f38ec6 0x7e40fb81449803 0x300e13c8b1c83f3 0x23744fe82071249)) (q (w 0xa8424c848916ba 0xed42d44c05854e 0x10ca603c5810ca2 0x302e25d8c09865e) (w 0xcd419b8b670dd1 0x303e0528bc8981b 0x304625484a50dc9 0x2fda100c2010b15))))))))) (q (q (q (q (q (q (q (q (w 0x17bc14d4c138636 0x12743c1429b8bce 0x12445fa4c1581ae 0x24dc29a835108ae) (w 0x154c0e481970012 0xe442fd8555039e 0x20aa60bc38d070e 0x117c5b54c1991f6)) (q (w 0x306e1c8838d070e 0x2f460d831f1831 0x2a6440c8c1704ba 0x18f4308853b10d2) (w 0xe1c2ab85f5125a 0xbdc2a88391071a 0x212260bc5fb05ea 0x11945b54c19863e))) (q (q (w 0x306e1c8838d070e 0x155c3d8860715bd 0x181e2aa85510aa6 0xbd43038c1b1075) (w 0x156c18f89328c0f 0x21a443088190f63 0x11e454c85370a76 0x305c3ed86070c2a)) (q (w 0xe441c683870bf6 0x1544320460785ee 0x8e45ec886095bf 0x88c0dc80610e7a) (w 0x2b7c4348c17831a 0x24dc29a4c1b85ea 0x103c206823a983b 0x20640e781c909fa)))) (q (q (q (w 0x10342de4c1b9836 0x21222dec5510aa6 0x6642964c1b9836 0x30863208868983f) (w 0x306c5fa85510922 0xbd41c8838d070e 0x21b4255887e9837 0xb4c45187a105d6)) (q (w 0x1cf411c88609847 0x30960c688488e7b 0x30a60cc8c278366 0x30ae2aa85530a5a) (w 0x1d8461184631075 0x30ac2ea863d10d2 0x154c2ab8a891056 0x3082611c5550aa2))) (q (q (w 0x14e454c886117b2 0xe441c683871846 0x306c17a82230aa2 0x2b7e17a8ade9837) (w 0x306c40c8c171091 0x6e256fcadf10d2 0x1542954c17831a 0x306e2aa85530a5a)) (q (w 0x14c610c10f16d5 0xe441c683870096 0x1240d48c209847 0xe1c2a98c230a6a) (w 0x30862aa8391071a 0x127428582ad0c71 0x2a64434842d0312 0x19bc2fb80bd0d86))))) (q (q (q (q (w 0x614010825f04ba 0x172c2e88245048e 0x66413881b3036e 0xe441c683870446) (w 0x21a2611c7db0ff2 0x35c2fb8783093a 0x11b421281090be2 0xd9c1a7804b00a6)) (q (w 0x306c6108c230a6a 0x154c2ab80110072 0x1f6c16985550722 0x20ec405835c9843) (w 0x2a64434831f0922 0x10fc21e85f10bee 0x155c1b3881906a2 0x15541c8838d070e))) (q (q (w 0x26e41ae443d865a 0x17dc43484911076 0xe1c1c88a99063e 0x202e1968819071a) (w 0x2c7c070810f0ec1 0x202c1b483471056 0x2cc366480b865a 0x155c4b082610be2)) (q (w 0x202c60e40b38aaa 0x1f942aa81cf0aa6 0xbdc2aa81cf0aa6 0x14d22f8cadf0fb6) (w 0x15542a9852d087a 0x2cc0e785f1126e 0x1f6c17b82f51842 0xcfa059c60715be)))) (q (q (q (w 0x1d8221ec6e50db6 0x98443485f1982a 0x155c05985d50c7a 0x1f6c17a82f70aa2) (w 0x7240cb40b395be 0x97460a8b6a8c0f 0xe441c683870c0e 0x2b7c3ed82f70012)) (q (w 0xbd42ee863d10d2 0x181e05985510aae 0x42408884451839 0x15540e7855301b2) (w 0xe341c38b6b005e 0x1b3417a85e50722 0x1f6c059824b0c0e 0xd42222c2f715be))) (q (q (w 0x24dc296853506ce 0x11143b080d90222 0x92c30386cd005e 0x2b7c3ed80b30bca) (w 0x15541c681cf0aa6 0x2b62059c2f505ee 0x2fd444184a30956 0xe1c5bb881908c6)) (q (w 0x2582222c391071a 0x1114303c5d50bca 0x110c32e82f0888b 0x181c2228ab501f2) (w 0x364084811101c2 0x73c2a98557005e 0xe441c6838703a6 0x11162fb863c8887)))))) (q (q (q (q (q (w 0x9723f2c5510aae 0x110c0e48c15032e 0x21a417b80b310aa 0x6da17ac2f50fca) (w 0x2bc08844438342 0x68449240af821e 0x43c07082729017 0x2154169880a92c3)) (q (w 0x2dac17a87db0166 0x2ce1c3838d0722 0x2c6a17ac61b1125 0x158c46e48938afa) (w 0x2b7e2fc865e95b3 0x97c1318c15131d 0x6140c687db04f2 0x2c7e0e782230366))) (q (q (w 0x17542f281a10ec2 0x155c2a980b30cbe 0x3d40864b779092 0x308e16f82769843) (w 0x3e43d08c2b8342 0x1642214c2d81c2 0x21b46168223021e 0x1845764c2d96ee)) (q (w 0x20644e3844310c2 0x21241118c2d08ba 0x2ad45b58b7710da 0x2bb61c3838d0722) (w 0x1f6c616c1a1124d 0x88c576876104f2 0x88c6164aed9092 0x30c619a8a2c985f)))) (q (q (q (w 0x1ac43108245173d 0x14842c3833b0cde 0x63c0c48bc7132a 0x1fe42a381a10366) (w 0x21b442482230a02 0x1f92576caed16ee 0x1f960e78869131e 0x197a5bbc29d136d)) (q (w 0x73c49b4b9f8bfe 0x13402881649867 0xc7c54c404d9866 0x2f7633b8bdc9867) (w 0x1efc39983eb0e79 0x2daa399c81903a6 0x1cf61c3838d0722 0x18ea60dcc1b126d))) (q (q (w 0x30d62a885570be6 0xa7461a8a4910d1 0x21b439e827f05fe 0x155c2a980b315be) (w 0x30de2328478986b 0x206454c8061182d 0xe441c683870a72 0x30ee61281b89873)) (q (w 0x8e44c2822300c2 0x30f61c3838d0722 0x16f431e8add17e9 0x155c0d68255053a) (w 0xe1c1c683910aa2 0x2c7c11f8c3d1032 0x14b444885d51532 0xe442aa873d1876))))) (q (q (q (q (w 0x21542a98387071a 0x88c614822315da 0x18f45ec88688b7b 0x8fc0c68255053a) (w 0x30a429685d51532 0x155c11185bd10c2 0xe441c683870aa6 0x2bb442a85550aa2)) (q (w 0x19f4061866c8b7b 0x30e44c2489180c6 0xe341c382230472 0x2b7657688550722) (w 0xa7458fcc2504a9 0x2b741ab8544984b 0x235c00f88910b7a 0x67c04987f9035a))) (q (q (w 0x73c0e4823b184e 0x30ec11185bd15ba 0x30d454c40938446 0x24c1c8838d070e) (w 0x24e2de8add10c2 0x155c4568b9f10d9 0x306c29645bd8aa6 0x73c2a985ff1123)) (q (w 0x73c4484add8aaa 0x2bb442a85530aaa 0x34406c86cc9123 0x14c02781649837) (w 0x344079810c80a7 0x118c60186cd184f 0x9e41c6805306a2 0x136059804c9853)))) (q (q (q (w 0xcb4614896717e9 0x1e84217804d0a5e 0xe1c1c683910b7a 0x1f6c56e886d0aa6) (w 0x2bb442a873d0126 0x309c189404d8166 0x139c0264387963a 0x180c415838708c6)) (q (w 0x154c2968b4f0bfe 0x15541c8838d0f7e 0x1cf413c8aed10aa 0x1342948890809b) (w 0x4aa026caed10aa 0x26408480d701a2 0x73c0b08165011e 0x2cc1c8838d03a6))) (q (q (w 0xc4a04cc73d04f2 0x26421f89bd179e 0x1cf413c87bf01f2 0xd441b383868133) (w 0x1efc13c804d0132 0x1f6a026c73d071a 0x862026c04d0126 0x16f441540998a76)) (q (w 0x1e8457688550166 0x111c27b404d809a 0x11645e78313137a 0x215402683470f7e) (w 0x24c3ed827915da 0x30641ae43678e7a 0xcb41b3883b0e66 0x215402683471032))))))) (q (q (q (q (q (q (w 0x14c3d0404d95da 0x2cc49d88ab0946 0x1341a7882b065a 0x24da026caed10aa) (w 0x12744c7405380a2 0x127432188688167 0x179432287830166 0x15440e785570baa)) (q (w 0x155c222886886cf 0x35c3c1849d0aa2 0x2cc39e80930fb6 0x1f6c0e780d70f06) (w 0x124084873d0126 0xd9c29a893700a2 0x154c04987db04f2 0x215439e8555039e))) (q (q (w 0xc4a024c04d15da 0x13608580d5019e 0x9da049c95f04e1 0x143a059c9e10862) (w 0x2a321c3c1df03ca 0xe462a985570c02 0x1b7a1b8c07106e1 0xdc221fc33d0cee)) (q (w 0xc7c509437188ba 0x111e33d8062888b 0xcee19d80ef1339 0x97a273ca6304e1) (w 0x742294c5d50bca 0x634537405580aa 0x18e22dec55b03a3 0xc7c216467b8c36)))) (q (q (q (w 0x1cf62ad85148e67 0x237224bc4970f05 0x2c02448c55f0aba 0xd4a455c0f9137a) (w 0xb0424b404f809e 0x24ee1208254892f 0x259e25785850ca1 0x6d2339c6730e11)) (q (w 0xc94288499d8a36 0x11542934a63831e 0x26540d58a6e951b 0x2bb62be8bc115bb) (w 0x2d3e358819f0cdd 0x2f0630e82a10c71 0x1902613c5830d61 0x290a614c257053a))) (q (q (w 0x16a2521c501063e 0x16c261ac5af03ba 0x843374c398732 0x2f1c0d981b701de) (w 0x162c100820704ee 0x151c37286b30e1e 0xb4c1814c3b8ff2 0x30f63b082790092)) (q (w 0x118c1a883670a69 0x154c60d8937021a 0x9e42aa838d039e 0x12c59243518ec2) (w 0x154c60a83670212 0xd443b082790aaa 0xc8433b4351885e 0x273c1b080ef01ce))))) (q (q (q (q (w 0xdfc1a88855066a 0x16440c84190932 0x151c086810908c6 0x17c43b082790ff2) (w 0xa444cc89b686a3 0x23721b3c7f90a8e 0x206431c8b0b0ad2 0x1704182840d053a)) (q (w 0x81c424836710c2 0x9cc13b85cf048a 0x12d42f8835101c2 0x30f443f8653077e) (w 0x1fe42a885470aa6 0x1d8413c861b0092 0x22043d043518fca 0x1b321b3c4a309a2))) (q (q (w 0x1d8408789bd008e 0x3e41788302871b 0x11645e78367071a 0x1f9413c83511056) (w 0x1d8402481d3039e 0x154461441cf8c8e 0x2dcc3c180c9047e 0xbc60e787db0aa2)) (q (w 0x1f6c1a8c23f163d 0x30122f8c1cf071b 0x118c40c84191816 0x1f6c3b087f90a8e) (w 0x28c40dc46cd839e 0x42c33a80590d6a 0x2f412980c30196 0x26663b087f90a8e)))) (q (q (q (w 0x223425d80e71105 0x235c47d802d180a 0xa8415387f90a8e 0x23ee11f841907ae) (w 0x1ad4139820304e9 0x32c4cc867501c2 0x10641eb88fb0186 0xa9c11f87f90a8e)) (q (w 0x21a42f886cd0542 0x73e0e787db05e2 0x1d842f8c45909ed 0x21a40e7882b06ce) (w 0x1f920e7c83b05e2 0xc141608783093a 0xbc63b0804904f2 0xb4c17588a30f41))) (q (q (w 0x684076827486cf 0x2e7c26b88550f42 0x154c2ab83670cc6 0x20ec17887db047e) (w 0x20aa1b3c1cf10da 0x73c43683670722 0x76412a41cf9076 0xe4618f877486cf)) (q (w 0x2604366c5c70a3d 0x24d41a8483b8afa 0xbc43ed804905a6 0x21240c6829086a3) (w 0x1fe42a3853910c2 0x1ff409b878290c3 0x2ba4321829d0592 0x73c25585510aae)))))) (q (q (q (q (q (w 0x62c53b88488aa3 0x20642a88c3b17d2 0x14bc29a85d510c2 0x2154073832d0776) (w 0x66c49085c70c42 0x202c13988690332 0x221c32b8a070caa 0x8fc1a8887f124a)) (q (w 0x12ac3fc85550aa6 0xbc43ed81cf10da 0x9bc21c87288a5f 0x74c3df81c90332) (w 0x125c17d41c98aaa 0x1d8413c804905d6 0x73c3ed852f0fca 0x6840e4885483a7))) (q (q (w 0x3b457d889f04e6 0x1e820e4c1cf095a 0x74e29781c903a6 0x28ea21cc0ef0cdd) (w 0x1e8411f8049184a 0x72629781d30392 0x147a0e9c5d50c79 0x95224bc2030416)) (q (w 0x1a42297c9250356 0xd822a8c15f000e 0x180c29a832d1832 0x154c0cc81a110aa) (w 0x155e0e4882b0aaa 0x28621c6c2f10719 0x6640d088550c06 0x2492394c5550aa6)))) (q (q (q (w 0x20ac0248729149a 0x1f6c1c6829d0392 0x7942d8404985e2 0x10ac1f1438d8456) (w 0x180c29a88d7065a 0x6642ab8855035a 0x20641a889251016 0x15542a385530092)) (q (w 0x73c0e4882b0ff2 0x6d2024c2f10fb6 0x7260c685011236 0x16ba0e7c0cb0cdd) (w 0x10c0db42f18776 0x16ba1a8c33f007a 0x303a1f1c3bf076a 0x106444184330082))) (q (q (w 0x63c0dc45478162 0x16841784553803e 0x10433b86df06a2 0xbc620c88830866) (w 0x1556058888301ce 0x2a0a2abcb530a19 0x11d42e947298646 0x1e0e1dd89aa8ec3)) (q (w 0x1e8637086f50941 0x194a3dfc3790941 0xdfc10087290b8e 0x1ca435947db8e2e) (w 0x162c147870f0b9e 0x1adc08c8aa90c42 0x1f6e5de87db0d36 0x2fda3f2c5690c71))))) (q (q (q (q (w 0x6845058bc70a96 0x103c5b781f08ff3 0x58427c86630242 0x206602484d70846) (w 0x6d2415c3b90d5d 0xb0c5d440438086 0x21561758ba29093 0x12d45ae83870fc9)) (q (w 0x2186054828e8fcb 0x174a434c5a910bd 0x2f340da46238c46 0x6da436c1a10886) (w 0x2cca44fc1b5179a 0x198c2f081ed0b66 0xbac2fb88cf0602 0x1ee43cd8851109e))) (q (q (w 0x178602489630efa 0x2cea170c20b05c1 0x1b121acc02306b2 0x1c8a0e1c2b10386) (w 0xb1450046c58032 0x12641bf48fb955e 0xcfa48dc4b50976 0x19dc36d80ab152a)) (q (w 0x186c1dd837f0dca 0x1d9a4ccc0411356 0x1d3c3b48747117e 0x1b1600786c4917f) (w 0x286629c840d06d5 0x1ad2541c40115e1 0x6242c38a95848a 0x14045378a0b0ba6)))) (q (q (q (w 0x2dac2b787629553 0x16841d883bb0b52 0x19d436c8aa917ba 0x189c2ac80e70cda) (w 0x238c3b486410c32 0x1d3c3b388c10586 0x1c1a554c0410162 0x43c0688aaf80d2)) (q (w 0x28142318c03021a 0x2102574c2791092 0x38413c8ae91092 0x15f42aa4afb9106) (w 0x155618f83250b5e 0x1f8c3fb84c90d89 0x103c396822d0aaa 0x1f7427e817907b6))) (q (q (w 0x118c53484f71352 0x2aa457d87d31292 0xc9420c84331106 0x20622aac049063e) (w 0x2cdc3a486c585d6 0x1d543ac87470ed2 0x35c16080348fef 0x1daa554c2791033)) (q (w 0x235459b84f709ae 0x1dea57dcaa90f16 0x206613c8afb1032 0x13dc26b80ed0f1d) (w 0x1f4c4a487e308c6 0x12244cc87f71032 0x3840588555093a 0xc941ce84331106)))))))) (q (q (q (q (q (q (q (w 0x155620c842d063e 0x174c05587f917b9 0x153c1bd837d0a9a 0x2c4192831f0aaa) (w 0x10cc020842d073a 0x1b421bdc8830832 0x227a1bec61b175a 0x1aac23a85d304da)) (q (w 0x1b7431745558dd2 0xde423a833f0ba6 0x2cec01681b49333 0x2bee1ac83350342) (w 0x2c2e190832f17ed 0xfca58fc4631215 0xeec5f643f3845a 0x9bc1368999087a))) (q (q (w 0xd6459d802d036a 0xe7402080e715f6 0x19dc33a85549333 0xd6420c83211616) (w 0xe7402080e715f6 0x106421989990aab 0xb0c18249999106 0x21e447287a6964b)) (q (w 0x230a599c279164a 0x1f3c3f1878f08c6 0x88c59987d316a7 0xd6459d802d0372) (w 0x266459b80e70aaa 0x10cc020839d0162 0xcfa4ccc8830832 0x1b6c190802d133a)))) (q (q (q (w 0x26ac1dd86e506fa 0x220c20c84330082 0x2334397878a86fb 0xc145d083028e5f) (w 0x1cbe02482790e5e 0x1dc43c786c50f9d 0x1b1640c87d30fc6 0x2c41be8b370aaa)) (q (w 0x1064219839d01c2 0xdf64cc84891106 0x12741be80e706b1 0xe74058875b1332) (w 0x10642198041085a 0x23b21bec37b1106 0x233612f82ff0c52 0xdee1bd884706f9))) (q (q (w 0x2fb21bec2890ba5 0xb41dd81b504de 0x2bec1ac8b3b087a 0x6ca4ccc04101ce) (w 0x9bc35881890452 0x2fb40b782d705ba 0x1a841d983bb09e2 0x39c33b866f150a)) (q (w 0x10cc02080b1166e 0x267624988830832 0x1d3c3b388c10ed1 0x2e8e55487889743) (w 0x2aa43c488c10f15 0x16cc2d487dc975b 0x259418083b30776 0x1e3c33b82eb150a))))) (q (q (q (q (w 0x15642ea8b3701ce 0x18945b982c90c7e 0x2eb43f087e30ee2 0x2c4192899d1742) (w 0x220c20c84330082 0x26622d9c4930922 0x2eb24ccc4330162 0x2e843ea84930922)) (q (w 0x2c42d985551332 0xe7420c84331106 0x6d22aac491090a 0x9b40c28a6106b2) (w 0xb3c11e80ab04ca 0x1e042e985f701ae 0x15343af87d910ce 0x124424985550a9e))) (q (q (w 0x10cc1ce804106f6 0x2c420c8883085a 0xdee5d68ba086b3 0x2a8a2aacaa90ef9) (w 0x16ce3208a790ab2 0x31c245849b17ed 0x267600f8a969333 0x29e600f80290371)) (q (w 0x153e2a7854d0ba5 0x1d6a54bc53916b5 0x265a2d9c2c30b66 0x16ce16185b304f2) (w 0x9bc43f49978832 0x2e8a551c1b50ece 0x265c551826f10fe 0x151c00f8029036a)))) (q (q (q (w 0x220c1ac842b017a 0xeec2d44997849e 0x2f42d94aa38766 0x207a2d9c4190856) (w 0x2664086832f08c6 0x21043b3886704f2 0x1044cb849d0b66 0x220c07080a50866)) (q (w 0xd6405e80b10832 0x89435845b3849e 0x265e13c8b24844b 0xdfa16cc62105b1) (w 0x195c32a83bb0c3e 0x2c2c16b88fe964b 0x6340c38b3b111a 0x10411f80e711ae))) (q (q (w 0x10b41ce88830866 0x7941584b5b8832 0x174a5d6c5150eea 0xc6c5858c0d0c3e) (w 0x2f360618419063e 0xbc25f4c42b06b1 0x242c3ee872d045a 0xce43e7846314d2)) (q (w 0x2c46078999065e 0x1064219804101c2 0x29405e87d90e9e 0x4c39142f19106) (w 0x7e40a088b1023a 0x88c5b982c90602 0x740638a790ee2 0x2f459b878f05e2)))))) (q (q (q (q (q (w 0x1242d983590fa6 0x242e0c58b5a85e3 0x153c4854b5b91ae 0x2c420c823f11ae) (w 0x2fb604b84469217 0x76c0f18c058372 0x188432c41e38162 0x78c158865985ae)) (q (w 0x16845ee83bb077a 0x302e058866f0d86 0x302c47cc31f11f1 0x18c40c68ac704aa) (w 0x78c12a4c15847e 0xb5c3588083030e 0xe5c5ee880b05ba 0x1b5c5e6832706ea))) (q (q (w 0x32c337868516ce 0x8fc2a780b10186 0xb5c59e4bcd8832 0x8fc0c3888c967b) (w 0x1ce44588ac29833 0xe543dc879b0aee 0x23fc60584a100c2 0x6e40d9826f0342)) (q (w 0xac432081d703b6 0x2cf460c8255053a 0x8fc0b8854f182a 0x1bdc35086c3166e) (w 0x30c5b3866f0dbe 0x2c448580c90196 0x220c20c84330082 0xbc602482f10c62)))) (q (q (q (w 0xeec137899d1789 0x29443f89ab0932 0x2c41ac87d90fc2 0x106421980410b66) (w 0x219a2d9c2f11106 0x1ac2485c54b1356 0x2f1643f82a705ba 0x1dc383808500ad)) (q (w 0x1d0c0a08145023a 0x6640d08c0b00c2 0x76c0dc81b300b2 0x1e9c3c481710562) (w 0x306412a829d178a 0x1b7c35086c3167a 0x3240658b670cde 0x8fc0738b5b017a))) (q (q (w 0xbc42d9890b166e 0x384219832d0082 0xbc605884191106 0x1040588493181d) (w 0x16ce44184190866 0x1b8c11587150401 0x2c941dd86210d6e 0x68424786570caa)) (q (w 0x6d42428a5504de 0x16cc00f802914f2 0x10cc44180b106b2 0x16ce1788a7f0832) (w 0x242e43e887b0da1 0x295631082850ca9 0xac459bc1db0365 0x123c5924c0b84de))))) (q (q (q (q (w 0x306412a8bc51816 0x2d9c33786c3167a 0x8fc0738b5b0196 0x29fc05885b30926) (w 0x220c20c84330082 0x5404742f185e2 0x5941fe8413080e 0xc9a047c04909f2)) (q (w 0x1bd435786d3065e 0x16ce1ce84a10de6 0xcd4369c6e30c5d 0xce428146f5865e) (w 0x1bd419386d10d9e 0xe742d986350ba6 0x18c1f880968a07 0x188a031c1b70b56))) (q (q (w 0x188e19786f50dc6 0x212a367c62f0ba5 0x20d43ad881314d2 0x8ac11386b0964b) (w 0x2f161d0856c96b7 0x302e24c84890dc9 0x6d2112c2290449 0x1ac411281fd088e)) (q (w 0x24ea112c0b10cde 0xdd43df493b8542 0x303e2e3828e8f7f 0xfc460ac095045d) (w 0xfc41f985a887e3 0xfce5f681b687e3 0x2c40d182250365 0x2f7431b87be8347)))) (q (q (q (w 0x10ac4998a130eea 0x2d9c37b80cb0192 0xfce05883f297db 0x306e04a85a9045d) (w 0x1d82612ca690fb9 0x6341ce8b0b0c5e 0x8fc2a788d7085a 0xd923b0c3350832)) (q (w 0x30ee4928c29835a 0x2cea61ec19b0d61 0x1c0a61fc42d073a 0x207a620c4750512) (w 0xc0423188d50592 0x25643d348d58216 0xc0c08384f709ae 0x235a46ac8d50602))) (q (q (w 0x30fa4acc0cb0316 0x19d420c8a0d0ec2 0xa2c61d4c4392b2 0x11d425087030732) (w 0x11d606486f70856 0x8fc23a8c4104a9 0x153c60685d31816 0x11d61978419047e)) (q (w 0xd921adc35b0371 0x163c1ad81af0736 0x2eb42b581c1176e 0x24cc6058a7703ca) (w 0x11d40c6831f0722 0x8fc2a7832f066a 0x19dc38b870d0832 0x3244ac866f0d86))))))) (q (q (q (q (q (q (w 0xd6e07380ef1886 0xe4633b86f70f7d 0xfca031c07500c5 0x18c1cdc3a30732) (w 0x19dc37882050416 0x19b433e866f0d02 0x146403147178162 0x20c145839b0ba6)) (q (w 0x1bc42a7871702ea 0x19bc34286810cee 0x2f740d0866d0cfa 0x1d41f840638162) (w 0xe8c1cc8c1a8737 0xa2c2e985190736 0x2ee40d881750106 0x1bc42a78bc500c6))) (q (q (w 0x1a1434086770e1a 0x5c45ee81a10d76 0x61c058866f0d42 0xe445ee880b047e) (w 0x18e05884190192 0x9540ed8bb70449 0x2f740d080630366 0x8fc2a780b10722)) (q (w 0x3012031c0c90832 0x6bc60a41b18162 0x2fb4031439b8362 0x30f41f940638162) (w 0xef42e980750c3a 0x2f742d0862f06ea 0x19dc36f86750a9e 0xfc6058866f0d02)))) (q (q (q (w 0x1ac228cc66f1815 0x6ac30e892503fe 0xce431783f10ba6 0x8fc2a781870a32) (w 0x2c433a866f0832 0x68c1f841ab8192 0x95415082a7044a 0x8fc2a781710356)) (q (w 0x2c433786a10832 0xd6c0318bed0192 0x39c05889591886 0x2662031c0ef01da) (w 0x68e0d9826d0a9e 0x6ae3af8b330fb1 0xd6e18f8aa71331 0x1ac21f8c5ff1325))) (q (q (w 0x914135826d041a 0x1d9c58f87428a33 0x264a2d0c0e1103e 0x18ec3f1878f0baa) (w 0x21022d0c5a111c6 0x19f642187d31182 0x141c2e986190b42 0x2c420c84470372)) (q (w 0x141e2ac80bd1106 0x25e09c8137012d 0x1686138828b0ba5 0x1d643e989971081) (w 0x6540df89988d0b 0x2c433a86ab0346 0x88c0d589988347 0x151c076832f0346))))) (q (q (q (q (w 0x1064219806306b2 0x3bc05880e705e2 0x2a043ec41a39106 0x174c0de8702837f) (w 0x6c4317826d032a 0xecc1de833907e6 0x122c09b81bf1332 0x151c20c84330272)) (q (w 0x39c33a86ab0cee 0x65644180ef0162 0x1f5c3f0862507e1 0x2ccc19c87e30f1e) (w 0x6ac34289991742 0x2c40d181950446 0x151c07780ed01ce 0x1064219806306b2))) (q (q (w 0x151c24e82f11106 0x1064219806306b2 0xd6a0cac88305e2 0x18c5f441a3865e) (w 0xbc444184190866 0x1ac4607850c8357 0x9bc13681890a0e 0x25c1f981b10336)) (q (w 0x4dc4cc83b3077a 0x2a9c09d81390262 0x68c33780ed0356 0x18c1ac8547032a) (w 0x3bc20c843305e2 0x25e058888301ce 0x2d4a098c46309ed 0x88c3428ba11666)))) (q (q (q (w 0x6540d180ed012e 0xbc403183590a8e 0x39c07784190866 0x151c24e80b11106) (w 0x1064219806306b2 0x1e3a04bc2f11106 0x1a1459987e3024e 0x88c06380ed117e)) (q (w 0x18c1ac809714f2 0x106417888830866 0x18741fa86b6824f 0xdfc35985d30dde) (w 0x49c605848902f6 0xcbc1b283db0732 0x66c0158a790162 0x6d4136854f0342))) (q (q (w 0xd6404b8029003e 0x220c178843300c6 0x1b143fb41278832 0x31c07680e1024e) (w 0x10cc0318359012e 0x49e20c82f11106 0x1b1c09bc2b3051d 0x29f452c870d08ee)) (q (w 0x4e62d381dd0ad6 0x18dc46e869b10c1 0xd9409c84891786 0x235209cc1dd065e) (w 0x2ccc3f1878f05d6 0x220c07088bf0d0a 0x1f3a09dc223017a 0x1fdc40c87d3184a)))))) (q (q (q (q (q (w 0x171c09c813b0ab6 0x49c5318a5b14ee 0x66c137826d0a9e 0xa453c80c7036a) (w 0xd6404b801f0056 0x384076843300c6 0xbc405884191106 0x39c2a78b0a80c7)) (q (w 0x1040588419047e 0x220c21984850636 0x211c54240978832 0x2c404b842d16ce) (w 0x10cc19788830082 0xdf412b40978832 0x1bd458582430c46 0x242c31740c78832))) (q (q (w 0xac4144854f0ba6 0x1b5c36a81870d8e 0x90c193825704b2 0x256459d41278006) (w 0x124c058842b024e 0x220c20c84330082 0x49e2478485012e 0x212c4098a971089)) (q (w 0x2f140cc85ad10a2 0x1c0c14581bd124a 0xeec317823f0ba6 0x19d4196887d0766) (w 0x10cc02080a50e1a 0xa2c29741398162 0x8fc2e987031882 0x2a1443e81390c5e)))) (q (q (q (w 0x32c5b38675108e 0x1214093842d014a 0x106421980410162 0xbc403180971106) (w 0xc1204bc0630922 0x1f544b18ba104f2 0x7c01481b90446 0x124404b83590a8e)) (q (w 0x25e17880630926 0xac2093c8e30fa9 0x90c120866f0d86 0x96c248832503ca) (w 0x2c4216875304b2 0x5ba09cc18d0926 0x13c42d7822d01da 0xecc1dd81e50ad6))) (q (q (w 0x10ac54289330eea 0x2d9c3868493091e 0x30c058866f0d42 0x220c02081390196) (w 0x63453084190866 0x18c2488063012e 0x4ee05481368273 0x1a4c36380ed04de)) (q (w 0x297c53e87090e1a 0x1ab20cac1dd03fa 0x1a7c34a86c10276 0x13c4076826f02de) (w 0x171c0ca822d0b4e 0x6d40fe81dd0b9e 0xa42a98a6314b6 0x10ac2a38aa7003e))))) (q (q (q (w 0x18c242848f0926 0x220c09c8359012e 0x4e613c825c812f 0x18e0318491012d) (w 0x2c2a04bc337018d 0x2d9a063c31b066e 0x31c1bf843701d6 0x3ae06184190636)) (q (w 0x3aa09dc463168d 0x10a075c4bd096e 0xec0da4043807a 0x10e0218437007e) (w 0x30e20cacb5f0e71 0xf8c23987a10742 0x6ae02c81b68347 0x1bcc21b80e70cd1))) (q (q (w 0x6c61ce84a10b66 0x18ba0dbc0e70159 0x66c2e983bf0a46 0x5d437f876106fe) (w 0x19d461f86771832 0xa7c09a81b7000e 0x11cc1eb854f12b2 0x10b41ce823f04ae)) (q (w 0x4d646b81870832 0x19bc04b80e7086d 0x12a42558c110da2 0x11cc1ce81350362) (w 0xf5c2a78959085a 0x4bc419047e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(23,846777897163235461),(25,8560262142083443769477),(26,846777897163399316),(27,1139544858761298101),(33,47834259030023),(35,999917878961578119),(36,235),(38,534850247008262335703962157190),(39,1035941177416278159),(41,11678310551),(42,9076770979996205637767),(49,770135),(54,7674750854955835465861),(71,596755109204242873303545667734),(73,69825297104934),(75,37480390184758044111839252),(76,1121523315909402777),(84,10404368998033204142103),(87,972878684850643080),(88,67),(89,3800484194979173351462),(91,1121530463808970968),(93,968373436022988947),(99,262470492369504218070599090194),(111,65287750332474188973015172),(117,2150170652891371399228247343620117),(126,968373436358566035),(141,1270082716897075218),(145,1126021967331434643),(147,139104998948916),(148,69822344060950),(150,65289669010057028514816133),(152,123709957939353),(155,52507021154371139899619777536921403418),(156,846776246755074196),(157,1085491220154228889),(159,579423039746007819116631736468),(161,65893393982525407459688588),(174,1121523314164293729),(175,10256777048638680711186),(182,711654512695975969),(186,2150150839503328792265445863473156),(187,631425893670518145924761886882),(188,15101264079),(189,218259904036963),(201,454892702778163205),(202,1085491220153401360),(203,11544076420),(209,307043285808320562871052664860),(212,12819161239),(213,9194307622),(216,1382790498649770394172626208917917087530270724),(219,3210102791484442050579),(223,69277554925620),(225,37480611392548597035008028),(228,477438192128532518),(231,14647012061239258005510),(232,59380540940341),(233,1139548161256030396),(241,13293740442382908185905351312512434180),(244,11879620740),(245,9408970012502665863330),(247,9002839869819446263945),(248,131401304367238),(249,1098981675722277045),(252,130303739011220),(256,13503521126143398363185),(258,3355828239),(260,132506252411081),(263,104465954103463),(268,136904768757913),(269,9076843046387410583686),(272,131957436235919),(274,2150113698883966523207516701114372),(280,1053944579265675409),(294,42208100642531451327920472706434441371),(302,846777897163456660),(307,1139511872942522516),(326,8523368657784919367830),(328,18777495625973433720823837405930176548),(329,1013431976446238921),(331,9076798002144061571207),(332,1139547611432943769),(333,1022421581635739802),(347,8633904977898619773073),(349,8633927506343123763357),(350,9335106447525364908189),(358,77078356138430072796651682),(360,55531914428469),(364,69825297080351),(368,11732696745459447185438),(378,572025879736934462),(382,9408924973757277577378),(387,80273342496835),(389,1121514518205628597),(391,216060880781411),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(398,508962288800735305),(403,11953940561512800755716),(404,13423386756),(405,13691822212),(413,56630687612935),(414,12027664488512367419398),(415,12027736546106405347334),(416,12027736550504854511622),(421,1121523315305422983),(424,12027736546106405347376),(425,1035941177416278150),(426,1035950524204638342),(435,270245118056210477),(440,70125630574459423940616337),(445,815220810108534812),(446,441397847553171506),(447,15053020595190753755202),(449,923326993851793540),(451,55531914371117),(452,932334193106534532),(454,62127776178221),(455,986377388634980484),(456,307038146877327875891062161412),(457,119860593524899),(461,227490038250869510639846216931390736221849577924378628),(463,8523409192380991725769),(466,9187532518028922773705),(481,572019280922140745),(483,1148554810352263352),(491,47834259144711),(499,123314603042287727034376258),(505,13293740410194351396664133380462395396),(506,101553310987325458780397613),(522,4868332964281059952613237246247048),(529,1148541610709139598),(530,119861130453138),(540,14647106643978392584196),(541,1040449724912705683),(542,2150187984958800258232302042628102),(543,212949263467218831024366600196),(545,6912606216),(546,56631627423797),(547,21763099804354644795244548),(549,999917878962077846),(552,1013428127551529110),(570,555406622156594152793333380272198630416405),(572,1139547611432943800),(577,9224371956382669463709),(587,56631426015279),(600,436893149621911583),(626,1148550410023714975),(627,56629546958886),(641,9683563515260542841622118221282399867970953379844),(649,77078245480486929828659406),(652,980481760485000033621063688206),(654,508963389319012425),(658,1148554810352263394),(659,1013428677844271263),(660,1112492474403037348),(665,9408924972109419585698),(679,7181320242),(680,212945636320730510279267368964),(681,55528558600197),(682,99516070789148),(683,123314160284400060669132866),(693,13429788193594314162220),(694,13429788191944442740780),(699,131957301805228),(700,76171219038350535755694252),(709,13503521126143398363182),(710,13503584177088541343790),(711,13503584176538181550126),(720,441397847418880038),(721,1144046262788145326),(734,563012082741321781),(752,67102061277488331534614556),(760,123709958054041),(771,1112492474403037317),(777,9335174024611331768473),(778,136904768684216),(779,12950091770787864870978),(790,1148555905367113890),(791,222108194734179),(800,16980476092),(802,1098977826827378841),(812,69826371108923),(817,140203706269886),(818,138554572505200),(820,1751936540138848260),(821,138546787033125),(822,1769950938648330244),(823,1787965337157812228),(824,117653515968549),(825,1643872141999194156),(826,1823994134176776196),(827,1842008532686258180),(828,59380406575172),(829,69827377856572),(830,1008875594085826612),(836,3252501),(837,3350805),(839,3252503),(841,3186971),(844,3318043),(845,3350811),(849,3318049),(851,3219749),(852,3252517),(854,1769972931565568044),(855,14352044320389790793794),(856,1783483730447679532),(857,14499618272979467206722),(858,1819512527466643500),(859,1842030525603495980),(860,33853833920188962826453008),(862,3285297),(867,3350845),(868,38085074311364760144543774),(869,3350847),(870,67627347927078),(871,14905518706793661481010),(872,2150183033198643116711202311913476),(873,262474119626695511910847709250),(874,3318085),(877,3252551),(878,3318087),(880,14794766178158820032578),(881,14942340130748496445506),(882,14610298737421724516418),(883,80273342496868),(884,224307217989731),(885,8892371098750474723463),(890,2150183035919168982243682177048642),(893,80273342496875),(896,9408961006405741690977),(898,900800198816596040),(899,1134987379439861884),(905,1143994578694602878),(908,1080944183911415920),(909,963850593599782998),(910,1035908187637710950),(911,83572682702980),(912,1008886589873487968),(913,810728206269186100),(916,6778798157),(917,657604719426961424),(919,3671551942121921874279473454055452),(920,1139539360934699170),(921,55530840727572),(926,563012082606833700),(933,1076477972109123718),(936,8781695141207319584934),(937,59380406329364),(950,140202833805527),(953,67405584369311056089612424),(954,55529901097013),(961,572025878461669447),(966,711649014467035166),(968,534855084371945943980223701127),(969,968358042658701342),(976,307041169819174324852864073756),(981,8523364151435908554902),(983,99516339667097),(984,563012082606874677),(991,1567320846488952860),(994,1085491220154351761),(998,2150098844208105591415719610859524),(1005,377482864333612185203903787990300673742204544180971880772540546908178),(1010,1416267481563032159950714059965486920500789311),(1011,262463237818372264577114210310),(1013,1117012568181407864),(1015,9187582040575547146257),(1016,9076798003793396162710),(1017,47832916967455),(1018,1121499673456427156),(1020,2089338280268098726602635204411396),(1021,1139548161054736588),(1022,4026966036),(1024,8486403092793753395252),(1025,7969898764532966408327),(1026,1116972980930379896),(1028,122407650373614628820762655),(1029,6912720949),(1030,508966136420106257),(1045,117571947095157761389420610),(1053,572019281996005414),(1060,16980050101),(1066,1148557008704356511),(1074,1148536114828820639),(1076,1080924390957080656),(1078,10773362464787068420100),(1085,463922444504809545),(1087,69827377741886),(1088,69827377741855),(1089,6308945942),(1090,1148546560659128482),(1091,69825297276990),(1092,9408812373322977894601),(1093,69827377766431),(1094,21103644531929143014340069997037010948),(1095,55529364168754),(1096,2292182188181463838263381710028846),(1097,4686036006804967432240),(1098,140203706269907),(1099,65894021045722573658275973),(1100,69826370846742),(1101,69825297104918),(1102,8302039248048467902494),(1103,10773348927598967717892),(1104,4161183766),(1105,47832916992031),(1106,9408812373322977501337),(1107,689133764974657566),(1108,9335178535351073128516),(1109,571995401502796113850945233049),(1110,8523538463),(1111,139104798802156),(1112,1053947327709200543),(1113,60480052568134),(1114,1121515614495309896),(1115,977365239832772680),(1116,140200082014383),(1117,119305065463880),(1118,140204713083068),(1119,684616420914790428),(1120,17114833077),(1121,140202833805471),(1122,977365238222078024),(1123,55530236444692),(1124,9076811512392851906713),(1125,7933005284632488460420),(1126,5132071149376702797653426826526897),(1127,1148557009576886460),(1128,1121528812863561912),(1129,8006697660043565269044),(1131,3557064724),(1132,76473782561643820025937956),(1133,136905640345652),(1134,262470492037476332793191841836),(1135,1121530462735098040),(1136,73752444890753310780997704),(1137,16980590773),(1138,140200082014367),(1139,972877035851686024),(1140,563012082606768181),(1141,76473561155678944338755746),(1142,1053947328648847525),(1143,16980271292),(1144,139104395829436),(1145,977365239832690760),(1146,83571273244781),(1147,16912679009),(1148,139094999506997),(1149,631423777865780787002555490461),(1150,8302007728899599098006),(1151,69825297342526),(1152,1139534415481462938),(1153,4563820564),(1154,1148554810553467064),(1155,139100570386589),(1156,609139345669368572183893950536),(1158,4026966052),(1159,103366442475687),(1160,7969898764533234868357),(1161,2271904730338006202848682145497134),(1162,1148557009711120606),(1163,109961364504585),(1164,32039596730626465721270276),(1165,123315119636695131959779394),(1166,132503500660909),(1167,4612194984565687156772),(1168,572010484829143110),(1169,10201145413),(1170,4161183782),(1171,55528894365734),(1172,9408924972109419585712),(1173,136905640575073),(1174,136905708339381),(1175,8523404687681248616600),(1176,10470228065),(1177,59380406452277),(1178,12752126013),(1179,11678310534),(1180,13356089511),(1181,68723436593188),(1182,8633932011592488337553),(1183,8633904985595402510493),(1184,508960090515308561),(1185,12617900199),(1186,8191210155471250104470),(1187,98960946012212),(1188,109963242938420),(1189,508960089106333764),(1190,60480052248614),(1191,563009333827764284),(1192,1053946228801650850),(1193,55530706509894),(1194,37386952409108),(1195,846763051541733509),(1196,434181),(1197,109961632555080),(1198,1121530463204991160),(1199,69825297104947),(1200,7969822186295729307698),(1201,103915996545052),(1202,1148557009711120574),(1203,572024229798355023),(1204,98966516277300),(1205,3557081110),(1206,1080950780511256639),(1207,846764151657365651),(1208,1139547609419415733),(1209,9076897086833086128283),(1210,7674552683927042113669),(1211,1134993975838171159),(1212,563017031214342189),(1213,9372067513305284984928),(1214,9408893423271118389393),(1215,314470321470415540720478142508),(1216,572024230469492830),(1217,846771848238760081),(1218,981897982155816976),(1219,1080995314960629904),(1220,1121520016703291573),(1221,9076811514592278274246),(1222,77077654936947802003226772),(1223,103915996954748),(1224,1053946228331790493),(1225,1148555360443572383),(1226,60480052568102),(1227,139100369059993),(1228,32039412209116691554254854),(1229,76471494895158857262997572),(1230,2550308869),(1231,9187577554024458166456),(1232,7382818886),(1233,69826572509254),(1234,69827377684511),(1235,563017576943599652),(1236,123709555318985),(1237,69827377872990),(1238,8892384589207250944159),(1239,810695766581870612),(1240,6913015878),(1241,1085491219751690447),(1242,123709756735703),(1243,563017031214735420),(1244,15101263953),(1245,9372081014208897974367),(1246,972878684850667653),(1247,1121528813870317752),(1248,62127306473489),(1249,77077655076559389176619165),(1250,9335151482972554043540),(1251,69826572509285),(1252,508960089106317320),(1253,75564874335441879278280861),(1254,846779544954445972),(1255,463918595878494230),(1256,139104932790453),(1257,572025879736934494),(1258,8781690634858913120422),(1259,130307229155533),(1260,43985364615185),(1261,117658348609669),(1262,16980566204),(1263,1139510222399938708),(1264,56631627399206),(1265,76473560948479821878239326),(1266,572025879535476767),(1267,131951597060145),(1268,71939277553794800009076881),(1269,77078097884015242771832994),(1270,1135039057157390385),(1271,37387422310420),(1272,8633904985596073623711),(1273,1080973871933423697),(1274,1148557009710989502),(1275,9371954918370355814558),(1276,1139539361270186146),(1277,609136323133309965396133789758),(1278,69827377872958),(1279,1121528813467541688),(1280,77078097884006443725979810),(1281,1148553159808868374),(1282,138551887888453),(1283,69825498669118),(1284,9261373529272213880982),(1285,7382818917),(1286,6778429460),(1287,139104597016699),(1288,9187586568371679535305),(1289,56631627382837),(1290,1139531116677685405),(1291,10469802081),(1292,72846304040972138493558980),(1293,139648446742625),(1294,4160929811),(1295,9999892548),(1296,1148557007630352543),(1297,1148557008100319422),(1298,77078171589914098054824056),(1299,4501496501875354673202),(1300,140204712845471),(1301,138003675603006),(1302,6913040454),(1303,69826371133471),(1304,8523227183),(1305,17614238560735380151456110419145769004),(1306,1144034165945630846),(1307,12752224305),(1308,130299712094288),(1309,140200350449823),(1310,572019281996062790),(1311,1139514066596544580),(1312,117658213949526),(1313,563012082741321801),(1314,1139534415280054460),(1315,16912253025),(1316,572025879736918076),(1317,16912711777),(1318,12617908287),(1319,7969961827575153287318),(1320,9408965508355497582782),(1321,69827176046639),(1322,69825297096763),(1323,307042983687519092713074475052),(1325,59380406067205),(1326,8523395679932775022793),(1328,7181475876),(1329,6778798085),(1330,3288719382),(1331,27491079413798),(1332,132506252288153),(1333,56631425687559),(1334,9408974517205159870566),(1335,59380540940324),(1336,9298163434072474353694),(1337,12818202662),(1338,59380540940356),(1339,6778626084),(1340,3221397509),(1341,139100368961684),(1343,8523702366),(1345,72543851193610551338541168),(1346,1837526928593633346),(1347,1148550411634589886),(1348,8781695141208057897161),(1349,9408924972110828986569),(1350,1013428127618637983),(1351,563005483322286116),(1352,572024229395554336),(1353,563005483322417188),(1354,1819512526996881452),(1356,119860593524836),(1357,9408924972110560551113),(1358,105011884277854),(1359,972895723387936791),(1360,972895730300346391),(1361,62129655373895),(1362,33539064479766),(1363,7181475908),(1364,12147990681),(1365,124801348304932),(1366,579421832775745762476176982148),(1367,76169742915970285777748092),(1368,12064648055249806393410),(1369,2150187984959095415146879673450502),(1370,981902380337037398),(1371,139104395690157),(1372,77078097884013042943230114),(1373,55530236723208),(1374,132503903371439),(1375,6912507912),(1376,77078097870495646589051078),(1377,132503903371409),(1378,6913040463),(1379,56631627259940),(1380,42041825443648048377525733480233140386),(1381,927837191354343567),(1382,72846304000439192561197192),(1383,9150670547930928717944),(1384,9372080983420290474079),(1385,1148555360644874430),(1386,119688342092277903713206338),(1387,1085496165540438178),(1388,20771479616327491572077834781940203566),(1389,1098981675520925859),(1390,495455339551694897),(1391,1148555360645005502),(1392,138553900974177),(1393,9261364504478491115668),(1394,131951865233505),(1395,138554572144737),(1396,8301850068824559157317),(1397,828761848245624980),(1398,572019282331623525),(1399,1098979476296196124),(1400,1080983771162443888),(1401,8523395679932774949014),(1402,8560262138234951237764),(1403,8560262142083645120710),(1404,139654889193569),(1405,2089335803480919931232446232805382),(1406,77078356133924276226678990),(1407,8191327264457340993574),(1408,69823657410009289765077124),(1409,1121531563521802421),(1410,136905708208309),(1411,923341288241266833),(1412,436892599463739424),(1414,64987548235618360952504452),(1415,923324245609709713),(1416,1148538315999994054),(1417,981886983952621719),(1418,136903627546777),(1419,1013431976446255305),(1420,1013428677307343007),(1421,563012083211083824),(1422,7969898764534845481093),(1424,9408924973760431661218),(1425,1035941177416278153),(1426,61579362828360),(1427,5172640920948995363429478349340834),(1428,508966138030718993),(1429,63778253305456582278062212),(1430,75264118746180302954217619),(1431,7969822189595405648007),(1432,572019281996005438),(1433,6678514072338371149854),(1434,1080994215314563220),(1435,33538124857380),(1436,972878684850651271),(1438,8523595835),(1439,140200350515359),(1440,123709488226505),(1441,572019281391935567),(1442,55531914469412),(1444,1085491220154343625),(1445,139104395829405),(1446,8633923004393233539220),(1447,262463237744553761985037221892),(1448,15053020597939532824642),(1450,136904298971289),(1451,9408839381174497566870),(1452,508960090515300369),(1453,1783487581959700529),(1454,314468809833471633322033012780),(1455,132506252460177),(1456,74357719601440902302261449),(1457,1148555360108077278),(1458,1013428677844263113),(1459,1842008535035191302),(1460,1148550411231813822),(1461,119860593524888),(1462,8523368657784919343254),(1463,8634089656273023344775),(1464,76473782561669114834043042),(1465,16980476061),(1466,436900846270406673),(1467,851249057237966949),(1468,9408961008054606307512),(1469,1121515064739938452),(1470,136905573982361),(1471,9076770979996205965462),(1472,9408961008054606168217),(1473,1013431976446255249),(1474,9187491959788853706900),(1475,1121520012542263444),(1476,8560329705974398500998),(1477,139105000169660),(1478,9187325324955051303060),(1479,1148557009174192318),(1480,1121530463204991192),(1481,1121530463137759433),(1482,1148557009375518910),(1483,67076786634805),(1484,9261373532570748764310),(1485,631423777755100336306609701014),(1486,9261373532570816012438),(1487,1148555359906750654),(1488,83571340443700),(1489,1135006622168350748),(1490,1139542659737821332),(1491,12349472829),(1492,139100838887605),(1493,15053092659383337893938),(1495,6912622614),(1496,139101979844796),(1497,262472607805243619283227287558),(1498,9150670551780091936920),(1499,4094124070),(1500,56628137549862),(1501,139104328327316),(1502,2555846082366163931527589801771038),(1503,9408839397120100843670),(1504,68726724976693),(1505,15053106172379766816834),(1507,5838782483),(1508,19949194611137382822494212),(1509,47834058006536),(1510,21103522889468932464234049853745963014),(1511,7969961814929628668051),(1512,26296571781038489540403204),(1513,9408852905719624155286),(1514,132506252460237),(1515,77076917134721799896612936),(1516,68727060865077),(1517,69824827146271),(1518,252563344724350999821138575364),(1519,2576128491667288936085707345477676),(1520,8634089656273022886021),(1521,53332622811168),(1522,9150292209824074612856),(1523,262463237744553761983627837444),(1525,262470492037476332792856092678),(1527,9335174032859279843512),(1528,508967237542551600),(1529,136905774579814),(1530,1008926177124515936),(1531,262470492037476332790507159556),(1532,8633904985596207841437),(1533,7382818838),(1534,69825901010991),(1535,55528894382100),(1536,123709488234649),(1537,972888032578576517),(1539,572024230469533775),(1540,423386199232208969),(1541,1783494179029631042),(1545,2150158270770895451292580360273924),(1547,55528894365704),(1548,2576128482901506729124633642057732),(1550,74357719596934552016502918),(1551,9076870068535266394151),(1552,7969961814927749578899),(1553,69821538754582),(1555,119688342123810798424244268),(1556,360328106927775781),(1557,69825900830742),(1558,56631627259952),(1559,97313692098613),(1560,56631627538505),(1561,981897982155235397),(1562,62129789599789),(1563,9335174032859279589529),(1567,247612793493006550063812493316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754818,get4 s2754818 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754818 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d409ac1a117b9 0x3b425e80eb086e 0x3ae061823f0832 0x6f637e83910989) (w 0x6f41bc837716a1 0x3ac0618b670192 0x7f620c823f0a9e 0x223416b8621051d)) (q (w 0x90e11f818704a6 0x684405864f0a45 0x6ec04181e285e3 0x1ba42e982890562) (w 0x90c12a808385e2 0x4641bf831b072e 0x7f45e684b50976 0x8fc2a780eb02e2))) (q (q (w 0x1a745b380c90832 0x1c34b86690d7e 0x2c4061866d0d06 0x9d423a813481d7) (w 0x10640de80ed086e 0x19bc5b380c9047e 0x19345d541358186 0x6f613a82730342)) (q (w 0x6f4218835d0105 0x5c408c824304aa 0x1efc1cc8135097e 0x153c07584730942) (w 0x1a745b386f70192 0x1c34b86690d7e 0x25c061866d0d06 0x8fc1eb895900c6)))) (q (q (q (w 0x2a12041c0b10832 0x2d9c04180eb8952 0x153c03180b1012e 0x20e20c823f07ae) (w 0x63453b84730941 0x2c45b386f70192 0x63446b8b6701d6 0x8fc2a783d70106)) (q (w 0x20e03180b10832 0x674262897f0a45 0x19dc0bd86f901ca 0xdfc37286b311ba) (w 0x148c0d68362812f 0x3ae36b86e9064e 0x46619b805d06c1 0xed41df867701d5))) (q (q (w 0x174c21b809701ce 0x61c15086350a06 0x11cc12b84910932 0x256424e842d11ae) (w 0x106411f83d70a9e 0x24940ff83f2812f 0x61c03a81750336 0x2c4334867f047e)) (q (w 0x1ba42e9861d134e 0x12f41ae81711342 0xee41da83c1077e 0x124421584991816) (w 0x19bc5b3854f093a 0x25c06186690d3a 0x2c420c823f07ae 0x25e041806312b2))))) (q (q (q (q (w 0x66c49381ff1249 0xa8415386750d6a 0x63446b82550186 0x25642a783d7012e) (w 0x2c420c8083047e 0x45407280ac8107 0x19242be86ce812f 0xc9c36a86aa815b)) (q (w 0xec01f8363113e 0x41dc83b5086e 0x227c01f84368077 0x1b44355833700ba) (w 0xee000803b0dc6 0x39625b84bd17ee 0x25a075c0c11331 0x268204bc0e5048e))) (q (q (w 0x198c3eb88010af6 0x18944c982eb0bfe 0x4d632685d2822b 0x91c21b82730dea) (w 0x12ec1bf867701ce 0x25c3c781150fc6 0x118c3e783210362 0x1d3c3ec803b09ee)) (q (w 0x11cc25180b10fa6 0x5d620c842d073a 0xc1908afb067d 0x1e8435980970db2) (w 0x12f421b81bf0076 0xe7423980ed097e 0x2872001c419085a 0x2304428409781ce)))) (q (q (q (w 0x91c09a80968363 0xcfc1368436826b 0xb41908023036a 0x18bc09a85d30cee) (w 0x6d20fec4bb0832 0x2f1c33b802d0046 0x7f430c88e28487 0xdfc36c82430342)) (q (w 0x106401d86e30d66 0x2332144c4bb0162 0xb0c471899704f2 0xa243af854f047a) (w 0x11cc0ba85f70362 0x12420c842d073a 0xbfc109898e82eb 0x2ccc13c82eb0846))) (q (q (w 0x2ef41dc843701c2 0x21043d3886710f2 0x8a40b9813c8363 0x8c01381b903b6) (w 0x46c33b8bdf005a 0x18bc0fe81350c42 0x1a5c121819b0342 0x1b841bf869f0db2)) (q (w 0x12ec3d086e30d66 0x1f843b3803b0362 0xe74001817510ce 0x2c420c842d08e6) (w 0x8e00f83648007 0x9e3b487c913bd 0x12413c898d05fd 0xb0c13c8adb0237)))))) (q (q (q (q (q (w 0x1f5401385f71742 0x213c00180bd097e 0x5ce01e889e827b 0x5cc21b4175833e) (w 0x1a9c33680ef033e 0x9e01387e282e7 0x221208ac1150f1d 0x1240ea42298092)) (q (w 0xa2602488b083ab 0x15e218dc049127d 0x12415e43278092 0xaee02482ba857b) (w 0x2642197c04912a1 0x1244d643598092 0xdde02488ec86b7 0x27e21bcc04913e1))) (q (q (w 0x12449e43918092 0x3e024800e872f 0x25f21f1c0490e61 0x12447543f18092) (w 0x8c6024823088eb 0x6200ac0490029 0x12456440198092 0x128602489ea88ef)) (q (w 0x263225bc0491571 0x12459344c58092 0x141e0248ad68a07 0xb3217ec04905f9) (w 0x12459042cd8092 0x14be0248aac8a47 0xada2a3c0491699 0x1244e142b78092)))) (q (q (q (w 0x169e0248b708af3 0x2dba1d2c0490749 0x1245f045ad8092 0x4fe024813e8b67) (w 0x5da311c04917f1 0x277c3af40498092 0x1aa45ad41778f7a 0xf5c0ba8351048a)) (q (w 0x189409341758db2 0x18c400180bd004e 0x8a013c0630106 0x2f443e780238732) (w 0x13dc4cc84630f42 0x2c43e9874f0fb2 0x49e07780a50c62 0x2a436381370d6d))) (q (q (w 0x2b42e986990dd2 0x2c942d4822b0c92 0x6d40cd826f04da 0x7c0148a7906ba) (w 0x1e845e883a10732 0x3bc09381771332 0x128c0588437014a 0x20c00180bd027a)) (q (w 0x18c01384bb096a 0x174a056c4190c62 0xc3c3108127848a 0x8ac36c86dd0d6a) (w 0x453c833f14ca 0x5cc0ba8bdc826f 0x8c5e44137826e 0x2c408c80eb0f42))))) (q (q (q (q (w 0x8c09b8b248047 0x9c25d84b50162 0x5dc05684310832 0x20c3188003017a) (w 0x6b40f3413780c6 0xabc19f8365035e 0xe6436386b70dba 0xb5c31783a30742)) (q (w 0x4d43d081bd0336 0x3040538bc7012e 0x2c40bb8137000a 0x12d40418003017a) (w 0x106431880270976 0x2b603180ad0862 0x6bc0ca81a30fb9 0xd944ec80eb178e))) (q (q (w 0xf6c3e781190046 0x1f6427b84f908c6 0x2c405687d30e9e 0x18c404180030946) (w 0x18c01384bb096a 0x18c404180030856 0x5dc3ec40ad80c6 0xcec4ce8bc901d6)) (q (w 0x12ec05681a1178e 0x18c00180bd004e 0x9e31880b10106 0x1f5a056c2450b41) (w 0x3063c787e310aa 0x33209bc6310bc1 0x3020b9cbc7133a 0x5cc09bc1a1026e)))) (q (q (q (w 0x123c0df86af0d0e 0x128c05880830926 0x12ac25484ad0c62 0x5d60318027094a) (w 0xec54281370485 0x10b4249848f037e 0x2c4041841902ea 0x12a425686310946)) (q (w 0x18c01384a50956 0x4de122837c804f 0x10da0bac027148d 0x2d7c3964177867e) (w 0xbfc2ce898e832b 0xcba0d1c2eb0cc6 0x9e408d8303042a 0x198c50185ff0eba))) (q (q (w 0x6f616082fe835f 0x6bc3b4878b04f2 0x9e40d141af8f72 0x1f8442d87a710f2) (w 0x2ef424d8499117e 0x68e23984a30162 0x2f7c329822b0401 0x2f24122826914f2)) (q (w 0x66c38a81350ba6 0x5cc371817b033e 0x127424c8c0b0d16 0x20c20c891b0c36) (w 0x213c03184730162 0x9c04180630346 0x1ee4397413582ea 0x29e411187d50eb6))))))) (q (q (q (q (q (q (w 0x2c4041849d17a2 0x10ac1ae84bb02ea 0xee421b80e1076a 0x68e20c8063026a) (w 0x68c3f081b10ecd 0x20c09a83750976 0x11cc0ba80270162 0x6ba09ac0630832)) (q (w 0x29c04b85d305a6 0x187409340a7817a 0x29e41fa8364824f 0x29c3ea41a3803e) (w 0x49c35a81a3019a 0x5cc0cf819b087a 0x1abc344817b0dda 0x127424c8c0b1012))) (q (q (w 0x12fc25e813d086e 0x2c4041813501da 0x10ac23981750946 0x29e42380630832) (w 0xcec4ce89991791 0x124443381a1178e 0x2c404180630952 0x2f2209ac0a7004e)) (q (w 0x2f1c19d899d093a 0x29c05880830342 0x3844e7881e827b 0x164088810908c6) (w 0xcec33486a5113e 0x68413c8bc7133a 0x4f43f087671082 0x106405e80a7026a)))) (q (q (q (w 0x29e01380b10106 0x90c36d81a103f9 0x6dc0a78096826b 0x12742aa413d848e) (w 0x3c391414f8eb6 0x214090811d02e7 0x1cb421181610812 0xbac21b806101c2)) (q (w 0x1e3c1d883b91796 0x128c0588419177a 0x1f8c3ec87d300c6 0x4f407240858106) (w 0x118c3e78321010a 0x1f643b884f909ee 0x12640a787d30e9e 0x12442168473093a))) (q (q (w 0x128c05880830832 0xbfa042c0a700c6 0x1e9c175849312c6 0x21e40018279095a) (w 0x18c04287e10ece 0x9e05380270106 0x302c371803b0269 0x2c404184191236)) (q (w 0x186c03184bb096a 0x106421688470932 0x12ac0018027014e 0x20c03180a7004e) (w 0x9e1c382ac8007 0x1d643e98aa90ef5 0x2163198a268077 0xb0412e818514c1))))) (q (q (q (q (w 0xb545de40a781ae 0x2a3a072cb5d11ba 0x10f418f80e50312 0x10dc0cd81a10772) (w 0x140738bc7012e 0xc24c80b10832 0x25e03184730922 0x21409382250a31)) (q (w 0x2c433785050ad2 0x7041cd8bb6810b 0x18e40f182ad00ea 0x1b0c35d86810b52) (w 0x143c2e380b10cde 0x12f421b8171010a 0xee41da83c1077e 0x10c33786a11816))) (q (q (w 0x126403180b10832 0xc9404b80830922 0x18e2042c003063e 0xfcc0ff82710b96) (w 0xf0425e819b02e2 0x1ac403a8027076a 0x1a0435086c31816 0x126403180b10cde)) (q (w 0xc9404b80830922 0x49c2858189063e 0x106400180850a12 0x39416d8bbc804f) (w 0x172c13b83b90fca 0x3bc1eb819f086e 0x2140c48509004e 0xc24c80b10832)))) (q (q (q (w 0x9e03184730922 0x18c07287f30fb5 0x1d600184990162 0x1a8c042c1710129) (w 0x8ba072c6b50d72 0x1a4c35e869d010a 0x39414780a90d2e 0xf0425e843704de)) (q (w 0x66c03a83b9076a 0x7c0128553133a 0x18dc2e785011792 0x10c31985690ab6) (w 0x2c404185150a22 0x25c03184730922 0xc20c8027085a 0x10dc4158686804b))) (q (q (w 0x940148bd1019a 0x11cc04b8027085a 0x2c404180630832 0x1e02012c49d0932) (w 0x1f6413c80a7093a 0xc04180250ebe 0x39c3fc8176804b 0x3043f04027800a)) (q (w 0x2b417080b28053 0x1d62808a0b0342 0x9dc0c482dd17bd 0xf5c0cf8043048a) (w 0x118c601408581de 0xdec01440978e0e 0x124c54286cb00ea 0x106425684a90956)))))) (q (q (q (q (q (w 0x9425180b10106 0x10b2014c00300c6 0x207c502833701d6 0x12f427b843708c6) (w 0x126c42481b101da 0x2c420c837b04f2 0x2e8403184730946 0x20c01280290cfa)) (q (w 0x3ac5dd877080eb 0x26bc25e8195017a 0x4544a4811913b2 0x13e423183db0f9e) (w 0x1d43f087e309ee 0x18c25180b11742 0x20c01280290cfa 0x3cc07b809680eb))) (q (q (w 0x3aa04bcae9140a 0x126c04b842d010a 0x21044dd8aa90f12 0x2c420c842f0ece) (w 0x12ec3238003004a 0x216014806300ea 0x10c11e818504bd 0x9c337404387ae)) (q (w 0x3ac2168325063e 0x126c37286db0086 0x10643ac803b04f2 0xc23980b10106) (w 0x18c03a84bb0052 0x9e04285f70586 0xe9c23683f716d5 0x13e427b86410c4e)))) (q (q (q (w 0x9c42488e304f2 0x181421780850586 0x29da013c0630946 0x3ac5e387a1035a) (w 0x4641b289af0046 0x118c1ed87cf1292 0x1f4c3a784f709f2 0x128c0588083004e)) (q (w 0xa40018473004a 0xe03180750976 0x190c1d781f90aed 0x9e00c87068047) (w 0x10041fb85ad001e 0x8e01181448053 0x3c00c80150e39 0x1ef413c83e28087))) (q (q (w 0x219c04187d90ebe 0xd72001c0250006 0x8a2012c3b9076a 0x540b94063857e) (w 0x5401340758032 0xcdc21b4027801e 0x6040be82628107 0x25e1778b56810b)) (q (w 0x29e3a380c90e9d 0x20a059c57b0cc5 0x354390408381de 0x47c0ea40c1819e) (w 0xaf40a2814100f6 0x3ae067810c81cb 0x3c00c80150035 0x456067814281ef))))) (q (q (q (q (w 0x17dc08cc2c31389 0x4f61908c12826b 0x1ca20a1c5830ca5 0x78412a414f8a02) (w 0x5ce1fe84f882e3 0x2f9a0bac5830b55 0xd9a0bbc0c30196 0x141c180419583b6)) (q (w 0x6be27f85308347 0x1faa0d8c5950a59 0xe9c27c41b789aa 0x35c15d825c837f) (w 0x1fec4eb863a8383 0x5d6529817483c7 0xa420f3c56115b1 0x15ec51c41fd8b8e))) (q (q (w 0x89616487708403 0x1faa117c2070b15 0x12ec21942438242 0x17fc48a42698672) (w 0x134c3f5426f8b36 0x12743bd42918992 0x10b41288510855b 0x88433342518ba6)) (q (w 0x10043f5422182ca 0xaee01689ee855f 0xb8624c848911b9 0x2512177c2030d91) (w 0x101c27e42ed85da 0xc9624e8746861f 0x1d6a0c8c19111b9 0x2f9a19bc8350432)))) (q (q (q (w 0xfbc2d741a7834e 0x30fc016842c8677 0x90c0b0433f84b2 0x20fc45d84f68487) (w 0x207445d89a886a3 0x132c3f54367907e 0xa740a243759632 0xd441b3837486f7)) (q (w 0xd9e41f881d1176 0xa141bac1df0385 0xe661f287a086fb 0xc7c12886191151) (w 0x9462f984190a02 0x30621cdc4ab1105 0x3bc19f43a38316 0x283411f841901ce))) (q (q (w 0xf5e0c68ac68783 0x29c3bb84670219 0x88c0d543f3817a 0x1d6c48381ab8212) (w 0x2f406483d707e6 0x68421a80e10782 0x93c05884190956 0x2c41e0827487e7)) (q (w 0x9d21fac1a1047e 0xf5c3ad810d01c2 0x22ec0d083f5017a 0xfce11f860507e6) (w 0x1d32178c2f10865 0x11d423c87b708ca 0xbfc31f82110bbe 0x17cc12b829d060a)))))))) (q (q (q (q (q (q (q (w 0x10c6108847487eb 0xcd4178443d85fe 0xfd2178c41907e6 0xb2431f43f3847e) (w 0x177c2fd877f07eb 0x2e92239c5f3186e 0x11e64ae82c90a6e 0x17cc23988370ef6)) (q (w 0x1d72239c0c9017a 0x2f423980a708f2 0xfce12785f307e6 0x10b424280c70865) (w 0x220c20c84ab01ce 0x302454240c78956 0x3bc5b384ab0832 0x88c0dc44338162))) (q (q (w 0x17ec3084473860a 0x31c219888288f3 0xbc405883f30956 0x26a44ff87fa818f) (w 0x177c2fd8837102a 0x17cc30288bb0c22 0xcfe11f833e87e7 0x10ce3bb86130efd)) (q (w 0x257219fcbff067d 0x12963aa875d0a76 0xf0625583c11105 0x2dec23387b308e9) (w 0xbfc108888301c2 0x32421982c9120e 0x12ac25283c1017a 0x17cc17880c707e6)))) (q (q (q (w 0x3bc19f40c78162 0x8fc058841901ce 0x183445d84ab1106 0x17ec2f987550a76) (w 0x1814063827f0eba 0x12044978b6a85e3 0x50431f8b4b08ee 0x29c164874d174a)) (q (w 0x183423082f1017a 0x93c2f987550a76 0x31c13f875d0bf6 0xf0c0418bb285e3) (w 0x14dc3ad8763063e 0x10bc275846b0c1a 0xd5c2fd80b10832 0x167c305852c867f))) (q (q (w 0x7545b5894302f2 0x179c3138629075e 0x2dcc31f81f9028a 0x29c164833f0eb2) (w 0x1d3412785f3017a 0x31c13f875d0bf6 0xcb421b41f985e2 0x1ccc3ad433f8a56)) (q (w 0x106417881f90783 0x1d6a0fcc0c704fe 0x9fc0fc82f187ae 0xfac4ec40c7818e) (w 0xfae29b884483f3 0x22f21f9c18d0a1d 0x17cc053846b8592 0x11ac3a34481849e))))) (q (q (q (q (w 0x26a42bb446b8926 0x18ec17982c70092 0x11ac3ac88bb117a 0x18943a685f30c0a) (w 0x22ea179c7550bf2 0x1814179890508d6 0x10641e042f38be6 0x31c3b4848105e6)) (q (w 0x8a40f688ce85e7 0x119c17f87b31042 0x10cc14c82c9120e 0xf0613f85f317e6) (w 0x241c219c5b50941 0x1ecc41087770a82 0x17cc14c860f08ce 0xf061e0851704fe))) (q (q (w 0x177c2fc83f50f15 0x241a1e0c5f30782 0x1e2c21ec2c9087a 0x9fc2f980c90f92) (w 0x8a42ce865e88d7 0x1dfc3b784818722 0x129631282c70592 0x1294254c5f31179)) (q (w 0x1df42dc8906896b 0x17cc30788cf0a82 0xb243be44bb84fe 0x12d428b82510976) (w 0x3241e0835708d6 0xa2407687a884a3 0x18f40f682ff086e 0x1e2c19a82c9120e)))) (q (q (q (w 0x177c2fc8bf30f92 0x106406483c104a2 0x22da128c27f0be6 0xf0430282990926) (w 0x18ec2ac81d08783 0x177c2fc8bf310a2 0x21421e0c5f30782 0x111442844378e66)) (q (w 0xf0420c843688d7 0x21143dc8480886f 0x12a439982c70c4a 0x8a428144818832) (w 0x106439985410f72 0xb1c13f85f30c1e 0x12041ab85170952 0x94612883c1086e))) (q (q (w 0x9442fc846b17e5 0x31e06382f30782 0x189432f83d313e9 0x1d3c13d813484a3) (w 0x78e0f187d285e7 0xf06161827b1751 0x1ecc1f144378e9e 0x181414c846711a6)) (q (w 0x177c5c5446b84fe 0x12d64ee846a8903 0x185429e849303c5 0xb0c3b887cf11a6) (w 0x11ac2ef84b50592 0x17cc302843704fe 0x2e943b841e3818e 0x9fc09a87d30926)))))) (q (q (q (q (q (w 0x11ae18f899a826b 0xfae29b83eb0fae 0xcd420c89210fa5 0x4d41f58119096b) (w 0x9fc61b85f30c1e 0x1f8c23588508233 0x1f4a08cc27f0232 0xb2416187710926)) (q (w 0x9fc61b8119026b 0xfae0708b868233 0x273a235c4810231 0x1f5c20c84b507d6) (w 0x17ec23582c30fc6 0x11d208cc2f30232 0x17cc01b85f30f5a 0x4d418282ff0422))) (q (q (w 0xde240827f186e 0x10dc01b82c3135d 0x31c0f18119017a 0x119409a84a8806f) (w 0x191c2fc8ba10532 0xde0638631006e 0xc02063c74b0435 0xadc3be41198462)) (q (w 0x4d63dc87390f36 0x4f20f1c53b1421 0xc7c50f413d8612 0xa6623282988423) (w 0xade20c823f0a9d 0xdc15b83c10fb1 0xade2b88228806f 0x233a179c9cb03a9)))) (q (q (q (w 0x170a15bcb95056e 0x1fac56785070b26 0x18fc3e186270c52 0x124c3c382c91696) (w 0x29a441f43098006 0x1d9440e830907d7 0xcb423b43098006 0x384085805906c2)) (q (w 0x10bc275839b08d2 0x21dc05e831f06ae 0x3243c382c9056e 0x9e43ef84190e66) (w 0x5ca15bc0030f86 0x11dc31387eb079a 0x2d2c15b883f0c7e 0x1ccc06487870592))) (q (q (w 0x1f7c3e184190612 0xade001876504f2 0xcfc2c8839b10ed 0x272c28343098832) (w 0x15c4144833f8602 0xc2407687a516e6 0x1f0c24987870592 0xfac2ee85d90bae)) (q (w 0x2dcc2ac89328613 0x1ccc18f80c90f0e 0x106415b8309103a 0xc3b282790fbe) (w 0xa2445187a4856f 0x16e42b8830105a6 0x1e1c16487c316e6 0x14e440e87330192))))) (q (q (q (q (w 0x9e43ef8419056e 0xade01b80030eca 0x1e1a184c0bd1749 0xe6e05e80c91776) (w 0xf365d280bd04b1 0x216415b839b04b1 0x9e43ef818d047e 0x213401b80030eca)) (q (w 0x1e1a15bc0370006 0x1754249839b87ea 0xdc00182b70bbe 0x1ccc064839a87d7) (w 0x175420c83eb06ce 0x21dc45687a50bbe 0x1f7c42c82b70bfe 0xdc001876504f2))) (q (q (w 0xade01b8003109a 0x1902077c0ef0869 0x22b43d2828903da 0xb2417f89070f86) (w 0xe6e01b84930f0e 0x21dc11481ed16e5 0xb2448382ff0736 0xc3e184930f0e)) (q (w 0x2e920f6c2b7006e 0x17fc252878714d2 0x96443b80bd0192 0x1e9442c823f115a) (w 0x1d9441f881d06ce 0x141a1cdc18d0006 0xbfc5d28141052a 0x3243c382c9120e)))) (q (q (q (w 0x1f7c1cd8733017a 0x1f0c20c81ed07c6 0x213415b80370006 0x7f20f6c0370006) (w 0x195c32a85830b02 0x15ec2df41fd85b2 0xe6e2ce8b8e856f 0x1d9413c83d70fbd)) (q (w 0x10de617890687d7 0x10dc3c380c91419 0x2ea43ef443787d6 0xfae42683eb086e) (w 0x10d425184ad06a1 0xfac0f6435181da 0xfae00181ed806e 0xd443d2849306cd))) (q (q (w 0xfac16487870832 0x21321a8c003006e 0x1f7c06484190e66 0x7b416482c30f0e) (w 0xde001803706a2 0xe6a0f6c24f0501 0xa061c882c70452 0x6400780150e09)) (q (w 0xd9e2b881d486a3 0x78a1cdc59316c1 0x119427e41e38bf6 0x10de2ba864087d7) (w 0x255a234c18704a9 0x11fc212446b81aa 0x11541cf40b98172 0x109626c8bbe873f))))))) (q (q (q (q (q (q (w 0xe6a23ac5fd17dd 0xc3448c439b8a72 0x111e058844688ff 0x79a240c4d11155) (w 0x152444841e78a92 0x12a60d28bb8894b 0x120225ac2eb11f5 0x119c30a448188b2)) (q (w 0xf9402f8bf68977 0x19043148366897b 0x12fe15e83678c7e 0x16aa0dbc4cb036d) (w 0x12f41b0450383ca 0x1c342b544bd86ba 0x142609081608a0b 0x2372285c4d3162d))) (q (q (w 0x4f425e45198c3e 0xcd619a89a2897b 0x154e3ea80c90ef9 0x13f427b8407036d) (w 0x15de13c88488aab 0x13da2cfc1b709f1 0x176431f45a18996 0x132457845b58bce)) (q (w 0x170e14088bc8b73 0x17861648abd097d 0x182e3ee87531095 0xc12307c08b02c9) (w 0x1ad2218c2ff0862 0x95a309c29f054a 0x26a45b546338482 0x48e09180188c7b)))) (q (q (q (w 0x178625f82e70bc1 0x16c42d78565184d 0xf963728b5b07ca 0x159616e819b1249) (w 0x184c05f80c50ce9 0x192611f888e8c27 0x64a327c27f0ed1 0x8fc5d740c5818a)) (q (w 0xb1c11480488cdb 0x19f607689ce8093 0xd9a33fc4c916c5 0xbac27243678722) (w 0x58c05a812a89cb 0x1243fd412b82ca 0x1a0631285f9117a 0x9ba341c3930629))) (q (q (w 0x6840e4426f89a6 0x1a1611983908393 0x892345c2d70d69 0x68441d42258586) (w 0x1a5656d87ac8d27 0x21aa34bc18f0365 0x82c2c5469994fe 0x39c21c458b8ca2)) (q (w 0x15242a5886881cf 0x1a762038b6a8873 0x100e1fc8403001d 0x1b922dcc4d30b71) (w 0x23fc0fe469f872a 0x133c22a844883fb 0xfce1f988468d47 0x10e642f83e90871))))) (q (q (q (q (w 0x147a352c18d1689 0x2a9a28fc54d0a96 0x176c22446a7863e 0x1aee01983108d57) (w 0xa3a35ec19b169d 0x24e42954117822e 0x17944e5452d8a5a 0xad428346bf8bbe)) (q (w 0x24741ad8379056b 0xdc4d2887486f3 0x135c2bc46c18f4a 0x1b0e190842c8af3) (w 0x1902107c217041d 0x1f4210bc571058e 0xdc41746c5806e 0x1b3e18f8a748d97))) (q (q (w 0x2ad2368c0370f69 0x17b429a46d5806e 0x1b7630184490daf 0x2452370c5ed0891) (w 0x223c2a946ed8c02 0xa74164823f0ffa 0x261461989d88aa7 0x5e42a98a4506a2)) (q (w 0x17cc5be455387b6 0x131c2a98c008ddf 0x14622a9c45909ee 0xb6432a858103c2) (w 0x8b440686570372 0x1841c887dd03f6 0xe54522840705be 0x1f3c03a878f0e5a)))) (q (q (q (w 0x13442a987d90fc6 0x5e425184c7099e 0x11640588c0109ee 0x30043d680750812) (w 0x116427b84c702f2 0x66430189fa8a33 0xb7c40580930086 0xe4c18983170f1a)) (q (w 0x16cc00a8019146a 0x134428c85530812 0x5e425184c7099e 0x146622c8c0109ee) (w 0x14622a9c4cd1705 0x175445745198aee 0x1aae2ea86aa8b67 0x10c251857b0db9))) (q (q (w 0x8b40d0895f0b5e 0xb7c4c2827704e6 0x3843c983db081e 0x14bc22c810f06da) (w 0x6400780150622 0x63403a440f8726 0x8b40dc88491532 0x103c02c8071130a)) (q (w 0x11644da89a9041e 0x10a378c5191682 0x103c02c844313aa 0x6418b852f126e) (w 0xc14111800f002a 0x2d044d483930722 0x168c22c89b50a32 0x26d44d48a3515e2)))))) (q (q (q (q (q (w 0x1bc428c8b4108b2 0x2d044da8af1146a 0xe4622c85191352 0x4a2207c6010d45) (w 0x2324227878d01c2 0x2a8413a412988b2 0x180c38e81a10d26 0x9e403a823f0252)) (q (w 0x103c51a8af10722 0x641c983150a5e 0x26d44d4800f002a 0x29a428c8b4108b2) (w 0x177c50441298a32 0x113c23d84e88723 0x133c4fa43938896 0x9fc3ef440f8c02))) (q (q (w 0x1cb403887ce88f7 0x168e16382888a33 0x71e0e381cd0475 0xdfa0e6c2a708d1) (w 0xc542244469890e 0x13840b046a38626 0x1bce23289be8de3 0x1cca37ac70110f1)) (q (w 0x14c237bc6a50b9a 0xd1c37cc17f0306 0x1d237ec7b50c06 0x2a6c37fc4df09b2) (w 0xdac02a86ba8e03 0xd1c301843b08ba 0x11d623a86d080ab 0x37225dc53d0975)))) (q (q (q (w 0x2b435646bb8582 0x1b4619e847f0db2 0x62453781dd0365 0x9d412286ac8e07) (w 0x1b442c68a6b0e1e 0x2ac21f458d8006 0x110c13b8271007a 0x2ae0d084a9092e)) (q (w 0x5fe0c1817f13a9 0x130a21fc45909f5 0x133c37644c38c2e 0x30c06585508c2f) (w 0xee446e4551847e 0x73e06181ce8da3 0x1c563de81c90f71 0x1eda38bc4910f8d))) (q (q (w 0x3b4336472f8922 0x1ce600187b48e63 0x17c225dc27f0975 0x222c44087b70946) (w 0x1d34001871b114e 0x17c600b8013001a 0x35c00dc49d0035 0x12443db8459021a)) (q (w 0x9e4001871b0be2 0x4c006874d0f5a 0x11643b645f1802e 0x1f1c397874d0e97) (w 0x1c6c3e385f10e26 0x5c00687150006 0x17dc34a45f18026 0x2bba34ac7ad0586))))) (q (q (q (q (w 0x1f0c2fa87c7093a 0x1eb413c86950be2 0x10fa2f8c74d0e2a 0x9446e443f899e) (w 0x1c5615488e8804b 0xb42397c0031009 0xb7425247618b8e 0x1e4e32985a905ae)) (q (w 0x1eec3d0c53b0c29 0x1ef63a685f104fe 0x1a5219ecab10679 0x1dba34ac7ad04f2) (w 0x2f4064829d174a 0x1a540c68a0d121a 0x342d286e70e9a 0x1c5e38b8013002e))) (q (q (w 0x1ef20c9c23f0325 0x1c12233c74d08ce 0x3400b86e70d9e 0x119438f476f8026) (w 0x4c00687170f6e 0x24cc39147bd802e 0xc7c3de86110bea 0x1c143b787bb0bf6)) (q (w 0x11d43e3855b08ce 0x5c37387170f6e 0x1c7a233c013001a 0x3400b846704fe) (w 0xb7c40544678026 0x1a5406e826488eb 0x72c0be8181131e 0x342fb8631049e)))) (q (q (q (w 0x6c3e340dd802e 0x4c00b800d01ba 0x34233872e81bb 0x1db20c0c013002e) (w 0x35c57541cb88aa 0x3740be874d04f2 0x1c8c5ec86e681bb 0x4c00b800d01ba)) (q (w 0x4a438f40dd8f8e 0x1edc0c0871b01ba 0x5c00680130e2e 0x5f6440878c81bb) (w 0x28fa0c0c4a309a2 0x1ccc14e82658b9a 0x17f422b844888cf 0x66429a871c8d2b))) (q (q (w 0x226413b857b0afa 0xc4c18b845301c2 0x23f238bc0dd062a 0x23723b7c45901f2) (w 0x171c14581dd0a3a 0x16bc4c085a90406 0x1caa145c57d1076 0x5041168159082a)) (q (w 0x88c17d8107020a 0x56606e83890b4a 0x15ec29585a50a89 0xa2c38e81590b5e) (w 0x124c38380f70592 0xfa4248848f090a 0x11745fa84e90e0a 0x1bec18b845908be))))))))) (q (q (q (q (q (q (q (q (w 0xe3c1c48313060e 0xb4c32380dd0706 0xb7c45341598946 0x1a4c38e428b885e) (w 0xc54189844f0c06 0x56220ac28b01ba 0x56625184150882 0x26042e3851d1509)) (q (w 0x12bc3c98a98882b 0x1adc20a864d094e 0x15f45f885a903ba 0x1c741f482d705ba) (w 0x11743018bf50e0a 0x564225845308b2 0xc4c18386fb0516 0xe0c1c78389062a))) (q (q (w 0x26aa0acc71f01ba 0x124438341dd8946 0xc12183c5f30517 0x180c38b441586ee) (w 0x194c251857d0e3a 0x1c72220c1590caa 0x1c5c30182710342 0x11042e581590946)) (q (w 0x14d40cc80928883 0x195c38e857b0c06 0xc4c18b84411662 0x1c4a0acc0dd02b2) (w 0x3741c181590d02 0x1a52183c3070516 0xc1c5fa4441899e 0xe2418a83130882)))) (q (q (q (w 0x1c4c06e8383071e 0x2f43a9430782b2 0x1c8c2ac86e7174a 0x189447182c916e6) (w 0x1244249870701ee 0x1c4c2678bf50b4a 0xe3c1c1838902b2 0x151410d444181ba)) (q (w 0x2fd4248870715fa 0x169438f845908ba 0xe0c1c78389062e 0xc4c2208449060e) (w 0x1c4c30080dd062a 0x7ac17f415982b2 0x1b9a0f5c6630606 0x86429d871d0b7a))) (q (q (w 0x5640018ab4860f 0x3741c783830712 0x110418387ea8883 0x3741c18389071e) (w 0x1b5438343078e3e 0xe240ac83070883 0xc1e06e838f0706 0x2fd40ac86d50515)) (q (w 0xe3c1c18389060e 0x8b42d8428b81ba 0xa2c1a8430787de 0x3741c18389071e) (w 0xa2c58187228517 0xd442488bf508c2 0x3741c783830712 0x1c744e38712894f))))) (q (q (q (q (w 0x1b9c25385fb0bf2 0xe3c0ac8ab50e5e 0x110406e83830712 0xe0c1c4838f02b2) (w 0x17d4397444181ba 0xe240ac8ab50882 0x1c8c06e838f0706 0x2aa45b5428b8516)) (q (w 0x1b54383849d01ee 0xe3c1c1838902b2 0x94c4a740f781ba 0x156c18f87330a2a) (w 0x106401b87070dce 0xe0c1c48159156a 0x3dc39180dd071e 0x5d446e40f78516))) (q (q (w 0x127c24682a30556 0x94e263829682b3 0x1ad456a85810cb1 0x19dc33a866f150a) (w 0x5644db428b891e 0x5662ad861b180e 0x2724551803d1565 0x123c24283e912a6)) (q (w 0x3c07b4297863e 0x16b400c82a395e2 0x13f426482ab8802 0x110623084f702f2) (w 0x26a246c03715f1 0x112a04dc0a30796 0xf4c22543cb8ee6 0xa8435e43cf879e)))) (q (q (q (w 0xe661ef839887a7 0x286224fc4c70fe1 0x3d422744a7868e 0x14bc1a1800e8a3b) (w 0xc1414e86388a57 0x186c2ad88930446 0x13f4203889c8a5f 0x16b60a3846509ee)) (q (w 0x193620483ff00e9 0x19663f086ef0d89 0x42a340c385112d 0xb7c3c7469581aa) (w 0x1c5e232830e8df7 0x2762326c64d09f9 0x13f43e7894907b6 0x193439684650882))) (q (q (w 0x1c5e3f184650e2e 0x1d232fc9870cbd 0x1f8c26484d30e2e 0x1cbe0d08bda8e2f) (w 0x186c5bb8a9d05fd 0x1f54251871704fe 0x1bcc39787d68ee7 0x1d426387d108f6)) (q (w 0x181427e8179080e 0x1f742d6878f0e2e 0x2d5432c84650ee6 0x3ec07a872288f7) (w 0x19660678b848b5b 0x1d3a38bc0f90f1d 0x1c8e3f086c50dde 0x26d44d9830f00e9)))))) (q (q (q (q (q (w 0xff420380748e5f 0x13dc264864c8ee7 0x2dc2ec85248c9b 0x1ef622b876c8f27) (w 0x110a3dfc55b15d9 0x11404847c980c2 0x170404f80a30b2e 0x8a417481f703ea)) (q (w 0x8e447283050606 0xd1c51e87d683eb 0x12443e941f7865a 0x1c8c3a7847b0fb7) (w 0x1af23f8c7df0fcb 0x138c25a47f3848a 0x1fde45c8622896b 0xd641628595064d))) (q (q (w 0xade2ac82b6864f 0xc6c1ad823306b1 0x1fe614e8ac28b2b 0x9323d0c4610f41) (w 0xc3f840b98172 0x148c4948700849b 0x10fc3e947018f5a 0x2b14055858c887f)) (q (w 0x1c0c5318a0b0a42 0x1f2c1ca87d50a02 0x6841ab85a50fb2 0x1f443f187010fae) (w 0x2b02290c7f1049a 0x282c4f0857b065a 0x1f5c3ea81a10c02 0x9343e886ff0e02)))) (q (q (q (w 0x1f443f1845d0a42 0x1f243964521849a 0x88c29182390fae 0x1664565458d8f5a) (w 0x12dc2e080df09c6 0x1e403f83af0b5a 0x102c05180a100fa 0x1eb402c80610e5a)) (q (w 0xe0412687d10c02 0x138c2f4866080f3 0xb4c16a878f114a 0x1fe300824504e2) (w 0x7e418f8321113d 0x1fc35886b90d52 0x110c0da84a903b2 0x1f8203fc7d90342))) (q (q (w 0x17042b780df8922 0x16444a4836507b6 0x1f442d2807f0fae 0x1f3c2c68079049a) (w 0x1f4c203843e80f3 0x1cb44a381f880ff 0x16442a141d98816 0x28c1d785c10b8a)) (q (w 0x7e439681f5020e 0x1e40ec87d5063e 0x9343e887ad00fe 0x1f3c3f886050b1a) (w 0x1b3a03cc7e30a42 0x1f5c2a18a0b056e 0x245406f407f8f9e 0x37e302807f0b22))))) (q (q (q (q (w 0x1f4c21f862b0ee5 0x1f5403f80df16c6 0x1f3c2c680790dfe 0x18043f886050a42) (w 0x1e612687d10fc6 0x1d3a03fc7db0fc1 0x16b4227407980f2 0x41e00187d081bf)) (q (w 0x1af413a41d988b2 0x1f520fac5d1083a 0xade3eb832d145a 0x128c25987170895) (w 0x110e0d08092875f 0x295c2b585890ce5 0xc8c0c488dc8953 0x160c2c084a50a1a))) (q (q (w 0x2cf43ec87cb03fa 0x195430f85c70cae 0x8bc049432385be 0xedc359870f0886) (w 0x132117c7d90f96 0x10441b685ad0692 0x894396851908d6 0x13c4249816b0ee2)) (q (w 0x1eb43a7845d045e 0xb7c32a861f0cae 0x1f7444087e10d8a 0x8be22187d6809b) (w 0x1343e98455094e 0x1b1416f8949063e 0xc8c3ee88810fc2 0x784254404d8632)))) (q (q (q (w 0x1f2c026850d0a22 0x171c32b8b3d0fb2 0x220416f86550c3e 0x19542e387290646) (w 0x138403a404d85be 0x1a41b6432389b6 0x12a62678afc8887 0x1d3a290c06f1655)) (q (w 0x17a4011458988ba 0x16b41e540238bb6 0x14ac01180d50656 0x117420f85a500ea) (w 0x1eb436284210a42 0x2c341b640238592 0x2cd41d583a701aa 0x169416480230c86))) (q (q (w 0x148422e85db0bd2 0x25a43d686c50842 0x4a43a740238e9e 0x1b1401187d30757) (w 0x2d944d480748047 0xf2e3628455136a 0x3e419183cf13d1 0x1344a0878f0e5a)) (q (w 0x22243f183af0faa 0x1eb4295802300ea 0xf3e36283cb0fa6 0xc8e07c83230895) (w 0x11221e7c3cf0e9d 0xcac301897507aa 0xfec1b8836d0a7e 0x5a439685190ee2))))))) (q (q (q (q (q (q (w 0x1d3c191878f02d6 0x1eb403a852b079e 0xd5c31887230d8a 0xf2c3e980230b4a) (w 0x3542ea80de8647 0x1dc41128ba50c7e 0x144a06fc6270d8a 0x7dc3f186010dfe)) (q (w 0x37a1b8c5a5068e 0x1f5436283710926 0xc8c313838b0046 0x1d3c1e587d30b4a) (w 0x8a4163843681bf 0x1f8c2bd860112ca 0xd1c3eb81f71166 0x1b143ea87ad065a))) (q (q (w 0xe9c29f836a83ef 0x124c1128bb10c82 0x1f4c06f81f70b4a 0x89631887230796) (w 0x89414680f90e9d 0x16aa146c6c50046 0x8a44b2857b146e 0xa0432085590aea)) (q (w 0x180c224828d09d2 0xe0401187ad044a 0x7dc1e586c5070a 0x8e362858901be) (w 0x57a06fc38113ed 0xada0fbc5d1083a 0x1f72112c6c5068e 0x1f4a146c02300f2)))) (q (q (q (w 0x11741d742b78796 0xdc650a89688647 0xebe03a8b4b12d1 0x1d450a804d0f1d) (w 0x1b1424987711696 0xadc01187dd0faa 0xdc4362404d851a 0xa3402684b30f1e)) (q (w 0x8c3ee83af056e 0x165c376404d856e 0x894191874e80eb 0x13403a87e3056e) (w 0xa3636280230fba 0x175c2ee828905e5 0xaf45b983670ae2 0x25a401187dd0f5a))) (q (q (w 0xfe411283d9011a 0xadc01187dd009a 0x164c50587d6811b 0x1343ea808d0af6) (w 0x8ba046c0230fba 0x1d3c22e84490c06 0x1d43f1822505be 0x1b1401187dd009a)) (q (w 0x1d6046878f051a 0x1f8c16f84a3045d 0x1d4270878f09be 0x242203ac6c5009a) (w 0x1d4301853900aa 0x1b1421787ad0e9e 0x1f7402683f906ae 0x121446e40558046))))) (q (q (q (q (w 0x1c0c05689e10156 0x1f643e581a114c6 0x53c2808357085e 0x17b41cd87d7082e) (w 0x1542f180230fba 0xadc02683b10d8a 0x137c37640238faa 0x2dcc3b8404d8b2e)) (q (w 0x143402ac5590926 0x2362c5865480eb 0x141a0835d09da 0x1a1c36d870f019a) (w 0x1635786e50d66 0x1944055c3bb06b9 0xd82056c4af07ba 0x1b6c000801f0682))) (q (q (w 0x124c05686e5000a 0x1734280848f0e66 0x252424280750b8e 0x1b1421787d90f96) (w 0x8c3e787d50b4a 0xd9401e83408003 0x180425b400586ba 0x53e1a78b6c80eb)) (q (w 0x144a112c1df0a29 0x87c48a422f8c56 0xa3631286610b4e 0x1a0215bc3dd0961) (w 0x1cca15ec00b01aa 0xbce18f855b0cf2 0x2c8a191c0f9021d 0xd865bf844f06d2)))) (q (q (q (w 0x1f021b3c0f70e31 0x36c1b3436981ba 0xdc3ab40d381a6 0xdc624e877881b7) (w 0x12743c243af9062 0x7660ec87de8797 0x4aa083c1070fbd 0x4ae0e3823b0426)) (q (w 0xf6c39582390141 0x2aec1ae805900c2 0xd343d98091063e 0x16440bf8a8b065a) (w 0x5c2f887bb0f72 0x1f040c18013001a 0x1ce417582e901ba 0x121c51940dd8452))) (q (q (w 0x58a0bfcbe309e2 0x9ec4c44163823e 0x71e26484f68307 0x147211cc41f04a5) (w 0x1154253423b8842 0x76623d81d884a7 0x1b0a1e7c6f908ed 0x2c42a843d58196)) (q (w 0x7d618681f487b3 0x2420feca6103f9 0x246051809d0426 0x174a04ec62b0cfd) (w 0x2432109c54f0da6 0x786153867b03c2 0x10de20383fd1531 0x6ca23bc0371049)))))) (q (q (q (q (q (w 0x128c580447b94ce 0x3d407d8720894f 0xa1e1438aa489d3 0xd6c14e86491025) (w 0xde2289c7b304fe 0x1ecc28987cf04fa 0x144c5ed87948a27 0x119430288e10342)) (q (w 0x9f42fa8b811042 0x18542fd88150a82 0x17d4232827d0c22 0x9ec0de45138f9e) (w 0x207c2488810837b 0x147626884f68a33 0x26aa1dcc3b90f05 0x20c21dac3b7076a))) (q (q (w 0x18422a7c4590006 0x1c8c46d827d84fa 0x15c620c87328aa3 0x1d0a2bac59d0c59) (w 0x102440f8a0513b2 0x9c1f583db0052 0xfae5aa84d30992 0x1842264c4650a39)) (q (w 0x21ec42d85fb0fde 0x27b43a184f70946 0x106423284070812 0x1324418881f04fe) (w 0x13240bc80268993 0x11942d084650052 0x1326506884e8053 0xa6232802909f9)))) (q (q (q (w 0x21e443889c7109d 0x27fc3d0885b07d6 0x21e4456883089a7 0x162601487a707d6) (w 0x127c013840909f9 0x1cc2c485fd0aa6 0x134c232800b0022 0xd3c4de87068017)) (q (w 0x237c2ed8361089e 0x2c23286150bfa 0x26ec4bb88828017 0xfac00584d39062) (w 0xb7c450400b8052 0x16242fe85510aa7 0xfac43c800b01c2 0x2e23280290f4e))) (q (q (w 0x154416f823f12c1 0x1e9c1f588790bfa 0x134c00584650052 0x2e13f802907d6) (w 0x972014c06f0d29 0x6f418281f306ee 0x2e0058766837b 0x2bca12ec2930a55)) (q (w 0xc43a43eb88ba 0x1c1a2a8c00b09a7 0x143a2c4c0d901a2 0x194414585c70abe) (w 0x3bc06580c30aca 0x16040c684190956 0xa2e11f8bff150a 0x10640778b6717fd))))) (q (q (q (q (w 0x219c427828b047e 0x154442084ab100e 0x9fc59f40ef8fc2 0x305a145c879053a) (w 0x1fdc084822300b2 0x38443c87c704fe 0x96405e80c90f12 0x19ac441884f047e)) (q (w 0x1d9a287c4d30ece 0x8fc269888f0516 0x154442084ad0f4e 0x1f84077850f109e) (w 0xa2e33587e081df 0x1f1c14e827f06b5 0x25dc3b384ad921a 0x3bc43884d304ea))) (q (q (w 0xa2c3f0823f0342 0x128c25586f48517 0x12ae26985511082 0x134c21a84ad12ed) (w 0x216c25587670832 0x1f8407788710516 0x2e8a077c7e10cd6 0x1544145c8410926)) (q (w 0x2aba077c0ef0ece 0x62c33b443580de 0x12b62a7810c8957 0x134e486861311ad) (w 0x143e03580650e0d 0x153e07d80f50e0d 0x7e22a8c5d715c5 0x1174401458b940a)))) (q (q (q (w 0x124c420458d81f6 0x35c22c85978f12 0x3bc4188109021e 0x16ae43683408b4f) (w 0x162e3a1858b103d 0xd8c18f83210b55 0x1b9435486db13b2 0x25409981548b57)) (q (w 0x26e41b185ab077a 0x1e2424d848b02ce 0x1e9c06b84a305be 0x11643b7810d008e) (w 0x12c3a1858b1082 0x207c2d380590a1e 0x93c40388670b1a 0x3ec01c801110f2))) (q (q (w 0x4613c80ef1062 0x12b408880310a9d 0xc4383409588b2 0x2b4407c80fd0212) (w 0x258c09c80951082 0x162407788310f12 0x25624982790022 0x4f433b8557109d)) (q (w 0x9dc2e78247033e 0xb7c26084b904e6 0x10d43d3801d103e 0x2f3c07080f90a9e) (w 0x210422c84ad0222 0x20c44038867012a 0x21e4008858901de 0xb7c44d409584f2)))))))) (q (q (q (q (q (q (w 0x38407c87a70267 0x554256828a82ab 0x3bc4188279012a 0x46008858910f2) (w 0x20c4008874b0515 0x2c5443a401181de 0x4607788310022 0x25643a800b0515)) (q (w 0xb042fa827b0379 0x15a41c3867a82ab 0x6f627b87d282cf 0xa2e3f083ab0d89) (w 0x1f8414580550fa5 0x154367829680ab 0x1f2c3ec828b0fa6 0x8c3e786c5085e))) (q (q (w 0x134437d40238fc2 0x1f8c27a805590fe 0x12443e9843f03b2 0x8c3a7824d0fa2) (w 0x76427a428b87b6 0xa2c25184910fa6 0x8c2ad85b107b6 0x16b4253428b8e9e)) (q (w 0xb8414e846b14aa 0x301c0ac87711492 0x7643b687e30c36 0x156c3e587d90f5a) (w 0x8ac11380230fae 0x1d3c145822d0e5a 0x1f6c3f88605020e 0x76432641078046)))) (q (q (q (w 0x41c3df87e30fb6 0x12c1aa428b8046 0x6f41b583730eda 0xf6c1f681d90f9e) (w 0x8b459485b10fa6 0xc643f1828b0e5a 0x181429f8a750f7e 0x8c2ad85a50fe2)) (q (w 0x8e3a781070a2e 0x1f8a025c64700f1 0x1f4c03f804b0002 0x1f7401187d48003) (w 0x68438140018002 0xc3a587d08097 0x1e600087e50fbe 0x436284590e5d))) (q (q (w 0x41e0ec800080ff 0x1f420dec6e11511 0x13dc251824d00aa 0x1f8c03f87e1020e) (w 0x63a7800100f2 0x97202ac38b045d 0x8c3ee407988aa 0x13a000c7d50002)) (q (w 0x2904411402387a2 0x92c06887f4809f 0xbfc15a830280ff 0x20a40ac8824820f) (w 0x76606b87790fd2 0x42117c0d706e1 0x9e43da81d907c6 0x9360f9850683b3))))) (q (q (q (q (w 0x9e42fb82c3132e 0x974117801084bb 0x7663da81d9105a 0x8be16185f70499) (w 0x2ad2126c19b08f5 0xbf212ec9a90b42 0x142c36a428b84f2 0x118c3ab41c7838e)) (q (w 0x1d5a0e3c1c7052f 0xd5c0e3838117ae 0x3243fe41c79046 0xa2e1458000856b) (w 0xaa606482a90ff9 0x2092197c32f0001 0x3243bc435587ae 0x203c534875686d7))) (q (q (w 0x2dcc2ac8933063e 0x8fc4128bff06d6 0x42bb875686d7 0xef616180008757) (w 0xf4615f82350601 0x188412282d7051d 0xd1c22a81bc851f 0x135454c41bd8c06)) (q (w 0x2d0c5ae43e38996 0xa240b14435910e 0x28920b1c231046a 0x156c499423589be) (w 0x53e07d814e887f 0x3ba23dc2470fe5 0x23cc245c0370922 0x1922253c605116e)))) (q (q (q (w 0x12b66168223174e 0x146226ac27f0a26 0x1354256800113a2 0x9fc40989bf102a) (w 0x215a26ac4a71036 0x185429d884b095a 0x135425384bb04fe 0x142e0348b2e89eb)) (q (w 0x3ce28580f306cd 0xbfc0f983770a51 0xf2a0f9c611060a 0x425d83cb8582) (w 0x1e1406b8b388a33 0x146403f849d06ce 0x9fc0008b1d0976 0x13d4000897110e2))) (q (q (w 0x135425d827f094e 0x129e077883080ff 0x8bc18244bb8922 0x1234421422f8586) (w 0x1d5c4d287488587 0x116c11784a70ed2 0xbf4144875511a2 0x41e13d891d020e)) (q (w 0x3456d86bb0109 0x17d413d8107002e 0x20f4245882c810b 0x7ca083c46108b6) (w 0x21c41e5827b0bea 0x413d810712e2 0x1fc00080851036 0x41e01b8664810b)))))) (q (q (q (q (q (w 0x86a0f9c07f0ec5 0xd2c0f183470bb2 0x8be2fe84610a76 0x13dc27e84c71505) (w 0x136402a43cb9682 0x13d6506882489ab 0xcfe2ee85d7067d 0x1d6a17cc2f9064d)) (q (w 0x186c5cb432780fe 0x193c20c84a70a02 0x17e43ab80db0eba 0x183228cc5fd0bf6) (w 0x14f446885191256 0x93436445198eaa 0x15a413a80ed111e 0x6340d081d11016))) (q (q (w 0x36c25d453d847e 0x1d54193851908b6 0x2160f9808500fe 0x1d643aa88bb0411) (w 0x1fc0f980850c0a 0x7ce2ec83a4810b 0x116c1d285d91725 0xc9e26584828413)) (q (w 0x161c0d28a310419 0x2bc20d2c2dd040a 0xc41643a589b2 0xa1c10183748907) (w 0xd9a265c27504e6 0x117421d83470886 0x215c0e4884a8887 0xeb41d480810886)))) (q (q (q (w 0x3243c282c9028a 0x182a040c85f017a 0x69a28ccb730ab2 0x8fc45082750406) (w 0x20428c8ae4834f 0x1d8c01b882d049e 0x146630084d48103 0x6941ba82851015)) (q (w 0xdd20d2c85f047e 0x2c042518a550aca 0x38401481a510ae 0x8fc42f83690996) (w 0x1e143b1882d08ba 0x42c0348366834b 0x25b445045578052 0x2bc22b4c0e101f2))) (q (q (w 0x1e8c50a811d0de2 0x215c40582d305be 0x162622e85570876 0x2f446b81a50ff9) (w 0x20b431885690b12 0x1d8c2498785006e 0x2f4506884a834b 0x8ec28c852a8ad3)) (q (w 0x180422e83690876 0x11742b485568477 0x8ee01b882d0476 0xb4c4fa82510749) (w 0x180411d80e11142 0x124c3c281a510e6 0xdc41687630102 0xf2a040c81b15ce))))) (q (q (q (q (w 0x696241883d08c6 0x1d8a11dc4a31101 0x2144378081034a 0x16341b340819036) (w 0x21ba0d2cb1d179e 0x692128c0850906 0x206c3b1827908ba 0x20612880810002)) (q (w 0xce29c83470065 0x20ca0d2c0030ead 0xc3bc42518006 0xf2e2638b48874b) (w 0x2372241c5390df9 0xd644e6452b9782 0x1d9a119c2330a0e 0xdc41345698022))) (q (q (w 0x162e01b88228b13 0x26d226ec4dd0a11 0x2c42045a188ae 0x7ce0f9899e8b4f) (w 0x4422d5c0370ef1 0x156c48f45ad80b2 0x9ec2fa84788b63 0x11e423282c288f3)) (q (w 0x25ea161c7691066 0x1da4419853b0916 0x208437b885088f3 0x11e6161800108f2) (w 0x1ac22eec48d1065 0x21ac0e6893b049a 0x21440e7818d047e 0x210c04c88210106)))) (q (q (w 0x43b484790bba 0xdc07784190586 0x21ca041c0b11066 0x117c32789bf0e7a) (w 0x20c18f818d0ed2 0x1da204cc8511042 0x20c04c88790dde 0x458a80828133)) (q (w 0x20c10487690132 0x2664bc852a8107 0x9cc138803f07b1 0x32c35e4209847e) (w 0x2ffc0e6893b01c6 0x8fc058892504e6 0x2c3831a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,991319),(2,98531217821736868141146180),(3,1805979735667294212),(5,138555177050236),(7,119860593524869),(8,138550613057660),(10,119860593524871),(12,119860593524883),(13,702641815212294269),(17,126457260597391),(18,17614197995914661580137761797780652076),(19,1135026966690889852),(20,7969898749689559433349),(23,846777897163235461),(25,72846304000439192561197189),(26,846777897163399316),(27,2072663),(29,123151745187868),(33,1035947774888738918),(35,999917878961578119),(36,9408979023553701060770),(37,6913040429),(38,1148557009375387855),(39,123159664885846),(41,11678310551),(42,9408947495057036656859),(49,1148522921024987298),(54,7674750854955835465861),(58,9408924967162288111778),(60,68010268689594547875405986),(63,136899466231880),(64,16107044936),(65,139654688727166),(66,16711024712),(70,110621398517234025747955790),(71,596755109204242873303545667734),(72,62871743390167550533894278),(73,69825297104934),(74,1135006622168350840),(75,1148539962515513494),(76,170161456479584663999728471862468642512942),(77,932341889620869256),(78,1148550411634614491),(83,98966516727829),(84,10404368998033204142103),(85,499943544405434436),(86,4686022487208381456452),(87,972878684850643080),(88,67),(89,140202632265839),(91,1121530463808970968),(92,42208100642531451327938487104943923355),(93,968373436022988947),(96,8264848494286016135264),(98,454892702778236933),(99,609138741206458775317889220742),(105,1080963426908545158),(109,16980295832),(110,140200551743609),(111,1144037465621373086),(114,76470978287233507569860753),(115,1787976885251268612),(117,7969822188495894134931),(119,16912449623),(121,594276508267661589311132983428),(123,80273342496881),(126,968373436358566035),(131,131951865233495),(138,539798683504848137910238748812),(139,36874525164759746403885085),(140,855787295776981137),(141,9408686253838492180628),(145,9224371949235441213587),(147,68726054076475),(148,139103322169497),(149,4868328016147311339566397887053968),(150,65289669010057028514816133),(152,123709957939353),(153,69825296850966),(154,828717309031055376),(155,53881573187643),(156,846776246755074196),(157,1085491220154228889),(158,32039854985041848588976134),(159,67101360449850463841599636),(161,572024230469156911),(167,8523368657784918974599),(170,136901345648788),(172,38388006967747942472499229),(174,1121523314164293729),(175,10256777048638680711186),(177,67101913865684573723173006),(179,572025878931587117),(182,711654512695975969),(184,490925348289396781),(185,132506252460239),(186,572024230469533743),(187,262463237744585288282276012038),(188,15101264079),(189,218259904036963),(190,47757956927602301948895326),(191,20771337609746077662833545067477958688),(192,557140423225622190197937528957),(193,136904298913973),(200,17614319690372888063741565640496234533),(201,55528894136325),(202,29140413980717),(203,11544076420),(209,1085471976418918562),(210,14362542201),(211,2150190453584585937943940529537028),(212,12819161239),(213,6789199040381866639398),(215,9076843046385531273315),(216,74357830281905344559308966),(219,9150598493085333971064),(222,71939646596775861007605961),(223,130307229204685),(224,55617266207344130883035289),(225,37480611392548597035008028),(227,9408979005958829899862),(228,58281029312565),(229,140202833797321),(230,68723033915437),(231,1787965339506745350),(232,59380540940341),(233,1139548161256030396),(234,102266259734690),(236,7896021699202881937494),(238,122604070346862),(240,69827377405997),(241,1121530463137833161),(243,309519165997544756919495245870),(244,11879620740),(245,9408970003156884193442),(246,136351858229301),(247,9002839869819446263945),(248,131401304367238),(249,1121523315238314168),(250,3911083574284286869508),(251,1252047980979535902),(252,53331213451281),(254,314470925859556380640910016543),(256,131407545245776),(258,3355828239),(260,387343656371339285),(263,12349464743),(264,81920394936393),(265,2474706541639984282934696663859250),(267,16980517037),(268,136904768757913),(269,9076843046387410583686),(272,5172633493308612027649046307135638),(274,486444289657118765),(276,140200551743650),(279,1121523315909517513),(280,102266460979345),(281,8892127869733161902228),(282,9408956492909435781240),(284,9076811514592278274183),(285,122604070346783),(289,5030587289350263811487800436637816),(294,3355828260),(296,139652339056761),(297,8892371098751414640836),(302,68010047310646317048651862),(306,1139514066596421700),(307,1139511872942522516),(308,572013783364026447),(311,1148557008704381135),(318,9187586568370605432985),(320,1148557008704086178),(323,4094124054),(324,105014904504479),(325,1148550407003512884),(326,9408979023553902657698),(327,69823015378970),(328,9408956494009484279928),(329,1013431976446238921),(331,1013429227532918870),(332,1139547611433017497),(333,1022421581635739802),(337,8855419053362740609158),(340,8389042205),(341,8855450585157538005193),(342,123155772317792),(343,74961702832839809687953528),(346,4026966045),(347,436892599463444511),(349,270245117183557637),(350,923324795566891141),(353,4612163455517387563039),(358,9408979020801566482594),(360,55531914428469),(364,69825297080351),(368,37782842924017846845816876),(374,9408839379524156366998),(375,38085074311364760010285086),(376,10201391157),(377,563012082606874644),(378,572025879736934462),(380,623994626140793125588354482333),(382,1148550408480137378),(387,62129655521297),(388,1139542659737821205),(389,1121514518205628597),(391,132506252411085),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(397,828759099332354205),(398,508962288800735305),(401,7969961814928152273032),(402,10470228093),(403,9224385467181551575197),(404,13423386756),(405,13691822212),(407,103915527094324),(410,572019281995948105),(411,136904767733856),(413,508967237542346769),(414,2150158273188931589491075288940550),(415,74055598637826859120976029),(416,12027736550504854511622),(421,1121523315305422983),(424,981897982156275784),(425,1035941177416278150),(426,117654657089589),(428,103915527094429),(429,1085470876638658719),(432,609136927743874817037295599753),(435,131951194325124),(436,1966243),(437,9335137992516649533493),(440,117658214178902),(442,37480611392548597034950684),(443,105015844151461),(444,1085468677414076575),(445,86321596039229),(446,37480611401557445557133340),(447,15053020595190753755202),(449,923326993851793540),(451,55531914371117),(452,932334193106534532),(454,62127776178221),(455,986377388634980484),(456,1130522268155822230),(457,5152341173534668555024111376777366),(459,855785096418181265),(460,2515298597341762028529913308921884),(461,9076883578784056991945),(463,1040455223679312073),(465,314468808947937833145096880134),(466,117658214146076),(469,139102582915124),(471,138552827674710),(474,69827377635407),(476,69827377619015),(478,16980090932),(480,16980582581),(481,572019280922140745),(483,1148554810352263352),(485,1085491219953017033),(486,76473413374543721050554404),(487,626472017819405321832511357116),(488,104465752760465),(489,2535563663694314068745031096877060),(490,45084876120069),(491,6913040437),(492,3173119232994011422726),(497,1013432525396369508),(498,8032148673972105493696688813523002),(499,123314603042287727034376258),(501,8523395679382079217814),(504,1148521271421845649),(505,59380809351221),(506,139105000128669),(513,1085487370991116421),(519,1148557008301646014),(522,860290895404531877),(529,1148541610709139598),(530,1148538315932745878),(536,1139544858761298082),(537,9408947495606993428642),(538,2576145826152643252826559937527852),(539,1085491219885858916),(540,131948576776265),(541,1040449724912705683),(542,1139544858492682397),(543,563012082606833717),(544,1148554810285105353),(545,594281042256102087718092349572),(546,56631627423797),(547,2656412220204165152772),(549,999917878962077846),(552,1013428127551529110),(563,9334507404996135854100),(564,123315045764145495258267714),(565,846763051877277829),(569,103366441336840),(570,69825901010975),(571,16980295780),(573,3911007009242331013124),(575,3911083585281550499844),(576,69823768085953089964859545),(577,1085494517279514710),(581,794711),(582,139646433239127),(587,56631426015279),(591,9076811514592278274198),(592,9408947495607328972962),(594,279807395833728110513388732462),(595,16913186940),(596,77078356133924276428005582),(597,15089733919009360986118),(598,101161982795829),(600,436893149621911583),(602,77078097884002593556127901),(603,9408947495606255190178),(605,16913186913),(606,2292174755704676220730233264947206),(607,9335151512108940935325),(609,2150173131189928875084353894891550),(610,9408699766287916875924),(612,138546787033108),(613,37480611392544198384386070),(617,32038969428721474224758790),(618,9408947495057036632279),(622,9408825870374541697174),(626,140203907473567),(627,56629546958886),(628,8265109703064537825376),(634,117653515968532),(641,508967235126427693),(642,15053101672080754704428),(643,132503634845858),(644,8191340761509711290518),(645,7969898764533369086087),(647,9297848144166682435708),(649,9187491968584946090036),(652,1148549861811642583),(654,123709555400863),(655,7181492262),(656,7785431311701242953865),(657,1148550411634221218),(658,1148554810352263394),(659,1013428677844271263),(660,1112492474403037348),(662,9076870068535266394286),(663,6788973845004851929189),(665,9408924972109419585698),(670,38085775481317438519959605),(675,846777897163382932),(679,9298127371192272715900),(680,1130504673687797908),(681,69822545387542),(682,9150670551779688833144),(683,594276508267539988822457745554),(690,8523259951),(692,16912916604),(693,13429788193594314162220),(694,13429788191944442740780),(696,55531176271892),(698,9408970012505484394658),(699,16980025497),(700,9408852888673972379805),(708,139103657705574),(709,139103255052384),(710,968384433152532615),(711,13503584176538181550126),(714,1085468676138983581),(715,138553498763388),(719,9150598484838996762744),(720,136904298946775),(721,1139515721770090655),(723,138555176222816),(725,139102583488540),(726,972878684850651145),(728,563012082606768164),(729,16980566252),(730,16980402364),(732,9408920465212465315952),(734,563012082741321781),(737,1148557009576845474),(752,9335151512108135604381),(760,1335399),(771,1112492474403037317),(775,8191286718314182787217),(778,136904768684216),(779,1148557009174143191),(785,828759100137685149),(791,222108194734179),(793,32989308690452),(798,8302016736649146867864),(800,16980476092),(802,1098977826827378841),(804,6778486837),(812,75263934134592488791523475),(815,77078245480486927143993488),(817,140203706269886),(818,138554572505200),(820,1751936540138848260),(822,6912647190),(823,1787965337157812228),(824,117653515968549),(826,1823994134176776196),(827,1842008532686258180),(829,69827377856572),(830,463918595878494239),(833,65894242622850078675615876),(834,1139543209560907938),(836,3252501),(837,14905541226988338266156),(839,3252503),(841,69826572509278),(843,55528558739461),(844,17046528094),(845,3350811),(846,8892344073304957108376),(847,14610744602581732540482),(849,609133602681357510002217107588),(850,55531914469429),(851,7181475913),(853,1103503968993730758),(854,1769972931565568044),(856,1783483730447679532),(857,14499618272979467206722),(858,1819512527466643500),(859,1842030525603495980),(860,33853833920188962826453008),(862,32038969451238373051219972),(863,9113547359708362563741),(864,1116979577530286167),(867,3350845),(868,38085074311364760144543774),(869,139104865665144),(870,67627347927078),(871,59380540940361),(872,2150170653798176453410861072367660),(874,1139530566855147724),(875,9076870067984168173734),(878,71939609662750368669941926),(881,14942340130748496445506),(882,14610298737421724516418),(883,80273342496868),(884,224307217989731),(885,8892371098750474723463),(887,139104932782233),(889,9187564043226247004313),(891,55530236583956),(898,900800198816596040),(899,1134987379439861884),(905,1143994578694602878),(906,563012082606710813),(909,963850593599782998),(910,1035908187637710950),(911,83572682702980),(912,1008886589873487968),(916,6778798157),(920,56630687735839),(921,55530840727572),(933,140202833797273),(936,8781695141207319584934),(937,59380406329364),(944,67626743660597),(951,1013428126947205273),(954,55529901097013),(966,711649014467035166),(968,534855084371945943980223701127),(969,1148554810352263384),(981,8523364151435908554902),(983,99516339667097),(984,563012082606874677),(990,140204444491991),(994,1085491220154351761),(998,2150098844208105591415719610859524),(1011,262463237818372264577114210310),(1013,1117012568181407864),(1019,1148519071861719197),(1020,132503903019069),(1022,4026966036),(1026,1116972980930379896),(1029,6912720949),(1030,508966136420106257),(1074,1148536114828820639),(1085,463922444504809545),(1087,69827377741886),(1088,69827377741855),(1092,9408812373322977894601),(1093,69827377766431),(1094,21103644531929143014340069997037010948),(1095,55529364168754),(1098,140203706269907),(1099,65894021045722573658275973),(1104,4161183766),(1105,47832916992031),(1106,9408812373322977501337),(1110,8523538463),(1113,60480052568134),(1114,1121515614495309896),(1117,119305065463880),(1118,140204713083068),(1119,684616420914790428),(1120,17114833077),(1121,140202833805471),(1122,977365238222078024),(1123,55530236444692),(1125,7933005284632488460420),(1131,3557064724),(1132,76473782561643820025937956),(1134,262470492037476332793191841836),(1135,1121530462735098040),(1137,16980590773),(1139,972877035851686024),(1140,563012082606768181),(1143,16980271292),(1144,139104395829436),(1145,977365239832690760),(1146,83571273244781),(1147,16912679009),(1148,139094999506997),(1152,1139534415481462938),(1153,4563820564),(1154,1148554810553467064),(1155,139100570386589),(1158,4026966052),(1159,103366442475687),(1160,7969898764533234868357),(1161,2271904730338006202848682145497134),(1162,1148557009711120606),(1163,109961364504585),(1166,132503500660909),(1169,10201145413),(1170,4161183782),(1171,55528894365734),(1174,136905708339381),(1176,10470228065),(1177,59380406452277),(1178,12752126013),(1179,11678310534),(1181,68723436593188),(1185,12617900199),(1189,508960089106333764),(1190,60480052248614),(1193,55530706509894),(1194,37386952409108),(1196,434181),(1197,109961632555080),(1202,1148557009711120574),(1203,572024229798355023),(1205,3557081110),(1206,1080950780511256639),(1207,846764151657365651),(1209,9076897086833086128283),(1212,563017031214342189),(1215,314470321470415540720478142508),(1217,846771848238760081),(1221,9076811514592278274246),(1226,60480052568102),(1230,2550308869),(1232,7382818886),(1233,69826572509254),(1234,69827377684511),(1236,123709555318985),(1237,69827377872990),(1240,6913015878),(1241,1085491219751690447),(1242,123709756735703),(1246,972878684850667653),(1247,1121528813870317752),(1248,62127306473489),(1251,69826572509285),(1252,508960089106317320),(1253,75564874335441879278280861),(1257,572025879736934494),(1260,43985364615185),(1261,117658348609669),(1265,76473560948479821878239326),(1266,572025879535476767),(1267,131951597060145),(1270,1135039057157390385),(1273,1080973871933423697),(1274,1148557009710989502),(1277,609136323133309965396133789758),(1278,69827377872958),(1280,77078097884006443725979810),(1282,138551887888453),(1283,69825498669118),(1286,6778429460),(1287,139104597016699),(1289,56631627382837),(1290,1139531116677685405),(1291,10469802081),(1293,139648446742625),(1295,9999892548),(1296,1148557007630352543),(1297,1148557008100319422),(1300,140204712845471),(1301,138003675603006),(1303,69826371133471),(1309,140200350449823),(1312,117658213949526),(1313,563012082741321801),(1314,1139534415280054460),(1316,572025879736918076),(1317,16912711777),(1318,12617908287),(1319,7969961827575153287318),(1320,9408965508355497582782),(1321,69827176046639),(1323,307042983687519092713074475052),(1325,59380406067205),(1326,8523395679932775022793),(1328,7181475876),(1332,132506252288153),(1334,9408974517205159870566),(1336,9298163434072474353694),(1337,12818202662),(1338,59380540940356),(1341,139100368961684),(1346,1837526928593633346),(1347,1148550411634589886),(1349,9408924972110828986569),(1350,1013428127618637983),(1352,572024229395554336),(1353,563005483322417188),(1354,1819512526996881452),(1356,119860593524836),(1359,972895723387936791),(1361,62129655373895),(1364,12147990681),(1365,124801348304932),(1370,981902380337037398),(1371,139104395690157),(1373,55530236723208),(1375,6912507912),(1382,72846304000439192561197192),(1385,1148555360644874430),(1390,495455339551694897),(1391,1148555360645005502),(1392,138553900974177),(1398,572019282331623525),(1402,8560262138234951237764),(1403,8560262142083645120710),(1406,77078356133924276226678990),(1407,8191327264457340993574),(1408,69823657410009289765077124),(1410,136905708208309),(1411,923341288241266833),(1412,436892599463739424),(1415,923324245609709713),(1416,1148538315999994054),(1417,981886983952621719),(1421,563012083211083824),(1430,75264118746180302954217619),(1434,1080994215314563220),(1435,33538124857380),(1436,972878684850651271),(1438,8523595835),(1440,123709488226505),(1442,55531914469412),(1444,1085491220154343625),(1445,139104395829405),(1450,136904298971289),(1452,508960090515300369),(1454,314468809833471633322033012780),(1455,132506252460177),(1457,1148555360108077278),(1459,1842008535035191302),(1460,1148550411231813822),(1461,119860593524888),(1465,16980476061),(1466,436900846270406673),(1468,9408961008054606307512),(1469,1121515064739938452),(1471,9076770979996205965462),(1472,9408961008054606168217),(1475,1121520012542263444),(1476,8560329705974398500998),(1478,9187325324955051303060),(1480,1121530463204991192),(1482,1148557009375518910),(1483,67076786634805),(1484,9261373532570748764310),(1485,631423777755100336306609701014),(1486,9261373532570816012438),(1487,1148555359906750654),(1488,83571340443700),(1490,1139542659737821332),(1496,139101979844796),(1498,9150670551780091936920),(1501,139104328327316),(1504,68726724976693),(1505,15053106172379766816834),(1511,7969961814929628668051),(1513,9408852905719624155286),(1514,132506252460237),(1516,68727060865077),(1522,9150292209824074612856),(1525,262470492037476332792856092678),(1530,1008926177124515936),(1533,7382818838),(1534,69825901010991),(1535,55528894382100),(1536,123709488234649),(1539,572024230469533775),(1541,1783494179029631042),(1547,55528894365704),(1550,74357719596934552016502918),(1551,9076870068535266394151),(1552,7969961814927749578899),(1553,69821538754582),(1556,360328106927775781),(1557,69825900830742),(1558,56631627259952),(1560,56631627538505),(1562,62129789599789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754818 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0a23cc0fb06cd 0x2d54267808305be 0xc7c21f885f0f46 0x44df83690902) (w 0x1e52161c27f0306 0xda424082c31102 0x1e6a161c27f137e 0x133c04182c31102)) (q (w 0x7cc2408b550946 0xb0e13f89bf06d2 0x2704274806b0e6d 0x2ffc05e8b7b0222) (w 0x20f401d831f047e 0x127416188351022 0xb0e13f81f3137e 0x26cc240c69d09f9))) (q (q (w 0x1d6c4da87b10ec6 0x60c11780010eaa 0x1d62117c2c30eb2 0x8be117845f08ae) (w 0x22b43bd85950f31 0x1edc1e38083093a 0x127401d42c384fe 0xb0c41e87b10077)) (q (w 0x22ec11788230eb2 0x2042161c8350c0a 0x17d429d80010f62 0x20d441e86110c2a) (w 0x1d6413f82c3137e 0x10ac21f42c38bf6 0x17ec30885f50002 0x17d4000855b0ea6)))) (q (q (q (w 0x20a1e3c5fb0c22 0xc9c3a48441134a 0x1d1c27e840116d6 0x176c2eb85a5093a) (w 0x14ec1a5821b068a 0x1d540f185d90bf6 0x9ec3ab80010f62 0xb0c11783c704fe)) (q (w 0x164c187801483c7 0xcfc173852d018e 0xbe44568749064e 0x20c2eb85d90bb6) (w 0x14dc3c980b70e8e 0x1d343ab8763093a 0xd5c31885fb04fe 0x88c60b40c7810a))) (q (q (w 0x13da10dc0590636 0x22b458780830b72 0x3fc3d18073016a 0x2ce4088821b13b6) (w 0x1bdc33280bd170e 0x26fc1b4882d0ec6 0x2141ab8631018e 0x2d45828000816b)) (q (w 0xb0c11785fb03c6 0xbe405c8140816b 0x22b43a485950c12 0x1a9427f85250106) (w 0x437b80bd014e 0x18c42fd8537125a 0x2e623287570e9a 0x40aa80bd0ae1))))) (q (q (q (q (w 0x2e419287630f62 0x2d423288bb0eae 0x2d6161822f0c0a 0x2b7a05cc4650eb5) (w 0xd8a063c59d0452 0xfb410a8535065a 0x1e6c09a831b00c2 0x83c0638083134a)) (q (w 0xda42fd82c506b2 0x31e24e877d0b4a 0x2c45cb817b1815 0x1064423861b0786) (w 0x15e4451879a81ff 0xbfc16980ff0106 0x424e877d018e 0x204c2eb85d90bea))) (q (q (w 0xcdc13f853b0c22 0xda405c875b104a 0x8bc2fd85170b4a 0x1bca041c0b50586) (w 0x20c3ad884b04fe 0x162a041c2c3016a 0x29a05ac2990dde 0x283405cc0bd1776)) (q (w 0x115c00080b70eb6 0x1d642f980db0306 0x17ec04185a7016a 0x9cc23d82768107) (w 0x17d413e40b58162 0x31e196835e816f 0x2c0207fc19f02ed 0x24ec07f413588f2)))) (q (q (q (w 0x15944928bff039a 0x3fe0c6823f0162 0x55605882a707a5 0x3d4580417784aa) (w 0x3e45274135826a 0x83e248808283c7 0x6e4088850f13d9 0x2f45bd85ad01ea)) (q (w 0x6344df881f0dee 0x413f845f109e 0x83c30286ef012a 0x10f204ac27f03e6) (w 0x124c2d541f38f6a 0x129c2f9803703e6 0x25604a827f0106 0x18e1f88063072d))) (q (q (w 0x1bda04ac20f0129 0x1d9c1e080010172 0x2543ad8095041e 0x16d40ae81b08173) (w 0x17cc16483cf097e 0x29c47b85370bf6 0x43a6875b0dee 0x2e429b85fb125a)) (q (w 0x55205cc083012a 0x1d5a0aec0c30196 0x17cc01b8b9108b6 0x25405c87550a76) (w 0x20e041809511ee 0x1a0a04acb8d0001 0x5415140b9801e 0x189c36a41f38032)))))) (q (q (q (q (q (w 0x2e600a80b8841f 0x208a10aca290f35 0x156c3a9421b8922 0x8be24888348453) (w 0x5de11f817704e9 0x18e213ec40909f1 0xd9a0b8c2a702e2 0x150430a42998cb2)) (q (w 0x127407742a38106 0x17f44c542c3806e 0xbe621982a285cf 0x202ac60100a9) (w 0x9ec00043378582 0x92417189ca84f7 0x3e408642c18582 0xcc619883c485c7))) (q (q (w 0x1d420f1c34303c5 0x1a1417f43458a72 0xd0c3c8434b8606 0x1acc387808c86bf) (w 0x2046c3dd09da 0x92c00040d781ae 0x9e613c80008497 0x2102c2050419)) (q (w 0x1914000420d8596 0x97e12f80008597 0x2131c2630001 0xafc000426184c2) (w 0x3460688000857f 0x206cc0d90001 0x17dc00043978bea 0x92612480008787)))) (q (q (q (w 0x2167c2cf0001 0x247400043c591ce 0xbe0178000878f 0x207ec0fd0001) (w 0x230400041ef83de 0xf4e53d8000879f 0x21f6c4c50001 0xbf40004035806a)) (q (w 0xb36166800085fb 0x21f8c5470001 0x2ec000440191c6 0xc2e18580008177) (w 0x2204c7af0001 0x14a40004433979e 0x11e6303800088b7 0x208dc11b0001))) (q (q (w 0x93c053447b9552 0x93e1338000814f 0x20e0c1c10001 0xde400042678782) (w 0x4e609c800086f3 0x20c1c1830001 0x4400040d381a6 0xf062a880008023)) (q (w 0x20ecc1d90001 0x15dc00044bf8ad2 0xf461e88000898b 0x205bc0b70001) (w 0x24b4000406380c6 0x6160800089d3 0xb0641786c110ed 0x235c071818b02a9))))) (q (q (q (q (w 0x13b645089250ffa 0x83e0bc820f0c7d 0x5e60bc846301b5 0x171c0fe87290321) (w 0x195c2c185810caa 0x2cf423882df104a 0x97425186d50f2e 0x1d5c23184f71352)) (q (w 0x1fa4414836b105a 0x71c128417982f2 0x5e61d584eb02f2 0x9e42368a45041d) (w 0x6461e183bd0862 0x11dc18f86710a29 0x1ed40bc8191101e 0x71e32085590c0a))) (q (q (w 0xa7416482b50749 0x18140bc8191038e 0x5d404c41798f6a 0x186c2ad8c070912) (w 0x130a0bac4990133 0x186c329887f077e 0x71e23d87568323 0x5e4253849d074a)) (q (w 0x97613c8756841f 0x10ac3e687f90e69 0xd7402f805d00c2 0x7b4534880f06c6) (w 0x1ed441486050b2a 0x129c24e83a50fd2 0x10a45cb405f82f2 0x268431b86e90ffa)))) (q (q (q (w 0x20b404c8581180e 0x1adc1da83b900be 0x1e5c10781e105c2 0xb4c16f82dd05ae) (w 0x126430d87e91052 0x84a02fc179094e 0x8fc07f84ed0852 0x130424c84890c36)) (q (w 0xe9417a81c710fe 0x13ac02f8191093a 0x129c24487e90932 0xfc2030c82902f2) (w 0xcdc0ec840904f2 0x1cd44ec842b09da 0x4ec1ed8413101e 0x1844168bb509f2))) (q (q (w 0x17c43f81910946 0x12742448499074a 0x1fa4414860509d6 0x46a02fc179094e) (w 0x7dc2e9406181ae 0x1ab427686e90d1a 0xa840ae87530d6e 0x9b43ab806102e2)) (q (w 0x17c12887b51052 0xe9431b8635053a 0x6840bc84a7093a 0x1843ab40998336) (w 0x1ed404c88a100c3 0xe9414e805f04a2 0x2660bc84a7093a 0xe9404c892500c1))))))) (q (q (q (q (q (q (w 0x129c3da829d093a 0x26602f825102f2 0x1af43748429024d 0x734324819f0cee) (w 0x202c3fe80cb0186 0x18207fc23f124a 0x3fc24e83a5066e 0x1fa43da88290132)) (q (w 0x17c1288179094e 0x1ba421485d280c3 0x67c0d0861d16ce 0x73432482750d7a) (w 0x8fc3fe80cb0186 0x129c3f48829041e 0x18d45cb409982f2 0x235c0bd818b03ea))) (q (q (w 0xa9c0ae86b1141a 0x97417f40ff8342 0x3fc03082d3053a 0x5e425388290406) (w 0x3fe0308099050a 0x3fc13a823f04b9 0xb4c04c829d05fe 0x6ac181409980c2)) (q (w 0xb5416d86b481ff 0x1c33a869101e2 0x7c41ac8118800f 0x108c331809705da) (w 0xe4074879709ae 0x1cd204bc0e10f6a 0x8c4462882d101a 0xc04461808f05da)))) (q (q (q (w 0x135c28481fb03fe 0x1e5c364829d0c6e 0x13ac06180e30ffa 0x73407087b51052) (w 0x9ac1d78757094e 0xb4c10781790132 0x23e02f825100c2 0x25c0478959000d)) (q (w 0x9ac10783af039a 0x94403082d30132 0x129c3f4882900be 0xaec12d406182f2) (w 0x61c12d408f8196 0x26623089a8812f 0xaaa078c0370f2d 0xe7c02a411987ee))) (q (q (w 0x133c27d8b490232 0x26d415784fc80ab 0x110a08dcb4108aa 0x199a096c347025a) (w 0x112c2cd86dd0352 0xd1c30184490bd2 0x5c616f89fc82bb 0x5e622a840d0a4d)) (q (w 0x180431584d90cb9 0x3be01b80ee8353 0x2bfa0d5c45509ed 0x98a0e3c32d0a36) (w 0x139a0ecc5d50bca 0x2cc4d041f18342 0x1e1a059c1f105a6 0x9e403141f5874a))))) (q (q (q (q (w 0x127423d878680c7 0x67c074827483ef 0x80e18f8a9283ff 0x25cc22980f91625) (w 0x117407d810a841f 0x33c1c1425180d2 0x9fc3ab425b81aa 0x1244030882284bb)) (q (w 0xd2c2d1835a84c7 0x1794165837084d7 0xe5c13380b71062 0x20c41384ad08ca) (w 0x9b6417825d104a 0x86e26288310436 0x17941cb81ef0221 0x32427a40b7816e))) (q (q (w 0x1e5a155c21b03df 0xc6c41888331116 0x208c3da89070fee 0xaac3bc825d04da) (w 0x30b4412425d905e 0x88c4178083104e 0x4e210dc21b04ba 0x86a12ec2e5082a)) (q (w 0x141c5d2426384c6 0x1ed41318831060a 0x7bc3bc42ab85ca 0x97612e82ab03df) (w 0xaae12e80bd09e9 0x208c15580d71481 0x97610d825d00c2 0x97419782c503dd)))) (q (q (q (w 0x86c3da80dd05d2 0x81c105892483df 0x97611385af0417 0x6844b580e101fd) (w 0xa043fe8827017a 0x98c41882ff053a 0x3fe41981ef0f6a 0x98e1e081d90cbd)) (q (w 0x98c0c285b11049 0xbf441681ef00c6 0xef441887b5053a 0x18c0f782fe80c7) (w 0x35c030804e80c7 0x86c41980ff00c6 0xa74324882480c7 0x3fe3da85231476))) (q (q (w 0xa2c07f8355104d 0x19c412a40ff8f6a 0x209c2918301053a 0x7be11f87b506aa) (w 0xf6c29a80c7101d 0x16fc2e084ff0a72 0x296c01585590a22 0x85c41840c7803e)) (q (w 0x31a0aac82902aa 0x19245ff81550bfe 0x6642c888250ce2 0x9cc138882701c6) (w 0xb4c06e82f71016 0xa2c031823f03de 0x3fc3cb86470f6a 0x31e3ab882d0436)))))) (q (q (q (q (q (w 0xb6201ec03d0ced 0x105c21640ff8966 0x7be1f485a882ab 0x130416f891313f9) (w 0xaae36c800484c7 0x115c173823906a5 0x8e6041838b0bfa 0xfe492803f1141)) (q (w 0xaaa000c6290001 0xfa41cc42ab8d66 0x64e0658192855f 0x120f2c1e50449) (w 0x143436c85c7011a 0x123c52b86b30d9e 0x15ac0e7870a800b 0xd742868333011b))) (q (q (w 0x1405683dd0b8e 0xecc55d4005891e 0x28ac200422586ca 0x26d408c8a0d09e6) (w 0xaee16f875b08aa 0x265404984a3038d 0xb7c0d081f10eb6 0xaec12984550eba)) (q (w 0x248c3aa41c78632 0x6aa0e3c1c70577 0x71c3a482bb09a2 0x71e14e87fc8357) (w 0x18215dc0371065 0xdc13682cb806e 0x18f2172c0db05b3 0x4a422a89b51682)))) (q (q (q (w 0x4a416c42e585ca 0xb1c118812a85b3 0xbfc18182b90592 0xb4c16f874904d6) (w 0x6ac216412b8e9a 0x176c20b843d014e 0xd3422941ab8e9a 0x6ac405875d0c06)) (q (w 0xe2c09588a101c2 0xb640f680db099a 0xbc43ae412b8c0a 0xb64095876904de) (w 0x29c23382b48257 0x1d6a0d5c31f0e8e 0x1d94041875d088a 0xb6409582e50eaa))) (q (q (w 0x1fac04180428257 0xdc136875684d7 0x9b4094876484db 0x115c2d0848084df) (w 0x4ac136812904de 0x9be05387fc84db 0x15bc5a58641053a 0x205c35388468573)) (q (w 0x250c0d8875c858f 0x16dc0ea86cf0baa 0x4942ac85b50c7e 0x6ac5b982c909f2) (w 0x240431382170eb6 0x1d543a68b6b098e 0xae4165812b05ca 0x9ba092c2d904da))))) (q (q (q (q (w 0x2cd2095c29d0592 0x6ac28685cd0422 0x19042ac875b063e 0xb940958755024a) (w 0x4ae0df8640824b 0xd92092c2d90249 0x245c3aa89f31246 0xf4c2e68a1e8357)) (q (w 0x3c18f81970a1a 0x189c10b856f1532 0xef432085590802 0x195416f8748832f) (w 0x1da409584a309a2 0xf3c16c819703e6 0x10043138619077a 0xffc0d54125824a))) (q (q (w 0x133417282d909f2 0x4942668173024a 0x36c16c82e50eaa 0x80c3ba40db85b2) (w 0x4ae29c81bc824b 0xd941ae801f0079 0x1c944f3833a803f 0x784345403d8ec6)) (q (w 0x86c3ab417385ba 0x3240e341978c0a 0x11da0d5c2c90ef2 0x2e943bc41b1941a) (w 0x6ac0d880bd0192 0x18a0d5c0c70b4a 0x18e41982790c8e 0x13e275847b009d)))) (q (q (q (w 0x18c027805f1045 0x1274008404f8436 0x36413c811080bf 0xcdc15680108363) (w 0x6c401781bd877a 0xc7c46c41b184f2 0x4e42f58185106a 0x9e41e183bd04c2)) (q (w 0xec00841bf81b2 0xee0d888c5037e 0x6c626783ed0cc1 0x2d40d0856304c5) (w 0xb7c61188810cf6 0x12743c0876b0f16 0xa7400e84990912 0xbc19781fb066e))) (q (q (w 0xc41e081d90362 0x4417180e1001a 0x93c22c810d0222 0x2c400680d90076) (w 0x1ca017c04f04f2 0xc643f84a30f8a 0x6a01dc3370035 0xbfc1698031078a)) (q (w 0x4a400883670076 0x116413c843306ae 0x2a1c2f8871c8037 0x2014267828b01ba) (w 0x10cc1b383c70306 0x5f2018c45904f2 0x1c1409d81790946 0xd9c01887130036)))))))) (q (q (q (q (q (q (q (w 0x4a422c84330022 0xef4130401b84f2 0xfc405d40318786 0xbc00d872101a2) (w 0xab201dc279009e 0x4401d8073866e 0x1c84068824b0062 0x13c017801b04f2)) (q (w 0xbe195835e8037 0xee2ec85ef04c1 0xbfa05dc3c300bd 0x188a088c1bd04f2) (w 0x61402c81b90446 0x9e406b81c10212 0x11ca0bec0fb0026 0x3ec13c810900b2))) (q (q (w 0x2f446388348213 0x163440881850212 0x6b4112410984f2 0x63c24d827108fe) (w 0xc7c39988c70ba2 0x42409c80bd106a 0x20e401c817d0ef6 0x9e42c6881105a6)) (q (w 0x40c22741098222 0x14d402b85ed0076 0xee07d8603069e 0x7c2081c059157d) (w 0x6140818057065a 0x9c411e825e80af 0x35c3bd81a10176 0xec41b80570272)))) (q (q (q (w 0x424487821f043a 0x9e408882d301f6 0xee0de804f0036 0x12743b588810f15) (w 0x11c25184d1099e 0x2ce407d810f01ae 0x9e409484590022 0x6e027801b0076)) (q (w 0x6a01dc5f10f75 0x1314008401b8922 0x9241bb401b8036 0x2012027c30505fe) (w 0xba02bc0f501f6 0x6a017c39301be 0x26943cd40bb8006 0x10bc00182c08207))) (q (q (w 0x43e24e81f48213 0xc4008842f006a 0x13c13c80950036 0x2da018c13904f2) (w 0x43a01ac27908ca 0xc41de8011066e 0x1cc00d842f006a 0x124401883bd0022)) (q (w 0xc601883bd0022 0x43a01ac003107d 0x3bc21782791702 0x13e00d803101ae) (w 0x2ec027839703ed 0x1e2a027c01b01de 0x35c0278073893a 0x13e00d803101de))))) (q (q (q (q (w 0x106424e867d0ed5 0x2c042810706f2 0x35c13c801b04ce 0x42204ac5f10062) (w 0x9e404a886f06f2 0x191c05d85f10036 0x35c0874095809e 0xc405d86cb0022)) (q (w 0x1502008c01b085e 0x3dc2d285170a16 0xc406c80d1012a 0x4423282790432) (w 0x2dc4f2879a816f 0x44133800b0a5e 0x9e402780950afa 0xb0c3bd404f8036))) (q (q (w 0x13c00d80d70916 0x17c3bf404f8062 0x13c00880830b12 0x6c217803101ae) (w 0x86423282f88023 0x17e4041803b04fe 0xc424888368063 0xd5c24e877f0fee)) (q (w 0xc6041803b04fe 0x16942488441106d 0x20c018807f102a 0xc42de80108063) (w 0x13c2208834809f 0x22d413f85a50546 0x2b4a027c49100fe 0x1cc43cc405f83d6)))) (q (q (q (w 0x17c1758b550022 0x17e041803b04fe 0x106402f84a310f5 0xc6245804f0062) (w 0x1dfc3c5852f0ef9 0x217429e8850809f 0xc4008886b0106 0x9fc29781028063)) (q (w 0x3cc086405f8062 0x204428589110182 0xec13f8595116a 0x165441e83350106) (w 0x9fc41b87990ef6 0x22b424880830076 0x150204ac49d0062 0x20c01d827f0b2a))) (q (q (w 0x2de1ab80950432 0x19b407382691815 0x2c43bf87810177 0xf5424e80310106) (w 0x2ea060c0110832 0x30405b879d0f3e 0x106404180b107aa 0x2de0188011115a)) (q (w 0x17e05b805f00fd 0x14bc04c83e316a9 0xce4170409984fe 0x2644bc88171346) (w 0x2ff440582d700be 0x254008861b0162 0x17e01880b700fe 0x244428580f30531)))))) (q (q (q (q (q (w 0x17c3ce877f102a 0x119405b807f0b4a 0x20c456849d012a 0x2142018c03104fe) (w 0x308202fc85d0b7a 0x24442c6836704b6 0x117c041803b04fe 0x2662de822e812b)) (q (w 0x2643bf87151089 0x22240f980950133 0x17c48284d50bb6 0x117c13f80830022) (w 0x1814018821b0bfa 0x117c13f82a30b4a 0x169430280310436 0x774023405f80fe))) (q (q (w 0xc8c59689bd0e0a 0x15f4445879501f2 0x9fc0418811102a 0x3aa023c07f08be) (w 0x24442c6836701ea 0x4402f80470132 0x86c22f827f0106 0x1fc2d286050062)) (q (w 0x3d41b080ae808f 0x244424e804e80bf 0x1542c6805f01ee 0x237c10c85db0546) (w 0x117c13f8083008e 0x1814018821b0bfa 0xa8a023c07f0b4a 0x11c1ab845f04fe)))) (q (q (q (w 0x13e30280310436 0x9ac02ac4071801 0x111441b82391366 0x117c1ab80110106) (w 0x11c30280310436 0x8e421b84fc812b 0x11c1ab8095106a 0x1814018821b08be)) (q (w 0x1322018c04f0922 0x443d382e3017a 0x86c377845f04fe 0x11e018860501de) (w 0x20c42d84750021 0x3bc10d86ef008e 0x42023c0310c0a 0x86c377884f141a))) (q (q (w 0x13e018860501de 0x86c22f85a50545 0x9fc302803101de 0x24440648788812b) (w 0x2542c68367009e 0x241430a85db00be 0x442d2804710f2 0x17f422f827f0106)) (q (w 0xc4077821b0dde 0x284c42740478c0a 0x11c03f8357140a 0x3bc10d86ef10b6) (w 0x181404180110062 0x19240c682028063 0x259410b80dc808f 0x1644041883f0c02))))) (q (q (q (q (w 0x114c0298534809f 0x2d8c44a82e90bce 0x164426f834d150e 0x6c3ac40538bfe) (w 0x13c420842f008e 0x2fd42998811106a 0x1edc2c881a900a6 0x6c00188228037)) (q (w 0x2fd2027c083107e 0x50a029c4e109b6 0x20c413405f85ba 0x256106898280ff) (w 0x2660a28b5f01a5 0x1c12057c5391711 0x1c6c22e80b791f2 0x74a05dc6e7006e))) (q (q (w 0x24342278391053a 0x7444b5855901c2 0xd4405780430342 0xc5c1b380bb11f2) (w 0xc5418980370e36 0x6341c1838f0712 0xea021c0110dce 0xc4421783670906)) (q (w 0xd5c04240af8652 0xc3e183290177 0xc4407b80af0e36 0xec24180b6815f) (w 0x1c7c1b386e70022 0x1c1c021870701de 0x6405c40438e3e 0x2e62068118816f)))) (q (q (q (w 0x78a060c0111741 0x134402940d188ba 0x34e22e835e80a7 0x4d206bc4df02b9) (w 0x117409640d986d2 0x3ae2a5891281cf 0x10a003c0b1000d 0xc3421a40f38302)) (q (w 0x54416d817e81eb 0x25ac0e6814b05aa 0x3de0d0823f1016 0x492081c289067d) (w 0xec1298705063e 0x63405783670086 0x1b9c001871b0022 0x3cc26787128077))) (q (q (w 0x1c4c615871c815f 0x112c300860301c2 0x1dbc3c680af0d46 0x1c6c22c803b0626) (w 0x1244390403b8006 0x201201dc0430076 0xee38f803b0062 0x10e24c84890321)) (q (w 0x16bc551822b0ad9 0x179c60e40f38776 0xfd2083cb630b22 0xc43ae410d8c4e) (w 0xdec3ba410f8106 0x8c1074111863e 0x5842eb85e70bd2 0x138c26e822102ca))))))) (q (q (q (q (q (q (w 0x26ca08cc0f90c02 0x11404f412588ae 0x15d433040458146 0xc030409f8cc6) (w 0x4b607085528147 0x88209ac29d0281 0x29cc52841398bd2 0x26844d8857b0b9e)) (q (w 0x4b43cc41438342 0x112c0118164825b 0xd601880348047 0x89c58d8207124d) (w 0xb401588d682a3 0xb615086328057 0x158449d84ab06fd 0x125c368415d83ce))) (q (q (w 0x25fc32988b31356 0x20da0b0c61b0a02 0x6e41e88430036 0x134c05e8bbb0ef5) (w 0xb6c0ff818d17fe 0x1e6441c87ed04e6 0x8fc2c588351452 0x3843d5875882fb)) (q (w 0x22f42ed83cf02fa 0x5f63db82810b16 0x2f40648ba50ef5 0x5fc132873282ff) (w 0x1edc1408835063e 0x6d402d86b882ff 0x134c05f86bd124e 0x2ffc12682a5053e)))) (q (q (q (w 0x8fc0628649031a 0x126300804880b7 0x235a05fc6010969 0x1e003818b133a) (w 0x8fc0d0880b039a 0x2fc3cc80e301d2 0x13c41b87b71072 0xaa43bd40c5885e)) (q (w 0x13c41b866d018a 0x6060088758818b 0x18ea062c841018a 0x6161e186250ade) (w 0x2a1a0c5c80b1089 0x63e3d38a7105d6 0x1dd40f281ff0119 0x28140c686f70a2a))) (q (q (w 0x9c40f8395109e 0x2a1c2f384df1516 0x6a411f8807173e 0x1412046c4a70b22) (w 0x67c33b85150742 0x1bdc49280cb0186 0x213c502881f031a 0xba40eb8937068a)) (q (w 0x63c04682d301ba 0x129c06088070b22 0x216c0e4884e831f 0x63e43380c1031e) (w 0x64642588f90021 0xea0d6c1a11299 0x3e0078019002a 0x38400ac89517a5))))) (q (q (q (q (w 0x6b413b832d0af6 0x6626781a10166 0x41c29a805117a5 0x179c2c888950bfe) (w 0x1702028c4cf16c6 0xd3400784070ae6 0x11d43d3405180a2 0x3a083c87910b6)) (q (w 0x1564d989b500aa 0x26a0d8c439102d 0xd4411407b80f6 0x30c215801e806b) (w 0x4f401089c8803f 0x3a4071809b8cee 0x7c3fe88d70996 0x121415b8493150a))) (q (q (w 0x6f61f4823f0162 0x7c61a857f06fd 0xb540d38485091e 0x23c1f480b10296) (w 0xcc2047c7fd0186 0x2d9c54281a78afe 0x228401f8149029a 0xfa405887fd011e)) (q (w 0xb5416d81c2811f 0x121404d8a84837f 0x26c00f89548137 0x12140d38a85027a) (w 0xfc0a4814d01c6 0x23c1c681bf1142 0xfa405881bd02d2 0x26e1698208811f)))) (q (q (q (w 0x8420d82af06c9 0x32c01588d7085a 0xf2427c402b8162 0x32e26784a90c2e) (w 0x28403e808703e5 0xa544804045808a 0x2adc2cc800f03aa 0x103c30b804d11e2)) (q (w 0x34009803a810f 0xbac08c400d802e 0x5e00688648027 0x1260068049010d) (w 0x1122043c57b14a1 0xf8425840a18bd2 0x52605c8a8c827b 0x3a0a6c41d172d))) (q (q (w 0x136425b416989b2 0x18045a5800f042e 0x70601a8758834f 0x6f20c8c19110e1) (w 0x8fc13a89250296 0x6140d4800e838f 0xf0c14641a9809a 0x19820e9c4cf0bfe)) (q (w 0xb4c070832d1732 0x1804405866d0166 0x101429f837283ab 0xcf20eccbb100e2) (w 0x23c0a5813d090a 0xe544d08041042a 0x137c4b2800f0af6 0xf5c0ea851f05a6)))))) (q (q (q (q (q (w 0x18c40d0880b0cda 0x6ac28c80b10c02 0x23e44224041806e 0xf2457b41dd8082) (w 0x245429f83810686 0x7620f0c60115fa 0x3c3bf873b0592 0x128c26f849316b2)) (q (w 0x77440a845d03c2 0x1464020879d0eba 0xdc0d586051452 0x204222884a8083) (w 0x2292020c04110ae 0x61c46b41398272 0x2a1446e8b6703b3 0x52c09e848f090a))) (q (q (w 0x19b428f82d505b6 0x7fc05881a11016 0x4f60208ae1047e 0x12443d381190f11) (w 0x46640582d30926 0x191c3d38a710271 0xcb40a141398c02 0x1804226844b0bd2)) (q (w 0x117424881388287 0x38440582d30232 0x11bc0a141198cda 0x10408c88f68273) (w 0x11745ce4119827a 0x180407c80130442 0x2b82009c4e305d6 0x10425d80410232)))) (q (q (q (w 0x138c00981388233 0x19b407b80e10f46 0x12740018785018e 0x217c040887106ae) (w 0x10408c87ff10ae 0xf5c41a40138c0a 0x4e0098041906e 0x3de00984cf03a9)) (q (w 0x1d7208cc0e10285 0x4c07b81398e96 0x6ca009c0130146 0x3de17786c9044e) (w 0xd8a09ec1cf0f99 0x50e1ef805d0666 0x1ff412a842b1851 0xd3c01d414b847e))) (q (q (w 0x7760f98123084a 0xe1403e8115160d 0x2dcc1008914822b 0x23e43be41e18bfe) (w 0x78600983e903c2 0x204c0f1c3091419 0x79e00687770502 0x38445082d313e9)) (q (w 0x17fc0f081e707d6 0x18ac0ee41e18026 0xec408a81dd83e6 0x153c071866f0dca) (w 0x70c23588a10506 0x52c14e838d037e 0x9743a18485091e 0x6f41f481c702d6))))) (q (q (q (q (w 0x7fc0a380b10056 0x124c3c48867047e 0x3c06a88968057 0x10ec58880d701b2) (w 0xac40f834708ba 0x51c24981e10f12 0x23e43cd402b8026 0x1aac2e140d59452)) (q (w 0x3540f3834708ba 0x3562498013001a 0x36611f888f109d 0x45601f83d90991) (w 0x45406c838d0d91 0xfac40f83e904ba 0x3543d3886701f2 0x10bc00986470056))) (q (q (w 0x5f4408402b8922 0x1ba409340d582fe 0x4f45b384290d62 0x53433740d98ffa) (w 0xa8431a86b102f6 0xb6c10240d981b2 0x8fc0cd820b044e 0x4545ec80d8822b)) (q (w 0x7344ac80b103fe 0x1ec441a40d9847e 0x1e6407c83eb1022 0x20e406a884101b2) (w 0xae00985170056 0x3cc09b842706b9 0xcb40d741278c5e 0x6344a98545168a)))) (q (q (q (w 0x19d438486e5024e 0xa1c07186690cde 0x52c242838d0386 0x10e41f481c70332) (w 0x2c428b860506ae 0x124c11f81ff12b2 0x2dcc3934127822a 0x2ec40738405074e)) (q (w 0x4de006828103ce 0x53c18c80bd02a9 0x1174048836d04a2 0x1c4202807d068e) (w 0x4dc3c48743103e 0x17fc2498b59024e 0xe5427184a30026 0xac26f84d9001e))) (q (q (w 0x2f45dd876a80e3 0x29c43cd8a0d0926 0xac271864700e2 0x36442040718922) (w 0x1c441c80d50f32 0x4c28b802b09c6 0xa040f1875a8057 0x124c24887670e8e)) (q (w 0x1d640158013001a 0x2f437b402b8056 0x64404040718222 0x124401587630056) (w 0x1d2c015c02b107a 0x1d9c06d802a8123 0x1d7c06c402b8122 0x24400985170056))))))))) (q (q (q (q (q (q (q (q (w 0x7b400b87488027 0x4e30280910026 0x4e00980910ec5 0x208c25d80030356) (w 0x4c05180030026 0x2fec16980868027 0x4200bc1a104ee 0x191c5d0402b8026)) (q (w 0x21e24880130056 0x21e04380130301 0x2d416a82db0d61 0x2426780988123) (w 0x1740da407780ee 0x166c1a680148133 0x37404f4015899e 0xe7c06b81f2813f))) (q (q (w 0x1d6a051c4550526 0x1d743b387551486 0x72c01580870196 0x9f40ee40cb810e) (w 0x203200ac4cf002a 0x240a06ac22d11ea 0x2d413980bd0642 0x1dc00a80e1012a)) (q (w 0x1c941e882d303ae 0x1d7c3aa88bf01aa 0x27c19b812f0c8e 0x32c01584cf0c02) (w 0x28c0068013010e 0x560658087099e 0x74c3a3849d0ecd 0x21c065802b001a)))) (q (q (q (w 0x5a00ac0150026 0xcb405040178232 0x5e30080b3002e 0x5400980110ec5) (w 0x191c0318756802b 0x4e00180150026 0x56123841d0ba5 0xae11f824d09a5)) (q (w 0x19b40d080e3000d 0x1e11f81ff1016 0x20da031c31901cd 0x1e7203bc841172a) (w 0x1af2043c85b1442 0x6140b440958186 0x1ac204fca23009a 0xb6c16a81ff027a))) (q (q (w 0x1e6a050c23f0162 0xad4050877d017e 0x31c4238959001a 0x28600985a501de) (w 0x165a051c493037d 0x28c3cd8a21017e 0x31c00688470142 0xb4c00985a501de)) (q (w 0xa1453080948143 0x19240c68a0d124e 0x2564ac80b10142 0x28e00988f1109d) (w 0x3c051842b03c9 0x243426f84d9053a 0x75c0c38a0111ae 0x31c300800d012a))))) (q (q (q (q (w 0xb4c00985a501de 0x28e04f84be812b 0x169407780c7012a 0x25624882d30026) (w 0x208c04f81c91069 0x4c077884100ee 0x31441140779072 0x1dc3188003013f)) (q (w 0x2561698013012a 0x2d242a182370b89 0x28043028573080e 0x3c3318591001a) (w 0x133c30086610c56 0x2da400185a5018e 0xb4c04a80b38026 0xcb40708b9a812b))) (q (q (w 0x6b40f882770af6 0x198a05fc6010342 0x2fe51180bf14da 0x2d2c065c4930efd) (w 0x23453840d590b6 0x191c40580d5172a 0x137c00780130b4a 0x1dc05f80a309b2)) (q (w 0x124406240bf8026 0x25400980bf0c62 0x16c0d3877e81af 0x216c429804d0316) (w 0x4c2d280b1001a 0xd3c0c7404d9016 0x164448a889508a6 0x180445080e1009a)))) (q (q (q (w 0x13600985a50c8e 0x13602686470181 0x85c4278071103d 0x102c1d484f102da) (w 0x12842b985c107b6 0x66406a834501ba 0x1804006880b124a 0x6a425f405b8026)) (q (w 0x136432d800f00b6 0x13425184e309be 0x254248804d8026 0x202c166405b81ae) (w 0x16c00d80c50183 0x1694006864701ae 0x169406380950026 0x2fa02dc0030026))) (q (q (w 0x4c2d280c7009a 0x8fc0e6404d8006 0x148c1748050817f 0x4e42c8809d01ba) (w 0x16c06380190166 0x4c2d2800d0006 0x443ad405b812a 0x211c56e8852812b)) (q (w 0x282059c5490a96 0x6fa050c05b032a 0x1924249808703b6 0x16c11f80a10392) (w 0xb4c05980a305a6 0x1694063805b009a 0x302043c0030026 0x20dc03b884105a6)))))) (q (q (q (q (q (w 0x1de009800d010e 0x1dc3188491013d 0x12fa03bc0130006 0x2e543318a71011a) (w 0x191c02680c705a6 0x4c03b85910b4a 0x1dc009804f0006 0x6c411404d8922)) (q (w 0x16943238003009a 0x6e00980770a2e 0x75416982bf0601 0x1d402d82230032) (w 0x4c2d280c7099e 0x13600d800d0006 0x7142c8809d00a1 0x13c026885a809f))) (q (q (w 0x31c267804900ea 0x88c00985a5001a 0x12600d800300b6 0x31c26780170271) (w 0x6c00180130b4a 0xb145268018802f 0x34267875d00ea 0x5c22c805b0446)) (q (w 0xc00985a5018e 0xc9402440198036 0x1694063801708b2 0x6400d80030026) (w 0x133c0278074802f 0x31c02d8223001a 0x6c00180130b4a 0x2fc0034013802e)))) (q (q (q (w 0x217404787a8802f 0x235c1ba87fc8033 0x235c0ef82b08037 0x7e363801f0ffa) (w 0x12616e820b0cad 0x6c503803f17d5 0x6a026c49105be 0x13bc2488b3d0092)) (q (w 0x15ec60f80928093 0x13e2598a2f05be 0x7f2028c9e303dd 0x7943ba405b8966) (w 0x124418f86f7000a 0x180c0934005890a 0x21cc0d881470032 0x157c07b40198026))) (q (q (w 0x283449986490412 0x64428818d063e 0x1244009842f10e6 0x2aa00cc1b1091e) (w 0x6c026842b07ba 0x123c2488a2f01fe 0xfc23f8212809b 0x188416b8a911016)) (q (w 0x256411f801b0092 0x159424784850922 0x1c340798a848093 0x12441f4894b003e) (w 0x13840b2401f891e 0x1d8c07c8b0703e6 0xb2450a80e50112 0x7c43887a30e7e))))) (q (q (q (q (w 0x10ac16982d703f2 0x10bc02480bd0412 0x4bc2b2804d0922 0x2b45ae4077801a) (w 0x24cc10485c70abe 0xc7c506800505a2 0x642b2804d00ee 0x4bc058842f0362)) (q (w 0x214200cc48f090a 0x26203bc87911f2 0x2a140c38677033e 0x21e247848516ba) (w 0x5bc02e81cf0d41 0x21c1ee8b0906ca 0x30c104842b03f2 0x2564002804d0092))) (q (q (w 0x1dc16380058aca 0x10bc24880190b4a 0x6609780b10026 0x12202ec01310a1) (w 0x24cc4094049941a 0x1242158b730ab2 0x4bc0588491103e 0x640098821102e)) (q (w 0x7c3b080ac8033 0x10ac10482d7010e 0x124002804d0186 0x286c24985650f02) (w 0x25640588013085e 0x1600c895b0032 0x6612b837d04b1 0xc9a00fc3cb0471)))) (q (q (q (w 0x12620f849f0bbe 0x1363b384910eb1 0x1d7203bc00d0bc1 0x15643ad808303a2) (w 0x124c3a382c90c82 0xa9c04b40878eb2 0x21e043804c8113 0x85c164810300ed)) (q (w 0x8d403a4077801a 0x1d600682171696 0x1d8a043c0870ec9 0x128c3ae876913a6) (w 0x20c06d800b09ee 0x21c3b287bd08ae 0x7c187800e8017 0x1d940058457024a))) (q (q (w 0x8fc1e6400b810e 0x124c3c388750592 0x7e41f884d031a 0x10bc479831f0a29) (w 0x1faa043c00b031a 0x2365bf844d08fa 0x54c235816b0e81 0x44c04680e100ae)) (q (w 0x23bc0a78be50282 0x74442c8603010e 0x21dc3d282df0966 0x2dcc03a80770ab2) (w 0x124c3c382c91696 0x2c43a801f109a 0x7e41f8491107e 0x207202ac45900a9))))))) (q (q (q (q (q (q (w 0x21d442687b10236 0x7c02a886f0252 0x116428e401f8016 0x2c018801e80af) (w 0xa8415386b08017 0x114424f800e803f 0x34144407588aa 0x2360068230810f)) (q (w 0x2c02047c00d0629 0x3409f4093801a 0x2660068520812f 0x1e204ec00d0345) (w 0x342ca4079801a 0x2860068232813f 0xcfa051c00d02c5 0x3446540ab801a))) (q (q (w 0x18e1ed8062801b 0x2b607480e30cdd 0x14e41c083f915ed 0x134416980228167) (w 0x316077882e8183 0xff42cf40c78016 0x2f5412140d58702 0x2c245882e81af)) (q (w 0x194035808e81bb 0x1ae1c681c280cb 0x2132047c121012d 0x20fc06d88750f62) (w 0x25e40e886f01ba 0x23e0db808f0fd5 0x39611f888f1099 0xa7409a815b0601)))) (q (q (q (w 0x2840478bd501ca 0x3bc24e878701aa 0x37441f800b105e 0x12743c3809f020a) (w 0x2c417876501de 0x42404f85550202 0x12743c380970eca 0x20bc07780dd107e)) (q (w 0x139406b408f8016 0x5da050c4d705d6 0x21340c686f70186 0x20741ea80ef10c6) (w 0x356005882f0832 0x38407680a10f49 0x12743c3809701aa 0x20fc005882f01de))) (q (q (w 0x312047c08f01ba 0x25e3c3800b093a 0x37441f8131011d 0x8a442640a18eca) (w 0x55c2ab40c5817a 0x21344748135023a 0x26943d280a1018a 0x21dc0478463018e)) (q (w 0x20fc437800b105e 0x25e04b876501ba 0x20fc3b28a69011d 0xa4204bc09701ba) (w 0x23c23181311352 0x25c06e883f0eca 0x25e0188762811f 0x16f4018c0310eb5))))) (q (q (q (q (w 0xfec00740a1821e 0x2c0778196818b 0x284047400b811e 0x2e04780970016) (w 0x23c08784450061 0x23c00585a5010a 0x121c60386e28017 0xa842ad86b5092a)) (q (w 0x76c28140318c36 0x16002800a811f 0x219a04bc58910b5 0x36c3b340a181b6) (w 0x106c0a18b5c818f 0x542e9888d02be 0xb400f868f02f6 0x25e405887fd11ae))) (q (q (w 0x12642b2823f0c36 0x564ac80d90f62 0xfca00fc01310f1 0x1ea2016c5490a9a) (w 0x4c42140d58026 0x3762c28bc281af 0xd5c06380050eb1 0x394023875a81cb)) (q (w 0x39600580030eae 0x3a6120829f04ad 0x7c00980db1085 0x31620280c4803f) (w 0x2042076c0ef1051 0x28441c40f381b6 0x67436686508143 0x19c02240f78b0e)))) (q (q (q (w 0x314046806d0076 0x19e009878a808b 0x1e2036c49508d1 0x159c53a40498092) (w 0x5440184079873a 0xc630d897911d2 0xb5c16e86b71509 0x2c40ba408d8162)) (q (w 0xeb40a240c58ebe 0x2f4053829d15ee 0x19241a3853904a6 0x1d6c0e4875d141a) (w 0x1d5420684550ebe 0x31406340a781ca 0x19b454f89a0818b 0x3143ad41018d26))) (q (q (w 0x4c3b480a70ec6 0x2c0d287590016 0x29c31888f6814f 0x1d242da804e818b) (w 0xa743018539013e 0x7b40e4890d0eba 0x3143b384930e8e 0x1d7c302875b031a)) (q (w 0x1d8c05380e50eaa 0x2c3ab80130ed2 0x111a027c00b0006 0xfbc0d981b9033e) (w 0xbec0358223013f 0x39410482d305ae 0x159430281ed018a 0x124c324829d031a)))))) (q (q (q (q (q (w 0x64c50680c3014e 0x13c00987690ebe 0xb7c02d40c58016 0x29c058818d018a) (w 0x2c02780130ed2 0x13e00580030eb6 0x16e1dc83b506b9 0x106c07a805f0049)) (q (w 0x3a439985c9063a 0xc7c05880c903b2 0x13c07c812c804b 0x1dec094878880bf) (w 0x188414f8116814f 0x9cc01580e30746 0x2c411f82df03fe 0x1bc21d803a8057))) (q (q (w 0x3545ba874480df 0x11d43cc40c58026 0x32600580d7106e 0x22416989350fcd) (w 0x16dc5b9810710fe 0x2bd4195836d0b76 0x240588251017a 0x1a6406f80690072)) (q (w 0xd2407d844b0946 0x2c009804f08ba 0xe4c2d98a4a8073 0xcac1b680d30b6e) (w 0x32407b803915ea 0x37c25180690012 0x11741a480fb0896 0x2260058013009e)))) (q (q (q (w 0x224069c3d700b9 0xe43bf40898016 0x1e7442e802b0aca 0x112c25186990112) (w 0x13c22e834901f6 0x2bd201cc00b0026 0x1a41a480390a7e 0x13c22e86050012)) (q (w 0xb7c3cd40398016 0x402034c80b07ae 0x2cdc48640898afa 0x35400381a1030e) (w 0x4c217806910d6 0x1640dc40078016 0x33c0e1810b03b6 0xa41d1803b121a))) (q (q (w 0x1dfc01f80e101c6 0xac16f85650266 0x214c25980ff1116 0xe4003879d10ba) (w 0x13c22e80b10192 0x24a003c00b0026 0x117400480fb005e 0x2aaa004c3470c06)) (q (w 0x6643cd8531031a 0x384450896b05be 0x2cc1b783930632 0x1bc1a386030a72) (w 0x2c009845d0012 0x1b5c3d5402f809e 0x24942bd80e10332 0x12cc16f8a2f0266))))) (q (q (q (q (w 0xe61a38603009e 0x70c035806303c9 0xc4249820905ae 0xe43cd8649141a) (w 0x2042b2842f0162 0xb6027802d06ae 0xb7c1f584a303f9 0x20d43cc805f031a)) (q (w 0x2c40178081005a 0xb6003804f06ae 0x31420f84a314b9 0x2b341ed84110806) (w 0x23c1db858e805f 0x384143809100d6 0x28340e780290e22 0x36402e80670c92))) (q (q (w 0xbc04081150926 0x210c06a823f03fe 0xec00e802d10d6 0x145c21d800900de) (w 0x11741ab80b1000e 0x1e0058013009e 0x48a004c04f14d2 0x114403a800d0bbe)) (q (w 0x384149844b0052 0x22043bf88a10946 0x1e74429802b05be 0x24040845d0112) (w 0x4a40058013020e 0x261ab804f000e 0x21ac06a801710b9 0x4c21781070012)))) (q (q (q (w 0x13c00381290016 0x1bac01980ae8013 0x13c21d845d0276 0x27ea006c39f0172) (w 0xfac3d584a30bda 0x2494450819901c2 0x5e1a38603009e 0xb7c3cd843f0f4d)) (q (w 0x2040738319002e 0x13c0948357001a 0x1c004839f0172 0x17418c843e803b) (w 0x7c006808101ce 0x241cf80b9003a 0xd5c005800709d6 0xf5c4274007809e))) (q (q (w 0x2d2c007400990b6 0x13c00380d1142a 0x32c1eb8a16801b 0x1244004400d801a) (w 0x155a006c041001a 0x211450680bd12de 0x1c07c845d0592 0x20dc0658ae1009e)) (q (w 0x204027845d0112 0x2172006c00d06ae 0x4c006801d81a6 0x124400c400d8016) (w 0x1742498565002e 0x1a6411f8a0d106a 0x2c00983eb0946 0x1eac04c810b017a)))))))) (q (q (q (q (q (q (w 0x1c22e843b01f2 0x122006c00d009e 0x12743bf401789a2 0x1274033401990b6) (w 0x13c22e8089003e 0x20400b80190016 0x4a43b78179068e 0x11741ab800d09d6)) (q (w 0x1e027800701f2 0x4a4064800d800a 0x2c009804f020e 0x2104060880a802f) (w 0x3e4003800510b6 0x3441a4019809e 0x13c094802987ae 0x1441b402d8032))) (q (q (w 0x64094802d005f 0x20d200cc007009e 0x344628837088a 0x13c00b801908b2) (w 0x1540644017885e 0x1b200cc04f001a 0x259c28f82d70d6e 0x2fc05881a11016)) (q (w 0x372016c61b0aca 0x128c02989ab072a 0xb4c16b80230d6e 0x2c40d0880b0a3e) (w 0x3e42b280bf000e 0x15441b4031809e 0xce027800d0062 0xb841dc85851341)))) (q (q (q (w 0x20e441b880b05ae 0x640198459001a 0x2fc02780b10aca 0x2c009801d002e) (w 0x202c044896c802f 0xf5c044884a8033 0x216c094802e8067 0x5c003804f0066)) (q (w 0x5745e082e08067 0x228426084b901c6 0x215c16f888103fe 0x2c400c879d10a6) (w 0x2fc2b28017047e 0xb401840198066 0x5404d8022805b 0x215c002883709a2))) (q (q (w 0x3e4016881510a6 0x13c0198019028e 0x1600b8007085e 0x5e02784590051) (w 0x13c22c8007005d 0x4c00e8005002e 0x15443840058016 0x4a441a40179082)) (q (w 0x5e00b804e8033 0x13c07988f90031 0x3400b800d000e 0x187c2c0869e802f) (w 0x133432a8657004e 0x2da00cc0b10946 0x112c22682bd069a 0x2b424f80190126))))) (q (q (q (q (w 0xb7c05388a101c2 0x2c442087a70056 0x7c0028603009e 0x5c005800d12b2) (w 0x187c2c083e48033 0x2c459e86550cae 0x12e41a084bc803b 0x19dc36f801d0982)) (q (w 0x7fc45080e3015a 0x3cc00ec79905be 0x13c05880190252 0x8fc0028517000e) (w 0x344ac842f003e 0x231200cc0170016 0x5c00c8459003a 0x1428b804f0162))) (q (q (w 0x2844ac801f047e 0x66005842f001a 0x6400680571081 0x9441a401d809e) (w 0x270403e87368047 0x3c41a831f00e2 0x1c079804f0252 0x21c051807a801f)) (q (w 0x96307808b00ca 0x1cdc4e0831f1069 0x13842298421004a 0x180c50a800f069a) (w 0x5c00c80f9000a 0x74079804f0252 0x1dea007c00d000e 0x4a4079800f0046)))) (q (q (q (w 0x7c0508017003a 0x340058007009e 0x13040568c0a801f 0x5e16f88811142) (w 0x210c41c879912b2 0x217c00b40198162 0x256405887a310e6 0x34007801900aa)) (q (w 0x5e027800b0026 0x50c5cb841b16b9 0x5cc358867502f6 0x5410480c305ae) (w 0x5d406c87950932 0x145c003842f0162 0x256400b80bf000a 0x56007861b0aca))) (q (q (w 0x542a581710f3d 0x36406a4015801e 0x4c00b801510d6 0x3c00285170016) (w 0x20440238834800b 0x15c007800d000e 0x11da002c04f000a 0x14004809707ae)) (q (w 0x11dc1c3890c800f 0x38c2e383a30d7a 0x256449288a10caa 0x7fc16f80ff0966) (w 0x13c01a823f0162 0x1425382bb01da 0xe6a004c00b0026 0x1afc4078ab50536)))))) (q (q (q (q (w 0x27447c810d023e 0x16ac1698b4b0156 0x2834249829d0412 0x20b400384770c92) (w 0xc00284a701e2 0x1402780350012 0x13c01a84910016 0x140058061000a)) (q (w 0x2432003c00b0006 0xe8c35e83e7071a 0x281c00d80a516ce 0xac07f89251142) (w 0x8fc05881ff05be 0x20a40278035000e 0x4c419856512b2 0x27a004c00b000a))) (q (q (w 0xdd40e1806b03b6 0x11dc253400d800e 0x124c01a400f800a 0x3200ac005009e) (w 0x82416b806b07d2 0x3c3248a0d0186 0xd40038009002a 0x15944ac8829009e)) (q (w 0x2c00280131066 0x1402780350922 0x14030800b0006 0x1600580030016) (w 0x9dc139819b1529 0x1b343258270800f 0x443ab40098b96 0x14000400b800a)))) (w 0x36002827a8003 0xaca007c0050199 0x15800a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139100771573917),(1,991319),(2,53),(3,1819512527735062550),(4,69827243597862),(5,1753174),(6,2039993),(7,1243008891726479364),(8,1253428),(9,2089081),(10,1423205656064000028),(27,2072663),(30,1080947483117207649),(33,314474552821491683460169318430),(34,72543592862619678067015825),(37,6913040429),(38,16913268888),(40,5132053801287243386682336328007753),(45,572025877454987332),(48,123709420413014),(57,139648446742653),(59,139104395452573),(60,68726389776461),(63,136903559790678),(65,2040039),(66,16711024712),(70,4685950429614276337708),(74,819252),(84,10404368998033204142103),(86,1787965338030366724),(88,67),(90,477415648314703876),(93,16711753840),(99,15100739708),(109,2072801),(117,277332120254960645426268094510),(119,1015895),(126,968361341596360756),(135,2039910),(149,72846562322415717403254985),(164,1013429777355841695),(172,38388006967747942472499229),(176,21104029996760417836154294109888528428),(179,572025878931587117),(188,1085491219684466847),(193,136904298913844),(224,15034138720),(244,11879620740),(248,6912786494),(249,131956026753228),(257,563005483657961508),(285,122604070346783),(327,69823015378970),(329,1013431976446238921),(331,1013429227532918870),(341,17614339972784909714679224528248799298),(359,139100905775156),(368,37782842924017846845816876),(377,563012082606874644),(387,62129655521297),(389,1121514518205628468),(411,12684861492),(447,15053020595190753755202),(459,16712114228),(463,1040455223679312073),(478,16980090932),(481,16980549684),(487,17114832948),(557,1112492474402897972),(572,1112492474402644020),(582,139646433239127),(594,279807395833728110513388732462),(607,16912449588),(609,2150173131189928875084353894891550),(628,136905708339252),(649,9187491968584946090036),(836,3252501),(843,55528558739461),(845,3350811),(867,3350845),(881,14942340130748496445506),(882,14610298737421724516418),(1087,69827377741886),(1088,69827377741855),(1147,16912679009),(1176,10470228065),(1237,69827377872990),(1251,69826572509285),(1278,69827377872958),(1283,69825498669118),(1287,139104597016699),(1290,1139531116677685405),(1316,572025879736918076),(1321,69827176046639),(1325,59380406067205),(1359,972895723387936791),(1373,55530236723208),(1398,572019282331623525),(1440,123709488226505),(1442,55531914469412),(1454,314468809833471633322033012780),(1468,9408961008054606307512),(1539,572024230469533775),(1541,1783494179029631042),(1560,56631627538505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754818 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0xf0a00bc005072d 0x141de4019800a 0x7600282ce8037 0xc2a00fc00501f9) (w 0x141e74023800a 0x9e002845a804b 0x60a014c00508f1 0x14289402b800a)) (q (w 0xbe00284be805b 0xcda018c00509d1 0x140084033800a 0x1600280948023) (w 0x7c201ac0ad0169 0x2432a8277153e 0x3ac4d540098342 0xe624c84890986))) (q (q (w 0x207200ec01d141d 0x20ba016c755005a 0x4c3b4403b80fe 0x4447b40138eca) (w 0xb7c00e8654807f 0xa3a00ec0190966 0x1b1c00380150152 0x12941bf86e30d36)) (q (w 0x157c2ae808d140e 0xf418385830b02 0x1dc3b180450e4a 0x18c4002875f0162) (w 0x743a48001025e 0x160402840018022 0xfa424782ab095e 0x121403b8763138e)))) (q (q (q (w 0x28540008755063e 0x2c400e8749003e 0x6400280110ebe 0x44498803f0036) (w 0xb8402580388003 0x40088758802b 0x8c2a040018016 0x662fe80830062)) (q (w 0x6e24880ef0001 0x400d842f0381 0x2aec0108b448003 0x9c4139851b015a) (w 0x59c0b086e5048a 0x13044fe850100f2 0x6e16f887f0972 0x115409580090eb9))) (q (q (w 0x1a5c01a40098002 0x1b940dd819b14a6 0x7616f800501d6 0x74004801b0ea9) (w 0x128c26084b90af6 0x2c416f888113fa 0x1d8c24c861b0ebe 0x2c0088001018e)) (q (w 0xb5c00a4009800a 0xc7c021805b05ba 0x243a481790eaa 0x1400580b109d6) (w 0x406387630ebe 0x18400040098022 0x6e0088748802b 0x2200ec0110ebd))))) (q (q (q (q (w 0x443b2401f8006 0xb200fc01f0043 0x408780bb1862 0x7c3028009000a) (w 0x7e22a82968013 0xba011c9c70011 0x6a016c00101b6 0x7cc0a482930476)) (q (w 0x443ae8b41073e 0x242d28001003e 0x2940034001805a 0x296c0c4800f16ba) (w 0x443aa82f30406 0x302c37186890002 0x740ac84990912 0x156c6038aed0162))) (q (q (w 0xb40028a490c36 0x1e00a80018012 0x209400380230075 0x601080030002) (w 0x2400289c7021d 0x443b440018002 0x443aa40038002 0x16940428012800f)) (q (w 0x26008800106ae 0x3e00880010025 0x3400480190015 0x42468009801e) (w 0x9c01481e8802b 0x18440398033060a 0x5c00a884308c2 0x24077800f001a)))) (q (q (w 0x23dc0e040158002 0x2de40048037085e 0x3c0068017002a 0x9402640098022) (w 0x2a001c0110006 0x1c087802b1862 0xc00480050026 0x10022)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h20 h27 h28 h32 h42 h44 h46 h52 h58 h59 h64 h80 h96 h106 h114 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4096,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),Z2048,(R u121 Z3037 121)⟩,⟨Z291,(R (R Z1444 u84 84) u91 91),(R u101 Z2322 101),Z3375⟩,⟨Z601,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u57 Z2490 57),Z3767⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z2814,Z3955⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R u57 Z3118 57)⟩,⟨(R Z404 u80 80),Z1507,(R u46 Z2353 46),Z3471⟩,⟨Z648,(R u42 Z1727 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3871⟩,⟨(R u27 (R u20 Z945 20) 27),(R u46 (R u37 Z1913 37) 46),Z2855,Z3976⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),Z2202,(R (R Z3208 u110 110) u128 128)⟩,⟨(R u42 Z466 42),(R u96 Z1538 96),Z2402,Z3599⟩,⟨(R (R Z720 u80 80) u110 110),Z1791,(R (R Z2696 u84 84) u114 114),Z3915⟩,⟨(R u21 Z1050 21),(R u37 Z1973 37),(R Z2909 u128 128),Z4010⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4155,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1337,Z2266,(R Z3260 u128 128)⟩,⟨Z512,(R Z1577 u32 32),Z2426,Z3661⟩,⟨(R Z773 u80 80),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2767,(R Z3935 u12 12)⟩,⟨(R u21 Z1083 21),Z2019,(R u121 Z2936 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),Z2052,Z3094⟩,⟨Z334,(R u21 Z1456 21),(R u46 (R u42 Z2335 42) 46),Z3415⟩,⟨(R Z612 u80 80),(R u37 (R u1 Z1666 1) 37),Z2551,Z3810⟩,⟨(R u20 Z896 20),(R u101 Z1894 101),Z2826,Z3959⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4127,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z1194 20),(R u46 (R u42 Z2124 42) 46),(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),Z1519,Z2387,Z3491⟩,⟨(R Z668 u69 69),(R (R Z1762 u106 106) u114 114),Z2640,Z3897⟩,⟨(R (R Z983 u84 84) u91 91),(R u101 Z1935 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3980⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4143 u114 114),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1268 121),Z2217,Z3225⟩,⟨(R u42 Z478 42),(R u96 Z1542 96),Z2411,Z3610⟩,⟨Z729,Z1800,(R u37 (R u21 Z2710 21) 37),(R Z3919 u12 12)⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u57 Z2924 57),Z4016⟩⟩,⟨⟨⟨Z176,Z4159,Z176,Z176⟩,(R u27 Z1352 27),(R Z2270 u106 106),Z3317⟩,⟨(R u27 Z529 27),(R u96 Z1588 96),Z2432,Z3668⟩,⟨Z781,Z1854,Z2771,(R Z3939 u12 12)⟩,⟨(R u85 Z1103 85),Z2028,(R u121 Z2940 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4105,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1157 85),Z2056,(R Z3101 u128 128)⟩,⟨(R Z352 u69 69),(R u85 Z1475 85),(R u46 (R u42 Z2341 42) 46),Z3427⟩,⟨(R Z617 u80 80),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩,⟨Z901,(R u101 Z1901 101),Z2837,Z3967⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4131,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1216 96),Z2188,Z3158⟩,⟨(R u65 Z437 65),(R Z1524 u32 32),Z2391,Z3521⟩,⟨(R u46 Z678 46),Z1771,Z2644,Z3905⟩,⟨(R u20 Z1001 20),Z1958,(R (R (R Z2885 u52 52) u64 64) u184 184),Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4147 u114 114),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1296,Z2221,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z488,Z1546,Z2415,Z3635⟩,⟨Z743,Z1813,(R u101 (R u85 Z2736 85) 101),(R Z3926 u12 12)⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u57 Z2928 57),Z4040⟩⟩,⟨⟨⟨Z185,Z4163,Z185,Z185⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2276,Z3322⟩,⟨(R Z534 u12 12),(R Z1605 u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3696⟩,⟨(R (R Z800 u12 12) u32 32),Z1869,Z2794,Z3944⟩,⟨(R u85 Z1108 85),Z2032,(R u121 Z2945 121),(R Z4087 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4109,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1167 85),(R u57 (R u42 Z2067 42) 57),Z3105⟩,⟨Z385,(R u85 Z1493 85),(R u46 (R u42 Z2346 42) 46),Z3447⟩,⟨(R Z640 u5 5),Z1712,Z2606,Z3854⟩,⟨Z936,(R u46 (R u37 Z1907 37) 46),Z2841,Z3972⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u96 Z1228 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),(R u96 Z1530 96),Z2398,Z3545⟩,⟨(R u46 Z689 46),Z1782,Z2679,(R Z3910 u114 114)⟩,⟨(R (R (R (R u20 Z1015 20) u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2898,(R Z4002 u114 114)⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2256,(R (R Z3237 u59 59) u191 191)⟩,⟨Z499,Z1569,Z2420,Z3644⟩,⟨Z765,Z1822,Z2753,(R Z3931 u12 12)⟩,⟨(R u21 Z1077 21),Z2009,(R u121 Z2932 121),Z4044⟩⟩,⟨⟨⟨Z286,Z4167,Z286,Z286⟩,(R u96 Z1432 96),(R u37 Z2296 37),Z3328⟩,⟨Z545,(R u96 Z1643 96),(R (R (R Z2485 u80 80) u110 110) u128 128),Z3752⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),(R Z2804 u114 114),Z3951⟩,⟨(R u85 Z1112 85),Z2043,(R u121 Z3026 121),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4097,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1140 21),Z2049,(R u121 Z3039 121)⟩,⟨(R Z326 u5 5),Z1447,(R Z2325 u110 110),Z3384⟩,⟨Z606,(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2511,Z3769⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2815,Z3956⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4124,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R u121 Z2109 121),Z3129⟩,⟨(R Z405 u80 80),Z1510,Z2382,Z3473⟩,⟨Z651,(R u42 Z1729 42),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3872⟩,⟨(R u20 Z946 20),(R u46 (R u37 Z1914 37) 46),Z2856,Z3977⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1245 57),Z2203,(R Z3209 u110 110)⟩,⟨(R u42 Z469 42),(R u96 Z1539 96),Z2404,Z3601⟩,⟨(R (R Z721 u80 80) u110 110),Z1796,(R (R Z2697 u84 84) u114 114),Z3916⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R Z2910 u128 128),Z4012⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4156,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1338,Z2267,(R Z3261 u128 128)⟩,⟨(R u27 Z524 27),(R u96 Z1582 96),Z2427,Z3663⟩,⟨(R Z774 u80 80),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2768,(R Z3936 u12 12)⟩,⟨(R u21 Z1084 21),Z2022,(R u121 Z2937 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4101,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),Z2053,Z3098⟩,⟨Z335,(R u21 Z1462 21),(R u46 (R u42 Z2336 42) 46),Z3420⟩,⟨(R Z613 u80 80),(R u37 (R u1 Z1672 1) 37),Z2560,Z3813⟩,⟨(R u20 Z897 20),(R u101 Z1895 101),Z2829,Z3960⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u20 Z1195 20),(R u46 (R u42 Z2135 42) 46),(R u121 Z3143 121)⟩,⟨(R u1 Z420 1),Z1520,Z2388,Z3495⟩,⟨(R Z669 u69 69),(R (R Z1763 u106 106) u114 114),Z2641,Z3899⟩,⟨(R u20 Z990 20),(R u101 Z1937 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3983⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4144 u114 114),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1271 121),Z2218,Z3226⟩,⟨(R u42 Z479 42),Z1543,Z2412,Z3612⟩,⟨Z730,Z1801,(R u37 (R u21 Z2716 21) 37),(R Z3920 u12 12)⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),(R u57 Z2925 57),Z4036⟩⟩,⟨⟨⟨Z178,Z4160,Z178,Z178⟩,(R u27 Z1353 27),(R Z2271 u106 106),Z3318⟩,⟨Z530,(R u96 Z1589 96),Z2435,Z3670⟩,⟨Z786,Z1865,Z2777,Z3940⟩,⟨(R u85 Z1104 85),Z2029,(R u121 Z2941 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4106 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1158 85),Z2057,Z3102⟩,⟨Z353,(R u85 Z1481 85),(R u46 (R u42 Z2342 42) 46),Z3441⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R (R Z2566 u58 58) u178 178),Z3823⟩,⟨Z903,(R u101 (R Z1904 u69 69) 101),Z2838,Z3968⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4132,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1217 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u46 Z3166 46)⟩,⟨(R u65 Z441 65),(R Z1526 u32 32),Z2392,Z3522⟩,⟨(R u46 Z680 46),Z1772,Z2645,Z3906⟩,⟨(R (R (R (R u20 Z1011 20) u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2889,Z3994⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1305,Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z491,Z1553,Z2416,Z3637⟩,⟨(R Z747 u143 143),Z1814,(R u101 (R u85 Z2742 85) 101),(R Z3927 u12 12)⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4041⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4164,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u46 (R u37 Z2278 37) 46),Z3323⟩,⟨Z539,(R u96 Z1633 96),(R (R Z2482 u110 110) u128 128),Z3742⟩,⟨(R (R Z802 u12 12) u32 32),Z1870,Z2795,Z3947⟩,⟨(R u85 Z1109 85),Z2033,(R u121 Z2973 121),(R Z4088 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4110,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1168 85),(R u57 (R u42 Z2070 42) 57),(R u57 Z3106 57)⟩,⟨(R Z400 u80 80),Z1496,(R u46 (R u42 Z2347 42) 46),Z3449⟩,⟨(R Z644 u5 5),(R u42 Z1723 42),Z2613,Z3866⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1908 37),Z2849,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1231 u84 84),(R (R Z2196 u59 59) u171 171),(R (R Z3205 u110 110) u128 128)⟩,⟨Z455,Z1532,Z2399,Z3547⟩,⟨(R u46 Z690 46),Z1785,Z2681,Z3911⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),Z2904,Z4004⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4152,(R u20 Z147 20),(R u20 Z147 20)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2257,Z3257⟩,⟨Z502,(R u27 Z1570 27),Z2421,Z3645⟩,⟨Z766,Z1825,Z2764,(R (R Z3932 u12 12) u114 114)⟩,⟨(R u21 Z1078 21),Z2011,(R u121 Z2933 121),Z4045⟩⟩,⟨⟨Z287,(R u96 Z1433 96),(R u101 Z2313 101),Z3351⟩,⟨Z547,(R u96 (R Z1653 u80 80) 96),(R (R Z2486 u80 80) u128 128),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1880 37),Z2806,Z3952⟩,⟨Z1129,Z2044,(R u121 Z3027 121),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1141 21),Z2050,Z3052⟩,⟨Z331,(R u21 Z1449 21),(R u46 (R u42 Z2330 42) 46),Z3385⟩,⟨Z607,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2547,Z3773⟩,⟨Z883,(R u101 Z1891 101),Z2823,Z3957⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4125 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z1188 20),(R Z2112 u106 106),(R u121 Z3132 121)⟩,⟨(R u1 Z408 1),Z1517,Z2383,Z3488⟩,⟨Z654,(R u42 Z1732 42),Z2630,(R Z3895 u12 12)⟩,⟨(R u27 Z954 27),(R u101 Z1932 101),Z2859,Z3978⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4141 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2205,(R (R Z3210 u110 110) u128 128)⟩,⟨Z476,(R u96 Z1540 96),Z2406,Z3602⟩,⟨(R (R Z723 u80 80) u110 110),Z1797,(R (R Z2699 u84 84) u114 114),Z3917⟩,⟨(R u85 Z1060 85),(R Z1983 u167 167),(R Z2911 u128 128),Z4013⟩⟩,⟨⟨⟨Z172,Z4157,Z172,Z172⟩,Z1339,Z2268,(R Z3262 u128 128)⟩,⟨Z525,(R u96 Z1583 96),Z2428,Z3665⟩,⟨(R Z775 u80 80),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2769,(R Z3937 u12 12)⟩,⟨(R u21 Z1085 21),Z2023,(R u121 Z2938 121),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1154 u151 151),Z2054,(R Z3099 u128 128)⟩,⟨Z346,(R u21 Z1467 21),(R u46 Z2339 46),Z3424⟩,⟨(R Z614 u80 80),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3817⟩,⟨(R u20 Z898 20),(R u101 Z1896 101),Z2830,Z3962⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u20 Z1201 20),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R Z429 u137 137),(R Z1521 u32 32),Z2389,Z3517⟩,⟨(R Z670 u69 69),Z1765,Z2642,Z3901⟩,⟨(R u20 Z992 20),(R u101 Z1938 101),(R (R Z2882 u52 52) u184 184),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4145 u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1282 u91 91),Z2219,Z3227⟩,⟨(R Z480 u12 12),Z1544,Z2413,Z3613⟩,⟨Z731,Z1808,(R u37 (R u21 Z2719 21) 37),(R Z3921 u12 12)⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z2926 57),Z4037⟩⟩,⟨⟨⟨Z180,Z4161,Z180,Z180⟩,(R u27 Z1355 27),(R Z2273 u106 106),Z3319⟩,⟨(R u27 Z531 27),Z1595,(R u46 Z2437 46),Z3689⟩,⟨Z792,Z1866,Z2778,Z3941⟩,⟨(R u85 Z1106 85),Z2030,(R u121 Z2942 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1159 85),Z2058,(R Z3103 u128 128)⟩,⟨(R Z375 u136 136),(R u85 Z1487 85),(R u46 Z2343 46),Z3443⟩,⟨Z619,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3824⟩,⟨Z908,Z1905,Z2839,Z3969⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4133 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1222 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u46 Z3168 46)⟩,⟨(R u65 Z443 65),(R u96 Z1527 96),Z2394,Z3524⟩,⟨(R u46 Z681 46),Z1773,Z2646,Z3908⟩,⟨(R (R (R (R u20 Z1013 20) u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2892,Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2254,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z496,(R u27 Z1565 27),Z2417,Z3639⟩,⟨(R Z748 u143 143),Z1817,(R u101 (R u85 Z2745 85) 101),(R Z3928 u12 12)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1999 101),(R u121 Z2930 121),(R Z4042 u114 114)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4165,(R Z272 u5 5),(R Z272 u5 5)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u46 (R u37 Z2284 37) 46),Z3325⟩,⟨Z542,(R u96 Z1634 96),(R (R Z2483 u80 80) u110 110),Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1873 37),Z2799,Z3948⟩,⟨(R u85 Z1110 85),Z2035,(R u121 Z2976 121),Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,(R u85 Z1169 85),(R u57 (R u42 Z2074 42) 57),(R u57 Z3112 57)⟩,⟨(R Z401 u80 80),Z1500,(R u46 (R u42 Z2348 42) 46),Z3469⟩,⟨Z645,Z1724,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3868⟩,⟨(R u20 Z943 20),(R u46 (R u37 Z1910 37) 46),Z2850,Z3974⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4137,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,Z2198,(R Z3206 u128 128)⟩,⟨Z459,Z1536,Z2400,Z3548⟩,⟨(R Z692 u142 142),Z1787,Z2690,Z3913⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),(R Z2906 u128 128),Z4007⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4153,(R u20 Z151 20),(R u20 Z151 20)⟩,Z1335,Z2258,(R Z3258 u128 128)⟩,⟨(R Z507 u106 106),(R u27 Z1571 27),Z2424,Z3649⟩,⟨(R Z771 u80 80),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2765,(R Z3933 u12 12)⟩,⟨(R u21 Z1080 21),Z2016,(R u121 Z2934 121),Z4046⟩⟩,⟨⟨Z288,Z1436,(R u101 Z2317 101),Z3352⟩,⟨Z551,(R (R u96 Z1654 96) u128 128),(R (R (R Z2487 u80 80) u110 110) u128 128),Z3757⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),Z2811,(R Z3953 u114 114)⟩,⟨(R u21 Z1130 21),Z2045,(R u121 Z3028 121),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4099,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1142 21),Z2051,Z3092⟩,⟨Z333,(R u21 Z1452 21),(R u46 Z2332 46),Z3412⟩,⟨Z611,Z1659,Z2548,Z3774⟩,⟨(R u20 Z894 20),(R u101 Z1892 101),Z2824,Z3958⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4126,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z1189 20),(R u46 (R u42 Z2122 42) 46),(R u121 Z3137 121)⟩,⟨(R u1 Z414 1),Z1518,Z2385,Z3489⟩,⟨(R Z666 u69 69),Z1735,Z2639,Z3896⟩,⟨(R u27 Z956 27),(R u101 Z1934 101),Z2875,Z3979⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4142 u114 114),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2214,Z3211⟩,⟨(R u42 Z477 42),(R u96 Z1541 96),Z2409,Z3604⟩,⟨Z724,Z1799,Z2700,(R Z3918 u12 12)⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u57 Z2923 57),Z4014⟩⟩,⟨⟨⟨Z174,Z4158,Z174,Z174⟩,Z1340,Z2269,Z3263⟩,⟨(R u27 Z528 27),(R u96 Z1587 96),Z2429,Z3666⟩,⟨Z779,Z1852,Z2770,(R Z3938 u12 12)⟩,⟨(R Z1102 u150 150),Z2025,(R u121 Z2939 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1156 85),Z2055,(R Z3100 u128 128)⟩,⟨(R Z349 u69 69),(R Z1470 u157 157),(R u46 (R u42 Z2340 42) 46),Z3425⟩,⟨(R Z616 u80 80),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩,⟨(R u20 Z899 20),(R u101 Z1898 101),Z2832,Z3964⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1206 u32 32),Z2170,Z3155⟩,⟨(R u65 Z434 65),(R Z1523 u32 32),Z2390,Z3519⟩,⟨Z671,Z1770,Z2643,Z3904⟩,⟨(R u20 Z995 20),(R u101 Z1941 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4146 u114 114),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,Z2220,Z3231⟩,⟨Z486,Z1545,Z2414,Z3632⟩,⟨Z740,Z1811,(R u37 (R u21 Z2720 21) 37),(R Z3923 u12 12)⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z2927 57),Z4038⟩⟩,⟨⟨⟨Z182,Z4162,Z182,Z182⟩,(R u27 Z1358 27),(R Z2275 u106 106),Z3321⟩,⟨(R u27 Z532 27),Z1599,(R u46 Z2439 46),Z3690⟩,⟨(R (R Z798 u12 12) u32 32),Z1868,Z2793,Z3942⟩,⟨(R u85 Z1107 85),Z2031,(R u121 Z2943 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1166 85),Z2064,(R Z3104 u128 128)⟩,⟨(R Z377 u136 136),(R u85 Z1490 85),(R u46 Z2345 46),Z3446⟩,⟨Z621,(R u101 (R u65 Z1704 65) 101),Z2594,Z3825⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1906 37),Z2840,Z3971⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4134,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1223 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u46 Z3178 46)⟩,⟨(R u65 Z449 65),(R u96 Z1529 96),Z2395,Z3525⟩,⟨(R u46 Z684 46),Z1774,Z2678,Z3909⟩,⟨(R (R (R (R u20 Z1014 20) u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2897,Z4000⟩⟩,⟨⟨⟨Z139,Z4150,Z139,Z139⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2255,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z497,(R u27 Z1566 27),Z2418,Z3641⟩,⟨Z763,Z1818,(R u101 (R u85 Z2746 85) 101),(R Z3930 u12 12)⟩,⟨Z1076,(R u101 Z2000 101),(R u121 Z2931 121),Z4043⟩⟩,⟨⟨⟨Z284,Z4166,Z284,Z284⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u46 (R u37 Z2285 37) 46),Z3327⟩,⟨Z543,(R u96 Z1637 96),(R (R (R Z2484 u80 80) u110 110) u128 128),Z3749⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R Z2802 u114 114),Z3949⟩,⟨(R u85 Z1111 85),Z2042,(R u121 Z2979 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4112,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R u57 Z3117 57)⟩,⟨(R Z403 u80 80),Z1506,(R u46 Z2349 46),Z3470⟩,⟨Z647,(R u42 Z1726 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3870⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1911 37),Z2851,Z3975⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 (R u27 Z1239 27) 57),Z2201,(R (R Z3207 u110 110) u128 128)⟩,⟨Z465,(R u96 Z1537 96),Z2401,Z3598⟩,⟨(R (R Z719 u80 80) u110 110),Z1788,(R (R Z2695 u84 84) u114 114),Z3914⟩,⟨(R u21 Z1048 21),(R u37 Z1972 37),(R Z2907 u128 128),Z4008⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4154,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1336,Z2259,(R Z3259 u128 128)⟩,⟨(R Z510 u106 106),(R u27 Z1572 27),Z2425,Z3651⟩,⟨(R Z772 u80 80),(R (R Z1841 u52 52) u164 164),Z2766,(R Z3934 u12 12)⟩,⟨(R u21 Z1081 21),Z2017,(R u121 Z2935 121),Z4047⟩⟩,⟨⟨Z289,(R u96 Z1439 96),(R u101 Z2320 101),Z3372⟩,⟨(R Z564 u91 91),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2488,Z3765⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2812,Z3954⟩,⟨(R u21 Z1131 21),Z2046,(R u121 Z3036 121),Z4095⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
