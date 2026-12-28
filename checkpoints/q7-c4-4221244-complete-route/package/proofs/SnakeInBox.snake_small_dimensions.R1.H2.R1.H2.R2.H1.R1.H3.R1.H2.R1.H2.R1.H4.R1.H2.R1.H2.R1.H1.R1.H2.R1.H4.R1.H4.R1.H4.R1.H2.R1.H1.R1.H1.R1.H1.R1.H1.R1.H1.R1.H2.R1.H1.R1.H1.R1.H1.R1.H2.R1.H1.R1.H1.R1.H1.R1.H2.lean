import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2080910 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435915366) (lf 57349) (lf 57349)) (lf 35737416622121) (lf 1108003719927611542) (lf 141304224555201)) (node (lf 1543675923) (lf 105565532782744) (lf 9003056068993060733092) (lf 3244351)) (node (lf 1286297) (lf 1630403) (lf 68726792429613) (lf 125353990062096)) (node (lf 26940786663433) (lf 7315628109) (lf 2056437) (lf 13087703092))) (node (node (lf 2483200005) (lf 132503030849681) (lf 68725718605909) (lf 3178773)) (node (lf 46732801122309) (lf 68723839311931) (lf 9076870068535266394310) (lf 3342667)) (node (lf 15100747921) (lf 5839118407) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 16980549813) (lf 15435874358))) (node (node (lf 11208302727) (lf 12148170899) (lf 1135028616763637916) (lf 3178789)) (node (lf 47832446984199) (lf 106115557138589) (lf 7584161893) (lf 3162467)) (node (lf 88255274414894044026257412) (lf 7047012421) (lf 16040714415) (lf 1278059)) (node (lf 4094042157) (lf 7583965201) (lf 68727732019293) (lf 14362894422))) (node (node (lf 79790579942186610048679940) (lf 9002857884217955877012) (lf 1859683) (lf 3309867)) (node (lf 1677885448) (lf 12953575611) (lf 1925227) (lf 3252619)) (node (lf 30239321546759) (lf 1695949) (lf 132507057660081) (lf 16912449571)) (node (lf 7449485359) (lf 51132995624981) (lf 9335178535360133824700) (lf 126458199326806)))) (node (node (node (node (lf 286739) (lf 16107044971) (lf 286739) (lf 286739)) (lf 35737416605737) (lf 1794139) (lf 3195139)) (node (lf 1812127763) (lf 8254890043) (lf 61029808365607) (lf 3227973)) (node (lf 1253521) (lf 5704884293) (lf 139104396091621) (lf 138548129792016)) (node (lf 468396903785332744) (lf 14832738501) (lf 2056439) (lf 125356405981236))) (node (node (lf 13221568645) (lf 132503030833297) (lf 68725718556749) (lf 3293461)) (node (lf 99516071190675) (lf 68723839311917) (lf 9076870067985174806694) (lf 3342673)) (node (lf 417827) (lf 5839052807) (lf 62129856700463) (lf 138548666662936)) (node (lf 483375) (lf 16040714439) (lf 16577781975) (lf 16912449590))) (node (node (lf 7305658333200028598407) (lf 29140480991253) (lf 1576312652513886286) (lf 3309861)) (node (lf 10268893331) (lf 103915996946589) (lf 7047258153) (lf 3178861)) (node (lf 99517145063557) (lf 7047094341) (lf 62129856946225) (lf 11274616867)) (node (lf 7315365933) (lf 132506252353741) (lf 68727664902236) (lf 16107724912))) (node (node (lf 92919001325701) (lf 30239992635415) (lf 1876069) (lf 3260721)) (node (lf 155037179789339) (lf 1564847) (lf 1007723) (lf 3342715)) (node (lf 56628540137479) (lf 1695939) (lf 8892402629997261095088) (lf 13087604776)) (node (lf 4228243471) (lf 46734747664404) (lf 140754267586750) (lf 138552827412566)))) (node (node (node (node (lf 1597575) (lf 138554572243056) (lf 1597575) (lf 1597575)) (lf 35737416572945) (lf 6241869851) (lf 3293443)) (node (lf 7748434236364146507923) (lf 3959840795) (lf 495453140528414758) (lf 3227975)) (node (lf 1843345) (lf 6778560517) (lf 139104396091565) (lf 98966247473176)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 2056419) (lf 131953475846196))) (node (node (lf 13221798021) (lf 1466419) (lf 123709890977949) (lf 3227927)) (node (lf 99516339626117) (lf 11658900734477227950124) (lf 57731273498665) (lf 3293533)) (node (lf 55528357437477) (lf 56630687883271) (lf 16175194343) (lf 1278006)) (node (lf 1433773) (lf 5436465169) (lf 8255135803) (lf 123158187999296))) (node (node (lf 2751537159) (lf 29140413874196) (lf 53332690051153) (lf 3227943)) (node (lf 118207768879239) (lf 1564735) (lf 860201) (lf 3309933)) (node (lf 125906229502117) (lf 57179302821896) (lf 508967238281003088) (lf 1597475)) (node (lf 15906250925) (lf 1728595) (lf 68726725247036) (lf 15301640276))) (node (node (lf 95118293049477) (lf 30239925518358) (lf 59930162274341) (lf 3309875)) (node (lf 102814874558611) (lf 35738289143856) (lf 2056427) (lf 92368640737296)) (node (lf 96218610196615) (lf 1925339) (lf 1007715) (lf 125355600674856)) (node (lf 12819243183) (lf 51682885648454) (lf 17249050865) (lf 15772418144)))) (node (node (node (lf 1409359877) (lf 91882494582086001678942224) (lf 1126020867820241050) (lf 3211529)) (node (lf 46732801122323) (lf 12819325083) (lf 128108608643271) (lf 3195211)) (node (lf 15100780697) (lf 125907840311429) (lf 130307497500845) (lf 10201235480)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 1859763) (lf 688182))) (node (node (lf 4764803079) (lf 3959873587) (lf 139103322218653) (lf 3195163)) (node (lf 30238247673863) (lf 103916399665309) (lf 860263) (lf 3277151)) (node (lf 55528894341157) (lf 127008023044231) (lf 16175194287) (lf 14362574934)) (node (lf 1925307) (lf 62128917192781) (lf 16980598971) (lf 15772155968))) (node (node (lf 22541666230281) (lf 6936804533563976614036) (lf 6510313552) (lf 3162411)) (node (lf 13745439023113) (lf 1432179870104240182) (lf 132506789388457) (lf 3244399)) (node (lf 1368103) (lf 745549) (lf 508966138500743216) (lf 15301640227)) (node (lf 8707709976289488437388) (lf 6107619411) (lf 9445872513900345131228) (lf 16107044948))) (node (node (lf 11745222791) (lf 101716973658265) (lf 486445941139210276) (lf 3309885)) (node (lf 1269911) (lf 4362567728) (lf 62129722662957) (lf 13087408144)) (node (lf 126455515504774) (lf 6241787981) (lf 811059) (lf 131952670539816)) (node (lf 16040583343) (lf 1108004270019068102) (lf 17248952513) (lf 15301697636))))) (node (node (node (node (node (lf 155653) (lf 15772467302) (lf 155653) (lf 155653)) (lf 26941189333009) (lf 123709622509721) (lf 1157563658807279808)) (node (lf 1812111379) (lf 1531963) (lf 9003074083391570215076) (lf 3277119)) (node (lf 1286289) (lf 1728707) (lf 110016382146554406048989228) (lf 126453501706256)) (node (lf 26940786647049) (lf 14027432133) (lf 2007267) (lf 12080283700))) (node (node (lf 4630683653) (lf 97318390276241) (lf 53332555767885) (lf 3195157)) (node (lf 10182836929063844724740) (lf 68723570860085) (lf 9076870068535266394278) (lf 3178833)) (node (lf 15101075609) (lf 6912860231) (lf 1957999) (lf 10201423896)) (node (lf 385069) (lf 6375989263) (lf 16443547829) (lf 876598))) (node (node (lf 11208417415) (lf 12550824083) (lf 1135030266232406172) (lf 3195173)) (node (lf 10256632912558071889926) (lf 139101174472885) (lf 62129454227497) (lf 3228003)) (node (lf 99517413531813) (lf 4765294601) (lf 8855513644349823500462) (lf 1925276)) (node (lf 7315267629) (lf 62128917192721) (lf 68727732019261) (lf 15033983072))) (node (node (lf 92918464454791) (lf 9002857885867424645268) (lf 6913040483) (lf 3326251)) (node (lf 14564139161) (lf 12953575599) (lf 893035) (lf 3187075)) (node (lf 56628540153895) (lf 1679555) (lf 141303419314353) (lf 98967321215016)) (node (lf 4228243495) (lf 51132995510293) (lf 9445872510601273245884) (lf 14362173526)))) (node (node (node (node (lf 1161947396767268868) (lf 16108052592) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 26941055115281) (lf 6376104027) (lf 3227907)) (node (lf 3422740499) (lf 4228341811) (lf 56631493189671) (lf 3293509)) (node (lf 1581209) (lf 6778626117) (lf 132507057823949) (lf 10470227992)) (node (lf 468400752277372936) (lf 15906480325) (lf 2023651) (lf 126455917625396))) (node (node (lf 13221601413) (lf 132504104607913) (lf 12839492374438441861196) (lf 3326229)) (node (lf 99516339626131) (lf 68723570810925) (lf 1908841) (lf 3178845)) (node (lf 811043) (lf 6912794631) (lf 13503521126143666995278) (lf 1277987)) (node (lf 876591) (lf 1712209) (lf 2056315) (lf 13087801408))) (node (node (lf 1122313) (lf 33538661720085) (lf 1576312652513853518) (lf 3326245)) (node (lf 118207768879251) (lf 139100905971885) (lf 925801) (lf 3195245)) (node (lf 125906229469349) (lf 5436383241) (lf 62129856716849) (lf 12080021539)) (node (lf 11879686309) (lf 132505178579089) (lf 68727664902204) (lf 16913031292))) (node (node (lf 92919001391241) (lf 34638307581975) (lf 59930162520133) (lf 3162419)) (node (lf 10537361555) (lf 1581121) (lf 1941739) (lf 83572547584016)) (node (lf 88858040197222780681601030) (lf 1794255) (lf 9445818464107209818288) (lf 11274977320)) (node (lf 7449600047) (lf 50583239688212) (lf 140754267521214) (lf 125359358771296)))) (node (node (node (lf 1597587) (lf 62126769446953) (lf 6376087635) (lf 3318163)) (node (lf 1220629) (lf 4501284810151336230938) (lf 468430992672604198) (lf 3293511)) (node (lf 1843393) (lf 55531042086981) (lf 132507057627309) (lf 10200989720)) (node (lf 128104984289445) (lf 1695823) (lf 2056403) (lf 138550545711156))) (node (node (lf 1105927) (lf 3691421747) (lf 139103053766813) (lf 3277079)) (node (lf 1237015) (lf 11658900736126696718380) (lf 7584161895) (lf 3342685)) (node (lf 29139809902597) (lf 12027736550504854511622) (lf 132507192058063) (lf 12886179904)) (node (lf 1925293) (lf 62128917192783) (lf 13946297033705294348346) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 32988905898004) (lf 53332622934096) (lf 3260711)) (node (lf 14429642899) (lf 35738356244535) (lf 132506789404901) (lf 3342701)) (node (lf 125906229436549) (lf 57179973926920) (lf 508967238281003056) (lf 688163)) (node (lf 12684992677) (lf 5839167571) (lf 141304224719037) (lf 15435874388))) (node (node (lf 112711552966797) (lf 34088551759894) (lf 486445941139456068) (lf 3178813)) (node (lf 120409073885339) (lf 4362584124) (lf 1941613) (lf 98965710602256)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 1007699) (lf 126455112319016)) (node (lf 12819226791) (lf 51682885648406) (lf 17249050849) (lf 131956428636256)))) (node (node (node (lf 2483101701) (lf 91882494649641645491191824) (lf 1810525) (lf 3178765)) (node (lf 29138736029701) (lf 9224227824150620029082) (lf 131407277777095) (lf 3244363)) (node (lf 12953297041) (lf 112163408068740) (lf 139104127393965) (lf 117657945423896)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 1728691) (lf 14362001462))) (node (node (lf 2617434119) (lf 3691405331) (lf 139103053652125) (lf 3277083)) (node (lf 47830433718279) (lf 139100906021045) (lf 7047274537) (lf 3293535)) (node (lf 55528894275589) (lf 963883583311200390) (lf 132507191861423) (lf 15033663584)) (node (lf 128655344124076) (lf 53331750395921) (lf 2056411) (lf 131954281152576))) (node (node (lf 1677860873) (lf 9002857885867424759972) (lf 15101305049) (lf 3195179)) (node (lf 1677901844) (lf 1432179870104240174) (lf 128108541542568) (lf 3285391)) (node (lf 30239724216359) (lf 745551) (lf 141303419363565) (lf 15435874339)) (node (lf 1433647) (lf 5839151123) (lf 9445872513900345131196) (lf 16912449620))) (node (node (lf 13892968591) (lf 106115288604825) (lf 9003074085041039229124) (lf 3326269)) (node (lf 1269903) (lf 17248559281) (lf 68727060930637) (lf 9664364560)) (node (lf 1384489) (lf 7315529805) (lf 679987) (lf 138549740404776)) (node (lf 16040452239) (lf 972895731106496662) (lf 17248821441) (lf 15772450916))))) (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 62125695688745) (lf 14564376728) (lf 3162371)) (node (lf 3422724115) (lf 4228358203) (lf 9003074085041038983332) (lf 3326271)) (node (lf 1581213) (lf 1859779) (lf 110016824881924623630434348) (lf 15771762704)) (node (lf 57727649128485) (lf 14832771277) (lf 2007251) (lf 117659824472116))) (node (node (lf 4630814725) (lf 132503030833321) (lf 68725987057749) (lf 3227925)) (node (lf 10182981044251920580612) (lf 35738221977645) (lf 9076843046387410583718) (lf 3211601)) (node (lf 303139) (lf 5302181895) (lf 62129856897103) (lf 15771828248)) (node (lf 483373) (lf 14027448519) (lf 2023655) (lf 1925174))) (node (node (lf 13355901063) (lf 1482805) (lf 53332690034775) (lf 3227941)) (node (lf 10256777027746147745798) (lf 139101174472877) (lf 860261) (lf 3309923)) (node (lf 95119098552453) (lf 5436399625) (lf 1974385) (lf 16107405424)) (node (lf 4094009381) (lf 101553901350691461298487312) (lf 68727731888189) (lf 15302418532))) (node (node (lf 92919001325703) (lf 34638307680295) (lf 13060772241828668530722) (lf 3178801)) (node (lf 155035032051730) (lf 1581247) (lf 909419) (lf 3219847)) (node (lf 56627600613383) (lf 1794253) (lf 9445818464107210014928) (lf 11274731560)) (node (lf 3154436111) (lf 50583239802948) (lf 140754267586798) (lf 15772336214)))) (node (node (node (node (lf 1106053) (lf 16912449643) (lf 1106053) (lf 1106053)) (lf 62125695672361) (lf 6241869907) (lf 3252619)) (node (lf 3025491222364862709779) (lf 4228341787) (lf 61029808136231) (lf 3162439)) (node (lf 1843353) (lf 6778691653) (lf 132507057823917) (lf 10200834072)) (node (lf 468400752277356552) (lf 13758931085) (lf 2023635) (lf 12080472116))) (node (node (lf 11074183301) (lf 132503030800529) (lf 12839492372788973043788) (lf 3162391)) (node (lf 99516339658901) (lf 11658630518499585720364) (lf 7047274597) (lf 3244381)) (node (lf 1351717) (lf 56630687948871) (lf 13503521126143666798638) (lf 11275567144)) (node (lf 876603) (lf 6510223439) (lf 8389615707) (lf 12885590080))) (node (node (lf 22541666164743) (lf 32988906012708) (lf 1576312102422495310) (lf 3162407)) (node (lf 10268893319) (lf 139100905971869) (lf 7584161833) (lf 3244397)) (node (lf 125905424130181) (lf 7046995977) (lf 62129722695729) (lf 442403)) (node (lf 12685025453) (lf 132506252353681) (lf 68727664771132) (lf 14362001492))) (node (node (lf 1207006484530044932) (lf 34088551858214) (lf 59930162520101) (lf 3227955)) (node (lf 12550643867) (lf 35738356260913) (lf 1958123) (lf 10470162448)) (node (lf 88859811084653856798556166) (lf 1925327) (lf 9445818464106941382832) (lf 117659019165736)) (node (lf 4058562945784431820814) (lf 1761367) (lf 140753999085758) (lf 126458870415456)))) (node (node (node (lf 106662426886276) (lf 62125695639569) (lf 8255168603) (lf 3326211)) (node (lf 29138736029715) (lf 12819341499) (lf 495453140528185382) (lf 3342663)) (node (lf 10537345169) (lf 55531042021381) (lf 139104127590605) (lf 105563317338136)) (node (lf 128104447385737) (lf 5436465223) (lf 2056371) (lf 12885426230))) (node (node (lf 1543577607) (lf 3959857203) (lf 139103322218701) (lf 3293463)) (node (lf 30238247673875) (lf 106115557187765) (lf 7584161895) (lf 3211615)) (node (lf 55528894308389) (lf 127008023109831) (lf 132507192058031) (lf 1597596)) (node (lf 1532079) (lf 6510223437) (lf 2072827) (lf 126456722931776))) (node (node (lf 1677795333) (lf 101716973740181) (lf 6510329948) (lf 3309863)) (node (lf 14429642887) (lf 35738356211759) (lf 128108608659625) (lf 3162479)) (node (lf 810742502202318980) (lf 57179973910536) (lf 4169459615997977296944) (lf 14362001443)) (node (lf 15906218149) (lf 6107603027) (lf 141304224653501) (lf 876628))) (node (node (lf 9731956871) (lf 106115288703145) (lf 486445941139456036) (lf 3244349)) (node (lf 14698373275) (lf 35738289143856) (lf 68727060930661) (lf 9664118800)) (node (lf 127004935774343) (lf 1679437) (lf 1007667) (lf 11275165736)) (node (lf 11745419407) (lf 47834259308566) (lf 17249050817) (lf 138553498501216)))) (node (node (node (lf 4630585349) (lf 132503030849705) (lf 53332555817045) (lf 3244301)) (node (lf 46730922074117) (lf 1548349) (lf 131407143526599) (lf 3260747)) (node (lf 15100780689) (lf 125357547602052) (lf 8855504637150434525356) (lf 123155503644696)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 9224480056518695862450) (lf 15033172022))) (node (node (lf 4764917767) (lf 92484965266054652776169490) (lf 1008927827197264028) (lf 3293467)) (node (lf 47832447000599) (lf 139100906021021) (lf 7047274537) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 1035941177349128326) (lf 16040911055) (lf 15302099044)) (node (lf 1417261) (lf 7584096337) (lf 2056379) (lf 138551351017536))) (node (node (lf 2751602697) (lf 9002857885867424759956) (lf 17248821465) (lf 3244331)) (node (lf 13745371906056) (lf 1432179870104207406) (lf 131957033582760) (lf 3309935)) (node (lf 25841275035655) (lf 876635) (lf 132507192107217) (lf 1925155)) (node (lf 3288719399) (lf 14698602707) (lf 9445872513900345000124) (lf 123159664394326))) (node (node (lf 44533509398537) (lf 105565532881048) (lf 9003074085041039229092) (lf 3162431)) (node (lf 1564827) (lf 9445602264933595545776) (lf 68727060930605) (lf 117657408552976)) (node (lf 26940786663461) (lf 6241755205) (lf 67076786634802) (lf 12080037940)) (node (lf 8781505959783715618958) (lf 1108004270019068054) (lf 141304224686305) (lf 131956697071716))))) (node (node (node (node (node (lf 286727) (lf 138553901154406) (lf 286727) (lf 286727)) (lf 62126769446959) (lf 15034163352) (lf 3187075)) (node (lf 5570207763) (lf 4094124083) (lf 1892455) (lf 3350935)) (node (lf 1843357) (lf 1613893) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 468400752277372964) (lf 15906513101) (lf 2007219) (lf 123157382692916))) (node (node (lf 10000343173) (lf 132504104607917) (lf 68725987057741) (lf 3277077)) (node (lf 10182981059645083369476) (lf 68723839311925) (lf 9076870068535266164902) (lf 3293521)) (node (lf 319523) (lf 6912925767) (lf 62129856897071) (lf 131951596797976)) (node (lf 876589) (lf 16040730831) (lf 2023639) (lf 16107044918))) (node (node (lf 13356032135) (lf 33538661834773) (lf 53332690001999) (lf 3260709)) (node (lf 10256777044238822162438) (lf 139101174472861) (lf 7047258153) (lf 3342691)) (node (lf 125905692598437) (lf 7047012361) (lf 62129856946257) (lf 16912711804)) (node (lf 7315234853) (lf 132506252353743) (lf 68726792364093) (lf 15436636262))) (node (node (lf 92918464454789) (lf 34638307680279) (lf 15504023779) (lf 3211569)) (node (lf 155037179535378) (lf 1564859) (lf 876643) (lf 3309947)) (node (lf 56628540203047) (lf 1925325) (lf 9445818464107210014896) (lf 105564391079976)) (node (lf 7449468967) (lf 50583239802900) (lf 1153058960071049406) (lf 131955757547606)))) (node (node (node (node (lf 1597573) (lf 16913358972) (lf 1597573) (lf 1597573)) (lf 62126769446957) (lf 8255152219) (lf 3260675)) (node (lf 10403094675) (lf 8254906427) (lf 495453140528414790) (lf 3211591)) (node (lf 1581201) (lf 5704818693) (lf 139104396091597) (lf 92369177608216)) (node (lf 128104447402149) (lf 15906611405) (lf 2023603) (lf 15772057652))) (node (node (lf 13221666949) (lf 8855301943827497320592) (lf 139103322218715) (lf 3211543)) (node (lf 99516071190661) (lf 11658900736126696767532) (lf 7047274597) (lf 3277149)) (node (lf 29140078370853) (lf 56630151012359) (lf 13503516619794991923246) (lf 12080873524)) (node (lf 10994736881380318609442) (lf 7583965263) (lf 8389615675) (lf 117660629778496))) (node (node (lf 1677795335) (lf 32988906012692) (lf 1843297) (lf 3211559)) (node (lf 14429659287) (lf 139100905906333) (lf 7584161833) (lf 3260781)) (node (lf 99517413499013) (lf 57179973926980) (lf 62129722499121) (lf 12885426211)) (node (lf 11879686285) (lf 1080978823360118928) (lf 563017030879117372) (lf 15033172052))) (node (node (lf 95118293082253) (lf 34088551858198) (lf 55531981545509) (lf 3277107)) (node (lf 14698127515) (lf 35738289143856) (lf 1925347) (lf 9663963152)) (node (lf 88859811120685952352403462) (lf 1794243) (lf 9445818463007429755056) (lf 123156577386536)) (node (lf 11879702695) (lf 52232641372183) (lf 137455464202430) (lf 15033262176)))) (node (node (node (lf 1089541) (lf 62126769446929) (lf 4501428942933745877018) (lf 3350935)) (node (lf 46730922074131) (lf 16845873339) (lf 495452590436827174) (lf 3162443)) (node (lf 12953297049) (lf 11953940565911115702276) (lf 139104127590573) (lf 13087473688)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 1859795) (lf 1597494))) (node (node (lf 2617319431) (lf 3557187603) (lf 123709890863261) (lf 3326231)) (node (lf 47830433718291) (lf 139101174472891) (lf 62129454243881) (lf 3244383)) (node (lf 55528088969221) (lf 118211393151111) (lf 16175194319) (lf 1278036)) (node (lf 1925295) (lf 7583965261) (lf 16980599003) (lf 12885778496))) (node (node (lf 2751537157) (lf 99517816152213) (lf 6510329936) (lf 3326247)) (node (lf 1253401) (lf 11732417495893935570990) (lf 132506789404841) (lf 3211631)) (node (lf 1026915284316102788) (lf 647245) (lf 508967238012370992) (lf 15033172003)) (node (lf 15906349229) (lf 5704933395) (lf 139104127525053) (lf 1925204))) (node (node (lf 11745239183) (lf 106115288703129) (lf 468429893160960036) (lf 3277117)) (node (lf 14832607389) (lf 4362584112) (lf 62129722662989) (lf 105562780467216)) (node (lf 95668787273862) (lf 5436448837) (lf 811091) (lf 15771959336)) (node (lf 16040452263) (lf 51682885550102) (lf 17248952545) (lf 126459138850916)))) (node (node (node (lf 1409392645) (lf 132504104607919) (lf 68725987057755) (lf 3260685)) (node (lf 46732801155093) (lf 35738222026805) (lf 131407143297191) (lf 3293515)) (node (lf 15101075613) (lf 1630279) (lf 9298240007368015970476) (lf 125354526933016)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 16980549861) (lf 15301640246))) (node (node (lf 4765048839) (lf 12550840499) (lf 1135030266232520860) (lf 3326235)) (node (lf 47832446984211) (lf 106115557138605) (lf 7584161893) (lf 3342687)) (node (lf 88255274378863047984037892) (lf 5436399685) (lf 16040911023) (lf 15436316774)) (node (lf 3288703013) (lf 6510223377) (lf 2072701) (lf 1597524))) (node (node (lf 2751668233) (lf 9002839869819446395028) (lf 1153045214430691536) (lf 3260715)) (node (lf 1677901832) (lf 1432179320012849198) (lf 131957033566376) (lf 3342703)) (node (lf 56628003282983) (lf 1486246157188972620) (lf 141303419363561) (lf 16107044899)) (node (lf 4228259887) (lf 14430134419) (lf 9445872513899808129212) (lf 125358687682646))) (node (node (lf 360297316978098184) (lf 101716906541208) (lf 8707908163813707907236) (lf 3211583)) (node (lf 1564823) (lf 1614019) (lf 68726792429645) (lf 123154966773776)) (node (lf 22542605918217) (lf 7315497029) (lf 2023669) (lf 105565196386356)) (node (lf 1450033) (lf 1108004270018969750) (lf 141304224686273) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc22d9c4e90b65 0x12cc3d34813864e 0x161c13148158f42 0x53c164825984b2) (w 0xf4c1f942638162 0x17242b983e4902f 0xb8417181ba9033 0x178c2c085de85c3)) (q (w 0x178e04f824e8bbf 0x9dc12e481b8466 0x169c1fc481d8582 0x124c2bc8270903f) (w 0x208e04f80da9043 0x209602680530015 0x11fe23f85830909 0x1792242c0bd01b5))) (q (q (w 0xfca413c58d0b26 0x8cc13748298af6 0x20b62da85d89057 0xff2417c3d307cd) (w 0x33400a48318b4e 0x16341ff40c98192 0x1b6c32940cd87f6 0x1e4c284878887f7)) (q (w 0x44c3de43ff8f22 0x1d9a419c7f50ca7 0x123a41ac27904ee 0x17d42ee483788c6) (w 0x14e40fe48398b6a 0x20f637286989077 0x1b3e35786db0d9d 0x20e241fc5b50bb9)))) (q (q (q (w 0x168441c48418586 0xb2c2ee48438586 0x6ea422c5f30b6a 0x42c3d8484785d2) (w 0x212e17285e89093 0x1d92426c57708ed 0x213e389879504f6 0x20d438782750e29)) (q (w 0x214e2da85da90a3 0x50c0a587fb0375 0x1260ba804890ab 0x1faa42bc5f3107d) (w 0x1b9431c4859895a 0x216e31780c28c73 0x9b242ec62f0189 0x9420f2c1e903ca))) (q (q (w 0x13cc2f041e98466 0x14242ef485f8836 0x184e309863490c3 0x20d43bf827b0ec5) (w 0x198435e869e84f7 0x97231ac1af06be 0x8ac17e48358482 0x168416185dc90c7)) (q (w 0x6bc30b866290cb 0x219e2bc84768cc7 0x21a616685a10bb9 0x18c2435c2d105ed) (w 0x9e43b246318dc2 0x185c31b486d8efa 0x21be28785de8c6f 0xf4c1f448718876))))) (q (q (q (q (w 0x1c9c25f871e90e7 0x1e1c091877e90eb 0x46408b87b090ef 0x21ee27985de90f3) (w 0x117a43ec5b70831 0x15ec1f4487f886a 0x198633081ae9103 0x322441c43910d1)) (q (w 0xbe2064c0cf0f82 0x15ec1274885842e 0x22262da85e4910f 0x182a445c05d0dd5) (w 0x2c32e888d8dc2 0xaec16581ba911f 0x2c446869a9123 0x8cc126488d86be))) (q (q (w 0x3bc21984189127 0x225e11f81ba912b 0x11f217ac29d05e9 0xa7412e48998a2a) (w 0x2276119826c9137 0xb3e15e82cf0375 0x185244fc14b08f9 0x15dc23946158c2e)) (q (w 0x11ea450c3e50c2f 0x22961f288a3860e 0x61a41ac0ab1069 0x22a626188a7826a) (w 0x20e1f3808301c9 0x11da072c57707d1 0x1eca455c1350992 0x13d43d348ad861a)))) (q (q (q (w 0xf4c1f848af8f3e 0x22ce1de84589163 0x159c1d2851306e5 0x159245ac3010ada) (w 0x148445bc56d03a2 0x16f40dd45218aca 0x22e615382f88acb 0xf9245dc4fd0b95)) (q (w 0xeac22c48bd861a 0x230627985c8917f 0x230e306860b0015 0x2316128857b07cd) (w 0x231e02f84c906a1 0x1732464c30d0f11 0x2cc06d48cb854e 0x233e186879e919b))) (q (q (w 0xc72468c37f0b91 0x24c1f548d38062 0x235e0b981ba91ab 0x23661de84cf06a5) (w 0x27c0f448db80be 0x223e44781ae91bb 0x27c46fc575049d 0x1d8c470c8cb054e)) (q (w 0xa9c46f48e38ece 0xef41a748cb9196 0x197632e81ae91bf 0x1722472c57904d9) (w 0x11ca473c3e70ae6 0x1a6c1af48e98ae2 0xad615a81ba8d37 0x23ae16482b90375)))))) (q (q (q (q (q (w 0x1732476c7b90e66 0x23c61f288ef8ae6 0x23ce18684c1069d 0x22a247ac51908f9) (w 0x27c12848f78426 0x23ee04f872e91f3 0x982037c06f03b1 0x16c37848fd8462)) (q (w 0x182c41248ff80be 0x145c23e460b8c1a 0x209621183e48c1b 0x181630386050015) (w 0x1592303c0bd07e9 0x4a447c456589e2 0x16ec2f74901824a 0x241605c80de9207))) (q (q (w 0x9c2483c5b50bcd 0x26c07049098466 0x4d426481889217 0x93c2ba85cc921b) (w 0x244604a80da921f 0x6ec489c2e70bdd 0x13d42e449158aca 0x13f415585ca922f)) (q (w 0xd7c41e86b49233 0x16f4489483d889a 0x246e10882f89227 0x11d215ac2bf0569) (w 0x159a48ec2510af2 0x62a48fc56d070e 0x62a490c05f099e 0x15dc247492380be)))) (q (q (q (w 0x120a493c3f5124b 0x14fc0dd49298b32 0x24b61ee83f89257 0x24be186884d07d1) (w 0xad6161880f0569 0x962498c8ad07d1 0x15dc2494933825a 0x24de1a28556926b)) (q (w 0x12a249cc4f50b95 0x24f6291893b863e 0xd5249fc0ad04b1 0x250e02e89418782) (w 0x24c2ee859504b9 0x25161f283e90836 0x251e0ac831f0949 0xa6a49ac93507e9))) (q (q (w 0x127c2f740ed81da 0x252e04989329293 0x25360f9804302ed 0xfd24a7c5090bb5) (w 0x18044414951864e 0x255625484dc92a7 0x255e2c1859904bd 0xd5230ac6150015)) (q (w 0xf042ac495980ba 0x168c0a9825e92b7 0x257e231849092bb 0x17ba499c29d1265) (w 0x84438349618a46 0x118c24949638426 0x1c9a4b3c32712cb 0x179a4b4c6eb042a))))) (q (q (q (q (w 0x8543ec496b8aca 0xadc0dd496d8df6 0x119c25042b7858a 0x1bdc10a87ba92df) (w 0x17a429c856492e3 0x244c42389738bda 0x120a423c5a50a62 0xb9c2f449758b22)) (q (w 0x17b24bbc5650376 0x1ffa2f5c5eb0b12 0x13b42a145ed861a 0xcf6180833c8a87) (w 0xc6a19dc3010675 0xbfc18e431b85fe 0x1476275851c863b 0x234a28fc4eb0a3d))) (q (q (w 0x2b440e42ff85fe 0x141e2718506903b 0x140a282c4e30a09 0x49c0b5450389c6) (w 0x5be093816e82d7 0x8f20b6c12702d9 0x49409e423d8252 0x14b6272852c827b)) (q (w 0x14aa297c4e50a5d 0x139c232452b89ca 0x4fe092813e88cb 0x21120a0c1250281) (w 0x167c44c48458b42 0x18362cf860c9133 0x22d2469c4af12cd 0x16844a248b58366)))) (q (q (q (w 0x1846308800a928b 0x2a304c6090015 0x19640d7400b8c1e 0x196632d81ae8c1f) (w 0x8f20d7c65f035d 0x19bc11e465b8cda 0x19b6338823c8cbf 0xd7a11ec66b0479)) (q (w 0x1a641af466b8d2e 0x19c634e835e8cdf 0xd7a34bc69f06bd 0x1b0c232435f8d42) (w 0x1a7636384648d33 0x119234fc6c508c9 0x1ba42d944658d82 0x16ce37385b28d43))) (q (q (w 0x18b233ec6e30cf9 0x1b8c326462d8dc6 0x1a36371868c8c9b 0x183a360c6e30da9) (w 0x1b8c11e460f8dc6 0x19ae371866a847b 0x188a232c6e308c9 0x1b9432146238dca)) (q (w 0x1b0e37286ca8c87 0x1962304c6e50c11 0x1b9433746598dca 0x189637086248cdf) (w 0x1942322c6e10c89 0x1b8434446518dc2 0x1a4637086908d13 0x1a6232dc6e10cb5))))))) (q (q (q (q (q (q (w 0x1b6c32346998dc2 0x187e36d861e8c8f 0x2a334c6db0cd1 0x1b6c0d7400b8db6) (w 0x19c636d8670835f 0x18f2314c6bd0c51 0x1af4345463d8d7a 0x1a4e35e86928d17)) (q (w 0x1ac2353c6bd0d4d 0x1af435d46b18d7a 0x184635e86108d77 0x1a1234bc6bd0d2d) (w 0x1a1c32546858d0e 0x18fe343863e8c97 0x18aa32bc6870cad 0x1a1c33d462b8d0e))) (q (q (w 0xda61b480148cf7 0x52181c3030029 0xc0400a46878ea2 0xc1618280148603) (w 0x521b1c3630029 0x1da400a436f86de 0x1b163e280148d7b 0x52363c7bf0029)) (q (w 0x1f2c00a46cb8f56 0x1b6e3e480148dab 0x52370c7c10029 0x1f1c00a46e38f2e) (w 0x1b9e38b80148dcb 0x52374c7c30029 0x1be400a47178f02 0x5639a80148df3)))) (q (q (q (w 0xdca009c01306e5 0x441b9400f801e 0xdce095869c8023 0x119234ec12b0d3d) (w 0x4ac34c44658256 0x1a7e26789428d33 0x120a39ac1351239 0x11e23a8c5d109e6)) (q (w 0x219c1264769826a 0xa9c3a34781826a 0x8dc11a888e8f2f 0x94c12781330f57) (w 0x1f06119824e8f7f 0x1f0e10b84f512b5 0x159a3e2c3270f15 0xca446147c78a62))) (q (q (w 0x1f261f983f707b6 0x1e7a3e5c21705ed 0x13143e84867898a 0x1f4425f87d8923b) (w 0x259e1e3845e9287 0x1ffa4bcc4c50f11 0x132c4ad497b898a 0x85402c818c92b7)) (q (w 0x25fe09a824c92fb 0x17224c0c02d04b5 0x22324c1c4750ae2 0xd524c2c3d707aa) (w 0x17b402f8987877a 0xee422c49898fb6 0x263614286349317 0x15dc12c812d08ed))))) (q (q (q (q (w 0x263e1f583e50126 0x96c1c781d50a39 0x16242c785db0bba 0x2646440824e8a3b) (w 0x154a4c9c5b50bd1 0x241c27989958a46 0xb4414e851d10a6 0x168410982f705f2)) (q (w 0x1bea4cbc5451286 0x266622c83c3021e 0x97401681d502ad 0x177c2ee859504b6) (w 0x1eb416189990836 0xb62d0817b132e 0x265e30786730561 0x17bc291855309f2))) (q (q (w 0x169c2da879905aa 0xbdc17c82d1050a 0x1d4c2df82450426 0x2d446149998faa) (w 0x26760b184909337 0x26644cfc5f50f59 0x15144a187d1005a 0xecc1dc835e805b)) (q (w 0x268604480e69333 0x31a4d1c16312bd 0x15624d2c00b0c66 0xa0242fc45910be) (w 0x5ec06b899f05d6 0x3b24cfc7cd005a 0x9ac0c540ed847e 0x22324d4c0df134f)))) (q (q (q (w 0x148c2f249ab816a 0x16d442984f30aa6 0x15144a185a10b4e 0x118426f84a2935b) (w 0x5ec0ac817d08ea 0x4dc11c888e935f 0x26ba4d8c18904da 0x16a42a285230a92)) (q (w 0x15144a181630fa6 0x60c23a49af8fa2 0x2e405a85791362 0x15244d7827304da) (w 0x1d4c3e885451286 0x152610682050faa 0x15144d6810f12d9 0x5ec06b899f0502))) (q (q (w 0xbe2016c7cd005a 0xb0c3d6899f8426 0x154a016c02d053a 0x61a4d6c4e309ca) (w 0x22524d7c127024a 0x24244ac5b707ba 0x3ac12083df01a6 0x43c38040eb8156)) (q (w 0x26d600586329367 0x26de37a811b0e61 0x26e634b86d10a0d 0x11c40b0898507c9) (w 0x26ee0c6818b026e 0x27404b80b90c29 0x36a4dec0e101be 0x18524dfc0b5012e)))))) (q (q (q (q (q (w 0x26fc4de8053009a 0x270611d826e937b 0x39c14949c3816a 0x271620e83e481cf) (w 0xb444e3c5a71325 0x272e20d887a9393 0xb6616c81a905b9 0x17aa16ec02507d5)) (q (w 0x15ec13749cd85a2 0x27461de885e939f 0x274e26685a10b6a 0x271a4c5c4231315) (w 0x275e2fa89d585ca 0x276637b81030e65 0xb544d4860b0cb9 0x276e0b184928c17))) (q (q (w 0x1b2a4eec38f0bb9 0x1b2e00780110026 0x6344efc4710ab1 0x278602f83bd06aa) (w 0xb3414e82f90e65 0xff24e9c9d30586 0xc341aa49e38166 0x58413849e580be)) (q (w 0x27a62fa899293cf 0x26da4f5c4f30aa1 0x8544ec49ed842a 0x1d624f6c9ed0426) (w 0x27be092812b08ea 0xd7c27983a10aa1 0x106c211841d0bc2 0x26f41de845908ae)))) (q (q (q (w 0x275c3a787b70b6a 0x27b426682130b42 0x1bf2016c02d13a6 0x85401687af021e) (w 0x1cca016c9d30426 0xb44f6c2c3059a 0x266a016c9d30426 0x274e138899b8172)) (q (w 0x99c11d80a701b9 0x18940c4813713a6 0x274e02f80de84cf 0x11624f8c4f508e5) (w 0x172c40649f3884a 0xab24fac4e309d2 0xa2430789f78ce6 0x10942e885c913f3))) (q (q (w 0x1ea43cf874d09ea 0x26624fdc2450f46 0x11642d682890cc6 0x260a4fec5d10b92) (w 0x1d844ffc4f5084a 0x27ea500c1250eb2 0xb41098205041a 0xb043a349fb8f32)) (q (w 0x13a42d689989407 0x109422c854f0b92 0x262650089bd1312 0x5f432e826704d9) (w 0x15c42d784750306 0xe844c642678aea 0x133422b85510a92 0x1f543a9820d040a))))) (q (q (q (q (w 0x38401188c28a93 0x5f40c0816108f2 0x8e414289c304da 0xecc4cc869b0cc6) (w 0x107c13389390a92 0x1f5427a89fd084e 0x26243ed87d10ea6 0x814266824513f6)) (q (w 0x27da133c02d041a 0xee42d682890cd6 0x15642e885c90766 0x26b44ff84f50262) (w 0x6bc3414549884a 0x155a4c4c28505b6 0x8e4330498d877a 0x11ac0c3857d02b6))) (q (q (w 0x1341f2861108e2 0x26ec1ea841500a6 0x115422c83b31332 0x26ee27c898b135e) (w 0xd7c2ab83a108ad 0x1d1a4fdc9ad1332 0x10944594a01820a 0x281e0168a01140b)) (q (w 0x99c50389e10fa1 0x118c0b74a07899a 0x26ec4ca4a0988ea 0x26f44fd841d0bd6) (w 0x262c16887a9137e 0x26bc3ff87bd05ee 0x7ac4fe4995935a 0x1524098855305ee)))) (q (q (q (w 0x10944d689ff09ea 0x1e7c4df860a8a93 0xbe417b82a10552 0x9144ca85490f66) (w 0x27ea2a4c9ad135e 0x7ac33189fd083e 0x154c15082a90772 0x13d417c82f70ab2)) (q (w 0x15243ed87d10f5a 0x26bc4d68a070c06 0xb42a2844f04ce 0x13a44fc4267899a) (w 0x17221dcc5d10b92 0x16b441e454989d2 0x8e42be460b8b9a 0x26ee2d785cc932b))) (q (q (w 0x1f324fcc5a70bdd 0x81410683b9084a 0x13d43aa82450426 0x1f7c3f489e10fbe) (w 0xb601684cd04ce 0x13cc133c5f510a5 0x69c0d5821a8773 0x144417089c6834f)) (q (w 0x9620d5c5ff04ce 0xec0c449e18502 0x199a4fdc04d01be 0xdec10d85050d86) (w 0x1b2428249fd8386 0x70c1bd89ff8cd6 0xf5445e4a0789c6 0x11541cb8a071417)))))))) (q (q (q (q (q (q (q (w 0xc344504a0d88b2 0x28360168a0d141f 0x27fa508c0530311 0x284e0e189ff89c6) (w 0x285610d860f0cc9 0x1a8a50bc02308f1 0x70c28246a38cd6 0x17fe2ff89d49433)) (q (w 0x27563028621014d 0x14c450dc5f11111 0x1e8450fc5a9143b 0x6041384a218f4e) (w 0x8c0704a2381be 0x289e10887ac944b 0x16843d281ab0f4d 0x19a40d341ab8586))) (q (q (w 0x69e226883d0d72 0x23f62be812d11f9 0xc444ea4a2988ea 0xccc30a86949457) (w 0x28ac23c88c7026e 0x104c20a8a2908c6 0x2e41dc89ef034e 0x38406f80930102)) (q (w 0x16841cb824500be 0x6ac1da82c305d6 0x69e22a8459077e 0x231a1dcc4e708e9) (w 0x31c4fd803d08e2 0x70c28286c90c5a 0x17c06f80e10102 0x28b62f889c69453)))) (q (q (q (w 0x11e406383111369 0x37c070808113f6 0x28b43d349b580be 0xa2c32d865c945f) (w 0x13b40fb88908cb7 0xbcc1688a2e9463 0x26d409689e1053a 0x24c51489ef0f5a)) (q (w 0x35c02f83b501c2 0x214a4dac02d02f6 0x27f42f881db11da 0x23b627985a10f76) (w 0x11ac30281290af9 0x268c19988c70622 0x1b0447682010a5a 0x1b2420984150d1a))) (q (q (w 0xe5c0e1850513fe 0x37c05c80e10102 0x268c3da48ed80be 0x169c44485230a62) (w 0x18224fec7bb0be2 0x139c35a84730622 0x11e2514c83d089a 0x1982515c0811456)) (q (w 0x4dc4d8861105a6 0x28a41ae8a2b02fa 0x27bc4fe82010412 0x37c04080b911da) (w 0x26d402f83b501c2 0xb412281a7077e 0x116422a8397141a 0x23b62bc8492834f))))) (q (q (q (q (w 0x69e50681a70fb5 0x26c60ef81dd04e5 0x9b24dac5a70801 0x138c2a44a0d83be) (w 0x49c09281888a93 0x28ae0e085d09453 0x282c41e4a2f8a02 0xe5c519c5491417)) (q (w 0xc4c4504a3588b2 0x28e651a8a3789fe 0x26ea514c05f1451 0x268c19949bb8542) (w 0x418880c7118e 0x38406f8081014e 0x1b0451dc52d00be 0x1994311862d0d1a))) (q (q (w 0xe5c517821b0cce 0xccc463462388b2 0x268c30a86950c5b 0x2d409b84710172) (w 0x17c06f81890f32 0x152441e85ad0b92 0x1722332c459072e 0x28f627f837711d2)) (q (w 0x188c0f081dd0cc9 0x28a422c8a3d048a 0x1a4c36f8a3a8c47 0x198433186290c26) (w 0x26ec22c83970a92 0x91431182011452 0x41439b4623945e 0x28e43118a270ccb)))) (q (q (q (w 0x27820d3c1a7005a 0x69c22a4623825a 0x1a4e51087a8834f 0x257a510c03d0925) (w 0x288a513c1e103ba 0x199c11c86090172 0x1ef2517c21b142a 0x27407049fd93fa)) (q (w 0x118c23a4a3980a6 0xfac18989849477 0xe842474a3f87ce 0x382521c39b1483) (w 0x291e4ea8a4580be 0x1852512c0531449 0x4dc07080df0102 0xb0c5014a498306))) (q (q (w 0x288601d8a209407 0x9b2525c37b1431 0xa3c16d4a4d85a2 0x2946298856c949f) (w 0x285a529c46308e5 0x29245084a17826e 0x284636486d30c0a 0x6ae3d481ab0f29)) (q (w 0x29261be838108f1 0x230c35780970859 0x288a52ac69b0ce2 0x15e42738a251356) (w 0x284c4f7847508f2 0x17724d5c9fb1492 0xb0c511c2610b2a 0x198c3694a578b42)))))) (q (q (q (q (q (w 0x29a52cc4e31432 0x210c3db4a5b883a 0x17d43dd4a5d901a 0x18740364a5f8be2) (w 0x2e451788c300fe 0x187606f80e10102 0x297c40885f90f79 0x29861c0847294bf)) (q (w 0x296c1af842313a9 0x2e430a800b0c4e 0x296e06f80e1016a 0x17aa511c5a11445) (w 0x29964038a638a62 0x148c4d14a679022 0x295c1728a670bd6 0x6ac070809313fa))) (q (q (w 0x297c20d812d0306 0xa4c33d82b294af 0x70c50c8a590da6 0x26ac50b8411081e) (w 0x7740708a4914b6 0x274c0c4826904d6 0x203c1708a669357 0xe7c30e81bd1086)) (q (w 0x106c52e83ad06a6 0x58c0ee8a4914be 0x1b3c216461d8312 0x187451c8a171432) (w 0x91407089ab06b6 0x27f4524841b14ba 0xb6c0d28a2e8c3b 0x11d42bc826d03be)))) (q (q (q (w 0x2c50886831432 0x187402980590302 0x27ec52489d3016a 0x106c52e8a570356) (w 0x1d3a0d5c02d034e 0x106c0d587611086 0x118c51041ab834e 0x1b3e2f887a68c3b)) (q (w 0x4dc4d2861d0d25 0x60c06f80e10102 0x28645044693805a 0x185430486d30c9e) (w 0x26ae0c480e10102 0xb444fec29d05e5 0x27ec02f89aa9413 0x26ae10089d31492))) (q (q (w 0x118c364864d02dd 0x62423c84771432 0x29244d58053144a 0x69c016869313f6) (w 0x2022349c1ab0402 0xb4c32e880d145a 0x96414e82f305a2 0x2d405c80931186)) (q (w 0x60c09b80df01c2 0x26ae1048201025a 0x60452383e301c1 0x139c33082d304da) (w 0x286423c84750af2 0x80430a86110da6 0x18b2508ca490412 0x1a34358842d06b6))))) (q (q (q (q (w 0x58c50c86c90da2 0x28e4512818908f2 0x274c05a8a1100a6 0xa044d589fb1492) (w 0x5ec12280d70d26 0x6ac17581a7005a 0x16d427985d88357 0x1d7c4f785a10be2)) (q (w 0x106c01681ab0ec2 0x17c1a941ab834e 0xee627183b88c5b 0x1a362e0846d0af9) (w 0x1e62349c8e90b95 0x38404089d50172 0x10943a9824501be 0x1e624d5c1370306))) (q (q (w 0x2044ea49ef884a 0x28462e3847893ab 0xbca517c0b5148d 0x62423c826b0b8e) (w 0x274c5178053144a 0x1d4c12289fb13de 0x69c0d589ab084a 0x199633287ac9357)) (q (w 0x1992512c3bf06a9 0x69c0d589ab084a 0x69c21287d0834f 0x26ae28881568357) (w 0x38434e83e10af9 0x9b4144818102c6 0x1984169823905e6 0x2412517c2090402)))) (q (q (q (w 0x18445174a47809a 0x28be51c89bf148e 0x1e7c51788390f65 0x1fe43e8873d059a) (w 0x1ffc2d0841b0eb2 0x6220d5c1a70356 0x5044fd4a2f8042 0x198432e86110c8a)) (q (w 0x15f41ea844c93f7 0x9b4144816306e6 0x1afc169823905e6 0x1e7c4df89bd13f6) (w 0x11641cb87d11472 0x914100820908aa 0x1b1252bc7590ff2 0x299e00780130022))) (q (q (w 0x1722534c1a70fa1 0xeec2d78a6b8a06 0x28aa1ddc21b13f6 0x80c4d949fb8386) (w 0xeee4fd83ba9367 0x26cc1dd85ff0ffd 0x11643d987f9048a 0x182433389bd0da6)) (q (w 0x1e7c5238759137e 0x295c5348a390ffa 0xb601681a70356 0x69e2c984071061) (w 0x17a42f785310c05 0x4dc029818c8357 0x17fe02f89a88777 0x37c070803b13a9))))))) (q (q (q (q (q (q (w 0x1f6a4d9c9af0316 0x17c4d949bd8b42 0x26ce01682450776 0x3840c680930c45) (w 0x26fe05980cc8c47 0x188e0bd80d70c45 0x2282365c7b90d95 0x332515c37706f6)) (q (w 0x29a60598a57863e 0xc3420380df06a2 0x29b622780d700be 0x11ca537c5ab0bdd) (w 0x2222538c4e309ce 0x14444294a738a6e 0xb2e2d082cb14eb 0x20fa4d9ca6d1365))) (q (q (w 0x188a41fc5a10be2 0xb417c829d00be 0x2062016c9b30f66 0x1cf2311c37706f6) (w 0x1b442814a6d820a 0x1a4434d4a778d2e 0x29b40164a798666 0xaa4447402d9366)) (q (w 0x29ee21284549367 0x1732016c4d10059 0x296c1f24a7d8b5a 0xd4401e89a5130a) (w 0x279418683ad076a 0x37c07080811472 0x9143e684c700be 0xb43ef87e30eaa)))) (q (q (q (w 0x8041048660805b 0x29fe2f882ca94b7 0x4c00780110dc1 0x2040534a818fca) (w 0x2a0e34182de814f 0x17ba542c40707f9 0xf541f24a878b22 0x2a2e2dc85e09513)) (q (w 0x2a362fc82e112e5 0x89c10f82e112d5 0xc441a8421f8bf2 0x2a3e0b1818892d7) (w 0x12c44d1839d0925 0x1152548c16308c6 0x7e44bb4a93872e 0x2a5616589c71112))) (q (q (w 0x6ec44885110bb5 0x2a660ae818a952f 0x23ac54dc2e912e5 0xf544e24a9d8592) (w 0x288e1668a22938b 0x2a7e27684f10bc9 0x97a165c2cb05c1 0xc7c2004aa18b2a)) (q (w 0x1ea2552c0b31547 0xa744784aa7884a 0x13d44504aa9931e 0x4436d4aab884a) (w 0x1722556c80b0026 0xaa417c4aaf8b56 0x12840fb81769563 0xa742e84ab3894a))))) (q (q (q (q (w 0x26064c0825c956b 0x22242a1c1f90a85 0xf7c1814ab7938e 0x6ec17385e69573) (w 0x2aee11482210aca 0x179a290c5370a41 0x15b255ec53905d2 0x26ac12d4abb9576)) (q (w 0x16242c785db1302 0x2afe34a83329357 0x115a512c05b1449 0x4f2560c34f0736) (w 0x11cc1af83110c96 0x17442b885ad038a 0x2b02561c5c91306 0x77c10c4ac1875a))) (q (q (w 0x14042e382f905e6 0x2b16212876a8433 0xd2c07080a701bd 0x282c3b540a78622) (w 0x115422c83ad076a 0x1e62562c775158a 0x11541d683b51416 0x1e7c4f787a308b2)) (q (w 0x282e4d882f693df 0x2b1e38181030e7d 0x2b26093812904e1 0xbda1a2c34501bd) (w 0x13fc2394acb944e 0x40c37d4acd8616 0x28d4568c737159f 0xefc22c8455147a)))) (q (q (q (w 0x245251ac4ab08b2 0x894116821d0e0a 0x14c456349158ad2 0x169c22c83ab122a) (w 0x123c134834495a7 0x2b4c4af84630afa 0x16b420989150a46 0x914561883d09e6)) (q (w 0xeac2a485a7005a 0xefc22a8397147a 0x8740dd4ad388b2 0x2b562b48913044a) (w 0xa042278ad30c05 0x131451a80d713de 0x1c04081873c93df 0x27be4f78459077e))) (q (q (w 0x189410c80a708e5 0x1094337869b0cce 0x28d61df841f084e 0x4f2563c4d7158d) (w 0x11e41a882a900aa 0x864053831f0d26 0x199c31286450942 0x28d4337869b08c2)) (q (w 0xefc20f8427084a 0x1f4c053c5450a62 0x1f542d38245158e 0x28d210cc3bf084a) (w 0x1514122821908c6 0x115a10cc4250faa 0x109c0168219107a 0x86621287d5083e)))))) (q (q (q (q (q (w 0x2b42333c4631485 0x115c1cd835300b6 0x13142128219075a 0x35c140844f0c06) (w 0x27bc21287ad13de 0x290e52184568433 0x1f42563c53115a9 0x8664f784250432)) (q (w 0x27be27f83131031 0x9b2549ca9308b1 0x9c2569c2d502ce 0x18444cd8ad582d2) (w 0x123a56bc6610cba 0x290c56cc399072a 0x2b1e26b8ac69487 0x1dc256dc31f069d))) (q (q (w 0x2b0a562c02d158a 0xeac1df891509e6 0x135c2988a3d0a92 0x2b0e118857c922b) (w 0x38256ec1030e05 0x24c09684770696 0x15f4118825d04b6 0x104c14e8add08c6)) (q (w 0x152441e860b0b5a 0x115422c83bf147a 0x2b7e36b852c8c17 0x169c12289150c15) (w 0xb454984c508b2 0xefc08187008c17 0x29a305c60b08b2 0x118c56e40a789ae)))) (q (q (q (w 0x9141df80a7146a 0x1f5401685a70a8a 0x29e1d6860b084a 0xe6c1a9805b159d) (w 0x29c22b883d08ae 0x107c21384250faa 0x182c212891d0c16 0x29e30584250fa2)) (q (w 0x182e26b85310ad1 0x28ca48ac4ad0f41 0x116422a839713de 0x1cda519c7370e7a) (w 0x29c5198a35884a 0x113c3018219158a 0x11641df89d8814f 0x28ce0e3813c8433))) (q (q (w 0x29c10c84250f59 0xc5404e83ea814f 0x2b1629184908433 0x17342d585710bde) (w 0x2b8615385ca95bb 0x10fa571c3a90679 0x30a21fc44306ca 0x115a221c00b0c66)) (q (w 0x14242ec4ae5877e 0x2aa61868aa895cf 0x87a574c4f50d25 0xd4210fc5a50a62) (w 0x33c1fe4aeb861a 0x17d44834aed8806 0x2bc61de845695df 0x1162579c3c30ab1))))) (q (q (q (q (w 0xc8c2474af58786 0x12e43b94af78a4a 0x14764d5851c95f3 0x11f24d5c9570901) (w 0x1de257dc50d02a2 0x119c23e4afd8996 0x2aa62628aa895ff 0x2c061d6862b06bd)) (q (w 0xf9a581c0ab0d79 0x71c4ff4b05813e 0x2dc05d8614960f 0x1f2634d835f0f92) (w 0x4f4584c6450d35 0x2c3602d89409617 0xfa2587c2170aad 0xc341f546178c2e))) (q (q (w 0x2c0e0588b029623 0x107c589c44508a9 0x2c5e21388b2962b 0x2c6615489fb05f1) (w 0x104e205841307cd 0x2c6e093812904d9 0x98258ec5390bd5 0x17c42ec49299252)) (q (w 0x2c860a58260963f 0x2c8e13c814b04b1 0x2c962d285310bc9 0x2b1a593c2891329) (w 0x14dc2f54ac78b4a 0x2cae26883509653 0x962596c2c70bbd 0x176a597c14b04ea)))) (q (q (q (w 0x145c2cf85b5058a 0x2cce21c88569663 0xb3442b4b35859a 0x2ce62da8abc966f) (w 0x1161fc804507f9 0xcde06a83370199 0x11f259dc2a71035 0x16c06f4b3d8a12)) (q (w 0x17942a185e8967f 0x2d062ba826e8a87 0x2b9a5a1c2330af9 0x164c0224ae78b3e) (w 0x168459b4b458b12 0x2d260a5825e968f 0x20b62cf85091059 0x24202cc05901c1))) (q (q (w 0x32c054824107be 0x2d360f8856a9697 0x253a5a7c4670901 0x16ec20c494f8b3e) (w 0x2d4e2da85e096a3 0x147a45dc2a91175 0xf740224b5583ae 0x2d66109855696af)) (q (w 0x253a5adc2a70499 0x19d25aec5b5059a 0x17c459c4b5f8c4a 0x2a525b0c5a71673) (w 0x5ec26d4a958be2 0x2d9629b856c96c7 0xf925b3c33d07f1 0xf741fe4b69884a))))))))) (q (q (q (q (q (q (q (q (w 0x16d42848b1e96d7 0x79c2964b1f8b3e 0x52c054825e96db 0xa3c1784b6f8b46) (w 0xf14353865496e3 0x2dd615382f296e7 0x14825bbc09f0909 0x14862fb8361078e)) (q (w 0x1b1a5bcc82904e1 0x1f5c008800f0026 0x3b617380ec96f7 0x8840dd856511d6) (w 0xce455c42218452 0x8a62d480cd07fa 0x12619c80750091 0x9c41698081111d))) (q (q (w 0xfd203ac26d15a6 0x16942504ab987a6 0xe04205835e96fb 0x129e2d284a696ff) (w 0xc40aa4b818a62 0x2bde25a8af682ab 0x2a2e0dd82cf1515 0x2e0e04c80a10c29)) (q (w 0x1b9a5c2c42511e1 0x1c9400780110026 0x10bc1ee887c970f 0x16342f985e890fb) (w 0x132c4024b898b26 0x20a41374b8b8972 0xa540dd4829817a 0x2e362ee85d903ae)))) (q (q (q (w 0x2ab6405800f1559 0x172c010861516fd 0x2e3e12685cd049e 0x24b23d5c7ab049d) (w 0xcfc229492d8b4e 0x110a5c9c3f11723 0x94c1198237004a 0x66a221c3e3049e)) (q (w 0x19e03381450446 0x4fa0a2c5190905 0x184432280c113ce 0x1742111c6610cba) (w 0x1466155824d038e 0x304138803f07e9 0x49c193849293cf 0x84c4d74b958256))) (q (q (w 0x2e661868476972f 0x1caa5cdc12b024a 0x2c43954b9d859a 0x9c0ce4b9f8d0e) (w 0x13345cb40278292 0x2e5e2688748833b 0x1d6c0a5850915fd 0x168426284b90eb2)) (q (w 0x272458d4ba18956 0x2e8e265875e9393 0x16942f44ba59742 0x9c405e8754974f) (w 0x4a409389c99392 0x43438685f31753 0x2e945cb4bab8e9a 0x2eb6007831a974b))))) (q (q (q (q (w 0x49c3a689c90e19 0x169448349c98252 0x12ec5ca4baf8a62 0x1d7c5d7875b1763) (w 0xb444e38755033a 0x9dc3a4874f1636 0x27263a689c904f2 0x2ec43a48ba11729)) (q (w 0x2c6c16889c70eaa 0xb4458d4b958e9a 0x1d345ca875b175e 0x1d3c16182fc972b) (w 0x27244d7819d03fe 0x2c6c1688b950ebe 0x214a4d7cba50e9a 0x49423a84f3173a))) (q (q (w 0x4965d285a10256 0x24c20d882f0ea5 0x1d545ce8b230bba 0x1d2416885a1138e) (w 0x1d3458d85b5135e 0x1c32092c1250eb2 0x4963a681251752 0x106c279829d0bc1)) (q (w 0x26be22c855905f2 0x1bba4e4c2170786 0x17c43af89c90212 0x4942da85f50e9e) (w 0x2e562d08bab0eae 0x96412e8143112d 0x23c14d48978eba 0x50c12b86870376)))) (q (q (q (w 0x9a047c75d0292 0x1004343849b093e 0x23c12d859b0482 0x18c0244027912e) (w 0x12444880268093 0x148c248875b0a7e 0x2f43aa85a70bde 0x1d740938b950e1a)) (q (w 0xb4456480b30256 0x1bbc58d819d0e92 0x17c43af874d1392 0x4942da85f50e9e) (w 0x9e2d08bab0eae 0x18e2ce849d0801 0x95403183df173d 0xf7c343408f8b42))) (q (q (w 0x18e13080630292 0x6ec24d849f00cd 0x90411f84010d0e 0x224404780630b36) (w 0x12443ad853f0092 0x1d542d385ef0a46 0x9c13c870d017a 0xb443a489c90dde)) (q (w 0x2b240598b1b033a 0x17c42da874f0ebe 0x4ac3ae81270bea 0x2eac3ab85a10e9a) (w 0x2f45644027824a 0x2e8a031c70d0093 0x9e09280270be2 0x1002033c38b0635)))))) (q (q (q (q (q (w 0x4962f7808f8b26 0x10944174255863e 0x1164212875284af 0x1d8408486ef077e) (w 0x140c2e5429b804e 0x12414d870c893b 0x4343ab40498e9a 0x1263a680630092)) (q (w 0x1d6c031c4bb0921 0x17dc2f585230a62 0x4ac093819d0ebe 0x164c5518496833b) (w 0x49c2f585e90a46 0x95214dc5a70256 0x12cc24884930a46 0x49c14d85f70ebe))) (q (q (w 0x2eb212ac5a70256 0x52c240847d0716 0x132c5cd875909aa 0x100419a849f8ea6) (w 0x16042c885930b76 0xff2343c5a70eba 0xf7424f46ef88ba 0x14f43ae85850b2e)) (q (w 0x127c37785e8893f 0x127e2d386870bde 0x127c3af85f714c5 0x6743a482550eb6) (w 0x15920cec0490eaa 0x52c0b9847d0a1a 0x95626985910b02 0x9543a48b971451)))) (q (q (q (w 0x164405384d30946 0x14c42f785eb0b02 0x169c013876105d6 0x6743ab80490eaa) (w 0x9c40598b1b05a2 0x29e3a68129024e 0x29c30181a70bd1 0x1d542d382eb004e)) (q (w 0x2c6c168819d0092 0x49c13880b30e1a 0x17aa053c74d0252 0x1d7c30184b3158a) (w 0x69e013812b024e 0x1d642c28597113d 0x12ec25684010e92 0x157c24b8491063e))) (q (q (w 0x4ac09385230ab6 0xc7c25c849284ab 0x9542f785930802 0xbac09581a70536) (w 0x67402487550b4e 0x9c40598b1b05a2 0x6763a68129024e 0x29e0ce80a70eb5)) (q (w 0x4920cec4b90eb5 0xb44291831f0b4e 0x2c6c24884930166 0x49c3ad819d04e2) (w 0x1d543a6812b0252 0xe5c226419d8092 0x15f41ea845508b2 0x1afc21281ab0b56))))) (q (q (q (q (w 0xb4406286370ea6 0x49c3ab82711636 0x4ac00480070252 0x1d34013876105d6) (w 0x6742d480a701ae 0x29a003c0490eaa 0x1162003c007021a 0x4143954009877e)) (q (w 0x1d2a003c0070e9e 0x21ea003c0071202 0x4043954027853a 0xada003c0070e1a) (w 0x1c3a940498a72 0x29e14e89ca800f 0x15ba018c0310635 0x17a2093c50f0792))) (q (q (w 0x153c52541298b56 0x6762fa8b308257 0x259a0d3c5f1175d 0x12b44b242558bee) (w 0xade256895e8537 0x2d7224bc4ad0c39 0x138c5bf449f8be2 0x187613c8b6e8abf)) (q (w 0x28ea343c4c10f85 0x153c50346ef895a 0x1cae21489ee8e1b 0x2792290c36d0a41) (w 0x138c4dc47498992 0x1d362d38ab68e97 0xb2a28ec57f0a39 0x12fc4f842cb8bf2)))) (q (q (q (w 0x1d4e2d08a968e9f 0x18720d5c5a50355 0x12c44d1461d8482 0x1d5e2148a368eab) (w 0x28f23acc3791455 0x10a4311475b86f2 0x1d762d38a948c47 0xd7a3afc13503d1)) (q (w 0x11da3b0c41d0846 0x2be23e1c463026a 0x17c445489789a2 0x22f405387689117) (w 0x227e26280a78f02 0xa140408a21111d 0x61c128824d03be 0x58c119889d04e2))) (q (q (w 0x704126488f800e 0x58c119888f030e 0x223c00c8250911f 0x1d54272888f8466) (w 0x118c0b184b10312 0x259609d82509203 0xc24b3c5f31111 0x2e0c3b049a38712)) (q (w 0x26e600388bd07d2 0xc9c1ed80b707e9 0xa14143826c9397 0x2396472849093cb) (w 0x123a4f7c1e103be 0x28a62318a07864e 0x2e9a515c0bd01b9 0x299a51bc5b50bea))))))) (q (q (q (q (q (q (w 0x17d45964a3d8ff6 0x299e2bb83e69497 0x223254ac57904a1 0x205c1f880b7065a) (w 0x1ad4224488d800e 0x11ca551c66f152f 0x2ade2bb830b09ee 0x2b162d383dd0801)) (q (w 0x2b2605f823b04e1 0x2be621488d107c9 0xf942e680231365 0x14ba4d9c00707ce) (w 0x18840514b1b83ce 0xd4a598c0070c0a 0x22c619088b1072e 0xf125aec1bf0281))) (q (q (w 0x502105c20d0416 0x2f45bc4b6f8c82 0x132c26287fc96ff 0x2e5e29f85ee972b) (w 0x169425484ed1255 0x11cc0e385049257 0x2cc25cdc57708ee 0x2e7605e80bf0182)) (q (w 0xf9c1f5830f1309 0x2e7e00385c709f6 0x155a5d0c4390bc1 0x1d2a5d1c1dd03ce) (w 0x2e962a885570386 0x3125d4c2a90b99 0x2eae137826d0076 0x178a5d6c4c5069d)))) (q (q (q (w 0xde422a45e3846a 0x1c3df4baf88ae 0x181600386048f7f 0x1822005c0070015) (w 0x1c4c24609800e 0x18560038614930b 0x1842461c0071185 0x1c3304611800e)) (q (w 0x198e00386628cc3 0x183a32ec0070cb9 0x1c32c460f800e 0x6be00381ae8cb3) (w 0x269251fc007147d 0x1c31a49a5800e 0x196e003865a8c6b 0x285252dc00714b5))) (q (q (w 0x1c4cb4a15800e 0x29560038a54932f 0x29624eac00713a9 0x1c4c44a59800e) (w 0x266e003899a9313 0x1f2256bc00715ad 0x1c03a47c9800e 0x110e003844280eb)) (q (w 0x2e3a3d5c0070f55 0x1c5c14b8f800e 0x1e00382229707 0x5b2111c3ad0c69) (w 0x1e7a5d8c6110caa 0x19c43574915922a 0x2ed630886609767 0x19225dbc3bf0e11))))) (q (q (q (q (w 0x1ba25dcc13f0c22 0x1fc4009800f0022 0x2eee30a835e8dd3 0x2ef621d8433170d) (w 0xb4c52d4bbf90d2 0x218a5e0c2f305f2 0x218e175870f10a2 0x2f0e53f87251519)) (q (w 0x124c1988a3f0e31 0x4dc13080931522 0x1c6c0b186ef025a 0x2f0c2c785a70e26) (w 0x218c39084b108c6 0x1c8c39282cb034e 0x13cc421841b0bea 0x1c7c16185a104ce))) (q (q (w 0xb0c2da85f5129e 0x218e5df870a8597 0x154c428811b12d1 0x10f4417809304ba) (w 0x1c9c20d82eb089e 0x9c42bc8490887b 0x2efe089871c92d3 0xe3c16185a1087a)) (q (w 0x1c9c259858f09e6 0x148c431836b0e32 0x168413385b50bea 0x210c2d3871b0586) (w 0x28dc39089e90596 0xb2e17285f50bd6 0x2bba21ec7550e41 0x120c38f40498092)))) (q (q (q (w 0x16642c384f309ea 0x218e2bf85d88b0f 0x93412780211771 0xca45c183729787) (w 0x182442d4bc5864e 0x2a0e0d78a8290b7 0x1a6a5e3c0811661 0x2eea5e4c447088a)) (q (w 0x56449d4bcb8612 0x8cc05e826e9277 0x2f3e09a88c4979b 0x13ac278859f0bb5) (w 0x2f4e0ac84a897a3 0x11e25eac42507cd 0x134c2514bd789ea 0x128c02384a097b3))) (q (q (w 0x13c42d085da97b7 0x58c0c54bdd89d6 0x8cc0b1826c97bf 0x2f8e2d385e497c3) (w 0x28f25f2c4ed09e2 0x177c5e8841b179e 0x13ac1b8836d06ce 0xdb604f80dc86cf)) (q (w 0xdc627684f10bdd 0xb945e7c4ed0bd5 0x1e3c04f836697a3 0x1d0a1b3cbdd0fae) (w 0x17d45ee4be7858e 0xad60db880f056a 0x11645eec4250fad 0xb9417d8bce97d3)))))) (q (q (q (q (q (w 0x2fae193834e85f7 0x181a5f6c5a50bcd 0x11ea5f7c2710af6 0x1f5a0aac47d02aa) (w 0xc343eb4bf187a6 0x2fd643585ee97e7 0x13b40ff84f10b4a 0x11f25fbc2fb0f72)) (q (w 0x6e40db87fb10aa 0x181a5fcc4ef09d6 0x200a4e7c0bd139e 0x1f945f88bf712a2) (w 0xf4c4a84bf18b4e 0x9ac4694bfb8fae 0x1e942d387e517e2 0x2fdc401857f17f2))) (q (q (w 0xbec3dc81ff05ee 0x1ee40ff82f897e3 0x2644614bf985f6 0x279c41783e50046) (w 0x1f5c2f083d30836 0xa9c14f865d101e 0x13c45fc829d054a 0x8cc56984eb09c2)) (q (w 0xbec3dc8bf71006 0x1f943d28bf10f1e 0xdc25f8c57f0b4e 0xfbc1394bf985a2) (w 0x8409e4bfd8536 0x1ee40ff82f697ff 0x2fc45fc8c0185f6 0x7140e4847497e3)))) (q (q (q (w 0x2fe62d38bf89807 0x301614f82a50cc5 0x18d2603c6150d29 0xc343e14c098552) (w 0x302e304885c8f87 0x11f43f288d30ff5 0x13bc275857f0b4e 0x1824193885c981b)) (q (w 0x9b42bc823b0926 0x2fdc40182d104e6 0x17c60685ef0f4a 0x62c096805100ae) (w 0x13c43d28163030e 0x1ddc25d81ff09da 0x21765f88bf71006 0x24d619880c11269))) (q (q (w 0x2f3a5f8ca7b0fad 0x1ee40ff8bcf90d6 0x4541174c0d85f6 0xbec42e8c0d0ac6) (w 0x2fea117c1b3036e 0x1e945fc87e5017a 0x2fdc401822f0e4a 0x1972117c7431802)) (q (w 0x10842e442fb8c8a 0x13b44e645638b5a 0x58c476826c90bb 0x2fde06780cc91db) (w 0x1b7a5fdc05f0319 0x11c19e4c018cc6 0x303e19387e4981b 0x18d2608c12d0499))))) (q (q (q (q (w 0x10944704c138a4e 0x305e0f18634982b 0x30661fc831f11b5 0xd4a60dc09f1321) (w 0x1c1402d8be5181e 0x17e45e84c0f8756 0x303e1e68c0e983b 0x120a60fc0551335)) (q (w 0x266c32e4c21825a 0x93c0e2865c9847 0x15406c899b03d2 0x36a612c23309c2) (w 0x10945544c27816a 0x11dc51984729853 0x30ae11a824c9467 0x1ee2616c23904d9))) (q (q (w 0x275260ec80b183a 0x2fa24eac32b0046 0x13b42b48c2f8756 0x30c6405822f09d6) (w 0x1c9460e8c150fad 0x2c6458584769867 0x109418689c50432 0x290c3eb8acd09c2)) (q (w 0x5ec26c87fb08c6 0x2752566c4b91016 0x11643168355084a 0x29aa4eac05f0972) (w 0x18d433185ad0da6 0x17bc16882f70402 0x169c5ee8b191376 0x29ae27084ed09e2)))) (q (q (q (w 0x1f945eec0bd0f49 0x27541da83ad14d6 0x17c23480df01c2 0x30cc566877709b6) (w 0x307439284871862 0x13ac617860a89b7 0xc7c316460b845e 0x13b42b48b7d0756)) (q (w 0x134411784ef09d6 0x82411a8a8293ab 0xbcc0ee826b049a 0xa9c486813505f2) (w 0x243602f80df09c2 0x24343c78bdd0059 0x37c4ea84d30ff6 0x200c305877700be))) (q (q (w 0x1c9460e880b09b6 0x27c186899089b7 0x243624b86108c17 0x2a224eac6490279) (w 0x2a261868a6b8842 0x2692566c60f0d91 0x8240c64bdd846e 0x1a8c1e24c2f8262)) (q (w 0x136c2fb87f08d47 0xc5423b44db9016 0xcc414d4c31826e 0x2f3a61ac1651867) (w 0x15ac1e687050422 0x2f3e11784eb09da 0x107c213839b0d35 0x2f3c3f8845908ae)))))))) (q (q (q (q (q (q (q (w 0xf404080231186 0x17c1aa80df01c2 0x159c25584e10c5a 0x13ac276856b0756) (w 0x12ac6074bcf845e 0x2f3c3bb84d71006 0x13b411785670ad6 0x1fc25e7c80b09d6)) (q (w 0x15ac1d58bcf17d2 0x8bc27584ed09b6 0x136e3928c1d1016 0x2f3e40785f11015) (w 0xbd41b34be989b6 0xf34382821110ba 0x30743bb84db101e 0x13ac2768be90ad6))) (q (q (w 0xbd6392880b045e 0x106c2ec857f153d 0xeac17a87f108b2 0x13b42788be90ad6) (w 0x203c405822f09d6 0x298422c42f589b6 0x36a185c3b50616 0x2fcc1aa43679336)) (q (w 0xeac1e6870500b6 0x106c43188888e0b 0x1fec38287f108b2 0x15ac25584d90756) (w 0x203c17a8bcf0ace 0x13b4278880b09b6 0xbd6392822f09d6 0x2e8226dc1e70cc5)))) (q (q (q (w 0x13ac27885a1059a 0x202e02f83548e0b 0x1c163a187050f1d 0x217632e81611185) (w 0x205a431c21305e1 0x2f3e3d28a9f817a 0x1e9440183270c0d 0x2fd45f4c3d30b4a)) (q (w 0x2fce39284ed09e2 0x1ee42fd8be90bc9 0x1c9427684f117e6 0xb4417b87b897d3) (w 0x169c5f283710bf6 0x2f421b8cbe90fca 0xdc410987b90bf6 0x200a1b8c2f50eee))) (q (q (w 0x2de4168816317da 0x2f427684f11052 0x9cc0b188029053 0xdc61b887d696f3) (w 0x20a63f288290f49 0x17221b8c3710fe1 0x2de25e8c5ad0816 0x2de63d285a5017a)) (q (w 0xa94454841d182d 0x16843fd878f0fae 0xa7414285e10b3e 0xbe45d7841b0766) (w 0x1384278845508ae 0xbd41b8877709d6 0x2bbc2d388288ff7 0x13b43fd87b90bea))))) (q (q (q (q (w 0x1fee16887770e4a 0xdc43fd8bf1101d 0x2f9c17282fc8ff7 0x203c15a85f504fe) (w 0x2ec30a422f845e 0x2fc411742b5816e 0x1fec17b87b91053 0x71c33047fb86e2)) (q (w 0x2664248855903d6 0x184430a85790472 0x1340c38ac904e2 0x2f45ef816300a6) (w 0x1f943d28803088a 0xb442f785a70b4a 0x1c9427084ed09e2 0xbd41b88777099a))) (q (q (w 0x2de42f747fb8ff6 0x22a627684f105ca 0x1f942d382e50bdd 0xbdc3dc88a915df) (w 0x1c9427684f10ff6 0x20a41b847fb8eee 0x1ddc3fd82130f72 0x8bc3dc482985ea)) (q (w 0xbd43bb87fb0426 0x17342138634845f 0x58c13885750472 0x16943d28803017a) (w 0x22a44c482d10bde 0x13b42788447088a 0x8bc57787b909c2 0x81410687b91052)))) (q (q (q (w 0x1ddc1b887fb0426 0xbd439284ed09e2 0x1c945e787d6845f 0x1f942f98be486e3) (w 0xdc45fc87e48eef 0x20a608387428ff7 0x1d3e231830d0e9d 0x1fc2454c20f05e1)) (q (w 0x70c2a848299052 0x1e3a5e7c55716f3 0x17d42f34be58b42 0x2f9e27684f10b4e) (w 0x2f921b8c3710fc9 0xa7431a85e1053e 0x81c20d841d0766 0x115c5d782f3041e))) (q (q (w 0x138427882f708aa 0x203c41482f509d6 0x2f9a1d9c7d70ff6 0xecc3dc87fb85ca) (w 0x20a21b8c80f06e2 0x1c121b8c37117e2 0x1abc21543b3813e 0x1abe1be86718ce2)) (q (w 0x104c439882f0736 0xdc427083b31572 0x1e9405e87f1101e 0x203c3bb87d70e4a) (w 0x108c22c43b38fe2 0x27401c88c28e0b 0x121430380df012e 0x13841e98bc9017a)))))) (q (q (q (q (q (w 0x22ca3bbc72506e2 0x16842f087f18836 0xbcc14e84eb09e2 0x382275c2f517f2) (w 0x27c411829f184a 0xbdc10384eb0f1e 0x1ddc3f28bf905e6 0xbd4392898b0f4a)) (q (w 0x15441d0883c89d7 0x1ddc3fd87e497cb 0x13ac3dc87a51316 0xece17a83b3101e) (w 0x2f401c803717dd 0xece1d987d689d7 0x234074c28d01d1 0x18fc30a89c30476))) (q (q (w 0xde42ac428d86be 0xa7449c88548eef 0x17241bc85508faf 0x17ec2f547fb89f6) (w 0x1fee3fd8634901f 0x24c12e87d704bd 0x1c940dc81b701b6 0x13c42f7858f0afe)) (q (w 0x13b42f5860304ea 0x20a422782f50a8a 0x6de11783b30b7e 0x19bc4cc84fb0aa1) (w 0x123416d867f0d0a 0x16bc138860703c6 0xbac0db85750ae6 0x17ac2d286031006)))) (q (q (q (w 0x13b427882d10bde 0x113c2df854509c2 0x111422382f50766 0xdc441487a5017a) (w 0x22ec3fd422f8e4a 0x200c3dc848d02ce 0x8e40ac892b05ca 0x9bc139831f036e)) (q (w 0x2f411789cf1682 0x6cc22384450f4a 0xdc427784e10372 0xbd41d987251052) (w 0x17bc17286028367 0x6cc3f285a70bca 0x16fc2a284ed09e2 0xbd41d98829089e))) (q (q (w 0x1f0404a8b8e8367 0xbac27089191312 0x113c2a285eb0c06 0x5a40f184470b7e) (w 0x1f9405e823304e2 0x169440187a50b4e 0x13c41b882d10bde 0x1c940d9878f09da)) (q (w 0x6de41482f50766 0x19bc32c84270a31 0x6dc2d782db0cfe 0x111c222827103c6) (w 0x1f941758233017a 0x17ac2d386030f4a 0x13b427882d10bde 0x16fc1b8854509c2))))) (q (q (q (q (w 0xecc3928829089e 0x6de0d9878f05ea 0x1ee43d28bcd15dd 0x6cc3c781b716ea) (w 0xecc39284ed09e2 0x2cb20d9c2f50996 0x1e020dbc6010872 0x15c424841b9861a)) (q (w 0xbd60b18ac8845f 0x22f2111c41f0445 0xed422c4371884a 0xb4c31a43b3884e) (w 0x13b6169865c89c3 0x13be178817d1139 0x1d0a278c26b05e5 0x24d20d9c1b30202))) (q (q (w 0x6fc17c472582d2 0x78c0f584908e87 0x22740be824c8f1f 0x18ca3d2c23305e2) (w 0x17323dccbab0016 0x60417b47d7884a 0xc3454a88aa8fcb 0xc3c1f547fb826a)) (q (w 0x118c44781889007 0xc344264829826a 0xd0c1f2484d917a 0x15dc125847690ab) (w 0x230a447c8bd1622 0x2ec06e48ab8142 0xfc0c54aef809a 0xe841cb8556965b)))) (q (q (q (w 0xfc401e8bc69683 0x6325c7c3d3102e 0x6325f3c019026e 0xe6c1fa4be9804a) (w 0x2fc62d08b3297db 0x264a5f9c1610c11 0x7143304bf58be6 0x63430881e3050a)) (q (w 0x2ec17b82f90316 0xcc41fa4bf981b2 0x2ae2607c2b50c2a 0x594198818b006a) (w 0xa2c14382f0982f 0x157c2394c1d8cda 0x105434d831307ca 0x2fe440b83f50736))) (q (q (w 0x13a404b809d07a6 0x18444618c1d0afa 0x25c04e83d3181e 0x105a60ec463182e) (w 0x29841f242918522 0x197c2be4c258626 0x14b20d6c4e9035a 0x5f44af829b073a)) (q (w 0x1b4c36f8a190dde 0x274377cc0f144e 0xf4c2318c25012e 0x5f41d0895e944f) (w 0x108423b869b111a 0xf4c33089bb07c6 0x184423182010412 0x6b404b809d1186))))))) (q (q (q (q (q (q (w 0x25c04e83d30016 0x30d46128a2708c6 0x289e12283d308c6 0x288e2fe84391445) (w 0xa842be828b05e5 0xf4c30886610b5e 0x15f261bc097013a 0xcb45204c39881e)) (q (w 0x230c0d6869b111a 0x2222446c3d30016 0x10aa520c5310b4a 0xc341f44c3b86b6) (w 0x307461fc3d3187b 0x30fc2a28a27048a 0x202461b86ee944f 0x307410982090402))) (q (q (w 0x118c61a8c25144e 0x25c04e824507a6 0x13459646ef987e 0x289e15a861507ea) (w 0x6a40f182b105dd 0x364617818b02de 0x10842058817165b 0x18241af86750c9e)) (q (w 0x231c19483211186 0xc3445e875914e2 0x9141e98a270e92 0x6b260ec097013a) (w 0xa842e541ad89ce 0x19740c4857108da 0x193c0d6816f186e 0x2ec46186090016)))) (q (q (q (w 0x25c04e83d301b2 0x26ea617c2010412 0x30de34d865d0842 0xf12620c42114f9) (w 0xca419086150d52 0x1d241868759118e 0x8442a28097013a 0x84c3d346a9983a)) (q (w 0x2c0d68bf9183b 0x2741e988170176 0x30745964c43812e 0x230c30486750c9e) (w 0x102c52a4b2d8176 0x22f4194875914e2 0x2741e98749061a 0x2cb41fa8c1d8736))) (q (q (w 0x310c04b809d07a6 0x91461f86ef0d52 0x2c0d68bf8965b 0x2741e980bb185e) (w 0x29c41af4bf9812e 0xf4c513830d1512 0x30be3ab8097013a 0x230c622c04d01bd)) (q (w 0x8241008809186e 0xfd41cd8c2f0426 0xf4c596875717f2 0x1aa46218097013a) (w 0x1aa61228c3f0dde 0x11541ca841d0d35 0xf4c22b83f1175e 0x1d843ac84588ddf))))) (q (q (q (q (w 0x6b437784471792 0x2ec15a88c30016 0x91435489d307a6 0x1aa661f8097013a) (w 0x2cd2377ca8906bd 0x18543774b2d8b42 0x2fe628085ca966b 0xf92354c6a90ec9)) (q (w 0x30de1af8c2f8626 0x1d5456484e51775 0x29c459a4c4382c6 0x1d241868c1d0eb2) (w 0x307604b809d0736 0xf4c3038c3f148e 0x1dea623c0bd102e 0xd7c3b78757165a))) (q (q (w 0x185445e840b0ec2 0x205c1e986070736 0x1cb404b809d017a 0x1aa46238775187e) (w 0xf4c35486070652 0x1e745a387308d53 0x106c20e84210f52 0x11da5a3c3d307ce)) (q (w 0x24c1f1840f11fa 0x15d4148866c91fb 0x2fc422a879c8523 0x16844f688fd0e62) (w 0xa442be48fd87a6 0x23f43d484210b5a 0x3094308888d168e 0x9141e984631862)))) (q (q (q (w 0x205c05d80b70d52 0x17844f587ba8523 0x23f62d085b5107e 0x2d1e4f685a11072) (w 0x21043ca4bf18836 0x7740b748418b42 0x2fc2623c189031a 0xfc43b08395073a)) (q (w 0x254c3ce88bd07a6 0x9844f085950e62 0x1aa406b85a113da 0x2c0d682b50126) (w 0x311c09683d3048a 0x2dc04e86090c9e 0x2ec1488c3f01b2 0x26dc3ca4bf1902e))) (q (q (w 0x1b41ca839f00fe 0x2fc43d48757166a 0x186c0d68c470262 0x1824302800b0c9e) (w 0xa4461f809d01b2 0x205c1f880b70176 0xa46354824507a6 0x104c44680b701b5)) (q (w 0x30c461a8291048a 0xe7e1e98463184a 0x1cc43ce85b512a5 0x31043de461b8f2a) (w 0x1cc408f879c92a7 0xa1c30d8953136f 0x111420a857d0cda 0xe7c04b888d0c22)))))) (q (q (q (q (q (w 0x118c61a8c31184a 0xa44354824507a6 0x186e1cd866a873f 0x111c06d82b50ec1) (w 0x622446c3d307ce 0x1341fa8953807e 0x3646234bf18176 0x307430483f50c9e)) (q (w 0x25c04e83d317e2 0xa1c11e89f69893 0x11c423785cf0afa 0x27de205841507ca) (w 0x17a2625c6a90f29 0x163c2ca82e50bea 0x31362d089ed04c2 0x17442e485af0559))) (q (q (w 0x15241af84710cf6 0x26dc212844707ca 0x31343d4875713ee 0x312409681311896) (w 0xe7c61f8093012e 0x1aa412283d30522 0x196433f82da8523 0x62c09881df073f)) (q (w 0x1345f882730472 0x30fc60e816113ce 0x2f440b83d30c0e 0x16842e4880c809b) (w 0xf8c160823104c2 0x1edc3a0857d025a 0x13a427383b914e2 0x30fc049804d09c6)))) (q (q (q (w 0x13635483d30522 0x13ac14642918eca 0x28ac209837d062a 0x181c1cd83e707d2) (w 0xa3605e881707a6 0xd7c222811f0edd 0x1dd42318c0f184a 0x205c1e986070736)) (q (w 0xb9451b49b7817a 0x28de27580de93ef 0xf4c303839b166a 0x26dc3b989f70ef6) (w 0xa34396809d012e 0x1d5c05e88170eea 0x26dc3b989f70ef6 0xa3404e80970e5a))) (q (q (w 0x1343ba87670522 0x1aac215404d8d52 0x5040d2866c851b 0x103c623857d0523) (w 0xc843e4864f0c92 0x1824308837300be 0x2ec05b80bd056a 0x1e9a354c37d07e2)) (q (w 0x1f263cf8731093e 0x2f400581ad0d51 0xc9c18780bb016e 0x12762d7849c8d53) (w 0x108433586350d92 0x2cd62d785ca936f 0x9141f386a907d1 0x1aa640b83d307e2))))) (q (q (q (w 0x5040c581a302dd 0xbba60ecc4716ba 0x6940d181c505be 0x30720d1cb5d0282) (w 0x18443278649064e 0x1aa404e80d90c12 0x2dc05e804d048a 0xf4c1f888170176)) (q (w 0x18b41cb835e834b 0x2f415a800b035a 0xa3205bc3ef016e 0xa4a146c66b136e) (w 0x28e405b42ef9342 0x2bbc0d28413048a 0xf4c1f383e906fa 0x26de2a888088d53))) (q (q (w 0x1aa6354805f01b9 0xd4224ec2a10939 0x6941f780d907c6 0x84c1e24aef8d52) (w 0x1e540d1818d0422 0x2dc5e4835b0c5a 0x1a9433f88c307de 0x1844324800b035a)) (q (w 0x91405e80bb0c12 0x68e3048a96816f 0xd641bb84590176 0x2bbc1f280b706ae) (w 0x2740d2804d07a6 0x2de35480d9012e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,144296340689138473143709463432919091658756),(4,6510313489),(5,220453289377796),(7,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,85771705958532),(19,1153060607592603709),(22,8412530502476195242009),(24,13691822245),(34,1108004270019068039),(36,76473634974205726409867453),(38,54710091912000628987699225),(44,22541666254865),(49,495452590436589606),(51,15906414724),(55,71333560125763489279221905),(58,17614360193288141120020833650325110788),(65,10404378035472652779547),(71,1130538760830238870),(83,5192923287630503966083896024932393),(91,3894670828974063767499042231361559),(100,84122774044758),(102,118761685827734),(114,54431530385428),(115,698235057715145910666859528210),(116,155037179830299),(117,118209647976595),(118,1126003273486475421),(146,9076870059187202670742),(147,77380587593332632860598448),(148,140753998692475),(149,1639378441399312433),(158,10773132750418941878276),(159,10773348923201055662084),(160,10773348927599370608644),(162,73752924623204367514050724),(170,604186074354943536044875022504),(181,10846928735012546469894),(182,10847144907794660253702),(183,10847144912193109417990),(206,139103590424749),(209,29017724957491953632591876),(211,139104396042430),(213,9298285040065083605182),(215,1806001728584532012),(217,235),(219,1139540463197888669),(220,3837377677627222302761),(242,30239925592079),(244,30240126828564),(261,831924723608170158329017245737),(268,454914145603756037),(271,1085496168560468145),(272,8892384585358490443921),(273,2535563673064669888497507639869484),(276,1040450275608019076),(279,554003234286264358),(286,14351828127814722674706),(298,1085491220020134095),(299,563003285574426644),(300,846777897163456660),(305,828761848849604741),(307,1139544861982597308),(317,833250047998459944),(326,1248986027458586662751958940080021878379757612),(328,8194816467083355486296141260275716),(333,56631627399206),(346,1842020078028251140),(347,60480052568102),(357,1139516820744765464),(359,1139539361270186141),(364,174826644299830),(366,414377897445457925),(368,128655814025388),(375,698235057715145910666859528215),(378,463918594066292755),(381,1319612968828518444),(383,15302434981),(384,109411205955716),(385,116008275722372),(386,124804368744580),(389,468429893161197645),(397,13691822212),(398,15302434948),(411,118761685901447),(413,117661570228358),(414,126457663250566),(418,44534985859094),(431,1837526928123871308),(433,112709740839044),(435,1787959290313736196),(436,113809252466820),(438,382835107062530056),(439,120406322233476),(440,563005485268770898),(441,224307217989731),(463,3910998008641085620268),(473,8389402701),(476,58830852235300),(477,3837377657284981891077),(509,3285287),(511,8744567407048492089396),(521,52232909922324),(542,69518842933491073288577048),(543,138553499295900),(545,230282539526668469289428901894),(562,213861857525859),(575,1062977070777794724),(578,47832447000596),(587,56631627014151),(590,901258131664140871547753029676),(591,1139543212245295261),(595,1071984270166769830),(621,15089936610131060293671),(624,2150158270771006113740977324015660),(629,391843405828792327),(630,119687567144360528807575596),(631,19647332235249081842475045),(632,292766964819222551),(641,13429734148748914294828),(642,13429788193594314162220),(643,13429788191944442740780),(652,563000534513369133),(654,633901773785923822537653264552),(655,1135039063399170220),(656,9298244508218461790415),(661,1648379043718676558),(662,1648379043718479918),(663,1648378493358686254),(673,9445859000902171279566),(676,8389484636),(687,1837528577726980174),(689,68726725238869),(690,16845750444),(707,485326600881513494463178973208),(729,1819522427433730106),(751,1153060608667254972),(753,382838957635182617),(757,17181819070),(758,1135032458745126981),(767,3837206524347902402585),(770,213856219611140),(771,391858252256043033),(772,216055242866692),(773,454910295635566617),(774,9335097462319832473764),(775,1751958533056086060),(776,222652312633348),(777,3318039),(778,224851335888900),(779,3984965149813551693844),(781,14352044323139375169607),(782,1031423831812808851),(783,3285261),(785,68725181653069),(786,3252501),(788,3318037),(789,3350805),(790,468418346409599001),(792,3252503),(794,32039854985043497118449708),(795,3350807),(796,3219739),(798,3318043),(799,3350811),(801,3219749),(802,3252517),(803,3285285),(805,3350821),(806,3186983),(808,3252519),(809,138553565610048),(811,3350823),(812,1769972931565568044),(813,262462330902642123870004674578),(814,1783483730447679532),(815,14757656497436332810258),(816,1819512527466643500),(817,1842030525603495980),(818,688192),(819,468430992874135631),(820,3285297),(821,1751958535203831884),(822,14905230450026009223186),(823,1769972933713313868),(824,37480611550193828399530060),(829,3350845),(830,3187007),(834,3350847),(835,563012082606809105),(836,3252549),(837,3318085),(838,37782953708079925550268453),(840,3252551),(841,4612172464368527114300),(843,1824016129241759820),(844,218259904036963),(845,1783483732595425356),(846,222108194734179),(847,62126970707985),(848,1837536825943212090),(849,277330608876325199904686833680),(851,3318097),(855,37480611550193828399530053),(856,3318109),(861,3318111),(862,756685010740740136),(864,3187055),(865,3219821),(866,1026900988382969956),(867,80273342496852),(869,981897982156210240),(871,141304223629366),(874,1134987379439861884),(877,1080944183911415920),(880,963850593599782998),(881,80273342496822),(882,1035908187637710950),(883,684627416702812184),(884,1008926177124515936),(887,123315045764147694751301708),(892,657604719426961424),(898,53332018856013),(902,4575283472122811891761),(907,810728206269186100),(914,468430991934283783),(917,68726255427661),(922,3984965149811403989012),(929,35738154803237),(932,454910296977645593),(933,37480722248671019093557292),(934,9445872508401847296206),(935,563012082741321813),(936,604183958513249628683049336892),(937,633901773896662859063968047278),(938,495452590638030889),(939,563007134804648013),(940,468429892288651341),(941,563007134804615245),(942,1139543212581118133),(943,454893802491289620),(944,15053020599040051159118),(948,3984965149812410720297),(955,4169450606598961078320),(960,3837377668281373466665),(967,468430992672546863),(971,1134992872366907445),(978,2398355985748178935849),(981,262461424171356899302904479748),(988,212944427136656475319624056836),(991,262461424171356899304313880582),(992,32989040254996),(993,3837386693624247787561),(994,1035926876180766772),(995,9445818463007429943472),(996,1139510219044061238),(997,62126769553425),(1003,563017030140862524),(1010,292768063391326217),(1016,14831984737),(1021,454910295165706260),(1025,50583239294981),(1029,468418346275381273),(1031,130856984780990),(1033,56631157776466),(1034,131956831232054),(1035,51682885672982),(1036,563009333223923780),(1037,382838957366747161),(1038,9002880402216092672153),(1039,118761685926086),(1040,3837386676579804168214),(1041,46732801155094),(1042,436895898602676292),(1043,17181819091),(1044,262474724200294771623815618598),(1045,34088551882774),(1046,1153060609002873052),(1047,50583374045204),(1048,118761685926038),(1049,138546787385408),(1050,9002857885867424587923),(1051,495453140528439366),(1052,1139544860908855484),(1053,8892186424225972928654),(1054,3911137635074820390988),(1055,1139543211641372853),(1056,1139531664151019574),(1057,139102986444981),(1058,1139534415548293293),(1059,1153054011463360684),(1060,123155570753600),(1061,140754267586753),(1062,468429892758446116),(1063,833201119059836952),(1064,833265441161150488),(1065,1153060609204256956),(1066,414377900465774601),(1067,1139544861244620988),(1068,1026943867390058592),(1069,1992356458997280194564),(1070,2150079035656061487387155575750660),(1071,5132068673494926788624137593684016),(1072,9445872508951536042172),(1073,508942496182009897),(1074,9445872513898734166197),(1075,15301681206),(1076,9445872513898734067869),(1077,12818325552),(1078,833250047327371304),(1079,9445872508950931939516),(1080,9445872508949925167261),(1081,47834460618772),(1082,1080989265095893016),(1083,810732052009189428),(1084,86321931223104),(1085,1153060607593250925),(1086,1139534415481462938),(1087,9445872500154570506445),(1088,46733808001044),(1089,9445872513899069612189),(1090,62126769537041),(1091,45633759518740),(1092,140754468913390),(1093,83572547723273),(1094,262472608284899506939419066372),(1095,31435797966661147397955637),(1096,1139539361270243502),(1097,32989040255012),(1098,139102919516317),(1099,15436415081),(1100,9335097462319832735908),(1101,9002839869819446263869),(1102,34088551882790),(1103,633901768398830479985848262697),(1104,3984965149814021595204),(1105,9003074085041039228997),(1106,604186074354943536038968729682),(1107,3837377660034230853670),(1108,508942496182009901),(1109,14647097629632178044934),(1110,1026926273861558336),(1111,1080989263283986486),(1112,468422195707240456),(1113,7584096348),(1114,633898146676441616215547707565),(1115,9445818464106941382829),(1116,68723839246384),(1117,563017031214440493),(1118,55531511914578),(1119,14026547292),(1120,130300517498972),(1121,218254266122244),(1122,414377898519330836),(1123,454902049835130905),(1124,1026919676791791668),(1125,563000535318700052),(1126,10133643284),(1127,125350030385206),(1128,563017029805252677),(1129,56631627538470),(1130,81919790981188),(1131,8634116660276118233255),(1132,508960088904769544),(1133,508960088904769561),(1134,382836208453320729),(1135,508963939007643716),(1136,4612100396326712680473),(1137,475423382946137693177195593753),(1138,4058752127206357917734),(1139,563009333223923732),(1140,554002134774620228),(1141,1053946228801650845),(1142,3837386676580274069545),(1143,68725651431484),(1144,563000536661000252),(1145,508962288934977606),(1146,73753035317191154129543332),(1147,4169419059958408093734),(1148,382835108740366361),(1149,810733700538114069),(1150,5131994381376534317065538040889408),(1151,92368640614409),(1152,3800484172986658922532),(1153,135255903920318),(1154,30238247550983),(1155,1153060609338491070),(1156,30240126844950),(1157,29138735923205),(1158,14942326625993236824068),(1159,563000534983155732),(1160,29138736037907),(1161,16510730427),(1162,126459138875446),(1163,563017031214735452),(1164,563017031214342189),(1165,35738154770449),(1166,15301681236),(1167,9445818464106941358256),(1168,508933148923707417),(1169,468400752277372953),(1170,495453140528291910),(1171,4058752127208035762198),(1172,604186074244114431924260602004),(1173,8523413684433733386406),(1174,120411020517574),(1175,468429892288282644),(1176,8412580035474758303764),(1177,828761847171096613),(1178,3837386685925653004295),(1179,4169459613796739186697),(1180,563017031214735420),(1181,9076870067985173766183),(1182,9076838540034976899143),(1183,6936804533563037032601),(1184,508963937061052424),(1185,131956697014356),(1186,633901771609009859601386586180),(1187,9076843046387409543207),(1188,9224480049370058178727),(1189,846777897162416149),(1190,105014636109975),(1191,9445872513900143747260),(1192,56630687973398),(1193,3837242545447534395399),(1194,609139043659283615057878253734),(1195,1022418282630906004),(1196,468418346275381265),(1197,62129655119889),(1198,8449437547608159715461),(1199,495453140528439334),(1200,137455463809135),(1201,1080943079768596521),(1202,454892702778163205),(1203,139104731644129),(1204,4058752127205888016406),(1205,468429891281420293),(1206,1080943081043664937),(1207,9076870068535266418886),(1208,8855301925678172479529),(1209,1153056760711856300),(1210,9261364533069014925476),(1211,1153056760241963180),(1212,125356406022196),(1213,138553766936681),(1214,4169432557562009690129),(1215,454896551270432809),(1216,9002857885867424759941),(1217,4612172464368527310884),(1218,32039670540121858879045636),(1219,508963939007627272),(1220,3910998008641286946860),(1221,62128917225549),(1222,508967238012510256),(1223,465521072037195040879723323460),(1224,382843355748802580),(1225,140754468913342),(1226,549493036112371767),(1227,37480611392548597437677612),(1228,15053052129185513554001),(1229,1787959290313760772),(1230,4058752127208773836841),(1231,62126769537065),(1232,155037179535383),(1233,14832672933),(1234,3173083187703512612868),(1235,31434395847458016481959944),(1236,31434395847458016481976328),(1237,604184865318294815096062640276),(1238,62129588469808),(1239,5132068673492159736476835082936368),(1240,30239858483222),(1241,170161456337568176345753887287366488571910),(1242,118211594469526),(1243,8854932610720404930640),(1244,2150185511194600153239281331511302),(1245,68725651284027),(1246,134702322122836),(1247,118761685827607),(1248,34088551628819),(1249,34088551653395),(1250,53332421550148),(1251,140754468659390),(1252,626473226744648405331644784657),(1253,56630687506451),(1254,17181818943),(1255,391851654649405465),(1256,626473226744986180251969921072),(1257,2751668246),(1258,14905203422929881440260),(1259,16980304065),(1260,12885426192),(1261,3837386691973973729321),(1262,77380587633871627382005948),(1263,34155991781788153232621605),(1264,58035376132517817715196052),(1265,1108004270019067927),(1266,33539064520742),(1267,391858251249369095),(1268,139104731275454),(1269,1067415241476603984),(1270,139100905971776),(1271,3837386668333064380454),(1272,4612194982366664212548),(1273,68725986992208),(1274,16912310332),(1275,16980435137),(1276,137454927143102),(1277,68725651152941),(1278,12684107838),(1279,37480832969667857997201452),(1280,16913014908),(1281,106115557138556),(1282,68727060832341),(1283,495453140528414807),(1284,12819341377),(1285,292768064330915862),(1286,247725470584791078),(1287,486445941139406933),(1288,37782769240639187515318308),(1289,37480832969667857997201457),(1290,277330607695589446404865884176),(1291,3984965149810598518789),(1292,13429788193594314162225),(1293,139104731668718),(1294,139104731668711),(1295,139104396042455),(1296,468430992672219143),(1297,76473450434678256271859860),(1298,468427692124086289),(1299,8295763045718866621333201490165764),(1300,495453140528439383),(1301,391843405828882440),(1302,139104395911358),(1303,3837107435808439205893),(1304,1139542110049312935),(1305,722988418740655753939327975428),(1306,85770296369245),(1307,391843405828898823),(1308,46731995848709),(1309,486445941273698340),(1310,1026940575633997924),(1311,262473817100029646078455365636),(1312,140754468872423),(1313,468430992672825423),(1314,2751668244),(1315,30239321432071),(1316,468429892825489444),(1317,1139540462862344349),(1318,105007051849766),(1319,1432212305764409390),(1320,9445818460808339390640),(1321,486445941273698372),(1322,20605184100368234123130370946324545540),(1323,118761685434439),(1324,307042983687456031321362907180),(1325,14905446628855839596585),(1326,990891432146198592),(1327,141295566585920),(1328,3837377684776262672452),(1329,140753663484094),(1330,9445868005349290639462),(1331,54432000286740),(1332,118761684787223),(1333,68725584339012),(1334,15302402148),(1335,135255903682683),(1336,58830852235332),(1337,1153060609338515663),(1338,9445872510601608528045),(1339,277331515939669833294834925612),(1340,262474119257702077044296835078),(1341,68725987065941),(1342,68725651497020),(1343,139104395632813),(1344,981902380337037398),(1345,3910993502292410744876),(1346,9076807008793224478870),(1347,135255903985854),(1348,68726255476821),(1349,626471413061316077540284399773),(1350,1108018015189344428),(1351,3837386668332527419400),(1352,463926292258414633),(1353,6510313551),(1354,54429382639636),(1356,3837138965954975301639),(1357,1153056760711733420),(1358,77380329338916698022387869),(1359,423386199433338905),(1360,9261364504478491115668),(1361,3911142141423495266380),(1362,1108003719926571031),(1363,1134960438653132854),(1364,6789217039383924539477),(1365,37783101295547713162223684),(1366,1080983771162443888),(1367,137997098778716),(1368,68723839205421),(1369,74357498236005667501834374),(1370,103912238317660),(1371,508963939276185677),(1372,47834460635158),(1373,633899657944423629340345499793),(1374,1153058960071073967),(1375,15053002578593220976646),(1376,57181114851396),(1377,98414478770258),(1378,120410953269398),(1379,8892393621698427617449),(1380,47832447107091),(1381,3837386693622905684015),(1382,1643872141999194156),(1383,10536779792),(1384,688144),(1385,463906499438460975),(1386,463901001544548359),(1387,17614360175956980570034520299795529732),(1388,468430992672694351),(1389,109408386940996),(1390,609123927916993239555825434662),(1391,1765472634030112814),(1392,563017030878896181),(1393,131407076188294),(1394,6510329873),(1395,9445872513900143747292),(1396,4612194982366663966780),(1397,468429892288561160),(1398,1108009217821393049),(1400,7584096350),(1401,4169450606599229276177),(1402,62128917282833),(1403,62129319985231),(1404,563017029335531597),(1405,73753367372096930460377261),(1406,131952670482472),(1407,9003074085041173471396),(1408,10219973651727947276364),(1409,6678478045741919027240),(1410,414377900465627161),(1411,37480832969667857997201445),(1412,1319612970976264268),(1413,2150158270771006055183735801028612),(1414,508963937061117969),(1415,4169459613797343305745),(1416,55531511914516),(1417,53332488708183),(1418,68725987041367),(1419,68727060832333),(1420,68725651284013),(1421,1648378493358686247),(1422,140753663148207),(1423,139104396026076),(1424,73752924452054386326446228),(1425,8449455562006065258644),(1426,140754267545831),(1427,441397847553171511),(1428,140753663287486),(1429,38487470710792),(1430,139103321890973),(1431,8449478083853298245780),(1432,1918569481602930360324),(1433,1139544861244358813),(1434,68726724984891),(1435,9335151503315935076509),(1436,139104731668655),(1437,4612068860133533720601),(1438,76473561187228334476247204),(1439,1677901841),(1440,508963938873499696),(1441,549493036112338997),(1442,138003206561927),(1443,76472675473229740176441408),(1444,73752924434039987816964244),(1445,968373436022988947),(1446,77380144857966262831538351),(1447,9003056070092773687460),(1448,120960977617050),(1449,1139544861982818492),(1450,1135039063399170237),(1451,1108005919353659527),(1452,4169459613797343305769),(1453,562985691106394148),(1454,10773348927599706152964),(1455,2597141),(1456,139104395911343),(1457,128108541542441),(1458,9445818460806795878576),(1459,74357424381469331744735366),(1460,563003285440184388),(1461,1108005919353659542),(1462,1648379043718479911),(1463,14315123789751604518916),(1464,553978492321488944),(1465,89162411699641512257749008),(1466,68723839320117),(1467,391859900516835353),(1468,4169459613797343174701),(1469,119860593524820),(1470,1071984270166999238),(1471,423386197419933721),(1472,1085495069048881318),(1473,1842018980395655174),(1474,563003285440069692),(1475,981897982155882520),(1476,139103322136766),(1477,16108011625),(1478,633901773896676369865131942062),(1479,28412966877247168307175428),(1480,436900847076040773),(1481,3579091739247999860805),(1482,16107995241),(1483,1126035162276544687),(1484,468429893161099300),(1485,901257829432703996034072281156),(1486,3209981195393813356548),(1487,2535581007852476976026658422292486),(1488,76473782561670216627486877),(1489,508963937866604583),(1490,2515298598550983041090666382344268),(1491,140754267463870),(1492,563017029805154349),(1493,84023517582450822507331602),(1494,55530706485316),(1495,6510329933),(1496,30829305680793252013326340),(1497,1571814550109012044),(1498,32038674249289996760563716),(1499,1134986279256858705),(1500,30224768984008543076139012),(1501,32039854985043494433767428),(1502,9335047910074916995096),(1503,106113073414168),(1504,14905446628855973863465),(1505,247606143699950350403966746630),(1506,30226798337552225449451541),(1507,1918569482702643314692),(1508,14610298741271156154444),(1509,262470492295739758670963064836),(1510,391847256133115929),(1511,508967238012370989),(1512,68726725271643),(1513,9076870067985174806567),(1514,563003285440184340),(1515,4612194982366663966756),(1516,74357830308926942525276326),(1517,9076870068535266394247),(1518,25993897608793307228454916),(1519,3837386668332997222408),(1520,463904850171043881),(1521,140754267521239),(1522,2292179712301495970491870718066764),(1523,3837377657284981858309),(1524,3837233542096905895941),(1525,468430991934488644),(1526,427889798859579414),(1527,3210048751038498021398),(1528,31435281412766895853215751),(1529,14499388562457818710020),(1530,139104731537598),(1531,118761685827737),(1532,563017030409093165),(1533,468400752277356569),(1534,31133566525269388095316006),(1535,10773132750418941878293),(1536,1652879341253935148),(1537,468429893160902701),(1538,15089914069593136472110),(1539,179771359150084),(1540,2535563670948496279325650048204846),(1541,3172948079714691497988),(1542,126457663250599),(1543,123616465476733266517180420),(1544,90713736257586),(1545,2292187139941694766760776815820844),(1546,4612122914324849532953),(1547,31435871731119442756968455),(1548,609131789255712054971575115801),(1549,382843355748802585),(1550,400220582430492951235215441899464352120836),(1551,1787959290313760777),(1552,9003074083391570214949),(1553,262460819782234068283491016708),(1554,3837377684775725842509),(1555,30238247649299),(1556,6789217039383924580437),(1557,32989308690468),(1558,34088820334630),(1559,454914145604223053),(1560,3837377684775725506565),(1561,463926292795146247),(1562,463926292795170823),(1563,1010191112317746775529590767694),(1564,441403896880578610),(1565,12839492374438441771084),(1566,55531042127892),(1567,55531176370196),(1568,68725584339004),(1569,17115859191956264768328781549573029892),(1570,22541666271239),(1571,727940178934492589958258294790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080910,get4 s2080910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f405dc1050e61 0x6b61bf83e4834b 0x19fe1ac83570891 0xf94354c37708b1) (w 0x69405b4a978ec2 0x18545ae8bf0816f 0x15f20d2c64b144e 0x192460e4a278b66)) (q (w 0x2bbe30486110c9e 0x274a5f8c30906bd 0x2d740c540b7816e 0x7ac16d4c498312) (w 0x313605e87649897 0xd0c06e4c4f816e 0x740704c5187ea 0xf4c1f4888d18a7))) (q (q (w 0xfa46278c50911b 0x31441f44c5587a6 0x31366268c5187a6 0x23ac3bd81db1365) (w 0x8c411c825d059a 0x1a741af84150afa 0xc9c19486110c2a 0x1dd41e987650502)) (q (w 0x1d9c1cd87710b46 0xe6c0d149b38366 0x35c18489b28347 0x26ce1e983f5102e) (w 0x26ca62bc2170ab1 0x274049804d07c6 0x313c62a872d012e 0x1dd455149b3816e)))) (q (q (q (w 0x316620583f50736 0x31642148b370ef5 0x1dbc4d983e50836 0x1cb402687710b46) (w 0x2dc1e98c4f102e 0x26ce54b835e809b 0x111406f80390c2a 0x25c04e8775009a)) (q (w 0xf4c1fa839b18aa 0x41405b8c4f102e 0x1eda026c0b70e5a 0x2de27184e915c2) (w 0x19de15781af0ced 0x38259bc09f0ef9 0xf4c1f483f10686 0x2cde40b80bd166e))) (q (q (w 0x1e1a336c6110cd9 0x13404f88fb020e 0x123c6234c4f948a 0x18d432c83a10c9e) (w 0x31560c4818d03ba 0x311262cc3131049 0x2f241af88c3056a 0x25c04e8445088e)) (q (w 0x316459b878d111a 0x6944d94c4587a6 0x223404e8097188a 0x111422383d30f1a) (w 0x696627804d166e 0x27c4468b770f45 0x1346278b37034a 0xa9409c8252834b))))) (q (q (q (q (w 0x1d8c04f8c4c966f 0x2fe2026c04d034a 0x2cb43944b778552 0x2cb6388871d0e16) (w 0x169429f82e9120d 0x16d4441873097f3 0xb2c3944c458be6 0x194460e42cb8e22)) (q (w 0x3136335869b0c82 0x313e2be82691891 0xdcc32086571839 0x31143be4c5988ca) (w 0x103c6264c458f52 0x2bbc0458c590afa 0x19242078c4e989b 0x18441af8c4f86e6))) (q (q (w 0xc9c62680bf0c2a 0xdf41e983210686 0x17cc4164c5b807a 0x1e4c3c4879118bb) (w 0x184c0614c5f8f0e 0x205c1878c5a98c3 0x61a62dc3d307e2 0xa841464c638282)) (q (w 0x2cd2146c4210c6a 0x127432c4b358542 0x311c327849d8d86 0x824109828d065a) (w 0x940c6818903ba 0x2eea361c37d003a 0xfa25ddc30f0642 0x30fc1e983e718b6)))) (q (q (q (w 0x3196283855098b7 0x2eec30a8611189d 0xc9c1a183d3061e 0x313e1be803d017e) (w 0x21063d488410ef9 0x1e8a633c2131359 0x984096818904d2 0x1d042e580ad053a)) (q (w 0x20242fb882d101a 0xf9c20d881718ce 0x15f411885a309c6 0x31a627483d309ce) (w 0x1edc40ec81d0e81 0x168c118834318d2 0x1fbc3c687f90afa 0x316c27484e70e46))) (q (q (w 0xfc41f4804d187e 0x57c31a4c3f87a6 0x21a43984c5b865a 0x1ea43d385b50be2) (w 0x27b447e4c698426 0xa242be48fd8f7a 0xd0c6278c4c98d7 0xf4c409830f0642)) (q (w 0xfc4186803d06fa 0x1d1a626c81707a6 0x622627c1171086 0x984134812d0686) (w 0x2b416682310f46 0x20343a0857d0b42 0x13a427387230f1a 0xfc461f8425189a)))))) (q (q (q (q (q (w 0xf4c40b83e707d2 0x313c1654c3f809a 0x28be00c8a2e989b 0x313e00c80210319) (w 0x31b63d8810d0e29 0x1e7439885f31105 0x1a8c1aa4c6f8b6a 0x10843d18c718642)) (q (w 0x84c63787a90852 0x2e3c00c8c4f0422 0x31ce1e983f107c6 0x1fca63ac10d0e75) (w 0x31d41668857107e 0x31de2df85a1165a 0x1c2c375c11d0dd5 0x4343fa4c798e3a))) (q (q (w 0x13a4273857c98f7 0x10a42108c7118fb 0x9a463b8c7918f6 0x313c0c482110426) (w 0x106c5c780190042 0xf4c1f8881707c6 0x30fc0268c6d18e6 0x31ce080873298e3)) (q (w 0x17c44344c798e2a 0x21a62da870b0e4e 0x31fe1ca839d0aa1 0x320609782a504a5) (w 0x320e09781c104a5 0x11e43c081c9055d 0x8c1868aee990b 0x120c23387c495df)))) (q (q (q (w 0x94c0e48504990f 0x311a644c1350e6a 0x311a645c343064e 0x62432e8c5b0ca2) (w 0x323641687a698b7 0x79c2aa4c8f919e 0x2df2648c2050316 0x324e269853108ce)) (q (w 0x325601e813310b5 0x296a64bc03d10b5 0x325c00e818d18c2 0xf464a8251046a) (w 0x297c64787a898c3 0x141c11a865d1922 0x1a7420784210afa 0x1b4c1938bbb067e))) (q (q (w 0x185446186110686 0xf4c0998135025e 0x322a64ac37d0836 0xf41f486090c9e) (w 0x325e40b83d307e2 0x316c3398421055d 0x63464181dd0c1e 0x8d464b801d0312)) (q (w 0x318464a825104a6 0xf41f383e906fa 0x19ce40b83d307e2 0x156464785f30fe5) (w 0x120c2798509067e 0xc1c20d879f0b3e 0xf4c207857d08c2 0xa9c09a812d0f52))))) (q (q (q (q (w 0xc843354c618402 0x320e1be842b0d56 0x15f432e83270d31 0xa9c641840f18c2) (w 0x4bc09a83d3053e 0xc9c34b869c98c3 0x17142be8c8f8642 0x20e264ac37d1906)) (q (w 0x1ea43ca879f0b3e 0x106c1e98c950842 0x1a5c5134839853a 0x20e264bc321191e) (w 0x944127813518c2 0xf9c1f48673046e 0x30fc3d183d307e2 0xb1c3ca4673809a))) (q (q (w 0x81432e48398e62 0x108434d4c61841a 0x10e439e4c998852 0xb3c39f4c9b8fd6) (w 0x14244a7848308ce 0x1d1264ec1b30b3e 0x30aa64fc7f30872 0x31c462f4c2b8546)) (q (w 0xd0c5774c5f8836 0xd5c61d4aef864e 0x31c603f821a9877 0x20402680a110b5) (w 0xf4c1f8803d0ce6 0xde45b94ca1902e 0xd5462382110426 0x2e3c00c8021189e)))) (q (q (q (w 0xc841938aef07ca 0x20442d4b7387a6 0xf4c1f8803d1947 0x1345b94ca5902e) (w 0xfc401e86730102 0x2dce650881707a6 0x11b403f85510435 0x195c0b7421b8306)) (q (w 0x1084190832706be 0x77420d88410852 0x313c3d1818907ca 0x329400c80230042) (w 0xfc401e8673009a 0x2dcc650881707a6 0x2eec34e8c3882df 0xf9c1f4813506fa))) (q (q (w 0xf4c1198c7d03d2 0x5fc1aa4657864e 0xb4c1bc8673913a 0x15f420786a10856) (w 0x8cc1e98135178a 0x19725b9c3e30d66 0x7b2650c18702b6 0x296c16a815b03ca)) (q (w 0xc245dd85b1000e 0x2dcc5e283e50afa 0xc84193852b0cae 0x1b7c30883d318fa) (w 0x4bc09a82330c2a 0x32960b1807483cb 0x103c653c2890d41 0x167c2eb84829953))))))) (q (q (q (q (q (q (w 0x279463081869957 0x28409981e8995b 0x32bc3088656995f 0xbc41a189a68caf) (w 0x92c5b9821307ca 0x32bc30a83d303ca 0x79605f80c10cae 0xa9414f8a5b1941)) (q (w 0xd7a4d3c233049a 0x310464c85d1035a 0x31f44d3824b03ca 0x230c30a83d30466) (w 0x30432b8caf0c22 0x22720d6c321017e 0xa3c33941e582fe 0x103c21586a106f2))) (q (q (w 0x62a339c6b307c6 0x1c0ad889d03be 0xd0c184835f0b62 0xf4c097867307ca) (w 0x632003c3210466 0xabc1f281c10686 0x1c12682891952 0xf92003c23307a6)) (q (w 0x32642d682af97e2 0x31f45e2857d000e 0xc8433a83d30466 0x16c649b818c800f) (w 0x16c40c0812b06a9 0x14140d489e50a5e 0x326452481c9190a 0xc3445e81b90ed2)))) (q (q (q (w 0xc9c0d68007026a 0xf4c1198c7d0642 0x19d430a86df0da6 0x30432b8caf1186) (w 0xdfc2e84007817e 0x1ff442387f68257 0x2ce444841ad8366 0x14246438cab0b16)) (q (w 0x6e60d9859f129e 0x15f22d8c4671955 0x19ce1368657851e 0x17223b4ca5d0f19) (w 0x1345c749378aea 0xf4c1f88007187e 0x317a52ec16f102e 0xf9462782eb0426))) (q (q (w 0x1c61f8a5d0046 0xf4c0b7881707e2 0x2ce40858c6c9673 0xfc4003804d165a) (w 0x2ce61e9816f102e 0x1a942d7820b0cc5 0x1a641af866f0afa 0xde459c8c990842)) (q (w 0xf94627832106aa 0x31f40b1815b0046 0x8400c818904d2 0xfc40038c3f14ba) (w 0x82e1e9816f102e 0xa4c1e282110565 0x1b44208867b0d4e 0x141452c870d0da6))))) (q (q (q (q (w 0xbba159c54f0386 0x1bbc2e386350c7e 0xc841aa82b31512 0x15c40e183d307ca) (w 0x82c6188a171492 0x56c135826918fa 0x84627818907ca 0x30fc52e80190046)) (q (w 0x5bc40b83f1000e 0x20b43dd400787a6 0xf920b7c7bd0f66 0x31ac127420b9722) (w 0x323c5dd8237192e 0x8cc3d142b387a6 0xfa2353cc7d05df 0x108c3b08b830566))) (q (q (w 0x1bbe19083d3083a 0xfc401e86a70416 0x82a386c3d3102e 0xf4c1f8870d084a) (w 0x2c7c3c8470d800e 0x2f02416c7890f26 0x323c34b857d0512 0x9a463e8321192e)) (q (w 0xfc4109882d18d2 0x64010818d0312 0x1341e98817171e 0x1094211841d0836) (w 0x29763868c3f000e 0x9dc4a281170e8d 0x20b463c8a030596 0x644c383d314be)))) (q (q (q (w 0x30fc1f1804d171e 0x109420d8a5d0e1a 0x8c5c74945800e 0x5ba52ec3d307ca) (w 0x5be52f882d10ca 0x1c3461f804d14b9 0xe5422b470d928a 0x2e0c432c761105b)) (q (w 0xfc440b803d187a 0x22f409a83b907a6 0x25161e980070e1a 0x115a416c82d1425) (w 0x2f9c50b882d0a9e 0x13420e8423171e 0x251461f870d000e 0x2e3a416c3d307e2))) (q (q (w 0x13441683e5062a 0xf4c4a28c3f0e1a 0x1c342128a5c8e1b 0x251461f8007009a) (w 0x17cc2f887f2800f 0xaca416cc8d0e1b 0x1b3c64642b38652 0x106c3d486cf8f3e)) (q (w 0x1b3a4a2c3d307ce 0x10e43a04a138836 0xca45dd4b398fde 0x123c64e4b738612) (w 0x15ac23085230a72 0x7fc09683ab0906 0xd40c5818906a6 0x16d41f7885b0076)))))) (q (q (q (q (q (w 0x322a5c7c5090b3e 0x18242be864f0492 0x2dcc5e28329082a 0x2841e98b8f07ea) (w 0x327c59c83070132 0x2ce6386879f191a 0xc7c5b98c931001 0x17c45c783f512a2)) (q (w 0x1e7c3d3830707a6 0x284c1f28b39088a 0x1ea404c80a107a6 0x25160268007128a) (w 0x1b4422386b11875 0x3204524850513fe 0xf4c1f387350826 0xe44a946b1826a))) (q (q (w 0x1c3418680a692a7 0x29043d04a1387a6 0xc4c5e488c3186a 0xee41e985f1014e) (w 0x28450987a7026a 0xd40c440a78132 0x29e05387a89427 0x284a358c0070d62)) (q (w 0x254e4a983f50076 0x214a358c6b11289 0x1e7c2cf85091072 0x20e63d38a5f0f52) (w 0x1b324a2c11f0e15 0xc5411b8c891186 0xf9c1f482511492 0x4d44a980a7026a)))) (q (q (q (w 0xf4c00386b11072 0x1ad42288448814f 0xdf43a5866f0ab2 0xf9c1f484131902) (w 0x1ac61098b4118ce 0x1dda41cc37f0ab1 0x1c4a3bbc6710702 0x1dda509c79d021a)) (q (w 0xd7a3bbcb410816 0xbe241cc9991072 0x26665c189530496 0x84c5a08c671072) (w 0x20e622283d30d62 0x20e41f289990ec1 0x1ac41098b4118ce 0x1c0268a1307a6))) (q (q (w 0x17cc3d840a7814e 0x42c38946b18bea 0x1344ccc7951073 0x1441a940a7814e) (w 0x157c11b86149427 0xfa439a8251062a 0xfd239ac13507ce 0x2e3e1cd8b3990b6)) (q (w 0x94439a8315046e 0x1cd609a83d307d2 0x29242058bc90855 0x230c359830d07ca) (w 0x1cd405080991706 0x29c09a83b912a6 0x29e003804d07a6 0x1aac1fa80bf0c09))))) (q (q (q (q (w 0x1aae1be842b1906 0xfd25c8c0bf0119 0x230c1598bf1817e 0x104c1be86ab1792) (w 0x31f465783e707d2 0xace1e9823313ce 0xe5c16981e506a5 0x1afc22486a10736)) (q (w 0x32941b9857d082a 0x2e0c63e89a7025e 0xacc04c88c30c22 0x32bc1e9823313ce) (w 0x12540f5852c83cb 0x2f1434e816317c2 0x8cc1ad84150afa 0x1a82355c6df07a6))) (q (q (w 0x12541b9857d051e 0x15f2147c233113a 0x5fc1b9824d194e 0xe841a9828f02c6) (w 0x8cc224839b072e 0x1ac42f546a18d7e 0x1ef440787f4934f 0x12541688523134e)) (q (w 0x2f1434e816317c2 0x2e0c35084150afa 0xf4c11980990c22 0x32bc00382b303ca) (w 0x29c1e9823313ce 0x1a8618483e483cb 0x7942238a971791 0xacc04c8b831186)))) (q (q (q (w 0x279c63e8caf000e 0x79605383d30466 0x177439f84390fd9 0x16d42f4857f0b4a) (w 0x2924205842a8567 0x1acc09a83d3117a 0x1d84617442b9706 0x230c21584471792)) (q (w 0x4d40f480991706 0x32bc63e89e703ca 0x1c1e980a70466 0x7965a08502814f) (w 0x185410086c906be 0x4cc64087bf0c0a 0x10ae127823704a6 0x18d40288a5b1531))) (q (q (w 0x80430747bf8d2e 0xec281818b0d92 0xe841fa8b59006a 0x10ac3df839b072e) (w 0x27d42ba82350b96 0x16fc1538c81049e 0x1e8c5dd8b388857 0xd4a11bc3d3046e)) (q (w 0x1efe1b9849502fe 0xd4c0c1817f03d9 0x1efc342866305b2 0x2a8c1cb83a30742) (w 0xa8c2e28c950afa 0x31f4128824f025e 0x10a42158425046e 0xf4c1f4841307ce)))))))) (q (q (q (q (q (q (q (w 0x81410183c483db 0x1a940ae83530316 0x19bc31a832900a2 0xfd401a83528407) (w 0x10ae1cd8237872e 0x4bc11a87a30406 0x8dc101480f92a6 0x31f412782a3192a)) (q (w 0x7b44a9812f101e 0x104c1f38429084a 0x31520f6c3d307d2 0xaac0ee87a318b6) (w 0x6240c68579046a 0x4cc00e825104a6 0x104c21481ed0002 0x7b61e983e707d2))) (q (q (w 0x193c42d8c8b07e9 0xf4c12489530c12 0x3262101c0990142 0xf4c4a988c3171e) (w 0x27d411bc0990142 0x924123820307ca 0x80e0f683d30b7e 0x2f14123c4150af9)) (q (w 0x28442d83f516e6 0x203e1e98c7d0132 0x1694233853117b1 0x7b4101880e934f) (w 0x31f42158aa2901f 0x92c620812b07a6 0x80c1f1880f12a6 0x1c05381ed07a6)))) (q (q (q (w 0x2364281412b809a 0x1a5c19480510da2 0x111c22285d106fe 0x254c097824b0256) (w 0x31f40f683e3101e 0x13400380a70406 0x30c1fa412b87a6 0xd7c319880f8736)) (q (w 0x2841e98b830016 0x1441a8400b8132 0x109455149f58652 0xbca524c4290816) (w 0x2a5e0d7868305be 0x172c28186990d99 0xb640734a998afa 0x10a44fa800a81cf))) (q (q (w 0x31f409583e50816 0x1c02681ed0406 0x22f2005c3d3014e 0xee44a98735046e) (w 0x1341e9800b026a 0x1efa005c0a7000e 0x2fc1cb83a10c2a 0x32542be83f51546)) (q (w 0x93c21284290b8a 0xf9c1f481e90826 0x8cc4f38c7d195e 0x58c24a412b87a6) (w 0xe6c1cb834e83db 0x31f41f18c990407 0x279c09580991186 0x8de65783d30466))))) (q (q (q (q (w 0x31040b1824b1959 0x1054355857d06e6 0x32bc04c88c30c22 0x31f44f3812b1706) (w 0x1122355c3d30466 0x1cd635f835f0d52 0x4bc0c181e50ba1 0x7961ab8233049a)) (q (w 0x56c44e81df030d 0x79412582ab0cc2 0x7b41b9857d0b5e 0xe6c1cb83a106a6) (w 0x8dc1f286ab0e6a 0x2645c186110da6 0x32bc05380070256 0xf4c11989e718fa))) (q (q (w 0x77c44e412b8016 0x1844330815b114e 0x93404c82a30556 0x279c095813503d2) (w 0x2c1198caf18fa 0x3072005c3d3014e 0x29e1fa89510686 0x195418786150116)) (q (w 0x104c34b835f0c92 0xf4c1f383e906fa 0x7961fd8c468257 0x216c3198025003a) (w 0xfd4247808b0186 0x15e4095839b0742 0xa42095c3d307d2 0xe5c50942378c92)))) (q (q (q (w 0x254c11b86970736 0xdf409580050002 0xf4c1f383e90826 0x1ec442187868257) (w 0x111c3ce42378fea 0x1c026812a8523 0x2a8a095c7a30016 0x84c3bb43fb86fa)) (q (w 0x1e7c5ac882c8d57 0xfec1cb83a10f52 0x71c0c643fb8836 0x4ac63e83fa8e6b) (w 0xf9c1f480070826 0xec1fa412b87a6 0xca41fdc0511892 0x421586970c92))) (q (q (w 0x106c09588408eef 0x4ae00583d307ce 0x26643dfc213135d 0x1df42d086cf0b6a) (w 0xf4c1f3841b08a2 0x1c026812b0f52 0x1954053412b8016 0xfd2053c0810c92)) (q (w 0x8c1e9885b15de 0x1ea4637877c905b 0x1a5c053882c9083 0xf4c01183090eee) (w 0x21060058840814f 0x111422387a3014d 0x16d43df86ce914f 0x229c1f2841b08a2)))))) (q (q (q (q (q (w 0x1b3e3be85a107a6 0x26623dfc10b0f29 0x4ac42087a90d9e 0x4ae0058007009a) (w 0x7b2367c10d0f0d 0x1e2c3e288418a46 0x212c17285a50bd6 0x18063bf86010b6a)) (q (w 0x259a3e2c6cf0e21 0x2244425c5a50a7e 0x6b45738805114f 0x16d42ee85d903ae) (w 0x1fca4ccc1b30b42 0x1c344cc87eb15ce 0x134c23d49998b6a 0x26641098b40935f))) (q (q (w 0x27d61cd83a103da 0x1fbc6338c5d1011 0x284e4fa8aa30ff2 0x1ed24e0c0bf1381) (w 0x16844218857114e 0x210c3d848a78366 0xe6c1d081ed114e 0x622577c7691546)) (q (w 0x2b2430a8025003a 0x1f145098aee9673 0xfa41be841b0826 0x1ca2509c3d307ce) (w 0x284e5098aef98f6 0x2e3e1098c4f1661 0x1e243c589a70f21 0x9742c789e89777)))) (q (q (q (w 0x674161827705c2 0x168438e87eb0f62 0x269c4084bc58366 0xfd401c8c4897b3) (w 0x190c30480c102c2 0x2c02687c4983b 0x30be10985588f8b 0x13cc19f89511332)) (q (w 0x30fe2da85a10bb2 0x6e413085b11009 0x6340de81ad025a 0x56c52d8661171e) (w 0x15f462482310472 0x181430883730c82 0xc1c2d080930c2a 0x6e62f985b50046))) (q (q (w 0x270439f82d1174d 0x17cc4418c3f0372 0xf4c4a883290b6a 0x13cc61041b98686) (w 0x16c61098559031a 0x1fcc5d3ca7f108d 0x1fb423385b10e1a 0x25441a181b90fd6)) (q (w 0x16841e983ef067e 0x6cc20a835d060e 0x15e452685ea8373 0x58c0f684930a46) (w 0xfd40058b9c8b63 0x1340dc802307a6 0x2a8a0dcc00b000e 0x30740428c7d0612))))) (q (q (q (q (w 0xf4c0dc84490d6a 0x6e6011800b000e 0x1b945c78ba71559 0x10bc008800f0026) (w 0x6cc04085f3086a 0x1c7408486fe8e1b 0x22c402e870d171f 0x10ac4fa83f503da)) (q (w 0x6e41c9839b0742 0x2c0958a1307a6 0x6e63e2804d000e 0x106c63b8c670d55) (w 0x2c0dc83d307ca 0x2bbc3e2804d000e 0x14f455641b9809a 0x1aae2d289a712ce))) (q (q (w 0x1aac39081230f69 0x26645e281ad086a 0x15520d6c6b11776 0x6f40d68c610e6a) (w 0x5640ad8b1b0cba 0x19042be8c490472 0x1854461860506e6 0x1054194833f0686)) (q (w 0x1b5c224835d0812 0x6b61e98c1d0d6a 0xacc2d289ed0f15 0x270416882b39326) (w 0x24c3588023035a 0x6b61e983ef12a2 0x6b4204cb9d07e9 0x2e1a0d6c02307a6)))) (q (q (q (w 0x10bc21a86cb0246 0x1745c78601114e 0xe4c1cd85b11162 0x26ba0d6c6b1035a) (w 0x6cc170455588ce 0x6ee0d981ba85c3 0x23aa167c1b3059d 0x6cc42346ab8366)) (q (w 0x1cd60d988908e1b 0x3a3e2c1b312ed 0x6cc008400f8366 0x4e0d980128023) (w 0x1d4a3aec1b30eb9 0x6cc54647538366 0x22460d98a9c908f 0x2aea475c1b3158d))) (q (q (w 0x6cc10f49778366 0x26660d98b8c843f 0x2a2a110c1b30441 0x6cc46b49af8366) (w 0x1260d9804891af 0x270460e801906a9 0xde435a82b305a2 0x102c3588aa30892)) (q (w 0x6b41f2841b0ed2 0x4ac0d280071426 0x2c2df81b907a6 0x6e40d6820302f6) (w 0x694003800b1426 0x6ce0bd85bf0256 0x643428c9105b5 0xe041bc86bf0472))))))) (q (q (q (q (q (q (w 0x112413982711662 0x24d41cd83ef1546 0x6cc0b185b11592 0x106c205876902de) (w 0x1ac40d685b507ca 0x4ac50981b907a6 0x694003800b0b7e 0x8e4339416f82f6)) (q (w 0x6ce0118b30835b 0xace0bd81a50016 0x304339cb7307e9 0x16fc09583d30566) (w 0x5ec003816f088a 0x1c8c08587b68567 0x1ad60bd81a50566 0x27d63bf89f70f15))) (q (q (w 0x325a4fbca4f0af9 0x31f41848c8f0cae 0x2fc04289c107ea 0x16fc09583d30d6a) (w 0x5ec003816f088a 0x139419381ec8caf 0x2b2451780a28d6b 0x2c6c5a389f49427)) (q (w 0x18845098a4f82c6 0x1da434b866b0dba 0xf9420d84510846 0x69400583d30cae) (w 0x111422385bf0256 0x195e0bd800702de 0x1d8436e8a4f1671 0x108c3b486970eee)))) (q (q (q (w 0xf9c1f4841b08a2 0x4ac00583d30cae 0x5bc22284470b7e 0x325a32bc17b000e) (w 0xfd43b4c2d30612 0xacc05f80851382 0x11142df812b07a6 0x195c0bd800702de)) (q (w 0x28762d28a1c8567 0x293e63388011012 0x16cc17b82650af9 0x284c132cb2714b6) (w 0x1a5c315869d1782 0xacc1f284230ec2 0x111c0d2800b07a6 0x5bc32b8a4f088a))) (q (q (w 0x5ec00385bf0256 0x2f041328b388567 0x1d8434b87770d3a 0xacc1f383e90846) (w 0x4ac00583d3149e 0x1c22284470b7e 0x9960b7865702f6 0xd7a159ca2f1661)) (q (w 0xfa42118b390d6a 0x2b2449a82b307ce 0x111c222826502c6 0xf4c2df812b02de) (w 0x5ec0d2800b000e 0x2144fb89c082df 0x8c59c861502b6 0x2f2434c87770d0a))))) (q (q (q (q (w 0x996222844706be 0x99232bc5491019 0x2c00383d30612 0x5bc1f1865702f6) (w 0x189c323814084cb 0x195c13280a68d6b 0x111c0b7800b034a 0xf8c0bd8007088a)) (q (w 0x27de0e3814084cb 0x9945b48a010f79 0x197a132c16f07a6 0x191c232857d050e) (w 0x2f4462089f70c82 0x6942a480a7082a 0x1401183e30256 0x1c005842b12a6))) (q (q (w 0x3162215c3d302f6 0x2141fa857d0686 0x6941e9882d0102 0x1054011817b0016) (w 0x6940058007014e 0x2fb2232c42b02f6 0x1c21584651946 0x5ec0d280230f46)) (q (w 0xe6c1fd442b87a6 0x1884313866b0c8e 0x1400080a30f46 0x11961cd8aa287f7) (w 0x20b6651865f87ea 0x19543378613101d 0x640108c470c9e 0x1e8c1fd882d0006)))) (q (q (q (w 0x10ac1f2840b0852 0x69400583d30256 0x203e132817b000e 0x20b6060832907e9) (w 0x17dc4bb4a8b87a6 0x169429884d3079a 0x1ecc3da86f70f76 0x17324bbcb8f0226)) (q (w 0xdcc34282db050a 0x56c55184150afa 0x2cc40428ac91382 0x2e741fa839b1516) (w 0x694005800707a6 0xf8c407826502f6 0x20cc1f185490046 0xb6e184826502de))) (q (q (w 0x9dc11885a31135 0x31f43fc87b70b9e 0x138c27487230f1a 0x2a8c21488328b9f) (w 0x5bc0bd80070816 0xf4c16d83e504ca 0xe5c16d834e84cb 0x5ec00382650736)) (q (w 0xb6e2d7899484cb 0x1edc11885a31039 0x1c8c3c68c7d0ff2 0x2c0d283d304ca) (w 0x204051426582f6 0x8c1af862b12a2 0x305c3238b5c901f 0x28c598862712a6)))))) (q (q (q (q (q (w 0x5ec0d2800b07a6 0x173c354880e8c8f 0x6941e9842516d2 0x111c13280930016) (w 0x173e0bd8007088a 0x58c56489350565 0x69400585cf0256 0x1cea2e7c26502f6)) (q (w 0x1c4c40ec1170246 0x173c0bd81a50f2a 0x2c0d282b28b9f 0x58c564893502f6) (w 0x155a132c5cf04ca 0xdcc4bb82db18c2 0x22c4461861500ba 0x2c1f48777061e))) (q (q (w 0x2fc1d081ed072e 0x1edc551839b07ea 0xf9c21284290826 0x6940b787bd04ca) (w 0x1e541e9817b000e 0xacc12b881c8567 0x5ec0d28bbf04ca 0x99613282570566)) (q (w 0x1ca22e7c00f0e2d 0x5ec0d282650216 0x29a132c2b302de 0x1114223800b034a) (w 0x10940b78657000e 0x29e1e98b6902f6 0x6ca159c2f50c8d 0x6ce4e0827302c2)))) (q (q (q (w 0xaa40c689f70ba1 0x18d43228a5b0686 0x11142238bc90d2e 0x6cc16a86a91376) (w 0x8c0538b9d07ea 0xf4c2128b690cae 0x5bc0d2800b000e 0x28a053c26502f6)) (q (w 0xbd600289530d6a 0x10ac323808112a1 0x10ae1e983e50046 0x2c1e98bc70cbd) (w 0x1c20580a7034a 0x18ba323c42902f6 0xfd424ec0c3093a 0x824109828d0736))) (q (q (w 0x191c0018c4f0402 0x10ac205842907f6 0x694005800707a6 0x1e8c053826502f6) (w 0x1a64123844887f7 0x56c0d7865d0d72 0xbd459880851592 0x91e5ce83f50736)) (q (w 0x31042e8837f1545 0x26ec05382470552 0x2e741fa839b0566 0x69400583e50046) (w 0x1c1e9826507f6 0x2e7432f424782f6 0xfec053800b07a6 0x10a40bd80070816))))) (q (q (q (q (w 0x1a642be42b3848e 0xbd615085c50cba 0x9a6134826b05e6 0x58c146839b07ea) (w 0x28bc10082090426 0x91c21482b3189e 0x9940bd800707a6 0x1d02123c3fb014e)) (q (w 0xa3639187ef0232 0x29c0bd81a5048e 0x61c0f182f6814f 0xdcc100864b0282) (w 0x17142be82a905ea 0xb7c3f28352848f 0x12540af81af0d06 0xfd442d808b048e))) (q (q (w 0x2a8c1cd83970742 0x57e15482a10eee 0x16bc17c8201152d 0x60417c42479532) (w 0x91e123849506a6 0x22c123820905f1 0xe841fa8b5910b6 0x1ddc551839b072e)) (q (w 0x104c0d2800b02be 0xf9c2148257000e 0x5ec13283d3014e 0x824109849c8117) (w 0x1b0c0c683f50402 0x95c0018025003a 0xf9c21483e90eee 0x2c13280a70826)))) (q (q (q (w 0xf4c0bd81a5000e 0x1982045c7a30116 0xbdc154815f85aa 0x1a7416d8a5b1782) (w 0x7b400587770c22 0xe6c1fa80bf0742 0x10a412b84131546 0x99400380a707ce)) (q (w 0x91e04583d302f6 0x624100820904d1 0x91c012801d031a 0xe6c1d083f503da) (w 0x95c20983e91546 0x22c1e983e70852 0x5ec00380a704ca 0x6940538257051a))) (q (q (w 0x21464b408b82f6 0x6cc16983f516e6 0xf944068023173a 0x1c22283d307ce) (w 0x694005816f0372 0x9940bd808b0256 0x29e1e983e50612 0x2c6c4038ba517b1)) (q (w 0x1b743ff815902c6 0x2ce20d9c80d0d2e 0x6cc50983e90eee 0x114421187610c56) (w 0x6e42238445014e 0x994045812b101a 0x2c00383d302de 0xfd2045c17b034a))))))))) (q (q (q (q (q (q (q (q (w 0x1742053c18b006a 0x4ae27a89831266 0x5be04583d306e1 0x22c0d9c3d31179) (w 0x91e2058aa28373 0x8f403681a918e1 0x189c346861f0cd2 0x28c4a9818b0c42)) (q (w 0x204651803b006a 0xe6c1cb83a307ea 0x8f627a8501048e 0x18e432c868101cd) (w 0x774623864f0ca2 0x30c4517857908c6 0x400c802117ce 0x1704280823d0006))) (q (q (w 0x1c20583d30d26 0x2c04584250852 0x6e41f1817b034a 0x8f6040865e81cf) (w 0x10a4003840b07a6 0x91e0bd81b9084a 0xec132c0350315 0xab41fa81a90436)) (q (w 0xe5c1d183a100da 0x187c33486790736 0x188431386290cd6 0x4c412380a31662) (w 0x171c50b847308f2 0x1c20583d301ce 0x694005808b0852 0x1b60dc83e302f6)))) (q (q (q (w 0x846188463188d 0x39e05180010032 0x86e0bd8aa3000d 0x22c1e9806d1879) (w 0x96409683b880db 0x91e3a080ad0582 0x29a036c7a300d9 0x183c52d839b02ba)) (q (w 0x2cc431086290cd6 0xc3404540a78146 0x8f6205823c84d3 0x39e312865101cd) (w 0x30c00c81e50c65 0xbca061c9531662 0xa84349868d0cb6 0x8409880a70352))) (q (q (w 0xe841fa88370186 0x8f40738c990736 0x2c1e9826907d2 0x5bc0458757034a) (w 0x1c03681b90816 0x197a036c7a302f6 0x1b43ab83d3017e 0x1c20584250116)) (q (w 0x1d5c10d40c382f6 0x1fc50a40e78116 0x18ec3348c7080ff 0x9ac03f82931342) (w 0xe6c1cb83a307ea 0x2f9c517815b01ce 0x15e45988019003e 0x170428084f50b8e))))) (q (q (q (q (w 0x2c23c847712a6 0x1c2058425034a 0xfa40dc80c302f6 0x22c03683d304d2) (w 0xfd430d8620803f 0x7c0108b9d0146 0x102c061826907d2 0x2c00383d30372)) (q (w 0x1b43ab817b034a 0x9dc123401f8116 0x7c391878d0f6e 0x22c0bd800b034a) (w 0xe6c27883f4803f 0x254c5988a2f01ce 0x109400f81a50016 0x30c0bd80070816))) (q (q (w 0x1b41e9826907d2 0x29a03fc1b90b8e 0x1fc010868d0472 0x1d5c00581a50a02) (w 0x5ec003840b003e 0x9a41f481b90186 0x1b6045806d07a6 0x285c15082a9014d)) (q (w 0x9a41f4806d0d26 0xf4c0dc840b0186 0x5ec0058007034a 0x7e00f808b0eae) (w 0x7c036c30d14e1 0x17d428e401f8116 0x1ea44f4877d13da 0x1df413b879505ca)))) (q (q (q (w 0x69400587950596 0x22c00f846902f6 0x29e4fa879280ff 0x58c0d68c4b17f9) (w 0x217a061c4630eaa 0x16d4297852b040a 0x1ef447e85a113da 0x1b7406180a7189a)) (q (w 0x108c3b086970d0a 0x2c1e9844708a2 0x102c20d801f034a 0x1fc0bd80070372) (w 0x69462640a78116 0x2c00f81b90836 0x18043c940c382f6 0x29c11b807f0186))) (q (q (w 0x2c00f81b90836 0x30c462140c382f6 0x118c5488c35184a 0x1ef2073c08b07a6) (w 0x8dc061877f114e 0x29c20d801f0016 0x6e4205807f01ce 0x1cc203fc17b000e)) (q (w 0x69438980a78202 0x286450b40c382f6 0x724158416f97ce 0x27040bf82d308f2) (w 0x2d640b780a306aa 0x9a41f48a131636 0x19ec36886dd1782 0x108c3b086970c56)))))) (q (q (q (q (q (w 0x30c07381b908a2 0x1c1e98447088a 0x7c04581a50016 0x1ea203fc17b00fe) (w 0x4c37140c3803e 0x31bc061416f801e 0x5ec005877d00fe 0x79600986d48187)) (q (w 0x5ec00f81a515dd 0x148c21e421b80fe 0x8de4c985eb0b4a 0x3c00980110dc9) (w 0x91e080873a847b 0xba43e242698e3a 0x17cc42285a5046e 0x9a408687110e42))) (q (q (w 0x106c20580e700fe 0x22c061821b0372 0x5ec0d2800b000e 0x293c3aa87a2800f) (w 0x1394045810b0f6e 0x20340bd81a50e46 0x1c3a003c01f000e 0x1d12005c007009a)) (q (w 0x414376401f820a 0x1e72026c9d9021e 0x22e398807f820e 0x19b432a81a902d5) (w 0x20dc24883310c22 0x30cc33640c388c6 0x30c29681a903ce 0xf9c0428c0f0dbe)))) (q (q (q (w 0x1c1e9857d0432 0x41c3a340c388c6 0x2c1438a40e78fea 0x8cc4f3416b8efe) (w 0x1d120d4cb83034b 0x24c3fe8b2f0582 0x13642d189aa8373 0x6e4536821b8296)) (q (w 0xf4c5b483071166 0x6e6049800b04ea 0x6e43ff8a03165d 0xf4c1f3800b0126) (w 0x44c39d41b98366 0x6e60dc8237820a 0x1c2a13bc8b30e4d 0x41447d428d820a))) (q (q (w 0x6e60dc828d0563 0xace00980110b9d 0x42c1e981b907cd 0x51c286847e8373) (w 0xa743a842df89b2 0xbd62d1825912ae 0x1d9c26a89510f69 0x2ad413043318f66)) (q (w 0x120423f859909e6 0x2f41f283070662 0x1c543de80930f2a 0x168c00387670296) (w 0x6e43d983d302d6 0xcc61e983e70366 0xcc217ac14b05e9 0xf920dcc1b918e6))))) (q (q (q (q (w 0x2ec198c0bd0ce6 0x16fc165809707a6 0x6945c18c3686e3 0xf4c1b8809f0e26) (w 0xf4c223844507ce 0x29b21b8c2370372 0xa3415882c3165e 0xf4c1f3800b0126)) (q (w 0x1af2146c1b906e2 0xa32158c00f0026 0xcc43ca428d8216 0x1c54222882f012e) (w 0x220c399433187a6 0x5ac19886b10f62 0x6e414685b507a6 0xcc657a8a5e82d7))) (q (q (w 0x2c721b8cabd0f89 0xfee39a83a385d2 0x29fc1b8858f04ba 0x1eea1b8c5a10b6a) (w 0x1bdc198837115ea 0xaba198c5bf0212 0x1e540d282af9706 0xf4c04983310efe)) (q (w 0x2c9a198c3d307ce 0xabc1f3442b8912 0xcc413d884f034a 0x1c1e98447088a) (w 0x5ac06b828d0372 0x5ac43c87328373 0x1c4a0b5c28d0372 0x9ee3be81b9813e)))) (q (q (q (w 0x230a0d4c3d30351 0x25c4cd80df09d6 0xa3613d81a90e22 0xbdc46180c11361) (w 0x1982157c2d51382 0x22f438f43319632 0x2f24146835e887b 0x8c222844706ee)) (q (w 0xf4c1f2882f08b2 0xcc64dd8330851b 0x13cc2ba8c1108fd 0xabc19844898b9a) (w 0x13c63bd8765093b 0x233c15783310bd9 0xc1c04984f10436 0x203c0b6421b8046))) (q (q (w 0x144e08ac905aa 0x2f2431286510146 0x13c60118445088e 0xcc417c81df05e5) (w 0x14763be87a9054e 0x6a415783310f25 0xf4c1f280230a3a 0x2f241af8697105e)) (q (w 0xf94222844706ee 0x6a427842af87a6 0x147615385d08663 0x13c2295c77d0f52) (w 0xf94122886d0d52 0x140a2e7c0d707a6 0x15d428c824d08e2 0x1ea429582a70b9a))))))) (q (q (q (q (q (q (w 0x1a5c368833110da 0x35c222844706be 0xf4c1f2882f0b9e 0xfd2300c00702d6) (w 0xad406f86150072 0x1c4a30dc3d3012e 0x111c1af861b09e2 0xf4c1f28023088a)) (q (w 0xf94003861f8d52 0x9140b5882f07a6 0x86c45987a68c4f 0x20bc1e983e5000e) (w 0x1c5e4869709e2 0xf4c1f28445088e 0x35c122816b105e 0xbd43cf421b8c4e))) (q (q (w 0xc2410d42f58f52 0x93210dc3d307ca 0x173409f84f18aea 0x1e9c15384f509fa) (w 0xcc43be87a90a56 0x86c15784588663 0x173c30f421b82d6 0xf4c1f28007048a)) (q (w 0xcc2157c16b105e 0xd7c30086450a8a 0x111422380071792 0x20bc1e983e50046) (w 0x5ac157828d01ae 0x86c1e983e50612 0x186c1bb835e8437 0xf4c1f2802308b2)))) (q (q (q (w 0x11a446742af905e 0x24c2e7c2f50663 0xf4c1f28307105e 0xe6c1fa8b9d0016) (w 0x9141f280231546 0x180641783d30436 0x30c2fb870d0f41 0x1c4c17a88af0256)) (q (w 0xf9418382450f3a 0x9640a1814b07a6 0x20bc04985cd053a 0xf4c21e40c38016) (w 0xf4c42a83f48257 0x2e7409582f581be 0xa7412c814b0186 0x91410d8bd10b9a))) (q (q (w 0xf4c1f280230126 0x10541ad800b105e 0x30e10d80e70c02 0x24c00385cf0ec9) (w 0xf4c1f28307105e 0xd6e1cd84088257 0xf4c1f28023048a 0xb541394409905e)) (q (w 0x2cc4310803f0c1e 0x198c1b9443d8146 0x15f416a846b0916 0x11ae04289c11592) (w 0x2ea45ce83f5087a 0x173e551841517a2 0x5ac4dd812b0812 0xf9401182450436))))) (q (q (q (q (w 0x4ae06b882f07a6 0x13544038b9d12a1 0x52c2d189570902 0x4ac3bd87a90bda) (w 0x24c12280070186 0xf4c1f28023060e 0x1aec24e40c3905e 0xd5c01184490d6e)) (q (w 0x4ae1e983e506b2 0x30e06183d30d41 0xe5c1fa80d906a5 0x86c1e98aa30736) (w 0xf92204c82f0e26 0x24a2198c3d30662 0xcc43cf814b0b46 0x2f4462084f3053a))) (q (q (w 0xc1c41780930812 0xcc600583d307ca 0xf4c1f2802306b5 0xbd421e435b905e) (w 0x2ea45ce83f508d6 0xd6c551841517a2 0x8c122821b0662 0x26ec41783d307ca)) (q (w 0xd6c2e7433182d6 0xcc406b886d06b7 0x8c122821b000e 0x30c41783d307ca) (w 0xf94184816b1376 0x13545a7433187a6 0x168c19388070813 0xc1c0d987ff0296)))) (q (q (q (w 0x9e4394860707ca 0x1ea406180070ef6 0x792061c3d30662 0x1e820f2c00f0022) (w 0xe8423f848f09aa 0x11c4551879f0736 0x15d42b8824d025a 0xa9c27985cd1882)) (q (w 0x1c3b2877d0a56 0x30c1f283070436 0x2f0a198c3d302d6 0xa9c28c824d08e2) (w 0x2640d282330a3a 0x10f61e983e507ce 0xbd638880bd05e9 0x10f417a80d706b5))) (q (q (w 0x8c10d80070662 0x26ec1e983e707ca 0x14aa17ac16b0186 0x86c17a837f0256) (w 0x5ac06183e507ce 0x6fc178412b87a6 0x1a7217ac24d1786 0x16cc32e857d02ce)) (q (w 0x9ac17a829f054a 0xfd42f68469051e 0xf4c551839b0742 0x19fc30888c3000e) (w 0x5b2147c6bf0466 0x9bc13882d50916 0x1d0c5e1433187de 0x19821adc233049a)))))) (q (q (q (q (q (w 0xd6c21ec29f054a 0x17b4234869d15a6 0x184414784150afa 0x2640d481a50466) (w 0x1c09587a90f26 0xf9c1f280230436 0x30e1e9816b0186 0x4ae38e809f0f0d)) (q (w 0x11c410dc4f10b99 0x111c22282ae851f 0x1364284847e855f 0x1c9c4598b2c86b7) (w 0x52c1f2830706b6 0x30c2df83d30e3e 0x11ae0d9800b048a 0x984308869d1585))) (q (q (w 0x52c1668329064e 0xca62d087eb0e76 0x52c19384090e7d 0xca42f988830e7a) (w 0x181c2da85a1082a 0x31bc3038b7307a6 0x8c04982af0186 0xf9418383e7012e)) (q (w 0x2c0d9846b07a6 0xcc41698a268017 0x1404289c107ea 0xdc2157c0a3173a) (w 0x1c15743298be2 0x8c06182450b7e 0x11142238697105e 0xc4c5e486510c4a)))) (q (q (q (w 0x35c1e9816b07ca 0xc4e00580a70016 0x127c198c8b30ef1 0x1c3b880c30e5a) (w 0xb3439843718626 0x270220ac79f1646 0xfd42df80850ed2 0xf940118245173a)) (q (w 0xfd45b983d3105e 0xf940118245173a 0xdc420a882f07a6 0x111441780930626) (w 0xc4e00580c302d6 0x264a1b8c46308ed 0x97c39a858f05d2 0x52c2d08b23082b))) (q (q (w 0x17cc441872c88d7 0x122e003876f0b6a 0x11ac4ab85d50905 0x9e42d0814b1646) (w 0x11ac08687ea88d7 0xf9418380930916 0xf4c18981b307ce 0x1e42005c00b0186)) (q (w 0x1c2a0d9c727013e 0x11ae083831391f6 0x27c38f448b8256 0xf9c146848a893b) (w 0x2e5a005c3d30016 0x6ea146c5a505d2 0x14ae174848b85ce 0x6a415745b38bd6))))) (q (q (q (q (w 0x1a5c1af86250ca2 0x111422383d31792 0x16fc0038309055f 0xf4c1f383e50046) (w 0x30c00580a701ae 0x148c2f540c382d6 0x173e0808c7482d7 0x1bb2005c00b0186)) (q (w 0x2952061c1010212 0x180604e80df09d6 0x1ea4394861f817a 0x1e5430f87148c4f) (w 0x186e04e861a8c3f 0xabc315c019130d 0x187c30d871310d2 0x106c00386271086))) (q (q (w 0x1d8421184250816 0xabe00583e3088e 0x31ca30fc1010e8d 0x40439646279086) (w 0x272419487448c67 0x18cc13c81010186 0x187c31385a10b6a 0x106c0038093055e)) (q (w 0x1ca2157c00b084a 0x223438a4329911a 0xbcc215826c8c67 0x154411c82d30a5e) (w 0x81c10784f30cc6 0x21a4166885f0bc2 0x18cc44687130e16 0xca42da85a11086)))) (q (q (q (w 0x1144212841b07a6 0x111c34b86dd0ec2 0xca600584230816 0xfee2f883fb107d) (w 0xfec3a289c90185 0x168431381010857 0xabc194861f0b6a 0xabe00584250836)) (q (w 0x1c2a194c3d30c0d 0x1c72319c7310c0e 0x18cc03f8607020e 0x102c1e98aa30736) (w 0x1fe073800b0852 0x20b446140e798de 0x1adc1f4809d012e 0xe6c338844906fa))) (q (q (w 0x102c1e98b2d0652 0x1fc07385bf0016 0xabc2e7407f855e 0x52c204407f80fe) (w 0x191464c40e78b46 0xe6c524800a855f 0x180444646338652 0xe6c05e840b0846)) (q (w 0x11ac24246018652 0x1c4431986010f0e 0x1cba300c07f0016 0x1df403f86010202) (w 0x18cc3ce407f80fe 0x40400584250e3a 0x180600584250e76 0x18e610e82250375)))))))) (q (q (q (q (q (w 0x91413d888d0e25 0x27040748b9084f7 0x9441f480251186 0xf4c0d282330352) (w 0x1d8413d80e98c7e 0x102c22384231792 0x314213dc07f0016 0xa44338463b817a)) (q (w 0xf4c1f4837d0816 0x9ec38e812b0c76 0x180403f82450016 0x1a6c07480a684f7) (w 0x9ec22387610846 0x9ee03f800b0816 0x2e0c1f442918f3a 0x2a8c224837d0d7e))) (q (q (w 0x3a435644498816 0x102c2248c3b0d66 0xa44074c3d3034a 0x1fc005860104f6) (w 0xa46083873084f7 0x190409f460184f6 0x191e62983e88c7f 0x1cca328c1130f29)) (q (w 0x112232ac1230232 0x80c1aa834f0072 0x1814155863e8893 0xc34187844303d2) (w 0x2a8c1cb844907c6 0xfd405f84290816 0x102c0038aa30736 0x10a41e981a5089e)))) (q (q (q (w 0x2c03f86010c66 0x113c00580e904f6 0x2e03f860104f6 0xad203fc2cb0e29) (w 0x21941e9861b0c8e 0x115440b83f10e26 0x1bba074c00b07a6 0xf4c105427b861a)) (q (w 0xf4c52e83e68417 0xf8c3158bc68887 0x11245b988728893 0x1074212872910d2) (w 0x2fc38884430836 0xfc454f88170182 0x110e00583d301d2 0x6a60d483210ec1))) (q (q (w 0x10940d4827b10e5 0x3041f884430416 0x2c1e980e9102e 0x3a61d485e48183) (w 0xf920d4c4330d95 0x26e2105c3d31726 0x9ee377832104f6 0x82a190c10b0181)) (q (w 0xf4c13d44438016 0x6941f8827b884a 0x1ef4313877f07a6 0x2c3df841b084a) (w 0xc8619080c10886 0x52221c1010181 0x5600780130022 0x110c39785a10855))))) (q (q (q (q (w 0x109420d861f0b6a 0x2c06083210416 0xfc401e820b04f6 0x30600583d3102e) (w 0x41c385408b8116 0x30454f871d0417 0x21aa005c00b0116 0x17dc408408b83fe)) (q (w 0x173c005427b8be6 0x4e4126400b8182 0xf0458740c1854a 0x46409086ec8643) (w 0xac600882b08857 0x2ee20b7c01102dd 0x155a221c025054a 0x81c17b44498a4e))) (q (q (w 0x78c0b6460185aa 0xffc26c85668c37 0x2f2a1ffc7910f12 0x27430a4627861e) (w 0x71409f462b812e 0x191e1bc834e8c67 0x1fe232dc7a30015 0x281c400830d01ce)) (q (w 0x2c3ba84e709ca 0x2d2232fc307000e 0x29c41f487f90126 0x19a42d187f88cd3) (w 0x15f4118865f14e2 0x1dd427384e90cd3 0x2c3c683d3000e 0x1fe42d18b208cdb)))) (q (q (w 0x19ce04983e314e2 0x374275801d0345 0xa74212867307d2 0xd7427185cb0b92) (w 0x9e43918329017a 0x8c400387750f1a 0x13a4336857d0476 0x196c00584e707a6)) (w 0x52c1dc87f88347 0xb343a04329825a 0xd762d0809304c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,57180443811881),(4,6510313489),(5,58281096306773),(7,119860593524869),(8,119860593524871),(9,119860593524883),(10,119860593524892),(15,16107708528),(19,1153060607592603709),(22,8412530502476195242009),(24,13691822245),(34,1108004270019068039),(36,9335160519309470974141),(38,524304),(44,22541666254865),(49,495452590436589606),(51,15906414724),(54,58830852235349),(55,71333560125763489279221905),(58,17614360193288141120020833650325110788),(63,684615317376630808),(65,10404378035472652779547),(69,12819243073),(71,1130538760830238870),(83,1253430),(91,105561505751093),(93,1581110),(96,454899300049502253),(97,1253392),(100,84122774044758),(102,118761685827734),(114,54431530385428),(115,1040457421158785193),(116,1153058960070795463),(117,118209647976595),(118,1126003273486475421),(146,9076870059187202670742),(147,77380587593332632860598448),(148,140753998692475),(149,8264952076524132671509),(158,10773132750418941878276),(159,10773348923201055662084),(160,10773348927599370608644),(162,73752924623204367514050724),(170,604186074354943536044875022504),(175,122105418783589787358388268),(181,17181425775),(182,10847144907794660253702),(183,119860593524790),(206,139103590424749),(209,4612154445021275922484),(210,391858251249393671),(211,139104396042430),(212,76472712479359561232523328),(213,9298285040065083605182),(214,441397847418920998),(215,1806001728584532012),(217,8855247886883912065045),(219,1139540463197888669),(220,684593876228808725),(221,12483674284),(242,1135026966690889852),(244,30240126828564),(246,4058752127206894788649),(257,57180980633668),(261,15100739608),(268,454914145603756037),(269,563000534983155748),(271,132506654875825),(272,1085467027878158481),(273,2535563673064669888497507639869484),(276,1040450275608019076),(279,554003234286264358),(283,1581152),(286,1035947774888738918),(291,15033639008),(298,1085491220020134095),(299,563003285574426644),(300,846777897163456660),(305,828761848849604741),(306,3837138962656239214599),(307,1139544861982597308),(308,15033171992),(315,1080947479962943512),(317,141302344679536),(326,16779108527),(327,37782953708079374922121269),(328,1843254),(333,56631627399206),(343,10810355035427576651854),(344,981897982156013608),(345,981897982156111924),(346,1842020078028251140),(347,60480052568102),(357,869278299288141848),(359,139100905914525),(364,174826644299830),(365,563003834994483255),(366,414377897445457925),(367,1085493417432424617),(368,12953575596),(375,7181082675),(378,2028401911310838193864330094723078),(381,1319612968828518444),(383,15302434981),(384,109411205955716),(385,116008275722372),(386,124804368744580),(389,468429893161197645),(393,810733705034899477),(397,13691822212),(398,15302434948),(400,508967238012248081),(404,815244452360446056),(408,1080956276055965736),(411,118761685901447),(413,117661570228358),(414,126457663250566),(418,44534985859094),(429,9335137994714465509540),(430,9334867750697128779797),(431,1837526928123871308),(433,112709740839044),(435,1787959290313736196),(436,113809252466820),(438,382835107062530056),(439,120406322233476),(440,468430992873914404),(441,224307217989731),(463,3910998008641085620268),(465,17181843631),(473,8389402701),(477,3837377657284981891077),(509,139104395952309),(511,5192886172401683367290121199845428),(516,9003051565391419875492),(521,52232909922324),(522,633901773675067715510703784084),(533,15100747792),(542,14905446628856040955950),(543,138553499295900),(545,2028411815737883735100150828384262),(548,4169432591649823129647),(562,3911142141423495249991),(565,1013408882406105109),(575,1062977070777794724),(578,47832447000596),(580,574473396463276071850569334837),(581,12819218604),(587,56631627014151),(590,8412399899736201928725),(591,1139543212245295261),(595,1071984270166769830),(621,15089936610131060293671),(624,2150158270771006113740977324015660),(629,391843405828792327),(630,119687567144360528807575596),(631,19647332235249081842475045),(632,67623992074276),(641,13429734148748914294828),(642,13429788193594314162220),(643,13429788191944442740780),(652,563000534513369133),(654,563009333223759925),(655,1135039063399170220),(656,9298244508218461790415),(661,1564844),(662,1648379043718479918),(663,1648378493358686254),(673,9445859000902171279566),(676,8389484636),(682,9003096605238333579460),(687,1837528577726980174),(689,68726725238869),(690,16845750444),(707,485326600881513494463178973208),(728,9445201396730083860521),(729,17181819052),(743,1253472),(751,1153060608667254972),(753,382838957635182617),(757,17181819070),(758,1135032458745126981),(767,3837206524347902402585),(768,62126769496111),(770,213856219611140),(771,391858252256043033),(772,216055242866692),(773,454910295635566617),(774,9335097462319832473764),(775,1751958533056086060),(776,222652312633348),(777,3318039),(778,224851335888900),(779,3984965149813551693844),(781,10847144917140509089798),(782,1031423831812808851),(783,16912687228),(785,68725181653069),(786,3252501),(787,32039855016569794759639046),(788,3318037),(789,1842018978516606982),(790,468418346409599001),(792,3252503),(793,10773348932546904498180),(794,32039854985043497118449708),(795,3350807),(796,132503634845865),(797,391859900516605972),(798,3318043),(799,14315123785353289572356),(801,3219749),(802,3252517),(803,468425493705179204),(805,3350821),(806,3186983),(808,15100018742),(809,138553565610048),(810,15100747840),(811,16912310364),(812,1769972931565568044),(813,57180443811894),(814,1783483730447679532),(815,815208712997871685),(816,1819512527466643500),(817,1842030525603495980),(818,688192),(819,468430992874135631),(820,30575915437651935493162735961662726226),(821,1751958535203831884),(823,1769972933713313868),(824,37480611550193828399530060),(827,37480611406061045989883948),(830,3187007),(835,563012082606809105),(836,3252549),(837,3318085),(838,37782953708079925550268453),(840,3252551),(841,4612172464368527114300),(843,1824016129241759820),(845,1783483732595425356),(847,62126970707985),(849,277330608876325199904686833680),(851,7181320245),(853,103915996954781),(855,37480611550193828399530053),(861,3318111),(862,756685010740740136),(864,3187055),(866,1026900988382969956),(867,80273342496852),(869,981897982156210240),(871,98966314942516),(877,1080944183911415920),(880,963850593599782998),(882,1035908187637710950),(883,684627416702812184),(884,1008926177124515936),(885,1013396238021885968),(892,657604719426961424),(898,53332018856013),(902,140753663484076),(914,468430991934283783),(917,68726255427661),(922,139100905971886),(929,35738154803237),(932,454910296977645593),(933,37480722248671019093557292),(934,9445872508401847296206),(935,563012082741321813),(937,77380587633869974691815598),(938,495452590638030889),(939,563007134804648013),(940,468429892288651341),(941,563007134804615245),(942,139104395911349),(943,454893802491289620),(944,15053020599040051159118),(960,3837377668281373466665),(967,468430992672546863),(971,1134992872366907445),(978,2398355985748178935849),(981,262461424171356899302904479748),(988,212944427136656475319624056836),(992,32989040254996),(993,3837386693624247787561),(994,140753998561452),(995,9445818463007429943472),(996,1139510219044061238),(997,62126769553425),(1003,563017030140862524),(1016,14831984737),(1021,454910295165706260),(1025,50583239294981),(1029,468418346275381273),(1033,56631157776466),(1034,131956831232054),(1035,51682885672982),(1036,563009333223923780),(1037,382838957366747161),(1039,118761685926086),(1040,3837386676579804168214),(1041,46732801155094),(1042,436895898602676292),(1043,17181819091),(1044,262474724200294771623815618598),(1045,34088551882774),(1048,118761685926038),(1050,9002857885867424587923),(1051,495453140528439366),(1052,12952453144),(1053,8892186424225972928654),(1054,3911137635074820390988),(1056,8818012098223959105577),(1057,139102986444981),(1059,135256105033900),(1060,123155570753600),(1061,139103724904623),(1062,468429892758446116),(1064,833265441161150488),(1065,1153060609204256956),(1067,1139544861244620988),(1068,1026943867390058592),(1070,2150079035656061487387155575750660),(1072,9445872508951536042172),(1073,508942496182009897),(1075,15301681206),(1078,833250047327371304),(1079,9445872508950931939516),(1080,9445872508949925167261),(1081,47834460618772),(1082,1080989265095893016),(1083,810732052009189428),(1085,1153060607593250925),(1086,1139534415481462938),(1087,9445872500154570506445),(1088,46733808001044),(1089,9445872513899069612189),(1090,62126769537041),(1091,45633759518740),(1092,140754468913390),(1093,83572547723273),(1095,31435797966661147397955637),(1096,9445840983751459774621),(1097,32989040255012),(1098,139102919516317),(1099,15436415081),(1100,9335097462319832735908),(1102,34088551882790),(1103,633901768398830479985848262697),(1104,3984965149814021595204),(1105,9003074085041039228997),(1106,604186074354943536038968729682),(1108,508942496182009901),(1109,14647097629632178044934),(1110,1026926273861558336),(1111,1080989263283986486),(1113,7584096348),(1114,633898146676441616215547707565),(1115,9445818464106941382829),(1116,68723839246384),(1117,563017031214440493),(1118,55531511914578),(1119,14026547292),(1120,130300517498972),(1121,218254266122244),(1122,414377898519330836),(1123,454902049835130905),(1124,1026919676791791668),(1125,563000535318700052),(1126,10133643284),(1127,125350030385206),(1128,563017029805252677),(1129,56631627538470),(1130,81919790981188),(1131,1040433780048076967),(1132,508960088904769544),(1133,508960088904769561),(1134,382836208453320729),(1135,508963939007643716),(1136,4612100396326712680473),(1137,475423382946137693177195593753),(1138,4058752127206357917734),(1139,563009333223923732),(1140,554002134774620228),(1141,1085497268072218793),(1142,3837386676580274069545),(1143,68725651431484),(1144,563000536661000252),(1145,508962288934977606),(1146,73753035317191154129543332),(1147,4169419059958408093734),(1148,382835108740366361),(1149,810733700538114069),(1151,92368640614409),(1152,3800484172986658922532),(1153,135255903920318),(1154,30238247550983),(1155,1153060609338491070),(1156,30240126844950),(1157,29138735923205),(1158,14942326625993236824068),(1159,563000534983155732),(1160,29138736037907),(1161,16510730427),(1162,126459138875446),(1163,563017031214735452),(1164,563017031214342189),(1165,35738154770449),(1166,15301681236),(1167,9445818464106941358256),(1168,508933148923707417),(1169,468400752277372953),(1170,495453140528291910),(1171,4058752127208035762198),(1173,8523413684433733386406),(1174,120411020517574),(1175,468429892288282644),(1176,8412580035474758303764),(1179,68726725247027),(1180,563017031214735420),(1181,9076870067985173766183),(1182,9076838540034976899143),(1183,6936804533563037032601),(1184,508963937061052424),(1185,131956697014356),(1186,123708011380760),(1187,9076843046387409543207),(1188,9224480049370058178727),(1189,846777897162416149),(1190,105014636109975),(1191,9445872513900143747260),(1194,609139043659283615057878253734),(1195,1022418282630906004),(1196,468418346275381265),(1197,62129655119889),(1198,8449437547608159715461),(1199,495453140528439334),(1200,137455463809135),(1201,1080943079768596521),(1202,454892702778163205),(1203,139104731644129),(1204,4058752127205888016406),(1205,468429891281420293),(1206,1080943081043664937),(1207,9076870068535266418886),(1208,8855301925678172479529),(1209,1153056760711856300),(1210,9261364533069014925476),(1212,125356406022196),(1213,138553766936681),(1214,4169432557562009690129),(1215,454896551270432809),(1216,9002857885867424759941),(1218,32039670540121858879045636),(1219,508963939007627272),(1220,3910998008641286946860),(1221,62128917225549),(1222,508967238012510256),(1223,465521072037195040879723323460),(1224,382843355748802580),(1225,140754468913342),(1227,37480611392548597437677612),(1228,77380587633871626241040558),(1229,1787959290313760772),(1230,4058752127208773836841),(1231,62126769537065),(1233,14832672933),(1234,3173083187703512612868),(1235,132506655170726),(1236,31434395847458016481976328),(1238,62129588469808),(1239,76473561164703735578198173),(1241,123314344747334449828085838),(1242,118211594469526),(1243,8854932610720404930640),(1245,68725651284027),(1246,134702322122836),(1247,118761685827607),(1248,47832917008403),(1249,34088551653395),(1250,53332421550148),(1251,140754468659390),(1252,626473226744648405331644784657),(1253,56630687506451),(1254,17181818943),(1255,391851654649405465),(1256,626473226744986180251969921072),(1257,2751668246),(1258,14905203422929881440260),(1259,16980304065),(1261,3837386691973973729321),(1262,77380587633871627382005948),(1263,34155991781788153232621605),(1264,58035376132517817715196052),(1265,1108004270019067927),(1266,33539064520742),(1267,391858251249369095),(1268,139104731275454),(1269,1067415241476603984),(1270,139100905971776),(1271,3837386668333064380454),(1272,4612194982366664212548),(1273,68725986992208),(1275,10773389486384832880644),(1276,137454927143102),(1277,68725651152941),(1278,12684107838),(1279,37480832969667857997201452),(1280,16913014908),(1281,106115557138556),(1282,68727060832341),(1283,495453140528414807),(1284,12819341377),(1285,292768064330915862),(1286,247725470584791078),(1287,486445941139406933),(1288,37782769240639187515318308),(1290,277330607695589446404865884176),(1293,139104731668718),(1294,16980517095),(1295,139104396042455),(1296,468430992672219143),(1297,76473450434678256271859860),(1298,468427692124086289),(1300,495453140528439383),(1301,391843405828882440),(1302,139104395911358),(1303,468396903785209861),(1304,1139542110049312935),(1305,722988418740655753939327975428),(1306,85770296369245),(1307,391843405828898823),(1308,46731995848709),(1309,486445941273698340),(1310,1026940575633997924),(1311,262473817100029646078455365636),(1312,140754468872423),(1313,468430992672825423),(1314,2751668244),(1315,30239321432071),(1317,1139540462862344349),(1318,105007051849766),(1320,9445818460808339390640),(1321,486445941273698372),(1322,20605184100368234123130370946324545540),(1323,118761685434439),(1324,307042983687456031321362907180),(1325,14905446628855839596585),(1327,141295566585920),(1328,3837377684776262672452),(1329,140753663484094),(1330,9445868005349290639462),(1331,54432000286740),(1332,118761684787223),(1333,68725584339012),(1334,15302402148),(1335,135255903682683),(1336,58830852235332),(1337,1153060609338515663),(1338,9445872510601608528045),(1339,277331515939669833294834925612),(1340,262474119257702077044296835078),(1341,68725987065941),(1342,68725651497020),(1343,139104395632813),(1344,981902380337037398),(1345,3910993502292410744876),(1346,9076807008793224478870),(1347,135255903985854),(1348,68726255476821),(1351,3837386668332527419400),(1352,463926292258414633),(1353,6510313551),(1354,54429382639636),(1357,1153056760711733420),(1359,423386199433338905),(1360,9261364504478491115668),(1362,1108003719926571031),(1363,1134960438653132854),(1364,6789217039383924539477),(1365,37783101295547713162223684),(1367,137997098778716),(1368,68723839205421),(1369,74357498236005667501834374),(1371,508963939276185677),(1372,47834460635158),(1374,1153058960071073967),(1375,15053002578593220976646),(1376,57181114851396),(1378,120410953269398),(1380,47832447107091),(1381,3837386693622905684015),(1382,1643872141999194156),(1383,10536779792),(1384,688144),(1385,463906499438460975),(1386,463901001544548359),(1387,17614360175956980570034520299795529732),(1388,468430992672694351),(1389,109408386940996),(1390,609123927916993239555825434662),(1391,1765472634030112814),(1392,563017030878896181),(1393,131407076188294),(1394,6510329873),(1395,9445872513900143747292),(1396,4612194982366663966780),(1397,468429892288561160),(1398,1108009217821393049),(1400,7584096350),(1401,4169450606599229276177),(1403,62129319985231),(1404,563017029335531597),(1405,73753367372096930460377261),(1406,131952670482472),(1407,9003074085041173471396),(1408,10219973651727947276364),(1409,6678478045741919027240),(1411,37480832969667857997201445),(1412,1319612970976264268),(1413,2150158270771006055183735801028612),(1414,508963937061117969),(1416,55531511914516),(1417,53332488708183),(1418,68725987041367),(1419,68727060832333),(1420,68725651284013),(1421,1648378493358686247),(1423,139104396026076),(1425,8449455562006065258644),(1426,140754267545831),(1428,140753663287486),(1429,38487470710792),(1430,684615319524114456),(1432,1918569481602930360324),(1433,1139544861244358813),(1434,68726725025851),(1435,454899300049461268),(1437,4612068860133533720601),(1438,76473561187228334476247204),(1439,1677901841),(1440,508963938873499696),(1441,549493036112338997),(1442,138003206561927),(1445,968373436022988947),(1446,77380144857966262831538351),(1448,120960977617050),(1449,1139544861982818492),(1450,1135039063399170237),(1451,1108005919353659527),(1452,4169459613797343305769),(1453,562985691106394148),(1455,2597141),(1456,139104395911343),(1457,128108541542441),(1458,9445818460806795878576),(1459,74357424381469331744735366),(1460,563003285440184388),(1461,1108005919353659542),(1462,1648379043718479911),(1463,14315123789751604518916),(1464,553978492321488944),(1466,68723839320117),(1467,563017030409134125),(1468,4169459613797343174701),(1469,119860593524820),(1470,1071984270166999238),(1471,423386197419933721),(1472,1085495069048881318),(1473,1842018980395655174),(1474,563003285440069692),(1476,139103322136766),(1477,16108011625),(1482,16107995241),(1484,468429893161099300),(1485,901257829432703996034072281156),(1486,3209981195393813356548),(1487,2535581007852476976026658422292486),(1488,76473782561670216627486877),(1489,508963937866604583),(1492,563017029805154349),(1493,84023517582450822507331602),(1494,55530706485316),(1495,6510329933),(1496,30829305680793252013326340),(1497,1571814550109012044),(1498,32038674249289996760563716),(1499,1134986279256858705),(1501,6641575525653079162932),(1502,9335047910074916995096),(1507,1918569482702643314692),(1508,14610298741271156154444),(1510,391847256133115929),(1511,508967238012370989),(1513,9076870067985174806567),(1514,563003285440184340),(1515,4612194982366663966756),(1517,9076870068535266394247),(1518,25993897608793307228454916),(1519,3837386668332997222408),(1520,463904850171043881),(1521,140754267521239),(1522,2292179712301495970491870718066764),(1524,3837233542096905895941),(1525,468430991934488644),(1527,3210048751038498021398),(1528,391858252256043027),(1529,14499388562457818710020),(1530,139104731537598),(1531,118761685827737),(1532,140754468790447),(1533,468400752277356569),(1535,10773132750418941878293),(1536,1652879341253935148),(1537,468429893160902701),(1538,15089914069593136472110),(1539,179771359150084),(1540,2535563670948496279325650048204846),(1541,3172948079714691497988),(1542,126457663250599),(1545,2292187139941694766760776815820844),(1546,4612122914324849532953),(1548,609131789255712054971575115801),(1549,382843355748802585),(1551,1787959290313760777),(1553,262460819782234068283491016708),(1555,30238247649299),(1556,6789217039383924580437),(1557,68723436593188),(1558,34088820334630),(1559,4169450606598088564777),(1560,3837377684775725506565),(1564,441403896880578610),(1566,55531042127892),(1568,68725584339004),(1570,123703380066356),(1572,722988418703555085364703068164),(1575,468400752277233669),(1579,4169450606598088564753),(1584,14610330271413866733609),(1585,5922721126019523290836145675747332),(1586,7383104139015163964863806934974508),(1587,508965588744806441),(1593,12886155328),(1598,7181320242),(1599,508966138500735047),(1600,292763115857453076),(1609,132506655170758),(1612,14610384314611744284750),(1613,1139536064882180192),(1620,1837536825943236669),(1623,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20341ae865f07d1 0x13a42be82310346 0x1e3419484e707a6 0x68e00580070eea) (w 0x139c27483d30cd1 0x68c54f872304f2 0x2c3ba878d0cb6 0xbbc2be4007800e)) (q (w 0x2c27384e907a6 0x11842524007800e 0x68e0a3860c8017 0x3b2177c5350945) (w 0x1162076c1bb0aca 0xca605e8607068a 0x175c10e853b0ad5 0x17f457343458e6a))) (q (q (w 0x142426c847c86bb 0x13a6166893e8773 0x96229ac5170375 0x23a448b4415882a) (w 0x2b435582588a77 0x11f401780668baf 0x50c0dd402f8902 0x19e12e8259047e)) (q (w 0x183639782c70efd 0xe662ac83990aa5 0xb3a32dc5410bdd 0x2a6c3e2465f83f2) (w 0xd161e383448cd3 0x259a336c3ab15b5 0xbba339c53d0b4a 0xffa33cc1bb11ae)))) (q (q (q (w 0xaf416786390a72 0x37215ec5450b7e 0x944c843ff809e 0x19fe0ac82708cf7) (w 0x1a0621484210c69 0x2622237c46f07d1 0x2b34281468583c6 0x1a760b48bb48d33)) (q (w 0x4fa1e1c3c30aad 0x1a861278251054a 0x1862354c2fb027d 0x1abc1f346ad8c86) (w 0x110c47c46af87d2 0x2ed2221c09f049e 0x12a2358c2d305aa 0x85c57946b58676))) (q (q (w 0x57e169815e8d6f 0x167c1ae85910771 0x1b0e28b88528d73 0xd4a33bc1c50ced) (w 0xedc33846d5877e 0x10bc21a816e8ce3 0x6a621d81a88dbb 0x123a371c3bf12b1)) (q (w 0x71435446ef8af2 0x1cd436187c48e2f 0x228a361c99305d2 0xb844c9475189e6) (w 0x167c59e419d833a 0x1fcc25f87ea8ed3 0x1efe29f84a28eef 0x1f963c484c70ec5))))) (q (q (q (q (w 0x203e3c884cd0ec5 0x253c20d85911149 0x20762cf850910c2 0x18ce46e86331035) (w 0x20b621784350d95 0x16940dd88d70f7d 0x20be26280068f7f 0x1772419c4cb0f75)) (q (w 0x14440dd483f8866 0x16040798418908b 0x7bc2b340f38b0a 0x21562588a3a909f) (w 0x11f20fbc1f7109d 0xb3a0e9c15503a6 0x167c2da8853157a 0x72c23e484f8a12))) (q (q (w 0x213c398415582aa 0x216e2698afe909f 0x14d242fc6110879 0x10ec2ec45358b72) (w 0x14d42ef48658a2a 0x177a29ac2cf0bba 0x146e16781bb0a36 0x304a434c05111b1)) (q (w 0x4bc126486b8a4a 0x2236028818a90f3 0x1ad244dc59f1665 0x1e603d807903f6) (w 0x29ca03dc5c51951 0x130455b41fb8be6 0x49e2fe81268d6b 0xee2451c4cd18cd)))) (q (q (q (w 0x167c43243b98b3e 0x22960e18a5890cb 0x1f0a453c4bb17bd 0x1aac07647c38992) (w 0x14d62cf853481db 0x1e2435c4e510d5 0x59c4f7407983ea 0xaf62f882bc83eb)) (q (w 0x24021a2c5fd0689 0xb3441a48b1826a 0x12bc51448358b42 0xaf616682bc91af) (w 0x2e7a44fc30d113d 0xb9c3a948d989c6 0x133c25e88048ea7 0x177c2dc884491d3))) (q (q (w 0x2c7a2dcc2cf0bba 0x38236ec1fb0dba 0x1d4c0d348fd80b6 0x1d4e2f885b517f2) (w 0x61a480c9dd10a5 0x30042974917896e 0x24ce09982509253 0x269a32dc2e90cb5)) (q (w 0x1cd4033493583e6 0x1344262877080cf 0x25462688afc927f 0x1a4a9c3830635) (w 0x5543e34977927e 0x14242cf80070956 0x5562f8897708ce 0x7dc573858905dd)))))) (q (q (q (q (q (w 0x20741f287350836 0x167c233847b060e 0xf4c0aa85f10a12 0x225c4bb80070956) (w 0x5560038951000e 0x7de31c88b50f7d 0x20bc2c4c4b90fed 0x1fb231cc007143a)) (q (w 0x106c58f47c790b2 0x18e440ec3d307ca 0xa74449884e905f 0x4b42c585f110a6) (w 0x20bc183835b08f6 0x167c0aa80070956 0x15ba417c6390a12 0x213e17c81ff117e))) (q (q (w 0x17c442982bd0e5d 0x14242cf8469105e 0x19a15ec1550c72 0x106c1fd40678b42) (w 0xca61e98328905f 0x214e38f84ad0e41 0x87429c88bf0ad9 0xca4429827900ce)) (q (w 0x245441783e70126 0xf4c50e85f10f8e 0xaf40aa80070956 0xd6c183881c80cf) (w 0x55403382bd0296 0xca6262858880cf 0x44009800f0609 0x10d42c8894f068a)))) (q (q (q (w 0x52c35c83b9085e 0xaf403385fd0c72 0x2e54003406782aa 0x132c3d342bd80ce) (w 0xd6e00381e9068b 0xd6c388863b0ef9 0x21cc1838409025a 0xd6c26581b286b7)) (q (w 0x19c2cf8155000e 0x2e2c003435b857a 0xd6e033835b0773 0x1d12204c4cb0f21) (w 0x1c265856d8202 0x3b21adc35b00ce 0x132c3a287bf036a 0x12ac23381a300ce))) (q (q (w 0xaf41ad8155000e 0x1eaa033c0670772 0x55659b82530276 0x68e217843516f5) (w 0x5520dac1f10375 0x19c3cc4155887a 0xaf611a824e83e3 0x193c1ed8c7d0cb1)) (q (w 0x714142816d1762 0x1f040f1801b09d6 0x7a45e682711456 0x94a0b6c0bd0466) (w 0x1cca1adc2a50e86 0x8440c643b9820e 0xdde1bb835089d7 0xfca29acbf90a69))))) (q (q (q (q (w 0x188405243f387b2 0x167c42d45898c0a 0x18ee119897e8c73 0x9c203bc0771075) (w 0x12235cc23302c6 0x2662024c2c505c2 0x1292162c5b505d2 0xc4423b467f8cfe)) (q (w 0x281a3a1c4c9026e 0x2fba3dfc8130aee 0xb440b547c7817a 0x204e05e89cf124e) (w 0x23a43bc84b50ee5 0x20be05e80de903b 0x122a414c1631051 0x13aa245cb290746))) (q (q (w 0x2a4429644eb80ba 0xada41dc6d70eaa 0x1832429c85502fa 0x6bc341460d93da) (w 0xbcc107815e835f 0x2ecc216468385f2 0x15c188898690b3 0x228e45188088623)) (q (w 0x120c23f846709b9 0x63418384f3025a 0x85402e89590ab2 0x139446b8800916b) (w 0x138c27289b6917f 0x19bc0f38ade91d3 0x22fe45f88d711a6 0xd4c1a7801d062d)))) (q (q (q (w 0x234e1698658862f 0x186430483db17e1 0xfbc33f43db80c2 0x741ed43ef863e) (w 0xc9c392834f06a6 0x1a5c21e868287b7 0x235e19388128cff 0x213a48ac4c50f65)) (q (w 0x2c7c4a7841b053a 0x11ea427c5b50a12 0x264a1c3c3870706 0x132c3a249598b16) (w 0x25fe25c878a92ef 0x2e224c1c4b90e41 0x1e3a162c5f3058a 0x1544b549958af2))) (q (q (w 0x26ae02a83509343 0x74a4d8cc03132d 0x2042c441d38baa 0x30bc238818c8b13) (w 0x26de1de8213130e 0x26e6260830d1555 0x23a640483bd11d1 0x18e27384e500c5)) (q (w 0xfe2273c53312dd 0xf4420045338b0a 0x221e44383e692df 0x2b8242ec15b10b9) (w 0x133c4c649d989e6 0x27b61bf850293bb 0x26c42e899b04e1 0x5da4f7c233012a))))))) (q (q (q (q (q (q (w 0x27d625184a1008e 0x1cda3a6c5f30e99 0x7f40dd4a0780ce 0x2dac06685a9181a) (w 0x15842ae873906d6 0x3e407e80fb079e 0x281c1b2836b01ea 0x75c22f8111020e)) (q (w 0x16dc21785d90bba 0x3ec162841881f7 0x1ce207dc42f0b6e 0x161420c80f907fa) (w 0x41c50380fb0afe 0xcf207cc42f0b6e 0x2a941a940fb808a 0x8cc5ee40fd81be))) (q (q (w 0x384127803500aa 0x185c3c442c581b6 0x19c3c243659192 0x16c37d43cf8f06) (w 0x15861868a528abb 0x177618f852312a9 0xfe24aac5a712cd 0x14ca503c3010606)) (q (w 0x12d45f545338afe 0x14f419a8b7c896b 0x37c00c80da9427 0x2c644dd865c942f) (w 0x1ec457887ba9433 0x28a62d38bf4944f 0x36c0708035147d 0x11c4d34a2b8432)))) (q (q (q (w 0xaac43c40479926 0x28ee0e2818690f3 0xf9c01a801d1309 0x28fe06d80e107d6) (w 0x37c01b80390925 0x26ec6044a49892e 0xdc5da4a4f91e2 0x9cc50b80df0472)) (q (w 0x285e4e18a0b04de 0x29662c7859b07f1 0x1eba0f8c1f10f35 0x22d252ec7ad000e) (w 0x1b4c28348b58782 0x42437d4a738cc6 0x15d44ec847e9517 0xa9c129824f025a))) (q (q (w 0x2a3603387ce93b3 0x23243b187e51015 0x6b432c4a978f06 0x21540e181869533) (w 0xa9c17841318262 0x18e6284863890ab 0xf661ec840b07e1 0xc5a323c37d0c8d)) (q (w 0x1b1a54dc4f50a9e 0xc8c1a74a9d800e 0x17c44a74a9f95b2 0x2843dc4aa38b6a) (w 0x22aa3dcc2330132 0xf5c1f348ab8132 0x36c60f80e09557 0x2a762658a9c955b))))) (q (q (q (q (w 0x206255ac09f0ff5 0x93a55bc30909f6 0x239a2e2c5750b8a 0xebc4c248e7884a) (w 0x13d418686929577 0x21ee43d8472957b 0x1002561c40317ed 0x47437c40c98192)) (q (w 0x1b9c00a80df00b6 0x26d450380b30806 0xd8c1b4830106de 0xfe200ac5a70606) (w 0xc0406446e7880e 0x1b9c2d383ed0606 0x542d383030602 0xc0e2148ab68193))) (q (q (w 0x1b9e04b809d0c21 0x114a37cc05f06d9 0x92c3494ab7884a 0x2b1e1868c3d08f2) (w 0xd8c0648a9d1501 0x2df21b1c36f06d2 0x16442dd85bd03ee 0x17dc592853109ae)) (q (w 0xda62b983f483ef 0xbda1b7c5731179 0xdbc2e443f582be 0x31fc01c8a7886df) (w 0x10741de88f3130e 0x4fa53cc30d0846 0x8d4126824f0142 0x1a43704a9d853e)))) (q (q (q (w 0x2041374acd80ca 0x30bc296895e95b3 0x19043ad813d02fe 0x183c31a85c30dbe) (w 0xa2400189970cc6 0x118c3c78aca8513 0x139e19a84e68b87 0x21523adc213122d)) (q (w 0x15d449c478f8426 0x245e1d480cc90ab 0xbe249cc05f151d 0x24124afc1c90386) (w 0xa8c42e4905809e 0x21e404a809b151f 0x8cc13881e91126 0x2b6e1198b5a9597))) (q (q (w 0xfa414e857710f5 0xebc338487b9836 0x2b7e1618b548ce3 0x1162528c5f714a1) (w 0xfda577c4250c46 0x251e05e8b7f128e 0x281a579c69f0de5 0x34e11480d501a6)) (q (w 0x23cc4c380510665 0x2bca503c3bd099e 0xd42579c791023a 0x10943c14af58656) (w 0x2bfe11c885c95fb 0x1e2418f88c9118d 0x2c3e2688006960b 0x1cba43bc2eb10ed)))))) (q (q (q (q (q (w 0x90c0484b1d820a 0x90e2d484e68123 0xcf64968b570679 0x139e02a804f1185) (w 0x24b63c280070f05 0xcea590c4d10ec5 0x2c9219dcc93008e 0x209c40f4b278bf2)) (q (w 0x2b521d2c3a7074a 0x292c39743a79442 0x17d42d3819c9497 0x17bc50485e0833b) (w 0x28262da84590836 0x211256ac5a71435 0x10cc2dc85df01e6 0x1cbc16788710566))) (q (q (w 0xf3c5168ad503f2 0x14dc56a40f38be2 0xc3c01083e88567 0xc2441245b98282) (w 0x90e2698242904b 0xd3c1aa80390665 0x2cbe1d68452908b 0x2cde04e898507c9)) (q (w 0x11e2423c5a7108d 0x70417b4b39838a 0x298e2fc8a628383 0x17a44cc81f91111) (w 0x139c34d41f98b6a 0x2cf626083209333 0xae015838d0635 0xe363c484f506c9)))) (q (q (q (w 0x185e18684f50c2d 0x6d614a81cd0369 0xa5645d857510f1 0x242c04d801b03d1) (w 0x12a423384de9177 0xc7c0c58159094e 0x5ec40583510a96 0x2f4a253c05f099e)) (q (w 0x84c5ac818b0a46 0x152e24388be899f 0x54423e81d704c1 0x168c57d48bf8b46) (w 0x1b6e1b186da9217 0x51257dc05f1655 0x1b6a0a2c5a302a2 0x1c6a055c0ab0162))) (q (q (w 0x25c2595c71900ce 0x222c0c5896392c6 0x2d1e36989ec92e3 0x17440ef837b0c69) (w 0x2c644dd82f905e6 0x15544d1863886f7 0x9041b146398a12 0x9642d1815304ba)) (q (w 0x1eec0fb876686c7 0x2db441b49a38f62 0x88c22b4b498536 0x9c2111cbaf08aa) (w 0x30f230dc26f0c36 0x192430286e707ae 0x2d3e02780550c82 0x10e42cf85f303f1))))) (q (q (q (q (w 0x1e2c23384ce96af 0x2d6454b831f091a 0x248c02f817b06a6 0x12343c544cf8426) (w 0x129e2a28523094e 0x1b9a5adc8a70ef9 0x26ec1f3865d02ba 0x19ac3c983d50842)) (q (w 0x190432486450b3e 0x13cc0e389f70906 0x5763c4812d0f1a 0x50432086c10a5d) (w 0x37431586de8907 0x1df40b0826b1636 0x79c24181c505e2 0x1e2c233815d0aa6))) (q (q (w 0x1e241098bfb1246 0xc3c184830715d6 0x132c1a983af06a2 0x84c02f8b5b00be) (w 0x1e2c2d484a682bb 0x154c2ac848d067e 0x133c2d4878a84d7 0x84c4918547091a)) (q (w 0x18ac1ea83e88907 0x123634786950cde 0xcfc2468b5b0665 0x120c2ab83b7075e) (w 0x248c0ae803f04d6 0x24b4003878d0426 0x576388805f0996 0x29d2135cb3707d5)))) (q (q (q (w 0x10ec28d44838be2 0x129e2628aea891b 0x34a267c4e314e5 0x132418840d38b52) (w 0x74e2e981d28623 0x2af2098c4b10261 0x12f449c44bf897e 0x10562d08414897b)) (q (w 0x282a28dc5a10d85 0x12c4414452f85aa 0x151e26489b68963 0x2a6a2e9c5491431) (w 0x12b4524454d8a9a 0x1b0e04f887a8d83 0x22d21bdc54906f5 0x12e4403482982f6))) (q (q (w 0x22d625c87a090f7 0x24e6394809f0f25 0xc1c1f184890a39 0xc046494489854e) (w 0x26de0098011001e 0x15a425181ef13e9 0x17dc2dd8b249417 0x15940f784a29433)) (q (w 0x28f20f7c5a50b22 0xf1c1e489b7098a 0x12ac2988a19116e 0x5e40cd49b78bee) (w 0xf2418d800d0052 0x143416f81470ade 0x26dc44b8329044a 0x5e62fb84ab0362)))))))) (q (q (q (q (q (q (q (w 0x17ac49f89350ac9 0x17dc29881f7164a 0x225e25c823c83ef 0x1c0bc85f70b65) (w 0x24d625c873e8b67 0x26de00381790a55 0x3d45a884311269 0x14dc44b85390376)) (q (w 0x25cc2c681f70b66 0x17dc0038179136e 0x117c086840481eb 0x3d42fb83c907da) (w 0x101421b8934880b 0x1c0bc81f701ea 0x7de265881081eb 0x1c07a810712ed))) (q (q (w 0x101600786da81eb 0x16362d6840b0b99 0x1f7c2d9c0670fa1 0x37c05c862a912f) (w 0xed438249b781c2 0x266c52a80da8e0b 0xd7c4db8055009e 0x108c20e84250d36)) (q (w 0x18543158c26947b 0x26de4db8055009e 0x292603985130721 0x1eba23ac1bf08e9) (w 0x61a539c7ad01ea 0xa141374a0d941a 0x169c0224287850e 0x52c4a98a0a94eb)))) (q (q (q (w 0x216c23385a902a6 0x254e2d184d30aaa 0x154254dc0670fa5 0x2a6c3f04aeb899e) (w 0x117c1e4874c9537 0x1d3654d843906c2 0x1d3411e83a508bd 0x17cc54d843901f2)) (q (w 0x8f604f88fc81f3 0x27c2da88830f15 0x1c842f9805b01c2 0x3e454d87d30806) (w 0x21c207cc11d0e06 0x7ac24a43a5853a 0x139c57a474d83c6 0xf5c54f869b130a))) (q (q (w 0x3ec299488387aa 0x2bd604f8c3c81f7 0x106258dc3c903c9 0x26d259bc0ef0862) (w 0xd340704b51904e 0x29521a6c00710e6 0x115401e8395083a 0xfc45d78457102e)) (q (w 0x3d43fa83d3101a 0xd1c55c4817813a 0x26cc00382b501be 0x27440b8447088a) (w 0x1fd41e9880d069a 0xa9417d42b581ea 0x1ca21a6c6a1068f 0xad615a88178c3e))))) (q (q (q (q (w 0x1f6a439c5bb0bd1 0x2a824d9c7e9056a 0xf5c3134a558b02 0x2a861f583e707aa) (w 0x5640b189a7100d 0x2d762568a5296b7 0xfac61e83811309 0x10a43514b6d861a)) (q (w 0x18ac55f46a38842 0x2ac61048ab0957f 0xd4a26dc4db0dbd 0x1b6433784e706ee) (w 0x2dc21bbc52d0dae 0x21ac1b8857d0512 0x21450384630a4e 0x1a6c4c286150d22))) (q (q (w 0x27141ce8b6d06be 0x13e43c1830d11e6 0x30bc5ac805109ee 0x1e341de85470622) (w 0x1e4c1e783ed0986 0x2bcc47d42898426 0xc342a2846906ca 0x1dfc09187110986)) (q (w 0xc4c0b08b6c86cb 0x153c0db83bb1242 0x1d241d7836509e6 0x130c3c681230e22) (w 0x48e3bf877d0f26 0xc341f5841b1495 0x16a400541b789e6 0x58c0bf878b08ee)))) (q (q (q (w 0x2f1c138400b82b2 0xd9618684770af2 0x1a440d6886b140d 0x27741ce869b130a) (w 0x6dc1b2818308da 0xfb43c684f709f2 0x1d2418889c50efe 0x2eb418f800b00a2)) (q (w 0x48c3c38987077a 0x137c1e7877d061a 0x5ec2a284690f26 0x158453c400b8986) (w 0x48c3c3800b1142 0xc341e783ed0f1a 0x572005c7930986 0x1e0c00582890d9e))) (q (q (w 0x48e08a86f28017 0x1cbc186815d0d3e 0xcc559415d8f06 0x11cc1d78abf08c2) (w 0x232454b838d118e 0x13d42a2817b09be 0x2c58285a9000e 0x1e2c261892d08d2)) (q (w 0x21da0d6c7110f06 0x1e0c0ae877f084a 0x130c507800b035a 0x5763c1800b09ea) (w 0x1e0a0d6cafd0f0d 0x2e0ae800b0e9e 0x4dc2308bd30311 0x17920aec4c90e86)))))) (q (q (q (q (q (w 0x161407d41898b02 0x6de373866081f7 0x158a144c663168d 0xc46369835f0a06) (w 0x28ca1b2c4d10c59 0x30f402a8b4f0aee 0x15c4b5405581c2 0x15c18f815c871b)) (q (w 0x25242004057871a 0xe362da860282bb 0x115a1ddc02b03b1 0xacc07944c3875a) (w 0x132623189b081e7 0x2f221bdc37b08b1 0x125226fc35309ce 0xbdc24ac1dd03c2))) (q (q (w 0x2e7455c45278e9a 0x8c649831f0a8f 0x10941f383e50f16 0xad41e984bb0fca) (w 0x1e0c3c283cf125a 0x124a316c7630efa 0xf442bb8271154a 0xcfc22c46cf8af6)) (q (w 0x2ea414446d9884a 0x15e42b88ad30b92 0x22f41f286d90926 0x26ec3c681630d9e) (w 0xa263be8783084a 0x16042d588c10aa9 0x119c4fa81f30bde 0x1e245dd830709a6)))) (q (q (q (w 0x15143c188bd07ca 0x183a249c78b0a62 0x1b24136855585aa 0xc3c18689ed10ba) (w 0x324c3368a0a8db3 0x19b629884d308ce 0x9b416a8ac10c69 0x1e24395805710ba)) (q (w 0x2ea427986d90cda 0x15cc1ea83d70b92 0x1e2c29884930af6 0x1e342d38b210512) (w 0x10944dd862d0a8a 0x1dfc3b1877d0f06 0x15c079879280af 0x15e3c38b1d0c5a))) (q (q (w 0x30bc29184f31411 0x1e242cf83bd131a 0x2e2d382130016 0x2c144ca050f25) (w 0x24b43bf87870f22 0x1d8c02b880f0f06 0x7600e8be88017 0x24b400589d70511)) (q (w 0x1e0c02b8791101e 0x142c2b4400b8f0e 0xf3c0d6879280af 0x244c33c41ad87da) (w 0x119c29885a505be 0x12ac4bc897f060e 0x1e0c49683d307ca 0x6b60d683ed0016))))) (q (q (q (q (w 0x1e441f684cb1259 0x2b9409141ad835a 0x28f2091c7870e5e 0x1e3422a8457075a) (w 0x48c38887830efa 0x15e436041238f0e 0x198c56b88c30622 0x27458c89bb0ba6)) (q (w 0x7d2144ca3f012e 0xa2416a82f70972 0x22cc3c888eb0f16 0xe5c41e856309e6) (w 0x109457789f30756 0x48c0d6800b0f1a 0x1dfc3be87830e22 0x3cc3c2400b8f0e))) (q (q (w 0x83c63240f3835a 0x80c5a083a1061a 0x102445983bd147a 0x1c1436980f30f22) (w 0x1e0c0058793136e 0x1e1c3be878d0efe 0x2e58e87110246 0x23cc61e831f12dd)) (q (w 0x1cbc080800a81e7 0x48e54483108017 0x2a840d6c0b907fd 0x1cbc083800a8513) (w 0x56e0ad8a0c8017 0xf1c2f581b50ad5 0x10bc21a8a810a6e 0x16d41ae8509129e)))) (q (q (q (w 0xd760d387e085bf 0x2342161c2c30015 0x2d456b43cf86fa 0x102619c892a87ff) (w 0x124e23384d31215 0x21fa2e9c5a510e5 0xb54276462d8bfa 0x191431480a51382)) (q (w 0x13b6010813f0c92 0x155a336c9e10015 0x2bfa33cc34f127a 0x27c12b46c18476) (w 0x1b7e45d899a8db3 0x2b2a379c0670fb1 0x78c33b4711826a 0xa1e138826f050e))) (q (q (w 0x20ac13881e30d39 0x169c5b546778466 0x1cbe5498a2a8d3b 0x1c1a3a1c9d71021) (w 0x3d439b474d80b2 0x27c46247638e72 0x1f8407a87d28efb 0x1e0e54687dc8eff)) (q (w 0x1f623c2c29f0bc5 0x1e1e3938811182a 0x3a3c4c39b1079 0x15d457043198632) (w 0x1e3621c85de8f17 0x93a3c8c2a90cc5 0x19c39c478b8f16 0x2ad43d647938e6e))))))) (q (q (q (q (q (q (w 0x1aac12e47e58f66 0xb6016800a901f 0x203e049880f0e59 0x1c5243bc1e31505) (w 0x305401647e58fca 0x188e311863490ff 0x95e03382570569 0x14ea1f9c44507e5)) (q (w 0xec3dc453b89ea 0x1ee6119826f04da 0x14ec30b83e1158d 0x1b6a29dc4c109ea) (w 0xb5449440d181a2 0x9bc36082729143 0x34606882288d83 0x8a2460c2ab151d))) (q (q (w 0x2a068c0d10196 0xa745c24229931e 0x2326212898f118b 0x1012468c30d0ed5) (w 0x1eba202c0130022 0x252a475c7ad00ce 0x2af430b8bd7053a 0x222247dc4c1061a)) (q (w 0xefc383492d8a7a 0x22ca49ec4591166 0xd9a4a4cac1147a 0xd9e5238a390c56) (w 0x18ae219843b0809 0x1322aec55d01bd 0x252e17580e100b6 0x19724a7c1591701)))) (q (q (q (w 0x8cc43c87c113de 0x14cc07480fa92d7 0xf8c2e840e98b02 0x21aa299c693049e) (w 0xde62a9855906f2 0x11024b7c30713b1 0xdac1b0845f0232 0x13d442a853286c3)) (q (w 0x14ce1e98b688883 0x15523adc1630eb5 0x23fc36a455585a6 0xb0400548558de2) (w 0x1844324863291ff 0x207c1d4888892f3 0x206c00543a98b4e 0x1cb2160c29d0582))) (q (q (w 0x2604005481f820a 0x59c0b481b69113 0x2146428800a836f 0x23e24bfc47107d5) (w 0x27c2bc857708de 0x1dac003876c88df 0xc7c08188549303 0x40c39648558e5a)) (q (w 0x18b61e4862c931f 0x179a4d8c81f0ecd 0x26624f0c539169a 0x111c26149999396) (w 0x2b6056800a8987 0x2a19ec36b0679 0x107c22a42418482 0x27be59a863486d7))))) (q (q (q (q (w 0x13c24bac58112e9 0x257c17c8ae1037e 0xb2400544f1854a 0x53e0a7800a8593) (w 0x2a0a1c1430015 0x97c005425b84b6 0x98e131800a84bf 0x2a12ec25d0015)) (q (w 0x98400542bf857e 0x96612c800a84c3 0x2a058c0b10015 0x2bc00540a98152) (w 0x16862d0800a815f 0x2a2d1c5a30015 0x9e4005427584ea 0x5260a4800a84f3))) (q (q (w 0x2a11fc23f0015 0xaec00542b98572 0x52e0a5800a8577 0x2a0a8c1510015) (w 0x91413f415382a6 0x9f6122827c84ff 0x238a166c2cd0015 0x1aac00548e3848a)) (q (w 0x1cd639a800a8d57 0x2a4aec95d0015 0x3ac005495792ae 0x257e4de800a81d7) (w 0x2a4deca7f0015 0x210c005475d8eba 0x2246448800a9087 0x2a501ca030015)))) (q (q (q (w 0x2c0c0054a079462 0x282e591800a9413 0x2a506cb4b0015 0x1874005449f893e) (w 0x886110800a8c3b 0x2a515caa90015 0x1f240054a319852 0x288e511800a8f93)) (q (w 0xc4a095c2450255 0x39c0054313848a 0x3b6076800a81cf 0x2a0d9c2450365) (w 0x105400545d78bae 0x13a6274800a882b 0x2a28dc51b0015 0x20d400543fb87f6))) (q (q (w 0x1d4e3a9800a906b 0x2a0e9c24503a5 0x91449c4a3d95be 0x5160a2800a9273) (w 0x2a45fc8bf0015 0x914235490b9216 0x2ae055800a848b 0x2a1b1c3630015)) (q (w 0x2954005446b92a6 0x203e407800a92a7 0x2a249c4930015 0x23ec00548c99192) (w 0xc5444089648017 0x2206201833c862b 0x632071c0e308bd 0x94a47dc4cd042a)))))) (q (q (q (q (q (w 0x11fa33dc0a10cf6 0xd4c2c181590bba 0xc1c09684f30aae 0x256c1e088290316) (w 0x85402e894111f6 0x8560bd84cb0a8a 0x142c2b7838308fd 0x177604d89328707)) (q (w 0x17aa2afcc050abd 0xe362d285ef071a 0x1c7c393887515d1 0x16f411f859c90eb) (w 0x8fc15c826091f7 0x24ce4ab84808573 0x18423c8c2a10f21 0x27da4a0c85d111a))) (q (q (w 0x255e27a84fd05f6 0x17920e1c1c308e9 0xad223ac5a70b76 0x22b44f842b580ce) (w 0x1ad455d49658f66 0x1ecc49889a111e6 0x189c4d546b58f6e 0xf5c1d783b7130a)) (q (w 0x25e4073493187aa 0x24c41a78307061e 0x186a498c46907ae 0x19043268605016a) (w 0xc3c07382330c66 0x1d9c49883e9060e 0x132c0d684870f6e 0x6b435a8a4508d2)))) (q (q (q (w 0x29f43de46b58996 0xebc14e860d0c4e 0x1d9c140836506c6 0xc1c45683e301ce) (w 0x35c19c831f0f6e 0x25c04f80930f76 0x2c3408e86f686c7 0x1ad439984cb06c6)) (q (w 0x1eb43ca831f0f76 0xa2c10682fa86c7 0x9c40c58c4903be 0x39c3b3816104e6) (w 0x129c1a887b3060e 0x2741b180b9009e 0x1edc3d686b5013e 0x1eec265831f0f2a))) (q (q (w 0x9c41d38c0a809f 0x2132073c57b07ae 0x1002145c30d1422 0xe0428142fb819e) (w 0xd8e15385cd15c2 0xa9c39c878d0fd1 0x155431f4627853a 0x2843dc88930c7f)) (q (w 0x241c0da85668d6b 0xa9c2448b84836b 0x972244c4251196 0x22722b3c2cd015a) (w 0x1aa20f3c1e703d6 0x14642e885af09ea 0x79c2ab478d8b9a 0x1ce23f4c4cd040a))))) (q (q (q (q (w 0x90412e4907815a 0x25e64838a0a9263 0x4b408484eb0df9 0x241c268829d04b2) (w 0x241c4bc876c920f 0x13643f34907853a 0x25e60ff82170342 0x25e44d0c1090df9)) (q (w 0xbe40a5861d159a 0x8444d0461d920e 0x18743b6890705f2 0x187408587ae8c3b) (w 0x241e1728a628c3b 0x2bd24bcc29d1125 0x41439c4985930a 0x11224d5c7af1343))) (q (q (w 0x7a43d44449840a 0x14340a8847e93e3 0x162e2c58a8693ef 0x1494196892507e1) (w 0x2c2409f432d888e 0x3ee2bf80fa87e3 0x982223c5f71651 0x9820a7c2c9029e)) (q (w 0x71c2a9492582a2 0x282e152820f049a 0x1dac58f8a7b0ef5 0x284457887789423) (w 0x28fe083872c9423 0x29f2525c1190e1d 0x1dba52ac6350d02 0x28465088a79947e)))) (q (q (q (w 0x306a53ec11d0de1 0x25be153809f12de 0x29fe2dd83dd166d 0x1cb2540c3bd156d) (w 0x263c3784a878232 0x2a361cb8310931f 0x27cc3828b19136e 0xcc2547c425140a)) (q (w 0x1dac3bd84250a62 0x29be53785c89527 0xc1c3bc895111bd 0x29bc279847b08d6) (w 0x27d40f984890b46 0x2a4c25084a3063e 0x10942d484670ece 0x237e40f876b0ef6))) (q (q (w 0x13cc5a981d30e69 0x1de44a883bd0aa2 0x148c298853f03f2 0x237c2cf85a908ce) (w 0xe340f989f483a7 0x119c251881f163e 0x16a422788df03a6 0x237e1d7855083a7)) (q (w 0x23320e9c1d314f1 0xa040668a59101e 0x1cb2407c70f080e 0x1bc451f880f022a) (w 0x148c24d853f0642 0x74c25584d30ef2 0x12a2407c81f0ece 0x101c42a80cd129a))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c51f876f071a 0x134c25585a908ce 0xe32466c81f03a6 0x254622787cb05a2) (w 0x25464a8810d0edd 0x203c46681090de2 0x1d9c0e984d30ef2 0x148c4a8480f903e)) (q (w 0x1de411e83210e1e 0x233640f87670ed6 0x27c42a89bf01b5 0x1dbc084870f080e) (w 0x203c46686f1147e 0x1dac0e984ab09a6 0x6ac16887b883a7 0xa9c40d87c1147e))) (q (q (w 0x16042d1859f0ef6 0x1dac1f6876503a6 0x1ee20e9c81f0ece 0xed41a7480f813e) (w 0x70417943b58612 0xe5c5bc8b408383 0x1074211883c90ab 0x1094004898e919b)) (q (w 0xcc24a8c76b0ef6 0x1dd44668951163e 0xcc63b583ed1422 0x80c2a884610ea1) (w 0x1de440e84dd15ee 0x74c3b9859f163e 0xcc41d68a110742 0x74c4f9877a83a7)))) (q (q (q (w 0x29e43b58331075a 0xcc625c898083a7 0x2e7449b83ef1571 0x169423d876509e6) (w 0x168c198877308ce 0x95c24483070046 0x109440f87670a66 0x260407a84ab0ede)) (q (w 0x74c3b682b51422 0x17cc28d41d38ed6 0x54e0a982608663 0x165411f865b0375) (w 0x1af44ae82630b1e 0x116e22d81d287df 0x24c50480331541 0xfba28dc76b0eea))) (q (q (w 0x1c3c471828101d6 0x1dac17581d30836 0x1db428d845b066e 0x10c4158839301ea) (w 0x10e43bd88e3086e 0x1c3c0e9841b0e5a 0xcde3b582eb150e 0x4fc1ea83091611)) (q (w 0x1df41f383eb004a 0xec41543e7813e 0xcdc4d843ef913a 0x8cc28c86b4866f) (w 0x2d02218c2a71196 0xeb42818453040e 0x192c307866b0da6 0x1474255813f0c82))))) (q (q (q (q (w 0x16bc244821b104a 0x11a43eb85730b5a 0x116e46580a1054e 0x1f5c22d85750a31) (w 0x454378445b854e 0x10fc3b7841b0012 0x1c3c19b81d30b7e 0x29ec5478764887f)) (q (w 0x1dd421f881f0ece 0x1dac19b876f08d2 0xacc3f88778887f 0x1cb4219843b0562) (w 0x1dec19b876f03a6 0x1dac21f82b50eda 0xe40508c0683a7 0xfac4c3884507ae))) (q (q (w 0xef41848825076a 0x10fe4558aa0866f 0x2e122b9c8d504c1 0x1094153851d051e) (w 0xb3c43882b0851f 0x22545b082b30be2 0x163e1de86708563 0x2e842f087f10edd)) (q (w 0x1822d6c2cd0b42 0x1a6c30c820315ca 0x196e04c88ab0c12 0x19c62608ac116d9) (w 0x2714338809f0cb5 0x177a27bc4f70982 0x17cc4aa8a290cbe 0xe427b465f8872)))) (q (q (q (w 0x13de26083bd069e 0x13dc18ac0a10629 0x16b432f876f130e 0x13cc27a877b0b6a) (w 0x13043b588d10eea 0x196a2d6c1d30ee2 0x261c211834f0072 0x1dba32dc3bd138a)) (q (w 0x11bc387865b0232 0x30f40108a0f0eea 0x16b423c84730aee 0x1dc4260876b11a2) (w 0x2c3453e467183a6 0x130446881190e1e 0x19b235ec1d30ee2 0x1dec37882cd022a))) (q (q (w 0x1af43b789b90d6e 0x4b461e80930ce2 0x16b423984790aee 0x23443b5881f0ece) (w 0x13060e987710982 0x2d8433482cf0905 0xac43bc44838b4e 0x80c59742b18982)) (q (w 0x4f4320866b0b5b 0xfac42682a90042 0x10941478b850e56 0x24fc4e282b10ef6) (w 0x23443ba881f0ece 0xac63b581d30ee2 0x292a336c1c91671 0xe0444786719836)))))) (q (q (q (q (q (w 0x74c3b888d10ed6 0x30f235bc2b10ede 0x21142bb86951706 0xd542b084730072) (w 0x1dac35b8759069e 0x74c3b888d107da 0x4b451146b786ae 0xe043bd851b109a)) (q (w 0x23443b58b5d09fe 0x13043bc81d30ee2 0x13fe1ab82b10ede 0x1dea28dc1d3127d) (w 0x1dac29889550e56 0x13fa35ec1d30ee2 0x1adc35e87730a36 0xac43b784c10ef2))) (q (q (w 0x1b9c4ea44ff8a36 0x23f424b86b7813a 0x1adc02a46bd967e 0x220a02ac371092e) (w 0x125e1f480dd0036 0xac43b786bd14f9 0x1dac28d8371038e 0x74c3b888d116ba)) (q (w 0xc5444183e88d6f 0x1dac3ba86b7013e 0x1dc423184ff11a2 0x27fa35bc51b03a6) (w 0x26441f482a707aa 0xf8447789fe8de3 0x103c4ff475187aa 0x1d441f2868d0afa)))) (q (q (q (w 0x71c378824b0492 0x129c18f8ac28493 0xd7c3258a330036 0x2b4511877b14d6) (w 0x4b435b870f0492 0x118c5ae8371153e 0x1dc4468876b0eea 0x1dbc260877903a6)) (q (w 0x92627f851b0562 0x400d8333094d 0x19bc325868f1466 0x15dc5cc83d506be) (w 0xd541ca84a6881f 0x4f45a78a4a872b 0x71c20783950036 0x1dd42bb8b9908e6))) (q (q (w 0x1dc446883ed0ed6 0x13fc158876f03a6 0x1a322bec51b0492 0x2d3c31480a3010a) (w 0xf942398a330c92 0x288c3bd802111a2 0x24c158876f025a 0x146c0e98771187a)) (q (w 0x21626087790ed6 0x21b416a8ad90145 0x96430786290e1e 0xa743208649169e) (w 0x2ddc3498b35027a 0x2142bc857108da 0x1dec01088d10eea 0xac43b7812d1446))))) (q (q (q (q (w 0x1dc42be8c3d0126 0x1de43b5851b03a6 0x15c45bb40858982 0xd7c3258a33027a) (w 0x1dec5358085072a 0x1dd409680211446 0x1dbc260877911a2 0x30f404984ff0562)) (q (w 0x146c0e987710afa 0x2cfc05140858ed6 0x1a441998005007a 0x11b664c86a30c4a) (w 0x18962fe82cd0bbd 0xcca03ec07d05f1 0x1f4253846d0002 0x1a443528845078a))) (q (q (w 0x1f65358c990cde 0x17ac254894d1369 0xc7c2fb8531104e 0xec453e43c58b52) (w 0xa2c03e83c5175a 0x118427986250ef6 0x106c042847708f2 0x1dd42be8c3d07ca)) (q (w 0x1dc446883ed0ed6 0x1dbc260877903a6 0x9243b984ff0562 0xa9c33840858a36) (w 0x74c3b888d10ed6 0x92604282b10ede 0x17f421c86c31495 0x1dac04282490ef6)))) (q (q (q (w 0x1de40e9877111a2 0x146c158876f0982 0x9262e383ea810b 0x2602042c0851361) (w 0x74c3b88085098a 0xe4c20240858e5a 0x106c21a842f1542 0xac6268888c83a7)) (q (w 0x24b21d8c43510dd 0x29844c243c58b52 0x11bc09d888f14e2 0x1b43fc413b861a) (w 0x25f44ef87d080db 0x25b4414869f0782 0x1c7a236c7d90df6 0xa261f58289061a))) (q (q (w 0x1d8a260c9410cc1 0x1e4a27fc5a11666 0x4ea27fc4ff059a 0xc3430588dd153e) (w 0x4ee1198463074e 0x20ac32782d511a5 0x8cc00280810c36 0x146e0838792800b)) (q (w 0x130616a82d30981 0x21722bec0bd13a5 0xc9c2d845a9853e 0x18a615384408c4b) (w 0x154410383af0c69 0x193e391886b0aa6 0xa844dd83e30579 0x22ac01f848e8cdf))))))) (q (q (q (q (q (q (w 0x243c32e8571045e 0xfe15389bb0b9a 0x4fc19786ef0499 0x8be32280a11156) (w 0x2cc2126c4af0ac1 0xd541a780190072 0x1c542448718865f 0x9c416a8c22895f)) (q (w 0x6f445f823104da 0x2d405c86048ac3 0xdb401b861a8ce3 0x190432686711212) (w 0x2a9c3cc40378c66 0x186e51a874686db 0x1e6a326c7870f75 0x1a3e3ce879901ea))) (q (q (w 0xda348c04f0f61 0x19c37e469f8466 0xf0462b46a38df6 0xb7e2fe82de8783) (w 0x99a0d0c1a10109 0x16841618843071e 0x160c2cc825c84cf 0x52e0a5808484bb)) (q (w 0x906054824104bd 0x1152054c0a91261 0xad21c7c705107a 0x131c00345338a66) (w 0x1a2c1c6c50d8e 0x58c4b44599899a 0x12ce25980068d4b 0x2c9a032c0650109)))) (q (q (q (w 0x1a3235bca130b22 0x5645f7468d87c2 0x2f425084a3063e 0x9cc18f894e8ddf) (w 0x1bbc2c582d1139e 0x1bbe2d28531017a 0x22e2f3808b123d 0x1fec1f0888f0f01)) (q (w 0x2f8a1f0c89f061a 0x89c0ec45e78b6a 0xfbc01085888de3 0x3d437d45899056) (w 0x17f41d8470f8dfa 0x17f62da89008763 0x1be20a9c0b102a5 0x2bdc1f38aa11442))) (q (q (w 0x221c5888a67038a 0x1cb6265809f0efa 0x2d4c57884f317c9 0xef43d185a1059a) (w 0x2baa3a8c4cb000e 0x2b041d08207061a 0xb1441e829f1682 0x1c1de845706b6)) (q (w 0x1e52162c4cb013e 0x1e8c162875993ae 0x108c21280070f36 0xdb43a884cb083a) (w 0x106c3988423083a 0x1bd23a8c7991166 0x55454e4765822a 0x1a5c31a864b1706))))) (q (q (q (q (w 0xd3c01c8c7f0ec2 0x78420e8423130e 0xef42ac820f0aa2 0x18d43258a9c82ab) (w 0x78620e84230ec2 0x5be21d843302dd 0xdaa107c5f708bd 0xa742b9436b8b1a)) (q (w 0x2e1221dc8f10867 0xfa2219c4250866 0x11e45cd82f30496 0x1a5c4ff86d102be) (w 0xc344e287051582 0xbea2b9c2330182 0x42c16542fb8b4e 0xcf62d3833c8597))) (q (q (w 0x18e22b3c5a10acd 0x169c44046398b3e 0x1d9e27289288da3 0x1a62334c5a70cd1) (w 0x12dc224469989c6 0x12de2d189328893 0x29da3b5c4c5141d 0x1394450476d89c6)) (q (w 0x3a62bf80e88edf 0x255a3b8c2a70f15 0x12b45a4477389c6 0x5762d2815c8eeb) (w 0xe520dac5f10369 0x13ec2a64395898a 0x89611280848a9b 0x2120a1c1430109)))) (q (q (q (w 0x1364042422b8456 0x135626a808489b3 0x21226bc4d70109 0x8b4042427584ea) (w 0x87610e8084845b 0x2120c8c1910109 0x1ac04241938326 0x1a6034808480d7)) (q (w 0x2120a4c1490109 0x5cc042417182e2 0x5d60ba808482e7 0x2120a3c1470109) (w 0x654042414d829a 0x63e0c78084832b 0x21213cc2790109 0x65c04241998332))) (q (q (w 0x67e0cf8084832f 0x5da042c19b0109 0x5ec0ab417782f6 0x66e0bd828082af) (w 0x9fa140c17b09b9 0x2d4488417b82f6 0xdde272837684ff 0x13762d1814b0901)) (q (w 0x1b6c25c8c930dc9 0xb409e47798602 0x864588864b013e 0x10941af828b0cda) (w 0x11a45358757170a 0x7cc0bb4219898a 0x1e0626c84dc8ef7 0x21c0518b01065d)))))) (q (q (q (q (q (w 0x2a2458888bd026e 0x1cac212830d109a 0x2e141258b10810f 0xcbe1868425109a) (w 0x1b6c29883010941 0x9243054301860a 0x92604f830d049a 0x169436d84d70601)) (q (w 0xe5c2c6837a8603 0x163622a830588b2 0x3243708779000d 0x12b418086e48c17) (w 0x1c30586c50b06 0x12b636380c90dc2 0x141a2c1c1110df5 0xe742ab8c7f041a))) (q (q (w 0x192462481630666 0x185430886cd0d2a 0x1d2418783091336 0x202c1b280b500be) (w 0x8363ed8811099a 0x26c06e801b04a1 0xd9633882868667 0x1284254817709ad)) (q (w 0x182e59285310b22 0x16542c080b1029d 0xba429f838c8163 0x1b9c5558610829f) (w 0x16dc163883e8c93 0x89410e81ba858f 0x1904001813e8b6f 0xa94309860f018a)))) (q (q (q (w 0x93c128843d053e 0x9b4407826f02d2 0x109428e40c58466 0x94615387c082d3) (w 0x9c444e803d0d61 0x10f629288de807b 0x30ac1278021027d 0x190c32c82a3046a)) (q (w 0x147615288a8846b 0x145444c8147135d 0x2cc41545158b3e 0x24607880908c27) (w 0x27e2321c2d10355 0x276c2918579149a 0x96234ac16303da 0x682057c0af0292))) (q (q (w 0x13440c546c5844a 0x9401181e88d8f 0xaf615182bc8dc3 0x1a40ca82410959) (w 0xc7c1a8406580ca 0x56423b84610952 0x4dc51780230032 0x296c0af8c2c8047)) (q (w 0xaa442e41958412 0x269c3f643518542 0x172a372c15902c6 0x272c27347498ae2) (w 0x1ec448387ec8ef3 0x56448447878fe6 0x1fc64eb87828f17 0x1cea024c5a70091))))) (q (q (q (q (w 0x1d743c1480b820a 0xe144f0481d8fea 0x143c2fe85d90e6a 0x1e721c2c5a10b6a) (w 0x2c9416887ed17c2 0x20742da8783138e 0x141412645d98fea 0xa743e088ab0d9a)) (q (w 0x1ba41ba88710f9e 0x8cc1d380c1112a 0xacc2a2873b0f3a 0x29043f684630f62) (w 0xe9e3f587f50f06 0x6d439d8539059d 0xe9c2848aa309b2 0x1fd43c185d90b4e))) (q (q (w 0x1b2c29c8474836b 0xacc2d383850e6a 0x6a439943a78092 0x2a8c02482b3163e) (w 0x271c168882a8353 0x2a7c58345058166 0x2076231824d06e2 0x205a40fc5310bcd)) (q (w 0x50c0d04825805a 0x1060b880410376 0x5c626b817305dd 0x166c0a1827504b5) (w 0x6741d482e1005a 0xb0c2d085a71326 0xbbe0b188e48587 0x3c00880130029)))) (q (q (q (w 0x1b0a00ac435085e 0xea63cf8713119e 0x1c7c1f489c30885 0x123c41b8577093a) (w 0xfbc0598401063e 0xfbe1d482331056 0x11ec3b481270061 0x2b9c14b85910b6e)) (q (w 0x13642cf850910c2 0x49e08987b28063 0x2bb214bc1130f59 0xf1400a81f90b0a) (w 0x184c200442f8b4e 0x100622786910f2a 0x2c6a21ac3c90d95 0x100c368820f04aa))) (q (q (w 0x1434112856e8887 0x16c07e448f89b2 0xf340f2870907ba 0x3f61e383ab0792) (w 0x1b4410782550869 0xf1c1b041e58806 0x13640a5847e84ab 0x169c53a8b6686c3)) (q (w 0x6262bf8188886b 0xa6c41b84db0ee9 0x24e408c87468537 0x1f6c3fd847f8fb6) (w 0x294445b81ee893b 0x4ec3ff41ef8a62 0x201c3ed87290f52 0x142655a87fc89b7)))))))) (q (q (q (q (q (q (q (w 0x14fc0dd814711e9 0x17ac2c085bd080a 0x15fe23385e90ba6 0x1e643d082490f3d) (w 0x148c0598b508b6f 0x16c41778273063e 0x1040cc45bd82c6 0x4400784ac8083)) (q (w 0x10c4da400f8026 0x209c2d2860b0952 0x4659285910a62 0x3c1e485130ad5) (w 0x1cca008c011066a 0x4e20d85e1059e 0x167c28b814708f9 0x1e9c3a887128087))) (q (q (w 0x104c16245178f3a 0x1f34578898b013e 0x191c42c44138fce 0x22cc19384450ba7) (w 0x19c379832d15e2 0x2a6c47485bf0826 0x29c28b44459656 0x19142bc86a08c17)) (q (w 0x18d432e8af7045e 0x116c3ef422f90d6 0x184e0038425051e 0x1a463cc80070f35) (w 0x1f32222cb8b0889 0x2c5c26f46a18c26 0xc9c57889cb077a 0x1a8400387190fa6)))) (q (q (q (w 0x23a4222864d1366 0x1f02222cb8b14ba 0x118c1f184cf053e 0x2b04292843d10aa) (w 0x1164205867f1486 0x2b4c38283bd15e2 0x23a42b684df8466 0x40439f464d9716)) (q (w 0x19fe2df864d8c9a 0x1f6417c82171515 0x10b41ab844c8d43 0x1a8460286b30d7e) (w 0xfb457884590816 0x2b4c3ec83bd0b7e 0x23a4119867f0fa6 0x10b63058c731716))) (q (q (w 0x9445ba80210c7d 0x193456d84f1051e 0x203a226cb8b11d2 0x1094218464d85a2) (w 0x186a33fc28f0863 0x2b4c010878d0202 0x1f6456d82a704a2 0x8cc22687db0fa6)) (q (w 0x10b46398b8b11d2 0x163c1aa442d8c16 0xfac1f4801b07aa 0x113605086e103d2) (w 0x1f9a216c42d048d 0x1c30987e109be 0x184e5c588e914ba 0xf04004855f05f1))))) (q (q (q (q (w 0xef41ed821715ca 0x1f643e6832d15a6 0x35c47486130fa6 0x173c5c58a5d0466) (w 0x27f21edc60b085a 0x13cc2678b5305a6 0xe8442a830d0aa2 0x102c20d883d1582)) (q (w 0x1c14578860108b2 0x2632216c3bd000e 0x23a4216455f92c2 0x35c40b85a11716) (w 0x42438346138ada 0x184c2128009140a 0x186e0a185d68c27 0x257c2da89c91515))) (q (q (w 0x1a863ec8b8b0fb6 0xef422c81011469 0xf6c30987d90d42 0x1bfa1edcc730c16) (w 0x91a309c5230642 0x102c16243db87b6 0x137c57884590e42 0x230a162c705077a)) (q (w 0x2b4c1ad865d016a 0x1e1448288bb1046 0x1c9c40281b306b7 0x2e2c4748233058a) (w 0xb1459d867e858b 0xb161f68b8b11d2 0x1bec05a885f1109 0x2b4c39b81030aba)))) (q (q (q (w 0x1f4c3ec89051176 0x23a411982c50e32 0xd9432042c59716 0x109422683658c66) (w 0x206c39688f90276 0x1eb43da87bb0e2a 0xf6c22288e9058a 0xb163058b8b0466)) (q (w 0x1e1409d844d0699 0x4ac569881b1676 0x1fb43d887f30e3a 0x8cc16287ef0f9e) (w 0xb161ed860b1716 0x10b438481030e8d 0xe4c5a080fb042e 0x1c4748407107a))) (q (q (w 0x1164578840b0e0a 0x2e2c30583db077a 0xd362d0842c81f7 0x23a416280fb1366) (w 0x98207dcb8b0c16 0x2ac25682310292 0x3ac05980d504de 0x28941f188fc81ab)) (q (w 0x1d14081893d0e0e 0x2e2c1ed80fb0e4e 0x245c35580d481f7 0x169c2f285430a82) (w 0x9ac186831081ab 0x27cc3828b19072e 0x1c9c4db890514f6 0x23a407d8425140a)))))) (q (q (q (q (q (w 0x3ee5c5860b07b6 0x133c31a839b106d 0x148c2a88bcf0702 0xb4416982d50bde) (w 0x191c41e43818816 0x334279831f087a 0x285c14e80b30bc2 0x169c1c082f30382)) (q (w 0x102c20d83bd07da 0x174a0e0c5b515e2 0x7043e68327065a 0x2bc420587db12be) (w 0x171c34586828383 0x2d041cd843d0a9a 0x109c30188d7107a 0x2bc420581c10b7e))) (q (q (w 0x1c643e987d91166 0x182c5c588e901f6 0x3ee16283db080e 0x215421e830d0a0d) (w 0x20f43698ac10742 0x26dc22c89f30816 0x1c3da8a270e0a 0x2e2c3db87bb077a)) (q (w 0x182c07d87ad0e2a 0x40c30940fb87b6 0x169c3f98b8b0bde 0x40c37f41c18b6a) (w 0x1fcc0e082d10f96 0x2d1457183f88383 0x169c2f485eb0b26 0x2c45a280c88703)))) (q (q (q (w 0xe04168852b01aa 0x3ac0e0860301d2 0x1c3ee87b10e76 0xb1407d87cf1716) (w 0x32630583db080e 0x52c116806b0341 0x1ae3cf86f509b2 0x233c06ac9c51039)) (q (w 0x1cc40b78b1f0f3e 0x3ee2df85450f42 0x7060f882b30e0a 0x1ea422d828f0f3d) (w 0x10942c6422d86da 0x7043d482c5854e 0xe6e3ae81f08383 0x2322035c27900d5))) (q (q (w 0x9e4004806b061a 0x7041cd861f084a 0x1d94398406b8192 0x1ae45a806a8383) (w 0x15cc0ee80c50fed 0xb44036889d05ee 0x2420d8993163e 0x17c42df80070a8a)) (q (w 0x1cf408a8700818b 0x16fc2a2806d0ae6 0x17c426c884e8737 0x35c062839a87b7) (w 0x1f7a062c5a707b6 0x1c2a280c50ae6 0x3161ed806d0b7e 0x1c141cdc30d01a9))))) (q (q (q (q (w 0x3143ae87e10fbe 0x1c2a285bf07b6 0xbe40df86b4818b 0x102e00388930f82) (w 0xc3c1f1813f1529 0x7860f08ac11486 0x784061c0090185 0xa9414f865d0c8a)) (q (w 0x201c2b98ad30816 0x151411982c5101a 0x52c2eb41e181ae 0xbdc0fa873f0fee) (w 0xc4433181db05aa 0x15241cb8a3104f2 0x2c6422c84551376 0x9e430f842515de))) (q (q (w 0x3242a280c503c2 0x2dc40640c580d6 0x96418388c483c3 0xf8e26c814b096e) (w 0x102e279830706c1 0x1ee43b482d112b1 0x12ac44987c1025a 0x2a8c14e85f100ce)) (q (w 0x1d7430e44458652 0x35c033844504f2 0x102c1f544458652 0x9e41f1809311ce) (w 0x111443d84250912 0x1ac06284ab0652 0xacc07d406b8192 0xacc19e800f06ea)))) (q (q (q (w 0xe9440d40c583e2 0x1b42b9871f0e7a 0x17c42df854507b6 0x3ee159833d001e) (w 0x1f8409d83db0fbd 0x32406280fb0e36 0x3160358007080e 0xcf407dc385001d)) (q (w 0xe962f885a70566 0xf6c382839b112d 0x16fc06283a50fc2 0x1c20380c90a8a) (w 0x24e41ad40c580d6 0x8cc1628729100e 0x1ac0f0822d06b7 0x102c3cf422d818a))) (q (q (w 0x20f45448a6b0ac6 0xe5c57780070f46 0x1ea4212845908aa 0xc1c23084dc8737) (w 0x2eda1f1cac11486 0xf8c3b084590206 0x20343a389b709b2 0x1ffc2f680d487c7)) (q (w 0x1ca4403870507c6 0x102c38f40d58a8a 0x20f45448a6b0ac6 0xf8e2128549000e) (w 0xf8c4db8123071d 0x2bbc2a480070a8a 0x116422a83971632 0x156c4fc4123884a))))))) (q (q (q (q (q (q (w 0x27dc2c886690a56 0xd8626c84dd06c2 0x3521c7c0211615 0x314116839b0246) (w 0x24d2062c06b0192 0x17c4159800f10ca 0x35619e83290b6a 0xad406a84b90fc1)) (q (w 0xca4255848910f6 0x165c017826081ab 0x14bc05983fd0b36 0xc14188829d0cc6) (w 0x2bbc58c8459072e 0x15244dd85a308aa 0xe9443d88b5084a 0x131425585450b4e))) (q (q (w 0xca420380d50296 0x8b625c8a9a8247 0x9b411883490865 0x198c16a82f703ba) (w 0x2c6422c83970622 0x15244dd845515de 0x8b443d88b5084a 0x3540a585a30246)) (q (w 0x101c0628329098a 0x1ae064854500d6 0x8cc42c840d1871 0xa7c4528a52818b) (w 0x20dc17982f7067e 0x2b544c9852305a2 0x290c18580c508b2 0x15141ed87d108c6)))) (q (q (q (w 0x17c42df85a70faa 0x1e6425c823315a6 0x1ac3e980c90eba 0x88c3338634818b) (w 0xecc1b582d30c7e 0x2b4c1538b7509e2 0x94456d80210466 0x1f4c3ea87990972)) (q (w 0x68403484ac81ab 0x175c15c821d0082 0x168c12084d9015a 0x57a020c14b04f2) (w 0x1e4417c82f30386 0x30a034c35f0d2e 0x170c5218069083e 0x1cdc02087d108c6))) (q (q (w 0x1e6425c87d50766 0x3143ed80d500d3 0x30e03587d30192 0xc2c2a583d91625) (w 0xf6c26185b308c6 0x31625c83270a8a 0x1db44f740d58f9a 0x130c2938b150a96)) (q (w 0x12e419384f10766 0x3543ed80690faa 0x3242a280c30f9a 0x1b52034c06b0fa6) (w 0x2cfc02d80b314ae 0x1cdc061cacf00b7 0x12e40348719080e 0xc5a06ac06b0fa6))))) (q (q (q (q (w 0x1a243df837b08a2 0xd7c34d83770f22 0x149c1d98b150a96 0x272c06284c30fb6) (w 0x1c6406a87cd064e 0x1f543e984b900d2 0x1a6064854500d6 0x2b143ae85050f29)) (q (w 0xdd41da86cb063e 0x22b43d989c5103a 0x16fc2f882b30352 0x12e452e80c90a8a) (w 0x1ae03487ad0f6a 0xefc37b81150e65 0x1ac3de842508b2 0x132035c0690f5a))) (q (q (w 0x101c38a80c580b6 0x1ed425c8a5d00d6 0x17c40da406980d2 0x243433b406b8fea) (w 0xbcc169815f0c7e 0x35656d82a709e2 0x19ec3ce82510132 0x1ec43f7806b054e)) (q (w 0xc2434c41238972 0x106020873a836b 0x198c00182391755 0x18dc0af81db1466) (w 0xd7c34b85d70c96 0x1cec54f8501025a 0x2a24231824d1732 0x1043f5830d0e56)))) (q (q (q (w 0x9e43ae861f0f3a 0x1ec43f780d70246 0x1fb425c80070fba 0x1fac26c896e8007) (w 0x12e43d8806b0492 0x1184285847c8083 0x1ae1c98a9f0dd2 0x5c0db823100e9)) (q (w 0x26ec58c843b07d6 0xd7c1ba84290636 0xc1c5358905136e 0x168c1b0830700d6) (w 0x1fbc3ce84d90296 0x12e400387dd0e3a 0x2ffc24b406b8f9e 0x14041af80550c96))) (q (q (w 0x118c1268b99153e 0x1fac186872b1512 0x1041d287f500d6 0xc203871d067a) (w 0x1ec425c80070fba 0x1a43f787cf0fda 0x10608680038192 0x1cfa02ac51b1365)) (q (w 0x1cfa034c80701f2 0xe4030406b8232 0x19bc2a78355069e 0x8d41178619166a) (w 0x22e42788207042e 0xa9c2208c410cf6 0x2d5c1d440c98606 0x1ea42f987310872)))))) (w 0xf444da40f98b4e 0xa091c0b307d2 0x70e5c5804101f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126458871152680),(2,2150187977402165231815292388286483),(3,6980034645),(4,6510313489),(5,6788964831207721967668),(7,14631420108),(8,42540184515161070453434489000730935469),(9,626473226745202396469490589760),(10,1139534415615680718),(14,468412297619251205),(15,16107708528),(17,609138438937538357629412352005),(19,1153060607592603709),(21,1613965),(22,8412152194057900466201),(23,9003056068993060470933),(24,77380587593330983593279528),(27,2069053393272030506674848195092484),(30,17613711156180824377274756677981323268),(31,170159462495604214973422593926520432345132),(32,126456723349544),(33,9335097462319832473640),(34,1108004270019068039),(35,132506655170695),(36,1139543211305869501),(38,524304),(39,594281042625068493289894182937),(42,15101247612),(43,72846562326921515114274992),(44,22541666254865),(45,7969961770943525363729),(49,58830784634918),(50,73753072007977181578166312),(51,16979255381),(52,126458937704550),(53,126458937942118),(54,125351507066965),(55,71333560125763489279221905),(58,17614360193288141120020833650325110788),(59,8892186424225972928657),(60,9076838540038198648975),(61,224308627218493),(62,51427642349298535967827911985682864277730170881397612025873858581),(63,684615317376630808),(65,10404378035472652779547),(66,8560081975006121230376),(67,2535563675180585292790829485989912),(69,633900867054724197704521064513),(71,1130538760830238870),(72,7748474770410060284051),(83,1253430),(84,9002857885865545457716),(85,1080950232232017972),(86,86321931657268),(87,6936804518167793008680),(88,1130498624762978356),(91,105561505751093),(93,1581110),(96,454899300049502253),(97,65289927066263993153388569),(98,7969961770943525683225),(100,20771479608899247353102610883611525144),(102,118761685827734),(104,8855477605656192819332),(105,127008090284164),(106,2535563674877025483145087763496964),(113,9445746396615688003737),(114,54431530385428),(115,17282053276055325211179728296827092996),(116,1153056210218057943),(117,118208037281844),(118,95669055627316),(121,609131484625743565970310037524),(122,15100207189),(124,557138003049594111964553330741),(125,77380587615855578330021940),(126,5111776359465631988933361939578905),(145,7932991711155134324756),(146,9076870059187202670742),(147,125359425880128),(148,140753998692475),(149,8264825944947502260245),(152,463926289976598566),(157,31435871794169838010015769),(158,10773132750418941878276),(159,10773348923201055662084),(160,10773348927599370608644),(161,95118829191208),(162,8449626711987856973876),(163,125905692565544),(164,90718635196456),(165,125905154768936),(166,125905155432488),(167,1080990919195885743),(168,125905692565556),(169,73752924452052735649423412),(170,153825576576400220684860550885884217958440),(171,1026915284114505769),(173,3837170492802037260324),(174,75566387090065758589608086),(175,14905446628856175190060),(180,4612172460519162650677),(181,17181425775),(182,30830818381368988665061396),(183,1139532215585316918),(184,9076883578784056729640),(185,127005338427432),(186,127004801294376),(187,95668719894569),(188,132506252058729),(189,101715026550825),(196,17181876462),(199,128104313167912),(200,101716705206312),(201,128104984256552),(202,122105418783585388707782694),(203,6789194543930004275240),(204,8560118009300832780328),(205,105565532651561),(206,139103590604993),(207,8560118009300832550952),(208,8560118009300698333224),(209,1139534415615606868),(210,391858251249393671),(211,139104396042430),(212,1139543212245573696),(213,9298285040065083605182),(214,30238247649287),(215,1436706559140151340),(217,8855121764102300934165),(218,277331515718241338869695234092),(219,2150190459326983590120629505040405),(220,684593876228808725),(221,12483674284),(224,10268098576),(225,4868347822281319089177503176499240),(233,626470203729609483816207024134),(240,138551350878261),(242,596756620472206876976629358656),(243,61026586763311),(244,30240126828564),(246,4058752127206894788649),(247,77380513806356338425209040),(248,16980295734),(250,468430989786751023),(251,138554572243049),(252,1153060609338540252),(253,1139545961830031567),(257,57180980633668),(261,15100739608),(262,343044505211411259367378704830186410663942),(263,1085491220020134096),(266,1108011409998159889),(268,2535563674273743304587673772523545),(269,563000534983155748),(270,132503030849576),(271,132506654875825),(272,1085464827512627252),(274,132503030833192),(276,465521069196382937781298036788),(277,132504104607784),(283,1581152),(286,46732801155089),(287,12550823988),(288,9002839860471919697972),(289,1085494519158989007),(290,1013393484746760213),(291,15033639008),(292,4612149944720048955417),(294,59380540940373),(296,562985691240636436),(298,77380550699840636546834585),(299,53332153114644),(300,846777896022474804),(301,9002857885867223318580),(302,1022420481855356980),(303,9002839868169239298100),(304,9002857882567748780084),(305,828757449729155124),(306,3837138962656239214599),(307,139101979811892),(308,15033171992),(309,262471096758649569837196713990),(314,106115287646248),(315,1080947479962943512),(316,101715093651496),(317,141302344679536),(318,105565532651573),(319,30240126738451),(320,131957033582633),(323,307041168638452087100130238486),(324,564546601006402882789261631508),(325,4612154448319676391460),(326,16779108527),(327,4612140935321771057205),(328,1843254),(330,4612194960922965811241),(331,15100182592),(333,2271892350333187382266361484361772),(343,10810355035427576651854),(344,26391030841351),(345,139104395911375),(346,8322211925),(347,60480052568102),(349,139100906020916),(350,68723436593172),(351,106115557072948),(352,7121294479098827431961),(353,42540427849602116177448944234031120409),(354,563003285440045109),(355,9445872510600132173981),(356,103915459944500),(357,106111194005528),(358,139100905775156),(359,139100905914525),(364,174826644299830),(365,563003834994483255),(366,414377897445457925),(367,9335137994716412035158),(368,12953575596),(375,4058752127206357917737),(378,2028401911310838193864330094723078),(381,118211594469529),(383,15302434981),(384,1040411787265081384),(385,68727060734029),(392,8275532637153536987399143838810156),(393,702645110458195989),(394,55531041890309),(396,1031444175261311109),(397,13691822212),(398,15302434948),(400,508967238012248081),(404,15436906601),(406,4169432591650964299855),(407,4612154448320481894453),(408,1139545961024725044),(409,238718269719232517),(411,18777455063629804338421861942492241973),(413,1085494519158980814),(414,126458535805143),(418,16106987574),(419,88557727289282728248647726),(422,42039350665295306537790860769905532980),(424,2535563663392082622846923790499844),(429,5111736718481384513756593446641717),(430,9335137986467725099094),(431,1837526928123871308),(432,8892362086053325471784),(433,901258132033129809411611992108),(434,11327819764937090853160918906304412989316281868292),(435,15091224628079414812697),(436,67625804152854),(437,68725987041340),(438,138544975421494),(439,563009333827960917),(440,468430992873914404),(441,224307217989731),(443,2271904729733100517136002940346386),(444,2292179711696996158189207577559084),(448,1153047962941317310),(449,77380144830940816575168676),(450,9445872511701120294964),(451,9003056068993060839629),(454,8855509139100525920446),(455,2150158270771006055183735801028629),(458,454910296910757896),(460,508966138500735024),(463,3910998008641085620268),(465,17181843631),(467,77380587593323284594688052),(472,1139543211977056444),(476,15101067328),(477,8707750515283405938852),(480,508966138500620305),(481,4169459613798484017169),(482,1153060608331669711),(487,68727664648261),(496,77380586976267456502734889),(499,2150183033803364289932301049331737),(503,12857055423659161560668854675334332131767676327836233186582568),(504,2150183033198643116695807202729988),(505,53332421566486),(506,14905446628855638261804),(509,139104395952180),(511,17614360175956980570034520299795570692),(512,334877730575870751972873318503781123923993),(514,131956026753228),(516,69823804979442337566736519),(519,1182081069936467819481219523786470411685232680),(521,4868308180693826599198575192088601),(522,9445872477611091984436),(533,15100747792),(534,42041784581684541296522934179538149431),(535,9445872503453709426841),(536,170158797759894528594833046298762164895768),(537,604168542421333484611220045876),(538,1035946675981140174),(542,508966138500931663),(543,119989798720873472211722246),(545,623994626066979144740195475580),(547,132506252337342),(548,508963388110790697),(550,307043285808356586169775333381),(562,3911142141423495249991),(565,72846562344937014544752692),(566,73753330082223286825328665),(567,454917993894682649),(570,140753462059223),(575,1135030809477423125),(577,9445872510601608749213),(578,47832447000596),(580,70126146709437536547643445),(581,140753663287468),(582,9445872489157440684189),(583,9445818459157528158248),(585,1085494519158644788),(586,468430990793383983),(590,9298172391242271727657),(591,1139543212245098548),(595,55531042029576),(599,574473396315823725247260434456),(600,3911173669917072728105),(601,62129319895125),(602,508963388580823108),(606,463901000940683289),(607,563012082606972988),(608,17614380475700162807815945291407966212),(612,2515281265577007427344381845602350),(615,37480722248663321169739820),(618,128108608659496),(619,132506789404712),(620,132506789388328),(621,76170813164899830646767669),(622,8560320698773867495464),(624,2150158270771006113740977324015660),(627,218254735982601),(628,9334881253798960111668),(629,468410098126192657),(630,144296340689202849048251310675125600452629),(631,19647332235249081842475045),(632,68723839246381),(635,153825742729892266158813727105496324841476),(639,139103322161204),(641,13429734148748914294828),(644,72543961396625253104689177),(650,5132024103121443125869674379845672),(651,131956428963894),(652,563000534513369133),(653,16980386006),(654,508942496181952557),(655,1135039063399170220),(656,9298244508218461790415),(661,1564844),(662,1648379043718479918),(665,53332153114692),(666,9445872503453977903261),(669,4612194980716322783285),(675,26297272838392929149165572),(676,8389484636),(682,14352044306644888641580),(687,75566940379744647106011184),(688,21194327484267331324299439966730874107716041908228),(689,68726725238869),(690,16845750444),(691,9334881261495541506100),(694,16107380848),(697,20605305827016529143586288950437142581),(702,47832447131673),(703,5192905997578265542211120242606120),(705,15100182544),(707,485326600881513494463178973208),(708,25389729855899471699968021),(709,15973769406),(711,4575301495318219800657),(716,62128246136873),(720,16980549684),(721,16443547700),(724,17613589451819682152942147548316057604),(726,468427693735141444),(728,9445201396730083860521),(731,8486529163344535265305),(732,88255274563533723457126437),(734,77379185023718952544952361),(738,563017579627978772),(743,1253472),(747,6789185535630768283700),(748,9445818456403111313449),(750,238718270792998917),(751,1153060608667254972),(753,382838957635182617),(755,140754468847831),(757,17181819070),(758,1135032458745126981),(766,1153060609204003004),(767,3837206524347902402585),(768,62126769496111),(770,213856219611140),(771,391858252256043033),(772,216055242866692),(773,16107962422),(774,139100905013300),(775,1751958533056086060),(776,222652312633348),(778,224851335888900),(779,4612194982366664106004),(781,55617007948419650426404904),(783,16912687228),(785,2535563670948754556267826742935596),(786,9445201396731224711209),(787,633896635039470614642577350709),(788,37783101295547712356753461),(789,1139542661952815261),(790,1139543211977146573),(792,3252503),(793,722987209224346665920328048644),(794,32039854985043497118449708),(796,1139543212379906269),(797,454896551404675113),(798,3318043),(799,2150183025642303247206571399487492),(801,9298285040065083605055),(802,3252517),(804,14942277077601376845828),(805,3350821),(806,7047043592457938182165),(807,206910456624128807578148903796002357870616),(808,15100018742),(809,138553565610048),(810,15100747840),(811,16912310364),(812,1769972931565568044),(813,1260136400722486254623276602762246959621382148),(814,1783483730447679532),(815,1139540463198068893),(816,1819512527466643500),(817,1842030525603495980),(818,688192),(820,140753663353004),(821,1751958535203831884),(822,468429891147636781),(823,4612068862333228113973),(824,1751930493294796804),(825,139103724904655),(828,4990044759106894406200985020563504),(829,46733271146501),(830,3187007),(831,20771337609743660253911668329732702232),(832,309517049787042102961060036652),(833,14905478176593689411639),(834,3910998008641286930471),(835,563012082606809105),(838,309517956776590751757066608661),(839,14362083382),(840,14362148918),(841,4612172464368527114300),(842,75565796294297009319764009),(843,1824016129241759820),(844,33853944789819433645621292),(846,120411020517526),(847,252569994295902161458660843524),(849,139102583390224),(850,4058752127205888040982),(851,7181320245),(852,262473513614020486333089488900),(853,103915527053364),(854,2400521),(855,307041169819174328701557522452),(856,262462935697606831460076011524),(859,8892375605649576943809),(860,463901001746030614),(861,3318111),(862,2089338278755650026857008581517329),(864,32038821863774984626946052),(865,5192923322689463487431827654090777),(866,72846340749789059206938664),(867,26391030841352),(871,74356870474682381017473062),(872,1035951624051941529),(876,4612122915425703338009),(877,131951194325124),(878,9335160519311887179830),(879,1787959292192825367),(880,37936842579973),(881,468427692124217361),(882,72846230249426263531135015),(883,1824004580007124998),(885,1013396238021885968),(887,8892375605640985763865),(888,72846488364282292471103628),(892,382835108136296470),(898,6510256205),(902,140753663484076),(903,123709420601360),(904,309517050082054886406555377686),(907,262473513724754995070386872324),(914,468430991934283783),(917,68726255427661),(918,34156065577778245469118489),(919,32040260898990309553414164),(922,139100905914420),(929,1080982121021931632),(932,68726725304380),(933,37480722248671019093557292),(934,8855085735302328950804),(935,563012082741321813),(936,62128916971545),(937,139104396042292),(938,495452590638030889),(939,563007134804648013),(940,139102649843766),(941,4169428067157797052452),(942,139104395911220),(943,454893802491289620),(944,15053020599040051159118),(945,15101247644),(947,4095636594410358423596),(949,59380406648917),(951,274853519207739438184538759212),(952,563009331411722260),(953,309519165997400627436425879556),(955,1080989269927731296),(956,1787985682753593353),(957,105014568730665),(958,414377898519330841),(959,126458938441830),(960,8892362092100639424552),(961,139103255052384),(962,382841706414252057),(963,1008867896028037184),(964,3911137635074820374599),(965,91812912341014),(967,4612194960923569856553),(969,16980295836),(971,1134992872366907445),(978,2398355985748178935849),(981,262461424171356899302904479748),(992,32989040254996),(993,463926292661051433),(994,140753998561452),(995,391851654179504153),(996,1139472285087219764),(997,62126769553425),(1003,563017030140862524),(1010,8412580072307189784617),(1012,4169324478868675223593),(1016,139103254880352),(1025,50583239294981),(1029,15033966688),(1031,3173222820734921252885),(1033,77375089842022193840971801),(1034,131956831232054),(1035,16912449560),(1036,563009333223923780),(1037,382838957366747161),(1039,1153060609002889431),(1040,3837386676579804168214),(1041,46732801155094),(1042,76170738909518935441702953),(1043,17181819091),(1045,34088551882774),(1046,9335065932723052347456),(1047,47832447000584),(1048,118761685926038),(1049,131954281095232),(1050,1139511871331786804),(1052,12952453144),(1053,118478862856832460708495401),(1054,3911137635074820390988),(1056,8818012098223959105577),(1057,139102986444852),(1059,132505581133996),(1060,123155570753600),(1061,139103724904623),(1062,468429892758446116),(1064,833201118925619224),(1065,4058770141607484596265),(1067,1139544861244620988),(1069,9003096605238333579428),(1070,262460819782225059435908317188),(1073,508942496182009897),(1075,15301681206),(1076,508960088904769543),(1077,34156250045217882449068076),(1081,140753998930110),(1082,72543961576791229438853144),(1083,3910993502292410728487),(1084,562979093835259945),(1085,138553901154409),(1086,1139534415481462938),(1087,564538440425052069116923682841),(1090,62126769537041),(1092,9002857885867223064628),(1093,83572547723273),(1096,9445840983751459577908),(1098,139102919516317),(1099,139103523487844),(1100,9335097462319832735908),(1101,1139536614907150493),(1102,34088551882790),(1105,131948576514089),(1107,463901001410486280),(1109,1787975784867209222),(1110,1026926273861558336),(1111,1080989263283986486),(1112,463926290647785513),(1113,7584096348),(1114,15435898934),(1117,30240126738437),(1118,55531511914578),(1120,2535563662182935433296210846433284),(1121,218254266122244),(1123,454902049835130905),(1125,563000535318700052),(1127,125350030385206),(1131,9445201396731224711193),(1132,309519165997522238921022537734),(1133,508960088904769561),(1134,382836208453320729),(1136,4612100396326712680473),(1139,563009333559468052),(1140,131948576833633),(1141,139102583783488),(1142,3837386676580274069545),(1143,68725651431484),(1144,563000536661000252),(1145,508962288934977606),(1147,4169419059958408093734),(1148,382835108740366361),(1149,9076897086833086128180),(1150,1677885457),(1151,106115556941876),(1153,135255903920318),(1154,3691192327),(1155,16175128769),(1156,30240126844950),(1157,8892375604550803234868),(1159,563000534983155732),(1161,16510730427),(1162,125357211328576),(1164,563017031214342189),(1165,35738154770449),(1166,15301681236),(1167,9445818464106941358256),(1168,508933148923707417),(1169,468400752277372953),(1170,73752924452052736723288116),(1171,4058752127208035762198),(1173,8523413684433733386406),(1175,468429892288282644),(1178,15436316777),(1179,68726725247027),(1180,9297843628468399939605),(1181,9076870067985173766183),(1185,131956697014356),(1186,123708011380760),(1187,609136625549358370994986082329),(1188,279806489250075393029581496345),(1189,12952215572),(1193,1130504672546816052),(1194,139104194666711),(1197,62129655119889),(1201,1080969473349263401),(1202,564558690965669889920849322048),(1203,139104731644129),(1205,2535563661880814667870792604524569),(1207,70126146709430938135601177),(1208,72542633411228370127364134),(1209,1153056760711856300),(1210,1130533264211607716),(1211,16107405417),(1212,103907540246564),(1213,138553766936681),(1215,4021845122214286106644),(1217,126454038601752),(1219,508963939007627272),(1220,3910998008641286946860),(1221,62128917225549),(1222,508967238012510256),(1225,140754468913342),(1226,468430990323638319),(1227,37480611392548597437677612),(1228,262474421489161484301217505289),(1229,1787959290313760772),(1230,4058752127208773836841),(1231,62126769537065),(1232,14362878038),(1233,8523260514761362112552),(1234,3173083187703512612868),(1235,132506655170726),(1236,31434395847458016481976328),(1237,14362001472),(1238,62129588469808),(1241,16913186940),(1243,224855832584217),(1245,68725651284027),(1246,139104395567156),(1248,47832917008403),(1249,34088551653395),(1250,53332421550148),(1251,140754468659390),(1252,626473226744648405331644784657),(1253,56630687506451),(1254,17181818943),(1256,626473226744986180251969921072),(1257,2751668246),(1259,16980304065),(1260,70126147029208501911461908),(1262,508967237542346793),(1265,1108004270019067927),(1266,33539064520742),(1267,391858251249369095),(1268,139104731275454),(1269,1067415241476603984),(1270,13429734148748914237484),(1272,1134975279375351828),(1273,68725986992208),(1276,137454927143102),(1277,68725651152941),(1280,16913014908),(1281,106115556671540),(1282,68727060832341),(1283,1139542110049198132),(1285,34156213156219589218418733),(1286,968358592548855860),(1289,1044962122311327951),(1290,277330607695589446404865884176),(1292,132506655138011),(1293,139104731668718),(1294,16980517095),(1295,139104396042455),(1296,468430992672219143),(1300,139103322169534),(1301,6788964824610048221236),(1302,139104395911358),(1303,468396903785209861),(1304,6788964824610383765556),(1307,391843405828898823),(1308,46731995848709),(1309,3837197513300155637798),(1310,8855504620655411175476),(1313,468430992672825423),(1314,2751668244),(1315,30239321432071),(1316,72845898136035275568423069),(1319,20771337597365468786936038550950912046),(1322,2535563669437339004804614599327788),(1323,118761685434439),(1326,117660629925952),(1327,141295566585920),(1329,132506654875838),(1330,9445868005349290639462),(1331,54432000286740),(1332,118761684787223),(1333,68725584339012),(1334,15302402148),(1337,123709420994624),(1341,68725987065941),(1343,123709756727453),(1344,563012082338611285),(1345,3910993502292410744876),(1346,9076807008793224478870),(1348,68726255476821),(1350,67793163363561775000818826172433006636),(1352,463926292258414633),(1356,973052911028459847600014983206),(1359,468430992672677956),(1360,3911124121526621863942),(1361,139104396026044),(1365,50583239294995),(1366,218256749305876),(1367,137997098778716),(1368,68723839180841),(1372,47834460635158),(1376,57181114851396),(1377,123709488152729),(1378,120410953269398),(1380,47832447107091),(1383,10536779792),(1384,688144),(1385,463906499438460975),(1386,139104396099799),(1389,562985691240636452),(1390,609123927916993239555825434662),(1392,563017030878896181),(1394,6510329873),(1398,1108009217821393049),(1399,68725986992205),(1400,7584096350),(1403,62129319985231),(1404,563017029335531597),(1405,38487470710809),(1414,508963937061117969),(1415,5839167529),(1420,68725651284013),(1423,139104396026076),(1426,140754267545831),(1429,139102583455768),(1430,684615319524114456),(1434,68726725025851),(1437,4612068860133533720601),(1438,508967237810921489),(1439,1677901841),(1440,508963938873499696),(1441,549493036112338997),(1447,1319610221861216265),(1449,1139544861982818492),(1450,1135039063399170237),(1451,1139545961024725149),(1453,76171218997757654090457127),(1455,2597141),(1457,128108541542441),(1458,9445818460806795878576),(1461,1108005919353659542),(1463,14315123789751604518916),(1466,68723839320117),(1467,563017030409134125),(1470,1071984270166999238),(1472,1085495069048881318),(1474,563003285440069692),(1477,16108011625),(1482,16107995241),(1489,508963937866604583),(1493,84023517582450822507331602),(1494,55530706485316),(1496,30829305680793252013326340),(1502,9335047910074916995096),(1507,1918569482702643314692),(1508,14610298741271156154444),(1510,391847256133115929),(1511,508967238012370989),(1514,563003285440184340),(1515,4612194982366663966756),(1517,9076870068535266394247),(1520,463904850171043881),(1529,14499388562457818710020),(1535,10773132750418941878293),(1538,15089914069593136472110),(1541,3172948079714691497988),(1546,4612122914324849532953),(1548,609131789255712054971575115801),(1549,382843355748802585),(1555,30238247649299),(1559,4169450606598088564777),(1560,3837377684775725506565),(1566,55531042127892),(1568,68725584339004),(1570,123703380066356),(1575,468400752277233669),(1584,14610330271413866733609),(1585,5922721126019523290836145675747332),(1593,12886155328),(1599,508966138500735047),(1600,292763115857453076),(1609,132506655170758),(1612,14610384314611744284750),(1613,1139536064882180192),(1623,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2080910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1440d83470c65 0x20444068729089a 0x7e20edc46916ae 0x148c1f782238b0a) (w 0x28a44aa843905a2 0x169c0ed84db0be6 0x76e5c5823315a6 0x1e1409d844d0e2d)) (q (w 0x1c2c3a281e90f82 0x2b4c0ed83130e82 0x70c0348b8b0466 0x1d8a09dc0410006) (w 0x8f40e1c70f023a 0xc07a813b0e36 0x2bdc1b1413b8082 0x1904325866b0da6))) (q (q (w 0x10a40e38579027e 0x1dc42e2824f04a6 0x19ec389809f11c2 0x21d20edc2a71882) (w 0x76c234830d0492 0x14a42ab41db854e 0x19ac30783af040e 0x94c0e3813f0c82)) (q (w 0xc0c04f87850ee2 0x31044028721097e 0x3240d9413f854e 0x4fc0ed82511676) (w 0x4ec05b82a70cf6 0x49a064cb8b0082 0x197c5ab84f3049a 0x49e3da87330b4e)))) (q (q (q (w 0x15e448c8af707e1 0x310412782530aea 0xb5a09dc3030cf6 0x171c533413f835e) (w 0x12420d7caf7087a 0x77424a833f01ca 0x1a0443583790aa2 0x6bc1f384210b8e)) (q (w 0xc0c15e813b0556 0x27c09387bd0e9e 0x29cc3da87bb0e2a 0xc02080c90f6e) (w 0x13ec43540c99716 0x113c596403f807e 0x4ee16882f2824f 0x8ec04641db9452))) (q (q (w 0xfa418788c31336 0x1a5c55083d50822 0x23632e84cf087a 0x1abc1aa83d709cd) (w 0xd5c1ac8309076e 0x23632e81ad011a 0x6dc4cd832b1041 0x1974046809d0dce)) (q (w 0x23616a82d302be 0x76c04ec1110e11 0x76c40841ad910a 0xcc464d41ad835a) (w 0x215c2ed84f3049a 0x113c2f985b50b42 0x256c38441b78b4e 0xbb404681c90222))))) (q (q (q (q (w 0xb4c16a84c9089e 0x2343e5809c811b 0x49c62281b71716 0x23608681ad053a) (w 0xa7404681b71021 0xcc4036408d835a 0x2e2c2d3808d101a 0x13fc4d9408d80d2)) (q (w 0x2360648003011a 0x13f40f5852509c1 0x85c1e0832105e2 0xc0c3898c410dd6) (w 0x2e2c39187270e42 0x158c32741278e16 0x6bc01988d8835b 0x2bda019c0930156))) (q (q (w 0x29ac1f286970aee 0x161c56983070cc2 0x171c01982610462 0xaa4150870b035a) (w 0xc0c3898127053a 0x1d3c38f814b0b46 0x2e2c39187270e42 0x221408886ec8067)) (q (w 0x2ab2049c1070e8a 0x26b40af865d0dce 0x2ae16a82ed120a 0x197437384e701c1) (w 0x49e30089050cc2 0x49a0d6c1070e7d 0xaa415080ab1386 0x6bc0838740835f)))) (q (q (q (w 0x1d120d7cb8b0522 0x24c0d781b7820e 0x32400180410066 0x41c3b14033811a) (w 0xc01983b88083 0x23608387368067 0x3a019c0030066 0x7ec20186d10c5a)) (q (w 0x24e2d387a901f2 0x7e4064c1fb0029 0x100c074847f035f 0x3a074c5a70bee) (w 0x7ec32f88950a1e 0x1f0407487290e16 0xc01980931036 0x32401840938b4e))) (q (q (w 0xcc2fb832910f6 0x24c018c5a70006 0x177a049c00300aa 0x17dc1598511002a) (w 0x6ec14c887c8193 0xec40648539001e 0x32651489550566 0x110c12a8437001d)) (q (w 0x3a62fb84030da2 0x51c384822500dd 0x136c47e86690a1a 0x24e439480310bee) (w 0xa74064879701d2 0x15400180330126 0x13644ec406f8006 0x6e460d85b7060e)))))) (q (q (q (q (q (w 0xc39881190e26 0x24e03782a70066 0x17dc201864d0701 0x35439040e981ea) (w 0x2cec3e0809901d2 0xcc33d80b70126 0x24e0378003054e 0x206c06ac1190e35)) (q (w 0x1d8c07a80e9854e 0x113c03780930d1e 0x1d743d4406f8006 0x44435e87088127) (w 0x123c3ff85ed06e2 0x6f440b85a701fa 0x1d7440385f70cd2 0x1bc01980030062))) (q (q (w 0x1e04515873c8063 0xf24107841b0712 0x95421a800f0b2e 0x100c36882790232) (w 0xc03780330bee 0x76207ec0310b7e 0x16ec007851300e6 0x111c4b985e90286)) (q (w 0x2d92039c5a70bee 0x52c1c1800f078e 0xd820edc5f709b2 0x50c112850d0776) (w 0xa6c195826a83bb 0x118c1268a9f0b8e 0xa4400141eb8e56 0x8b62fb8668841f)))) (q (q (q (w 0xa4c13780891755 0x326452a86310472 0x7d44788a9f0b82 0xc343958463049a) (w 0x774168871f05e2 0x1c8c07a82c900e6 0x8b43858225037a 0x171c1c782888113)) (q (w 0x118c126828b153e 0x1c7c186872b1512 0x774334422d8e46 0x22414e82a9045a) (w 0xc01985f70e42 0x3f4018820f00de 0x224409d80728113 0x1bc33482250b4e))) (q (q (w 0x1ce01980030bee 0x4441b886bd0dd9 0x21cc0ed873d061a 0x1cc39f813b0bee) (w 0x17dc33481bd044a 0x169c001806f0066 0xc340f540738112 0x1b4083873f0e7a)) (q (w 0xaa4150866903ba 0x15140448073053a 0x1bc00180330bee 0x5e433440318062) (w 0xc01985f70062 0x7e2018c0030082 0x17dc0d74033802a 0x234001406f8b4e))))) (q (q (q (q (w 0x186c07640318062 0x204c3cc407384f2 0xc41dc40898e32 0xc608580038006) (w 0x1fd207ec9d70e51 0x27c4a5413b93ae 0x99c161800e82f3 0x6be50083ed0bea)) (q (w 0xcf407e813b02f2 0x3f601884070006 0xbac062842504ed 0xc407e8407046e) (w 0x1cf2062c0031716 0xe0207ec7470352 0x17e4018840705ca 0x1ea2062c003018a))) (q (q (w 0x47c39841799452 0x206c119836483bb 0xb8409441eb91ba 0x4a614e82bf0b9a) (w 0x31600181130189 0x27e2024c0490191 0x640f441f98a46 0x6637089870036)) (q (w 0x1bea107c59307f1 0x1cdc02dc05b0236 0xc01884070e32 0x3143e984b90f9e) (w 0xc408f87368063 0x24d2018c0c50006 0x1fb2062c007022e 0x260c04f82570972)))) (q (q (q (w 0xbac4d58007018a 0x22ca062c0310006 0x2bc43bc8bc906fa 0x12d41a9810b0e32) (w 0xc9c3e787d5077a 0x42c044411b8972 0x12e408d87d90bf2 0x3143e987cd064e)) (q (w 0xc08980310006 0x2e2c00389a08113 0x22d2062c0030062 0x52c0d0804b105e) (w 0x1c25583291306 0xbac062822b1356 0x22413a810b0062 0xf3c4cc40898006))) (q (q (w 0xef419684b506a6 0xe841bb40c5864e 0xda41fb89b3018a 0x249c2fa89cb07e6) (w 0x2f43e3816711ae 0x1c6419384b90f32 0x1f543e987cd0f9e 0xc08580310112)) (q (w 0x22408f87628113 0x1e7a001c0030062 0xf0a018c28f0912 0x1b7c06d4089842e) (w 0x46e1598014818b 0xad208fc24504a1 0x59e3f987e70912 0xaf412789951505))))))) (q (q (q (q (q (q (w 0x2b6c27884ec8343 0x50c362422d84a2 0xe844f58b52845f 0x8d620d841d107a) (w 0x158c1cc86230ab1 0x9160768762847b 0x1f72124c8150d21 0x1aa2126c7ed0966)) (q (w 0x1f040f482bd0556 0x13dc0aa876a849f 0x233c18a898702ab 0x1e543d3879d0f3e) (w 0x196c3b542538f46 0x8d422c425589ee 0x3ca11ac98b08ae 0xc34067898704aa))) (q (q (w 0x1d1439e844d077a 0x16fc03685a50202 0x203a12ac2470c06 0x261c01c80990d62) (w 0x6418688f301e6 0xb4c3b7426787da 0x304133426b9682 0xa262cb82fa84ef)) (q (w 0x95626a84ab04a9 0x1614202829d0bf9 0x203c17d8ac50f82 0x271c2f382d10936) (w 0xa4606783ed078a 0x19fc3ff83bd04cd 0x1ef2133c06d07da 0x2042149c7b3065e)))) (q (q (q (w 0xa44149867f04ce 0x33c0a787c5037a 0x135403683ed0b4a 0xa443fa42678956) (w 0x1ec43f587f30c52 0x1354255825504ce 0xc340aa835484ab 0x1c7c0aac019077a)) (q (w 0x1b438a87270e3a 0x163a12ac25504cf 0x3cc61e83eb07aa 0x135412a82528523) (w 0x27240e042558956 0x1ea42da859f0527 0x1c4c1a282530062 0x94e3ca87a70f3a))) (q (q (w 0xa66244859f0859 0x23a414c84890c3d 0x271419b874a8537 0x11ec22983070406) (w 0x2f3c2a884f30026 0x10c295838d0a46 0x121c2df85b50b3e 0xef40a7846708d2)) (q (w 0x22745d1824e8027 0x1ef42bf82d1101e 0xef400c80130c06 0x4e47484690b4a) (w 0x2254127c5150809 0xa6c00942ab8c56 0x119c509825307da 0x93a009c00304aa))))) (q (q (q (q (w 0x18ac2da8895051a 0x12243a28811049f 0xa6e2338a130f76 0x12bc394824f0e15) (w 0x119c509829b0026 0x7da009c00304aa 0x20cc24489770556 0x119c5098013029e)) (q (w 0x9da009c00304aa 0x1cf2127c3bd0466 0x33c2d2824f0202 0x2e54036800304ce) (w 0x15b45ca826718e6 0x94c0098b9504ce 0x4e134800304aa 0x1ec41883d11685))) (q (q (w 0x1cbc05980b90c2a 0x1ee04f80db04fe 0x206a05cc01701a5 0x2e54036846f00f6) (w 0x101c05c869f08d2 0x36e001848701ae 0x2ac1e889e31055 0x1e1406d87f3187a)) (q (w 0x7a440d81c50b4a 0x1a7c2348b95013e 0x121c06b84070172 0x2cc07940db8006) (w 0x1ec44b283bd050e 0x2e5403680db0f76 0x2e434f846908de 0x145c0f482331036)))) (q (q (q (w 0x4c06b809f080e 0x4e00185a5090e 0xa6206dc3450d21 0x26cc3f184d50996) (w 0x59c06d8489056a 0x3ce009800309aa 0x1c3f381550fbd 0x36c0798b9500da)) (q (w 0x2972079c01304d2 0x1f720aac7bb0996 0x2cec0b687e30826 0x36c0aa80f3013e) (w 0x4e00184870026 0x1a742c283190901 0x17cc21740db9062 0x53406780da81e7))) (q (q (w 0x1ca2068c40301a2 0x1c4c3858b57023e 0x34400180130b4a 0x119c26a8a130026) (w 0x18a43a340d18006 0x36e07981190e7a 0x29fc173848d001d 0x17cc51486731096)) (q (w 0x1c7c314870b0e52 0x23c206dcb9501b6 0xa9c08fc6930d1a 0xc34408825115b6) (w 0x1c9c3fe823301e6 0x3445ca80db0f4e 0x3e2068c0130006 0x1a7a06dc0d712de)))))) (q (q (q (q (q (w 0x132c23480db1176 0x14d206dc4d5090e 0x9ec408874503a6 0x1e9c34f896f0002) (w 0x11a426a80db1012 0x3e2000c09f090e 0xa4206dc79f0c52 0x20ac34f80b3061a)) (q (w 0x2cec3c280ab089a 0x27c0f4881b038a 0x35c2d2848701b6 0x36e0008b9500da) (w 0x20443a284390d85 0x1ff459d830d04f6 0x45ca80db0f4e 0x6009800301a2))) (q (q (w 0x1a7c01281230665 0x1c54027809f11f2 0x8cc24384690caa 0x88c20040258f2a) (w 0x3cc168882d0e2a 0x1ef42f98a290ce6 0x9445687b30a76 0xc2d280010f76)) (q (w 0x25bc06a40018026 0x169426a8b571366 0x29cc3b180f50006 0x26ca012c0010026) (w 0x943ef851b0c52 0x453987e70996 0x382000c01301ea 0x1ea44f8869f0036)))) (q (q (q (w 0x31432e4013813e 0x13e31c8b1e804b 0x135c30f84890b9d 0x3160018001009e) (w 0x1c7439184310e25 0x11a402780c50e52 0x3161f680010006 0x17c423a808b001d)) (q (w 0x16943d485b50566 0x34600184d70a62 0x1fd44bd880d0ae5 0x15140688ad50ffe) (w 0x23c2068c0030a62 0x16fc3ce88cf06da 0xc34262811e81ab 0x94405b867f0fd6))) (q (q (w 0x2de153823315b6 0x31406882a701aa 0x1e72062c3ed0002 0x4c1538c151036) (w 0xc2438469009e 0x169450d87a88027 0x1ec3fa40d18a62 0x1a7c2378ad503c2)) (q (w 0x121c068881b0172 0x206c06a407b8a62 0x101c009807b054e 0xc00080c501ae) (w 0x51c286885a80f7 0xb444fc85810aca 0x5643ca823304da 0x169423389a702e2))))) (q (q (q (q (w 0x31600180010a62 0x15143de8a5f103d 0x1ecc262832f01a3 0x403d87b1018a) (w 0x286c4d9407b8006 0x31600185310b4a 0x35406dc4d70911 0x35606282a70006)) (q (w 0x1c00984c50fd5 0x18fa009c7dd04d2 0x131435382f50a32 0x28400383d313ce) (w 0x2dc1198adb0132 0x109406d80d51196 0x3141538013182a 0x4e03d80010006))) (q (q (w 0x2fc28c86150621 0xf9455c830f0612 0x1e541c98233034a 0x1ecc649833b063e) (w 0xf4c3db8545098a 0x23ac3de84250f5e 0x1ec00987b114ba 0x3a009c0010006)) (q (w 0x16440f78a130792 0x1ee50c85f7164a 0x146c39c80e91365 0x3d43cd807b01ea) (w 0x426b801300f6 0x4c03d8a730006 0x6001800109ae 0x1e743d387511072)))) (q (q (q (w 0x2de08580008027 0xfa418f83d107f1 0x1ffc2f68939175a 0x275c00040bf877a) (w 0x2fc23481ea818b 0x6447480c50e52 0xbac00185a50996 0x2dc20380130002)) (q (w 0x1a7a05bc0010e86 0x1c9c0d988f905ba 0x121c19780bf822e 0x3163a284250466) (w 0x1d1406284c5017d 0x40018487140a 0x2dc21280130466 0x2fe186853a816f))) (q (q (w 0x101c38e80b90d3d 0x1fd439d80bf022e 0x4c05b87f30fe2 0x2de0008003090e) (w 0xfac27a86e1006d 0x8cc212809f11ce 0x26cc17289e8806f 0x2dc00080030b4a)) (q (w 0x1f9c01b871a8173 0x1b642658726806f 0x1f7201bc037000e 0xdc38e812b02da) (w 0x2dc05c80130216 0x4e0008003090e 0x17e423a86b7001d 0x27c47340378a62)))))))) (q (q (q (q (q (q (q (w 0xc4838012816f 0x600081130002 0x50c0c784090601 0x13a4057825d047e) (w 0xb340568567106a 0xc398801384f2 0x175412c40b98002 0x119c0a5847d005e)) (q (w 0x14fc5ed40bf8b42 0x8fc0a183010376 0x20d427480af04ba 0x169416680ad0ace) (w 0x2e439880c584f2 0x145c00080030c3e 0x356518879e8173 0x2d5412c40db8f3a))) (q (q (w 0x11f4240802f0716 0x119c26a814b0b46 0x145c2df827901b6 0x2e605c80010006) (w 0x120427983071031 0x119c0a585a308fa 0xe1423a800e81b7 0x97a074c2b30be2)) (q (w 0x5c401781bb047e 0x119c249814b0b46 0x1e7406a811f89ae 0x14c407487a904f2) (w 0xc00080b90b4a 0x11641d6821881ab 0xdb406d88cf0f3e 0x3543d1879d0e26)))) (q (q (q (w 0x14c426b80e90f52 0x400185a50172 0xbc20a40b987da 0x119c26a814b017e) (w 0xaec5a940bf8b42 0x11e418f84f31256 0x10742c7830d11e6 0x63c42685a10836)) (q (w 0x1cf4036812d0286 0x187c05f8b950026 0x356001800104f2 0x7fc1de830d0cf1) (w 0x1cd40574123832e 0x48c0ba81730602 0x2e542d280d50482 0x4c39e85a100ca))) (q (q (w 0x413c861f017e 0x126417d40658006 0x4c3a280650b2e 0x19600180010c3e) (w 0x2cf409e86ad00c1 0x31fc192839d09f2 0xe541d7801b11e6 0x19439d4061861a)) (q (w 0xc000861f0026 0x2bc05483008027 0x12842528175140e 0xc7c14485a104f2) (w 0x42d283bd11e6 0x2fc39e87450006 0xc00080c504f2 0x187c00980c50e76))))) (q (q (q (q (w 0x1ff2009c0010006 0xd32032c06d085a 0x2a625584d500da 0x2b044db870506bd) (w 0x2fe393830d138a 0x12ac03680650152 0x8d2054c5a109aa 0x3163dd83bd0c1a)) (q (w 0x12ac03683ed0152 0x1cea054c5a109aa 0x2c3406ac6ff0206 0x1fcc38e87eb061a) (w 0x135425580a90247 0x20442f689488153 0x1b405488170fea 0x6ea054c4ab09aa))) (q (q (w 0x10141ee88fb029e 0x52c0218a131132 0x51e2d085a508ce 0x194036834d017d) (w 0x312032cb950b42 0x16841f680650f6e 0x51c5ca8123172a 0x405c80130152)) (q (w 0x119c26e40658006 0x20f410183070bda 0x22cc578841d0846 0x1fd4408880d03ee) (w 0x400180a900ca 0x4e00980b907da 0x103a032c4d501b5 0x1d5c45e830d0b5a)))) (q (q (q (w 0xfb45ca8a050ffa 0x1942df84250cae 0x10940008003090e 0xab432286748153) (w 0x2a60548012817f 0x11f427983c101a9 0x119c26a814b0b46 0x132c3d880010006)) (q (w 0x9ba062c0a90fe6 0x8405586410ce2 0xaa45ff871d0af2 0x9e42398b3508f2) (w 0x13d425f830d0c2e 0x132c06287eb0016 0x1ec43f980130002 0x3b2005c0b90152))) (q (q (w 0x1694233849302e2 0x2714560835e8027 0x26dc382897b0bda 0x205c3a38013101a) (w 0x2a62d2853101d2 0x16940b885910519 0xbdc2b286428157 0x15a40ff8225043a)) (q (w 0xe5c41e856309e6 0x27cc22a8aef0756 0x109432b84d70a62 0x14c407483ed018b) (w 0x86206ac0a90b4a 0x28c426288510b5a 0x109403287b3115a 0x405480d50f6e)))))) (q (q (q (q (q (w 0xc00580b907da 0x5c448981ba8153 0x429884670926 0x97205cc0030b4a) (w 0x2e045be81730d56 0x67a06ac4d70a62 0x36e26b821d02e6 0x52418080f11419)) (q (w 0x8bc06d85d70376 0xc7c19c84a70096 0x9e439d80ad01aa 0xcd4007404b89ae) (w 0x144c07f80cd16d6 0x1c405881d90356 0x34c3558143044a 0x101c39d80ab01da))) (q (q (w 0x3a405c87eb0096 0x1694000800b0a62 0x10b2005c0a90006 0x16843f187e70996) (w 0x7c415a87af1366 0x12e00580011366 0x2e5400388b30fcd 0xc025842500ca)) (q (w 0x251a025c00b0002 0x1084214860708ca 0x1ddc23380650f3a 0x1fd400383d30956) (w 0x1fbc3ee878304d2 0x400185a50096 0x1d4c4d9404b8016 0xc025800b0002)))) (q (q (q (w 0x194433869080e3 0x2c21280030002 0xd042a340a980e2 0x14cc12b830f000e) (w 0x405485bf018a 0x2a603880030096 0x2a452e80651229 0x40018071084a)) (q (w 0x1bbc3ce40658016 0x135c03287dd04d2 0x2e001800b0096 0xbc12c88ff0e8d) (w 0x13540a585a3033a 0x2c001827508ce 0x3bc3a3404b8002 0x1962dd88430832))) (q (q (w 0x1cf42fa85a1058d 0xc3411440718ffe 0xf74032841b00e2 0x12c5ca81af1406) (w 0x42c20382750596 0x962025c0010016 0x1204017838b147a 0x13540a585a308fa)) (q (w 0x29b2032c27508ce 0x12c21280651456 0xc000800b04ea 0x135c48f80368097) (w 0xde11585f90a62 0x2c01b804b046d 0x1c4d5404b8006 0x2c1758065172a))))) (q (q (q (q (w 0x241c02580030002 0xca005c0030016 0xb4c2b0404b8be6 0x744042815904da) (w 0x203440b87a90a3e 0x1674118804b0f7a 0x5c01485bb07ba 0x284c1c5831b080a)) (q (w 0x168c23e8481005e 0x169423384d50296 0x5e001800b0002 0x17cc2d086730065) (w 0x2c3404e40338b4a 0x2e5440885ed102e 0x40058033002e 0x29fc39840178006))) (q (q (w 0x284c1c5831b0632 0x52c2d1847d0902 0x4005846709aa 0xe5433540658006) (w 0x8409e8641169e 0xaa4145861700e3 0x10a408c87130d26 0x1e7c2b1873106de)) (q (w 0x1e9c3ca88cf115e 0x40328b950f46 0x572032c0170016 0x9b413882d10166) (w 0x8c42ca859b02b2 0xc6c0148261010a 0xe2c28f81d103ae 0x168c23e8481005e)))) (q (q (q (w 0xc23384d50296 0x84157813c8053 0x2f5c40c82a900c2 0xc3425f84f50c2e) (w 0x41c39e402f8e3e 0xa8404b812680c3 0x18425f86170552 0x6dc5ca806d005e)) (q (w 0x2f5c3368070805f 0xc0c25f8a890c2e 0x268c3d988ad0e2a 0x2e54036844f005e) (w 0x5c0328029021a 0x2c00080030066 0x5c020800a802f 0x17dc0fd80fa802f))) (q (q (w 0x76c0c8811e805f 0x10650c85a5134e 0x7bc2fb808b14e5 0x104290800f0792) (w 0x28642fb807b005e 0x169400b853109ae 0x44c00580010006 0x53418d40018016)) (q (w 0x133c23e847b06ea 0x26342a8820709e6 0xe3414185231416 0x132c0a7852b0376) (w 0x10c3cc8233077a 0x11a423384d50b3e 0x1eb43ec87cf0006 0x222005c0010fb6))))))) (q (q (q (q (q (q (w 0x85c3e58ae504d6 0x8cc0608ad1002f 0x1f3c00184870f32 0x2c4a187d10fb2) (w 0x1882005c0010f5a 0x8405285890aaa 0x24143088682805f 0x1f140de8005005e)) (q (w 0xc2d28487029e 0x94401087d90faa 0x16fc301879915b6 0x400587ad054e) (w 0x10608087368017 0x8b409c8005005d 0x1cdc08b800a800b 0x45c39b402f8002))) (q (q (w 0x2c203805a8087 0x1f3c01787190e6e 0x43ec84cb0002 0x78c51b8bb08017) (w 0x2f3404d80951212 0x2c3e6816d017a 0x121c01787190f32 0x102005c0010006)) (q (w 0x266c3c5402f8002 0xb4c0ff865d0332 0x2dd417c84f105aa 0x84017871904fa) (w 0xa9c56d8251025a 0x1eb43cc8ad50fb6 0x14c400087d5006e 0xbe001800b09ae)))) (q (q (q (w 0x1f6c56d800504a1 0x1f540018487143a 0x1e6401787cd0016 0x10c3d640058002) (w 0x1600080d7000a 0x1401bc6ef0e31 0x401787cd0f32 0x234001800b09ae)) (q (w 0x5c56740058002 0x1f3c00184870996 0x1407681bd0002 0xbac3cc8737029e) (w 0x2e00087d90006 0x199200bc9d70f59 0x160a005c0010016 0xa43e887d90d0e))) (q (q (w 0x2c01987990fb6 0xa60008003000a 0x254c03c819303f9 0xba4146858b0946) (w 0x1cc056853f02e6 0x1cdc017c2790b4a 0x401480050006 0x2f459f85828087)) (q (w 0x1f3400580430e32 0xa5c00087990052 0x6ea005c0010016 0x5c41ef80cb0122) (w 0x96412e83010286 0xa60568279015e 0xce401480ab0d55 0x2c13c80ad01aa))))) (q (q (q (q (w 0xa600185a5000a 0x101c009891d0185 0x1f3c39b80290e32 0x1400584d700f6) (w 0xda009c0010006 0x1f3426b8737005e 0x1400587990026 0xac2000c0010006)) (q (w 0x1d8421f400382ca 0x11242928c050cba 0x84c4ee83bd0006 0x218c28e87a1053e) (w 0x1e8c2da85ef05a2 0x169c10989dd0a46 0x16000879d0f4e 0x922005c2130abd))) (q (q (w 0xc43d44005800a 0x1e7400280010502 0x2f84168800a800b 0x1d9a005c4cd0b6a) (w 0xa7c009c4cf06ae 0x203c431851d0ebe 0x1fa429185ef05a2 0x2c1de89dd0ab2)) (q (w 0x84c03385b50b7e 0x1972005c5a7099a 0x28e44cd8c810c02 0xa604f87851046) (w 0x2e000800b0009 0x2c3c981011655 0x400288a30052 0x1c9c0d9874c8017)))) (q (q (q (w 0x2c3a281010206 0x40438e400b8002 0x4bc099865d1336 0x2f8435c875b05a6) (w 0x1fb43f9873b15a6 0x1445182330016 0x23c2f4400b8002 0x16c416880b3063e)) (q (w 0xbe2d38be10d72 0xbc40382a7133d 0xbac0058603000a 0xfa018c001099a) (w 0x31040b48ad31376 0x1f8421282a710f2 0x13342cc80311366 0x400288a30466))) (q (q (w 0x6d447840318016 0xa9c43c816905a6 0x12c45698be1084a 0x8cc01888051022) (w 0x2c00080051146 0x9442e7812a8063 0x1400580310fea 0x2e1958868800b)) (q (w 0x1d62018cc73080d 0x275c3da4037800a 0x169c10a804c807f 0x12c43d980671356) (w 0x26ac01b87b50f6e 0x275c000800500ce 0xde00280671356 0x26ac01b89d70f75)))))) (q (q (q (q (q (w 0x56a01bc00500ce 0x2b745ea89890496 0x1b3c30f842510f2 0x58c03185a70466) (w 0x10e2668be105a2 0x3342c9831f0d29 0x101c02dc5a707fa 0x10c00084cd00c3)) (q (w 0xdc00286b90166 0x1cfa021c60b0002 0x10c032c7b5020a 0x2645554043800a) (w 0x2c00c8c0a80cf 0x19c2cc84cd0d72 0x1f8c212872d084a 0x182c02189b30fc2))) (q (q (w 0x2e01b80010b32 0x299c0998a211349 0x1c9c0d9877d0df2 0x19c00387450202) (w 0x12ec01b8811084a 0x660058001100a 0x1ae4059810100c1 0x1c3a289ab0032)) (q (w 0x400588050976 0x1fc43d8400b800a 0x262410289208033 0x1cec080871d1036) (w 0x58c5f0813b10f2 0x1ec4126879d0466 0x2c3f787ed0fe6 0x434002c001000a)))) (q (q (q (w 0x12ec07c80048017 0x68201bc00b0002 0xa9c14a878f0372 0x425d80370f2a) (w 0x14089800b0f46 0x2cc22e805a8017 0x1400586b9005e 0x16a005c0010976)) (q (w 0x10e35c80378166 0x1eea030c4030f4e 0x206c2fd827b054e 0x18439387a7005e) (w 0x1400084bb0016 0x18659d80688017 0x184034c1130f69 0x2c03587210f42))) (q (q (w 0x13cc313400b800a 0x148c168855310c6 0x17cc10989671326 0x1ae005824880c3) (w 0x94414e889b1365 0x6c09780750f56 0x1d6c3ef8763006a 0x1ae44588ad3114e)) (q (w 0x84c035823302c6 0x1dfc3f387e30f5e 0x1407a800b0226 0x22ac3d540058002) (w 0x1fa40098c2e8017 0xef44ee82a5053e 0x1694243824f133e 0x228c10980a7000a))))) (q (q (q (q (w 0x91c0678001099a 0x26405084c08027 0x4c12888790f1e 0x29c10988a30466) (w 0x16a2009c001099a 0xc5447b80c10132 0x1ae119875f0c76 0x6742fa83e10e79)) (q (w 0x133408080010e66 0x1ef2036c0130002 0x1b6009806d0216 0xa8c038c5af0fad) (w 0x302c102826480e7 0x217444e8909073e 0x1524033807300f3 0xfb40368879084a))) (q (q (w 0x4c11980d7099a 0x1b600080a7195e 0x2122042c37305b5 0x145c009c01300da) (w 0x2263ac87a880db 0x12a42f083351779 0x30bc291817709e6 0x34c1de89dd001a)) (q (w 0x16d426685a5080e 0x167c16780010426 0x1c2c38f828d08ce 0x14451802900d6) (w 0x16d403680130002 0x236c53486f8801b 0x420389d70e2a 0x132006c00d0026)))) (q (q (q (w 0x24e4406802900b2 0x4c036800d0e52 0x8144ee400d8002 0x2274162839f03ce) (w 0x21e42a4806710ba 0x8cc006842500e6 0x36000806d195e 0x248c37c80b510b9)) (q (w 0x64026c2130f0a 0x237409787ef195e 0x2d44604059899a 0x1ec2045c6f91242) (w 0x2cec047c73b020a 0x3438e80590fea 0x36000801300da 0x6cc52240138ada))) (q (q (w 0x3400080130e4e 0x154a009c10d001b 0x9e1098863004e 0x167c01381130fc9) (w 0x54025852305a2 0x17cc33989551452 0x133400680050b4a 0x1ea400ac0130002)) (q (w 0x178c43b8922804f 0xa543c787a30e26 0x42668213054e 0x4c00680270ca2) (w 0x4bc02687bc804f 0x203446e85dd0226 0x8cc00680150e52 0x426680270026))))))))) (q (q (q (q (q (q (q (q (w 0x1361328908802b 0xb4c0af885d0c22 0x1e3c451867b0132 0x21e410982a704a2) (w 0x13340138233002a 0x266c63040598002 0x177415e86f90116 0x1c543db809f1036)) (q (w 0x5402c81130466 0x340008013004e 0x1c9c2cf8508802b 0x169433980f30096) (w 0x12e2688000804f 0x1e9c59d81130f75 0x9c40880130e4e 0x14000800d002a))) (q (q (w 0x272408a86a2801b 0x44d584cd0b3e 0x1ac3ef85b50fba 0x1f8c4d5879303e2) (w 0x4e0008599001a 0x173416885ab0abd 0x169410982a70f1e 0x21e403c4015884a)) (q (w 0x1e6c0398233195e 0x26cc2128067002a 0x1f8c00280d70026 0x13342cc800d0fba) (w 0xa40f840138002 0x4c38d87e31356 0x560008599001a 0xf54540878911b5)))) (q (q (q (w 0x26cc05b8bd509f6 0x4c38d809f002a 0x42cc87e30fba 0x16940304013801a) (w 0x166408987af099a 0x13400540158002 0xb4c16a885d0cba 0x26405082950f4a)) (q (w 0x26cc153868f0f82 0x1f8c2668005002a 0x44c3d78213089e 0x400685990026) (w 0x2e58787e6800b 0x16000800d000a 0x16842da82930f39 0x426680050c3e))) (q (q (w 0x426688a3085a 0x173c002861f0b42 0x1a9416881f8801b 0x16a009c16304e6) (w 0x1ed43ca80cf0062 0x42c0068001099a 0x9e1de8234802b 0x13341f6814f0e6a)) (q (w 0x543db87b10002 0x42c006861f0b42 0x10b428b400d800a 0x168426688a3001a) (w 0x1e7200ac001000a 0x1fb4000805f114e 0x4109800d0e3a 0x5ac4c64015802a))))) (q (q (q (q (w 0x1fd430182f705a2 0x13341758213002a 0x133401340158002 0x1edc00083ed0b42) (w 0xb40ce80050c1a 0x4006807f07da 0x5400c8015000a 0xef410689d2804f)) (q (w 0x9c3fa87a9148e 0x3400a807f07da 0x306200ac0050002 0x2742013c7f5080e) (w 0x1334109899f053a 0x16d400285a10002 0x98c20380d28053 0x66c399814f01da))) (q (q (w 0xa403f802d033a 0x341f680050002 0x18ac39d4029802a 0x14f42a984f30bc2) (w 0xbac2da838d0a46 0xbdc168899f053a 0x5400084cd0426 0x6401480050b42)) (q (w 0x6f42b240198052 0xa140a789970356 0xbdc17c860105a2 0x543d482eb0426) (w 0x400c880d000a 0x34c2cd81528053 0x1ca42d38407004e 0xa43de82c10b46)))) (q (q (q (w 0x1ca401687a90e8e 0x3400a80190fea 0x3600083ed000a 0x8f200acbc717a9) (w 0x281400640198ee6 0xaa41508018804f 0x84c266899f0c02 0x1d6c453801b0033)) (q (w 0x42c3d882130f3a 0x643ad40298fde 0x1b6c20380448033 0x28e400c808e8063) (w 0xa438e879d0fde 0x3400080050fda 0x24943f54019804e 0x14fc2c085950aca))) (q (q (w 0xe340d584f5015a 0xa84168823d0e76 0x267c17b829d0552 0x13343f785bf0c02) (w 0x1408587b10426 0x1e7400c800d0002 0x171c3244019804e 0xaa4150815f047a)) (q (w 0x84c300899f05ee 0xa62668a39148e 0x1e743f7800d011e 0x9c00c871d0002) (w 0x229a00cc10d001b 0x116403802780be 0x1ccc10980270e7d 0xfb406340278e16)))))) (q (q (q (q (q (w 0x58c17b87b4809b 0x1824317804d1352 0x37c07080810076 0x4744b889631116) (w 0xee266820b1472 0x269439982130005 0x291406f873f012e 0xec0138a3900be)) (q (w 0x3400c820b07da 0x228c01440038002 0x41c39883b90e8e 0x1410580030066) (w 0x44c000800d0032 0x363d38003801a 0x4e25d80370025 0x16c4009831f041d))) (q (q (w 0x15b2009c4bb0b4e 0xdc4e940198006 0x6425d8727080e 0x360018001001a) (w 0x98c12d859b0061 0x53c07686ab02a2 0x1d14075800d100a 0x1c9c0cd802d0b46)) (q (w 0xfb400280010032 0x7c00187f30b4e 0x1b9c52240058006 0x248c006c195148e) (w 0x1200cc4bb02c6 0x1e6c001c003036e 0x1c6a002c0010b32 0x42cc80030202)))) (q (q (q (w 0x9e2cc8738803f 0x7c014c5ff05ed 0x140018213004e 0x16644d58001099a) (w 0x200a002c0030002 0x14005401f989e 0x236a001c0010006 0x1c643e7840714ae)) (q (w 0x2e0018798800b 0x1c62013c0030081 0x133410980270052 0xc000800b0fb2) (w 0x5e00180170053 0x58430a83d10109 0x242404a83f9073e 0x37418f87111056))) (q (q (w 0x236c02180b30fd2 0x101c00283bd00be 0x177443c80290b4e 0x1c6400584cd0466) (w 0x1f3c00b87db004e 0xc00087d50fb2 0x1eb4087846c800b 0xb42d184cd0052)) (q (w 0x9c38c83ed000a 0xc00087d90f9e 0x1e62002c003011a 0x401387190afa) (w 0xe00180050f9a 0x1ea2002c35d1365 0xb44001879b145a 0xac4302400b856a))))) (q (q (q (q (w 0x27b454186c903c6 0xa3c3378169025e 0x26447783e50436 0xa9c212890f0142) (w 0x9e1c38056802f 0xc2a287a3002d 0x5e3ce800b0002 0x109438980090381)) (q (w 0x78c3258c628013 0x2bbc1cb8a830622 0x27cc53d84690552 0x1e8c43f82f91472) (w 0x151400484251376 0x5c1f680010006 0x2600084d10016 0x2400084d10d21))) (q (q (w 0x2ec3ca40098f3a 0x7b2004c0090017 0xd2c1a184570742 0xf5c03383e90ec2) (w 0x4bc33180751816 0x58c01a8063030e 0xb5416988a70d72 0x201a00bc233195e)) (q (w 0x69c40b4029945a 0xc00080170052 0xc61f6800905a2 0x92019ca2d1019) (w 0x4018809f1902 0x2401982d505a6 0x265a012c00305a2 0xb417c8b5b1476)))) (q (q (q (w 0x12c0128a2d102e 0x416880030066 0xfb400482d505a6 0xc61bf8698804b) (w 0xa3c0b48b8510f2 0x2dba019c2a70466 0x27b42e840378aaa 0x116201dc425170a)) (q (w 0x198c5778455151a 0x195c16a82d30087 0x2c64026c5bf084a 0x15140048025084a) (w 0x195c04340578006 0x15c02cc5bf084a 0xb4c16a80250066 0x400185450012))) (q (q (w 0x11a4154804c80af 0xfb402b802d05f2 0xb4c16a80250066 0x400185450012) (w 0xffa012c00109a2 0x8cc35c8017025e 0x61c00d82d505a6 0x5e45384bb02c6)) (q (w 0xb4c32c883b006d 0x127c39c405785aa 0x5c02b81310fbe 0x229c0b181870036) (w 0x144d987e30976 0xb440018545056a 0x5e01280090002 0x134234802d00b1))))))) (q (q (q (q (q (q (w 0x1c16982d50066 0x3b40ac8076809b 0x71c39c8221030e 0xaa448d85d10dfa) (w 0xb44003804d037a 0x5c0198425004a 0x151400482d305aa 0x426880010006)) (q (w 0x4144e387bc802f 0x3f4012c54514be 0xc15a89ab05a2 0x28b40128746809b) (w 0xb4400182b51356 0x17c6054025802e 0x1b1c0338caf006a 0x19c43c885d1212))) (q (q (w 0x195c657823300e6 0x56a02cc5bf084a 0x1b4c307864b0b72 0x23bc2ba85af0d92) (w 0x109432b85cd0076 0x2fc0a0403b8b7e 0x109432b8685030e 0xee01d82850b7e)) (q (w 0x16bc238815b073d 0x17345c285d10aea 0x16e21285bf0cae 0x186212897f11cd) (w 0x1ae11d808104e1 0x1ac1568b5f0145 0xa14342818700c2 0xec234802d00b6)))) (q (q (q (w 0x7c02c85bf0cae 0xd2c22c403b884a 0x17440e3818d00b3 0x206202dc425170a) (w 0x7140e4818d00b2 0xee01d842500b6 0xea02cc0d91815 0xc2a283ed09a2)) (q (w 0x9400b80090002 0x9458789aa804b 0x1f7200bc001002e 0xc15a87f5145a) (w 0x148c4ce87ec804b 0x16ac2b885ef0356 0x172c21486988077 0x6c01b405b8b9a))) (q (q (w 0xd8c37286c7030e 0x400185450fd6 0x1863f785550d92 0xfa41ca817f00d5) (w 0x1304186828b07ae 0xbac01d80610fde 0xb4401285a70b7e 0xbe40048001002e)) (q (w 0xf54041841680db 0x1b422586810c6a 0x1aec31e82d505a6 0x1843ab87ef02be) (w 0x169c2df82eb0076 0xb4400b80250fba 0x392036c0090002 0x1b400e8c31189e))))) (q (q (q (q (w 0x16fc000803b00c2 0x169c17582d1004a 0x134400b80090fba 0x760008b0f0002) (w 0x1fac0e386e5030d 0x169c01d8b770b96 0x400180070fba 0x9415482eb0b7e)) (q (w 0x12c40587b1003a 0x261688009002e 0x1e6c00482d102f1 0x222a00bc00901ea) (w 0x172420d80e30222 0x50432586d30a06 0x62c096801b04b6 0xa8454181e3030e))) (q (q (w 0x151417c829d054e 0x160400b87a30002 0xf241ba85ab0b2a 0x169c2f485bb001e) (w 0x2416884470bee 0xadc0d6401d8006 0xbe41508a8303c6 0x148c298801d0f46)) (q (w 0xc00485f70bd6 0x3d43cd801705a2 0x251438a40178012 0x1b2433e82d8803b) (w 0xdd42a285cb0a06 0xae01586f0804b 0x144c3cf879512ea 0x4fc0f18187025a)))) (q (q (q (w 0x1e8c012829d050a 0x17a42dd800f0b56 0x169c4b987a9088e 0x26ac1688a290bee) (w 0x2400b80f50006 0x2c418e40258002 0x73c3f287330722 0x100c5b1856f044e)) (q (w 0x144c1e4841b08be 0x78c15b87a080c3 0x1842e68285027e 0x1e8c000802508d2) (w 0x16ec00785ab0a46 0x14c43d484470bd2 0x17dc2d389730bd6 0xc4d582d11452))) (q (q (w 0x5e004801701ea 0x1cf2012c045102d 0x96c0a882ff1492 0x106c22f84030336) (w 0xdd42a286990b92 0x1d540d640458792 0xbe414e82a7008a 0x16ec007802505d6)) (q (w 0x14c42c085950b56 0x25cc2f585e90a46 0x111c2fb85a71452 0x26ca022c0010006) (w 0x1d416f803704a2 0xe42bc87df0036 0x16c42488755030e 0x14c43bf88a702c6)))))) (q (q (q (q (q (w 0x1143f185eb0a46 0x17dc16882d305aa 0x200dc0010006 0xd9c00e4025804a) (w 0x117c36986cd0806 0x17342e5841b0a06 0x761e483750a8a 0x17ac29884030701)) (q (w 0x54412d40378bee 0x1ecc0cd802f0073 0x54401540458f6a 0xae2898b63028a) (w 0x89c2b782fd02f6 0x7414e8037008a 0x16542c885810002 0xf242f585310b56))) (q (q (w 0x17a42dd800f0a26 0x26ac2d38973088e 0x7600185f701ea 0x148c000875500d1) (w 0xc2fb85eb0a62 0x14c4012801d803a 0x6c4d58a290bd6 0x242fb80f5002e)) (q (w 0x25ca00bc2d10006 0x91200dc5f70b4e 0x1dfc0b18187025e 0x6c34783a30e1a) (w 0x17dc0258017037a 0x41688009089e 0x5e17b80098006 0x28b440b40258016)))) (q (q (q (w 0xd43678014806f 0x109400f88a702c6 0xc7c0598124802b 0xbbc47682730a46) (w 0x299401ac5a702c6 0x151452f8045945a 0x2172030c0010006 0x195c44e807300ce)) (q (w 0x242a033c5bf084a 0x16ec016800f0056 0x17a439085370b22 0x211c094810b0bd6) (w 0xc00087b50bf2 0x4b4219402b8b4e 0x11ac3d988ad0516 0x16ac2e685c909e6))) (q (q (w 0x298c0d585810b2a 0x7c033802b0a62 0x151401a8787084a 0x16fc00080070006) (w 0x24012801700c2 0x2f84033878680d3 0xb943ca406d995e 0x1d6034800905ee)) (q (w 0x11e4d380470ef5 0x1de2ec85f10fe9 0x45f0803f100d 0xfc48380d0807f) (w 0x148c177403f8006 0xb2c40b87b515aa 0x6a417287bc80f3 0xc0008079005a))))) (q (q (q (q (w 0x1fe074882480f3 0xfc03c8531008e 0x169c00380030002 0x1e617287b4807f) (w 0x5406c86cf17a9 0x2a1200ac8a702c6 0x169c2fc810b104e 0x9b45f9862e8107)) (q (w 0xf94040857b1756 0xb404188ad07d6 0x5403c8531008e 0x7c2d380070006) (w 0x4004803f084a 0x195c00f86c10166 0xfc2df842500da 0x1a400480030a8a))) (q (q (w 0x23c00b80750002 0xbdc4d54015802e 0x560038009002a 0x7e00380891355) (w 0x1c4d5803f00c1 0x1861198878807f 0x1a62e681c90b91 0x26ac42381ab0055)) (q (w 0x1094015c5bf0006 0x16ac13681630a56 0x109403080690aea 0x540de8009007e) (w 0x940008007002e 0xe9a00ac017011e 0x2c9458f81e50fca 0x16d4024811b0192)))) (q (q (q (w 0x5c3ca40258bee 0x72024c01503ba 0x26ac00d8045037a 0xc2fb8001000e) (w 0x231c49d818a8037 0x1ecc32a871500be 0x14c402385a7115a 0x6c03c8b250b22)) (q (w 0x2402480010b7a 0x17dc00380171356 0x42022c003002a 0x114170821f05c6) (w 0x6c03c85311432 0x5c4d580490b7a 0x400380150bee 0x426880090006))) (q (q (w 0x24dc57c86988013 0x5e085871e802b 0x6e159816f163d 0x1cc0b480311709) (w 0x1cc400d87a9054e 0xc23485450f3a 0x400482090402 0x15143e487a88037)) (q (w 0x6e00d800308d2 0xc621289bb0085 0x804104801b0f3a 0x2400185450002) (w 0x6e00584690f46 0x10e3d087c30f3d 0x1d7440b40458002 0x1dc0228049805a)))))))) (q (q (q (q (w 0x6c00380030002 0xc41478086808b 0x80400387a310fe 0x1143ce805f8412) (w 0x2400185450002 0x22d4348800b0036 0x1c24084835a8037 0x58c1688063145a)) (q (w 0x24108800317c2 0x167c24140458002 0x114403873f0be2 0x14e439a40458006) (w 0x1a62d38aa301d2 0x1b630886e7184d 0x1b45ad880d0329 0x1a440b8a471472))) (q (q (w 0x40048003008a 0xa4326875e808b 0x1c001802f0fee 0x214c400402f8002) (w 0x1b627184e50ff2 0x17c440384b10ffd 0x240368003005e 0x114024802f8002)) (q (w 0x11600380030002 0x2c7c00380f70e71 0x2a62024c0031546 0x14b461886d701ce) (w 0x12c43aa8463005a 0x58c02487df1522 0x1143f087e31366 0x1514100820900ee)))) (q (q (w 0x400d80090006 0x11a40264045800e 0x126022801b007e 0xc02684b10051) (w 0xa616880010036 0x1b4014802d006d 0x2401f82d10092 0x1144d580010036)) (w 0xc03b80070006 0x298002 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,40),(1,240),(2,8892294518310188138582),(3,6980034645),(4,696368),(5,524342),(6,262468980400491883651110584345),(7,14631420108),(8,42540184515161070453434489000730935469),(9,9445705861463215104041),(10,170161456459282443124023417266685696393260),(11,125357278396440),(12,32040334631908563443064857),(13,126458870276150),(14,557130446267007258112578478124),(15,558503534103363638),(17,609138438937538357629412352005),(18,9335137992516716462121),(19,604187585733592495667094855856),(20,1035951067919876181),(21,340319589158904154957842901041944723980340),(22,8412152194057900466201),(23,569521334775651415545765879861),(24,2535578531065482733673296316186668),(25,20771459304200979194578020210173132841),(26,64986773035465318026633257),(28,73752924452056035593920564),(29,41875671894642521356902826722684493865),(30,17613711156180824377274756677981323268),(31,37480537767716733397221431),(32,1253460),(33,8486529141354302709801),(35,1085494519158792233),(37,105),(39,139104396042469),(42,15101247612),(43,152464114740773722190747987665174825050116),(44,25992753766527406279016452),(45,2535603291679657116643798167175212),(47,37885533458400563286847848566078447657),(48,562980193548214313),(49,58830784634918),(50,15435874368),(51,2535541386516041477569866304397316),(52,1139543212245573684),(53,30239120072723),(55,1139544862318403799),(56,563003285440004155),(57,563003285439995957),(59,1085490663820886057),(60,126456655822912),(61,1085495069049102551),(62,51427642349298535967827911985682864277730170881397612025873858581),(63,40878649520429018548581734487108780073),(67,2535563675180585292790829485989912),(73,1085485716018217012),(115,17282053276055325211179728296827092996),(116,9335160519312491077684),(122,15100207189),(141,1139543211977187543),(171,1026915284114505769),(196,17181876462),(202,122105418783585388707782694),(205,105565532651561),(209,1139534415615606868),(211,139104396042430),(213,9298285040065083605182),(214,15436882022),(225,15101247504),(250,468430989786751023),(289,1085494519158989007),(296,562985691240636436),(301,9002857885867223318580),(325,4612154448319676391460),(345,139104395911375),(346,8322211925),(367,9335137994716412035158),(375,4058752127206357917737),(424,2535563663392082622846923790499844),(433,901258132033129809411611992108),(437,68725987041340),(448,1153047962941317310),(458,454910296910757896),(463,3910998008641085620268),(496,77380586976267456502734889),(506,14905446628855638261804),(509,139104395952180),(533,15100747792),(547,132506252337342),(565,72846562344937014544752692),(570,140753462059223),(578,47832447000596),(581,140753663287468),(585,1085494519158644788),(590,9298172391242271727657),(600,3911173669917072728105),(606,463901000940683289),(629,468410098126192657),(631,19647332235249081842475045),(661,1564844),(682,14352044306644888641580),(690,16845750444),(702,47832447131673),(705,15100182544),(720,16980549684),(721,16443547700),(728,9445201396730083860521),(734,77379185023718952544952361),(757,17181819070),(776,222652312633348),(786,9445201396731224711209),(794,32039854985043497118449708),(797,454896551404675113),(809,138553565610048),(810,15100747840),(811,16912310364),(818,688192),(820,140753663353004),(832,309517049787042102961060036652),(840,14362148918),(843,1824016129241759820),(844,33853944789819433645621292),(878,9335160519311887179830),(881,468427692124217361),(902,140753663484076),(914,468430991934283783),(917,68726255427661),(932,68726725304380),(937,139104396042292),(943,454893802491289620),(963,1008867896028037184),(978,2398355985748178935849),(1029,15033966688),(1031,3173222820734921252885),(1035,16912449560),(1042,76170738909518935441702953),(1043,17181819091),(1056,8818012098223959105577),(1059,132505581133996),(1062,468429892758446116),(1087,564538440425052069116923682841),(1092,9002857885867223064628),(1096,9445840983751459577908),(1099,139103523487844),(1107,463901001410486280),(1110,1026926273861558336),(1118,55531511914578),(1142,3837386676580274069545),(1153,135255903920318),(1175,468429892288282644),(1194,139104194666711),(1205,2535563661880814667870792604524569),(1212,103907540246564),(1220,3910998008641286946860),(1237,14362001472),(1241,16913186940),(1246,139104395567156),(1248,47832917008403),(1254,17181818943),(1266,33539064520742),(1277,68725651152941),(1290,277330607695589446404865884176),(1292,132506655138011),(1294,16980517095),(1295,139104396042455),(1302,139104395911358),(1303,468396903785209861),(1313,468430992672825423),(1314,2751668244),(1319,20771337597365468786936038550950912046),(1327,141295566585920),(1348,68726255476821),(1352,463926292258414633),(1361,139104396026044),(1367,137997098778716),(1368,68723839180841),(1377,123709488152729),(1380,47832447107091),(1386,139104396099799),(1389,562985691240636452),(1390,609123927916993239555825434662),(1392,563017030878896181),(1398,1108009217821393049),(1405,38487470710809),(1423,139104396026076),(1426,140754267545831),(1466,68723839320117),(1474,563003285440069692),(1520,463904850171043881),(1560,3837377684775725506565),(1623,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2080910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x19c0ef8033073d 0x16fc32b8caf00e6 0x21a019c42513f6 0x804018846910fe) (w 0x27ec2df8657000e 0x240198037884a 0x11600080030a8a 0x15d42bd82390029)) (q (w 0xe7c4c48070802b 0x58c0fa801504da 0x10944fd85bf0cae 0x30c407388bc8093) (w 0x1242348463005a 0xcc022806502c6 0x240018545084a 0x16a022c0070002))) (q (q (w 0xb4416982ed0076 0x1ec410485a70b7e 0x8e434080148077 0xbbc476826d073a) (w 0x7d40b187ef0076 0x1a5a00ac7b10412 0x543958a911512 0x202c0b187b1032a)) (q (w 0x1143f787ed0fba 0xc2a280070052 0x56000801b0012 0x1f84551897900d1) (w 0x5200dc2b5100e 0x1ea200ac00109a2 0xa600a8003009e 0x15ac1e583e10e01)))) (q (q (q (w 0xacc23a800f0a1e 0x240ff80010be2 0x543d480030a62 0xa400080090422) (w 0x14c42d2800100fe 0xa40038003002a 0x400f80770d22 0x1604013401f8006)) (q (w 0x69c48181ab001e 0x134c23380470486 0x169400481ff0002 0xbac00180150a62) (w 0x1d7c176880e804f 0x1ffc41280298c76 0x240018027143e 0x400f8007002a))) (q (q (w 0x225c0148752804f 0x9c00289b3008e 0x5424380090006 0x16000801f000e) (w 0x1452f89cd007d 0xc00a85310a8a 0xc0008077003e 0xc4234805e800b)) (q (w 0x2c3d182010412 0x15140008009000a 0x2abc015401f8006 0x11c249846b09e6) (w 0x109400a8531090e 0x7c01980371356 0x15140008009000a 0x1eca013c0070006))))) (q (q (q (q (w 0x77c50a4017802e 0x5f42bd89e504da 0x213445e8b850dc6 0xb400b8425061a) (w 0x195c4fd8037004e 0x4212801f0066 0x1c00480030a8a 0xe5200bc0050b7e)) (q (w 0x21345448a4f0306 0x7e3958201061a 0xa9c014803b09dd 0x804002880b15b6) (w 0xc2a287870012 0x1c3ee8015090e 0x9e00b879d0002 0x142c00785bb0355))) (q (q (w 0x14c4121804708d6 0x6541ca86968053 0xae186817d0306 0x144035805904e1) (w 0x8c03e83950302 0xa2c23b892f0af2 0x121c2a2830d0056 0x108439587ef000e)) (q (w 0x1e1c00485310b4a 0x1fac3ce84870a8a 0x1f7440580270052 0x5400285bf000e) (w 0x7c00b80010006 0x202c01380290fd6 0x5c3f787dd0f0e 0x400380050b7e)))) (q (q (q (w 0x5424380090a8a 0x1600084d10006 0x169c3d486dd0f3d 0x26ca003c003000a) (w 0xc00387df05be 0x24a003c00501ea 0x400184690086 0x25543d44007800e)) (q (w 0xc00280070a62 0x1682003c04b0d22 0x46c0378b1f005e 0x5600380050006) (w 0x203440b81630019 0x1c0048015100e 0x75412d400d8002 0x15ac3a386691122))) (q (q (w 0x127409083cd0336 0x134c2ca87090ffe 0x1ec59289550312 0x17dc0ff800d0a62) (w 0x410885a705d6 0x3600180050012 0x61403d801b0fed 0x3425584bb098e)) (q (w 0x400380050006 0x1e00280550012 0x1c4d580250ca5 0x400280f50006) (w 0x14c450c8010800f 0x1cc2006c1b10bee 0x410886f5023a 0x1c0a008c009000a)))))) (q (q (q (q (q (w 0x17dc09084030026 0x2b7200ac0010006 0xb4c17683230d02 0x58c2de85b105a2) (w 0x82410087210e46 0x18c00c40178b4e 0x17dc00b81ad02c6 0x4400a80070006)) (q (w 0x1400480010422 0x96c44481568023 0x172c215829d0336 0xf242b584f315c2) (w 0x7cc2548335001e 0x16442ca85ab0aca 0x340c485eb09a6 0x14c403d8a19164a))) (q (q (w 0xc2fb81ff0022 0x410882eb000e 0x134400285a70012 0x410881c30002) (w 0x2c007c0050012 0x4c03c83808017 0x3c4d580010bee 0x4600280f50006)) (q (w 0x1c2a009c1070009 0x26ac00580110806 0x4c00280f5001e 0xb440df801c8023) (w 0x17dc00485bd097a 0xc00789ab000e 0x4e000800501ea 0x211c0de80790039)))) (q (q (q (w 0x1c00880130f6a 0x3d4001800f1356 0x211a003c00b000a 0xc7c57d400b801a) (w 0x7cc32a84a90e2a 0x2c456800d0aca 0x2c942f584d30b22 0x240ff853100f6)) (q (w 0x26ac2d380010bee 0x1407a8003001e 0x142688006800b 0x1d2452140058002) (w 0x1e62003c6350d32 0xb441774009800a 0x2e56a8a2d0a46 0x25aa007c0050081))) (q (q (w 0x4616a82d3054e 0x12f4522802100ad 0x61c02980568027 0x2b7200ac163114e) (w 0xbb41b58007084e 0x440168469002a 0x151416882d305aa 0x58c00287d50006)) (q (w 0xe2003c0011562 0x14ac14e82310b46 0xd4179826d005a 0x1c640cd800716ea) (w 0xc00587db001e 0x169c1f682eb000a 0x1f3c004800102c6 0x1892003c0050fa6))))) (q (q (q (q (w 0x243e980030be2 0x1400387cd0002 0x3e08087188017 0x460b18a2f090a) (w 0x184200ac19507e9 0x1f5455880150022 0x439281631592 0x2c3ed8737000a)) (q (w 0x1c3e680090fa6 0x16ac1b14007800a 0xb442aa81ab0d92 0xa9c030813509de) (w 0x151450e87db15b6 0x1417587d50006 0x2e0008009000e 0x1cdc014802d001d))) (q (q (w 0xc29887cd01d2 0x1f3c00580070b4a 0x1e17580050002 0x1cdc080857d0e31) (w 0x240028001000e 0x111c0d18b1e800f 0x2f8425882d10fa2 0x143ea80030002)) (q (w 0xfec24581a28017 0xc2fb800b137a 0x1f4a005c0050fb6 0x1f6c2da800b164a) (w 0xc00385f7000a 0xf4420400b8012 0xb44099806b0bd6 0x2f8456d806104a2)))) (q (q (q (w 0x17dc00287d50466 0x58c0058003000e 0x1c62007c0010012 0x19a456181bd0026) (w 0x3c3ea85450b7a 0x17dc00285b1063e 0x40048003000e 0x3c19387cc801f)) (q (w 0x1c2fb80050b62 0x3e00480010006 0x96a008c2a70f49 0x340cd81cd0396) (w 0x62441385a515da 0x17dc59285950a62 0x4dc1a8818a801b 0x844275805d05e2))) (q (q (w 0x17ac16887d50b06 0x343e689c10bee 0xb4402387d10022 0x1f4c29885eb0e1a) (w 0x14004800b001e 0x1c2fb800105d6 0x199400084d10006 0xa)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  intro h14 h15 h28 h33 h36 h44 h58 h59 h60 h64 h79 h80 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2080910 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4148,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1187,(R Z2222 u111 111),Z3306⟩,⟨(R u1 Z408 1),(R (R Z1445 u91 91) u124 124),Z2591,Z3609⟩,⟨(R u80 (R u79 Z804 79) 80),(R u101 (R u65 Z1698 65) 101),Z2771,Z3910⟩,⟨Z995,(R u37 Z1913 37),(R u121 Z2931 121),Z4037⟩⟩,⟨⟨(R u1 Z43 1),Z1218,Z2335,Z3412⟩,⟨Z479,Z1504,Z2641,Z3670⟩,⟨(R u80 Z821 80),(R u36 Z1770 36),Z2804,Z3933⟩,⟨Z1041,(R u37 Z1972 37),(R u121 Z2979 121),(R Z4058 u91 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),(R Z2380 u106 106),Z3488⟩,⟨Z532,Z1538,(R u36 Z2659 36),Z3765⟩,⟨Z908,(R u36 Z1821 36),(R u127 Z2852 127),(R Z3955 u14 14)⟩,⟨(R u21 Z1078 21),(R u36 Z2030 36),Z3166,Z4084⟩⟩,⟨⟨Z162,Z1339,Z2488,Z3524⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u127 Z1583 127),Z2700,Z3854⟩,⟨Z944,(R u101 Z1889 101),Z2901,Z4013⟩,⟨(R u21 Z1133 21),Z2124,Z3209,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1193,Z2276,Z3319⟩,⟨(R u1 Z417 1),(R u21 Z1456 21),Z2607,Z3635⟩,⟨(R u80 (R u79 Z808 79) 80),(R u36 Z1723 36),Z2790,Z3916⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),(R u121 Z2935 121),Z4042⟩⟩,⟨⟨(R u65 Z65 65),Z1224,Z2346,Z3418⟩,⟨Z488,Z1515,Z2646,Z3696⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1774 36),Z2816,Z3938⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),(R u121 Z3039 121),(R Z4063 u91 91)⟩⟩,⟨⟨Z139,Z1296,(R (R Z2406 u15 15) u63 63),Z3495⟩,⟨(R u79 Z539 79),Z1543,(R u36 Z2663 36),Z3810⟩,⟨Z923,(R u36 Z1830 36),Z2863,Z3981⟩,⟨(R u21 Z1085 21),Z2051,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4096⟩⟩,⟨⟨Z181,Z1355,Z2541,Z3548⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u127 (R u79 Z1599 79) 127),(R u37 (R u21 Z2720 21) 37),Z3872⟩,⟨Z956,(R u101 Z1894 101),Z2908,Z4021⟩,⟨(R u21 Z1143 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u127 (R Z3260 u111 111) 127),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4163,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1199,(R u37 Z2285 37),Z3325⟩,⟨Z455,(R u21 Z1464 21),(R (R Z2616 u59 59) u179 179),Z3645⟩,⟨(R u80 (R u79 Z812 79) 80),(R u36 Z1728 36),Z2794,Z3923⟩,⟨Z1020,Z1957,(R u121 Z2939 121),Z4046⟩⟩,⟨⟨(R u65 Z71 65),Z1235,Z2359,Z3425⟩,⟨Z502,(R Z1525 u14 14),Z2651,Z3747⟩,⟨Z896,Z1785,(R u127 Z2837 127),(R (R Z3945 u14 14) u91 91)⟩,⟨(R u85 Z1060 85),(R u36 Z2018 36),(R u57 Z3124 57),Z4070⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2437,Z3501⟩,⟨Z547,Z1553,(R u60 (R u36 Z2667 36) 60),Z3816⟩,⟨Z927,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z3990⟩,⟨(R u85 Z1106 85),Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4116 u106 106)⟩⟩,⟨⟨Z290,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,Z3560⟩,⟨Z650,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨Z968,(R u101 Z1901 101),(R u57 Z2923 57),Z4026⟩,⟨(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u127 Z3292 127),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1205,(R Z2325 u111 111),Z3352⟩,⟨Z469,(R u85 Z1487 85),Z2623,Z3663⟩,⟨(R u80 Z816 80),Z1757,Z2798,(R Z3929 u106 106)⟩,⟨Z1037,(R u37 Z1961 37),(R u121 Z2943 121),(R (R Z4054 u91 91) u106 106)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1248 57),Z2371,Z3443⟩,⟨Z520,Z1532,(R u60 (R u36 Z2655 36) 60),Z3754⟩,⟨Z901,Z1811,(R u127 Z2841 127),(R Z3951 u14 14)⟩,⟨(R u85 Z1073 85),Z2025,(R u121 Z3138 121),Z4074⟩⟩,⟨⟨Z158,Z1335,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3517⟩,⟨Z567,(R (R Z1576 u15 15) u63 63),Z2686,Z3821⟩,⟨Z936,(R u37 Z1875 37),(R (R Z2885 u64 64) u184 184),Z4001⟩,⟨Z1128,(R u57 Z2076 57),Z3205,(R Z4120 u106 106)⟩⟩,⟨⟨(R u79 Z343 79),Z1434,(R (R Z2567 u58 58) u178 178),Z3603⟩,⟨(R u80 (R u79 Z751 79) 80),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2766,Z3905⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1907 37),(R u57 Z2927 57),Z4030⟩,⟨(R u85 Z1170 85),(R Z2217 u111 111),(R u127 Z3299 127),Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4149,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1188,Z2256,(R Z3316 u124 124)⟩,⟨(R u1 Z411 1),Z1447,Z2592,Z3610⟩,⟨(R u80 (R u79 Z805 79) 80),(R u101 (R u65 Z1703 65) 101),Z2776,Z3911⟩,⟨Z1001,(R u101 Z1932 101),(R u121 Z2932 121),(R Z4039 u106 106)⟩⟩,⟨⟨(R u1 Z44 1),Z1220,Z2340,Z3413⟩,⟨(R Z480 u14 14),Z1507,Z2642,Z3689⟩,⟨(R u80 Z822 80),(R u36 Z1771 36),Z2806,Z3934⟩,⟨(R u21 Z1044 21),(R u37 Z1973 37),(R u121 Z2981 121),(R Z4059 u91 91)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),(R Z2381 u106 106),Z3489⟩,⟨(R Z533 u15 15),Z1539,Z2660,Z3769⟩,⟨Z920,(R u36 Z1822 36),Z2855,(R Z3956 u14 14)⟩,⟨(R u21 Z1080 21),Z2031,Z3167,Z4086⟩⟩,⟨⟨Z173,Z1340,(R u57 Z2490 57),Z3525⟩,⟨(R u80 Z610 80),(R u127 Z1588 127),(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨Z945,(R u101 Z1890 101),Z2903,Z4017⟩,⟨(R u21 Z1140 21),Z2135,Z3210,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4155,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1194,(R u37 Z2278 37),Z3321⟩,⟨(R u1 Z420 1),(R u21 Z1458 21),Z2610,Z3639⟩,⟨(R u80 (R u79 Z809 79) 80),(R u36 Z1724 36),Z2791,(R Z3918 u14 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1937 101),(R u121 Z2936 121),Z4043⟩⟩,⟨⟨(R u65 Z68 65),Z1226,(R Z2353 u14 14),Z3420⟩,⟨Z491,Z1518,Z2647,Z3742⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1775 36),(R Z2827 u63 63),(R Z3941 u14 14)⟩,⟨(R u21 Z1052 21),Z2011,Z3105,Z4066⟩⟩,⟨⟨Z141,Z1305,(R (R Z2407 u15 15) u63 63),Z3496⟩,⟨Z542,Z1544,(R u60 (R u36 Z2664 36) 60),Z3811⟩,⟨Z924,(R u36 Z1831 36),Z2869,Z3983⟩,⟨(R u85 Z1103 85),Z2053,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4100⟩⟩,⟨⟨Z184,Z1358,Z2547,Z3553⟩,⟨(R u79 Z645 79),Z1606,(R u101 (R u85 Z2736 85) 101),Z3895⟩,⟨Z957,(R u101 Z1895 101),Z2909,(R Z4023 u106 106)⟩,⟨(R u21 Z1144 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 (R Z3261 u111 111) 127),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1200,(R u37 Z2287 37),Z3326⟩,⟨Z459,(R Z1470 u157 157),(R (R Z2618 u59 59) u179 179),Z3649⟩,⟨(R u80 (R u79 Z813 79) 80),Z1729,Z2795,(R Z3924 u91 91)⟩,⟨Z1028,Z1958,(R u121 Z2940 121),Z4048⟩⟩,⟨⟨Z88,(R u57 Z1239 57),Z2365,Z3427⟩,⟨Z512,(R Z1526 u14 14),(R u60 Z2652 60),Z3749⟩,⟨Z897,(R Z1791 u33 33),Z2838,(R Z3946 u14 14)⟩,⟨(R u85 Z1064 85),Z2019,(R Z3129 u63 63),Z4071⟩⟩,⟨⟨Z155,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u79 Z551 79),Z1554,Z2674,Z3817⟩,⟨Z929,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R Z2881 u64 64) u184 184),(R Z3995 u106 106)⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3197,(R Z4117 u106 106)⟩⟩,⟨⟨Z293,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2562 u58 58) u178 178),Z3598⟩,⟨Z654,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2753,Z3901⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4027⟩,⟨(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u127 Z3293 127),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1206,Z2329,Z3372⟩,⟨Z473,Z1496,Z2626,Z3665⟩,⟨(R u80 Z817 80),(R (R Z1760 u100 100) u106 106),Z2799,Z3930⟩,⟨Z1038,(R u37 Z1969 37),(R u121 Z2944 121),(R Z4055 u91 91)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1251 57),Z2375,Z3446⟩,⟨Z521,Z1533,(R u60 Z2656 60),Z3755⟩,⟨Z903,(R Z1813 u100 100),Z2842,(R Z3952 u14 14)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2026,(R u127 (R u121 Z3143 121) 127),Z4075⟩⟩,⟨⟨(R u36 Z159 36),Z1336,(R u80 Z2474 80),Z3519⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R Z1577 u15 15) u63 63),(R (R Z2697 u100 100) u124 124),Z3823⟩,⟨Z941,(R u37 Z1879 37),Z2887,Z4003⟩,⟨Z1129,(R u57 Z2080 57),Z3206,(R Z4122 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z1437,Z2588,Z3604⟩,⟨(R u80 (R u79 Z752 79) 80),(R u80 Z1652 80),Z2767,(R Z3907 u106 106)⟩,⟨Z989,(R u37 Z1908 37),(R u57 Z2928 57),Z4032⟩,⟨(R u85 Z1171 85),(R Z2218 u111 111),(R u127 Z3300 127),Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1189,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3317⟩,⟨(R u1 Z414 1),(R u21 Z1449 21),Z2593,Z3612⟩,⟨(R u80 (R u79 Z806 79) 80),(R u101 (R u65 Z1704 65) 101),Z2777,Z3913⟩,⟨Z1002,(R u101 Z1933 101),(R u121 Z2933 121),Z4040⟩⟩,⟨⟨(R u1 Z45 1),Z1221,Z2341,Z3415⟩,⟨(R Z481 u14 14),Z1511,Z2644,Z3690⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1772 36),Z2812,Z3935⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u127 (R u121 Z3036 121) 127),(R Z4060 u91 91)⟩⟩,⟨⟨(R u65 Z129 65),Z1288,Z2383,Z3491⟩,⟨(R Z534 u15 15),Z1541,(R u60 (R u36 Z2661 36) 60),Z3773⟩,⟨Z921,(R u36 Z1825 36),Z2859,(R Z3957 u14 14)⟩,⟨(R u21 Z1081 21),Z2035,Z3168,Z4088⟩⟩,⟨⟨Z175,Z1352,(R Z2511 u33 33),Z3545⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u127 (R u79 Z1589 79) 127),(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨Z946,(R u101 Z1891 101),Z2906,(R Z4018 u91 91)⟩,⟨(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u127 (R Z3258 u111 111) 127),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4158,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1195,(R u37 Z2281 37),Z3322⟩,⟨(R Z429 u137 137),(R u21 Z1461 21),Z2613,Z3642⟩,⟨(R u80 (R u79 Z810 79) 80),(R u36 Z1726 36),Z2792,Z3920⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1938 101),(R u121 Z2937 121),Z4044⟩⟩,⟨⟨(R u65 Z69 65),Z1227,(R Z2354 u14 14),Z3422⟩,⟨Z497,(R Z1521 u14 14),(R u60 Z2649 60),Z3745⟩,⟨Z883,Z1782,(R Z2830 u63 63),(R Z3943 u14 14)⟩,⟨(R u21 Z1057 21),(R u36 Z2016 36),(R u57 Z3111 57),(R Z4068 u106 106)⟩⟩,⟨⟨Z149,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2408 u15 15) u63 63),Z3498⟩,⟨(R u79 Z543 79),Z1545,(R u60 Z2665 60),Z3813⟩,⟨Z925,(R u36 Z1834 36),Z2872,(R Z3985 u91 91)⟩,⟨(R u85 Z1104 85),Z2057,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z4114 u106 106)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2548,Z3557⟩,⟨(R u79 Z647 79),Z1608,(R u101 (R u85 Z2742 85) 101),(R Z3896 u14 14)⟩,⟨Z959,(R u101 Z1896 101),Z2910,Z4024⟩,⟨(R Z1154 u151 151),Z2170,(R u127 (R Z3262 u111 111) 127),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1201,(R u37 Z2290 37),Z3327⟩,⟨Z462,(R u85 Z1475 85),(R (R Z2619 u59 59) u179 179),Z3651⟩,⟨(R u80 Z814 80),Z1732,Z2796,Z3925⟩,⟨Z1031,(R u37 Z1959 37),(R u121 Z2941 121),(R Z4050 u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1242 57),Z2369,Z3428⟩,⟨Z515,Z1527,(R u36 Z2653 36),Z3752⟩,⟨Z898,Z1808,Z2839,(R Z3948 u14 14)⟩,⟨(R u85 Z1066 85),(R u36 Z2022 36),(R u127 (R u121 Z3132 121) 127),Z4072⟩⟩,⟨⟨(R u36 Z156 36),Z1317,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3505⟩,⟨(R u79 Z556 79),Z1558,Z2677,Z3818⟩,⟨(R Z930 u81 81),(R (R (R u36 Z1844 36) u44 44) u164 164),(R Z2882 u184 184),Z3997⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),Z3199,(R Z4118 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z1431,(R (R Z2563 u58 58) u178 178),Z3601⟩,⟨(R u79 Z660 79),(R (R (R Z1630 u16 16) u64 64) u160 160),Z2764,(R Z3902 u91 91)⟩,⟨Z972,Z1905,(R u57 Z2925 57),Z4028⟩,⟨(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u127 Z3294 127),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1215,Z2330,Z3375⟩,⟨Z474,Z1500,Z2632,Z3666⟩,⟨(R u80 Z818 80),(R (R Z1762 u100 100) u106 106),Z2802,Z3931⟩,⟨Z1039,(R u37 Z1970 37),(R u121 Z2945 121),(R Z4056 u91 91)⟩⟩,⟨⟨(R u1 Z103 1),Z1256,(R Z2377 u106 106),Z3447⟩,⟨Z522,Z1536,(R u36 Z2657 36),Z3756⟩,⟨Z904,(R Z1814 u100 100),(R u127 Z2849 127),(R Z3953 u14 14)⟩,⟨Z1076,(R u36 Z2028 36),(R u127 (R u121 Z3144 121) 127),Z4077⟩⟩,⟨⟨(R u36 Z160 36),Z1337,(R u80 Z2480 80),Z3521⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1578 u15 15) u63 63),(R (R Z2698 u100 100) u124 124),Z3824⟩,⟨Z942,(R u37 Z1885 37),Z2888,Z4006⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),Z3207,Z4124⟩⟩,⟨⟨Z372,(R (R Z1443 u91 91) u124 124),Z2589,Z3606⟩,⟨(R u80 (R u79 Z753 79) 80),Z1654,Z2768,Z3908⟩,⟨Z990,(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4034 u91 91)⟩,⟨Z1180,(R Z2219 u111 111),Z3304,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4152,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1191,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3318⟩,⟨(R u1 Z415 1),(R u21 Z1452 21),Z2594,Z3613⟩,⟨(R u80 (R u79 Z807 79) 80),Z1712,Z2778,Z3914⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1934 101),(R u121 Z2934 121),Z4041⟩⟩,⟨⟨(R u65 Z63 65),Z1223,Z2343,Z3417⟩,⟨(R Z484 u14 14),Z1513,Z2645,Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1773 36),Z2813,Z3936⟩,⟨(R u21 Z1048 21),(R u101 Z1987 101),(R u127 (R u121 Z3037 121) 127),(R Z4061 u91 91)⟩⟩,⟨⟨(R u65 Z130 65),Z1294,Z2387,Z3493⟩,⟨(R Z538 u15 15),Z1542,(R u60 Z2662 60),Z3774⟩,⟨Z922,(R u36 Z1828 36),Z2862,(R Z3959 u14 14)⟩,⟨(R u21 Z1083 21),Z2045,Z3178,Z4090⟩⟩,⟨⟨Z179,Z1353,(R u121 Z2516 121),Z3546⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u127 (R u79 Z1595 79) 127),(R u37 (R u21 Z2719 21) 37),Z3871⟩,⟨Z954,(R u101 Z1892 101),Z2907,Z4019⟩,⟨(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u127 Z3259 127),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4159,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1197,(R u37 Z2284 37),Z3323⟩,⟨(R u65 Z437 65),(R u21 Z1462 21),(R (R Z2615 u59 59) u179 179),Z3644⟩,⟨(R u80 (R u79 Z811 79) 80),(R u36 Z1727 36),Z2793,Z3922⟩,⟨Z1019,(R u101 Z1939 101),(R u121 Z2938 121),Z4045⟩⟩,⟨⟨(R u65 Z70 65),Z1232,Z2358,Z3424⟩,⟨Z499,(R Z1524 u14 14),(R u36 Z2650 36),Z3746⟩,⟨Z894,Z1784,(R Z2832 u63 63),(R Z3944 u14 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2017 36),(R u57 Z3112 57),Z4069⟩⟩,⟨⟨(R u36 Z150 36),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3500⟩,⟨(R u79 Z545 79),Z1546,(R u36 Z2666 36),Z3814⟩,⟨Z926,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2875,Z3987⟩,⟨(R u85 Z1105 85),(R Z2060 u100 100),(R (R Z3183 u58 58) u190 190),(R Z4115 u106 106)⟩⟩,⟨⟨Z287,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2551,Z3559⟩,⟨(R u79 Z648 79),(R (R (R Z1627 u16 16) u28 28) u160 160),(R u101 (R u85 Z2745 85) 101),Z3898⟩,⟨Z962,(R u101 Z1898 101),Z2911,Z4025⟩,⟨(R u85 Z1156 85),Z2188,(R u127 (R Z3263 u111 111) 127),Z4135⟩⟩⟩,⟨⟨⟨Z35,Z1202,(R Z2299 u173 173),Z3328⟩,⟨Z463,(R u85 Z1482 85),(R (R Z2620 u59 59) u179 179),Z3661⟩,⟨(R u80 Z815 80),(R Z1737 u33 33),Z2797,Z3927⟩,⟨Z1036,(R u37 Z1960 37),(R u121 Z2942 121),(R Z4052 u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1245 57),Z2370,Z3430⟩,⟨Z516,Z1530,Z2654,Z3753⟩,⟨Z899,Z1809,(R u127 Z2840 127),(R (R Z3950 u14 14) u106 106)⟩,⟨(R u85 Z1068 85),(R u36 Z2023 36),(R u121 Z3137 121),Z4073⟩⟩,⟨⟨(R u36 Z157 36),Z1322,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3506⟩,⟨Z565,(R Z1575 u63 63),Z2680,Z3820⟩,⟨(R Z932 u81 81),(R u37 Z1873 37),(R (R Z2884 u64 64) u184 184),Z3999⟩,⟨(R u85 Z1111 85),(R u57 Z2074 57),Z3204,(R Z4119 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z1432,(R (R Z2565 u58 58) u178 178),Z3602⟩,⟨(R u80 Z713 80),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2765,Z3903⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1906 37),(R u57 Z2926 57),Z4029⟩,⟨(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3298 127),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1217,Z2332,Z3376⟩,⟨Z475,Z1501,Z2639,Z3668⟩,⟨(R u80 Z819 80),Z1765,Z2803,Z3932⟩,⟨Z1040,(R u37 Z1971 37),(R u121 Z2977 121),(R Z4057 u91 91)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R Z2378 u106 106),Z3449⟩,⟨Z528,Z1537,(R u60 Z2658 60),Z3757⟩,⟨Z906,(R u36 Z1819 36),(R u127 Z2850 127),(R Z3954 u14 14)⟩,⟨(R u21 Z1077 21),(R u36 Z2029 36),Z3158,(R Z4082 u106 106)⟩⟩,⟨⟨(R u36 Z161 36),Z1338,(R Z2482 u111 111),Z3522⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u63 63),(R (R Z2699 u100 100) u124 124),Z3825⟩,⟨Z943,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2890,Z4009⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),Z3208,Z4125⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R (R Z1444 u91 91) u124 124),Z2590,Z3608⟩,⟨(R u80 (R u79 Z756 79) 80),(R u101 (R u65 Z1692 65) 101),Z2770,Z3909⟩,⟨Z992,(R u37 Z1911 37),(R u121 Z2930 121),Z4035⟩,⟨Z1182,(R Z2221 u111 111),Z3305,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
