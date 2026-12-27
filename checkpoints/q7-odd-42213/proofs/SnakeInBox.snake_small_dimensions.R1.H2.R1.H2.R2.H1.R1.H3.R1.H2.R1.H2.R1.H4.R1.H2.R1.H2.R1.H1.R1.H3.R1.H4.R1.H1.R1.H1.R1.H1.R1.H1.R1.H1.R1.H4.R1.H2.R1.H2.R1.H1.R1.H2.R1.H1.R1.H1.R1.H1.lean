import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416605713) (lf 1744981) (lf 140204511707358)) (node (lf 5301739535) (lf 68723570860061) (lf 6510338139) (lf 3318163)) (node (lf 1543675913) (lf 581699) (lf 495453140528414790) (lf 1376323)) (node (lf 11342766215) (lf 1679437) (lf 140203773452463) (lf 139652204838996))) (node (node (lf 4630683653) (lf 12953460881) (lf 51682885648406) (lf 3277077)) (node (lf 1812127763) (lf 103916399665309) (lf 140202833862875) (lf 9663963152)) (node (lf 414364153013288980) (lf 125908377247941) (lf 8121032805) (lf 117659824472116)) (node (lf 368675) (lf 6376005711) (lf 811091) (lf 126459138850916))) (node (node (lf 2617434119) (lf 32988906012692) (lf 136903762043093) (lf 3326251)) (node (lf 1946329093) (lf 1564735) (lf 123710025113761) (lf 10469269532)) (node (lf 106113677893777) (lf 127008023109831) (lf 1007723) (lf 12885778496)) (node (lf 7315234853) (lf 16040714383) (lf 2056315) (lf 17047576702))) (node (node (lf 73733) (lf 4228358203) (lf 68725718605909) (lf 3342663)) (node (lf 117110136283269) (lf 1581121) (lf 486445941139456068) (lf 12080021539)) (node (lf 99517413531813) (lf 57179302821896) (lf 139104127590605) (lf 1925187)) (node (lf 7449485359) (lf 15101206673) (lf 68727664902236) (lf 7449485359)))) (node (node (node (lf 1106053) (lf 106114751783057) (lf 50583239802900) (lf 1148555359906676926)) (node (lf 113261375774854) (lf 35738221912093) (lf 69825498701903) (lf 3244397)) (node (lf 180232) (lf 1630403) (lf 495452590436827174) (lf 15033761888)) (node (lf 15503581351) (lf 6241755205) (lf 16040927441) (lf 14362173526))) (node (node (lf 11074084997) (lf 11289668610479358230546) (lf 119311441748119) (lf 3227941)) (node (lf 12013707411) (lf 106115557138589) (lf 140202699612375) (lf 9664225296)) (node (lf 88521223348365) (lf 954875284410613892) (lf 16712016103) (lf 12080472116)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 2056419) (lf 138553766936676))) (node (node (lf 10134560903) (lf 103366241173668) (lf 136354006221012) (lf 3227955)) (node (lf 5704425477) (lf 69823350956079) (lf 123709957996704) (lf 10469531676)) (node (lf 105563922071696) (lf 1035941177349128326) (lf 2056427) (lf 139650862661696)) (node (lf 15906250925) (lf 5436465169) (lf 8523833435) (lf 15906250925))) (node (node (lf 79174032212100) (lf 12819341499) (lf 68725987057741) (lf 3260747)) (node (lf 954862087049461892) (lf 4362567728) (lf 486445941139210276) (lf 14227767331)) (node (lf 125906229469349) (lf 745549) (lf 69826438291535) (lf 16912449603)) (node (lf 11879702695) (lf 6107603027) (lf 16980590828) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 97318390276241) (lf 118761551708356) (lf 3227907)) (node (lf 7674566190327676371080) (lf 68723570810909) (lf 6376087639) (lf 3244399)) (node (lf 120407060603027) (lf 5704884293) (lf 1071984270166999206) (lf 1925288)) (node (lf 128104447402149) (lf 14027432133) (lf 130857723297968) (lf 139652339056726))) (node (node (lf 13221601413) (lf 1532083) (lf 118211661586583) (lf 3227943)) (node (lf 14161207443) (lf 139101174472861) (lf 1843297) (lf 123154966773776)) (node (lf 846764701413228684) (lf 6912860231) (lf 15638241449) (lf 139650057355316)) (node (lf 1532079) (lf 14027448519) (lf 1859763) (lf 136354877866086))) (node (node (lf 11208351879) (lf 103366241058964) (lf 6376104027) (lf 3277117)) (node (lf 46732801122309) (lf 12953575611) (lf 6913040483) (lf 123155772080156)) (node (lf 319523) (lf 4765294601) (lf 13429720636300764741676) (lf 14362894422)) (node (lf 12684992653) (lf 6510223377) (lf 16980598971) (lf 12684992653))) (node (node (lf 95118293082253) (lf 12819325083) (lf 51132995575837) (lf 3211601)) (node (lf 5838659603) (lf 869299194305052832) (lf 130307497435301) (lf 15435874339)) (node (lf 125906229436549) (lf 1679555) (lf 13503584176538449985582) (lf 117661971955796)) (node (lf 12819226791) (lf 102157552558725185994768402) (lf 16980476092) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 11879686289) (lf 118761551593620) (lf 3326211)) (node (lf 7674638256168252833928) (lf 95509714816837451367415836) (lf 8523604055) (lf 3252619)) (node (lf 119857237680274) (lf 6778560517) (lf 1908841) (lf 105565196386356)) (node (lf 8560081976655523119240) (lf 15906480269) (lf 129757943038128) (lf 15772418144))) (node (node (lf 1105927) (lf 33538661834773) (lf 972895731106496662) (lf 3195179)) (node (lf 1946329107) (lf 139100905906333) (lf 6510329948) (lf 15771762704)) (node (lf 51678791516174) (lf 6912794631) (lf 1925227) (lf 117660629778496)) (node (lf 4094042157) (lf 16040714439) (lf 16712007896) (lf 16644923512))) (node (node (lf 13356032135) (lf 12752142486) (lf 1126021967331868826) (lf 3293509)) (node (lf 117110136283283) (lf 140200686117039) (lf 1876069) (lf 136349911810076)) (node (lf 55528894341157) (lf 5436383241) (lf 15906676909) (lf 15302418532)) (node (lf 1433647) (lf 14027448465) (lf 2072701) (lf 1433647))) (node (node (lf 112711552966797) (lf 35738222026805) (lf 105181121517887267174711324) (lf 3244381)) (node (lf 5838659591) (lf 106115624206496) (lf 1062975421309026468) (lf 16912449571)) (node (lf 1368103) (lf 1794255) (lf 17114718415) (lf 14227955796)) (node (lf 16040583343) (lf 14698602707) (lf 69827176415294) (lf 16040583343))))) (node (node (node (node (lf 548871) (lf 1369121227842879504) (lf 51132995624981) (lf 140204511707326)) (node (lf 9961593105863934074886) (lf 35738221977645) (lf 53332690001999) (lf 3342687)) (node (lf 1476558856) (lf 680003) (lf 495453140528414758) (lf 1597608)) (node (lf 15503532199) (lf 5436448837) (lf 9372022478413690945710) (lf 123159664394326))) (node (node (lf 4630814725) (lf 1466419) (lf 47834259308566) (lf 3293467)) (node (lf 3422740499) (lf 139100906021045) (lf 123710025162959) (lf 11275468816)) (node (lf 414364153013239820) (lf 117111747289221) (lf 15638257893) (lf 123157382692916)) (node (lf 483373) (lf 7449747535) (lf 811059) (lf 15301697636))) (node (node (lf 4764917767) (lf 29140413874196) (lf 136904298930391) (lf 3178801)) (node (lf 3557007381) (lf 4362592315) (lf 123709958062288) (lf 11275567132)) (node (lf 123705863938193) (lf 118211393151111) (lf 1941739) (lf 15772155968)) (node (lf 7315365933) (lf 8781650092566125265038) (lf 8523849851) (lf 138555109113976))) (node (node (lf 139273) (lf 4094124083) (lf 53332555767885) (lf 3162443)) (node (lf 810733704834072708) (lf 35738289143856) (lf 486445941139456036) (lf 12885426211)) (node (lf 95119098552453) (lf 57179973926920) (lf 139104127590573) (lf 1597547)) (node (lf 4228243495) (lf 1008921229322190992) (lf 68727664902204) (lf 4228243495)))) (node (node (node (lf 1204357) (lf 12953460911) (lf 46734747664404) (lf 3162371)) (node (lf 1187857) (lf 68723839311917) (lf 6510338127) (lf 3309933)) (node (lf 163848) (lf 1728707) (lf 128108608413863) (lf 15302197348)) (node (lf 15503515783) (lf 7315497029) (lf 15906709713) (lf 15772336214))) (node (node (lf 13221568645) (lf 1482931) (lf 122610110881991) (lf 3309861)) (node (lf 14161191059) (lf 139101174472885) (lf 140202699579599) (lf 13087408144)) (node (lf 103914654638229) (lf 1026932878448541828) (lf 15638257833) (lf 15772057652)) (node (lf 1433773) (lf 7449862223) (lf 2056403) (lf 139653278580836))) (node (node (lf 11208302727) (lf 103366241173652) (lf 136354476007638) (lf 3277107)) (node (lf 5704687637) (lf 8523358271) (lf 1013431976446263456) (lf 13087506460)) (node (lf 123156108116112) (lf 1035945575395639430) (lf 1941613) (lf 14227767363)) (node (lf 12684992677) (lf 53331750412305) (lf 8523833403) (lf 12684992677))) (node (node (lf 92368171745412) (lf 12685107379) (lf 53332555702301) (lf 3293515)) (node (lf 954862087519248516) (lf 106115691421873) (lf 125909316706469) (lf 14362001443)) (node (lf 125905424130181) (lf 647235) (lf 69826438291503) (lf 16913031292)) (node (lf 12819243183) (lf 5704933395) (lf 139105000063164) (lf 12819243183)))) (node (node (node (lf 1597587) (lf 11879686313) (lf 118761551708308) (lf 3252619)) (node (lf 7674638247921714299016) (lf 68723570745373) (lf 8523604059) (lf 3285391)) (node (lf 120409073885339) (lf 6778626117) (lf 1044962122311188646) (lf 16644374648)) (node (lf 128104984289445) (lf 15906513101) (lf 1071986469257216176) (lf 125359358771296))) (node (node (lf 11074183301) (lf 1466515) (lf 122609976533143) (lf 3309863)) (node (lf 12013756563) (lf 103915996946589) (lf 53332690051153) (lf 125353990062096)) (node (lf 846763051944411276) (lf 5302181895) (lf 136904835899561) (lf 12885450816)) (node (lf 128655344124076) (lf 14966989007) (lf 1728691) (lf 138553901154406))) (node (node (lf 13355835527) (lf 12819259543) (lf 6241869907) (lf 3350935)) (node (lf 83418980840616371454885892) (lf 140200686117051) (lf 106993846205060452603936802) (lf 125354795368476)) (node (lf 417827) (lf 7047094343) (lf 13429788191944845393964) (lf 15033172035)) (node (lf 15906349229) (lf 12396644407632502292496) (lf 17114816731) (lf 15906349229))) (node (node (lf 112710479126669) (lf 16845889723) (lf 68725718556701) (lf 3293521)) (node (lf 188423) (lf 106115624304816) (lf 1062977070778040516) (lf 876579)) (node (lf 810742502202318980) (lf 1794253) (lf 17114718439) (lf 123159530176596)) (node (lf 11745419407) (lf 14430150867) (lf 2089087) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 1761367) (lf 3350935)) (node (lf 1204243) (lf 106115557187765) (lf 8523604047) (lf 3187075)) (node (lf 119859250954395) (lf 55531042086981) (lf 66527500755045) (lf 12080144436)) (node (lf 1044928033423917192) (lf 1062963875027648652) (lf 1007715) (lf 136354475212896))) (node (node (lf 1543577607) (lf 29140480991253) (lf 999917878962077846) (lf 3244331)) (node (lf 3556941843) (lf 7084401006900703232156) (lf 6510329936) (lf 136349106503696)) (node (lf 51681207468054) (lf 56630687948871) (lf 893035) (lf 123158187999296)) (node (lf 3288702989) (lf 13893165199) (lf 2040040) (lf 16912449643))) (node (node (lf 1122313) (lf 11946737814) (lf 53332555817045) (lf 3342661)) (node (lf 99516339626117) (lf 17114325179) (lf 59930162520101) (lf 138548935098396)) (node (lf 55528894275589) (lf 7046995977) (lf 16980484301) (lf 15435874371)) (node (lf 3288719399) (lf 15101206733) (lf 68727732019293) (lf 3288719399))) (node (node (lf 918828891648401540) (lf 35738222026781) (lf 1826911) (lf 3277149)) (node (lf 14429642899) (lf 106115489988768) (lf 1062977070777794724) (lf 17046683683)) (node (lf 1324083581831888902) (lf 1925327) (lf 17114718383) (lf 15772319828)) (node (lf 16040452239) (lf 14430134419) (lf 69826371108926) (lf 16040452239))))) (node (node (node (node (lf 548883) (lf 106114751783081) (lf 51132995510293) (lf 140204511576254)) (node (lf 96216999387271) (lf 35738221977629) (lf 69825498701911) (lf 3309923)) (node (lf 180244) (lf 811075) (lf 468430992672604198) (lf 14228455508)) (node (lf 127004935774343) (lf 6241787981) (lf 16040960209) (lf 125358687682646))) (node (node (lf 9463472261) (lf 3959857203) (lf 51682885550102) (lf 3178789)) (node (lf 5570224147) (lf 139100906021021) (lf 140202833862871) (lf 98965710602256)) (node (lf 88521223397525) (lf 125907840311429) (lf 136904835916005) (lf 125356405981236)) (node (lf 876591) (lf 6375989319) (lf 679987) (lf 15772450916))) (node (node (lf 4765048839) (lf 32988905898004) (lf 136904298930389) (lf 3211569)) (node (lf 5704491029) (lf 69823350956091) (lf 1013431976446263456) (lf 98966515908636)) (node (lf 123708011454621) (lf 127008023044231) (lf 1958123) (lf 136352327729216)) (node (lf 11879686309) (lf 1712209) (lf 8389615707) (lf 139654620758136))) (node (node (lf 92918464454791) (lf 4228341811) (lf 68725987057749) (lf 3195211)) (node (lf 954848892909928580) (lf 4362584124) (lf 468429893160960036) (lf 548899)) (node (lf 125905692598437) (lf 57179973910536) (lf 9298226494919463764140) (lf 16643981379)) (node (lf 7449468967) (lf 1728595) (lf 68727664771132) (lf 7449468967)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 50583239688212) (lf 3187075)) (node (lf 44533509398537) (lf 68723839311901) (lf 8523620447) (lf 3342701)) (node (lf 10404369013426366930962) (lf 1859779) (lf 131407143297191) (lf 15436415078)) (node (lf 1035923583082487942) (lf 7315628109) (lf 15906513073) (lf 136353804124246))) (node (node (lf 10000375941) (lf 12550840499) (lf 122610110881943) (lf 3326245)) (node (lf 10403111059) (lf 106115557073053) (lf 1008928926708973774) (lf 116557896908816)) (node (lf 720662262378037388) (lf 1630279) (lf 136904835915945) (lf 136351522422836)) (node (lf 1532077) (lf 7449731087) (lf 2056371) (lf 15435915366))) (node (node (lf 13355786375) (lf 99517749035156) (lf 136354476007636) (lf 3309875)) (node (lf 29139004465157) (lf 8523341883) (lf 123709555343520) (lf 116558702215196)) (node (lf 123158188531868) (lf 5436399685) (lf 68726792429645) (lf 14228676692)) (node (lf 11611185293) (lf 6510223437) (lf 17114833147) (lf 11611185293))) (node (node (lf 86321394720901) (lf 12685107355) (lf 68725987057693) (lf 3342667)) (node (lf 1237015) (lf 106115691421857) (lf 130307766132933) (lf 15033172003)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 69826438094895) (lf 17046683715)) (node (lf 11879702671) (lf 6107619411) (lf 16980590780) (lf 11879702671)))) (node (node (node (lf 106662426886276) (lf 106114751766673) (lf 972894631594852500) (lf 3260675)) (node (lf 7674638256168252850316) (lf 95507501207548606221221916) (lf 69825364418639) (lf 3309935)) (node (lf 120409073868947) (lf 6778691653) (lf 1071984270166769830) (lf 16912810108)) (node (lf 792726454291169416) (lf 15906480325) (lf 130857723101360) (lf 126458870415456))) (node (node (lf 13221666949) (lf 12550824083) (lf 999917878962176198) (lf 3326247)) (node (lf 7748434236364146507923) (lf 139100905971885) (lf 53332622934096) (lf 126453501706256)) (node (lf 846764701413179532) (lf 6912925767) (lf 16712016041) (lf 13087801408)) (node (lf 1417261) (lf 16040730831) (lf 137454121795762) (lf 139653412798566))) (node (node (lf 11208417415) (lf 12819161239) (lf 8255152219) (lf 3178821)) (node (lf 99516339626131) (lf 12953575599) (lf 15504023779) (lf 126454307012636)) (node (lf 811043) (lf 5436399625) (lf 16980484325) (lf 15033983072)) (node (lf 15906218125) (lf 15101206735) (lf 17114816699) (lf 15906218125))) (node (node (lf 112710479093893) (lf 9224227824150620029082) (lf 105180088500219139439820828) (lf 3277139)) (node (lf 712727) (lf 106115624304800) (lf 1062977070778040484) (lf 1925155)) (node (lf 1026915284316102788) (lf 1925325) (lf 16040911055) (lf 125358553464916)) (node (lf 16040452263) (lf 14698586323) (lf 69827176546398) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 12953460905) (lf 52232641372183) (lf 3293455)) (node (lf 1543675923) (lf 106115557187741) (lf 105785658228184424664186958) (lf 3219847)) (node (lf 119859250946194) (lf 55531042021381) (lf 7047274597) (lf 13087703092)) (node (lf 1044931881915957384) (lf 1695823) (lf 1007699) (lf 138553498501216))) (node (node (lf 2617319431) (lf 33538661720085) (lf 999917328870719638) (lf 3260715)) (node (lf 5704425491) (lf 9298023808194401632412) (lf 6510313552) (lf 138548129792016)) (node (lf 51681207468046) (lf 56630687883271) (lf 909419) (lf 125357211287616)) (node (lf 7315267629) (lf 16040845519) (lf 2040024) (lf 16913358972))) (node (node (lf 1140924423) (lf 12752044182) (lf 68725987057755) (lf 3211591)) (node (lf 117108525670533) (lf 17114325167) (lf 55531981545509) (lf 139648446742556)) (node (lf 10773132750418740527108) (lf 7047094281) (lf 16980484269) (lf 15436636262)) (node (lf 4228259887) (lf 123709085556881) (lf 68727731888189) (lf 4228259887))) (node (node (lf 918828892453707908) (lf 68723839311931) (lf 53332690034775) (lf 3293533)) (node (lf 14429642887) (lf 1597507) (lf 1892455) (lf 12080971828)) (node (lf 11745435815) (lf 1794243) (lf 16040714415) (lf 136353669906516)) (node (lf 1450033) (lf 14698569875) (lf 140204578693311) (lf 1450033))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702697) (lf 50583239802948) (lf 140203706269886)) (node (lf 113809185431687) (lf 68723839311925) (lf 6510338135) (lf 3178861)) (node (lf 1476558856) (lf 1614019) (lf 495453140528185382) (lf 14362673238)) (node (lf 11745419399) (lf 7315529805) (lf 16040960177) (lf 126458199326806))) (node (node (lf 10000343173) (lf 3557187603) (lf 122610110882003) (lf 3195173)) (node (lf 10134659219) (lf 106115557138605) (lf 140202833862863) (lf 105562780467216)) (node (lf 103914654638235) (lf 125908377182341) (lf 128108608659625) (lf 126455917625396)) (node (lf 876603) (lf 7449731143) (lf 67076786634802) (lf 136354743648356))) (node (node (lf 9597689991) (lf 103915996881045) (lf 123159866687700) (lf 3244337)) (node (lf 3556941829) (lf 4362592303) (lf 123709958062240) (lf 105563585773596)) (node (lf 123708011454609) (lf 963883583311200390) (lf 1925347) (lf 138551351017536)) (node (lf 12685025453) (lf 6510223439) (lf 8389615675) (lf 139654889193596))) (node (node (lf 92918464454789) (lf 4228341787) (lf 53332555767837) (lf 3244363)) (node (lf 954862087519248530) (lf 4362584112) (lf 486444291670442020) (lf 1597475)) (node (lf 99517145063557) (lf 647245) (lf 1957999) (lf 16644595832)) (node (lf 7449600047) (lf 5839167571) (lf 68726725247036) (lf 7449600047)))) (node (node (node (lf 1204359) (lf 106114751766697) (lf 119311307415701) (lf 3195139)) (node (lf 6493974569610265067656) (lf 68723570810925) (lf 69825364451415) (lf 3211631)) (node (lf 102814874558611) (lf 1613893) (lf 1071984270166999238) (lf 1376363)) (node (lf 97318121824421) (lf 7315496973) (lf 130857723298000) (lf 138552827412566))) (node (node (lf 11074117765) (lf 12148170899) (lf 119311441649815) (lf 3211559)) (node (lf 12013723795) (lf 139101174472877) (lf 1144037465621479630) (lf 117657408552976)) (node (lf 846764701413228692) (lf 5839118407) (lf 16712016101) (lf 138550545711156)) (node (lf 1925293) (lf 4058707078566841466894) (lf 1859795) (lf 15772467302))) (node (node (lf 10134610055) (lf 846776247694688404) (lf 1794139) (lf 3178813)) (node (lf 46732801187861) (lf 8523341871) (lf 1859683) (lf 117658213859356)) (node (lf 303139) (lf 7047012421) (lf 68726792429613) (lf 14362001475)) (node (lf 15906218149) (lf 53331750395921) (lf 16980599003) (lf 15906218149))) (node (node (lf 112709673787525) (lf 16845873339) (lf 68725718556749) (lf 3178833)) (node (lf 188435) (lf 106115691323553) (lf 128108474179749) (lf 15301640227)) (node (lf 125906229502117) (lf 1695949) (lf 13503516619794991923246) (lf 17047249022)) (node (lf 16040468655) (lf 5839151123) (lf 139105000063164) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 12953460909) (lf 117112082825364) (lf 3293443)) (node (lf 7674638256168252850312) (lf 95509714830349899919622172) (lf 6376054863) (lf 3342703)) (node (lf 102265051635858) (lf 5704818693) (lf 1071983720075411622) (lf 17047027838)) (node (lf 1044931881915957412) (lf 13758931085) (lf 130857454665904) (lf 15033262176))) (node (node (lf 13221798021) (lf 1482805) (lf 999917878962176150) (lf 3162411)) (node (lf 1220629) (lf 139100905971869) (lf 53332622934096) (lf 9664552976)) (node (lf 6375858199) (lf 5839052807) (lf 1117020816129425576) (lf 116561118134336)) (node (lf 3288703013) (lf 14966972615) (lf 2039929) (lf 16643981419))) (node (node (lf 13355901063) (lf 12752142502) (lf 6376087635) (lf 3227973)) (node (lf 117108525670547) (lf 17114341567) (lf 1053968771944571074) (lf 10469859356)) (node (lf 1351717) (lf 7047012361) (lf 15906676941) (lf 15301640259)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 16846119099) (lf 8707709976289488437388))) (node (node (lf 112711552835717) (lf 1548349) (lf 105181121531399715726917660) (lf 3178845)) (node (lf 5838659591) (lf 869299194305052832) (lf 1044961022799544484) (lf 16643981347)) (node (lf 1026919682631049348) (lf 1695939) (lf 16040911023) (lf 126458065109076)) (node (lf 12819226767) (lf 14295916691) (lf 69827176546366) (lf 12819226767)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 51682885648454) (lf 3326223)) (node (lf 1812111379) (lf 139101174472891) (lf 123710025195735) (lf 85771570872336)) (node (lf 1286173) (lf 97926681115943859833552900) (lf 8121032807) (lf 116560312827956)) (node (lf 1044931881915941000) (lf 5436465223) (lf 1007667) (lf 139653010145376))) (node (node (lf 4764803079) (lf 32988906012708) (lf 123709622509781) (lf 3309867)) (node (lf 46732801122323) (lf 9298010295745849426076) (lf 123710025179297) (lf 139647641436176)) (node (lf 51681207435278) (lf 98531217821735768159698950) (lf 876643) (lf 126456722931776)) (node (lf 4094009381) (lf 14966972559) (lf 16712007896) (lf 17046683755))) (node (node (lf 73735) (lf 104465551376534) (lf 53332555816989) (lf 3227975)) (node (lf 117110136348821) (lf 1144019871287689390) (lf 59930162274341) (lf 1376291)) (node (lf 10773348923200854310916) (lf 57179973926980) (lf 15906480301) (lf 876611)) (node (lf 3288719375) (lf 14027432081) (lf 68726792364093) (lf 3288719375))) (node (node (lf 1171471) (lf 68723570860085) (lf 69825498701915) (lf 3342685)) (node (lf 117657878806662) (lf 565315) (lf 61029808365639) (lf 12886278208)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 140203773452495) (lf 138552693194836)) (node (lf 35737416622097) (lf 8043744303020015894674) (lf 140203773386943) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4123e4c335083d 0xacc12847cb8196 0x9623e6c0db02da 0x59c12847cf8456) (w 0x170c2fc47d181b6 0x1f561f384208fa7 0x1f5e2f0859d080d 0xb4e16982d90365)) (q (w 0x10923ecc59d0bf1 0x32c12047db890e 0x1f7e2d885108fbb 0xdfc03e80870125) (w 0x1f862d58600810f 0x104c2aa80350655 0xfd42e785e90822 0x4d4136811c8fc7))) (q (q (w 0x1694210412d825a 0x1f9e2d584128fcb 0x17342f447e98bd2 0x1fb61f384088fd7) (w 0x9023f7c5c30bc9 0x3d43ed47f18186 0x1cbc2aa87248fb7 0x1fd626885008fe7)) (q (w 0x1faa3fbc5cd0bd9 0x1a7433247f98aaa 0x1ff62d084e48ff7 0x17d23ffc55509e5) (w 0x200e20f88018b3a 0x1e4a402c5cd0bd5 0x5840d948078a36 0x83e10781b29013)))) (q (q (q (w 0x17c2405c21d05f5 0x1a04335480d8aaa 0x203e0d4836d0c7e 0x20462a2857b0365) (w 0x92a409c18104b5 0x205e06c8815845e 0xea61d483ad1005 0x17b21d6c21d05e5)) (q (w 0x186c32048038556 0xfcc20946418352 0x206e11982589033 0x17b240ec5a309c9) (w 0x17440d9481f856e 0x208e16082e69043 0x6ca412c22b0495 0x1d9c00a4827838a))) (q (q (w 0x20a62ad85f08ecf 0x1452415c4850975 0xadc125482d8306 0x972418c0df105f) (w 0xb6c0d9483382fa 0x20de2a585f0906b 0x17e241cc3e70815 0x15542c7483b8b92)) (q (w 0x20fe2d9825a907b 0x102a420c5cf08b1 0x18fc0d448438b4a 0x21161dc85828c7f) (w 0x4461fe811108b1 0x10821fec21d05f1 0x11b409148478fb2 0x20be115882e8247))))) (q (q (q (q (w 0x212623682910bc9 0xbc2425c54b0b25 0x16d2426c1f103d2 0x1fec347484f8bae) (w 0x21462b787fb86da 0x1802429c2cb05cd 0x1a6430848558b9a 0x2166003863b10af)) (q (w 0x216e15182b50365 0x199a42ec2cb0fa5 0x215e1b6800710ae 0x138a404c8090499) (w 0x8ac126485f8b36 0x142e28585ba90c3 0x101a431c485083d 0xae40d94865862a))) (q (q (w 0x123425d42a5854a 0x186630d861890cf 0x101c30dc5a109c1 0x21ae11885b490d3) (w 0x21be1fc886d8bae 0x6ca40ac0d51029 0x36c41748718462 0x21d623d885c90e7)) (q (w 0x179243bc1570485 0xb4417a4879850e 0x21f61e884ba90f7 0xc5439e487f891a) (w 0x220e2ab84f29103 0x16441d8855f06fd 0x163a442c3090b2e 0x1594443c5970392)))) (q (q (q (w 0x17540d948898b1e 0x223614382e89117 0x422447c3b10b2d 0x152c2f1489181ea) (w 0x225607681089127 0x1a44bc0c50d89 0x1022308c6130c22 0xc5420646138b4a)) (q (w 0x8840a082fa9133 0x7c40f482f29137 0x184e3098242913b 0xd8244fc48d0971) (w 0xfe442748a1862a 0x228e18a8724909f 0x1782452c0ed0209 0xf142c948a78716))) (q (q (w 0x62443882589153 0x22b611582489157 0x8c4457c2730b69 0x22c60c481b31156) (w 0x262459c17f0365 0x21640d448b58436 0x22de0b788ac90b3 0xa1c065859f0481)) (q (w 0x1bfc37e887990f2 0x18ee31d81a89173 0x22ee204859d0bc1 0xdb245ec59b09c1) (w 0xa6c0d946678cce 0xacc15081b28537 0x22fe3a186c70543 0x15242d6826f1011)))))) (q (q (q (q (q (w 0x23062ce85e49013 0x16c08548c3880e 0x231e2aa84f4918b 0x92a464c8430485) (w 0xa403548cb8066 0x233e0e5824a919b 0x225a468c0cb0485 0x1c40eb48978196)) (q (w 0x235603186a291a7 0x102a46bc56309e9 0x167c2fc48d9861e 0x1834305800691b7) (w 0x1836065810a8c17 0x1fb246ec0b10b69 0x3d408248df88ce 0x238e19687da91c3))) (q (q (w 0x180a472c4670971 0x3b421248e785ae 0x23ae16087ce91d3 0x2342445c5491115) (w 0x12e2476c14f02a6 0x2dc08248ef88f6 0x180a479c0ed11e3 0x74c15d48f58b9a)) (q (w 0x23e6030810a91ef 0x12e247dc32709ed 0x31c08548fd890a 0x224e143889291ff) (w 0x1641a3c309068d 0x240e2cf85e49203 0x2ec08249058482 0x21262e18848920f)))) (q (q (q (w 0x1f4a484c3270831 0x2436165890b891a 0x1c5a487c0b7082d 0x16d2488c707090a) (w 0x1bfa489c3f70466 0x33c46f49158306 0x245e067824091bf 0x10da48cc287047d)) (q (w 0x121c25c491b87e6 0x247e0768422923b 0xa6a490c2771049 0x72c15e429b854e) (w 0x249614682e89247 0x1264493c2cb0bf1 0x165c1c985909253 0x7ce0f980889257))) (q (q (w 0x24b619a84990849 0x24be21185a10a01 0x16ea498c0a701c9 0x110c2de49338a5e) (w 0x24de10582f8926b 0x16ea49cc4450b79 0x6b416f493b8a52 0x2407f493d8356)) (q (w 0x128c21a493f8016 0x47415681329283 0x22b203bc1ad00ee 0x232e11581ad9196) (w 0x250e07d83fb0871 0x40a4a2c0fb0ecd 0x1294302494781da 0xab40d9494985ae))))) (q (q (q (q (w 0x85c0d9429d853a 0x2536440840a9297 0x253e02b805904b5 0x25462b4856b101d) (w 0x16fa4a9c5a10a09 0x135428849558a52 0x25660bc850292af 0xbe417d82d50539)) (q (w 0x6cc14e887a92b7 0x21ee4ad82170416 0x132a4aec20b0535 0x1332265c3d50946) (w 0x127c263495f87b6 0x258e16087d292c3 0x25963c784990f8d 0x259e0bc80ed04b5))) (q (q (w 0x93412582691245 0x17b42d6824a9247 0x252a4b4c40b016e 0xbd417d82d105aa) (w 0x25ae0c482569297 0x6ca4b6c3350849 0xb5c12b496f85a2 0x25ce21f891a92e3)) (q (w 0x17aa4bac5670a1d 0x12643e949778aaa 0x25ee19a842292f3 0x144a413c1eb104d) (w 0x12643ea497d809a 0x26062d8824892ff 0x9324c1c5730c01 0x186400349858b62)))) (q (q (q (w 0x261e252843a8c33 0x262626a85230a25 0xa6a4c5c18b04b5 0x263617d82f905aa) (w 0x6324c7c26905bd 0x180c12b857b0ae6 0x20d616e88349323 0x95a4c9c1710499)) (q (w 0xb74301899583ea 0x7c412d49978b9a 0x6cc0f8c22b0f9e 0x134428149998ba2) (w 0x1f3c0f8898e9337 0x233e467824c931f 0x16d24cec2c104b9 0xb0412b499f84de))) (q (q (w 0x268e41a87ce9343 0x14124d2c3e10131 0x26a619a89a789a2 0x92a4d5c5c31251) (w 0x1f3a4c7c22b131e 0x265c42d49ad85ae 0x222c30149978456 0x26c602a8256935f)) (q (w 0xa7c0d982d5126d 0xa7c0d94937855e 0xcb44ba49b3855e 0x6ac0d882be92eb) (w 0x26cc0f788f4857f 0x26de2d68602936b 0x17da4dcc4d50a1d 0x15ec44549bb8b86))))))) (q (q (q (q (q (q (w 0x1b524dec6070c0a 0x18124dfc7b3051a 0x25744a549c18582 0x16a427c495d931a) (w 0xc543d4498d8bd2 0xbc0e681749387 0x14602881f2938b 0xd220f9c5450b05)) (q (w 0xc3426b43498612 0xffe18583fe89af 0xcaa194c3070651 0xc241a5432b860e) (w 0x15962a185648697 0x154a2c1c5451089 0x14ec2a845538a76 0x5ee0a8817a8aa3))) (q (q (w 0xfc2114c1530451 0xbfc18f43f18606 0xcfe180833e863f 0x15c20aec14f02b9) (w 0x14f42b745718a7a 0x134e29f84d28adf 0x26a20afc14f02bd 0x3d449648458a3a)) (q (w 0x22160d78884925b 0xea23f1c37d0fc5 0x11b425c43a9892a 0x1de1b980769353) (w 0x21a4a8c53d12a1 0x185c00340878022 0x183e30780068c2f 0x6a2003c615000d)))) (q (q (q (w 0x18e40d446158c6e 0x6a631e81a88c6f 0x8a231cc6490451 0x1934114463d8c96) (w 0x1926331836c8453 0xdb2325c66506d9 0x19ac1b6464d8cd2 0xdb6336836c8cc7)) (q (w 0x134a1f8c67507e1 0x1a6c30a44d38d0a 0x192634d86488c2b 0x183a313c69d0c4d) (w 0x1a7431b460f8d3a 0x192e34e864a8c6f 0x18c2314c6990c51 0x1a6432b46318d32))) (q (q (w 0x197e34c865e8caf 0x1a31cc6990c71 0x1a4c0d440078d26 0x1936349864c8353) (w 0x188a30ec6810c39 0x1a0432c46238d02 0x199634086728cb3 0x185a334c6810cf9)) (q (w 0x1a0433146178d02 0x187e329861e8cc7 0x18d2316c6530c59 0xddc00a46358ca6) (w 0xc2e185801486ef 0x52183c3070029 0x1d8c00a46538dce 0xbf617e80148cd7))))) (q (q (q (q (w 0x52184c3090029 0xdc400a430d861a 0xdf61be801486e3 0x52336c7030029) (w 0x1d3400a46738eb2 0x19f639a80148ceb 0x52340c76b0029 0x1d4400a46858ede)) (q (w 0x1a663ae80148d27 0x5234dc7550029 0x1aac00a469d8e3a 0x5636580148d57) (w 0xdfa009c01306fd 0x441bf400d801a 0xdfe0aa84d28023 0x1f8a269c8ab04b9))) (q (q (w 0x2c03b46cb86e6 0x1b9e17589b480ef 0x90a043c009010d 0x207411f47038b46) (w 0x89c11288588e3b 0x4400987668e6b 0x144a3a6c7b9001a 0x84c15d47518306)) (q (w 0x17c42f485990ba2 0x163a3aac5310aaa 0x17b23acc55707b6 0xaf4125475d83a6) (w 0xaf62d685d5119e 0xb923b1c83504b1 0x1dbe142876b8596 0x16423f1c3350e4d)))) (q (q (q (w 0x184242cc52b0ae6 0x108421283ef066e 0x125c24886629157 0x271e0b3824c936b) (w 0x14843d549c98456 0x273629087749397 0x129c4e7c3d50985 0x274e290872493a3)) (q (w 0x209a4eac5210f51 0x6740cd825705b6 0x60c2b9852b0fbe 0x15cc29587de93af) (w 0x15cc0c1851093b3 0x277629884d513b7 0x26cc37382d905f1 0x82410a896e8dcf))) (q (q (w 0xbe210ac2fb05ea 0x26cc104896f85aa 0xc3c20b4215842a 0x1b9e37382f493bf) (w 0x278612889c50269 0x215e1f583e910ad 0x42a4f1c0c50819 0x55c27249e5818a)) (q (w 0x101c05b85a104a2 0x210c12049e7881a 0x17b40e4882093d3 0x11042de41c98be2) (w 0x27ae2e686049043 0x92c01981cf02e9 0x17c42f685ad0492 0x20ee23f883a93db)))))) (q (q (q (q (q (w 0x42a4f7c0d50ce9 0x120425c49f18182 0x27d622d840693e7 0x27ca4fbc47f0971) (w 0x3bc08249f988b6 0x12a43a649fb817a 0x27fe2e885ec93fb 0xa6614c81a90ca1)) (q (w 0x27da003c0070c41 0xe5c03e462188be 0x36407082fc80fb 0x2806070841293ef) (w 0x19f2501c0b90c2d 0x281600680110026 0xd92503c06d0131 0x443424a09862a))) (q (q (w 0x17e2505c7c1001a 0x3cc0844a0d859a 0x55427186ee941f 0x3f43424a11829e) (w 0x15042f187ba9427 0x193c14a4a158a76 0x193e05b8412852b 0x105c1cb80310655)) (q (w 0x178250bc0df026a 0x171c2f24a198a82 0x251607e89449437 0x28760ee81e10bed) (w 0x287e18182ff080d 0x28860ee81e10bf5 0x93a511c0b70215 0x1a1c2a94a258456)))) (q (q (q (w 0xc544344a278c92 0x289e29d8a269453 0x18543214a2b837a 0x19be324866e945b) (w 0x18ea517c1bd0aa5 0x9961328a318c72 0xb5c17982a71379 0x3f407d86809467)) (q (w 0x286629d8a18946b 0x21a251bc1b90bcd 0x286a51cc54d0636 0x136c2d34a3b84fa) (w 0x1e00380d2947b 0x266a069c0430a09 0x138a51fc1e103b6 0xeac2804a4189a2))) (q (q (w 0xaac4124a43874a 0x34e02080d2948b 0x28ba323c6110c8d 0x15cc2cb4a47870e) (w 0x292e26884e09493 0x22b2526c3c70ccd 0x8ac12d4a4f8556 0x294e16b82f294a3)) (q (w 0x13a252ac38d144d 0x11e252bc389071a 0x184433d80bd0172 0x17b252cc6670c9a) (w 0x29761278a5b8b5a 0x1a32515c38d1455 0x297e29d8a2f0c82 0x29862a0853d0be9))))) (q (q (q (q (w 0x298e16285cb0bf1 0x29962e689970bd9 0x77e0ee81df027d 0x181a533c38d09c1) (w 0x19e423c4a698ae6 0x29ae26880d28cf3 0x17a2536c3f3082d 0xe8c2fa4a6f8a96)) (q (w 0x178a538c4890976 0xb92539c54f0372 0x176c51e4a75858a 0x29de45e85e2947b) (w 0xc1a53cc09d000d 0x177c2744a7b806e 0x9f416182e494fb 0x2a061e8836494ff))) (q (q (w 0x217e2a7885f14e5 0x5d2539c18904bd 0x291401985f10aba 0x169a541c2ab149e) (w 0x4433944038806 0x28da542c00d0026 0xf1c25d4a37837a 0x2a262b98608950f)) (q (w 0xb9a545c30f14d9 0x3843404a8d858e 0x4cc005811c951f 0x2a464e281750267) (w 0x2a4e1f980df082d 0x41254ac2c10bf1 0x1d0c5024a97826e 0x2a660ab84e8940b)))) (q (q (q (w 0x21a254dc48d0f01 0x15ba54ec383070e 0x14fc2704a9f8d22 0x12041b64aa18a76) (w 0x2a962bc88549547 0x2a9e15a855d1009 0x2aa61c183870fad 0x1542555c46d113d)) (q (w 0x15ba556c6630d16 0x15740eb4aaf8d2e 0x95421e4ab180e2 0x119425c4ab38c12) (w 0x29d613e8a74956b 0xb9a55bc2b71449 0x6242884ab98592 0x37c4124abb8aee))) (q (q (w 0x26f255fc2a9157b 0x28ce16b8a33042e 0x1a4a560c4b908f6 0x1e2c009800d0022) (w 0x2b1616a82f29587 0x10da563c5a90c11 0x20d43024ac9928a 0x10f2565c5cd154e)) (q (w 0xc3c1b04acd87e6 0x2b461f48406959f 0x17ba569c2cb0bf5 0xb4c4de4ad58ba2) (w 0x82c16989ae95af 0xc641b049af842e 0x2b6e2b385f495b3 0xbca56ec32d0875)))))))) (q (q (q (q (q (q (q (w 0x9dc1724adf8582 0x2b8e06c841295c3 0x5d2572c3a10971 0x1452573c8ad1196) (w 0x17f42da4ae98aee 0x109c21684d70f9e 0x8ac2dd85bd0a52 0x151c21385b495d7)) (q (w 0x8ac57585bd0a92 0x2bae0088a7a884f 0x1792576c00d0655 0x198a577c46d051a) (w 0x27d2578c48908fe 0x4c50549f587d2 0x11042094a0b8f82 0xf3c25e4af387e6))) (q (q (w 0x85c10581b2879f 0x152430087c0842f 0x2a9c1694af58a8a 0x2be6196843c95ef) (w 0x16bc2894afb81da 0x9dc4614afd887a 0x38400a4aff93ce 0x88417d4b0181be)) (q (w 0x2c1606c83089607 0x135a580c0d91601 0xfec18544d78a8e 0x2c262e185f4960f) (w 0x180a444c5791111 0x156c3f54b0b8af6 0x2c3e2e085e4961b 0x2a9e553899715cd)))) (q (q (q (w 0x2b9e06f82a10495 0x2c464e285b3049d 0x12ea540c0631501 0x2c561af8b13874a) (w 0x2c5258bc62d02b9 0x17c0844b15878e 0x7fe0ff8a8c9633 0x1382546ca3f05cd)) (q (w 0x1d2a58dc3130a9a 0xe541954b1d943e 0x2c860ab8198963f 0x2c8e1e3848b0975) (w 0x1f5a592ca430975 0x12f218dc54d0636 0x28b41014ae595ca 0xe8c1cf8500945b))) (q (q (w 0x15c2592cb25164f 0xb7412b4b298d1e 0xb1c5464b2b82fa 0xc0417f835e951b) (w 0x2cbe18a8afe965b 0x2cc604b80250129 0x95a100c20105d1 0x14845974b3382fa)) (q (w 0x2cd62548434965f 0x276a59bc1c102b9 0x32420649db8a56 0x142c2884b39863a) (w 0xa1c2f1450b8a1e 0x2cf61dc83489677 0x15c1db8433068d 0x476056811c967f))))) (q (q (q (q (w 0x13e1df804f0111 0x17a21dfc47b0bf1 0xb5c3734b418aaa 0x24de49b894a8dcf) (w 0x25f24a5c573135d 0x152c270497d8096 0xbcc2c38804935f 0x161e47a857b1366)) (q (w 0x10e25a1c55d0be1 0xedc1a44b45907e 0x147c3864b47886e 0x2d2e15886c29693) (w 0x5e44a9c9530f91 0x25b416080ed04ba 0x2d3619a851f0fa6 0x2d3e2ac816f09e9))) (q (q (w 0x13d25a8c4870975 0x7e44ca4b5389aa 0x2d561f98438932b 0x2d5e12b81791089) (w 0x2d6607080d90cd9 0x26c611589b10f9d 0x13c07f80490125 0x278a5adc42d0296)) (q (w 0x26dc4b849e3862a 0x2d7e02a818c96bb 0x18625b0c1c1144d 0xdb445580f101ee) (w 0xea41d74b638cce 0x57431486668753 0x2d9618a84e4875f 0x1c5a5b3c20b05e5)))) (q (q (q (w 0x10fc40c4b69891a 0x2db6168882696d7 0x22b25b7c1e90319 0x51c10a4b6d96da) (w 0x22de15988b6842b 0x264a5b8c47313c5 0x3f45aa4b7381b6 0x2dde23e84b896eb)) (q (w 0x28dc1744b7988ba 0x5144ae4a378516 0x119423987530d92 0xbfc18184070ec2) (w 0x32c2054b7b8ed2 0x1c6a5bec2ff0606 0x25a25bdcb7d16f6 0xbfc1818b7b0556))) (q (q (w 0x209a4b4cb7d0e36 0x209e17d82f504e2 0x169a5bdc4d50b69 0xd42094b7f8b86) (w 0x119450f4b818822 0x92c1178a7a9707 0x30c0824b8584a2 0xaa45c28416970f)) (q (w 0x15ec3034b8581be 0x2e2e1f084c89713 0x218a5c6c16904a1 0x108a5c7c3030602) (w 0x181a5c8c3030602 0xbf25c9c579094e 0x17c25cac013001a 0xac42f64b978562)))))) (q (q (q (q (q (w 0x2e6e15785ea9733 0x181a5cec441086d 0x84c4954b9f8af2 0x2e8e2b385009743) (w 0x10da5d2c1450991 0x11045d3c43500ae 0x20a41944ba987e6 0x106427685b89757)) (q (w 0x156c19547e98fd2 0x18c0844bad8aaa 0x1aa410f8596975f 0x14041e283d10ace) (w 0xc1417f830106be 0x2ece2d58ba69763 0x2ed61a281851311 0x130a5dbc21d0b31))) (q (q (w 0xfdc2094bb9894a 0x2e560088b949777 0x2e525dec55515a9 0x127c4204b958ec2) (w 0xbfc18083609083 0x12842e98458977f 0x2f0e5d383089783 0x2dfe182830316fd)) (q (w 0x2f1620885ab0bd1 0x2e9a5e3c3910726 0x1cc04c4bc987f2 0x14c43804bcb87be) (w 0x2f3e1da8590979b 0x28b63af86e51459 0x13ea5e8c47b0975 0x15f42c84bd382ae)))) (q (q (q (w 0x2f5e1a4843497ab 0xc1417f851b09c1 0x2f6e160825e97b3 0x25225eec3f9086d) (w 0x156427d4bdf8b9a 0x2f8e0f2857097c3 0x13825f2c1790a09 0x8ec2d34a6f94de)) (q (w 0x2fa616b825c97cf 0x9625f5c05b177d 0x60c12d4bed8b66 0x2fc61b984ae97df) (w 0x9645f9c2230481 0x2fde252860097eb 0x1412552c4a71549 0x5e40c1875b0a3e))) (q (q (w 0x14025fcc3050602 0x156427a4bfb8a3e 0x7f4295819897fb 0x98c5184bff8306) (w 0x1d7c372826505ca 0x3d42114263800a 0x99618183010e9e 0x6cc5ca85d71225)) (q (w 0x13cc0b2832114f6 0x2e522ebc76109ea 0x15642ab81b310da 0xd041a285770bae) (w 0x1d8426a89890a22 0x175e0c1852b07e6 0x1aa4272821f1641 0x14845df805b00c6))))) (q (q (q (q (w 0x14ac0c185d70eae 0x175e380830505fe 0x26265ec854b0b29 0x26243ab8bcd1761) (w 0x2cb410f8567078a 0x2efc03186a90a02 0x1c042eb875b0a3e 0xc14180843f0ea6)) (q (w 0x5a4430426584ca 0x2dc4c4c7010baf 0x1c6c18182ff0816 0x28c6132874b16fa) (w 0x2adc3b482631479 0x14040e0815703ca 0x146c4d38bd909ca 0xc141808a310eae))) (q (q (w 0x2dc58e8b7d0e36 0xbfc20580c50d92 0x98e132874b0606 0x1c0402d8bff05d1) (w 0x2adc3b485df177e 0xc1427284e102ae 0x2dc58e8b7d0e36 0xbfc20580c50d92)) (q (w 0x1d6c132874b0606 0x1d5a131c52104c6 0x102c05b82631312 0x9943a58b7d0e36) (w 0x1392131c2ff0606 0x652132c30505fe 0x9940ab821d17d6 0x1d5c380852117f2)))) (q (q (q (w 0x98e13187331462 0x2222132c28705c9 0x19d2444c36f07aa 0x1dec008800d0026) (w 0x10dc1a28b069313 0x8141074a318876 0x15dc1038590841f 0x672583c5f1054a)) (q (w 0x108a58ec17f040e 0x11441b64b2187ce 0x15cc28a4b95871a 0x16e622285b89763) (w 0x72c5e6c03702e5 0xadc3634bd989e6 0x14140f2817a97d7 0x13543a84bf98a02))) (q (q (w 0x6cc1528ad497ff 0x2fc068861895ab 0x300e23288c29803 0x23d2420c3f91081) (w 0x9a40d94c05906a 0x301e2f685e903a6 0x9601780250329 0xbe01980270329)) (q (w 0x2cd239ac7350481 0xa3c2f24b3587f2 0x302e07a84209813 0x149c5ff4c0d87ce) (w 0x53c0a9891897ff 0x304624287d4981f 0x2ad2607cc0f0dc1 0xb2c4234c13890e))))))) (q (q (q (q (q (q (w 0xf9c4bd48478932 0x304607a8c10982b 0x194a60bc18304ad 0x1bc260cc24b014e) (w 0x14cc29686ef108a 0x12407e819d0dd6 0x64e02a819302a2 0xb92296c3350a09)) (q (w 0x9dc11582570582 0x237626b88dc8a67 0x5f40c186531012 0x175c0b3853300aa) (w 0x23cc430824b0dbe 0x2db40ce45338456 0x26c402480550326 0x92c12480a70ca6))) (q (q (w 0x64e11586f51196 0xa6c4d8c2d51665 0x14cc37186df0326 0x1b8a0c9c22b0dea) (w 0x1bd413b829b05ca 0x64c3e782c103e2 0x306e0c886de8a67 0x4a604b81290125)) (q (w 0x16ea60ec28d05c9 0x14cc124825b1836 0x14b20c9c1930456 0x1b7a296c15502a2) (w 0x2d9437745338a62 0x14640aa814f0a66 0x2dd407086529837 0x271a60fcae3082a)))) (q (q (q (w 0x202412549c781c2 0x8ac07d80d903e2 0x204e07e88129843 0x16d44e38c210ca6) (w 0x1bc426b852d0dd6 0x169c1f286df0a56 0x170c60d86e90a66 0x1464115815502a6)) (q (w 0x36446789a28a67 0x1bd4409865301f6 0x20d412b4c1b8456 0x1bd412688cf0322) (w 0x229412d41918456 0x2dc06c86530302 0x14cc37d822b0322 0x2642610c6e90dbe))) (q (q (w 0x14dc12b81891116 0x1bd44678993106a 0x64400481930456 0x1bec3748c2101c2) (w 0x53c5b241918a66 0xb0412c419382aa 0x9dc08282e501da 0x5a42eb8249016e)) (q (w 0x146411581930dde 0x30624c8c6df0322 0x3140824c19835a 0xaa4611c6c11843) (w 0x1b8c4d680ed0322 0x306429986fb1322 0x26b4115897100aa 0x14cc37d89910dc6))))) (q (q (q (q (w 0x1b0431086fa8323 0x20c44e38c1b144e 0x1ba41c586eb0662 0x2844272852d0a0a) (w 0x14ac37786f10326 0x5540a781510a62 0x146411586e50342 0x1daa0c8c1910df2)) (q (w 0x64436f41a184ee 0xfcc21f8c1e8323 0xc3c37486eb065a 0x13940c988450a0a) (w 0x14c429586ef0de2 0x14640aa814f02a2 0x64636f81910dda 0x22ba0c9c54b1421))) (q (q (w 0x5840b481b309ae 0x9a412445338dea 0x23140cf48318456 0x20c40d98249038e) (w 0x64437a80ab0a66 0x60c3e781f1016e 0x6b2299c22b04b6 0x67c41881b3038e)) (q (w 0x14cc3298167004e 0x96c0f887cf0302 0x22940c8822b0dea 0x3d44234533816e) (w 0x3fa4c8c6e31063 0x95c02a818311ba 0x202417282c104b2 0x14cc2eb822b04ee)))) (q (q (q (w 0x14cc115824b0836 0x8ac41886fb1656 0x194c0b3819681ff 0x7c412b80fb03d6) (w 0x8ac409819102fa 0x9441508c228323 0x194c4e381670dd2 0x204c37a80ed01f6)) (q (w 0x3fc37581910456 0x14cc4e448098a66 0x9c446781b291bb 0x237432983fb016a) (w 0x204c0c888090f9e 0x8ac37a80ff0dd6 0xa6c12540ff8a66 0x1b8c299822b0dea))) (q (q (w 0x3fc37189b101fe 0x11ec21040ff8456 0x9c60c489568323 0x108207fc0ff0dbd) (w 0x16cc12645339002 0x4400986529003 0x14d42dd4653801a 0x23760b788d69013)) (q (w 0xd7a4abc57311e9 0x19341f84a118716 0x30661ca83289657 0x306e2e184850be9) (w 0x2ba260fc4650fd9 0xb5c1fe417f82fe 0x14441dc834687fb 0x1a84243887c95d3)))))) (q (q (q (q (q (w 0x1bb437a887b0282 0x30c36085bd088a 0x3fc370814f0486 0x3fc60746a182a6) (w 0x303c35086e2981f 0x15d44be83468d43 0x2ffc10e8511033a 0x1bbc36f84d50306)) (q (w 0x146428f85210de2 0x4bc413819a92fb 0x112c1b0814500b6 0x105c209832d061e) (w 0x1d42413c18317fe 0x277c2724ae995d2 0x53c37a88270dde 0x14ac37b897d02aa))) (q (q (w 0x25f429686df0de2 0x5542d383e50836 0x9dc05b8c0f0dc6 0x90c06186c1047e) (w 0x54c37486a10dee 0x14b607f86e1029e 0x1812350c14105ed 0x3d416b842108f6)) (q (w 0x170c37d859d0b82 0x14b62968c0f0dc6 0xbc2413c32d123d 0x23b437042f1843a) (w 0x14b6296897d81fe 0x90a4efc4650811 0x3fc370814f02a6 0x309613b82f29847)))) (q (q (q (w 0x26ca613c5ab082d 0xecc2664c298af6 0xfb42e485a69857 0x11e2616c15502a6) (w 0x1bd449b4c2f870a 0x1b02618c52d0df2 0x3d46188145170e 0x1bb2618c0ff0dc2)) (q (w 0x20c43718c3111fa 0xe7c2ce886291fb 0x19dc3248c3394e2 0x30b425d8c2f070a) (w 0x1b942428c230186 0x1b844be852d0de6 0x2642372c8fd01fe 0x1b9637286ed1862))) (q (q (w 0x173411f82770bd9 0x53c0a986e50df6 0x3fc370852d0df2 0x1b9623285e48a5b) (w 0x194a379c8090dbd 0x9dc11f46538dea 0x25f601b832891fb 0x16642be83910ca5)) (q (w 0xdc0b982070b22 0xae415284f509e6 0x2d0440685a90b9e 0x194e07f86f50aaa) (w 0x1b840a7815311f9 0xc3c27348fd81fe 0x32c37483f3082e 0x5540a78c23016e))))) (q (q (q (q (w 0x3fc370852d0dd6 0x1bbc47e85f10a96 0xf6c2cc44e78ca6 0x30c61146538ab6) (w 0x3fc37084e70d82 0x1b0621f841289cf 0x9dc2f8880d0325 0x14640a78153047e)) (q (w 0x64e07f86e109ce 0x1be2273c2b11051 0x1bbe60781938326 0x1bac47686c10dd1) (w 0x14b607f86e10a5a 0x8742468adf0fa5 0x9dc37786e30dbe 0x14b4376814f047e))) (q (q (w 0x3fc37085a707ca 0x54c0c985c302aa 0x140a0c9cc23016e 0x159c2b986f10a3e) (w 0x1bec0aa81510c06 0x54637986f70326 0x53c0a98c25047d 0x175410b80ff0dc2)) (q (w 0x64c37d82d702a2 0x3fe37786e30dea 0xdfa0a7c5671151 0xfcc5ce4151860a) (w 0x55628d89a682a7 0x29aa0c9c51b1335 0x14ac58e437f8a36 0x1b0629d8b948a5b)))) (q (q (q (w 0xaf20bfc52b02fd 0x146c52042bd8b9a 0xc6e237831a8dbf 0x217a370c37b1111) (w 0x14ac58346e3836e 0x1bae25f8b5a8dd3 0x39e073800b01d5 0x28e2075c3f715c5)) (q (w 0xe1454e46ed88de 0x1bc62378aa88ddf 0xdb2379c161149d 0x280a37ac45b08c6) (w 0x2baa37bc0ff0182 0x37c41746f98026 0x217e0ad82428df7 0x22262ae82190b31))) (q (q (w 0x16d2454c5cf103d 0xe542f848ed89ae 0x16ec29a86fe91fb 0xfbc07884229323) (w 0x112426349a7866a 0x80c51686469407 0xcd4280464781fe 0x2a12520c4d11473)) (q (w 0x17342da4a6b8f4a 0x157415a85f0950b 0x2aa601e817a953b 0x2c1256fc0f10841) (w 0x229c2034ae381c2 0x8ac4e34aeb88de 0x2c161958416938f 0x2c1e24684870f21))))))))) (q (q (q (q (q (q (q (q (w 0x139427081c10aa5 0x30ac2634b1d8b42 0x2e56252843c96b7 0x10425cec3db0991) (w 0x16421d4c0f887e 0x123c2fa4c2380aa 0x12642994c2b8b92 0x12442104c2d81ea)) (q (w 0x12544074c3181ea 0xd7a61ac0ff091e 0x8943ee4c378a42 0x30e62d784168fbb) (w 0x30ee25d83850971 0x182a4a8c0ff12a1 0x3fc307460b81fe 0x215e07f88568c1f))) (q (q (w 0x184230cc0ff0c31 0x3fc30b461181fe 0x18fe07f863e8c2f 0x18ea320c0ff0c81) (w 0x3fc30a463b81fe 0x18de07f86368c2b 0x22aa0d4c0ff0351 0x3fc40748ab81fe)) (q (w 0xa6607f8298901f 0x1a52cc0ff14b1 0x3fc53c400781fe 0x297e07f8a5e94f3) (w 0x1cd25b1c0ff16c5 0x3fc600473581fe 0x30061e3880e81ff 0x19ea61ec0d70cd9)))) (q (q (q (w 0x30be6178c3f8c9a 0x5ea620c6170c7d 0x27406986170c66 0x27404f813a9887) (w 0x15bc30886908277 0x1f2443183a7066e 0x311e3ef825a988b 0x13540c185270a21)) (q (w 0x312e1e886bc9893 0x7160e781c50b25 0x313631d863102f5 0x4c00680110d35) (w 0x18641b64c4f8f32 0xfec07d843698a3 0x30a661488f498a7 0x31560ce8029032d))) (q (q (w 0x1b3262bc5ad0bd1 0x316e0658c598186 0x11d262ec8b30a29 0x10ea23ac6490cee) (w 0xaea33bca310692 0x1842518c1ab0362 0xd142894c5f81e6 0x11f43334c61830a)) (q (w 0x7842b74c638906 0x1d8c0be887098cb 0x33c482487184ba 0x20d43044c6788e6) (w 0x245e142891698d3 0x302a635c31118a1 0x8743884c6d8932 0x31c6026834698df))))) (q (q (q (q (w 0x41a639c5230a21 0x123425a4c758196 0x15142a4860298ef 0x95c5af825898f3) (w 0x1f3c5af825698f7 0xfcc2da4b5f8456 0x31f611585470a92 0x178263fc1470999)) (q (w 0x19045574c818b86 0x97c19688e8955f 0x17a2641c51711d3 0x13ca642c5430a92) (w 0x303a643c4f5179a 0xfcc5c04c8987e6 0x323641f84369917 0x31bc3a181fd05cd))) (q (q (w 0x323e63787430596 0x2f6a648c23d0819 0x8ac12b4c9381da 0x325e00f815c992b) (w 0x32660df81c309c5 0x2fde2a2854917ed 0x190264dc0cb11c1 0x1f2264ec2790506)) (q (w 0x119443c4c9f8fb2 0x328e1f387c89943 0x249a652c2cb1375 0xa2c407492788f6) (w 0x208e0fe8822994f 0x254a637cc6f0e86 0x31bc63c4953866a 0x171423085e098df)))) (q (q (q (w 0x3b44ce87d898f3 0x31bc64787c0933b 0x323e036809098df 0x1e2a654c0590691) (w 0x170c2f14cab866a 0x150c2a28590995b 0xa1c3b54caf98de 0x32ce30b86329963)) (q (w 0x11744a84cb597f2 0x32e60ab8244996f 0x32be65785350e21 0x32ee3e485a11471) (w 0xd2265ec0cb13d1 0xc542054cbf80a6 0x15142a488e69983 0x2fdc65583628a93))) (q (q (w 0xdd435c83e300c6 0x1c421bac3c506f6 0x150c2a285910a56 0x219c3cc437b98de) (w 0x16542a487c1078a 0x1d0c63785430a8a 0x1e9429887108a93 0x1e2c63e877b062a)) (q (w 0x14641b18365066a 0x1ae403183c50b22 0x150c2a2859507c2 0x32243bd474398de) (w 0x164429887a5062a 0xc3c63785430a8a 0x2fde019817291cf 0x10fc1f984f9082a)))))) (q (q (q (q (q (w 0x6be2a38543035e 0x14dc0d7860d0ef5 0xcd4187878b11ce 0x1d0c395836306ca) (w 0x15241f086b900c6 0x14641e2837b0f5e 0x150c2a285910b2a 0x2cba0d7ccaf18de)) (q (w 0x12145a6437b88ca 0x15260bc81928a8f 0x89c08380a50b4d 0xd9418c86110176) (w 0x1ae663e878a814b 0x1d0e2728b3709c1 0x8fa473c0bb18a1 0x15a42fa4b37844a))) (q (q (w 0x8453c4b4d8912 0x330e63e877a9957 0x18c084837f0149 0x18ec31b86450406) (w 0x14e453a82e9143a 0x178c2a784d10ec2 0x170c65787b9050e 0x32c18a89e8814b)) (q (w 0xd9418a8cc28f73 0xcc42a783ae995f 0x11841af84e109ca 0x31f43bd831515fe) (w 0x1d8429c8caf00c2 0xebe39584d11636 0xd8c030805f1969 0xebc3c58335134e)))) (q (q (q (w 0x5721d7c4d10ec2 0x118456845398c56 0x107a3c5c3150ec3 0x2bfe19a83ed091e) (w 0xf4a63ec6150d0d 0x10745fc466f8cde 0xeba20ec4d106fe 0xf841ba87c1014a)) (q (w 0x14ac3d78519078a 0x165438885310f4a 0x150c2a28c6f0b22 0x121435c872a86eb) (w 0x11943bd84bb014a 0x12ec23d8af5097a 0x1ebc3d283750f32 0xf14388852b0a62))) (q (q (w 0x15142c885950a32 0x2960d78c6f0a86 0xf341b283890979 0x29464287bc835f) (w 0xc4c53384bc814b 0x183c3224375879a 0xebe101806100be 0xa06407828108e9)) (q (w 0x150e2e284510bc1 0x151607880f70c31 0x171e2e3827f0bc5 0xd2235cc057068d) (w 0x118c25e471197de 0xb24162863e8e57 0x1dee1f38aea858b 0x203a3ccc2c112f1))))) (q (q (q (q (w 0x37448447a58a9e 0x1ef601881348f5f 0x140a3e0c3e10b29 0xe8c40749098b36) (w 0xf3e23483ce94cf 0x2bae0f181e70a05 0x5da57ac4330a2d 0xc543fe4c6f8a62)) (q (w 0x321606886108ffb 0x151430c833d0845 0x330e1d38b08995f 0x11da662c495083e) (w 0x1c5a23bc64d0cf6 0x331e3fb867b9062 0x2242664c54f0bc5 0xaac5f54ccb807e))) (q (q (w 0x293c01980e497d7 0x151437a40e5948a 0xf9c2048483020a 0x186419b8422999b) (w 0x121c3844ccf8a8a 0x101c1c184bc99a3 0xaa44124cd38dea 0x108c1a8810699ab)) (q (w 0x333400e810a99af 0x102a666c3e70816 0x335e07a83e719ae 0x336621183511121) (w 0x186266dc3e701ea 0x1c3c380836d1996 0x332e2288423074a 0x11bc38a82b7198d)))) (q (q (q (w 0x32466d84071996 0x335c06286c3017a 0x1bfc1f380f50faa 0x334e669836c9997) (w 0x2dc0628cd50d85 0x912665cccb19ae 0xa141224cd58bbe 0xa5c0d4865099af)) (q (w 0x8a630b82288353 0xa5e14181590489 0xbdc0e4884d04bd 0x326c37e4651814a) (w 0xa2c664484d9996 0x332e27f85a69993 0x144a4ccc0a51331 0xb540d94cdb8316))) (q (q (w 0x3376052825905a2 0x337e2a0853f0b4d 0x338629d8c810f75 0x19422e5c5cb1419) (w 0x15cc4dc465194b6 0x198c0a84a0d8a46 0x296e0528c0482a3 0x199a41ac0a51069)) (q (w 0x2cda602c46f08c2 0xb1c31d4b3784fe 0x32e44c64ce38586 0x15544068277131b) (w 0x339616b89ea9973 0xd8a07cc0f90845 0x15cc6394ce78076 0xb5c3024ce989aa))))))) (q (q (q (q (q (q (w 0x3e619b80f899d7 0x13ca676c5a909e5 0xb4a677c4d50a46 0x2940d942d3814a) (w 0x21e05280868367 0x22c2269c0a509a5 0x29415248b1814a 0xa8605282a0854b)) (q (w 0xa7214dc0a50535 0x2944ad429d814a 0x2576052895c92b7 0x216a4d9c0a51365) (w 0x2944cb485b814a 0x268e05289a2932f 0x275a3b1c0a50ec5 0x29400649d7814a))) (q (q (w 0x72605281c8801b 0x4a008c0a50021 0x2945654013814a 0x2b5e0528ad69597) (w 0x2b9a576c0a515d9 0x2942c34ae7814a 0x85e05282168b0f 0x2992553c0a5154d)) (q (w 0x29457b4a65814a 0x252e052894a95ef 0x1b9a49bc0a5126d 0x29443d46e7814a) (w 0x856052821490f7 0x301a5b6c0a516d9 0x2941074c07814a 0x1ba605286e8841f)))) (q (q (q (w 0x1be256ac0a515a9 0x29463446f9814a 0x31760528c5c98d3 0x30a2459c0a51165) (w 0x2944384c29814a 0x21c650c87ba814b 0xa52678c00d0d39 0x167c2f142958c2a)) (q (w 0x4c008869899e7 0x81414e4cf5801a 0xe941d0835e99ef 0x33ee16b82f899f3) (w 0x33c267ec05b0205 0x2ff2678c0130022 0x2f825fec53102ca 0x26f267fc53102ca))) (q (q (w 0x2bdc1d64d01906a 0x4c3364af78556 0x83c4b74d03801a 0x25be405829f1366) (w 0x179a682c0d317f1 0x2f46674d07850e 0x167c11f4ccf87ce 0x9e4141863e9a13)) (q (w 0x3436667836c9a17 0xd8a687c28d0d85 0xe941d084230202 0x101c0108a1f1a1a) (w 0x101c18887ed07ce 0x1792248c49107ce 0x287e26f87ed9a12 0x552686c1d910b5))))) (q (q (q (q (w 0x13ea5f1c7f517c6 0x13442724d118aaa 0x225c15285f09a27 0x20d407a855d020a) (w 0x3246674d1585ba 0x345e1b688e1199f 0x2cca68cc0b711c1 0xacc1508b33906a)) (q (w 0x346e68c822b104a 0x1b2468b4d1d909a 0x11cc23784971a3a 0x1b6a68ec49108a2) (w 0x3144704d1f94ca 0x213468d8d1f1a43 0x333c666484d9a3a 0x333e02e8108999b))) (q (q (w 0xdb406480bd0c32 0x1a9424b80f511c2 0x345a68dc71b0286 0x280a68bc49108a2) (w 0x16dc20d84011a36 0x121c391845108f6 0x124423986c508de 0x34543024a03909a)) (q (w 0x2134501872f0b9a 0x84c0d9484d88f6 0x3d45c34a03840e 0x346e163880e9a2b) (w 0x22b2426cc9b1099 0x13445fc4d1d82d2 0x1db424b8d169a3f 0x348e426849108de)))) (q (q (q (w 0x34960a282b11015 0x33362418ccd0de9 0x2dc23b83890815 0xf9c08f882f092e) (w 0x1f1c3b6849108a2 0x3472693c84d1a46 0x141c3d5817b1a1a 0x183c3da862f083a)) (q (w 0x3dc078801d17de 0x42c1d283ab01da 0x31468b840b020a 0x8ac69386dd08e2) (w 0x348c3e3871707ce 0x1244426876d199a 0x3c464d873081e3 0x3b43ea40f1909a))) (q (q (w 0x87461482f2883b 0x18bc68f447185ae 0x23d41de84ac8923 0x20d4052484d93d6) (w 0x4c0088014814b 0x8cc34e4ccd801a 0x7f40ca4d0d97de 0x3c60788c0c9a2f)) (q (w 0x101a68fc23317dd 0x84c2c84d23980a 0x340a693c52b0ae6 0xb440d94d038022) (w 0x34ae23386dc9a53 0x16c43a8c52b0ea1 0x8ac5f74d2d97de 0x347e68f86849a5f)))))) (q (q (q (q (q (w 0x3c6606849901e1 0x34a2698c05b0329 0x31bc0ce4d2985aa 0x14c42c84c6f832a) (w 0x31ae18b8c6a9a67 0x34d605e80c90c31 0x34de42d81eb0329 0x14522b7c1e70add)) (q (w 0x70411f4d398b0a 0x17dc63282e29a77 0x34fe1ea84c89a7b 0x14c4676c55519d9) (w 0x5dc0cb4d419682 0x25442fd4d4398aa 0x351e31886669a8b 0x17d26a4c38506bd))) (q (q (w 0x140c3d64d4b8932 0x14fc29e81790306 0x353e18a84e09a9b 0x28e43d68bff0f46) (w 0x1c3c29f853d0a76 0x51443d4d5181e2 0x3544413825a9aa7 0x15042d38d4d0446)) (q (w 0x3c4387853f07ce 0x202c67b895a81e3 0x33de06286d8904f 0x301a6a8c94f0a25) (w 0x71c41a4d5585ba 0x1ec26abc257032a 0x3143684d598f92 0x357620e898e9ab7)))) (q (q (q (w 0x263a659ccb31551 0x357e11588cf19ba 0xa52413c145104d 0xa6a14ac1e70386) (w 0xe2423b4d619362 0x303624c8c0c88ef 0x24a269bc2471a6d 0x3d44bd4d638b82)) (q (w 0x1e663cc82569acb 0x6726b0c22b1ac1 0x304c3914d6798e2 0x235e0b288d69827) (w 0x13326b4c5770a21 0x15f42ca4d6b87c2 0x155429884f49adb 0x17dc2b385109adf))) (q (q (w 0x13d401a8c189ae3 0x5840d94c1989ee 0x35ce1258251045a 0x1c626bac00902ed) (w 0x2e2a6bbc6c50562 0x129c3a64d798286 0x260460c4d7b8942 0x111c2de4981971a)) (q (w 0x102c11d84e4888f 0x280c6b34b8d8b4e 0x34b411887df0772 0x107a6b3c18317de) (w 0x159c28a4d7d865a 0x36062bf83469aff 0x27a26c1c63117f1 0x253c1844d858046))))) (q (q (q (q (w 0x360e2cd8d829b0f 0x36262378461101d 0x154226ec4dd0815 0x18446714c7d98fa) (w 0xcf419d8c509b17 0x35fe1968d7e9b1b 0x904121828302bd 0x102c23b84089b1f)) (q (w 0x36461e2835e88ef 0x17c46c9c55d0365 0x27664ec8bee9b2b 0x365e5a085a91add) (w 0x1be26cccd690365 0x35042e783d507b6 0x366e5a08d970eaa 0x6a26cec01b0489))) (q (q (w 0xbca0d4c261037e 0x367e10e855d1a52 0xf441b14da18be2 0x2e342e08a6e9b47) (w 0x2e366aa89ea94df 0x29ba6aac2a50bd9 0x722537c4d1062a 0x29c12d41c983d6)) (q (w 0x31ae17f8c6a9b4b 0x369e12b889d18f5 0x1eaa2c3c2d70b0d 0x107412e4da99982) (w 0x296c23d89b303ea 0x1fdc1578ce505ae 0x32c1f38da9083b 0x14946b287b49b53)))) (q (q (q (w 0x12fc37345258b76 0x16f422384bf99ca 0x106c2008da90a4a 0x1cc2373cc0d07ce) (w 0x14926d4c5871506 0x16f42238da9097e 0x20241f3841b0802 0x2e3225fc6e7181a)) (q (w 0x1d242e687d508f6 0x12fe07a84bf181a 0x236a292c55d05a5 0x20d2373c2231342) (w 0x36ae4ab8da98aba 0x2f3419482af11f9 0x148c27984f5006e 0x16425e6c4d50aaa))) (q (q (w 0x252c2b989570a4a 0x36b60b88baa8a4b 0x36b26d7c5810a21 0x2f3427a84f30556) (w 0x2d2438584d50aaa 0x2eac2794bcd8a32 0x13546b7855502d6 0x236605b88d89757)) (q (w 0x1bcc6d6cd2904ad 0x1f126d8c22b0306 0x107625f8c0d083a 0x1a26d9c6f31a51) (w 0x5f46a140698092 0x20e41878d409a87 0x16442bb89b29b6b 0x1c9c3f9821d1756)))))))) (q (q (q (q (q (q (q (w 0x2eae28c85d913a6 0x3b46b38db50f41 0x3c428c841b020a 0x3c42908bcd0a3e) (w 0x2f345d580cb0802 0x107407885210a3e 0x2ef410b4bab8802 0x26060b48980977b)) (q (w 0xaac4c08af70f55 0x148428c8bcd1756 0x1004606841d01e2 0xe443748754883b) (w 0x35bc279816b0652 0x1cf439f855509aa 0x1bfc28c85210a3e 0x100425f874501e2))) (q (q (w 0x15746934755883a 0x6cc4598dae9303 0x2bde2ad85989167 0x1d145d5c52101e1) (w 0x1cfa5e6c41d097e 0x13d426a8c0d8a3e 0x1cf42aa86ff02d2 0x1d140788519179a)) (q (w 0x10763aa84bf083a 0x174428585770365 0x365225fc55d0b52 0x17b42d485d11576) (w 0x1d560f485908a17 0xa9415c857b14b5 0x7d60fa8754979b 0x6ca3aac9af0b21)))) (q (q (q (w 0x16a42e889af9576 0x20de41b84e09b2b 0x14642948a6f0e19 0x29be37e83e70b76) (w 0x29bc6d7c9330e15 0x13d40e5880c94df 0x155429184d5190e 0x2d4e2918b529b6b)) (q (w 0x296a537ca6f0e25 0xf2c25d45818b02 0x36de2b085e88797 0x36e62f485a9190d) (w 0x1f26ddc2690575 0x10fc645407d8062 0x215e18188569917 0x2db252fc1bd14bd))) (q (q (w 0xfb461842eb85d6 0x12fe29484be96db 0x359a294c3011b19 0xadc40a4c318a56) (w 0x290628e8a40902b 0x364a633c29118cd 0x359e2f685f10ba2 0x5a46b74d8d854a)) (q (w 0x364e031810a9adf 0x1ae26dec5ad04bd 0x31245ff8c310772 0x163c2bb885a8d73) (w 0x5c419483db11fa 0x148c26a8b5309e6 0x25d42fd458f8aaa 0x10741708d5c9b7f))))) (q (q (q (q (w 0x357605b841b160e 0x3b46ae897f0f3d 0x107453782e1131e 0x2a9a4bfc8e1016e) (w 0x29945374d5d9266 0x24fc0ba497f92fe 0x8ac4308d5f119e 0x29bc47080b70836)) (q (w 0x17440e78a9082eb 0x218645485f114ba 0x1b0a106c20d012d 0x24cc0ba48a9818a) (w 0x207a0baca6f1aba 0x2dc430c2b710c2 0x238467b8a6f11c2 0x163c6ac4a5d82ea))) (q (q (w 0x10043fc87c50932 0x5d452e897f07ce 0x33da0bac80914de 0x5d447080b7105e) (w 0x5d60ba8c9b0e5a 0xca22c7c5210e15 0x35f4287497f8722 0x22243594a5d88f6)) (q (w 0x5d42c780f09113 0x216c6ca897694df 0x2a4626a8abb11ba 0x2f6626a8bd916a5) (w 0x35662aa85191692 0x20346ac8a911691 0x5d4078851914de 0x12646df841e94df)))) (q (q (q (w 0x272c0784a918596 0x255c4c088349ab3 0x280c44288b29303 0x15cc52e89829167) (w 0x14641f38d590b9a 0x301a52ec17501e2 0x11ec20f832d02fe 0x16a46ac89571306)) (q (w 0x5d453783e714ba 0x1eac28d87b494bb 0x1c9428d87269ab3 0x201e40387949afb) (w 0x1e825d5cbab02e9 0x2eae5d58dbf8a3e 0x297652e817501e2 0x159c12f82c10bf5))) (q (q (w 0x3b428985150b62 0x12144318421065a 0x16c40768bee9b83 0xf9c24c8a910842) (w 0x297453780f10a32 0x30c252ec175083a 0x29745d54c3181da 0x1b7252ec17501e2)) (q (w 0x1e7c4bb88df054a 0x235c4ee8abb1b2a 0x3c428c84d514de 0x63c42c42a582ea) (w 0x21662aa8b5319d2 0x297442c82a50e61 0xf9c54842a594de 0x107415280f10a32)))))) (q (q (q (q (q (w 0xa960ba8a5d09aa 0xa946cd85550dd1 0x2974537841d05c2 0x107628f87b4854b) (w 0x326c374c51f0e4d 0x5d60ba80f1054a 0x6ca152c5210f25 0x19ca42cc85b13fe)) (q (w 0x14846df48df8a42 0x14b46388c5c93bb 0x365a296c1b10aee 0x29bc0ba8a5d02d2) (w 0x27fe2d485ec82eb 0xa5c122815b0e69 0x29be06b8bba94bb 0x2a4638f89390e45))) (q (q (w 0x165a5d5c14112b5 0xcc20c4bbb8aee 0x17343ae87ea98bb 0x365e1f688628ebb) (w 0x1841e3835516c6 0x363410582f69b37 0x1d7441a4dbf8562 0x37409a4dc392ae)) (q (w 0x72417d4dc580da 0x7ac0d941c985ea 0xbd625f85ec83d7 0x26ca17dc18315d1) (w 0x87435c82af1a86 0x324c17244bf8a16 0xa141208223020a 0x13540b588fa8a17)))) (q (q (q (w 0x14543ef88e895d3 0x1f642fa82c10ace 0x23a62428dc10b3a 0x2eea649c5a9180d) (w 0x350e6c6821f07c2 0x9ee13d82890c7d 0x56c42f83191039 0x20761c8832a8513)) (q (w 0x9026e0c01d09c9 0x16c412b4dc7844a 0xcb42b382c10a2e 0x108421285330fb2) (w 0x1a726e5c4991b93 0x6dc1744dcd81ae 0x35c26e7c283048a 0x14526b8c5a90b82))) (q (q (w 0x16342c2819918e2 0x161629584c91a7e 0x34fc2c28d75068d 0x161629584c91a72) (w 0x16b42e08adb1905 0x2a562e08a950b52 0xc1a56dc8310d8d 0xc9c19080110026)) (q (w 0x320e185841698e3 0x440068aed0026 0x34e60c48d8c95db 0x126456d80f51b92) (w 0x23a256dc8e10186 0x4045c84d758306 0xc04181841e9ba3 0x22ac1d38a9e9ba7))))) (q (q (q (q (w 0x97254fc4250a66 0xb246224dd580ae 0x2d8c1f68c2b1076 0x372a615c485078e) (w 0x722622c18301ea 0x126454a41c9828a 0x1b0c1588d390bda 0x23840618adb188a)) (q (w 0x2b6e2258412952b 0xd82622c655063d 0x3dc58c4d398706 0x2a5441887189633) (w 0x106c29584be9b97 0x10840f387d8897f 0x1bf2299ca9f0a66 0x12fe54a8dcb097e))) (q (q (w 0x12ea0e4c2b10391 0x121453081af1856 0xac417a8b968fb3 0x2556222895485eb) (w 0x17343ae85811aa9 0x44608880128b03 0x2a942ad84a11999 0x1b442e687eb1306)) (q (w 0x14ac6a14a958dba 0x2a7e03187170d7e 0x23840618a951122 0x12845764c2b897e) (w 0x260c55287f90ab6 0x2dc61585cd0fd6 0x16043cf4c2b91c2 0x23840618a951856)))) (q (q (q (w 0x2f344144581897e 0x2a942508989152b 0x1b343b985cd1306 0x12fc0ba85810f02) (w 0x29622c0c8e10186 0x12ec61d803f073e 0x1f6c5b6891d0212 0x1efc3b68b0701ea)) (q (w 0x12fc2ec8dc30836 0x16062c088e1018e 0x12fc2c08dc30e61 0x12ec3108a4c897f) (w 0x3b442345819876 0x17a411888f6908f 0x23de6de825f0bda 0x1042269cd2909a5))) (q (q (w 0xb5c6144a4d8656 0x30ae68a86d49853 0x301e2e68c071099 0x2f62666c3b7068d) (w 0x107a5ecc5550a46 0xf4435a4d438b42 0xaec1358a849b97 0xfd43fc875d09ae)) (q (w 0x2f345188c0704d7 0x1bfc4c082370836 0x28c62e685ed0962 0x1cb2603c1610491) (w 0x18c35d4dd794ca 0x376e03280869bb3 0x2a12043c04d010d 0x9ac4264ddd8462))))))) (q (q (q (q (q (q (w 0x2f3415d426b92ae 0x17b46aa826a909b 0x9ae2e688f50af6 0x4418580e3082d) (w 0x15846388013001a 0x377e68a86c29aab 0x15742d68d291b4d 0xbd41588b970bda)) (q (w 0x30c08542f59bbe 0x35042e78c709bc3 0x34543684d419682 0x13e45fb84169bc7) (w 0x16542be89b289f3 0x2fde14f821707aa 0xa7c4d982171ad9 0x1d7441a826a853f))) (q (q (w 0x9b44264d6d8836 0xfd438b884d9782 0x379e25089829bcb 0x1c5a6f2c55d1bc9) (w 0x156c6f28d03154a 0x37943f587169bcb 0x37963fc87168fd7 0x20326f4cd191489)) (q (w 0x299438b4deb8556 0x359e4d98d669bdb 0x2b6c2d58b991bc5 0x20ca56dc7230836) (w 0x359c0d58d29114a 0x1a6a56dcadb016e 0x38462783d91bb6 0x173c0a5855b01b2)))) (q (q (q (w 0x200c40585f1148a 0x6ac56d86fb0556 0x211256dc21d1ace 0x259e19a842512ce) (w 0x235c5018bd50365 0x14c42aa85a90ba2 0x24fc0348c6e91af 0x854694817d1066)) (q (w 0x130a034c1ab043a 0x18c4484bd587b6 0x1fdc1fa884c9bb7 0x2f34071484d8eba) (w 0x21340068aed0026 0x1ed2426cb0d0fee 0x1b742128a9f066a 0x11ec68a80f51122))) (q (q (w 0x35e46ed86be953f 0x2a7c22c826d0576 0xfd42f485ed0aba 0x1ed26f1c7310b9e) (w 0x165429585671482 0x17445018def8ca6 0x282c2ad83db0bd2 0x213642687ab1bc6)) (q (w 0x45c00580d91609 0x2bb2582c3f51782 0x1bec5868b051a32 0x6c654e88590362) (w 0x2dc1238d310215 0x271c0be832b082e 0xdcc2e783f50bda 0xf6c6f74247840e))))) (q (q (q (q (w 0x1eac1238a0b0ab6 0x2a7442c82070362 0xcb40bf8d8c8363 0x24b421286c70e7e) (w 0x11ec0bfc0f51a2a 0x1614496873e848f 0x6cc15d817d024e 0x1574123845904da)) (q (w 0x173c1fa85e90bda 0x1cfa123c7190836 0x165429585671482 0x17a42e88a030ca6) (w 0x91c502855b07b6 0x35e435f42478e7a 0x345444886dd00c6 0xaee5528731153e))) (q (q (w 0x7dc1e180870695 0x129c3038d3f0292 0x15f41ea837906de 0x22aa043ca9d10b2) (w 0x192c2a28caf08ae 0x15c434786970d22 0x269c3fa83190626 0x1ed4268833509c2)) (q (w 0x21c3d587bf0eda 0x165c2a585190a56 0x764103857d0b2a 0xf541ce841b10b2) (w 0x21e15d86fb153a 0x5fa0fbcb811499 0x5fe04387190932 0x38a15dc8d71a81)))) (q (q (q (w 0x29946b6434b814e 0x115e2d584108787 0x115a2c2c4450fd1 0x115e2f885ed09da) (w 0x13b66388d551789 0x16ac6db80110615 0x13b42088a6f0f5e 0x11ec21244ed98e2)) (q (w 0x22ae54e88588fd3 0x296a46bca650e45 0x2d442b383c5110e 0x22224e3c7091482) (w 0x2d4443e8835078a 0x1e4c20d826b090e 0x16dc27e8537138e 0x1c32444c2370b0e))) (q (q (w 0x1c62444c8891b86 0x29364448587154e 0x16dc27e8537138d 0x165c2bd8858938f) (w 0x7f44ab85370e4e 0x9dc17282e90582 0x2d441e2875d0bda 0x235c4e385cd0b6e)) (q (w 0x1c923aeca4d1112 0x1d76444875d154e 0x1c32444c92d0e2d 0x1d744448237097e) (w 0x1f240bc899c9113 0x235e242895312da 0x1bf44ceca830dfd 0x11ac25e49c79112)))))) (q (q (q (q (q (w 0x1684431446b879a 0x6dc27484e3069a 0x203c13d82e914be 0x198c54e885903b2) (w 0x188423584bb078e 0x1c5c48886c314c6 0x106c2ec87010e1e 0x271c37e86fb0a42)) (q (w 0x1e7a13dc75d1112 0x1d744e3827b1062 0x161c39f427b8e16 0x21662688b248ebb) (w 0x146414f83351b21 0x36e4386830f18e2 0xabc1558bd909f2 0x20342d485ab0b9e))) (q (q (w 0xa7e37f85551682 0x161c51844f984f6 0xabc1558c8690c7 0x15545a0880d0b52) (w 0x37946b18b409113 0x35da13dc27b09f2 0x12c413d44f997d6 0x366c4f88b62938f)) (q (w 0x188461d84bb1866 0x88c076825893e3 0x285c58881349463 0x293661f8478942f) (w 0x1efa52dcc330975 0x121452d4a9f94c2 0x2a9e2b3859294b7 0x17ea2b7c56f0be9)))) (q (q (q (w 0x34142124aed98ca 0x2c163e483350b42 0x17ea066c0cd0511 0x2d343334b11859e) (w 0x2c142ce83ed0c62 0x1eb25a8ca610f92 0x2ca25e0c53d1482 0x2904422864b03ca)) (q (w 0x7418f4a419782 0x1092594c36306be 0x318c5e0c4bb06aa 0x6405c861108d6) (w 0x2d4661d8b50978b 0x8ac15a8b3310b5 0x218c23887189667 0xcec6174471938e))) (q (q (w 0x30ec68a8b6d0fb6 0x374c54f84bb0972 0x11c4431c5d902ea 0x1cc438d8b5097b3) (w 0x2252238c47117b2 0x359c16a88331b36 0x271c39f875b0f5a 0x1d743da84bb1876)) (q (w 0x9aa238c471097e 0x1fdc13b82e50582 0x11c417084b10836 0x2f141f7800684d7) (w 0x10842128019007e 0x10866e98109020a 0x1d7647f815b1b81 0x9ac43188310e61))))) (q (q (q (q (w 0x2ec3ec486388e2 0x374c6cd810b11fe 0x9ac3da8c3b0976 0x11c443187ad0e4e) (w 0x33943a0426b897e 0x9ae243826a88e3 0x1f662e68b330bd9 0x218e1558db30759)) (q (w 0x121c599c0f512d9 0x1b544f887b4978b 0x2a7c21080ed1a5e 0x2f1411b81750fb2) (w 0x10864e3826b0df6 0x106c21087d9160d 0x34ba210c26b138e 0xc04181875b123e))) (q (q (w 0x271c1358bc50842 0xe4c1c884f284d7 0x1086290873c8727 0x13ca48fc9dd04d5) (w 0x31c40068011061a 0x1b2c5e383b50026 0x155410e8bb70b22 0x14642db844b181a)) (q (w 0x271c258841b123e 0x81c5dd49f184d6 0x35d43a44bbb9156 0x9ac28c84bf10c6) (w 0x27c64e389f11302 0x30ba285c0c30a15 0x12ec61d83531b2e 0x2e3c2428a5b0972)))) (q (q (q (w 0x10743b7848514c2 0x5d42ec86e90ff2 0xd4e48f89f104d6 0x27c639880c319ad) (w 0x216c501817d032d 0xd4c0b48d1d0546 0x9ac28c89c7123e 0x14646ba89ca8547)) (q (w 0x271c151898104d6 0x271c20d82a30d72 0xa8e6ce810a84d7 0x24a424c859d0f91) (w 0x1bf46a98dde86a7 0x31c23e4c27b0dfe 0x26743e4491f97ee 0x1faa14fc29f0f93))) (q (q (w 0x331c17082770ed6 0x1c5a3f5c27b053e 0x299414f870d06a6 0x151432d429f8fd6) (w 0x196e1dd809686a7 0xa7c2db8adb0e75 0x1a46b347eb84d6 0x106c4318068933b)) (q (w 0x1a63f5829f1ace 0x5fe0bf82471099 0x5fc3ec892d0e91 0x1a603487eb053e) (w 0x6c20bfc28505c9 0xf0c3cf41b1810e 0x91e418826b05c2 0x1f6604382371099)))))))))) (q (q (q (q (q (q (w 0xb8404381b11099 0x21e14f8069048e 0x21a0d8c06115b1 0x2b7a034c0691062) (w 0x269c65a408787de 0xcf449747eb866a 0xaec5a0484d81ee 0x2edc5e78d408577)) (q (w 0xa7c15d8068938f 0xc0c2d087ea80d3 0x22444bd805f00c2 0x1bdc47c4a0381ea) (w 0x296e31786330c1e 0x1c9a56ccd251855 0x1e5414f8ad910c6 0xa7a56cc06904d6))) (q (q (w 0x1a43ca8ad90fb2 0x265c39347d984d6 0x1a43da87f70fb2 0x1a456c873f1062) (w 0x12fa034c29f0576 0x1a439d827b1b62 0x2404288426b84d6 0x12fc034427b8a1e)) (q (w 0x91e123826a853f 0xa7c3e488311bd9 0x1bdc47c861684d7 0x2eec1ea852c8def) (w 0x106c54e852b1156 0x9ac14f824700d2 0x9ae0c18c94848f 0x35a2296c6f70c7d)))) (q (q (q (w 0x1354291855503ea 0xa7c123806910b6 0x1bfa034c247101a 0x1bf4034871305ea) (w 0x7d417083c283eb 0x80c30a864283eb 0x1c5c28e8b50848f 0x1c3438587011222)) (q (w 0x7d60fa87090836 0x1a414fc9390e25 0x375a0fac1f505eb 0x259a1e1c23700d2) (w 0x1c4a3e4c4850456 0x357438b47d980d2 0x1f64384870b0f92 0x7d617a870d03ea))) (q (q (w 0x30429942f5897e 0x1f1424280f511c2 0x1b643b284fd0786 0x7d417a80690df6) (w 0x7d449d80690f36 0xbd44aa81f485eb 0xbd6034871303eb 0x2aec28788850365)) (q (w 0x180c2d485d30baa 0xf0e16b85731296 0xc3c18a8a930ef1 0x17c30b47c99542) (w 0x1d7c08281090176 0x59c6ab82508fb3 0x1c3a442c22b0306 0x1eea47cc7ad1a5e))))) (q (q (q (q (w 0x23c44c949019302 0x3b407d80fd0cd6 0x14ac1e149558456 0x24024b3c7ad0f7e) (w 0x1c3c4b387411676 0x1eb43df85410a76 0x16c442870e9203 0x19ac0828109016e)) (q (w 0x23e407680fb01fa 0x1efc3c489010e52 0x84c41a48858f5a 0x146412b870f18aa) (w 0x14f4284850102f2 0xcb45fd48f98a7e 0x129429f853d086a 0x32340bc85089203))) (q (q (w 0x14fc29e832d0862 0xfc1144509894a 0x27ec08281090196 0x19ac00b88f90b4e) (w 0x14244c380ed01fa 0x16cc1f283f30ef2 0x69c2a08c531202 0x69e252875f0a7e)) (q (w 0x32ca114c429107d 0x3b408281090192 0x5e44fd8229087a 0x1404281832d0672) (w 0x1d7c29f853d034a 0x69c21f87790a3e 0x2ec65941a7894a 0x140c08281090672)))) (q (q (q (w 0x2e14394851f0a02 0x119423687790dae 0x1d0423887bb10e2 0x1d7c29f853d034a) (w 0x1e5c216842901da 0x3f43358017034e 0x18cc554422981f6 0x10a608481a50fb2)) (q (w 0x1c3c173816d1a2d 0x8ac12b82c1106a 0x140c0bc84290e52 0x19ac00b853f0a7a) (w 0x42402d80fb01fa 0x1efc442822901da 0x5b6442851f0f12 0x1eea114c0e11325))) (q (q (w 0x1b5c4568aef056a 0x268c3a088b702de 0x972238c541135a 0x1d0416b851f12b2) (w 0x150429d87bb1676 0x1ca43fc853f0a7a 0x14263df847188e2 0x18bc21480ef0c1d)) (q (w 0x1fd40c9804502f6 0x69429d86df02b6 0x69628d875f0a7a 0x1ca4115854904b5) (w 0x5b428487a3034a 0x22140d387970a7a 0x2d120b6c7890f7e 0x1c3c3fa8d4d065a)))))) (q (q (q (q (q (w 0x1e8a0d2c53d0a36 0x6963df81a508e2 0x32c36b87af0ef1 0x1ca2214c105170e) (w 0x19ac076842912aa 0x1fd2214c0fb01fa 0x146c0848aa106a2 0x69407684290f46)) (q (w 0x14f40d3879702da 0x5b644287bf0f12 0x5b43db88090e1d 0x34009866a834b) (w 0x10fc21a41a78022 0x2fb421b442987e6 0x1d0416585f688e3 0x152618a8aa08a13))) (q (q (w 0x82c319c9950b29 0x2c7c6b38bc718ae 0x10fc6458c8903ee 0x13642a4877907e6) (w 0x1b2c48f845683ef 0x115e2aa843f1912 0x1e8c22b89e50ef1 0x354c36b851903ee)) (q (w 0x115e10a86b700c6 0x27943bc82bb1111 0x1e8c29081f68577 0x1b5c03184570576) (w 0x7de10a8d530d6e 0x2dc0658b6b0ef1 0x1edc0fb85088577 0x14f42a084c30886)))) (q (q (q (w 0x7de1ea8789034a 0x13541a085750a2d 0x1c3c3d687a30306 0x26e222bc51f0a42) (w 0xb2c3a045098aea 0x152623986d7174a 0xcb41a085010f59 0x17dc2a487790852)) (q (w 0x14fc29e854119c2 0x115e22b83d50f76 0x115c3db8443139d 0x7de3c481a503ee) (w 0xfcc5d48b810cd5 0x51426344578886 0x232c14387288a93 0x15243a08a1504ee))) (q (q (w 0x110c50c84730dae 0x308c64645498f76 0x314c2a4866b01fa 0x314c22b87790886) (w 0x2dc09a44438886 0x1d43a08105028a 0x3b407e866b0596 0x5143de841880eb)) (q (w 0x1ca414886d701ba 0x278222bc2771402 0x1ca411587d116e6 0x1b5c05b80cb028a) (w 0x115c3bc8473020a 0x10c433582cb0e82 0x11c413b80ed01fa 0x178c67085f70582))))) (w 0x1eec29e85410a76 0x43198a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,207993875794555023565875363844),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(18,792726454290980997),(23,792726454291046533),(39,122607224676495),(40,13825794191),(52,139102516093015),(58,37388898607127785448046285470667989055),(59,7564034360067291775109),(62,108313439338637),(67,6308945939),(82,140199276650646),(102,468429890140741637),(105,468430992672219143),(114,9335007370533055725714),(115,116560313417877),(117,118761551470739),(120,66527433515093),(124,5839142919),(127,15089819494550180372486),(136,9224371949235441213587),(142,119859250946199),(145,4612122900578537996300),(148,62870636581021727692275848),(150,8043501078399339872396),(153,65893393982524857099845765),(157,51681207427091),(167,1062977067220328529),(168,262474119626695511910847709250),(169,1121518367436087446),(170,544992186539229222),(174,1315079681447600132),(175,1315106069726666756),(182,69277353599062),(186,16979255381),(189,161631296610310),(191,35738289086493),(200,122601385639958),(201,544996034964398118),(208,12684615745),(210,8456593494),(211,119860593524843),(212,307041168638461097597651427356),(214,103366241173637),(215,57181114834952),(216,57181383213061),(217,12483674284),(226,1071984268623061157),(228,139103321989277),(239,51680335224854),(245,105015844151468),(248,12148138134),(249,1144045712428351662),(250,9335174022962869502039),(251,1013431975841456214),(255,4362461201),(256,35738154803217),(262,7674633752568625479816),(263,106115355779241),(266,139103321989265),(267,12953534641),(276,1031441424804364421),(291,3910970979345934680080),(305,14563614787),(306,68723839320117),(309,127006345175209),(312,1071984270167023791),(317,8781695141208057888974),(320,1393940870584360860621218334683927534438301740),(324,468429890140667909),(330,2251617368972795316747496375877660),(331,454899300049461268),(332,307041168527758110209454997532),(333,106115557138606),(334,106115557081245),(335,123709353689208),(336,103915996954781),(337,32988905766917),(338,1026943868463816800),(349,1013428120839430165),(350,9408969986663605567636),(351,1135011022027219100),(354,14905541226988472623148),(361,140200686117036),(373,106115691356337),(376,869299194304995488),(378,1139536064345866327),(381,8560329705974331154566),(382,80273342496835),(387,108311694327940),(388,109411205955716),(389,116008275722372),(390,124804368744580),(397,68726255427661),(399,11953940565911115702276),(404,116561924366468),(405,125358017388676),(415,12027736550504854511622),(419,117661570228358),(420,126457663250566),(421,810733704968315012),(425,1463717712080592900),(438,15053020595190753755202),(440,112709740839044),(442,468429893161197645),(443,113809252466820),(445,6678284371163511267413),(446,120406322233476),(447,544992186538844167),(457,1044961022799651021),(468,38387453479846891496267846),(470,106115624304809),(471,19949084011750378241654793),(479,122604070322238),(481,140203303690433),(485,53332622827537),(487,68725986926609),(504,14757800630218742456338),(510,140200685936800),(511,981902380739747986),(513,4501446957881608257557),(526,1144040757646008425),(528,1026926276277772352),(531,9408960999258379182261),(532,1013431976379195590),(536,623989790068512245897644466283),(545,9298280533166787321963),(547,136904231796948),(565,6510190621),(570,2150173130585465956269840052797468),(571,20605184107795874617124120365495451668),(584,14462715784781162397702),(607,139103724535895),(613,1013428677844263072),(617,127006546428054),(619,15436906723),(622,3726688205987186515988),(627,139101979811997),(630,76473007681314534593249460),(636,1139514613868953628),(644,1044962122512588998),(645,91263827615773),(658,1148557008771539137),(660,262474421489161483201370275844),(662,262463237744553761984366133254),(665,38387158331941711203450884),(668,1819482839713095684),(673,68726725271643),(674,1842020080779714564),(675,4686036011203013910615),(680,1639370194458083372),(681,1639378441399271468),(690,1135037413527748780),(695,110621398517228527652814911),(696,1648386740299874350),(704,119688342092277903646015517),(705,1144045712428294318),(706,9335174023513430990996),(707,17114833089),(711,125355600846953),(732,136904768757973),(739,68726724976693),(741,8523595835),(747,125906229469332),(773,1751936540138848260),(774,5704687624),(775,1769950938648330244),(776,1787965337157812228),(777,414377898519330836),(778,1751958533056086060),(779,1823994134176776196),(780,1842008532686258180),(781,486445941139333188),(782,3318031),(783,3350799),(784,69825498669085),(785,3318043),(787,3219749),(788,3252517),(790,3350821),(792,3252519),(793,1062963873215545519),(794,3350823),(795,1769972931565568044),(796,1787960941393371154),(797,1783483730447679532),(798,1801471740275482642),(799,1819512527466643500),(800,1842030525603495980),(803,143615855595693014157250052100),(804,14352044320389790793794),(805,14499618272979467206722),(806,14794766178158820032578),(807,118761551708181),(808,9334921800491338039446),(809,1139538264174731440),(811,3252549),(812,3318085),(813,62871780468320326447669384),(815,3252551),(817,14942340130748496445506),(818,3318097),(819,14610298737421724516418),(820,3318109),(821,80273342496875),(822,92368775725188),(823,262472305868950137102397882384),(825,1026900988382969956),(826,954843394345042004),(827,67103352950438941372235908),(828,119688231353262817271185436),(829,139649251729473),(830,864771401797632064),(832,1134987379439861884),(834,1143994578694602878),(841,963850593599782998),(844,1035908187637710950),(845,1008886589873487968),(846,810728206269186100),(848,7121298999746992775313),(853,657604719426961424),(860,127008962691241),(864,15053034108739421585474),(869,139102919524565),(879,544994935452770340),(880,9408974512256620175567),(881,563007134804353069),(882,563017030140862524),(883,91267988701235),(884,1035926878462746676),(885,37056632180424777868648959363538632844),(886,563007134804648013),(887,468429892288651341),(888,68725181653069),(889,1139516820744937641),(890,123314344747336099095494722),(891,1823994134915072006),(892,981897982156251301),(893,139102516584605),(897,54429382639636),(904,7600954872562059493510),(910,3837377668281373466660),(917,53332018856013),(922,2150098844208105591415719610859524),(929,88255422209552704338296836),(934,1117012568181407864),(936,127008761233577),(938,71939646349011352927617092),(940,1071984270032773325),(942,468429893160837125),(944,68725584339012),(945,140199679328406),(947,1116972980930379896),(949,8523358268),(951,69823350874141),(957,563017029469773901),(965,68726255476821),(972,801732001660903511),(978,20771398479259925572409339057071931438),(988,55531041947701),(992,1071986468787191953),(996,7932915189546505535589),(997,5704687638),(998,99517413433477),(999,12752167062),(1000,846776247090651269),(1001,69827377741886),(1002,51682885672982),(1003,563009333223923780),(1005,6510272582),(1006,46733271195701),(1007,1071984270166614182),(1008,140203706269907),(1009,1035926876180766772),(1010,51682885394454),(1011,138003206545556),(1012,122601385541654),(1013,31435871780660139377344516),(1014,563000534983155748),(1015,69827377725500),(1016,32988906012701),(1017,1067452076055625780),(1018,495453140528439366),(1019,17114833084),(1020,17114833125),(1021,13540387581146570522690),(1022,468429892288667684),(1023,1139538264443338948),(1024,116010624778388),(1025,139104999710901),(1026,140204713017532),(1027,8486529217774857560160),(1028,2039977),(1029,106115489931424),(1030,16980418748),(1031,262470492037476332793191841836),(1032,140203773083820),(1033,118209446748295),(1034,139100368904339),(1035,117110606307475),(1036,118761685950612),(1037,12751913107),(1038,125358352932996),(1039,139104999612573),(1040,16711868629),(1041,12819243073),(1042,12617949332),(1043,123708011520157),(1044,16980222140),(1045,69825498636368),(1046,1071984270166769833),(1047,139100368904340),(1048,8523538497),(1049,104465350074518),(1050,17114325164),(1051,9334899235208362213444),(1052,47834460618772),(1053,69825498669118),(1054,1139541563179573456),(1055,14161330326),(1056,1139534415481462938),(1057,46733808001044),(1058,56631627538470),(1059,83021651435585),(1060,572025878662783005),(1061,1071984268623085677),(1062,495453140528324615),(1063,1017933926738911410),(1064,274854729019115366590001463342),(1065,8523358256),(1066,140204713033950),(1067,32039670540121858879045636),(1068,468430992874152015),(1069,139100905971886),(1070,69827377741889),(1071,454892702778163205),(1072,9335079421529151479956),(1073,139101174407337),(1074,55531511914578),(1075,8523620432),(1076,3984965149814021595204),(1077,137454121795771),(1078,124259512500411),(1079,124259512541371),(1081,139100368904325),(1082,122604070346817),(1083,90713266470932),(1084,563000536660975669),(1085,12953321629),(1086,6510329873),(1087,8523620369),(1088,1026926273861558336),(1089,1044961022799618244),(1091,130857454665901),(1093,140204578291884),(1094,68723839246384),(1095,1071984268556165296),(1096,712712),(1097,1067421839351357493),(1098,1237000),(1099,98966516178965),(1100,55531511914516),(1101,106115489833105),(1102,106115489980583),(1103,8523620444),(1104,468429892288561160),(1105,1026919676791791668),(1106,1237012),(1107,563017029805252677),(1108,92369446412309),(1109,16980025518),(1110,12617949348),(1111,1017928977325973682),(1112,8523413691029863587990),(1113,5172603778516096750461322916217001),(1114,62871263824369476659413128),(1116,7084360464604760604757),(1117,563009333223923732),(1118,554002134774620228),(1119,7084401004151520624668),(1120,68725651431484),(1121,563000536661000252),(1122,1122324),(1123,1139538264443338916),(1124,382843355278901268),(1126,92370050818182),(1127,99517749108884),(1128,46732801359908),(1129,71333560125763489279221905),(1130,11275468809),(1131,572014334193705047),(1132,108311895253074),(1133,69825297104947),(1134,9335097462319832539309),(1135,8412372896833290051689),(1136,712724),(1137,13355458647),(1138,53332622876701),(1139,2150158270771006118239077111218180),(1140,8560329672983143260247),(1141,12147933247),(1142,1126026365982359730),(1143,14966071388),(1144,1220630),(1145,1237141),(1146,140204713033918),(1147,76471642496132496156229782),(1149,8560320698775009263749),(1150,139101979844796),(1151,3556835333),(1153,68725651243059),(1154,563000534983155732),(1155,3556950035),(1156,554003234286264358),(1157,69827377766462),(1158,69827377766465),(1159,117112082825237),(1160,1144031964371361887),(1161,137454121820307),(1162,127006479278144),(1163,382841706011574301),(1164,562985691106394148),(1165,999917878962200726),(1166,6510313559),(1168,12147916861),(1169,76169411045732989051043988),(1170,68723839205405),(1171,122604070322241),(1172,69827176357953),(1173,130857454641328),(1174,8523669591),(1175,4058752127208035762198),(1176,954848893044170884),(1177,2040037),(1178,16711950551),(1179,16980123808),(1180,16711950549),(1181,2040039),(1182,139650863194285),(1183,14362534021),(1184,8302007728900404797638),(1185,118761685827731),(1186,1117010915222388856),(1187,10133602312),(1188,1148555359034204353),(1189,140203236270257),(1190,8412580035474758303764),(1191,13356122247),(1192,314470321470415540720478142508),(1193,468430992404308006),(1195,140204712976574),(1197,106114684551325),(1198,12953493664),(1199,123709555318944),(1200,1013430327178879136),(1201,105011884302430),(1202,1144052858179518559),(1204,12952707139),(1205,127006345150639),(1206,56631157776406),(1207,139101174309024),(1208,140200686010534),(1209,1013431976379195542),(1210,1044962122310475847),(1211,139105000005820),(1212,69827377684542),(1213,56630687973398),(1214,116561924366501),(1215,116562259910788),(1216,140204712976553),(1217,140204511650014),(1218,124806717800596),(1220,981901280825409620),(1221,127005539614855),(1222,76473265985260157042860052),(1223,1144019870616305812),(1224,16711680064),(1225,1031423832416747653),(1228,1139548706582134934),(1229,495453140528439334),(1230,9335065928873889136809),(1231,1017928977191755954),(1232,11946737727),(1234,8301827554674377588872),(1235,6912925715),(1236,68725987065885),(1237,69827377684545),(1238,140200686035094),(1239,1044962122311090348),(1240,106114818891945),(1241,139101174472878),(1242,14942340133497879494722),(1243,140203706007731),(1245,69827377872958),(1246,140202632265900),(1247,9298194926832661831741),(1248,140204511576127),(1249,1135032458745126981),(1250,125355601207437),(1251,626468995062080373847106125993),(1252,99517144924293),(1253,1144039658134380649),(1254,1026937271394050132),(1255,123709958062287),(1256,140202833805519),(1257,1026919679208005684),(1258,1135032458745421929),(1259,140203236073608),(1260,1148544909915242646),(1261,140203236540585),(1262,126459139006569),(1263,563003285440184340),(1265,55531511914525),(1266,5704491016),(1267,56826191711672146827321412),(1268,382843355748802580),(1269,140204712902846),(1270,1139536062668251304),(1271,64079746868077093224218708),(1272,9371756706650973831197),(1273,6510313563),(1274,53332421550148),(1275,959366236432547907),(1276,6510305365),(1277,696339),(1278,77078171589914098054824056),(1279,16980402364),(1280,972894631594729605),(1281,6980165719),(1282,981897982156210240),(1283,62870636594536924620849285),(1284,468429892288643080),(1285,1144034165945630846),(1286,140203236565190),(1287,65543),(1288,490949539357368390),(1289,9371914346387263750270),(1290,16912310332),(1291,564565040150818899974614655124),(1292,8389484636),(1293,68725651243067),(1294,69827176046639),(1295,37782953708079374922121269),(1296,69825296998447),(1297,1220616),(1298,103366241058964),(1299,37480722203628425615786028),(1300,486445941139406933),(1301,37480722217145821701881905),(1302,2472124941596589654032),(1303,1639378441399271473),(1304,12751101975),(1305,140202632290485),(1306,1135025313731870844),(1307,68725651284013),(1308,495453140528414807),(1309,68725651284027),(1310,37782953708079925550268453),(1311,468430992873758767),(1312,4665266200863350616088533407465538),(1313,468430992672809039),(1314,139101174407316),(1315,1639378441399312433),(1316,1148545463832150192),(1317,486445941273698372),(1318,2515281262251981731506388558430236),(1319,139101174407332),(1320,12148064406),(1321,140200686092464),(1322,37480722217145821701881900),(1323,468429892825489444),(1324,20605184100368234123130393486312914948),(1325,1328598175904317446),(1326,2150185501824687082370019671310342),(1327,4575283464424686755886),(1328,8523702366),(1329,69825297129531),(1330,17114833077),(1331,2251609936497483573855380341899308),(1332,140203236507838),(1333,1026940575633997924),(1334,118211795779732),(1335,118761551274131),(1336,69827176439887),(1337,1040435979474034838),(1338,69827377504315),(1339,4612172464368527114300),(1340,207993875794555024665588318212),(1341,108312969494662),(1342,37782769240639187515318308),(1343,8389140539),(1344,57181114761233),(1345,1139536063003795624),(1346,1148557008368713906),(1347,6510329935),(1348,1148555359436914878),(1349,118211795386437),(1350,468430992873889839),(1351,76170185763930494244798588),(1352,1121495269704892468),(1353,968391031027835037),(1354,140204712763549),(1355,6375858196),(1356,743153319124181060),(1357,1144030860094988372),(1359,17046528094),(1361,123314344747337198137344066),(1362,140204712927439),(1363,1062977069368344687),(1365,69827377766429),(1366,269902968788186869195566759980),(1367,33551602663459632861003820),(1368,76471494859125663271723153),(1369,631424986680919950936589779111),(1370,68725987065941),(1371,1139510222534189204),(1372,69823350833199),(1373,127558852821167),(1374,117110606307485),(1375,117110941851805),(1376,1148524019999055964),(1377,981902380337037398),(1378,106115489988783),(1379,1148548762098712766),(1380,74961592143371466978656376),(1381,140204712902837),(1382,999917329072046230),(1383,108308875231240),(1384,50583642480708),(1385,69826371108929),(1386,1139540459775164573),(1387,140202632290476),(1390,999917878961684551),(1392,12684107838),(1393,959376134184804486),(1394,6510313551),(1395,959366238379032733),(1396,8560329707623531487365),(1397,468430992672546863),(1398,110621398427152135985020977),(1400,122408425186410819356295234),(1401,136903627808916),(1402,71939609680768615469858967),(1403,1139538263033880752),(1404,999917328870326343),(1405,999917328869679127),(1406,70126220933327874010955926),(1407,69825901322327),(1408,959366236432547868),(1409,106115489857681),(1410,1324115471964553303),(1411,139652338819167),(1412,69827377872990),(1413,140204511314095),(1414,17114833101),(1415,137997098647612),(1416,69826371108911),(1417,53331683303495),(1418,57181114851396),(1419,1842000837849948164),(1420,712711),(1421,563007134804754509),(1422,110016824845891427021455428),(1423,130307430326404),(1424,47834460635158),(1425,794703),(1426,468430992672825423),(1427,468430992672694351),(1428,97926828761958442332684358),(1429,2150158273189152981948456065581074),(1430,6979977283),(1431,6678284371163511226453),(1432,7674638256168252850309),(1433,6912983127),(1434,1148538315999994054),(1435,68723436593188),(1436,55531511914501),(1437,563017030878896181),(1438,131407076188294),(1439,14966907031),(1440,16980590821),(1441,16980082861),(1443,69521204589670402033369222),(1444,126455112474729),(1445,1139516821281767452),(1446,572024229798355023),(1447,1044961022799421613),(1449,129757876101284),(1450,972895731307823254),(1451,855781792648306775),(1452,959366237707739270),(1453,123709555335328),(1454,1148548759816749222),(1455,1035932380047982760),(1456,37480722203628425615786021),(1457,262471701406067351385574752260),(1458,468429893161099300),(1459,106115624304815),(1460,139649251811423),(1461,123709488275604),(1462,745559),(1463,1035925232349929606),(1464,68726255427613),(1465,1031423832416821381),(1466,972895731307823239),(1467,53332488708183),(1468,68725987041367),(1469,1126026915805282482),(1470,5704802357),(1471,69827377520690),(1472,118761551708293),(1473,68725986992195),(1475,3557007382),(1476,140202632265903),(1477,123709957603473),(1478,140204713132254),(1479,69825498636355),(1480,5839020054),(1481,140202833731774),(1482,9408852905719624155286),(1483,139104060186781),(1484,139104999710877),(1485,1139548160517480621),(1486,123709957972128),(1487,140202632405182),(1488,1071984268421734569),(1489,1076417492459208774),(1490,1013431975909269661),(1491,999917878962176135),(1492,1121518367436087431),(1493,106114684526737),(1494,139104127328388),(1495,180241),(1496,1148545463832068262),(1497,1130525566757953671),(1498,1040457422433755271),(1500,1148541614534877392),(1502,1139536612759666865),(1503,6979870728),(1504,436900846740094985),(1505,67103352950441143683924100),(1506,6913007703),(1507,1139529467276435661),(1508,999919528296767623),(1509,7563957791726800871560),(1510,140204712632477),(1512,14966071376),(1513,1062977070777794597),(1514,123709958062285),(1515,69521425955105635693084806),(1517,97867676172351),(1518,999919528296767638),(1519,1148557008301646017),(1520,1044961020786090148),(1521,906210194384796718875747663942),(1522,752158319288533062),(1523,4501446951832146714645),(1524,140200685912214),(1527,127005539770518),(1528,1144037465621381325),(1529,98410317651988),(1530,855766396599443476),(1532,10847153946333888954374),(1533,544996034964373574),(1534,125909249401001),(1535,127008962560169),(1536,2150175605558518084890695901233196),(1537,563003285440069692),(1538,119688268305299409180672066),(1539,846776247694762153),(1540,563017029805056045),(1541,6308946002),(1542,1035933475532513344),(1543,1013428127954256068),(1544,69825498636373),(1545,8264952061680121716788),(1546,56630687997974),(1547,127006345150633),(1548,8560320698774942154901),(1549,572025879535558743),(1550,68723839320093),(1551,563003285574426644),(1552,5704491030),(1554,106115624206397),(1555,138003005079700),(1556,140204712665277),(1558,8523726935),(1559,20605184100368234344513846969725632540),(1560,127007955689495),(1562,2576128491667288936085707345477676),(1563,544991085618315332),(1564,124808865546388),(1565,6510329933),(1566,7859069666459330330756),(1568,262463237744553761983627837444),(1569,2109625644048984270390312673910788),(1570,14315123807345938309124),(1571,1071984270166507670),(1572,130857387729065),(1573,1134986279256858705),(1574,3910970977696532979718),(1575,1008926177124515936),(1576,262470492037476332790507159556),(1577,122060287959187),(1578,1044931881915957381),(1580,954848888547090453),(1581,116558701961237),(1582,972894630655074437),(1583,1787965337493454852),(1584,8560329705974398263431),(1585,119687567288493311217205314),(1587,68725181423645),(1588,1148555359906676908),(1589,32039855016569794759639046),(1590,8523538514),(1591,54408155911284314405404804),(1592,1031444175731146949),(1593,1071983720276967590),(1594,46732801130504),(1595,69825498677328),(1596,68726725238869),(1597,1035932379846656168),(1598,32947139744644019507281964),(1599,1013428677374386321),(1600,69827377856604),(1601,7859195762300893053060),(1602,119989023840511190087385094),(1603,71335183677961894102401192),(1604,123709488275652),(1605,123709488275589),(1607,62870046285209169761992837),(1608,3394583752918373408805),(1609,139103456190638),(1611,1315079681447600149),(1612,468429893160902701),(1613,5839167541),(1614,15089914069593136472110),(1615,572013783833829438),(1616,563003285440045109),(1617,56631157776469),(1618,69827377872961),(1619,20771337592410081520240230993746149422),(1620,126457663250599),(1621,207994783005536658841307095046),(1622,69827377856572),(1623,123616465476733269268643844),(1624,69827377504309),(1627,21104030009139818081447655068085469228),(1628,1139536612959887380),(1629,495453140528382039),(1630,46733808074805),(1631,126457663250575),(1632,55531042127892),(1633,572025878461669447),(1634,572025877991931983),(1636,563017030409134125),(1637,4501505510174121058354),(1638,122609909424262),(1639,1476534279),(1640,123156577378391),(1641,1010191112170163812991679184962),(1642,4612176961917619044372),(1644,47834259300374),(1645,1044962122311188615),(1646,106114818867350),(1647,7181320242),(1648,138546988802140),(1649,1783483730917580844),(1650,140204712902849),(1651,468418346409451527),(1652,140203236565158),(1653,140204511576257),(1654,1139548710005153988),(1655,129757876101316),(1656,981897982156111924),(1657,68726724984883),(1658,1035947774888738918),(1659,1116978477548609557),(1660,57180980633668),(1661,140200685994144),(1662,9194094612),(1663,125907236135081),(1664,17114579116),(1665,119860593524904),(1666,10847153946333888954391),(1667,563009333223759925),(1668,67623992074276),(1669,14905446628856040955950),(1670,69822107671802179669229620),(1671,756690507694350397),(1672,1139538264443093156),(1673,468430992873914404),(1674,5838905373),(1676,1220695),(1677,2150158270771006118245676999983148),(1678,125906699329705),(1679,76775312702481815798055038),(1680,5839167517),(1681,980486293956976729561779175490),(1683,1148547662855119017),(1684,12953575596),(1685,9371648620262064889941),(1686,127006881947798),(1687,127005741097110),(1689,1071986469055627433),(1690,1842018981268070406),(1691,626455393059973521956687487112),(1692,468418896635412488),(1693,490925348289396781),(1694,906210496653136089734894305340),(1695,123709957988512),(1697,54432134520902),(1698,2576121063724932449364843182899244),(1699,10884056434532395089986),(1700,468425493705179204),(1701,69827176546391),(1703,486445941139456085),(1704,8560329705971915210887),(1705,15101075613),(1708,9371981942711529709673),(1709,1008892084881104917),(1711,139650124660884),(1712,106115557138601),(1714,6912925778),(1715,16980123822),(1716,1044962122311000230),(1717,123709554950289),(1719,1139536614974202025),(1720,9261310487120478986302),(1721,846776247426293908),(1722,8560329674632410701911),(1724,123709957578897),(1725,9408956494009484279928),(1726,8486529193585601749044),(1727,1044962118283944007),(1728,9408915964910768808070),(1729,14647268794461067984902),(1730,3136216737647807332357),(1731,109413353537668),(1732,2535563671855448907461402672087084),(1733,262463238002884740209226858500),(1734,16979968157),(1735,88255274473445787856699396),(1737,163857),(1738,1139548710005170348),(1740,8560329705972452130982),(1743,1139541010806177961),(1744,139101174464681),(1745,468427692258238472),(1746,97867676164243),(1747,8486371573100698812584),(1748,140204713025727),(1749,140204713025767),(1750,106114818867366),(1751,16711483492),(1754,1139537714687148200),(1755,139105000005837),(1757,7084410015749225414812),(1758,138001461330070),(1759,1139516821348810909),(1762,7859159740101682143365),(1763,32989308690452),(1764,8523143429417253658646),(1765,1035907085978312785),(1766,64381941429492603098791988),(1767,35737685041172),(1768,47833252274185),(1770,109414159007879),(1772,136349106503689),(1773,712721),(1774,1148557008368713915),(1776,3557007368),(1779,1148555359436939483),(1780,139101174407255),(1781,139103590424757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc23980750dad 0x69c4dd85e319c2 0x10d421d877907f2 0x150429d84310852) (w 0x1d662987bb0a7a 0x1f220d3c0cb152d 0x2dcc3e887a30b1e 0x23ac07d80fd0cd6)) (q (w 0x1b5c0d387290456 0x3384584827708e6 0x150429d89bb0bc6 0x1eec0d287890a7a) (w 0x1edc03a843f0ef2 0x7dc3c481a50886 0x63e0c782f280eb 0x34bc218c3490879))) (q (q (w 0x8ac40980fb07f6 0x5f469b82568877 0x6b44e4885b004e 0x8ac409843b0cd6) (w 0x2a5c54f40278e1e 0x9c39482bb0bee 0x6942f9853d0a82 0x9e0fb80750f12)) (q (w 0x694013847b14c1 0x17cc2468a9e804f 0x14f45fd40758f2e 0x9c03a41f78a7e) (w 0x14a43ed4027834a 0x2c9c1d08d4280eb 0x9b40938116834b 0xa144f442bb815a)))) (q (q (q (w 0x18c306443b819e 0x115e35787210887 0x131c42081270bd9 0x5d422b41278b9e) (w 0x131c0a4881f024e 0x115e26183e10b9e 0x17c4168858d05e5 0x2f7405682bb022e)) (q (w 0x131c0a284c31082 0x18c2908a088577 0x115c15d86af0f0a 0xf142e78b4107c2) (w 0x52222bc1750986 0x130c26383e10576 0x162c2df4127824e 0x49c3c685cf0bd2))) (q (q (w 0x52622b81750986 0x1b2c3568ddb0ee1 0x49c0a484c307c2 0x42457d8362824f) (w 0x3bc07986188293 0x345436642bb86da 0x1a940a3896e88af 0x11c608580630dfa)) (q (w 0x17b2294c05904bd 0x45e2e7811704da 0x9b66948a730365 0x9b429fc2af1685) (w 0x454059843d0692 0x2b608b800f015a 0xfe44208379028a 0xde405640b3893e))))) (q (q (q (q (w 0x2b624f884107f2 0x85c2ae8d2905ed 0x2b41588b970226 0x1c82056c0b31082) (w 0x115c059c71f02ea 0x33aa08ac17500d2 0x30c6c941178942 0x1b3c22bc6af04db)) (q (w 0x173c05688030e42 0x18c3564541828e 0x1b6449c86cc8a93 0x3454548872c8b17) (w 0x173c40184b10b16 0x150408a854102ea 0x24dc2e780ad1006 0x1cb2056c5cf1732))) (q (q (w 0x45638f8a9100d2 0x1aea2a0c8631339 0x1a407a8147175e 0x83c179458b9272) (w 0x162e2c589368b1b 0x12c46f48b870229 0x24dc07a81450d9a 0x37ac54141158b16)) (q (w 0x322458f85f08b17 0x3ec66e82af0e0a 0x45438382330016 0x322c0718412855f) (w 0x1c1c2dfc3f3087e 0x45415787050392 0x128c69f41c98b16 0x51462c810a855f)))) (q (q (q (w 0x10a46298bc28d6f 0x10fc64584ed0946 0x1c14056870707e6 0x72608a858b0392) (w 0x23f400944ed8a82 0x314c12c84a305da 0x25bc2df823301f6 0x10fc6448863104e)) (q (w 0x13b60e480ad09da 0x8544b785490d6d 0x2fcc12b45bf8e3e 0x39407d8cdc8d6f) (w 0x16fc072c22b0de6 0x7242768771104e 0xb4408d4115822a 0xfec07d8259016a))) (q (q (w 0xbb46d0411b8466 0x26ca0e4c96f04b2 0x16b42f682ed1066 0x16320e4c96f0392) (w 0x83a129c23104a6 0x65213ac2f304ea 0xbbc12a81cf19fa 0x25bc2f582751a52)) (q (w 0x3b405688270232 0xb546b3411984a6 0x174410782f304a7 0x46c41388970232) (w 0x4660e480ad104e 0x46e03182410d49 0x40a107c3151495 0x5f412b82230236)))))) (q (q (q (q (q (w 0x46413b82ed1366 0x39c44b81c901da 0x209c4b7821501ca 0x1aba072c1150802) (w 0x1502073c2151b26 0x291439040e581ca 0x39c0ba80b70196 0x42a073c11502ea)) (q (w 0x394389410399ee 0x186a08cc0e7126a 0x9dc2f8840b0a96 0x1c2c18a811b997a) (w 0x225c0e4c58f0dfa 0x3945418119022a 0x4640e48114842b 0x33c208cc0e51506))) (q (q (w 0x4d41cc82af0196 0x2e5c0a28119016e 0x2b454182150562 0x39607380e5022a) (w 0x3a4328811d025d 0x2b4009800d1a52 0x51408a8deb0802 0x17445cb85630ac2)) (q (w 0x1ea074c2b10bda 0x474098812f005a 0x13241eb83b1087a 0x16ac2e880e90946) (w 0x5142f685610ac6 0x39c05682b1172e 0x1ee46a810a805b 0x9dc65e830f1319)))) (q (q (q (w 0x225c056c5550be2 0x4540728deb005a 0x37ac016889708e2 0x2622016c11501ca) (w 0x33c2072cac302ea 0x127c09340e787b6 0x15fc1a0850e81d3 0x3f407d8306822b)) (q (w 0x283466686068233 0x2c246bf841e823b 0x42400c8104825f 0x28dc51d863a8033) (w 0x72625289ea8263 0x856506805919d1 0x10da13acc710821 0xabe2d585c1077e))) (q (q (w 0x215a177c45d06d9 0x1034204803b003a 0x141200ec1050216 0xdfc084803d007e) (w 0xc241858434877f 0x19d4549801488e3 0x42a276c46508da 0xc641ac810914f2)) (q (w 0x148426883bf09ca 0x158629585988a83 0x85a2c6c0f10e71 0xb0c52f42178462) (w 0x30c14882448b7f 0x167c44984fa8bd7 0xa1c122824102ae 0x5d403487728c37))))) (q (q (q (q (w 0x1b2e14d8d728ca3 0x1b5e25584a919e1 0x2ce39080690165 0x107a379c55516a5) (w 0x35223afc3ed08a2 0xe3423a47af8712 0x2c9c198835e88eb 0x1f262e689768f7b)) (q (w 0xd8a05fc0bf1909 0xd2421447d18a3e 0x16ac2bc84308fb3 0xd22218c6050c0e) (w 0x230420448038762 0x167c2ee8240903f 0x210625289728bbb 0x1f661bc849f0fb1))) (q (q (w 0x185a438c22b1509 0x1052442c0bd0192 0x63c45648898882 0x63e1158d6104ae) (w 0x107a449c22b0b69 0x2e9a45bc3ed0a86 0x22cc28748c1893e 0x14ac2d485d30baa)) (q (w 0x42a2eac9830ae6 0x31fa459c1091956 0x1544b848cb87c2 0x183a475c22b135a) (w 0x1ff420348f98176 0x23f6546880e8ffb 0x2406030805f0fd5 0x247e1e684690979)))) (q (q (q (w 0x3172284c3410a11 0x82414e4955806e 0x256624184248413 0x1f12444c3f31111) (w 0x6ca4b3c7171012 0x1c5a4b7ccdd0462 0x146420e84d518c2 0x1c5c0b58684930f)) (q (w 0x9cc12f4987930e 0x8cc48981830366 0x1c5a4c6c0fb1576 0x204c38b499582d2) (w 0x90c11180330d0a 0x265e0ab80b70e62 0x1d2438b816519b9 0x29c06b86dd050a))) (q (q (w 0x90c1228223132e 0x55c3c089950e62 0x1e0440c8995816e 0x113c04d8c50932f) (w 0x17c03083c7079a 0xd841af86f90d0a 0x10f41968341068a 0xdc187876d0f7e)) (q (w 0x268e57c8360933b 0x26b63c083f3061e 0x7640bd844f1a8d 0xee42c185070df2) (w 0xf3410f85930ace 0xcb41af83c5078e 0xc3c3b687bf087a 0x26b402f87170f6a))))))) (q (q (q (q (q (q (w 0xc3c54086bf09e2 0x10fc3cf8321133a 0x160e3c083f3132e 0x1c5a37cc3c50b31) (w 0x1be425d499d843e 0x11ec35f879f133a 0x1e7c1878a8109e2 0x265c3c0843f0b06)) (q (w 0x1c5c0b2898c89e3 0x13ac278841d130e 0x283a275c78112ce 0x199c278c61100be) (w 0x13ac4ca8a6c8b07 0x13bc53644eb8f02 0x13ae4ca878109d6 0x5ac277c0fb1425))) (q (q (w 0x2502275c4eb0e2e 0x344c3da46f98682 0x261e0198a6c9283 0xfcc208498d806e) (w 0x1ed46ac8d12932b 0xdcc2578436932f 0xd1468f49ad86de 0x2504257843d1373)) (q (w 0xcac1b783730232 0x55c40c843f1396 0xdc18787ab07e6 0x1a140548bee9283) (w 0xdc1f98439068a 0x55c4cb8941081e 0x13ac38b830f0f56 0x1eaa054c78112ce)))) (q (q (q (w 0x464054440f932e 0x1e044ca80a9806e 0x26564dc8d2c9283 0x13ba4cbc90f0485) (w 0x58c4ca4987930e 0x29b24c3c98709a6 0x1cc41218995816e 0x154a4dcc2230456)) (q (w 0x1a2c23d84b708ba 0x185c308843d0cce 0x26c196834d0662 0x5e434281b50a0a) (w 0x26e412d881319ba 0xfcc3b687bf077e 0xc6418986df09a2 0x12de4e587ab02ae))) (q (q (w 0x34a411888330365 0x12de25b816319ba 0x42412b835117c9 0x13bc0b18d291372) (w 0x103c26884b701da 0x1e7c0ab89870f6a 0x12de4e587ab087e 0x12ec5fc86350d81)) (q (w 0x2c941ac8351097a 0xd3424084ba930f 0x310c30885050cce 0x261c0858109013a) (w 0x2c941df83130632 0x103c2688a8d0dbe 0x1eac3b687bf0f6a 0xd345e88148881f))))) (q (q (q (q (w 0x26742b0434d86a2 0xd8c1e283d10d7e 0x184433c49878f3e 0x265c1228227050e) (w 0x404697873113e2 0x103c1f9876d01da 0x17c18c831302ae 0xd6425d84bd08a2)) (q (w 0x12dc4e587ab0e92 0x259c27587170152 0x1e044a0843f0f3e 0xc4c48781048627) (w 0x55c207854b130e 0x1e7c25b8749069a 0x2a44e58941087e 0xfcc4b384eb0e2e))) (q (q (w 0x13bc69743138f02 0xc4c272434d82ce 0x1cc44cb85a309c6 0x12dc3a4840f069a) (w 0x10fc3cf83f302ae 0x2a44e587ab1282 0x1e044b384eb0e2e 0x70c0de82e88153)) (q (w 0x205c0c086848627 0x13444808108869b 0x34a413587b51ab2 0x1db40b481610f56) (w 0x2a43c8871701da 0xbec38b440f92ce 0x13ae26a8512896f 0x15c60b80af0d09)))) (q (q (q (w 0x2be0b28bff1a52 0x34a417846798e2e 0x1afc1e7807485e3 0xbc40a281410f3e) (w 0x5dc0b986790f6a 0x1f1c2f586dd0f7e 0x1cc45b6815700d2 0x12ec1cf866680eb)) (q (w 0x2c1c1e787db0c22 0x4243cf86bf00ba 0x1db43df81450282 0x73409a879116da) (w 0x17ac36e80ed00ea 0x55c3c880690f8e 0x229406380bb016e 0x1faa02ec93f0e62))) (q (q (w 0x1db460b87b5067a 0x8fc2d18223002e 0x1b042f1407582ae 0x1d438b41358fda) (w 0x55c11f85a50846 0x9dc39880ed0f22 0x103c02e81cb1a52 0x1d6054878112ce)) (q (w 0x2aec1138caf0f69 0xa7421183a5026a 0x167c2d287e51872 0x14642f5823f0dba) (w 0x5c01b803300ea 0x1a43e381570eda 0x9dc39880ed0f22 0x259c054840f00ba)))))) (q (q (q (q (q (w 0xe9409a40338f02 0x1f940638423195e 0x9142cf85a5044e 0x5cc05787b5047e) (w 0x9dc0e5803302ee 0x3b4207873100ba 0x1a43e381570eda 0x259c3c080a90f22)) (q (w 0x121c5e081088067 0x354c3cf805d81ea 0x1cc42f586dd0f22 0x55c3c880690f8e) (w 0x97414d834c80eb 0x5840b38d291066 0x1e0401980750e2e 0x3362019c0a912ce))) (q (q (w 0x168c2728d5f01da 0x1e443988d190b4a 0x1d626c81571396 0x191407b8ccf0405) (w 0x77431f86370c2e 0x31c057c2e905ca 0xa1c1138225048a 0x55c3b687bf00ea)) (q (w 0x1d243c880690f8e 0x1e0403487c70a9e 0x259c01980a90f22 0x3dc4da87e480eb) (w 0xb940ee863f0c2e 0x31c1c6831305d2 0x89c11282450fda 0x1c5c0b48731050e)))) (q (q (q (w 0x1db43df80750f56 0x1e0403487c702ae 0xcc3a480a90f22 0x2af436e407592ce) (w 0x4d613b828d0e62 0x167c03a85e31676 0x1e443c080690f8e 0x259c01987490152)) (q (w 0x55c48c813480eb 0x1d2403a80690f8e 0x259c05487910066 0xcc3a482e90f02) (w 0x1cc406f8920826b 0x1f1c0ab80751232 0x1e44019874900d2 0x5ce3c089670152))) (q (q (w 0x150448083350fa1 0x1eac4e587b509a2 0x1db438b816904d6 0x55c03a89190e62) (w 0x1d243c080690f8e 0x259c05487910066 0xcc3a482e50582 0x2ba0b9c173023e)) (q (w 0x9ac3d58d590dc6 0xb043b687bf02d2 0x2e438b87c705ca 0x3d453f88e10032) (w 0x5cc36e87c7051a 0x1d448c8731026a 0x1f1c0ab80330e92 0x1e04054879100d2))))) (q (q (q (q (w 0xe0c18f403392ce 0x2a624f8bdc80eb 0x12f2057c0850419 0x166209ac4650de2) (w 0x33c20b9c5570a62 0x2220e5c3dd07ae 0x119c4f141cd83f6 0x7d640481f483f7)) (q (w 0xf7c57b420d9266 0xbc600480e284d7 0x1cc218fc34b0825 0x34d4085433d891a) (w 0xe0e40486fc869b 0x28e2073c3d501cd 0x24b439343d78ace 0x108e2b38b08881f))) (q (q (w 0x24a2a0c33906c1 0x9740c680510096 0xef42c481d10dd6 0x180c2de85bb0366) (w 0x16b411882330c0a 0xbe417982bf18f6 0xb5c49d82211756 0x16261a28b74877b)) (q (w 0x1bf22f5c2d91615 0x1cb42dd872d0a6a 0xbde14e82f68cf3 0x2c0a10bc21705e5) (w 0x107a104c95b0412 0x1bae24c8b0912ea 0x1bc610589b31779 0x33ba05ac2350169)))) (q (q (q (w 0x343211acc710aae 0x3ec26a8c6115d2 0x14646308ae90d3a 0x274c37484d50dfa) (w 0x1f96510880e8fa3 0x1fae59a8bc90691 0x18420e6c3c10399 0xd1a1e0c06100be)) (q (w 0x2eba490ca0d042a 0x18c1b1493f81da 0xf144334941865a 0x11041f9843492b7) (w 0x25d636b898292cf 0x1c8a4c3c48d15a5 0xdbc5f84997891a 0x26d658e840a933b))) (q (q (w 0x17e24dcc6ef18ed 0x88435048bd917a 0x15e425588548d43 0x142629185089393) (w 0xd7a2b7c56f0bf1 0x12241e385f5074e 0x27c607384c293c3 0xd7c1b2803f067d)) (q (w 0x283e1e384b49413 0xa545844a138912 0x1f4c3f782610bc2 0x19c50342618b86) (w 0x32442b8406852b 0x19e42db844a940f 0x1f45364a5f8962 0x2bc049814101c6)))))))) (q (q (q (q (q (q (q (w 0xf146b381ab010a 0x216004800f0976 0x2fa2057cce50679 0x297c246873101fa) (w 0x9744b18730867b 0x297c19e80fd17d2 0x1c6c4598a8092c7 0x2ba530c0630072)) (q (w 0x212057c87d08f6 0x2bc3528065067a 0x1cbc2268a5f043a 0x19e42db84b112c6) (w 0x2be1a28438810b 0x1ba44e98bb50df9 0x258e3088580867b 0x20ec3f24a5f891a))) (q (q (w 0xb9c17281b90b96 0x42a3f2c48d0596 0x138418c835914b2 0x159c2ca854b0fe6) (w 0x1f4c2fc85fb0b36 0x1fce1e287290e36 0x170c5848ccb067d 0x3040108c2f06c2)) (q (w 0x2741f8863d0c32 0xdb408581091a6a 0xfc6333865f0c9a 0x16c37e818118dd) (w 0xb3c40781b507e2 0x24394871b0fe6 0x36fa31ec5cb0072 0x1b1439782c10282)))) (q (q (q (w 0x18f422f845d1076 0x1f9438c8221091a 0xcf438d8729078e 0x21f43528c3b0972) (w 0xcf620d8867091a 0x18f611980fb04b5 0x1b142338a6d0e3d 0x65404c8a7b0282)) (q (w 0x1a74033802f004a 0x359c39740258c7a 0x8843e0402f88da 0x1f06240880e8c9b) (w 0xc223f9c0dd1b99 0x259c5d48153014e 0x259e10f86fc82a7 0x17da539c1bf09d1))) (q (q (w 0xfcc4d64a7995d6 0x51c45a49ad8be6 0x1f4c51788bc916b 0x1c9438c88530596) (w 0x22d435248bd8d16 0x1bf430b88bd00c6 0x42c02d805f00c2 0x3c04d867708f6)) (q (w 0xd41c8839701c6 0xdbc05b871b061e 0x1f44208811f0702 0x9d440c88210e5a) (w 0xdcc1f9836f135a 0x9dc15785ee806b 0x2e5c38c82cb0ed6 0x1b144d68c89072a))))) (q (q (q (q (w 0x21d426242af806a 0x364c35281cb0286 0x26b4157872f016e 0x206401a86c506e6) (w 0x1c640a2895e8397 0xd436289ad0396 0x72e146876a806b 0xd640c88f30069)) (q (w 0x1cb440c833d0fe5 0x3c17842af9042 0x414076891a801f 0x258a178c819016e) (w 0xbc423d80ef00c2 0x1b14082810b0076 0x2dc394871b055e 0x128c67842af9032))) (q (q (w 0x3b44b942f1893e 0xbc440c80b7020a 0xd601a82af0e46 0xabe29581830331) (w 0xd421f88670e45 0x32a40a0865a8bdf 0x10f401286c50306 0x18410d86110b02)) (q (w 0x3b401d80ef00b6 0x41408587190dfa 0x123419e87e5113e 0xf341e883c70d4a) (w 0x1ca438d85ef078a 0x1cb421f872307e6 0xa5210dc0350882 0x5f401786c50282)))) (q (q (q (w 0x87c07d80250d3a 0x1f9435286fd0e32 0x30ec43e83c5078e 0x123419e8867113e) (w 0xb9a012c7290e36 0x9439142958372 0xd4220872d087e 0xf1403f8c8e804b)) (q (w 0xcf443381390d3a 0x26c362805b091a 0x100438d8007013e 0x1a9400c810900be) (w 0x1cb421f8723175e 0x1fe10d80350882 0x1c6424682cb0275 0x1b14003807f0282))) (q (q (w 0x17c00c84010e36 0x86c5d786a50212 0x1e01a843f0e46 0x17c00380b914bd) (w 0x1ca438d80190212 0xd421f87230436 0xd421f8996800f 0x10c5678a6c80ff)) (q (w 0x1ca438d85810c22 0x1cb421f87230fa2 0x30403f80350882 0x1c080809d016e) (w 0x22cc4d1407f8436 0x1c080807f01e6 0x100438d821b004a 0x110439687d107e6)))))) (q (q (q (q (q (w 0xbc6174007806a 0xb0416a883b0fa6 0xfc2012c7290e36 0x1bf2017c10901e6) (w 0x1c640128d671066 0xf1c38d87290fca 0x1004433889f1876 0x26c036869c804b)) (q (w 0x50402d83c10132 0x11743628667005e 0x172c012872f1352 0x1c6411083c5113e) (w 0x30ec43383c70fca 0x21f4352871b0e52 0x11ec216841b067a 0x1c8c39687d1000e))) (q (q (w 0x1e01a8441087e 0x1cc423685870e5d 0x2502012c6c5000e 0x130c0a386a5078a) (w 0x10fc2528429098e 0x19e43e880070e62 0xd61938a6c805f 0x1fe0038ceb0e61)) (q (w 0x174c67882d7173d 0x1fe03f80070e62 0x154042c0850df9 0x10f402c808480ab) (w 0x1561f98ba700aa 0x1bf456b855f1a4d 0xdbc1a480070e62 0x1a7403b8ad680b3)))) (q (q (q (w 0x1fcc02c843d01f6 0x1cc41f9807f00aa 0x1560178723000e 0x1fcc035800b0259) (w 0xff404a8099008e 0x1a940a080730442 0x1c8c25d887d078a 0x12a436b847b005e)) (q (w 0x9402a80070e62 0x292005c02f0e46 0x1a9409486fd0422 0x14c02680b71b26) (w 0x1fcc08c839116ea 0x11045c08af30822 0x11b436283f30dae 0x1c39884a50e46))) (q (q (w 0x2a34189880e804b 0x158437e40559496 0xb1c653405983fa 0x1de53f82e705d2) (w 0xe545d8842b0821 0xf1402c81830a56 0x12ec1e380770dfa 0x117438d838108f6)) (q (w 0x1c8c1f986d70e52 0x1c640038731094a 0x1b8c47e40598016 0x31c42ab839a80ff) (w 0x164393807f0e4a 0xf1c352807300ee 0x29fc25d887d078a 0x1b14012872d0fa2))))) (q (q (q (q (w 0x1ca438d846d08ba 0xe0425484ab08f6 0x1294391800b0e32 0x9600387310dae) (w 0x9402ccb0d0e5d 0x9600387310dae 0x1cc2042c5cd1719 0x2bca02cc00700b2)) (q (w 0xfcc2208b8102a6 0x9421f89f0813b 0x1cc0298092814b 0x1a9410f843d07be) (w 0x364c37e80ed00b6 0x2dc3f981050216 0x294391846d0d8a 0x9402c83f306e6))) (q (q (w 0x14c4b3809280e7 0x3f421e40b9809a 0x1a941f980b90183 0x27439687d11502) (w 0x2bec1b040b9804a 0x26c094c3c10212 0x2c5433380b90d3a 0xc3c19183970722)) (q (w 0x1c8c22e807314da 0xfcc394871b014a 0x1cb41b983810fa2 0x16602c8025013a) (w 0x1da039c1430989 0x13445928a7f00fe 0x1ca438d83450e4e 0x1cb43e8800b0e32)))) (q (q (q (w 0x11742348025013a 0x1fe01283f30182 0x184405ccb230ccd 0x4b607780f30183) (w 0x29fc15780550e4d 0x1bf410f87290e36 0x2a0458a802b0d4a 0x29b4187832b006e)) (q (w 0x1f44005871900b2 0x1364012809d0e5a 0x1fc3f9845d08d2 0x4a433340558e46) (w 0x1a74187809b162a 0x1c6c3f9803514da 0x1cb43e883f30e52 0xd7a03fc025013a))) (q (q (w 0x23c1e281251516 0x2044634408f8126 0x1c410c808e8137 0x174c22c81130136) (w 0xd0c026805319e2 0x1a9407e843d065a 0x154392807f14c2 0x1004391846908ba)) (q (w 0x47c02c87d107e6 0x214397809d0e5a 0x14e0038731004a 0x2e9c2e989750fb1) (w 0xfcc029843f014a 0x9402c80070e62 0x156042872e80a7 0x1c398872308da))))))) (q (q (q (q (q (q (w 0x16602986c5004a 0x49c39789c11839 0x1c6402986c50ba6 0x9402c843f0016) (w 0x199a012c0070e62 0x9405240538782 0xefc620402580b2 0xca202cc4d1147e)) (q (w 0x23e203fc031072e 0xe7c0d2408f818e 0x9a40e381ea813b 0x145459f825e814b) (w 0x44e29581830fbe 0x1b3a092c8d5020d 0x22dc14041298186 0x290209dcc81195a))) (q (q (w 0x3cc6c5415389fa 0x3bc62f41a581de 0xb1c1618614838f 0x1da4034874a83d7) (w 0x9c40fc825e8423 0x9a412541f98312 0x2c43e742198456 0x1f3a055c0ab0432)) (q (w 0x9bc1398825014e 0x8ac26a80ab0b6a 0x1cdc14686cc8157 0x6245a781b28163) (w 0x369210cc0ab09aa 0x93a10dc2190456 0x9a60b784f503a6 0x2ac10c821b1b32)))) (q (q (q (w 0x264a055c22b09aa 0x267a10cc1711832 0xde412781b307fe 0x13d41a38c190ab2) (w 0x17b210dc00902e2 0x15c0fc885b1b2a 0x2374115818b0a26 0xc1c27941f989aa)) (q (w 0x135410c81f90aaa 0x1d1a0fcc0ab0456 0x86c184424f9062 0x144428782710316) (w 0x86e055822b09aa 0x306413442818ae6 0x9a611584d502de 0x8ac26a818b1aa1))) (q (q (w 0x1a042e18d4a855f 0x2ac15786930d0a 0xa040fc821b0ace 0x7e611584d50432) (w 0xfd463888830021 0x15c12f82730b6a 0x6cc115850d068e 0x7e426a8abb169e)) (q (w 0xc2c45842198aea 0x86e0c584d502e2 0x9ce27b88fb060d 0x86c07688f10495) (w 0x5c418585b504de 0x864289818b04e6 0x2d3c0d9822b0156 0x8660fc84d51576))))) (q (q (q (q (w 0x62c184817104e5 0x2ac26a85110a1e 0x19b20c5c21903f2 0x9cc0b481f982e2) (w 0x336a10cc4d50156 0x15d4006421b868a 0x13da139c307064a 0x6cc427827303f2)) (q (w 0x2ffc287818904d2 0x864055822b0a26 0x7e626a818b0436 0xc94006884f135d) (w 0x9a4184817109ee 0x86c10c80ab0456 0x62c0fc834109aa 0x3f44c540ab8a46))) (q (q (w 0x233c3b1898e82e3 0x5d4383418b8456 0x31c427941f98e0a 0x1df40ba878c8433) (w 0x9ce2d9841084d3 0x7841d5845110a1 0x285417185f90bee 0x170c59d838d0bb2)) (q (w 0x203a140c2870fde 0xb942f381dd070e 0xabe51b8a3b05d2 0x178c69e838d0ff5) (w 0x179422885c30fde 0x26ec3e983ab0b86 0xc9e2ea86fe864b 0x300219ec4a51af1)))) (q (q (q (w 0x30ec25c84bb08ba 0x22141f58cc08687 0x184312862b0c16 0x1c444a1439b80be) (w 0x10321f8c81301f6 0x5ec28343ff940e 0x166c5d1860888b3 0x6f42f144c38b82)) (q (w 0xd7a171c28b05c6 0x198c1d185510632 0xe1c50843198a7a 0x1842262c7af1902) (w 0x203c18c83a319ce 0x109420f83ed07de 0x18ec61a868d1612 0x2c2218cc63f0c82))) (q (q (w 0x49a263c7d303ce 0x37c3f9450d8942 0x16ce1538c068ac3 0x230208bc5d3022d) (w 0x148445043f987f2 0x179e29e8aae8bab 0x1ff22f7c32f12b1 0xe146174609862a)) (q (w 0x47610a811c870b 0x4c210ac0df142d 0x146c1df41319432 0x46e065811a877f) (w 0x162157ca19055d 0x7b404440598a36 0x1eca048c0990122 0x32c39741ed8a3e)))))) (q (q (q (q (q (w 0x1fb42a58bd28cb7 0xa1c18784051a0e 0x19b66948c16880b 0x4400683091419) (w 0x379a33bca0b0026 0x236427d46798ba6 0x32b236bc1690bae 0x347436b82770a96)) (q (w 0x80614582008daf 0x30b2388c94b1491 0x7a428847d98ace 0x29aa0f4c5a91116) (w 0xf541ed86770a42 0x14642b98679110e 0xac0cf46778be6 0x5942cc83db0652))) (q (q (w 0x2774109855919fe 0x19de28c86771692 0x9dc1438d1d0dd1 0x7f410e873f05d2) (w 0x1ecc67a83db02e6 0x163a0b9cb4913ba 0x4762b98113023a 0x128408e851f02e5)) (q (w 0x106c6808835094e 0x1004078867702ea 0x5ce28f86d4823b 0x54666f81510b4d) (w 0x4ba35cc41b0d71 0x2ac37e412f8932 0x135428c86ea8fcb 0x3c41f381750e2a)))) (q (q (q (w 0x47435c87170d72 0x272c0c2812e8d73 0x5d435c858f13aa 0x474078851907ce) (w 0x5440518c6a825f 0x10241a784611642 0x14843bd83e71072 0x123c2b7415181e2)) (q (w 0x5420c2c69706da 0x1e8c3ab81851a6a 0x1dec1f38cc50a42 0x272c0ba89d50b86) (w 0x61608e84fd01e2 0x61419b8c311641 0x616078841b0b1e 0x1c3a07cc3e701f1))) (q (q (w 0xbfc0a8434f85f6 0xf9c66285c31072 0x32c17d87e482a3 0x146420d834f02a2) (w 0x4bc07884d509fa 0x106c25b80f9030a 0x4bc08e80f10a32 0x1c5207cc18509aa)) (q (w 0x61426a841b05f6 0x3e409780f10a32 0x26ac39f40f982ea 0x1ba463386d51aa6) (w 0x14644ee8b490dae 0x10740ba81ed07ce 0x3e4078851f023a 0x171422885e481f3))))) (q (q (q (q (w 0x4be0ba8774823b 0xf3439541518f0a 0xbee0db84e2830b 0x1d1439b80f90e71) (w 0x107616b83ac869f 0x2e9a247c2910fe1 0x1a43bb44b7894a 0x50c6b546b982ea)) (q (w 0x9dc3b587b48daf 0x1e1c6bc8829094a 0x139c39f46eb82ea 0x128c6bc44e78dd6) (w 0x5d43c384e719ea 0x139c24f8d7889cf 0x1b5a273c1750f0e 0x1b5e2738777087e))) (q (q (w 0x1a43d884451ad5 0x139c3bb86d70f0e 0x68439f44e78286 0x14345cc85ed0f6a) (w 0x11145ad8cf50b9e 0x5d43bb86b90f62 0xf5467a450d8f0e 0x2f1c28684c1024e)) (q (w 0x1ddc35c87b1088a 0x1ed2093c78702ea 0x17b43fb85c11252 0x13340a2873f0256) (w 0x1ae43d88445024e 0x49e3c381750eee 0x161417a85350b71 0x1ae43bb87b1024e)))) (q (q (q (w 0x273a093c78702ea 0x1dac39f44458946 0x1ed441482770562 0x13065ea8127094a) (w 0x3a4260844519e9 0xb439f44c1824e 0x32c41787268a1b 0x10fc3bb8d93016e)) (q (w 0x49c26084e70d6a 0x13061d28cc2824f 0xe8e1d183a11611 0x271a273c0fd04bd) (w 0x8744ee85190aaa 0x1a438245359692 0x79c28345858e2a 0x1d41b041e383c6))) (q (q (w 0xf042a0407586c6 0xfac3de866710ae 0x202438a454187d2 0x1b5e07a8c148b73) (w 0x1bae2dc80f90f85 0x3c441c835b0215 0x116c52c435b8f86 0x1f5425c8043073e)) (q (w 0x1eec20f8c3b0976 0x1bac3ce83e70ed2 0xd5c590441f8192 0x334c07885450212) (w 0x32420f848308fa 0xf9c3b487bb06b6 0xd5e3e186eb0f3a 0x111a1adc2bf1139))))))))) (q (q (q (q (q (q (q (q (w 0x1bac200841f8836 0xfac635435786ae 0x111e206840907d2 0x215a23ec51b1495) (w 0xc542068cc1071a 0x1cae51384e08dd7 0x1dee230846f0cdd 0x7560ea83990ac9)) (q (w 0xe662a78c991959 0x7323eac485098d 0x1fb604a8099008e 0x17923f8c2d714d1) (w 0xb5c30285c1184a 0x23bc1e886a50442 0x2c25e80070e62 0x2c4778ce48fe7))) (q (q (w 0x1fcc39780070e62 0xf0469c83628017 0x15c434786910c96 0x1fce07a84248d23) (w 0xfc23fdc3230831 0x1a744a18c53076e 0x6c43a143f19026 0x20461e081088ffb)) (q (w 0x1a341b6855118f1 0x198c34a856e9027 0x14ac3ec87de8adf 0x1cbc0c187990306) (w 0x1e6639886fd097e 0x7f41e2884b09c1 0xfc23ecc853186e 0x8746238c55085e)))) (q (q (q (w 0x274c45187d90e32 0x20b43ef84cf065a 0x1cb4003871f0a22 0x136429581830706) (w 0x3f41a28d2c87e3 0x87431e8c550d3a 0x20da217c52b0306 0x228c13b87d98b36)) (q (w 0x1cbc3b585f713a6 0x1cb426c82cb1376 0x1c7c1f885670706 0xfc62178719000e) (w 0x3ec11988af04bd 0x59434e81b307f6 0x3294397469d82d6 0x35a42b3869d0de6))) (q (q (w 0x1c9426a8c49176a 0x14ac217871907e2 0x1cc43cc87210306 0x159c3ac43f18dfa) (w 0x27641f8442f9612 0x16c084469d8306 0x1a744eb875981da 0x16843a143f187e2)) (q (w 0x42c66080610736 0xfc61f886fc8d3b 0x1e660d9888b10d5 0x15741608ae10be1) (w 0x20ce39788258392 0x13444cd83bf1899 0x2ff43928d7d1073 0x181437e85670b52))))) (q (q (q (q (w 0x1ca416082c70c0e 0xfc43938d01036a 0x11f2425c3830e5a 0x16459c831d0bbe) (w 0x59403f81d6909f 0x1c9437e855919fe 0xb940fe8277109e 0x29fc4fd884b05ce)) (q (w 0xfc4393871b0e52 0x6d41c1872d0802 0x1fe68088331a02 0x1c942a588a308f9) (w 0xe0c396880d0be2 0x1bf42a58d329067 0x213c6c487251902 0x29fc50e85670ad2))) (q (q (w 0x20cc39785c31376 0x1dac4fd82770372 0x1cc4165885303fa 0x1c9c38d872900fe) (w 0x1fe1c1872d07e2 0x17ec0dc85c912a1 0x214c3b585f90b96 0x1cc41c082cb0e36)) (q (w 0x1fc23d84a505e2 0x34d203fc3f10e4e 0xf04085810901e6 0xbc64fd836d0cce) (w 0x6144fc871b0e52 0x1fc39188339646 0x78448485e080ff 0x2a34173855103b6)))) (q (q (q (w 0x29fc51b880f058e 0xd5a345c6630d16 0x1c8405980f91826 0x1fe1c1872d00fe) (w 0x27e40c28b2305e1 0x1cbc4d587209097 0x1cb438f80070166 0x12f2427c07f0706)) (q (w 0x11b41468875855e 0x945e287209107 0x1a2c02a489d8972 0x12f41e683c70902) (w 0x1c6c3948721004a 0x11ec28f884f0e62 0x1c8c1c1872d113a 0xfc4393807f0e3e))) (q (q (w 0xfc43938723178a 0x94501872080ab 0x1cb428f807f0e3e 0x22761f887270706) (w 0xcb43f184290e41 0x76c0f085069143 0x13445218be28a0f 0xe8434548a38a3e)) (q (w 0x1a342a88b290a86 0x28dc32086971146 0x147c09886571476 0x127407a892e8a87) (w 0x150c1b383690ae2 0x1ca432086830d2e 0x28dc51d84b10e36 0xda61c1872d0a3e)))))) (q (q (q (q (q (w 0x78e0f1850705cd 0xe0c396851f06d2 0x227439380850e5e 0x1cc402a847b1142) (w 0xfc403f871f109e 0x20c04f813886d3 0x17c1e0839d0107 0x18fc30e8349175e)) (q (w 0x29fc0f18a370262 0xcb439781050212 0x12dc21a80ed010a 0x94420843f094a) (w 0x1c9c38d87290fa2 0x1cc403f871f07e2 0x1cb41b48055109e 0x2ccc39340258706))) (q (q (w 0x94390836907e2 0x1c841f28d64804b 0x941f983f10e4e 0x1782012c07f0e3e) (w 0x15623484b5070e 0x5e45f485470e61 0x1ba44b6895301da 0x2cc39783f10e4e)) (q (w 0x1c641c1872d0836 0x1c7a03fc487004a 0x1fc390800b1066 0x1ba2005c0250e32) (w 0x1fe1c1872d07e2 0x15a416683190275 0x79458d89790732 0x27e42284d11472)))) (q (q (q (w 0x27c39882d716b9 0x28e4422856702f2 0x14c43f1872509a2 0xfc4393871b0e52) (w 0x3e403f802d0e5e 0x2c39183830e5a 0x64203fc0250e32 0x74c2f18ad70b3a)) (q (w 0x9dc2cc80f50a96 0x1cc408b8a5301ce 0xfc410e807f081e 0x9438c802d0e5e) (w 0x1fe37e800b0e46 0x1ca4237846105e1 0x193403d409f8e36 0x9dc2a580c51016))) (q (q (w 0x27c2f285e104c2 0x1ca458485670ad2 0x1cbc1f887270b86 0x9438c8723005a) (w 0x1fc39080070e3e 0x202c37e40b38016 0x126c04f85e504ee 0xb439785c30166)) (q (w 0x1c7c01287190e46 0x2c03f8721000e 0x225c6c986a4813f 0x1c6404f8145028e) (w 0x1c7c0058723004a 0x1e03f8721000e 0x2ff43628b710e49 0xb439786fd104e))))) (q (q (q (q (w 0x1c7a04fc0250e32 0x16a4680809f005e 0x1c3988949094a 0x2c391807f0e42) (w 0x1852003c0250e32 0x1841b2400b83c6 0xbe42b840a804b 0x299a03fc3bb197d)) (q (w 0x172c61d84bb0372 0x1dac4c38a211076 0x34fa04fc2cb05ce 0xa6c00340b3894e) (w 0x4e66138b9881cf 0x229a09dc2ab000d 0x129c56141918712 0x205c54742618942))) (q (q (w 0x25b214dc29b0d96 0x34a412e80ed12ca 0x106c11589710b66 0x19b2155c0690f66) (w 0xa6a178c22b0b66 0xbc4155817d0302 0x364547429b80d2 0x13542918b4e8557)) (q (w 0xc6621f896085e3 0x4ba1b4c4670efd 0x9bc0d9412f80d2 0xe1e13187648707) (w 0x2ff21c4c4ab13f9 0x8d450243bb89aa 0xfc41fa886c87e3 0x2aec1dd84d50366)))) (q (q (q (w 0x31241dc852709aa 0xaf615e80068777 0x103e0758b810cf9 0x12763c783570efd) (w 0x109e49984271465 0x240a283c27f1435 0x150e247829108da 0x2ad409a848b0039)) (q (w 0xf2a00ec0cb08ca 0x34021e5c36d18c6 0xd6c4b74547894a 0xd6e69487cf04ba) (w 0x184a10bc2171b4d 0x3e43c046138196 0x1834003461d8f22 0x152c1878bd28cdb))) (q (q (w 0x1b3c07c86cc8d07 0x2b0c07c89888d1b 0x1b164ae80068d4b 0x12e025804904b9) (w 0x1b2e3c380f90eed 0x14da374ca33000d 0x1bf62cb85950aae 0x166238ccabf000d)) (q (w 0x1bc629185550de2 0x4ca2c5c8630b15 0x173c2aa8b1f0062 0x912018c1390ba2) (w 0xa3c65681338382 0x127414d87148e37 0x11b4366429b8f1e 0x11cc40f471f88ca))))))) (q (q (q (q (q (q (w 0xeb44a58b6e8e43 0x1e1a391c97105e6 0x19443c146b98d72 0x1c9e09787848e4b) (w 0x239a394c469196d 0x9e43ee472d818e 0x1cc62cf8b3a8e5f 0x13323e8c287047e)) (q (w 0xa2c32043dd87ba 0x1cc63988240899b 0x199a3eec2d512d5 0x2ec08083c10bde) (w 0x15d41a085148bdf 0xe9e1d385e68fc7 0x202e36680db13dd 0x209e0ba8c1f06ad))) (q (q (w 0x10422b2c1d30ac9 0x21161f988338882 0x1a3fdc7fb0019 0x9dc601484f93ce) (w 0x21b623289e710c7 0x293244bc3150e09 0xc2a44ec4bb08a2 0x343c38a48a1801a)) (q (w 0x3844aa88009147 0x228c37f48019402 0xf760a183dc914f 0x2dea450c0111141) (w 0x23fa457c3f50b9e 0x15b42fd48b180c2 0x42405d83c08adb 0x22d63248c449167)))) (q (q (q (w 0x22de1478d3b0bc5 0x1c3230dc30f0c35 0x368a45ec93b0dae 0x2d5a460c6a311aa) (w 0xf5c16b86030b5a 0xf5e49d870d09a2 0xef446cc0cb00f5 0x20842138705000e)) (q (w 0x14642c383d70e0e 0x1a1dec52f0e16 0x12a468142a98552 0xef61de85ba87af) (w 0x1c52213ca810d45 0x9dc2a585df0be2 0x14743dc840d041e 0x1c0442545bb8196))) (q (q (w 0x11b44f148dd8e1e 0x244425c48e78e0a 0x23be410846d077a 0x23bc49988e70e15) (w 0x1c12473c6c30e12 0x208438341fb83f6 0x23be26c871505ea 0x1b0c158889b084d)) (q (w 0x1474477889703f6 0x1c54384893b0e1a 0x235444841fb9b5e 0x1c1c43d8141084f) (w 0x21ee0fd88e71042 0x21ec473cab50e09 0x1c5c38481fb091a 0x23541b241fb877a))))) (q (q (q (q (w 0x21ee49c81fa877b 0x23be0a388a900f5 0x24d40fd48f9828a 0x34846a986c291f7) (w 0x1c140fd88fb0e0e 0x2d2c2f841fb90f6 0x71c483487b88ce 0xdb4333861911f7)) (q (w 0xf0c5a448fd8916 0x17c47e48ff8a32 0x1c1c1f9814900c2 0x1c1455f8007090e) (w 0x11b423284690d86 0x12cc2288ce50e2a 0x23fc387870108f6 0x178a47fc1fb0e26))) (q (q (w 0x1654301854b0b82 0x1a8413b829d0af6 0x240e110846d0d86 0xf1448185870e29) (w 0xb5c43e86a30976 0xab435048ff91fe 0xf4423d8d010d46 0x23fc16b84bd0972)) (q (w 0x150c56080068d43 0x1a8436185870e2a 0x6b4003458791fe 0x161e2c38716835b) (w 0x1a8603080c7020d 0x10fc47fcddb0e0d 0x240e2c386a30e12 0x75404c805b1121)))) (q (q (q (w 0x15cc388864d0a46 0x8840a383e100d2 0x10fc38387171206 0x7ec38985870e12) (w 0x1c4623d87f283ab 0x75438683350992 0x1c1c48183e1028e 0x7562c38709087e)) (q (w 0x240e2c388cb0e11 0x75448188ff0d45 0x23fc49f884091ff 0x1c240ea89030d46) (w 0x19b20eac7170b0e 0x1c1c25280631466 0x7ec389870501f2 0x161c38481d50e2e))) (q (q (w 0x1c1c2528b8a8cdb 0x1c4c0ea870501f2 0x161c384814703f6 0x75633686a30e2e) (w 0x23422c3c48d1569 0x32c2d185a109ba 0x2d24284858e89bb 0x25c598806a8cdb)) (q (w 0x165c2aa853680d7 0x12344d487150b2a 0x8842db83b90762 0x32a46ea83488763) (w 0xcb436188c10762 0x16046c185f88a6f 0xb041a48039091a 0x1c0436185370762)))))) (q (q (q (q (q (w 0x754460870d0e1e 0xd260fd8713065a 0x1ae03f880300d5 0x1ac026895b012d) (w 0x230411083490282 0x1ae0ea832d00fe 0xd2638280f10e0d 0x2e1a1d8c89f03a9)) (q (w 0x113c3338a4d038e 0x1c2c2ad81b11a06 0x162c3788595000e 0x15dc4338b23078a) (w 0x1c3c38082211ace 0x1c540ea87af1182 0x1ac2c287070682 0x23740fd8713065a))) (q (q (w 0x12cc2b745378762 0x1174433856f878e 0xec43d785370b86 0x1c040ea806b09fa) (w 0x27a035c32d0e1e 0x77c041409f891a 0x17c1e081c7020a 0x2c3438a408380c2)) (q (w 0x77e227845d1a06 0x17c54988fd000d 0xd7c1b181b1061e 0x10043d784b31652) (w 0x42401081c68763 0xec404183610216 0x199c03b861f0caa 0x1ebc526836d0c92)))) (q (q (q (w 0x77c010c11f0802 0x1c04591809f0e2e 0x1bfc460808b0e1e 0x340a041c32d00d6) (w 0xd0404141df9796 0xb1c16186408107 0xec60bf80c31b9e 0x1c2c267830f0ff9)) (q (w 0x2d64055889314da 0x18b42e683b1000e 0x2c8c04f836d0e2e 0x1b0c22f846d0e2a) (w 0x1c3c38083f30106 0x1ac37f832d0f5e 0x212c3824083868a 0x20e38787010106))) (q (q (w 0xcb404187db0e0d 0xec606e8c3c8107 0x2ac46689c50125 0x1c2b08089144a) (w 0x9dc451828703b2 0x1dc157880f03fa 0x215438a8a3b146e 0x1c141a083450ae6)) (q (w 0x212c24087070e2e 0xf3423d891d113e 0x12f425c83c5078e 0x1c3c38088c10106) (w 0x20e03586ff065a 0x8425e83cd0d15 0x20c38688830d86 0x1c1c59188c10116))))) (q (q (q (q (w 0x212c382832d0fb6 0x1ac37f87010e1e 0x27c04287168107 0x1ac37f87010e1e) (w 0x11ec24080830e2a 0x21458683d6855f 0x117404143d79392 0x1c1c25c83d70e2a)) (q (w 0x27c38b832d0fb6 0x1c04387806b0dfe 0x24ec389406b855e 0x37c00340838e1a) (w 0x1764453828701bf 0x238438342af8dfe 0x7ec076818a8a6f 0x187e0da89bc8ac3))) (q (q (w 0x2412241c483150d 0x1dac37f4655850e 0x14de05b85368de3 0x11ec21e83e513bd) (w 0x7c40c6894f156a 0x2dc49d822b14a2 0x1c1423288b90a6e 0x16f422080ed03f6)) (q (w 0x2dc08287150a6e 0x8ac4678d00831b 0x1c5c45c842d0883 0x62c0fd8465113e) (w 0x7ec23288b90b7a 0x14de0c687150e0a 0x16f61bc84a90fd5 0x14de0c68af30a6d)))) (q (q (q (w 0x1092117c22f000d 0x24ec38683350ac2 0x4122b0c47b000e 0x1ebe44880f50bde) (w 0x17be08285ef0211 0x2de425c84690f5d 0x11ec3d7c70f0e02 0x1fae22e84b88fb7)) (q (w 0x1c542b087db0e0d 0x158629b8707031a 0x1c4d584410e2d 0x1eba220c1fb0dfe) (w 0x1c1c2b08441090e 0x63638a818d0a6e 0x3422220c0c31b9d 0xc4c1748b3b036e))) (q (q (w 0xacc00345378506 0x5860b080068567 0x1a124c249000d 0x1f34003424d849a) (w 0x1ebe3e780068ac3 0x1a125c24b000d 0x94400342a7854e 0x38e11b80e284a3)) (q (w 0x1a06dc0db000d 0x36400340d581aa 0x386070800681b3 0x1a0b3c167000d) (w 0x8b4003422b8456 0x5a60b48006845b 0x5da0b7c16f000d 0xadc0034177846e)))))))) (q (q (q (q (q (q (w 0xad615a8006856f 0x1a3e6c82f000d 0x22fc00347cf915a 0x1ff643980068fb7) (w 0x1a150c2a1000d 0x248c0034803919e 0x216e42d8006905f 0x1a0f8c1f1000d)) (q (w 0x8dc15f4873930a 0x228e5228006857f 0x1a456ca4f000d 0x2a4c00348b99596) (w 0x3ae0758006917f 0x1a460cae7000d 0x27b400348cd9602 0xbae1758006919f))) (q (q (w 0x1a468c9f7000d 0x175c00348dd96e6 0x23f659780068baf 0x1a37dc6fb000d) (w 0x2d7c00348ff95c6 0xdee1bd80069207 0x1a482c999000d 0x357c0034911956e)) (q (w 0x248e6b080069237 0x1a494cd2f000d 0x2184003493f9a3a 0x250611b8c8690c3) (w 0x1a40ac815000d 0x299400349439ade 0x23de11b88f69293 0x1a4a7c2371b75)))) (q (q (q (w 0x8dc25f45b38b66 0x85610a8006897f 0x1a455c8ab000d 0x8dc1a544ed89da) (w 0x224e44980068697 0x1a0c7c18f000d 0x8dc18f4817902e 0x23ae4758006863f)) (q (w 0x1a438c871000d 0x8dc32d40ab8156 0x62e0c580068cb7 0x1a007c237001d) (w 0x8dc6da42298452 0x254e5288006846f 0x1a207c40f000d 0xaac003429b8536))) (q (q (w 0x202e40580068557 0x1a2c5c58b000d 0x21b400342f185e2 0x1e400800690db) (w 0xc7618e884310bd 0x20063be893b0eed 0x31440fc277103d 0x514346877108e6)) (q (w 0x1e12421c02d093a 0x11cc383893f11fa 0x514346877118ce 0x210e421802d093a) (w 0x217e0688d850489 0x1b146338d530d19 0x1dc4016849d1086 0x115e1f084569087))))) (q (q (q (q (w 0x98432684230f21 0x51c264854b08f6 0x9b42cf86af0bc6 0x1b3c1488457091e) (w 0x1c1a211c02d0f1e 0x159c584879107fa 0x152c264864d08f6 0x167c35785e3028e)) (q (w 0x1b3c148848f04da 0x108c1ed802d0f1e 0x34a40c743fd9aa6 0xff411587070b66) (w 0x14bc6768976831f 0x16bc559851487fb 0x12ac08a857f0b52 0x5d43c344238682))) (q (q (w 0xfcc13a44579002 0x21cc27b448f887e 0x133613e84cc8a2b 0xbea250c4a11af1) (w 0x12a430042fb837a 0x2eb4644452f8ba6 0x199a2bfc5f11916 0x16ce06386111876)) (q (w 0x1ca1abc17506ad 0x2e1c363807387c2 0x3b421f8baf0d4e 0xf74353480192e6) (w 0x28145c38baf0d8e 0x253c2f8874690e7 0xb0449e81430fa6 0x8cc353825f0122)))) (q (q (q (w 0xd84184805b00c6 0xc8c58f881d072e 0x1cf42908c89061e 0xcb437f81830776) (w 0x11ec0768439015e 0x10fc37c849f140a 0x1d14252874907e6 0x127c43940919276)) (q (w 0x2441f9843f0df2 0x14841f8873c8123 0x104a1ddc93b0e8a 0x24420780af11e6) (w 0x103a048c3f3087e 0x10fc0488ba71002 0x354c3cd409187e6 0xfc624688e4815f))) (q (q (w 0x103e18a8a7d0c11 0x179459d838d0aa1 0x17c43c74551850e 0x164237cc277050e) (w 0x300a400c8f5014a 0x119432a8287080a 0x21ce04f8782880b 0x1b3a1d6c3ad042d)) (q (w 0x26cc14e878f0a86 0x15ec4db89b091e7 0x1c1c20e892311e6 0x1ce40c782d70f06) (w 0x1e344048706883b 0x248e41a860291e7 0xfd61fb83f51141 0x1cc21fbc0570a51)))))) (q (q (q (q (q (w 0x296c22c4529850e 0xd5c2c24459909a 0x178c2ce8c0a8b0b 0x29fc31f41bd837a) (w 0x2c640ee86f7037a 0x1c3c492828d05ca 0x6f62c280870e02 0x109c110814705f1)) (q (w 0x1bfc0ea87d30582 0x16144d48709037a 0x8d468141bd8d86 0x8865a4858f0cda) (w 0x2e0420980a708e1 0x88405483f9093e 0x193a053c43f07e6 0x3b4082843f07e6))) (q (q (w 0x191a11ac9730153 0x41451081b901de 0x232c37f88530ed6 0xd8403188d500be) (w 0x10e21fcc5cb0362 0x1c2c18783f9065a 0x2dac05b82750822 0x8d423d84a3093e)) (q (w 0xfcc05488410e2e 0x1162053c0a7087e 0x1c345a48335134e 0x1c5c30385670ae6) (w 0x7740de847b1062 0x229c49282e50582 0x161403487010d86 0x2a637f80a70e0e)))) (q (q (q (w 0x2354250814303bd 0x19ec5c9889100b6 0x1bfc053870703fa 0x1bfc17482c10152) (w 0x109a0dec6ff05ca 0x1c4468041df8286 0x2cc490870d066a 0x2a40ef821502de)) (q (w 0xa1c157827704a2 0x1c1c2c286ff037a 0x1c1c37f867b014e 0xa4c29640a9814e) (w 0xa3c3508c408167 0xcdc05986c30e32 0xb3c16683ef0fe6 0x25e407a8c6d0932))) (q (q (w 0x1c1c2c287010e1e 0x2ce05481d5014e 0xb3c3f9832f10a1 0x2db44968c2d0932) (w 0x32b42f2838d12f2 0x2a40ea85c30166 0x1c3c05387070b0a 0x120c38440a78e02)) (q (w 0xfc30c40a9814e 0x3d421280190212 0x12e461d845d06da 0x1614380870f010e) (w 0x121c05480a70e12 0x1c5a043c0a70e12 0x2c8c36040a9813e 0xd0c1438b3b0bca))))) (q (q (q (q (w 0x57a059c1dd0c82 0x31c05d870d00b2 0x170448c82411512 0x11ec31480b30b3e) (w 0x1c0438783430c76 0xba40ee82c10e2e 0x1c2429b8265050e 0x1bfa02cc1d50dfe)) (q (w 0x29c0ea805914fe 0x1904167890a80b3 0x29c423480b386da 0x1c3c22e87010b86) (w 0x31c05d84f082df 0x1174333816f0e36 0x1c3c38085e508d2 0x29c38485c314e2))) (q (q (w 0x1c3c059416f80b2 0x1c242e18a710e02 0x1faa059c28f014e 0x247c05941bd88fe) (w 0x1c2402c816f037a 0x12342e540b3814e 0x29c384805902df 0x2da44d440598166)) (q (w 0x1b0a059c1d50be6 0x29c38480b30e32 0x88454040b380b2 0x29c38488bf061e) (w 0x1aa0dec0870e0e 0xcac21e80ab1692 0x2a22004c00901fa 0x94426b82b3106a)))) (q (q (w 0x241be8a7b006a 0x174c25481111126 0x29c384837906e6 0x1c1c45f80df07e6) (w 0xdc1264009810e 0x1c1c45f822b01be 0x8843834111810e 0x46421e41df810e)) (w 0x1c1c45f83f30222 0x1c240ef806b010e 0x6b814e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,118761551077428),(4,77077101633695984814858292),(5,963149390935632318125123780652),(6,119860593524869),(7,85771907293237),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,180229),(14,563008234047840309),(16,19641303494712592281630880942177478194324998463504),(18,57179973910533),(19,876630),(22,16980385985),(23,262468980880201815603684622340),(24,626473528718299300854116884628),(25,139649050722388),(26,1031442526463230085),(37,12751806599),(39,122607224676495),(40,13825794191),(41,32039854985043497655091209),(42,563017030140936269),(44,959359087996248117),(46,794711),(52,139102516093015),(53,67103426728387146704429108),(57,1013431976445845649),(58,97926828761958441661038596),(59,309517049676330112222436532272),(61,11275468820),(62,108313439338637),(63,15436669071),(65,11275272294),(66,17114833118),(67,117109263638615),(71,1769950940997263366),(72,8523409190181766955072),(77,1148555358832640172),(78,468430991934496847),(79,572015433302425665),(82,12819341489),(83,123709353689209),(84,9371702652462476836929),(85,15504023604),(86,1139536605510803476),(87,1116998820997038176),(88,7822284264151601283133),(89,959372834777309305),(90,7748474768760792842387),(92,14610298741270820520002),(95,14647097636781151133702),(96,262472608100382516160592134148),(102,468429890140741637),(105,468430992672219143),(106,86321663205428),(108,117107988783156),(109,86321663090740),(111,117108525670452),(112,117107988668468),(113,702643465285042229),(114,9335034403677772824780),(115,106115557081140),(116,1139534415481471191),(117,118761551192116),(120,66527433515093),(124,123703179010133),(127,15089819494550180372486),(129,1116978477548609544),(137,1071983719874019497),(138,9408884439714182652111),(139,140202833830081),(140,118210721669252),(141,9334520931189321662517),(142,68725852823612),(145,4612122900578537996300),(146,92368640589844),(147,1139537164662710374),(148,963856087936049173),(150,32040113293503725117300740),(151,1139536058171293783),(152,1783494178090000430),(153,490925348289355796),(154,68725986992205),(156,9335011875782755852436),(157,139101174472756),(164,8191322758102626467848),(167,1062977067220328529),(168,1139536064413335652),(169,311992023466418580665611681858),(170,544992186539229222),(174,1315079681447600132),(175,1315106069726666756),(176,95119098552372),(179,92919806599220),(180,125905424130100),(182,69277353599062),(183,8523620411),(184,127008022872199),(185,1035913684323213340),(186,16979255381),(187,1026915284114505781),(189,161631296610310),(191,35738289086493),(194,6510256205),(197,105563183808564),(198,138555176583265),(199,123709421002838),(200,68727664648261),(201,544996034964398118),(208,12684615745),(210,32038969482774016138862596),(211,52232507088949),(212,307041168638461097597651427356),(214,103366039478324),(215,57181114834952),(216,57181383213061),(217,12483674284),(222,65894316238663747472097297),(226,1071984268623061157),(227,218257487486980),(228,1148557008301646014),(229,69827377504285),(230,16040190086),(234,12953387134),(239,981901828030406761),(241,468430990793515055),(244,77078282337941882249027756),(245,1751958533525987372),(246,1135033558257049705),(248,11745280052),(249,1144045712428351662),(250,1139547610224959575),(251,66527634972742),(252,139102583947432),(253,16711688360),(255,4362461201),(256,68723839180817),(260,106113610784913),(262,139104932765783),(263,486445941273698389),(264,558512880086581315),(267,1035934029919518888),(268,71335183677961896652873934),(269,1044962122311327879),(276,1031441424602669108),(277,1466420),(278,12550823988),(279,12013690932),(283,1139537714687049781),(291,3910970979345934680080),(292,103366039732276),(293,103366039601204),(294,97867541938228),(295,1135012667737473111),(296,103365100077108),(297,16980123839),(304,9408852910117939150934),(305,14563614787),(306,68723839320117),(308,1139547059529613432),(309,1139538262832316561),(310,3557007377),(312,1071984270167023791),(313,118761551593651),(317,8781695141208057888974),(320,38388006918186353922916405),(324,468429890140667909),(330,35738289152045),(331,454899300049461268),(332,307041168527758110209454997532),(333,9298122889581065871412),(334,106115557081245),(335,123709353689208),(336,103915527053364),(337,32988905766917),(338,1026943868463816800),(339,106115557072948),(340,106115556941876),(341,9298118361792853803060),(345,103915459944500),(346,139100905906228),(347,139100905775156),(349,32039854985043497655132164),(350,9408969986661927780404),(351,1135011021691519029),(354,14905541226988472623148),(361,140200686117036),(369,563017027993190445),(373,106115691323444),(375,1010196854899879905402200621122),(376,127008962355252),(378,1139536064345866327),(379,7121298993149788815517),(381,468429893160804397),(382,80273342496835),(387,108311694327940),(388,109411205955716),(389,116008275722372),(390,124804368744580),(393,7315398701),(396,1013430327111753888),(397,68726255427661),(398,454910295165534213),(399,65289853518007069492412469),(402,314474552821518694062750154812),(403,1148544913472225344),(404,116561924366468),(405,125358017388676),(414,1148541614467293329),(415,12027736550504854511622),(417,309517049934656581350313017388),(419,117661570228358),(420,963886879765110888),(421,702644564997996597),(422,1842018981267963910),(423,9150598488138068787264),(425,1463717712080592900),(427,8322211925),(429,1135013220513448086),(436,9298113844446847803421),(438,15053020595190753755202),(440,112709740839044),(442,468429893161197645),(443,113809252466820),(445,4612231009514147192884),(446,120406322233476),(447,544992186538844167),(449,138001394286764),(450,2515281262251981731508037960089628),(451,16644776003),(452,9408956492909435781240),(457,1044961022799651021),(460,4686036001857030864941),(461,1319610221861552137),(465,69827377635407),(467,4095636590562067726380),(468,38387453479846891496267846),(470,126456790761660),(471,19949084011750378241654793),(472,959359090143961222),(477,69823509822540955417124928),(478,756683909215420484),(479,544992186539458567),(480,218257487446025),(481,140203303690433),(485,8276203598841108847657971733774353),(487,68725986926609),(491,140204712845480),(494,1013428677172764817),(504,69825498619933),(506,117112150016204),(507,109414159106183),(510,1139547610291929276),(511,32039928803546090068017158),(513,4501446957881608257557),(514,70126146709437536547643445),(519,4612154448319676391460),(526,140202094542912),(527,136904231780439),(528,1026926276277772352),(529,1148545463832207567),(532,1013431976379195590),(535,70126147159856875731656798),(536,77077507502623843809411206),(541,382843356084346909),(544,35737685041181),(545,5704687633),(546,123709555400911),(547,3911124121526621863942),(555,9335088446873300566118),(565,6510190621),(570,2211045119104011747347490360803356),(571,20605184107795874617124120365495451668),(574,544994935452770372),(577,6510272591),(583,8449622215536330580174),(584,14462715784781162397702),(590,138552828133500),(603,9408852906269715611783),(607,139103723774005),(608,69827377619015),(609,77077212210552893074104390),(610,572025879132741702),(611,69827377741871),(613,1013428677844263072),(614,15089999660526313381934),(617,127006546428054),(619,15436906723),(622,55531981676597),(627,968378385436033159),(629,1044962122512515238),(630,4361203381411245748106015319760948),(631,1144032512986611838),(636,1139514613868953628),(643,68725651234869),(644,127008962699471),(645,91263827615773),(646,1139537164662259776),(650,8560320682279046381620),(658,1148557008771539137),(660,563009331411722260),(663,140203706245335),(665,38387158331941711203450884),(666,9335088446322269692009),(667,68723839246381),(668,1819482839713095684),(671,16980123821),(672,17614380569794185001388762192549527556),(673,68725986730013),(674,1842020080779714564),(675,140202833797292),(676,116557896908809),(680,110016861820443816769265708),(681,1639378441399271468),(688,95118292983860),(690,1135037413527748797),(694,572008835024666671),(695,21103969149531304502127684517634867266),(696,1648386740299874350),(703,1139534415213011132),(704,119688342092277903646015517),(705,32039854985043497655091204),(707,69827377766485),(708,1040450275608535175),(709,16980123700),(710,7896071221203576725568),(711,125355600846953),(729,17614238570641620622588729482119626758),(732,16913473660),(733,6198569935059070517301),(734,1148544363515281623),(735,37480722140570883134464046),(739,68726724976693),(741,8523595835),(746,544991085953859592),(747,125905423990836),(750,563017579627978772),(755,4095636594410358423596),(757,140204511338671),(759,262472608100432061257272958998),(772,468429892758446116),(773,1751936540138848260),(774,5704687624),(775,1769950938648330244),(776,1787965337157812228),(777,50583239565348),(778,1751958533056086060),(779,1823994134176776196),(780,1842008532686258180),(781,70126146709422142042578964),(782,9371959417022582866041),(783,140202632265773),(784,69825498669085),(785,3318043),(787,3219749),(788,3252517),(790,3350821),(792,3252519),(793,1062963873215545519),(794,3350823),(795,1769972931565568044),(796,1787960941393371154),(797,1783483730447679532),(798,14429765779),(799,1819512527466643500),(800,1842030525603495980),(803,143615855595693014157250052100),(804,14352044320389790793794),(805,14499618272979467206722),(806,1071986468787331217),(807,118761551708181),(808,1139533859148005463),(809,1139538264174731440),(810,563000535318700052),(811,3252549),(812,3318085),(813,1134975281522974741),(815,3252551),(817,14942340130748496445506),(818,3318097),(819,14610298737421724516418),(820,3318109),(821,80273342496875),(823,262472305868950137102397882384),(825,1026900988382969956),(826,954843394345042004),(827,9408852904067873054825),(828,140203236532443),(830,864771401797632064),(832,1134987379439861884),(833,1044961014946766885),(834,1143994578694602878),(837,20771337627079958997007374020858363969),(838,8301998720048258031644),(840,20937592543553154054227870507455594514),(841,963850593599782998),(844,1035908187637710950),(845,1008886589873487968),(846,31435797935126604023234580),(848,3556950021),(850,68010121097625910757654649),(853,657604719426961424),(859,855775192692465684),(860,1139537163924217958),(866,12953321524),(869,8486515701484524347494),(875,6912925781),(879,544994935452770340),(880,9408974512256620175567),(881,563007134804353069),(882,563017030140862524),(883,91267988701235),(884,140202632290356),(885,269902968825057839341090422788),(886,563007134804648013),(887,468429892288651341),(888,105564391596092),(889,139103724937380),(890,123314344747336099095494722),(892,8707827020394528219189),(893,139102516387892),(894,74962182502228371841613992),(897,54429382639636),(904,14965989446),(908,117110941655092),(909,572025875709927444),(910,3837377668281373466660),(911,954848891298914397),(912,562996686692261908),(913,9408708776786176393350),(914,1139533865389334624),(915,1139536064412590180),(916,2576175538225075449395465035399212),(917,20605143555358485742725729717542469676),(918,262470492037476332792856092678),(919,46733606740021),(922,2150098844208105591415719610859524),(929,88255422209552704338296836),(934,1117012568181407864),(936,127008761233577),(938,71939646349011352927617092),(940,1237129),(942,468429893160837125),(943,51133398310982),(944,68725584339012),(945,140199679328406),(947,1116972980930379896),(949,8523358268),(951,69823350874141),(957,2535563672762438451610998977085456),(965,68726255476821),(972,1148542163887702188),(978,20771398479259925572409339057071931438),(983,12751913012),(988,55531041947701),(990,468430992672677956),(992,2150175607069564678944540112306220),(996,140204712960188),(997,5704687638),(998,139098758217780),(999,12617809972),(1000,563009331411722276),(1001,69827377741886),(1002,572025878663061551),(1003,563009333223923780),(1004,9334899245653924028484),(1005,7084401000295847854108),(1006,127006546477231),(1007,1071984270166614182),(1008,140203706269907),(1009,1044962121573064870),(1010,127008962314292),(1011,138003206545556),(1012,122601385541654),(1013,68725987065947),(1014,8818480512723420586124),(1015,69827377725500),(1016,140203236507841),(1017,6308945990),(1018,495453140528439366),(1019,17114833084),(1020,17114833125),(1021,8043753310768690528389),(1022,139098758094900),(1023,1139538264443338948),(1024,9408979019155319357629),(1025,97868145918004),(1026,140204713017532),(1027,8486529217774857560160),(1028,2039977),(1029,7822090597270244720668),(1030,16980418748),(1031,262470492037476332793191841836),(1032,218257487478802),(1033,8275532635339926829490472726577196),(1034,139098758209588),(1035,117110606028852),(1036,118761685950612),(1037,12751913107),(1038,125358352932996),(1039,851249055224471572),(1040,16711868629),(1041,12819243073),(1042,9408979012007084007489),(1043,53332153114644),(1044,16980222140),(1045,69825498636368),(1046,1071984270166769833),(1047,76169411045731338307141684),(1048,8523538497),(1049,1121514519011147972),(1050,17114325164),(1051,9334899235208362213444),(1052,2454443940890866511439390778441772),(1053,69825498669118),(1054,1139541563179573456),(1055,14161330326),(1057,8301998720050741059670),(1058,136903627808964),(1059,83021651435585),(1060,572025878662783005),(1061,58280626528322),(1063,56823350899569048402034740),(1064,274854729019115366590001463342),(1065,8523358256),(1066,140204713033950),(1067,32039670540121858879045636),(1068,468430992874152015),(1069,139100905914420),(1070,69827377741889),(1071,46733271146501),(1072,9335079414381587628084),(1073,851249055560015940),(1074,55531511914578),(1075,8523620432),(1076,3984965149814021595204),(1077,137454121795771),(1078,37782769240641387679481908),(1079,124259512541371),(1080,1148557008368713780),(1081,67707741676898214035865665),(1082,309514329667076999896671723580),(1083,90713266470932),(1084,563000536660975669),(1085,76473265823115179778089045),(1086,6510329873),(1087,8523620369),(1088,1026926273861558336),(1089,37782510936674313209126941),(1090,1824004582758588422),(1091,130857454665901),(1092,1121514519011033236),(1093,140204578291884),(1094,68723839246384),(1095,1071984268556165296),(1096,712712),(1097,137454121795636),(1098,1237000),(1099,116559507660869),(1100,55531511914516),(1101,106115489833105),(1102,20605184110272661353157096541172285468),(1103,8523620444),(1105,139101174136884),(1106,1237012),(1107,1135012670489198653),(1108,92369446412309),(1109,16979968052),(1110,139101174267956),(1111,9335092958719735668914),(1112,434181),(1113,1787965339506753557),(1114,2150183033198864486649485104529412),(1115,563017027187785773),(1116,140204712902708),(1117,563009333223923732),(1118,136900472660053),(1119,968391031027638324),(1120,959364588843016244),(1121,563000536661000252),(1122,1122324),(1123,1139538264443338916),(1124,382843355278901268),(1125,123709555220625),(1126,959348643239198748),(1127,1139536062668144692),(1128,959348643239321652),(1129,71333560125763489279221905),(1130,11275468809),(1131,572014334193705047),(1132,92368641105973),(1133,69825297104947),(1134,1031422181739896884),(1135,8412372896833290051689),(1136,712724),(1137,13355458647),(1138,53332622876701),(1139,954855488368681054),(1140,8560329672983143260247),(1141,140200685658164),(1142,1126026365982359730),(1143,8301904120267163271253),(1144,1220630),(1145,14362280022),(1146,140204713033918),(1147,76471642496124798903697461),(1148,1013416030306050133),(1149,1787965339506728964),(1150,4612231009513811648564),(1151,959376132037197876),(1152,3837386691975114670089),(1153,1035932379578171444),(1154,1139548705977974836),(1155,3556950035),(1156,554003234286264358),(1157,69827377766462),(1158,69827377766465),(1159,117112082825237),(1160,1139500876215517236),(1161,137454121820307),(1162,127006479278144),(1163,382841706011574301),(1165,139648044269620),(1166,6510313559),(1167,8389402701),(1168,1148544913942167758),(1169,140204511707308),(1170,68723839205405),(1171,122604070322241),(1172,127004935634996),(1173,130857454641328),(1174,8523669591),(1175,4058752127208035762198),(1176,954848893044170884),(1177,2040037),(1178,16711950551),(1179,16980123808),(1180,16711950549),(1181,2040039),(1182,139650863194285),(1183,125906699231284),(1184,71335183677961893565497397),(1185,1139536614974103604),(1186,1117010915222388856),(1187,10133602312),(1188,17114832948),(1189,140203236270257),(1190,8412580035474758303764),(1191,7084410015748688412725),(1192,314470321470415540720478142508),(1193,11141300276),(1194,118761551339653),(1195,140204712976574),(1199,123709555318944),(1200,1013430327178879136),(1204,12952707139),(1206,56631157776406),(1208,140200686010534),(1209,1013431976379195542),(1213,56630687973398),(1214,116561924366501),(1215,116562259910788),(1216,140204712976553),(1217,140204511650014),(1222,118211795525765),(1224,16711680064),(1226,118211795779605),(1230,139653010940109),(1232,11946737727),(1234,8301827554674377588872),(1235,6912925715),(1236,68725987065885),(1237,69827377684545),(1240,106114818891945),(1241,139101174472878),(1242,901257829137542571259274493972),(1243,140203706007731),(1244,38387232150448702736736333),(1245,69827377872958),(1246,140202632265900),(1247,9298194926832661831741),(1249,1135032458745126981),(1252,140204712845519),(1253,1144039658134380649),(1254,1026937271394050132),(1256,140202833805519),(1258,1135032458745421929),(1261,140203236540585),(1262,126459139006569),(1264,4686022491057880162372),(1265,55531511914525),(1266,5704491016),(1268,382843355748802580),(1269,140204712902846),(1273,6510313563),(1274,53332421550148),(1277,696339),(1279,16980402364),(1282,981897982156210240),(1284,98531291680774055686422596),(1286,140203236565190),(1287,53332622934095),(1289,69825498677327),(1294,69827176046639),(1295,37782953708079374922121269),(1296,69825296998447),(1297,1220616),(1299,37480722203628425615786028),(1300,486445941139406933),(1301,37480722217145821701881905),(1302,2472124941596589654032),(1304,12751101975),(1306,1135025313731870844),(1308,495453140528414807),(1310,37782953708079925550268453),(1315,1639378441399312433),(1316,1148545463832150192),(1318,2515281262251981731506388558430236),(1322,37480722217145821701881900),(1323,468429892825489444),(1325,1328598175904317446),(1326,2150185501824687082370019671310342),(1329,69825297129531),(1332,140203236507838),(1334,118211795779732),(1335,118761551274131),(1337,3984965149812410785837),(1338,69827377504315),(1339,4612172464368527114300),(1340,38387896273771601955930159),(1341,108312969494662),(1343,8389140539),(1344,57181114761233),(1347,6510329935),(1350,468430992873889839),(1354,140204712763549),(1355,6375858196),(1356,743153319124181060),(1357,1144030860094988372),(1359,17046528094),(1361,123314344747337198137344066),(1362,140204712927439),(1363,1062977069368344687),(1365,69827377766429),(1366,269902968788186869195566759980),(1368,76471494859125663271723153),(1370,68725987065941),(1372,69823350833199),(1373,127558852821167),(1378,106115489988783),(1379,1148548762098712766),(1380,74961592143371466978656376),(1382,999917329072046230),(1384,50583642480708),(1386,1139540459775164573),(1387,140202632290476),(1390,999917878961684551),(1392,12684107838),(1394,6510313551),(1398,110621398427152135985020977),(1400,122408425186410819356295234),(1402,71939609680768615469858967),(1406,70126220933327874010955926),(1407,69825901322327),(1409,106115489857681),(1410,1324115471964553303),(1411,139652338819167),(1412,69827377872990),(1414,17114833101),(1415,137997098647612),(1416,69826371108911),(1417,53331683303495),(1419,1842000837849948164),(1421,563007134804754509),(1423,130307430326404),(1424,47834460635158),(1425,794703),(1426,468430992672825423),(1427,468430992672694351),(1428,97926828761958442332684358),(1429,2150158273189152981948456065581074),(1430,6979977283),(1433,6912983127),(1435,68723436593188),(1436,55531511914501),(1438,131407076188294),(1440,16980590821),(1441,16980082861),(1443,69521204589670402033369222),(1444,126455112474729),(1446,572024229798355023),(1449,129757876101284),(1450,972895731307823254),(1451,855781792648306775),(1456,37480722203628425615786021),(1457,262471701406067351385574752260),(1458,468429893161099300),(1459,106115624304815),(1461,123709488275604),(1462,745559),(1466,972895731307823239),(1467,53332488708183),(1468,68725987041367),(1470,5704802357),(1471,69827377520690),(1472,118761551708293),(1473,68725986992195),(1475,3557007382),(1476,140202632265903),(1479,69825498636355),(1480,5839020054),(1481,140202833731774),(1482,9408852905719624155286),(1483,139104060186781),(1484,139104999710877),(1485,1139548160517480621),(1486,123709957972128),(1488,1071984268421734569),(1490,1013431975909269661),(1495,180241),(1496,1148545463832068262),(1497,1130525566757953671),(1500,1148541614534877392),(1503,6979870728),(1506,6913007703),(1509,7563957791726800871560),(1510,140204712632477),(1514,123709958062285),(1515,69521425955105635693084806),(1517,97867676172351),(1519,1148557008301646017),(1520,1044961020786090148),(1521,906210194384796718875747663942),(1522,752158319288533062),(1523,4501446951832146714645),(1529,98410317651988),(1530,855766396599443476),(1532,10847153946333888954374),(1537,563003285440069692),(1538,119688268305299409180672066),(1540,563017029805056045),(1542,1035933475532513344),(1543,1013428127954256068),(1544,69825498636373),(1548,8560320698774942154901),(1549,572025879535558743),(1552,5704491030),(1556,140204712665277),(1558,8523726935),(1563,544991085618315332),(1565,6510329933),(1573,1134986279256858705),(1574,3910970977696532979718),(1575,1008926177124515936),(1581,116558701961237),(1587,68725181423645),(1588,1148555359906676908),(1589,32039855016569794759639046),(1590,8523538514),(1592,1031444175731146949),(1593,1071983720276967590),(1594,46732801130504),(1598,32947139744644019507281964),(1600,69827377856604),(1601,7859195762300893053060),(1604,123709488275652),(1605,123709488275589),(1608,3394583752918373408805),(1609,139103456190638),(1611,1315079681447600149),(1613,5839167541),(1614,15089914069593136472110),(1615,572013783833829438),(1616,563003285440045109),(1617,56631157776469),(1620,126457663250599),(1622,69827377856572),(1623,123616465476733269268643844),(1624,69827377504309),(1628,1139536612959887380),(1629,495453140528382039),(1630,46733808074805),(1632,55531042127892),(1636,563017030409134125),(1640,123156577378391),(1642,4612176961917619044372),(1646,106114818867350),(1649,1783483730917580844),(1652,140203236565158),(1653,140204511576257),(1655,129757876101316),(1657,68726724984883),(1658,1035947774888738918),(1659,1116978477548609557),(1660,57180980633668),(1661,140200685994144),(1664,17114579116),(1665,119860593524904),(1666,10847153946333888954391),(1667,563009333223759925),(1669,14905446628856040955950),(1672,1139538264443093156),(1673,468430992873914404),(1674,5838905373),(1677,2150158270771006118245676999983148),(1681,980486293956976729561779175490),(1684,12953575596),(1685,9371648620262064889941),(1690,1842018981268070406),(1698,2576121063724932449364843182899244),(1703,486445941139456085),(1705,15101075613),(1708,9371981942711529709673),(1709,1008892084881104917),(1715,16980123822),(1716,1044962122311000230),(1720,9261310487120478986302),(1722,8560329674632410701911),(1724,123709957578897),(1725,9408956494009484279928),(1727,1044962118283944007),(1728,9408915964910768808070),(1731,109413353537668),(1732,2535563671855448907461402672087084),(1734,16979968157),(1735,88255274473445787856699396),(1737,163857),(1738,1139548710005170348),(1743,1139541010806177961),(1745,468427692258238472),(1748,140204713025727),(1749,140204713025767),(1750,106114818867366),(1755,139105000005837),(1758,138001461330070),(1762,7859159740101682143365),(1763,32989308690452),(1764,8523143429417253658646),(1765,1035907085978312785),(1767,35737685041172),(1768,47833252274185),(1772,136349106503689),(1773,712721),(1774,1148557008368713915),(1776,3557007368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7840798193067d 0x197c320810903b6 0xdb438583550dc6 0x117401080770cce) (w 0x12e461d84bb18e2 0x2c8c035847b0956 0x22fc00481df14fe 0x1c5c02c80870e0e)) (q (w 0x1c2405986ff013e 0x22c3878701014e 0x1a8c00481bc8043 0x27c38b80590042) (w 0x29c38480b30dfe 0x26a2004c70f0e02 0x171425e88830742 0x1b0c453846d0bca))) (q (q (w 0x1c0405986ff0012 0x262ec80a70e12 0x1c1c00483d70e29 0x5046e24021810e) (w 0x27c37f40598562 0xc3c54086a300b2 0x37401a84170b1e 0x1c241f987010e1e)) (q (w 0x1c1c0048715014e 0x1660108717010e 0x1c5c380870f013d 0x1ae05387090042) (w 0xec4160818709cd 0x170424681390bf2 0x20345cc8b1f0b5a 0x1bfc1588d67172e)))) (q (q (q (w 0x8438b805900d6 0x21c38380a70e12 0x71a02cc0090e2a 0x199c2c58b87019a) (w 0x11ac380870f1646 0x1c2c2c781d50c42 0x16436180090e2a 0x2032035c0a70e12)) (q (w 0x2600487150276 0x18423586210259 0x30c085810500ef 0x1c3c0ea806b0012) (w 0x1c2402c86c30e02 0x840544009814e 0x1c0438780090dfe 0x1c4a004c0a70e12))) (q (q (w 0xa7a010c0091042 0x24cc17a40598012 0x24389818d0e0e 0x2602c87090042) (w 0x1c52010c2791b8d 0x684406405990ba 0x23bc264405980b2 0x1c1425183d5174a)) (q (w 0x240fd87130692 0x2e94454810a80d7 0x492043c0090e0a 0x31ac2d38d350146) (w 0xce427f885706da 0xd941b183170622 0xf8468188d5089e 0x1c0438783c507b6))))) (q (q (q (q (w 0x2352051c0090e0a 0x21e2648087028e 0x193410588d91205 0x127c68185570dfa) (w 0x15a403580a3010e 0x1f4c58482c10ace 0xd2401687150b86 0x2438284fd1692)) (q (w 0x16437f81fb0e26 0x155443d889e814f 0x1c1437f85870e2a 0x16405387090012) (w 0x1fe455a871480b3 0x2438280590e2e 0x7e42528084814f 0x71c31d40a98012))) (q (q (w 0x8040ff8baf0192 0x35e4351807b14fe 0x2438287010e1e 0x229c454872080f7) (w 0x1c1403d80b38d86 0x2a438a86ff0012 0x2cc382407b894a 0x78a054c7150012)) (q (w 0x75403d40b386aa 0x1c2402c871700f7 0x186c65e4059814e 0x1c1a053c2870196) (w 0x2438280591946 0x8dc0f788aa80b3 0x148c1c98653107a 0x212c38440cd89aa)))) (q (q (q (w 0x33bc01b8329019a 0x1c0438785550de6 0x16438680090e0a 0x44600488e6819b) (w 0x1294681842f0e2d 0x1c1407c8707093e 0x18343f241258012 0x49426483e111aa)) (q (w 0x1c2407c87070a12 0x148c06687150222 0x24ec38980090e0a 0x2aa092c0590e1a) (w 0x4b60048705014e 0x4b437f88f90249 0x33438a81110e12 0x1c1402c870d0a46))) (q (q (w 0xe8440940598012 0x4462b98716819b 0x6ca092c48d00b1 0x340c26a827110de) (w 0x143c1a085590aae 0x7144a0412d89aa 0x13d401b897f0156 0x1354004812d09e6)) (q (w 0x32c66a8612806f 0x4460888036825b 0x16408881a71375 0xdc2b380090e0a) (w 0xc3c0ab88c8806f 0x44606584f309ea 0xde01b82370e29 0x2aa0c3c5c11681)))))) (q (q (q (q (q (w 0x19745044037806e 0xde29180368327 0x26ec2fb81870e29 0x1c342b582cf030f) (w 0xf341af41bd806e 0xa5417241df8622 0xb413b86f083df 0x4960928709101a)) (q (w 0xce41b184c50199 0x29d431d86410c22 0x364c10080bd0192 0x2a46bc86a311aa) (w 0x11ec380870f0dfe 0x1c5400487050a3e 0x61c05e8a968153 0xe9419c80a318d6))) (q (q (w 0x2354227836306ca 0xf141ed83e11a06 0x1c3c054806b010e 0x6f402c847b09b2) (w 0x1c3449987130a3e 0x170c0048705006e 0x2ab2043c1250e2a 0x1b9464081c3030a)) (q (w 0x170c23f848908ca 0x28c04387088147 0x1c0438781250e2a 0x16426c80090e0a) (w 0x124c24d836c810f 0x28740ed89088147 0x1c3c240868a8153 0x75437f84650e02)))) (q (q (q (w 0x4d400487050e2a 0x1c540c687130a3e 0x21c01b870d00b2 0x1c5c3fc80090e0a) (w 0xde02c848b010e 0x1c5c01b807b0e11 0x3e46684037810e 0x1c1401b870700b2)) (q (w 0x22f438340598012 0xdc02c87130e0a 0x15ac4dd40378012 0x1204245868a80b3) (w 0x21e0768c2080f7 0xa1c6838a1f1805 0x77452e40bd88ca 0x2182066c2e505d2))) (q (q (w 0x2438280b70196 0x192c0c94125806e 0x346068831c830f 0x6340c9cbcd0fed) (w 0x17c46d489ea837b 0x33e450741fb8952 0x7c0ae86250c92 0xc6c20686090516)) (q (w 0x1c5423280bd1806 0x1c4c2c789f50326 0x17cc0ea86ff037a 0x1c2c44b87010e1e) (w 0x2f60048705006e 0xdb400f823d162d 0x153c30489f5081a 0x1fbc509858f0a9a))))) (q (q (q (q (w 0x63423287131902 0x225c380870f0e2a 0x2438280370e16 0xd9401f860a837b) (w 0x57437781df0c4a 0x77e00f83eb144e 0x284c30488650386 0x13a2105c9f510d2)) (q (w 0x1bd4513862d192e 0x70c539421588c6 0x85434389b48387 0x118c3ec89e10c92) (w 0x70c13b89f50bb2 0x854105840c842b 0x3244304420b8bb2 0x289c2cd89e0842b))) (q (q (w 0x1caa110c4e909ca 0x102c2ce85a113c2 0x8542318221047a 0x27d42ec81c30416) (w 0x166c2b78a088417 0x192c10784e10cba 0x1a22110c463144e 0x13841998553017e)) (q (w 0x27841e3859b06be 0x289a05fc4630442 0x2fc4348a131372 0x1c3c4f4871d02b2) (w 0x1c2c4fa841b0e02 0x2fe0048705006e 0x284c20681df10c9 0x27820efc9f510d2)))) (q (q (q (w 0x17640ef82210fb2 0x15bc0c3422193ea 0x166c231823593c2 0x27d410784e11452) (w 0x8860e08220846f 0x182452b859b0469 0x8dc11084e51a26 0x27d410580bf056e)) (q (w 0x106c380870f0b1e 0x1c1401b870b112e 0x1c5c0de85d90012 0x225c27240bf817a) (w 0x1c2c28e84d10012 0x1c4c49d870d006e 0xadc3e7420b817e 0x55c05e8717037a))) (q (q (w 0x242dd8704817b 0x24ec38680370e16 0x2444b820b017a 0x2fc38980370e16) (w 0xe3410a8cbc817b 0x1c2c00488970e0a 0x3fc66040bf806e 0xfc50485a10cc2)) (q (w 0xd7c1b2820f09c2 0x1c1438080bf0dde 0x1c2c00488970836 0x233a05fc367006e) (w 0x1c1418d8715056e 0x2fc01b870b0012 0x163c28e8082817f 0x2fc041c0370e16))))))) (q (q (q (q (q (q (w 0x132c4af8d02817f 0x2f449a870881ff 0x32444285388417 0x856689837f0d3a) (w 0x102c083801b0a81 0x1c543148d228443 0x324092815d0a82 0x1c0438782150442)) (q (w 0x70426887bd017e 0x11f438280831a26 0x82c3898009112e 0x102a092c0370e16) (w 0x49406580d10a82 0x225c38287010e1e 0x1c2c26880bf0012 0x1752092c083006e))) (q (q (w 0x1d0c000801b067e 0xdb4325862d0cba 0x82e2d08b6507d2 0x8561b2839f0ba9) (w 0x6c110c39b02b9 0x13840e0820b042a 0x1c0438785a116ca 0x2444b841b0e0a)) (q (w 0x1c4c05f80370e16 0x20c092870d1276 0x1c041cd87428037 0x1c2c660801f112e) (w 0x243828083006e 0x29dc13b82508417 0x1c5444b820b09b6 0x330405b81571222)))) (q (q (q (w 0x20c01b870b0036 0x3322105c0090e0a 0x18b43a1815d0b36 0x1d84105821506da) (w 0x55c00f89110e2a 0x2fc44b87010e1e 0x1c2c00d8cc1016e 0x1c3449d8713006e)) (q (w 0x243828083024a 0xcfc0218bae82bb 0x82e602877b0cbe 0xba210ac2b70be1) (w 0x82c2ea408d811a 0x19c450483d3011a 0x1d84602864b0cbe 0x145c12a8b94811b))) (q (q (w 0x12942b987e10c0e 0x82e19684c10e2e 0xe8c351833d0e2d 0x2341058c370792) (w 0x152c10a8715081e 0x57427284e9099e 0x1c04387801b080e 0x2444b841b0e0a)) (q (w 0x2f438480370e16 0x1c3449d8713017e 0x100a00dc083024a 0x230c26d85db0476) (w 0xa1c53b871d13d2 0x1c2c00488970e0a 0x23600d8083006e 0x6c046811b0e29))))) (q (q (q (q (w 0x1c2c00488970e0a 0x3fa00dc083006e 0x2f4384814512c2 0x2fe2ef840c811b) (w 0x137406587b909c2 0x1c543e982c10f5e 0x2e74016847b085a 0x1c2c00488970e0a)) (q (w 0x20c0ea8145006e 0x1c2400d86ff011a 0xf141de408d817a 0x340c24f8ba51af2) (w 0x1c2c004889700d6 0x6c37f8083006e 0x6e04680bd0e12 0x1c1407c88bd0e25))) (q (q (w 0x1ae00d87070012 0x634389858f0691 0x6c0fc806b0e12 0x1c1200dc009006e) (w 0x1ae00d80091152 0xd5c23983e70812 0x6c36180090e0a 0x23449a8706811b)) (q (w 0x119c0358898817b 0x2438280bd0e12 0xdc385801b0d86 0x2f625288b880d7) (w 0x3fe2398c6711f9 0x1c4c07f802d0e29 0x1c2c00d86c300d6 0x1ae0048705006e)))) (q (q (q (w 0x49621d80c50d39 0x225c041806b0dfe 0x1c1401b870b0e02 0x1ae00d86c30012) (w 0x27d40e08883144d 0x12f41e383cd0c12 0x1c0444b80831452 0x1c1423380370e16)) (q (w 0x1c2400d86c30012 0x33c0ef415d80d6 0x176430488990382 0x225c04181bd046e) (w 0x119c0ae86ff03aa 0x1c04387806b0e12 0xdc38580090e0a 0x26046801b0d86))) (q (q (w 0x175200dc49f0e99 0xea201bc03d008a 0x1161d18569092a 0x1f02035c93f0011) (w 0x83a041c3431646 0x119445d408d8a3a 0x1c7c1b486da819f 0x1e040ba879082bb)) (q (w 0x14446c0851282eb 0x6f64048008831b 0x4f208dc3150235 0x1ce209ec49b0102) (w 0x1fe43c8802d0ed6 0x1e420eac80d04ee 0x67c00441df883a 0x7e610e8008833f)))))) (q (q (q (q (q (w 0x92a0b4c1690011 0x66c004420b8b5a 0x24844a5888e8337 0x83e2918a0d0ae6) (w 0xbe210ac4ab0fe1 0xf7c17982ad0296 0x97a10ec55f0b2a 0x8743cc818915ea)) (q (w 0x180c2d485ab0b5a 0x14bc10a8c4f1296 0x62616b87f10ae6 0x1594179420f841e) (w 0x252c1b783b30b2a 0x15cc16b8a690e4a 0x24ec3cd820f0312 0x180c2e98a69095a))) (q (q (w 0x6260c4857305ae 0x44c6278ba11069 0x14ac21185730952 0xa1c0b087ce8227) (w 0x2b1c16082e504ee 0x15cc089820f98d2 0x26043ce89db0b52 0x83a089c1890e76)) (q (w 0x26043ce85a90ae6 0x1c444ed81890e76 0x20b419681130f06 0x24aa089c5730a56) (w 0x22107c6031046 0x15745cd41138226 0x34a43ee8216842b 0x85e29f8d671b3e)))) (q (q (q (w 0x1e1210ec3ab0bcd 0x1cd211ac52103aa 0xec172844103ba 0xa14085810505d2) (w 0x31439042378186 0xfd46ee81b284e3 0x255c2ad857b09ae 0x1aec07c86ac84eb)) (q (w 0x64423e42938d5e 0x14c43ff41918a9a 0x11fc5318614852b 0xa7e2a98a270d0e) (w 0x2d8a157c11d0fd5 0x3d42438b6d0032 0xc766ba80088033 0x232194c5d70011))) (q (q (w 0xc4c14f43338dd6 0x1f2413a8804853f 0x8541698c2911ea 0x85634083770b9a) (w 0xc2c18380e3082d 0x10f213ac6810b16 0x4e425780b7114a 0xc1c034869304ea)) (q (w 0xdf41bb830b0612 0x4e610a8681005a 0x16b434989b105e9 0x2e646b3880d108a) (w 0x4e43a683070562 0x1a041b8837706fa 0x22241068692842b 0xdf409c874d060e))))) (q (q (q (q (w 0x9d6340837106ee 0xff441081f50d25 0x85413a80e30276 0xddc18381390e9a) (w 0x38e340837106fa 0xdf4034820d0e99 0x4e6340837106ee 0x7d618583090879)) (q (w 0x1d0c268892919e9 0xf1c1ac836d0c5a 0x11ec25c84bb08be 0x3b4030846b03ea) (w 0x19cc29081050216 0xc3433580091286 0xdc41be837705fa 0x1a6c18588330ece))) (q (q (w 0xc1c45f80151912 0x243c09c86930d02 0x220fac3070616 0x836183830d052a) (w 0x11f457883590975 0x2c941ba829f1a16 0x85629084d1151a 0x1a1410a875119e9)) (q (w 0xec06682770fee 0x19cc08581050012 0xbf4186866b041a 0x1d9c1b8837d0612) (w 0x1a4c644869b1066 0x243c071867d0272 0x1a04185837703ea 0xa5433940cd860e)))) (q (q (q (w 0xc1c18685210012 0x32e408d867281c7 0x33433a83070196 0x1d32071c68101c6) (w 0xdc41be80e3037a 0xd5c10840e386ee 0x7d6466880a8273 0x115a106c4a504c1)) (q (w 0x3743fd42118d72 0x98616c8b66842b 0x36b2104c1410411 0xae455842758456) (w 0xa7e29d8c7c852b 0x214215cc30709d9 0x14ec55642d38a7a 0x2a60f080a885b3))) (q (q (w 0x1dea17ac51b17c5 0xcec022433788ca 0xcee26883be808b 0x16b440183830415) (w 0x84e10980088417 0x220b1c1630011 0x814004416182c2 0xcf62988008840b)) (q (w 0x2219fc5270011 0x87c00443418a56 0x81e1038008843f 0x22033c0670011) (w 0x59c004406580ca 0x5f60be800882cf 0x220c1c1830011 0x5ac004416582ca)))))))) (q (q (q (q (q (q (q (w 0x6060c0800882d7 0x220cbc1970011 0x6740044195832a 0x260cc8008833b) (w 0x1f320ccc53d0d21 0x30840828015016e 0xc2433a843d01da 0x3341bb837d01ca)) (q (w 0x38c340830b06e2 0x8ac2da85c1124e 0xc2c18688710d0a 0x19f2066c68101c6) (w 0x38c34080cd0b16 0x38e22e89f2819b 0x144a072c16909ed 0xc3434c83438306))) (q (q (w 0x19d21a4c33d0612 0x123434d8c0f034e 0x170c18589bb0bea 0xc34183833d01ca) (w 0x354c00a41a7819a 0x3342c38c670d36 0x313c1478728802b 0x152c6078cad1902)) (q (w 0x19f400a86750432 0xc2c17e82cb059a 0x3941bb837d06e2 0x3341868307067a) (w 0x19f20d3c1a70692 0x10a433a80a7002a 0xc1c19e80e50612 0x1a6c23d80cd061a)))) (q (q (q (w 0x3340d3890b0fa6 0x69e0fc819c802b 0x414166c0ef0781 0x199c20b80b70216) (w 0x2c8c25c8c3b08ba 0xd2625885b7089a 0x19ac1a489330ecd 0xd26066830705fa)) (q (w 0x1f2c05b84150ce9 0xd2421c80ed020a 0xcf407283090616 0x34021a4c30d060e) (w 0x19d423d82190ab2 0x54342801d0692 0xddc1be80cd0cd6 0xc34183833d01ca))) (q (q (w 0x151c0b28be0803b 0xcf418380150d0a 0x29e200ac01d0d36 0xb5c1d6401d8ad6) (w 0xd264db82568433 0x2262072c33d01c9 0x11943048c03047a 0x543394369862a)) (q (w 0x15cc184850e86df 0x1ee21b8c685061a 0x32c18a808d017e 0x137c05f8cbc86e7) (w 0x13746a780cb025a 0x5433980cd11be 0x1a641b980cc817f 0x1d9c00a86731276))))) (q (q (q (q (w 0x208433a4015817e 0xbf415d40bf802a 0x2c4c1b1412d8cd6 0x8f4157812d078e) (w 0x14840858109035e 0x56c05f8767019a 0xf0415780b8835f 0x19ac17e80bb047a)) (q (w 0x120409640b9819a 0x12e422e812c8577 0xaee06681050576 0x6bc0ad80b91646) (w 0x168c2ef84e28173 0x26540adc243048a 0x5433a8307097a 0x1d9c290891f0172))) (q (q (w 0x4220d7c0cd017e 0x31c05d83c1025a 0x11740ad812d8cce 0x247c05c866b05fa) (w 0x33405f87670a42 0x4b205cc1af078e 0xaea096c66b05fa 0x12e4240812d0512)) (q (w 0x247c0d783c70172 0x2fc3b380cd0a42 0xd041b840b986de 0x2e4607869a817f) (w 0xc1c00a867507e6 0x544708692802b 0x2dc1838c828173 0x2c8c00c40b98172)))) (q (q (q (w 0x62096c4690033 0x11a41e5401980aa 0x186432281310406 0x31c05d808f0c22) (w 0x77414382af14ba 0x326c349413184ca 0x5605c8675002a 0x1eba05cc1bd0ecd)) (q (w 0x1a142e185f90582 0x33400a847b094a 0x56c185843c82b7 0x56e08480ed0612) (w 0x214c0d7ca1d048d 0x19ac2e18a751992 0xc340728673019a 0x412144c015060e))) (q (q (w 0x3b433a863f110a 0x151c5ca8429036a 0x2a3453f830b0612 0xa2434280bf0d32) (w 0x17c066866b05fa 0x39446f867300c6 0x2e4183830d002a 0x1322144c67d02b6)) (q (w 0x1aac1f08289028e 0x1b12144c15b00c6 0x1f4c165867d028e 0xa2423d84a50d0a) (w 0x5406680630d56 0x47443a415b82b6 0x92a144c4bd0742 0x8ac13b828d03ea)))))) (q (q (q (q (q (w 0x17042f28015019a 0x33415c830d1126 0x1a6c33a83f3002a 0x2c3c44942bb82b6) (w 0xae433a83f3061a 0x33400a815b0d36 0x8ac16b87228617 0x227c342830b04ee)) (q (w 0x540ad869b0572 0xae615d867d019a 0x19cc46f831510d9 0x54186830701ca) (w 0x2e40ad869b019a 0x2dc40f42b98572 0xc2e29080b88577 0xd0418683090685))) (q (q (w 0xfb465786968613 0x269c19a815305ea 0xdb42a28bae86df 0xdbc46b8aff0cde) (w 0x6c44808363164e 0x19ac17e83351636 0xc2c184869909a2 0x2e415c8693019a)) (q (w 0xc3400a80e50ce6 0x50c4d240cd860e 0x1b6036821f01cb 0xbf60c183410011) (w 0x13ac0f64307843e 0x8c412d430993aa 0x27c3a3430b8366 0x84c0b28008861b)))) (q (q (q (w 0x134185cd690616 0x7b418484d500ae 0xc2a1b8c18113aa 0x214c3a3430b89aa) (w 0x5ac00481fd03f2 0x33a43e3830b146a 0x134c0b281968013 0x18f415c416b83f2)) (q (w 0x11ec4b940298052 0x1e7432d877f0bf6 0x1eec3b4809f0216 0x1d640b587470596) (w 0xee41a3800900b6 0x13543e385110ace 0x7b418480ab19d2 0xf463a400993aa))) (q (q (w 0x9e452e403d86fe 0x1fd40f2803d189a 0x341201ec29702aa 0x168c113805f14b6) (w 0x1d1c08289170216 0x1e720b5c65b0ed2 0x1eec3b4884b1aa6 0x6fc0058624852f)) (q (w 0x168c38182411b1e 0x183c1138d8e8017 0x2c5fc41bf8c4e 0x1cbc01e81bf0c5e) (w 0x18402f82970e8e 0x196c3dd87690216 0x2e170816b0db6 0x8da01ec49b08ed))))) (q (q (q (q (w 0x5ae06182850546 0x60c004c3710011 0x1da43dd816a837f 0xa5e19e8592846f) (w 0xa8e10982070365 0x6a15ccb330f19 0x37420b401b8946 0x25c2184c3f30646)) (q (w 0xc8427d430b8306 0xcf42cc43238aae 0xd1e1ed855703f2 0x11e04c80470129) (w 0x106c25f80690421 0x90400f815e812b 0x18dc13f8225166e 0x58c0ca401f8c4e))) (q (q (w 0x58e16582808133 0x8460c080fd04b9 0x2e1a048c0910e7d 0x10c083428181da) (w 0x62439d403f807e 0x2d608780b48087 0x24a083cb0d189d 0x2d1c5aa410f87be)) (q (w 0x361c5ba80b886e3 0xdc61f9837086ef 0x136024804d16a9 0x8c412e817d0365) (w 0x1cea1bcc763106a 0xd040ce416382c6 0x9fc6e3437d8306 0xe0e28f879486ff)))) (q (q (q (w 0xe3612b80a5032d 0x138a02cc2c900b1 0x41a0acc54f02b2 0x2fd2083c0850952) (w 0x5f46de439b85ae 0x30c368829d0bd6 0xe6e16b82770736 0x10b410a87cb0ee5)) (q (w 0x17ac5c485d30956 0x1a6c5c386d1053a 0xe6c07680fb01fa 0x5f413a439b85ae) (w 0xe6c13ac2a701ce 0x41a153c1890432 0x41e3ce87251392 0x2d821cdc44d0b79))) (q (q (w 0x13440468d130f7a 0x84616b8210873f 0x65a1d0cc7114d9 0x3b45fa43a582c2) (w 0xd221d4cb870186 0x1b6a1a4c57b02fa 0xafc13043a98752 0xac40188b9684c3)) (q (w 0x2dc06186dd1732 0x1b7413686be8063 0xeb61a08aba857f 0x13cc463865312f9) (w 0x2d0413785a90546 0x9be19e8555101a 0xeb410384cf0ea9 0x1cda1d8c3410aee))))))) (q (q (q (q (q (q (w 0x32c05643b3805a 0x1ef40e18a54815b 0x1ee4046840d07d2 0x1cf4440894d09a2) (w 0x1ccc2ec80cb015a 0xa8c2ca40ad8a3e 0x156410985988387 0x1f6c3e743b9867a)) (q (w 0x8841b243bd8356 0x2b440e0839f0dde 0x270c30488691672 0x13ea0e0c7690f52) (w 0x2f5a110c33d02d2 0x5521b2c4a5096e 0x1ef41ff80370672 0x220439e84d10dda))) (q (q (w 0xdba01bc51f0e82 0x2c6c0d88363013a 0x134428f83351202 0x31c42ab8220813b) (w 0x292444381e88363 0x4400a41e98ae6 0x1b4a00ac00d0026 0x88636686d506e6)) (q (w 0x2e4c30285d30029 0x51417b4015894a 0x4400680cc85ef 0x24ac1ea800d8026) (w 0x19e41a081f91492 0x157c2ca40118ae6 0x257c006401387b6 0x7443f681c286df)))) (q (q (q (w 0xbe41688d2903a6 0x74e0a383e11606 0x354c36d826d0d7a 0xc641b742d183f2) (w 0x34a217cc43f0996 0x9d417987cf02c2 0x12c0ca431983f2 0x5942ac8b5286df)) (q (w 0x158c0b284f4877f 0xf2e0b087ce8793 0x1dda1eac1670499 0x1dc21ebc75b1096) (w 0x254a1f3c74f1096 0xf2a07ec18101fa 0x168c6c742b5856a 0xfae2c687368797))) (q (q (w 0x10d21f7c7691095 0x181c2d58bb3167a 0x27d41cf43f98c0a 0xa2614484b887fb) (w 0xffe0af86290d11 0x218a1fec31507f9 0x5a428a8251061e 0x2c340064403867a)) (q (w 0x103e4e485bd080f 0x1fe40c283fd0e4d 0x176420787870e9e 0xff607885b7089a) (w 0x3c4013807b07ad 0x2e0c23284b9026a 0xff4078802707de 0x7b43fc89dc80f7))))) (q (q (q (q (w 0x4d64ee8519080a 0xe3c0ee8267053d 0xb9417481210376 0xa8406781730246) (w 0xca413b817d016e 0x1464115806b071a 0x11944ee81690a42 0x4d4207812183da)) (q (w 0x1ae2091c5b7089a 0x4d409181210a3e 0x29fc041407b80f6 0xa22090c2e503ba) (w 0x2c63a5871f0162 0xdd40a9875f16ed 0x1fe4241812f09a2 0x48e28f83350be6))) (q (q (w 0x11ec0768add1b45 0x4be43e8baf00c6 0x19143258859003d 0x14dc15781dd0406) (w 0x4d61438265111a 0xa2c0ddc2fb05d1 0x1dd42688a8d0106 0x3f40fa832914fe)) (q (w 0x147c48f874b0ef2 0x2c408f812f026a 0x1de4207877f123e 0x147c2db844d0e96) (w 0x2ca2058c07b0eee 0x195c65d88750966 0xdb43338199099a 0x78c48f8b7902a6)))) (q (q (q (w 0x269c09184830efe 0x147c0588771066a 0x1ec3bc874b0eee 0xe6c502407b8be6) (w 0x1cf44fa839f0702 0x17644e487f91102 0x147c1f587330b6e 0x2c603d87370e7e)) (q (w 0x184c06786830819 0x100a067c4650196 0x33c232806b0576 0x1d1c2328037067a) (w 0x1ec39b873f0162 0x1e4c19e80a680f7 0x29e39d810706e6 0x1c840be82a10da1))) (q (q (w 0x1ac05b8277071a 0x8ac19e832902d2 0x2a343de87a48163 0xc6c3c584d1011a) (w 0x29fc0588793062a 0x1dcc28f87970ea6 0x1134053840f0f3a 0x1cec28f80f10f06)) (q (w 0x16dc03d87730f2a 0x2146db820c80f7 0xf945ca40a78b9a 0x4141a880ed0816) (w 0x2c32d832d0216 0xcca053c0f9014e 0x1ea419c833101a2 0x1b6a005c00b0cb6)))))) (q (q (q (q (q (w 0x49c36a40b1846e 0x4240798884819f 0x3464fd83c10216 0xc091c30517f1) (w 0x18fc31880d10602 0x31d2068c2c719c6 0x1894305805f01a6 0x9142d1822702be)) (q (w 0x217c06587b90482 0x34e2a381b516fa 0x72436a82c102fd 0x1ec06987b3024e) (w 0x277413781ec81a7 0x34e069812780f6 0x12740ea87b90e4d 0x34e03d80f901a6))) (q (q (w 0x2d0c3d980a70015 0x1ec07c80270a8e 0x2e09380d304ee 0x20a42ae820d1a01) (w 0x9dc005849d0df2 0x2e03d80f901a6 0x9142ee83ff0aa1 0x217c06587b910f2)) (q (w 0x4cc29440a7850e 0x2c14380cb014e 0x29e16180d08017 0x33043de83e91455) (w 0x270c05b84d1011a 0x1ac12881c10f52 0x29c17282e704ee 0x6d40b087690f66)))) (q (q (q (w 0x3e401385471172 0x2c03d8127094a 0xb0430f80a681a3 0x9c25280d385ca) (w 0x1e40eb412781f2 0x5842e9800d0abe 0x12945c989bd0c0a 0x1f3a03cc2c10566)) (q (w 0x151c0b0812704ee 0xb9403c86d4824f 0x56a03cc21304e2 0x26fc128856101aa) (w 0x584093807904ee 0x2c03d80fd0a8e 0x151a03cc0d10bb2 0x1e603d80790cee))) (q (q (w 0x29c1ee82010525 0x16dc06982e5041a 0x29e07c851f0f12 0x1e1404685df11f9) (w 0x1a32046c27700d6 0x12740468271014e 0x1b2c22480f91292 0x1ec2db800b00f2)) (q (w 0x1e641285468017 0x17042b388390aa1 0x7ac30286070d0e 0x223417281dd0582) (w 0x80a046c28714fe 0x10c432180ed175e 0xba416081eb058e 0x7d412840a785ca))))) (q (q (q (q (w 0x29c13b828d01a3 0x1dfc04680fd02c2 0x1de42a381b500f2 0x129400587770a3e) (w 0x794626407980f6 0x78c24b8198811b 0x3d43f98b6d125e 0x29e4d383350a3e)) (q (w 0x1d2c3bb80790ee2 0x2f2005c5f30016 0x1cdc2db834f015a 0x9dc035803680f3) (w 0x5841de827108e6 0x35e46c986a6806f 0xdc63380cb0d8e 0x1d1c39f84a50a8e))) (q (q (w 0x1cdc1a7873f00f2 0x2e2db807b0016 0x106c01389691095 0x8641a4829c806f) (w 0xb5c1fc407985ae 0xa9c01b800a80f7 0xd1c11040378016 0x319c16b801505ee)) (q (w 0x2b5c0d581f905a2 0x2c01b8bdf094a 0x54374800a802b 0x1b3200ac037094a) (w 0x30a414e877f0a86 0x2c16b82190692 0x86201bc0150ee6 0x2c01b80bd84ea)))) (q (q (q (w 0x10c414086cc806f 0x129416b82111aa6 0x1ba400a800b006e 0x560058037094a) (w 0x3c406588270705 0x5400582e1083a 0x1dc45e28772806f 0xde00a80370eee)) (q (w 0x1dd45c983470d49 0x1dfc04e82d7022e 0x1b2c07c874b0766 0xb842f980371086) (w 0x2c18c80150016 0x2f340fd800c8017 0x14a200ac9c9152a 0x1f4201bc37f053e))) (q (q (w 0x338c14f862902be 0xdc063853714fe 0x7c3228203079e 0x14dc17482e503ba) (w 0xa341384037850e 0x45e4a4849c81a7 0x49e12a80a50329 0x412097c4a90019)) (q (w 0x73209ac2411462 0x1442888513068a 0x2c0c18ce880a3 0x2b1c219825e82a7) (w 0x56e5d885110fbe 0x15cc6d588011009 0x9c08983ef02ff 0x44a0e0c41b0682))))))))) (q (q (q (q (q (q (q (q (w 0x70600581c11942 0x2c0e4c91519d1 0x2c342978a0483af 0xda42b987471392) (w 0x1cec0eb873d0a42 0x9ea0e0c00b0382 0x87c2cb83d91926 0x14841d8887d0d5e)) (q (w 0x1fe423d8785062a 0x12743c1895710aa 0x2c1a0857306ae 0x54c15241d79942) (w 0x7040eb878301e2 0x14840e4873c82a7 0x2c0e0815307d6 0x4541ed800c82a7))) (q (q (w 0x12944c185a903d2 0x84c00941158cf2 0x16a43008923041a 0xd042b981830a22) (w 0x2c0a980f90027 0xc2c2d8834282a7 0x70402b818c8383 0x16c40c182d704ba)) (q (w 0x108c00640578616 0x260a0c6c5730a5e 0x178425a85c108f6 0x152c0c6849d08ca) (w 0x16444958525078a 0x15cc1a081891492 0x440a9800b03f2 0x1f5a0a9c00b02a6)))) (q (q (q (w 0x13d427b854b061e 0x9320c4c4d502d2 0xeb460c81b3045a 0xd0426a82f102d2) (w 0x59c1c687ce8383 0x60c31e80fd017e 0x2c2f983410456 0xcfc0c441c982a6)) (q (w 0x7240a981168313 0x24741bd8784822f 0x2c0a984650312 0xa9208bc1170392) (w 0x45c3c180f10156 0x2ae0a9800b0392 0x63208bc22b0615 0x7e42b983411256))) (q (q (w 0x63655284068313 0x7a42db820f069d 0x704370800d07b6 0xd0433c8115031a) (w 0x2ac0a9800b0ae6 0x2ae00580ab0022 0x29fc59182af1a35 0xa1c29b891f04ca)) (q (w 0x1de40bf877f02a7 0x1cdc1a087730e96 0x636055800b0312 0x4c456380f70fd1) (w 0xa1c17285370582 0x1dd4196877f111a 0x33a45d88511097e 0x1de41e181830e6e))))) (q (q (q (q (w 0xd042b987730e96 0x2ac0c687710016 0x16a410786a48263 0x33a428880950dc2) (w 0x19e42b984fd0306 0x1cdc1a081150ee2 0x2ac00581310022 0x20d415183a48157)) (q (w 0x8ac0c1825705b6 0x2c05581318682 0x2ae48f80828017 0x4ba0c6c0150da5) (w 0x1d1a097c9c9161a 0x6343d441c185ae 0x7260c986ce831b 0x203a041c2c30105))) (q (q (w 0x225456641d7873a 0xeba0f1c32d06aa 0x342c39a41e980c6 0x3cc07780610c2e) (w 0x7ae6e781050216 0x1b6a059c10b0166 0xf041b041f5970e 0x7f402d819483f7)) (q (w 0x83644e84bc8403 0x52407689070781 0x88619681e3087a 0x150c0b9829d11a5) (w 0x1644191857907c6 0x27742ac81650772 0xe0c04281ed0a32 0x2b5c0d581f90016)))) (q (q (q (w 0x6ae06e803482e7 0xfcc196843d146a 0x133c280422d8016 0x14040a7835e84cf) (w 0x13d427d84cf061e 0x3404109855902ca 0x53e042833d045a 0x23c0f1868f05e9)) (q (w 0x2a341ba81eb041a 0x53c0c684d10676 0x10042f980b1046e 0x2c8c3b4841b004e) (w 0x7d20a7c00b010a 0x86421882ad01da 0x1d1c0e08ad70422 0x53e04287b3029e))) (q (q (w 0xf3c1e88b2d0105 0x136400f86450406 0xb940ee841b004e 0x7e29b828705d2) (w 0xa1c29b812105d1 0x55453f8c4c8243 0xc04001875b0eae 0x106c0138152831b)) (q (w 0x77429b801f031a 0x9c14382e905ca 0x171a00fc14f0836 0x22da0a9c1a305b2) (w 0x130c280818d8b46 0x140c484818c8347 0x20d40d1833902f6 0x17cc0558571036a)))))) (q (q (q (q (q (w 0x192c34786670c62 0x5ee071891f1646 0x63600583f30441 0x16d40d1c56704cd) (w 0x6cc445823118d2 0x164c0d184f483c7 0x78c109855902ca 0x7640c68b29078a)) (q (w 0x199c32b815302f6 0xfcc2008b2301c6 0x2c26c841b004e 0xbca0b2c91f067a) (w 0x7e456b82d7055a 0xbd439e86d302f7 0x150c2f98165031a 0x2c8c325868f0cce))) (q (q (w 0x38c48f841b004e 0x1cfc0bd86d482cb 0x1ccc131807a82f7 0x7c2a1817b02ca) (w 0x7a4084401f829e 0x14dc06380bb034a 0x223417281dd03d6 0x53e39d807b850e)) (q (w 0x7c15387530f3a 0x7e20d8027010a 0x138c02d823d0215 0x164c0e2854b05fa) (w 0x2c8c1ba820d078a 0x1ea43a382e5046e 0x84c1a0879d0ed2 0x71c459810482cb)))) (q (q (q (w 0x38c3ae8b230cce 0x994399873d1636 0x31a416081650226 0x14442d484cf158e) (w 0xd040c4818319d2 0x214200801f0ae6 0x7e20d80270016 0x15e41188ca904bd)) (q (w 0x222a04dcc690136 0x26e04d8dbd02fa 0x14840b980371819 0x9c04281ed0706) (w 0x99201bc01f0836 0x108456381138582 0x60c67485110012 0x146401b85730312))) (q (q (w 0x28d200fc085003e 0xaac0c5824d02ce 0x10f201bc0fd0456 0x5961f9818b11fe) (w 0x3ec06680e107a9 0x1ba411580fd02ca 0x45200fc00b003e 0x19c04941158682)) (q (w 0x4544e8836482cb 0x5ee21f83f302e7 0xfcc00f843f02e5 0x4be097801f8016) (w 0x1a241748a4709c5 0x169c30882390476 0xe843d484d10676 0x31c05d845508a6))))) (q (q (q (q (w 0x12e40598385016e 0x7b43d984bb1646 0x12a4255800b0802 0x12943ce847b0ed2) (w 0x29bc05f40b3803e 0x2ec42158345042a 0x8dc05983410306 0x12ac254800b0162)) (q (w 0x4bc2f9841b004e 0xa741d440b3803e 0x6241a4821904ee 0x4bc05987470382) (w 0xdc0c480bc8167 0xde00580b3025e 0x2ce00f84a5054d 0x29fc29b82c71459))) (q (q (w 0xa1c09082e505d2 0x2ec07985b2817b 0xf0205fc10b0212 0x199c05f806111f6) (w 0x2c8c07180bd0e66 0x11ec006838110fa 0xdc00f84ab0952 0x53a05ec41b004e)) (q (w 0x7c25280bd0ea6 0x2f620d8027006e 0x2ec33383c1017d 0x150c36481351646) (w 0xd2413b829d0fd6 0xb5c0fc82f30166 0x11ec20d8027017a 0x12ac254800d0702)))) (q (q (q (w 0x33201bc037003e 0xd2407d820b01c2 0x135c44985fd0f5e 0xfcc0d880fd0262) (w 0x7c25584a9001a 0x2ec200fc00b006e 0x28408640378306 0x2ce69587808143)) (q (w 0x12ec1e38359005d 0x7c3df884a805f 0x2a7c01740bd96fa 0x17c05e802f891a) (w 0x32c0c2810b00c2 0x7c54d80bd803e 0x7c04f8780821b 0x22da090c74b0ef2))) (q (q (w 0x2fc05583c1044e 0x1f4c22e81e70cce 0x24dc3bf85c31612 0x30ec3a5877902de) (w 0x50425d83c70972 0x21f435681210e6e 0x7c05e8781021a 0x2cc57284468157)) (q (w 0x17c0c2802f0f7e 0x7c62d810b00c2 0x1dc085402f8156 0x1d2c3668c5b170e) (w 0x7c01787810ef2 0x5f44d9402f8156 0x2ae013809e80ef 0x236a059c3c915a9))))))) (q (q (q (q (q (q (w 0x203a05ec22317b6 0x90a05fc9511622 0x3512086c2410352 0x48601082e50506) (w 0x15b2050c0a1027d 0x1354059412f8912 0x3442059c3410aaa 0x1e9c1878157067a)) (q (w 0x32c3dc89e9048a 0x203c5788a86826b 0x8417282831a16 0x32c3b287b70596) (w 0x48457682e68043 0x8416480cb091a 0x198c34a80150f8a 0x118c0de87b70eca))) (q (q (w 0x84164812f08b6 0x118c0de80150f8a 0xe4c006402188b6 0x16642c885a90afa) (w 0x21458683888243 0x3274162856c810b 0x19fc334876b0506 0x1edc52684790912)) (q (w 0x21f435d412f8eca 0x1f14165883a827f 0x15ac1234141810a 0x17ec14182790116) (w 0x12343b58853027e 0x2143e282cb0f6e 0x9e40f085e68117 0x1dac42985fb0506)))) (q (q (q (w 0xd9c045848d0596 0x47c2ec8141025e 0x6f401080850f8a 0x22e2aa82968043) (w 0x1b64042876f0f89 0xdc2010c1bd0042 0x70a007c34b001e 0x302042c2db0bfe)) (q (w 0x88c45882410176 0x2e401c818104be 0xe541c880851036 0xa1c3b287b714da) (w 0x97a01cc3890f86 0x44c05c818117e6 0xc2401c80b701ae 0x1f0c1438389085a))) (q (q (w 0x5640eb874c8073 0x134428e86050ba6 0x37401a83090f4e 0xd63d887650f6e) (w 0x2b3404d81b50105 0xb1c1618035128a 0x1edc01c82650582 0x1df422e84690eca)) (q (w 0x1f0c232846d0db2 0x24c09f40358042 0x9cc15183970722 0x1fc02683f70462) (w 0x8544a28b5506e2 0x16f423d83890956 0xe45c08ac88073 0x1b6401a82650582))))) (q (q (q (q (w 0x11b43e2877d07e6 0xd601087c308ca 0x994160818302b5 0x1f1401a85730682) (w 0x1f0c65880210f86 0x442010c1bd0042 0xd626a85230aaa 0x2dac17c812b0afd)) (q (w 0xe465887c28073 0x6f4010879b0efa 0x1340b987c4809b 0x1e6c3be843f07e6) (w 0x1f12026c021037a 0x23145e5407f82f6 0x35e40a1821f0036 0x6e06584430d76))) (q (q (w 0x6f402680210f36 0x20e49e894e809b 0xa14252876b0f89 0x111400640858db2) (w 0x1b6204dcbd501d2 0x1f140de804d0ede 0x1f0c239877d02f6 0x13404286d90136)) (q (w 0x3060de80210f36 0x11cc14281350f85 0x1b64060843f0efa 0x6f4010879b009a) (w 0x3433c85bc8043 0x1365dc89d107b6 0x30639d84650e8d 0x2e5c2f685ad042d)))) (q (q (q (w 0x30439b40d78562 0x2d042aa81208183 0xcc419c872c81bb 0x4461028ac481d3) (w 0x44e01080d70e89 0x1ada06ec5cf01b9 0x34a4088817d04ee 0x14fc08986d90186)) (q (w 0x840de87451ace 0x1e6c104813e8227 0x1b640108745091a 0x44c3cd87c308da) (w 0xab410c4121837a 0x4be0c48ad70257 0x1b6409783090711 0x1f0c232877d08da))) (q (q (w 0x4843e2879b0226 0x4be0de80210e8a 0xde2095c1890255 0x4bc0958141928a) (w 0x44c3e1846d0db2 0x1d1409087c50f36 0x123a089c1bd0042 0x92090c49f0946)) (q (w 0x37646f04025862e 0x11cc3be843f1196 0x44c01687c30db2 0x1d146a980210e8a) (w 0x44a010c1130042 0xbca010c021126a 0x94c03bc25d00ee 0x652095c1f90227)))))) (q (q (q (q (q (w 0x7e44d9817d131a 0x4be095894500ce 0xbcc69482550131 0x4ac4a28067025e) (w 0x22643d3409983f2 0x5f4033819d067a 0xbcc03b89b3128a 0x52c04c877d04a6)) (q (w 0x59204cc93703f2 0x12ac05c83df0112 0x10c411981d10712 0x24a044c25906f2) (w 0xe2402783df00de 0x734087874c809f 0x181c2e981d10af2 0x19c0278ceb15ae))) (q (q (w 0x9840a58089128a 0x33ec10c821105ae 0x1f0c0fc8aab0f8a 0x1b64061879b0132) (w 0x194014404f8042 0xdf449b81970296 0x13c1a081f90306 0x19442487c280cb)) (q (w 0x1b6402781890f8a 0x62403c404f8f36 0x19e010889e80cb 0x1e6c02780650f8a) (w 0x11ac5728aa2809f 0x18407786190972 0x84082810b0076 0x1b6406187650f6e)))) (q (q (q (w 0x19c3cd403b8f36 0x19e010865480cb 0x99433381371021 0x12e448f8ae501c6) (w 0x543e180670176 0x1edc01080650f8a 0xec3cd87450eca 0xc4416c4015809e)) (q (w 0x102420685e107d2 0x13e01087ee8077 0x1d1401687c30522 0x1d146a986d9002a) (w 0x251c2184065802a 0x129408a821105ae 0x74c6ec80650f8a 0x546a986d90186))) (q (q (w 0x10da032c74503f2 0x10fc645831f010a 0x19400a877d07e6 0x1be43c877c80cf) (w 0x1e621f81210135 0x5403c81350ef9 0x1b64142804e810b 0x1bc00a807f00ca)) (q (w 0xa1401080850f86 0x19a027c0650db2 0x1b6402787a713c6 0x6c3be404f8042) (w 0x1f1200dc0150072 0x8421f804d0fde 0x1bc0328287002a 0x84027801b0f86))))) (q (q (q (q (w 0x31ca00ac1bd00ca 0x1ec200dc4d50306 0x1e3424380218572 0x23a43e2404d802a) (w 0x1d141a0818300ae 0x13e00a878d009a 0x15e00a8d150f19 0x1b643a2804f015d)) (q (w 0x60c0cb404f80ae 0x42c1e0858080cb 0x136026879a80cf 0x1fac2f784691239) (w 0x12fc3e180f5090e 0x1e343db8765009a 0x1b62026c79b002a 0x12645c387c50326))) (q (q (w 0x543c687c301ea 0x1f0c25f802080df 0x8603780150f1a 0x1e3202bc0570db1) (w 0x8200ac0151122 0x1322010c04f1962 0x15c0a18bcb1af6 0xf8410f80210f8a)) (q (w 0x13400a805b1bb2 0x3745a04015837a 0x1360f285048043 0x4a43c787e71731) (w 0xd8a027c0b70e72 0x52201fc05f007e 0xd8a02bc87d08f6 0x14a037c33900be)))) (q (q (q (w 0x1884085805381de 0x1eca03fc0c3170e 0xb439c40858d72 0x414166863a8113) (w 0x1d2a049c37f0216 0xecc3bf409996fa 0x2be0be82568137 0x1e02044c0890f1d)) (q (w 0x2e605b80cb16d6 0x3760448b6b0135 0x1d2087cdd1177d 0x9b435a411586a6) (w 0x33cc12041218daa 0x40608081148253 0x7aa08ac9fb03d1 0x172401e412b8152))) (q (q (w 0xf4402b403d8b3a 0x1cec39c83f300af 0xbc3c3412f80c6 0x1dc209ac0150f2a) (w 0x4de00a8773005e 0x54358802f0d5d 0x1cf426e88368293 0x1e1a0a5c09b1102)) (q (w 0x1e420a7c7b5003e 0x54005879f005e 0x82403f86d482b3 0x219c59183cd1b96) (w 0x27c39f415b8eb6 0x1e543ad815b02cb 0x86c2d8817082b7 0x7e40d381970052)))))))) (q (q (q (q (q (q (w 0x21da014c1830682 0x16c07682fd017a 0x5c60c1810b020a 0x342fa855b154d) (w 0x30c1c2844f0b92 0x1a9c1e2821f02e2 0x219c591848d113e 0x1f8c200873b025e)) (q (w 0x4be01483410306 0xb2c13b8d710bd9 0x60c09781738ed6 0x332097c15b0682) (w 0xc1c364895514de 0x162402d850b0d52 0x2efc3a987331502 0x16dc09782ff070e))) (q (q (w 0x56c0148183002a 0x1e743b4830c825f 0x4be0ad8029025e 0x373c0b8803d035d) (w 0x52401ec21f10a6 0x1cec6c9876f0e5e 0x4dc01780290196 0x540978099026a)) (q (w 0x16c027810a825f 0x1d3c04f8739034e 0x2141f381830682 0x16dc097844b0f06) (w 0x1dbc39f404f802a 0x4be3d980cf005a 0x322c18f808311ed 0xfcc21f80390afe)))) (q (q (q (w 0x1af423d80728107 0x193c21f8d9302e2 0x20c058885303fa 0x17cc21f83f30122) (w 0x1ce09780290306 0x220465e82770295 0xa413781730136 0x1af2058c3410306)) (q (w 0x32c221872f007a 0x2c43bf8747046e 0x12c401480730132 0x297201ec04f025e) (w 0xf1413b890f007e 0x165c2d789ff061e 0x81c2bb83ad0762 0x46c3b88d8d03b2))) (q (q (w 0x75428587850d9e 0xf43a780890f1e 0x13c09783410306 0x1afc02d8306807b) (w 0x2bf201fcd930216 0x13bc195832d133a 0xc1c02d802b06c2 0x243c1878a810d7e)) (q (w 0x1e7c01986f3007e 0x5400f83f30f8e 0xae20081830682 0xac3c7817f0f21) (w 0x540a781590682 0x1e0408d87aa8057 0x1f1c014808304de 0x53c00981830f22))))) (q (q (q (q (w 0x9c00a803d0056 0x4d429a81648027 0xae3ad80150f2a 0xac067816b0a19) (w 0xae00a81ed0eb6 0x8cc10d8a7b19dd 0x22bc26a85550de6 0xf628c83bb0842)) (q (w 0xfe085835d10cd 0x1b4426a8abb0165 0x98c04f404f8f26 0x13c01f80b70826) (w 0x243f1803d0a16 0x14641f981830052 0x4c01580150a42 0x6cc1fa886a8013))) (q (q (w 0x6c55d8d950aea 0x15541df8cef0642 0x243c7878509aa 0xac00a85210a32) (w 0xd43c940098026 0xd43c2403d8f3a 0x4dc01e802f0f1e 0xac00a85210012)) (q (w 0x174415140098026 0x2c7c40e85e90b32 0x8d46448c8b00f2 0x14640df80358a32) (w 0x127c006403d802a 0x1acc10f8d7904d6 0x108428584430da6 0x27340c180290fc6)))) (q (q (q (w 0x148428c823504de 0x2401e81bf002a 0x4c28c80150056 0x272c01986f28013) (w 0x24841db8a0c8057 0x7c2e687851306 0x7c3c7402b8056 0xbc3cf403d8f8e)) (q (w 0xac200800b02ea 0xae00a8521007a 0xd400f826f1395 0x53c015803d046a) (w 0x9c004402b802a 0x212004c0130056 0x4e00a841b063a 0x4c3ce82d1049d))) (q (q (w 0x106c0428341012a 0xda009c0150012 0x2141a087c711c6 0x83a015c0150836) (w 0x9ec00687470b52 0x1e7433c86e10022 0x1f1c2b9801b0056 0x25404283410026)) (q (w 0x2600a80090836 0xb4a009c6a10a65 0x1f4c22e83a303ce 0x227c43380551612) (w 0x28f200dc5c3091a 0x153c656402b9656 0x32c43994035851e 0x6c3ad874f0052)))))) (q (q (q (w 0x1e0c01481628037 0x2400d87530f2a 0xde0c787388037 0x354c01481d30241) (w 0x13540bb403f83f2 0xc1c04b807100a2 0x87c0a1806d01ca 0x16c03186a707c2)) (q (w 0x42c1a089150fc6 0x1cdc0658c670d8e 0xdc01f873f0122 0x24658801b0012) (w 0x3d424c80128037 0x14f460d87968027 0x31b41818012807f 0x171c23a85068027))) (w 0x4e009801a809f 0x1ce200dcb8f0ea5 0x28c749003e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,118761551077428),(4,8322334773),(5,17114497145),(6,14631420108),(7,569517707998593420616675655733),(8,140203236532417),(9,8523661365),(10,983093),(12,37783433345946039964328002),(13,123153825849411),(14,4686022491058282971183),(15,17114521721),(16,1139538264442929327),(18,57180309553157),(19,876630),(20,15503909057),(21,93546062451159088593626258352450014904428864267919378),(22,16980385985),(23,968390476238168117),(24,76776124557403081585106965),(25,139649050722388),(26,572025878931218477),(27,123709420126272),(28,1139534415213011101),(29,2535603288052584509904627431735316),(30,1134976383652405334),(31,1008876143908839511),(33,1148544913605656640),(34,572025879065714767),(35,7674638256168252833927),(37,12751806599),(38,4095645615356193062959),(39,20771337607268989064325587104562585628),(40,864760405808562240),(41,32039854985043497655132169),(42,563017030140936269),(43,7933045764797969342472),(44,572025879065534511),(46,794711),(50,127558852411556),(51,314468810091798102447963144210),(52,139102516093015),(53,15369470004),(55,57181517512711),(58,97926828761958441661038596),(59,1139516821348941974),(61,563008231967301685),(62,108313439338637),(63,314468810091726050353966653469),(65,628950012817067029144112775221),(67,10134134813),(68,1013427572224737344),(69,1139541562978074800),(70,4095654597812812046342),(71,1769950940997263366),(73,37782842869967503686467604),(77,1013426472713093184),(78,38085775548871432930517058),(79,572015433302425665),(80,698226595234408607161044393998),(81,15053115179580162408514),(82,12819341489),(83,4649124498760406679617),(84,572014334193311791),(85,572010484761903169),(86,76471642185341785233424437),(87,12752142511),(90,7748474770410060284051),(92,9371959417566566719509),(94,747680010039181363),(95,21103644623547587729727411729937678380),(96,9298167936027263213632),(102,9798992004),(104,6936714435726596800540),(105,68725181521949),(106,86321663205428),(107,16980123805),(108,117107988783156),(109,86321663090740),(110,8301701434089642033216),(111,117108525670452),(112,117107988668468),(113,8389402715),(115,106115557081140),(116,262474421489111940856354873365),(117,118761551192116),(120,66527433515093),(124,123703179010133),(126,14429511732),(127,563016480653484061),(128,2109618213084866745056321056448516),(129,1116978477548609544),(131,1148541058604277856),(134,2515281253486273275493363101171732),(135,57180443664405),(136,12953551023),(137,139101174366358),(138,3136243757047152476169),(139,140203236270132),(140,118210721669252),(142,68725852823612),(145,10847153946332009881606),(146,31435797935126604023341085),(147,860291443683680392),(148,563009331076177940),(149,2576128494387962280992435329179668),(150,4612163453320444960834),(152,17114652724),(153,490925348289355796),(155,1008922870535585845),(156,68177841807427),(157,139101174472756),(158,572000587546312721),(159,1116971880478941278),(160,9408956488508502999160),(167,1035897191648772182),(168,1139536064413335652),(169,309515236287600690278674423861),(170,544992186539229222),(172,1008922873219956789),(174,1135023664799686749),(175,1315106069726666756),(176,11611185204),(179,11074052148),(180,15369281588),(181,477417848747499549),(182,69277353599062),(183,8523620411),(190,1433767),(192,1368199),(193,1892519),(195,17614380567315887108058750832987373634),(197,105563183808564),(200,4612235524109293625421),(203,127555161342116),(204,2555858464184223903071265800699922),(205,127554490237064),(207,127555161325704),(208,12684615745),(210,32038969482774016138862596),(213,1031442526463303813),(214,103366039478324),(215,38387896255731911054688272),(221,3837377684774383484973),(222,249),(227,218257487486980),(228,1148557007562391580),(229,69827377504285),(233,123708011577489),(239,117656200593472),(244,2435190919403122343945),(245,3911007016939516444692),(247,4362584109),(248,11745280052),(249,1144045712428351662),(250,1134992876326264854),(251,66527634972742),(252,1581233),(253,14647183207374101430290),(255,4362461201),(256,91270471360521),(258,12953460911),(259,1450159),(260,12953297041),(268,140203169161404),(270,4095636603756207259692),(271,1450129),(276,1031441424602669108),(277,1466420),(279,12013690932),(292,103366039732276),(293,103366039601204),(294,97867541938228),(295,1135012667737473111),(296,103365100077108),(305,14563614787),(308,1139547059529613432),(312,68725181480989),(314,12953559092),(330,9334845229950213267601),(332,307041168527758110209454997532),(333,9298122889581065871412),(336,103915527053364),(340,106115556941876),(341,9298118361792853803060),(346,16979959860),(347,139100905775156),(350,9408969986661927780404),(351,1144000076923781173),(360,1135030814108516405),(361,33551455035463848864268334),(369,563017027993190445),(373,106115691323444),(375,1010196854899879905402200621122),(380,123709488275616),(393,7315398701),(397,68726255427661),(402,314474552821518694062750154812),(403,1148544913472225344),(404,15369142324),(411,309517049787042104611669819408),(413,66527366520839),(414,1908965),(416,1908967),(422,1842018981267963910),(423,9150598488138068787264),(427,8322211925),(429,1135013220513448086),(438,15053020595190753755202),(439,855780697365053575),(443,65289927318506257505091704),(445,4612231009514147192884),(446,15503589512),(447,68723436593172),(450,2515281262251981731508037960089628),(451,16644776003),(454,1044939029345517732),(460,4686036001857030864941),(465,69827377635407),(467,4095636590562067726380),(480,218257487446025),(481,140203303690433),(485,88255274626574772458389508),(499,963886875604164694),(504,69825498619933),(527,136904231780439),(577,6510272591),(584,14462715784781162397702),(590,138552828133500),(608,69827377619015),(610,572025879132741702),(611,69827377741871),(614,15089999660526313381934),(619,15436906723),(631,1144032512986611838),(636,1139514613868953628),(643,68725651234869),(667,68723839246381),(671,16980123821),(676,116557896908809),(696,1648386740299874350),(705,32039854985043497655091204),(709,16980123700),(732,16913473660),(735,37480722140570883134464046),(739,68726724976693),(741,8523595835),(773,1751936540138848260),(776,1787965337157812228),(779,1823994134176776196),(782,9371959417022582866041),(785,3318043),(788,3252517),(792,3252519),(793,1062963873215545519),(794,3350823),(796,1787960941393371154),(797,1783483730447679532),(798,14429765779),(799,1819512527466643500),(803,143615855595693014157250052100),(805,14499618272979467206722),(808,1139533859148005463),(812,3318085),(818,3318097),(819,14610298737421724516418),(828,140203236532443),(848,3556950021),(866,12953321524),(875,6912925781),(879,544994935452770340),(883,91267988701235),(886,563007134804648013),(893,139102516387892),(908,117110941655092),(909,572025875709927444),(911,954848891298914397),(914,1139533865389334624),(915,1139536064412590180),(929,88255422209552704338296836),(949,8523358268),(965,68726255476821),(999,12617809972),(1001,69827377741886),(1002,572025878663061551),(1017,6308945990),(1019,17114833084),(1020,17114833125),(1022,139098758094900),(1027,8486529217774857560160),(1031,262470492037476332793191841836),(1034,139098758209588),(1035,117110606028852),(1036,118761685950612),(1038,125358352932996),(1045,69825498636368),(1047,76169411045731338307141684),(1048,8523538497),(1050,17114325164),(1053,69825498669118),(1055,14161330326),(1059,83021651435585),(1063,56823350899569048402034740),(1065,8523358256),(1069,139100905914420),(1075,8523620432),(1081,67707741676898214035865665),(1086,6510329873),(1087,8523620369),(1088,1026926273861558336),(1096,712712),(1101,106115489833105),(1103,8523620444),(1105,139101174136884),(1106,1237012),(1110,139101174267956),(1114,2150183033198864486649485104529412),(1115,563017027187785773),(1120,959364588843016244),(1128,959348643239321652),(1134,1031422181739896884),(1136,712724),(1138,53332622876701),(1141,140200685658164),(1142,1126026365982359730),(1144,1220630),(1145,14362280022),(1150,4612231009513811648564),(1154,1139548705977974836),(1158,69827377766465),(1161,137454121820307),(1165,139648044269620),(1166,6510313559),(1167,8389402701),(1170,68723839205405),(1174,8523669591),(1175,4058752127208035762198),(1176,954848893044170884),(1177,2040037),(1178,16711950551),(1180,16711950549),(1181,2040039),(1186,1117010915222388856),(1193,11141300276),(1204,12952707139),(1206,56631157776406),(1213,56630687973398),(1224,16711680064),(1232,11946737727),(1235,6912925715),(1236,68725987065885),(1237,69827377684545),(1245,69827377872958),(1249,1135032458745126981),(1262,126459139006569),(1265,55531511914525),(1266,5704491016),(1277,696339),(1294,69827176046639),(1296,69825296998447),(1297,1220616),(1301,37480722217145821701881905),(1308,495453140528414807),(1318,2515281262251981731506388558430236),(1329,69825297129531),(1334,118211795779732),(1338,69827377504315),(1343,8389140539),(1350,468430992873889839),(1356,743153319124181060),(1370,68725987065941),(1372,69823350833199),(1386,1139540459775164573),(1392,12684107838),(1410,1324115471964553303),(1411,139652338819167),(1423,130307430326404),(1424,47834460635158),(1425,794703),(1435,68723436593188),(1446,572024229798355023),(1451,855781792648306775),(1457,262471701406067351385574752260),(1461,123709488275604),(1462,745559),(1470,5704802357),(1471,69827377520690),(1475,3557007382),(1480,5839020054),(1495,180241),(1506,6913007703),(1522,752158319288533062),(1523,4501446951832146714645),(1538,119688268305299409180672066),(1540,563017029805056045),(1544,69825498636373),(1549,572025879535558743),(1552,5704491030),(1558,8523726935),(1563,544991085618315332),(1565,6510329933),(1573,1134986279256858705),(1574,3910970977696532979718),(1590,8523538514),(1605,123709488275589),(1613,5839167541),(1615,572013783833829438),(1624,69827377504309),(1636,563017030409134125),(1646,106114818867350),(1659,1116978477548609557),(1660,57180980633668),(1666,10847153946333888954391),(1673,468430992873914404),(1674,5838905373),(1684,12953575596),(1705,15101075613),(1708,9371981942711529709673),(1709,1008892084881104917),(1715,16980123822),(1727,1044962118283944007),(1732,2535563671855448907461402672087084),(1764,8523143429417253658646),(1767,35737685041172),(1772,136349106503689),(1773,712721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd041e180290f21 0x15e03180568053 0x53c00a802900a1 0x1ea014c0150026) (w 0x1ea036c7890e9e 0x1b400f876d0f7e 0x4c0048029002a 0x326c01980648053)) (q (w 0x1d241a081f90f6a 0x4b448e40658f6a 0x10c3d6875b0f2a 0x1cfc6a986d48087) (w 0x3454032805d0086 0x1b600480290026 0x34197838116c5 0xc9c23d84a7084a))) (q (q (w 0x19e400887410e66 0x19402e804300da 0x245b680f50d42 0x191a006c0290026) (w 0xba429b80bb058e 0x2ebc02f8a7f05ca 0x3d444888e10d42 0xa4004800d050e)) (q (w 0xed401081f28013 0xcf42aa85910b32 0x3b46948076801b 0x1b9c2d34011820a) (w 0x1b4c2e4845309a2 0x1b240068a4d02fa 0x17cc27e80110186 0x123461d8b23004e)))) (q (q (q (w 0x359c200853f03f2 0x442006c009113e 0x366b3800d0562 0x4600a802f07cd) (w 0x1b6c07780c300cd 0x8243b4848d03ea 0x44433800d1896 0x9c03f400d804e)) (q (w 0x4e2468c3b1646 0xd542d18be50179 0x414085810d01da 0x344a010c0150a3e) (w 0x22c39e84d117ce 0x8405b8a6d061e 0x114c2fa82cf0ace 0x4c1c285c91076))) (q (q (w 0x1d1c39986a7043e 0x44200800d0e72 0x219c591887d078a 0x9c28f848d113e) (w 0x44a006c0150012 0x7e45c3801181da 0x4c06b86d08027 0x4600881048027)) (q (w 0x343ce80130e75 0x3401682d0801b 0x8605680148027 0x10fc01c8c8b001d) (w 0x1d1c010809b01ba 0x13f400680370026 0xc4008400d8012 0x7e400f802d02b2))))) (q (q (q (q (w 0x3401e805103be 0x247c05f400d802a 0x170c5a6848d01c6 0x1c6c1bf8027001f) (w 0x3132008c00d0012 0xc1828505003a 0xdfc38d80110602 0x9c2e180150a3e)) (q (w 0x54a008c009001a 0x171c283845d0056 0x7ea009c225166e 0x11740748667116a) (w 0x32c5a680351812 0x170c48f80bb018e 0x4c00780150a3e 0x2ec0658b4d004e))) (q (q (w 0x1b9a007c5c3123e 0x2dfc2828179091a 0x440078301060a 0x2400680150a3e) (w 0x15ac16789ba8023 0x4c38d80928027 0x13141d183d2803b 0x71c19c806f175e)) (q (w 0x18fc31d86650c2e 0x8600a80130a3e 0x172c08e849b009d 0x464536402984fe) (w 0x88c3c982590356 0x6d445b80351a52 0x4dc36880290042 0x32c06380c30176)))) (q (q (q (w 0x1e0c3a9801d016e 0x170c00480270022 0xc040914011801a 0x18ec02f8631003a) (w 0xdfc38d80130216 0x4e01380150a3e 0xd6a015cd530d99 0x845d781b501da)) (q (w 0x51c36480290d3e 0x2ec01582f9028a 0x4c06580c70186 0x442588037004e) (w 0x4600685d90012 0x4e39987410039 0x3c39b8b6b0e75 0x1ccc00980b70196))) (q (q (w 0x3400480110e72 0x42c5918052801f 0x1db4071891f020a 0x4600a801f0f7e) (w 0x1e7c6a981d3057d 0x7c02881f90022 0xbe2008c01503be 0x2c8c2c14013828a)) (q (w 0x4c3cf80e3123e 0x30c05d87810dba 0x1efc00880cb018e 0x1440ef801f0eda) (w 0x3600a800d001e 0x298a007c0a91571 0xfcc21b8c4d08f6 0x2df43a7874b0a0a)))))) (q (q (q (q (q (w 0x2ac1808305070e 0x373c076805f001e 0x147c2db81050216 0x214a008c015004e) (w 0x9c00a851f0256 0x20a009c009001a 0x1da43a5850502f2 0xc143a98b7d0e9e)) (q (w 0x147c00880130602 0x3417080150012 0xcec03a40118be6 0x196430b83c10672) (w 0x20643a740138c76 0x12c409b80ab070e 0x32c05b80150b6e 0x147c009863e803b))) (q (q (w 0x5428f800f0027 0x32c013876b04f2 0x1daa007c0bb018e 0x34008800f0506) (w 0xe4364400f8012 0x1d4c3a787690e96 0x32c061801d001e 0x34658800d0022)) (q (w 0x463fb8790801f 0x78431583cb0a05 0x2a34173861703b6 0x1840f581a501de) (w 0x147c082810b00be 0x41c3cf401d802a 0x373c00e4021802a 0x3c0b6800d0012)))) (q (q (q (w 0x7c3b6401d802a 0xb0c00940298e9e 0x5417482e503ba 0x1eac2aa8ad48057) (w 0x87c14a830f1a26 0xcc02b86bf14da 0x147c00f83f30dba 0x764008802f802a)) (q (w 0x9dc13c823d0026 0x56406580b70056 0xf406380bb0962 0x540b6802902d6) (w 0x6ac277825e8023 0xbc36e87ab02fa 0x1c9a009c015003e 0x88c00987910ff2))) (q (q (w 0xb040db823f0dbe 0xa0c18981ef05d2 0x5ac25881590022 0x32c05b816d0052) (w 0x2e2008c015007a 0x1e42009c015003e 0x4401080130392 0x5b4014816b007a)) (q (w 0xa400e807b002a 0x24006800f02da 0x19443ce400d802a 0x1a41688746801f) (w 0x3e00a800f0136 0x182c32c805f00e9 0x232008c6250c56 0x28e4282897b0082))))) (q (q (q (q (w 0x57c12185a30b4a 0x5419a81f70a3e 0x147c078800e8027 0x234282400f802a) (w 0x90c14785a31472 0x1841b08023048a 0xcd40fb851f0002 0x4a2000c01506fe)) (q (w 0x44009828f0266 0xcd41bf809d0002 0x544d3851f01e2 0x2f14053800e8003) (w 0x649680150002 0xfb41d5804d0331 0x25b44bd892f0b42 0x544d383350a3e))) (q (q (w 0x4040478490801f 0x4063800f01ee 0x147c0788335125a 0x1c6c2b84001802a) (w 0x79431a8c4d0d2e 0x28e42828d0506fe 0xc1409c8b91021e 0x7dc000836b0006)) (q (w 0x2428f800d066a 0x8cc66e4001802a 0xb43d4400381f6 0x2243c140098f26) (w 0x7c016879e801b 0x27a007c03d001a 0x1a404d40118e9e 0x36392800d01f2)))) (q (q (q (w 0x1b3a007c00f00a1 0x1e02009c6dd003e 0x11a417740158016 0x7e01b8782803b) (w 0x8626083a3186d 0x2d412c817d05bd 0x8e11983fb0c7a 0x932014c0010e31)) (q (w 0xae000822f01b2 0x18d4169851f1609 0x1f5401f801d08ba 0x306c02a84b90906) (w 0x762e184b1090a 0x65c0cd80a50095 0x804085402f8302 0xcf40174031924a))) (q (q (w 0x8ac114802b019a 0xbe000816900d6 0x1c7c23682a901a1 0x412440358002) (w 0xe6000824c806f 0x942020c0010495 0x406f40438002 0x13600080d88097)) (q (w 0x8aa027c00101c1 0x409d40518002 0x15600082b680a7 0x1ff202bc0010f9d) (w 0x4150405d8002 0x18600080e680bf 0x20ba032c0010d89 0x442d40678002))))))) (q (q (q (q (q (q (w 0x1be00081f080db 0xaf2038c001109d 0x431c40738002 0x1de00088a280eb) (w 0x3aa03cc0011159 0x414c407b8002 0x20e00088c080ff 0xbaa042c0010359)) (q (w 0x446840898002 0x23600088dc8117 0x1bea047c00111f9 0x41bd40918002) (w 0x25600089048127 0x246a04bc00109f1 0x440a40998002 0x2960008816813b))) (q (q (w 0x62a053c00111d5 0x43a140ad8002 0x2ce00089528163 0xaaa05ac0010535) (w 0x42c540b98002 0x2f600080d48177 0xaa2003c001000d 0x406d40c38002)) (q (w 0x32e0008168818f 0x582067c00102cd 0x403540d18002 0x356000832880d7) (w 0x3f206bc0010569 0x413a40d98002 0x376000811681b7 0x4f2000c0010261)))) (q (q (q (w 0x28c31180810142 0x7fc266863f1b12 0x1184237828b04fa 0x9f4145821c8103) (w 0x28619287d31376 0x28e2e484510bf1 0x1f0a063c0c70199 0x543be40df8b72)) (q (w 0x1e340058790802b 0x2c07c879e81c3 0x396005861c81c7 0xcf4036817d0719) (w 0x16c19e819e81cf 0x32c17481fd0216 0x35405b806b04ee 0x23405e80cc81d3))) (q (q (w 0x65a046c0d500a2 0x3560fc806102fa 0x32c0178737067a 0x1d1a075c0e900d6) (w 0x32c02880db01ce 0x1b1a073c0e900d6 0x36406d808d04e2 0x3ac074806b04ee)) (q (w 0x30443a4408d81ce 0x3ac01787450016 0x35439d808d0e72 0x3a4065806b067a) (w 0x3541a740e79266 0x32c017833d037a 0x39c04680e900d6 0x5bc472807e805f))))) (q (q (q (q (w 0x1d45bf406b891a 0x20c43b84005800a 0x29404280cc80eb 0x3640458412811b) (w 0x22e1f980ab04c6 0x9c045874b013d 0x13402780cc8117 0x13c0678038813f)) (q (w 0x33402680ac8157 0x1df406c80ab128a 0x9c00880510116 0x13407d80ac8023) (w 0x14406c80ab019a 0x443b98783009b 0x1cdc02687388023 0x2040d740118022))) (q (q (w 0x170c42982e514fe 0x28840dc806a8103 0x123455a88530ed6 0x1fa035c011004e) (w 0x6e453187d31442 0x27402e80cc80ff 0xc6c50e880e80bb 0x1743ce85c304fa)) (q (w 0x6e403f849b0926 0x47c16588530ed6 0xbc06c87530f26 0x5541a881248117) (w 0x5e40c188070f2a 0x41408580ed0166 0x9c04586d11ab6 0x1ac01787530f26)))) (q (q (q (w 0x30444f406b8022 0x36439d840100ba 0x22c1f886c68117 0x1ae008806b0e76) (w 0x36402e890d0f85 0x22c1f886d88117 0x4403587450f36 0x1d3c3c488728023)) (q (w 0x10a008c0110e72 0x36c046406b819e 0x1aa045c05101b2 0x42027c0cd009e) (w 0x174498406b8116 0x1dc06b808519ba 0x1de029805101b2 0x1ae008806b0efe))) (q (q (w 0x34406780030199 0xd425c400381b2 0x22c24680d90006 0x13a01ac01100d6) (w 0x22c3b9404f814a 0x26201ac011006a 0x31a035c0b701da 0xc021808d817a)) (q (w 0x227a04cc0c301b2 0x1dc200809902ba 0x1de00880350802 0x1e7404680ff0da1) (w 0x36c00180790086 0x4403b879301b2 0x26a201ac02f006a 0x1e3a03bc5f3160e)))))) (q (q (q (q (q (w 0xa436780770176 0x1e14049849c80ef 0x443c180770ee2 0x4405d802f006a) (w 0x1de55a877c806b 0x1e6c3e1808b091a 0x26600880350f1a 0x1e6c44d887f0d75)) (q (w 0x264008803500a6 0x22c472877c80a7 0x1e3436c879b091a 0x6f401a80530022) (w 0xd6034824e8023 0x106c01a80750e6d 0x87c023403586ae 0x1044066807d027e))) (q (q (w 0x24441f844b00f6 0x14420d82690156 0x1b4027404781ae 0x11a029c17d0302) (w 0x12140a6882b078a 0x106c13480530122 0x443a288470022 0xd600880350f86)) (q (w 0xd4008801b0039 0x2c7c40e8632803b 0x20c103844b0832 0x4420d80ab0096) (w 0x1b6403b802f00a2 0x121401a801d1352 0xb0464f401d8022 0x6f400e403596ae)))) (q (q (q (w 0x1d140348746803b 0x1d605a87c2808f 0x4400e841b0176 0x6c01f801880ef) (w 0x4403b85c3090a 0xbc05d87a88033 0x121401a87b28037 0x6c49d80bb00a2)) (q (w 0x6e008801d0032 0xd60178bc50f41 0xf1402b81cf0b29 0x159c04482ed1a52) (w 0x121460d8b570976 0x1b5201fc06500a2 0x1214014803f1352 0x6c20f893b006a))) (q (q (w 0x66008801d0032 0xbc3d387270f51 0x24b46e487948037 0x3340c0849901ea) (w 0x14400c80110156 0x4420d844b00f6 0x1e544968010803b 0x7600c801d1276)) (q (w 0x3b45908d7f1375 0x60c12b825b0582 0xd5c0788519100e 0x144008801d0ee6) (w 0x1e52014c02f0032 0xa43cd893b0dae 0x6400e87730022 0x7bc05481148023))))) (q (q (q (q (w 0x3b412c82c105ce 0x1b4c06281050216 0x27743ab80d900ba 0x1e14026877500a2) (w 0x4425880090e7a 0x6601784fd0f52 0x1740768c210da5 0x1ea40c180d90166)) (q (w 0x1dd400c87a1005e 0x442588009009a 0x1e9a004c02f0f0a 0x443c28009126a) (w 0x24e40a84009805e 0x1ea4004841b0036 0x1dd2004c02f0022 0xbc1708785009a))) (q (q (w 0x7606481c68033 0x15a431d803b0212 0x26ec171808103d2 0x1d5c165885313f6) (w 0x16453a85c30f46 0xbc004801901a6 0x2ebc035810a8033 0x1940a386b300c6)) (q (w 0x17cc00c80298e7a 0x6ba00cc02f0022 0xb045d782e705c6 0x60c059825701da) (w 0x1e8402885c30f46 0xbc0048a750032 0xbc00885f30052 0x644d580088033)))) (q (q (q (w 0x51c6ed86b28013 0x44004873d00ca 0x203a004c02f0032 0xeac24980a10322) (w 0x214c4dd87d3143a 0x170c6648a750596 0x2a6402140198012 0x28c0468cf91456)) (q (w 0x49403886db00fe 0x364026877f1386 0x214c16582e10ed2 0xbc004876b04ee) (w 0x2540c188ec8053 0x3341fd80fb0c7a 0x14406c80d7010a 0x9dc0148035805e))) (q (q (w 0x2429080270ed6 0x2874002863a8053 0x33244298a7f0032 0x9c002c0090b86) (w 0x13439b40198052 0x152451180428053 0x22c00181d301b6 0x64008802903f2)) (q (w 0x25c043806e8053 0xee3a3803500da 0x1b6c35e806313c9 0x7e40168d5303a6) (w 0xa400c80110076 0x61c26880b08077 0x3cc1a64025804a 0x9419b8baf00c6)))))))) (q (q (q (q (q (q (w 0x84602836d0c52 0x9c440878b011e 0xa4004803b0dda 0x6601780190e66) (w 0x18c5d7801d0215 0x18a4338802507a6 0x23c0108c050c96 0x4425883150f16)) (q (w 0x2401d86ed004e 0x1484014801912d2 0x2542f640198012 0x10405b810501da) (w 0x1e3c0d080d700a2 0x1e24002401d8032 0x1600c8739003a 0xb9c02d81fd06f9))) (q (q (w 0xb0412d80ed0212 0x76028818304ae 0x6400282e1003d 0x1d12002c0110962) (w 0x33dc45240199322 0x1b402a877d00de 0x37c49a8035009a 0x6200fc2e10022)) (q (w 0x1406f801f005a 0x6600288f30022 0x251400fc0230199 0x10a010c0d9011a) (w 0x23401080cf15c2 0x354c06c87450596 0x8600280110be6 0xdda011c1030ef9)))) (q (q (q (w 0x8c21f807b000e 0x1d1403281471bb2 0x14401086d90396 0x24d400c80050022) (w 0x1447940078022 0x1e4188005800e 0x26c0068075008d 0x3607c841b0962)) (q (w 0x12645b685cb017d 0xc0c6364019800a 0x8e29e8c2c8043 0x64402283990031) (w 0x8c01085c309a2 0xe9a00cc0050012 0x30b43f985cb098e 0xe62010c0050932))) (q (q (w 0x6463680210b42 0x242908009000a 0x140088007001a 0xb44188744800f) (w 0x1c4d5801101be 0x37644484009800a 0x243a281f903a6 0x6f40028011000e)) (q (w 0x1e06d804e800b 0x2606680731225 0x35c029883504ad 0x14028803d0f22) (w 0x2b40c080b8801b 0x16fa008c05104b6 0x139417282e90716 0x1040ab82770dbe))))) (q (q (q (q (w 0x3b408280b70072 0x2a3400680690022 0x13400d84d10a36 0x2ba006c05105c2) (w 0x22008c05105ba 0x6040184009813e 0x2dc025809f0dba 0x100402880330072)) (q (w 0x23c40334019800a 0x60412d825701da 0x6400880830012 0xb84055800d0bb2) (w 0xbc02884fd09ae 0xb940be89a0801b 0x14401a827700da 0x234277801e8033))) (q (q (w 0x6ea00dc00501b2 0x1844021863b04ee 0x29fc00d8017019e 0x34c009808d13f6) (w 0xcec54680190f8e 0x1344078879101b2 0x1efc3b687ab1ab2 0xb8400680150016)) (q (w 0x36017800509fa 0x20d4068812700ad 0x60412d82570092 0x14405580830012) (w 0x1b401a40098022 0x34406781408027 0x10a00bc0050f8a 0x1e9a00cc08d00be)))) (q (q (q (w 0x6436c847313c6 0x4c3e180d9002e 0x2400a801101c2 0x13f426b800d0f8a) (w 0x46017800505c2 0x1f1400486d70029 0xb8427e84d7001a 0x3601780050022)) (q (w 0x135c3da80090015 0x3400e802f000a 0x124093401185c2 0x1440158037019a) (w 0x1f1400087b08027 0x6f4002800d0022 0x81416a836e8003 0xac06680610302))) (q (q (w 0x5401980ab00ae 0x1402880010e92 0x1e404987c6801b 0x148407881df0006) (w 0x43a487ab0f8a 0x460178005001a 0x10c04680ff0db9 0x3c06c800301b6)) (q (w 0x443cf80e301ca 0x1f143d5800d0802 0xbc00280010e92 0x20d406880128007) (w 0x2ac0c1825704b6 0x29c003400d80a2 0x5400684d70012 0x16002802f0006)))))) (q (w 0x1d1406e80db0431 0xc00284010016 0x1bd0002 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h20 h28 h36 h44 h58 h59 h64 h76 h81 h91 h92 h100 h110 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1196,Z2117,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u15 Z309 15),Z1510,(R u15 Z2386 15),Z3756⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1672 1) 37),(R (R Z2615 u59 59) u179 179),(R Z4020 u20 20)⟩,⟨(R u91 Z970 91),Z1905,Z2850,Z4123⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1228 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u1 Z417 1),Z1532,Z2411,Z3898⟩,⟨(R (R Z694 u16 16) u142 142),Z1755,(R u36 Z2661 36),Z4040⟩,⟨(R u21 Z1045 21),(R u37 Z1960 37),(R u57 Z2926 57),Z4141⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,Z3525⟩,⟨(R u12 Z470 12),Z1553,Z2470,Z3941⟩,⟨Z817,Z1808,(R u37 (R u21 Z2720 21) 37),Z4073⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),Z3105,Z4161⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u21 Z1449 21),Z2335,Z3651⟩,⟨Z505,Z1606,(R (R Z2562 u58 58) u178 178),Z3983⟩,⟨Z920,(R (R (R u36 Z1842 36) u44 44) u164 164),Z2796,Z4092⟩,⟨(R u21 Z1133 21),(R u120 Z2057 120),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3263 u123 123)⟩,⟨(R (R Z352 u69 69) u79 79),Z1514,Z2390,Z3813⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R Z2620 u59 59) u179 179),(R Z4025 u20 20)⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),(R u120 Z2891 120),Z4127⟩⟩,⟨⟨(R u65 Z64 65),(R Z1256 u27 27),Z2200,Z3491⟩,⟨(R u65 Z440 65),Z1538,Z2420,Z3904⟩,⟨Z708,(R Z1760 u100 100),(R u120 Z2678 120),Z4044⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u121 Z2939 121),Z4146⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1336 u92 92) u122 122),(R (R Z2273 u76 76) u100 100),Z3557⟩,⟨(R u12 Z474 12),Z1562,(R (R Z2485 u110 110) u128 128),Z3947⟩,⟨(R (R Z824 u76 76) u79 79),(R Z1814 u100 100),(R u101 (R u85 Z2746 85) 101),Z4078⟩,⟨(R u85 Z1106 85),(R u36 Z2018 36),(R u57 Z3117 57),(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u85 Z1475 85),Z2343,Z3666⟩,⟨(R Z509 u76 76),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3995⟩,⟨Z924,(R u37 Z1875 37),Z2823,Z4099⟩,⟨(R u85 Z1156 85),(R u57 Z2070 57),(R (R (R Z3205 u110 110) u122 122) u128 128),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1220,(R (R Z2164 u110 110) u122 122),Z3321⟩,⟨Z401,Z1519,(R u15 Z2395 15),Z3821⟩,⟨Z651,(R u36 Z1723 36),(R Z2642 u123 123),(R Z4029 u20 20)⟩,⟨Z1019,(R u101 Z1932 101),(R (R u120 Z2907 120) u128 128),Z4132⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1274 91) 121),Z2211,Z3501⟩,⟨(R u65 Z447 65),Z1542,Z2435,Z3909⟩,⟨(R Z721 u110 110),(R u36 Z1771 36),(R u120 Z2686 120),Z4049⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R u121 Z2943 121),Z4151⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1340 u92 92) u122 122),(R u37 Z2278 37),Z3602⟩,⟨Z479,(R u91 Z1580 91),(R u57 Z2490 57),Z3952⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),(R Z2776 u56 56),Z4084⟩,⟨(R u85 Z1110 85),(R u36 Z2029 36),(R u121 Z3138 121),(R u85 Z1110 85)⟩⟩,⟨⟨Z287,(R u85 Z1487 85),Z2347,Z3690⟩,⟨(R u12 Z516 12),(R Z1653 u92 92),Z2586,Z4003⟩,⟨Z929,(R u101 Z1890 101),(R Z2830 u56 56),Z4114⟩,⟨(R u85 Z1166 85),Z2086,(R (R (R Z3210 u110 110) u122 122) u128 128),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1224 120),(R (R Z2169 u110 110) u122 122),Z3327⟩,⟨Z405,Z1525,(R u15 Z2401 15),Z3854⟩,⟨(R (R Z666 u69 69) u79 79),(R u36 Z1728 36),Z2647,Z4035⟩,⟨Z1038,(R u101 Z1941 101),(R (R u120 Z2911 120) u128 128),Z4136⟩⟩,⟨⟨Z88,Z1294,(R Z2220 u123 123),Z3519⟩,⟨(R u12 Z460 12),Z1546,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3913⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u36 Z1775 36),Z2700,Z4069⟩,⟨(R u21 Z1078 21),(R u101 Z1996 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4157⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2325 u110 110),Z3639⟩,⟨Z495,Z1588,Z2541,Z3958⟩,⟨Z901,(R u36 Z1831 36),(R u120 Z2792 120),Z4088⟩,⟨Z1129,(R u120 Z2047 120),Z3158,Z1129⟩⟩,⟨⟨Z293,Z1501,Z2354,Z3745⟩,⟨(R u15 Z530 15),(R (R Z1657 u92 92) u128 128),(R Z2592 u122 122),Z4013⟩,⟨Z936,(R u101 Z1895 101),(R u120 Z2840 120),Z4118⟩,⟨(R u85 Z1170 85),(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1205 u20 20) u56 56),Z2124,(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z323 u5 5),Z1511,Z2387,Z3757⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R (R Z2616 u59 59) u179 179),(R Z4021 u20 20)⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),Z2858,Z4124⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3447⟩,⟨(R u1 Z420 1),Z1533,Z2413,(R Z3900 u20 20)⟩,⟨(R (R Z697 u16 16) u142 142),Z1756,(R u120 Z2674 120),Z4041⟩,⟨(R u21 Z1046 21),(R u37 Z1961 37),(R u57 Z2927 57),Z4142⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2255,Z3545⟩,⟨(R u12 Z471 12),(R u15 Z1556 15),(R (R Z2482 u110 110) u128 128),(R Z3943 u20 20)⟩,⟨Z818,Z1809,(R u101 (R u85 Z2736 85) 101),Z4074⟩,⟨(R u21 Z1085 21),Z2009,(R u57 Z3106 57),Z4165⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u21 Z1452 21),Z2340,Z3661⟩,⟨(R Z506 u76 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3987⟩,⟨Z921,(R (R (R u36 Z1843 36) u44 44) u164 164),Z2797,Z4093⟩,⟨(R u21 Z1140 21),(R Z2059 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1217 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3317⟩,⟨Z353,Z1515,(R u15 Z2391 15),Z3816⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u101 (R u65 Z1703 65) 101),Z2630,(R Z4026 u20 20)⟩,⟨(R u91 Z982 91),(R u37 Z1911 37),(R u120 Z2897 120),Z4128⟩⟩,⟨⟨(R u65 Z65 65),(R u121 (R u91 Z1265 91) 121),Z2201,Z3495⟩,⟨(R u65 Z441 65),Z1539,Z2425,Z3905⟩,⟨Z709,(R Z1761 u100 100),(R u120 Z2680 120),Z4045⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u121 Z2940 121),Z4147⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1337 u92 92) u122 122),(R (R Z2274 u76 76) u100 100),Z3559⟩,⟨(R u12 Z475 12),(R u15 Z1563 15),(R Z2486 u128 128),Z3948⟩,⟨(R (R Z825 u76 76) u79 79),(R Z1815 u100 100),Z2753,Z4081⟩,⟨(R u85 Z1107 85),Z2020,(R u57 Z3118 57),(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1478 85),Z2344,Z3668⟩,⟨(R Z511 u76 76),Z1634,Z2577,Z3997⟩,⟨Z925,(R u37 Z1878 37),Z2824,Z4100⟩,⟨(R u85 Z1157 85),(R u57 Z2074 57),(R (R Z3206 u122 122) u128 128),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1221 120),(R (R Z2166 u110 110) u122 122),Z3322⟩,⟨Z402,Z1520,(R u15 Z2398 15),Z3823⟩,⟨Z654,(R u36 Z1724 36),(R Z2644 u123 123),(R Z4031 u20 20)⟩,⟨Z1028,(R u101 Z1934 101),(R u120 Z2908 120),Z4133⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1277 91) 121),Z2214,Z3505⟩,⟨(R u65 Z449 65),Z1543,Z2437,Z3910⟩,⟨(R Z722 u110 110),(R u36 Z1772 36),Z2688,Z4065⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),(R u121 Z2944 121),Z4152⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1379 91),(R u37 Z2281 37),Z3613⟩,⟨Z484,Z1583,Z2511,Z3953⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1824 36),(R Z2777 u56 56),Z4085⟩,⟨(R u85 Z1111 85),(R Z2035 u56 56),(R u121 Z3143 121),(R u85 Z1111 85)⟩⟩,⟨⟨Z288,(R u85 Z1488 85),Z2348,Z3694⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R Z1654 u92 92) u128 128),(R Z2588 u122 122),Z4005⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),(R u120 Z2837 120),Z4115⟩,⟨(R u85 Z1167 85),(R u121 Z2093 121),Z3211,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,Z2170,Z3328⟩,⟨Z406,Z1527,(R u15 Z2402 15),Z3866⟩,⟨(R (R Z668 u69 69) u79 79),Z1729,Z2649,Z4036⟩,⟨(R Z1039 u92 92),(R Z1957 u110 110),(R u57 Z2923 57),Z4138⟩⟩,⟨⟨(R u1 Z90 1),Z1296,(R Z2221 u123 123),Z3521⟩,⟨(R u12 Z462 12),Z1547,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3915⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1782,(R u37 (R u21 Z2710 21) 37),Z4070⟩,⟨(R u21 Z1079 21),(R u101 Z1997 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4158⟩⟩,⟨⟨Z141,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2330,Z3641⟩,⟨Z502,(R u91 Z1592 91),Z2548,Z3959⟩,⟨Z903,(R u36 Z1834 36),(R u120 Z2793 120),Z4089⟩,⟨(R u21 Z1130 21),(R u120 Z2051 120),Z3166,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1503,Z2382,Z3746⟩,⟨(R u91 Z554 91),(R (R Z1658 u92 92) u128 128),(R Z2593 u122 122),Z4015⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1896 101),(R u120 Z2841 120),Z4119⟩,⟨(R u85 Z1171 85),(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1213,Z2135,(R (R Z3260 u123 123) u128 128)⟩,⟨Z332,Z1512,Z2388,Z3773⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u59 59) u179 179),(R Z4023 u20 20)⟩,⟨Z972,(R u37 Z1907 37),(R u120 Z2888 120),Z4125⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1242 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u1 Z421 1),Z1536,Z2414,Z3901⟩,⟨Z698,Z1757,Z2675,Z4042⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),(R u57 Z2928 57),Z4143⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2261,Z3546⟩,⟨(R u12 Z472 12),Z1557,(R Z2483 u110 110),Z3944⟩,⟨Z819,Z1811,(R u101 (R u85 Z2742 85) 101),Z4076⟩,⟨(R u85 Z1103 85),Z2011,(R u57 Z3111 57),Z4166⟩⟩,⟨⟨Z173,(R u21 Z1458 21),Z2341,Z3663⟩,⟨(R Z507 u76 76),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3989⟩,⟨Z922,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2804,Z4097⟩,⟨(R u21 Z1142 21),Z2064,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1218 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3318⟩,⟨Z372,Z1516,(R u15 Z2392 15),Z3817⟩,⟨(R Z643 u5 5),(R u101 (R u65 Z1704 65) 101),Z2639,(R Z4027 u20 20)⟩,⟨(R Z985 u81 81),(R u37 Z1913 37),(R u120 Z2901 120),Z4130⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1268 121),Z2203,Z3496⟩,⟨(R u65 Z443 65),Z1540,(R Z2430 u79 79),Z3907⟩,⟨(R Z719 u110 110),Z1765,Z2682,Z4047⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R u121 Z2941 121),Z4148⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1338 u92 92) u122 122),(R (R Z2275 u76 76) u100 100),Z3560⟩,⟨Z476,(R u15 Z1569 15),(R (R Z2487 u110 110) u128 128),Z3950⟩,⟨(R (R Z826 u76 76) u79 79),(R u36 Z1819 36),Z2770,Z4082⟩,⟨(R u85 Z1108 85),(R u36 Z2022 36),(R u121 Z3132 121),(R u85 Z1108 85)⟩⟩,⟨⟨Z284,(R u85 Z1481 85),Z2345,Z3670⟩,⟨Z512,Z1635,Z2579,Z3999⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),Z2826,Z4101⟩,⟨(R u85 Z1158 85),(R u57 Z2076 57),(R (R (R Z3207 u110 110) u122 122) u128 128),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1222,(R Z2167 u122 122),Z3323⟩,⟨Z403,Z1521,Z2399,Z3824⟩,⟨Z663,(R u36 Z1726 36),(R Z2645 u123 123),(R Z4032 u20 20)⟩,⟨(R Z1036 u92 92),(R u101 Z1937 101),(R (R u120 Z2909 120) u128 128),Z4134⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),(R Z2217 u123 123),Z3506⟩,⟨Z455,Z1544,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3911⟩,⟨(R Z723 u110 110),(R u36 Z1773 36),(R u120 Z2691 120),Z4066⟩,⟨Z1076,(R u101 Z1987 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4153⟩⟩,⟨⟨(R u65 Z128 65),(R u91 Z1384 91),(R u37 Z2284 37),Z3632⟩,⟨Z491,(R u91 Z1584 91),(R u121 Z2516 121),Z3954⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R u120 Z2790 120),Z4086⟩,⟨(R u85 Z1112 85),(R u120 Z2045 120),(R u121 Z3144 121),(R u85 Z1112 85)⟩⟩,⟨⟨Z291,Z1496,Z2351,Z3703⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R Z1655 u92 92) u128 128),(R Z2589 u122 122),Z4006⟩,⟨(R Z932 u81 81),(R u101 Z1892 101),(R u120 Z2838 120),Z4116⟩,⟨(R u85 Z1168 85),(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1226 120),Z2188,Z3388⟩,⟨(R u1 Z408 1),Z1529,Z2403,Z3868⟩,⟨(R (R Z670 u69 69) u79 79),Z1732,(R u36 Z2650 36),Z4037⟩,⟨(R Z1040 u92 92),Z1958,(R u57 Z2924 57),Z4139⟩⟩,⟨⟨(R u1 Z91 1),Z1305,(R Z2222 u123 123),Z3522⟩,⟨(R u12 Z463 12),Z1550,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3916⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1785,(R u37 (R u21 Z2716 21) 37),Z4071⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4159⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R u91 Z1392 91) u92 92) u123 123),Z2332,Z3644⟩,⟨Z503,(R u91 Z1597 91),Z2551,Z3960⟩,⟨(R Z904 u20 20),(R u36 Z1837 36),(R u120 Z2794 120),Z4090⟩,⟨(R u21 Z1131 21),Z2052,Z3168,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1504,Z2383,Z3747⟩,⟨(R u91 Z558 91),Z1659,Z2594,(R Z4017 u20 20)⟩,⟨(R u91 Z967 91),(R u101 Z1898 101),(R u120 Z2842 120),Z4121⟩,⟨Z1182,(R u121 Z2109 121),Z3253,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3262 u123 123) u128 128)⟩,⟨Z333,Z1513,(R u15 Z2389 15),Z3810⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u59 59) u179 179),(R Z4024 u20 20)⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),(R u120 Z2889 120),Z4126⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1245 57),Z2197,Z3489⟩,⟨(R u65 Z434 65),Z1537,Z2416,Z3903⟩,⟨Z700,Z1758,Z2677,Z4043⟩,⟨(R u21 Z1057 21),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4145⟩⟩,⟨⟨(R u65 Z115 65),Z1331,(R (R Z2271 u76 76) u100 100),Z3547⟩,⟨(R u12 Z473 12),(R u15 Z1561 15),(R (R Z2484 u110 110) u128 128),Z3946⟩,⟨Z823,(R Z1813 u100 100),(R u101 (R u85 Z2745 85) 101),Z4077⟩,⟨(R u85 Z1104 85),(R u36 Z2016 36),(R u57 Z3112 57),Z4167⟩⟩,⟨⟨Z179,(R u21 Z1461 21),Z2342,Z3665⟩,⟨(R Z508 u76 76),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3990⟩,⟨Z923,(R u37 Z1873 37),Z2806,Z4098⟩,⟨(R u21 Z1144 21),(R u57 Z2067 57),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1219,Z2158,Z3319⟩,⟨Z400,Z1518,Z2394,Z3820⟩,⟨Z650,Z1712,(R Z2641 u123 123),(R Z4028 u20 20)⟩,⟨Z1016,(R u37 Z1915 37),(R (R u120 Z2906 120) u128 128),Z4131⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),Z2205,Z3500⟩,⟨(R u65 Z446 65),Z1541,(R Z2432 u79 79),Z3908⟩,⟨(R Z720 u110 110),(R u36 Z1770 36),(R u120 Z2684 120),Z4048⟩,⟨(R u85 Z1064 85),(R Z1983 u167 167),(R u121 Z2942 121),Z4149⟩⟩,⟨⟨(R u65 Z125 65),(R Z1339 u122 122),Z2276,Z3598⟩,⟨Z478,(R u15 Z1573 15),Z2488,Z3951⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1821 36),Z2771,Z4083⟩,⟨(R u85 Z1109 85),Z2026,(R u121 Z3137 121),(R u85 Z1109 85)⟩⟩,⟨⟨Z286,(R u85 Z1482 85),Z2346,Z3689⟩,⟨(R u15 (R u12 Z513 12) 15),Z1640,Z2583,Z4001⟩,⟨Z927,(R u101 Z1889 101),(R Z2829 u56 56),Z4102⟩,⟨(R u85 Z1159 85),(R u57 Z2080 57),(R (R Z3209 u110 110) u122 122),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1223 120),(R (R Z2168 u110 110) u122 122),Z3325⟩,⟨Z404,Z1524,(R u15 Z2400 15),Z3825⟩,⟨(R (R Z665 u69 69) u79 79),(R u36 Z1727 36),(R Z2646 u123 123),(R Z4033 u20 20)⟩,⟨(R Z1037 u92 92),(R u101 Z1938 101),(R (R u120 Z2910 120) u128 128),Z4135⟩⟩,⟨⟨(R u65 Z71 65),Z1288,(R Z2219 u123 123),Z3517⟩,⟨Z459,Z1545,(R (R (R Z2457 u16 16) u44 44) u176 176),Z3912⟩,⟨(R u15 Z743 15),(R u36 Z1774 36),(R Z2697 u100 100),Z4068⟩,⟨(R u21 Z1077 21),(R u101 Z1995 101),Z3052,Z4156⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u37 Z2287 37),Z3635⟩,⟨Z492,(R u91 Z1586 91),(R Z2537 u81 81),Z3955⟩,⟨Z883,(R u36 Z1828 36),(R u120 Z2791 120),Z4087⟩,⟨Z1128,Z2046,(R u121 Z3150 121),Z1128⟩⟩,⟨⟨Z292,Z1500,Z2353,Z3742⟩,⟨(R u12 Z521 12),(R Z1656 u128 128),(R Z2591 u122 122),Z4011⟩,⟨(R Z934 u81 81),(R u101 Z1894 101),(R u120 Z2839 120),Z4117⟩,⟨(R u85 Z1169 85),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3390⟩,⟨(R u1 Z411 1),Z1530,Z2409,Z3896⟩,⟨Z671,Z1737,(R u36 Z2655 36),Z4039⟩,⟨(R Z1041 u92 92),(R u37 Z1959 37),(R u57 Z2925 57),Z4140⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2250,Z3524⟩,⟨Z469,Z1551,Z2468,Z3917⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1791,(R u37 (R u21 Z2719 21) 37),Z4072⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4160⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R u91 Z1393 91) u123 123),Z2333,Z3645⟩,⟨Z504,(R Z1603 u79 79),Z2560,(R Z3981 u20 20)⟩,⟨(R Z906 u20 20),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2795 120),Z4091⟩,⟨(R u21 Z1132 21),(R u120 Z2053 120),Z3178,(R u21 Z1132 21)⟩⟩,⟨⟨Z300,Z1507,Z2385,Z3749⟩,⟨(R (R Z560 u76 76) u79 79),(R u37 (R u1 Z1666 1) 37),Z2606,(R Z4019 u20 20)⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),Z2849,Z4122⟩,⟨Z1190,Z2112,Z3257,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
