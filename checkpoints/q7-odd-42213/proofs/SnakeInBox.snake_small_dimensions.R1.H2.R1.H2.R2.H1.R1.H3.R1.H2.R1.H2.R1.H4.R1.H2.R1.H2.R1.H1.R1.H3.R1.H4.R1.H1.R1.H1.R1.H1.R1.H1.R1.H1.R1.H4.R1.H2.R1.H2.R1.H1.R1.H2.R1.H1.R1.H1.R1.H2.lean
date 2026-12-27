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
private def s2756115 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 1630279) (lf 2072701) (lf 141841429446660)) (node (lf 319523) (lf 6107603027) (lf 3260747) (lf 319523)) (node (lf 1450033) (lf 1008928926708973774) (lf 13087801408) (lf 1450033)) (node (lf 106115557138605) (lf 68726792429645) (lf 16644923512) (lf 106115557138605))) (node (node (lf 13355786375) (lf 876623) (lf 140204578693311) (lf 13355786375)) (node (lf 1368103) (lf 999917878962176198) (lf 3162479) (lf 1368103)) (node (lf 1532083) (lf 1053968771944571074) (lf 15033983072) (lf 1532083)) (node (lf 8523358271) (lf 17114718439) (lf 8523358271) (lf 8523358271))) (node (node (lf 7674638247921714299016) (lf 6241755205) (lf 3227925) (lf 7674638247921714299016)) (node (lf 1925293) (lf 1126021967331868826) (lf 116558702215196) (lf 1925293)) (node (lf 1556646) (lf 495453140528414758) (lf 14227955796) (lf 1556646)) (node (lf 4362584112) (lf 1071986469257216176) (lf 4362584112) (lf 4362584112))) (node (node (lf 102265051635858) (lf 14027448519) (lf 3178801) (lf 102265051635858)) (node (lf 11611185293) (lf 105181121517887267174711324) (lf 16912449571) (lf 11611185293)) (node (lf 35738221977645) (lf 860261) (lf 15772418144) (lf 35738221977645)) (node (lf 1728707) (lf 2039929) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1204359) (lf 127008023044231) (lf 68727664771132) (lf 1204359)) (node (lf 3557138469) (lf 14698602707) (lf 3244369) (lf 3557138469)) (node (lf 3288702993) (lf 53332622934096) (lf 125357211287616) (lf 3288702993)) (node (lf 139101174472877) (lf 16980484325) (lf 17047576702) (lf 139101174472877))) (node (node (lf 9887797121270329483268) (lf 1794253) (lf 140203706269886) (lf 9887797121270329483268)) (node (lf 15503515783) (lf 123709622509781) (lf 3252619) (lf 15503515783)) (node (lf 3557187621) (lf 468429893160960036) (lf 15436636262) (lf 3557187621)) (node (lf 12953575611) (lf 17114718383) (lf 12953575611) (lf 12953575611))) (node (node (lf 237573) (lf 15906480325) (lf 3309861) (lf 237573)) (node (lf 1417261) (lf 68725718605909) (lf 126454307012636) (lf 1417261)) (node (lf 4094124059) (lf 1071984270166999206) (lf 139652204838996) (lf 4094124059)) (node (lf 106115691323553) (lf 1007715) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 87971467575436) (lf 5436465169) (lf 3277107) (lf 87971467575436)) (node (lf 8707709976289488437388) (lf 69825498701903) (lf 13087703092) (lf 8707709976289488437388)) (node (lf 68723839311917) (lf 16712016101) (lf 126459138850916) (lf 68723839311917)) (node (lf 6778691653) (lf 16712007896) (lf 6778691653) (lf 6778691653)))) (node (node (node (lf 1089541) (lf 57179973926980) (lf 16980590780) (lf 1089541)) (node (lf 6778298373) (lf 6241820741) (lf 3277149) (lf 6778298373)) (node (lf 12953460911) (lf 123710025113761) (lf 136352327729216) (lf 12953460911)) (node (lf 139100905971869) (lf 15906480301) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 918828891648401540) (lf 1925327) (lf 3227907) (lf 918828891648401540)) (node (lf 6979633188) (lf 136354476007638) (lf 105562780467216) (lf 6979633188)) (node (lf 103366241173668) (lf 1062977070778040516) (lf 16912449603) (lf 103366241173668)) (node (lf 140200686117039) (lf 9372022478413690945710) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 696325) (lf 1695823) (lf 3227943) (lf 696325)) (node (lf 4094009381) (lf 53332555767837) (lf 138548935098396) (lf 4094009381)) (node (lf 12685107355) (lf 66527500755045) (lf 1753195) (lf 12685107355)) (node (lf 106115624206496) (lf 811059) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 778303) (lf 12396644407632502292496) (lf 3350935) (lf 778303)) (node (lf 7449485359) (lf 8523604047) (lf 125356405981236) (lf 7449485359)) (node (lf 95507501207548606221221916) (lf 909419) (lf 138553766936676) (lf 95507501207548606221221916)) (node (lf 97926681115943859833552900) (lf 8389615675) (lf 97926681115943859833552900) (lf 97926681115943859833552900)))) (node (node (node (lf 11074117765) (lf 647245) (lf 69827176546398) (lf 11074117765)) (node (lf 125905692565637) (lf 118761551708356) (lf 3195245) (lf 125905692565637)) (node (lf 12953460881) (lf 1013431976446263456) (lf 14228676692) (lf 12953460881)) (node (lf 4362592315) (lf 69826438291535) (lf 4362592315) (lf 4362592315))) (node (node (lf 113811198713999) (lf 1679437) (lf 3326211) (lf 113811198713999)) (node (lf 385059) (lf 8255152219) (lf 136349106503696) (lf 385059)) (node (lf 12617949348) (lf 1892455) (lf 14363033684) (lf 12617949348)) (node (lf 1581121) (lf 15906709713) (lf 1581121) (lf 1581121))) (node (node (lf 1269787) (lf 5436465167) (lf 3244331) (lf 1269787)) (node (lf 12685025453) (lf 68725718556749) (lf 14227767331) (lf 12685025453)) (node (lf 35738222026781) (lf 8121032807) (lf 17047404670) (lf 35738222026781)) (node (lf 680003) (lf 2056371) (lf 680003) (lf 680003))) (node (node (lf 123708011454621) (lf 123709085556881) (lf 3227975) (lf 123708011454621)) (node (lf 11879702695) (lf 140202833862871) (lf 136351522422836) (lf 11879702695)) (node (lf 139101174472891) (lf 1958123) (lf 136354877866086) (lf 139101174472891)) (node (lf 125908377182341) (lf 16980599003) (lf 125908377182341) (lf 125908377182341))))) (node (node (node (node (lf 1106053) (lf 1468229558850871362) (lf 68726792364093) (lf 1106053)) (node (lf 417827) (lf 1522266157712302146) (lf 3293515) (lf 417827)) (node (lf 4362477615) (lf 1144037465621479630) (lf 116561118134336) (lf 4362477615)) (node (lf 106115557138589) (lf 68726792429613) (lf 16912449643) (lf 106115557138589))) (node (node (lf 13355835527) (lf 12175328519692063703106) (lf 140204511707358) (lf 13355835527)) (node (lf 6912598055) (lf 122060287959250) (lf 3211631) (lf 6912598055)) (node (lf 1466515) (lf 1876069) (lf 15301640259) (lf 1466515)) (node (lf 8523341883) (lf 16040911055) (lf 8523341883) (lf 8523341883))) (node (node (lf 7674638256168252850316) (lf 7315497029) (lf 3277077) (lf 7674638256168252850316)) (node (lf 1532079) (lf 53332555817045) (lf 14362574876) (lf 1532079)) (node (lf 12752142502) (lf 4058752127208773959718) (lf 15772319828) (lf 12752142502)) (node (lf 4362567728) (lf 130857723101360) (lf 4362567728) (lf 4362567728))) (node (node (lf 119859250946194) (lf 8781650092566125265038) (lf 3211569) (lf 119859250946194)) (node (lf 15906218149) (lf 1826911) (lf 17046683683) (lf 15906218149)) (node (lf 35738221977629) (lf 991337) (lf 136354475212896) (lf 35738221977629)) (node (lf 1859779) (lf 16712007896) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597575) (lf 1035941177349128326) (lf 68726725247036) (lf 1597575)) (node (lf 6778363941) (lf 14430134419) (lf 3162451) (lf 6778363941)) (node (lf 4362477585) (lf 6510329948) (lf 126456722931776) (lf 4362477585)) (node (lf 139101174472861) (lf 15906676909) (lf 138555109113976) (lf 139101174472861))) (node (node (lf 86321394720901) (lf 1925325) (lf 3162371) (lf 86321394720901)) (node (lf 126455515504774) (lf 136903762043093) (lf 3187075) (lf 126455515504774)) (node (lf 4094074917) (lf 486445941139210276) (lf 1925187) (lf 4094074917)) (node (lf 140200686117051) (lf 16040714415) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 434205) (lf 13758931085) (lf 3326245) (lf 434205)) (node (lf 3288703013) (lf 68725718605853) (lf 10469859356) (lf 3288703013)) (node (lf 4228341811) (lf 1044962122311188646) (lf 15034138720) (lf 4228341811)) (node (lf 106115624304816) (lf 1007699) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 103364831715482) (lf 53331750412305) (lf 3178813) (lf 103364831715482)) (node (lf 1433647) (lf 6510338127) (lf 116560312827956) (lf 1433647)) (node (lf 68723839311901) (lf 136355080093924) (lf 15301697636) (lf 68723839311901)) (node (lf 5704818693) (lf 2056315) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 106501) (lf 6979895364) (lf 139105000063164) (lf 106501)) (node (lf 88255274414894044026257412) (lf 50583239802948) (lf 3293533) (lf 88255274414894044026257412)) (node (lf 11879702673) (lf 123709958062288) (lf 138551351017536) (lf 11879702673)) (node (lf 139100905906333) (lf 139104127590605) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 918828892453707908) (lf 1794243) (lf 3252619) (lf 918828892453707908)) (node (lf 6979715110) (lf 1794139) (lf 116557896908816) (lf 6979715110)) (node (lf 12617949362) (lf 1062977070778040484) (lf 16913031292) (lf 12617949362)) (node (lf 17114325179) (lf 16040960233) (lf 17114325179) (lf 17114325179))) (node (node (lf 696373) (lf 5436465223) (lf 3326247) (lf 696373)) (node (lf 7315234853) (lf 68725987057741) (lf 139648446742556) (lf 7315234853)) (node (lf 12819325083) (lf 7047274597) (lf 1925334) (lf 12819325083)) (node (lf 106115489988768) (lf 67076786634802) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 51681207468046) (lf 15101206735) (lf 3178821) (lf 51681207468046)) (node (lf 4228243495) (lf 123710025195735) (lf 126455917625396) (lf 4228243495)) (node (lf 95509714816837451367415836) (lf 876643) (lf 139653278580836) (lf 95509714816837451367415836)) (node (lf 125908377247941) (lf 8523833435) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 13221601413) (lf 630851) (lf 69827176546366) (lf 13221601413)) (node (lf 98967590576260) (lf 14295908548) (lf 3244397) (lf 98967590576260)) (node (lf 3959857203) (lf 123709555343520) (lf 1753155) (lf 3959857203)) (node (lf 69823350956091) (lf 69826438291503) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 113261375774854) (lf 5436448837) (lf 3350935) (lf 113261375774854)) (node (lf 10994736881380318609442) (lf 6376087635) (lf 138548129792016) (lf 10994736881380318609442)) (node (lf 12752142502) (lf 61029808365639) (lf 123159530176596) (lf 12752142502)) (node (lf 35738356260913) (lf 15638077617) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 1270064576834273307) (lf 6375989319) (lf 3260715) (lf 1270064576834273307)) (node (lf 11879686285) (lf 68725718556701) (lf 1753123) (lf 11879686285)) (node (lf 68723839311931) (lf 860263) (lf 125359358771296) (lf 68723839311931)) (node (lf 811075) (lf 1859795) (lf 811075) (lf 811075))) (node (node (lf 123708011454609) (lf 14027432081) (lf 3162443) (lf 123708011454609)) (node (lf 12819243183) (lf 140202833862863) (lf 138550545711156) (lf 12819243183)) (node (lf 103916399665309) (lf 1925347) (lf 138553901154406) (lf 103916399665309)) (node (lf 954875284410613892) (lf 16980598971) (lf 954875284410613892) (lf 954875284410613892))))) (node (node (node (node (lf 1204357) (lf 127008023109831) (lf 68727664902236) (lf 1204357)) (node (lf 811043) (lf 14430150867) (lf 3342667) (lf 811043)) (node (lf 3288719377) (lf 1843297) (lf 14362869824) (lf 3288719377)) (node (lf 139101174472885) (lf 13429720636300764741676) (lf 16913358972) (lf 139101174472885))) (node (node (lf 13356032135) (lf 1695949) (lf 140204511707326) (lf 13356032135)) (node (lf 1324114368627269666) (lf 118761685926086) (lf 3285391) (lf 1324114368627269666)) (node (lf 1482805) (lf 486445941139456068) (lf 15302418532) (lf 1482805)) (node (lf 8523341871) (lf 16040911023) (lf 8523341871) (lf 8523341871))) (node (node (lf 7674638256168252833928) (lf 7315628109) (lf 3293461) (lf 7674638256168252833928)) (node (lf 1925295) (lf 68725987057755) (lf 123155772080156) (lf 1925295)) (node (lf 1531963) (lf 128108608413863) (lf 136353669906516) (lf 1531963)) (node (lf 106115691421873) (lf 130857454665904) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 1286173) (lf 1712209) (lf 3244337) (lf 1286173)) (node (lf 15906349229) (lf 69825498701915) (lf 105565196386356) (lf 15906349229)) (node (lf 68723839311925) (lf 15638257893) (lf 138553498501216) (lf 68723839311925)) (node (lf 1613893) (lf 2040040) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597587) (lf 1035945575395639430) (lf 16980590828) (lf 1597587)) (node (lf 3557072901) (lf 1744981) (lf 3277139) (lf 3557072901)) (node (lf 11215908654132681342992) (lf 6510329936) (lf 12885778496) (lf 11215908654132681342992)) (node (lf 103915996946589) (lf 16980484301) (lf 139654620758136) (lf 103915996946589))) (node (node (lf 112710479126669) (lf 1695939) (lf 3187075) (lf 112710479126669)) (node (lf 3288653861) (lf 136904298930391) (lf 3219847) (lf 3288653861)) (node (lf 32988906012708) (lf 128108474179749) (lf 16643981379) (lf 32988906012708)) (node (lf 12953575599) (lf 140203773452495) (lf 12953575599) (lf 12953575599))) (node (node (lf 696349) (lf 15906480269) (lf 3162407) (lf 696349)) (node (lf 4094042157) (lf 53332555767885) (lf 15771861020) (lf 4094042157)) (node (lf 4501284810151336230938) (lf 1071983720075411622) (lf 15302574180) (lf 4501284810151336230938)) (node (lf 106115624304800) (lf 1007667) (lf 106115624304800) (lf 106115624304800))) (node (node (lf 103364630364300) (lf 6510223437) (lf 3277117) (lf 103364630364300)) (node (lf 3288719399) (lf 8523620447) (lf 14362771508) (lf 3288719399)) (node (lf 68723570810925) (lf 1925227) (lf 15772450916) (lf 68723570810925)) (node (lf 6778560517) (lf 8523849851) (lf 6778560517) (lf 6778560517)))) (node (node (node (lf 303109) (lf 6979977286) (lf 16980476092) (lf 303109)) (node (lf 99517413499013) (lf 118761551708356) (lf 3318163) (lf 99517413499013)) (node (lf 12953460909) (lf 123709958062240) (lf 139650862661696) (lf 12953460909)) (node (lf 9298010295745849426076) (lf 130307497500845) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 5301739535) (lf 1925339) (lf 3260675) (lf 5301739535)) (node (lf 6979715108) (lf 6376104027) (lf 14362476560) (lf 6979715108)) (node (lf 12148162724) (lf 1044961022799544484) (lf 17046683715) (lf 12148162724)) (node (lf 17114325167) (lf 16040960177) (lf 17114325167) (lf 17114325167))) (node (node (lf 5704687645) (lf 6376005711) (lf 3162411) (lf 5704687645)) (node (lf 7315365933) (lf 53332555702301) (lf 12885426211) (lf 7315365933)) (node (lf 1548349) (lf 7047274597) (lf 16644751480) (lf 1548349)) (node (lf 565315) (lf 2056419) (lf 565315) (lf 565315))) (node (node (lf 106113677893777) (lf 123709085573265) (lf 3342661) (lf 106113677893777)) (node (lf 7449468967) (lf 140202833862875) (lf 12080472116) (lf 7449468967)) (node (lf 106115557187765) (lf 1007723) (lf 15435915366) (lf 106115557187765)) (node (lf 117111747289221) (lf 8523833403) (lf 117111747289221) (lf 117111747289221)))) (node (node (node (lf 13221798021) (lf 745549) (lf 69827176415294) (lf 13221798021)) (node (lf 125355869642884) (lf 14497259716) (lf 3309933) (lf 125355869642884)) (node (lf 1378133375302656034) (lf 6913040483) (lf 1753283) (lf 1378133375302656034)) (node (lf 4362592303) (lf 13503516619794991923246) (lf 4362592303) (lf 4362592303))) (node (node (lf 43981606076428) (lf 6241787981) (lf 3244301) (lf 43981606076428)) (node (lf 1433773) (lf 6376087579) (lf 98966515908636) (lf 1433773)) (node (lf 1556658) (lf 61029808136231) (lf 125358553464916) (lf 1556658)) (node (lf 35738289143856) (lf 130857723298000) (lf 35738289143856) (lf 35738289143856))) (node (node (lf 120409073885339) (lf 7449731143) (lf 3309867) (lf 120409073885339)) (node (lf 15906250925) (lf 68725718491165) (lf 15301640227) (lf 15906250925)) (node (lf 68723570860085) (lf 8121032805) (lf 126458870415456) (lf 68723570860085)) (node (lf 1614019) (lf 1728691) (lf 1614019) (lf 1614019))) (node (node (lf 123156108116112) (lf 15101206673) (lf 3195211) (lf 123156108116112)) (node (lf 12819226791) (lf 140202699612375) (lf 139650057355316) (lf 12819226791)) (node (lf 139100906021045) (lf 2056427) (lf 139653412798566) (lf 139100906021045)) (node (lf 1026932878448541828) (lf 17114816731) (lf 1026932878448541828) (lf 1026932878448541828))))) (node (node (node (node (lf 1597573) (lf 127007486173319) (lf 68727664902204) (lf 1597573)) (node (lf 1351717) (lf 14698586323) (lf 3178833) (lf 1351717)) (node (lf 4362477613) (lf 53332690051153) (lf 123158187999296) (lf 4362477613)) (node (lf 106115557073053) (lf 13429788191944845393964) (lf 17046683755) (lf 106115557073053))) (node (node (lf 9195012228) (lf 1679555) (lf 140204511576254) (lf 9195012228)) (node (lf 15503581351) (lf 122060220809414) (lf 3342703) (lf 15503581351)) (node (lf 4094074931) (lf 486445941139456036) (lf 15435874371) (lf 4094074931)) (node (lf 11732696719620923932718) (lf 17114718415) (lf 11732696719620923932718) (lf 11732696719620923932718))) (node (node (lf 12013756563) (lf 15906513101) (lf 3293467) (lf 12013756563)) (node (lf 128655344124076) (lf 53332555816989) (lf 125354795368476) (lf 128655344124076)) (node (lf 4228358203) (lf 1071984270166999238) (lf 138552693194836) (lf 4228358203)) (node (lf 106115691421857) (lf 129757943038128) (lf 106115691421857) (lf 106115691421857))) (node (node (lf 414364153013288972) (lf 6510223439) (lf 3227955) (lf 414364153013288972)) (node (lf 15906218125) (lf 6510338139) (lf 12080144436) (lf 15906218125)) (node (lf 35738221912093) (lf 16712016103) (lf 139653010145376) (lf 35738221912093)) (node (lf 5704884293) (lf 2040024) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 106662426886276) (lf 5436399685) (lf 139105000063164) (lf 106662426886276)) (node (lf 6778429477) (lf 6241820755) (lf 3178845) (lf 6778429477)) (node (lf 106114751783057) (lf 6510313552) (lf 15772155968) (lf 106114751783057)) (node (lf 139100905971885) (lf 16980484269) (lf 139654889193596) (lf 139100905971885))) (node (node (lf 112711552966797) (lf 1794255) (lf 3195139) (lf 112711552966797)) (node (lf 57177826181156) (lf 136904298930389) (lf 98965710602256) (lf 57177826181156)) (node (lf 103915996995749) (lf 130307497435301) (lf 16644595832) (lf 103915996995749)) (node (lf 17114341567) (lf 140203773452463) (lf 17114341567) (lf 17114341567))) (node (node (lf 434181) (lf 1062963875027648652) (lf 3211559) (lf 434181)) (node (lf 7315267629) (lf 68725987057749) (lf 136349911810076) (lf 7315267629)) (node (lf 12819341499) (lf 1908841) (lf 15436791910) (lf 12819341499)) (node (lf 869299194305052832) (lf 811091) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 103364831715468) (lf 6510223377) (lf 3277119) (lf 103364831715468)) (node (lf 4228259887) (lf 8523604059) (lf 123157382692916) (lf 4228259887)) (node (lf 68723570745373) (lf 893035) (lf 136354743648356) (lf 68723570745373)) (node (lf 55531042086981) (lf 8389615707) (lf 55531042086981) (lf 55531042086981)))) (node (node (node (lf 565253) (lf 6979977284) (lf 2089087) (lf 565253)) (node (lf 125906229502117) (lf 14497259730) (lf 3178861) (lf 125906229502117)) (node (lf 11879686289) (lf 123709957996704) (lf 14227767363) (lf 11879686289)) (node (lf 1564735) (lf 1957999) (lf 1564735) (lf 1564735))) (node (node (lf 113809185431687) (lf 1053962173398220994) (lf 3293443) (lf 113809185431687)) (node (lf 483373) (lf 6241869907) (lf 15771762704) (lf 483373)) (node (lf 103366241173668) (lf 1062975421309026468) (lf 17047249022) (lf 103366241173668)) (node (lf 1144019871287689390) (lf 16040927409) (lf 1144019871287689390) (lf 1144019871287689390))) (node (node (lf 1243039680132513796) (lf 7449747535) (lf 3195179) (lf 1243039680132513796)) (node (lf 11879686309) (lf 68725987057693) (lf 548899) (lf 11879686309)) (node (lf 35738222026805) (lf 8121032807) (lf 16913186940) (lf 35738222026805)) (node (lf 581699) (lf 2056403) (lf 581699) (lf 581699))) (node (node (lf 123705863938193) (lf 15101206733) (lf 3211591) (lf 123705863938193)) (node (lf 7449600047) (lf 123710025162959) (lf 15772057652) (lf 7449600047)) (node (lf 106115557187741) (lf 1941739) (lf 15772467302) (lf 106115557187741)) (node (lf 125907840311429) (lf 17114833147) (lf 125907840311429) (lf 125907840311429)))) (node (node (node (lf 9597689991) (lf 745551) (lf 69826371108926) (lf 9597689991)) (node (lf 125356406513796) (lf 122610110882003) (lf 3342701) (lf 125356406513796)) (node (lf 1482931) (lf 15504023779) (lf 15033172035) (lf 1482931)) (node (lf 69823350956079) (lf 13503584176538449985582) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 7674566190327676371080) (lf 7315529805) (lf 3178773) (lf 7674566190327676371080)) (node (lf 1532077) (lf 14967070875) (lf 105563585773596) (lf 1532077)) (node (lf 1458342) (lf 495453140528414790) (lf 126458065109076) (lf 1458342)) (node (lf 4362584124) (lf 130857723297968) (lf 4362584124) (lf 4362584124))) (node (node (lf 120409073868947) (lf 7449862223) (lf 3326251) (lf 120409073868947)) (node (lf 12684992677) (lf 105180088500219139439820828) (lf 16643981347) (lf 12684992677)) (node (lf 68723570860061) (lf 8121032805) (lf 15033262176) (lf 68723570860061)) (node (lf 1630403) (lf 137454121795762) (lf 1630403) (lf 1630403))) (node (node (lf 303139) (lf 1008921229322190992) (lf 3244363) (lf 303139)) (node (lf 16040452263) (lf 140202699579599) (lf 12885450816) (lf 16040452263)) (node (lf 139100906021021) (lf 1941613) (lf 16643981419) (lf 139100906021021)) (node (lf 1026937276495052932) (lf 17114816699) (lf 1026937276495052932) (lf 1026937276495052932))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10722c8c11f0279 0xf2c149459387da 0x6c40634595880a 0x92c01841ab8356) (w 0xcc01b80408063 0xf5c2114033846e 0x92e1438296806f 0x1a4037815100c5)) (q (w 0x16661eb82968b2f 0x10222cdc3f70819 0xe24278459d87da 0xc7419f459f89f6) (w 0x168e1fb84108b43 0x11f22d2c3890b35 0x6142d145a7895a 0x16ae1fb840e8b53))) (q (q (w 0x120a2d6c3890829 0x2ec111845d092a 0x16c60c284108b5f 0x117e05d843b08bd) (w 0xca22d9c285052d 0xe3c06345b587a2 0x31a2dbc1b3036a 0x65c0e045b987f6)) (q (w 0x16f608f81328b77 0x1052297c52f001d 0x64409945bf871a 0x6ce0d980c68b83) (w 0x10722e1c37f0829 0xf7409f45c587e6 0xb061fc82c08b8f 0x170222ec45d0175)))) (q (q (q (w 0x169c25145c1823e 0x702251c39d0446 0xfdc21145a78342 0x172e25484308b93) (w 0x31a2e6c00108b2 0x164a0bec17d031e 0x172c23f45cf8342 0xc9a2e5c2230002)) (q (w 0x47c09a45d18792 0xd161a283e48ba7 0xfa2eac1e90525 0x64c063403f805a) (w 0x23c194417f82fe 0x1766176830c8baf 0xc9221cc43b0871 0xf7a21dc293079e))) (q (q (w 0x23c05745db8242 0x177e13283c48bbb 0x17861f681650811 0xc322f1c1a90399) (w 0x179e17685e584de 0x8da2f4c1e90a11 0xf141df82610722 0x3741de426183be)) (q (w 0xaac1f145eb878a 0x17be1ff80c68bdb 0x17c604783610161 0x22f9c04d0979) (w 0xef2218c4330862 0x9941de443384fe 0x17de1b082128beb 0x84a2fcc2ed0615))))) (q (q (q (q (w 0x7a427845fb83d2 0x17fe22f84a68bfb 0xf02300c2430809 0x47c098460384ca) (w 0x181e0cb841a8c0b 0x18122e6c5cd0175 0x79419a4609812e 0x116405d460b810e)) (q (w 0x18361e4832488b3 0x31a23fc47f0445 0x5ec063417582ea 0x143c25f817b831a) (w 0xa4c1e584088c1f 0x18461c483328797 0x17ca309c0df0265 0x10ac000461580a6))) (q (q (w 0xb44185442b885a 0x185e0d78424885b 0x17ba30cc1970b21 0xb8c18545ef86fa) (w 0x18761fb84248c37 0x3dc1ce819b0bfd 0xa8a2ffc419083a 0x6040ba461f850a)) (q (w 0x18860f2829c82eb 0xefa311c1a10839 0xf92123c3c5048e 0xab41f3462586d2) (w 0x18a608881d08c4f 0xf92315c2af07cd 0xbe4213462d86ce 0x16140ba462f835e)))) (q (q (q (w 0x61c0634631830a 0x79419b463382ee 0x18de08a80c68c6b 0x16ba31cc025027d) (w 0xd0231dc3990736 0x6b4319463d8142 0x178a31fc1d103a6 0x45408880c70c66)) (q (w 0x4440ba45e38c7e 0x9cc17b83188c83 0x191613b831a8c87 0x18da323c2f30629) (w 0x7340e981a9035a 0x1926053813a8c6f 0x187a325c1af0275 0xe24207461f8552))) (q (q (w 0xd341ea84248c9b 0x19461d084228c9f 0xd2a21cc4390001 0x5d21a5c31f06ca) (w 0x194e0e981d1035a 0x6ca0dbc14f036d 0x3fc09d41b3836a 0x4ee1fb81b5084a)) (q (w 0x47c2c880fd027d 0x195e18e83408cab 0x6de2c88655036d 0xa8a309c6130269) (w 0x6cc2c8465985f2 0x47c0db81328cb7 0x19760d78590836f 0x4ee08f813b02f9)))))) (q (q (q (q (q (w 0x18a232fc5ef0849 0x6240bc80c7035a 0x6240bc80c68c53 0x2f4061819482f3) (w 0x65618f83468187 0x17ba330c3ed0835 0x198e21484270752 0x190632986410c6d)) (q (w 0x27219bc3d5066d 0xc200cc01901c2 0xde41d840318036 0x82e0ef820a81c3) (w 0x7ea190c1e30641 0x7740fe41fb83ba 0x7fe0ee81fe83fb 0xe1a106c1df0419))) (q (q (w 0xdbc1c2438786de 0x29604080a4870b 0xa0a041c0830239 0x7540f8411d83b2) (w 0x80e0eb820283e3 0xe72141c371073d 0x1fc049439d86e2 0x30606082608127)) (q (w 0x18ea130c2d70615 0x2c019439f86e2 0xec621b80008067 0x2217c42f0001) (w 0x115405d4001886a 0x10de22b80ba886b 0x20a05dc45b0175 0x11a4041445588ce)))) (q (q (q (w 0x115e23d82228107 0x88a22dc47d0445 0x120c11144678902 0x88e242822288d3) (w 0x47223dc48d0239 0x12ac226411d8916 0x11f625584a0889b 0x115a21ac4ab0869)) (q (w 0x12ac08e44578956 0x12062568498823b 0x10da217c4ad085d 0x12b422d4437895a) (w 0x1106254844088b7 0x11e2228c4a908a1 0x12a422a44798952 0x6252800088ab))) (q (q (w 0x119a05dc4a50175 0x12542224467894a 0x111e24a8446888b 0xec2241c4950925) (w 0x125423443b1892a 0x112e238844a88d3 0x3a229c47108a5 0x784007422d845a)) (q (w 0x7760ee800e83c3 0x3a0efc1df001d 0x89c00741e383c6 0x8ce119800e844f) (w 0x3a238c525001d 0x140400744858a32 0x1236299800e8917 0x3a249c537001d))))) (q (q (q (q (w 0x14a400744958a3a 0x1286290800e8933 0x8da007c4e9001d 0x1c11b400d801a) (w 0x2e0058236800f 0x4b2001c0030065 0x14ba019c08f0b6a 0x1604003800b001a)) (q (w 0x12960728410846f 0x6fa254c1b30279 0x58c0e144ab8342 0x13a60b184aa895b) (w 0xdbc06782430b5d 0x15ca280c3270652 0x9cc189451983d2 0x14860f2829a8a3b))) (q (q (w 0x1ba292c1550385 0x172a294c1390032 0x21c194452f8502 0xf3e14983cf0272) (w 0x105420880dd0b71 0x14ce15583e681bb 0x109a29bc0a30b99 0xb942e245b587ee)) (q (w 0x1716173830a8b73 0x18ee040807f015d 0xc2a329c2c30525 0x199e161866585ca) (w 0x8da334c2c30b89 0x21c09b466b85fa 0xfec208466d823e 0x5cc05d846c8cdf)))) (q (q (q (w 0x11b6000844282e7 0x7f2332c2c70cc9 0x92409b8671803a 0x104420a829b07b2) (w 0x342454673850a 0x85a33ac0070016 0x68c20e467783d2 0x21419384dc8cf3)) (q (w 0xb3c187467b80fe 0xdd420385828cfb 0x11ac0b8467f86de 0x11ae1ba840482e3) (w 0x57c340c3f10811 0x3bc078841a8d07 0x7640ea82928d0b 0x3bc078841e8d0f))) (q (q (w 0x1a2e32e858e8d13 0x4341c3848108c5 0xe1a240c0cf047e 0x8fc346c457092e) (w 0x1752347c36f019e 0x954343868f0502 0x10ea2eac30f0616 0x17562ea868f83d2)) (q (w 0x33c346c36f0d19 0x43421a84608d23 0x121e22b84868d27 0x16f21c3c0cf070d) (w 0x7542fb4695830a 0x29c0be469783ae 0x1a6e1b983268d33 0x47c1ef83a10641))))))) (q (q (q (q (q (q (w 0x1a7614283f70b92 0x1a5c06782e70d19 0x143c34e85148d3f 0x7b42e5469d8a06) (w 0x21c193832b06e6 0x1c40df81550c0a 0x52c22a84588d43 0x162434c857c8297)) (q (w 0xde407f817c8d33 0x1a7417386a081ff 0x9b434b869f0cf6 0x1a54176825505c6) (w 0x1a76187830b0baa 0x6bc0e581810cc5 0x7b417385ca8d3f 0x9b415382010bee))) (q (q (w 0x14c4270858304aa 0x1a742a382e3050a 0x17562ea830f0616 0x11aa34ec0910161) (w 0x1fc058446b86de 0x33420540818102 0x10ea352c3830d47 0x1a02353c38103de)) (q (w 0xb9c22d468182b6 0xfc420283810d2e 0x11ac086869308c6 0x118e18782550d4a) (w 0x11fc05880910861 0xdfc1d083c28d53 0x14d41a183250a4e 0x1aae0eb81d503b6)))) (q (q (q (w 0x95423582e70d51 0x1aa618782650d56 0xe0411d860d0809 0x3c407686a88c1b) (w 0xc3c306810108c6 0xb9c2d744638102 0x183412a846b0d2e 0x40c0408681061e)) (q (w 0x15a231c6a508c6 0x9bc231446d88da 0xc2c2ea830f05da 0x3c4076865688c7) (w 0x183618e83268bab 0xcfa352c6310271 0x10e2354c25b04be 0x60c26846ab8122))) (q (q (w 0x8fc1c346ad830a 0x2e4240867a8d5f 0x1ac61d083c48173 0x2c2359c31d0649) (w 0x1aac05846b5814a 0x5f409b46b7893e 0x47c35285130a1e 0x1ae6133847e8d4b)) (q (w 0x143435dc1850c09 0x1aec34546bd8b06 0x1aee08f813e8d17 0xc9c05b82450d19) (w 0x91419540b78a02 0xadc08e45018482 0xc741ce411d851e 0x10640a5825707a6))))) (q (q (q (q (w 0xfd423e811d083a 0x1af4086869308c2 0x1a2409280870196 0x129c22986b4823b) (w 0xf2420c8257073a 0x2e408e860d064e 0x2e618686890902 0x2da08ec6550d49)) (q (w 0x65c2dc841d0792 0x21c05880a10286 0x2e41358081023a 0x47c1768689061a) (w 0xf6420840b788c6 0x6142e140b9826e 0x76c29884ff064a 0x1a4205bc0b703aa))) (q (q (w 0x117c24f411d848a 0x10620a5c36f070e 0x15a147c37506e2 0x16ba229c2c3058e) (w 0x2ec221845304ce 0x18140aa81bf0336 0x494043807f0122 0xc3411e81070206)) (q (w 0x66c2dc4461851e 0x17fa23ec14b023a 0x11f4193860d0792 0x52c193447d851e) (w 0x107c20c819b0792 0x20411e847d04ae 0x118c176830d08c2 0x118605b81070206)))) (q (q (q (w 0x11f60cd83f50839 0x86c192814b05da 0x118426b81d503b6 0x2de05b8103020e) (w 0x86e16682d508d9 0x1042230c6ad0271 0x1454240c3f70276 0x135e34585130a1e)) (q (w 0x135a2e1c3a10851 0x28405844d7810e 0x2dc26b86bb0cab 0xad408e86a089af) (w 0x47626b846305d6 0x1872348c2850535 0x65c0a1869901fe 0x47c05c8155037e))) (q (q (w 0x160c192820f0686 0xa0c229822306e6 0x1adc2538443070e 0x40c09286ab0002) (w 0x2b604880ad010e 0x6640df814900e5 0x96405cc43108b2 0x47418680ad0442)) (q (w 0x41c08180b708c6 0x24410d84d70122 0x292056c463024a 0x127c22783870c1a) (w 0x14040588439085e 0x113405240ff8206 0xca41c3831d092e 0x3fc00b80b10656)))))) (q (q (q (q (q (w 0x40c23180ad0a02 0xdfc20640ad89ae 0x138c33d80ff87ee 0x3fc192411d89c2) (w 0x7540ed85310a6a 0x2b605b811d015a 0x101a05bc36f0d35 0x6fa07fc383019a)) (q (w 0xa14290411d8336 0x21426c83290293 0x244236420f80fe 0xb5c34b820f024a) (w 0x964186421b859e 0x88c17580b90443 0xb1416980b98872 0x2dc167820f0d2e))) (q (q (w 0x113c0cc843684b3 0xc7420180a5037e 0x5c05883290656 0xb3c1078259016e) (w 0x56c0cc81be84b3 0x40c08382588507 0x96623180ad0436 0xd0e107812508d9)) (q (w 0x294086845108c9 0xcac076831d019e 0xd0c00b80b10652 0x9ac01a803c821b) (w 0xc74052844f08b6 0x11b400980170652 0x49408681050162 0x85a009c0b7041e)))) (q (q (q (w 0x174407f403584de 0x964009403d8706 0xb1416b86970436 0x118c05682cf05a6) (w 0x9241b583c68027 0x4410181fd0672 0x99c23f846d08f2 0x79410b821304ca)) (q (w 0xb1416b853d0d22 0x40409282cf05a6 0x4c29184dd0ad6 0x2b60c886728023) (w 0x13742b580490171 0x131c16382d50a46 0x2b60818107015a 0x2b605686950a11))) (q (q (w 0x15c416885c1098d 0x442b880ad0a7a 0x5c0f840118026 0xa9c100826d0426) (w 0x10e2056c53d050a 0x80423a8213002e 0x148c26e82a7015a 0x2c2056c53d050a)) (q (w 0x16dc20740b9802a 0x6fc1fb81550b6a 0x15b417680710ae6 0x1734340857105c6) (w 0x14429184dd0ad6 0xb8c05681070206 0x15ca056c30b061e 0x2c23840ff85da))))) (q (q (q (q (w 0x3fa086c007001a 0x3fe17185090d3e 0x1a8a107c3850809 0x3fc185421b819e) (w 0x4c00880ad0202 0x4e133830c8023 0x2d2056c0910169 0x51c31d85cd0116)) (q (w 0x3fe05681c30382 0x70212cc66d016d 0x1a5c07f426b833a 0x70c0aa825904d6) (w 0x18ec23640ff8022 0xb5c056869704b3 0x284059432b824a 0x2d21a1c11f0286))) (q (q (w 0x10de3028403810e 0x110e28984bf0322 0x113622186ad0b79 0x1a4413381e5042d) (w 0x135427f80ad0b96 0x16f2229c5030a1a 0x114c1a181ad0c62 0x113416382d50656)) (q (w 0xcae07f80110656 0xb4416780110885 0xd0c20184608687 0xb4416780ff0022) (w 0x1403140ff8656 0x1c4185432b80da 0xa403343438382 0x10e4111843d057a)))) (q (q (q (w 0x9b4133826f0862 0x2d4187830b0116 0x143c33a4029815a 0xaf6173847e80cf) (w 0x10ea201c2ed0a91 0x14ba21ec23b047e 0x10ec343829306de 0x14410b843d04ce)) (q (w 0x10ee0f480b500fe 0xa2221c4510149 0x9640aa83430a1a 0x3fc0928697086e) (w 0xa600880ad0c76 0x9661b783730649 0x88a1a1c3f50835 0x1a2a226c46b05ce))) (q (q (w 0x21c21c844d05da 0xa434b826d016a 0x2b4187830b04aa 0xa607f80110c76) (w 0x16aa226c3a70b91 0x10ea229c18f071e 0xa601480ff0022 0x16f207fc0a10285)) (q (w 0x142400881c302aa 0x8fc2ca40118052 0x19a42e5443b8476 0x60c2de445b80a2) (w 0x17e2231c4c708c3 0xe12231c46305ae 0x15ca232c469093a 0xe72231c65d08c6)))))))) (q (q (q (q (q (q (q (w 0x1a542b84471894e 0x46014801108c6 0xc2a014c37f078d 0xd8c0084463859e) (w 0x28434e842e8023 0xe84101834d08ee 0x102226ac2010672 0x70c1c382c707de)) (q (w 0x10e40aa849f0446 0x21c048860508da 0x153c18e83250652 0x85c129826d09aa) (w 0xa5c0f283db0426 0x136c092828d053a 0xd7c28285510a36 0x99c136845a864b))) (q (q (w 0x88a1edc35f0cee 0x116e23684390cca 0xf2418e82ed0bfd 0x2440568329020e) (w 0x85c129826d08b6 0xc940f285590426 0xac41ed8539053a 0x146c26d8125060a)) (q (w 0x15341af85050aa2 0x56c08e40ad8022 0x40c083845c823b 0xe940538348853b) (w 0xb5c23084c2864b 0x116e2d4855707b7 0x6bc34f81150cc5 0x116c18582e309ab)))) (q (q (q (w 0x1c005849488b7 0x17e226bc553001a 0xf6e22d855907b6 0x72a22dc011015a) (w 0xfec0638111035a 0x154c20a8411071e 0x116c270c557030a 0x85a008c011015a)) (q (w 0xec02040ad860e 0x12e40318009004e 0x2fc06b82250452 0x7f4132826f017a) (w 0x7410b806d013a 0x1a440f286050032 0x15142aa82d7099e 0x16ba00cc011059e))) (q (q (w 0x3ac26f81070506 0x2b4009852d0afe 0x79416282d30a22 0xb3c2a285550d22) (w 0x640aa817b0386 0x14442c082d7099e 0x1a042d740198022 0x15fc26f826d05ce)) (q (w 0x4408381030a5a 0x16ba01dc30f04aa 0x70c0ad816904d6 0xb9c296857f09be) (w 0xc3c136830f04aa 0x6418580110076 0x163200cc0110a22 0xd842b7403b85da))))) (q (q (q (q (w 0x109a00cc0110032 0x1061fb84530366 0xa9a036c525086d 0x10401d409d850a) (w 0x642c5858105c6 0x1604240403b8022 0x5640df40ad8b16 0x123c0cd82e1017f)) (q (w 0x84a06bc4570b5e 0xa9c100869103ca 0xa142b7836102f7 0x4dc11286708453) (w 0x133c0c886910606 0x99c06b82b3058e 0xa34114830d047a 0x14b42bf84df060a))) (q (q (w 0x40c083811f0b16 0x2b628880ad0b1a 0xc3413380510b95 0x2b42a282cd0586) (w 0x1b4296857f09be 0x1b6288856f06c2 0xc2a056c2810525 0x642aa803b00da)) (q (w 0x68420f40198022 0x1b61fd84128077 0x163206bc1ab0cc5 0x8a600880190cba) (w 0x45408881ab0cbd 0xa4e102834c84d7 0x133a114c2ed0451 0x1952181c2d708c2)))) (q (q (q (w 0xc0c1854307810e 0x8a600880190452 0x4411486950b15 0x5540df40118032) (w 0x16440cb81330033 0xe3c2074229823e 0x116e02884308607 0x184c0d985f90a29)) (q (w 0x138e08f850f059e 0x12fc27185c10a25 0x14cc2818591009a 0xf7a271c0110452) (w 0xa7c19085910842 0x47c1f283e706ce 0xdec14f83de8643 0x47c19083e706fa))) (q (q (w 0xb5c0b58408853f 0xba417284688643 0xa0614086528843 0x16f2280c2ab052d) (w 0x150c3208591038e 0x133406345238a66 0x6a42de81830302 0x13360268591035a)) (q (w 0x149608a8111018d 0x4427184cd0a45 0x13361ec81348023 0x74a271c201054d) (w 0xfb420c45238232 0x16a61d484248a5f 0x12a22dbc38d0b35 0x442a9811f0c26)))))) (q (q (q (q (q (w 0x441ed85cd836e 0x462e6801109c2 0x99c108825b0619 0xf6e0b481c28423) (w 0x7f2270c5d50381 0xbac18641fd8492 0x1aa418645cd84ce 0xe040f785948ba3)) (q (w 0x95c129833e8b2b 0x67427045d18ba2 0xd1c1a2834889c3 0x17560b28406868b) (w 0x18da31dc3890819 0xe8413546298c52 0x72c1da85aa8c6f 0xed630e83a902f2))) (q (q (w 0xd1a329c38f0829 0x25c19946558402 0xc7c199465f8716 0xa9614282a48cdb) (w 0x168a338c0a10281 0x7a419446738316 0x19ee15485b28ceb 0x70a345c18d0c11)) (q (w 0xf7a10dc1690436 0xfb41e94693863e 0x1a6616786868d2f 0xc5a34dc3a90851) (w 0xbec214469d84fa 0xd8c109469f874e 0x1a8e0ea81d70d43 0xd32352c18b0829)))) (q (q (q (w 0x62c208434d875a 0x1aae1d384288d53 0xf8a356c10b0381 0xbcc16046b5855a) (w 0x7540eb82128583 0x76c0ec869683af 0xa541eb840c83b3 0x1a5e14482a283b7)) (q (w 0x16b235bc02d0089 0xfdc31746bb8322 0xf761ee813c8d7b 0x6fa226c2fb0899) (w 0x3424246bf82ca 0x1b062a1800b000e 0x1b0e12282b50445 0x26a1f1c2af07c5))) (q (q (w 0xcc406f86c5803a 0x16b420683d50666 0x5fc03646c78712 0xb3c1e5406d818e) (w 0xb0614482c08797 0x31a364c1b30c39 0x104420680e5029e 0x1b361a780808d97)) (q (w 0x19d2367c16b037d 0x12aa03fc08500fe 0xdfc193408582aa 0x1b4e1c685aa8da3) (w 0xc3a36ac3a10c39 0x1d40e746d784de 0x1b6e0aa81ca8db3 0x5e236ec3d70535))))) (q (q (q (q (w 0x8f417046df8752 0x13741b0807e8dc3 0x17b203fc3e506d2 0x136c03f84d90d9a) (w 0x7ee00e81fa80ff 0x136619986c50661 0x16fa14bc2a9052d 0xd8c04044db8316)) (q (w 0xd0203fc07f09be 0xd4432b408186ae 0x137e1b786c289bb 0x165232bc3510c19) (w 0xd8433b459585b2 0xf6065803c8d87 0x10f2353c2d90d4d 0xda4363443d847a))) (q (q (w 0x10ee16c843a8d8b 0xd442ebc31d0bad 0x1b3612484148d8f 0xf7a086c56d0219) (w 0x63c20a46e387ee 0xa2415346e5871e 0x1ba606580928dcf 0x1562375c2d70dad)) (q (w 0xbe415346ed85da 0x1bc613b83168ddf 0x11ea379c2a90529 0x5a420442bb8576) (w 0x9e413a80068deb 0xc3411e830a8def 0x17fe03f85fe8df3 0x14da1cfc07f073d)))) (q (q (q (w 0x1fc215453780fe 0x603f80008857 0x10e2217c07f085d 0x1fc218443980fe) (w 0xec603f83b08863 0x117a22ec07f08b9 0x1fc22c445f80fe 0x10d603f843488b3)) (q (w 0x16ba05dc07f0175 0x1fc14e45af80fe 0x5ce03f8172853b 0x172a22dc07f08b5) (w 0x1fc23645cb80fe 0x1fe03f814a88db 0x12420a5c2670b5d 0x1b86370849188ce))) (q (q (w 0x180a37dc3b108b9 0x23c2a646038202 0x1c00584a08dfb 0x187237fc561001a) (w 0x12c26046df8dbe 0x1ba381c0530e03 0xb7a073c0e701ca 0x172a16fc457091e)) (q (w 0xdf4207445783ce 0x7ec199448f86ee 0xdec1bb822b0662 0x1c1e1b283488e0b) (w 0x2cc04780a10ada 0x1c261bd8379016a 0x1c22385c08f0169 0x18b42c0810106c6))))))) (q (q (q (q (q (q (w 0x13dc08084368e13 0x16041b181c50e12 0x46421944378c5a 0xddc118822b06f2) (w 0x135c15485608867 0x123c2c2859305da 0x1c2611a82310456 0x1c24386c0530a85)) (q (w 0x7140cb81af0b12 0x1c242de84f68e13 0xbb437f4709838a 0x164c17183bb0632) (w 0x8c411a81c9032e 0x6bc2c487090456 0x72420785848393 0x7260e2837706fa))) (q (q (w 0x85218cc1c5091d 0xef413280b3067a 0x6bc2c483ed0836 0x65c1bb83790202) (w 0x16140e484370aee 0x10dc2bb83590632 0x16f438584f68393 0x164c177839e8633)) (q (w 0x40418c43bb8836 0x10dc2bb8355038a 0xc661578704838b 0xda41de83e904fe) (w 0x16040e2856d0232 0x8c411583790392 0xc6421941c586ee 0x18d20e4c36907d2)))) (q (q (q (w 0xddc05a8217010e 0x19c4059427f86f6 0x16041ac81c50202 0x10920e4c56d0392) (w 0x3fa18cc37906fa 0x2cc04784f7023e 0x4041aa840f816a 0xf7a0e4c1c9038a)) (q (w 0x47c1bd837d050a 0x7241b385768867 0x15dc1bd8379068a 0xd8c10a43458392) (w 0xd161a2858106cf 0x7242bb837b068d 0x17d41a2437b86f2 0xdec100837906ee))) (q (q (w 0xdee1f68404868b 0x43221bc45f08e1 0x7140808365081e 0x8c411a81c90aee) (w 0x4361a2834f0456 0x7161bb837d0819 0x16140628631091d 0x72614286f2818b)) (q (w 0x43428781010381 0x8ae086850f0342 0x188a118c11b0a6d 0x5a42d7423585c6) (w 0x103e0f485d6868b 0x43428781010b75 0xb24202410d8632 0x65c212431987de))))) (q (q (q (q (w 0x1622238c37906fa 0x70a086c10d0456 0xfb4203412b8256 0xddc1bc83be8457) (w 0x994361448f821a 0x154c15585430786 0x4341bb837907ce 0x15dc1b4856c8aef)) (q (w 0x7b4194448f891e 0x23c09640918122 0xde41be861683db 0x9942ec856086fb) (w 0xde41e1837d0b12 0x15de287810d06ee 0x424148849b041d 0x79c2b6827f08b6))) (q (q (w 0x154c219854303d2 0x14ac06283ed042e 0xefc1a7837d0b12 0xf0c13e84b704ca) (w 0x316086837706f2 0x7942a981c90e19 0x15dc06284f7042e 0xefc1e1834f04ca)) (q (w 0x143c086837706f2 0x83e05084dc818b 0x11b213fc11b0259 0xb24056437d802e) (w 0x5437d443383d2 0x2d408e8169033e 0x12dc08581c30382 0xd8c295836d04fa)))) (q (q (q (w 0x125a247c48f0b02 0x41c05a4497886a 0x121c138408b8116 0x42c23881c0890f) (w 0x9f424784b70b12 0x4341bb83790786 0xb4c12d847e88e3 0x1584187830d058a)) (q (w 0x85c00b843108e2 0xd3c295836d042a 0xde41e18265077e 0x316062810d06ee) (w 0x9b410b8241061d 0x3140e28584821b 0x7160cd8342818b 0xc3a046c08d0161))) (q (q (w 0x66c22e436d859a 0xf241a04377833e 0x11c612b85ae86f3 0x29212ec25d0a5d) (w 0x29605880b501da 0x123e20983eb0831 0x2ca1f8c3f1080d 0x143225bc0b10dd2)) (q (w 0x13de1b783750baa 0xf4a287c6f50709 0x110c22c433b8676 0x6a40d680c68887) (w 0x2d2295c0c5027a 0x113c0524543802a 0x41608284588aa7 0x2d22b0c3f50cf1)))))) (q (q (q (q (q (w 0xe840ca456d819e 0x314364457786ca 0x6ce06281b28b03 0x161616c82c908fd) (w 0x9fa082c1090209 0x67422c427f82ba 0x59c0e145898332 0xe2435245bb820e)) (q (w 0x17d60d785b48b7b 0x1c1a30bc3a10849 0x109a311c31f0742 0x34c05a4631835e) (w 0x13f42fa84e481a7 0x19e61b283308c6b 0x13c427e862309e5 0x188e05086228d93))) (q (q (w 0x6aa33cc31f0cf1 0x31406341ab818a 0xe0628002818f 0x5d20bfc0c502fd) (w 0x3143194175818a 0x18fe062863e8c67 0x5e2320c0c50c81 0x3140be4179818a)) (q (w 0x4ee062813a82fb 0x12a232dc0c50cb5 0x31400344a9818a 0x37606280dc800f) (w 0x32005c0c50015 0x314020400d818a 0x9ae062826a8083 0xed206bc0c501ad)))) (q (q (q (w 0x31429243b5818a 0x120606284808a4b 0x18a231bc0c50c6d 0x3142f14629818a) (w 0x1b2e06286ca8bc7 0x1bda036c0c500d9 0x31436f46e9818a 0x1b7e06a8384818b)) (q (w 0x3a338c6710161 0x3cc33046f3800e 0x10d40b840f581ea 0x1bd61e6840682e3) (w 0x123231ac63509f5 0x2c24c46f7801a 0x1bca24cc007001a 0x198a379c00d0016))) (q (q (w 0xf3409647058366 0x1c00586f68e0f 0x55c0b0845c8def 0xca618e83288e13) (w 0x13140d9817f0ca5 0x56c0df470d836a 0x1c460ce85ae8e1f 0x6a60d681a9018d)) (q (w 0x10e222bc1eb08ad 0x9cc18b471380a2 0x1c5e03c85e28e2b 0x1b2a38cc04d099d) (w 0x134269471b836a 0x184c29581b68e3b 0x3540b8452b823e 0xd22390c0f70e3f))))) (q (q (q (q (w 0x19541094723874a 0x1dc34e4655872e 0x18e631c81de8d3b 0x1c9616c82c90b5d) (w 0x162224bc4970709 0xe3c06347278862 0x1c8e39180c68e53 0x104238dc71b0b69)) (q (w 0x3ec06e472b82fe 0x9ae1db826a8e5b 0xed20eac1d508ad 0xe3c0d543b5835e) (w 0xede1fc84108357 0x1b5422bc38f0365 0x6ae0d585aa8e5f 0x103a398c35f0ab5))) (q (q (w 0xa742d3435b86b6 0xe3c1d98580881f 0x1b4636884148767 0x64c399c3a90b01) (w 0xd54306419382fe 0x1cd61fc84128c1b 0x7ea1d9c3b30b55 0xf5419883330d9a)) (q (w 0x7ee1b483890c9a 0x136419980df0b59 0x37e1c48365063e 0x1602336c3650cd9) (w 0x28c05943af875e 0x18e15f80628d9b 0x175a15fc2fd0dcd 0x33c03f45d786aa)))) (q (q (q (w 0x17fe14785fe80ff 0x104420a83fb0e51 0x50a394c17f0dcf 0xd642ae473787b2) (w 0x114c0d986d48e73 0x1cf617183128e77 0x31a39fc35709e5 0x1042337c17d0cde)) (q (w 0xd84278474187aa 0x1d1603a863e8e87 0x3760e7810f01b9 0x12961fb84a50b35) (w 0x74a3a3c02b00dd 0x31a0e6c1cd0e5a 0x1fc19341d381f6 0x5640b3845c8e5b))) (q (q (w 0x1d2e08580b48e93 0x7cc005800d03b9 0x78414d474d83f2 0x1d4605387288e9f) (w 0x154a0e6c0790399 0x6a406e4553885e 0x62c03780e70062 0x1e435284110dba)) (q (w 0x62c0e640318316 0x39e09580b481bb 0x70c0df819b0539 0x12941d7872a8257) (w 0x64c2df41cd87ee 0xc3433286b8875f 0x23c19344a58df2 0x188631080328d73))))))))) (q (q (q (q (q (q (q (q (w 0x13e2395c1af0189 0x8400147538902 0x6ae39581aa8007 0x34003800b0e9d) (w 0x19423aac3930e9a 0xd84048475785ea 0x5e60bc86e68123 0x832373c2770625)) (q (w 0x89401c82630006 0x1d540ed4003845e 0x1b9433740398e9a 0x8360c5870083b7) (w 0x98e13682d5061d 0x2fa337c1030381 0x67c33740bf8336 0x6240c284d8833f))) (q (q (w 0xe2431d85ad07aa 0x1b9608083c28cdf 0x11ba089c113018d 0x124417040bb8176) (w 0x1246147858688df 0xb1e16382d50b95 0xb562c386d50ae9 0x6fa3aac04f0871)) (q (w 0x5c109475982c6 0xd1c06080c68eb7 0xf541fe83ff064a 0x6bc1d08637084a) (w 0x4431180b08183 0x55427a8605010e 0xb542c1867f0baa 0x15d42c3837506de)))) (q (q (q (w 0x182427a42d58a1a 0xdbc2d285830baa 0x6fc0aa81b306ea 0x1a442a043ff832e) (w 0x96612c81e503d2 0x132c12c868b0ad5 0x6cc2ea816b09ea 0x172421485830cfe)) (q (w 0x15d41ba836f0742 0x4212cc58705f2 0x9642af82d507fe 0x15442c3865d0a1a) (w 0xffc35c856a8c47 0x143412c855f05aa 0x15442c3837306de 0x15ac04780b684b3))) (q (q (w 0x9640608365016f 0x19d212cc5870aea 0x188a16ac08f06c2 0x96427a43ff86c6) (w 0x18b42bf836307fe 0x171c15342598aea 0xcfc1a082010142 0xbe41ab837306e2)) (q (w 0xc840c78582867f 0x1a2c04b84cb0c0a 0xdd432e865b0a1a 0xd5c31e81408643) (w 0x160c2ea850d035e 0xdcc1b8837506de 0x161c19084f50b4a 0xdbc04786568643))))) (q (q (q (q (w 0x47c107813e8683 0xc842b5834109ea 0x96419f855f06e2 0x15aa107c5510b0e) (w 0x14cc2a082d50c4a 0x12042c1425986e6 0xeca16ac46b059e 0x160a09dc3e50276)) (q (w 0xaac2a0813b05aa 0x157c12c84f507ce 0x1544107857f0c4e 0xaa4150413b8b0e) (w 0xf741514259850a 0xdcc1b880808543 0x14c33d85408103 0x6561d1819485ab))) (q (q (w 0xdd420d81970541 0x186427a42a186e2 0x4ec1b8866100a6 0xa8415485410b06) (w 0xa9a150c5510276 0x29c0ed43218416 0xdd420d81970286 0x50a19fc11f06e2)) (q (w 0x15d404080a10c0e 0x47c1b88375067e 0x20416a84f48103 0x20615085510276) (w 0x154404086270afd 0x204171828e8103 0xbb424840818276 0x4ec040855f082e)))) (q (q (q (w 0x15341ae86768103 0x9941fc863b0d2e 0xee41f4413b8626 0x1a5c2aa83f9081a) (w 0x14e209dc13b0626 0x4ee34b813b0496 0x50a125c4e30429 0x5442084025804a)) (q (w 0x31a030c3f900c2 0x194a0a8c1a90c92 0x82c0a881898312 0x2402f8047054e) (w 0x8bc03c804780c2 0x17e17982890582 0xb04144822f008d 0x6a40e7404785e6))) (q (q (w 0x1a9402e8525071e 0x17c16080470316 0x17617a8630808f 0x13b402fc04b0985) (w 0xfe402385b100c3 0x6a2023c3f90d52 0x5041ec81c70606 0x2c40508629027e)) (q (w 0x189c047854506be 0x1a5429c853d09d6 0x37433d80608283 0x130a030c6950282) (w 0x1c52018c04b0062 0x1e438040dd85ee 0xe4c10684148283 0x11c0a080dd0d82)))))) (q (q (q (q (q (w 0x18434a853909d6 0xe417b82a28283 0x13b201cc2850552 0x50402380390062) (w 0x5e2018c69500c2 0x1aca01cc1cb035a 0x1a54276406183d2 0xc20a0c03100a6)) (q (w 0x1bca0a8c6950c2a 0x1bc12680dd00a6 0x5440c586a500f2 0x50401880470d2a) (w 0x11e13b86f28063 0x2c00681dd0391 0x1be13c86e90d82 0xd1a06ec2f30275))) (q (q (w 0xf6a09dc3ad040a 0xbe42da4141820e 0x71e3a6829482a3 0x85a0e4c1210a49) (w 0x83627585fd0e86 0x8be17f82fd0de5 0x1722126c3890cd9 0x5c118428f85f2)) (q (w 0xa561fb864c8463 0x10a41eb83a70641 0xbe430f42a1884e 0xc0e08f86e285ab) (w 0xa8a14cc2ab0531 0x34c20342a385e6 0xc3a069c16f0212 0x652084c26d05a6)))) (q (q (q (w 0xda42f6416f840a 0x8161f3858c832b 0x18ca19fc2ab0ab1 0xcfc102410f821e) (w 0x7414c42058b1a 0x8142a4433f850a 0xd062d98548840b 0xdce15382010425)) (q (w 0xdd62a4828503ca 0x2d21c9c265078d 0xe4c18643a38202 0xb8c2b380870746) (w 0x15241548375065e 0x1a4410283630682 0xcb434842058a92 0x27a102c549040a))) (q (q (w 0x1a42102c2050022 0x8162a48205003a 0xa1410282970acd 0x33c0e142058a92) (w 0xd8c05a40cf81aa 0x8161028558865f 0xa5a1a0c23b03e1 0x143c20242978512)) (q (w 0x99c23f843307de 0xdd624d82cf04da 0xc3a1c9c5890381 0xdd622d82cf06ea) (w 0xe8e167843b061d 0x1b2a1d6c53309d9 0x6d60da84fb07ee 0x17ca1d9c075095d))))) (q (q (q (q (w 0x187427583a902fe 0x6d42da822f0da6 0x5fe27d83ad09da 0x13ea0dac2ed09f9) (w 0x1c4c11143ad8d8a 0x99c13686670773 0x139c15584eb041a 0x5fc27e84ed09ea)) (q (w 0x11a0bfc3e7075a 0x189c276404784e6 0x5fc1eec4ef075b 0xc6c179804682ff) (w 0xfa603c8315862a 0x14ba18ac2a90629 0x13ec1ffc66100e2 0xb2c1cf440d8062))) (q (q (w 0x1494202814505ba 0xef41e280d306fe 0x13ec1f6840d072e 0xa5c25780470cde) (w 0xfa425e831500f6 0xa5e1ac84e70552 0x73c0b881010d99 0x10140aa814701aa)) (q (w 0xb2e0cb81b90812 0xc5c1328291042d 0x198429782e30596 0xa461ac83ed09ea) (w 0x139c16482d90771 0x51429242cb89ea 0xdfc06a83bf02e2 0xe641658409080a)))) (q (q (q (w 0x1e414883970736 0x6e427a861500ca 0x13b414b84eb07da 0x5161d684f909e6) (w 0x5160a2866f09f5 0x19416f81a30e49 0x168407580c304b6 0x38415986610a5e)) (q (w 0xefc1398047072e 0xdfc1c08383078e 0x139c0aa8409080e 0xfb4182841709ea) (w 0x1852061c4f309f6 0xdfc03040e180f2 0x65c3308397077e 0x5c61ac80e1039e))) (q (q (w 0xaa402383110d2d 0xe5c39e852e839f 0xaa418a81cf078a 0x13c4061817109d6) (w 0x514276803109f6 0xeb427c84f306b2 0x6a4090813c8187 0x30e06181150a4a)) (q (w 0x4f2090c1b10b51 0x72a0a2c1af07b2 0x18cc0b8c13d0392 0x6bc0a284250752) (w 0x14cc27585f30363 0x13e20e4c4ed09f2 0xaac27641cf87ce 0x6d20e7c4f9039e))))))) (q (q (q (q (q (q (w 0xecc2f141b58392 0x13418484bd04de 0x13ac27c817f059e 0x13e41ee81b5039e) (w 0x18fc0878522836b 0x13ec06285be821f 0xbe411784ef08c6 0x13f40d784ed05c6)) (q (w 0x95417383b8818b 0x13d427384630cfa 0x13bc07086f08393 0xe9c37982390392) (w 0x18c431a842907fa 0x13f40dc81af018a 0xbb432a852e818b 0x7942d982a909de))) (q (q (w 0x136404d859f066a 0xd9418f832306c6 0x1a242d740e1800a 0x43405a85610393) (w 0xaa427782ed0422 0x1d3404382b30b66 0xe2c198866d03ca 0x13d427380e10192)) (q (w 0xd940b7831f06c6 0x2c4305821281c3 0x1b242bb80a10402 0xc7c19c832309fa) (w 0x2a41a541cf86ca 0xa6c0fc800f0412 0xd8c0e780e1050a 0x32c34486fa801f)))) (q (q (q (w 0x38605880b30172 0xea0e7c2010429 0xbb4277403b85da 0xa4608c86d88423) (w 0xa5e1d382ff0b91 0x14ba0b7c36502dd 0x16740a384050e42 0xd216ec3ed0b26)) (q (w 0xa3437584e706fa 0xb7e21884a4806b 0x3342b085b90391 0xbb40d081c1037e) (w 0x14bc19d82028393 0x5c370821307da 0x11ec04184390092 0x11e423382230e26))) (q (q (w 0x48c09f408388fe 0xb5c0bc84fa827f 0xc5617385ae8623 0xc5e17982f70de5) (w 0x8421c0c0cd0381 0xb7a108c5b30552 0xaa427784f509ce 0x84602482110b66)) (q (w 0x139c108837d06e5 0x13e41b18285051a 0x1b82108c5b30556 0x6b42dc85930622) (w 0xc4627a84e7032e 0x28425e87370d51 0x158404180e10cca 0x13d40e484e50622))))) (q (q (q (q (w 0x17e437c826709ce 0x20a070c28d0bb2 0x158407084fb058a 0x1be42ec82670bf2) (w 0x84417184e709ea 0xaa427784f906c6 0x13ea041c5b30556 0x20c27e82d7076a)) (q (w 0x9940e740e1897a 0xaa417c82590626 0x6d41b1808309fa 0x73e0fc86908393) (w 0x7e6041863109f9 0xff437981af0d55 0x7e60fc808309fa 0x12bc1328075007d))) (q (q (w 0x8c01080350496 0x13ec1b18285054e 0x6d404184fd0ce6 0x13c40a485f68043) (w 0x80410581b5001e 0x7e401082a7044a 0x3e0e484ef050a 0x7c01380050b2d)) (q (w 0xb408c8043008a 0x179413284af00ea 0xb8c0e484ef061a 0x20c27e82fd045e) (w 0x72427780e1001e 0x70c0ce8344801f 0x11a414e82830382 0xb8c18682670043)))) (q (q (q (w 0x13d416284e70472 0xbe4277822f0506 0x3c272808309fa 0x8c2db84fa8047) (w 0x8e04184fd045e 0x5ea01ac3f70e35 0x14cc27c8363050a 0xd427d40238046)) (q (w 0x11629984f8807f 0x10ba070c4e70861 0x3640e94149809e 0x41c39340d9829e) (w 0x10d20bdc1bf0386 0x4ca0e9c19d0332 0x4ce2c8811f029e 0x53e281816b0981))) (q (q (w 0xc7c053865f018d 0x39409b40a78266 0x29c39180970666 0xd9408f831f0266) (w 0x25c0c78136814f 0x6a40ba860881cb 0x184c25481b68267 0x81c1a641b7823e)) (q (w 0xad425141f98152 0x107420d80f104be 0x914200867f037a 0x5942ce83ed0baa) (w 0x3bc11f85ae837b 0x1a040e181bf0816 0x51c38f40ef8436 0x194407d85ee840f)))))) (q (q (q (q (q (w 0xb140a540fb8d62 0x52e37c830b061a 0xa8a02ec3fd00b9 0x6b4099420b8512) (w 0x6b61ae85fa8267 0x81a037c27500dd 0xdc421b420786de 0x89611e86e08423)) (q (w 0x3ba001c0bd0005 0xd5c2bd40ef88d6 0x8f61fe8756845f 0xf542f780f90691) (w 0x156c2eb855c81f3 0xfbc15a840884b3 0x9d6136836c84bf 0xa8e0178391049d))) (q (q (w 0x1ad2188c0090641 0x191c037431386d2 0x1472037c0770636 0x12ac285432185ee) (w 0x15f42df81550316 0xcce373854f05f2 0x37419983210931 0x170427943338a9e)) (q (w 0xccc154853f00a6 0x96c12e43338a9e 0x95c12a852e84b7 0x8541a0821284af) (w 0xd061b0870a84bb 0x11fa1a2c2eb08d1 0xd44359434d85d6 0x60c191852886a3)))) (q (q (q (w 0xc8c008854b00f2 0x134261805309da 0x94c1dc41838a0a 0x1a8435384330d86) (w 0x13b21b6c1e906c2 0x60e0c180530452 0x139c27a80e10579 0x5c086830f04aa)) (q (w 0xa1415382010d42 0x8c1b1830b05c6 0xa1428084f909d6 0x6bc2e140e189d6) (w 0xfac36d8408821b 0x12bc08c81af084e 0x20c27e861b04de 0x17d2114c00f061e))) (q (q (w 0x20c27e800f0c36 0x3ea007c22909f6 0x8f421480470bd6 0x116c1c940478742) (w 0x8a622d858881f7 0xa14154865909f9 0x45c08942bd8106 0xdce17585ae8227)) (q (w 0x67c1bec45b08b1 0x1141ba84ea8707 0xeb427784e709ea 0xf840da84e502fe) (w 0xe1418c404589da 0x10220bfc49f0446 0x16141f6837b040e 0xbc40d2845b009a))))) (q (q (q (q (w 0x139c27a852f0342 0x13c20d2c08309d6 0x69433040df81be 0x13b41cb80df09f6) (w 0x95c0bf40df89fa 0x93404984fb0896 0x21c06581e703d6 0x2c405983670426)) (q (w 0xd241a380a10402 0xc7c06f836306ca 0x13ac27384f509e2 0x13e427e84ed0106) (w 0x11e41014093808a 0x17dc12980df88fe 0x16540f486c30866 0x13ac19c84e709ea))) (q (q (w 0x37a0d2c4ed0106 0x37e21e82530502 0x6d61f982b50bfd 0x11a424383770d59) (w 0x2b434641b5836a 0x139404581b50d1e 0x10f406f84ef0062 0x17f410685f704a6)) (q (w 0xc8c1af81a509f6 0x13b404184eb0126 0x13f419c84e709ea 0x302049c04509f2) (w 0x17bc2ed40ad86ca 0x38427740c1818e 0x24a06fc28d057a 0x118c27740e18b86)))) (q (q (q (w 0x13ec07082e305f2 0x24c06f84eb0daa 0x37c27640e189da 0xdcc23140df89d6) (w 0x69633482830746 0x5540d2865309f5 0x13d40e081bf0206 0x139406f80c909ce)) (q (w 0x3840cb81b3035e 0xdb427840e18126 0x11c2e4836509f6 0xbe427384f50742) (w 0x11427c80df09da 0x11e07084ef0126 0xe3c0cb80190829 0x8a200cc4fb02a2))) (q (q (w 0x1c1406484e709ea 0x37e08184588127 0x24c0e080e188b6 0x32427384f50506) (w 0x6638280190e0a 0x13c41bf85fd06a1 0x11427c85ad082a 0xa0c342837c8127)) (q (w 0x33404984fb07da 0x13f42d384ab02aa 0x13cc27384f50032 0xfcc1cf4019808e) (w 0x10742b0841f019a 0x68427385a70956 0xbe418b84fd0472 0x11c279801905c6)))))))) (q (q (q (q (q (q (q (w 0x139c27a83b88033 0x24e2e682750cd2 0x101200cc01909de 0xe1407680f106f2) (w 0x16bc0ce84e10382 0x11a424e82830436 0x6600c84ec834b 0x19a413a85cd0771)) (q (w 0x13ac04184ec836b 0x3bc18741eb8032 0xc2c01184ec81df 0xb9c0d2803e840f) (w 0x8c187826d04ce 0x13f427384f509da 0x81c171835703d6 0x13ac277804509f2))) (q (q (w 0x8e02384f30032 0x13f400c82d509d5 0x66276802303d6 0xb4c184823f0809) (w 0x3c04984ea8047 0x3e00c84e509da 0x11427c80470e7d 0xb2c02682dc807f)) (q (w 0x13cc27a852f0732 0x13bc01884fb008e 0x20c275801909ca 0x85a049c00f09da) (w 0xc8c232843b03ce 0x102420280d506d6 0x24c17882ef0596 0x11c1f684e709ea)))) (q (q (q (w 0x13bc01884fb007e 0x13ac022801909ca 0xfe00784ed0106 0x3c27780470185) (w 0xfe01f801909ca 0x11600c80c509c9 0xfc02281c909d5 0x139400784ef09da)) (q (w 0x334238400f8032 0x16e42b086f9061a 0x704255803b0d12 0x5d400740198342) (w 0x11636e86a8807f 0x1802023c185001d 0xbec26b40838482 0x60c29c409385ea))) (q (q (w 0x31605c846c8187 0x151a0bac2a90c8d 0x1a8c296418585a2 0x72617f866a834b) (w 0x1c120f3c1e50bad 0x190400741eb85f2 0x83626a800e840f 0xcaa109c461001d)) (q (w 0xfe41c481fd0036 0x130200dc04507f6 0x11ba022c2cf05ae 0x1c2409541fd8df2) (w 0xc6a095c3b1033e 0x14c281421b84f2 0x46008800e8483 0x14ea13ac3610c41))))) (q (q (q (q (w 0x14c2a4427980a6 0xad602985468503 0xa6215ec0530021 0x5541e54299850a) (w 0x104a165c2cf079e 0xfe41438693025e 0x30e061854c825f 0x4c210dc0770435)) (q (w 0x1ada098c0970302 0x118a0c0c0750232 0xbb400c428785da 0xe243a686788033) (w 0xb9e162830a85bb 0x70c2ea80cb0e0d 0x3a065c161019e 0x25400740cf831a))) (q (q (w 0x4d609a800e812b 0x3a0c6c591001d 0x4e40074137826e 0x47e08f800e8273) (w 0x26a04bc097001d 0x49404f409b824a 0x4960c8800e813f 0x3a0c7c18f001d)) (q (w 0x174c00741918c1e 0xc2632e800e85f7 0x3a18bc613001d 0x1a54007417d82fa) (w 0x106020800e8633 0x3a195c453001d 0x1aec007429f853e 0xd26295800e868f)))) (q (q (q (w 0x3a1a8c481001d 0x76c007436d8e76 0xc0e181800e83b7 0x3a053c0a7001d) (w 0x6dc00741338266 0x396072800e836f 0x3a1b9c4cd001d 0x4bc00742cb8596)) (q (w 0x3e098800e825f 0x4c62a2862d0a7d 0x85612b825b0429 0x17a12dc33d04b9) (w 0x21c33843758e2e 0x47c18b81350352 0x71a09ac36306ea 0x1a720e3c2a9050a))) (q (q (w 0xfb41dd437585ea 0xff417e8422871f 0x10c437c847e8727 0x29c008439b809e) (w 0xeb6044856c873f 0x7ea1d9c4ab0ab1 0x642a541fb810a 0xef6319805e8777)) (q (w 0xefe0d7818d02e2 0x130a1e5c5e50969 0xf2c17182610e8a 0x1a6c17181110a96) (w 0x155c0d78135077e 0xefc05e83a90b02 0xef401f43bf8a0a 0x17c4184403f8752)))))) (q (q (q (q (q (w 0x10941ec864b0142 0x15340d781cb007e 0x155431283e504d6 0x4da01fc505077e) (w 0x4da04ac0cf012a 0x137c1f84097812e 0xef602385ac84d7 0xefe24780530249)) (q (w 0x82a1e7c0850b59 0xe040df420b855a 0xbbc17882228703 0x1a14076837885e3) (w 0xde60c985a281db 0xbf420a84570b69 0x85c12981ac87bb 0x4ae027812a835b))) (q (q (w 0x52e0a585cd0629 0x1342030c35300c1 0x30a0c2c045030a 0x30e1f283690c56) (w 0x12c26181930765 0x30c2a583690022 0xc542d183b2862b 0xc540aa86d0862b)) (q (w 0x1534008831d0dfa 0x18b42a7834f06d2 0x30e1f280c30a96 0xe60bc81110071) (w 0x17a18ac0c30a0a 0x141418a80470316 0xce400140478186 0x9441d582e3073a)))) (q (q (q (w 0x129c26b841d0836 0x117c1c683eb07f2 0x40c0ed84150822 0x5540ac81670202) (w 0x12ac0d085a709d2 0x130c13e85510ab2 0xc425585048007 0x16b40aa85a50ab2)) (q (w 0x30e01f855880bf 0xf0a0acc1a90319 0xbfc08641678716 0x61c03e81d08353) (w 0xe441e1827b0396 0x1f432480c080fb 0x10941ea83d707b2 0xe4c0d486ff0c6e))) (q (q (w 0x1f62a581af0742 0x3a2060c38d0dfd 0x1a7400140e9822a 0x10441f5841d05c6) (w 0x152c2d3810b096a 0x15640d083890022 0xeca001c5a3082a 0x5540c7817d0e66)) (q (w 0x1240bd40038006 0x14d40aa80810353 0x554255812509a6 0x72c399817c8397) (w 0x44060418f831e 0xa542d5815105fa 0xcac14b81b30b6a 0x6d410281388183))))) (q (q (q (q (w 0x4e418381428397 0x44398811f03a3 0x47c39c81d083b7 0x640e541d1814e) (w 0x2040ed81d10d46 0xe0c780030182 0x1d3a0c7c25f05cd 0x14c24241cb83ba)) (q (w 0xbe404941cb8396 0x60613d81808127 0xc42087c075021d 0xdbc24b41d18516) (w 0x9ee1b884a283b7 0x3b2145c36f08c9 0xd740d640ed81e2 0x135c0ef82a6835b))) (q (q (w 0x784113822d0466 0x47c1ef83eb046a 0x7840f183030926 0x122a0f1c48d0396) (w 0x72c24681e30632 0x4ce099818c83c7 0x128437785cf0925 0x7840ef81e308c6)) (q (w 0x122c0298132844f 0x77c15382e3044e 0x1a42113c48503c2 0x5ea0eec22703ba) (w 0xeb41154227809e 0xb142e2416d82da 0xcc4071809a845b 0x6bc0b84233866a)))) (q (q (q (w 0x10740cb818c82e3 0xb8c17c849307da 0xa9a0c6c1e30396 0x6360ef818d03c2) (w 0xc3c12a825f01dd 0x72c0ee801083bf 0x63624a818d0942 0x1aa204ac3d90129)) (q (w 0x7d414d41dd87f2 0xab419041e1850a 0x7d61f3856283c7 0xa9211ac5b70dfd) (w 0xcfc17d42558c72 0x4f407e80aa84bf 0x1772055c123027e 0x29c2ae40fd86be))) (q (q (w 0x48e1af83590ab6 0x101a09ec24503b5 0x7cc1b5413f8792 0xbfc37f82470d22) (w 0x4841d4869b07fa 0x12c26286330222 0x6bc03e80530a76 0x1f60b8830907c2)) (q (w 0x159419581b30005 0x8c426e40038a0e 0x147c2ad825903da 0x16940b1855d0abe) (w 0xe5c382870d0192 0xbf41c985b50ca2 0xa5c11a83f70a96 0x159428380030a96))))))) (q (q (q (q (q (q (w 0x19c1d483928007 0x1cac14b85b702fa 0x19c17e80348223 0xc02033c2970b6e) (w 0x170c1ea83fd03f2 0x4861d081af084a 0x82405481af0c9d 0x1a42054c3a10242)) (q (w 0x27417f81218e9a 0x11d412e8201057e 0x151c298804f0872 0xfc1ac83090ae2) (w 0xe1a054c0a90af6 0x13c21c832f093e 0x1b1c04786570486 0x58e19185310022))) (q (q (w 0x7940f986c70ae1 0xbfc17e86f70d22 0x6bc2bd83090542 0x6bc0a2842482e3) (w 0x151c0b881458742 0x7e6029830882e3 0x1aa40c5801b0d49 0x26a00dc04b09a6)) (q (w 0x64409c401d803a 0x17ac07c409b817a 0xcda05ec3a10d62 0x2661ca809903ee) (w 0xe9c1e2816706d5 0x1c0c640f984e6 0x9cc003c00d0016 0x9dc1c883c28017)))) (q (q (q (w 0x4e601286ee801b 0xf1c1b580990396 0xf5c1ec81eb0722 0x9dc17c862f03a2) (w 0x1740d7869f000e 0x5d4322800680bb 0x6d204cc2a90c86 0x77c18541678a62)) (q (w 0x64627b858282eb 0x5d20dac5b7000d 0x11628b8045029e 0x13220bac04b09a1) (w 0x2ec0d341cb8666 0x69e0cb87588177 0xb020efc38d000d 0xea400380c702a6))) (q (q (w 0xa3c14b85bf0ca6 0x19c28940c782a2 0x64c1ee800680cf 0x140a0a9c297075e) (w 0xb4c0774045808a 0x116022854681df 0x1a0fbc2fd000d 0xf5405e813b04ee)) (q (w 0x2f611e82f90ca2 0xa5c2db8393000d 0x6d622681b48277 0xa0c2e6818f0e21) (w 0x63e06581090d7e 0x134204bc0cf012d 0xd8c07340cf809a 0x147c16886868413))))) (q (q (q (q (w 0x5ce0e180fb02e6 0x2bc050811f0285 0x2040e1817301a2 0x6640ce83630412) (w 0x54c26340af832e 0x5ce0fc851281a3 0x3020fcc0110b4a 0xfc0fc85650222)) (q (w 0xd12057c0af00a6 0x1a641d18463045a 0x2040e1816908ba 0x3060578199033a) (w 0x3ee0e1816901f5 0x2bc060855f0a3e 0xe8c116834c8183 0x20434c845b08c6))) (q (q (w 0x152a057c0af02d3 0x304057850700fa 0xa5c2db81f6815f 0x69422d40c18b6a) (w 0x2042c483e1034b 0x17608a805c83f3 0xbe41f08513041a 0xe140d2849a8413)) (q (w 0x69611c83e1080e 0x51c05d80f30165 0xfac0408417034a 0x1a7c21383fd000e) (w 0x198c21483a10412 0xfc0cb815105f2 0x7fa0d2c0af03f2 0x90425f824f012a)))) (q (q (q (w 0xdac1e3811501b6 0x36e1c8827705b6 0x3f426e83090a15 0x10240a380bb01e6) (w 0xf840d2832301b6 0xfac1cb8081082e 0x1a7c21383fd000e 0x198c21483a10412)) (q (w 0xfc0cb815105f2 0x198a05dc0af03f2 0xbd40da40db85f2 0x155a079c0c90e0a) (w 0x36c01f80f307b6 0x2bc1b180bb0192 0x2ee0e080af832e 0x19e0b983b500cd))) (q (q (w 0x2ec03381690a0d 0x3cc0b4807c81e7 0x141a079c0bb00ce 0x6bc28940fd80fa) (w 0x51e0b480fc822b 0x2bc07981c1007d 0x102406a8404815f 0x109c1fe800681ab)) (q (w 0x822079c2f90d3e 0x16d406d84290742 0x904088417385f2 0x5ca088c6bd018e) (w 0x632088c111022a 0x1a7c04a81d10272 0xf5c21483a101b6 0x36e17c842707b2)))))) (q (q (q (q (q (w 0x36c08ac04d097d 0x2bc05d803f00a6 0xfc17c8053041a 0x75206dc0af0176) (w 0x80412586a104d2 0xacc14482bf0962 0xfc17c80070d3a 0xcbc043809a8273)) (q (w 0x2bc0f5805300ca 0x2ec08a80bb007e 0x1ca04dc0db035e 0x59a039c2eb0442) (w 0x6e400180810182 0x6cc1958166815f 0x6e40408003015e 0x99c0bf40af80a6))) (q (q (w 0x1a0422f83a3061e 0xdf205dc699059e 0x2ec28f80c18506 0x26c1918103020e) (w 0x19a057c081015e 0x2bc07e80af02d2 0x3460688570815f 0xf4408d81ef0e59)) (q (w 0xce04781ed0066 0x6e405782bd0005 0x41c08180c081b7 0x36c15e809b0a3e) (w 0x19a057c0af0102 0x102033c0af028e 0x15602a842d05c6 0x155c02a83790985)))) (q (q (q (w 0x2ec19182bc80ab 0x152c081810700aa 0x26c0408067007e 0x4ec1d4817c80ab) (w 0x1a740ba4067852a 0x42c17c85a50976 0x542057c0550136 0x2bc2b880d1034e)) (q (w 0x25c06740af80aa 0x2bc020811f0ae2 0x2be02a82f903d6 0x2bc2a6805f0aad) (w 0xd6c2bd40af80aa 0x40c0198155018e 0x1841b580288067 0x12ec13e80298646))) (q (q (w 0xf8401980410af6 0x2bc04d810b0202 0xdca019c05505f2 0xad413e83c301c6) (w 0xa3c21484bb0366 0xbe401983a10ca2 0x26c08580550202 0x6fc0aa85a28067)) (q (w 0xcc28d85570452 0xce040809b020e 0x18602a8111007d 0xce03083630065) (w 0x40c01986a30181 0xce04d8081020e 0x4e428482770051 0x142c02684bf012e))))) (q (q (q (q (w 0x7ac08f820d01f2 0xbe404d810107c2 0xcc01f80530102 0xbe4086402980aa) (w 0xdc27186a080c3 0x1842f482f90742 0x15401f80bd06ca 0xd8c01440338066)) (q (w 0x69c26040298066 0xce0a980410b6a 0x13c35f80cb0e4d 0xcc2a385170a82) (w 0x150c39340378052 0x26e2a1805680ab 0x16bc0ed813f0ba1 0x2bc10c80ee815f))) (q (q (w 0x74c21f809b0376 0x8b40cc80110646 0x145c2a0809b833a 0x5040dc804500ca) (w 0x2be01480330a8e 0x47c02b80ff0171 0x704387829d088a 0x1942a08037015e)) (q (w 0xcc2a381b9008a 0x47c04b40378052 0x65c0d986bf0022 0xcc2a38045006e) (w 0xa429f853b0372 0xa42db85468067 0x1160278726806f 0x1ca04dc1410136)))) (q (q (q (w 0xa742d7844700b6 0x50404d81c10206 0xdc130822d0506 0xbfc17e80070df2) (w 0x145c2a0803305c6 0x14e4014853f0a76 0x54c26040338052 0x1b540cb85390eb2)) (q (w 0x6640a5403786da 0x145c2a0818e80b7 0x151c014853b02ca 0xde0148033006e) (w 0xdc014839f0a75 0x40c03f40338066 0x7b4260811b095a 0x90c20a81550326))) (q (q (w 0x1b1c047860d06fe 0xa42a385a50a7a 0x150402281be806f 0x3240b280290a2e) (w 0x14fc01b803303d6 0xa429c40378052 0xbd40204037806e 0x1543564045836a)) (q (w 0x3e400340558216 0x45c03b83750de2 0x1b3c024872680e7 0x15425980730982) (w 0x50428b854107c2 0xa401b80450a8e 0x14e201bc0330e0a 0xa401b804585f2)))))))))) (w 0x36420a40378066 0x1cbc2c08007001a 0x8f41d0844d0daa 0xab))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26911195140),(1,9408848389469841072224),(3,14631420108),(5,123709689569484),(6,1071980420131061933),(7,1031430429486719028),(8,15301615668),(9,6510329935),(12,572015433302425665),(13,9372085517261118357557),(14,108313439412277),(16,309517049676330112222436532282),(17,563017030140936269),(18,109414159106183),(20,140201960611925),(24,16980385985),(25,9408848400464755884097),(26,17114833118),(27,9408875422062520107073),(28,16980123836),(29,69826371133505),(30,563007134804353069),(31,17114513472),(32,140204712902708),(34,1148541615004614740),(35,16980582614),(42,140204712976609),(45,2535563673064042631638960126148652),(46,631424381922875749240390656053),(47,139103590686934),(48,1148544913673740481),(49,122608030015634),(51,1148557008570081332),(54,1139540459775164573),(55,8302007728896847519828),(62,9408848402118855303264),(64,107),(65,68727664648261),(66,12684615745),(69,57181383172141),(70,57178161725445),(72,6778798085),(73,140202833862860),(74,1130498624762978356),(75,1031422182813835316),(76,123709488275616),(78,122060220833990),(79,125355399610421),(82,161635189440548),(83,15504023604),(84,42374254087519786921581866548785217600),(85,15436243078),(86,140203236565185),(91,125351507066933),(92,6979633157),(95,69823350923293),(97,14362329152),(98,3837301105987659546652),(104,9408866416512734101532),(105,4612235514759551885329),(106,68727664771117),(107,140202632290476),(110,1139534415481471191),(111,14610298723676486770732),(112,32039670463553517180559404),(114,1139536611752910900),(115,57178967154736),(116,8707732500884695056524),(118,572014334193311791),(121,1148541614467678398),(122,69827377356839),(125,4612163446721563074608),(130,1783483730447704081),(132,8389402701),(135,12953297041),(137,12483698833),(142,69827377504315),(143,1466420),(144,1031444175865422030),(145,1008872844031688756),(146,139100905775156),(149,572015431222042677),(151,626468995025186888999563993140),(152,116556286443604),(153,15369510964),(154,123709421002873),(155,103366039732276),(158,4021840619162602684460),(160,8389140525),(162,17114652865),(164,26374324277),(167,7822284264151601283133),(169,140204712845469),(172,12953419828),(177,9297717526030774476897),(182,572025879132545069),(183,127008962699471),(184,631425590295148881935351095380),(188,16980123822),(189,477417848747556868),(192,923344037020311688),(193,14362124373),(194,1135023664799686749),(196,16980123821),(200,138551350878261),(202,136904567349461),(207,8523358255),(212,477417848747556893),(213,140204712665279),(214,544991085953933380),(216,17114341533),(217,17114325164),(219,1572916),(222,38388006918186353922916405),(226,69826370871355),(227,8449622215536330580174),(228,9408956492909435781240),(229,1139537164662259740),(230,140204712976541),(231,125908511531141),(234,477431044229414981),(235,852035),(236,69827377520690),(237,4021840609816753848364),(238,139102919336093),(239,139104127500494),(240,118211795853445),(241,136904298913999),(243,108308808376373),(245,140202833797292),(248,11953940565911115702276),(250,123159798808672),(251,1148540514956067020),(253,9335174023512557871169),(254,20605184110272963916698432820180697116),(255,125358554259588),(257,179227241070663),(258,139649050722388),(259,12953321524),(261,136904298946775),(262,140202632290356),(263,8456708203),(264,4095636594410358423596),(265,12953296948),(266,69827377823823),(269,1013428677172764817),(273,15053020595190753755202),(274,2515281262251981731508037960089628),(275,477417848747556917),(276,3911092585882997743660),(277,69827377856572),(278,8389402715),(279,1135033558257049705),(281,8560320698773868150837),(283,1117012568181407864),(286,140203236532443),(288,116561117970485),(293,999917328869949520),(294,139103724937380),(298,7969961830872345886852),(299,69827377635407),(301,802218696985807417168655343620),(302,11953958589106255085572),(303,1121514519010517044),(305,6510190621),(309,1010196854494033513134938357819),(314,972894624278872117),(316,123159530176565),(317,33551455035463848864268334),(319,68723436593188),(320,139652204838965),(321,8389140539),(323,69827377766485),(325,32946918338680239438708780),(328,869299194304897169),(329,8781690634858913194150),(331,140204712845519),(332,136903627808964),(335,9408960999258379182132),(336,9408875427566387183750),(337,936861435589664925),(346,138552693194805),(349,219908701585491),(355,32040113307015623511089156),(357,37782769240641387679481908),(362,140202833797333),(366,9335092958719668560078),(367,38387305919408948052729860),(376,15053115179580162408514),(388,17114341428),(393,136904567431383),(395,11946795060),(400,123709555400911),(402,127558852821167),(404,468430992873914404),(407,8120565796),(413,4501505510174121058354),(416,6778429488),(417,69826370846779),(419,139103590129716),(420,2080820),(421,127008962560166),(424,17114832948),(435,8120827974),(443,14905541226988472623148),(445,69827377856604),(446,3911092585882527842348),(448,4362584109),(449,38387305865350359294623788),(455,314474552710721136029979852844),(461,32040113311525821013835829),(470,59930363469869),(472,27179630596),(475,16980336828),(476,3911115114327367581762),(477,8265105185168238854209),(478,139103590424628),(479,76473265660963054076805205),(485,117657408643166),(487,139103589883969),(497,136904768757973),(511,8523849838),(513,1144030860094988372),(519,1819524075560116282),(528,122408425186410819356295234),(533,26105888772),(534,53332622876701),(536,26642759684),(537,68726255476821),(540,27448066052),(542,468429892288651341),(544,3252501),(545,3911169142677341306919),(552,3252519),(554,218256950853683),(556,1783483730447679532),(557,26642915394),(564,14942340130748496445506),(566,378338656072728580),(567,2515281262251981731506388558430236),(574,69825297129531),(575,14610298737421724516418),(577,3318109),(583,9335115454171709292638),(597,8523358268),(603,10773366968386696036356),(621,139101979811997),(624,468430992873889839),(628,69823350874141),(635,105561505751093),(652,1144039658134085701),(656,14295908421),(663,69827377872990),(665,16711868629),(667,32040334546336321494114308),(673,6979715077),(681,468430440769028100),(688,8523595835),(713,69827377741886),(716,16846094549),(717,17114833132),(718,69827377725500),(722,17114833125),(723,8523358256),(727,262470492037476332793191841836),(731,17114833101),(732,69825498669118),(733,4362444829),(734,139103590424733),(735,16980222140),(741,3911115110478942584836),(742,794703),(746,563017030878896181),(747,56631627382837),(748,8523620432),(751,130857454403665),(752,572025878327337013),(754,6510329873),(755,8523620369),(758,136904768676053),(764,8523620444),(769,1071986469256175665),(774,59380540940324),(776,1139538264443338916),(779,140204511649982),(781,14966071388),(783,123709958054101),(786,2040037),(787,16711950551),(788,16980123808),(789,16711950549),(790,2040039),(792,140204511576257),(793,106115557081245),(797,16980590821),(818,69825498669085),(819,69825498669141),(828,129757876101316),(829,15101255893),(832,68725651284027),(833,68725651234845),(834,69827176046639),(840,14430150852),(845,140202632265903),(846,123709957578897),(848,8120746052),(849,991299),(850,139104060186781),(851,563007134804648013),(854,4362584081),(855,1639378441399312433),(858,136904768757975),(863,68723839320117),(865,6778691664),(867,544992186539212853),(871,68723839320093),(873,140204712763580),(875,6510313489),(878,16846069956),(879,1639370194458083389),(882,130857723101233),(883,123709958062285),(886,139652338819167),(890,68726724984883),(892,6510329933),(893,3911007013090755969028),(896,116558702215221),(897,14228357173),(898,17114579116),(903,68723839320123),(905,27448221762),(907,15101075613),(908,136349911810133),(910,139648446742613),(916,16979968157),(917,140204712665277),(922,139104060399804),(928,16980402364),(931,846764701413154949),(932,14905446628856040898589),(933,57178967015441),(934,1031444175731146949),(936,139103724429469),(937,1148557009844371508),(938,27448066101),(941,6979895301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2756115,get4 s2756115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2756115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6fc259869d029d 0x6e421481970d5a 0xdc02a85470742 0xa402280290066) (w 0x1c0a019c3630066 0x4242e5403782a6 0x13c022c22d0b9a 0x150401b854700ab)) (q (w 0xc24014853b0a2e 0x14e401480330a06 0x1740f540738052 0x140c1f085390612) (w 0x176014803300e6 0x1cc02e80610a71 0xa601480330a06 0x1d6c019c2010139))) (q (q (w 0x176014828d08da 0x1162030c251000d 0x41c0bd843102ae 0x144c02780e70206) (w 0x1ce1b186a30102 0x5c42bd81630151 0x1cc0dc8077828a 0x1ce0148035051a)) (q (w 0x1a8c03fc08100a9 0x157c113407380e6 0x1f428381650a3e 0x1ce01a80730aca) (w 0x5c0f8842b08e5 0x92c13680330d42 0xd429880110646 0xa4142828d06c6)))) (q (q (q (w 0x12402e403380e6 0x1f60408363008a 0x8b414185cd0041 0x1a8c03e40218212) (w 0x172019c0730066 0xcc03981230a3e 0x1f60b581a880bb 0x1042b2851f0abe)) (q (w 0x10602e803300e6 0x1cc02083090a0d 0xb5401440338066 0x1abc19340338066) (w 0x49c094849b0386 0x15c418e83d30862 0x13c15c82b70242 0xc342e6830b044a))) (q (q (w 0xa4146822f0af6 0xb8c29882fd05fe 0x10601982f90aca 0xbe414680770a25) (w 0xbfc17e80070b6e 0x154a02ec0290066 0x15c4020808f0672 0x12c02786a300ba)) (q (w 0x16dc1b181910242 0xcc17f82fd000e 0x16dc0c880450052 0xbf402786a3000e) (w 0x172020c03305fe 0x1a8c02081b900fe 0x10409080108083 0xcc17e82ff0052))))) (q (q (q (q (w 0x29429086c68083 0x113c090855b011e 0xbf401482850292 0x1041b1851f05fe) (w 0x110a02ec03305f2 0x156c081803d0652 0x7942a180b9002a 0x194348846d0242)) (q (w 0xf628f855f051a 0xa0c01e807d0989 0xa418485070006 0x147c2af82fd05fe) (w 0xcc17c804106c6 0x14c201400380ba 0x642a440338006 0xf628b85410006))) (q (q (w 0x18a42a382c50735 0x99c18585170a82 0xf42818075061a 0x14c01985e50966) (w 0x1a8c00c40338e06 0x16fc03085ae807b 0x55c1db815502c2 0x12ac39480eb02aa)) (q (w 0xba41cc841e8083 0xd42db81c880bb 0x1ce2f284b880c3 0x55c03bc0f10421) (w 0x12ac2d3841f02c2 0x11da03fc2ed0342 0x77a04dc2030292 0xa5c2cd803505fa)))) (q (q (q (w 0x1afc0ce805a8153 0x16c08381c280b7 0x14b42bf80af82ca 0x150428b80ae8177) (w 0xb3c16980bb0a66 0xb84241840e815f 0x107c03b85a68177 0xea05ec1a10432)) (q (w 0x163201dc5a700ee 0x2ec10f806100fe 0x12ac0b08157017a 0x1842c6828d0afe) (w 0x1de057858b05c6 0xd605780350b15 0x87c01d407780ee 0x5840ab80bd0176))) (q (q (w 0x1dc2c682ed0956 0xee146857f015e 0x68402e85b903f9 0xb8c030858d00ef) (w 0x162c146852d0afe 0x1da03fc03b015e 0xd42c6807785da 0x2bc296857f00fe)) (q (w 0xd6025803b051a 0xd401dc0530a89 0xb4402084c8806b 0x15d416685270586) (w 0x4c431680a90afa 0x18b4057857b0a66 0x2a42a44041806a 0x3442b9407f8a8e)))))) (q (q (q (q (q (w 0x17b40f283690bae 0x2ee032807f0532 0x145c2a0806500ed 0xcc203bc5330176) (w 0x18ec1ea8611003a 0x2ee0f38298803b 0x10405780770069 0x10429987008083)) (q (w 0xe2400e4035806a 0x14c01a401d86d2 0x156c33d853c806b 0x1de3a584b28083) (w 0x86c03b406f80de 0x23c1aa820b000e 0xc4c15681e30a7a 0xd429981310a76))) (q (q (w 0x24055407780a6 0x14cc38140098c5a 0x151203bc0770157 0x1dc01a85630cf6) (w 0x12c267403580a6 0x374190800680ef 0xb3c28940af8dce 0x62c01c40bd8a0e)) (q (w 0xd412082ab0e06 0x140a01cc3e70556 0x179c25940bd817a 0x2f429d8185021e) (w 0xd4299803900a6 0x14c05d807e8073 0x15f40c4801d0ae6 0x100431680a90a2a)))) (q (q (q (w 0x14cc05e401d806a 0xb3c0d8854880ff 0x1fc2998185056a 0x7601c8035003a) (w 0x7413c82ab03e9 0xe62de8510803b 0x18342bc87510525 0x5e426d82370756)) (q (w 0xdfc0c5874103ba 0x15bc047856f0d4a 0x1dc01a85110072 0x43c0394039803a) (w 0xd428882ed0ac6 0x158c2c582d7099e 0x1a203fc01d0072 0x1d1c015817700c6))) (q (q (w 0xa82002c00500ea 0x2b404e83d9004a 0x3a2012c1af0c62 0xbc1c881e1013e) (w 0x10a41fe83a7046e 0x61c01281af0c62 0x7c013402581ae 0x140c0802d0086)) (q (w 0x9bc25c80750232 0xb8c0e4830d04ca 0x133c01a8511004a 0x151403f858d05ae) (w 0x158c01c858b059e 0xbdc0e34005803a 0x1c5c03b401d85e6 0x7e00280350a22))))) (q (q (q (q (w 0x9dc18d80790155 0xab40f1820b000e 0x1422012c01f000a 0x904316850b0176) (w 0x1400f8313004a 0x1c435f4005806a 0x186c34d401f8616 0x1b5c25c82910c66)) (q (w 0x142fc858d035e 0x162a012c5630a22 0x17e42c68061003e 0x158c03b8025000a) (w 0xd0413f8104804b 0x9e0278431011e 0x2ba015c01d0c3d 0xea00ec2a9003a))) (q (q (w 0x2ca012c0250cf6 0x92016c0a301da 0x14c29e402f8a66 0x14c2fc8548806b) (w 0x1c0201cc005005e 0x14cc13c80530e2e 0x90201dc0250072 0x9401d80438a66)) (q (w 0x109c36981f68077 0xa5c1fb872b0356 0x43c01384b280c3 0x14c38185170a7a) (w 0x18431282b50102 0x10c012803b005e 0x7ec1404027804a 0x178415a403b832a)))) (q (q (q (w 0xee0ca803b0502 0x14c025806f0981 0x1ad41a78035011e 0xbc01d8279055a) (w 0x9c00280250072 0xd600f8546805f 0xd201bc533006d 0xbc299803700a6)) (q (w 0x160028025004e 0x14cc002862704f1 0x962aa8005804a 0xf2a013c0470aad) (w 0x12c26186ed021e 0xbe0028505007e 0x14e4017862b0a95 0x16a017c025000a))) (q (q (w 0x50428d855105a6 0x140128027005e 0x94013802f003e 0x9d42a6401f800a) (w 0x59415783e306d2 0x7c2a5802f004e 0x14c00280250a72 0x26a00fc033000b)) (q (w 0x794350821704a6 0xd8c029853b0d22 0x96002854b0d46 0x10c2013c0310a09) (w 0xbe22c8443011a 0x142a013c0270aad 0x13a428540338032 0xd62bd81cb0062))))))) (q (q (q (q (q (q (w 0xde2be80030a9d 0xe62c780030aad 0x1435186a50065 0xe2402584c90aea) (w 0xeac2ef85d88067 0x77426d8179000e 0xec095850a8077 0x15a41b583410202)) (q (w 0xf8402584c90066 0xce2ba80050d46 0xce01980350ab9 0x1a8405082010695) (w 0x19e404381e50162 0xd61b18389049a 0x1d4400383a50525 0x136c0c581790e82))) (q (q (w 0x1e263850903ba 0x1a8c1b1804f0aa5 0x1c01dc005011e 0x640258005006a) (w 0xd8c01a80b70d46 0x1e0198025000a 0x153201fc0350009 0x1c01f80438076)) (q (w 0x14c02040078066 0x1401a803b060a 0xfc02f8042807f 0x17e2003c033000e) (w 0xacc129826d08de 0x7943a686a1042e 0xc7c1b281cf0466 0x15ec2c186a302de)))) (q (q (q (w 0x159400f828d0096 0x141b180070aae 0xce01d8570803f 0x155a00fc007003e) (w 0x7c01982b50056 0xec2b94007800e 0xe401b8003006a 0x130a00fc005000e)) (q (w 0x7c2ac804b039a 0x140038039006e 0x95c07b827a800f 0x8c2978593058a) (w 0xfb417685f90bb2 0x1a1407a80b2803f 0x1a8c00f402387da 0x7e0038025000a))) (q (q (w 0x9600281350a09 0x143518363005d 0x46c0d1814c805f 0x1ac02c802f02ba) (w 0xc7c1b283250c66 0x8c0b683ed0a7a 0xd8c029853f0a06 0x140c03c803b000a)) (q (w 0x94029867b0e06 0x7e040801f000e 0x9140cd803b03b5 0x5942ea81bd0b3a) (w 0x1a8c0b68023003e 0x1400383ed06c6 0x14540018504803f 0x14d42c380548047))))) (q (q (q (q (w 0x9600280c30006 0x134c03c80990501 0xc01285670096 0x7c00380230186) (w 0xc2b3401f800a 0x13dc11340258a96 0x7c0dc81650d46 0x2a003c007000a)) (q (w 0x1e404c400b84ee 0x146c0018534803f 0xd0c15d833a805f 0x46c00081a30ac2) (w 0x1d54178400187ea 0xd9c350823b0ac2 0x13c02986fb0002 0xd5c3518081005a))) (q (q (w 0x1a8c37d4001800a 0x1062019c04f000a 0x97419e841b00e2 0x1d540968475079a) (w 0x2d4058860d019a 0x14c0008089075a 0x141ab86a3009e 0x8c00d80388003)) (q (w 0x1406180030a92 0x159c02a801b80a6 0xc2698549003e 0x14c35180c30046) (w 0x14000820f0096 0x14dc08180b2803f 0x1435183570066 0x55c0bd4033809e)))) (q (q (q (w 0x13c351801f0066 0x7e0028001041e 0x33400d86f50259 0x2241d680b5020e) (w 0x1c1ab8001003e 0x4c2344001800a 0x1613186650842 0x152a003c16f05b9)) (q (w 0xc42b34013804e 0x4e01c80130006 0x6e2b980030a99 0x7e2628031097d) (w 0x8a013c3590059 0xc26140138026 0xa42a4403189a6 0x409284128067))) (q (q (w 0x160c2988018806f 0x19ec2ab40198072 0x144a00cc0190aca 0x6600080190266) (w 0xe24003812f0499 0xddc0df40078002 0x1a8c00285bb0e92 0x20401e4005833e)) (q (w 0x123c19e80b88077 0x4032812508da 0x12fc02482de807b 0x1a440f286a1007a) (w 0xd8c351828d05da 0xf601a83890a16 0xf201fc0010779 0x6401f80810076)))))) (q (q (q (q (q (w 0x4940d480308077 0x8c08f813702aa 0x20401f803b040a 0x1a8c0018019051a) (w 0x180c197403b8002 0xeac043832d042e 0x1b409b81e50e9a 0xd8c09286910e6a)) (q (w 0xf600080e50712 0x1242dd80bf0df5 0x159c351803d098a 0x408f801d0006) (w 0xf41de8506807b 0xd42b3855d004e 0xc01d8081003a 0xda013c0010032))) (q (q (w 0x1600284c30b32 0x154400283bd0a09 0x9c15880190712 0x16000830507c2) (w 0x9c00285a50ab1 0x17c2a540058032 0x1600c8027000a 0x47c12f800904a9)) (q (w 0x4002858b0556 0x6600e85628013 0x1cc13281130781 0x1b41d582ed0bb2) (w 0x7cc19683fb046e 0xdc39a8097026e 0x16341c481250d22 0x1408f800900ce)))) (q (q (q (w 0x174163401d8002 0x12417681a10616 0x16342bc801d099e 0x15fc0048067000e) (w 0x400285110a5a 0x65400480050032 0x1c01f8008800f 0x1631280050aaa)) (q (w 0xa2c11f8083042d 0xd8c1f6837b01aa 0x2600080c4800f 0x2e400b833d0d41) (w 0x661b183ff008a 0x85418582e5000d 0xcf41ff401d86c6 0x5405c86a1014a))) (q (q (w 0x11042288057002e 0x5040cf811d08b2 0x141a00ac0010102 0x1414285867b0032) (w 0x29c002828d002a 0x1a8c10980650102 0x8401240178002 0x84c01186a30102)) (q (w 0x660008017000a 0x6cc0a180a10011 0x5c00c867b0ab2 0x47c04b8065051a) (w 0xc2004c0010d46 0x1a8c040807d002a 0x3e0078158802f 0x66000811f097e))))) (q (q (q (q (w 0xb5c00e81330045 0x7600086a30646 0x47c015800f0a0d 0x57c13540218002) (w 0x116421c85610d06 0x12425a843101a6 0xfb410a820700f6 0x30c2a58505005a)) (q (w 0x1400e80210a9e 0x6400086a3014e 0xa340408009002e 0x4f41154005800a) (w 0xd8c00240098b3a 0x40dc81b6800b 0x5c0078510802f 0x18940008005023e))) (q (q (w 0x101436f8408800b 0x660008136801f 0xc2200ec001023d 0x418b40218002) (w 0xae0008454804f 0x832016c001053d 0x400840318002 0xd600083468023)) (q (w 0xd2201bc001096d 0x43a9403b8002 0xfe0008350807b 0xb2a020c001014d) (w 0x409940438002 0x11e0008094808b 0x25a025c00100cd 0xb6400340018002)))) (q (q (q (w 0xb240074007843a 0x1512007c49f0446 0x942b140338066 0x15540148558809f) (w 0x8e011851080a7 0x11d4058825b0389 0x16ec21c80870df6 0xc8c0248019033e)) (q (w 0x152428b8081003a 0x10429f83590096 0x21400280350982 0x142a3804b0a92) (w 0x6431285448033 0x5ac00a4019800a 0x67c19181410012 0x10429f8359023a))) (q (q (w 0x142a280190066 0x12c2c640098c4a 0x75435040158b16 0xdc1cc82ef067a) (w 0xe0c22481c508fa 0xc8c0d083810762 0x2402883590102 0xf3c02085310af6)) (q (w 0x2401a87188033 0x1c7200cc0190b16 0x140148039006a 0x6400a80190012) (w 0x504040837c802b 0x2400cc19f023a 0xdc01581d8806f 0x4740a0819f08b2)))))))) (q (q (q (q (q (w 0x37c0e0402b8102 0x504114845b0506 0xac0408009005e 0x1c3c1c7402b802a) (w 0xac02085790a5a 0x2400a82d9020e 0x16740ad837c805f 0x2040818107005e)) (q (w 0xac00a852d0012 0x382017c1a10382 0x2041678681020e 0xac00a85630a5a) (w 0x5404080fb0012 0x56015852d0012 0x7ac00e80010e31 0xbc2c68009002a))) (q (q (w 0xeea000c6250056 0x155c040851b00be 0x146c00c40098002 0x2400280010a72) (w 0x1894000800500a6 0x1402285028003 0xe641df40058002 0x1be422d84bf08fe)) (q (w 0xbb43338389085a 0x427f85070a26 0x11400080410a16 0xa1c28340098102) (w 0x140008009008a 0xd4026801e8013 0x3a00ac3050002 0xc8c10a80070e26)))) (q (q (q (w 0x5428983ed06b2 0x10402284ff0a16 0x1442003c0810002 0x140048007008a) (w 0x11401140058002 0x631280050002 0x105c01d40058022 0x2638c8544800f)) (q (w 0x3e00380050acd 0x400880070049 0x158c299854a802b 0x14ea00ac015000a) (w 0x5600080150022 0x1524003867b0ab1 0x1bea00cc007002a 0x153c18e84e10122))) (q (q (w 0x6c045820f03ae 0x6e003800106c6 0x1ab4261869d0969 0xc21481970d9e) (w 0x92437280b2803f 0x185c0a186dd0142 0x32011c3a1003a 0x65c0d981c10202)) (q (w 0x2c00f80930046 0xa0c00d83a1047a 0xfc01c83630006 0x2e00380150032) (w 0x18ac00582d50aa9 0x14e2005c0150032 0x2c006c0330c4e 0x30a005c007002a))))) (q (q (q (q (w 0x1442001c0070006 0x3431580030042 0x1c00a800b0032 0x1c008804e8007) (w 0xa34001400b8002 0x12243568270801b 0x22c0d684310452 0x14436181e9087a)) (q (w 0x16341af800b060a 0x161c29a85730a2a 0x2e00080070006 0x7a401e80430b15) (w 0xa42b1856f06c2 0x2c000800d0006 0x11c0ff82a2802b 0xbe4079842704ee))) (q (q (w 0x12e200cc001001a 0x640cb86ad0d3a 0xa428881eb0012 0x34005801505f2) (w 0x1c00680528013 0x189c2b340098012 0x160048007000a 0xb4382801d004d)) (q (w 0x1600080050012 0xc00281830a99 0xa42b740058002 0x1c000800d0ae6) (w 0x10cc0d683b88013 0x4400986a70a32 0x161c29a858d06be 0x400380030012)))) (q (q (w 0xe0028021002e 0xc000802d0061 0x5c061800f000a 0x189c0014001800e) (w 0x1c06140018002 0x170002 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u79 := (R u15 Z724 15)
  have u84 := (R u20 Z989 20)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u11 := (R (R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44) u140 140)
  have u10 := (R (R (R (R (R u12 (R Z591 u4 4) 12) u16 16) u28 28) u44 44) u140 140)
  have u9 := (R u11 (R u10 (R u1 Z408 1) 10) 11)
  have u74 := (R u10 Z459 10)
  have u75 := (R u11 Z512 11)
  have u3 := (R u15 (R u12 (R u11 Z517 11) 12) 15)
  have u43 := (R u15 (R u12 (R u11 Z519 11) 12) 15)
  have good : Claims4 f s2756115 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z1765,Z3158,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2070 57),Z3666,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1182,(R Z2430 u79 79),Z4066,Z1182⟩,⟨Z1537,Z2770,Z4157,Z1537⟩⟩,⟨⟨(R u65 Z118 65),(R u37 Z1880 37),Z3253,(R u65 Z118 65)⟩,⟨Z936,(R Z2217 u123 123),Z3818,Z936⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2537 u81 81),Z4086,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u15 Z1563 15),(R u120 Z2837 120),(R u15 Z1563 15),(R u15 Z1563 15)⟩⟩,⟨⟨Z402,(R u37 Z1910 37),Z3415,Z402⟩,⟨(R u85 Z1064 85),(R Z2325 u110 110),Z3950,(R u85 Z1064 85)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R (R Z2616 u59 59) u179 179),Z4118,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩,⟨(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u120 Z2908 120),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R Z665 u69 69) u79 79),(R u101 Z1985 101),Z3545,(R (R Z665 u69 69) u79 79)⟩,⟨(R u85 Z1108 85),Z2354,Z4013,(R u85 Z1108 85)⟩,⟨Z1511,(R u36 (R u20 Z2663 20) 36),Z4136,Z1511⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3052,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1811,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u65 Z25 65)⟩,⟨(R u20 Z894 20),(R u121 Z2102 121),Z3691,(R u20 Z894 20)⟩,⟨(R u20 Z1194 20),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4071,(R u20 Z1194 20)⟩,⟨Z1541,(R u120 Z2790 120),Z4161,Z1541⟩⟩,⟨⟨(R Z270 u5 5),(R u101 Z1891 101),(R (R Z3262 u123 123) u128 128),(R Z270 u5 5)⟩,⟨(R u91 Z982 91),Z2250,Z3854,(R u91 Z982 91)⟩,⟨(R u10 Z1296 10),(R (R Z2565 u58 58) u178 178),Z4090,(R u10 Z1296 10)⟩,⟨(R u91 Z1580 91),(R u120 Z2841 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),(R u101 Z1937 101),Z3495,(R u12 (R u10 Z470 10) 12)⟩,⟨Z1076,Z2335,Z3954,Z1076⟩,⟨(R u21 Z1455 21),(R Z2642 u123 123),Z4123,(R u21 Z1455 21)⟩,⟨Z1640,(R u57 Z2923 57),Z1640,Z1640⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R u36 Z2018 36),Z3559,(R (R Z719 u74 74) u110 110)⟩,⟨Z1128,Z2390,Z4037,Z1128⟩,⟨Z1515,(R u120 Z2684 120),Z4141,Z1515⟩,⟨(R u36 Z1726 36),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R Z3207 u110 110) u122 122) u128 128),Z35⟩,⟨(R u20 Z899 20),(R u10 Z2135 10),Z3746,(R u20 Z899 20)⟩,⟨(R u120 Z1217 120),Z2470,Z4076,(R u120 Z1217 120)⟩,⟨Z1545,(R u120 Z2795 120),Z1545,Z1545⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1896 101),Z3321,(R Z296 u69 69)⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u148 148),(R (R Z2274 u76 76) u100 100),Z3903,(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u148 148)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2588 u122 122),Z4099,(R (R Z1336 u92 92) u122 122)⟩,⟨Z1588,Z2858,Z1588,Z1588⟩⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z1958,Z3501,(R u12 (R u10 Z474 10) 12)⟩,⟨(R u21 Z1081 21),Z2342,Z3959,(R u21 Z1081 21)⟩,⟨(R u85 Z1481 85),Z2649,(R Z4127 u43 43),(R u85 Z1481 85)⟩,⟨(R (R Z1657 u92 92) u128 128),(R u57 Z2927 57),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩⟩,⟨⟨(R u15 (R u11 Z743 11) 15),(R Z2035 u56 56),Z3613,(R u15 (R u11 Z743 11) 15)⟩,⟨(R u21 Z1133 21),(R u15 Z2402 15),Z4042,(R u21 Z1133 21)⟩,⟨Z1521,(R u37 (R u21 Z2716 21) 37),Z4146,Z1521⟩,⟨Z1737,(R u57 Z3112 57),Z1737,Z1737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 Z1873 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u65 Z67 65)⟩,⟨Z928,(R (R Z2167 u74 74) u122 122),Z3811,Z928⟩,⟨(R u120 Z1228 120),(R Z2486 u128 128),Z4082,(R u120 Z1228 120)⟩,⟨(R u15 Z1556 15),Z2823,(R u15 Z1556 15),(R u15 Z1556 15)⟩⟩,⟨⟨Z336,Z1905,Z3327,Z336⟩,⟨(R u21 Z1049 21),(R u37 Z2284 37),Z3915,(R u21 Z1049 21)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),Z2594,(R Z4114 u43 43),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨Z1606,(R u120 Z2897 120),Z1606,Z1606⟩⟩,⟨⟨Z618,(R u37 Z1962 37),Z3521,Z618⟩,⟨(R u85 Z1104 85),Z2346,Z3995,(R u85 Z1104 85)⟩,⟨Z1503,(R u20 Z2656 20),(R Z4132 u43 43),Z1503⟩,⟨(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z819,Z2052,Z3645,Z819⟩,⟨(R u85 Z1156 85),Z2414,Z4047,(R u85 Z1156 85)⟩,⟨Z1530,(R u101 (R u85 Z2742 85) 101),Z4151,Z1530⟩,⟨Z1758,(R u121 Z3137 121),Z1758,Z1758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1791 u3 3) u43 43),Z3178,(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z2086 u9 9) u43 43),Z3668,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u20 Z1187 20),(R Z2432 u79 79),Z4068,(R u20 Z1187 20)⟩,⟨Z1538,Z2771,Z4158,Z1538⟩⟩,⟨⟨(R u65 Z127 65),(R u37 (R Z1888 u5 5) 37),(R (R Z3258 u123 123) u128 128),(R u65 Z127 65)⟩,⟨(R u20 Z943 20),(R (R Z2219 u75 75) u123 123),Z3820,(R u20 Z943 20)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2541,Z4087,(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u15 Z1569 15),(R u120 Z2838 120),(R u15 Z1569 15),(R u15 Z1569 15)⟩⟩,⟨⟨Z403,(R u37 Z1911 37),Z3417,Z403⟩,⟨(R u85 Z1066 85),Z2330,(R Z3951 u43 43),(R u85 Z1066 85)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2617 u179 179),Z4119,(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R u120 Z2909 120) u128 128),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160)⟩⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z2009,Z3546,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1109 85),Z2382,Z4015,(R u85 Z1109 85)⟩,⟨Z1512,(R u36 (R u20 Z2667 20) 36),Z4138,Z1512⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1814 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u65 Z27 65)⟩,⟨(R u20 Z896 20),(R u121 Z2106 121),Z3697,(R u20 Z896 20)⟩,⟨(R u20 Z1199 20),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4072,(R u20 Z1199 20)⟩,⟨Z1542,(R u120 Z2792 120),Z4165,Z1542⟩⟩,⟨⟨Z284,(R u101 Z1892 101),Z3317,Z284⟩,⟨(R (R Z985 u81 81) u84 84),Z2252,Z3866,(R (R Z985 u81 81) u84 84)⟩,⟨(R u10 Z1305 10),(R (R Z2567 u58 58) u178 178),Z4092,(R u10 Z1305 10)⟩,⟨Z1583,(R u120 Z2842 120),Z1583,Z1583⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),(R u101 Z1938 101),Z3496,(R u12 (R u10 Z471 10) 12)⟩,⟨(R u21 Z1077 21),Z2339,Z3955,(R u21 Z1077 21)⟩,⟨(R u21 Z1458 21),(R Z2644 u123 123),(R Z4124 u43 43),(R u21 Z1458 21)⟩,⟨(R (R Z1654 u92 92) u128 128),(R u57 Z2924 57),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z2020,Z3598,(R (R Z720 u74 74) u110 110)⟩,⟨Z1129,(R u15 Z2391 15),Z4039,Z1129⟩,⟨Z1516,(R (R Z2697 u84 84) u100 100),Z4142,Z1516⟩,⟨(R u36 Z1727 36),Z3105,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u164 164),(R (R Z3209 u110 110) u122 122),(R u10 (R u1 Z40 1) 10)⟩,⟨Z908,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3747,Z908⟩,⟨(R u120 Z1218 120),(R (R Z2482 u110 110) u128 128),Z4077,(R u120 Z1218 120)⟩,⟨Z1546,Z2796,Z1546,Z1546⟩⟩,⟨⟨(R Z298 u69 69),(R u101 Z1898 101),Z3322,(R Z298 u69 69)⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u148 148),Z2276,Z3907,(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u148 148)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z2589 u122 122),Z4100,(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u91 Z1592 91),(R u120 Z2886 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u12 (R u10 Z475 10) 12),(R u37 Z1959 37),Z3506,(R u12 (R u10 Z475 10) 12)⟩,⟨(R u21 Z1083 21),Z2343,Z3960,(R u21 Z1083 21)⟩,⟨(R u85 Z1487 85),(R u36 Z2650 36),(R Z4128 u43 43),(R u85 Z1487 85)⟩,⟨(R (R Z1658 u92 92) u128 128),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u120 Z2045 120),Z3632,(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨(R u21 Z1140 21),Z2409,Z4043,(R u21 Z1140 21)⟩,⟨Z1525,(R u37 (R u21 Z2719 21) 37),Z4147,Z1525⟩,⟨Z1755,(R u57 Z3117 57),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1874 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u65 Z68 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R (R Z2168 u74 74) u110 110) u122 122),Z3813,(R (R Z930 u81 81) u84 84)⟩,⟨(R u57 Z1242 57),(R (R Z2487 u110 110) u128 128),(R Z4083 u43 43),(R u57 Z1242 57)⟩,⟨Z1557,Z2824,Z1557,Z1557⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u37 Z1906 37),Z3328,(R (R Z352 u69 69) u79 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2287 37),Z3916,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2606,Z4115,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩,⟨Z1608,(R u120 Z2904 120),Z1608,Z1608⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R u37 Z1969 37),Z3522,(R (R Z643 u5 5) u9 9)⟩,⟨(R u85 Z1105 85),Z2348,(R Z3997 u43 43),(R u85 Z1105 85)⟩,⟨Z1504,(R u36 (R u20 Z2657 20) 36),Z4133,Z1504⟩,⟨(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z823,(R u120 Z2053 120),Z3661,Z823⟩,⟨(R u85 Z1157 85),Z2416,Z4048,(R u85 Z1157 85)⟩,⟨Z1532,(R u101 (R u85 Z2745 85) 101),Z4152,Z1532⟩,⟨(R Z1760 u100 100),(R u121 Z3138 121),(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1808,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2093 121),Z3670,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u20 Z1188 20),Z2435,(R Z4069 u43 43),(R u20 Z1188 20)⟩,⟨Z1539,(R Z2776 u56 56),Z4159,Z1539⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1889 101),(R (R Z3259 u123 123) u128 128),(R u65 Z130 65)⟩,⟨(R (R Z962 u3 3) u27 27),(R (R Z2220 u75 75) u123 123),Z3823,(R (R Z962 u3 3) u27 27)⟩,⟨Z1288,(R (R Z2562 u58 58) u178 178),Z4088,Z1288⟩,⟨(R u15 Z1573 15),(R u120 Z2839 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩⟩,⟨⟨Z405,(R u37 Z1913 37),Z3418,Z405⟩,⟨(R u85 Z1068 85),Z2332,Z3952,(R u85 Z1068 85)⟩,⟨Z1447,Z2630,Z4121,Z1447⟩,⟨Z1634,(R (R u120 Z2910 120) u128 128),Z1634,Z1634⟩⟩,⟨⟨Z671,Z2011,Z3547,Z671⟩,⟨(R u85 Z1111 85),Z2385,Z4035,(R u85 Z1111 85)⟩,⟨Z1513,(R u120 Z2674 120),Z4139,Z1513⟩,⟨Z1712,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1815 u100 100),(R (R (R Z3205 u110 110) u122 122) u128 128),(R u65 Z32 65)⟩,⟨(R u20 Z897 20),Z2117,Z3703,(R u20 Z897 20)⟩,⟨(R Z1206 u56 56),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4073,(R Z1206 u56 56)⟩,⟨Z1543,(R u120 Z2793 120),Z4166,Z1543⟩⟩,⟨⟨Z288,(R u101 Z1894 101),Z3318,Z288⟩,⟨(R u20 Z990 20),Z2255,Z3868,(R u20 Z990 20)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2583,Z4097,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u91 Z1584 91),Z2849,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),(R u101 Z1941 101),Z3498,(R u12 (R u10 Z472 10) 12)⟩,⟨(R u21 Z1078 21),Z2340,Z3956,(R u21 Z1078 21)⟩,⟨(R Z1470 u157 157),(R Z2646 u123 123),(R Z4125 u43 43),(R Z1470 u157 157)⟩,⟨(R (R Z1655 u92 92) u128 128),(R u57 Z2925 57),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R u36 Z2022 36),Z3602,(R (R Z722 u74 74) u110 110)⟩,⟨(R u21 Z1130 21),(R u15 Z2392 15),(R Z4040 u43 43),(R u21 Z1130 21)⟩,⟨Z1518,Z2700,Z4143,Z1518⟩,⟨(R u36 Z1728 36),(R u57 Z3106 57),(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u164 164),(R (R (R Z3210 u110 110) u122 122) u128 128),(R u10 (R u1 Z43 1) 10)⟩,⟨Z926,(R (R Z2164 u110 110) u122 122),Z3756,Z926⟩,⟨(R u120 Z1223 120),(R (R Z2484 u110 110) u128 128),Z4078,(R u120 Z1223 120)⟩,⟨Z1551,Z2798,Z1551,Z1551⟩⟩,⟨⟨(R u15 Z309 15),(R u101 Z1901 101),Z3323,(R u15 Z309 15)⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u148 148),(R u37 Z2278 37),(R Z3908 u43 43),(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u148 148)⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z2591 u122 122),Z4101,(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨(R u91 Z1597 91),(R u120 Z2889 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R u10 Z478 10),(R u37 Z1960 37),Z3517,(R u10 Z478 10)⟩,⟨(R u21 Z1085 21),Z2344,Z3987,(R u21 Z1085 21)⟩,⟨Z1500,(R u20 Z2651 20),(R Z4130 u43 43),Z1500⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z817,Z2046,Z3641,Z817⟩,⟨(R u21 Z1142 21),Z2411,Z4044,(R u21 Z1142 21)⟩,⟨Z1527,(R u37 (R u21 Z2720 21) 37),Z4148,Z1527⟩,⟨Z1756,(R u57 Z3118 57),Z1756,Z1756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1875 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u65 Z71 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3816,(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1256 u9 9) u27 27),(R u57 Z2490 57),(R Z4084 u43 43),(R (R Z1256 u9 9) u27 27)⟩,⟨(R u15 Z1561 15),(R Z2829 u56 56),(R u15 Z1561 15),(R u15 Z1561 15)⟩⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u136 136),(R u37 Z1907 37),Z3375,(R (R (R Z375 u4 4) u16 16) u136 136)⟩,⟨(R u85 Z1060 85),(R u37 Z2291 37),Z3944,(R u85 Z1060 85)⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2613,Z4116,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R u120 Z2906 120) u128 128),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z654,(R u37 Z1970 37),Z3524,Z654⟩,⟨(R u85 Z1106 85),Z2349,Z4001,(R u85 Z1106 85)⟩,⟨Z1507,(R u36 Z2661 36),Z4134,Z1507⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z2944 121),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R (R Z825 u76 76) u79 79),(R u120 Z2057 120),Z3663,(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1166 85),Z2420,Z4049,(R u85 Z1166 85)⟩,⟨Z1533,(R u101 (R u85 Z2746 85) 101),Z4153,Z1533⟩,⟨(R Z1761 u100 100),(R u121 Z3143 121),(R Z1761 u100 100),(R Z1761 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1810,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u65 Z23 65)⟩,⟨Z883,(R u121 Z2096 121),Z3689,Z883⟩,⟨(R u20 Z1193 20),Z2437,Z4070,(R u20 Z1193 20)⟩,⟨Z1540,(R Z2777 u56 56),Z4160,Z1540⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u101 Z1890 101),(R (R Z3260 u123 123) u128 128),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u91 Z980 91),(R (R Z2222 u75 75) u123 123),Z3825,(R u91 Z980 91)⟩,⟨(R u10 Z1294 10),(R (R Z2563 u58 58) u178 178),Z4089,(R u10 Z1294 10)⟩,⟨(R Z1575 u27 27),(R u120 Z2840 120),(R Z1575 u27 27),(R Z1575 u27 27)⟩⟩,⟨⟨(R u65 Z449 65),(R u101 Z1934 101),Z3447,(R u65 Z449 65)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2333,Z3953,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R u21 Z1449 21),(R Z2641 u123 123),Z4122,(R u21 Z1449 21)⟩,⟨Z1635,(R (R u120 Z2911 120) u128 128),Z1635,Z1635⟩⟩,⟨⟨(R (R Z695 u16 16) u142 142),(R u36 Z2016 36),Z3557,(R (R Z695 u16 16) u142 142)⟩,⟨(R u85 Z1112 85),(R u15 Z2386 15),Z4036,(R u85 Z1112 85)⟩,⟨Z1514,(R u120 Z2678 120),Z4140,Z1514⟩,⟨(R u36 Z1723 36),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u36 Z1819 36),(R (R Z3206 u122 122) u128 128),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u20 Z898 20),(R u10 Z2124 10),Z3742,(R u20 Z898 20)⟩,⟨Z1216,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z4074,Z1216⟩,⟨Z1544,(R u120 Z2794 120),Z4167,Z1544⟩⟩,⟨⟨Z293,(R u101 Z1895 101),Z3319,Z293⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z2261,Z3901,(R (R (R u20 Z1011 20) u28 28) u148 148)⟩,⟨Z1319,Z2586,Z4098,Z1319⟩,⟨(R u91 Z1586 91),Z2850,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R Z1957 u110 110),Z3500,(R u12 (R u10 Z473 10) 12)⟩,⟨(R u21 Z1080 21),Z2341,Z3958,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),Z2647,(R Z4126 u43 43),(R u85 Z1475 85)⟩,⟨(R Z1656 u128 128),(R u57 Z2926 57),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R u36 Z2029 36),Z3610,(R (R Z723 u74 74) u110 110)⟩,⟨(R u21 Z1131 21),(R u15 Z2398 15),Z4041,(R u21 Z1131 21)⟩,⟨Z1520,(R u37 (R u21 Z2710 21) 37),Z4145,Z1520⟩,⟨Z1729,(R u57 Z3111 57),Z1729,Z1729⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u164 164),Z3211,(R u10 (R u1 Z44 1) 10)⟩,⟨Z927,(R (R (R Z2166 u74 74) u110 110) u122 122),Z3810,Z927⟩,⟨(R u120 Z1224 120),(R (R Z2485 u110 110) u128 128),Z4081,(R u120 Z1224 120)⟩,⟨Z1553,Z2806,Z1553,Z1553⟩⟩,⟨⟨Z333,(R u101 (R Z1904 u69 69) 101),Z3325,Z333⟩,⟨(R u21 Z1046 21),(R u37 Z2281 37),Z3913,(R u21 Z1046 21)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z2592 u122 122),Z4102,(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z1603 u79 79),(R u120 Z2892 120),(R Z1603 u79 79),(R Z1603 u79 79)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),(R u37 Z1961 37),Z3519,(R u10 (R Z484 u9 9) 10)⟩,⟨(R u85 Z1103 85),Z2345,Z3989,(R u85 Z1103 85)⟩,⟨Z1501,(R u36 Z2655 36),(R Z4131 u43 43),Z1501⟩,⟨(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z818,(R u120 Z2051 120),Z3644,Z818⟩,⟨(R u21 Z1144 21),Z2413,Z4045,(R u21 Z1144 21)⟩,⟨Z1529,(R u101 (R u85 Z2736 85) 101),Z4149,Z1529⟩,⟨Z1757,(R u121 Z3132 121),Z1757,Z1757⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u37 Z1879 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z115 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z2197,Z3817,(R (R Z933 u81 81) u84 84)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u121 Z2516 121),Z4085,(R u121 (R u91 Z1265 91) 121)⟩,⟨Z1562,(R Z2830 u56 56),Z1562,Z1562⟩⟩,⟨⟨Z401,(R u37 Z1908 37),Z3412,Z401⟩,⟨(R u85 Z1062 85),(R u101 Z2317 101),Z3946,(R u85 Z1062 85)⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),(R (R Z2615 u59 59) u179 179),Z4117,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R u120 Z2907 120) u128 128),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160)⟩⟩,⟨⟨Z663,(R u37 Z1972 37),Z3525,Z663⟩,⟨(R u85 Z1107 85),Z2351,Z4011,(R u85 Z1107 85)⟩,⟨Z1510,(R u20 Z2662 20),Z4135,Z1510⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z2059 u100 100),Z3665,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),Z2425,Z4065,(R u85 Z1168 85)⟩,⟨Z1536,Z2753,Z4156,Z1536⟩,⟨(R Z1762 u100 100),(R u121 Z3144 121),(R Z1762 u100 100),(R Z1762 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
