import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2751765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657945423896) (lf 57349) (lf 57349)) (lf 55528357404677) (lf 12027736546106405347334) (lf 130307497435301)) (node (node (lf 40134926082057) (lf 126455917625396) (lf 40134926082057) (lf 40134926082057)) (lf 1417379) (lf 15906513101) (lf 69826438291535)) (node (lf 29138736029715) (lf 12148170899) (lf 50583239802900) (lf 69827176415294)) (node (lf 119307817394325) (lf 4094074909) (lf 53332555817045) (lf 3211591))) (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 1646665) (lf 131407143297191)) (node (node (lf 110511187435657) (lf 125357748158536) (lf 110511187435657) (lf 110511187435657)) (lf 15906250925) (lf 16040730831) (lf 17248919729)) (node (lf 83418980732527781374738436) (lf 101716973625493) (lf 51682885550102) (lf 3211529)) (node (lf 120407060603027) (lf 8523341871) (lf 69825498701903) (lf 3195229))) (node (node (node (lf 13221601413) (lf 14362001443) (lf 13221601413) (lf 13221601413)) (lf 8486285992611741450374) (lf 128107668906181) (lf 16712016101)) (node (node (lf 113809185431687) (lf 14362173526) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 123709085573321) (lf 2056403)) (node (lf 117110136348821) (lf 12416622761) (lf 123709622509721) (lf 3309861)) (node (lf 720662262378037388) (lf 46734412161093) (lf 1843297) (lf 3244399))) (node (node (node (lf 11208417415) (lf 13087604776) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123428) (lf 1794253) (lf 1958123)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 3288670225) (lf 6107603027) (lf 8255135803)) (node (lf 14429659287) (lf 4228341811) (lf 9150593986187843240088) (lf 3227955)) (node (lf 1335331) (lf 125907840311429) (lf 6913040483) (lf 109960827043856)))) (node (node (node (node (lf 286727) (lf 10201423896) (lf 286727) (lf 286727)) (lf 88255274414894044026257412) (lf 113812943986823) (lf 1062975421309026468)) (node (node (lf 84122371432583) (lf 13423370312) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 1062963875027648652) (lf 13503584176538449985582)) (node (lf 46732801122323) (lf 1482805) (lf 119311307415701) (lf 2105569)) (node (lf 119307817394313) (lf 103916399665309) (lf 53332555767837) (lf 3162443))) (node (node (node (lf 4630585349) (lf 136349911810076) (lf 4630585349) (lf 4630585349)) (lf 10846892702916925472774) (lf 44535120437257) (lf 1071984270166769830)) (node (node (lf 7379454317793297612932) (lf 13422805064) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12684992653) (lf 16040845519) (lf 1071986469257216176)) (node (lf 117108257235091) (lf 828761849185206420) (lf 122609976631495) (lf 3244303)) (node (lf 119859250946194) (lf 4228358193) (lf 6376087639) (lf 3342685))) (node (node (node (lf 7231862348606289805445) (lf 15301640227) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663433) (lf 8560226109437932765320) (lf 136904835899561)) (node (node (lf 113261375774854) (lf 125359358771296) (lf 113261375774854) (lf 113261375774854)) (lf 12819226791) (lf 14027448465) (lf 1728691)) (node (lf 1237015) (lf 16711622825) (lf 123709622493385) (lf 3227943)) (node (lf 4228079639) (lf 55530236715013) (lf 6510329936) (lf 3252619))) (node (node (node (lf 1122313) (lf 123156577386536) (lf 1122313) (lf 1122313)) (lf 8560118009301034107016) (lf 1794243) (lf 1639370194860933196)) (node (node (lf 5570224147) (lf 1032299) (lf 5570224147) (lf 5570224147)) (lf 11879702673) (lf 14430150867) (lf 16846119099)) (node (lf 1253401) (lf 12685107379) (lf 6376104027) (lf 3195197)) (node (lf 811043) (lf 8412670170696942895236) (lf 1876069) (lf 125353990062096)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 127008023109831) (lf 56631493189671)) (node (node (lf 110511187370119) (lf 15302418532) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 7449747535) (lf 1076488969238724782)) (node (lf 29138736029701) (lf 33538661720085) (lf 117112082825364) (lf 3195139)) (node (lf 7969822186296669536392) (lf 12685058221) (lf 12839352759550854397980) (lf 3293515))) (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 127005338443943) (lf 43985364615176) (lf 128108608659657)) (node (node (lf 95118293082253) (lf 126458065109076) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 1712209) (lf 1007715)) (node (lf 86321931657349) (lf 12819308711) (lf 999917878962077846) (lf 3195157)) (node (lf 51129237020685) (lf 4161241136) (lf 8523604055) (lf 3342691))) (node (node (node (lf 4764803079) (lf 876579) (lf 4764803079) (lf 4764803079)) (lf 22542538801160) (lf 647245) (lf 15638012073)) (node (node (lf 97317584773257) (lf 136354475212896) (lf 97317584773257) (lf 97317584773257)) (lf 16040583343) (lf 123709085556881) (lf 140754200363224)) (node (lf 5838675991) (lf 136901614280857) (lf 119311307448473) (lf 3195179)) (node (lf 51681207468046) (lf 11953940561512800755716) (lf 141302345375905) (lf 3342715))) (node (node (node (lf 40134925950983) (lf 136350717116456) (lf 40134925950983) (lf 40134925950983)) (lf 876589) (lf 6241787981) (lf 15906676909)) (node (lf 12013707411) (lf 11879653521) (lf 14430134419) (lf 17181917420)) (node (lf 1677901832) (lf 16845889723) (lf 6376087635) (lf 3350935)) (node (lf 1859747) (lf 56630151028807) (lf 59380406698020) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 7896134315035445444742) (lf 56631426072614)) (node (node (lf 92919001325701) (lf 1597566) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 5302181903) (lf 17248919785)) (node (lf 46731190509573) (lf 32988905898004) (lf 52232641372183) (lf 3293443)) (node (lf 3959660571) (lf 1564735) (lf 6510338139) (lf 3244369))) (node (node (node (lf 11074084997) (lf 13422362659) (lf 11074084997) (lf 11074084997)) (lf 11745419399) (lf 128107132035271) (lf 15638257833)) (node (node (lf 1171471) (lf 14228111444) (lf 1171471) (lf 1171471)) (lf 4228243495) (lf 53331750395921) (lf 811059)) (node (lf 117108257235077) (lf 104465954128022) (lf 136903762043093) (lf 3326235)) (node (lf 88521223397525) (lf 1630403) (lf 123160269373654) (lf 3309933))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 101716168335497) (lf 876635) (lf 909419)) (node (node (lf 7674638256168252850316) (lf 15772450916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719377) (lf 14027399313) (lf 1153058409375531192)) (node (lf 10268893331) (lf 4228358203) (lf 136904298930329) (lf 3326251)) (node (lf 123705863905425) (lf 125908377215173) (lf 1153045214564843680) (lf 10939924496))) (node (node (node (lf 40134925950981) (lf 116560312827956) (lf 40134925950981) (lf 40134925950981)) (lf 483363) (lf 5167947789) (lf 15906676941)) (node (lf 14161240211) (lf 3557187603) (lf 51132995625029) (lf 17181802684)) (node (lf 88520954929289) (lf 1548349) (lf 16846151899) (lf 3260741)) (node (lf 29139809902597) (lf 56629748359175) (lf 130307497681061) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 123155503644696) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 12027736550504854511622) (lf 1062977070778040516)) (node (node (lf 79790579942186610048679940) (lf 12080472116) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1532077) (lf 15906480325) (lf 69826438291503)) (node (lf 46730922074131) (lf 1532083) (lf 46734747664404) (lf 69826371108926)) (node (lf 101715094446217) (lf 4094009373) (lf 53332555816989) (lf 3227975))) (node (node (node (lf 1089541) (lf 125354795368476) (lf 1089541) (lf 1089541)) (lf 56628003282983) (lf 44535120453701) (lf 1071984270166999238)) (node (node (lf 110512261177481) (lf 126457259802696) (lf 110512261177481) (lf 110512261177481)) (lf 12684992677) (lf 14966972615) (lf 17248690353)) (node (lf 83418980840616371454885892) (lf 103915996881045) (lf 119311441748167) (lf 3326217)) (node (lf 120409073885339) (lf 1040447) (lf 6510338127) (lf 3244381))) (node (node (node (lf 11074183301) (lf 14362632278) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 119310502109321) (lf 15638241481)) (node (node (lf 113811198713999) (lf 15772336214) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 14027448521) (lf 2056371)) (node (lf 117110136283269) (lf 12416622745) (lf 136903762043081) (lf 3326245)) (node (lf 846764701413228692) (lf 55530505183301) (lf 53332690051153) (lf 3285391))) (node (node (node (lf 13355901063) (lf 109962437656616) (lf 13355901063) (lf 13355901063)) (lf 8560081976655523119240) (lf 1695939) (lf 1925347)) (node (node (lf 5570207763) (lf 15436071014) (lf 5570207763) (lf 5570207763)) (lf 11215841098488869093392) (lf 5704933395) (lf 13946306040904549089338)) (node (lf 14429642899) (lf 8254906427) (lf 9150593986187843141784) (lf 3277107)) (node (lf 303139) (lf 125908377182341) (lf 13060772241828668530722) (lf 116557896908816)))) (node (node (node (node (lf 286739) (lf 15771828248) (lf 286739) (lf 286739)) (lf 99517413531813) (lf 127008023060679) (lf 1062977070777794724)) (node (node (lf 92918464454791) (lf 14228676692) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 1695823) (lf 16040911055)) (node (lf 15944596496389) (lf 33538661834789) (lf 118761551708356) (lf 17249018081)) (node (lf 6789122479188201341064) (lf 12685107381) (lf 53332555702301) (lf 3195211))) (node (node (node (lf 1409392645) (lf 10470015004) (lf 1409392645) (lf 1409392645)) (lf 10847144907794593103878) (lf 43985364631620) (lf 1071983720075411622)) (node (node (lf 9887797121270329483268) (lf 117661971955796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15906349229) (lf 14966972559) (lf 1153052362329948336)) (node (lf 99516339626131) (lf 846776247694688404) (lf 999917878962176198) (lf 3293455)) (node (lf 1286173) (lf 4161241136) (lf 8523604059) (lf 3318163))) (node (node (node (lf 1105927) (lf 15302156388) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 123709085556937) (lf 137454121795762)) (node (lf 1677910035) (lf 16711622809) (lf 136904298930389) (lf 3309863)) (node (lf 6375858199) (lf 55531042086981) (lf 6510313552) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 125355600674856) (lf 13745036271623) (lf 13745036271623)) (lf 385069) (lf 1053962173398220994) (lf 1639370194860736556)) (node (node (lf 3025491222364862709779) (lf 1925246) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 97318390276241) (lf 14698586323) (lf 17249034477)) (node (lf 13745439023113) (lf 12685107355) (lf 6241869907) (lf 3244349)) (node (lf 1351843) (lf 8412670172895966150788) (lf 55531981545509) (lf 126453501706256)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 118211393151111) (lf 61029808136231)) (node (node (lf 110512261111943) (lf 15436636262) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 5436465167) (lf 17248936173)) (node (lf 46730922074117) (lf 32988906012708) (lf 118761551593620) (lf 3227907)) (node (lf 7969822190145161576584) (lf 12685058205) (lf 1826911) (lf 3342667))) (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (lf 11342766215) (lf 119310502125765) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 14227955796) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 53331750412361) (lf 1007699)) (node (lf 99516339658901) (lf 12819308695) (lf 999917328870719638) (lf 3277077)) (node (lf 51131384569877) (lf 507952) (lf 8523604047) (lf 3178861))) (node (node (node (lf 2617434119) (lf 1925155) (lf 2617434119) (lf 2617434119)) (lf 26391030841352) (lf 876621) (lf 136904835670185)) (node (node (lf 6493974569610265067656) (lf 15033417824) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1450033) (lf 14027432081) (lf 140754200363192)) (node (lf 47830433718279) (lf 136901614182553) (lf 136903762026649) (lf 3244331)) (node (lf 88521223381137) (lf 11953940565911115702276) (lf 1153045214564909264) (lf 83572547584016))) (node (node (node (lf 13745036271621) (lf 11275321384) (lf 13745036271621) (lf 13745036271621)) (lf 385059) (lf 7315529805) (lf 1941709)) (node (lf 14161191059) (lf 797232803100295312) (lf 14698569875) (lf 140754267504828)) (node (lf 1677885448) (lf 12550824091) (lf 8255168603) (lf 3178821)) (node (lf 1351717) (lf 43435608825863) (lf 55531914428452) (lf 10200834072)))) (node (node (node (node (lf 1597575) (lf 109961632350236) (lf 1597575) (lf 1597575)) (lf 8412490009117514285188) (lf 8486430125394151096454) (lf 60480052314150)) (node (node (lf 110511187370117) (lf 116561655005256) (lf 110511187370117) (lf 110511187370117)) (lf 3984766962290204639244) (lf 7449862223) (lf 15906709713)) (node (lf 46732801187861) (lf 103915996995749) (lf 51682885648454) (lf 3326211)) (node (lf 6107144219) (lf 516155) (lf 53332690001999) (lf 3293521))) (node (node (node (lf 13221568645) (lf 13423108168) (lf 13221568645) (lf 13221568645)) (lf 15503581351) (lf 128107668906183) (lf 136904835915977)) (node (node (lf 1140973575) (lf 123159664394326) (lf 1140973575) (lf 1140973575)) (lf 3154436111) (lf 53331750363153) (lf 679987)) (node (lf 117110136316053) (lf 101167016493206) (lf 119311441764505) (lf 3178789)) (node (lf 103914654638235) (lf 1728707) (lf 123160269373646) (lf 3342701))) (node (node (node (lf 11208302727) (lf 1032227) (lf 11208302727) (lf 11208302727)) (lf 101716705222821) (lf 1486246157188972620) (lf 876643)) (node (node (lf 7674638256168252850312) (lf 136354743648356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703017) (lf 15101206673) (lf 2056315)) (node (lf 118207768879251) (lf 4094124083) (lf 136903761928345) (lf 3211569)) (node (lf 88521156264080) (lf 117111478853765) (lf 9445746397715736690848) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 117659824472116) (lf 22541666230281) (lf 22541666230281)) (lf 876603) (lf 7315628109) (lf 15906676909)) (node (lf 7748434236364146507923) (lf 11289668610479358230546) (lf 51132995624981) (lf 69826438225983)) (node (lf 101715631349911) (lf 4094124085) (lf 14967070875) (lf 3293509)) (node (lf 55528894308389) (lf 56630687948871) (lf 125909316706469) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 125354526933016) (lf 286725) (lf 286725)) (lf 88253503491431971867082756) (lf 118211393167559) (lf 1062977070778040484)) (node (node (lf 79791760533807327459983364) (lf 136351522422836) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433763) (lf 13758931085) (lf 69826438094895)) (node (lf 29139004465171) (lf 1466515) (lf 50583239688212) (lf 2105593)) (node (lf 119307280490633) (lf 33538661785629) (lf 51133398294557) (lf 3293511))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 56627600613383) (lf 40136939708425) (lf 1071984270166999206)) (node (node (lf 110512261243017) (lf 13422649416) (lf 110512261243017) (lf 110512261243017)) (lf 11611185293) (lf 16040714439) (lf 1153052362330144976)) (node (lf 86321931657363) (lf 846777897163571364) (lf 122610110881991) (lf 3195149)) (node (lf 102265051635858) (lf 8523341871) (lf 8523620447) (lf 3277149))) (node (node (node (lf 13221666949) (lf 15033172003) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 8560262142083443769540) (lf 15638241449)) (node (node (lf 95667176464518) (lf 136353804124246) (lf 95667176464518) (lf 95667176464518)) (lf 11879702671) (lf 15101206735) (lf 1859795)) (node (lf 6641530511650192507012) (lf 16711622837) (lf 119311441666201) (lf 3162407)) (node (lf 846763051944411276) (lf 55531042054213) (lf 53332622934096) (lf 3309935))) (node (node (node (lf 13356032135) (lf 116559507521576) (lf 13356032135) (lf 13356032135)) (lf 8560118005452542083208) (lf 1794255) (lf 2056427)) (node (node (lf 1812127763) (lf 16643981419) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 6107619411) (lf 2056411)) (node (lf 14429642887) (lf 4501284810151336230938) (lf 9150593986187708924056) (lf 3309875)) (node (lf 319523) (lf 7822338331541218279556) (lf 15504023779) (lf 117657408552976)))) (node (node (node (node (lf 1161947396767268868) (lf 136349643374616) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 125905692598437) (lf 118210990497927) (lf 1892455)) (node (node (lf 110510650499207) (lf 14362894422) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 5436465223) (lf 16040911023)) (node (lf 29139004497941) (lf 33538661834773) (lf 118761551708308) (lf 3162371)) (node (lf 7969714099905612644488) (lf 12685107357) (lf 51132995575837) (lf 3244363))) (node (node (node (lf 4630618117) (lf 11274616867) (lf 4630618117) (lf 4630618117)) (lf 11745435815) (lf 40136872591368) (lf 15638257893)) (node (node (lf 86321394720901) (lf 123159530176596) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 16040714383) (lf 1153052362061512880)) (node (lf 117108525670547) (lf 846777897163456660) (lf 999917878962176150) (lf 3326223)) (node (lf 33537051025429) (lf 4161241136) (lf 69825364418639) (lf 3162467))) (node (node (node (lf 1543577607) (lf 15435874339) (lf 1543577607) (lf 1543577607)) (lf 216195324652584968) (lf 8560262142083443769480) (lf 16712016073)) (node (node (lf 44533509398543) (lf 15033262176) (lf 44533509398543) (lf 44533509398543)) (lf 16040452263) (lf 14027432137) (lf 2039929)) (node (lf 47830433718291) (lf 101716973658265) (lf 123709622493337) (lf 3326247)) (node (lf 34086605471758) (lf 55531042021381) (lf 123710025113761) (lf 3219847))) (node (node (node (lf 22541666164743) (lf 126455112319016) (lf 22541666164743) (lf 22541666164743)) (lf 368675) (lf 1679437) (lf 1941733)) (node (node (lf 10134659219) (lf 16644030584) (lf 10134659219) (lf 10134659219)) (lf 11879686313) (lf 14295916691) (lf 17249034429)) (node (lf 1677901844) (lf 16845873339) (lf 8255152219) (lf 3277117)) (node (lf 1368227) (lf 1630279) (lf 59930162274341) (lf 136349106503696)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 125906229502117) (lf 127007486173319) (lf 60480052543558)) (node (node (lf 84122371432581) (lf 1597547) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 6375989319) (lf 16040960177)) (node (lf 46732801155093) (lf 32988906012692) (lf 1761367) (lf 3252619)) (node (lf 7969822190145161560200) (lf 12684992669) (lf 53332690034775) (lf 3178833))) (node (node (node (lf 9463472261) (lf 1597475) (lf 9463472261) (lf 9463472261)) (lf 15503532199) (lf 128106595147973) (lf 16712016103)) (node (node (lf 918828891648401540) (lf 15772319828) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228259887) (lf 53331750412305) (lf 1007667)) (node (lf 117108525703317) (lf 12416508055) (lf 123709622509781) (lf 3326229)) (node (lf 270231922305826828) (lf 491568) (lf 123710025195735) (lf 3195245))) (node (node (node (lf 4764917767) (lf 1335403) (lf 4764917767) (lf 4764917767)) (lf 26391030824968) (lf 745551) (lf 9150634525732254580904)) (node (node (lf 7674566190327676371080) (lf 126459138850916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719401) (lf 15101206729) (lf 140754200232120)) (node (lf 5838659603) (lf 1116994424494424216) (lf 136904298930377) (lf 3260715)) (node (lf 123705863938201) (lf 117111747322053) (lf 1013431976446263456) (lf 85771570872336))) (node (node (node (lf 22541666164741) (lf 13087703092) (lf 22541666164741) (lf 22541666164741)) (lf 483375) (lf 6241755205) (lf 1941677)) (node (lf 10403111059) (lf 1466419) (lf 8043744303020015894674) (lf 17181917372)) (node (lf 88520954929301) (lf 16845856923) (lf 4501428942933745877018) (lf 3195205)) (node (lf 29140078370853) (lf 56630687899719) (lf 486444291670442020) (lf 10939990040)))) (node (node (node (node (lf 1335443) (lf 116558702215196) (lf 1335443) (lf 1335443)) (lf 8412526037914533249156) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 110512261111941) (lf 117661166649416) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 14027448519) (lf 15906709681)) (node (lf 46732801122309) (lf 103916265447589) (lf 51682885648406) (lf 3350935)) (node (lf 10404369013426366930962) (lf 8523341883) (lf 69825498701911) (lf 3342673))) (node (node (node (lf 10000375941) (lf 14227767331) (lf 10000375941) (lf 10000375941)) (lf 127005338427527) (lf 119310502125705) (lf 136904835915945)) (node (node (lf 3154255887) (lf 125358687682646) (lf 3154255887) (lf 3154255887)) (lf 7449468967) (lf 12396576851988690042896) (lf 67076786634802)) (node (lf 99516339626117) (lf 104465954029718) (lf 123709622509769) (lf 3227941)) (node (lf 103914654638229) (lf 1859779) (lf 123160269340878) (lf 3162479))) (node (node (node (lf 13355786375) (lf 1335422) (lf 13355786375) (lf 13355786375)) (lf 128105521160357) (lf 1695949) (lf 1007723)) (node (node (lf 7674638256168252833928) (lf 15301853284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 1728595) (lf 8523833435)) (node (lf 10268893319) (lf 4094124059) (lf 9150593986187843240136) (lf 3244337)) (node (lf 123156108116112) (lf 125907571875973) (lf 1153045214162190496) (lf 98965710602256))) (node (node (node (lf 40133852274697) (lf 123157382692916) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380318609442) (lf 6241755149) (lf 15906480301)) (node (lf 1220629) (lf 1482931) (lf 51132995510293) (lf 69827176546398)) (node (lf 119307817394327) (lf 4094124061) (lf 14698569883) (lf 3342661)) (node (lf 55528088969221) (lf 56630687883271) (lf 130307766132933) (lf 109961363914776))))) (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 127007486189767) (lf 1044961022799544484)) (node (node (lf 79791760605864921497911300) (lf 12080627764) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532079) (lf 15906480269) (lf 13503516619794991923246)) (node (lf 46731190509587) (lf 12550824083) (lf 117112149942421) (lf 17249018081)) (node (lf 119309428007061) (lf 11658617006051033448476) (lf 53332555767885) (lf 3342663))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 56628003266567) (lf 44535120453641) (lf 1044962122311188646)) (node (node (lf 7379454313395251101828) (lf 136352864600136) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218149) (lf 13893165199) (lf 1153052362330144944)) (node (lf 99516071190675) (lf 846777897163571348) (lf 119311441649815) (lf 3326221)) (node (lf 119859250954395) (lf 12819316910) (lf 69825364451415) (lf 3293533))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 7969930299079227113608) (lf 136904835899593)) (node (node (lf 113261375783055) (lf 14362329174) (lf 113261375783055) (lf 113261375783055)) (lf 16040468655) (lf 123709085573265) (lf 1859763)) (node (lf 7822230220957683957892) (lf 12416524441) (lf 136903762043033) (lf 3211559)) (node (lf 846764701413179532) (lf 46734143692805) (lf 6510329948) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 117659019165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 1925327) (lf 1941613)) (node (node (lf 3422740499) (lf 16644923512) (lf 3422740499) (lf 3422740499)) (lf 11879702697) (lf 5839151123) (lf 2056379)) (node (lf 963853893275631750) (lf 12819341499) (lf 1794139) (lf 3178813)) (node (lf 417827) (lf 8412634141899923931268) (lf 8634112179769926238370) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 10201579544) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 127007083520135) (lf 61029808365639)) (node (node (lf 92919001325703) (lf 15033983072) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 6376005711) (lf 16040714415)) (node (lf 46731190542357) (lf 29140480991253) (lf 972894631594852500) (lf 3187075)) (node (lf 7969822190145161576596) (lf 103915996946589) (lf 12839366271999406604316) (lf 3260747))) (node (node (node (lf 2483200005) (lf 11275624488) (lf 2483200005) (lf 2483200005)) (lf 96218610196615) (lf 43985364631560) (lf 136904835916005)) (node (node (lf 112709673787525) (lf 125358553464916) (lf 112709673787525) (lf 112709673787525)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 1153051262549885104)) (node (lf 117110136283283) (lf 12416606375) (lf 972895731106496662) (lf 3178773)) (node (lf 51129237069845) (lf 507964) (lf 6376054863) (lf 3309923))) (node (node (node (lf 2617319431) (lf 15436374118) (lf 2617319431) (lf 2617319431)) (lf 26391030841380) (lf 8560262142083443753096) (lf 16712016041)) (node (node (lf 360314359609671692) (lf 15772418144) (lf 360314359609671692) (lf 360314359609671692)) (lf 12819226767) (lf 15101206733) (lf 141303956054201)) (node (lf 1677910023) (lf 136901614280873) (lf 136903762026697) (lf 3162411)) (node (lf 51678791516174) (lf 11953868503918762827780) (lf 123709622460577) (lf 3309947))) (node (node (node (lf 40133852209159) (lf 11275165736) (lf 40133852209159) (lf 40133852209159)) (lf 483373) (lf 5436448837) (lf 15906676941)) (node (lf 10403094675) (lf 11879686289) (lf 14698602707) (lf 17248919741)) (node (lf 13745371906056) (lf 12819325083) (lf 6241869851) (lf 3326269)) (node (lf 1466531) (lf 47834058006599) (lf 59380406698052) (lf 9664708624)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 127008023044231) (lf 60480052543526)) (node (node (lf 110510650499205) (lf 16644595832) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 7449731143) (lf 17248936113)) (node (lf 29139004465157) (lf 29140413874196) (lf 52232641470535) (lf 3260675)) (node (lf 1946378259) (lf 851282596235411612) (lf 69825498701915) (lf 3211601))) (node (node (node (lf 10000343173) (lf 1597603) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 119311039013063) (lf 15638257865)) (node (node (lf 918828892453707908) (lf 136353669906516) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449485359) (lf 53331750395977) (lf 811091)) (node (lf 99516071190661) (lf 104465954128038) (lf 119311441764553) (lf 3277083)) (node (lf 414364153013239820) (lf 1614019) (lf 123710025162959) (lf 3244397))) (node (node (node (lf 4765048839) (lf 1925283) (lf 4765048839) (lf 4765048839)) (lf 101716705222823) (lf 876623) (lf 893035)) (node (node (lf 7674638247921714299016) (lf 15301697636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941189333009) (lf 123709085524113) (lf 136904768684216)) (node (lf 5838659591) (lf 1531963) (lf 123709622395033) (lf 3309867)) (node (lf 123705863938193) (lf 125907840344261) (lf 1153045214564909216) (lf 9663963152))) (node (node (node (lf 40133852209157) (lf 109963242962996) (lf 40133852209157) (lf 40133852209157)) (lf 876591) (lf 7315497029) (lf 15906480301)) (node (lf 14161207443) (lf 3959857203) (lf 1744981) (lf 16779149500)) (node (lf 119307280507029) (lf 9224227824150620029082) (lf 14967070931) (lf 3227973)) (node (lf 55528357437477) (lf 47833655336967) (lf 59380406452260) (lf 92369177608216)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 8412526040113556504708) (lf 8486466157489704943750) (lf 127008828350631)) (node (node (lf 92919001391241) (lf 123158724870216) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 14966989007) (lf 17248919761)) (node (lf 83417800140907063963435012) (lf 103916265447573) (lf 47834259308566) (lf 3178761)) (node (lf 102814874558611) (lf 516143) (lf 6510338135) (lf 3178845))) (node (node (node (lf 11074117765) (lf 14228414548) (lf 11074117765) (lf 11074117765)) (lf 15503515783) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 9961593105863934074886) (lf 126458199326806) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449600047) (lf 12396644407632502292496) (lf 2056419)) (node (lf 117108525670533) (lf 104465551376534) (lf 136904298930391) (lf 3260709)) (node (lf 103914654638221) (lf 1613893) (lf 122610177982670) (lf 3211631))) (node (node (node (lf 11208351879) (lf 98967321215016) (lf 11208351879) (lf 11208351879)) (lf 6789194545579406164104) (lf 1679555) (lf 1941739)) (node (node (lf 1204243) (lf 15435915366) (lf 1204243) (lf 1204243)) (lf 3288702993) (lf 5839167571) (lf 8523833403)) (node (lf 118207768879239) (lf 8254890043) (lf 8265118743802991411352) (lf 3326257)) (node (lf 123156108083344) (lf 125908377247941) (lf 1859683) (lf 13087408144))) (node (node (node (lf 40134926016521) (lf 125356405981236) (lf 40134926016521) (lf 40134926016521)) (lf 1433773) (lf 14027432133) (lf 1957999)) (node (lf 15944596496403) (lf 12550840499) (lf 50583239802948) (lf 69827176546366)) (node (lf 101715631349909) (lf 4094074925) (lf 1126021967331868826) (lf 3162439)) (node (lf 55528894341157) (lf 12027664488512367419398) (lf 128108474179749) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146a371c65d0dc5 0x166c28d48ef87ea 0xde437b48f187f6 0x23d608a816c91e7) (w 0x147247bc2fd0671 0x1acc38048f989be 0x23f62cf852091f7 0x10b247fc1150629)) (q (w 0xfd4290490187ea 0x241624281c49207 0x1892483c2cd067d 0x30406b49098d8e) (w 0xf9a060c46b016e 0x142c286866d008a 0x242e27586e50de2 0x6e60dc80ef0349))) (q (q (w 0x7040e3836b0351 0x243635d851c8383 0x1bc4487c6c10a19 0x244e26f85009223) (w 0x24562db84050a61 0x50c48bc3db0a1d 0x246e0a888fc9233 0x185248ec66d10fd)) (q (w 0x156c44d491f8bc2 0x154445b49218aa6 0x1ffa490c921114e 0x248440687fd0a9e) (w 0x156c2ac889e9247 0x23442ab88a6924b 0x15544014925924a 0x249e492880d0ffa)))) (q (q (q (w 0x1b62494c13b0a19 0x1f343c5492b8ca6 0x24be26a85d2925b 0x24c644f85511159) (w 0x24c42ab854d1135 0x227c2a288ba9263 0x15042ab889c9267 0x1adc2f949339266)) (q (w 0x24de3368602926b 0x189a49cc64b0c05 0x102c297493b8816 0x24fe35986fc927b) (w 0x234a4a0c3d50a15 0x1b624a1c8a90aae 0x4ec40e49458c9a 0xf542894947902e))) (q (q (w 0x252e26a85dc9293 0x2536432813b10bd 0x253e44d813b10ed 0x22da4a8c6530dad) (w 0x17ca4a9c8850276 0x19b437c49558d62 0x221c09d88b892af 0x1d5c3d5879092b3)) (q (w 0xcea4adc27d08b6 0xc04193495d8466 0x2586206802092bf 0x1d624b1c3790de9) (w 0x14323acc27d0e3a 0x194132496589d2 0x25a6119833c92cf 0x17ca4b5c23300cd))))) (q (q (q (q (w 0xe4c37a496d8d72 0x25c6373828a92df 0x21e24b9c3990765 0x251e4a38133026a) (w 0x25d61a1834710bd 0x25de225847f0899 0x824bcc29d0515 0x1be244bc859112e)) (q (w 0x156c462497b8ce6 0x151c44e497d8a8a 0x17224bec97d114e 0xc14010497f8b3a) (w 0x260e11a86289303 0x5044c2c393064d 0x2626116833c930f 0x9924b0c3b912c1))) (q (q (w 0x1be24c5c1eb03da 0x1b74380498d8cce 0x264633686a4931f 0x15fa4c9c6c90675) (w 0x1aec28149958dca 0x1d5e3ab827c932f 0xcea4ccc4a50d21 0x260611a840f1302)) (q (w 0x266e27981a10afd 0x267633a82ed0d5d 0x26124cfc8fb0a39 0x564010498585fa) (w 0x22724d0c89902ba 0xc524d1c411080e 0x2840c649a58702 0x26a616983b4934f)))) (q (q (q (w 0x26ae1a583450ff1 0x6524d6c34b0ffd 0xf6430349af8262 0x26ce37486ca9363) (w 0x113a4dac0fd0631 0x1b424dbc3d5099a 0x26ee2a789b98e0a 0x26ea4dec6bb0629)) (q (w 0x167428d49bb8c3a 0x270630e89b8937f 0x1a1c22d892d0f7d 0x270e1d183b2925b) (w 0x203c35689c585a6 0x1fc3e949c78d9e 0x272e3e487129393 0xa2a4e6c00d0ea6))) (q (q (w 0x7ec12749cf8722 0x273e1c589ce93a3 0xfb421549d3864e 0x344e5878c93ab) (w 0x1c1436949cb88b6 0x106424e89c713af 0x26ec4e085390772 0x26ee30e80650c42)) (q (w 0x17c24e0c7c90f19 0xbf419449c78d62 0x276e26f89be93b3 0x18124eec6790c05) (w 0xe5414546798cf2 0x7ec2f949df871a 0x278e2d285c893c3 0x3ea38dc71d0e35)))))) (q (q (q (q (q (w 0x1adc2f7471d8602 0x1b2a4f3c4ff13cb 0x4ac4af49e98606 0x27ae181828a92bf) (w 0x140a4f6c13d1309 0x1b9436549ef8d6e 0x162408d850093e3 0x11ac33e828a93e7)) (q (w 0x1be437a86e50dce 0xfb44df49f593be 0x26ec3ff84df13ef 0x18744d586d29377) (w 0x27d43f849f98e0a 0x11aa4fac80b0702 0x1ab435384810dca 0x27d431089a91016))) (q (q (w 0x7b420889f90476 0x1b4c19786cb0772 0x187438286d10a46 0x203c30f89bb1002) (w 0x27d621b86ac9377 0x11aa4fcc1150a01 0x1ab4353849d0cee 0xa8435249fb8772)) (q (w 0x14e436849fd8d5a 0x280624e86ac93ff 0x27d61dc89f50832 0x204501c15102e1) (w 0x22a2503c85f140b 0x2042174a09940a 0x28360a481709417 0x205a507c3c509fd)))) (q (q (q (w 0x1c4c0064a11821e 0xf1428247138e2a 0x284e04081728e2b 0x221a50ac0810859) (w 0x1ec0b84a17868a 0x26ce27789b29433 0x286e43b83c510fd 0x1aa250ec7590f8d)) (q (w 0x5240b64a1f8cce 0x288e25886a89443 0x7b411d89eb0671 0x289617e832493d7) (w 0xc0c513c3710d95 0x8ec0f6828b13d6 0x28ae118828a9453 0x27624e6c9cd04f9))) (q (q (w 0x1d4c13e4a2d868a 0x28be35885ee8ea7 0xa2a3c6c78d08b5 0x27a21c4c38f0712) (w 0x27f4160828b0dce 0xcaa4fec1ed0d5a 0x28c61c9896f0d86 0x1812519c06902e5)) (q (w 0x265c18b4a358cda 0x28e6087881a946f 0xc9a51dc3a70671 0xa8c1934a3d8086) (w 0x290608a8316947f 0xaba508c1151421 0x2b40e34a438162 0x291e1a28a24948b))))) (q (q (q (q (w 0x1812524c34511ed 0xefc2814a4b8cf6 0x27ec14f86f8949b 0x1b9c235828b0cfa) (w 0x1b2c332867d8dca 0x7b41dc86cf065e 0x188430e852d13ae 0x1b3e11d84110c3e)) (q (w 0x1b3a4fdc5231371 0x27ec4dc85250a4e 0x1ad438046cf8c3a 0x293e2c384fe93f7) (w 0x1c36387870d0019 0x5ca387c08104a1 0x16242e34a51822a 0x29560a4852094a7))) (q (q (w 0x295e0f181e71481 0x52452cc0fd02d9 0x29761bc83b494b7 0x197c4fe86c10dea) (w 0x188435686a505a6 0x1b442af84370c3e 0x13dc367861d0e0a 0x137c28f46cf8b82)) (q (w 0x22ac2a7841894bf 0xaac1cb4a618772 0x1a1c1ce8a1c94c7 0x287637e8701057e) (w 0x27d628a89f50da1 0x2996310861d00ca 0xeaa533c07702e5 0x28144548a698746)))) (q (q (q (w 0x27f436086f506f2 0x13744df4a6b85a6 0x29ac4398a6d93fa 0xee420c8467093a) (w 0x119e032851507da 0x10dc45a8a6d1171 0x187c1f684670a9e 0x187436886cf1376)) (q (w 0x27d221bca650c42 0x1884032843704ae 0x22aa12bc61d0da6 0x1b2a21bc40b0a9e) (w 0x157c20885230cfa 0x18742e083b9116a 0x7b4197861f0c42 0x1bd41bc8a68865f))) (q (q (w 0x280416989fd0d82 0x298446188c7093a 0x95c21b832f0a72 0x187c31080650476) (w 0x187436986d10d9e 0xcbe0fd825084af 0x274a21bc06902e1 0x1b5a233c1ed05fa)) (q (w 0x1c1412b45238a9e 0x19f61f1860684af 0x5ca367c9a90d51 0x2040b849bb8222) (w 0x27d617a833893a7 0x5ca4fec3e30a25 0x3f42884a01821a 0x2996040832e94c3))))))) (q (q (q (q (q (q (w 0x29ae433859d10e5 0x29b627683050d95 0x352503ca0710ed 0x18744eb4a6f812a) (w 0x1b5a12bc2570696 0xb844e14a718aa6 0x29d608d831494e7 0x14b253bc3a30e01)) (q (w 0xd2c5384a7989d2 0xdd41b986ca94f7 0xdd6034818a86e7 0xed253ec0a50329) (w 0xd2c36b4a7f85c2 0x5a44d54a818a8e 0x2a1635b89be9507 0x1b42543c5530da1))) (q (q (w 0xd143694a898aaa 0x2a360f983189517 0x29da547c3bf0a25 0x1ae42f84a918b62) (w 0x1b5a54ac3171527 0x16c42904a978a72 0x1adc30a4a9987ea 0x14fc36a4a9b8a3e)) (q (w 0x1b0c14e8324953b 0x256a54fc2a10de6 0x111a0cdc1990336 0x152c36a4aa189aa) (w 0x18d438586d29547 0x9fc14183a6954b 0x2aa62f28626954f 0x59e008800f02cd)))) (q (q (q (w 0x28f617e8a3d148d 0x2aae27785b50a55 0x2ab60b184f10a5d 0x2abe1e289350a05) (w 0x1f82558c3df0a15 0x1dd2559c08100f6 0x2ad63cb87758f9a 0xa0c17f821b0649)) (q (w 0x18c032833a956f 0x2aee15281c69573 0x2af6340868312b5 0x86a55fc6b70c31) (w 0x17943124ac1808e 0x2b1602d81929587 0x4dc0ca80390651 0x2b2626585dc958f))) (q (q (w 0x2b2e26285b70bb5 0x26ba566c5b50bad 0xfb43154acf8136 0x187419d4ad18cfe) (w 0x52419d4ad38a5e 0x1b0c1934ad58442 0x2b5e28180fd0dea 0x29e256cc23b066d)) (q (w 0xefc2f94adb8a6a 0x2b7e33686f295bb 0x25e2570c3f50a3d 0x4ec28749798586) (w 0x2b962d888f895c7 0x2b8a573c6c70649 0x12042ee4ae389d2 0x1c6e38d800c95d3))))) (q (q (q (q (w 0x2bae2f2862d0c4d 0xe9a576c23f0675 0x85c1944aef86ce 0x2bce166833695e3) (w 0xbf447b82c90675 0x2bde373828b15eb 0x2bba57cc5e10c2d 0xca2577c8f715ea)) (q (w 0xe6419b4a3f947e 0x2bf62f0861895f7 0x1b6c37b4aff87ea 0xbf457783269603) (w 0x2c1607986ca9607 0x180a583c061066d 0x188a584c66f07ae 0x15544a24b0b8bca))) (q (q (w 0x2c3e1f6852e961b 0xf4422d89c10eed 0x19b456083289383 0x144c48886c90cea) (w 0x2b0609d854d1252 0x1bc4588c6bf0c11 0xfc152821a9627 0x19843484b1583d6)) (q (w 0x107e1dc841e8d23 0x179a20dc3b90835 0xee420c45e7877a 0x13d61dd84f48833) (w 0xf921f5c3b707d5 0xedc1f343e5876e 0xfa61db83e887cf 0x90248ac53d1229)))) (q (q (q (w 0xee420e424183da 0x86e0f5821a883b 0x87210cc1eb0431 0x7ac10f421d83d6) (w 0x19863308998843f 0x25e24ccc53b15c5 0x1c2c586497983d6 0x19a632b866895c7)) (q (w 0x8a2335c6570cd5 0x794115422983ca 0xbee0f382fa8457 0x1a22102c1e30409) (w 0x196434346898cb2 0x178e32d85e28d0f 0x822103c1e3040d 0x21744d0420983c6))) (q (q (w 0x28f61a28a3c9343 0x2a7a54cc1511531 0xa2455b4a9f8722 0x242e234890a956f) (w 0x2af24c0c3b91301 0x6c0604abd8cb2 0x1c6638c800c8183 0x32388c7110019)) (q (w 0x1d3c13e400d8e2e 0x1d3e3a8827c8e2f 0xbea13ec75504f9 0x1d8c17d47518ec2) (w 0xbee3b282fa8eab 0x116a3b0c78908b5 0x1e3c22d47638f16 0x1e263c8845a8ecb)))))) (q (q (q (q (q (w 0x178a22dc79308b5 0x1ebc2f1478b8f62 0x178e3d685e28f1f 0x1b8a3c8c7d10dc5) (w 0x1f2c3a246e38f9e 0x1dfe3e5877e8e8b 0x1c5a3c9c7cb0f79 0x1f2c3b047178f96)) (q (w 0x178e3e585e28ec3 0x1cc2392c7cd0e49 0x1f343b447318f9a 0x1e863e687a08ed3) (w 0x1c423d6c7cd0f69 0x1f343a747118f9a 0x1d8e3e687628e9f 0x1d2239ec7c90e79))) (q (q (w 0x1f243bb47498f92 0x1e0e3e487828eef 0x1cfa3a8c7c90ea1 0x1f0c3bc473f8f86) (w 0x363e1800c8ef3 0x1d9213ec7c304f9 0x1eac39547658f86 0x1dee3d5877a8e57)) (q (w 0x1e6a3c2c7ab0f09 0x1eac3d3479b8f56 0x1c663d587188f4f 0x1cb23c4c7ab0f11) (w 0x1dc43a1472d8ee2 0x1ce63b887388e87 0x1c8a3a6c7710e99 0x1dc439a47238ee2)))) (q (q (q (w 0x1dbe3b8876e8e6b 0x1d7a393c7710e4d 0x118c010475f8ee2 0xeee1dd802088c7) (w 0x821dbc3b70041 0x22540104771906a 0xee61dc80208f57 0x821dec3bd0041)) (q (w 0x11a4010445f88be 0x1ebe430802088d3 0x823d8c8910041 0x222c01047b59112) (w 0x1f0e44c80208f7b 0x823e4c88d0041 0x1fec01047cb9126 0x1f3e44780208f9b))) (q (q (w 0x823e8c8750041 0x206401047df8fbe 0x7e00f846a8043 0x11aa3fdc83708d5) (w 0x6c2354015802a 0x11ae42b87fa8037 0x1dc22f3c1f10bcd 0x21543d5477183c2)) (q (w 0xef60f883bc8f57 0x1e3a3c5c1e90f15 0x7a42f1478f83d2 0x1ebe41787ae8bc7) (w 0x1ed23d8c84b0f61 0x20fc3de47b59076 0x1f0e42e87c28f7b 0x1f2a3e4c8430f91))))) (q (q (q (q (w 0x1fd43e647cb909e 0x1f3e42387ce8f9b 0x1f7a3e8c8330fa1 0x204c01047d98fb2) (w 0x1f7e4f5833c8043 0x3023fdc4611215 0x1ae418b40c1801e 0x20d60fd8a949033)) (q (w 0xc4a41bc1fb0bed 0x215e0fd885592da 0x144c27683db0775 0xbdc4e648618a1a) (w 0xc540fc887585f2 0xf6422748898632 0xe410d488b8c86 0x225a446c329147e))) (q (q (w 0x239c00a801b003e 0x13541ee844e911f 0x5641db48918c86 0x56444b489382ba) (w 0x8d4313489582ba 0x84418083289133 0x242e1d183ae91cf 0x11324f5c3810769)) (q (w 0x242a54ac4d50ca2 0x11dc4ad4b0d8702 0x17c42f986570526 0x21dc1fa8880962f) (w 0x139c1fb87129633 0x1e2258dc51d0a42 0x22a258ec5af0b52 0xca258fc8dd078a)))) (q (q (q (w 0x2c8e17e8b21841e 0x2c964c982330775 0xeda593c4c50ba5 0x2ca6289892909da) (w 0x143a595c3bf0a21 0xb3c0694b2d8a6e 0x10c19240d38586 0x2ade55b82ff165f)) (q (w 0x2cc61968b15038d 0x2cce27184e11395 0x1adc19681f30be5 0x2cd628284ff01fa) (w 0xc5259bc06d1665 0xa844b84b39932e 0x2732150c6f90dea 0x86a4b8c223044a))) (q (q (w 0xc941938043054e 0x273637c86f50d86 0x2cee17f8ab7064d 0x1bfa59ec06901b9) (w 0x165c4c749c7938e 0x2cfe36186f6931f 0x5ca5a0c6c10a5d 0x16642e34b438216)) (q (w 0x7940f1824e968b 0x140403a8b36968f 0x2cde2c4810f02e6 0x171a5a4c58109fd) (w 0x2d362c08b4b8b2e 0x5b25a2c5811689 0x2d460818b4f8296 0x2d4e07e81f30655)))))))) (q (q (q (q (q (q (q (w 0x1b9c37a4b5585fa 0xe1c13e876c96af 0x2d6600687328edb 0x2da5a5c5831695) (w 0x7f41e74b5b890a 0xf9a5aec5ef0be2 0x164c3804b5f808e 0x2d8e0a0850c96c3)) (q (w 0x1c625b2c1430a19 0xf142184b6781fe 0x6c3e14b698102 0x5c25b5c8eb002a) (w 0x21225b6c06d029e 0x2dbe0f181e90be2 0x14325b8c1650f85 0x1041f34b7381fa))) (q (q (w 0x5040e38511090a 0x2dde29b850c96eb 0x9542fb8075079d 0xad415b86fe96f3) (w 0xad415b870296f7 0x794029870c96fb 0x40c2f6817104a2 0x140427f807b0226)) (q (w 0x1d843cd84e1097a 0x123c33587b30f72 0x195c2e585c708e6 0x2dfe21082930bdb) (w 0x5ca5c0c14f1395 0x92c1958b8381fa 0x196c58b82fd03e6 0x1e5c3b1827b04ee)))) (q (q (q (w 0x2e1e17084bc970b 0xbf41954b89970a 0x5c402982509717 0x1e745c34b8d80da) (w 0x2e2c0f98b8d0e36 0x138428080fd0206 0x2dbc21083931712 0x2dfc4f383cd0796)) (q (w 0x2e3e2e585c7091e 0x209c055810f036d 0x1e5c392876304e2 0xb845c48379097a) (w 0x171c2478b8f168a 0xf2c5b784210b96 0x1c965bf89e7079a 0x2dfe3b087b30cd5))) (q (q (w 0x2e2632b829308e6 0x2e242f684e1141d 0x172c2e3848f0526 0xe4c5a28b848bdb) (w 0x2cdc40d82e1097a 0x172c2e3848f0796 0x279c1e288a516de 0x9422f6c7250bda)) (q (w 0x195c5bf472580ea 0x1bf25bfc293166f 0x2e1635885e10d0e 0x1e525c7c0310bed) (w 0x2e4e25e8b918ec2 0x19aa5cac40b0a55 0x1c6c3be4b978526 0x2d725ccc031079e))))) (q (q (q (q (w 0x1eb45cb8b930cb6 0x166425e87970eea 0xeba5cdc421091e 0x3f419583790396) (w 0x92c0b9817105fa 0x11bc23985f703e6 0xc40b94b9b9736 0x17b41708b9a973b)) (q (w 0x17c22f6c5c70b96 0x166459b4b9b8cb6 0xf244e54b9f8526 0x7cc2f885f70cb6) (w 0x53c1d783791716 0x2dbc2cc8ba18396 0x5c407e80e1173e 0x22a404084b702e6))) (q (q (w 0x171c2f685a5091e 0x1a1c37f45ed8b96 0x1bfc33f86aa973f 0x7940f182509747) (w 0x2ad655a84bc974b 0x18625accb590245 0xacc57c4ba780aa 0x44c0b94ba9856e)) (q (w 0x17842f84bab80ea 0x14141e58b32975b 0x126c30a4baf8a02 0x2e725d9c4951763) (w 0x38438d4b9d80ea 0x92c0fe817302e2 0x2e9e0298ba6976b 0xf3a3aec7130eb9)))) (q (q (q (w 0x17842f74bb788de 0x2e3e0fe8b8e9773 0x1eec3868bb50e49 0x12cc3c647258f66) (w 0x2ed65b68bb49777 0x17c4137847b166d 0x11ec2fb4bbd962e 0x3fc2c84bbf88ea)) (q (w 0x1c4c3d28bc18206 0x2dda5e1c78d0eca 0x13f42f74bc589d2 0x1b0c37a4b5d96ba) (w 0x11ec5bf4bc78656 0xe743df8b9e9793 0x1ac432d895b0ec6 0x2e7e5df85f1175a))) (q (q (w 0x195c5cb87590f75 0x197432c86fc9797 0x16042c18122979b 0x2d7435886fc8247) (w 0x48c4ad84b30922 0x9f43ac87330efa 0xde41d7839d1796 0x5cc07e80e11716)) (q (w 0x78c12581fd02e2 0xb6c16a830903e6 0x9f65e685c908e2 0x2f2c5e4839d131d) (w 0x2eb43588a1c979f 0x2f3e5e68bcf0be2 0xe743588bcb0be1 0x2f3c24887030dfa)))))) (q (q (q (q (q (w 0xe1c4854bcf88e2 0x1dbc3bd83cf0b12 0x2045cb87bb0f72 0x9e45d28b6f0be6) (w 0x9f45e7800503d2 0xc242d285c908e2 0x1dbe16d82d50bda 0x10bc34385e116b9)) (q (w 0xe7436f80550dfe 0x256c5e187bf0eee 0x1c025e8c7630f1a 0x2f3a5e9c39d0dbe) (w 0x2d6213ec5c904fa 0x3842c3858b029e 0x2f245c78b80979f 0x2e625c0c0e10ad2))) (q (q (w 0x2d3c38d4bd589fa 0x2f5e2b4845b1786 0x16425ecc47b0bdd 0x3fc3bb8bdb8f46) (w 0x2f7627e8bd5079e 0x17bc5d08b6d17a9 0x3f45c08bc90cb6 0x15a40b8817301c2)) (q (w 0x2e8626c86a89703 0x2e9a5e4c40b0c45 0x168c5c04bd58bc2 0x2d725c0c24b0bda) (w 0x48c5cb87630cb6 0x1e5c39887750f5a 0x13a42884731897a 0x48c474845a96bb)))) (q (q (q (w 0x2db45da800d0e66 0x5cc07081fd0612 0x742091c24b02e2 0x1d4c1cd83af06ba) (w 0x124c399cb6d0e26 0x2e042e4812308ae 0xb6c16a876f0bda 0x5c40b980e103fa)) (q (w 0x5c40b98bcf0496 0x17b4184824b03fa 0x2f5c32d8bbc8247 0x17da5c0cbbf0ad2) (w 0x1dd43d683cf172e 0x1cc425e81030f2e 0x2efc5c68b810b92 0x5c403a808102da))) (q (q (w 0x1c943d38bc08e63 0x2f742fb8b970f72 0x1d4124873108aa 0x2e340b8816d0102) (w 0x16043b14725977e 0x17dc2f88bb70cb6 0x1e5c3ba87ad172e 0x8aa398cbbf097a)) (q (w 0x1eec3a38b97175a 0x5cc070871b0e22 0x1cc42e4477584a2 0x136422447319702) (w 0x238c3f786370816 0x2ed61df8b819152 0xdf40da4bbd8a06 0x2ac5de8591036b))))) (q (q (q (q (w 0x1eec3dc87270f4e 0x17da055cb971796 0x2ae5df80ab176a 0xeba393c5df0be1) (w 0x3940554bb586f2 0x124c57e873301d2 0x115c2d185c9091a 0x9240b5873108aa)) (q (w 0xb6c3ba80690102 0xb543928bbf171a 0x8aa055c30905c2 0x2e5c2f087b30e8a) (w 0x2e7412885f70be6 0x2e345df80ab00ea 0xb543b785ed0246 0x39633386f08157))) (q (q (w 0x2ae3b7885b0155 0x16842e484910df9 0x115e32b8b9a8247 0x2d622f6c39d075d) (w 0x124c2e4472581c2 0x1c6c22d85a30e66 0x1cc602383b68927 0x256a3b7c4bb0861)) (q (w 0xe8c23684b3131e 0x20421885a517a6 0xefc45088dd07ce 0xcac5ae8537008e) (w 0x235c1c9814116c6 0x1ec23bac4e91092 0x2464286840d025e 0x2e6e27485370a5e)))) (q (q (q (w 0x5cc070810b0925 0x5245cd88a10102 0x22825cec84911ae 0x5b404080fd16ee) (w 0x1d825bbc4e902e2 0x824217873b0966 0x1b402a8b8d1142 0x5245ce8b9b0002)) (q (w 0x208c2c1858b16ee 0xc2416a82db0eea 0x5ca3bac2fd11ae 0x2d4e0368b8d16a6) (w 0x212446b814b0925 0x168c39944939756 0x136458a80d70172 0x2f0c08188a10656))) (q (q (w 0x5b4034808101fa 0x2eac5a9849302e2 0xb8416a82db0fd2 0x212446b82d30486) (w 0x208c1c985810b0e 0x1dd445782fd0b12 0xbc12840b98156 0x40c07485008927)) (q (w 0x171c2d288dc8e67 0x7c00d87b08eeb 0x2e43ba4b77802a 0x1d343be40ab8156) (w 0x95205ccb790456 0x2d3a3bac1fd00ea 0x1d9c38c838701fe 0x2e25a7c7170eae))))))) (q (q (q (q (q (q (w 0x9545df8bad0102 0x2d3c0fb8299049e 0xecc1ac8b4716da 0x229205cc775076a) (w 0x2e2c29b80fd1426 0x13a40f983bf0a16 0x196c45984570bde 0x14dc49e4b4f8cae)) (q (w 0xe7c1d94b7989d2 0xc245a780b91737 0x1c425a7c3b506f2 0x2e3411587470296) (w 0x17dc5d684fd02da 0x1db40fb8299049e 0x16243ba8359168e 0x5b407386bc971b))) (q (q (w 0x13f427c8b530e1a 0xe1c2f782fd0ece 0x195c32e82710cb6 0xde45a38309171a) (w 0x13e62c4877506b2 0x13e25a9c6370891 0x2d3c1da83b3073e 0x2d5412a4b4f8156)) (q (w 0x5042884b5582e6 0xe643804b8d89d2 0x1cc60f58730973b 0xecc0b881cb0b8d) (w 0x1c4c3cc4bbd8102 0x1ec5d784bd0206 0x11cc4f34bc180da 0x1da41c34bcf88de)))) (q (q (q (w 0x9ec1388797076a 0x2f0603d8bc1097a 0xc245e08a5d16a9 0x1e6425e4bc19756) (w 0x138c036807b0e26 0x2f04087850102e6 0x172c2e3848f179e 0x2cca5e0cb471756)) (q (w 0x94c27f865700a6 0x2f3c25989e702e2 0x78c0b981130862 0x2f5e04083c504aa) (w 0x2ad25eec7c10d0d 0x8aa55acbb708de 0xae43a985e10e92 0x2d1c12784570be6))) (q (q (w 0x7cc2fb82990766 0x1ec07e8ab51716 0xde40e58b5502da 0x1dd41da83b30736) (w 0x172c0558b6d091e 0x2d3c5de8b4f0b8e 0x196c2f741cb8156 0x1b7c37f4ab58cae)) (q (w 0x2ef62ef85f296ab 0x2ac5e0cbd71781 0xee20e5c1cb169e 0xe8c46e4b4f803e) (w 0x2ae0e580ab0766 0x2d145b68b511395 0x1f1c34341cb9756 0x2c433a82ae97af))))) (q (q (q (q (w 0x2f7e3c1878c855f 0x2da425984b70395 0x1c6c5a5845a8397 0x2e225f0c0e10e4a) (w 0x1ac42f08a1d0b2e 0x1dd45c785f305b6 0x123425b8be103fa 0x231c216843100aa)) (q (w 0x72c4558513077e 0x2040b8817301fa 0x17040b4889d0ac6 0x22f446088410612) (w 0xb6c3ab41cb8156 0xb5413e4be185aa 0x2f440b9427d85b6 0x2e7c12581fd02e2))) (q (q (w 0x2e7e16d82d516fe 0x2f460a083931715 0x162c5df881f03e6 0x15a42d08b9e97c7) (w 0x2e213ec27d0b86 0x2f8c13e83b30742 0x13dc46088410612 0x2e7e1d083b28173)) (q (w 0x2f8e346823b0c49 0x2e45f2c5a50b8d 0x2e605588bd118e 0xed41d983a109f1) (w 0x2304420858704fa 0xb842478b9284fb 0x2f042e385cb179e 0x22ac4638b4d04fa)))) (q (q (q (w 0x23040e584210172 0x1f2205cc0ab117a 0x230c00f80150036 0x9f625985c88397) (w 0x14ba27cc0810861 0xeba461c40d02ca 0x8841284bc186fa 0x2fa65e9895a97cf)) (q (w 0x1c0a5f5c4e109fd 0x1b9c37b4bed8746 0x2fc61e4842c97df 0x2f9a5f9c5e10be5) (w 0x13a45ca4be783e6 0x19fc37e4b958a6e 0x188c166828a97eb 0x19d435f86e70c4e))) (q (q (w 0x11325fbc6f90dea 0x223a5fcc6370816 0x14325fdc4c3099a 0x1b9c3794bfd825e) (w 0x30062488b9297ff 0x23da601c48f0b8d 0xc9a602c345141a 0x86c5124c07976a)) (q (w 0xe9a604c9ed0726 0x2c0c5778ab7956e 0x28365068a4915ea 0xd145128a3d0435) (w 0xe645538bb515df 0x19d43794c05980a 0x1c4a605c28b139e 0x2db65b68b511756)))))) (q (q (q (q (q (w 0xf9a606c01b0e61 0x165c3c44c0f802a 0x268c3144c118b42 0x13845a449a38d16) (w 0x304e16a82529693 0x30562c384b70b95 0x2dae475801f16d5 0x305e27485390a19)) (q (w 0x30660f781eb0649 0x52460dc3ed0a65 0x14cc3628626983b 0x10142068b4e983f) (w 0x308609783b8969f 0x14c248cc4e91231 0xfac2254c238816 0x1364226497792ee))) (q (q (w 0x198c2f34c25811a 0x113401d84448bcf 0x309e1f584448cc7 0xc9a614c12f0a1d) (w 0x5942984b2f965e 0x13c41dd4c2b881a 0x30be05981c6985b 0x2832618c7051515)) (q (w 0x2ac44e80810486 0x148a506c0b9068a 0x30c405c4c338c9a 0x2e43268a0c9863) (w 0x1b241954a0d9862 0x1f43b74c31962a 0x10ac24a85c88edf 0x30de1a0886a986b)))) (q (q (q (w 0x5c261ac4b31869 0xb645cd4c3980de 0x30ee5d483b29737 0x10aa61ec48307cd) (w 0x2ecc2e44c3f87e2 0x310602b83fe9767 0x172a621c28f05c5 0x123430a4c039806)) (q (w 0x2ece5d98c458922 0xed2623c1f30651 0x168c2e44c4985be 0x313614b82049897) (w 0x313e1e681130a09 0x1b52628c67f0c2d 0xf6410d4c538a8e 0x25162a7894498ab))) (q (q (w 0x2da62bc4bb0b91 0x2de06c80db006a 0x176a06cc1490679 0x1c1c36a4c598982) (w 0x3176251841e98b7 0x317e04d81370329 0x19b4630c7090de1 0x31962ac8c5a98c7)) (q (w 0x10b2633c66d0de1 0x17420d4c69878a 0x14b429785b718d7 0x31be33786ae98db) (w 0x14b2638c6670bdd 0x2540ca4c7382c2 0x31de38286d498eb 0x31e60b089930a5d))))) (q (q (q (q (w 0x171a63dc0910775 0x128c20d4c7d8b3e 0x14bc640c52d18ff 0xf6c62a4c8389e2) (w 0x3216258844898ab 0x321e386877307a1 0xca4644ca3f0435 0x323627585109917)) (q (w 0x88455fcabf11dd 0x240c1cc8149067a 0x19c410a8604991f 0x10c407e83748ce3) (w 0x18d436943758a06 0x188c12b86249923 0x324e2cf85c884af 0x276a64ac5e50c09))) (q (q (w 0x19043694c9787ea 0x326e26f88ee9933 0x14ba579c2d115e5 0x4ac3d74c9d89d2) (w 0x328662a8512993f 0x328e0a1812f0f5d 0x2c1e17e8b071491 0x95a64cc7051931)) (q (w 0x2cda652c62f0bca 0x32a62f98ca7852e 0x2c6c0a681530e35 0x142a655c78d08b6) (w 0x191c2914cad89d2 0x32be2a186d68a47 0x1784658c3c50be5 0x15241ec850a9967)))) (q (q (q (w 0x32862a48ca0996b 0xca265bc53512c9 0x13543574ca19942 0x32ee0b28c9c9973) (w 0x176a64fc13d193d 0x15c428045db89aa 0x17943654cbd8ad2 0x142c022850c997f)) (q (w 0x330e2f2841a9983 0xeca662c10f02d9 0x2644d74cc785c2 0xc9c18087309993) (w 0x4340b64ccb865a 0x332e6658510999b 0x294a667c70b0ba5 0x15344944cd18b3a))) (q (q (w 0x135429e85d299a7 0x4fc1ed851299ab 0x1c2426d85d899af 0x336e203862299b3) (w 0x33761a682110659 0x144266fc2a70431 0xf642874ce18c02 0x19cc3318c2699c7)) (q (w 0x32e426a853d184f 0x339e36d86bc99cb 0x4c40e380350319 0x14b4251852e806b) (w 0x33ae29c852c99d3 0x14b253ac38114e9 0x128c2dd4b6196c2 0x152c2864ced8a5e))))))))) (q (q (q (q (q (q (q (q (w 0x33c631a86d099df 0x33ce29580630a59 0x7422bdc57b0351 0x104c2984cf5817e) (w 0x13a429c8cf28827 0x14fc38586d099ef 0x33ee1f2860699f3 0x1b4267ec31d0c09)) (q (w 0x17f648885130bfa 0x144a67fc66d1879 0x2cb2680c5510276 0x14dc4a04b2d89d2) (w 0x4d42864d0389d2 0x341e274853b1a0b 0xcaa684c6c10de9 0x1bd2685c32704ba))) (q (q (w 0x2ba437c4d0d8376 0x4ec1ec851295d3 0xc0427880fa9a1f 0x1432688c15b024e) (w 0x19b45ff4d1389da 0x16dc0af841297ff 0x224604d88908827 0x265268ac4ed19c5)) (q (w 0x1b0437849958b6a 0x345e23f84810a16 0xeaa68cc40b0c51 0x13c449e4d1b85c2) (w 0x347e052888c9a3b 0x348626980b301b9 0x1a9a691c39312ad 0xe641d74d258d1e)))) (q (q (q (w 0x24424f84469a4f 0x343a694c15f0a62 0x14ec4b24d0f8aa2 0x32b2696c13b1a57) (w 0x13bc2964d2f87b2 0x181c66f86029a63 0x13542274cdf8d8a 0x34d61c083ae9a67)) (q (w 0x345269bc23504c9 0x2440c94d158252 0x34ee38489569a73 0x1b5269ec2bd0d11) (w 0x3942f74d3f8aa6 0x3506170825481cb 0xca26a1c2350675 0x17463c4d458276))) (q (q (w 0x11842dd4d4780b6 0x352e3278a709a93 0x31da6a6c2d30759 0x275a6a7c34b0aa6) (w 0x6cc1d74d518c6a 0x84409383289aa7 0x355e05281929aab 0x347c0c84d598aae)) (q (w 0xd8e1b183ac9a3f 0x3ea52eca5d0ded 0x1d2a0d0c4f30342 0xc9a6adc4bf0f36) (w 0xa5c3354d5d8682 0xd0410889d89abf 0x358e1c9832a9ac3 0x6c00a801f0f79))))) (q (q (q (q (w 0x4dc3de48b5916a 0x105c6164d65824e 0xc92616c5310a5a 0x276a6b3c21105fe) (w 0xb9c1334d6987f6 0x17420f4d6b8462 0x35b6222844f094a 0x35be23d856908b5)) (q (w 0x8626b8c54b0da1 0x180c1518d73808e 0x1bc435f86051aeb 0x35de382866d12ae) (w 0x185430c82bd0451 0x24ae1a4892a9af3 0x2fba6bdc5e51131 0x1c6a5f7c28b13be))) (q (q (w 0x1f326bec109023a 0x202c00a801b003e 0x265627789949017 0x35fe26084cb0035) (w 0x1bc415583670515 0xdc12f4d818dea 0x21d418a4d838086 0x5842a0853090eb)) (q (w 0x35ee3198d7a9b0b 0x1dc26c3c48d0801 0x317c44680910602 0x317e2ad8351032a) (w 0x1b8a6c4c59f11f1 0x167447c4d8b8f12 0x67406681d09b1b 0x1cdc3eb89c30746)))) (q (q (q (w 0x1e243b281d30dc6 0x2d1424684711022 0x146c64985c714a6 0x2c0f384df0d7a) (w 0x167c428827903d2 0x363e1d1899e84f3 0x1c2c54e4d918b62 0x150c4a8882c9b27)) (q (w 0x3632055c8410156 0x30cc4a8c83d02a2 0x20b2055c3450156 0x78c0f2864f0e1e) (w 0x2aa6cac34513ae 0x20e44a883450a46 0x1acc54840ab9b2a 0xc9c07687708a47))) (q (q (w 0x8b44e78a3d12a3 0x7845248b07066e 0x365e1a282fd10a6 0x2c8a6c7c59d1b1d) (w 0x2bfc4264d999b06 0x18f44248d9b9072 0x99c42086490ca6 0x36760f2805902ca)) (q (w 0x794329863d1b35 0x1c1c6c788449b37 0x363e1a28d9b0da6 0x3b447388411092) (w 0x36646ce877102c6 0x2bc2473c149068a 0x5740ac8771026e 0xd1464c4d9985fa)))))) (q (q (q (q (q (w 0x2ae0558a0c9b37 0x2a7441e8ae51081 0x2a763838c5b0a96 0x77425d8c5f1071) (w 0x223401f80d70fae 0x172409b84b1145a 0x1fcc0ae81590ee2 0x2a7442285a50156)) (q (w 0x239c4168d9b1812 0xb3c161814910b6 0xbf413f8af50592 0x363c59d48e7868a) (w 0x21040a48849074e 0xc9c076877102ca 0x273c51e834505fa 0x2a760f0885311ce))) (q (q (w 0x1dc42f383711609 0x82c11982350516 0x2adc17e885303c2 0xc9442d8a9d0676) (w 0x239c4e78327147a 0xd1417e81e110a6 0x2112473c3451932 0x156c2aa87f30156)) (q (w 0x365c6cd885b105a 0xd1438286d511ce 0x2ac6ca88388157 0x58457f8840947b) (w 0x28f43f94a9d83ca 0x2ac41c8a9d147b 0x2924233823b109a 0x366c42482fd066e)))) (q (q (q (w 0x2ae1a288e710a6 0x1b5405581771479 0xd144738a490e0a 0x5de0408ba48157) (w 0x284a233c3f50c31 0x79423348e781fa 0x584297446783d2 0x5dc322882c947b)) (q (w 0x1dc2524c6431072 0x2ff42878cbb0286 0x2ade0a18b20953b 0x24624aec16512b9) (w 0x1e4c38f49198a6e 0xb8424b80850d12 0x32c23c9c6170c32 0x2542582c1e903c6))) (q (q (w 0x2d2c42d4951965e 0xfc44c38b371022 0x17cc30c883d08ee 0x20e44268b0516de) (w 0x191432886391092 0x9b40f481e303ca 0x20424c3c34105fa 0x3f409985050b12)) (q (w 0x213430c84251606 0x190c6cc862d1072 0x794128834303d2 0x2c864c3882d03c6) (w 0x21433587ad0e41 0x2dbc2f98b0508ee 0xb8459087ad9092 0x140f28b4704a2))))) (q (q (q (q (w 0x9b40f481e30012 0x2c863f98987105a 0xc9c59dc3791215 0x2c8441e813b1813) (w 0x216c3f9834305fa 0x1e6c5d984bc9643 0x19ac31b87b9109a 0x20e413681e90b92)) (q (w 0x794128807b02ee 0x17c42ce847703c6 0x292442480b90be6 0x261c4168b2110b6) (w 0x2ae05581e903c6 0x2e64268c510d55 0x20e42f886370cce 0x79452481771092))) (q (q (w 0x1eb24c3c1e903c6 0x7a40f18009000a 0x18b405c426d84da 0x2b0441e826d0cda) (w 0x1f5c26d89870fe6 0x2d1c12882d305c2 0x78c0f081e50e12 0x90c055884503d2)) (q (w 0x135438489868173 0x2d1c0bb82d31072 0x211405c83430fe6 0x14d454e40b98156) (w 0x20f442083ed09d2 0x2c1457f8619077e 0x212441c884d0be6 0x79432286510c72)))) (q (q (q (w 0x2ac42281e903c6 0x2c8a055c0b9105a 0x1dc205cc341026e 0x1eb605c815d02b2) (w 0x1dc24c3c3411606 0x261c524c127026e 0xbf43d6833b0466 0x179c51347ad8682)) (q (w 0x78410582110516 0xd9c192498790a6 0x9a254ec34105fa 0xa2c192829f1466) (w 0x7840798987153a 0x1eb43f980ab10a6 0x8d447b8af501fa 0x261e1a082fd0676))) (q (q (w 0x2a74145829f165d 0x1dc4107803704d2 0x2bd447b8233130e 0xbf442981e10676) (w 0x1fcc51083410156 0x36424c3c0fd0f5a 0x1fcc42d8a9d82a2 0x83c1304ac18f5a)) (q (w 0xcdc0b182c30ee2 0x2574055822d15ea 0x2042590c2fd0682 0xcb41c4816d021e) (w 0x1dc455b820f107a 0x214c0f0814902c6 0xd044ae87ad0fe6 0x2b044208b2105fa))))))) (q (q (q (q (q (q (w 0x261c5914389930e 0x28fc14547ad8682 0x1dc427880fb06de 0x2c841c488f70f5a) (w 0x784560884112ba 0x261c1a082fd10a6 0x11243008b148713 0x1f5c26c80d70d52)) (q (w 0xb84034883907da 0x2d1c12881770c32 0x20b40f481e303ca 0x216c2d8899e8f5b) (w 0x119c3c9495d8732 0x7946c88b4704a2 0x7a40f18009000a 0xcdc11d884d04e6))) (q (q (w 0x1fcc0b0884112ba 0xe244168af50292 0x1364227400985fa 0x1a403d83bf0fae) (w 0x7a40f181710be6 0x21240a480ab0a7a 0x1dc45788a0d108a 0x2bd4420816502c6)) (q (w 0x241c4882d05fa 0x9cc0bb883884e7 0x9ce1c4882d0012 0x1eb23c9c23b1585) (w 0x2d1c16980ab15e6 0xca41c4882d0012 0xcda004c2cb05fa 0x2442642cb92ba)))) (q (q (q (w 0x52417e82cb0476 0x2542004c27315ea 0x18a4031885b1676 0xbf411d8af315ea) (w 0x2e8441c42738156 0xb8421286670fae 0x9445b785f30c32 0x78c0f282c3168e)) (q (w 0x1fca165c5e903d2 0x8e43b8813702da 0x3f405582cb066e 0xe244168273109a) (w 0x3b40a482fd15e6 0x22139c00915ea 0x21246cc87f314b6 0x17c2004caf504e6))) (q (q (w 0x1aa442482738cce 0x1f5c34684d90f26 0x5dc16982e11072 0x21340f481e3168e) (w 0x2eb433688488597 0x1f5c26c86a90cce 0x185c16982e10cfe 0x7a40f181e5168e)) (q (w 0x20b405581771072 0x241a187f30712 0x241a187f30596 0x261c4882d0156) (w 0xf5c27889f1003d 0x19b430286030e62 0x136c0ec80da8597 0x10942378b9281b7))))) (q (q (q (q (w 0x140428285cb09c2 0x1f5c06d88450b12 0x186430b849705c2 0x17c41e8811109a) (w 0x292409d8133047e 0xb4c42881e901fa 0x7941288069168e 0xcec1c4882d03c6)) (q (w 0xe64603834305fa 0x17e1a182fd11ee 0x5844208d9110b5 0x17e02f80db8292) (w 0x1bf23d6c93f0a39 0x16744e788519602 0x2442981e1108a 0x1364354885b0cfe))) (q (q (w 0x794128807b0fae 0x20e45a382d303c6 0x20b402f87f302ee 0x1abc38480ab0712) (w 0x2d1c16980ab09b2 0x1ec3eb81771072 0x794128805f0fe6 0x261c4882d03c6)) (q (w 0x786333866d16dd 0x8fc16540098012 0x102c2f2868b15d6 0xb2c30b884c8597) (w 0x79426c86a90cfe 0xbf416981e910a6 0x14f422742cb8156 0x17cc42283bf09ae)))) (q (q (q (w 0x7841658849141a 0x20e43eb80091082 0x17c3f9817700f6 0x7945a3825100d2) (w 0x20b405581e903c6 0x1ec0b940098712 0x2ae364832880bf 0x5400d801f0ee1)) (q (w 0x13a429b8ce283c3 0xe2625885c88597 0x314a49fc5e51791 0x120c1f2495186a2) (w 0x261e1a88d3e92bb 0x20e431a84671099 0x108c2e2499f8c9a 0x189425284189493))) (q (q (w 0x574047818a94b7 0x26418287709583 0x8d4560818b0676 0x2b0c0a488fc9587) (w 0x108428a83ed083a 0x296c44c48fd9582 0x8dc20786269587 0x29c631a8a709603)) (q (w 0x20c2590c3490dad 0x1fcc5b7c00914ae 0x252e2ab894a9743 0x75440883810625) (w 0x2441881e303ce 0x21245828838980f 0x1c246038c671296 0x31461bc898c980f)))))) (q (q (q (q (q (w 0x301a53ec55714f9 0x7a40f386bd0db6 0x301e5b787f309be 0x23f44268d7b1091) (w 0x3622233c467160a 0x314e0c588fd8292 0x119e2338839014a 0x63c0c580a50ab9)) (q (w 0x119e233884498b7 0x79462fc06904a1 0x119c4168c5303c6 0x19b437b4467908a) (w 0x71c020848507d6 0xb841364c5389ee 0x11243218ba5168e 0x167c28d838907da))) (q (q (w 0x13dc28a818d0aba 0x317c42287f309be 0x1b6c0f288fd18a6 0xc4c1bc81e90d7a) (w 0x21144f9881103c6 0x301c26f80091062 0xd1c41681e716de 0x301c5b787f308ce)) (q (w 0x78c0f3831684db 0x3f4233c0091062 0x301c422827904da 0x2e82136cb6f0fe6) (w 0x267c13686d30696 0x9b6136870504da 0x26d213cc34b18c9 0x1b0428848fd86f2)))) (q (q (q (w 0x26d607e8a8e933f 0x2a3e2a68d090a19 0xefc33385f51091 0x1b0428886f912ae) (w 0xde40f481e312c6 0xc5c07e826d107a 0x20c40f181e70626 0x127c2ee45f58012)) (q (w 0x17d638485f4968f 0x13945d0c6dd0d79 0x1642603c1e903ce 0x25fc2e38c5388e2) (w 0x1ea442d859d180e 0xc4c1c081210e6a 0x79c2fa884508ce 0x9b40f1800b000a))) (q (q (w 0x1654e80091062 0x2e26a85490bb9 0x48c24686b3137d 0x16002885a8247) (w 0x9b625182350835 0x34720f0c85303c1 0x128434845f582b6 0xf92250c6a70d5e)) (q (w 0xde437c4735808e 0x301e52b883c90a7 0x317e33984cf0d5d 0x1be2632c5451279) (w 0x35ea65dc6731676 0x1b941ef81e10822 0x210433686f716ba 0x13243544ce3800a))))) (q (q (q (q (w 0x185c372867f03c2 0xf7c178884d0dee 0x1f5c3228ce30cda 0xefc2f9876f1092) (w 0xde40f481e516ba 0x79c18b80fd0626 0x20f429a884503c6 0x20c40bb882d14ae)) (q (w 0x5de00288410012 0x79c27d8ce70ded 0x2f9442241e183d2 0x78c189837903c2) (w 0x2c14424866d03ce 0x216c004883108ce 0x1fcc29d883d0a82 0x5de002884102ee))) (q (q (w 0x151429b8c070fe5 0x1442081771072 0x33a20bbc0091062 0x9b419d41e182c2) (w 0x13c455683050a5a 0x351c05280990ee2 0x210406d83470322 0x20f20f4c177000a)) (q (w 0x9b63f98b6f12ca 0x1442080fd03d2 0x1f5a0f4c46702ee 0xe04170881103a6) (w 0x93c0bb80db031a 0x2e94034831303ca 0x7a4416831701fa 0x78c004883103ce)))) (q (q (q (w 0x79c18b80fd04da 0x5dc002884103c6 0x2c1a002c0091062 0x13a46754009868a) (w 0x5de09d8d6481b7 0x34520f1c5371a5d 0x15142fa41e58aa2 0x7a61a08b2283cf)) (q (w 0x352a136c5571121 0x18e46b54467868e 0x17d632b8d6e89f7 0x2b0232bc34d1aa9) (w 0x15244304771868e 0x1fce00b8c828faf 0x3282408c13b1651 0x1c24672482d947e))) (q (q (w 0x16e423285bc9063 0xc0618086568b73 0x35da2dec471179d 0x1144bb46578c82) (w 0x161c22d48398896 0x17844f0483d8b02 0x140858b669083 0x2f1c3608ce0908b)) (q (w 0x5041c986f50df2 0x213600f8c0c9093 0x96c21f86ad0d1e 0x120c10d83e704ba) (w 0x1444193828b008e 0x1b940f582a70a1a 0x199436086c30dce 0xe4c4b78bc70df2)))))))) (q (q (q (q (q (q (q (w 0x27243fe425b8282 0x314441b425d9566 0x80c18b443f90ae 0x894036825090b7) (w 0x22460028c8690c3 0x1aba4bbc3490da5 0x6a24e4c67505de 0x2c5410d81c50022)) (q (w 0x2ace372896e94af 0x1b2a560c64f13ad 0x120c37c4b058bce 0x2c561a286d4960f) (w 0x283c2818d7d1079 0x53428f4b23800a 0x25da594c3f509ce 0x1d741714b678c9e))) (q (q (w 0xfd430a475d800a 0x23645bb4b6f8bc2 0x19d41c886f891b3 0x13542a485d296ef) (w 0x23c1198264974b 0x57c0ad87c2979f 0x5c0078146980f 0x5341fd89ca981b)) (q (w 0x272e00288f90a36 0x47a610c1431841 0x320e002870d0e5e 0x31d2643c28f0411) (w 0x49c0c74c75826e 0x32246a24ca182b6 0xf9c2884c898276 0x16942cf88c699c3)))) (q (q (q (w 0x17cc6af85ee99c7 0x2d1c2eb4ce58d6e 0x339e26785d8968f 0x3572675c5350a15) (w 0x1742984d1585fa 0x102c5554d1d80b2 0x1b742d386fc9557 0x5442d4851c9a5f)) (q (w 0x352e3c384009a7f 0x5247fc2f711fd 0x14426aac4d1098e 0x11c42e34d5d8d8a) (w 0x1450e4d5f8b92 0x66e002819a943b 0x222255ec0051579 0x144b84889800a))) (q (q (w 0x2c5e0028b1692e3 0x32386c0050e19 0x14388400d800a 0x2cce0028b328e23) (w 0x1c4a38dc0050e35 0x1438c4713800a 0x1d5e00287568e33 0x1d4a3acc0050eb1)) (q (w 0x1438b4753800a 0x1d3e002874e8e2f 0x2eba58dc0051635 0x145f44baf800a) (w 0x256e002895a97d3 0x1db25f0c00517c1 0x145b6476d800a 0x2f0e0028bc296db))))) (q (q (q (q (w 0x1c925acc00516b1 0x145cc4725800a 0x2f2e0028bca9733 0x21d2655c0051955) (w 0x146be4875800a 0x3596259895a800b 0x2c826b5c12d0f5d 0x14ec4624d6f8c92)) (q (w 0x154c4004d77901a 0x99a6bbcd770a72 0x87a6bec08f0466 0x151c3ff4d89954e) (w 0x1c145b34d8f9156 0x49409888969b2b 0x36660a4851c9b2f 0x314c6cec7650f49))) (q (q (w 0x24fe318893e9b3f 0x8a26d0c7190ead 0x3845d387190e96 0x1a1c38987c09b47) (w 0x23bc4df849707ee 0x2e4c16f895a9b4b 0x36a62e48d5f1b4f 0x35de3668d771b1d)) (q (w 0xc4a6c7c9090675 0x18cc3124dab83f6 0x288a6d6c5e5046a 0x7ec4334a2385a6) (w 0x12b406b4daf917a 0x36c633a82a50d52 0x21042f884770cd5 0xcea6d9c1fb0bc2)))) (q (q (q (w 0x1bdc5f786c3045a 0xcec116828a9b6b 0x36d26dbc6c30dce 0x6a40e24db98cda) (w 0x44021803f0353 0xa9c14e86a8838b 0x1c7e386871e9b77 0x1c643a04dbd810e)) (q (w 0x1d241144dbf840e 0x16b43814dc18ea6 0x2ebc2b68d8a9b87 0x16042e34d8b8d7a) (w 0x23c0c94dc58b2a 0x371e6648895112e 0x7c00a801b0f9d 0x133435248cf919e))) (q (q (w 0x1c6c22d4dc98ce6 0x12cc1f7842a9b97 0x13c40b1852c9b9b 0x374633686ae9b9f) (w 0x1bc26e9c1fb062d 0x43440e4dd58d86 0xaac0e34dd7822a 0x7b451542ad855a)) (q (w 0x2bd26ecc6291457 0x34740c64ddb8686 0x58453c4d1d82be 0xc540178dbe9bbb) (w 0xfbc28d4dbf8626 0x143c54ddf8b5a 0x5b26f0c3f507ee 0xa1c1cb4de382a2)))))) (q (q (q (q (q (w 0x7fc1894de584fe 0x37a61a08a249bcf 0x8de11b84170c4d 0x320a6f5c545134d) (w 0x16543c64c8381c2 0xadc3434ded8b36 0x4dc1a18af09bdf 0x37ce1e08dca9be3)) (q (w 0xf6c09c85510a25 0x144c01b84469beb 0xd0455b4df787b6 0x37ee0a185109bf3) (w 0x10026fec05d0831 0xcea6ffc78d0f06 0x3b40ca4e0182c2 0x4540b74e038326))) (q (q (w 0x352e38d8d4a9c0b 0x295619f83ed14a9 0x35cc3014e078c56 0x4c40c54e098c0a) (w 0x1860308ac49c17 0x63409881250771 0xd0c6444ac583a6 0x13a46754c8985fa)) (q (w 0x38362748cc099d7 0x141256ecadd0a21 0xbf419b4e0f8622 0xbc1024e118682) (w 0xa5414c85f09c27 0x10402281c09c2b 0x385e15f895a8383 0x38661bd837f0eb1)))) (q (q (q (w 0x25c270dc8fb11dd 0xcfa70ec2f705f2 0xf144204e1f874e 0x388e0fc82549c43) (w 0x38961cc8149067d 0x21255fc3f5157d 0xa541da471f8e3e 0x38a604082549c4f)) (q (w 0x31ae2978c6b0319 0x362715c971049d 0x19420d40d98732 0x23ae48588ea80cb) (w 0x2ce2716c13b064d 0x71410d4e2f822a 0x38ce1e285029c63 0x31362f98c4d0bdd))) (q (q (w 0x38d62d086810df9 0x146a71bc7410409 0x38e61fa84e50b4e 0x38ee0fb82db04a9) (w 0x35e25c8cb91097d 0x38f62f08bd50a32 0x38fe0fe83cd0be5 0x390611283fd15f9)) (q (w 0x12dc21884750b95 0x391601785f29c87 0x12dc1e18bd90b95 0x1bc388875a9c8f) (w 0x2d52724c2e300ee 0x1d438c4b55873a 0x135c2ea4e4b82e6 0x393e27387129c9b))))) (q (q (q (q (w 0x39460a681530e35 0x1d5a729c0630831 0x71a72ac3a1073a 0x125c22d40b5816a) (w 0x27f609f89fc9caf 0xb6c16a8d5f1ac9 0xe8c4e18c93131e 0x396617089ea9acb)) (q (w 0x256a72dc6b10c2d 0x2647054e5d8922 0xae415f86169c17 0x398609c81909cbf) (w 0xde432f86650ded 0x12d44ad465f91d6 0xf1449a46659736 0x1aec4f948eb941e))) (q (q (w 0x474389493594ea 0x1b40a9816e9cc7 0x399e02b82529ccb 0x3952734c40100a2) (w 0x320a735c3b50706 0x137c47c851b00aa 0x940fe82549cdb 0xd6414a875683fb)) (q (w 0x94c12a87190572 0x5ac0a983b3076a 0x93c71382089cdf 0x1c6c1fe851e9c4f) (w 0x13452f4e719ca2 0x297e11283fd04a6 0x27043bd8e551b85 0xd6c1d64e7387a2)))) (q (q (q (w 0x17ba73ac2fb06c2 0x1e341e584ff0bea 0x23e428f84950ae6 0x40c08984df1cde) (w 0x1c4c73a86bd0cba 0x44c26f8e710e32 0x15ce2f08a5f0206 0x297e1e58bd909fd)) (q (w 0x197413d87550d79 0x2bf424b868884f7 0x2e5c5d6824515f2 0x1d565d487bb0f8e) (w 0x2f6622d85a717a5 0x2be432c86810eae 0x1d545cb8bad048a 0xb6c73887190f76))) (q (q (w 0x44c5cbce4105aa 0x137c2f08a5f0206 0x28c63848a309cef 0x272e4e583fb1761) (w 0x2be412781f71579 0x9ec4e5878c9763 0x272e26f800d0e26 0x39e63b287a50b1d)) (q (w 0x378a73dc4550b1d 0x378c73b83090ae6 0x147c0368e669cef 0xeaa733ce510e36) (w 0x9d473ec2b9070e 0x5ac71d82530456 0x147c24a84009cff 0x147c24a8e689d03))))))) (q (q (q (q (q (q (w 0x39ba741c4df11f2 0x1c443a3822b04ee 0x3a0c0b5815304a6 0x44c26f8e670f0e) (w 0x39fc47c416b8206 0x116c3b587470ad2 0xfdc1f787130e22 0x283c2de8ab5142a)) (q (w 0x399c0b58b69078a 0x44c087830909be 0x54447c416b8206 0x39be32d827a8ed7) (w 0x1e1c3b581511d01 0x40c08984df0e36 0x54c03681709cff 0x12fa73fce7f1d03))) (q (q (w 0xfdc1f7871b0f3a 0x2da41e285bd142a 0xb8408181131cfe 0x5ae6f18e7702d6) (w 0x17842b98a5f172d 0x15ce081811309be 0x171c24685810f19 0x137c2e4851b1abe)) (q (w 0x20f42de85ca8f3b 0x39bc3ce859b1bda 0x54c7288713001a 0x2046a54b9789be) (w 0x147c0b8859b00da 0x15cc26f8b9711f2 0x40c089830902d6 0x2a74439416b9bc6)))) (q (q (q (w 0x13fa0b5c16b0ae7 0x1c6c41e845b0796 0xd861b082fa972f 0x94412a82b30455) (w 0x5b4728883c9cef 0x39fe26f85010b36 0x147c741c05704a1 0x163a742c15300da)) (q (w 0x9bc17d4e878f3e 0x1c246e8426f8412 0x1c246914dd18c86 0x3a2646e88d31a47) (w 0x824129826b0455 0x39da745ce77190e 0x123c22d4e8d8e9a 0x344488e6f1416))) (q (q (w 0x2eac28c814d1ca2 0x32f4732850108ea 0x140c184816b0ed6 0x3a12732c16d09be) (w 0x1d0c733871b190e 0x341048e849ccf 0x8261388e6f0e7e 0x732138c35b0d79)) (q (w 0x2fc1cd83af06ba 0x1af20e6c2d517c2 0x39d41ac86110dc6 0x7341da83b31c4e) (w 0x1ca438c8d4b0e82 0x280c5b6806d00f6 0x82422d847109f2 0x44c0818e670a3e))))) (q (q (q (q (w 0x16c427e84df0612 0x1dac28f84950ad2 0x137c0b58e6502a2 0x1d1c3a08e8a8413) (w 0x20aa1aec7110e32 0x1e4435e473f9d12 0x389c73a83590c22 0x34fc0e683b50766)) (q (w 0x114c5b6872900f6 0x399c3be84ff07a2 0x1b46a587190e82 0x40c08984df0a3e) (w 0x16c450180810612 0x1254732816b0412 0x1dac26f81510a3e 0x944643825282d7))) (q (q (w 0xa42128890839b 0x39fc01481728413 0x15ca394c4df0a06 0x39ac1d9416b82d6) (w 0x39965e98e2797c2 0x7ec733c3810631 0x39fe10481729cd7 0x163a742c6130e05)) (q (w 0xfec4ad445988b2 0x3a3e38c82fa9d13 0x1dac08a85b1110d 0x17220b5cde302d6) (w 0x3a4e41e8e91891a 0x3a561bf81ff0631 0x1c04381856d1cad 0x394472bc7191caa)))) (q (q (q (w 0x11d408a83cd1d2a 0x378a74bc153029a 0x15b45484e99822a 0x3a1c3c48e649d37) (w 0x1c244a54e878ec2 0x125c1d18dc29d3b 0x140423a8e9b1d0e 0x370e26f85030a36)) (q (w 0x1c6438d87551ce9 0x1d562f086bd01ce 0x8ac13a826b1cf9 0x39dc04282e1049e) (w 0x1da43a687230bd6 0x39c3c087870d7a 0x1543aa8d4b0802 0x161423a851b04eb))) (q (q (w 0x5ac26f84550ada 0x17ae1e283cd11f2 0x116c391c1550e35 0x370c0b5880e8eab) (w 0x2be61228af88ed3 0x39d65bf8689175a 0xd0c6ed89cf1399 0x111273ec65f10ba)) (q (w 0x39f2743c63709aa 0x2f841d54e7d8e12 0x39f60a48e7c9d3f 0x370c3b485e911f2) (w 0x1112750cdc311a6 0x3a1c4404ea38c6e 0x155c3aa83ed07f6 0xefc750887d1436)))))) (q (q (q (q (q (w 0x23e428d805508ea 0x370c2f583cd0bd2 0x1da426f85010a06 0x39c006827a8bd7) (w 0x17ac32e865b0d7a 0x146c02a8503079a 0x1af213dc8f909be 0x15b469784010c1e)) (q (w 0x39942c745eb88aa 0x1ddc3bf87a30bd6 0xf4407387730ef6 0x146c02a84751122) (w 0x1cec3a48e8a8eab 0x3a6c3b4c7610f1a 0x1d541f7842507ea 0x137c28d805508ea))) (q (q (w 0x190c357475591f2 0x135c6e8477f8cda 0x95416982e10fa6 0xf1c01480330ffa) (w 0x203c40288030eaa 0x370e3a68e8a8f47 0x137c28087a30a05 0x4cc1a189848f47)) (q (w 0x1e2c39d8dc29ba3 0x17ac74445e38bc6 0x1d1c3a987510456 0xb6c5f087850e9e) (w 0x95412882b317a6 0xc1e380290066 0x146c02a84750eaa 0x22422f5c8f909be)))) (q (q (q (w 0x1d4602a847502aa 0x178c35e856d0ed1 0xfd42f1c35d01ce 0x137c3a883ef084a) (w 0xcea3a8c05508ea 0x1af417a87558686 0xe6c0e847698ada 0x1cb42c780bf0336)) (q (w 0x1d8422d895b0f3e 0x1844746878a817f 0x6640e8472d84a2 0x1e843a7858f0736) (w 0x12641fd8e770e8e 0x137c3968769017e 0x88415980550292 0x95416d82e104a2))) (q (q (w 0x1d440148033110e 0x137c28d847511f2 0xfbc6e540bf8bd6 0x2fc2814199878e) (w 0x9ec3d184df0a02 0xd0c19340bf82d6 0x17ae5e688e884f7 0x1c6c72b40bf817e)) (q (w 0x1a7c34c84448e5b 0x1fc41c986f712de 0x184c5d847518b12 0x125c3c48dff17c2) (w 0x2f4c3a886db0dfa 0x203c3fe858107da 0x13dc36687f90ac2 0x146c02a816b0a2a))))) (q (q (q (q (w 0x1da62e088f909be 0x2f4c16a8e9112b5 0xfec111895a8f47 0x1e8e16d87a29b87) (w 0x2ec46e18e150769 0x37fa5d8c5810bc2 0x1e8c5d88e579d22 0x137c28d805517a6)) (q (w 0xf1423a858111f2 0x37fc3e28e748f47 0x20aa5d8c2d50f12 0xd7c1b14e759ba2) (w 0x9d63c482750dc6 0x39d21b1c7130f39 0x1e763d186e38b12 0x28426c8b531101))) (q (q (w 0xb845d887dd11e2 0x12346494b5387da 0x286c5a982751763 0xf143b487a30f3a) (w 0xefc0b585e9079a 0x137c28d805508ea 0x9d62c4858111f2 0xf1c1f784250bc5)) (q (w 0x15423a84df11de 0x324c5c382548bc7 0x27043ca80290066 0x1da62c084750ec2) (w 0x146c13a85e31762 0x209a13ac8f909be 0x9d440488831ba2 0x140428180bf0b12)))) (q (q (q (w 0x2bda05fc16b09be 0x8fc31342758cbe 0x1b6c5ce83388bc7 0x16142c68dca8f3b) (w 0x9424947a38232 0x9401782548927 0x39dc1d18e84904f 0xb5416d87530e92)) (q (w 0x94017882704a2 0x6cc4854af780aa 0x2f345e98af71906 0x146c02a80bf02d6) (w 0x1d525a9c8f909be 0xbf419d475585fa 0x8843aa880e970f 0x39b4012802f04a2))) (q (q (w 0x2123aac8f90292 0x8ac5f08253019e 0xfec0e8839f0736 0x1e8c246849907de) (w 0x3439087471cde 0x6c40d787110e32 0x15407087550232 0x21647c84df0a36)) (q (w 0x33e32e865b0d79 0x2fc0b58b530109 0x196e73a880e8363 0x6c23aac7471ced) (w 0x39bc73241b18612 0x15400687190612 0xf0422d4b538a36 0x320c0708b529763)))))))))) (q (q (q (q (w 0x1540d884ff0062 0x2fc47c84df0a36 0x1d4a0d8c16b0612 0xdfc18c42d785ae) (w 0xea44fd4b5383ea 0xcc18b831904aa 0xaf43a94e858052 0x1c0c188837f049e)) (q (w 0x1c645f083a3075a 0x3a2608e81090e26 0x2d4c23a8e850e59 0x1c64732472d8a06) (w 0x38402a8af71906 0x5ac05f888317a6 0x23e426f851b0362 0x7d414883188363))) (q (q (w 0x2bdc5be875295ef 0x125c36e845a95ef 0x822732c7030e02 0xc6412a86b91c2a) (w 0xe943a981f5062e 0x8265e98af71cca 0xb541d487591cc9 0x1b7424b8e7895ef)) (q (w 0x94a742c7010e06 0xf4421283f50456 0x39543a9877b0e92 0x7ec57b8e850742) (w 0xbe418b831514ea 0x1545e98b530e5a 0x11d45e688f90a36 0x2bde26f85010a06)))) (q (q (w 0x140457b80030e59 0x23e426f851b00aa 0x2f4c7444af7979a 0x6646f08ba09d13) (w 0x42426f83c50782 0x2f347448af69d1b 0x137c28d80550362 0xf141ae4af791f2)) (q (w 0xa64335435d8062 0x3a260fd88350632 0x140428184750411 0x146c02a871b0e26) (w 0x39da104c8f909be 0x82274dc42507ea 0x7ec1e6831705f2 0x750c4df0a06)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842018980395655174),(4,136901949825159),(5,1153045213960806560),(6,220453289377796),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(26,65288930955623952536486021),(47,22541666254865),(48,7969822193993922060423),(50,1035941177416278183),(66,30076339221004619855995887285694562325),(85,950360688592978068),(90,505136361888357663348114980996),(91,515044718053547161499015979150),(92,99517144965253),(95,415984426674310860656351715348),(96,38884340957047103400135936313234882695),(103,7181320242),(105,7047444454062500708488),(108,101166210342935),(109,1121518367436087446),(114,1153058950339117124),(145,572010484829134927),(179,117657945956485),(181,92364815900697),(187,815235655193903188),(204,17614096576441723279870478517683765254),(205,32039412254162035220389915),(208,8080475631340185878675),(212,65893393982524857099894924),(216,415986241059195988879547465769),(218,265728322678456332),(220,102265387180181),(224,8043667713235424002181),(226,8043627195132965789829),(229,981902380337037398),(230,88255274414892394825711620),(240,972895731106570393),(241,125908511531209),(242,1031441426146336915),(243,1040449724912705683),(244,99517144924293),(254,454889953395122181),(258,10773132750418941878276),(259,10773348923201055662084),(260,21103644601262551217826191208377106436),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(271,1026919682631049348),(276,1324083581899038726),(277,1324114368627269638),(283,8560329705974398263431),(288,1035923583082487942),(299,9187550532977523703905),(301,1153046863228084381),(302,900803498021822473),(310,1031448023216103557),(311,1000343807017002160010809196548),(312,549493036112388155),(313,130298906689572),(314,9261094286850977448086),(316,16711950489),(317,846776247694598292),(318,53332622827593),(336,9445786911418067828898),(342,1067448230181314708),(343,6936768500367971557521),(357,1031442526463664276),(363,119687567112827634096349201),(381,1819486138784964626),(384,1031423831812808851),(407,454892702174330888),(430,16949381131834089396209490820065198086),(432,1819488887564034066),(433,262472608248006018791530086404),(441,124258908332187),(442,3732359554131425686026994426912836),(452,14026547294),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(498,954875284611965060),(499,1026932878649892996),(500,1026937276696404100),(501,1026937276964839556),(521,8302007728900203028615),(524,963883583378350214),(525,1035941177416278150),(526,1035945575462789254),(527,1035945575865442438),(539,9194119190),(543,1152977034507886633),(555,7181475876),(556,12839415813244776448028),(557,1837526928123871308),(559,923326993851793540),(561,932334193106534532),(563,136903493230745),(564,986377388634980484),(565,119860593524899),(585,22542538678277),(592,9445795942810135167150),(634,981902380739747986),(636,360328106927792153),(637,1040432680737775752),(657,8523538515),(697,92364815532057),(701,122608030015634),(732,15034212566),(734,55531042119757),(749,9445746397715736633504),(753,1044962122311188615),(755,15436906723),(757,876638),(758,8523317307),(762,1837528577726980174),(766,9445854487955084320916),(811,136904567062696),(813,99514258259992),(815,235),(816,131407076188334),(817,8560262142083443769477),(818,262472608100405039658971791377),(820,200118431940684),(821,200118431744044),(824,1044961022799421613),(828,1044961022799618212),(830,8560320698775009263749),(835,1648378493358686254),(836,1648386740299874350),(840,131407076245678),(871,1071986469257216060),(881,6678410474701588242517),(902,213856219611140),(903,328785315336847385),(904,216055242866692),(905,218254266122244),(906,454914145604149268),(907,1751958533056086060),(908,222652312633348),(909,224851335888900),(910,7748447747163028619411),(911,21761550277852453192908804),(913,1842020077893894148),(914,25389360799404313821626372),(915,124801818337316),(916,32040113316027771843190804),(917,3318031),(918,1416241615450584472436519970609000497285316614),(920,108312969494662),(921,414377896640176147),(922,954875284611965093),(924,3350811),(926,3252517),(927,815220808498282524),(929,3350821),(930,3186983),(932,3252519),(934,3350823),(935,1769972931565568044),(936,340318260154079270025529343096641676812312),(937,1783483730447679532),(938,14462706743492684611590),(939,1819512527466643500),(940,1842030525603495980),(942,121332028120386467543837097988),(943,3350833),(944,1751958535203831884),(945,1769972933713313868),(946,1806001730732277836),(948,17614299425298978839803969412159545385),(949,51682885672985),(950,32038784983802034472189980),(951,436889300592959505),(952,761196308224704647),(954,454889953395154949),(955,3252549),(956,3285317),(957,3318085),(959,1153047412648517808),(961,3252551),(962,3318087),(964,1824016129241759820),(965,224307217989731),(966,1783483732595425356),(967,222108194734179),(968,1837537925454839866),(969,1071984270167023791),(973,3318097),(974,9261094285200233324638),(976,3219805),(977,262471398990104447652812963846),(979,3318109),(981,80273342496875),(982,572017632124526614),(983,756685010740740136),(984,1026900988382969956),(986,900800198816596040),(990,954843394345042004),(993,80273342496894),(996,963850593599782998),(997,1035908187637710950),(998,684627416702812184),(999,1008886589873487968),(1000,810728206269186100),(1003,8301994210401719582854),(1004,657604719426961424),(1007,8634116662475946819734),(1017,8486475169636828758163),(1021,1153041915627348168),(1029,981897982155882520),(1032,65289853387405978967785604),(1036,54429382639636),(1043,26391030702085),(1046,557137400394735482188583993492),(1048,574473095302137705067057823920),(1050,486444288650321940),(1051,486444289657053225),(1052,574473094970082794893888102536),(1054,15053020599040051159118),(1056,463926291520200745),(1058,1823973793681547270),(1060,1153047412983898269),(1062,8634058124478226407589),(1064,1062952874676174942),(1065,17181802557),(1066,454900949786730532),(1067,454900949786730537),(1069,454892702778163205),(1072,463893304023654407),(1082,262461424171356899302904479748),(1092,262461424171356899304313880582),(1093,8449581680390435315848),(1094,68915560935102388437680265),(1095,1117012568181407864),(1096,30225949719762040749342724),(1097,887298197302730884),(1098,1116976830361927800),(1099,1116972980930379896),(1100,1044962122311188649),(1114,981901280825409620),(1121,972895731106521223),(1127,1008926177124515936),(1132,1026940575633997924),(1139,81918515552281),(1141,454914145604149284),(1143,463922444504809545),(1144,463924093772251215),(1145,16779149373),(1146,46732801155094),(1147,104465954152598),(1148,51682885672982),(1149,69825297276990),(1150,103913848479780),(1151,382838957635182617),(1152,463918595274473480),(1153,463922444504735766),(1154,7564052382712138514580),(1155,1076464776492998806),(1156,1071984270166614182),(1157,1040444),(1158,51682885394454),(1159,138003206545556),(1160,1153051261476184212),(1161,50583374045204),(1162,1013428127551529110),(1163,7969952822025367224453),(1164,968391031363379333),(1165,53332152991769),(1166,130304208306228),(1167,60480052568134),(1168,977365239832674376),(1169,977347095474798616),(1170,977365239832772680),(1171,977347096280104984),(1172,972894631594729625),(1173,1153058408301666473),(1174,33551602663466231273193518),(1175,1153045214564909257),(1176,977365238222061640),(1177,977365238222078024),(1178,53332018634781),(1179,127558718603460),(1180,8707894651363880632489),(1181,8560329705974398525606),(1182,8523368657784919367830),(1183,1071983720276877513),(1184,972894631594926281),(1185,977365240235425864),(1186,1153058408100339896),(1187,689132662241525788),(1188,972894631259349140),(1189,1153045213155164313),(1190,6198795141428650868776),(1191,7379386762146062336052),(1192,1153058408234393753),(1193,9150274193224595308596),(1194,67626743660580),(1195,17181745340),(1196,689132665060360244),(1197,32039854985043497118449708),(1198,1067469673342738564),(1199,846777897163399315),(1200,7933005284632488460420),(1201,17181917245),(1202,118761685950612),(1203,70125040170545079710187655),(1204,855785095612776583),(1205,7305671843998910709895),(1206,55529901023268),(1207,140754267054237),(1208,262474420308376188456381071364),(1209,1564720),(1210,101715093651496),(1211,140754200363177),(1212,1053947328648847525),(1213,17181548732),(1214,977365239832690760),(1215,69825498636368),(1216,571989054014914218706867503236),(1217,1071984270166769833),(1218,101167217746068),(1219,1153058408100176025),(1220,855785096015585430),(1221,1044936279962443912),(1222,17181409389),(1223,69825498669118),(1224,1153052362061684944),(1225,116010826121366),(1226,123709756727450),(1227,46733808001044),(1228,968391031027835033),(1229,1126021967331434643),(1230,1153049061915730089),(1231,138003005079700),(1232,84122774044798),(1233,8560329695525748785224),(1234,29140413816852),(1235,65289410570967669760229521),(1236,1450044),(1237,136901613223960),(1238,1121512867863625752),(1239,65288783381671362859958405),(1240,8560320698775009566884),(1241,1017933926738911410),(1242,118761550553109),(1243,8560262144832491298952),(1244,16712007896),(1245,29138735923205),(1246,45633759518740),(1247,572010484829143110),(1248,262473514794756239832910438404),(1249,1040432),(1250,1450111),(1251,4685968450061643268132),(1252,1153049061915730065),(1253,140212620040007303754317210332461541670916),(1254,9445759889820773425320),(1255,1053946228801650850),(1256,454892702644117542),(1257,40134926082070),(1258,109406776270916),(1259,16712007864),(1260,101167217803412),(1261,572010484829167686),(1262,1044961022799618244),(1263,1053946228331790493),(1264,454917442998018089),(1265,8523620432),(1266,59380406575172),(1267,486444291267928132),(1268,137454121795771),(1269,3557163037),(1270,101167217746053),(1271,54431530385428),(1272,124259512500402),(1273,436895898602479645),(1274,104465953898547),(1275,896286151345365074),(1276,414377900465627161),(1277,69825297104947),(1278,1031443076219117701),(1279,1153058409375523029),(1280,29139004497928),(1281,5838675976),(1282,47833655091225),(1283,7379508369781562966041),(1284,900789200545456153),(1285,360328107062009881),(1286,8412530502476195242009),(1287,454914145604223049),(1288,810733700538114069),(1289,40134926082068),(1290,328801260268757017),(1291,136901613830196),(1292,22541666271249),(1293,8412616116498780954676),(1294,38387896255756103330676780),(1295,1071984268623085677),(1296,10133643284),(1297,1071986469256175665),(1298,103366442524836),(1299,1017928977325973682),(1300,579425762190514891892708401302),(1301,8634116660276118233255),(1302,136901345706132),(1303,67627213692996),(1304,1013409432967815316),(1305,9194119188),(1306,127558718603428),(1307,382843355278901268),(1308,7379400237759766667285),(1309,837770697707470998),(1310,972895731106496665),(1311,828761849185280148),(1312,382835108740366361),(1313,71333560125763489279221905),(1314,6936696433976766767237),(1315,136901815607460),(1316,3579091739247060246597),(1317,1044961022799356068),(1318,108307600261140),(1319,436895898602676292),(1320,46732801155080),(1321,53332622876701),(1322,7342659923133277651031),(1323,4624929188316085767854326434472084),(1324,9999425558),(1325,574474002033391393989526339718),(1326,16779149360),(1327,454917444139106381),(1328,117112082825237),(1329,1067457028019355804),(1330,3726571094801937383449),(1331,40133852299269),(1332,8523317296),(1333,963862685744357416),(1334,137454121820307),(1335,62870046267194771252543621),(1336,1121523315103957145),(1337,8523161617),(1338,46732801359901),(1339,8523825246),(1340,999917878962200726),(1341,136904768659609),(1342,68009493773195773224362132),(1343,4026867729),(1344,136904768675993),(1345,136901614051380),(1346,572011585011900486),(1347,1153058409375506585),(1348,1153058409375604937),(1349,140754200363189),(1350,90713736257556),(1351,9445746392766054867092),(1352,8523825239),(1353,59380406312996),(1354,8302007721203017785480),(1355,1121523864994226360),(1356,572013783363952665),(1357,495452589698629654),(1358,8523538457),(1359,1153022671824756909),(1360,8302007721203018006664),(1361,1153058408905744568),(1362,136904701649080),(1363,1564845),(1364,1044962122512515238),(1365,8523409192380991725769),(1366,118761685827731),(1367,454910296507842580),(1368,1031443076219551949),(1369,140752186679453),(1370,7181475908),(1371,7859141737249454235781),(1372,109413756452999),(1373,6936754985170774499476),(1374,38387490413869084560539692),(1375,463922444504735782),(1376,16711614633),(1377,574474002033391393987513073798),(1378,4381493223491685054086858595696774),(1379,65288783476258500376731781),(1380,9445746394416463552672),(1381,9445746394417134690464),(1382,9445746396066469306528),(1383,65289410679057909577621637),(1384,1040455769877504071),(1385,576949881743031782161312530582),(1386,101167015452695),(1387,77378189259869824916013124),(1388,1040435979876712623),(1389,1013431976379195542),(1390,7859258812692656046116),(1391,140754267447484),(1392,463918595878494230),(1393,136904298799288),(1394,69824827531286),(1395,1022420481855627428),(1396,9445746394416463446176),(1397,127008962560166),(1398,1040432680938946695),(1399,9187505472788638302376),(1400,8449437547608159715461),(1401,131403989008559),(1402,101167217893526),(1403,415986241059204999927227392041),(1404,4058747622506346389541),(1405,101167016493119),(1406,56631627399206),(1407,463926292795432998),(1408,8560329705973458739335),(1409,101167217688724),(1410,1126026365982359730),(1411,140751247286460),(1412,1044961022799618249),(1413,1071984270167023814),(1414,8523259933),(1415,972895731106103367),(1416,1130533264211607716),(1417,1153051262348460196),(1418,140754200232117),(1419,250093509938992619872183500836),(1420,8486403092793753395252),(1421,14647138180724011745284),(1422,1824016129577377868),(1423,1026930674659663941),(1424,136904768684201),(1425,17614319707706164455336195417526673414),(1426,63777626147688221615734916),(1427,1153045214564909263),(1428,463918595274121235),(1429,117112082432069),(1430,968391031363502228),(1431,846777897163571333),(1432,564557484216872355952596328596),(1433,32039670540121858879045636),(1434,56826302738913760392159300),(1435,490941842641748012),(1436,382843355748802580),(1437,1548415),(1438,7674638256168252833801),(1439,15839232179),(1440,1130522268155822230),(1441,15944596389893),(1442,6510305365),(1443,1153045214162182304),(1444,53332421550148),(1445,69825498669085),(1446,69825498669141),(1447,579421832775745762476176982148),(1448,5704458259),(1449,29140078370836),(1450,8523726907),(1451,17181409467),(1452,25389360799403214108672004),(1453,887303695062114436),(1454,118211795779732),(1455,1026932878649893029),(1456,65289927304980064185040958),(1457,972894631594729629),(1458,972894631594729605),(1459,17181909161),(1460,3726625152843020312601),(1461,119860593524862),(1462,218258762702873),(1463,495452590638293065),(1464,968356942811529342),(1465,118761551708181),(1466,564565040962561218607280554141),(1467,17181352109),(1468,1040449725718405270),(1469,69827176046639),(1470,69825296998447),(1471,490941842641748017),(1472,64986994540522037685321744),(1473,9999425544),(1474,110621398422651286210592814),(1475,101167217819798),(1476,490941842843090993),(1477,103366241058964),(1478,968391031027835037),(1479,486444287844851717),(1480,32040076400018327283007504),(1481,32039854998555396720361488),(1482,1040453574143418569),(1483,17614319707707675723309195290185089028),(1484,25390246441303524251942918),(1485,385041),(1486,105011884277854),(1487,8523218991),(1488,572011034853392434),(1489,77379960255384546129690686),(1490,1153045214564884681),(1491,56631425687559),(1492,56631627227183),(1493,46731995848709),(1494,59380540940324),(1495,262473817100029646078455365636),(1496,123314344715806503187587141),(1497,56631426293839),(1498,1548350),(1499,11953868506667541897220),(1500,59380540940356),(1501,119687567288490562035482697),(1502,124801348304932),(1503,55531578957860),(1504,4161232925),(1505,2150165702038093121361511979204612),(1506,118211795820692),(1507,1153024870847905940),(1508,8781695141208057897161),(1509,4021732513529488326700),(1510,8523702366),(1511,8560118005452407775367),(1512,117110136406173),(1513,8523595835),(1514,56631627014151),(1515,1837529677708247086),(1516,123315119551116292538335291),(1517,14610240190626971353116),(1518,1783486482179801134),(1519,1472735358306861132),(1520,1819512527466668073),(1521,127558852821167),(1522,8523620444),(1523,91820294217736),(1524,314468809981099630207420448812),(1525,50583642480708),(1526,8523726942),(1527,8707917140772768727197),(1528,454903699236519941),(1529,56631627382820),(1530,131400163344478),(1531,77379886576524883683410082),(1532,8523368657784785150088),(1533,1117012568382709880),(1534,972894631594729619),(1535,140752857825467),(1536,33551602609418087808172048),(1537,6510313551),(1538,9187505468939473985544),(1539,968358042658701438),(1540,828761849185075327),(1541,77380476881317701491212450),(1542,954862087519248519),(1543,70730573144651400432124101),(1544,14942434715138039472204),(1545,25841275027464),(1546,53332018831433),(1547,136903627808916),(1548,103366442524835),(1549,999917328870326343),(1550,999917328869679127),(1551,70126220933327874010955926),(1552,7859209291242790887558),(1553,8523395679932774949014),(1554,8560262138234951311495),(1555,586853704731496090487578239174),(1556,7969952822025031950483),(1557,999917878962102407),(1558,69823657410009289765077124),(1559,7564011834922329342097),(1560,68916557090809215412502669),(1561,136903493492920),(1562,53331616145476),(1563,1026922432013565992),(1564,40133852315655),(1565,56631627333679),(1566,1067478469435760772),(1567,463914747386470468),(1568,12027664488512367419431),(1569,11215841098488600633360),(1570,56631426162767),(1571,828761849185075237),(1572,4026900497),(1573,6510215247),(1574,88255311515560969450618884),(1575,454914145603756037),(1576,17180762173),(1577,12839352759550854438940),(1578,7859218307238809895077),(1579,53332622778385),(1580,77379554490087314904653984),(1581,41210611658986026705938331489403060372),(1582,1035950524204638342),(1583,1153049063056842928),(1584,16779149537),(1585,16779092193),(1586,8523364151435908554902),(1587,17181917413),(1588,454910296508121096),(1589,38219686411668413205998678092641648788),(1590,569520428118590078569229238409),(1591,9445777926760882086064),(1592,130298906689604),(1593,999917878962176153),(1594,65288783476248604302254213),(1595,16711876792),(1596,7969961822626411495577),(1597,63778253305456582278062212),(1598,6510313559),(1599,1035950523265114246),(1600,569517707998579934010404946054),(1601,15717068780757343856017412),(1602,8560194582591139020881),(1603,10773348927599706152964),(1604,8412674663849263308932),(1605,68915560935102388437680260),(1606,120410819035284),(1607,55614388154938324832272447),(1608,140754200355000),(1609,6510272592),(1610,1062977070912282788),(1611,4685936918815998386249),(1612,16711983288),(1613,463922444504834121),(1614,972895731307823254),(1615,6678478045741919027240),(1616,65289927187903518518485139),(1617,7859128219301800099880),(1618,1121527164602982497),(1619,490941842641748005),(1620,32946955268203781080842308),(1621,2150168177918503742550628840448004),(1622,118761685950660),(1623,1121523864994128056),(1624,454917444139032612),(1625,463926292661215268),(1626,1031448024021876937),(1627,123709488275604),(1628,9445795942809799827632),(1629,17181548671),(1630,52232909922324),(1631,1126026915805282482),(1632,118761551708293),(1633,8449631216137508806790),(1634,46731190542358),(1635,4161085457),(1636,65288783422205409042309253),(1637,64383048373767858728108166),(1638,29139004497942),(1639,1121520017173315792),(1640,572010484829167645),(1641,1013427028241064089),(1642,1153045214564901065),(1643,972894630990553221),(1644,123709957603473),(1645,8781695141208057831625),(1646,8449455562006065258644),(1647,70126147096801536703266948),(1648,68916630976877348584063108),(1649,14362091615),(1650,1639365795270721604),(1651,1153045214564819104),(1652,972895731106570390),(1653,123709488275652),(1654,67708074128179588696260758),(1655,1121520016569286804),(1656,140754200355032),(1657,999917878962176135),(1658,668516033848837616197232099334),(1659,1121518367436087431),(1660,136904768757975),(1661,574473397570472581674774593668),(1662,71335183677961894706487477),(1663,130305551278212),(1664,959377234703327385),(1665,118211795853513),(1666,972894631594533017),(1667,118211795460249),(1668,17181597884),(1669,8597029514596345782420),(1670,1153058954366132379),(1671,1031441426146566297),(1672,968373436022988947),(1673,118761551200403),(1674,103366241099924),(1675,1153040266158547149),(1676,8781695141207319584934),(1677,34088887328785),(1678,67103352950413652806238343),(1679,4624924240484863793642370216673428),(1680,7563957791726800871560),(1681,125909182357661),(1682,9445795942808591663279),(1683,1564732),(1684,534855084371945943980223701127),(1685,118211795427476),(1686,118211795656857),(1687,69826371084375),(1688,999919528296767638),(1689,8560302678878136598664),(1690,4161183773),(1691,8560329682881567031432),(1692,65289410679057909309161607),(1693,15369773244),(1694,1648386740299874343),(1695,50033618206745),(1696,22542404427784),(1697,1040432680939102358),(1698,7859141737249454194841),(1699,7969961814927749488775),(1700,123160269275341),(1701,30830486416546749686530052),(1702,11878776892),(1703,16711852185),(1704,16711999672),(1705,51131451678741),(1706,8634089656273022886021),(1707,65289410679062857581273238),(1708,68009493773195773224362134),(1709,10884011393588319059984),(1710,124808865546388),(1711,6510329933),(1712,125906229469332),(1713,815249400096071828),(1714,314468810091798113995788337193),(1715,8449455565305607004329),(1716,4685936918815998386255),(1717,64381498707634834069553192),(1718,591805464962424588981524570308),(1719,136904567357609),(1720,1153058409375604949),(1721,887308094182588581),(1722,584377824689863841435209760933),(1723,1121515609998917656),(1724,10847149439983603220486),(1725,127008962560169),(1726,8560118009301034016903),(1727,8634089656273023344775),(1728,9445858994301812719778),(1729,6789194545579406041221),(1730,1013431976379072665),(1731,12027736547755672788998),(1732,1026925730481873028),(1733,11510507470966743607095885963048029403213172097028),(1734,572010484829167638),(1735,8781695141205238923414),(1736,8523538454),(1737,136904298913976),(1738,2039977),(1739,9150292209824074612856),(1740,83019436843090),(1741,16711983285),(1742,1571814550109012044),(1743,262471399174598938578800705564),(1744,32038674249289996760563716),(1745,255045268472649515252393877508),(1746,21103746020740325405992516473046843396),(1747,2150158271677774314972787948003374),(1748,2150175606767775954909149637517358),(1749,454896551270432809),(1750,130857387729065),(1751,8412679160296561352741),(1752,574467050008781183439279890568),(1753,13429693611951067070505),(1754,4787228079226482476438955933016214),(1755,75868729085801377561854102),(1756,4746650880618786281788312439201942),(1757,1071984268623061157),(1758,21762140573662811898560516),(1759,247606143699950350403966746630),(1760,32038674249289998237229062),(1761,17614360255194815450199064448174727207),(1762,53332421566549),(1763,5030572427419408971849792916439160),(1764,1153052362061488329),(1765,32039854985043494433767428),(1766,436896997912944708),(1767,122060287959187),(1768,12147990681),(1769,454892702778335252),(1770,17181802675),(1771,954848886466486293),(1772,589330189420618157237992784041),(1773,99517547618454),(1774,999917878962200729),(1775,572004986935435337),(1776,247617931981227831982626873365),(1777,5838675988),(1778,103915929854108),(1779,454896551270432813),(1780,103366241099940),(1781,64987179116064012466552977),(1782,14610298741271156154444),(1783,1648378493358686257),(1784,1031423832416788613),(1785,2150158272886700121074966288449540),(1786,117111478493317),(1787,7969952820925856006277),(1788,959366238378991749),(1789,959382182505652357),(1790,963883583378350217),(1791,262474119257666047147497807878),(1792,968375086901149849),(1793,7969822190145161552008),(1794,382835107062530056),(1795,589329282504707858800415850583),(1796,71335183677961894102401192),(1797,55616823422432118175875205),(1798,118761685950597),(1799,3394583752918373408805),(1800,104465752727718),(1801,10773132750418941878293),(1802,55531914371117),(1803,274854728576339464525059670060),(1804,1842030525804879918),(1805,4685936917166730846270),(1806,262474420123940274566078980100),(1807,837767398904086678),(1808,3800484189480675614761),(1809,238717171281231877),(1810,97867675459607),(1811,14905541226988002680861),(1812,328789163828871193),(1813,2150190451166365323299163014840324),(1814,7859159753297432559769),(1815,382843355748802585),(1816,564566551308115938458780082333),(1817,454910297112125460),(1818,572024229798355023),(1819,14905203422929881440260),(1820,572013783632502857),(1821,55528357437448),(1822,88859848225870223514075159),(1823,454917444138770437),(1824,463926292795170823),(1825,53331481927688),(1826,454917442997755909),(1827,454917444944371785),(1828,1480737233094692327419541605974025),(1829,14942047361034696671238),(1830,8302034751047320469649),(1831,1787976886391980036),(1832,1842020078028251140),(1833,963883583378350231),(1834,1819524075560099884),(1835,2150187987075010801420855677607942),(1836,29139809837073),(1837,67627347927078),(1838,274854728576352975323606138924),(1839,56631426015279),(1840,65289853400911829846261893),(1841,14647097629632178044934),(1842,123315119551120140694773822),(1843,29139474292756),(1844,98531217785703672605704233),(1845,454892702174257172),(1846,232759024658408804971605827588),(1847,1801498680323637266),(1848,123616465476733266517180420),(1849,172881721430961815231621886026946189819908),(1850,99516071002140),(1851,10847144905045612494854),(1852,32040076413534073967443996),(1853,12839366271998668406812),(1854,68917073568110934055960599),(1855,247610980067397153520426827782),(1856,47831507476487),(1857,319778115947659271),(1858,2576128491969778721973088668860444),(1859,8523409190730717511876),(1860,13429684591007916957716),(1861,5963751411287831749918539980521476),(1862,172881056431560996964600073951994576019462),(1863,2140056527769685770244),(1864,53332622827591),(1865,123314344747336649388236871),(1866,55528894341140),(1867,1416241616613679270966477313500772559673827351),(1868,47834460495897),(1869,727935039929924648096275660806),(1870,123708548317337),(1871,14905446627206706446377),(1872,2576128493480935969474723967213588),(1873,8523368653936024666308)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751765,get4 s2751765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb618b82f90e59 0x1d4c6e187491ced 0x23bc4e04dc384a2 0xd643804ea591e2) (w 0xaf438143598dbe 0x10945be82531caa 0x2f346ff878912b6 0x3a9e1ac85870b02)) (q (w 0x3a9c24b83ef1ce5 0x82417c83151d4a 0x146c02a81f903ea 0x161c2c0850311f2) (w 0x2f3426f85011d42 0x1545e685010e5a 0x82647c84df0a36 0x171c396cbcd1d25))) (q (q (w 0x146c02a8209000a 0x2bdc0d888f909be 0x2f841cf83ac8363 0xbdc18582098ea6) (w 0x6643c7856d0d7a 0x1c4c38c889107ea 0x11d426f81f903f6 0x1c7c12a41f980aa)) (q (w 0x1d1c5f08b9b1d36 0x1c4c38887190ea6 0x15bc67a478f80aa 0xea46e1872b08aa) (w 0x9541598be105c2 0xbdc3c7802904a2 0x2d4c0fc83170632 0x1404281805508ea)))) (q (q (q (w 0x7e647c84df0a36 0x7e2395c66d0c11 0x2fc47488f902aa 0x8220fcc1b102d6) (w 0xd92104c7190e26 0x15b42b782090736 0xc3c0fa811d0212 0x7544a54af78622)) (q (w 0xdec2b6879099eb 0x11623c8c3130d7a 0xb7416b445988a6 0x19b4321860a85af) (w 0x2f8414d82088c17 0x82638c82f7061a 0xb5c159871f04a1 0x1d4a16bc7130ea6))) (q (q (w 0x94a6e1c39b073e 0x74405e82bb0e3e 0xeac1be81ad0ea6 0x74205ec7131b86) (w 0x6b60d787a30932 0x6be1fa842506b9 0xeb4238824b0861 0xc4457b8dc30b1e)) (q (w 0x143d4811b03ea 0xe7c115424b89fa 0xc345f0824f075a 0x92c3c8822b85ee) (w 0x37841fa800509be 0x46c00287a908b2 0xc446e183ae8497 0x4741aec71303ea))))) (q (q (q (q (w 0x143d4845901c2 0x39ea24cc11b00aa 0xc341da471f88a2 0xc3612786110d7a) (w 0x370c1bd82f706c9 0x15bc18682db17c2 0xd9638c87130ada 0xdfc1bd8be11c55)) (q (w 0x11f423d82090626 0x116438c83650b1e 0x92c24c871f1a96 0x1c64389811b09be) (w 0x1c443a380050f52 0x92e0708055023a 0x215c5df837f0cd5 0x13f412581fb106e))) (q (q (w 0x92e02a80050f76 0x6646e186e11d3d 0xc3c18880cf0d7a 0x37841e08e9b03ea) (w 0x1d1c38c871309be 0xd721b2c11d0e22 0xdec3c7435d81c2 0x824189845986fe)) (q (w 0x114c23b847906ba 0x38408e83651122 0x2f84186420980aa 0xc4c35a82f70456) (w 0x8240fd845708b2 0x1c6426f824b09fe 0x15408e87110e8e 0xaec0e8420981c2)))) (q (q (q (w 0xb5c127422b8572 0x5ac104424b92e2 0x137c28d81f90362 0x11c46ad420991f2) (w 0x209c2188e7705c2 0x1e8c7368025005e 0x6bc27f80851106 0x6be26f83ef07ea)) (q (w 0x2f46e18bc117c1 0xed205ec7190e26 0x2f415dc2db0706 0x384736800d1cde) (w 0x23e426f851b00aa 0x155c0ec89a6801b 0x21f43fc88770fba 0x209c27f82e1010a))) (q (q (w 0x5ac0d7800d0062 0x3840a480fd0362 0x137c28d805503f2 0x2242006c20911f2) (w 0x216280850308ea 0x20f205ecbb109fd 0x17220d7c00511d2 0x6bc28141f98846)) (q (w 0xfbc02a84df03f2 0x6bc52484fe835f 0x137c47c851b09be 0x146c7488768835f) (w 0x7e60d788e909be 0x154070811d06c5 0x23e4104c4df0a36 0x23e4474820885af)))))) (q (q (q (q (q (w 0x7e626f81f90a06 0x474448846f0b89 0x7e428084ff01c2 0x23e426f851b00aa) (w 0x6be0d8800d035e 0x5ac0fcc65b110d 0x6bc00685890362 0x3a220d7c00d0b8e)) (q (w 0xf3417c871b0f76 0x140428183170b0e 0x23e402a82d703f6 0x340fd84570a36) (w 0x2dfa0d8c1af09be 0x39b40fe8b8f1d22 0x5ac2c085870b12 0x6c405f81af001a))) (q (q (w 0x3205fc4df0a36 0x2f82006c0bf0b8e 0x2a3458940bf85ee 0x34ec38481af86f2) (w 0x6bc4ab41b18cda 0x167c46941af8cda 0x140c1df88dd0362 0xfdc0cc41fd89be)) (q (w 0x55c00241998782 0xf040cc845b0a3e 0x176a16bc10909be 0x16a416b430d8aae) (w 0x1b945b542d78b5e 0x339c2ec8c61098a 0x234a1aec70903aa 0x20ac336835d19c6)))) (q (q (q (w 0x7f408d880f11ba 0x342c9816b0a2a 0x166c3d3871e83fb 0x19ac59b83810f72) (w 0x32f45a98319177e 0x7ec26f8501106a 0x147c0288e8286bb 0x33d458f436382ae)) (q (w 0xd962f48709087e 0x166c2ca8363172d 0x203c415836511a6 0xd7408d811d0212) (w 0x137c0fe81fb08ae 0xeba0fec00d02d6 0x16c4006435d9caa 0x1c4c3db41fd83fa))) (q (q (w 0x7bc0f6833686cb 0x114e038842e887f 0xe160fa83850631 0x10b222cc2f90e35) (w 0x3a2a23ec3f700e2 0x39c28f8ae1084a 0xeba073c3d10e36 0xc17d836106b6)) (q (w 0x1d043a5877301ce 0x32f43c4876108b6 0x137c280850308ea 0x1d0413740038b5e) (w 0x1254247845281cf 0x39c3bd878907a2 0xc003800106c6 0x14042818cbd08ea))))) (q (q (q (q (w 0xe0fe800d09be 0x34073c5b111d1 0x55407540038006 0x66c0da40eb832e) (w 0x95411182db17c2 0xa40168e7704a2 0x1d2c075871b0066 0x11d43c4845b1cf2)) (q (w 0x3ae38488d2805b 0x21f2016c5af0059 0x33c01641978e12 0x140c0068cbd0006) (w 0x1d02016c4df0a02 0x10bc0e683d10ef6 0x123c28f804d00a6 0x147a0cdc001092a))) (q (q (w 0xfdc03881cd00a6 0x66c3c489c10e82 0x11d4016819b8002 0x33c2808503197a) (w 0xc0fe800d09be 0x39a2001c00d0b3e 0x55c643851f07fa 0x4643d1836308fa)) (q (w 0x39e43a08781020e 0x13f426f87890ec6 0x15a439f858d01ce 0x372a016c8870b5e) (w 0x33e2d485af0336 0x22a44a18709125d 0x33c1e0880f11a6 0xc426f873f020e)))) (q (q (q (w 0x13fc443859311d2 0xb62d884df005a 0x180a067c1f306c5 0x41c3d140e78d7e) (w 0x6d662383628337 0x7f4006816b0059 0xe006859f0006 0x10c2016c62d0c05)) (q (w 0x1794016426f804a 0x21fc440891d005b 0xa2e32f828a85f7 0x1f7a060c65f0181) (w 0x197c514435b8cbe 0x114e32f89de86c3 0x273a24cc65f12f1 0x197c00a458f8cbe))) (q (q (w 0xa8632f82a0802b 0x7a00dc65f0035 0x197c5fb401f8cbe 0x184632f8c0a8bb7) (w 0x2d3a370c65f181d 0x197c6c0473f8cbe 0x1e3e32f8d7e8ed3 0x35523c8c65f17dd)) (q (w 0x197c42647df8cbe 0x213632f8db4904f 0x28aa48ec65f1bb1 0x197c6db49798cbe) (w 0x197e32f8db8939f 0x1f42137c47104dd 0xbf413d49df802a 0x28ae16d83b49453))))))) (q (q (q (q (q (q (w 0x140a001c2430005 0x167c0064a498336 0x33c3894af78486 0xbf41a181070652) (w 0x16a43c6880f0cb6 0x3f4006816b0b5e 0x13fc1e583cd0a02 0x221c00184df0486)) (q (w 0x342d8824303fa 0xfb455040cf8486 0x125473e851e8b53 0x66a550c5e90486) (w 0x6d626f80fd036a 0x5242d4c5a90a3d 0x2d3e1218d1f111a 0x24438981550b51))) (q (q (w 0x49c09b87c30096 0x1e344a188a9169e 0x140c1df83cd078a 0x2a8473a858d036a) (w 0x137c46982fd0686 0x203c2b480030bd2 0x5ac0068af7019e 0x90c0fe88870486)) (q (w 0xe121800d0b62 0x5400f801b0f95 0x16c44748002819f 0x1fda001c243001a) (w 0x203a006c00302d6 0x34ca0dac88713f2 0x277a0fec0a50ca2 0x292a2d4c01f0036)))) (q (q (q (w 0x2a8632289df841a 0x2bde0f781eb0651 0x2d3e00a801f0f5d 0x35e25cbc3410019) (w 0x2b40244bb1974e 0x1c6c028851e8093 0x137c0818e5102e2 0x2e5e1a18b9697df)) (q (w 0x11225fbc46f08b5 0x27c3f04c0b8ca2 0x36fc14783ac981f 0xa3c1da4cbd8626) (w 0xdec1bf875699cf 0x200c08a887c9a67 0x356e07e89129aab 0x2a562ab80a51529))) (q (q (w 0x22a26bfc2b10b1d 0x26144154d8195c2 0x203c28080fd021e 0x147a6dac4df172e) (w 0x155c0fe4db787ee 0x36e628a8ce283fb 0x347a6ecc00310e5 0x13fc5078b1f1286)) (q (w 0x2e5c26f8d6111ba 0x26846ad8de185fa 0x36d46dc8dd90172 0x1fc408d87f89ab7) (w 0x4544024a119422 0x32e26ecc87f1b6b 0xb5c4544e2b8ca2 0x338c46981d514fa))))) (q (q (q (q (w 0x13fc07e811b1056 0x6d444383470a02 0x137c28a8d5b10e6 0x44c5f741b58006) (w 0x844325826485af 0x2fbe16b8de294fb 0x6426adc0fd1bc5 0x1ca2734c0a50aae)) (q (w 0x2fbc22d42d785ae 0x2c62394c1b50ad2 0x25a25f7c3ed1af6 0x4c43e7496982ba) (w 0xbb41454e6d824a 0x5446664e6f85ce 0xc541bd8d8a999b 0xf342f0871305f2))) (q (q (w 0xe7c4ad4d8b8a06 0xed41d782f7051e 0xe0408d8a750632 0x39ca73dc58d1ce7) (w 0x3932739c58d0b5e 0x55c6db4e4d8aae 0x39f61088de89b6f 0x64a741c5e11af1)) (q (w 0x22a466480a51342 0x35ec4714cc99286 0x147c57083ed1d13 0xf1c58f871302aa) (w 0x3a2e26f8db70842 0xb5e2cd82d71079 0x3f473c84750a05 0x137c0d589850b5e)))) (q (q (q (w 0x3a465cb81b50ad2 0x23741148d7f1cf9 0x238c3a38e3d0c36 0x5340148d430e22) (w 0x125424d814902a6 0x1ca4281816d02e6 0x3a44415858d021e 0x21cc26f82fd172e)) (q (w 0x203c16b885d0006 0x3a6444342d7836a 0x22a216bc80f05ae 0x3f40cd8e691b6e) (w 0xb3c063449b89be 0x31e22380670982 0x35e42f08a7d11b9 0x8cc4b480c707da))) (q (q (w 0x39a409387c30096 0x3a2c4a188a9014a 0x234c26f8503077e 0xd1c4d08d4311c6) (w 0x31e001887305fa 0xd1c05c89a10936 0x1e340ec800310e6 0x2c743a585690b5e)) (q (w 0x39d42c68db911a6 0x22a2394c1b505ae 0x31c72685031d16 0x234c001887309be) (w 0x164c3c6849b0e92 0x16346dc88d30ad2 0x2e44d081b51cea 0xc43982d7068e)))))) (q (q (q (q (q (w 0x20aa24dc5af0e52 0x234c2b481d51ce6 0xb5c24d88871b72 0x353412f4729836a) (w 0x7fc0f983111b86 0x35ec38988dd177e 0x140c4718109046a 0x332423a8ae11b6e)) (q (w 0xd1c2b4882b1cf2 0x26401187291b72 0x52428f83ed1342 0x21cc16b849b110e) (w 0x39ec26f81b50006 0x6d424d88870ad2 0x11c423a837494fb 0xd1c4158e791992))) (q (q (w 0x15a426f8a7d1cf6 0xb5c24d88871b72 0x1ca40da800310e6 0x6c01041b58b5e) (w 0x10c216bc015003e 0xc043ec43758962 0x23c04f80990fd2 0x7f61df81fc8937)) (q (w 0x1ca626a86510d59 0x292253ec3ed0a35 0x161426f83ef0332 0x232c6bd88c887df) (w 0x2b861bf8de69493 0x2c766df837b0ead 0x370a664c3051a85 0x35361da83af05be)))) (q (q (q (w 0x1f6c0ea8557134d 0x1f523edc81510c6 0x35324d3c1d503b2 0x2d3a6a6cb9b1a66) (w 0x16244154b4f8036 0x250c6ab88a89aff 0xfd47448b1e9287 0x203a6abc3ed0842)) (q (w 0x350a6dfc1b50ed6 0x171c6f04de785fa 0x2e44d080fd036a 0x37866df800310e6) (w 0x17846f084fd0be5 0x26840f98de711c6 0x358405c832911ba 0x36fc1a680fd05fa))) (q (q (w 0x244c6f0c00310e6 0x39360a488f89c7b 0x1e243c6874b018d 0x378426f851b07f6) (w 0x4dc0ec8de711c6 0x16342c288a91cd2 0x39344a181d51056 0x234c0018873069a)) (q (w 0x38f40da8dbf0dc6 0x39346f388e311de 0x21cc0da84df069a 0x1f0a063cdbf0006) (w 0xfd404c88e31992 0x75445487710316 0x8241a388d31cd2 0x21cc07e811b1056))))) (q (q (q (q (w 0x23e40a48dbf0006 0x137c06388870a36 0x32146494209836a 0x362c46e86e38c96) (w 0x1541f683fb0f1a 0x22a42818475077e 0x1dc626f85010b02 0x250e6a186c71131)) (q (w 0x8243b84c858c7e 0xd1c64288e3014a 0x146c1f688a91b7e 0x221c47c814909be) (w 0xc43981b5018e 0x31c54a88d2818f 0xfb46df800310e6 0x22a40da84df0a36))) (q (q (w 0x146c10485031aae 0xc26f81b510e6 0x3944246845a818f 0x44c2e48b4d1abe) (w 0x7cc13941b58b3a 0x1dc673782668413 0x2f26abc06904bd 0x464083819b0e36)) (q (w 0x41e33385f6817b 0x31a08cc3c71be5 0xbf4604419b8b62 0xe0c55e4c0992ea) (w 0x6641d784971bfe 0x11d41d181550e06 0x244c28188150b0a 0x15460480fd0266)))) (q (q (q (w 0x66c5e988f90a36 0x31c00184df001a 0x40c089871a9b17 0x379c4c288249b7f) (w 0x37ce4c288229bc3 0xf2c40282110c15 0x46438d87fd08b6 0x201271ec3bf0062)) (q (w 0x97a739c8071af6 0x232273cc58f0586 0x1a1a73dc8a11cd2 0x11c42184e89857e) (w 0x320c1378e849d17 0x1b7408c80bd09fe 0x146c02a8a910746 0x137c6ef88f901c2))) (q (q (w 0x2f60cd8169018e 0x12ec54889550935 0x13f40c8802f0b92 0x33442e3855d1906) (w 0x145427b80bd0b82 0x146c02a81490d9a 0xd340b4819b11f2 0x31c26f84211b16)) (q (w 0x5541f78e84817b 0x1724137c0550746 0x244c28184750846 0x23e426f851b017a) (w 0x146a05ec0c70336 0x140c23a88f904de 0x31c07e891309be 0x3f428184231926)))))))) (q (q (q (q (q (q (q (w 0x137c0cd851b017a 0xd346b08e7a817b 0x1c6c0188e4484df 0x125c1378a5f08b6) (w 0xe8c35886dd0e06 0x1540a48d8b1522 0x38405e84df0a36 0x2556063819b11f2)) (q (w 0xec41bc8cdd1be5 0x7442f980cd19bb 0xe8c0ce84bd0d62 0x1d8c39c87971522) (w 0xbc2e4848d107a 0x161c2c08c8309fa 0x3844aa8cd10b8e 0x137c28d805517a6))) (q (q (w 0x5a4063819b11f2 0x255605e8d8b069a 0xe8c0aa871b1cc9 0x1540a4826f079a) (w 0x9be23a84df0a36 0x36a46f9ce150761 0x17843818683157a 0x1a0c6d48cdc9c8b)) (q (w 0x37fc1d187031c8a 0x33442c085c9091a 0x244c281847504de 0x146c02a8bd312aa) (w 0x31c0cd88f909be 0x9be05e8d8b069a 0x25562ab8c631141 0x23243e7864b1af9)))) (q (q (q (w 0x25540c94cdd913e 0x2a543f04955869a 0x126c1f6895503b2 0xec416982df19ba) (w 0x37fc1e68abd0706 0x3a1473284970e36 0x55436d86dd0e06 0x5245e98a910746)) (q (w 0x23e426f851b00aa 0xb7e23a834d018e 0x1da437b869f1815 0x25ac3ce82cf0b1e) (w 0x8405282fd12d2 0xb7c668881b1026 0x4dc4898503077e 0x9bc07e8133024e))) (q (q (w 0x5246c5834d017a 0x66c28d83ed11f2 0x378205ec0c709be 0x5245cb850301fa) (w 0x2e5c6f3426f89be 0x1e8c13742df900e 0x15428184ff01c2 0x377c28d88f907ea)) (q (w 0x2e82137c0c709be 0x6647288e8f0f16 0x9bc0a683c7078a 0x2f4c6c583f505be) (w 0x137c28d80550292 0x2f4063819b11f2 0xec62f08a5e84df 0x6b440388051d0a))))) (q (q (q (q (w 0x35846f38a9d0746 0x1540a48d8b172e 0x3f427f80bd0a36 0x23e426f850301c2) (w 0x26120d6c19b018e 0x33440da87f1172e 0x23e428180fd035a 0x31c26f819b0a36)) (q (w 0xfec71e41ad817a 0x2a7454882df0dba 0x146c0a48055018e 0x362c47c80e109be) (w 0xb7e0cd81ad017a 0xf343848c671009 0x200c36d8e650e36 0x15454e8a910746))) (q (q (w 0x2f447c84df0a36 0xb7c48984750336 0x23e40aa81ad018e 0x2e5c3ce449b8336) (w 0x5243fe82fd0ea2 0x137c28d83ed11f2 0x1b3428a85c10ac2 0x244c24d8a9d09ee)) (q (w 0x9bc0d683bf05be 0x2f6063819b017a 0x17cc1cc86b10e01 0x8d443f802f067a) (w 0xfbc58c8bef1906 0x52405e885f0842 0x38427f851b00aa 0x66c47c84df0a06)))) (q (q (q (w 0xc4ba8169018e 0xa6c1bc865e835b 0x2af4066887f051a 0x1c0c0e88e450cd2) (w 0x1ee40ce87dd0746 0x1ce40e9802f0056 0x172440b8c830f12 0x33442c38581107a)) (q (w 0x62c440887d1ad2 0x21dc0528c851cd2 0x217c0b48975035a 0x5245e988330006) (w 0x3f428d805507da 0x13fc47c850301c2 0x2f40cd84df018e 0x33654e87f88057))) (q (q (w 0xae06380bd0056 0x21f20d6cbef1435 0x3f427e8e690b8e 0x23e40a4800310be) (w 0x1541e6872283a3 0xfec54a887d107a 0x5241f68c851102 0x25d40e8891311f2)) (q (w 0x217c26f851b035a 0x2f40cd802b0006 0x744371887e83a3 0xfb40528a9510fa) (w 0x137c28d81ad077e 0xac05e800310be 0x2f406380cd0336 0x10f418187708057)))))) (q (q (q (q (q (w 0x194411a8c851a86 0xc246aa8502817b 0x1c2426285d8819b 0x62c2188c0e835b) (w 0x399404189a708e2 0x39a40b483a31a9a 0x1c64389871b0e42 0x46c08e80550e22)) (q (w 0x140c28d80fd0212 0xc26f88f90292 0xd1c0cd802b018e 0x9be31c894283a3) (w 0x20840e98d4d0fcd 0x1c64389871b0e5a 0x46c08e805518b6 0x140c28d80fd0212))) (q (q (w 0x145427b88f90292 0xac06386cd09be 0x7460e883470336 0xa6e73280831d15) (w 0x10041bf86831639 0x11c452f8431197a 0x1ac43818e650106 0x2a441d18d4d0d6a)) (q (w 0x1c843c0879f0e3e 0x1c3438c87130e36 0x46c08e80550e22 0x140c28d81150212) (w 0x31c00184df11f2 0x20e2e0819b0056 0x47402a871b0e59 0x23e4281851b0212)))) (q (q (q (w 0x66c01580c709be 0xb7c04180cc85bf 0x20e01584df03a2 0x11d458683a31d09) (w 0x137c28d85c1019b 0x20c0cd802b018e 0x39e33680e683a3 0x31a1f7cc670c8a)) (q (w 0x66c26f851b019a 0x53473f40cd8056 0x15423a84fd1d2e 0x11c64c08c848803) (w 0x146c2118c930199 0x20c066c19b09be 0x158655e87028937 0xdfc485465f9caa))) (q (q (w 0x11d43c4865f0cd3 0x1b8e36e8a908cbf 0x232a32fc3fb0cbd 0xe6419e82350b92) (w 0x37fc24684970e06 0x11d45e986e30cbe 0x126c02a8149068e 0x31c26f88f90a36)) (q (w 0x744041819b0056 0x16046558e728937 0x377c1f683f51492 0xf1c1e284df0a36) (w 0x1004401472388ea 0x197e32f8e568803 0x11d45e984010b02 0x23e426f851b00aa))))) (q (q (q (q (w 0x74424d802b0e46 0x20e063819b0106 0x197a0e8c7490f19 0x1542c0847517a6) (w 0x126e1bc83148803 0x399435a81c90ae9 0xf046ef8e8d0232 0x154002810909fe)) (q (w 0x72626f85010a36 0x7540c58d4d181d 0x1c4c38c81c91036 0x524734851b00aa) (w 0xd1c0cd80c711f2 0x47408d810901fa 0xac04184df0a02 0x1c4c38c8d4c8aeb))) (q (q (w 0x146c0e980550fce 0x46c08e8c5b1042 0x171c0a480fd0212 0x145427b88f91226) (w 0x15d426f802b0d9a 0x15d6041819b068e 0x28c6ec864b0891 0x39943e983cb09ae)) (q (w 0xefc18483a31a9a 0x171c401465f87da 0x1c640e487fd0cbe 0x146c02a80050e26) (w 0x244c084811d09fe 0x27e40cd80c711f2 0x15d426f802b0106 0x3534390829a8107)))) (q (q (q (w 0x1c4c38c87110746 0x140c084811d000a 0x5ac01580c7019a 0x23e426f851b00aa) (w 0x3360cd80030106 0x20540b5c1d51d39 0x3401580c7161a 0x20c00180cd10c6)) (q (w 0x7246a687da819b 0x46c08e87130e32 0x33428080fd0212 0x524006802b018e) (w 0x23e426f851b00aa 0x360cd80030106 0x33618a8295040d 0xbe43a181c9862e))) (q (q (w 0xf1c1e28199107a 0x13f42c084df1bbe 0x146c06382df0802 0x34434819b11f2) (w 0xc041802b09be 0x20c00688690b8e 0x1bf2001c19b0006 0xc32c865d0b62)) (q (w 0x189a001c00311d2 0x43c406400d94b6 0x88457f402b9052 0x31e2cf88d08107) (w 0x666415810f101d 0x200a0cdc0b91129 0x2c0a103c821021e 0x3654442429b9c9a))))))) (q (q (q (q (q (q (w 0x23e40da851a85bf 0xc16f41b589be 0xf1e32786d685bf 0xbf42d88e4d0675) (w 0x4ac09e88970466 0x32ca095c003130a 0xbf473488a7188e 0x379c4708d6111b6)) (q (w 0x1daa200c0030336 0x197e40685758b62 0x20a466888d10802 0xc8c73c44018006) (w 0x17cc0fe88a68e47 0x236c0f985e11966 0x8cc3918e7d1bd2 0x225c470808f12d2))) (q (q (w 0x66c09b81271bce 0xc66888d110b2 0x4ac41484010cbe 0x365400188ed0006) (w 0x66e1d3843e8257 0x163a0fec70b16cd 0x4ac16f440183da 0xb7e38386f48257)) (q (w 0x2f432fcdfd04cd 0xb44252828b05da 0x18f448488990dae 0xcec18186c7067a) (w 0x1cb64ed887c8e47 0x22123a8c63d0da5 0xc09583490682 0x1da634686248257)))) (q (q (q (w 0x1dae32882e704d1 0x1dc6173822f04cd 0x1c243c5c4db0bb9 0x1ee636d8a908f47) (w 0x1f6e33686450c09 0x259a489ca4b0515 0x250e0528a950ca2 0x163c6b38ae71225)) (q (w 0x244e13282690582 0x193c4aac70b0db1 0x25ae2c988ee92cf 0x260637f867f0c49) (w 0x276e4128cd11195 0x244a4fcc9bf1191 0x38ca489c2111316 0xf2c2f9498b89be))) (q (q (w 0x1814022895c9493 0x82c145495d8c0e 0x296e193832d05fe 0x280a52fc3fb0a41) (w 0x75c66c4ae780fa 0xfec2d6851a9633 0x26404783bc963b 0xc0432289130fb6)) (q (w 0x17943ed43018422 0x140c18785f29227 0x39bc32f4b678d7a 0x9bc1818909094a) (w 0x107a32fc2351a86 0x2e5e225844f093a 0x297a391c2350e45 0xfdc6e54a5f8b5a))))) (q (q (q (q (w 0x2e86693833887ef 0x84c1ee8d37172d 0x192c1a3889502ba 0x2ae41dc4b97814a) (w 0x10b4027861897df 0x303e3898dc29817 0x1772623ce990255 0x13343574c83899e)) (q (w 0x19263248976990b 0x9823a8c3490ea1 0x99a4bbc1eb03da 0x10f611a8899087a) (w 0xc65ec70911a1 0x229c64d88e099b3 0x33642cf86390006 0x74c25d87ec9937))) (q (q (w 0x197c0ac8dc712fe 0x238445388590a2a 0x137c4f98829192e 0x17042ae8003114e) (w 0x326c47684f70a2a 0xc406812b19b2 0x326e47788e08abb 0x225c4b48d89179d)) (q (w 0x316c7058cd9824a 0x67c48283ea98b7 0x225c3518e6f0892 0x29442c8bcf04d2) (w 0x292455e46a38ca2 0x2a9c19e82210c2e 0x17842f481f3043e 0x241453e86a2920b)))) (q (q (q (w 0x17a400184df09ee 0x171a351c98f0b3a 0x1a8c011871b107a 0x2f44708b1d0302) (w 0xe8c2ce885909be 0x5540ab837b06f2 0xdfc6c6814918b6 0x334441486511216)) (q (w 0xc242f4870911a2 0x13dc28a80030256 0x6440988cd88d47 0xc246c681490d46) (w 0x334441485e9014a 0x1944001812b11a2 0x14545cb46a38e12 0x16c453e49058aae))) (q (q (w 0x24146ac85d1089a 0x192c05284df0aae 0x5246c688d08ba3 0x277a482c0030ba2) (w 0xde437b884d0d7e 0x19b432588591216 0x17444688cd11052 0x1a8c46d890511b6)) (q (w 0x157400188ed0006 0x20341a38003101a 0xb94145455d8006 0x16c447642eb85d6) (w 0x1576623855c8ba3 0x1742351c2d90765 0x38cc453484d8006 0x213447c490589be)))))) (q (q (q (q (q (w 0xce413f83a6909b 0x1bd436186e7139e 0x23b41a3890b06f2 0x5242ae800310b2) (w 0x1576001880d109a 0x2136485837912ad 0x4ae0958e990ab9 0xc622aec1151315)) (q (w 0xd2439149cf804e 0x29266ca812a8e47 0x39258ec303074d 0xf142f08b670db6) (w 0x2d9e0f587da81cb 0x2e5e37c8667106d 0x1b42623c4070c4d 0x235262dc63b0ab6))) (q (q (w 0x17c266cc6350c82 0xfd43964cdd83f6 0x18ee31d8a888e5b 0x222269bc3790631) (w 0x314441a4385870a 0x191c5444d4d8632 0x356634586289513 0x218a6b3c6e50de9)) (q (w 0x1ab26b4c7f70ab6 0x103c44b4d898d16 0x4c40c381251072 0x8fc44b48398306) (w 0x36a611a82669b17 0x371e1ee82170c0d 0x99c05281790cbd 0x244a0bcc977046a)))) (q (q (q (w 0x263441a49138422 0x3786021821c9bbf 0x1dfa6f4c069088d 0xbe4042477f89aa) (w 0x5400d87b4810b 0x101c6ac4dff803e 0xda41b383369ab3 0x130c6c443699cde)) (q (w 0x20a408d8dde9b13 0x221440688d119ea 0xa2a705c9270da2 0x1fd43468b5796ae) (w 0x38f439382569c7b 0x1be462d86670cea 0x1c9e62d87f903f6 0x1b9444784070bb5))) (q (q (w 0x1c9c4bd86f510b2 0x11ac14545db9c16 0x1b9c12b868d0d16 0x19cc33a86bf0dca) (w 0x378a393c6f90dea 0x18ec3938e0b9aaa 0x3a644424e3d82d2 0xa2a2edc5db1c7a)) (q (w 0x2f8c37c8e3d8cea 0x391637a86bf0dce 0x229a2edc5db1076 0x2322726c6350c6e) (w 0x176c46d863b0e4e 0x45418c45db9c9a 0x221c72bc1fb0e4f 0x16740da4e6986f2))))) (q (q (q (q (w 0x395c4418e739bc6 0x316c7348e0b06f2 0x27dc3144e0b8c76 0x114c4fbc68d0476) (w 0x1fd44078cd10fe2 0x316c3688e0b124e 0x23b2705ce4d09be 0xde47058e699216)) (q (w 0x37646f188049c17 0x382c46d8c5b1bb3 0x3a643fe45db8bb6 0x229c43b86d30696) (w 0xeca2edce4d0bb6 0xf3438c8be11caa 0xdec0a9814d0a06 0x45472b816d06fe))) (q (q (w 0x1e4262dc8e509be 0x312705c6930d1a 0x101c2578463015a 0x68c19f888f047e) (w 0xa2c181836f033e 0x266c44b40c590b2 0x1c64447840f0046 0x8ec3ab8d590c52)) (q (w 0x1a7c33980c50562 0x31638288e50dd6 0x1bdc3c886bf17c5 0x70c06281c68347) (w 0x101e66387ec818b 0x68c062c0c503a6 0x5240ab81551c16 0x242c6c6837f06f6)))) (q (q (q (w 0x13dc41c85b90746 0x334441488590a2a 0x23444768c5b101a 0x1bae38288db0e12) (w 0xcec11f8d970189 0x1c2428a85b90606 0xa2c38288ed0746 0x382c0d18d8f0476)) (q (w 0xdec0a4815702aa 0x1bac4858d8d06fe 0x2034668882910b2 0x1c2446888ed18b6) (w 0x270a062c70511b6 0x55c38c85b997c2 0x4744858d8d06f6 0x1ee437b46eb8212))) (q (q (w 0x23b445380c50cea 0x1c1444287051c9a 0x1c144768b3b0bb6 0x1a2c66d40c58bb6) (w 0xb0616086a68bb7 0x237441cc1151bbd 0x1c14369834b101e 0x316e32688a89337)) (q (w 0x201a4cdc8871336 0x37640fd8839175a 0x1b4c1a586f90cce 0x1bac6ef4cdb8e0a) (w 0x1be2705c8a51b1b 0x20e43fe4e7984e6 0x2284705889f04f2 0x1c140628cdb0c9a))))))))) (q (q (q (q (q (q (q (q (w 0x39cc43e48399336 0x1b4c36889ab0aaa 0x21dc32688830e0a 0x203a41cc99b1072) (w 0x37641bc81fb0e4e 0x316c38286d30696 0xb3416047279072 0x20e459d87268583)) (q (w 0x161c71f89ca859b 0x37142e38153029a 0x16740da85e102da 0x26ac2aa887d110e) (w 0x220c38286d30da2 0x21fc44088770c9a 0x23b4166c0c5059a 0x20e617c83168e4f))) (q (q (w 0xf341bf837b0496 0x92e2f081fb0be6 0x20a24cdc8e51b19 0x45408d880d19ea) (w 0x229c4cd88d11bbe 0x1c645f089d09337 0xdec0a9814d12e2 0xf3472b816d06fe)) (q (w 0x272e2f081fb0be6 0x92a62dc581166d 0xc6426f89bf00aa 0x167447c89cb03f6) (w 0x210427e85c68497 0x1c24468859d0496 0x2cec4cd424b91ca 0x236c44287270496)))) (q (q (q (w 0x31606282cd11c2 0x2134476424b8cae 0x382414e8604859b 0x31412582cc8e4f) (w 0x213637286f6859b 0x1bdc35f8a4d0c05 0x137c59d86430cda 0x23b447286eb11da)) (q (w 0xb34442870911a2 0x316062824b114e 0x1c143688e991ad1 0x21c442f88630c9a) (w 0xd2c2af40c5818a 0x238a125c6d30da2 0x92c31a88dd1c42 0x145421087050b82))) (q (q (w 0x23bc66c42cd89ee 0x23e62ce84df1c66 0x137c47788df0dd5 0xb3447c859d0c6a) (w 0x108438285c10496 0x221a166c4f70a2a 0x18d416688810e5a 0x108428a84f70496)) (q (w 0xb362e08705018a 0x1a9a375c3c510ad 0x41c37c46a798e2 0x41e0fd83c50e0a) (w 0x1b9c396cbe30515 0x9e46ec48f98d7e 0x41e083899b9192 0x266c375c3790dd5))))) (q (q (q (q (w 0xde442b4107820e 0xb3408380c49337 0x26364c685ee820f 0x221c13c85750ff1) (w 0x41e166810710fa 0x180c3028b070e69 0x19b43828adf0d7e 0x195c08342cd8c82)) (q (w 0x18d4072886c820f 0x145427b85c10496 0x396382842109be 0x21a413c855d0fed) (w 0x21aa072c85f01ca 0x31408380e50cae 0x373423e8b2281cb 0x41e47283c509be))) (q (q (w 0x92e1e286eb172d 0x41e08388d10e12 0x11f630282a312ad 0x1576354867f10a1) (w 0xe5402383e508fe 0x382430186050e4e 0x108427b862d0bca 0x20a464d859d0cda)) (q (w 0x21c408388db19a2 0x2344476859d110a 0x15d626f80c501ca 0x1c24083895711b5) (w 0x6c61df81b08dd7 0x23841fa85b10a35 0x23b435f8e090c5a 0x19b426f839518ce)))) (q (q (q (w 0x1bac384810711b6 0x39444288710aea 0x18b464a4851818a 0x2c4c1df8b389397) (w 0x319c37383970546 0x1c2408388db0cda 0x20a408d86eb06f2 0x21c42ba8851110a)) (q (w 0x1b52062c0c501ca 0xbdc4ad40e58696 0x15640ea85dc820f 0x1bae1b383968aeb) (w 0x1fda23ec67b08f9 0x4c452248519bc6 0x3e42be84f4948b 0x3e618189e906ee))) (q (q (w 0x2aaa1bbc04116b5 0xbf46fc457d8a7a 0x2aae29d8ddc93d3 0x3832591c2fd1be1) (w 0xd1c4b44b5b8a6a 0x32561a08de692d3 0x2f3a66dc6371ab1 0x1c2462f4bcf868e)) (q (w 0x33d61a38d7c98bf 0x1dfa5b3c1f116cd 0x18dc2ed477f8e12 0x2f2e1498bca8bb7) (w 0xc0269fc4e51a7d 0x306452d4301869a 0x10f631f843c94b7 0x36c2418c77f1061)))))) (q (q (q (q (q (w 0x1b0c3ce4d5985de 0x197e31c865e8f3b 0x257a50ecbcd1439 0x11043b8495f8726) (w 0x143424183e70886 0x86c60c82ff0516 0x1804665800f054e 0x1b0c37b86c90a22)) (q (w 0xe4c0a0832d064e 0x2a8e3838aa285ff 0x356212dc84904b5 0x2f3473248498992) (w 0x35661a28d509997 0x2c7c2814d69818a 0x275a6bec42109be 0x36361a289d78c9a))) (q (q (w 0x32646be4db19152 0x35f606283451b62 0x213427a879d0d95 0x14542f38aef054e) (w 0x7b42c78a250b3a 0xcec12084f7002e 0x32641a28af505fa 0x13d61a2816d0292)) (q (w 0x2bbe1a289d70ff9 0x37444eb8cd11035 0x13d627a834515de 0x13d46f1892718ed) (w 0x35f406283451ad2 0x156e2ad86d889eb 0x27e236cc34518ed 0x276c1fa8e3309be)))) (q (q (q (w 0x145463b855f1ba2 0x13dc2108c9909be 0x284c18489ab1aa2 0x32644c58804924f) (w 0x284c18489ab04f2 0x9e44284927924e 0x35644368c9710d2 0x3146be84f5124e)) (q (w 0x1be43738e3c89eb 0x1ab2428c4530dea 0x365427a49278d1e 0x1f6e10887da89eb) (w 0x1a924c5c07d02e5 0x378c40649db9ada 0xcfa577c4f513f3 0x4ac0624c978d86))) (q (q (w 0x1bda6b4c4f511ca 0x29f454a4d6d8d7e 0x12947294d7d89be 0x35ee6d68d7b0cbe) (w 0x20a26d8c643126d 0x35a4668cdd119a2 0x234457784f511da 0x2442264dc589ea)) (q (w 0xde468d87ec9b9b 0x27346eec1d91bb3 0x21c43848d691d3a 0x16c41d18d7d09ea) (w 0x23b42f48aef0686 0x35f66e28d6909ea 0x2b7c14586bf0ce1 0x1a94163858f17fe))))) (q (q (q (q (w 0x236c3bf866d0c86 0x13d442c84d51afa 0x35f66e287091ad2 0x362a6efca1310e1) (w 0x2c0c19d8b2f024e 0x5244708ddb0b1e 0xbf442c851d11de 0x35f44824d8b8686)) (q (w 0x85413a490589ea 0xc9617e8adf064a 0x22541928ddb0b1d 0x236c57783431646) (w 0x35a442c8709120a 0x5227acdc509ea 0x163a482c4cb0982 0x133c58386a50d1a))) (q (q (w 0x272c301821707ca 0x19b4384862d0bca 0x2cbc6ee8ac695df 0x2b1e1a182fd10e2) (w 0x11226b4cd8d0189 0x157c36c4437886e 0x13dc28a8d69018a 0x1454671829a8db3)) (q (w 0x234a14dc34b01fa 0x2c0c0a4829b15ca 0xd2c27a80fd018a 0x6d4406429b8db2) (w 0x6d62ce88e509ea 0x23b40da8cd10189 0x11220dac29b11a2 0x43c409429b80d2)))) (q (q (q (w 0x2540c646d98fea 0x28fc0b3821a95cb 0xd1417e8a2d1606 0x31427a80fd0a2a) (w 0x1b9c1538a5699a3 0x295e55986f9178e 0x86a51cca390ff9 0x43c40a4d69802a)) (q (w 0x9e46684d7d8fee 0x366c0624cd1836a 0x46c43b4cd199a2 0x295c4b74d8d9036) (w 0x3f452bc7090726 0x366e06281b509ea 0x137c49285b11b15 0xac06281b50b82))) (q (q (w 0x334447684f51b36 0x28fc563821a924b 0x2b1e1a182fd0652 0x2b1a1d5c3830755) (w 0x3140da80fd0746 0x23b427a8d9b0056 0x23b2492c92519a2 0x22144b786db1522)) (q (w 0x13d4406802b022a 0x163c192402b99a2 0x1a9444a8343058e 0x190c3bf826d09aa) (w 0x9b63368859114e 0x9b42108aef1935 0x137c27b88ed0b62 0xac4928859036a))))))) (q (q (q (q (q (q (w 0x6d438480c519a2 0x3163828cf08057 0x296a0dacd950055 0x4ac015426d8b1e) (w 0xae00181b511ca 0x272a095ca9d1009 0x1c0a0dac5e51aea 0x1b1c33f833f0732)) (q (w 0xfb40a486270c52 0xc962ce89bf0a3a 0x268226fc3470cbd 0x163c5ab40b98172) (w 0x13ec6fe891c89eb 0x1bd227dc2870d1a 0x153c368491d8d7e 0xebc712816c924b))) (q (q (w 0x203449189b89343 0xac31b84211bc6 0x2bbe1bd8bca958f 0x2d5e4548a1310e5) (w 0x7ec64dcd371c89 0x334643b88631142 0x39124fbc9f710a1 0x3a5472a449b8936)) (q (w 0x205438c8381075e 0x20403b886f10d6 0x5b40b9814d02a6 0x35d6509885e9a6f) (w 0x35d24fbc9f71a6e 0x33444fb86bb0936 0x284c453449b96ae 0x126c382887113ef)))) (q (q (q (w 0x2d5e3848d708937 0x229c44d8d71113d 0x34de509886499a3 0x377a6baca1310d1) (w 0xac69b8d751ae2 0x32f2668c02b19a2 0x126e24d8cd10e0a 0x393265ec1fb1a99)) (q (w 0x2b1c24d86351bbe 0x20bc509883a8937 0x326a24dcac70936 0x18d438281fb0fea) (w 0x20343fc87f7100a 0x2d4c72a449b8936 0x1b441c83b30e32 0x5340b64ac780ea))) (q (q (w 0x326e0a9816c829b 0x3a5418c820310e9 0x361c2b5851a99a3 0x147269bc7850f12) (w 0x1e2469b856b02a6 0x34de32b849a8ad7 0x18c46a6c3d9126d 0xac45b8d758bca)) (q (w 0x6d469d4d8793ee 0x2c6a6c5c62d0cda 0x34dc6c34d9b8292 0x195c4384d378936) (w 0x203269bc49b1a6e 0x126e24d8d370cae 0x1ab2689c12d1a25 0x10c2894d378d1a))))) (q (q (q (q (w 0x1e762ce879c9b0f 0x109c65584e5137d 0x2f826e2c0770966 0xe644fa4ddd86f6) (w 0x352a4fac3af062a 0x7ec4024ddf892e 0xde415183191396 0x2fa26f3c6750dee)) (q (w 0x263c38182d50922 0x379c1ad83990766 0x16743ce85c91abe 0x1fdc5a98809101e) (w 0x23ec24b8e168f3b 0x147429087ad09ca 0x203c2ce8bd31abe 0x2d4c3ce81491012))) (q (q (w 0x1b343fb87f906aa 0xd823cec49b1bc6 0x1b04361833b0cea 0xd8648e86f50df2) (w 0x379e056813f038d 0x33046f8c1450a19 0x37e637284eb14da 0x1c24366835506c1)) (q (w 0x1fe40a489f506f2 0xd546f1879d1006 0x203a1b0c49b0d9a 0xd866f183611b22) (w 0x32aa24dc2c30515 0x8d4561479d8966 0xc5417a89a09587 0x38265e585f09343)))) (q (q (q (w 0x29524d0c3811341 0xe6433f86291212 0xc9435988fb0dfa 0xee444c43258b3a) (w 0x136c69b4a55877a 0x382e384885105e2 0x38361be83830ead 0x80c42d83c912d9)) (q (w 0x25043608c6092db 0x1ad45484e178ce6 0x39141bc83151c4b 0xd843fa87090c72) (w 0x378c4078de30ff2 0x8d431c83249c7b 0x394e17b83149c9b 0x38f44018e4d101d))) (q (q (w 0xcda1b0cde306c2 0x19fc1cc862b0d8e 0x14843d688fb07da 0x4b43e84e3d8a3a) (w 0x399609688969caf 0xb4c1d48a8d04c1 0xdfc6738318951b 0x1afc36d898099cf)) (q (w 0x1b6c5fa8e069303 0x1b6c5ce86bf0d86 0x143427585be973b 0x2fd62a48ba519b6) (w 0x11ac00d801f076d 0x144266dc3e307be 0x54370801f0776 0x2142370c46b0036)))))) (q (q (q (q (q (w 0x28144534e078476 0x381e0f68e069ce7 0x10c421783c307ed 0x2c6c24b8bdc87ef) (w 0x36925eec5210f5a 0x1394697898f0742 0x332a6d2c4b31956 0x16746d24ccb8732)) (q (w 0x1d5638887549b4b 0x10b273dc4dd0a39 0x1b46ef4e7f88de 0x5c429087ad0102) (w 0x30e60a98c389bbf 0x1eb428e82bf11f5 0xefc63847ad97ba 0x390c6d285c897bb))) (q (q (w 0x444080859d179a 0x390e0fd8e769b4b 0x2f82742c54b0189 0x3a2e1da83af073a) (w 0x21cc3f786391c15 0x382e42e808100fa 0xd84086882b1406 0x8f45fa4e8d953a)) (q (w 0x217445487d710a2 0x145441588d31d1a 0x3ac1b0810d01fa 0x2a7401588b9153a) (w 0x2fd61ea8510847b 0x357c028848d1785 0x34fc63e81710b92 0x23a467181511236)))) (q (q (q (w 0x44454e8e8d8a2a 0x22e211ec23d06c2 0x8f44434e8f953a 0x1cbc090423d953a) (w 0x55c58d41218e1a 0xbc1894e918e26 0x3840ab89630242 0x2a446c889fb0db6)) (q (w 0x1fe40158b0d0746 0xd8440187090b62 0xcfa4fdc23d101e 0x88425b874d1996) (w 0x9424984311cee 0x5240708121005e 0xefc4df8db70a3a 0x143428986c909ba))) (q (q (w 0x167401587ff01fa 0x17245a58bba8927 0x4147488bbb9abe 0x10842b18493022e) (w 0x1704404860d0a2a 0x1aec18941058b3a 0x1c0c4c78c008927 0xe8c6498d5f198e)) (q (w 0xd8472687f7020a 0x167411e87f91012 0x41611e880f13f6 0x1fc2192ce070649) (w 0x1fe41928361961a 0x1c144078e851006 0xac11e87ff0c6a 0x2b4428d4105820a))))) (q (q (q (q (w 0xd1c0ac8cc8847b 0x27ee0a48d90864b 0x1bd4378830314c5 0x19a531cc97067e) (w 0x19e20a862b095a 0x8f647d823d0e05 0x105609481390f9d 0x11ac00d801514a9)) (q (w 0x17745a387fb099e 0x18e4384854d1296 0x10fc72244ad864a 0xecc1da839906f2) (w 0xd1c256817905a6 0x32f221fc7090c72 0x23645a78ad181fa 0x2d1c3fd84cf0dc2))) (q (q (w 0x1c242a6894b0bba 0x3006586881491b3 0x33261bc87b90de9 0x39643f74ccb9216) (w 0x754665882b10e6 0x362c46cc8d903b2 0x1c240828515087e 0x39141b48178887f)) (q (w 0x18e411a8347095a 0xedc28541798e12 0x5400f846b0776 0x2d1c3fd84cf0036) (w 0x1c242a6894b0bba 0x23b4586882886d3 0x11c404d8192895b 0x2f61a3865f017a)))) (q (q (q (w 0x199c0fd8a931b55 0x11c663386f11192 0x32f442b80fd1655 0x19b466e88c88cbf) (w 0x26d418c4b2b8cce 0x2f5a4dac1fb10ae 0x2df424b8bd78eb2 0x270c38188fb0a36)) (q (w 0xdec1bf83a30b62 0x234c466860d1216 0x5e442f443f887e 0x20cc28a89c305c2) (w 0x4141b481d90fba 0x10fe21f888710fa 0x2a4266ec3e70a15 0x199c0fd85f10d62))) (q (q (w 0xde44ab86f9115e 0x36aa6dbc7090056 0x362c4574e259c4a 0x2f44328db71c4a) (w 0x20fc082851513f6 0x10fc45c8879115a 0x2c3440e40bd8056 0x41405e81d51b6f)) (q (w 0x10fc45688b910f2 0xbe45cc40bd8056 0x13ac285443f8632 0x19b431681b49c4b) (w 0xc5426e8b72836b 0x1aaa486c90d0a3a 0x2b72722c7ef0992 0x24a256ec4dd0d6e)))))))) (q (q (q (q (q (q (w 0x1740604e598aa2 0x11ac27586ca80bb 0x392749c1ef03e2 0xa7c3554e978aa6) (w 0x20c19b4e998cea 0x249632689248107 0x336a74dca09101d 0xfbe63383ef0dca)) (q (w 0x11c274ec987101d 0x20da238c65f0d82 0x1b043338511077e 0x3a7e1bc86f50df2) (w 0x11c665e80fd08e2 0x1b0435c827318c1 0x3a7c0fd865f1b56 0x142a139ccbd01fa))) (q (q (w 0x3f40d7465f8d82 0x9cc46e4e9f8a22 0xe8c68d4ea190e6 0x3a961b481d90fda) (w 0x203c3f781d906d1 0xefc216808100fe 0x238c45483f51d3e 0x32d46c5888710e6)) (q (w 0x1432753cc670d82 0x3512754c54914b2 0x1b241a18c89008e 0x4ec2a68cd30a26) (w 0x15245044eab901e 0x2e944544a098a1a 0x5c428e80810b26 0x2822756c4dd02a2)))) (q (q (q (w 0x28264398ead1ab6 0x2a3c1bc8ea511d9 0xca2752c8710276 0x1b24339882d16be) (w 0x20b628689110a26 0x1a94316890111c5 0xefc66d84c50d1e 0x1b0465a88a90a22)) (q (w 0x22a427a80811706 0x2ddc439885d101e 0x32d466986e50cda 0x2bfa480cc670d82) (w 0x2b561fa852115aa 0x277c7378d250515 0x191433686bf0dce 0x244433986e093bf))) (q (q (w 0x133c2e946e18ff6 0x15343fd8b6b0b7e 0x5e45e7841e96bf 0x2a546fa899d043e) (w 0x203c5af84d50ca2 0xfd44714b5f8a2a 0x280c41585211c16 0x34962c98ccd02a2)) (q (w 0xe5c58c8ae70fdd 0x19d4692857f06d6 0x1b942758c610dea 0x2dbc4714e0b910e) (w 0x317c35586390cfe 0x31843738e6f1d5b 0x382c5b58673099e 0x382e5af88dd1152))))) (q (q (q (q (w 0x3abe2a6813b0dc1 0x3f41918d5702e5 0xd0411683e70a22 0x1b9427586f513d2) (w 0x3ab26abc2e708c2 0x355c5b58673099e 0x23744548eaf101e 0x355e5bb84f505ce)) (q (w 0x334c2868d5b101d 0x194462f8b6b09d6 0x13d41738d570a92 0x250c1dc4d5796ee) (w 0x13ac286812902fe 0x2a546fa85bf043e 0x1d243e049438a92 0x2bfc6bc82bd0d12))) (q (q (w 0x238c2f083f516de 0xe04486815702f2 0x217445488870b26 0x7542e9882b11ba) (w 0x90c28a854d06d2 0x1fba0bcc4c50916 0x280c415807d1632 0x22a44438d25199a)) (q (w 0xf9a0bcc179101e 0xd3428986c9156e 0x24362a68cd30276 0x176257805d0839) (w 0x394473885711635 0x1efc3e387c10ec6 0x247c1e483c30d12 0x17841fa85ef1652)))) (q (q (q (w 0x23a4454880f11c6 0x1ab4333863911ba 0xac4173868f0d56 0x2ddc262848b09ea) (w 0x11740bc890d10ba 0xa8422981da82f3 0x1ca454a82e705e2 0x2e9425484a310ba)) (q (w 0x33720bcc1790016 0x30c02e42a19982 0xfba02ec46508ba 0x15444a043ef93be) (w 0x15c61dd850a883b 0x512394c4c10ba5 0x1afc67e49df81da 0x319c64c89570cae))) (q (q (w 0xa82501c6410cda 0x30f432f4ab78d82 0xc7c0a186f90dea 0x24445ee851299fb) (w 0x2f762a585e11ab6 0x3145ee827310d9 0x25ac2e94bdd8a96 0x33bc37084dd098a)) (q (w 0x12ac06b496b8a96 0xddc2e981db0076 0x13145a3869d187a 0x2ddc37089110a26) (w 0x2045c1896a86ef 0x1b4466c8e97100a 0x1a7643588a10a96 0x17f2370c64116ad)))))) (q (q (q (q (q (w 0x11ac1dd45fd8a96 0xf0c70a8b3692d7 0x7ec4208dab175a 0x2ddc27a4cd98bc2) (w 0x3496178826699df 0x1c62756c477079d 0xbe40188be106c6 0x215c18c86bb05ee)) (q (w 0xc60fd84571b56 0x1aec272868119b1 0x482757c8ef16de 0x116466c4121971e) (w 0x324a22cc5a708b6 0x19fc33386a50962 0x22a40fd8b6f175a 0x148c4774cd990e6))) (q (q (w 0x2ecc5c4452390c6 0xe8c64989c3131e 0x178429181fb175a 0xc44f54b898b3a) (w 0x2e2466c40318702 0x2e26366860d0caa 0xfb42118bbd0c55 0x1454671851b1926)) (q (w 0x381c56e88510d1a 0xc4082882b026a 0x217447188a903f6 0x2ef65c4830910e6) (w 0x381c4858b9d12c5 0x258e436859d1802 0x357c5be8bcb0241 0x5544e18cbd02ae)))) (q (q (q (w 0x2f4c0158a9d1b22 0x3592090c0310b3a 0x258a5cec59d179a 0x4865c48bbd0242) (w 0x486090847110d1 0x258e2ce8bd31739 0x2324450886b11ba 0x162c2e541218242)) (q (w 0xeca5cec4b71713 0x1e247134bbd85aa 0x23bc50e4cd99696 0x221a6b2c4e50dba) (w 0x2a12713c85f12c6 0xa3c2fb85f10846 0x256c70683b51796 0x1e245bb84f50562))) (q (q (w 0x2d2c5ce85c90966 0x21cc535881517a6 0x2a1628a882f10de 0xebc1da839b17c1) (w 0x2ddc27a82b11c1a 0x171c25985830f12 0x2e7442e88e90b92 0x2a1428a882b19c6)) (q (w 0x96c542896304b6 0x336227ac1211c4e 0x357c4b1c5c90246 0x96c2ce8bd31036) (w 0x229443188771152 0x9ea27ac12109ea 0x242c40183790276 0x350213dc2fd153a))))) (q (q (q (w 0xe745e0407f80fe 0x21f413d88d2950b 0xed227ac12109ea 0x2f841588bc19c1a) (w 0x2d2c259878919de 0x208c5e98d5f0b92 0x21fc46e825b0b3a 0x235c42588a110d6)) (q (w 0x48609084f51192 0x14340c684ed18f5 0x2e4c039871a89eb 0x5cc0a68c9b08b6) (w 0x17246af8b4b021a 0x2e645cb484b8b3a 0x266a5cbc02b1abe 0xd8c0708b971732))) (q (w 0x32f407e8add0a3a 0xd8e0fd802b1abe 0x13d62a88df509e9 0x32f437880fd133d) (w 0x2e5e6fa8c889337 0x10844398db906c5 0x3638242 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1842018980395655174),(4,136901949825159),(5,1153045213960806560),(6,70126220951341722898841734),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,712789),(22,129757876101316),(24,454911394677334045),(26,65288930955623952536486021),(36,59243416400319521383055493),(46,2654101775293129250961359343008973535396987025),(47,22541666254865),(48,7969822193993922060423),(50,1035941177416278183),(51,69823804943402543954854023),(63,40134926172177),(65,57430765635211376213024841),(66,2028451434957481429006789376000004),(85,950360688592978068),(90,505136361888357663348114980996),(91,515044718053547161499015979150),(92,815244451555500158),(94,127005673390167),(95,14905446622258300067881),(96,4422080338314117699579800034803847),(98,16711999704),(99,1117015860944035927),(102,722987208043732520057752944644),(103,1035947774888738918),(105,7047444454062500708488),(108,101166210342935),(109,1121518367436087446),(114,140754200232089),(115,138004280418500),(117,17248010336),(124,75566202618122521378521275),(130,127005673848919),(131,262470492037476325645896499244),(140,262470492295739760873408970758),(144,633894217150933456316256952407),(145,572010484829134927),(149,1026904286447829079),(166,47830433693715),(179,117657945956485),(181,123708548292761),(187,815235655193903188),(188,633894217187826948312033902679),(203,141299324551220),(204,702645113209921557),(205,102266930839715),(208,8080475631340185878675),(209,71335183686948202099261597),(212,65893393982524857099894924),(214,123709957988512),(215,1153047411841998868),(216,1031448014356914196),(218,1040457420689014952),(220,102265387180181),(224,8043667713235424002181),(226,8043627195132965789829),(228,88255274419400942389723140),(229,981902380337037398),(230,88255274414892394825711620),(232,1328620170231005260),(240,972895731106570393),(241,125908511531209),(242,1031441426146336915),(243,1040449724912705683),(244,99517144924293),(252,69272722440216),(254,16711950505),(258,10773132750418941878276),(259,8264843990133075779605),(260,130303201681506),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(271,1026919682631049348),(276,1324083581899038726),(277,51680200941594),(283,8560329705974398263431),(286,69823804758733514997424190),(288,1035923583082487942),(293,9445187876035798409257),(299,9187550532977523703905),(301,140751784026269),(302,900803498021822473),(310,6789217066326523396244),(311,1040440377923149974),(312,549493036112388155),(313,9445746392760215576617),(314,9261094286850977448086),(316,16711950489),(317,8265100711256834965591),(318,53332622827593),(325,102266259734690),(333,8560226109437932765193),(336,8412688192243150454984),(342,1067448230181314708),(343,6936768500367971557521),(349,3020234781),(352,1153051262549614759),(357,1031442526463664276),(358,1121522215525351612),(363,981897982155915292),(367,137455665422524),(373,837766848812695697),(381,882804489857040436),(383,117110337872029),(384,125906229469337),(390,9445746397714729664665),(402,127004935659667),(407,454892702174330888),(428,69825297096763),(429,1040435979876663446),(430,1819524075560075308),(432,702645113276768280),(433,348487031268708021143116651784726857310261),(434,200662080077828),(436,123709353623705),(441,124258908332187),(442,114903864606728),(443,348487862117364750201406672159256662442132),(450,262461424171356897654241132550),(452,14026547294),(469,34088082055197),(472,463926292661289037),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(483,136903694680233),(498,954875284611965060),(499,1026932878649892996),(500,1026937276696404100),(501,1026937276964839556),(503,9445863495154137374882),(507,17614319690375608294463702585332269060),(512,103915996954791),(515,1116971880478654505),(521,8302007728900203028615),(522,8265100695865148883040),(524,963883583378350214),(525,1035941177416278150),(526,959382183109795993),(527,1035945575865442438),(539,70125372288515545212592150),(542,69823804988457783964074153),(543,1703910595355922367403968960954374),(553,103915527094429),(555,7181475876),(556,11601851326022682638186018753161758476910010089476),(557,1837526928123871308),(559,923326993851793540),(561,932334193106534532),(563,136903493230745),(564,986377388634980484),(565,119860593524899),(568,77379517556003541470322729),(574,1153049063325450413),(585,45633759518756),(588,105015844151461),(589,860289795288826018),(592,9445795942810135167150),(598,136349911810101),(623,69823362190021227606909078),(634,64382716215267745625981076),(636,360328106927792153),(637,4706091021030469692804887165108393),(657,60452489658754008978481192),(685,9445854489603344892057),(686,71335183583365410937888862),(688,314467903286734918135088365612),(693,551275048751903001356574278560723528908825),(696,65289853454959972908580996),(697,92364815532057),(698,9445854485755523735705),(701,122608030015634),(702,1040455223679312073),(711,103915996954786),(724,981897982156111924),(732,1819524075560058921),(734,55531042119757),(744,136347495686231),(749,127008761307337),(753,1044962122311188615),(755,15436906723),(757,876638),(758,8523317307),(762,1837528577726980174),(766,9445854487955688300692),(773,125907571867812),(776,9445858967912862564514),(797,1153058409308496073),(804,140754200338601),(811,136904567062696),(813,99514258259992),(815,138003206545604),(816,131407076188334),(817,8560262142083443769477),(818,262472608100405039658971791377),(820,8523259949),(821,200118431744044),(824,1044961022799421613),(828,1044961022799618212),(830,8560320698775009263749),(835,1648378493358686254),(836,1648386740299874350),(840,131407076245678),(846,5192913421591465460151111417364567),(849,4161134609),(851,77380034150447230279761988),(871,1071986469257216060),(876,734172511369601045),(880,136904567431381),(881,8523571287),(885,860291444757594268),(902,213856219611140),(903,328785315336847385),(904,216055242866692),(905,218254266122244),(906,454914145604149268),(907,1751958533056086060),(908,222652312633348),(909,224851335888900),(910,7748447747163028619411),(911,1567305453124837404),(913,9187518997880366186646),(914,25389360799404313821626372),(915,71335183677961894102442152),(916,9445746397715736682697),(917,125909249589412),(918,8560329705972452130978),(920,108312969494662),(921,414377896640176147),(922,954875284611965093),(924,3350811),(926,3252517),(927,65894390187793823386845316),(929,3350821),(930,3186983),(932,3252519),(934,3350823),(935,1769972931565568044),(936,140754200354985),(937,1783483730447679532),(938,30829121195326570865147908),(939,1819512527466643500),(940,1842030525603495980),(942,121332028120386467543837097988),(943,3350833),(944,1751958535203831884),(945,1769972933713313868),(946,1806001730732277836),(948,1044962122311000230),(949,7416419876181286092936),(950,32038784983802034472189980),(951,436889300592959505),(952,8560118008751278063751),(954,454889953395154949),(955,3252549),(956,3285317),(957,3318085),(959,125909182521520),(961,3252551),(962,3318087),(964,1824016129241759820),(965,1153045214161797265),(966,1783483732595425356),(967,1013429776953188487),(968,1062945181115105437),(969,1071984270167023791),(973,3318097),(974,17614238570641620954697689451175550980),(976,3219805),(977,123709554950289),(979,3318109),(981,80273342496875),(982,38387158331941711673212932),(983,756685010740740136),(984,1026900988382969956),(986,900800198816596040),(988,16845365335),(990,954843394345042004),(993,80273342496894),(996,963850593599782998),(997,1035908187637710950),(998,684627416702812184),(999,1008886589873487968),(1000,810728206269186100),(1003,8301994210401719582854),(1004,657604719426961424),(1005,125909249466537),(1007,1013429776952729733),(1017,8486475169636828758163),(1021,1153041915627348168),(1029,981897982155882520),(1032,65289853387405978967785604),(1036,54429382639636),(1043,981897982156251301),(1046,5192861427202789068066471781138580),(1048,70125999540872143038890160),(1050,486444288650321940),(1051,486444289657053225),(1052,29139474219027),(1054,15053020599040051159118),(1056,463926291520200745),(1058,1823973793681547270),(1060,8560221590442927595656),(1061,2576128492271751854903519386771481),(1062,15839486140),(1064,140749166624925),(1065,17181802557),(1066,454900949786730532),(1067,454900949786730537),(1069,454892702778163205),(1072,463893304023654407),(1082,262461424171356899302904479748),(1092,262461424171356899304313880582),(1093,8449581680390435315848),(1094,68915560935102388437680265),(1095,1117012568181407864),(1096,30225949719762040749342724),(1097,887298197302730884),(1098,1116976830361927800),(1099,1116972980930379896),(1100,1044962122311188649),(1114,981901280825409620),(1121,972895731106521223),(1127,1008926177124515936),(1132,633894217187826926870483099701),(1139,81918515552281),(1141,454914145604149284),(1143,463922444504809545),(1144,463924093772251215),(1145,16779149373),(1146,46732801155094),(1147,104465954152598),(1148,1130531065322373282),(1149,69825297276990),(1150,103913848479780),(1151,382838957635182617),(1152,633894519419281837675609309271),(1153,463922444504735766),(1154,1013429776953188485),(1155,1076464776492998806),(1156,1071984270166614182),(1157,1040444),(1158,564568667850718547932641304729),(1159,138003206545556),(1160,1153051261476184212),(1161,127008962420905),(1162,1013428127551529110),(1163,7969952822025367224453),(1164,968391031363379333),(1165,53332152991769),(1166,17181728956),(1167,60480052568134),(1168,977365239832674376),(1169,977347095474798616),(1170,140754200207561),(1171,9445777915215942647983),(1172,972894631594729625),(1173,1153058408301666473),(1174,33551602663466231273193518),(1175,1153045214564909257),(1176,977365238222061640),(1177,977365238222078024),(1178,53332018634781),(1179,127558718603460),(1180,8707894651363880632489),(1181,8560329705974398525606),(1182,8523368657784919367830),(1183,1071983720276877513),(1184,972894631594926281),(1185,20828907469367633742533625172598447826496149266585),(1186,1153058408100339896),(1187,689132662241525788),(1188,972894631259349140),(1189,1153045213155164313),(1190,6198795141428650868776),(1191,7379386762146062336052),(1192,1153058408234393753),(1193,9150274193224595308596),(1194,1121523865665339576),(1195,17181745340),(1196,689132665060360244),(1197,32039854985043497118449708),(1198,70126147164364328548991125),(1199,101167217746067),(1200,7933005284632488460420),(1201,2576128492272010149855147325726749),(1202,118761685950612),(1203,1121520016770400425),(1204,104464947290247),(1205,65894242622850078675615876),(1206,454903698095767557),(1207,140754267054237),(1208,262474420308376188456381071364),(1209,1564720),(1210,101715093651496),(1211,1044936280432255139),(1212,1040433780048076967),(1213,17181548732),(1214,977365239832690760),(1215,69825498636368),(1216,9261310487120478986302),(1217,1071984270166769833),(1218,101167217746068),(1219,1153058408100176025),(1220,855785096015585430),(1221,40133852299281),(1222,1153024865478656068),(1223,69825498669118),(1224,1153052362061684944),(1225,116010826121366),(1226,123709756727450),(1227,46733808001044),(1228,968391031027835033),(1229,77379960277913537637425193),(1230,1153049061915730089),(1231,138003005079700),(1232,747626677148000276),(1233,8560329695525748785224),(1234,29140413816852),(1235,1013398437112283152),(1236,1450044),(1237,136901613223960),(1238,1121512867863625752),(1239,65288783381671362859958405),(1240,8560320698775009566884),(1241,1017933926738911410),(1242,7969952762092520382505),(1243,8560262144832491298952),(1244,16712007896),(1245,29138735923205),(1246,45633759518740),(1247,572010484829143110),(1248,262473514794756239832910438404),(1249,1040432),(1250,1450111),(1251,4685968450061643268132),(1252,1153049061915730065),(1253,129757876101284),(1254,9445759889820773425320),(1255,270245116042616837),(1256,454892702644117542),(1257,40134926082070),(1258,109406776270916),(1259,16711753912),(1260,101167217803412),(1261,5192881236359554340837828459045060),(1262,1044961022799618244),(1263,6641530511650326749316),(1264,454917442998018089),(1265,8523620432),(1266,59380406575172),(1267,486444291267928132),(1268,117110136447109),(1269,3557163037),(1270,101167217746053),(1271,54431530385428),(1272,124259512500402),(1273,436895898602479645),(1274,828744798835220500),(1275,9150485846458861035540),(1276,1116976278525370388),(1277,10134478935),(1278,1031443076219117701),(1279,1153058409375523029),(1280,29139004497928),(1281,140754200338600),(1282,47833655091225),(1283,7379508369781562966041),(1284,77379554449528524542500889),(1285,360328107062009881),(1286,8412530502476195242009),(1287,454914145604223049),(1288,810733705034899477),(1289,40134926082068),(1290,328801260268757017),(1291,136901613830196),(1292,22541666271249),(1293,8412616116498780954676),(1294,4686022489958167199788),(1295,1071984268623085677),(1296,10133643284),(1297,1071986469256175665),(1298,103366442524836),(1299,1017928977325973682),(1300,103366240968852),(1301,4026900521),(1302,136901345706132),(1303,67627213692996),(1304,1013409432967815316),(1305,9194119188),(1306,127558718603428),(1307,382843355278901268),(1308,7379400274594278998037),(1309,837770697707470998),(1310,972895731106496665),(1311,828761849185280148),(1312,382835108740366361),(1313,71333560125763489279221905),(1314,6936696433977102311557),(1315,136901815607460),(1316,92915846799445),(1317,1044961022799356068),(1318,108307600261140),(1319,436895898602676292),(1320,46732801155080),(1321,53332622876701),(1322,70126220694607953212260484),(1323,8412728707044791787668),(1324,9999425558),(1325,6936804533563708219540),(1326,16779149360),(1327,572013783364001814),(1328,117112082825237),(1329,9445588748635678670998),(1330,3726571094801937383449),(1331,40133852299269),(1332,8523317296),(1333,963862685744357416),(1334,137454121820307),(1335,62870046267194771252543621),(1336,1121523315103957145),(1337,8523161617),(1338,46732801359901),(1339,8523825246),(1340,999917878962200726),(1341,136904768659609),(1342,109407715909714),(1343,4026867729),(1344,136904768675993),(1345,136901614051380),(1346,8523309085),(1347,1153058409375506585),(1348,1153058409174278345),(1349,140754200363189),(1350,574459795051865849585375518740),(1351,9445746392766054867092),(1352,8523825239),(1353,59380406312996),(1354,1013420430365892761),(1355,1121523864994226360),(1356,572013783363952665),(1357,495452589698629654),(1358,8523538457),(1359,1153022671824756909),(1360,125909249401001),(1361,136904298897592),(1362,136904701649080),(1363,1564845),(1364,1044962122512515238),(1365,122060220833945),(1366,118761685827731),(1367,454910296507842580),(1368,1031443076219551949),(1369,140752186679453),(1370,7181475908),(1371,9261292464478787043528),(1372,109413756452999),(1373,6936754985170774499476),(1374,38387490413869084560539692),(1375,463922444504735782),(1376,16711614633),(1377,70126220951341722898866310),(1378,4381493223491685054086858595696774),(1379,2576128478972128826451869818847241),(1380,9445746394416463552672),(1381,9445746394417134690464),(1382,9445746396066469306528),(1383,65289410679057909577621637),(1384,1153003425001545769),(1385,576949881743031782161312530582),(1386,55617155207089475902169161),(1387,77378189259869824916013124),(1388,1040435979876712623),(1389,1013431976379195542),(1390,959348091269046308),(1391,140754267447484),(1392,55528894382125),(1393,136904298799288),(1394,65287897906426778783719557),(1395,47833654960145),(1396,9445746394416463446176),(1397,127008962560166),(1398,1040432680938946695),(1399,4021732515179024228398),(1400,8449437547608159715461),(1401,131403989008559),(1402,101167217893526),(1403,101167217795220),(1404,4058747622506346389541),(1405,101167016493119),(1406,56631627399206),(1407,463926292795432998),(1408,8560329705973458739335),(1409,101167217688724),(1410,1126026365982359730),(1411,140751247286460),(1412,1044961022799618249),(1413,1071984270167023814),(1414,8523259933),(1415,972895731106103367),(1416,1130533264211607716),(1417,1153051262348460196),(1418,140754200232117),(1419,250093509938992619872183500836),(1420,123709957578897),(1421,14647138180724011745284),(1422,12819259566),(1423,1026930674659663941),(1424,136904768684201),(1425,125906229338245),(1426,63777626147688221615734916),(1427,1153045214564909263),(1428,463918595274121235),(1429,8744765551137371103273),(1430,968391031363502228),(1431,846777897163571333),(1432,564557484216872355952596328596),(1433,32039670540121858879045636),(1434,56826302738913760392159300),(1435,490941842641748012),(1436,382843355748802580),(1437,1548415),(1438,7674638256168252833801),(1439,15839232179),(1440,1130522268155822230),(1441,15944596389893),(1442,6510305365),(1443,1153045214162182304),(1444,53332421550148),(1445,69825498669085),(1446,69825498669141),(1447,981897982156013608),(1448,5704458259),(1449,29140078370836),(1450,8523726907),(1451,136904768757973),(1452,25389360799403214108672004),(1453,123709488275589),(1454,118211795779732),(1455,348487031288990442233556073113931064467480),(1456,65289927304980064185040958),(1457,972894631594729629),(1458,972894631594729605),(1459,15369314467),(1460,3726625152843020312601),(1461,119860593524862),(1462,218258762702873),(1463,495452590638293065),(1464,968356942811529342),(1465,118761551708181),(1466,564565040962561218607280554141),(1467,17181352109),(1468,1040449725718405270),(1469,69827176046639),(1470,69825296998447),(1471,490941842641748017),(1472,64986994540522037685321744),(1473,9999425544),(1474,110621398422651286210592814),(1475,101167217819798),(1476,53331683287069),(1477,103366241058964),(1478,968391031027835037),(1479,486444287844851717),(1480,32040076400018327283007504),(1481,32039854998555396720361488),(1482,1040453574143418569),(1483,8412674674845252124825),(1484,25390246441303524251942918),(1485,385041),(1486,53331481927709),(1487,8523218991),(1488,101167016362044),(1489,77379960255384546129690686),(1490,1153045214564884681),(1491,56631425687559),(1492,56631627227183),(1493,46731995848709),(1494,59380540940324),(1495,262473817100029646078455365636),(1496,10847149439983603220503),(1497,56631426293839),(1498,1548350),(1499,11953868506667541897220),(1500,59380540940356),(1501,119688342092277903646072861),(1502,4161134633),(1503,55531578957860),(1504,1819512526795554845),(1505,2150165702038093121361511979204612),(1506,118211795820692),(1507,1153024870847905940),(1508,8781695141208057897161),(1509,490934144717955118),(1510,8523702366),(1511,1044928033289609351),(1512,117110136406173),(1513,8523595835),(1514,56631627014151),(1515,33551602663459632861003820),(1516,123315119551116292538335291),(1517,14610240190626971353116),(1518,5192913420684328170865956013645849),(1519,1472735358306861132),(1520,1819512527466668073),(1521,127558852821167),(1522,8523620444),(1523,91820294217736),(1524,314468809981099630207420448812),(1525,50583642480708),(1526,8523726942),(1527,7342632901535245418628),(1528,454903699236519941),(1529,56631627382820),(1530,959382183109795988),(1531,15053020595190955098181),(1532,8523368657784785150088),(1533,1117012568382709880),(1534,972894631594729619),(1535,140752857825467),(1536,756690507828469800),(1537,6510313551),(1538,9187505468939473985544),(1539,968358042658701438),(1540,6678410486798229078056),(1541,3800470672084522532871),(1542,954862087519248519),(1543,3910993494593413103620),(1544,14942434715138039472204),(1545,25841275027464),(1546,53332018831433),(1547,136903627808916),(1548,103366442524835),(1549,999917328870326343),(1550,999917328869679127),(1551,70126220933327874010955926),(1552,7859209291242790887558),(1553,8523395679932774949014),(1554,8560262138234951311495),(1555,586853704731496090487578239174),(1556,7969952822025031950483),(1557,999917878962102407),(1558,69823657410009289765077124),(1559,7564011834922329342097),(1560,68916557090809215412502669),(1561,136903493492920),(1562,53331616145476),(1563,1026922432013565992),(1564,47833654960135),(1565,56631627333679),(1566,1067478469435760772),(1567,463914747386470468),(1568,12027664488512367419431),(1569,11215841098488600633360),(1570,56631426162767),(1571,8560329705973861654694),(1572,4026900497),(1573,6510215247),(1574,88255311515560969450618884),(1575,454914145603756037),(1576,17180762173),(1577,12839352759550854438940),(1578,7859218307238809895077),(1579,53332622778385),(1580,77379554490087314904653984),(1581,32946807671730444488507436),(1582,1035950524204638342),(1583,127558449995952),(1584,16779149537),(1585,16779092193),(1586,8523364151435908554902),(1587,17181917413),(1588,454910296508121096),(1589,38219686411668413205998678092641648788),(1590,569520428118590078569229238409),(1591,9445777926760882086064),(1592,130298906689604),(1593,999917878962176153),(1594,65288783476248604302254213),(1595,16711876792),(1596,7969961822626411495577),(1597,63778253305456582278062212),(1598,6510313559),(1599,1035950523265114246),(1600,569517707998579934010404946054),(1601,1153045214162165920),(1602,9445795942808457650352),(1603,10773348927599706152964),(1604,8412674663849263308932),(1605,68915560935102388437680260),(1606,120410819035284),(1607,55614388154938324832272447),(1608,140754200355000),(1609,6510272592),(1610,127005741097110),(1611,138001461330070),(1612,16711983288),(1614,972895731307823254),(1615,6678478045741919027240),(1616,65289927187903518518485139),(1617,7859128219301800099880),(1618,1121527164602982497),(1619,490941842641748005),(1620,32946955268203781080842308),(1621,2150168177918503742550628840448004),(1622,118761685950660),(1623,1121523864994128056),(1624,454917444139032612),(1625,463926292661215268),(1626,1031448024021876937),(1627,123709488275604),(1628,9445795942809799827632),(1629,17181548671),(1630,1152977033501155348),(1631,1126026915805282482),(1632,118761551708293),(1633,8449631216137508806790),(1634,46731190542358),(1635,4161085457),(1636,140746011893821),(1637,17180909655),(1638,47832312815641),(1639,1121520017173315792),(1640,32040260732335680246677510),(1641,1013427028241064089),(1642,1153045214564901065),(1643,972894630990553221),(1645,1031444175731146949),(1646,68916741670855888527229060),(1647,70126147096801536703266948),(1648,68916630976877348584063108),(1649,14362091615),(1650,1639365795270721604),(1651,3557138452),(1652,972895731106570390),(1653,123709488275652),(1654,67708074128179588696260758),(1655,140749636485282),(1656,140754200355032),(1657,999917878962176135),(1658,1044931881915850887),(1659,1121518367436087431),(1660,136904768757975),(1661,574473397570472581674774593668),(1662,633894216855785551138045468821),(1663,130305551278212),(1664,959377234703327385),(1665,118211795853513),(1666,972894631594533017),(1667,118211795460249),(1668,17181597884),(1669,8597029514596345782420),(1670,1153058954366132379),(1671,1031441426146566297),(1672,968373436022988947),(1673,118761551274131),(1674,103366241099924),(1675,1153040266158547149),(1676,8781695141207319584934),(1677,34088887328785),(1678,67103352950413652806238343),(1679,4624924240484863793642370216673428),(1680,7563957791726800871560),(1681,125909182357661),(1682,8560118005452541927560),(1683,1564732),(1684,534855084371945943980223701127),(1685,118211795427476),(1686,118211795656857),(1687,69826371084375),(1688,999919528296767638),(1689,1819512527668027438),(1690,4161183773),(1691,9445777927860393476271),(1692,65289410679057909309161607),(1693,15369773244),(1694,1648386740299874343),(1695,6107619353),(1696,22542404427784),(1697,1040432680939102358),(1698,7859141737249454194841),(1699,7969961814927749488775),(1700,123160269275341),(1701,30830486416546749686530052),(1702,1044961022799683785),(1703,16711852185),(1704,16711999672),(1705,51131451678741),(1706,8264952076524132671509),(1707,42539920811644341092967891430917783639),(1708,16711999669),(1709,9999933465),(1710,124808865546388),(1711,6510329933),(1712,125906229469332),(1713,815249400096071828),(1714,38386863170525733774237740),(1715,17181663420),(1716,68916815426303685291212965),(1717,64381498707634834069553192),(1718,15839551676),(1719,136904567357609),(1720,1153058409375604949),(1721,887308094182588581),(1722,127008962683081),(1723,1121515609998917656),(1724,10847149439983603220486),(1725,69823915655410877583401122),(1726,6198808653876867432469),(1727,702630817612669013),(1728,7379265139667557302294),(1729,6789194545579406041221),(1730,1013431976379072665),(1731,972894630655074437),(1732,9445777927860326572208),(1733,1040457423104934056),(1734,7379508363184359145493),(1735,8781695141205238923414),(1736,8523538454),(1737,136904298913976),(1738,2039977),(1739,9150292209824074612856),(1740,83019436843090),(1741,14647394889752002502660),(1742,1571814550109012044),(1743,262471399174598938578800705564),(1744,32038674249289996760563716),(1745,255045268472649515252393877508),(1746,314466089639674505318860234760),(1747,2150158271677774314972787948003374),(1748,8560329682882036834440),(1749,454896551270432809),(1750,130857387729065),(1751,8412679160296561352741),(1752,125909249630404),(1753,13429693611951067070505),(1754,8412399899736201928725),(1755,954848891433025589),(1756,6510338135),(1757,1071984268623061157),(1758,21762140573662811898560516),(1759,1842018978516606982),(1760,32038674249289998237229062),(1761,217710416355372),(1762,21103644608692307147635894788242481161),(1763,8560320698774204096645),(1764,1153052362061488329),(1765,32039854985043494433767428),(1766,70125667467947571359719559),(1767,122060287959187),(1768,12147990681),(1769,454892702778335252),(1770,17181802675),(1771,954848886466486293),(1772,9150436320062401396777),(1773,99517547618454),(1774,14905446626656480796713),(1775,2576118587844743040491321496322052),(1776,1026919682362613909),(1777,5838675988),(1778,103915929854108),(1779,7859159740101682143365),(1780,7969930299079227113481),(1781,64987179116064012466552977),(1782,14610298741271156154444),(1783,1648378493358686257),(1784,534854480019622002423021846660),(1785,454917442595323949),(1786,117111478493317),(1787,7969952820925856006277),(1788,68312389455025462735765656),(1789,959382182505652357),(1790,963883583378350217),(1791,981897982156275784),(1792,968375086901149849),(1793,7969822190145161552008),(1794,382835107062530056),(1795,140752991871133),(1796,30528992849413294539522084),(1797,348487031288990442234293992420326054543447),(1798,1819512527667970077),(1799,3394583752918373408805),(1800,104465752727718),(1801,10773132750418941878293),(1802,55531914371117),(1803,1013428677710029001),(1804,1842030525804879918),(1805,4685936917166730846270),(1806,262474420123940274566078980100),(1807,837767398904086678),(1808,3800484189480675614761),(1809,238717171281231877),(1810,120411020501188),(1812,328789163828871193),(1813,9445795938959898312873),(1814,7859159753297432559769),(1815,382843355748802585),(1816,564566551308115938458780082333),(1817,454910297112125460),(1818,572024229798355023),(1819,14905203422929881440260),(1820,572013783632502857),(1821,55528357437448),(1822,69822255232231323395088406),(1823,454917444138770437),(1824,463926292795170823),(1825,88859811332358983263518726),(1826,77380034168478676252868624),(1827,454917444944371785),(1828,1480737233094692327419541605974025),(1829,14942047361034696671238),(1830,1040424431178752087),(1831,1787976886391980036),(1832,1842020078028251140),(1833,32989308690452),(1834,1819524075560099884),(1835,64381941429492603098791988),(1836,959382182841196697),(1837,67627347927078),(1838,274854728576352975323606138924),(1839,56631426015279),(1840,65289853400911829846261893),(1841,14647097629632178044934),(1842,74961259836229473207877752),(1843,29139474292756),(1844,16643981372),(1845,454892702174257172),(1846,8264848494286016135264),(1847,102266461036706),(1848,123616465476733266517180420),(1849,9150485846461948174361),(1850,99516071002140),(1851,10847144905045612494854),(1852,1153024865478656036),(1853,116004785676310),(1854,125906699329705),(1855,364833905914200072),(1856,47831507476487),(1857,10847149441632870662150),(1858,136904701649109),(1859,8523409190730717511876),(1860,1648378493358686271),(1861,1819524075560075305),(1862,4649016403569095647236),(1863,116554071703577),(1864,14647138180724011712516),(1865,1126017018657079459),(1866,55528894341140),(1867,140754200207513),(1868,1153052360450744493),(1869,900803496814239785),(1870,9445854479156641775640),(1871,9445764407166041096245),(1872,77379665184060904158773301),(1873,8523368653936024666308),(1874,633900261816925007164189384824),(1875,633894519419281837125853495383),(1876,8301994215352138145814),(1877,68917073712233269964029976),(1878,11953981098307493601284),(1879,314467903545007355613583679529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2eca64dc5511b99 0x42c7464cd98bc2 0x20ac5cb880f1bc6 0xd8c090888704b6) (w 0xed472f8e0c86c7 0x1e245c982e1198e 0x11bc23985ee9b9b 0x3122713c5e11b9a)) (q (w 0x48c5c9895b0706 0x3a363718d9e9893 0x2e4a1b1cccb06c5 0xe045a583b505c2) (w 0x17246af81231d1a 0x235c210802b0b8e 0x3122758c59d10d6 0x2f4c2e48d5f1696))) (q (q (w 0x2e5c0954c498b3a 0xd8c46e8eb110fe 0x53472541218242 0x2f845e0412b908a) (w 0x39040a98dde86c7 0xd8c09580070002 0x2be458b412b97a6 0xed41d7839d0df6)) (q (w 0x91c57e43638bc2 0x5b40b98bad0a32 0x383437c88450cce 0x16b4720836306f2) (w 0x37ea1b1c12b0b4e 0x9ec43e46fb87b6 0x234c464886908e2 0xd0c68f41218242)))) (q (q (q (w 0x3622238c2fd13f6 0x4ec2384af98c6e 0xe845de44718aa2 0x5241108c96962f) (w 0x1c044818abf0732 0x21cc535886d10c6 0x124a481c6db0a2a 0x338c55f88ef048e)) (q (w 0x238c45483f5085a 0xb4c35544938a2a 0x19fc2e483b50962 0x124c5cbc59d0dfa) (w 0x3a7c1df83d91206 0x1b043368309036a 0x255c1bc8c670db6 0x2c4c19185108927))) (q (q (w 0xb4c1708e449207 0x240c66d868f076a 0x21cc443885d19de 0x319c37286c10cda) (w 0x124c5cb895706f2 0x319c4ab86db06f2 0xa2a249c1210cda 0x2cec4694b1385d2)) (q (w 0x1ee456f4b978926 0x48424988d3172e 0x124e26e8d988243 0x2e5e1ec85510a15) (w 0x20ca32fc65f0de9 0x359425e4bbd9832 0x3954091879b0f12 0xb841d785c91abe))))) (q (q (q (q (w 0x1e6e2ce83b505b6 0x200a514c13b1451 0x2a4c5704bc1953a 0xad45e58e5503fe) (w 0x2a4e1c089eb075e 0x2a4c42f894d1811 0x357c2e481230f12 0x21cc2ce8b4b17a6)) (q (w 0x2536435886f0056 0x2a4e6e28b431955 0xe84570cb7d0765 0x17240918a931892) (w 0x29ac549cb4b1abe 0x1fdc437851510e6 0x3a324a6c94d1813 0x31262e385c90246))) (q (q (w 0x21cc437802b1abe 0x25364a6851514d6 0x2c6e58d81551d21 0x2dd65ba8c31038d) (w 0x2efc618cd9d0b21 0x143424984f4992f 0x10fc42b44938aa2 0x2f0a21fc1fb1b56)) (q (w 0x39440b6817100da 0x2d0e03a8b4289eb 0x171a4ddc0751375 0x48c2e44cab9862) (w 0x2dbc69e8afe9acb 0x366c5814d3d9c4e 0x221c64483430046 0x103c64d4c898062)))) (q (q (q (w 0x15446fa86371022 0x34f44718c891152 0x357c3b1878d0f7e 0x172425885c70b06) (w 0x21744748031110e 0x22a426e8e589913 0x322424684b30a36 0x17240188959110e)) (q (w 0x258e5e989628063 0xc2644cd5f179a 0xc64a68c890056 0xc4655c02b1955) (w 0xdec1158bca9a7b 0x20dc42b832f04aa 0x196c2b7888703f6 0x5a4211842718fa))) (q (q (w 0x1a6452e422b9926 0x1b043f78c9b05c2 0x344c68281d30776 0x22a42a884931bea) (w 0x4d464984b10456 0x146c1f6882b10ba 0x48469e86e309ca 0x357c018894d0b82)) (q (w 0x74c249422b8bd6 0x12cc25a88a90fde 0x20ac42e81351926 0x8ac0188d650927) (w 0x13d422d40319b72 0x1eec5db8ce48457 0x146c2908e510efa 0x2d0c115848d0966)))))) (q (q (q (q (q (w 0x17242f5880f0b06 0x13d66448d5f0b8e 0x28640b880810979 0x8ac3ca8e510b96) (w 0x13d2115c76108b6 0x2534015851519c6 0x17ac65584bd8062 0xc4548880e89eb)) (q (w 0x34fc27a85c70ada 0x246c40744f589ea 0xc42e48123091a 0x2e3a091cd5f09ea) (w 0x1d43ba817316fe 0x2f44443422b8456 0x17da27ac1f303f6 0x325c2e5847308de))) (q (q (w 0x23a4415822b09ea 0x16742cd8595101e 0xc44a6802b0246 0x16744b14031897a) (w 0x237446b894d0247 0xac624422b8062 0x8ac46e859d11ae 0x16746b2422b8062)) (q (w 0x16746af822a897b 0x1572018c03111ba 0x18b42f281b50e4e 0x337c285422b8cda) (w 0x157674486fc89eb 0x3fc0368e711a95 0x394428f816d02e2 0x15be22d851f9686)))) (q (q (q (w 0x1dca371c1350a25 0xaa414547738e1a 0xf642a886e28553 0x1a22371c8a91056) (w 0x1adc30a87958446 0x253647783f5157e 0x258e4e18def0e05 0x148e43985230746)) (q (w 0x238c73b81f31395 0x148c091894d00f2 0x1d2c3e28b1b0002 0x17ac33687890f1a) (w 0x31f464985830966 0x148203ccb9d0b3e 0x23bc1fa86b71762 0x2fe05f83128a47))) (q (q (w 0x171a03cc0790061 0x22a22cac5950b06 0x25364528d5f0246 0x1e603c88630b3e) (w 0x2e5c687864319bd 0x1e450cc3d91bea 0x2c40d140798062 0x4d40e9862d038e)) (q (w 0x21743f788e3036a 0x5a4548865b1056 0x13942b688ef0cda 0xac25d84b31b3e) (w 0x17ac6af80790062 0x1af20d1c5c90b8e 0x184c307824f0616 0x8ac3cd88a30752))))) (q (q (q (q (w 0x34bc6e8851b10ee 0x367c272856d131e 0x218c371881b097a 0x357c2f584b10346) (w 0xc401585c70b92 0x286428a8ce300f2 0x1e744a640798062 0x3024091880f1686)) (q (w 0x357c2e485950bd6 0x238c5d98dcc8347 0x180c09185df0bca 0x19b43218c090bd6) (w 0x357c0d1842107b2 0x165403c80310b92 0x116c72881708247 0x23a45ce80811686))) (q (q (w 0x165460488a9101e 0x37b20d1c59b0b3a 0x2d0c2cd856f1c9e 0x18643e387948457) (w 0x139c28b871b0c2a 0xfb428c84368753 0x18543ca8618886f 0xea428f87c7086e)) (q (w 0x8ac2c585cb0962 0x177c2f288e310c2 0x23a430181f31686 0x190c3058c09101e) (w 0x166c2ce85950cda 0x68c1ec81a30842 0x48e03c80310246 0x68e316823f0c51)))) (q (q (q (w 0x39da115c5730fed 0x39440f98bb300ea 0xf6430586b702a6 0x203c454851b0a42) (w 0x3594259848d0e8a 0x314c618879f0f52 0x17ac6af85c90056 0x19fc0d187cc8753)) (q (w 0x34bc68989fd100e 0x1ff440787f111de 0x14542b18d3f09ca 0x146c1f685c10d9a) (w 0x68e2e383a909ca 0xc8c0b983190ff1 0x1a437b80fd06f2 0x11240f986bf1aba))) (q (q (w 0xf64321860b0c06 0x139428d83ed0346 0x12c42e3866d0752 0x1e4018822b0b92) (w 0x2f0a018c59f0246 0x25b203cc5830b16 0xe943814123822e 0x48c58d878c8347)) (q (w 0x357c2ca88dd0bd6 0x314a091c5c90966 0x148c27287470f42 0x18e46d443a591de) (w 0x27c09183a511c6 0xac3f7834705e2 0x12ec2e380310486 0x148c47141238b92))))))) (q (q (q (q (q (q (w 0x1e3405c8749192a 0xea612185eb110e 0xea42c18e75110d 0x324c63e8d5f0966) (w 0x1e32091c0310246 0x1acc27287491c6a 0xea65e688ef0a46 0x242c4e18b7d1c19)) (q (w 0x2f345a58789179a 0x357c7468d5f1aca 0x2f346b285c90b8e 0x17ba091c02b0246) (w 0x55c35b8cd11732 0x1234290851b02aa 0x2f2c46e88e91b4e 0x357c2e4802b0736))) (q (q (w 0xebc4f582b50b2a 0x2eda0aac1230702 0x1d8422b8ab50406 0x1e943bc85e11766) (w 0x2eb20abcc530f3e 0xecc1858ba91796 0xd1c19c8399075e 0x1af40a482f505ee)) (q (w 0x55c272856d0a3a 0x171c018802b0bc2 0x367a0abc5c91abe 0x172401585eb0926) (w 0x80e0aa85c71abe 0x5241f6826f11c5 0x80c272851d0a36 0xc446e8157068e)))) (q (q (q (w 0x347a0aac1550246 0x22a417e80b90aa2 0x90c4ba88870276 0x2e6091803102aa) (w 0x270c4c78b7d1b4d 0x5565e68bd30746 0x55e6b285c91abe 0x64205cc0b90246)) (q (w 0x310a091c5131126 0x45c1d78319056a 0x220208bc38113d6 0x80e12189751af6) (w 0x148c10181171635 0x116c3c6874d0ebe 0x12cc25d85830bd6 0x14542e485c71abe))) (q (q (w 0x2d9c18084210486 0x238a08bc0b90062 0xdfc367426f89be 0x9bc6978a1d0cfe) (w 0x13942b6851d0292 0xe9410185eb1862 0x171c6af84b10966 0x90c01585150b92)) (q (w 0xc0433686450842 0x45c05c803116ce 0x294325844e822f 0x25a2101c3d90aa2) (w 0x253c3da83811a4e 0x22a2137c1390252 0x17242588203161a 0xac1378d6110ee))))) (q (q (q (q (w 0x45c2e484b10406 0x552137c0310172 0x357c2e486e31aca 0x2e608b80b904de) (w 0x45e32c8b6f11bd 0x2e20aac6c51611 0x40438d40b98b3e 0x109c290426f8222)) (q (w 0xc065ce8ded0b92 0x148424685831785 0xc2e2e485c71abe 0xc2c6f684b91711) (w 0x1c443908301010e 0x21e01280ff0e26 0x357c40783a902ad 0x90c1848105100e))) (q (q (w 0x171a0abc0b90062 0x1f32180c3a90b16 0x2624119826d025e 0x27a41a087f5067a) (w 0xeac55e430b93f6 0x1a0c2e48d5f1b4e 0x263c47d870311e2 0x2f4c180830b0732)) (q (w 0xbfc3f888090486 0x1fe440780310682 0x201a0abc0b902ae 0x203c01881571c9a) (w 0xbfa0abc59f0172 0xfec6cf42ff8682 0xc066668d3f1236 0x14404384e716b1)))) (q (q (q (w 0x5b428e8521004a 0x17ac180408782e2 0x55c2e385c91abe 0x2a7444343018056) (w 0xc060ab83010617 0x17246e28da502e5 0xe8434343a59abe 0x1f146cf898f1a5e)) (q (w 0x12f41d2856b1096 0xc0446f888111c6 0xac2e485c71abe 0x167c05c810502ae) (w 0x2624200833c8173 0xd041bc83af0732 0x8cc73e87b08603 0x1a643508bad04ce))) (q (q (w 0x1bd437b80690cce 0x7cc105827502e6 0x289460c80fd025e 0xd044f483011a2a) (w 0xac2f580870292 0xc240ab80310486 0xc0628a8ce30172 0x32544128a9311c5)) (q (w 0xac2f580870292 0xc040ab83090486 0x338c01880b905fe 0x41440340318a2a) (w 0x6c0aa841c810f 0x3894225849d083e 0xf642a880a50406 0x33bc1738d368173)))))) (q (q (q (q (q (w 0x2f3c176821e82ab 0x541dd415799ea 0xbfe08689a08407 0x203c443810d1ccd) (w 0x357447e86f68603 0x3bc0a243a58d7e 0xeae4e7817281df 0xfee3fb82731009)) (q (w 0x9cc45044018e12 0x3aa220ec70910c6 0x109e5d285931cf6 0x16fa200c4010ff1) (w 0x1f5c2758c9b0812 0x2e9426a813b19a6 0xfd450a44378e12 0xf242d684588927))) (q (q (w 0x3904466889f1d5e 0x21040fd8bad08ee 0xe8434186fe88b3 0x1bdc3d986db0e2e) (w 0xde41bd837f1b66 0x11dc22c8421087e 0x21047208b2b175a 0x233401585e103f6)) (q (w 0x1acc47744598062 0x388a25cca910b62 0x1ddc25f83d305c2 0x11bc3b1878d0f2e) (w 0x227a25ec42d085e 0x48407584df8972 0x169c25e44e78062 0x7cc1d245178b5a)))) (q (q (q (w 0x190c3058603074b 0x232433684e707b2 0x3ac434887d08b2 0x315222cc0310242) (w 0x4ec6a28d01147e 0x3aa28ec2fd0686 0x147401881211782 0xc4465845909ce)) (q (w 0x5fc0ba8a3a88b3 0x37544888de50dce 0x139e3368d3b18c6 0x144c41686011221) (w 0xd0c09d854d1a8a 0x21ca28ec2fd0e12 0xda40ea885f1802 0x1f7413987e88a3f))) (q (q (w 0x4e41f345238e12 0x1be4547865f0ce6 0x148c17083b506f2 0x7642a687090a3e) (w 0xda40ea84e706d2 0x8ac273c7090a9a 0x311425e422b88b2 0x145c47786b709ca)) (q (w 0x235c1fa80811416 0xac139841d1d42 0x21da20ec7090062 0x1004115841d140a) (w 0x235220ec45909ce 0x1074384888104e6 0x3a9a115c4590456 0x1c241158c630f72))))) (q (q (q (q (w 0x12e4439422b88b2 0x3aaa20ec86d10c6 0x14743fe88070972 0x2f6225ec4590456) (w 0xf2462289710e36 0x390457f81171c76 0x1dca08bc46f0bc2 0x2d0c0b883d302a6)) (q (w 0x282c23781171046 0xfd40408b290926 0x33bc1588362822f 0x228441d88a51036) (w 0x285208bc02b022e 0x146472883f717ee 0x5c407085ad0b4e 0x2d0c1588a130256))) (q (q (w 0x23544128cef0102 0x45c46f884f1146 0x96c20e84bd1412 0x45e22c822b0e12) (w 0x45c63187b91201 0x45e22c87090456 0x19b41ec864313b5 0x1c2466588728257)) (q (w 0x5fc0ba83388457 0xe6437a8a8f0d86 0xb841da83b306f2 0x5d638481d90a46) (w 0x10041b1c151084d 0x1c24005822b02ea 0x5d62a48e168017 0x8ae3848ccb1d55)))) (q (q (q (w 0x2c1158a9d1411 0x45c2a484d50256 0x2e28a84590e12 0x383208bc13919bd) (w 0x2564407412b908a 0xed454683ae8457 0x3f420a8cc90466 0x19440528df50246)) (q (w 0xac25c889f1262 0xfde0188347108e 0x1dc43b5820f1021 0x227c4988651014a) (w 0x211c1a6813b04da 0xac1fb887d0972 0x55c20a426d8062 0x19444238df50246))) (q (q (w 0x234a0abc347014a 0x55a136c03104da 0xc2425c889f1262 0xc413680eb0056) (w 0x21f423884de82af 0xc413680eb02ae 0x55e018800b1006 0x9b6384817916bd)) (q (w 0xfde38481791aad 0x50c3e6426d84da 0x105642e826c8803 0x10765d28c5d1529) (w 0x2432213c7091995 0x10dc4a144598ce6 0x10744ce84090032 0x194426a8ba5152a)))))))) (q (q (q (q (q (q (q (w 0x105220ec3690e12 0x55e0ab800b084e 0x53220ac03111a5 0x133400a44378202) (w 0x2a7420a44718986 0xfdc1b18e0a8927 0x124c384817910ba 0x2fc20bcc00b02ae)) (q (w 0x2a740bc436380ee 0xff4290415782ae 0xfbc631417982a6 0x3ac46983ef96ce) (w 0x2e632580b887ef 0xc400583f702ad 0x200c05c84de87ef 0x55c00580310a2a))) (q (q (w 0x1c241f740b987ee 0x55c00580b907df 0x1c444228a668173 0x124a1fbc7470e96) (w 0x2e4005815707de 0x232c136800a8173 0x55e05c884f0062 0x1b6c440845918c1)) (q (w 0x7544128a91161a 0xc4465800b06d2 0x10840ab80b9100e 0x55c20e88a282af) (w 0x2c01888cb100e 0x232a0abc0b90a2a 0x2c0ab803107de 0x2e4471400b8172)))) (q (q (q (w 0x2f2005c00b153a 0x105205cc00b0062 0x55e05c803104f6 0x2c02136c3a10759) (w 0x3aaa13dc6c50c7e 0xff60ab87091412 0x2e41fe842702ad 0x2114533871887fb)) (q (w 0xa241438cee882b 0x1c2426a8154883b 0xc7413144278c7e 0x131431484fb1bfa) (w 0x33bc0aa8e6f0d1a 0x2ddc20e89790c72 0x7c456141558e12 0x247431244598032))) (q (q (w 0x116467781550d1a 0x1c245bb841d12f2 0x55c00585150c72 0x38420aac3fd0172) (w 0xd3457b4459846a 0x9ec1ed87d70f9a 0x1524286851309da 0x4ec3fa8426869b)) (q (w 0x311c749434d869a 0x9ec1ea87d703da 0x143428986c10d8a 0xd346ad85490c7e) (w 0x2c05c83fd02aa 0x5741dd415582ae 0x163c3658a6d15ea 0x2c8c17e83430dda))))) (q (q (q (q (w 0x2e442385e51452 0xc400581550242 0x55e50288028243 0xc444f88690242) (w 0xc448980b88063 0x318a018c00b02aa 0x1da2090ccd30d82 0x1794316866d0582)) (q (w 0x554005858f0e12 0xc469d80310172 0x321c1da427b82aa 0x10541bc8e770e82) (w 0x3fc0a9832b07ee 0x284c5a1817101fa 0x1fd45e880811026 0x9ec0f781eb105e))) (q (q (w 0x48418485e90c1a 0x2c0aa80310172 0x1ff454e88a884f7 0x55405c812104f6) (w 0x55401883ef0062 0x2e0aa800b1aea 0x2eb41df86671335 0xc60fd85e10be6)) (q (w 0x20a409a8add137d 0x7ec1fa88ed161a 0x236c43888e1110a 0x29ec00588d1114e) (w 0x2e46a786548173 0x172425b83a88173 0x14544368a6b10e6 0x281401888048243)))) (q (q (q (w 0x1c643a58e428063 0x40408887ad02a6 0x201c509859d0102 0x48401888d511c6) (w 0xc40ab88688063 0x1c1440640318172 0x5244c9850c8243 0x2bfc07e81710442)) (q (w 0x158c1aa80811426 0x145438288db10e2 0xc405c800b0242 0x48438288e08243) (w 0x242a018c0310016 0x44438c81219a66 0x32f415888a50202 0x20ec500881b10a2))) (q (q (w 0x2144158812082a7 0x434080881b0e32 0x486454883b114a 0xb6c38c8d3306b9) (w 0x484563883905aa 0x7ec452815300ea 0x1ff474088a90ffa 0xc405c88a110c6)) (q (w 0x2c01888a70e0a 0x116c272851a8063 0x4860b9810b1ca2 0x2e40188a070ff1) (w 0x2e613988da8063 0x1c2446c41538e12 0x556018870907f6 0x2c4388bdd10d5)))))) (q (q (q (q (q (w 0x9cc34e41578e12 0x1c240ab80b90e12 0x2e60aa80310016 0x217c5518a051355) (w 0xc405c888510ee 0xbf456a40318016 0x23b42ce83430173 0xc446888db101a)) (q (w 0x26ac05c41558016 0x200c4028e9d0b3a 0xc41848155130e 0x12dc090817082ab) (w 0x2042cf85c90966 0x234447288711052 0xc412d83f50016 0xd1405c412182aa))) (q (q (w 0x21a443588730b3a 0x20460280308173 0xc409081550172 0x48657a8cee8173) (w 0x2c46d834315a9 0x2814406415585fa 0x23b42ce815502af 0xc438288d110e2)) (q (w 0x1eb205cc00b0172 0x3f40858b030292 0xd14471859d02e6 0x20412d88251196) (w 0x2c4708987100e 0x1c1405c803110da 0x2e600580b911c2 0x17246af8a5f1725)))) (q (q (q (w 0x5240b8807b1696 0x22a42ce83450242 0x206c431883b114a 0x229c4c387fd04b6) (w 0x228c018889f0016 0x2e445387050172 0x3a9440640b98016 0x281400580b90062)) (q (w 0x48600588a710e2 0x261c67e837716ad 0x96c090854b1546 0x2e438480b90062) (w 0x8fc04480668063 0x13b427583bb111e 0x2cc1f385111aba 0x74c6f381c7112a))) (q (q (w 0xde464984bb0fda 0x4d445388591216 0x2e60058309020a 0x2d2c3c480bf0769) (w 0x12dc05c88290702 0x7ec472897f0966 0xc400588a711b6 0x55a05cc00b10e2)) (q (w 0x315c3f640bf83a6 0xe4c5ba80bf0243 0x2c45388710282 0x38341d740bf8b3a) (w 0x2d2c3c48e55162e 0xaec4bf84b3096e 0x55e1d188ec82ab 0x239405f81551051))))) (q (q (q (q (w 0x2c4768871114e 0x12ec06987ec817f 0x2e405f888481a7 0x2e600588d111da) (w 0x18d45438a8b0209 0x2e601880b90e0a 0xc205fcb0d1035 0x2212018c0b91d0a)) (q (w 0x2c4388ea502a6 0x2034739887082a7 0x2e4005803102a6 0x319205cc0b90e12) (w 0xd04130415382c2 0x9ce0fd8cb082ab 0xcf213dc1fb08ad 0x50c57842c180ca))) (q (q (w 0xdde08a8a12869b 0x14aa1d4c27b11ad 0x1bfa1f7c4e90a6a 0x23a432c865d0746) (w 0xfee3458b0a87ef 0x14021fec5a517d9 0x196448f4415937a 0x13343488dba884f)) (q (w 0x142a22bc27f08ba 0xcfa08bc513022e 0x1adc28d449382c2 0x1062247cc45091e) (w 0xcec34585271572 0x69225ec6250c4e 0x1bd407a836b0376 0x69626a87fa81eb)))) (q (q (q (w 0x34c20ddc3c51771 0x242c46344cd82c2 0x1bd4272c37909bf 0xac37284cd09cf) (w 0x13ee03e8a50899b 0x1f94400889d10f6 0x175c68689948a2f 0xac28b45198dca)) (q (w 0x175c0ed896f0a32 0x136c37284cd125e 0x3d469844cd8ba6 0x3d64ca85d70dca) (w 0x52420e8ddb0c21 0x22e45868d9110f2 0x69441f881d1156 0x174c2eb86e503aa))) (q (q (w 0x226a28bc0f5099a 0x1ffc3f188ab15ce 0xe2c0dc41a5834a 0x13ac286887b0afe) (w 0x22aa28cc6e50016 0x1bd428c87ff1d1e 0x3d42eb85170dca 0x333440e4519899a)) (q (w 0x15fa28ec7ff1156 0x13ac2868cc101de 0x75c28c83090a3a 0x174c3728517034a) (w 0x3be07a84cd0bae 0x14342bf836b0371 0x1b4207ac6e509d6 0x22dc37885d30d36))))))) (q (q (q (q (q (q (w 0x1b9407786f501ea 0x174c26a84cd0bae 0x5c460e842e81df 0x21e4015887a81eb) (w 0x2c01587bc834b 0x4c00c88430373 0x1014295436b803a 0x14d45ad8df0899b)) (q (w 0x16dc394451789d2 0x147672d86fe8a33 0x13362db853d0999 0x30ac6e786630775) (w 0x14f42608405099a 0x16dc62c451f8b6e 0x1cfc74345238a7a 0x7c00a80cf076e))) (q (q (w 0x22d2293c53d0036 0x33aa2b5c1cb0056 0x6c00f846b076e 0x15be26887df116a) (w 0x1bc22b9c5b501dd 0x288448a457f9682 0x14bc2bb85ba8b17 0x58c1db45778a62)) (q (w 0xb0c58e459f82ca 0x2eba2d3c33d0676 0x313c0b68173009a 0x183e66d850a8b5b) (w 0x184e36086db16c1 0x186231fc6c90a19 0x2f540b8804f00a2 0x196e16c8b928cab)))) (q (q (q (w 0x13c4182816301f5 0x1a6e25c88b88cbb 0x8ec1ad82d11b1d 0xd2c6a8435b84fe) (w 0x1a7434d88b08d3b 0x31dc0b489231aee 0x2c8234dc6cd0696 0x2814432469d8c9e)) (q (w 0x17042af87ff0d3a 0x157e34d85150842 0x1a8634d8a050ffd 0x21942af81fd1159) (w 0x26452a41fd8d42 0xd1c11a8265179e 0x2c456455f864a 0x329467046a18056))) (q (q (w 0x106422e8011094a 0x3dc076854f00c6 0x21dc27c885e8d9f 0x38ca371c8791436) (w 0x189a139c2730d6e 0x102c390c1ed03e2 0x2c0d247299086 0x19342ad474590f6)) (q (w 0xa141a5819a8ab7 0x1d2e3fa88590512 0x323afc66d1395 0x360f881ed0032) (w 0x7b40f783a70925 0x124e1b58289050a 0x35123b5c6370e51 0x7ac30247718686))))) (q (q (q (q (w 0x31fc297477383e2 0x14ec27481611556 0x1de66228c3e8eef 0x1caa3cac6431361) (w 0x398a395c1f103d6 0x124c3a547978212 0x138c28044938fea 0x7c40f587948e97)) (q (w 0x7c40f586788f2b 0x1e7608a82728f37 0x45436c8d631065 0x5a40f581ef01fa) (w 0x185c62086148db3 0xf3e3be83ce8f3f 0x26323bec04f02dd 0x44c38c47a18d6e))) (q (q (w 0xa8c55d47a58206 0x33ca156c2ad0c12 0x5743e447ad8b6a 0x46c4cb47b982b2) (w 0x40438847df94ea 0x178472f8c3a9023 0xd4431f8e2c9027 0x19346c0463f8aa6)) (q (w 0x231c53886d711c6 0x143c4cc814909ba 0x322c44680470322 0x18fc18d855306a2) (w 0x154c32086d68c7f 0x256423383510c7e 0xf1a1a8c8871172 0x193c69243c7869e)))) (q (q (q (w 0x203c1fa891a88cf 0x152c469854f1152 0x18fe45c8539118e 0x18a402c86cf0f85) (w 0xa2c1758af304ce 0x18f42a588d3069e 0x8d417e85390e46 0x119a02cc85d110e)) (q (w 0x296c09787c30116 0x1fbc02c828706ce 0xd3c2a788a918ae 0x338c4438459046a) (w 0x238c2a588d30a72 0x83c10583c70c7e 0x23b41a888871172 0x231c502887280b3))) (q (q (w 0x203c2a785391152 0xf1e20883fa85d7 0x9fc14e82a70941 0x28343208a96853b) (w 0x193474d42a7918e 0x21cc40782a70dae 0xd4402c8a1705d6 0xa9e45c88ed110e)) (q (w 0xa9c469870b1629 0x221c1a8805905d6 0x87202cc8b911da 0x872153c0470bfe) (w 0xd462858cc107b2 0xa9c3238de10a25 0xfee0238d86854f 0xd4415383d919bd)))))) (q (q (q (q (q (w 0x20aa153c3fb043a 0x13ac2838a010352 0x14320d4c80f09da 0x190427a81a91706) (w 0xa8c15288a90102 0x87410c82a70506 0x203c439830907f6 0x353c47682eb11da)) (q (w 0x365447641a991da 0x16645c80590352 0x13a42db85b50c1d 0xa8e0f188b88353) (w 0xa8c152ca131151 0xa9e07e821110e6 0x1d4c158866d0f21 0x21cc03b820d0e26))) (q (q (w 0x12c6738a1302e6 0x23a442e87c3028a 0xc5c02182f705f2 0x203c0f980fd110e) (w 0x4b41c0882a85d7 0xa9c443831905d6 0x22a40f988b9101e 0x20aa096c0fd0546)) (q (w 0x4b44ac81351cce 0x4b60f988b901fa 0x6a629d81a91555 0x34aa153c53b0a19) (w 0x167a175c8b9025a 0x4b44b2435190ba 0x37c6e544599172 0x1dc25984b70ace)))) (q (q (q (w 0x10ac41387c300de 0xfb42088417085a 0x11c1df88e90a66 0xefc60d842c81bf) (w 0x22e427482a31152 0x8a42b381d088cf 0x198430d88270562 0xbc4354867f094a)) (q (w 0x10ac25884b3096e 0xefc474853307da 0x204037887311c6 0x1dbc3f7860108ce) (w 0x234c1ef80df077e 0xbac40784590a6a 0x22e427482a31152 0xc6c189888681bf))) (q (q (w 0x1abc37686cb05ea 0xed42e482d30962 0x2c4a0e8c1f306f2 0x12a424f86a91b76) (w 0x1bdc37386e519b6 0x234c274885d03a2 0x22e430085fb0a6a 0x1fbc06f84590b26)) (q (w 0x203c15188a90ede 0xefc29a88d305d6 0x5c206fc4591172 0x2d720e8c06f00a6) (w 0x37e45c812d01be 0x22e406f85ff16b9 0x5244e940df825a 0xa8c45480df025b))))) (q (q (q (q (w 0x2dc2151c2eb101e 0x21cc10982eb82c6 0x22a206fc0df0546 0x10c28742a393a6) (w 0x13a429a82eb008e 0x119e506880e88b3 0x14ec29b82a3101d 0xa8e439814907f6)) (q (w 0xa8c60384670439 0x21cc28a845911a6 0x11665f988e28547 0x283411582a7101d) (w 0x13a428a821d0612 0xa9e45c80df10e6 0xa9c023804316b9 0x30b422c40439172))) (q (q (w 0x250415242a790ba 0xa9c2db85b5104e 0x13a40f980fd0456 0xefc29a887311ba) (w 0x33ac023821d0612 0x37c151804311a6 0x234c29a850d1172 0x10e45c84e90086)) (q (w 0x105c3e183051c3d 0x87c299827f0506 0x116411a8c950b76 0xf9c22e846106a2) (w 0x7cc4b285370a6a 0x11c1df88dd09d2 0xa0c11a8e1e843b 0x3084078821f04fe)))) (q (q (q (w 0x217429784170f86 0x874284804709d2 0xefc46e81f308b2 0x8ae45c80df0086) (w 0x872151c45911b9 0x524603880f14b2 0x37c45c80470456 0x22e4656821d8086)) (q (w 0xa9e53083168457 0x17246bc874d0be9 0x2ecc21484250b96 0x108c2cc85c886a3) (w 0x368c38986190f1a 0xd440b9817101c2 0x2ecc32a83c30792 0xa8c2f08813175a))) (q (q (w 0xa8e46e88e911c6 0x2f6a1a8ca6102e5 0xc0415382f90e26 0x13a40a48c95110e) (w 0xf0c0f982430546 0x172c2b4806f0792 0x14dc45484290b92 0x87446e853b101e)) (q (w 0x14d446980df0086 0x5b2180c8b90456 0x203c1a8830114c2 0x13a410e822b0a76) (w 0xbac64a43019172 0xc042f94351841e 0xd4444382a70d72 0x90c27481f30546))))))))) (q (q (q (q (q (q (q (q (w 0x14dc454853b101e 0x2374115853511a6 0x22e406f8043043a 0xa6414983b48087) (w 0x8762768c2881bf 0x10c115c00b118d 0xf4a021c0591172 0x964054405988de)) (q (w 0x5c06480d7067e 0x37940ed829f154e 0x1b9c0de83970a2e 0x1bc437c8dd50bba) (w 0x11745ad8c3d0a1a 0x33ac150848508fe 0xde43d040a989d2 0x38ba12cce2f0a06))) (q (q (w 0x6c669d83790362 0xa4e28183bf035d 0x333a150c5b51a61 0x102c74342a3898a) (w 0xc0632089b8854f 0x22421a8c4ed17f9 0x1ccc036808108f2 0x2d0c0b981b70a0a)) (q (w 0x26e20dbc10f02da 0xeca1e1c5430c9a 0x101400a43d39b86 0x2a0c36a44238e7e) (w 0x119e0ec878a88b3 0x56e0af815b0fa1 0x692237c2d10515 0x11e643b84f70786)))) (q (q (q (w 0x21dc23fc7051249 0xc223cc47910f2 0x11e42108c991b2a 0x280a018c515034a) (w 0x13d605c84a18e0a 0x11e42108515034a 0x11e2018c0310692 0x28446ca885f1426)) (q (w 0x3c0a2450782d2 0x1fcc20d850d0a13 0x13a429c852f19d2 0x143e4ef850c8837) (w 0x14e4062812d0835 0x10840b4850710f2 0x217c018887b08f2 0x33040ad412d9b2a))) (q (q (w 0x4b43fc84e90a8e 0xf9a20dc03110f6 0x10842dd84610602 0xc443d85470b82) (w 0x33a42858cc108f2 0x151c274841b01b6 0xc443d812d0ff2 0x4b45298878825b)) (q (w 0x1694443412d902e 0x17ba096c12d0603 0x1a9412b86670bbe 0x1a3442842578c6a) (w 0xdd412b441b9066 0x108443f8a1b0e0a 0x217c040853910f2 0x3142a387f91b2a))))) (q (q (q (q (w 0x21ec09687050836 0x106c65284790062 0x195a096c12d0e0a 0x36fc0b942579b2a) (w 0x12dc1fc8b4d08b6 0xdd63718a150966 0x21e43fc8a1b0102 0x108444185390a8e)) (q (w 0x2204443803110f6 0x11e46ca885f025a 0x286c1ba441b84ae 0x204210888309ee) (w 0x2e0c60b437590be 0x221c040837510f2 0x220423c8d9510be 0xc443d8257025a))) (q (q (w 0xc620d8c771356 0x15cc5658c830b51 0x131426785a8825b 0xe5c3488e9884af) (w 0x346c3ee43759bca 0x1b9c1bc837503ae 0x16a43398c610df2 0x95c1d185d30b6e)) (q (w 0x69429f8573025a 0x1834383888709ee 0x1f42096c03110fa 0x2a45ad816502c6) (w 0x2e42a58aa310f6 0x1084121812d10f2 0x21f4383827908f2 0x1a72054c5e90062)))) (q (q (q (w 0x217c018887d0a7e 0x193c5ab412d8152 0x2a442f812d034a 0x692054c03110fa) (w 0x21fc018887d0dc2 0x1904368412d8152 0x2a443f812d0a7e 0x2a6018887d0e0e)) (q (w 0x312096c1d70bb9 0x2204082887b0a7e 0xc443e82790152 0x1ab4155846e8063) (w 0x10b2054c3670d5e 0xc1c07d40c587f2 0x95e2bc86ca834b 0x3c607680f10a5a))) (q (q (w 0x14ba183c66f0059 0x1f440a2841702b6 0xdd65be895a82b7 0x1c4a1cbc8e70a19) (w 0x21e220dc07700de 0x15042a6887b0006 0x11be2a28c7288c3 0x14aa23cc5a50b89)) (q (w 0x217a283c53909d2 0x5b43fc45f596da 0xefc65485ee8bf7 0x17246af84910a16) (w 0x1d1443f853b09d2 0x1bdc34986f48c03 0x1b145e486c10c53 0x18fe29e85728c7b)))))) (q (q (q (q (q (w 0x22143a2887d032e 0x270c44346478062 0x19be4b9833e8cc3 0xc444281e30e89) (w 0x1c9c35f8a5c8d27 0x1a7616986430cda 0x39bc373866d14b9 0x1a7641982d30d3a)) (q (w 0x369c248c49107f9 0x2f4c6af85c916fa 0x2d3433084211106 0x1a743bf887d110e) (w 0x221c2d2869310f2 0x198634e877f10fa 0x31ea349c3ed0c29 0x11746a4409b8136))) (q (q (w 0x17d62fa87f88d3b 0x1d1443e819719a9 0x37e2367c031110a 0x205c52988790c02) (w 0x17842f38031110a 0x18062b3887f1102 0x2ee05d819d039d 0x18641148bb1000e)) (q (w 0x67416e83b4833b 0x1cdc3a486010356 0x2af43b2878d1c2a 0x2ecc5e98d5f0d06) (w 0x17042dd8567123e 0x178420283ed1106 0x198443f840b1102 0x1d1429285930fba)))) (q (q (q (w 0x108a0cec031110a 0x6740cb86471976 0xc444287451066 0x369c6f9419d910e) (w 0x357c2e4898f157a 0x221c2d283a317a6 0x247c5d98619057a 0x17841f684211106)) (q (w 0x198443f840b1102 0x22143a2819d0d9e 0x9144e1419d8062 0x178430c86670be2) (w 0xfb4330887f110e 0x217c3a2840b1102 0x5c20e7c031110a 0x5243fc89c30492))) (q (q (w 0x1d142778d3108de 0x1222114c031110a 0x1f441148423015e 0x1aa421d84351b9e) (w 0x20cc42f89c5039e 0x18640ce84d9081a 0x247c33f88870bc2 0x22041f6866110fe)) (q (w 0xc444287450816 0x1aa41048262839f 0x73c32882f10146 0x247c30c867f0442) (w 0x102c44085e107da 0x21fc01888850e8a 0x28e0ce84d90cc2 0x270c6af8da713c5))))) (q (q (q (q (w 0x20cc44184230ace 0x28c2c98bd30842 0xfb430a86810d06 0x2204330887f0bc2) (w 0xc444287450816 0x1704051869d110e 0x108c65d88868147 0x20cc05181970c8e)) (q (w 0x28e01888850e8a 0x16a20cec1971975 0x65c323819d0a32 0x22143a2887d0a7a) (w 0x16940cec8870062 0x21e42d28a52839f 0x22140ce87451a06 0x339428142298062))) (q (q (w 0x36fc22483bf057b 0x385216ec04b0126 0xe1e1c3826b170a 0xe1c1da82d91b4d) (w 0x1d8c5c987670f7e 0x12442e48bd30ec2 0x220c5a685c905b3 0x8a40e7846d0842)) (q (w 0x21fc3a28d0310f2 0x67401888850cc2 0x2cec37b4229910e 0x16f423c43878dca) (w 0x21fc23cc5870877 0xb62248c661033a 0x220c4f181cf14a6 0x6742b3887f0842)))) (q (q (q (w 0x1c0216cc4910cc2 0xefc2d283a3145e 0xb6443c85370a16 0x16a427783870cce) (w 0x198443f87450452 0x6740188885110e 0x73e0e788868453 0x140c08180bb1b7d)) (q (w 0x27422483bf19ca 0x1ce43d985f50ca2 0x20f45c987610f1a 0x17246af8a53169a) (w 0x21e43e88bd30b8e 0x14dc0a4816302ca 0x11bc29585330ff2 0x1d144418887039e))) (q (q (w 0x2214330887f0842 0x122c0ce80a30062 0x112205dc2290986 0x7063e8809d0382) (w 0x1ab433a86ef0169 0x19740cf8e6f0d52 0x11240348b830022 0x77c0e0801107d6)) (q (w 0x1ecc2fa865105ba 0x2e4c3b0878d0196 0x294c5a6883d102e 0x20cc441853710f2) (w 0x1704051887f0842 0x130c245846508ba 0x357c2e481690952 0x1d1444386610b8e))))))) (q (q (q (q (q (q (w 0xc444285930452 0x2d343c640b5833a 0x37dc32888790bea 0x2ab446187d10cc6) (w 0x220c0b48d5f016a 0x164c261848b0146 0x8a43a280bb110e 0x2d60ce8031110a)) (q (w 0x2d43fc854503c1 0x8a401888850e8a 0x2ee6548bb8816b 0x1f4404e8449077e) (w 0x1d8422d87b305ba 0x1e342fa85e11106 0x220c44383b1169a 0x1374261848b0146))) (q (q (w 0x1d14274887909e2 0x22040188885033a 0x2d411486c50bb6 0x32e3fc866110fe) (w 0x122c44185f50f19 0x194443f84dd0762 0x1d1427488790196 0x1b142ed88810cc2)) (q (w 0xc444280b50452 0x13a443c8887169a 0x22140ce8745016a 0x2d2405d40cb8062) (w 0x151404d8447077e 0x22042f083b10196 0x13c427485db10f2 0x130c05a84dd0d8a)))) (q (q (q (w 0x28c0ce82290916 0x1d14419866110fe 0x329a051c031110a 0x2d665881bb0762) (w 0x293a05dcbd30ac1 0x18b41e340cb8782 0x1b7c1d08758833b 0x10ac24b87030dfa)) (q (w 0x19ac2d084b30f76 0x28c43b8883166e 0x32c42f7829708f2 0x70605188771692) (w 0x170c0e7c55d0e01 0x47c00384030856 0x1d8c39787830f7e 0x10aa003c7610f1a))) (q (q (w 0x168425986fd092e 0x94201842c823f 0x1e3400387830002 0x283c7198589023e) (w 0x1ac435b85e10196 0x220c50d8b490382 0x21dc43f87450a2a 0x1e01888850146)) (q (w 0x17cc14b8b4b166d 0x22042f08bb90ef2 0xefc1f3815b08da 0x33046838129128e) (w 0x13a429d850d0a16 0x28c43b800710f2 0x22140b4874510fe 0x32ec2d440cb8062))))) (q (q (q (q (w 0x21f40cb84610ae6 0xc444287450196 0x1540b840cb910e 0x10c4028840282b7) (w 0x12cc2e241c18856 0x18cc11b41df8b42 0x105c29741e18bca 0x8de3898bba8453)) (q (w 0xa445e9898f06e9 0x16941d183b3075e 0x16946af888305b3 0xcea16ec9e30966) (w 0x230a1bac30502c6 0xf1e43b853709d2 0xe1a232cab10195 0x119406585a90cda))) (q (q (w 0x13a4674853b09d2 0xe1e443853b02c2 0x395a232c69d07cd 0x3b41dc446f827e) (w 0x36e2838cf701b6 0x21da23cc2950bed 0x124643e80a305ba 0x242c1bc86130ded)) (q (w 0x124467584830746 0x3f41c385fa8923 0x12464b284910292 0x259423782dd078d) (w 0xf1e00b850885bb 0x3f40b6814914f1 0x11be1c387f912ca 0x28c43b8077046d)))) (q (q (q (w 0x13423785930296 0xb7440b816d02e6 0x3f41c387f91106 0x16dc2d4423792ca) (w 0x52456d42dd8b6a 0xe1c07e87f902da 0x8dc43e82dd12ca 0x275429842378922)) (q (w 0x21f216ec16d0292 0x11be11b853513c6 0x11bc25b84b305b1 0x21f429b88771106) (w 0x2d7211bc2370a6a 0x36c60b42d987c6 0x36e27485391982 0x2de21f1c4b31895))) (q (q (w 0x3682237c3db0b3e 0x12462f08ba90caa 0x106020848507c9 0x2042242c9e51c65) (w 0x123424744978222 0x5740ac87bc891f 0xd9c14f849a8953 0x2ec224dc25f053f)) (q (w 0x130e290851b0d6e 0x141e0a5814f181d 0xebc1da817105b6 0x52c0a787128a13) (w 0x103e20785e28a37 0xbf419383350e39 0x1e4c168833e8a4b 0x2c2420c452b8476)))))) (q (q (q (q (q (w 0x189c252855d803e 0x13cc27880170bca 0xd9c19883268acf 0x176c00f433185fa) (w 0x181424183e506cf 0x3e447b831d0c0e 0x13b436080110bca 0x4627980f709e2)) (q (w 0x4419885670c49 0x1572008c5e501e6 0x189419f84a502c6 0xdc437480170c4e) (w 0x179417e80110d96 0x1814241836681ef 0x23dc190895d0c0e 0x3dc292812f01da))) (q (q (w 0xdcc1b686e906e2 0xbf42f280110d96 0x8ec338828a8023 0x3de008801d0bca) (w 0xcec14583211495 0x7417e80ed0a56 0x3b62f280f70022 0x85430282ab0655)) (q (w 0x3e43b4828a81f3 0x7400880f701da 0x2bc2008c2fd0bca 0x3b610b8dc712ba) (w 0x14ac2c788f90c51 0x8fc313862500c6 0x3de2f2867105fa 0x3dc3de802b0f91)))) (q (q (q (w 0x163c19542ab8022 0x371c0b3895d0a56 0xbf42f282ab042e 0x7ac3af42ab8686) (w 0x19b41db8602863b 0xc7415580ed01ee 0x3b600882fd0bca 0x3de45c800311d9)) (q (w 0x1144ae840f076d 0x179410a80f90c0e 0x32022c01105fa 0x277400d40f98f2a) (w 0xdc436584eb19b6 0x188420c8063067e 0x2f8c338828b05fa 0x1a2c07680f90bca))) (q (q (w 0x181c33e83b680c7 0xaac39889368557 0x17940318627047e 0x18e07680f90022) (w 0x8fc1dc82170555 0x442f286250c46 0x18a07cc0ed01f2 0x179407680f91a9a)) (q (w 0x118c74385ba80c7 0x1ca429b8b9508d2 0x103c6e3840b07b2 0x18c28a80110bca) (w 0x1f34110870e81db 0xee43da899915d6 0x84410b87310f5e 0x18c00882ab03e6))))) (q (q (q (q (w 0x1eba07cc0ed0bca 0x34b43fa8a1502aa 0x189434a83ed077e 0x1dcc390883b0c0e) (w 0x3e400981eb03da 0x3b42f280630022 0x3e620b85e281db 0xedc1f0868b0029)) (q (w 0x11414589b3126e 0x189c31187210476 0x3e4076801105fa 0x1cb20aac5e500c6) (w 0x181c1f080151366 0xbf402283b9042e 0x179407c80ed0022 0x4603181550822))) (q (q (w 0x4c0f5879b19f5 0x3b40aa840b0022 0x462f2806301f2 0x42022c4ef13e1) (w 0xe4419540118c5a 0x5745764063842a 0x1ffc015880081db 0xaae015886682ab)) (q (w 0x1184442431d90ca 0xcc601588c48643 0xf144f34367916e 0xdce181849886e3) (w 0x1c4a1f0c12f0801 0x1812200cb431d02 0x7c40f5866d0c86 0x1e942718e3283e3)))) (q (q (q (w 0x1dc39d87410e1a 0x5843dc440f80de 0xf8609d83e08833 0x17f2230c1d31489) (w 0x14f428c44998e0e 0x13be27787ac894b 0xc82153c53d054d 0x131c2b7432184f2)) (q (w 0x2a614f80a889e7 0x149a28cc65917ad 0x40441c452588d6 0x14ae48186f88a4f) (w 0x31aa13bc2770cb5 0x9fc02e455d99d2 0x9de13b8da680bb 0x962284c0810a11))) (q (q (w 0xb140644259822a 0xc1a064c0dd01aa 0xc140d040d587ae 0xa6e1df829a8343) (w 0x6742be83d70a49 0x28f2153c60d054e 0x22ba162c3b90776 0xf5e45e83078056)) (q (w 0x14962f286311275 0x33e22b3c7090df1 0x2c458456f8c82 0x2b3427945a98056) (w 0x5ca2e2c1d70bba 0x2cc4e182d3167a 0x75c47180cf09e6 0x201c274850d01fa)))))))) (q (q (q (q (q (q (w 0x16a445f88b11a0e 0x135c16e88a28167 0x2cc2da85d50962 0x341c1df80fd100e) (w 0x22c42748ceb0a1a 0x2ce0eb85a9117e 0xb761bc890b11c5 0x13ce38484d792f6)) (q (w 0x13cc06785b71631 0x2c62279c02b117e 0xac45f84f30b6a 0x131c2db85d489e7) (w 0x1c1c47080b30bab 0x22c40eb85350b8a 0x152c3d140b389e6 0x2cc45f800b11c2))) (q (q (w 0x2ce0eb84f31162 0x33c37282dd0de9 0x2384383854b168e 0x22fc01588b10b52) (w 0x3bc26280ce85bb 0x1c1c68b82dd0b9a 0x22c42d488e10a96 0x238a077c8bf0056)) (q (w 0x6f416f86db1522 0x152c38380ef0bba 0xac45885a911c2 0x193c6b840ef917e) (w 0x3bc24c847f0172 0x16a445888e10e0e 0xa8a077c8bf0056 0x16dc59342a38b6e)))) (q (q (q (w 0x15cc26b80cf05bb 0x33a16fc70901de 0x22020d6c4cf035a 0x228c0d68ab309f6) (w 0x150440387090bb2 0x3bc29e85351162 0x6b605987eb05be 0x348c44081150361)) (q (w 0x150440385351162 0x249a0d8c0ef05be 0x86c06782e71a16 0x2f1c4bd86c3038a) (w 0x25bc559841d16ee 0x4544408cef0726 0x173c0d8898b01fa 0x22c42a088070e12))) (q (q (w 0x228c05987eb0a6a 0x213c07782df0a7a 0x16d426b80ce8167 0x1c2405981ad0b6e) (w 0x2a8414540b381de 0x2192077c6c70606 0xafc30d41ad8016 0x16421641b18572)) (q (w 0x106c0624059885e 0x138c3bc878d1666 0x13ac65a40c589c2 0xecc14883ae8573) (w 0xb7e2a28c22857f 0x10f611a843d0979 0xfd42ce8c8f1c35 0x138427181188933))))) (q (q (q (q (w 0x34e208cc5050a02 0x2cca25ec15f0a8a 0xf142828e3308f6 0x2cdc2f744d78376) (w 0x43c52b881e89e7 0x22ec1218a1301fa 0x17a43ce887b141a 0x17360eb87a28a03)) (q (w 0x1d8c20d8e7f085d 0x173e34487bf0f82 0xf4a2f1c9a90d55 0x2db46e143d396da) (w 0xbbe1778b128beb 0x17ee20680a11589 0xcfa2fec59b04f9 0x2d544ad46019212))) (q (q (w 0x12c450f85ee8c0f 0x286c4e1842b05a6 0x177c1f6840b10ee 0x8dc43c86251306) (w 0x188e2f48639046a 0xde40cb86b11319 0x242c1fe86ff1436 0x19fc2f483a30146)) (q (w 0x188e11b88790c46 0x58c1828a27067d 0x8343e8828b09e2 0x1da43af88330426) (w 0x188c43f85e503c2 0xc2c43d82350c72 0xefc17d41e1910e 0x21dc1f68081085a)))) (q (q (q (w 0x217c30685251552 0x2ab2106c87f0c5a 0x6d43988d3b0aca 0xc405182fb0ebe) (w 0x179431680f90c1a 0x8dc106862110fe 0x221c185887b02d2 0x7cc3af41b583c2)) (q (w 0x18b4312822104a2 0x6d449f88770102 0xc2c43d887f0bca 0x100a0dac1e110be) (w 0x2d243c6878302b6 0x28720adc5bd091a 0x331a106c6dd0ad2 0x8343c48b911caa))) (q (q (w 0xdc45f58b36841b 0x16f40ad8e3b041a 0x1b8c0408a15091a 0x17a405188771436) (w 0x21e40f0885f036a 0x220c185887b046e 0x36120adc8870c1a 0x32a0dac4110b6e)) (q (w 0x22143a281b51b16 0x90c0ad87f90062 0x24b430340cb90fa 0xefc6b98c35051a) (w 0x30545a682fb0ebe 0x90c3068883162e 0x17a4051887710f2 0x221c43c815b000e)))))) (q (q (q (w 0xe1c3a240cb8196 0x1fe401888850196 0xd6c07740cb82b6 0x221c4198639000e) (w 0x5846a1838710f2 0x25d401888850e8a 0x32c42f815b0ff2 0x2646c18190800f)) (q (w 0x31e42d384170fa2 0x8d4192897502c2 0x21f419080cb10be 0x1d140ad87f9000e) (w 0x3132003c031110a 0x38cc03b840f0d6e 0xb543a940cb82e6 0x199c50d8bb882b7))) (q (q (w 0x65c69d86f910fe 0x242c1bc85c10146 0x65e0038881110e 0x5cc0b8814f1b7d) (w 0x2d4422d878d0836 0x242c14880ba836b 0x2d1444383a31386 0x22040518877182a)) (w 0xc040cb887d000e 0x3c19710fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,1842018980395655174),(3,12080291892),(4,136901949825159),(5,14295179351),(6,1044962121505898659),(8,15504023733),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(21,712789),(22,129757876101316),(24,16711581748),(26,65288930955623952536486021),(32,116561655931021),(33,11073994836),(34,124259512541362),(36,59243416400319521383055493),(44,97926681115942210632744964),(46,323987033116837066767744060425900089639057),(47,22541666254865),(48,7969822193993922060423),(49,1031423832416952468),(50,1035941177416278183),(51,69823804943402543954854023),(60,2150175606465101557445500566814724),(63,40134926172177),(65,57430765635211376213024841),(66,2028451434957481429006789376000004),(67,810731502656217112),(77,7785431311701242953865),(84,9445777915214869012642),(85,950360688592978068),(89,126458937974886),(90,255046177085700815164164128841),(91,515044718053547161499015979150),(92,1026937826451980375),(94,127005673390167),(95,900805695904481333),(96,4422080338314117699579800034803847),(98,17614360275001251874132284809991626756),(99,1117015860944035927),(100,62871743399174749788635270),(101,250089580302844534525828210708),(102,722987208043732520057752944644),(103,1035947774888738918),(105,41209942242894065477437570340572766281),(106,127008962617545),(108,101166210342935),(109,1121518367436087458),(111,892973),(114,140754200232089),(115,138004280418500),(117,17248010336),(118,1040432680938971271),(119,1031422732636856482),(120,68312389455026564260602003),(122,67103316034363521415454728),(123,136353669955671),(124,1044962122311327879),(130,127005673848919),(131,262470492037476325645896499244),(139,574473397201542199400822276249),(140,32039928803546089866297350),(143,4686022487208381456452),(144,9150233644883486949449),(145,534854479060310244147296534660),(149,32038784929746193150550022),(150,9445746394416664518801),(166,47830433693715),(169,1040449725517078681),(170,117661972496408),(171,16643981375),(173,14610298719827592052777),(179,117657945956485),(181,123708548292761),(186,123709353992393),(187,815235655193903188),(188,463922444504342535),(204,702645113209921557),(205,102266930839715),(206,127008962699471),(208,986374640124461203),(209,69826371108911),(210,7748474768760792842387),(212,1031448024156119193),(214,756671263690883112),(215,1153047411841998868),(216,56629546967087),(218,32039855016569795229851673),(219,30226540074114248352178201),(220,657599221734514775),(221,486445391383535689),(224,98531217821736868141146180),(226,8043627195132965789829),(228,88255274419400942389723140),(229,981902380337037398),(230,88255274414892394825711620),(231,13503588686185123004494),(232,40134791864327),(239,572010485164662857),(241,125908511531209),(242,1031441426146336915),(243,1040449724912705683),(244,99517144924293),(248,15369576611),(252,69272722440216),(254,1121512861286957129),(257,65894242622850079749456006),(258,10773132750418941878276),(259,8264843990133075779605),(260,130303201681506),(268,810742502202318980),(269,1026915284316102788),(270,972894630655205523),(271,1026919682631049348),(276,8523368657784918950023),(277,117662039392377),(283,968391029953650740),(286,69823804758733514997424190),(288,1035923583082487942),(293,9445187876035798409257),(299,1017936126030790834),(300,9445187876035462864921),(301,140751784026269),(302,900803498021822473),(310,69823015288879),(311,1842001386330562566),(312,549493036112388155),(313,3726625148993387438100),(314,9261094286850977448086),(315,262470492148165809933201653809),(316,16711950489),(317,58830650515497),(318,53332622827593),(325,102266259734690),(329,9445764336788705812500),(333,8560226109437931724809),(334,1153049063392125093),(335,105016045478050),(336,1013430327178879126),(337,1121520016770654415),(338,900789197458317332),(339,1040457423105220809),(340,851282595832676493),(341,117659019157544),(342,69219341984059482428383380),(343,6936768500367971557521),(348,1031448024424554697),(349,3020234781),(350,13429684595957263007764),(351,507949),(352,69520835587228885514125462),(354,65289927088808932613865604),(357,1031442526463664276),(358,1121522215525351612),(363,981897982155915292),(364,1031442526463230085),(366,1153045214162247887),(367,8523395679382079217814),(373,118207634505854),(375,102266460979345),(383,91263022112793),(387,125358553464919),(390,9445746397714729664665),(398,117661972627496),(407,454892702174330888),(408,136353804124245),(422,8449568153646822473861),(424,118761551470739),(428,69825297096763),(429,1044962119492427926),(430,1819524075560075308),(432,702645113276768280),(433,454903699236659205),(434,200662080077828),(435,136353804877944),(436,123709353623705),(437,14362632313),(440,486444291267928137),(441,105015374389413),(442,118209849376915),(443,382846104058011673),(450,262461424171356897654241132550),(452,14026547294),(459,7969952822016776413209),(466,8707885637017464512565),(468,125351506649129),(469,270245116378251269),(472,463926292661289037),(475,887298196832829572),(476,896305396087570564),(477,950348591616016516),(478,124804368744580),(481,16711868617),(483,810733705035423879),(487,15052921508301967499268),(489,3911092575985983627289),(491,125358688600164),(496,959366236432547864),(497,6510207049),(498,954875284611965060),(499,1026932878649892996),(500,1026937276696404100),(501,1026937276964839556),(503,1013431976379195590),(507,107),(509,118761551339653),(510,8523726945),(512,14647106630234899947538),(515,1116971880478654505),(519,10810246937490304999433),(521,8302007728900203028615),(522,414377898989232148),(524,84122774044758),(525,1787969185918369801),(526,17181401269),(527,1035945575865442438),(529,8043748802220925706402),(531,58830785126470),(539,47832312782867),(541,4685927911617079189581),(542,574474002033404895990906224809),(543,250089278182088114108220383238),(553,103915527094429),(555,8560325190828959309989),(556,1153058408301273140),(557,1837526928123871308),(559,923326993851793540),(560,846763051877277829),(561,932334193106534532),(562,8412724226537056411780),(563,1153045214161739921),(564,986377388634980484),(565,119860593524899),(567,8523364153085176357026),(568,119860794826885),(572,486444289657118765),(574,1153049063325450413),(575,16711852233),(578,3984951630217771253780),(583,56630687965263),(584,2150190464162686841557547500060676),(585,1335320),(587,1769943792292634630),(588,6788973832909150150729),(589,472950223541155074972583215240),(592,16711983272),(594,1153045214095073481),(596,954847243776589908),(598,136349911810101),(604,69825901289545),(606,7933005276386017091719),(609,10847149437785721061416),(614,1013428127752904905),(619,2150190464163683096357859592552452),(623,14362001468),(626,14362845270),(627,140754267324502),(631,1013430327178879111),(633,30528992912474686251106348),(634,1121513418626760791),(636,360328106927792153),(637,382846104057880593),(640,64681257979041852273532953),(643,3910993494593883004932),(644,3911038539387323490308),(647,534854480019622002423021887620),(651,68010010412640273331060882),(652,4095636594410358423596),(653,218254736023556),(654,572017632728301606),(655,8560302678328783478946),(657,9445746393866841956512),(659,29139474259987),(661,77379960349980484840226997),(685,1153058407294894233),(686,4665489063924366819391797042790548),(687,8560329674634894262425),(688,314467903286734918135088365612),(691,15839535292),(693,981902380739707084),(695,136904567431383),(696,65289853454959972908580996),(697,1153045214363582679),(698,9445854485755523735705),(699,8265114240752717185174),(701,122608030015634),(702,1040455223679312073),(703,9445795934013035692182),(709,8302003220902125445140),(711,103915996954786),(714,53332421566493),(719,968382232652865668),(724,126451958202455),(726,32040260876468462656102420),(732,1819524075560058921),(734,55531042119757),(738,77379554463065164028715092),(742,123709554925713),(743,20937592543548922371114843536835682322),(744,136347495686231),(746,8302007728900203085969),(749,127008761307337),(753,1153052362329948220),(755,15436906723),(757,876638),(758,8523317307),(762,3911092584232320835609),(765,4381532849361518494536726897410193),(766,53332153065545),(768,8781695141205641576598),(773,125907571867812),(775,8449590689239293116622),(776,9445858967912862564514),(777,9261238420729274294334),(788,16779174076),(797,1153058409308496073),(798,8560329699926816137404),(799,1153045214363574473),(804,140754200338601),(810,463926293533237255),(811,136904567062696),(814,118207835963539),(815,1153040266158440636),(817,8560262142083443769477),(818,262472608100405039658971791377),(820,8523259949),(821,200118431744044),(823,97867676172336),(828,1044961022799618212),(835,1648378493358686254),(836,1648386740299874350),(840,131407076245678),(841,109408789782626),(845,136903425990740),(846,15034212557),(848,123153423269975),(849,4161134609),(851,77380034150447230279761988),(876,89615902122005),(880,136904567431381),(885,860291444757594268),(893,959382182841196677),(902,213856219611140),(904,216055242866692),(905,218254266122244),(906,454914145604149268),(907,1751958533056086060),(908,222652312633348),(909,224851335888900),(911,1567305453124837404),(914,25389360799404313821626372),(917,15369535651),(920,108312969494662),(922,954875284611965093),(926,3252517),(929,3350821),(930,117659824758836),(932,3252519),(933,50583239294995),(935,1769972931565568044),(936,140754200354985),(937,1783483730447679532),(938,30829121195326570865147908),(939,1819512527466643500),(940,1842030525603495980),(942,121332028120386467543837097988),(943,15504023716),(944,1751958535203831884),(945,1769972933713313868),(948,1044962122311000230),(949,127007083225174),(950,32038784983802034472189980),(951,436889300592959505),(952,959366238378950809),(954,454889953395154949),(955,8486470664937689784454),(956,463924642991120452),(957,3318085),(958,175654130839355399),(959,125909182521520),(962,3318087),(964,1824016129241759820),(966,1783483732595425356),(967,1013429776953188487),(968,1062945181115105437),(970,125908377215139),(971,1787975784867209222),(973,127558718431395),(974,3726625148993387438105),(975,98531513046213137300832328),(976,1153024865478533188),(977,123709554950289),(978,1824004580007124998),(979,3318109),(981,80273342496875),(984,1026900988382969956),(986,900800198816596040),(990,954843394345042004),(993,80273342496894),(996,963850593599782998),(997,1035908187637710950),(998,684627416702812184),(999,1008886589873487968),(1003,8301994210401719582854),(1004,657604719426961424),(1005,125909249466537),(1007,46733808017437),(1021,1153041915627348168),(1029,981897982155882520),(1033,6913040431),(1036,54429382639636),(1048,70125999540872143038890160),(1050,486444288650321940),(1051,486444289657053225),(1054,15053020599040051159118),(1056,463926291520200745),(1058,1823973793681547270),(1060,8560221590442927595656),(1062,15839486140),(1064,140749166624925),(1065,17181802557),(1066,454900949786730532),(1067,454900949786730537),(1069,454892702778163205),(1072,463893304023654407),(1082,262461424171356899302904479748),(1092,262461424171356899304313880582),(1093,8449581680390435315848),(1095,1117012568181407864),(1097,887298197302730884),(1098,1116976830361927800),(1099,1116972980930379896),(1100,1044962122311188649),(1121,972895731106521223),(1127,1008926177124515936),(1139,81918515552281),(1141,454914145604149284),(1145,16779149373),(1146,46732801155094),(1147,104465954152598),(1148,1130531065322373282),(1149,69825297276990),(1151,382838957635182617),(1154,1013429776953188485),(1155,1076464776492998806),(1156,1071984270166614182),(1157,1040444),(1159,138003206545556),(1160,1153051261476184212),(1162,1013428127551529110),(1163,7969952822025367224453),(1164,968391031363379333),(1166,17181728956),(1168,977365239832674376),(1170,140754200207561),(1172,972894631594729625),(1173,1153058408301666473),(1177,977365238222078024),(1178,53332018634781),(1179,127558718603460),(1180,8707894651363880632489),(1182,8523368657784919367830),(1184,972894631594926281),(1186,1153058408100339896),(1188,972894631259349140),(1189,1153045213155164313),(1192,1153058408234393753),(1193,9150274193224595308596),(1194,1121523865665339576),(1195,17181745340),(1197,32039854985043497118449708),(1199,101167217746067),(1200,7933005284632488460420),(1201,13503588675189469724734),(1202,118761685950612),(1203,1121520016770400425),(1205,65894242622850078675615876),(1207,140754267054237),(1208,262474420308376188456381071364),(1210,101715093651496),(1211,1044936280432255139),(1213,17181548732),(1214,977365239832690760),(1215,69825498636368),(1216,9261310487120478986302),(1218,101167217746068),(1219,1153058408100176025),(1221,40133852299281),(1223,69825498669118),(1224,1153052362061684944),(1225,116010826121366),(1227,46733808001044),(1231,138003005079700),(1233,8560329695525748785224),(1234,29140413816852),(1235,1013398437112283152),(1237,136901613223960),(1238,1121512867863625752),(1239,65288783381671362859958405),(1242,7969952762092520382505),(1243,8560262144832491298952),(1244,16712007896),(1245,29139809804293),(1248,262473514794756239832910438404),(1249,1040432),(1250,1450111),(1251,4685968450061643268132),(1252,1153049061915730065),(1254,9445759889820773425320),(1256,454892702644117542),(1257,40134926082070),(1259,16711753912),(1260,101167217803412),(1263,6641530511650326749316),(1264,454917442998018089),(1265,8523620432),(1267,486444291267928132),(1270,101167217746053),(1271,54431530385428),(1273,436895898602479645),(1274,828744798835220500),(1275,9150485846458861035540),(1276,1116976278525370388),(1279,1153058409375523029),(1280,29139004497928),(1281,140754200338600),(1282,47833655091225),(1286,8412530502476195242009),(1287,454914145604223049),(1288,810733705034899477),(1289,40134926082068),(1290,328801260268757017),(1296,10133643284),(1297,1071986469256175665),(1298,103366442524836),(1301,4026900521),(1302,136901345706132),(1304,1013409432967815316),(1305,9194119188),(1306,127558718603428),(1307,382843355278901268),(1308,7379400274594278998037),(1311,828761849185280148),(1312,382835108740366361),(1313,71333560125763489279221905),(1315,136901815607460),(1316,92915846799445),(1318,108307600261140),(1320,46732801155080),(1321,53332622876701),(1323,8412728707044791787668),(1328,117112082825237),(1329,9445588748635678670998),(1330,3726571094801937383449),(1332,8523317296),(1335,62870046267194771252543621),(1337,8523161617),(1338,46732801359901),(1339,8523825246),(1341,136904768659609),(1342,109407715909714),(1343,4026867729),(1344,136904768675993),(1345,136901614051380),(1346,8523309085),(1348,1153058409174278345),(1349,140754200363189),(1352,8523825239),(1355,1121523864994226360),(1356,572013783363952665),(1357,495452589698629654),(1358,8523538457),(1359,1153022671824756909),(1361,136904298897592),(1362,136904701649080),(1363,1564845),(1365,122060220833945),(1366,118761685827731),(1367,454910296507842580),(1369,140752186679453),(1371,9261292464478787043528),(1372,109413756452999),(1374,38387490413869084560539692),(1376,16711614633),(1380,9445746394416463552672),(1381,9445746394417134690464),(1382,9445746396066469306528),(1383,65289410679057909577621637),(1384,1153003425001545769),(1385,576949881743031782161312530582),(1387,77378189259869824916013124),(1388,1040435979876712623),(1389,1013431976379195542),(1391,140754267447484),(1392,69825297104943),(1393,136904298799288),(1394,65287897906426778783719557),(1396,9445746394416463446176),(1397,127008962560166),(1399,4021732515179024228398),(1402,101167217893526),(1404,1153048512093036720),(1405,101167016493119),(1406,56631627399206),(1409,101167217688724),(1410,1126026365982359730),(1411,140751247286460),(1414,8523259933),(1415,972895731106103367),(1416,1130533264211607716),(1419,8523210793),(1420,123709957578897),(1423,1026930674659663941),(1425,125906229338245),(1426,63777626147688221615734916),(1428,463918595274121235),(1430,968391031363502228),(1431,846777897163571333),(1432,564557484216872355952596328596),(1433,32039670540121858879045636),(1434,56826302738913760392159300),(1435,490941842641748012),(1436,382843355748802580),(1437,1548415),(1439,15839232179),(1440,1130522268155822230),(1441,22541934731269),(1442,6510305365),(1444,53332421550148),(1445,69825498669085),(1446,69825498669141),(1447,981897982156013608),(1448,5704458259),(1449,29140078370836),(1450,8523726907),(1451,136904768757973),(1453,123709488275589),(1454,118211795779732),(1457,972894631594729629),(1458,972894631594729605),(1460,3726625152843020312601),(1461,119860593524862),(1462,218258762702873),(1465,118761551708181),(1467,17181352109),(1468,1040449725718405270),(1469,69827176046639),(1470,69825296998447),(1472,64986994540522037685321744),(1475,101167217819798),(1477,103366241058964),(1478,968391031027835037),(1479,486444287844851717),(1480,32040076400018327283007504),(1482,1040453574143418569),(1483,1031441426750709913),(1485,385041),(1486,53331481927709),(1487,8523218991),(1488,101167016362044),(1489,77379960255384546129690686),(1490,1153045214564884681),(1491,56631425687559),(1493,46731995848709),(1494,59380540940324),(1497,56631426293839),(1498,1548350),(1500,59380540940356),(1501,119688342092277903646072861),(1502,103366442377268),(1503,55531578957860),(1506,118211795820692),(1509,490934144717955118),(1510,8523702366),(1513,8523595835),(1514,56631627014151),(1519,1472735358306861132),(1520,1819512527466668073),(1521,127558852821167),(1522,8523620444),(1523,91820294217736),(1524,314468809981099630207420448812),(1527,7342632901535245418628),(1529,56631627382820),(1530,959382183109795988),(1532,8523368657784785150088),(1533,1117012568382709880),(1535,140752857825467),(1536,756690507828469800),(1537,6510313551),(1539,968358042658701438),(1541,3800470672084522532871),(1542,954862087519248519),(1544,14942434715138039472204),(1545,25841275027464),(1546,53332018831433),(1547,136903627808916),(1551,70126220933327874010955926),(1554,8560262138234951311495),(1555,586853704731496090487578239174),(1557,999917878962102407),(1558,69823657410009289765077124),(1559,7564011834922329342097),(1560,32039965719555534293139484),(1561,136903493492920),(1563,1026922432013565992),(1564,47833654960135),(1566,1067478469435760772),(1570,56631426162767),(1574,88255311515560969450618884),(1576,17180762173),(1579,53332622778385),(1581,32946807671730444488507436),(1583,127558449995952),(1584,16779149537),(1585,16779092193),(1587,17181917413),(1588,454910296508121096),(1590,569520428118590078569229238409),(1591,9445777926760882086064),(1592,130298906689604),(1594,65288783476248604302254213),(1595,16711876792),(1596,7969961822626411495577),(1600,569517707998579934010404946054),(1601,1153045214162165920),(1602,9445795942808457650352),(1606,120410819035284),(1608,140754200355000),(1610,127005741097110),(1612,16711983288),(1613,70125556787483129102409863),(1614,972895731307823254),(1615,6678478045741919027240),(1616,65289927187903518518485139),(1617,7859128219301800099880),(1623,1121523864994128056),(1624,454917444139032612),(1625,463926292661215268),(1626,1031448024021876937),(1627,123709488275604),(1628,9445795942809799827632),(1629,17181548671),(1630,1152977033501155348),(1631,1126026915805282482),(1632,118761551708293),(1633,8449631216137508806790),(1634,46731190542358),(1635,4161085457),(1640,32040260732335680246677510),(1642,1153045214564901065),(1643,972894630990553221),(1644,56631627620431),(1645,1031444175731146949),(1646,68916741670855888527229060),(1649,14362091615),(1650,1639365795270721604),(1651,3557138452),(1652,972895731106570390),(1653,123709488275652),(1654,67708074128179588696260758),(1655,140749636485282),(1656,140754200355032),(1657,999917878962176135),(1659,1121518367436087431),(1660,136904768757975),(1663,130305551278212),(1665,118211795853513),(1666,972894631594533017),(1667,118211795460249),(1668,17181597884),(1671,1031441426146566297),(1672,968373436022988947),(1673,118761551274131),(1676,8781695141207319584934),(1678,67103352950413652806238343),(1680,7563957791726800871560),(1681,125909182357661),(1684,534855084371945943980223701127),(1686,118211795656857),(1688,999919528296767638),(1689,1819512527668027438),(1690,4161183773),(1693,15369773244),(1695,6107619353),(1696,22542404427784),(1699,7969961814927749488775),(1702,1044961022799683785),(1703,16711852185),(1705,51131451678741),(1706,8264952076524132671509),(1708,16711999669),(1710,124808865546388),(1711,6510329933),(1715,17181663420),(1716,68916815426303685291212965),(1717,64381498707634834069553192),(1718,15839551676),(1719,136904567357609),(1720,1153058409375604949),(1721,887308094182588581),(1723,1121515609998917656),(1724,10847149439983603220486),(1726,6198808653876867432469),(1727,702630817612669013),(1730,1013431976379072665),(1734,7379508363184359145493),(1737,136904298913976),(1738,2039977),(1739,9150292209824074612856),(1749,454896551270432809),(1750,130857387729065),(1751,8412679160296561352741),(1752,125909249630404),(1754,8412399899736201928725),(1755,954848891433025589),(1758,21762140573662811898560516),(1760,32038674249289998237229062),(1761,217710416355372),(1764,1153052362061488329),(1767,122060287959187),(1768,12147990681),(1769,454892702778335252),(1770,17181802675),(1771,954848886466486293),(1772,9150436320062401396777),(1773,99517547618454),(1774,14905446626656480796713),(1777,5838675988),(1778,103915929854108),(1780,7969930299079227113481),(1781,64987179116064012466552977),(1786,117111478493317),(1791,981897982156275784),(1792,968375086901149849),(1793,7969822190145161552008),(1794,382835107062530056),(1795,140752991871133),(1796,30528992849413294539522084),(1798,1819512527667970077),(1799,3394583752918373408805),(1801,10773132750418941878293),(1804,1842030525804879918),(1805,4685936917166730846270),(1806,262474420123940274566078980100),(1808,3800484189480675614761),(1812,328789163828871193),(1813,9445795938959898312873),(1814,7859159753297432559769),(1815,382843355748802585),(1816,564566551308115938458780082333),(1817,454910297112125460),(1819,14905203422929881440260),(1820,572013783632502857),(1821,55528357437448),(1822,69822255232231323395088406),(1823,454917444138770437),(1827,454917444944371785),(1828,1480737233094692327419541605974025),(1833,32989308690452),(1834,1819524075560099884),(1837,67627347927078),(1838,274854728576352975323606138924),(1840,65289853400911829846261893),(1842,74961259836229473207877752),(1844,16643981372),(1845,454892702174257172),(1846,8264848494286016135264),(1852,1153024865478656036),(1854,125906699329705),(1856,47831507476487),(1857,10847149441632870662150),(1861,1819524075560075305),(1866,55528894341140),(1867,140754200207513),(1868,1153052360450744493),(1873,8523368653936024666308),(1878,11953981098307493601284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d1460a83e30369 0x2ee0988ae48147 0x221443c82370e89 0x186a003c0070062) (w 0x6c41d982b3056e 0x1e00388868063 0x140a0cbc1510a41 0x338c52941b19666)) (q (w 0x2c8c20c88f6836b 0x836384899083c3 0x357c2e482911cb9 0xff45be898f17a6) (w 0x8de1d183b31216 0x2b32146c5011155 0x1c242e942fb8a6a 0xc2e1a18b028603))) (q (q (w 0x8a2183c00b060d 0xbf43b8422982be 0xc9609f89168643 0x9321c3c3bf1081) (w 0x300c2d6424d8622 0x149600188b88a43 0x159640f80031039 0x58c2cf83b90889)) (q (w 0xedc22245a782ca 0xa84211801b003e 0x111629e851f0b4e 0x58c55682a10845) (w 0x245400d45ad8a7a 0x13be29e816509de 0x13a4266863f08d5 0x22fc00188b0899b)))) (q (q (q (w 0x157e31c855e8c0f 0x30c2308c611000d 0x16a445f46219abe 0x188e35088ba8b53) (w 0x23fa318c3071179 0x34cc745463f86f6 0x196e38c8647962e 0x284c330c1110202)) (q (w 0x3bc21e46719872 0xd24324869712ee 0x3be2f2862f17c6 0x280a21ec69b0ffd) (w 0x35ba317c7051b2a 0x14fc2b940ef81de 0x20450046498e0e 0x12840778dac8cfb))) (q (q (w 0x7f60fe889a81df 0x207a34ac4d10bb9 0x227234bc81d0056 0x22f40aa88ab0f3a) (w 0x1e7441146c3863a 0x283400346cf9036 0x1e741e1889e8dab 0x1b8c54088028dc7)) (q (w 0x14e44dc46e38c6a 0x232437188ad0dd3 0x22b2371c63501de 0x1bbe45d86ed8056) (w 0x1bf644f847f0dc6 0x22ec01580b91159 0x1bf421080ef0dc6 0x365443446e38486))))) (q (q (q (q (w 0x356400346e38dc6 0x7f445546e38dc6 0x22a43ce880e83fb 0x1b0a37ec87311ba) (w 0x33e431d8007020a 0x35c4077834b0692 0x2a9431a870b1516 0x214440a463b8dc6)) (q (w 0x1b8e3ce882f161a 0x2f8c48583791239 0x1b8e37e86e30e1f 0xdde371837710d5) (w 0xf1400385df13c1 0x9cc4288a108dc7 0x1fdc40286e317c6 0xd2c3a883770926))) (q (q (w 0x18d454580071922 0x1c3c428437781de 0x280440e883f0dc7 0x10f443280811172) (w 0x1d44678853906ee 0xdde31a8a8b000e 0x226c08a8e6b1035 0x218c45086fd0dc6)) (q (w 0xddc41d889b0ffa 0x2a2c00380ef0a72 0xd2c67887510c6a 0x41444e43779922) (w 0x2804371881e8dfb 0x219c46388010102 0x18d45458007020a 0x1bf4648834b0ea2)))) (q (q (q (w 0x18d45458377001a 0x1802006cc910696 0x114c0548e070d1a 0x14842c486f50d2e) (w 0x272447c88f50292 0x294403d87e509b2 0xfdc45e88ab022a 0x4140aa831d1086)) (q (w 0x3bc00689250a86 0x18d454580070c76 0x32441a58cf10ea2 0xcbc0e88754801b) (w 0x5cc08081110102 0x32054c08103f6 0x169c49e400d8e0a 0x74601588c681df))) (q (q (w 0x63405d80890775 0x13a429c850a863b 0xdde59a8006865f 0x13ac65f831b0ded) (w 0xf14432431b8dca 0x2414331454390c6 0x13043c782028b4f 0x544b542038996)) (q (w 0x50c1fd80aa8983 0xa3445e40ab96ca 0x132e0eb8694851b 0x13022ddc5bb0a65) (w 0x1a1438144c18036 0x226c524889c8c03 0xd3c0034635914a 0x14fc2a58634869f)))))) (q (q (q (q (q (w 0x1c2c2aa892a8c6b 0xd2431a89668c77 0x13b410146358c76 0xf6415c8cb5089e) (w 0xae64c380068407 0x1a227c1351291 0x2fd42b1463b965e 0x18dc68c46858a1a)) (q (w 0x10162028d288d2b 0x73a2bec57d0b4d 0x12cc2e187630f7e 0x8de2d282368b4f) (w 0x6b2371c13f1ad5 0xf6408b41ad8006 0x122c1ff41178aa2 0x5060a080068e1f))) (q (q (w 0x1c765658c83169d 0xb2180c4cf0601 0x1a390c66d19b6 0x41c18a41338266) (w 0xebc1da82b519ce 0xc5600588b2820f 0x1a391c10d19cd 0x82c003438f871e)) (q (w 0xca619480068417 0x1a393c8f7000d 0xd140034327864e 0x4ee09d8006868b) (w 0x1a195c32b000d 0xc240a2432d865a 0x4f609e8006828b 0x1a0a3c309028d)))) (q (q (q (w 0x4bc0034127824e 0x4de09b8006825f 0x1a18fc31f000d 0x83c00341438286) (w 0xd061a08006841f 0x1a1a1c343000d 0xe2c00342fd85fa 0x84610880068717)) (q (w 0x1a10ac215000d 0xc241aa4217842e 0x866184821886ab 0x1a10fc309043d) (w 0xe4c00343238646 0xe461c880068727 0x1a394c929000d 0x2894003472d930a))) (q (q (w 0x1cce52380068e5f 0x1a39bc9ed000d 0x2a2c0034739945a 0x1d1656b80068e7f) (w 0x1a3a6ca9f000d 0x163c0034751947e 0x1d5658180068b1f 0x1a3b2caf5000d)) (q (w 0x7a4003476796c6 0x1dc65c5800683d3 0x1a3b9cca3000d 0x24003478392de) (w 0x1e2e59880068013 0x1a3c7c9cd000d 0x343c0034793986e 0x1ebe64f80068f5b))))) (q (q (q (q (w 0x1a3dccd11000d 0x34b400347bb92a2 0x5de0bb80068fa3 0x1a32bc3090cad) (w 0x276400347dd9232 0x1fce5bb80068fd7 0x1a3facd23000d 0x328400347f99566)) (q (w 0x205e63a80069023 0x35ca12dc25b000d 0xc2460648278612 0x20ce6ed8006905b) (w 0x379241ccb23000d 0x9d4003484b8612 0x213e6e8800684eb 0x355242fca31000d))) (q (q (w 0xc2450848778612 0x21ee64a800690f3 0x1a43ece7d000d 0x257c003487f94ae) (w 0x220e1848d8c9103 0x298a3edc7db000d 0xc2437548858612 0x2f618480bc8dd7)) (q (w 0x1a043c309010d 0x1074003452b8a56 0x221e6778006883b 0x277a082c3090209) (w 0xc2428b488d8612 0x224671680068a2f 0x1a1a8c351000d 0xc24287421d843a)))) (q (q (q (w 0x18e03180068a1f 0xf1a1f0c3e1000d 0xd3400343c78612 0x460088006869b) (w 0x1a45acb87000d 0x78400348d9971a 0xc86190800683c3 0x1a185c30b000d)) (q (w 0xc2437e46fb8df6 0xc6e18d80068dfb 0x45a003c0ab000d 0x265c42d40ab8612) (w 0x1aec5204117879a 0xa601480270a06 0xc2645b800d1161 0x39e32080e715bd))) (q (q (w 0x216e184802b117d 0x23be29a84e90c1d 0x1c9a478ccd71cc9 0x6cc02f47278686) (w 0x1c4c422814c8367 0xe7472a87531d02 0xebc15d8b171686 0x100407f814c908b)) (q (w 0x7468185ac81ff 0x13a429e8940829b 0x13a429e8cc08803 0x124c16287cc91eb) (w 0x33ac26683b691ef 0x13a446188f50e12 0x536200814d0a7a 0x33aa200c01d0b59))))))) (q (q (q (q (q (q (w 0x5342b38b5b19fe 0x16b60ec8816899b 0x117a40bc0fd0651 0x231247ac131024a) (w 0xd4c56048fd84f2 0x7cc65848ff918a 0x22f471087549203 0x35dc4be818102fa)) (q (w 0x22fc0b48c771932 0xd2c47f8867001a 0x38846bb4903918a 0x275c63b88bd113a) (w 0x23fc43381691932 0x231400688bf0696 0x1c540f98816920b 0x22ac2c482fd11d6))) (q (q (w 0x23f445d88bd0572 0x2a0c2ad889d1932 0xae64628705120a 0x240c1c981330f15) (w 0x231447f89051506 0x156c15c881e8ab7 0x23144828a831932 0xebc1cc81e08573)) (q (w 0x156e17e832683c3 0x1c5609d81e106f2 0x6d445d870915bd 0x1064397821504ea) (w 0x156c0998137103e 0xde438a88ab1086 0x156e11b88ba836b 0x222a0dac1b503c1)))) (q (q (q (w 0x7943ca809b0aa2 0x2ae32180aa83c3 0x112c240849d0981 0x15441ec864b1272) (w 0x1e5404d84eb0d8a 0x1eb405581e103ca 0x1c2c492409b972e 0x13b427584c08157)) (q (w 0x796460823683c3 0xe92225c6431a99 0x182c22585f907b2 0x357449b43a587b2) (w 0x6ce0d988448897 0x112e1ec86430895 0x182c30183231ad9 0xe9432183d90cda))) (q (q (w 0x387418b43238896 0x2c343e84247848e 0x341218bc81510e6 0x14d418b83a589d2) (w 0x14d42748b72862f 0xc5c3fb814902da 0x1d72225cadb07b3 0x5b45be82910296)) (q (w 0x1f403789c31216 0xefc5878363085a 0x3f4307850b10d6 0x164c2db85b5196e) (w 0x13a41ec88730896 0x218c18b87f70a6a 0x6b44334291829a 0x14438d41ad8522))))) (q (q (q (q (w 0xc5e10a832a8523 0x2f4a1ecc23710e5 0x21bc11b444b8b4a 0xf6643783d88903) (w 0x6b60d6849d90d2 0x13ae0d68c1710e1 0x13ac3718c010ee5 0x11fc43844eb90e6)) (q (w 0x1a7466e45f9835a 0x13ac679800f0b82 0x14e44dc864109d2 0x182e2fc81ad10e2) (w 0xc7c0bf81bd0a2d 0x182c43484cd0e3a 0x1c1463b87fb0a1a 0x6b4438853909d2))) (q (q (w 0x5fe2fc84eb002e 0x11fc36886410171 0x11fc05c44eb8e0a 0x21c40bf88671406) (w 0x6b44388705035a 0x6b602b8dc082ff 0x34ea28bc37b1ca5 0x120443485f99676)) (q (w 0x1e040e0460b90e6 0xf0425b842a8c1f 0x1c5608d84148dc7 0x46c53a86bb0525) (w 0x2dec1598e5a8527 0x1dce3848cd48ebb 0x10e621c84890845 0x4623c5c3810829)))) (q (q (q (w 0x21bc07e87af0096 0x4623d6c17f10ca 0x120443447af8f2e 0x5fc01588648903) (w 0x1efc344879e902f 0x32ec5a747bf8f02 0x16d42db887310e3 0xf6443487730e12)) (q (w 0xed415a8cd087b3 0x45443f4773875e 0x182c0bf886501fa 0x183e3b1860e90ff) (w 0x1c3208bc11d022d 0x1b8c39d843100a2 0x138c59b82050b7a 0x283c14c802f805e))) (q (q (w 0x2d244f381df11d6 0x1d0c70985f68dc7 0x222e2c3883d166e 0x1b6c3588c710ded) (w 0xa6614c847891fb 0x1d8444587b30579 0x2d242c388fd023e 0x141215ec29906f2)) (q (w 0x23aa15ec2bd0dc6 0x1ac408f44799c1e 0x1b8e2fb85f3166e 0x1acc35b811f09e5) (w 0x161c37183110a06 0x2d2414c82bd08f2 0x1ac42d381c08533 0x1d8c0dd85ef0f02)))))) (q (q (q (q (q (w 0x1eda15ec587166e 0x17bc1f9866b0f2e 0x47c25986b10856 0x2cda279c587057a) (w 0x13cc4f381df0876 0x21bc59c885503fe 0x182c4358b490a2a 0x283a21dc17f10ca)) (q (w 0x279c0ef8505005e 0x23f408f402f9692 0xbe5a4802f057a 0x47e08f85a70c1d) (w 0x17bc1b886b10b0e 0xba0efcb490376 0x1ac408f402f852e 0x17cc5f988eb177e))) (q (q (w 0x10ec1c981df005e 0x14544378b490532 0x218c305886b0a86 0xf64439817f10ca) (w 0x47e2b9871c805f 0x77e3fb81d50a82 0x11ec23c8e2f0e12 0xf642a1886310ca)) (q (w 0x21a4305886b02fe 0x147194299805e 0x1440e086b70f0e 0x10ac21881bb0bde) (w 0x145443282990b7a 0x5fc1ec854310c6 0x706228860b10d6 0x16dc31583350a65)))) (q (q (q (w 0x221c3608b4f0d1a 0xfb448e87f90f1e 0x10ac38487830726 0x218c432882f0b7a) (w 0x21ac0bf83d90a86 0x11b401788690c16 0xaf60f9885e8533 0x2ee423d87ad11d6)) (q (w 0xf642a1886310ca 0x21a4305886b02fe 0xa644368451005e 0x1e9471b41c18382) (w 0x2fcc5ea80cb0226 0x5bc01380c48533 0x21bc14c887f0a06 0x17840e0802f10d2))) (q (q (w 0x21945f9829710c6 0x5fc1ec85431772 0x140a14cc60b10d6 0xa6408a8117018a) (w 0x150c431886510de 0x21ac2f081c102fe 0x2cda062c3d90c16 0xcd6281829989c2)) (q (w 0x13fc35e856d166d 0xa5c19a830f0532 0xa64099885e8533 0x1de40f980c50fee) (w 0x21942f08bb917e6 0x21ac0bf854310c6 0xf6401788690c16 0x100c63440c58382))))) (q (q (q (q (w 0x1e046268001004e 0x138422d87630e86 0x31a2000c6b71962 0x652187c431091a) (w 0x7542a0813312ea 0x9c102840f0fee 0xa5c000830f00d2 0x21bc35b8cb10bde)) (q (w 0x150c431851510ca 0x21a4305886b02fe 0xf6406281c1005e 0xbc15e88688003) (w 0x21ac0008e3301fa 0x218c0bf88650c16 0xe4c37c400187b2 0x17dc33380278e12))) (q (q (w 0x21ac0bf85430002 0xf6401788690c16 0x1c2412c81de8003 0x5fc2a188650002) (w 0xbc434860b10d6 0x5fc43282ab07b2 0x24542b988708003 0x1fdc6be816d0292)) (q (w 0x14f4000817f10ca 0x1bd2017c81710ce 0x205c433853d0c26 0xe8c485837902c2) (w 0x21cc017881710ce 0x31608780ca805f 0xac46a98bcb0909 0x1bca065c58d110e)))) (q (q (q (w 0xddc333817b0c26 0xde41be80cb06e2 0x47c1d1890b1386 0x1f7c06287f70a82) (w 0xbc431854310e6 0x2194305886b105e 0x219c000881502fe 0x1204384849d102e)) (q (w 0x2b245b5400190e6 0xbe29e85730a46 0x1ffa065c5b5111d 0x201208fcdd710f2) (w 0x1e843a2417b878a 0x15c634417f878a 0x2c1c55b4057809e 0xc2a0cac65f0dea))) (q (q (w 0x4ec1fd85131126 0x1c6c1e741c18642 0x27c05080b883bf 0xa5e4dd865a840b) (w 0x2155c49b066d 0x9414842bd90fa 0x22e2012c4310856 0x1afc37941d183a2)) (q (w 0x19b432087050c0a 0x155425086c28523 0xae439f8b570da2 0xc2e6ca87050d9a) (w 0xd140ca83791369 0x22741468aa30a96 0xc2c320864d117a 0xae44008d950002)))))))) (q (q (q (q (q (q (q (w 0x39e2185c7050d9a 0x17846d784df06f2 0x22fc32088bd0daa 0xc2c45d8705001a) (w 0x1b3415c88010486 0x17843828e788617 0xde40fd800d117e 0x39c14e8826866b)) (q (w 0x39e382800d0522 0xde407383351179 0x39e18c82430616 0x231c148c861052d) (w 0x230408086571b5e 0x90c400800d117e 0x39e07386cd0572 0x90c07384a11b5d))) (q (q (w 0x39e382830b0e7e 0x39c14ecd950001 0x2e94306805c81cf 0x122c34785930d0e) (w 0x1f1c0e587010dfe 0x1d6433986db0dca 0xb5444385670dea 0xde41be838305a6)) (q (w 0x242c1d189c3161a 0x1c2442188c1118e 0x6d202ec81f09b6 0x139469d41b58686) (w 0x164c0ec85d88617 0xa3438087e51002 0x17bc00086b1198e 0x1ab41e286670c72)))) (q (q (q (w 0x2be4345889d0d56 0x13144e283a309ee 0xa3618588bd0e12 0x1244599835f04e1) (w 0x2d4448589c30caa 0x2da138c5e11182 0x764186816b0956 0x7dc3f282711002)) (q (w 0xf2c3288001198e 0x17c45dc889d079a 0x117433386750376 0x13144e283a30916) (w 0xa342d485e10e12 0xc2c45e80e7118a 0x178405a889c816f 0x43c285b8816b))) (q (q (w 0x2d42108e2b0f3e 0x19fc35986dd0dbe 0x230405b86ab1746 0x13144e283a30916) (w 0xa342d485e10e12 0xc2c45e80e7118a 0x1e7c1e58bde816b 0x1bfc0dd8bb90dba)) (q (w 0x1ab4357867f0cce 0xa342d485e1016a 0x1c2446083a3138a 0xc2c45e80e7118a) (w 0x227205ac4c50916 0x29d435d894b1c66 0xda4455811b117a 0x207a05bc30b0e12))))) (q (q (q (q (w 0x7040ea88c7161a 0x7de421854d06d2 0x242c1a1837902fd 0x9c60ea881f161a) (w 0x1c241a184e502fd 0xc2c45e81f71156 0x26420c417f913a 0xd1c11682ab0676)) (q (w 0x215422981f31b5e 0x210c42986f91baa 0x7cc2af428d917a 0x20dc2fb85a90002) (w 0x207c14686670376 0x231c138817f016e 0x22ac1e287091086 0xc2c45e889d03ee))) (q (q (w 0x1b9427340b78572 0x135438485d30b7e 0x7020bfc0b70aae 0x5fc05a88ab161a) (w 0x155c0b5881f118e 0x111a05bc843016e 0x9a4000417f88e2 0x9a632183ea83ef)) (q (w 0x2138c6c500cd 0x162440d42118422 0x584419428d9136 0x23e0478000861b) (w 0x2076c2fd01d9 0x1a3434a426584ca 0x1abc1738690866b 0xad443a435f8d4a)))) (q (q (q (w 0xed402683af0e46 0x4341c0817302da 0x163c11682aa879b 0xbf40f4863b006e) (w 0x335a0f4c20f0682 0x140444e42ab8a92 0xf6633a8026879f 0x25ec2da85b71015)) (q (w 0xfee1c98b190e12 0x2c92207c41d1c61 0x9d42f386cb01e6 0xc9c31d8bbd10f6) (w 0x1cbc105887d05fa 0xc9c07e8a210682 0xbaa218c2fd0682 0x7a61bc81e91216))) (q (q (w 0x1d920cdc2850335 0xe2c0cd858f03d2 0x7420f4c3410862 0x137c218ca9d0016) (w 0x111e0f4843b86f2 0x52438482750de9 0xdac11b816d0c46 0xfdc17e832701fa)) (q (w 0x111c1a0872f0416 0x378c0f488c703d2 0xd04223832701fa 0x17445541e985fa) (w 0x72c2c980b51632 0x1bd436d86e50e02 0x188c4e182e10fca 0x4339866d0daa)))))) (q (q (q (q (q (w 0x17637c88c70746 0x17438482370c45 0x10ec21883f7118e 0x1354321820c80bb) (w 0xc8c36a88d2816b 0x14220e5c515029a 0x22a4085ca130216 0x20ac1bc83f70396)) (q (w 0x19fc34941cb8726 0x178433986ab0afe 0x2fe448a88e316d6 0xbc2b981db05de) (w 0x234c07584d50a7a 0x14540b486d511ba 0x234a017c38b0726 0x6dc17785890efe))) (q (q (w 0xbc03d85e90fde 0x5cc0b680690292 0x72c45c810f054a 0x174000890b1056) (w 0xe2c1c9837903d2 0x242c42e402f850a 0xbe1bc802f0b1e 0x5243b88be7067d)) (q (w 0x204509817101fa 0x1a1a0dbc00105fa 0x1e1c5aa83ff15fa 0x146c38d87c10ea6) (w 0x1b403a82490296 0xb5416d817302da 0x2db43a941cb9386 0x10c648e80448493)))) (q (q (q (w 0x72a21dca391135 0x22a44508dff0916 0x19b46b441cb9426 0x10c42b386750ce6) (w 0x111e17e805d0e12 0x40e581b70875 0x6de0b4851507ee 0x3f41ec840f0ee1)) (q (w 0x14541fb81cb036e 0xbf43848431099a 0x7a4000805d005e 0x7a402e8709094a) (w 0xbc384895708ba 0x135429e8de8836f 0x37fc0b983eb0772 0x6c00f801508d6))) (q (q (w 0x284c69d85670ce6 0x6dc223832b01fa 0x1c2421884cd0002 0xbf40f4805d005e) (w 0x6de384897a80bb 0x8da0e5cb110ded 0x8dc45641e99166 0x103e322893687b3)) (q (w 0x5ca218c53b0589 0x340c22f87bd0db2 0x16d42db846a8877 0x38fc0368364888f) (w 0x11b421d84e319ca 0x1ec41f585030bc2 0xefc00081f10db2 0x124c0a687bd0f96))))) (q (q (q (q (w 0xd961db85150ed6 0x194422e870906bd 0x5341f5848309aa 0xd941db85150ed6) (w 0x28d20f8c3b703e2 0xfba1afc731077a 0xf7c2238a1507da 0x124c3228001077e)) (q (w 0x7c43da83b706be 0x140c2708b9086cb 0x10b424686d91316 0x1ef41f2846d09f2) (w 0x4249808106ca 0xefc3d5835f0c8a 0x7c43da85c1076e 0x1c2459d819486bf))) (q (q (w 0xd7c1f485350f86 0x365442c419583e2 0xf7c00580b903e3 0xedc0ca87c907aa) (w 0x216432686d086bf 0xf9c2a487090016 0xedc1af81950f92 0xef43208a3486bf)) (q (w 0x6e442c835f0e62 0x6e61db81950f92 0x19043cd8a8907c9 0x1ef400188590e16) (w 0xedc0ca87c90372 0xbcc068844c86bf 0x18d4357841f0bba 0x1554326845d0906)))) (q (q (q (w 0xfa41f5842109aa 0x2164006870b06be 0x1f240dc87bd0006 0xedc1428281032a) (w 0x65642086d481a3 0x1ecc2cb8bd30e2d 0x1f0a0dcc66b166e 0x1f3c140c7ab046e)) (q (w 0x239c5ae40d181a2 0x66a142c0d10926 0xa1441d83c306aa 0x145467587cf0daa) (w 0x424981690512 0x21620cdc0d10e56 0x1f241b580b908fe 0x2e60cd80d10e56))) (q (q (w 0x1b643da8a130925 0x39ac017419b8926 0x15cc2358021036e 0x1c2429e858b025a) (w 0x225c068872b0f62 0x17c3ec84d90786 0x11dc62d402f8926 0x148466c883519ce)) (q (w 0xbc3e786d5032a 0x1f240cd876b0f96 0x2e43de802b0db2 0x1cac3d887ab0002) (w 0x19ba017c49301a2 0x524034826305a6 0x20fa05cc16d02e6 0x2e407e86d9165a))))))) (q (q (q (q (q (q (w 0x7b40f581ef0ca2 0x199c5d140b981a2 0x1f642f784db05e2 0x38cc4c586b30d6e) (w 0xe8c3de86d9078a 0x1f0c3da8ceb0e12 0x34439587b10172 0x65606f81b88173)) (q (w 0x1eac05c82370f9d 0x2e6249802f0f86 0xbc05c836b03e1 0x223a05cc431005f) (w 0x2e43e4800b1a9e 0xbc22f846908c6 0x153c6ca84f48173 0x118c234800b111e))) (q (q (w 0x13aa0cdc02f08be 0x2c447819b1b2a 0xbc231846908be 0x284c6d88dfe8337) (w 0xbc2b841b98daa 0xee429941eb81a2 0x21ec06741ed8776 0x116c3a18c4d0bc2)) (q (w 0x17242c184b30852 0x2e740f685930b8e 0x5b40b9814900ee 0x6e400087db0f62) (w 0x11a423183bd0f56 0xbc05c87cd08be 0x23640108ceb0f9e 0x7ac29b87b501a2)))) (q (q (q (w 0xeec530819b0f92 0x1f0a0dcc0d1005e 0x284c3e581010522 0x1824000802d03e6) (w 0xef43d5840f0cda 0x10a42e441eb81a2 0x6546998bb91822 0x17844098bb31c8e)) (q (w 0x33c31c8898832b 0x1343b987c3032a 0x284c0b9816d0002 0xef43d581eb0f62) (w 0x1f3c22f84690772 0x29840cd87c919d6 0x118c05c87cd0372 0x2e6068802f0776))) (q (q (w 0x2e46ff85370a15 0xeec068819b0f92 0xbc22f846908c6 0x15ac2a282c48173) (w 0x118c22f84690172 0x1eac11b40cf805e 0x66e3288000832b 0x1c2426a8445197a)) (q (w 0x36c43d881950f9e 0x1ef408a83bd01a2 0x1f0c05c856b0f9a 0x117c2318dff019e) (w 0x962067c02f08d2 0x6bc3d88195878a 0x1f3c38480d1022a 0x33c05c87bd0502))))) (q (q (q (q (w 0x202c2a082c4819f 0x15ac14087cf019e 0x118c22f84690172 0xd3c56040cf805e) (w 0x364c36a87ce835f 0x1eec3e687bd0056 0x15ac0d780010e0a 0x118c22f84690172)) (q (w 0x33c1a280cf005e 0x33c199805c835f 0x6e6015831480bb 0xba0f5c01f0981) (w 0x16a442d401d803a 0x3b61a180ec805f 0x101205dc1d30175 0xe5415741ed8a8a))) (q (q (w 0x7c60a6883083df 0x17ea078c0f301e1 0x1e5410140f38a8a 0x96615b875c8407) (w 0x10e2140c1d30639 0x44c0144285886a 0x44e2f086548053 0x2144c3530001)) (q (w 0xbb400042af8c9e 0x82e105800085db 0x218ac6530001 0x18cc000431d8c8a) (w 0xd3e32580008667 0x21a9c6390001 0xbc400043498692 0xb9e173800085e3)))) (q (q (q (w 0x2172c2e50001 0x294000409f813e 0x26604c8000814b 0x2045c08b0001) (w 0x83c00040938126 0xd1e1a38000841f 0x21a0c3410001 0x8bc000422d845a)) (q (w 0x8c61188000845f 0x211ac2350001 0x27400042138426 0x8ce1198000813b) (w 0x2130c2610001 0x99c000425f84be 0x6131800084cf 0x86a120c2430481))) (q (q (w 0x90c10c421b8486 0x98e12182f28433 0xd52053c243014d 0x19642e742438486) (w 0x15ac2a088f685e7 0x7422f846308d2 0x16ea1aac1690172 0x15ac1dd83b902c2)) (q (w 0x117c05c846308d2 0x1cb21aac355003a 0x1f3c01080fd00ba 0x52411b8cc502da) (w 0xee43de87ab0a66 0x2e423184690ad6 0x1f0c1aa87cd08be 0x6bc44b801d0776)))))) (q (q (q (q (q (w 0x164c53b4021819e 0xbf436586db0042 0x741dd83bd0f86 0x136c5d14021819e) (w 0x8dc1d187cf0e12 0x1f0c36d86e705de 0x1fc3ec82fd0d96 0x18243da831d03e6)) (q (w 0x843368db10c06 0x33c06883bd0f56 0x189a010c01d0776 0xd0c448405d846a) (w 0x15644aa40b985fa 0x2067c289055e 0xbc4068c23506a6 0x2641ba8020835f))) (q (q (w 0x1aec0424289868e 0x140c23a83d0810b 0x2f540278e0486ab 0xd961a38e0086bf) (w 0xf321b5c3f109ad 0xeae08683810756 0xede3d2874b0e31 0xee629984330a59)) (q (w 0xbb617682e70515 0xb0e11682c30679 0x2cdc25989e311d9 0x2d2441b858706fe) (w 0xf1446888eb10ae 0x8cc63c43bd83f6 0x6446cb840d079b 0xd1c052854502c2)))) (q (q (q (w 0x2940cd844c87d3 0x23141fa819687d7 0x16dc06543ef914e 0x143446188f08197) (w 0x33e21f8c4e90a6e 0x540104405855e 0xa8a00ac01f0036 0xfc10c401f8a7e)) (q (w 0x64c0ae80208547 0x67c010440d9c06 0x8ee11d823f0516 0xba207c00b0ffd) (w 0x107e28a81050016 0xcec1cc86c70479 0x8d471e8149067a 0x10c6005889a847b))) (q (q (w 0xcf2219c1250041 0xb0221ac23302ca 0xb062748c9d19d2 0x64c0c78d470865) (w 0x2c34410443382c2 0x38a43ba81de8873 0x14402a816e83bf 0x1f7410e87ce80a3)) (q (w 0xc1412b8422843b 0xee43e78c9d0bce 0xf6c1ea859f08de 0x95e27488c3108e) (w 0x22b20cfc19f0349 0x69607e81150596 0xb02165cc2b0481 0x83c19042c182c2))))) (q (q (q (q (w 0xf5604c8e608773 0x22321edcc811939 0x95c10e443b9982 0x54c11a8992843b) (w 0xbb20a9c34702c2 0xd1c1b282670606 0x111608d8e6a84af 0x8a420b82710aed)) (q (w 0x196251806484e3 0x105e09b820f0659 0x872223c3150dad 0x87627488c30646) (w 0x33da223c349088d 0x1fec274816519da 0x4fc01044518e0a 0xf6a22ecc171a26))) (q (q (w 0x8d414443db89d2 0xce4164824088bf 0x906182816306ea 0x99a164c2af14f5) (w 0xdce19e833b06e6 0x82231c5e11201 0x1bba0aec15d02b2 0x1faa234c5151a9e)) (q (w 0xd4c133446b8422 0x188c4684267846a 0x992234c51508d2 0xa7c130437386e6) (w 0x153c223429f866e 0x4c00c801c866f 0xa2c10581f68027 0x373a00cc22f00b6)))) (q (q (q (w 0xa240108aad00ca 0x7604780990312 0x16e1a982310ed1 0x1cd2032c19b1909) (w 0xbb43018a3518be 0x255c633836d0d7e 0x62618e866d0026 0x16c17385df0d4d)) (q (w 0x1aaa02dc3530d1a 0x8be3488e9904c6 0x11f4118c0470431 0xa262a6846684c7) (w 0x1aaa00cc01904c1 0x52130c4cf0cee 0x2b2c17d836d9906 0x66415242fb8a6a))) (q (q (w 0x23c04c8020854b 0x1cba223c305011f 0x49c3aa44678416 0x22c12f446f82b2) (w 0x59445a408b8466 0x119a0b2c3410466 0x7221c8c3410722 0x11a445d44678d72)) (q (w 0x42427e802488d3 0x11c60598824804b 0xbca23ac6730029 0x34fc54d80310b5e) (w 0x2ca41fa8151032e 0x36f45cd87528063 0xa45a8814f0a36 0x5b40b98ce70c7e))))))))) (q (q (q (q (q (q (q (q (w 0x2b3c2064197822a 0x155c0ea80a5068e 0x1261ee804885e7 0xd921eec4691005) (w 0xeba1b2c2351212 0x30ba206c3b31bba 0x370c206447983a6 0x1d4389871919ce)) (q (w 0x5b40b9814b029e 0xc5e1c7831680eb 0xe4c10a867b1485 0x85c04b8048871f) (w 0x30541f187888093 0xf4428143e3968a 0x11ee0b0872687a3 0x3822206c3e30819))) (q (q (w 0x215c35c82f70796 0x3922240c1fb1b56 0xd1c160448380fa 0x34cc43a42c18a76) (w 0x53c0a580770e32 0x1216673816d02e6 0x520fbc21303ed 0x4fc16c44938916)) (q (w 0x4e609c8020827f 0xb660cd80a5136d 0x31ba24dc40b1d45 0x24d4415449d863a) (w 0x35fc45c44a19172 0xdae1fc836a8947 0x129609281310f85 0x13064f986bb1349)))) (q (q (q (w 0x172425984290361 0x185c0f988188363 0x99c25288e30116 0x118460383470316) (w 0xadc159809f03a6 0x2e6c1d987ef05a6 0x41c6998379073e 0x94083c8e90f12)) (q (w 0x23a42e58587107a 0x95c1ba808e804b 0x9212bc353046a 0x962e585690b46) (w 0x1294214c3470315 0x16643c687af0096 0x3740568c0711d2 0x1fbc04f81d305e2))) (q (q (w 0x12c425d84b30b86 0x10a2012cc15004a 0x2b4603810701fa 0x27c0e982f101ba) (w 0x12ec25985810fde 0x942e485c70962 0x9645c880f182a 0x27e1a381610315)) (q (w 0x2b82056c5a50049 0x3763c48be91caa 0x1ae40e783f91815 0x13f414783130d6a) (w 0xdfc67383b5000a 0x1f1422d85c701ba 0x2d342e484b30f12 0xc7410f40dd982a))))) (q (q (q (q (w 0x3762f580dc820f 0x940f48025015a 0x2b647480a2804b 0x2b42d285eb0361) (w 0x30540b9807700de 0x8dc45c40ad822a 0x9405681b19166 0x22a44528236804b)) (q (w 0x1282012c025015b 0x128406e80250b4a 0x36dc45c40dd804a 0x130206ec02501ba) (w 0x37444d881b1106 0x34cc1da4025804a 0xf8c1cf839b17c2 0x1f0a06ec3f7081a))) (q (q (w 0x37401241cf8482 0xab415181ca81bb 0x1bdc0e386bf0082 0x114c47a81c68397) (w 0xb45f180f90082 0x4c33985e50c5a 0x10439a802c8083 0x256a020c75f0cda)) (q (w 0x9420d1cabd0346 0x22a2151c071044a 0x3761fb80dd046e 0x2032156c3f7046d) (w 0x15821f1c349068e 0x103628b83af06fe 0xc5618a8349195d 0xc5618a83e91019)))) (q (q (q (w 0x1c0a019c0331381 0x124c4ad43e98b42 0x359c1bc837f12f6 0x2144158837906f6) (w 0x168430044298026 0x256c608827c8927 0x145c1d7837f1a66 0x128608a88e50746)) (q (w 0x4542d2840d12c5 0x1f1447684a10742 0x161c14e88e50f12 0x12841d084930b02) (w 0x161c14e88a711da 0xd4c1b2440d8b02 0x1c0c33f8abd11c2 0x242c1bf8d331822))) (q (q (w 0x68a1b2c51711ca 0x4c12b41a384d6 0x23942d281a284af 0xd9428b825711c2) (w 0x161c14e88ed0746 0xd9434183e90b02 0x95c47088ed0746 0x68e2c08587053a)) (q (w 0x23b44728e191215 0x1684340870284d7 0xfe4341861a86cb 0x68c002826b044e) (w 0x95c4708365107a 0xa7447288ed0746 0x229c20683e3101a 0x3a540194005853a)))))) (q (q (q (q (q (w 0x55a019cb390632 0x38640194157853a 0x161c2c0883d12b6 0xb8c4e140338a2e) (w 0x1d6c2e484b50347 0x16841d7837f0e9e 0x108447688e50066 0xc5408a81570a2e)) (q (w 0x270a019c29d000a 0x16042d285c904ee 0x108447688e50b0e 0x124c18a81150a2e) (w 0x23b400281570066 0x12dc4f14005853a 0x386472a86008067 0x1ea43d3890b06fe))) (q (q (w 0x239461885910b42 0x48609088a682af 0x89e47683a3131d 0x55a135c2b70a31) (w 0x6ac45382270066 0x22dc1f8800511da 0x125c3c04005800a 0xa7400240338806)) (q (w 0x55e58688ec800b 0x1614e80050959 0x3c2113c2af1371 0x340c0f180150bce) (w 0xf1c0a283db19d2 0xff2078c4e9111a 0x242c1bf837b157a 0x78e4618020828b)))) (q (q (q (w 0x9de61884b313c5 0xff2171c4b70b91 0xdfc135c9c304d6 0x1154476890b06f6) (w 0x13dc47282e304ee 0xfc4453859311da 0x115413543159052 0xdfc1bd82e304ee)) (q (w 0x239447685a51216 0xc545ca88a709ee 0x263c310426b91c2 0x9de2d283a306ca) (w 0x9ac27b88e511da 0xb8e08689f684d7 0x2f1429b843b16f1 0x6ac274816905c6))) (q (q (w 0x236c1c3850a862b 0x23844fb83230a6e 0x13a4135810d062a 0x4544fb426b800a) (w 0x140c14d8172862b 0xa6e1d1811511f6 0x19b406a884d0029 0x1fb426c829a81ab)) (q (w 0x18dc20583a3198e 0x1694470831511da 0x1413588b711da 0x161c0a288ec8537) (w 0x22dc14d81458b02 0x341c256426b84d6 0xa6e135880d116e 0xc5645385c10779))))) (q (q (q (q (w 0x11e41deca730fd9 0x11c48583e506f2 0x1d7c336802d11da 0x3f427b831511b6) (w 0x841c48662862b 0x151420581e70452 0x242c2d283790c7a 0xc540f3c8ed0c6e)) (q (w 0x20a4135880d000a 0x28da18ac29b0b12 0x19b401681f3077e 0x229c13988db0ebe) (w 0x79c18a829b000a 0x79e470826b101a 0xa6a135c1d31bd5 0x11920a2c1e7028a))) (q (q (w 0x14e466089ff0c82 0x1c1427480db065e 0x242a06dc0130786 0x16042c488250852) (w 0x238c46f87050b0e 0x170406d8309001a 0x91c4e840db828a 0x20d20f3cbab02e6)) (q (w 0xdec0f382d51796 0x79e0fd831906fe 0xefc320884111b9 0x1c1445c832f13fe) (w 0x22cc0d58276848f 0x6ae07e8c17048e 0x1afc51a82310c05 0xe1c197423198ce)))) (q (q (q (w 0xa6e228845c84ef 0xf0c28a8d770ffe 0x6ac3828cbc8613 0x6ae06d8005028a) (w 0xa6e1e185390535 0x22bc18acb3b0599 0x91c2e083c30536 0x6ac002814501b6)) (q (w 0x305c66080f08357 0x91e00684e90a72 0x1afc373847d0515 0xb343208c671096) (w 0x1c141e18247115e 0x1c1407243898026 0xd2c54b43c78a8e 0xf1c1c4434b8c82))) (q (q (w 0x207433e828c87c7 0xf961e182470ffe 0x5a463b82771359 0x6ac1f183e50a8e) (w 0x6ae06d8145000a 0x1c14320866d0461 0x228450988048463 0x214413f82311b6a)) (q (w 0xf8e00987050786 0x79e13981e70ff9 0xfdc0f384fd1081 0x374a0f3c3c30b0e) (w 0x79c1f143e5932e 0x284c3f841e7878e 0x3921f1c58910f2 0xa341f180e58a8e))))))) (q (q (q (q (q (q (w 0x13dc0f387050786 0x140a280db0356 0xbec0de84cc800b 0x36e46488af196e) (w 0x5162e2807f0fc5 0x9dc456889b0a7e 0x8c406d81fb0786 0x4c382885104fe)) (q (w 0x2ce05988ca8357 0xabc4ff8cf91159 0x3405987050356 0x1e7446441ab800a) (w 0x9fc14e81e78462 0xf0c44f870510a2 0x39440142778026 0x1fa072c70504ee))) (q (q (w 0x1ff440287d303f6 0x6fc24483bf1c5e 0x132c1bc85750bba 0x54339897b099e) (w 0x14fc00f8649044e 0x1c141e180e50ade 0x6109800080ff 0x3960d5800500fd)) (q (w 0x6ae26384d10029 0x212c24486e70551 0x133c0db83bf18c2 0xe2400a88410ce6) (w 0x6fe0098649003e 0x10142b78e6b115d 0x22b440e87ff1bae 0x1afc23e4213848e)))) (q (q (q (w 0x19d446486f10c82 0xf0c44f81e70f3a 0x79e401829d0e0a 0xa2c34882ef04c1) (w 0x3184425822f0dce 0x5433984cf036e 0x1924383800d003e 0x10140f3801f8026)) (q (w 0x394002821303ce 0x21041a588c883cf 0xb241df800d1196 0x7c109c8ad065e) (w 0x232200fc213019e 0x26e444f864104e6 0x89c08d85470786 0x7c13c85471042))) (q (q (w 0x7e00280e503ce 0x133438481bd05f5 0x234445b80cf996e 0x3762072c01f000a) (w 0x223c1d1897b0996 0x6f6384857305ba 0x4540de853d13ed 0x65445341bd901a)) (q (w 0xbb424e806511b6 0x25ec33984cf071a 0x1c242b982dd111e 0x28cc69040658026) (w 0x2c640eb82f10196 0x203408a84fb0fda 0x19429e88a703af 0x23440dec80d037a))))) (q (q (q (q (w 0x23b400f80e5000a 0x133c06540e5803e 0x75438485dd0bae 0x234407280cb8a82) (w 0x1baa002c01f000a 0xb7400a40e5954e 0x1c2418081e78ae6 0x7c00284ac8427)) (q (w 0x16d42db88ee800b 0x145f288ec803f 0xa8400a422791a2 0xa2a117c53d122a) (w 0x4c22942478026 0x9de009858e84c3 0xeea13cc0130fad 0x4c308427f8026))) (q (q (w 0xa3600984228517 0x1e42154c0131859 0x4c13a42c98026 0xbb600988f884eb) (w 0x48a17dc01310a1 0x4c44341238026 0xd2e009851e865f 0xb121c4c0130b3d)) (q (w 0x4c5f742c58026 0xbbe00982ee871b 0xa02079c01301e5 0x4c07742818026) (w 0xa16009828481df 0x7021ddc01312c1 0x4c00c41c18026 0x8ee009823a8033)))) (q (q (q (w 0x84a009c013053d 0x62200fc535003e 0xf8e067829f8e12 0x89c06781d7116d) (w 0x20a20ebc8a7095a 0x75e40681d705c6 0x33c45b81bd11d9 0x7c20ebc1d7044e)) (q (w 0x1c242b98c5f051a 0xbc40ed41f18a7a 0x13540cd85dd03e2 0x89c0eb853d0e12) (w 0xb8e205857c83b7 0x22dc29e80651019 0x76c11381d7029a 0xb1c1a5869080cb))) (q (q (w 0x190c15381db841a 0x75c106c4d50efe 0x39ac46d42a7844e 0x53445b8115054e) (w 0x194406822703ae 0x6f445b40659052 0x75c03288ed029a 0x4a40474065844e)) (q (w 0x75e1a38256837b 0x64c0c78125011d 0x1574278828084af 0xa9e2a084128503) (w 0x19425680cb044d 0x88c12c825280cb 0x89e08a878a8197 0x14ba129cb0d1049)))))) (q (q (q (q (q (w 0x1e74456434b81e6 0x2f9440143e99192 0x190437443f1901e 0x22e408a841487fb) (w 0xff41668379062a 0x2fa166c56f07e2 0xa6c1ed814913a6 0x170414e800d08a2)) (q (w 0x22a205fc0650a72 0x13a429c80bf072e 0x2f9205fc065053a 0x1e7446e4315800a) (w 0x2fc18a88a91172 0x14032829d059a 0x2cc5008824817f 0x19414d8820862b))) (q (q (w 0x6fe06781be8537 0x3418a8a010536 0xa6e040806509ee 0x227c0dfc4f7037d) (w 0xa74006829b1146 0x208a14dc0bf00ca 0x1fe457822700fe 0x39aa0a2c1451039)) (q (w 0x7ec3ce8145021a 0xb341f4853f00fe 0x1b3a03fc705053a 0x1c1426d812d088a) (w 0x1f82086c53f1142 0x7ec086825d1a82 0x1fc44f88a11136 0x2fc14d829d059a)))) (q (q (q (w 0xd8203fc00500ca 0x13dc03f880f0612 0x200a05fc5c100ca 0x201c14e80bf037e) (w 0x2fe032807f001a 0x43608f8e6b0fe1 0x201405f8e210ffd 0xa7403f88070ffa)) (q (w 0x1940068005059a 0x1941e380650786 0x8d41998624800b 0x9bc50940658bca) (w 0x172471c84b708b6 0x1fe2fe859d1872 0x2fe00285d11189 0x41447083ef1019))) (q (q (w 0x2fe05f8005118a 0x31c1b387091749 0x164c05f8005118a 0x1d4c72a86a2818f) (w 0x51603987130e32 0x6fe00289f91189 0xa42035c06b0289 0x36f20a2c10103f6)) (q (w 0xdfc1bd806b02f2 0x5140a8890b02e2 0x1084472810511c2 0x236c0808111018e) (w 0x6fc08a88b70646 0x1446288ed017e 0xd1c11e406b901a 0x31e2ce8e1a817f))))) (q (q (q (q (w 0x8d419d844706e5 0x4e20a8c34706a6 0x12e447641298252 0x4e600288c5114e) (w 0x1ac09c80bf11c1 0x1446288ed0b3a 0x5e625d89e28273 0x13b40f0806704fd)) (q (w 0x8141f385111aba 0x2c410c823b0ebe 0x11840e181c7112a 0x5e43f681d3185e) (w 0xde409c88a711da 0x39a41b38135118a 0x1ac0ab8829000a 0x19c25c88e080cf))) (q (q (w 0x1446288ed114e 0x1a7c34c8c9a80cf 0x9fc68488f30812 0x335c22786c103c2) (w 0x22dc4908d051a26 0x242c015882906f2 0x1ac00288c5161a 0x19e033842111da)) (q (w 0x29ba000c31d0001 0xcc2058c0c9094e 0x7541b44139800a 0x1ac03388d1095a) (w 0x19c09c88b680cf 0x1ae74b869a80cf 0x8209cc2b91001 0x39a049c09d0126)))) (q (q (q (w 0x1b4a04ec067000a 0x1c1403382af0692 0x274502815780ce 0x6fe025802082f3) (w 0x340bc847f1145 0xe54118420580ce 0x19b403387050df2 0x16745e6807e844f)) (q (w 0x8c6269801480ff 0x8ee04e867102ad 0x233421386e111ad 0x55c1fa807f0476) (w 0x1fe102809d00ce 0x206a11dc3811089 0x55c23f88a1044e 0x51465e422780ce))) (q (q (w 0x8140338705044e 0x2740ab823b00fe 0x2742ce8bcd028b 0x19045ab889e840b) (w 0x2ac46442278646 0x512055c2271142 0x1fc10280ab04f6 0xa5a03fc06702ae)) (q (w 0xac74084371166 0x1fe04e815700fe 0x5e445c847f1151 0x274015806700fe) (w 0x14343828d0880ff 0x154c485813506f2 0x19c006880704a6 0x12e409c409d80fe)))))))) (q (q (q (q (q (q (q (w 0x27604e800500fe 0x10f2035c70500d5 0x27603f8067013a 0x19c03f806b101d) (w 0x11fc3fe409d813a 0x1ac033807f0157 0x19c21e8067013a 0x1fc09c802b00fe)) (q (w 0x164c07a4005800a 0x202411b406798ae 0x1fe06e88b880d7 0x13e424680550065) (w 0x22b45ae83bf142a 0x284c0b880fd022a 0x1431186a10102 0x18540d686168067))) (q (q (w 0x45465b88b8813b 0x2d4424140f581fa 0x51612c84848273 0x19a0abc003081d) (w 0x2c3423840678976 0x234c06e88c682f3 0x8dc46540dd9172 0xc4451980d0835b)) (q (w 0x23242ef85f103e6 0x1bdc03286250cce 0xde416989810c52 0x8dc48589c30746) (w 0x1960d68353046a 0x2d6c28780e51109 0x14d438480cf099a 0x260437a40d189d2)))) (q (q (q (w 0x1c2448583a306f2 0x1940bc8353046a 0x1fbc03481ae80cb 0x307a072c98b02e6) (w 0xbac1f383ed0d3a 0x6bc034803b085a 0x29841df876f0fde 0x234c021875f01ca)) (q (w 0x8d41a9842109d2 0x238c06e88c709ee 0x65446e403b8842 0x1c2406881891172) (w 0xec4718235118e 0x107c1fb842100ca 0x237c11b403b800a 0x3960bc88ca80cb))) (q (q (w 0xfb4575406580ca 0xefc1288a150442 0x19b43af802d03e6 0xea411b41798102) (w 0x19401d803302f2 0x62605488bc8067 0x2044118a5101b5 0xeac05487090b82)) (q (w 0x62206dc3f702f2 0x19401980db0616 0x2a446e40338076 0xec01988e302f2) (w 0x19a019c005083e 0x9645cf403b80fa 0x19e0a289c280cb 0x1f645d830b0c61))))) (q (q (q (q (w 0x19e01983f700cd 0x106c1fc811300b1 0x2a63a9877b0e32 0x1dec38c83f900b1) (w 0x3954241849100b3 0xebc1da83a1073a 0x36e0808111022a 0x194054c0a90ead)) (q (w 0x4541fb80db06f6 0x19c33481010222 0x119c30b40678066 0x1c6415982b70e82) (w 0x141c0a588130766 0x5cc0378077090a 0x23a40198ce702da 0xe6c054406f80ce))) (q (q (w 0x1de1da83af056a 0x2fcc46e866d0591 0x2d7417881ef077e 0x20ac021803b0fde) (w 0xac4463803b89d2 0x1dc1bd83110152 0x170406e811501fa 0xeac08881010842)) (q (w 0xbac19f407791d2 0x20ac46e822d027e 0x2eb417a88c70076 0xed41cc828f0626) (w 0x1dc1bf80df057e 0xeac21085c101ba 0xee08a80fd11d2 0xec46980f5118d)))) (q (q (q (w 0xee019806700de 0xcc01d8a990061 0x16201dca130063 0x2044b8875714ca) (w 0x1660808111022a 0x38a2033c37b0bd9 0x164037c1f505b6 0x20406583f700ce)) (q (w 0x1644b88c1280cf 0x16608081110102 0x44402c837b0a11 0xec037806711d2) (w 0x1e22018c0310066 0x2e745a58c1104fa 0xee07c80208067 0xc402cc06b101d))) (q (q (w 0x2ce462885ee80cf 0x201471983c50d6e 0x1c2406887ff053e 0x1ae11a80310842) (w 0x1ac037c0671005 0x200401888070062 0x8dc401406b8062 0x203c4048cb700ef)) (q (w 0x1ac07e80311002 0xf1402d82fa8197 0x21dc14f8709100a 0x32c3ff8025023e) (w 0x200403588070842 0x16e01880870062 0x1ae407880900ed 0x14d407840878062)))))) (q (q (q (q (q (w 0x32e65b80cf16b6 0x21e02d860d010e 0xc43ef829302f5 0xfe438c835c81a3) (w 0x16f459c80e30856 0x1be414c83790762 0xf1465886670ef2 0x20142f081bb022e)) (q (w 0x1c2406887f107c6 0x21c3ff80251006 0x200440788090842 0x1da043c05b0062) (w 0x16c30688090196 0x1de0188801101e 0xf8c40281ff1965 0x200c38480d10fe2))) (q (q (w 0x108403b87ff004a 0x16c04380311002 0x16e018800502ae 0xb203bc19d0e41) (w 0x18b43af866d04c6 0x32da016c7090bca 0x201412587ff15a2 0x16c0188709005a)) (q (w 0xc4403803100de 0x1f4c2c98b1880df 0xde41d18a7f0e02 0x19b463086f90db6) (w 0x388406888050fe2 0x200c38480cb0ffe 0x203c037860d00ce 0xc4400803100b6)))) (q (q (q (w 0xc6002803102ae 0x5ca02dc0b31049 0x2f12033c16d009a 0x2de40a4816d01fa) (w 0x33c0cb889a80df 0x18a2043c89f1036 0xde411a86951302 0x21c1a9890b0746)) (q (w 0x1a3413040878756 0x2ce38481b71b92 0xb4c1bc86290d59 0x5437289c31216) (w 0x135438489a30166 0x227440f88bb046a 0x8dc02d8353010e 0x18a2043c0310756))) (q (q (w 0x1a5435f882b04c2 0x8d402e82ff066a 0x238c1a988a90816 0x1760188087118e) (w 0x172043cb3b0999 0x176002841f07ee 0xfdc1d5823700b5 0xc4043889e80b7)) (q (w 0x14e029824c810f 0x21e1fb8237010d 0x4545a88067052d 0xc4043889b00cf) (w 0x352043c3f700ba 0x14f42e640b3833a 0x207445687e30197 0x34658b8248819f))))) (q (q (q (q (w 0x35626a87090259 0x17c28b80d1019d 0x36e03783f70756 0x29fc0b88053052d) (w 0x404067807b05c2 0xeac15680db022a 0x17402d808700de 0x34d4067405387ee)) (q (w 0x237202dc3a3198e 0xd6c13080b307ca 0x20ac5c08637077e 0x5cc0a480690756) (w 0x45402f83f702da 0x238c454806f1172 0xc436680530486 0x28aa029c00500ba))) (q (q (w 0x14e029805d06fe 0x152402f80d50fc9 0x198446083ab103e 0xaac68980210096) (w 0x23041d5881f0a92 0x1bc03388aa80df 0x1bf402e81e51176 0x16a408288c10062)) (q (w 0x231a02ec00500a6 0x14c2d4805d020a 0x344c0f14053800a 0x176274853719ae) (w 0x20ac02e81971171 0xfdc15688a90756 0x6e4460405d8062 0x21e115800480df)))) (q (q (q (w 0x17415680b383a2 0xc9446181ce80bb 0x1d2067c4e90a6e 0x20ac06788b9022a) (w 0x183447488a90756 0x17412182ad0166 0x14c01880050d9a 0x2140668a4080bb)) (q (w 0x3a41aa4075822a 0x1d04386877b076e 0x1d608a80750e76 0x454028835f15f9) (w 0x88c1d0851c810b 0x1cc0d140b38d06 0x1a041ff407382e6 0x1ca066c09d1af2))) (q (q (w 0xfdc28b874f0eb6 0x2e9c3be861880e7 0x1ae417c871900a2 0x1c5c39d80730392) (w 0x339c28b83f70eae 0x1d5c3c280cc80e7 0x2322066c74f0e8e 0x22ba067c89f034a)) (q (w 0x3f40678cb70bf2 0x13c57e40cf80e6 0x3345ea805102de 0x14541fb85171d2a) (w 0x3ab42f8404f8bc2 0x34cc188877b17e6 0x13c088890b0bc2 0x14c02e83f7019e))))))) (q (q (q (q (w 0x3a54066404f8062 0x1cc2f0808500a3 0x13c08a80738c7e 0xc428a83f700ca) (w 0xd3c101404f80a6 0x145c02840cf8a92 0x1c3c74140518bc2 0x25243a3878103c2)) (q (w 0x14407e84970a1a 0x8402580cf117a 0x152468982ab0126 0x227458688ab103e) (w 0x2a74002862300de 0x194039405180ca 0x1bc0288003022a 0x14c02e8005009e))) (q (q (w 0x13403a404f8062 0x4540b681730052 0xc9412080208053 0x14dc27488c31042) (w 0x183444f88ad0756 0x226c00f88a080a3 0x16e0a6805a80cb 0x226c032838719d5)) (q (w 0x19c1fb805100b6 0x149c38c405187ee 0x7ec2f08e3f010a 0x19e218889c80b7) (w 0x18c43118a9d0615 0x77a039c00500a2 0x2eb423b843f15de 0x7ec42088610a4e)))) (q (q (w 0x1f2039c0b300e6 0x18fc5a9875700b6 0x1440398003022a 0x13c12180b307ee) (w 0x14029805d0d9a 0x53445c404f8062 0x742028c8a911a6 0x14028805b8456)) (w 0xa3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8449401510561984847912),(1,8120885333),(2,983093),(3,972894629849505844),(4,136901949448244),(5,14295179351),(6,2040039),(8,15504023604),(9,70124671235668553455927336),(10,14631420108),(12,574460400068223070638363279400),(13,119860593524871),(14,69521167628601319081713704),(15,125909182636245),(16,9798992004),(18,7933054824773782511656),(19,129757472858164),(20,3689731660296212512793),(21,712789),(22,1040457423103893545),(23,126458200227942),(24,10201145397),(25,14942434715138039291933),(26,65288930955623952536486021),(29,8560329705974398075012),(32,571997517086073449301658542233),(33,11073994836),(34,124259512541362),(36,69218419471201666581176372),(39,83571406970905),(40,567506335244550197),(41,83569729249305),(43,454910296507867143),(44,10201341976),(45,14362329209),(46,83569393704985),(47,22541666254865),(48,7969822193993922060423),(49,1031422182813761588),(50,8302003217047057236040),(51,963880279540924488),(53,15033630744),(55,14362288235),(59,1040457422635458773),(60,2150175606465101557445500566814724),(63,7933054824775729029173),(65,57430765635211376213024841),(66,3800484189479333208071),(67,117662039392309),(69,6789194542829217570856),(71,84122438541352),(76,84121834528808),(77,125908377215129),(78,272378848977474111987511558184),(79,7932820611758059225128),(81,477434892520071193),(82,110511187370024),(83,7379346223155702169641),(84,17614360240335303074210465605188993028),(85,1121513415404748824),(86,13422567496),(88,4219233946057861170901081140543621),(89,69825900961833),(90,130857253478601),(91,123709420675158),(92,117110606078004),(93,7969700589106730508421),(94,127000036171829),(95,8523084882622097842216),(96,4422080338314117699579800034803847),(98,250089580302844534525828243481),(99,4685936918815998287934),(100,62871743399174749788635270),(101,1013428127148515473),(102,172881056756111740993093978314545616453638),(104,38387305865345959838687257),(105,41209942242894065477437570340572766281),(108,101166210342935),(110,8265096218102500868149),(114,1035897740129468469),(115,16711860310),(117,17248010336),(118,127003861770292),(119,574474001664461021613125083268),(121,64987179291706597158600849),(123,136353669955671),(127,1787976883573596185),(131,8596957448203126874152),(133,3911038539387323523097),(134,64078824508329015894155288),(137,56631627030535),(139,55531041890309),(140,32039928803546089866297350),(144,9150485859658302759006),(145,65289853400911829712044164),(147,84122639949876),(148,117108257235078),(149,32038784929746193150550022),(150,9445746394416664518801),(151,117107988783156),(153,86321931657268),(155,84122639835188),(156,210471871382710722713624977417),(157,117108257234996),(158,86321663090740),(160,117108525670452),(161,117107988668468),(163,7822122130718134927413),(166,123709488275657),(168,127003861893160),(169,1040449724912705576),(170,117661972496408),(171,83571004596248),(173,14610298719827592052777),(174,10268893316),(178,118206560108584),(179,117657945956485),(181,123708548292761),(186,123709353992393),(187,689132665597231156),(188,1040457412903247897),(191,65894427067769522454855813),(204,702645113209921557),(205,15638011944),(207,7748474770410060284051),(208,986374640124461203),(212,1031448024156119193),(213,123709689569425),(216,14227873876),(217,314468809944192610916999831569),(218,1031441972680376372),(219,15101173948),(222,959350843269783592),(223,9798975495),(224,118761551241268),(226,8043627195132965789829),(229,39216871072401284367867794191544655913),(230,88255274414892394825711620),(232,14363033726),(235,127008022667304),(237,574473699912666502617332523185),(240,117112150016204),(242,117656267792470),(243,1153045214162247884),(244,116556756164692),(245,119860929085644),(246,7933032307332046069895),(248,1044958823038132400),(251,70126146975193348694908968),(252,69272722440216),(254,1121513969188143188),(259,8264843990133075779605),(260,130303201681506),(261,95118829191208),(262,125909182636233),(263,90718635196456),(264,125905154768936),(265,123709958062295),(266,125905692565556),(267,125905155432500),(268,774709854475821097),(269,1026915284114505769),(270,67707815860250107672526900),(271,1026915284114505781),(276,8523368657784918974599),(278,11745419304),(279,1013428127350202518),(280,119860794867857),(281,11208286248),(282,15503515688),(283,8523694177),(288,8486470648991214256169),(291,12483674284),(299,65288783381671362860073000),(300,69825900978223),(301,140751783829556),(303,6789194543930004275240),(304,12685000861),(306,8560118003803140194344),(307,1040432680804614184),(308,8597137613633330126980),(309,64987179102553213584441489),(310,69823015288879),(312,4685791280871062825118301246521479),(313,3726625148993387438100),(314,1130504673083703348),(315,12685000756),(316,1013427027636813958),(320,38219686411665389194155528105957163153),(322,71335220521904399715983500),(324,1153045213960413329),(325,1153058956043993140),(326,981902929958609095),(334,2039848),(336,1013430327178879126),(337,463910896545333255),(338,60452047049498874412867609),(339,1013428127551135879),(340,8523395679932774531204),(342,1040481),(348,117658012811350),(349,3020234781),(350,125906698272808),(351,507949),(352,69521167687169557197430824),(353,828759649960509480),(354,7969961797884849471620),(356,129754050429085),(357,569519521424225362647801192489),(363,981897982155915292),(364,7969952819276588195880),(366,1153045214162247887),(367,8523395679382079217814),(369,70126220946839223790018693),(370,97318524297256),(371,11879702568),(373,118207634505854),(374,138004280434860),(375,12483698833),(377,1013420427614298152),(382,1466420),(384,123709958062285),(387,125352446558295),(389,125909182627926),(390,118209245290548),(391,3726625152293264719880),(395,8449410521610939695156),(397,71335146784469900607135796),(398,15638241320),(399,103916265185332),(400,117108995465268),(401,15369674953),(403,846777896961998900),(404,828760198978109492),(405,846774597487591476),(406,846777896022474804),(407,17181294644),(411,136903493492776),(416,12415565864),(417,12416393268),(418,16711622708),(419,12416393256),(421,534855084482626385879606935697),(422,8449568153646620778548),(424,118761551192116),(425,15638257704),(428,69825297096763),(430,1819524075560075308),(433,454903699236659205),(434,572013784035090494),(435,136353804877944),(437,262474421894980843974458245124),(438,9445746395516713418912),(440,486444291267928137),(441,8560118003802200670248),(442,118209849376915),(443,56826302378620841930293300),(450,262461424171356897654241132550),(452,118210721669252),(453,12685107252),(454,896317492863058052),(455,8449401514411684929588),(456,11610259496),(457,12684861492),(466,972895731307487385),(469,58277673279513),(475,14942277077601376845828),(476,959350842195345448),(477,968384434159108228),(478,1116971880948891689),(483,16711868569),(486,65289927250955562099204136),(487,64684910501922991736430617),(488,802215371738732613350342164484),(489,3911092575985983627289),(490,65289853400911829846237224),(491,125358688600164),(492,1008922873287229524),(494,123159664394264),(496,959348643239198744),(499,1026932878649892996),(501,7969930299079226761256),(507,107),(509,68010010160423300296507416),(510,136904567349461),(512,1013428127350202515),(515,1116971880478654505),(522,414377898989232148),(523,6936804518167793008680),(524,84122774044758),(526,17181401140),(537,65289927187891973445066884),(538,968378385838432296),(540,1008892086961569845),(549,8523620411),(555,8560325190828959309989),(556,1153058408301273140),(559,8523364120095532040232),(561,743150570143653961),(564,123159664861280),(565,1031425479670136872),(567,101165338615860),(570,15906586830),(572,7564011833272793464977),(573,118210251923508),(575,16711852233),(576,30528513162007035274182697),(583,56630687965263),(588,6788973832909150150729),(589,8523368657784785150148),(593,954848891366023261),(594,707149264137011326),(596,954847243776589908),(604,69825901289545),(606,7933005276386017091719),(609,10847149437785721061416),(614,123709488275644),(631,1013428127350202503),(636,360328106927792153),(651,3959857172),(658,116556689252439),(661,77379960349980484840226868),(685,1008923972798857302),(690,963886878959804444),(697,1153045214363582679),(699,8265114240752717185174),(701,122608030015634),(703,9445795934013035692182),(714,53332421566493),(724,126458199482470),(726,68010047175509187411091508),(734,55531042119757),(746,8302007728900203085969),(749,127008761307337),(753,1153052362329948220),(755,15436906723),(762,3911092584232320835609),(764,15369773183),(771,1035945576267456614),(777,9261238420729274294334),(785,123159664599136),(791,2040037),(792,125358687854692),(797,846777896961876020),(803,1819524075560017961),(814,118207835963539),(818,262472608100405039658971791377),(821,200118431744044),(828,1044961022799618212),(834,614085967227612881314546647188),(835,1648378493358686254),(836,1648386740299874350),(843,117661972529180),(846,15034212557),(848,123153423269975),(874,8412152194057900466201),(886,123159530176599),(893,959382182840803380),(904,216055242866692),(905,218254266122244),(906,414377898989232157),(908,222652312633348),(909,224851335888900),(911,1567305453124837404),(914,25389360799404313821626372),(916,972894631594500148),(919,103366442385460),(921,136901815468084),(923,101165606936628),(924,136900204724276),(926,3252517),(927,140754200363060),(932,3252519),(934,1153022671556288564),(936,828760199582089268),(937,1783483730447679532),(938,101165137297460),(939,1819512527466643500),(940,1842030525603495980),(943,15504023716),(944,1751958535203831884),(946,101166815035444),(947,972894631594532916),(950,32038784983802034472189980),(955,8486470664937689784454),(957,3318085),(959,125909182521520),(964,1824016129241759820),(966,1783483732595425356),(969,1026922426577354792),(977,123709554950289),(978,1824004580007124998),(979,3318109),(988,968358592548855860),(991,970583075763526675571801653294),(999,1008886589873487968),(1000,118211795427380),(1007,46733808017437),(1017,17181286452),(1018,125909182160948),(1020,140752186482740),(1032,65289927187891973176582196),(1033,6913040431),(1046,954848892909838389),(1049,96217536315444),(1052,125904350126132),(1058,38387305874354258403631129),(1060,8560221590442927595656),(1062,15839486140),(1063,10537345076),(1071,1013400086649143348),(1088,101165607051316),(1092,262461424171356899304313880582),(1095,1117012568181407864),(1099,1116972980930379896),(1114,101166211055668),(1127,1008926177124515936),(1132,968391031027638324),(1139,81918515552281),(1145,16779149373),(1147,7969961794035753451544),(1155,1076464776492998806),(1157,1040444),(1159,138003206545556),(1160,1153051261476184212),(1168,977365239832674376),(1177,977365238222078024),(1186,1153058408100339896),(1193,9150274193224595308596),(1197,32039854985043497118449708),(1202,118761685950612),(1215,69825498636368),(1231,138003005079700),(1235,1013398437112283152),(1237,136901613223960),(1239,65288783381671362859958405),(1249,1040432),(1250,1450111),(1251,4685968450061643268132),(1257,40134926082070),(1265,8523620432),(1271,54431530385428),(1274,828744798835220500),(1282,47833655091225),(1289,40134926082068),(1290,328801260268757017),(1297,1071986469256175665),(1306,127558718603428),(1318,108307600261140),(1321,53332622876701),(1332,8523317296),(1335,62870046267194771252543621),(1337,8523161617),(1338,46732801359901),(1342,109407715909714),(1343,4026867729),(1345,136901614051380),(1346,8523309085),(1352,8523825239),(1358,8523538457),(1361,136904298897592),(1363,1564845),(1365,122060220833945),(1366,118761685827731),(1367,454910296507842580),(1372,109413756452999),(1381,9445746394417134690464),(1385,576949881743031782161312530582),(1388,1040435979876712623),(1393,136904298799288),(1396,9445746394416463446176),(1405,101167016493119),(1406,56631627399206),(1410,1126026365982359730),(1414,8523259933),(1419,8523210793),(1423,1026930674659663941),(1435,490941842641748012),(1437,1548415),(1439,15839232179),(1440,1130522268155822230),(1441,22541934731269),(1442,6510305365),(1448,5704458259),(1449,29140078370836),(1450,8523726907),(1453,123709488275589),(1460,3726625152843020312601),(1462,218258762702873),(1479,486444287844851717),(1488,101167016362044),(1489,77379960255384546129690686),(1490,1153045214564884681),(1493,46731995848709),(1498,1548350),(1500,59380540940356),(1501,119688342092277903646072861),(1513,8523595835),(1520,1819512527466668073),(1529,56631627382820),(1533,1117012568382709880),(1535,140752857825467),(1554,8560262138234951311495),(1555,586853704731496090487578239174),(1557,999917878962102407),(1561,136903493492920),(1566,1067478469435760772),(1570,56631426162767),(1574,88255311515560969450618884),(1579,53332622778385),(1585,16779092193),(1588,454910296508121096),(1590,569520428118590078569229238409),(1606,120410819035284),(1614,972895731307823254),(1624,454917444139032612),(1627,123709488275604),(1628,9445795942809799827632),(1633,8449631216137508806790),(1634,46731190542358),(1635,4161085457),(1643,972894630990553221),(1645,1031444175731146949),(1651,3557138452),(1653,123709488275652),(1678,67103352950413652806238343),(1688,999919528296767638),(1689,1819512527668027438),(1693,15369773244),(1703,16711852185),(1705,51131451678741),(1710,124808865546388),(1711,6510329933),(1730,1013431976379072665),(1737,136904298913976),(1761,217710416355372),(1767,122060287959187),(1781,64987179116064012466552977),(1786,117111478493317),(1798,1819512527667970077),(1805,4685936917166730846270),(1812,328789163828871193),(1821,55528357437448),(1845,454892702174257172),(1846,8264848494286016135264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1e9c3e3871f0d11 0x1d5c3ac809d076e 0x178408b80851026 0x23a41d5802919ce) (w 0xa602881150a2e 0x22a446980cb0fdd 0xa40e8882b00be 0x13dc08a88e90756)) (q (w 0xc402e804f00a2 0x123c2e4402980a6 0x29a4407404f8b36 0x6dc00a40518052) (w 0x1c242b9826105ba 0x1fc41c0805080a7 0x7c416982e700a6 0xc43fe819b0a7a))) (q (q (w 0x2004014806b0052 0xa40ab40518052 0x1f4a028c051000a 0x144086812d14e6) (w 0xc43fe853d029a 0x76a029c029101e 0x2014016877f0c86 0x1ff426a870900a6)) (q (w 0x200c02880310052 0x55c400402d8052 0x1640148005005a 0x2dc23440298052) (w 0xa2018c029005b 0x238a028c03103ae 0x26ba028c05101ca 0xd1c12b84190132)))) (q (q (q (w 0x4c410f40538052 0x23c161818b04be 0x2a9c1818305074e 0xa41a3833d0676) (w 0x14005805080bb 0x2644e2826680d7 0x1ac1a381510952 0x1402880290006)) (q (w 0x564047826480d7 0xd1c11a81510086 0x1ac039c3530052 0x1ae00280510006) (w 0xa40c781bd0325 0x145403585a880eb 0x642035c00500a2 0x4a41a3816108be))) (q (q (w 0x79429d84e90452 0x13dc039407d8052 0x1834035807d00e7 0x1cc2ce80be80fb) (w 0x1f4306806b0052 0x1ac15681d100e7 0x54c012407d8c1a 0x1834035807300fa)) (q (w 0x2c002406b8052 0x1cc0f2808680e7 0x1ce0398029005a 0x8dc03ec0050a4a) (w 0x226a042c00500de 0x1ac2d4807d0972 0x21e00280730056 0x21c1798b0d0ac9))))) (q (q (q (q (w 0x1cc00280850c46 0x231a039c07d0052 0xb403988c1046e 0x2072039c0730052) (w 0xdb203ec8ad02d6 0x21607585731596 0x4c447b83bb0799 0x2940c88169024a)) (q (w 0x21e0b083470a8a 0x8bc4858379036d 0x21c15681611042 0x24e586802900e6) (w 0x77417285ff0115 0x142c09a83a707ce 0x48c1b983030d3a 0xf5400e82331572))) (q (q (w 0x1ddc1608aab193a 0x9429d84e900ea 0x5841a3806b0b82 0x41a012c0730052) (w 0x10d412f8373154e 0x39b416980758466 0x7540c889c30262 0x1ac28a8053003a)) (q (w 0x1cc0148161068e 0x17200ec093004a 0x39b41198373063a 0xa40b08347013e) (w 0x3c03a405d80e6 0x1cc0148161068e 0xce411683a680d7 0xc142788375033e)))) (q (q (q (w 0x97c23188c880eb 0xc740fb40018002 0x2bf4188836a8117 0x22c46485e11962) (w 0x1f3c01180010442 0xebc169806b00ea 0xd1c02e81811386 0x24cc02883f702c2)) (q (w 0xe8c29d88ad0a2a 0x24c01280290a82 0x1d2000c073003a 0x5841a3808f030a) (w 0x7400080730052 0x1c2416e82d68003 0x2c341d78379036e 0x1cc0b082a10746))) (q (q (w 0x9400084390052 0x421c85410126 0x24c01280730052 0x64407e89f48003) (w 0x1cc0148161068e 0x15040ea8052803b 0xa4043802511a6 0x72011c0730a2a)) (q (w 0x29d404788b90a76 0x1cc01482f5060a 0x20ac1c08ba10702 0x5841a380010046) (w 0x1132000c0730052 0x15dc24f81ed04d2 0x29340f6401d8d3a 0x39b42bb84dd115a)))))) (q (q (q (q (q (w 0x3cc1a580fd026a 0x10e466387e704d6 0x401481610746 0x104400a4023855a) (w 0xb1434e8aad0342 0x63414080890552 0xa40e981610176 0x222433688f2804b)) (q (w 0x9cc46486130166 0x1460008b530096 0x144465823f04e1 0x4d47368183115a) (w 0x74c219802501fa 0x10e466387e70176 0xfdc01481610746 0xab4011889f0002))) (q (q (w 0x416a826c8047 0x1d7c62288ca804b 0xa2028c3f3085e 0x357c3324053874a) (w 0x11b4146405d8b92 0x168c2988d310f12 0x34cc5a2805d0b26 0xed41cf839b06fe)) (q (w 0x9ac3f782e10766 0x4029807f1172 0x234c1fb802902c2 0x22e4251871480a7) (w 0x14c415838112ca 0x74615405391a6 0x4c403f83bb0122 0x5842528135024a)))) (q (q (q (w 0x7602988d30052 0x12c1d7839f0709 0xfdc01480010252 0x105202ec38101fa) (w 0xe0402e88b90946 0x14c07e801d1056 0x37200ec02311a6 0xa429d8545055a)) (q (w 0x72a011c01d0a2a 0x74c48583790cda 0x3741d18cc70fce 0x9cc46480290a2a) (w 0x8c4998001115a 0xa400e853b0a8a 0x10446440538a2a 0xa8c12888cb00ae))) (q (q (w 0x242c38c831100e2 0x1f9c0e983f70c8e 0x145406e83a3198e 0x47408480290002) (w 0x24cc2a28053115a 0x7429d80230a2a 0x1c402840418052 0x7cc2c288c912b6)) (q (w 0x2d4c73583c1070a 0xc6420a86b905ee 0x29d408d87df004a 0xe9a028c0010702) (w 0xcec19c86e70472 0x19b4029cb3f0dee 0x39b400082731192 0x14441080fd0052))))) (q (q (q (q (w 0x2d4c012888880af 0xde402b405d8002 0x61c736804b00ba 0x144410804101fa) (w 0x3740118933115a 0xfdc00e853b0a8a 0x7628a802902c2 0x15042ea84790029)) (q (w 0xb22011c02903aa 0x6c1418287090e 0x5c1538d1d0af6 0x71c0e18023014e) (w 0x5ac0144017806a 0xde400b4023803a 0x5840c682a10002 0x5e01481d50a82))) (q (q (w 0x1f8c2408c630fd1 0x184c1d687a30002 0x7542a083a314fe 0x940148161196e) (w 0x740008023002e 0x15042e08084802f 0x74011c02903aa 0x1c245744017802e)) (q (w 0x1741bc82a10036 0x3f40ea854107ee 0x57c00e82a70096 0x5c09281310042) (w 0x29fc00040178052 0x7400b80228037 0x187c30e8678802f 0xa0c19f88230432)))) (q (q (q (w 0x69c1b78c69002a 0x19741f685b718da 0x2ab46e7830509e2 0x254044881b0042) (w 0x6346f5881d00d2 0x5841508001196e 0x8ba011c0290a82 0x30f437b4025836e)) (q (w 0x3c4168ceb0352 0x330c365400f8052 0x373c18284f10b6e 0x12ac6c24035955a) (w 0xf453780c90162 0x9cc4118035028e 0x206c0078129103a 0xa840d58613004a))) (q (q (w 0x8c07e854102c2 0xe8c66389a70faa 0x3e0008b0d0052 0x2a9c41182190cf1) (w 0x2b4c30f8273002a 0xdd440e85b70672 0x373c120830509e2 0x8440d8129155a)) (q (w 0x60c01b80a10112 0x15040b082a10002 0x3a012c0fd0052 0x1f5401180251676) (w 0x2c341d18cc7134e 0x7401480170002 0x1fbc0ec87a28003 0x441583810036))))))) (q (q (q (q (q (q (w 0x5c014801d0a82 0x11a2007c0310003 0x231c000802903ca 0x170400740178002) (w 0x14005800f802e 0xa411b8468802f 0x5c45988b90002 0x6e002800f0006)) (q (w 0xa40338b0d00f9 0x5c2e088b90002 0x76002800f0006 0x7405e84b90c0d) (w 0xc00b88b90002 0x6c2e08005001e 0x6d2002c7d10003 0x3e00080050016))) (q (q (w 0x5e00083930ded 0x2484453870508b1 0x31a00dc00109ee 0x400888e10746) (w 0x6e04d801b1a9e 0xae400d8d4f11d9 0x11a42a681c08037 0x1400780010036)) (q (w 0x5941f0846a801f 0x2c00788010682 0x4bc010401b8002 0xd040b2846b069a) (w 0xcaa00ec00105fa 0x5041c987670d92 0x3640b640238002 0x9dc07e822d075e)))) (q (q (q (w 0xd0415e846b06f2 0x1d7a00dc0010036 0x433680770636 0x194056889e804b) (w 0xa619184f70bd2 0x200a018c00f00b1 0xc60078031003e 0xcc15d8e0d06b9)) (q (w 0x42c4154033962e 0x3f419583790726 0xab402182fd1426 0xa401884f707ee) (w 0x38a201ac0010036 0x7cc2ff84f91446 0xcac1df8cdb0d1e 0xe4c46c884d0592))) (q (q (w 0xde00080630cda 0x2d0c15d8a850151 0x3f407080371042 0x20427b8a1302e2) (w 0x7c0bc88cb11a6 0x232c059800105fa 0xfdc00f817911a6 0x6c0148031006a)) (q (w 0xd648780168053 0xcc509881f01fa 0x2c400801b0016 0x13dc033866d00de) (w 0x1b3401483230ac6 0xa446385c1001e 0xc2c45d401b8016 0x6e00580290036))))) (q (q (q (q (w 0x1aa200fc01f11a1 0x278c09084b105de 0x223c164868f0b4a 0xcac1ef85ff0dce) (w 0x236400b884d062e 0x23b433681410726 0x400d82fd0646 0x171c1b280788053)) (q (w 0x274c2d283a3029e 0xa44148b4302e6 0x239401288ed11c2 0x229c018801d0102) (w 0x6c00f801b0646 0x6444b401d87fa 0x9dc1c5812f05ce 0xaf4235831d069a))) (q (q (w 0x410882fd0682 0x50401a40198036 0x3fc5dd401f8002 0x20a447688e50b3a) (w 0xc8c453866d003e 0x203419185c10ac6 0x6c00e88c5001e 0x1a3c2f1400f8032)) (q (w 0x1b942958cdb098a 0x318c19783790d82 0x234433687091a76 0x3e000801b001e) (w 0x66000838b17fd 0x2002007c62f001d 0x87200dc001036a 0x760008537029a)))) (q (q (q (w 0x28d435f8bb50ded 0x6fc08c40258cda 0x407e8137024e 0xc600080488053) (w 0x82019c02b01cd 0xca201ac08d012e 0x419340378002 0x106000832a807b)) (q (w 0x502024c0010659 0x4093404b8002 0x15e000812e80a3 0xc7a02cc001026d) (w 0x40a1405d8002 0x1a600082fc80c7 0x85a035c0010429 0x41c9406f8002))) (q (q (w 0x1ce000872880e3 0x1cba03ac00112a5 0x439940778002 0x1f600089aa80f3) (w 0x1ce203fc0010e6d 0x439f40858002 0x226000874c810f 0x9da045c0010ea1)) (q (w 0x43b2408f8002 0x24e00083768123 0x1db204ac0010515 0x439240978002) (w 0x26e00086d48133 0x1e4a004c0010011 0x431d409d8002 0x28600087b8813f)))))) (q (q (q (q (q (w 0x1fd2053c0010fe5 0x43fc40a98002 0x2c60008810815b 0x20e2059c00104b5) (w 0x40fc40b78002 0x2f600082748177 0x73205fc001109d 0x442f40c78002)) (q (w 0x32e00087548193 0x2202067c0011065 0x420e40d58002 0x36e000832e81b3) (w 0x313206ec00106a1 0x400840df8002 0x38600088b48023 0x1bea071c0010641))) (q (q (w 0x40bb40e58002 0x3a6000834281cf 0x2a0a075c0010689 0x409940f18002) (w 0x3d6000813a81e7 0x4f2003c001000d 0x42d640f98002 0x41600082108203)) (q (w 0xfea013c001004d 0x407641078002 0x426000820e81db 0x82a085c0010681) (w 0x4062410d8002 0x446000830c818b 0x2e208ac0010579 0x420b40b98002)))) (q (q (q (w 0x466000846e822f 0x59208dc0010721 0x41dc411d8002 0x486000838e823f) (w 0x91a000c00108f5 0x2d43bf8089058e 0x4a044c7090032 0x1a4047822d063a)) (q (w 0x4e08a810b020a 0x3c45c83f707b1 0xe345a08094816b 0x106408c85410222) (w 0x145403480b701d2 0x2d200cc7090032 0x3c45c8b3b1a76 0x12f461281dc812b))) (q (q (w 0x4642a28021071a 0x1a405b80e9017e 0x14c01040b58c86 0x3a420c81190cda) (w 0x242c4018379016e 0x14e28a83f7046e 0x16942258a53012d 0x227c1e08a14820b)) (q (w 0x1aa4257864307da 0x11b446784c90186 0x1a043c640c38026 0x48412380c31196) (w 0x19fc2c985ab109a 0xdf45aa8bd31042 0x2db4068866d06ae 0xb4c16d81050fce))))) (q (q (q (q (w 0x242c4e18cc706f2 0x4458b83f70746 0xf42061c013012a 0xedc38c858709c6) (w 0x31a082c77b0f4a 0x1d4c082873d00da 0x4c2f482db17c2 0x412036c09507ee)) (q (w 0x17a45f0806d044a 0x1b604a83f70026 0xa2029c0c300a5 0x32c45485cb0966) (w 0x3a420c80b50b12 0xfdc40780bb016e 0xa604a851511a6 0x91c17582d1120d))) (q (q (w 0x1364035806f0d52 0x370c3f78357004a 0xb5416d82e100da 0xfdc009806905a6) (w 0x9632184210cda 0xcfc17580f90061 0x93c03d82210fde 0xe0c14a882b04aa)) (q (w 0xecc1da83d30732 0xfdc0348b6d004a 0x2540088bab11c6 0x28c45440258026) (w 0x2541fb8029004a 0x2e8a012c05311a6 0x17e401240298db6 0x834152880e8063)))) (q (q (q (w 0x9404a80a90032 0x32a009c0310026 0xeca00cc0e901e6 0x1324118402582b6) (w 0xac0d8403181ae 0x4c1ee801b001e 0x1ae00780f680a7 0x16c40448e1b1135)) (q (w 0x55445c80e90746 0x44007802b005e 0x3e02980130036 0xfdc54e830b0ab5) (w 0x231a007c00f0026 0x18bc009800f00d6 0x15c0318020801f 0x18c08480368023))) (q (q (w 0x15c0b180ca8027 0x42c08e80130042 0x16ac59b401380d2 0xd6424a84f908e6) (w 0x25c1b183c9171e 0x242c0a7812b0132 0x5c458b8a1307ee 0x4c00dc0811c76)) (q (w 0x1400e8803113e 0xab446488ad1176 0x58400c4005801e 0xdbc08682468033) (w 0x8402880a10092 0x382017c08f022e 0x4442a282df0596 0x2a9c10d404981d2)))))))) (q (q (q (q (q (q (q (w 0x32c047805900ee 0x3c07480010222 0x3a408e802e80a3 0x14440181110002) (w 0x82017c80302c2 0x42c028c0d500fe 0x10940624053823a 0x178457e837d019a)) (q (w 0x232c1d78813057e 0xce411082350732 0x5cc0a4804d01c2 0x14c410820702da) (w 0x23241fb80690216 0x342026c00f02d2 0x2f4c029c3a3057e 0x2bf202cc02f00af))) (q (q (w 0x1c6c122878707fe 0x178408985f316d2 0x2d5434383cb0b7a 0x16cc2d587c10f1a) (w 0x270c5a88b6d00a6 0x164029cb171756 0xbc02688c907ee 0x160078005055a)) (q (w 0x1600288c10ab5 0x82017c0470435 0x1cc06e81e10812 0x154416c8df507d6) (w 0x2ee4100866a809b 0x11241df80df17e6 0x1d243d984c307da 0x1e343b084b10e7a)))) (q (q (q (w 0x357c2e4819b014a 0x126402780670b2a 0xfdc015859d0bc2 0x2fc34b8307068e) (w 0x13e00785150016 0xcec01b81090951 0x16a4076823501ce 0x2c1a38069009e)) (q (w 0xde015851502ae 0x2e40ae80cf011d 0xdc40688b7023e 0x1454e80050056) (w 0x20c1cc8e1a806f 0xde14e8036809f 0x7c01186750435 0xba02cc00f19ae))) (q (q (w 0x7c01185130cea 0xb3c041401f801e 0x3a40348c8d0062 0x236c62b87ed05d2) (w 0x2c45380b9011e 0x34c4bf4023801e 0x23840678ad902fa 0x37d445385130046)) (q (w 0x86c023803f0072 0x2e4071808b011e 0x203403a806901d2 0xac01b859d0016) (w 0x101a011c00f000a 0x544cf84431092 0x19d422b884d002e 0x1122017c05900e2))))) (q (q (q (q (w 0x323426e8bfb14fa 0x86c023803901ca 0x2c2ce802f0063 0x10430683a3001e) (w 0x5a017c06900e2 0xbc34c8441133e 0x2112017c0b300b2 0x21243f6403986f2)) (q (w 0x171c00a84430366 0x1bdc372899f121e 0x167401c867508ae 0x1674018800b11ca) (w 0xc6007800b0c1a 0xfe4cf8441121d 0xfc37b86990de9 0x2c47280390062))) (q (q (w 0xe841ce87528063 0xe40188040807f 0x2c472802f1052 0xdf4012402f80d2) (w 0xaec01f82bb108a 0x12c414802581fe 0xbe00588e5005e 0x323433985db03d5)) (q (w 0x11c07280171aba 0x10431b821b05da 0xc6007806900e2 0x1b042ed86850029) (w 0x19d442680170d7e 0x9200ac0710062 0x54470401791ca 0x12c0b48515005e)))) (q (q (q (w 0x1400580171052 0x542b1801e802b 0x2c00b88290096 0x8c00281690a2a) (w 0x1401581e9006e 0x1c140788944802b 0x7e6a787fc802f 0x5e21080170155)) (q (w 0x201c03e8069009d 0x5c00f8d4f100a 0x5400680050b3a 0x59c10d4017801e) (w 0x145404280cb0116 0x3c075806902d2 0xebc1bc8078803f 0x2405383990436))) (q (q (w 0x1c1400f80630022 0xdc0028017001e 0x19340434009802a 0x145401981fd0e0a) (w 0x260048015000a 0x56007863111b5 0x5e00280090d41 0xcdc44f84b90009)) (q (w 0x36004800d1196 0x346198a05113d 0xf7400b88d101d6 0x1bb400480050a2a) (w 0x1332002c009000a 0x36a004ccb700ba 0x3600287090222 0x4c65b88e700c9)))))) (q (q (q (q (q (w 0x5e2e084f7003a 0x140cd89c503e1 0x7e00788bd003b 0x7c109859300ad) (w 0x22f400288d70a7a 0x96409c401f801e 0xce41cc83b3057e 0x43c0b681730292)) (q (w 0x27408e80511046 0x22bc034801f1142 0x22f40068805002e 0x86a011c00f000a) (w 0x1c4012c0c9038a 0x43c41180a701b2 0x22840118a1301fa 0x18342f38045003e))) (q (q (w 0x201400b88af00d2 0x22f4002800d0e12 0xe242bf401f801e 0x126c31b82e3184e) (w 0x1c2429e84d50816 0x33144114023801e 0x47407080510292 0xbe007809d046a)) (q (w 0x36403880ad0049 0x3f40878823014e 0x8c450802f1426 0x5c457801f11aa) (w 0x3440280050e12 0x364a00bc00f117a 0x3ac551401f81d6 0x145400a83d7004b)))) (q (q (q (w 0x560078005002e 0x24200bc02d1001 0x2d6c67580090712 0x170438480db002e) (w 0x2abc3fe4009800a 0x7cc01080fd0802 0x6dc03b809f007a 0x1459d80690ffe)) (q (w 0x54006810b023a 0xbe0308020805b 0x1438480290de5 0xc638481e68053) (w 0xdc42f78d5313dd 0xc429e87fd078a 0x6dc3f880290cce 0xb4c1bc810709b6))) (q (q (w 0x331c4e1890b0fa6 0x343ff80050746 0x142e08017005a 0x5fa004c009002a) (w 0x2ee40108035077e 0x199c2778401051a 0x1f8c1bc8029036e 0x270c663890b05a6)) (q (w 0x8c45884d50746 0x14f43848573029a 0x15a006c01d000a 0x3400e801780a6) (w 0x8d4582400d87ee 0x13c40b18375017a 0x47408d809f0042 0x7600780690216))))) (q (q (q (q (w 0x226a010c90b06f2 0xde426680170036 0x341fb80051216 0x3601080150012) (w 0x3bc55686c50075 0x14f431b82e30816 0x7cc4e3402189aa 0x1ab403b86670cfe)) (q (w 0x242c16983791972 0x135438483a31386 0x8e085819b000a 0x22aa008c01104f1) (w 0x1c2446080b3002e 0x15e4060402d800a 0x19d45d286f5011a 0x1f9401481750022))) (q (q (w 0x331c16988ab06f2 0xe8c4e180171216 0x1426a87091182 0x1bd2008c023005a) (w 0x3f40b68149017a 0x42c08d8069007a 0x2400287091676 0x5c1e7801a802f)) (q (w 0x540048011113a 0x2bc1dd4009801a 0x1740f880fb050a 0x24417481a70a52) (w 0x19cc06d80d90afe 0x15cc11781b70602 0x3603487090a7a 0x46004834702ad)))) (q (q (q (w 0x1c24379820900ed 0x242c36d86b106f2 0x2400a80051522 0x132008c011002b) (w 0x24440038c3d09aa 0x15341a387090a26 0x2034002800f01ea 0x22dc0158008800f)) (q (w 0x22003c011000e 0x1e0038011953a 0x240ab80e90029 0xef200ac009153a) (w 0x1438483670512 0x1c004880d0a2a 0x7f2003c011002a 0x3ac5518ae30056))) (q (q (w 0x240038515000a 0x231a003c7bf000b 0x26009800b000a 0x23c1d7822d15f5) (w 0x42c034801d06f2 0x2445c8003118e 0x2600288ed000a 0x460028ae311a5)) (q (w 0x38a004c29d0011 0x1440788b90086 0x24005809a8027 0x11fc476400b801e) (w 0x1445480130016 0x22a40a6805a8017 0x3ac0084015800a 0x2c469801511da))))))) (q (q (q (q (w 0x1445c80051152 0x203c502809a8017 0x3c004800501c6 0x14005804311a6) (w 0x16a008c0051172 0x2040b980fd196e 0x23b200ac0050012 0x2c45c8015004a)) (q (w 0x2e00280130022 0x3c002809b11a5 0x13dc00540118012 0x164c52980ba8027) (w 0x1440781610092 0x24a00ac0090016 0x44400c84a3011e 0x203c00a8b1f01d2))) (q (q (w 0xc463801111a6 0x4c00588ed11ba 0xba008c00f000a 0x1fbc0ec81010162) (w 0x40708399198e 0x231c2a080e902c2 0x1400888ed0006 0x11d2000c00b0012)) (q (w 0x1c2458027008a 0x2eac0348b510e22 0x204c08985e10bce 0xc454802111c6) (w 0x14005800911ba 0x343f74007801e 0x6640b6805f0292 0x2c00288a9000e)))) (q (q (w 0x331c25f40078012 0x15438985f50f32 0x38ec0b8830f0206 0xf1450985bd18d2) (w 0x2eac0038b690102 0x442e08001101e 0x23744768003118e 0x14005800911d2)) (q (w 0xf1c4074001801e 0x2400285150136 0x7c4694003801e 0xcc00080050006) (w 0xb0002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h44 h52 h56 h58 h59 h62 h64 h79 h91 h110 h120 h122 h123 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,Z902,(R Z1788 u33 33),Z2586⟩,⟨⟨Z161,Z4043,Z161,Z161⟩,(R u85 Z1061 85),(R u101 Z1934 101),Z2823⟩,⟨Z462,(R u121 Z1271 121),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z604,(R u32 Z1512 32),Z2330,Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,Z1818,Z2639⟩,⟨⟨Z185,Z4106,Z185,Z185⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u120 Z2900 120)⟩,⟨Z481,Z1328,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨Z651,(R u32 Z1562 32),Z2390,Z3743⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3997,(R u65 Z68 65),(R u65 Z68 65)⟩,Z985,Z1858,(R u120 Z2684 120)⟩,⟨⟨Z333,Z4127,Z333,Z333⟩,(R u85 Z1156 85),Z2042,(R u121 Z2940 121)⟩,⟨Z504,(R u91 Z1422 91),Z2256,Z3495⟩,⟨(R Z719 u110 110),Z1723,Z2435,Z3821⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4021,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1037,(R u101 Z1891 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1199 32),(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨(R u91 Z548 91),(R u21 Z1458 21),Z2272,Z3557⟩,⟨Z830,Z1757,(R u57 Z2490 57),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3934,(R u1 Z10 1),(R u1 Z10 1)⟩,Z908,Z1798,(R Z2592 u122 122)⟩,⟨⟨Z172,Z4080,Z172,Z172⟩,(R u85 Z1069 85),(R Z1957 u110 110),(R Z2830 u56 56)⟩,⟨Z469,Z1288,Z2158,(R u126 (R u120 Z3304 120) 126)⟩,⟨Z609,Z1532,Z2342,Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3958,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z957 u27 27),Z1831,(R Z2645 u123 123)⟩,⟨⟨Z191,(R Z4113 u127 127),Z191,Z191⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R u120 Z2908 120)⟩,⟨Z489,(R Z1338 u122 122),Z2207,Z3385⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1608 32),(R u15 Z2395 15),Z3749⟩⟩,⟨⟨⟨Z87,Z4001,Z87,Z87⟩,Z995,Z1867,Z2688⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4133,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1166 85),(R u120 Z2047 120),(R u121 Z2944 121)⟩,⟨Z512,(R u91 Z1429 91),Z2260,Z3501⟩,⟨(R u15 Z736 15),Z1728,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3854⟩⟩,⟨⟨⟨Z141,Z4025,Z141,Z141⟩,Z1041,(R u101 Z1898 101),(R (R Z2774 u56 56) u62 62)⟩,⟨⟨(R u1 Z421 1),(R Z4160 u127 127),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1218 120),(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨Z565,(R u85 Z1478 85),(R u37 Z2278 37),Z3599⟩,⟨(R u21 (R u1 Z849 1) 21),Z1762,Z2541,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,Z1808,Z2610⟩,⟨⟨Z176,Z4088,Z176,Z176⟩,(R u21 Z1078 21),(R u37 Z1961 37),(R Z2858 u127 127)⟩,⟨Z473,Z1305,(R (R Z2168 u110 110) u122 122),Z3319⟩,⟨Z615,(R u126 Z1544 126),(R Z2354 u62 62),Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2676⟩,⟨⟨Z287,Z4117,Z287,Z287⟩,Z1129,Z2011,(R u57 Z2923 57)⟩,⟨Z496,(R u91 Z1372 91),(R Z2221 u123 123),Z3413⟩,⟨Z689,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u15 Z2401 15),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4005,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1873 37),(R u120 Z2692 120)⟩,⟨⟨Z396,Z4138,Z396,Z396⟩,(R u85 Z1170 85),Z2052,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u15 Z519 15),Z1436,Z2264,Z3519⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R Z1735 u33 33),Z2481,Z3872⟩⟩,⟨⟨⟨Z151,Z4031,Z151,Z151⟩,(R u21 Z1048 21),(R u37 Z1907 37),(R u120 Z2792 120)⟩,⟨(R u65 Z440 65),(R u120 Z1227 120),(R u121 Z2106 121),(R u126 (R (R Z3205 u110 110) u122 122) 126)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u85 Z1488 85),(R u37 Z2287 37),Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),Z1771,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,Z930,Z1813,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z181,(R Z4102 u127 127),Z181,Z181⟩,(R u21 Z1085 21),(R u37 Z1971 37),(R u120 Z2896 120)⟩,⟨Z477,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2188,Z3325⟩,⟨(R u15 Z621 15),Z1553,(R u15 Z2386 15),Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3993,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z979 91),Z1850,(R u120 Z2680 120)⟩,⟨⟨Z300,(R Z4123 u127 127),Z300,Z300⟩,(R u21 Z1140 21),Z2026,(R u57 Z2927 57)⟩,⟨Z500,(R (R u91 Z1390 91) u123 123),Z2252,Z3449⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),(R (R Z2431 u79 79) u127 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,(R u37 Z1885 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z403,Z4143,Z403,Z403⟩,(R u32 Z1190 32),(R u120 Z2056 120),(R Z3104 u122 122)⟩,⟨(R u91 Z541 91),(R u21 Z1449 21),Z2268,Z3525⟩,⟨Z821,Z1752,(R Z2485 u110 110),Z3899⟩⟩,⟨⟨⟨Z157,Z4039,Z157,Z157⟩,(R u21 Z1053 21),(R u37 Z1912 37),(R u126 Z2796 126)⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),Z2122,(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,⟨Z596,Z1500,(R u101 Z2316 101),Z3637⟩,⟨Z897,Z1775,Z2574,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,(R Z1791 u33 33),(R Z2588 u122 122)⟩,⟨⟨Z162,Z4044,Z162,Z162⟩,(R u85 Z1062 85),(R u101 Z1937 101),Z2824⟩,⟨Z463,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z605,(R u32 Z1514 32),Z2333,Z3645⟩⟩,⟨⟨⟨Z35,Z3953,Z35,Z35⟩,Z943,Z1819,(R Z2641 u123 123)⟩,⟨⟨Z186,Z4107,Z186,Z186⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u120 Z2905 120)⟩,⟨Z484,Z1331,Z2198,Z3359⟩,⟨Z654,(R u32 (R u15 Z1563 15) 32),(R u15 Z2391 15),Z3745⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3998,(R u65 Z69 65),(R u65 Z69 65)⟩,Z989,Z1859,(R u120 Z2685 120)⟩,⟨⟨Z336,Z4128,Z336,Z336⟩,(R u85 Z1157 85),(R u120 Z2043 120),(R u121 Z2941 121)⟩,⟨Z505,(R u91 Z1423 91),Z2257,Z3496⟩,⟨(R Z720 u110 110),Z1724,Z2437,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4022,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1038,(R u101 Z1894 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z415 1),(R Z4153 u127 127),(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1205 u56 56),(R u57 Z2074 57),(R Z3129 u62 62)⟩,⟨(R u91 Z554 91),(R u21 Z1462 21),Z2274,Z3559⟩,⟨(R u21 (R u1 Z836 1) 21),Z1758,(R Z2511 u33 33),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3935,(R u1 Z15 1),(R u1 Z15 1)⟩,Z920,Z1799,(R Z2593 u122 122)⟩,⟨⟨Z173,Z4082,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),Z1958,(R u120 Z2838 120)⟩,⟨Z470,Z1293,(R (R Z2164 u110 110) u122 122),(R u120 Z3307 120)⟩,⟨Z612,(R u126 Z1533 126),Z2344,Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3960 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z962 u27 27),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2646 u123 123)⟩,⟨⟨(R Z270 u5 5),Z4114,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1111 85),(R u101 Z1999 101),(R u120 Z2909 120)⟩,⟨Z491,(R Z1339 u122 122),(R Z2217 u123 123),Z3388⟩,⟨Z671,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R u15 Z2398 15),Z3756⟩⟩,⟨⟨⟨Z88,Z4002,Z88,Z88⟩,Z1001,Z1868,Z2689⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,(R u85 Z1167 85),Z2048,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u15 Z513 15),(R u91 Z1430 91),Z2261,Z3505⟩,⟨(R u15 Z743 15),Z1729,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3866⟩⟩,⟨⟨⟨Z146,Z4026,Z146,Z146⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R Z429 u137 137),(R Z4161 u127 127),(R Z429 u137 137),(R Z429 u137 137)⟩,Z1220,(R u121 Z2096 121),(R u126 Z3186 126)⟩,⟨Z567,(R u85 Z1481 85),(R u37 Z2281 37),Z3601⟩,⟨(R u85 (R u65 Z862 65) 85),Z1763,Z2551,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,Z1809,Z2613⟩,⟨⟨Z177,Z4090,Z177,Z177⟩,(R u21 Z1080 21),(R u37 Z1962 37),(R u120 Z2887 120)⟩,⟨Z474,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2169 u110 110) u122 122),Z3321⟩,⟨Z616,(R u126 Z1545 126),Z2382,Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u91 Z970 91),Z1846,Z2677⟩,⟨⟨Z288,Z4118,Z288,Z288⟩,(R u21 Z1130 21),Z2016,(R u57 Z2924 57)⟩,⟨Z497,(R u91 Z1373 91),(R Z2222 u123 123),Z3417⟩,⟨Z690,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R u15 Z2402 15),Z3810⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1876 37),Z2693⟩,⟨⟨Z400,(R Z4140 u127 127),Z400,Z400⟩,Z1182,(R u120 Z2053 120),(R (R Z3100 u122 122) u123 123)⟩,⟨Z521,Z1440,Z2265,Z3521⟩,⟨Z814,(R Z1737 u33 33),(R Z2482 u110 110),Z3895⟩⟩,⟨⟨⟨Z152,(R Z4033 u127 127),Z152,Z152⟩,(R u21 Z1049 21),(R u37 Z1908 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨(R u65 Z441 65),(R Z1229 u96 96),(R u121 Z2109 121),(R u126 (R Z3206 u122 122) 126)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u85 Z1490 85),(R u37 Z2290 37),Z3632⟩,⟨Z883,Z1772,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3949,(R u65 Z27 65),(R u65 Z27 65)⟩,Z932,Z1814,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z182,Z4103,Z182,Z182⟩,(R Z1102 u150 150),(R u37 Z1972 37),(R u120 Z2897 120)⟩,⟨Z478,Z1319,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u15 Z622 15),(R u32 (R u15 Z1556 15) 32),Z2387,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3994,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z980 91),Z1852,Z2681⟩,⟨⟨(R u15 Z305 15),Z4124,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1141 21),Z2029,(R u57 Z2928 57)⟩,⟨Z501,(R (R u91 Z1391 91) u123 123),Z2253,Z3488⟩,⟨Z700,(R u101 (R u65 Z1703 65) 101),(R (R Z2432 u79 79) u127 127),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4015 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1026,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z404,Z4145,Z404,Z404⟩,(R u32 Z1193 32),(R u120 Z2057 120),Z3105⟩,⟨Z542,(R u21 Z1452 21),Z2269,Z3546⟩,⟨(R (R Z824 u79 79) u96 96),Z1753,Z2486,Z3900⟩⟩,⟨⟨⟨Z158,Z4040,Z158,Z158⟩,(R u21 Z1057 21),(R u37 Z1913 37),(R u126 Z2797 126)⟩,⟨Z455,(R Z1256 u27 27),Z2124,Z3231⟩,⟨Z597,(R u32 Z1501 32),(R u101 Z2317 101),Z3639⟩,⟨Z898,Z1782,Z2577,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3932,(R u1 Z6 1),(R u1 Z6 1)⟩,Z904,Z1796,(R Z2589 u122 122)⟩,⟨⟨Z163,Z4047,Z163,Z163⟩,(R u85 Z1065 85),(R u101 Z1938 101),Z2826⟩,⟨Z465,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u126 (R u120 Z3301 120) 126)⟩,⟨Z606,Z1517,Z2336,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,Z946,Z1822,(R Z2642 u123 123)⟩,⟨⟨Z187,Z4108,Z187,Z187⟩,(R u85 Z1108 85),(R u101 Z1996 101),(R u120 Z2906 120)⟩,⟨Z486,(R Z1336 u122 122),Z2201,Z3373⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1573 15),(R u15 Z2392 15),Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R u65 Z70 65),(R u65 Z70 65)⟩,Z990,Z1865,(R u120 Z2686 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4130,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1158 85),(R u120 Z2045 120),(R u121 Z2942 121)⟩,⟨Z506,(R u91 Z1424 91),Z2258,Z3498⟩,⟨(R Z722 u110 110),Z1726,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4023,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1039,(R u101 Z1895 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,(R u57 Z2076 57),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u91 Z558 91),(R Z1470 u157 157),Z2275,Z3560⟩,⟨(R u21 (R u1 Z842 1) 21),Z1760,(R u121 Z2516 121),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3937,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z922,Z1800,Z2594⟩,⟨⟨Z174,Z4084,Z174,Z174⟩,Z1076,(R u37 Z1959 37),(R u120 Z2839 120)⟩,⟨Z471,Z1294,(R (R Z2166 u110 110) u122 122),Z3317⟩,⟨Z613,(R u126 Z1536 126),Z2347,Z3665⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3981,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z967 91),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u120 Z2674 120)⟩,⟨⟨Z284,Z4115,Z284,Z284⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R u120 Z2910 120)⟩,⟨Z492,(R Z1340 u122 122),(R Z2219 u123 123),Z3390⟩,⟨Z677,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2399,Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4003,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1010 u28 28) u148 148),Z1869,(R u120 Z2690 120)⟩,⟨⟨Z363,Z4135,Z363,Z363⟩,(R u85 Z1168 85),(R u120 Z2049 120),Z3052⟩,⟨Z516,Z1434,Z2262,Z3506⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1732,Z2470,Z3868⟩⟩,⟨⟨⟨Z149,Z4027,Z149,Z149⟩,(R u21 Z1045 21),Z1905,(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R u65 Z434 65),(R Z4166 u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1221 120),(R u121 Z2100 121),(R u126 Z3188 126)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u85 Z1482 85),(R u37 Z2284 37),Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),Z1765,Z2560,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z927,Z1810,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z178,Z4093,Z178,Z178⟩,(R u21 Z1081 21),(R u37 Z1969 37),(R u120 Z2889 120)⟩,⟨Z475,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2170,Z3322⟩,⟨Z617,(R u126 Z1546 126),Z2383,Z3689⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z971 91),Z1847,(R u120 Z2678 120)⟩,⟨⟨(R Z296 u69 69),Z4119,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1131 21),Z2020,(R u57 Z2925 57)⟩,⟨Z498,(R u91 Z1375 91),Z2250,Z3420⟩,⟨(R (R Z692 u16 16) u142 142),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2409,Z3811⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1879 37),Z2697⟩,⟨⟨Z401,Z4141,Z401,Z401⟩,(R u32 Z1187 32),(R u120 Z2054 120),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u15 Z525 15),(R Z1446 u96 96),Z2266,Z3522⟩,⟨Z816,Z1749,(R Z2483 u110 110),Z3896⟩⟩,⟨⟨⟨Z155,Z4037,Z155,Z155⟩,(R u21 Z1050 21),(R u37 Z1910 37),(R u126 (R u120 Z2794 120) 126)⟩,⟨(R u65 Z443 65),Z1235,Z2112,(R u126 (R (R Z3207 u110 110) u122 122) 126)⟩,⟨Z592,(R u85 Z1493 85),(R Z2299 u173 173),Z3633⟩,⟨Z894,Z1773,(R (R Z2566 u58 58) u178 178),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,Z933,Z1815,Z2630⟩,⟨⟨Z183,Z4104,Z183,Z183⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u120 Z2898 120)⟩,⟨Z479,Z1325,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨(R Z643 u5 5),(R u32 Z1557 32),Z2388,Z3696⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3995,(R u65 Z66 65),(R u65 Z66 65)⟩,Z981,Z1853,Z2682⟩,⟨⟨(R u15 Z308 15),Z4125,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u21 Z1142 21),(R Z2034 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z502,(R (R u91 Z1392 91) u123 123),Z2254,Z3491⟩,⟨Z709,(R u101 (R u65 Z1704 65) 101),(R (R Z2433 u79 79) u127 127),Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4016 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1030,(R u101 Z1889 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z405,(R Z4147 u127 127),Z405,Z405⟩,Z1194,Z2064,(R u57 Z3117 57)⟩,⟨(R u91 Z546 91),(R u21 Z1455 21),Z2270,Z3547⟩,⟨(R (R Z827 u79 79) u96 96),Z1754,(R Z2487 u110 110),Z3901⟩⟩,⟨⟨⟨Z159,Z4041,Z159,Z159⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1914 37),(R u126 Z2799 126)⟩,⟨Z459,(R u121 (R u91 Z1265 91) 121),Z2135,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z598,(R u32 Z1503 32),(R u101 Z2320 101),Z3641⟩,⟨Z899,Z1785,Z2579,Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3933,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,Z1797,(R Z2591 u122 122)⟩,⟨⟨Z164,(R Z4049 u127 127),Z164,Z164⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R Z2829 u56 56)⟩,⟨Z466,(R u121 Z1280 121),Z2152,(R u126 Z3302 126)⟩,⟨Z607,(R Z1525 u62 62),Z2340,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z955,Z1825,(R Z2644 u123 123)⟩,⟨⟨Z190,Z4111,Z190,Z190⟩,(R u85 Z1109 85),(R u101 Z1997 101),(R u120 Z2907 120)⟩,⟨Z488,(R Z1337 u122 122),Z2205,Z3380⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1603 u79 79) u96 96) u127 127),Z2394,Z3747⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4000,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,Z1866,Z2687⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4132 u127 127),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u85 Z1159 85),Z2046,(R u121 Z2943 121)⟩,⟨Z510,(R u91 Z1428 91),Z2259,Z3500⟩,⟨(R Z723 u110 110),Z1727,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3825⟩⟩,⟨⟨⟨Z139,Z4024,Z139,Z139⟩,Z1040,(R u101 Z1896 101),Z2753⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u120 Z1215 120),(R u57 Z2080 57),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R Z560 u79 79),(R u85 Z1475 85),Z2276,Z3598⟩,⟨(R u21 (R u1 Z847 1) 21),Z1761,Z2537,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3939 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,Z1801,Z2606⟩,⟨⟨Z175,Z4086,Z175,Z175⟩,(R u21 Z1077 21),(R u37 Z1960 37),(R u120 Z2842 120)⟩,⟨Z472,Z1296,(R Z2167 u122 122),Z3318⟩,⟨Z614,Z1543,(R Z2353 u62 62),Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3982,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2675⟩,⟨⟨Z286,Z4116,Z286,Z286⟩,Z1128,Z2009,(R u120 Z2911 120)⟩,⟨Z495,(R u91 Z1369 91),(R Z2220 u123 123),Z3412⟩,⟨Z678,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R u15 Z2400 15),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4004,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1870,(R u120 Z2691 120)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z4136,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R u85 Z1169 85),(R u120 Z2051 120),Z3097⟩,⟨(R u15 Z517 15),Z1435,Z2263,Z3517⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1734 u33 33),Z2479,Z3871⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,(R u21 Z1046 21),(R u37 Z1906 37),(R u120 Z2791 120)⟩,⟨(R u65 Z437 65),(R u120 Z1224 120),(R u121 Z2102 121),(R u126 Z3199 126)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1487 85),(R u37 Z2285 37),Z3604⟩,⟨(R u85 (R u65 Z873 65) 85),Z1770,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3917 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,Z1811,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z180,Z4098,Z180,Z180⟩,(R u21 Z1083 21),(R u37 Z1970 37),(R u120 Z2894 120)⟩,⟨Z476,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2181,Z3323⟩,⟨(R u15 Z619 15),(R Z1547 u96 96),Z2385,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3992,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z1849,(R u120 Z2679 120)⟩,⟨⟨(R Z298 u69 69),Z4121,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1133 21),Z2022,(R u57 Z2926 57)⟩,⟨Z499,(R (R u91 Z1389 91) u123 123),Z2251,Z3446⟩,⟨(R (R Z697 u16 16) u142 142),(R u101 (R u65 Z1692 65) 101),Z2413,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1020,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z402,Z4142,Z402,Z402⟩,Z1188,Z2055,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u15 Z530 15),Z1447,Z2267,Z3524⟩,⟨Z818,Z1750,(R Z2484 u110 110),Z3898⟩⟩,⟨⟨⟨Z156,Z4038,Z156,Z156⟩,(R u21 Z1052 21),(R u37 Z1911 37),(R u120 Z2795 120)⟩,⟨(R u65 Z447 65),(R u57 Z1242 57),Z2117,(R u126 (R (R Z3209 u110 110) u122 122) 126)⟩,⟨Z595,Z1496,(R u101 Z2313 101),Z3635⟩,⟨Z896,Z1774,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,Z1817,Z2636⟩,⟨⟨Z184,Z4105,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u120 Z2899 120)⟩,⟨Z480,Z1326,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z650,(R u32 (R u15 Z1561 15) 32),(R u15 Z2389 15),Z3742⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3996,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z982 91),Z1855,Z2683⟩,⟨⟨(R Z323 u5 5),Z4126,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1144 21),(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨Z503,(R (R u91 Z1393 91) u123 123),Z2255,Z3493⟩,⟨Z711,Z1712,(R (R Z2434 u79 79) u127 127),Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4017,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1036,(R u101 Z1890 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z4148,Z406,Z406⟩,(R u32 Z1196 32),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨Z547,(R u21 Z1456 21),Z2271,Z3551⟩,⟨(R (R Z828 u79 79) u96 96),Z1755,Z2488,Z3905⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,(R u85 Z1060 85),(R u101 Z1932 101),Z2806⟩,⟨Z460,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z603,(R u32 Z1511 32),(R Z2325 u110 110),Z3642⟩,⟨Z901,(R Z1787 u33 33),Z2583,Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
