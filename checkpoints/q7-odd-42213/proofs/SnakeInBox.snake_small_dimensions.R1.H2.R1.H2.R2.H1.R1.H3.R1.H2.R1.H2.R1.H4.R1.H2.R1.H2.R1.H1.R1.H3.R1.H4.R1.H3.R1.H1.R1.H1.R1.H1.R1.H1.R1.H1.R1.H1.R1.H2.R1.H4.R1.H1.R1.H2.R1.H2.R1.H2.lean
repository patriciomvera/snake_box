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
private def s2569999 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 6778798116) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 14429659287) (lf 3162467) (lf 14429659287) (lf 14429659287)) (node (lf 11946737814) (lf 12080472116) (lf 11946737814) (lf 11946737814)) (lf 14430150867)) (node (node (lf 4764803079) (lf 2040024) (lf 4764803079) (lf 4764803079)) (node (lf 1368227) (lf 13087473688) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 123159530176596) (lf 1859779) (lf 1859779)) (lf 47834259308566)) (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 1324114368157466630) (lf 10469802012) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 12027736546106405347334) (lf 136904298930377)) (node (node (lf 83417800140907063963435012) (lf 3211591) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187603) (lf 13087604776) (lf 3557187603) (lf 3557187603)) (lf 1786050) (lf 12839352759550854397980))) (node (node (node (lf 1597575) (lf 6913015878) (lf 1597575) (lf 1597575)) (node (lf 1677885448) (lf 3252619) (lf 1677885448) (lf 1677885448)) (node (lf 12416524441) (lf 14362894422) (lf 12416524441) (lf 12416524441)) (lf 8043744303020015894674)) (node (node (lf 11208417415) (lf 3162371) (lf 11208417415) (lf 11208417415)) (node (lf 29140078370853) (lf 123155503644696) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042021381) (lf 136353669906516) (lf 55531042021381) (lf 55531042021381)) (lf 123709622509781)) (node (node (lf 15944596496403) (lf 3227943) (lf 15944596496403) (lf 15944596496403)) (node (lf 2751782949) (lf 12080930868) (lf 2751782949) (lf 2751782949)) (lf 40136939708425) (lf 8265118743802991411352)) (node (node (lf 117110136316053) (lf 3244363) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466515) (lf 123156577386536) (lf 1466515) (lf 1466515)) (lf 5436465223) (lf 15034171606))) (node (node (node (lf 1409359877) (lf 1007723) (lf 1409359877) (lf 1409359877)) (node (lf 7969822186296669536392) (lf 10939924496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614182553) (lf 1597547) (lf 136901614182553) (lf 136901614182553)) (lf 46734747664404)) (node (node (lf 79791760605864921497911300) (lf 3252619) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 136349643374616) (lf 55528894341157) (lf 55528894341157)) (node (lf 109964384813188) (lf 14362173526) (lf 109964384813188) (lf 109964384813188)) (lf 123709622509721)) (node (node (lf 29139004497941) (lf 3244331) (lf 29139004497941) (lf 29139004497941)) (node (lf 101166412497032) (lf 14362632278) (lf 101166412497032) (lf 101166412497032)) (lf 118760746303684) (lf 1794259)) (node (node (lf 47830433718291) (lf 3178833) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557179412) (lf 136350717116456) (lf 3557179412) (lf 3557179412)) (lf 12396576851988690042896) (lf 794704))) (node (node (node (lf 4630683653) (lf 67076786634802) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 85772107743256) (lf 319523) (lf 319523)) (node (lf 12483723420) (lf 13422592072) (lf 12483723420) (lf 12483723420)) (lf 118761551593620)) (node (node (lf 92919001391241) (lf 3350935) (lf 92919001391241) (lf 92919001391241)) (node (lf 98967120789636) (lf 13087506460) (lf 98967120789636) (lf 98967120789636)) (node (lf 56630687899719) (lf 835684) (lf 56630687899719) (lf 56630687899719)) (lf 123709622493337)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 368681) (lf 1335398) (lf 368681) (lf 368681)) (lf 876623) (lf 53332555767885)) (node (node (lf 5838659603) (lf 3178845) (lf 5838659603) (lf 5838659603)) (node (lf 12349489318) (lf 117659824472116) (lf 12349489318) (lf 12349489318)) (lf 6107603027) (lf 13060772241828668530722)))) (node (node (node (node (lf 1335429) (lf 55531914428452) (lf 1335429) (lf 1335429)) (node (lf 1253401) (lf 3309923) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 136351522422836) (lf 12416622761) (lf 12416622761)) (lf 14698586323)) (node (node (lf 2617434119) (lf 2039992) (lf 2617434119) (lf 2617434119)) (node (lf 1466531) (lf 109961363914776) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 14227898452) (lf 1613893) (lf 1613893)) (lf 5839044630)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (node (lf 11342766215) (lf 10469818396) (lf 11342766215) (lf 11342766215)) (lf 117661100425350) (lf 123709622395033)) (node (node (lf 83418980840616371454885892) (lf 3227975) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1378130076700524562) (lf 109962437656616) (lf 1378130076700524562) (lf 1378130076700524562)) (lf 5436448837) (lf 1843419))) (node (node (node (lf 1335443) (lf 6913015846) (lf 1335443) (lf 1335443)) (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622825) (lf 15033983072) (lf 16711622825) (lf 16711622825)) (lf 1744981)) (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 29139809902597) (lf 10201366552) (lf 29139809902597) (lf 29139809902597)) (node (lf 11953868503918762827780) (lf 123159664394326) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 119311441764553)) (node (node (lf 29138736029715) (lf 3309863) (lf 29138736029715) (lf 29138736029715)) (node (lf 22542538801160) (lf 1597603) (lf 22542538801160) (lf 22542538801160)) (lf 44535120437257) (lf 9150593986187843240088)) (node (node (lf 6641530511650192507012) (lf 3260747) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 11275108392) (lf 1482805) (lf 1482805)) (lf 53331750412361) (lf 1843297))) (node (node (node (lf 2483101701) (lf 811091) (lf 2483101701) (lf 2483101701)) (node (lf 88521223381137) (lf 98965710602256) (lf 88521223381137) (lf 88521223381137)) (node (lf 1532085) (lf 16644595832) (lf 1532085) (lf 1532085)) (lf 118761551708356)) (node (node (lf 92919001325703) (lf 3260675) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528894275589) (lf 10940022812) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561454579844) (lf 136353804124246) (lf 116561454579844) (lf 116561454579844)) (lf 119311441666201)) (node (node (lf 46731190542357) (lf 3309867) (lf 46731190542357) (lf 46731190542357)) (node (lf 163834346438690) (lf 15033720928) (lf 163834346438690) (lf 163834346438690)) (lf 118760746303624) (lf 53332555817045)) (node (node (lf 1677910023) (lf 3244369) (lf 1677910023) (lf 1677910023)) (node (lf 29140413874196) (lf 13087703092) (lf 29140413874196) (lf 29140413874196)) (lf 12396644407632502292496) (lf 6510313552))) (node (node (node (lf 4630814725) (lf 1728691) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 10939990040) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 13422649416) (lf 1614019) (lf 1614019)) (lf 1761367)) (node (node (lf 110511187435657) (lf 3178761) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368103) (lf 109961632350236) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 876644) (lf 56630687948871) (lf 56630687948871)) (lf 136903762026697)) (node (node (lf 46731190509573) (lf 3178821) (lf 46731190509573) (lf 46731190509573)) (node (lf 368657) (lf 1335403) (lf 368657) (lf 368657)) (lf 876635) (lf 53332555767837)) (node (node (lf 5838659591) (lf 3277149) (lf 5838659591) (lf 5838659591)) (node (lf 12349489302) (lf 123157382692916) (lf 12349489302) (lf 12349489302)) (lf 6107619411) (lf 15235301538)))) (node (node (node (node (lf 1597573) (lf 6778552356) (lf 1597573) (lf 1597573)) (node (lf 1677901844) (lf 3342691) (lf 1677901844) (lf 1677901844)) (node (lf 12416622745) (lf 13423370312) (lf 12416622745) (lf 12416622745)) (lf 14295916691)) (node (node (lf 4764917767) (lf 16711876792) (lf 4764917767) (lf 4764917767)) (node (lf 1859747) (lf 116558433779736) (lf 1859747) (lf 1859747)) (node (lf 55531042054213) (lf 14227914836) (lf 55531042054213) (lf 55531042054213)) (lf 14430134423)) (node (node (lf 14161207443) (lf 3309861) (lf 14161207443) (lf 14161207443)) (node (lf 92370185240710) (lf 136349911810076) (lf 92370185240710) (lf 92370185240710)) (lf 1646665) (lf 136904298930329)) (node (node (lf 99516071190661) (lf 3342663) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 116559507521576) (lf 1482931) (lf 1482931)) (lf 6241787981) (lf 1843415))) (node (node (node (lf 1597587) (lf 56631426072614) (lf 1597587) (lf 1597587)) (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711622809) (lf 1597540) (lf 16711622809) (lf 16711622809)) (lf 50583239802948)) (node (node (lf 40134926082057) (lf 3195139) (lf 40134926082057) (lf 40134926082057)) (node (lf 55528894308389) (lf 10201382936) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512800755716) (lf 14362116182) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 136903762043093)) (node (node (lf 46730922074131) (lf 3326247) (lf 46730922074131) (lf 46730922074131)) (node (lf 828755251310133384) (lf 13423108168) (lf 828755251310133384) (lf 828755251310133384)) (lf 43985364631620) (lf 9150593986187708924056)) (node (node (lf 1237015) (lf 3293515) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 11275124776) (lf 29140480991253) (lf 29140480991253)) (lf 53331750395977) (lf 6510313552))) (node (node (node (lf 4630585349) (lf 811059) (lf 4630585349) (lf 4630585349)) (node (lf 123705863905425) (lf 13087408144) (lf 123705863905425) (lf 123705863905425)) (node (lf 1532061) (lf 116561655005256) (lf 1532061) (lf 1532061)) (lf 118761551708308)) (node (node (lf 110511187370119) (lf 3293443) (lf 110511187370119) (lf 110511187370119)) (node (lf 88255274414894044026257412) (lf 92369446043676) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 15033204832) (lf 1630279) (lf 1630279)) (lf 136903762043033)) (node (node (lf 29138736029701) (lf 3195187) (lf 29138736029701) (lf 29138736029701)) (node (lf 1523874) (lf 819235) (lf 1523874) (lf 1523874)) (lf 876621) (lf 53332555816989)) (node (node (lf 5838675991) (lf 3293521) (lf 5838675991) (lf 5838675991)) (node (lf 3557064724) (lf 109963242962996) (lf 3557064724) (lf 3557064724)) (lf 1728595) (lf 15101264032))) (node (node (node (lf 13221666949) (lf 15168323762) (lf 13221666949) (lf 13221666949)) (node (lf 811043) (lf 92369177608216) (lf 811043) (lf 811043)) (node (lf 1630403) (lf 136352864600136) (lf 1630403) (lf 1630403)) (lf 5839142982)) (node (node (lf 110512261243017) (lf 3326217) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613383) (lf 116558702215196) (lf 56627600613383) (lf 56627600613383)) (node (lf 56630687883271) (lf 16643981412) (lf 56630687883271) (lf 56630687883271)) (lf 119311307448473)) (node (node (lf 46732801187861) (lf 3260741) (lf 46732801187861) (lf 46732801187861)) (node (lf 335889) (lf 16644333688) (lf 335889) (lf 335889)) (lf 1486246157188972620) (lf 51132995575837)) (node (node (lf 10268893331) (lf 3342685) (lf 10268893331) (lf 10268893331)) (node (lf 101167016493206) (lf 12080414772) (lf 101167016493206) (lf 101167016493206)) (lf 5839151123) (lf 55531981545509)))) (node (node (node (node (lf 1335431) (lf 56631493189671) (lf 1335431) (lf 1335431)) (node (lf 1677901832) (lf 3285391) (lf 1677901832) (lf 1677901832)) (node (lf 16711622837) (lf 14228676692) (lf 16711622837) (lf 16711622837)) (lf 14698602707)) (node (node (lf 4765048839) (lf 207815952908378) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 117657945423896) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 14227955796) (lf 46734143692805) (lf 46734143692805)) (lf 972895731106496662)) (node (node (lf 1220629) (lf 3211559) (lf 1220629) (lf 1220629)) (node (lf 1384489) (lf 11275624488) (lf 1384489) (lf 1384489)) (lf 44535120453701) (lf 136903761928345)) (node (node (lf 117108257235077) (lf 3162443) (lf 117108257235077) (lf 117108257235077)) (node (lf 1532083) (lf 117659019165736) (lf 1532083) (lf 1532083)) (lf 6241755205) (lf 1794263))) (node (node (node (lf 873787397950718084) (lf 876643) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7969714099905612644488) (lf 3309947) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973658265) (lf 1597542) (lf 101716973658265) (lf 101716973658265)) (lf 50583239802900)) (node (node (lf 79791760533807327459983364) (lf 3227907) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 55528088969221) (lf 10201423896) (lf 55528088969221) (lf 55528088969221)) (node (lf 117111478853765) (lf 14362132566) (lf 117111478853765) (lf 117111478853765)) (lf 119311441764505)) (node (node (lf 46732801122323) (lf 3195179) (lf 46732801122323) (lf 46732801122323)) (node (lf 101166412513416) (lf 14228414548) (lf 101166412513416) (lf 101166412513416)) (lf 43985364615176) (lf 8255152219)) (node (node (lf 1677910035) (lf 3342667) (lf 1677910035) (lf 1677910035)) (node (lf 3557179428) (lf 11275165736) (lf 3557179428) (lf 3557179428)) (lf 53331750363153) (lf 794716))) (node (node (node (lf 2483200005) (lf 679987) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 9664495632) (lf 303139) (lf 303139)) (node (lf 1482909) (lf 117661166649416) (lf 1482909) (lf 1482909)) (lf 117112082825364)) (node (node (lf 110511187370117) (lf 3326211) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517145063557) (lf 98966515908636) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834058006599) (lf 15033262176) (lf 47834058006599) (lf 47834058006599)) (lf 123709622493385)) (node (node (lf 46730922074117) (lf 3277107) (lf 46730922074117) (lf 46730922074117)) (node (lf 368677) (lf 1335396) (lf 368677) (lf 368677)) (lf 745551) (lf 51133398294557)) (node (node (lf 47830433718279) (lf 3195219) (lf 47830433718279) (lf 47830433718279)) (node (lf 828761849185206420) (lf 116560312827956) (lf 828761849185206420) (lf 828761849185206420)) (lf 5839167571) (lf 6913040483))) (node (node (node (lf 1543577607) (lf 2039929) (lf 1543577607) (lf 1543577607)) (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 117661971955796) (lf 1728707) (lf 1728707)) (lf 5839142934)) (node (node (lf 1543675923) (lf 3178773) (lf 1543675923) (lf 1543675923)) (node (lf 1324080283297005574) (lf 117658213859356) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12027664488512367419398) (lf 876646) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 136903762026649)) (node (node (lf 46732801122309) (lf 3342661) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 98967321215016) (lf 1466419) (lf 1466419)) (lf 1794243) (lf 12839366271999406604316)) (node (node (lf 10268893319) (lf 3318163) (lf 10268893319) (lf 10268893319)) (node (lf 12349390998) (lf 12080431156) (lf 12349390998) (lf 12349390998)) (lf 12470404365078758055954) (lf 6778798148)))))
set_option maxRecDepth 65536 in
private def p2569999 : Prog := (q (q (q (q (q (q (q (q (w 0x672113c211044d 0x6940f443418272 0x69610d81d10202 0x3ea10dc0590109) (w 0x5dc0cf434381ca 0x65400e8130868b 0x9b200ec1830326 0x34c0ae825304fe)) (q (w 0x41408482de868f 0xb74189800e8693 0xbbe08482ee8627 0xd2e0d981c70665) (w 0xd2c18e81b5062d 0x27c05080cc863b 0xd360bb81908697 0x34a1a7c2170321))) (q (q (w 0x28c07e425384a6 0xec04743518142 0x434083829e8077 0x944144822e811f) (w 0x44c06a43538002 0x45608a80d48227 0x8da1aac0ad0405 0x84c0ff42378472)) (q (w 0xd5e073821c8473 0x63a1acc0e701a9 0x63a1adc1db00ba 0x1d4043435d80b2) (w 0x632016c02d06bf 0x14c15b4361824a 0x8c4117800080a7 0x8c60158086845f)))) (q (q (q (w 0x34a1b1c06d0109 0x944069435386a6 0x9a6134815c84a3 0x14a1b2c05901e5) (w 0x8a4000405380b2 0x76c0f742298456 0xd9e02380848457 0x3ea1b4c0df01e1)) (q (w 0x11c0cb436b81be 0xdbe02e80f086db 0x8021b8c1070445 0x3ce0798373842a) (w 0xdd60d082130411 0x80a1bbc2130419 0x4e40d043798246 0x8de11b800086f7))) (q (q (w 0x8321bec1f70415 0x4740a1437f83ee 0x7ee09081fa8287 0x4ca0c4c11f0311) (w 0x46c09841338236 0x31605080c48263 0x2fa05cc09f0171 0x26406040bf8132)) (q (w 0x26e04d80e28133 0x2d2060c20f03f1 0x57c00e40b5812e 0x38e11a8000803b) (w 0x20fcc22d0001 0x93c06940018466 0x8b612b809a81a7 0x57204dc2550135))))) (q (q (q (q (w 0x9ac0ae423384ce 0x93e136815c846b 0x5fa0aec26f02b9 0xa14060417f84ee) (w 0x95e14180c084ab 0x89a060c2810181 0xa2c1194227851e 0x30614580c08467)) (q (w 0x34a0fcc28d03f1 0xa3404d40d3851a 0x5fe146817e8137 0x98a124c2890491) (w 0xa1c12e42638512 0x6143800084bb 0x9d211ac2870469 0x9fc071426784fe))) (q (q (w 0x93e13f824e81c7 0x8f2126c2590499 0x47c007423d84b2 0x46e08d800e823f) (w 0x3a12cc311001d 0x484007411d823a 0x57e0af800e8243 0x3a135c2e1001d)) (q (w 0xc14007426d861a 0x9d6183800e84df 0x3a13bc309001d 0xa84007427f861e) (w 0xa0e185800e8503 0x3a142c2f3001d 0xae40074287852a 0x360068160801f)))) (q (q (q (w 0x582144c2cb02c1 0x240b04005800a 0x58605281fa8013 0x4820fdc2db04b1) (w 0x27412a4121814a 0x95e04e825684ab 0x9aa060c09d0181 0xb5c1364259858e)) (q (w 0x9b6166826e84d7 0x9da137c2cf04e9 0xb6413f427585a2 0x9fe14d828084ef) (w 0xa12140c2d30505 0xa4414342838592 0x3e159800e850b 0x812079c0ad01e5))) (q (q (w 0x3841a94287815a 0x2400683128517 0x2dc07b428d800a 0xd3c078428f81ca) (w 0xa560e9818c8523 0xb52120c0010481 0x25e04b809d0402 0x81204ec0dd02e1)) (q (w 0x8cc13842058032 0x8dc12f42a182e2 0x80212fc0190256 0x28408942b3841e) (w 0x18e12080628573 0x802106c0250419 0x8c106424183ee 0x4ae0b1812a8047)))))) (q (q (q (q (q (w 0x812106c1f703fd 0x1240f040af815e 0x8d4117827b009a 0x24135404984d2) (w 0x7fa102c005001a 0x2ec0804235841e 0x94e06c82528597 0x34002800904e9)) (q (w 0x5ae0b581f0859b 0xa52098c0050261 0x5b40f9417982f2 0x5a4104416d83b2) (w 0x1140c441f383e2 0x6260e28224808b 0x4b6114825b0259 0x3120e2c3770681))) (q (q (w 0x49410140298052 0x80e0288084818b 0x5ce0b982670495 0x24002800d04dd) (w 0x13c02f823684b7 0x24006827e84cf 0xa2c0784295800a 0xb5604081a68517)) (q (w 0x1960818065051d 0xd0a147c1030685 0xac04442e1820a 0xbce0a381ec8057) (w 0x6220ddc1bb0441 0x5940f04189821a 0xc160db81f483c3 0xc1e0e981d902b9)))) (q (q (q (w 0x4b2184c1f706a9 0x42c111412d812e 0x64413383068617 0x822186c09706c2) (w 0xc460fb830f8272 0xce01980c30199 0x25c114823f00c1 0x2d606b80b480c3)) (q (w 0x502061c1a90325 0x5940f740cd84ca 0x25c11441a983e2 0x604b80008453) (w 0x8da0fcc09703f1 0x25c1174237812e 0x38e04b80e2845f 0x34a11fc09704a1))) (q (q (w 0x25c1a340d3812e 0x94e04b825284a3 0x18a024c0970091 0x25c12f4063812e) (w 0xa2e04b828a84bf 0xcca04bc09704cd 0xa9a133c2b1035e 0x6b613381ad037e)) (q (w 0x6fe18f81b50549 0x8c071824b017d 0x36c1284023807e 0x6b40df424b8542) (w 0x2b407741ad843e 0xcb405682e6837f 0xc4114823a84cf 0x1400482808063))))) (q (q (q (q (w 0x8dc0ae4229801a 0xa8603a80848477 0x3ea030c03f00c1 0x6f40cc431386b2) (w 0x3ea033c12f00ce 0x332014c0f90052 0x60406140cd846e 0x3e61bc81968187)) (q (w 0x712097c1250611 0x84c18741998272 0x4940c841bd8682 0xc2605d837c838b) (w 0xa4602c81250521 0x2f605e813d06fd 0xc3e0388077046d 0xd1e1b7821706b5))) (q (q (w 0xd140ce802500c1 0x8b410c406182ee 0x3241be422d8422 0x1d41a240c98482) (w 0xd56107822c86a7 0x7bc0b481d304d1 0x5dc0f8819d0352 0x26604c80ca86b3)) (q (w 0x2621adc0270195 0x93404c40b5816a 0x89e113821886c3 0x38c12382450169) (w 0x54044424583f2 0x77e0ad81de86ef 0x15c117830106b1 0xd1403880770542)))) (q (q (q (w 0x1de0b481f080e3 0x2c407a4379860e 0xe0602c82a086ff 0x7f404c80dd005d) (w 0x99410c824d047a 0x32406681410082 0x55c0e7819d004a 0x4a41a2835302ee)) (q (w 0x1e411b402f824a 0x50601280cd82ba 0xd4c0a0813b0559 0x4a40ce8167068a) (w 0x5dc0c78191005e 0xd1403682e08283 0x4ec17f41418282 0x940b38141019a))) (q (q (w 0xbc0948345033a 0xbe0bb818f0322 0x86402080010459 0x4a40178211041e) (w 0x5dc0ce80250322 0x92405a402f868a 0x33611982690486 0x954121824d0169)) (q (w 0x1e409640b58182 0x332060c02502ce 0x10405a8219039e 0x4dc0a48139048a) (w 0x940b381770182 0x2d608280fc8083 0x3060e7821901be 0x32c103836104a9))))))) (q (q (q (q (q (q (w 0x2640698246819b 0x33406082510276 0x2ec012806d02ee 0x6c17e80d90196) (w 0x59c1a28041002a 0x8ea00dc177033a 0x642020c127026e 0xaac0bb818f0036)) (q (w 0xbc19d8353005e 0xbe08b82988037 0x8bc1ac40c1853e 0x9c404e81f0819b) (w 0x1dc0e981670466 0x75c0ee823a80ef 0x39405a409d80b6 0x2ec0728100816b))) (q (q (w 0x18400880170196 0x94a069c34500da 0x16c071800106aa 0x674012803f01a6) (w 0x862000c34502ee 0xba02dc211041e 0x3d2017c06d016a 0x49412240b58152)) (q (w 0x4e404c40198032 0x8bc11f40d38292 0x2d407a80250156 0x2ae1a28177033a) (w 0x4dc09c824f04ad 0x2d41278226816b 0x1e405540b5826e 0x3cc19d40ab868a)))) (q (q (q (w 0x77a055c01b0156 0x38c12940d982aa 0x4e40a48018824f 0x17406c81268033) (w 0x9402f809704fa 0x16c11f40d9807e 0x5dc06980a901da 0x17c0fc8247045e)) (q (w 0x4b40aa812680b7 0x9401f805f00b6 0x2b4159825280b7 0x5dc06c818d00b6) (w 0xfc012805f01c6 0xd140bb819d0156 0x3740b2817280b7 0x4400b814f0132))) (q (q (w 0x4180809d00c2 0x4dc09c8019031a 0x25401d401982ee 0xa7c17a82930386) (w 0x6406e800105f6 0xfc036804706a6 0x5dc0ce80250156 0xc1a000c05b068a)) (q (w 0x7c200cc0970676 0x640c8403b828e 0x4dc01281770076 0x64179818c8033) (w 0x38405a401982ee 0x25c0c881770082 0x5dc0e981d9060e 0x640ce403b826e))))) (q (q (q (q (w 0x67200cc177068a 0x6419d817700ee 0xfc02f80cc8083 0x16e0bb819d004a) (w 0xcec02d4077868a 0x5dc0208191068a 0x4b40b181ec8083 0x63c0c6803f00be)) (q (w 0x5dc0ce80250082 0x660008019068a 0x32c05d802f05f9 0xd140308011002e) (w 0x6c00081db06a6 0x6600081ef0032 0x2b4159807701e5 0x182017c0190002))) (q (q (w 0x41a981db015e 0x66017801b0032 0x600c81ef0001 0x1ec0d0802106b5) (w 0x6e03f82808033 0x14141402f80fa 0x3400482768083 0xd4c14e405f800a)) (q (w 0x2402040618002 0x27c07b4041801a 0x3412c40778146 0x40c0304099800a) (w 0x8dc01081a080c3 0x5dc026830f010e 0x1860828060813b 0x27e0e1803d02a5)))) (q (q (q (w 0x14c14c805d053d 0xbf402c82aa80a7 0x27602b809c8153 0xbe05b802f0685) (w 0x3c2055c0750405 0x644094822f01c2 0xc3c1bb8190815f 0x2761bc8177013a)) (q (w 0x76c1a2819d0182 0xa8a05ac17703de 0xd34091814702a2 0x7c40b48307012e) (w 0x62c10f819b0396 0x5dc0ce813503d6 0x2de092803a812f 0x674012809703dd))) (q (q (w 0x25e05a834502ee 0x67404b809d06b9 0x25e0bb80b5068a 0xec09b80b70619) (w 0xb24189403b82ee 0xada04ec06d022e 0x1b41a4809d0686 0x7bc0ed83450002)) (q (w 0x39c165409d812e 0xbac17680d506fa 0xd1403680b5858e 0xd2c18940b78002) (w 0xd62060c109007a 0x16c0608319015e 0x5dc0ce802500da 0x6741a280250076)))))) (q (q (q (q (q (w 0x25c0f7809d02ee 0x1d41544025816e 0xd44189403b868a 0x25e1a2806d00b7) (w 0xd140308075053d 0x43c1a14097812e 0x3dc021801a813b 0x394017809d00ca)) (q (w 0x1b41a1401b821e 0x25c0008349068a 0x41a48312805f 0xbc1a2806d0592) (w 0x9401d402f812e 0x1b416983128077 0xd1400082e90212 0xa52012c0250076))) (q (q (w 0x9402c803b83c6 0x82c1564025805e 0x85406f81010176 0x941a2806d01e2) (w 0x8fa012c353005e 0x42402d402f81b6 0xd140368001016a 0x2404c4025804a)) (q (w 0x37c08480fa8087 0x13402b823680b7 0xbe117802e809b 0x83c05d820b067d) (w 0x941a2806d01fa 0xc04072806100cb 0x37c0324061804a 0x83c0bb82110432)))) (q (q (q (w 0xe041574065804a 0x4012806505de 0xdec17f400180c2 0x41858302804b) (w 0x8740e8804480c3 0x3940cd818b02c2 0xc2c00082dd0626 0x9417a404580c2)) (q (w 0x42c0818302804b 0x712022c001008a 0x2c4128406182ee 0x25e084831280cb) (w 0xd14036800105ba 0x1141c080010562 0x18602c8060808b 0x80204cc01301e9))) (q (q (w 0xb8a04ec1f7015a 0x9b2057c29d038e 0x2c600680050012 0xaaa05ac05901e9) (w 0xab2054c0a90542 0x2a40568241016a 0xbea05ac223021a 0x88404781c100e2)) (q (w 0x1c605a82f50446 0x454162805d01e9 0xc0c19e80ad05ba 0xe04057407180e2) (w 0x1c417882df0442 0x88408681c880e3 0x66c0c5808f8446 0x2be0f58071028a))))) (q (q (q (q (w 0x2a205ac125050d 0x1c405a83350312 0x1d401240a9815e 0x5dc0c4829f028a) (w 0x1c405780a905f6 0x62c0f5808e804b 0xa72047c1450336 0x23c174818900c2)) (q (w 0x1c401282eb05be 0xbc405a833c804b 0x9603880250606 0xca030c10d0449) (w 0x41c01440338212 0xa6185802501ca 0x9601480450049 0xa401282dd0225))) (q (q (w 0xa603b8112804b 0xb0a012c0010049 0x2cc1454045822a 0x3d2038c37f01ea) (w 0x47c0cb407781ae 0x240028131001a 0x5d40cf408f8512 0x2be0dc81f48153)) (q (w 0x2de07a80e104bd 0x3bc07880170045 0xd040d182170426 0x3e200bc1390332) (w 0x462011c1750426 0x3060c1816106ae 0xa24065c1830439 0x7a2066c0a3014a)))) (q (q (q (w 0x66c060c1150182 0x35e06681eb01a7 0x6fa06cc29b0225 0x30206dc0ad06e6) (w 0x10a06fc19b05a6 0x3860f1820501b6 0x38e0db83670329 0x37a073c0cd0225)) (q (w 0x74047401b8036 0x740458096803b 0x50a00ec1b9015e 0x27c03380b90066) (w 0x760cd803b003a 0x23c006811500d5 0x7404181e3000a 0xee08f81928067))) (q (q (w 0x19e169811301bd 0x47a035c0db05d9 0xc44171408b8512 0x34a04bc09d011f) (w 0x3ac04b809f85ae 0x25c19c806b012f 0x23e064808e80d7 0x23c16c811305fd)) (q (w 0x44c17e408f80d6 0x1ac047809785ae 0xfc12f828680d7 0x11c011819f0032) (w 0x2b401281a901e6 0x6416380d28033 0x66035814501d6 0x302011c0cb03d1)))))))) (q (q (q (q (q (q (q (w 0x394011406b8592 0x66c035819b02c2 0x7cc03240198032 0x27a011c1f70482) (w 0xb02032c0eb0032 0x19404b408f822a 0x7ac00cc0670032 0x6fc05b828680cb)) (q (w 0x7540f74097815a 0x5c16c80c0816f 0x19406381eb0336 0x1a4014401781d6) (w 0x31c1a4819b00d6 0x19400b802983d6 0x29c01e80d0802f 0x8e01182410636))) (q (q (w 0x8a034c1eb013d 0x97c0ff40238212 0x1e403d821300e2 0x92c0b481a3033a) (w 0x940348023067e 0x6a40f880eb00ca 0x4aa011c017016e 0x8cc15982350166)) (q (w 0x9ec12e81f703e6 0x16a035c1e104f2 0x73c0cf821900da 0x940fb806b02f6) (w 0x7c40d481ef00ca 0x16c16c804480b7 0x8c075801700d2 0x12200bc0650052)))) (q (q (q (w 0x6a40d1816903aa 0x8e00881f103de 0x7ac0cd829b0181 0x362014c01701d6) (w 0x5c014829f002e 0x8c0be8062802f 0x67c0d180110042 0xa3a011c087010a)) (q (w 0x3ac012802300da 0x5e00b806501ae 0x35c00b82db0225 0x8e04c8088802f) (w 0xa614e80db0555 0xa7a022c0a901c5 0x38416f40298052 0xa4c06d82968093))) (q (q (w 0x254024805b81ba 0x12400c4063815e 0x38401682f480cb 0x64031802900ca) (w 0x25402d406381ce 0x11603a804480b7 0xc14024805b0052 0x6600c806301ce)) (q (w 0x6415480170035 0x44c00e401b802e 0x6e00d8019019a 0xca00bc01700cd) (w 0x5c0668113008a 0x31200bc0190036 0x83419d4019815a 0x83c10481f1028e))))) (q (q (q (q (w 0x26c10c401b867e 0x1340fc817f00aa 0x844118802b007e 0x7c200ec20f02b6) (w 0x9cc05f801d02e2 0x9841328263049a 0x8241058027027e 0xcfc107815502b2)) (q (w 0xcea00dc01b055e 0x79419b401d813a 0xc0200dc3310036 0x7608282ef003a) (w 0x83c07f80bb0415 0xcfc00d801d0102 0x204080401b8662 0x9e092820c803b))) (q (q (w 0xa605180a50439 0xae17b802505f1 0xce00b802504dd 0x2c001800705a2) (w 0xb34012825a807f 0x21c0088084808b 0x13608682228093 0x15601280170641)) (q (w 0x6600c82130389 0xaa020c1e70081 0xca015c2f9002e 0x16e00380030016) (w 0x72031c1810051 0xc13a80a10146 0x7602d80070016 0x87200cc0590031)))) (q (q (q (w 0x1fc13a405b81ca 0x1741a7406580fa 0x104015405d86de 0xa9c02882be8057) (w 0x1bc039822e8083 0x1a60c3821c80cf 0x9d405280a30512 0x2c0018007004a)) (q (w 0x192001c0cd059e 0x47c16a40078102 0x94191400b823a 0x1ae0f182cc80cb) (w 0xcaa032c01700c9 0x194196405580aa 0x1b602682a480cb 0x1be00480050115))) (q (q (w 0x1da021c1e70085 0x394015407380a2 0x1ee075811880f3 0xaa03ec3710055) (w 0xae4015407f8226 0x14e0758052810f 0xd92015c05b0055 0x540098191042e)) (q (w 0x424003808c8027 0xccc0888222800f 0xccc18e8220802b 0x186030833280b7) (w 0x6b4196812f00f9 0xb9c02d808300c2 0x56199832f002a 0x16e0c2818300dd)))))) (q (q (q (q (q (w 0xb9a010c021046d 0xb92021c043002e 0x452030c043004a 0x794173406f858e) (w 0x8ac172406180c2 0xba403782b50086 0x44010404380c2 0x102008c14f029a)) (q (w 0x87c00a82d1022a 0x1f4063826701ea 0x10618580428043 0xe400340218042) (w 0xe608a82be800f 0xa2a030c0b50085 0x224042801f00e6 0xfc03f406f80a2))) (q (q (w 0x1fc0d28028807f 0xa601f81e5010e 0x9d40d9806104d9 0x9d4005826b0066) (w 0x6bc005403f8066 0x9d401f826f00c3 0x1641b140338066 0x1ce00b8274807f)) (q (w 0x46c13a80630265 0x182031c133002e 0xea030c0730006 0x17a01dc0630006) (w 0x7c40a581ff03ee 0x9fc0af826b0112 0x30c140800300c2 0xec0d5826d00c6)))) (q (q (q (w 0x47c1b6801704ea 0x2a00bc0630006 0x57c00b80450366 0xda410e403b8006) (w 0x9fc02c8121023e 0xc00b826f0076 0xee001815f0162 0x69c00b803f04dd)) (q (w 0x57c022811f023a 0x5c04181cd0006 0x87c0f5803b028a 0xfc0198294807f) (w 0x1a019c00302be 0x440b782850126 0x8e40c88047009e 0x3c0b5816d02ba))) (q (q (w 0x494019805d02f2 0x9bc01281fb04d6 0xfc14a803b002e 0x9aa003c00302be) (w 0xec00b826f0522 0xa540d8800a801f 0x1140038281001e 0x1e001815f002e)) (q (w 0x1c14681b50015 0xc0af8017008a 0xa3400c80408017 0xec001815f000e) (w 0x2c13f801704de 0x15c009400784d6 0x3e01e80428017 0x10a008c1090085))))) (q (q (q (q (w 0x4840154013819e 0x1e0038003023e 0x5e028802300dd 0x340048005000d) (w 0x2603a82a2800b 0xd400380e901f5 0x1e0408091006e 0x3611481e700a9)) (q (w 0xc4a00cc36b01e1 0x7600e80110102 0x192011c1e70009 0x8c1978317004e) (w 0x6f418f40278002 0x9c18a83250046 0xae03a8374804f 0x452019c067047d))) (q (q (w 0x2c01940358006 0xa64042808900ee 0x66c00d803500a6 0x79400e800d068e) (w 0x1c02380188017 0x1e0d980110102 0x5c00cc0350579 0x9c00382a5064e)) (q (w 0xc2419640078016 0x3c00080110026 0x2e000832f004e 0x22400f80710659) (w 0x2c15380590436 0x2e00380010662 0xc8c00883090025 0x2c013800f064a)))) (q (q (q (w 0x12c0178030801f 0x1d4150835f0092 0x514193802b027a 0xa940138325063e) (w 0x1e003800b001e 0x2e002807900d1 0x36c003c0070051 0x2c0018347011e)) (q (w 0xe2005c161001a 0xcac00080030456 0x794005c0010016 0x6005800100d6) (w 0x6a419180bd012d 0x1fc0de8001000e 0xc8400083250006 0x60118001063e))) (q (q (w 0x600081e30009 0x5841ab800301a9 0xccc012832900b6 0x5415340038046) (w 0xc0118020800b 0x2e0208002800f 0xaea006c007005a 0x6ec0048203006a)) (q (w 0xc003800d0106 0x1c05580188013 0x1e00380250012 0xc003804d0559) (w 0x6fc10b819c8013 0xaac01180050272 0x2c001804d000e 0x6ec15140098012))))))) (q (w 0x240268003000e 0x1c001806d0006 0x8c0038005004a 0x1ec0b083568007) (w 0xc000803500b6 0x52 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2569999 : (runProg 5 (evenMask 217) (s2569999,get4 s2569999 0) p2569999).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u86 := (R u118 (R u94 (R u85 Z1111 85) 94) 118)
  have u30 := (R u94 Z1500 94)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u101 Z1998 101) 111) 119)
  have u47 := (R u111 Z2382 111)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u127 (R u120 (R u119 Z2837 119) 120) 127)
  have u87 := (R u127 (R u120 (R u119 Z2841 119) 120) 127)
  have u116 := (R u120 (R u119 (R u118 Z2886 118) 119) 120)
  have u104 := (R u120 (R u119 (R u118 Z2888 118) 119) 120)
  have good : Claims4 f s2569999 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R (R Z2563 u52 52) u54 54) u58 58) u178 178),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u91 Z548 91),Z3765,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),Z4044,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,(R u121 Z2093 121)⟩,⟨⟨(R u1 Z92 1),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z3927,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z4115,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z420 1),Z3417,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z3953 u114 114),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,(R Z1788 u33 33),Z2266⟩,⟨⟨Z480,Z3644,Z480,Z480⟩,⟨(R u57 Z1245 57),Z4021,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103) u117 117),(R Z2354 u62 62)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z3854,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1428 91),Z4084,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2112⟩,⟨⟨(R u65 Z128 65),Z3317,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z894,Z3931,Z894,Z894⟩,⟨Z1732,Z4121,Z1732,Z1732⟩,Z2250⟩,⟨⟨Z460,Z3501,Z460,Z460⟩,⟨(R u24 Z990 24),Z3984,(R u24 Z990 24),(R u24 Z990 24)⟩,Z1822,Z2271⟩,⟨⟨Z501,Z3665,Z501,Z501⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4025,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u37 Z1959 37),(R u111 (R (R Z2430 u79 79) u103 103) 111)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 (R u21 Z2720 21) 37),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z615,Z3899,Z615,Z615⟩,⟨Z1440,Z4093,Z1440,Z1440⟩,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨Z164,Z3322,Z164,Z164⟩,⟨Z901,Z3937,Z901,Z901⟩,⟨(R (R Z1761 u102 102) u114 114),Z4127,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z2256⟩,⟨⟨Z471,Z3521,Z471,Z471⟩,⟨(R (R Z1041 u88 88) u116 116),Z3998,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,(R (R Z1865 u104 104) u116 116),(R u111 (R u101 Z2313 101) 111)⟩,⟨⟨Z516,Z3689,Z516,Z516⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z4031,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2034 u56 56),(R (R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3918,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z4106 u114 114),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨Z184,Z3328,Z184,Z184⟩,⟨(R (R Z934 u86 86) u114 114),Z3948,(R (R Z934 u86 86) u114 114),(R (R Z934 u86 86) u114 114)⟩,⟨Z1773,(R (R Z4141 u114 114) u115 115),Z1773,Z1773⟩,Z2262⟩,⟨⟨Z475,Z3613,Z475,Z475⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z4004 u115 115),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,(R u37 Z1880 37),Z2340⟩,⟨⟨(R u15 Z525 15),Z3742,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z4040,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,(R u57 Z2070 57),(R Z2511 u33 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z565,Z3773,Z565,Z565⟩,⟨(R u91 Z1422 91),Z4047,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2096 121)⟩,⟨⟨(R u1 Z102 1),(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z3928,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1712,(R Z4116 u114 114),Z1712,Z1712⟩,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171)⟩,⟨⟨(R u65 Z434 65),Z3488,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z970 91),(R Z3954 u115 115),(R u91 Z970 91),(R u91 Z970 91)⟩,(R (R Z1817 u103 103) u115 115),Z2267⟩,⟨⟨Z484,Z3645,Z484,Z484⟩,⟨(R (R Z1256 u27 27) u29 29),Z4022,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,(R u37 Z1906 37),(R u127 (R u111 Z2411 111) 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z592,Z3866,Z592,Z592⟩,⟨(R u91 Z1429 91),Z4086,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2117⟩,⟨⟨Z158,Z3318,Z158,Z158⟩,⟨Z897,(R Z3932 u114 114),Z897,Z897⟩,⟨(R Z1734 u33 33),Z4124,(R Z1734 u33 33),(R Z1734 u33 33)⟩,Z2251⟩,⟨⟨Z462,Z3505,Z462,Z462⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z3992,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,Z1831,Z2272⟩,⟨⟨Z506,Z3666,Z506,Z506⟩,⟨Z1288,(R Z4026 u114 114),Z1288,Z1288⟩,Z2016,Z2435⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z2926 57),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z814,Z3901,Z814,Z814⟩,⟨(R u126 (R u94 Z1533 94) 126),Z4098,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,(R (R Z2164 u110 110) u122 122)⟩,⟨⟨Z175,Z3323,Z175,Z175⟩,⟨Z903,Z3942,Z903,Z903⟩,⟨(R (R Z1763 u102 102) u114 114),Z4130,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z2258⟩,⟨⟨Z472,Z3524,Z472,Z472⟩,⟨(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29),Z4000,(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29),(R (R (R u21 (R Z1059 u5 5) 21) u23 23) u29 29)⟩,(R (R Z1869 u104 104) u116 116),Z2330⟩,⟨⟨(R u15 Z517 15),Z3691,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z4037,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R Z2035 u56 56),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z2944 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z3921,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z4108,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2170⟩,⟨⟨Z185,Z3351,Z185,Z185⟩,⟨Z936,Z3949,Z936,Z936⟩,⟨Z1782,(R Z4142 u114 114),Z1782,Z1782⟩,Z2263⟩,⟨⟨Z477,Z3632,Z477,Z477⟩,⟨(R u32 (R u24 Z1196 24) 32),Z4007,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,(R u37 Z1885 37),Z2342⟩,⟨⟨(R u15 Z530 15),Z3746,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),Z4041,(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,(R u57 Z2076 57),(R (R (R Z2537 u114 114) u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z3774,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1423 91),Z4080,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2100 121)⟩,⟨⟨(R u1 Z103 1),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z3929,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1726,(R Z4117 u115 115),Z1726,Z1726⟩,(R u111 Z2209 111)⟩,⟨⟨(R u65 Z447 65),Z3495,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z985 u87 87) u115 115),Z3958,(R (R Z985 u87 87) u115 115),(R (R Z985 u87 87) u115 115)⟩,Z1818,Z2268⟩,⟨⟨Z499,Z3651,Z499,Z499⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4023,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u37 Z1907 37),(R u127 (R u111 Z2414 111) 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z612,Z3868,Z612,Z612⟩,⟨(R u91 Z1430 91),(R Z4088 u114 114),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨Z161,Z3319,Z161,Z161⟩,⟨Z898,(R Z3933 u115 115),Z898,Z898⟩,⟨(R Z1735 u33 33),(R Z4125 u114 114),(R Z1735 u33 33),(R Z1735 u33 33)⟩,Z2252⟩,⟨⟨Z463,Z3506,Z463,Z463⟩,⟨(R Z1039 u116 116),Z3994,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2275⟩,⟨⟨Z512,Z3668,Z512,Z512⟩,⟨Z1296,(R Z4027 u115 115),Z1296,Z1296⟩,Z2022,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2927 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z821,Z3905,Z821,Z821⟩,⟨(R u126 (R u94 Z1536 94) 126),Z4103,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,(R (R Z2166 u110 110) u122 122)⟩,⟨⟨Z176,Z3325,Z176,Z176⟩,⟨Z908,Z3943,Z908,Z908⟩,⟨Z1765,(R Z4133 u114 114),Z1765,Z1765⟩,Z2259⟩,⟨⟨Z473,Z3555,Z473,Z473⟩,⟨(R (R (R (R u85 (R Z1075 u69 69) 85) u86 86) u87 87) u117 117),(R Z4001 u114 114),(R (R (R (R u85 (R Z1075 u69 69) 85) u86 86) u87 87) u117 117),(R (R (R (R u85 (R Z1075 u69 69) 85) u86 86) u87 87) u117 117)⟩,(R u37 Z1876 37),Z2333⟩,⟨⟨(R u15 Z519 15),Z3694,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z4038,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2064,(R (R (R Z2487 u104 104) u110 110) u128 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z3922,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z4111,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171)⟩,⟨⟨Z187,Z3359,Z187,Z187⟩,⟨Z946,Z3950,Z946,Z946⟩,⟨Z1785,(R Z4145 u114 114),Z1785,Z1785⟩,Z2264⟩,⟨⟨Z478,Z3637,Z478,Z478⟩,⟨(R u32 (R u24 Z1199 24) 32),Z4012,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2347⟩,⟨⟨(R u91 Z541 91),Z3749,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z4042 u114 114),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u57 Z2080 57),Z2551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z3823,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1424 91),Z4082,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2102 121)⟩,⟨⟨(R u1 Z104 1),(R (R (R Z3129 u29 29) u62 62) u63 63),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z883,Z3930,Z883,Z883⟩,⟨Z1727,Z4118,Z1727,Z1727⟩,(R Z2220 u123 123)⟩,⟨⟨Z459,Z3500,Z459,Z459⟩,⟨Z989,Z3982,Z989,Z989⟩,Z1819,Z2269⟩,⟨⟨Z500,Z3661,Z500,Z500⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4024,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u37 Z1910 37),(R u127 (R u111 Z2420 111) 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u21 Z2719 21) 37),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z613,Z3871,Z613,Z613⟩,⟨Z1434,(R Z4090 u115 115),Z1434,Z1434⟩,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨Z163,Z3321,Z163,Z163⟩,⟨Z899,Z3934,Z899,Z899⟩,⟨Z1753,(R Z4126 u115 115),Z1753,Z1753⟩,Z2253⟩,⟨⟨Z469,Z3519,Z469,Z469⟩,⟨(R (R Z1040 u88 88) u116 116),Z3996,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u37 Z2284 37)⟩,⟨⟨(R u15 Z513 15),Z3670,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z4028,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2029,(R (R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z2928 57),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z3910 u114 114),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z4104,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,(R (R Z2168 u110 110) u122 122)⟩,⟨⟨Z182,Z3327,Z182,Z182⟩,⟨Z923,Z3944,Z923,Z923⟩,⟨Z1770,Z4135,Z1770,Z1770⟩,Z2260⟩,⟨⟨Z474,Z3559,Z474,Z474⟩,⟨(R u24 (R u21 Z1077 21) 24),(R Z4002 u114 114),(R u24 (R u21 Z1077 21) 24),(R u24 (R u21 Z1077 21) 24)⟩,(R u37 Z1879 37),Z2336⟩,⟨⟨Z521,Z3699,Z521,Z521⟩,⟨(R Z1338 u122 122),Z4039,(R Z1338 u122 122),(R Z1338 u122 122)⟩,(R u57 Z2067 57),(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3052,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z3923,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z4114,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171)⟩,⟨⟨(R u1 Z408 1),Z3412,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z957 u23 23) u27 27),Z3951,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1787 u33 33),(R Z4148 u115 115),(R Z1787 u33 33),(R Z1787 u33 33)⟩,Z2265⟩,⟨⟨Z479,Z3641,Z479,Z479⟩,⟨Z1235,Z4017,Z1235,Z1235⟩,(R u101 Z1898 101),(R Z2353 u62 62)⟩,⟨⟨(R u91 Z546 91),Z3756,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z4043 u115 115),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,(R Z2086 u33 33),(R (R (R (R Z2562 u52 52) u54 54) u58 58) u178 178)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2569999 ok2569999)
