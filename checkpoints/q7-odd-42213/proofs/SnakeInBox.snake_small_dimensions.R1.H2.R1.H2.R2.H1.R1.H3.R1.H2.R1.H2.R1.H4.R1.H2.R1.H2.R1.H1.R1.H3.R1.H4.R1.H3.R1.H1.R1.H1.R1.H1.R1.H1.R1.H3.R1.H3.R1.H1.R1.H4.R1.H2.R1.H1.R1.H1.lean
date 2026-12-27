import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2651216 : Store4 := (node (node (node (node (node (lf 57349) (lf 12550856883) (lf 1859683) (lf 1277980)) (node (lf 14161240211) (lf 68723570810925) (lf 139104396091565) (lf 14161240211)) (node (lf 55528894275589) (lf 4765294601) (lf 1121531562716496056) (lf 55528894275589)) (node (lf 4094042157) (lf 981902380739747986) (lf 3178785) (lf 4094042157))) (node (node (lf 11074117765) (lf 1499191) (lf 1062977070778040484) (lf 138550679928886)) (node (lf 14564139145) (lf 4228309039) (lf 131957436039342) (lf 14564139145)) (node (lf 30239724216359) (lf 6241787981) (lf 68727664902236) (lf 30239724216359)) (node (lf 3288719399) (lf 51682885648454) (lf 3195179) (lf 3288719399))) (node (node (lf 2751537157) (lf 12416639145) (lf 9076870068535266164902) (lf 2751537157)) (node (lf 33537319477275) (lf 5704884293) (lf 9445818464107209818288) (lf 33537319477275)) (node (lf 127005875364007) (lf 7449731143) (lf 8188182590) (lf 127005875364007)) (node (lf 16040583343) (lf 8255152219) (lf 3342667) (lf 16040583343))) (node (node (lf 11745239183) (lf 12819325083) (lf 1941613) (lf 11745239183)) (node (lf 122058542678170) (lf 1630279) (lf 1859795) (lf 122058542678170)) (node (lf 6789194545579406164104) (lf 5436465169) (lf 3326211) (lf 6789194545579406164104)) (node (lf 97318390276241) (lf 12839352759550854397980) (lf 3309933) (lf 97318390276241)))) (node (node (node (lf 1106053) (lf 29140480991253) (lf 1876069) (lf 98967321215016)) (node (lf 46732801122323) (lf 103916399665309) (lf 1135039063399170220) (lf 46732801122323)) (node (lf 99517413531813) (lf 4698177544) (lf 8389615707) (lf 99517413531813)) (node (lf 7315234853) (lf 50583239802948) (lf 3326241) (lf 7315234853))) (node (node (lf 2617319431) (lf 34088551858214) (lf 1892455) (lf 1884262)) (node (lf 14497022088) (lf 4228309039) (lf 62129856946225) (lf 14497022088)) (node (lf 56628540153895) (lf 7315628109) (lf 141304224653533) (lf 56628540153895)) (node (lf 3154436111) (lf 999917878962176198) (lf 3326251) (lf 3154436111))) (node (node (lf 9731907717) (lf 136901614280873) (lf 128108608659625) (lf 9731907717)) (node (lf 51131384602653) (lf 5704818693) (lf 1007667) (lf 51131384602653)) (node (lf 1035923583082487942) (lf 4058707078566841466894) (lf 17249042680) (lf 1035923583082487942)) (node (lf 62125695688745) (lf 14967087323) (lf 3277149) (lf 62125695688745))) (node (node (lf 13892968591) (lf 4094124085) (lf 68727060930637) (lf 13892968591)) (node (lf 158331889221648) (lf 5839052807) (lf 16712130791) (lf 158331889221648)) (node (lf 8560118009301034123400) (lf 132505178595473) (lf 3277077) (lf 8560118009301034123400)) (node (lf 1080961229026328744) (lf 139103053766813) (lf 3244399) (lf 1080961229026328744)))) (node (node (node (lf 1409359877) (lf 29140413874196) (lf 59380406698052) (lf 1474612)) (node (lf 46732801122309) (lf 139100905971885) (lf 7584210991) (lf 46732801122309)) (node (lf 125905424130181) (lf 745549) (lf 16980599003) (lf 125905424130181)) (node (lf 15906250925) (lf 121510599237829) (lf 3260709) (lf 15906250925))) (node (node (lf 4765048839) (lf 855785096552530086) (lf 60480052543558) (lf 126459138850916)) (node (lf 1270064576834265106) (lf 4228358193) (lf 62129789599792) (lf 1270064576834265106)) (node (lf 10846928735012546469894) (lf 13758931085) (lf 1153060609606910140) (lf 10846928735012546469894)) (node (lf 4058562945784431820814) (lf 1108007568553951430) (lf 3350935) (lf 4058562945784431820814))) (node (node (lf 95118293082253) (lf 1531963) (lf 136905372803301) (lf 95118293082253)) (node (lf 846764701413228684) (lf 55531042021381) (lf 67076786634802) (lf 846764701413228684)) (node (lf 22542605918217) (lf 14027448463) (lf 3187075) (lf 22542605918217)) (node (lf 7583703085) (lf 9224371956933029675162) (lf 3277151) (lf 7583703085))) (node (node (lf 7674638256168252850312) (lf 68723570860085) (lf 68726792429613) (lf 7674638256168252850312)) (node (lf 10805813393) (lf 12027736550504854511622) (lf 16577781943) (lf 10805813393)) (node (lf 483375) (lf 5704933395) (lf 3211543) (lf 483375)) (node (lf 3557187603) (lf 139103053652125) (lf 3342703) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 103366442524850) (lf 130307766132933) (lf 1490998)) (node (lf 47832446984199) (lf 1135011022429847708) (lf 132507192058063) (lf 47832446984199)) (node (lf 810742502202318980) (lf 1794253) (lf 2072701) (lf 810742502202318980)) (node (lf 12684992653) (lf 120960776315076) (lf 3227943) (lf 12684992653))) (node (node (lf 13356032135) (lf 1107989974220161190) (lf 9076870068535266394310) (lf 136354877866086)) (node (lf 12550627475) (lf 34088887386144) (lf 141303419347121) (lf 12550627475)) (node (lf 96218610196615) (lf 1695823) (lf 8255299679) (lf 96218610196615)) (node (lf 12819226791) (lf 16711885013) (lf 3195211) (lf 12819226791))) (node (node (lf 112711552966797) (lf 4501284810151336230938) (lf 1080992019110461608) (lf 112711552966797)) (node (lf 990895282853224588) (lf 125907840311429) (lf 2023603) (lf 990895282853224588)) (node (lf 26391030841352) (lf 16040845519) (lf 3252619) (lf 26391030841352)) (node (lf 7583703057) (lf 68725718605853) (lf 3309923) (lf 7583703057))) (node (node (lf 1812111379) (lf 4094009373) (lf 139104396091621) (lf 1812111379)) (node (lf 29139809902597) (lf 127008023044231) (lf 141303956185273) (lf 29139809902597)) (node (lf 1532079) (lf 14698586323) (lf 3326231) (lf 1532079)) (node (lf 11289668611578937106450) (lf 1576312102422495310) (lf 100065222246416) (lf 11289668611578937106450))))) (node (node (node (node (lf 155653) (lf 12282388627) (lf 6913040483) (lf 125354795368476)) (node (lf 115460667555987) (lf 68723570810909) (lf 139104127590605) (lf 115460667555987)) (node (lf 10773132750418941878276) (lf 5436399625) (lf 1153058409375531192) (lf 10773132750418941878276)) (node (lf 7315267629) (lf 1744981) (lf 3211553) (lf 7315267629))) (node (node (lf 13221601413) (lf 34638307680295) (lf 1044961022799544484) (lf 1736788)) (node (lf 12349341832) (lf 516151) (lf 131407076245678) (lf 12349341832)) (node (lf 25841275035655) (lf 7315529805) (lf 68727664902204) (lf 25841275035655)) (node (lf 4228259887) (lf 51682885648406) (lf 3244331) (lf 4228259887))) (node (node (lf 2751602697) (lf 136901614297257) (lf 9076870067985174806694) (lf 2751602697)) (node (lf 51131384569883) (lf 6778626117) (lf 9445818463007429755056) (lf 51131384569883)) (node (lf 127005338427527) (lf 5302181903) (lf 8188051518) (lf 127005338427527)) (node (lf 16040452239) (lf 6376087635) (lf 3178833) (lf 16040452239))) (node (node (lf 13892722831) (lf 12550824091) (lf 68727060930661) (lf 13892722831)) (node (lf 122058542678158) (lf 5839118407) (lf 1859763) (lf 122058542678158)) (node (lf 8560118009301034123428) (lf 7583965261) (lf 3350935) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 12839492372788972978204) (lf 3342701) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 33538661720085) (lf 59930162520101) (lf 1376296)) (node (lf 29139004465157) (lf 139100906021045) (lf 1957999) (lf 29139004465157)) (node (lf 125905692598437) (lf 5369282568) (lf 8389615675) (lf 125905692598437)) (node (lf 7315365933) (lf 50583239802900) (lf 3178789) (lf 7315365933))) (node (node (lf 4764803079) (lf 34088551858198) (lf 61029808365607) (lf 1966192)) (node (lf 118759605141640) (lf 12819325111) (lf 62129722499121) (lf 118759605141640)) (node (lf 56627600613383) (lf 14027432133) (lf 141304224653501) (lf 56627600613383)) (node (lf 7449468967) (lf 1108007568621101266) (lf 3195187) (lf 7449468967))) (node (node (lf 11342520453) (lf 16711622837) (lf 136905372803303) (lf 11342520453)) (node (lf 51131384569877) (lf 6778560517) (lf 811091) (lf 51131384569877)) (node (lf 1035927981531652230) (lf 14027448519) (lf 17249042672) (lf 1035927981531652230)) (node (lf 7583703087) (lf 14967070875) (lf 3293533) (lf 7583703087))) (node (node (lf 1187857) (lf 4094124061) (lf 68727060930605) (lf 1187857)) (node (lf 1319069) (lf 6912794631) (lf 16712130775) (lf 1319069)) (node (lf 8560118009301034107016) (lf 132505178579089) (lf 3293461) (lf 8560118009301034107016)) (node (lf 1466419) (lf 139103053717709) (lf 3260783) (lf 1466419)))) (node (node (node (lf 4630585349) (lf 32988905898004) (lf 59380406698020) (lf 136351522422836)) (node (lf 10182836931262867980292) (lf 139100905971869) (lf 7449927759) (lf 10182836931262867980292)) (node (lf 125906229502117) (lf 745551) (lf 16980598971) (lf 125906229502117)) (node (lf 12684992677) (lf 120960776315090) (lf 3309861) (lf 12684992677))) (node (node (lf 9597689991) (lf 1107989974287311026) (lf 60480052543526) (lf 131956697071716)) (node (lf 10537361555) (lf 4228259873) (lf 62129655382064) (lf 10537361555)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 1153060609606779068) (lf 10847144907794660253702)) (node (lf 11879702695) (lf 136903762043093) (lf 3227973) (lf 11879702695))) (node (node (lf 112710479126669) (lf 4228358203) (lf 132506789388457) (lf 112710479126669)) (node (lf 990879889489084556) (lf 11953940565911115702276) (lf 2056439) (lf 990879889489084556)) (node (lf 26940786663433) (lf 14966972615) (lf 3195139) (lf 26940786663433)) (node (lf 3288670225) (lf 1810525) (lf 3318163) (lf 3288670225))) (node (node (lf 7674638256168252833928) (lf 4094074925) (lf 13429734148748914294828) (lf 7674638256168252833928)) (node (lf 1351717) (lf 127008023109831) (lf 16577650871) (lf 1351717)) (node (lf 163831125229612) (lf 6107619411) (lf 3227927) (lf 163831125229612)) (node (lf 3959873587) (lf 1826911) (lf 3252619) (lf 3959873587)))) (node (node (node (lf 9463472261) (lf 101167217918116) (lf 128108474179749) (lf 125356540198966)) (node (lf 1252030384766599174) (lf 1564735) (lf 132507192058031) (lf 1252030384766599174)) (node (lf 1026915284316102788) (lf 14631420108) (lf 68727732019293) (lf 1026915284316102788)) (node (lf 15906349229) (lf 1761367) (lf 3309863) (lf 15906349229))) (node (node (lf 891803995215036551) (lf 101717107974313) (lf 9076870068535266394278) (lf 138553901154406)) (node (lf 981886983818403986) (lf 4161142816) (lf 141303419314385) (lf 981886983818403986)) (node (lf 127005338443943) (lf 6376005711) (lf 8255168575) (lf 127005338443943)) (node (lf 11745419407) (lf 136354006221012) (lf 3244363) (lf 11745419407))) (node (node (lf 918828891648401540) (lf 12819341499) (lf 1117020816129425576) (lf 918828891648401540)) (node (lf 14966841499) (lf 125908377182341) (lf 2056419) (lf 14966841499)) (node (lf 26391030824968) (lf 16040714383) (lf 3260675) (lf 26391030824968)) (node (lf 97318524493969) (lf 68725718556749) (lf 3342691) (lf 97318524493969))) (node (node (lf 3422724115) (lf 8389107757) (lf 132507057823949) (lf 3422724115)) (node (lf 55528894308389) (lf 117661570228358) (lf 1153058410315186392) (lf 55528894308389)) (node (lf 12483674284) (lf 14295916691) (lf 3195163) (lf 12483674284)) (node (lf 12282405043) (lf 14967070935) (lf 1179664) (lf 12282405043))))) (node (node (node (node (lf 155655) (lf 837769598330101906) (lf 194620404039779) (lf 126454307012636)) (node (lf 29139004465171) (lf 68723570745373) (lf 139104127590573) (lf 29139004465171)) (node (lf 10773348923201055662084) (lf 5436383241) (lf 2056315) (lf 10773348923201055662084)) (node (lf 4094009381) (lf 51132995624981) (lf 3244321) (lf 4094009381))) (node (node (lf 13221798021) (lf 30239992635415) (lf 1062975421309026468) (lf 1753174)) (node (lf 14496825480) (lf 516143) (lf 1974385) (lf 14496825480)) (node (lf 56628003282983) (lf 6241755205) (lf 68727664771132) (lf 56628003282983)) (node (lf 7449485359) (lf 47834259308566) (lf 3260715) (lf 7449485359))) (node (node (lf 9731907719) (lf 16711622839) (lf 132506789404901) (lf 9731907719)) (node (lf 33537319477269) (lf 5167947781) (lf 1007715) (lf 33537319477269)) (node (lf 127005875298439) (lf 7449862223) (lf 7382745150) (lf 127005875298439)) (node (lf 1450033) (lf 6376087579) (lf 3211601) (lf 1450033))) (node (node (lf 11745222791) (lf 16845856923) (lf 62129722662989) (lf 11745222791)) (node (lf 1318945) (lf 5302181895) (lf 1728691) (lf 1318945)) (node (lf 8560081976655523119240) (lf 7583965201) (lf 3178773) (lf 8560081976655523119240)) (node (lf 132503030833297) (lf 139103053766869) (lf 3162479) (lf 132503030833297)))) (node (node (node (lf 9798992004) (lf 32988906012708) (lf 55531981545509) (lf 136350717116456)) (node (lf 46731190509573) (lf 139100906021021) (lf 7584211047) (lf 46731190509573)) (node (lf 99517145063557) (lf 5369266184) (lf 1007707) (lf 99517145063557)) (node (lf 11879686309) (lf 46734747664404) (lf 3195173) (lf 11879686309))) (node (node (lf 2617434119) (lf 30239925518358) (lf 56631493189671) (lf 2031736)) (node (lf 118759605141640) (lf 12819292335) (lf 62129789829200) (lf 118759605141640)) (node (lf 56628540203047) (lf 14832738501) (lf 141304224522429) (lf 56628540203047)) (node (lf 4228243471) (lf 1108004270019068102) (lf 3227955) (lf 4228243471))) (node (node (lf 11342585993) (lf 16711622825) (lf 132506789404841) (lf 11342585993)) (node (lf 2213753419977885646860) (lf 55531042086981) (lf 811059) (lf 2213753419977885646860)) (node (lf 1384489) (lf 14966989007) (lf 17249009904) (lf 1384489)) (node (lf 3288703017) (lf 14698569883) (lf 3342685) (lf 3288703017))) (node (node (lf 6493974569610265067656) (lf 8389107771) (lf 62129722466349) (lf 6493974569610265067656)) (node (lf 10805813393) (lf 56630687948871) (lf 16712130743) (lf 10805813393)) (node (lf 385069) (lf 5839167571) (lf 3326229) (lf 385069)) (node (lf 3691421747) (lf 121510330736797) (lf 3285391) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 103916265447589) (lf 55531914428452) (lf 116560447045686)) (node (lf 10182981046450943836164) (lf 139100905906333) (lf 7449927727) (lf 10182981046450943836164)) (node (lf 125905692565637) (lf 181425459019852) (lf 16846119099) (lf 125905692565637)) (node (lf 11611185293) (lf 118761551708356) (lf 3326245) (lf 11611185293))) (node (node (lf 11208302727) (lf 1107986675685277862) (lf 56631426072614) (lf 136354743648356)) (node (lf 12550643867) (lf 4161241136) (lf 141303419363561) (lf 12550643867)) (node (lf 10847144912193109417990) (lf 14832738445) (lf 1139548160517701820) (lf 10847144912193109417990)) (node (lf 12819243183) (lf 14564384981) (lf 3260743) (lf 12819243183))) (node (node (lf 112711552868493) (lf 4094124083) (lf 136904835899561) (lf 112711552868493)) (node (lf 990895282853224602) (lf 125908377247941) (lf 2023651) (lf 990895282853224602)) (node (lf 26391030841380) (lf 16040714439) (lf 3219847) (lf 26391030841380)) (node (lf 7583703081) (lf 68725718605909) (lf 3162467) (lf 7583703081))) (node (node (lf 1204243) (lf 4094074909) (lf 13429788193594314162220) (lf 1204243)) (node (lf 29140078370853) (lf 118211393151111) (lf 2039929) (lf 29140078370853)) (node (lf 1433773) (lf 5839151123) (lf 3277079) (lf 1433773)) (node (lf 3691405331) (lf 6376087639) (lf 3187075) (lf 3691405331)))) (node (node (node (lf 11074084997) (lf 103366241173668) (lf 130307497435301) (lf 126456051843126)) (node (lf 1252047976952643590) (lf 4228341815) (lf 132507191861423) (lf 1252047976952643590)) (node (lf 1026919682631049348) (lf 1679437) (lf 68727731888189) (lf 1026919682631049348)) (node (lf 15906218125) (lf 52232641470487) (lf 3326247) (lf 15906218125))) (node (node (lf 1122313) (lf 12416639157) (lf 8781695141208057757862) (lf 1122313)) (node (lf 1286173) (lf 4026925088) (lf 141303419314353) (lf 1286173)) (node (lf 100616656707719) (lf 7449747535) (lf 7449862207) (lf 100616656707719)) (node (lf 16040452263) (lf 6376104027) (lf 3260747) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 12685107379) (lf 1117024664621465768) (lf 918828892453707908)) (node (lf 104464343318670) (lf 116561924366468) (lf 2056403) (lf 104464343318670)) (node (lf 92919941079177) (lf 1712209) (lf 3293443) (lf 92919941079177)) (node (lf 132503030849705) (lf 51132995575837) (lf 3178861) (lf 132503030849705))) (node (node (lf 3422740499) (lf 8389107741) (lf 132507057823917) (lf 3422740499)) (node (lf 55528088969221) (lf 126457663250566) (lf 1153058410315186360) (lf 55528088969221)) (node (lf 1417261) (lf 14698602707) (lf 3277083) (lf 1417261)) (node (lf 12550840499) (lf 14967038159) (lf 125353990062096) (lf 12550840499))))) (node (node (node (node (lf 141838207991812) (lf 1482805) (lf 15504023779) (lf 131951865233436)) (node (lf 46731190509587) (lf 95509714816837451367415836) (lf 1080994217999302828) (lf 46731190509587)) (node (lf 10773348927599370608644) (lf 5369282628) (lf 1024123) (lf 10773348927599370608644)) (node (lf 3020201997) (lf 51132995510293) (lf 3277089) (lf 3020201997))) (node (node (lf 1543577607) (lf 34638307581975) (lf 1062977070777794724) (lf 1867876)) (node (lf 14497022112) (lf 4228341815) (lf 62129856946257) (lf 14497022112)) (node (lf 30239321546759) (lf 7315497029) (lf 68726725247036) (lf 30239321546759)) (node (lf 4228243495) (lf 51682885550102) (lf 3309867) (lf 4228243495))) (node (node (lf 11342520455) (lf 12416622761) (lf 136904835916005) (lf 11342520455)) (node (lf 51129505521685) (lf 6778691653) (lf 1007699) (lf 51129505521685)) (node (lf 819750800968704134) (lf 7449731087) (lf 141304224751857) (lf 819750800968704134)) (node (lf 3288719401) (lf 4501428942933745877018) (lf 3178845) (lf 3288719401))) (node (node (lf 13892706439) (lf 1548349) (lf 62129722662957) (lf 13892706439)) (node (lf 2214830097) (lf 6912925767) (lf 1126035161941164210) (lf 2214830097)) (node (lf 8560118005452542083208) (lf 12396716465226540220432) (lf 3227925) (lf 8560118005452542083208)) (node (lf 132503030800529) (lf 121510733455517) (lf 3211631) (lf 132503030800529)))) (node (node (node (lf 1089541) (lf 32988906012692) (lf 59930162274341) (lf 100067638165556)) (node (lf 46732801187861) (lf 103915996946589) (lf 7584211023) (lf 46732801187861)) (node (lf 125906229469349) (lf 647245) (lf 1007675) (lf 125906229469349)) (node (lf 12685025453) (lf 50583239688212) (lf 3227941) (lf 12685025453))) (node (node (lf 4764917767) (lf 34088551759894) (lf 61029808136231) (lf 2064508)) (node (lf 1270064574820999186) (lf 105015844192430) (lf 62129789829168) (lf 1270064574820999186)) (node (lf 56628540137479) (lf 15906480325) (lf 1153060609606910172) (lf 56628540137479)) (node (lf 7449600047) (lf 1108007568621101254) (lf 3277117) (lf 7449600047))) (node (node (lf 756683911430455428) (lf 1116994424628740264) (lf 136904835915945) (lf 756683911430455428)) (node (lf 103914386186381) (lf 46734412128261) (lf 679987) (lf 103914386186381)) (node (lf 26940786663461) (lf 16040730831) (lf 3162371) (lf 26940786663461)) (node (lf 62125695672361) (lf 16846119067) (lf 3211615) (lf 62125695672361))) (node (node (lf 7674638256168252850316) (lf 33539064504349) (lf 68726792429645) (lf 7674638256168252850316)) (node (lf 1319057) (lf 56630687883271) (lf 16577781975) (lf 1319057)) (node (lf 483373) (lf 6107603027) (lf 3162391) (lf 483373)) (node (lf 3959857203) (lf 139103053717661) (lf 3309935) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 846777897163571364) (lf 59380406452260) (lf 117659958689846)) (node (lf 47832446984211) (lf 851282596235411612) (lf 13503521126143398363182) (lf 47832446984211)) (node (lf 125906229436549) (lf 1695949) (lf 138555311210682) (lf 125906229436549)) (node (lf 15906218149) (lf 120960574963908) (lf 3211559) (lf 15906218149))) (node (node (lf 13355786375) (lf 1107989974287311014) (lf 60480052314150) (lf 138553766936676)) (node (lf 14698127515) (lf 4161241120) (lf 141303419347177) (lf 14698127515)) (node (lf 100617059377319) (lf 15906480269) (lf 1153060608667254972) (lf 100617059377319)) (node (lf 16040468655) (lf 16711885015) (lf 3162443) (lf 16040468655))) (node (node (lf 95118293049477) (lf 8254906427) (lf 136905372803241) (lf 95118293049477)) (node (lf 990895282651873420) (lf 117111747289221) (lf 2023635) (lf 990895282651873420)) (node (lf 22542538801160) (lf 13893165199) (lf 3227907) (lf 22542538801160)) (node (lf 62125695639569) (lf 51133398294557) (lf 3228003) (lf 62125695639569))) (node (node (lf 1543675923) (lf 8389107765) (lf 13429788191944442740780) (lf 1543675923)) (node (lf 55528357437477) (lf 127007486173319) (lf 141303956185305) (lf 55528357437477)) (node (lf 1532077) (lf 14430150867) (lf 3293463) (lf 1532077)) (node (lf 3959840787) (lf 6376054863) (lf 3219847) (lf 3959840787)))) (node (node (node (lf 13221568645) (lf 103366442524836) (lf 1062977070778040516) (lf 131953610063926)) (node (lf 14564139169) (lf 516155) (lf 131407143362735) (lf 14564139169)) (node (lf 1368103) (lf 5436448837) (lf 68726792364093) (lf 1368103)) (node (lf 1433647) (lf 52232641372183) (lf 3162411) (lf 1433647))) (node (node (lf 2751537159) (lf 136901614297269) (lf 9076843046387410583718) (lf 2751537159)) (node (lf 18143888236565) (lf 1613893) (lf 8892402629997261095088) (lf 18143888236565)) (node (lf 127005875314855) (lf 6375989319) (lf 8188182622) (lf 127005875314855)) (node (lf 12819226767) (lf 6241869907) (lf 3293515) (lf 12819226767))) (node (node (lf 9731956871) (lf 12685107355) (lf 1117024664621449384) (lf 9731956871)) (node (lf 122056529363086) (lf 125358017388676) (lf 2056371) (lf 122056529363086)) (node (lf 128104447385737) (lf 7583965263) (lf 3318163) (lf 128104447385737)) (node (lf 132503030849681) (lf 68725718556701) (lf 3195245) (lf 132503030849681))) (node (node (lf 3025491222364862709779) (lf 33538661785629) (lf 139104396091597) (lf 3025491222364862709779)) (node (lf 55528894341157) (lf 5436399685) (lf 1153058410315055288) (lf 55528894341157)) (node (lf 3288703013) (lf 14430134419) (lf 3326235) (lf 3288703013)) (node (lf 12148170899) (lf 122610177982670) (lf 100066027552796) (lf 12148170899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da31ec2e70741 0x8ca118c23109b2 0x43410f423783f6 0x190628385428c7f) (w 0x105a321c36d0745 0x150a322c463058e 0xb9c1d34647898e 0xcc419680d68c93)) (q (w 0xaa4090822881af 0x162c2d1810502e6 0x153c2ab85510ab2 0x138c21d464b800e) (w 0x12342a0464d89b2 0x1946264822a8c9f 0x13741c946538a86 0x8aa32bc52f0cab))) (q (q (w 0xdb41c5465983da 0xea426b83ae8cb7 0x80c10080ba8753 0xebe269852e8177) (w 0x183232ec5f70b71 0x105232fc2470496 0x131c29f46618996 0x184a332c3a10cc7)) (q (w 0x182632f8609049a 0x15ea32fc2a30a85 0x15c404d457b8bee 0x19a607580dc8ccf) (w 0x8a2335c4d90431 0x37a0d4c1ad0352 0x7b410841ad81d6 0x19be23c85368cdb)))) (q (q (q (w 0x14c22afc55f0aed 0x174c2df457789be 0x19c60b983150b4e 0x1992339c1ff0431) (w 0x16a21a1c343068e 0xe4a1a3c1730ac6 0x4f411845a986ee 0x19d626684148ccb)) (q (w 0x29233bc2930a65 0x17cc2b9467981d6 0x19ee1f783928ae7 0x5ea2bcc5630af1) (w 0x11fc29b467d831a 0xa4c10c467f87e2 0x1a0e09b82308d03 0x150a342c4610a6d))) (q (q (w 0x139411a46878a1a 0x133c1c6468989ae 0x169e2d381728d17 0x1a02346c48d0a89) (w 0x7b4107468183f6 0x1a4628385248d1f 0x183e122824b0c1d 0x832349c2a30451)) (q (w 0xcbc244469581f6 0xd4c1e583fe8d2f 0x139a1e5c0e301ba 0x133c10745158a2a) (w 0xc5432e85e68d33 0x155a34ec4970d37 0x1c2d1869f8be6 0x108c0cb84888d43))))) (q (q (q (q (w 0xa440bd46a3883e 0x1a7c2dd46a58516 0x148a34fc315000e 0x155433346a788c2) (w 0x8322aac0070aa6 0x7ec10d466783da 0x2dc1f483d08d53 0x1ab624184208d57)) (q (w 0x5ea357c1ed0451 0x1052146c28d052a 0x98415746b181f6 0x158206fc0e301be) (w 0x7fc04142618ac6 0x64425c86968ac3 0x43c210816b0846 0x132c20842498492))) (q (q (w 0x64c0bd44b98712 0x8dc10d82190556 0x3ec0aa456383f6 0x1ace100817a8d2f) (w 0x1aba35ac5070a41 0x9dc10746b78546 0x186c231861e8d73 0x1af613b82bc8d77)) (q (w 0x148a35fc46b0a45 0xfec1d546c18952 0x1b16163838e8d87 0x1a363c2c70711) (w 0x3822abc5590aae 0xdf428a4559816a 0x1b261a385f08a2b 0x148230dc2c70c35)))) (q (q (q (w 0x1acc11946cb864e 0x85a366c1410d67 0x4ec0bd46cf83f6 0x1b4e14d85408da3) (w 0x1aa2350c6a102e5 0x168c0b946d5847e 0x1b5e26284108b47 0x5ea2ddc5bb0629)) (q (w 0xf42147c28f0512 0x75434b43d1816e 0x1b6e0c982188db3 0x108236ec1eb0439) (w 0xafc1c646df890a 0x1b8e26485428dc3 0x153c00346e58d26 0xafc1c4454f8aa2))) (q (q (w 0x1b9e0cd82968aa3 0x6bc24b829f0d91 0x108a374c53f0a86 0x9dc29146eb85b6) (w 0x1bbe05980d48ddb 0x1bc610784c90a49 0xe62379c1e500dd 0x2cc04146f585b6)) (q (w 0x1be61bd86f78406 0x140237dc3b70a01 0x13403846fd8772 0x1c0605b80d48dff) (w 0xaf2381c11f0d6d 0x3bc055470583aa 0x1c2612686fc8e0f 0x139a385c3770755)))))) (q (q (q (q (q (w 0x173a131c26504c6 0x1402132c3150cba 0x79c37f45cf8496 0x1bfe12284fc8cbb) (w 0x13ea386c5070cbd 0x13a427d470f8772 0x1c4e15f83988e23 0x1b1a38ac3770729)) (q (w 0x914119471787be 0x1c6e1ef85248e33 0x84438ec4cd0825 0x1c861ef865a8e3f) (w 0x132c2184723811e 0x63410b4725874a 0x1c9e0c8853109be 0x14fa394c3650615))) (q (q (w 0xf7c1c5472b891a 0x111c203843e8e5b 0xdfc1d6472f89d2 0x1cce20184328e63) (w 0x128238dc5070e35 0x65406c473586aa 0x124c24a86708e6f 0x1cee26584348e73)) (q (w 0x10c239ec48b086d 0x1184298473f898a 0x1d0e283853e8e83 0x105a3a2c4630a45) (w 0x47c11a474788c6 0x14cc26f82188e93 0x137c3a084168e97 0x1d0610f821901e6)))) (q (q (q (w 0x35239dc73b0749 0x11e4298474d816a 0x1d4617383a48e9f 0x10fa33ec1b50cf9) (w 0x138c10b4753806e 0x1d5e271821a8eab 0xc32130c261000d 0xb9c21b47598086)) (q (w 0x1d7603080e28eb7 0x7ec11b81b90469 0xd9424684b0846f 0x1b6e36d821a8ebf) (w 0x47c3b0c29b0461 0x1d9624684ae8ec7 0xab411881bb01c5 0x1da620184348ecf))) (q (q (w 0x141429a476b85ce 0x158e11b85628edb 0x1cb23adc48d0eb5 0x101c21c472d811e) (w 0x1dc628385408edf 0x1886310827d0bfd 0x18da3b9c4db0849 0x65408d4775858e)) (q (w 0xed438a47778042 0x1c6627687188e2b 0x1b32393c2910e4d 0xfdc1a146cd89e2) (w 0x15762ae80068687 0x1a2a9c553000d 0x167c0b940078ab6 0x167e2d081728ab7))))) (q (q (q (q (w 0x7e20b9c5a502e5 0x16ac0fc45a18b5a 0x16962db831483f3 0xc522d5c5b90629) (w 0x16fc18a45ad8b7a 0xc562e083148b6f 0x10122dcc5d70809 0x176420245bd8bb6)) (q (w 0x10162ea84048b7f 0x17922b7c5f50add 0x17d42ad45c18bea 0x16962fa85a48ab7) (w 0x1632202c5f50809 0x17dc2ef458d8bee 0x154e2fb85528bab 0x7e22cfc5f70b3d))) (q (q (w 0x17dc2d541f98bee 0x159e2f985668b57 0x16622c7c5f30b1d 0x17cc2d945998be6) (w 0x16862f985a08b67 0x16422dcc5f30b71 0x17b42f545918bda 0x16d62f685b48baf)) (q (w 0x5ca003c5ed000d 0x17b42d641738bda 0x15ae2e9856a8b5b 0x15722e5c5d30b95) (w 0x174c2db455d8ba6 0x16562d885948b6f 0x16722bfc5b10afd 0x16c42b6459d8b62)))) (q (q (q (w 0x16262d885888adb 0x9222d8c6cd0461 0x3ec38f424988aa 0x176607d84168ba7) (w 0x176e07d86750419 0x177e0f881ef0d41 0x1796109820f01f2 0x86c36d801d0235)) (q (w 0x17b613a82bc8bd7 0x10fa2f9c71d0419 0x14ca2fac13f09e2 0xcbc26e84870336) (w 0xdd417485568bef 0xaea33ac3a3074e 0x43410d46cd83b2 0xafc1cb471d83f6))) (q (q (w 0x1d1426486948e3f 0x1dee287865e8ef3 0x6d60da81bf00d9 0x1df610f877701b1) (w 0x1dfe1b8836f0d3d 0x132c10f80f30829 0x1a2c10747818712 0x49409586a08f07)) (q (w 0x123409484328f0b 0xdf435547878806 0x20a355c51107f6 0x1e2605981ff06fe) (w 0x11de2db85e108ed 0x1a123c5c1f50455 0x133c115468587a6 0x1e3e01e815a8f1b))))))) (q (q (q (q (q (q (w 0x16ba3c8c06300dd 0x172143c28702e6 0x9416f45af8662 0x10c23cac32f0f27) (w 0x8a23cbc403091a 0x49c11647998992 0x1e7623184108f37 0xe5c198802305bd)) (q (w 0x7cc268479f81b2 0x1e8e28585248f43 0x1e960d181a50a81 0x11d62d285dd08e9) (w 0x1ea60c187a78646 0x68c0d087990f49 0x1eae00b84168f33 0x8a22e1c5a50b85))) (q (q (w 0x3cc36e47ad829e 0x143c24b85408dbb 0x1ec626684348f5f 0x1ece23782cd0971) (w 0x14823d1c26d0f45 0x1ed6237831f0dae 0x1cca3dbc02f0869 0x104a399c1a50342)) (q (w 0xd1421847b98806 0xb43db47bb867e 0x1ef620184108f6f 0x105a3d5c0fd0f55) (w 0x14ca3dfc3250652 0x150a3e0c21d09be 0x10423e1c29f0a1e 0x118429747c58652)))) (q (q (q (w 0x1f2623884168f8f 0x13423e5c29f056d 0x148a3e6c51b0816 0x9400647cf8dae) (w 0x1f4e2bd80ae8fa3 0x8e23eac01502ad 0xa6c2a147d7828a 0x1f6e1f983a88fb3)) (q (w 0x12e23eec0f3082d 0x1f6a3efc31f0646 0x17a424b47db85c2 0x1f8e28785408fc3) (w 0x8e2369c48b0da5 0x178423947e5823e 0x17c424b47e78b6e 0x1fae13d86a08fd3))) (q (q (w 0x1f2a284c5090a49 0x7342d347cb84da 0x50421d47ed838e 0xdbc1c447ef8936) (w 0x1fce28985348fe3 0x5ea3fac2e10751 0x144c21f8439037a 0x14dc299848109b6)) (q (w 0xe5419682de8fef 0x144c29847f98726 0x1f2607b87c88ff7 0x15123fec12302b1) (w 0x138421f47ff8916 0xa8c32948018762 0x10e40de81468ca7 0x4a40aa4803887e))))) (q (q (q (q (w 0x201e1bf800c900b 0x1ba404c05301b1 0x872405c1df00c2 0xb7a3bbc77709ca) (w 0x4b411442df865e 0xedc27f480d8542 0x264099480f89d6 0x1c400d805c9023)) (q (w 0x47c118481380de 0x205e2468742902b 0x14ba40cc463095d 0xb1c184481b88f2) (w 0x207e01b82fc903b 0x109a3a9c0350ea5 0xd4054482188f6 0x11842084823846a))) (q (q (w 0x2b602480ac904b 0xbf2413c6890759 0xdfc1d683ab06a6 0x1c1a414c4eb05fb) (w 0x106c08d4707808a 0x1d5c211411b804a 0x11f408984208837 0x20b627484fc9057)) (q (w 0x1082417c2ad0e31 0x114427e4831880e 0x111c203841e9067 0x1840d9806c906b) (w 0xddc1d64837828e 0x20ce2a388329073 0x13f241dc35d0981 0xd2241ec4e9088e)))) (q (q (q (w 0x123c17183438686 0x11e41d788328693 0x20fe36d811a875f 0x100c420c2c70829) (w 0xef41e1838a9087 0x1de613b87788787 0xa62422c50709a1 0x7fc3e842998336)) (q (w 0x211e1cb821f0432 0x1342360c6c10a81 0x9f4348484983da 0xa8c15b484b87be) (w 0x213e03480e2909b 0x2146123810f043d 0xc22429c2470431 0xd741834855807a))) (q (q (w 0x216613a820e90af 0x13bc1d6485b811e 0x217e20e839690bb 0x862430c3ef0a69) (w 0xa8c15a48638496 0xeac1a983ac90cb 0x3bc02680a290cf 0xe4c196839490d3)) (q (w 0x21b624d84be90d7 0x21be274844b09f5 0x1c42438c2a30a81 0xa8c3274711888e) (w 0x21d617a83a890e7 0x7b443bc2a30455 0x85610a842090f3 0x19ea17ac2f50761)))))) (q (q (q (q (q (w 0x86a43dc377076a 0x39c15e487d821e 0x1fee23c87fa90ff 0x292440c4070845) (w 0x9ec35f4883807a 0x7641b284b08d7f 0x12260cd8488910b 0x1402443c37d0755)) (q (w 0x7542584889889e 0x223613b820c9117 0x113c1db824d0a01 0x14c039488f89d6) (w 0xed42d4405386d6 0xdf61be86c28b53 0x8d2361c2450a01 0x13cc11c48918406))) (q (q (w 0x10441e987c69127 0x225e2a384fc912b 0x176a44cc1d302b5 0x4fc11a489b84ee) (w 0x227e00f80a8913b 0x13cc01a8037104d 0x13b412286fc904f 0x1c2e279870a9143)) (q (w 0x228e11981eb041d 0x862452c44b112d 0x43c35448a78476 0xbe440348a98476) (w 0x201e27783a90756 0x8b414e80770d41 0x1b0a455c229101a 0x22b62798451076e)))) (q (q (q (w 0x22be08781fd042d 0x22c609d81dd02d1 0x22ce19483bd0629 0x22d615382a90ce1) (w 0x64c45bc0250231 0x136c21088b9883e 0x151c23c866f0a5e 0x10d40d581309177)) (q (w 0x101c2fa48bd8862 0x5ec14687f2917f 0x22404882608fe7 0x230e12d817a9183) (w 0x14922efc5df041d 0xeec05348c58502 0x7c400c8554918f 0xe1c107821303da))) (q (q (w 0x22fe22488be9193 0xa0410681890a4d 0x8b401883a49197 0xdb43a848cd8132) (w 0x23461e98690919f 0xe8a469c36d1089 0x44c36f46638cc6 0x235e193830691ab)) (q (w 0x1bea407c24b101d 0x86a37dc24b09d6 0x11cc29148d989b2 0x2376123886891b7) (w 0x237e21d835505f5 0x121a470c0470145 0x1bfa19bc337033a 0x13b436146ff89da))))) (q (q (q (q (w 0xdec05c80828d87 0xca419084b291c7 0x1a16133868491cb 0xc32473c02505b9) (w 0x151c1d748e9807a 0x22c622688b0875f 0x238243ec24710f9 0x12ac3d448eb8482)) (q (w 0x1ea61ed87b28957 0xd223d9c00b1051 0x1354220434987ee 0x7fc43e443d887a) (w 0x1f7e19087de8883 0x1ed2414c4511175 0xd7c1a447b58642 0x21f607d866c8693))) (q (q (w 0x217a358c4030d61 0x14cc29b87c109ba 0x22ee14983ef10bf 0x14dc26e8795072d) (w 0xfbc14986770f82 0x1b1c34285d88f2b 0xcdc06c46858bb6 0x16f426843378a6e)) (q (w 0x23be080821091db 0x13f2478c36d0d8d 0x130a479c4ed0486 0x19da261c48103ca) (w 0x14da33bc51107d2 0x20fc10d48f5865e 0x13fc26b84d9072a 0x239a41fc3b90496)))) (q (q (q (w 0x23e621088f7865a 0x23ee23c83af083e 0x8a247ec45711e5 0x10c212ac25304aa) (w 0x240620188ff85ce 0x240e24082910a6d 0x8b2482c02d086d 0xe22483c09703ea)) (q (w 0x1faa484c3db0d96 0xe2c1c48525002e 0x153c2b280928fd7 0x24360bf81069217) (w 0x243e04b80991215 0x24460d081ab0961 0x12b4258818308ed 0x229e0fd88a69227))) (q (q (w 0x230a48ac27b0a49 0x34c06a81bf0332 0x272069c0e1035a 0x6fe1158229005a) (w 0x14fa461c0370751 0x150248bc50d07ea 0xfdc33846518ca2 0x13841cb491987ea)) (q (w 0x13ac2a384fa9237 0x113c22a863089f7 0x19c41618410923b 0x24862a388fc923f) (w 0x248e2ae859b0265 0x12fa492c64d0469 0x15742c944a38946 0x16640984927820a)))))))) (q (q (q (q (q (q (q (w 0xa743f649298b46 0x23d214ec2b7057a 0x137c297432d865a 0x6740cd80d891eb) (w 0x24ae11e82368337 0xf82461c8c30149 0x249a496c5a50b8e 0x249e106820f002a)) (q (w 0x105a497c115084d 0x24c6163838d0416 0x24ce1fb82e30741 0x5e60ba8179052d) (w 0x1b3a49ac0ff0419 0x1dc48549378476 0x24ee0d284969273 0x1bc61ef808f0de1))) (q (q (w 0x227249ec2c10d3d 0x141c327489d89e2 0x250601b82fa927f 0x10e24a1c0fb02b5) (w 0x1aba4a2c43b0072 0x1fd421b49478252 0x252623586708feb 0x107a4a5c2e7060d)) (q (w 0x134245bc421116e 0x25c1d1494d86ea 0x7ec11e821a929f 0x254e2aa83a492a3) (w 0xeaa4aac2a30575 0x131447f46898d12 0x8c24abc48d0c9e 0x256e14d89598482)))) (q (q (q (w 0x8ba4aec09111dd 0x54081495f873e 0x6140c584128207 0x2586133821e8317) (w 0x258e1348273068d 0x21924b2c6470c79 0x1ec4349496784ee 0xb1c35849698252)) (q (w 0x25b607c815a92d7 0x1cee17780990e75 0x1ec609487b10451 0x2924b7c0e50575) (w 0x155240fc3ad103e 0x257c37249718112 0x257e09482a312d2 0x148a4b9c0fb0f71))) (q (q (w 0x4a435b49758a0e 0x25e6246890092ef 0x19c24bdc1290ed5 0x23c2232c46708ca) (w 0x75415a497d87a6 0x2606163838c92ff 0x1fc24c1c1ef0419 0xe823f8c2c707aa)) (q (w 0x2616173837307ea 0x10d24c3c55b0bb9 0x7340ad49898f0a 0x170c1b3498b81ee) (w 0xcf419d853e8b87 0x3f41688414931b 0x4ac1778768931f 0x1da614f87e285df))))) (q (q (q (q (w 0x26462d181270aad 0x148a4c9c1d50965 0x19c24cac50b04e2 0x12442d1499786c6) (w 0x100c163879c9333 0x266e0e882b48f3b 0x2bc12c499d84f6 0x268618f8670933f)) (q (w 0x12b24d1c59f0b2d 0x12b623485210642 0x169a4d1c9a30265 0x193a4d2c2a5053e) (w 0xdb4484473f8e7e 0x56c07a89a49213 0x269e0e98043056a 0xc524d4c0450149))) (q (q (w 0x11433c49ab8682 0x8c408f84368cf3 0x26be07386cc935b 0x176a4d8c5eb0145) (w 0x131421949b3858e 0x26de246872b136b 0x5524dcc04b0145 0x4bc39d46dd8dba)) (q (w 0x26ee0f587e48e77 0x1abc4dec14f0419 0x15d24dfc1ed056a 0x1bda4e0c1bf000e) (w 0xb241c749c386fe 0x1b1c1638660938b 0x132c10584148cc3 0x155a362c6c70d8a)))) (q (q (q (w 0x1f940aa49c78122 0xd1419d84b08fcb 0xaf413c89a49393 0xe8401789389397) (w 0x56a4e6c36d0c86 0xad24e7c01101fa 0xe22062c2bb018a 0x13423e2c2cd0f8a)) (q (w 0x17241f149d18782 0xc4c1f149d38b5a 0x27561b689808627 0xfdc4ebc93b0fc5) (w 0x276e2d189d9934a 0x17a62f489d70b45 0x24ec3e284c50a81 0x16aa4ebc5f1062a))) (q (q (w 0x9642f384cd0f8a 0x2bc3f1850f092e 0x1f164eb857f068e 0x148a284c3d50a11) (w 0x68409a49d788e2 0x55a4eec15702b6 0x171c1f149df8062 0x236e28588da93c3)) (q (w 0xf542d286710bba 0x2796285852293c7 0x41c0ac816d0269 0x2782083c9dd121a) (w 0x236a0b6c5a513c6 0x164c08348db84da 0x27862a9855d0b2e 0xfd44f3c2c10629)))))) (q (q (q (q (q (w 0x27a61b683a5067e 0x24360ab890d02b1 0x19c24e5c9cb0575 0xc524f5c7430682) (w 0xfd41fb85071212 0x9cc07f821293db 0x15141e089aa81ff 0x26ae2ae89a50a86)) (q (w 0x1d0c32081af13d5 0x275e13d89d693d7 0x16ec2c58599020d 0x8f434049ef8b4a) (w 0x1344112890c93e3 0x162c2ce810693e7 0x10f2202c4050b7a 0xf044f7443d8ffe))) (q (q (w 0x278403e840509a2 0x164c1e089f2880b 0x9842ae83150b7a 0xc041738405012e) (w 0xbc192836d05c6 0x1ffe2af809a880b 0xe8432182c90809 0x9b40b6440586da)) (q (w 0x27920b6c3d50ce2 0x236c2cf49e584da 0x27742cb85d58baa 0x7340ea816d05da) (w 0x640ad81570342 0x1a7a0d0c3250026 0xe3246dc2c905c6 0x27541b6838b080a)))) (q (q (q (w 0x26ae13089aa880b 0x27be17681250ce1 0x1a364db87630d19 0x8ca3b1c145087d) (w 0x1f6626985050fb2 0x14dc3e084610fb9 0xf5c1ee869e8f83 0x443ea47dd811a)) (q (w 0x4400a815a8fab 0x734364893a936f 0x1f744e689b703aa 0x151437283410356) (w 0xbc03b895f0546 0x1f0c321836d0742 0x26dc3ff87ec8d93 0x1b242aa802f00ee))) (q (q (w 0xbc20280770f86 0x81c321836d0742 0xe8401785548d93 0xa8c3f680c48fff) (w 0x1dc2ae87ff0f86 0x1b241c480171272 0x190c1b683a1005e 0x84a202c207080a)) (q (w 0x1b8a364c0f504e6 0x844109815b0562 0x25c24e6c0130032 0x27344d549718122) (w 0x26ae1c686c9064a 0x168c3f6827310c9 0x18424e6c5570aba 0x143418a4405880a))))) (q (q (q (q (w 0x27ce2a285430682 0xac60e382b1068e 0x1514286834113a5 0x4d40ac49f58a86) (w 0x168c2cc830105ce 0x216c15889f5054a 0x236c15386868563 0x19b407d80f50c96)) (q (w 0xe8401781ed012e 0xe2c1c683250c86 0x4844e6468786da 0xe8401787c30d6e) (w 0x224048864306da 0xb1c4f049cd880a 0x3e434349e1802e 0xdb43ff46878cda))) (q (q (w 0xb9c4ee47ff8c86 0x3d432549f78602 0xac2325c0fb03da 0x190c1d0802f0f86) (w 0xdb41c5838d064a 0x9c44f542b1841e 0x7c410782b107aa 0xe8407c80f50ffe)) (q (w 0xdb41c5838d064a 0x8440f889aa8563 0x190c1d0802f0562 0x25c2158c36d0716) (w 0xe8415887ff805e 0x1a1a158c64306da 0xac620282b1139a 0x150a01dc05f0075)))) (q (q (q (w 0x1552129c50f04a6 0xb8c2d2440581f2 0x1a1e19283e30b8e 0xb9c4d5c5b70b7d) (w 0x147426889cd85c6 0x168a4f5c3250d0e 0x16ea0e4c1cf0392 0x260a4fcc3db07aa)) (q (w 0xc044f0498384e2 0xc3c18949e185ce 0xc4e03b8554861f 0x4d24fdc3a1005e) (w 0xb8c17383150b3a 0x55409085a2826b 0x22ae09488aa93fb 0x27fe04880f90cd9))) (q (q (w 0x9cc13487ed13f9 0xe224fec1ed041a 0xa842d149e793ce 0x74c26882b504ae) (w 0xa7445580e90b7e 0x7b44fe827701ea 0x7bc3f642578b0a 0xa861dd8882853b)) (q (w 0x236a441c0270615 0x277a455c2c105d2 0xb1c34248db8056 0xb401381568d0b) (w 0xad246dc8db074a 0xf8c13a885b053a 0x16dc2d689a50b92 0xe3414ec6c9064a))))))) (q (q (q (q (q (q (w 0x269c1b345c98716 0xfc46d830b0416 0x16ac46085c51156 0x2241b683150b6e) (w 0xadc0e980e8934f 0x3d410589a5056a 0x269e16089a693bf 0x180407582a10619)) (q (w 0xc841cd838309ea 0x23c4d3838913a6 0xac41fa83f70b92 0x7344ed42a186da) (w 0xf0c14e45c9838e 0x7544e4838b071a 0xef447289d2853b 0x9cc15a48e59392))) (q (q (w 0x12cc29e832708ee 0x269e0ea89c91116 0x162446089df11b5 0x269c18f83150b6e) (w 0x23c472838907ea 0xdb40ea89c9053a 0x84a14ec2a10562 0x98213fc0f504fe)) (q (w 0xb4445982a183e2 0xe2c1c685d30422 0xcfc4a945d381f6 0x174c16881f112a7) (w 0x3ec1b6838d0422 0x1efc1de83e28ba7 0x23042e682c70712 0x3ec46d85d3011e)))) (q (q (q (w 0xa76158836d053a 0x171c1d280970a9d 0xf8e19283e30d0e 0x30c325809700fd) (w 0x83c46689ff04de 0x19b41b6838b03da 0xe2c1c683c307c6 0xdb40f688cd13fe)) (q (w 0x23c4ef89fc80ff 0x153c2c085570aba 0x7b4466807f0112 0x10da03fc9ff06da) (w 0x30e09489470a7a 0x8ac094853b11d9 0x1fc158426f845a 0x2724239407f853a))) (q (q (w 0x71c2ee829d862a 0x1b242f2854f04c2 0x83c0f8821301f2 0xfc3f687fc87c7) (w 0x156a3fec5b70ce2 0x11cc0ac85dd038e 0xe944458027005a 0x1ff419f833b068a)) (q (w 0x7bc29183e30bbb 0x9dc364820f0992 0x49439c843687c7 0x1ff62dd86710b72) (w 0x16f421b81510615 0xf0c1ed83e282a3 0xe921f1c36d0716 0x154c2cb855513ee))))) (q (q (q (q (w 0x2441b6820911b6 0x254c4fc48ed8112 0x2441b688db0aae 0x23b41c489538112) (w 0x23b61f1836d0412 0x232c29383270539 0x9dc3d187ed0a12 0x244460855d0bc6)) (q (w 0xf8c1c388ed0112 0x149c19385dc853b 0x82c1b687a30a12 0xe1c14e88db01ea) (w 0xac403f83e306da 0xcfc04d83a4853b 0x1c18a85750bbb 0x224048836d1182))) (q (q (w 0xba401f8308800f 0x71c0ea89e29197 0x269415a48ed87b6 0xf6c1de85b711da) (w 0x3d410583f711db 0xf8c14e838912a6 0xa761b6807f0562 0x236c2e989530d8d)) (q (w 0xac41b6829d01f6 0x9840a8429d80fe 0x1ff404b833b068a 0x14744f584d1074a) (w 0x83c1ed80f504e2 0xe2c1c6866d0786 0x7b446689ff0e5a 0x1cb412b415186da)))) (q (q (q (w 0x54404485570aba 0x27fc1b681ed119a 0x54614e807f0562 0x48434b81a30d5d) (w 0x9c4140855d0b4e 0x3ec336820d0112 0x7b44ff88cd02a2 0x1fe1b6807f053a)) (q (w 0xe943a88301020d 0x546130807d020f 0x68e0e980e71395 0x1fb421789a50fc5) (w 0x56c0ab83a5039a 0x64009809b13ba 0x3212bc59b0006 0x8f407780ad0e0e))) (q (q (w 0x184430c83bb0bf6 0x1fc1cd838309ea 0x98403a89d30346 0x16dc2d5857104ae) (w 0xac41fb831506da 0xe3415883c3064a 0xe92056c36d0716 0x95e19f833b1106)) (q (w 0xfc486802d0749 0x16dc2c982e904e3 0x2b412bc00104ae 0xe2c1c683c3064a) (w 0x2b603f82b106da 0x1dc2c9859b020d 0x15544f083a4820f 0x41c14ec01706da)))))) (q (q (q (q (q (w 0x5c16082570b6e 0xfdc1fa810786da 0xf8e04387dc8603 0x86c30080f311b6) (w 0xdb40fd823d13e2 0xdb418083890c32 0xac4317861107ee 0xaea056c0ad00fe)) (q (w 0x1342180c8650192 0x111420f451d8a76 0x174e20384790b27 0x1fb2383c0970f15) (w 0x56c0e681d513b2 0x17bc13080190026 0xfdc12b85b7062a 0x1e2e151895f0e0e))) (q (q (w 0x14760fa851d0e0d 0x16fc28e82c904c1 0x4c0ab47dd86da 0x254e48382610032) (w 0xe3419283c30f15 0x242a3c5c36d0716 0x269e0ea89b7018a 0x24324e5c0110619)) (q (w 0x26409383a50056 0x9822c6c58d0aa6 0x1c1c4f4822f024e 0x1724062490d8546) (w 0x243c4d385570aba 0x16342f3890d0132 0xa8c383836d002e 0x7342cf458d92be)))) (q (q (q (w 0x125c48585e7136e 0x49c09089a707c6 0x8ac117865103e6 0x31c15b45c98546) (w 0x3a415b40cb8196 0x143c0b982870b0e 0x8942f485b909a2 0x55c0e381cd03a6)) (q (w 0x243c0088015136e 0x172404c89a70196 0x1c1c4af858d0712 0x1e2c1b683f70546) (w 0x2b6158807f015a 0x24a0b9c4070b25 0x9c2143c9070faa 0x15a42d28591067e))) (q (q (w 0x1400080930aca 0x1ec4e6884484e3 0xc4e189890b074a 0x166c2d5855f0bb9) (w 0x4400a89dd0b2e 0x15a613883130006 0x24642a081cf1275 0x242c0f98223136e)) (q (w 0x4842f7851d09a2 0xa1c2db85b9024e 0xf7c1ed89f90ada 0x1fc1b689ed0a0e) (w 0x1e82111c2b1077a 0x1dc04942878a16 0x5c18a856d0ea2 0x55e40a81568a17))))) (q (q (q (q (w 0x95c4a981290fb9 0x1fc1b689ed0b6e 0xf6c15883f707ea 0x245448486708a3b) (w 0x95c14e45878f46 0xe242848527064e 0xdb404383df04fa 0x86214ec07f0562)) (q (w 0x149e30c81fb047a 0x164604d85d50ae1 0x164e2d185b909a1 0x15a413889390ea1) (w 0xfd414e85071212 0x9c6158836d00fe 0x71c0e681d502d9 0x41c1c48271136e))) (q (q (w 0xfdc1fa807f06da 0xa7428389090562 0x257c1118388820f 0xdb41fb81070b1a) (w 0x3a2083c07f0562 0x7542c8416d8086 0x56c1d281c7039a 0xc00c80130342)) (q (w 0xf6c1c682570e42 0x1fc08383c30716 0x1ff20d0c36d0562 0x56a111c26d04f6) (w 0x7340c482bd02da 0x273411188ed0a46 0x16742c4815109a2 0xfdc28389ed0b2a)))) (q (q (q (w 0xe3403f82570342 0xf6c39082b10786 0x5461b681070716 0xdb41c5851d0719) (w 0x2b6056810702a2 0x41e0ac80270749 0x5464f7873302a9 0x1dc20d0c8f10159)) (q (w 0x1e940aa81ab034e 0x100c4ee42238a0e 0x40088015131e 0x5442d342578126) (w 0x146c23884d103ee 0x41a0a8c4030826 0x156c3f6833f0246 0x242c2b2856b0b4a))) (q (q (w 0xb1c05641078126 0x5443e684108247 0x69c09a41518806 0x95a09ac155056a) (w 0x4d20fbc5670b32 0x118c28f891913b2 0x17bc20b822308e2 0x4d61de83f70b6e)) (q (w 0x6ac0ac816d0575 0x150413686710fda 0x3dc3e689a50f9e 0x1ec1d28151026a) (w 0x14091838d00ee 0xfdc2db850706da 0x6841de80ad0f52 0x3de15889ed0b12))))))))) (q (q (q (q (q (q (q (q (w 0x1344291826d0b41 0x155c46d840d081e 0x3dc0fb838d05a2 0xef41fb85070b76) (w 0x1fc158836d0342 0xdb438b80ad0f52 0x3cc4b040f7815a 0xb1c3e488b4826b)) (q (w 0x25c38383a5067e 0x2b407b87a906da 0x1f120a8c2b1077a 0x3dc3d4836d116a) (w 0x267c2cf416d815a 0xadc07485830af6 0x5b419f83a5044e 0x273c3ea81c703a6))) (q (q (w 0x236c26684031216 0xac41de807f082a 0x48c1c6815107be 0x11c428d80f706da) (w 0x68428f80ad08c6 0x1f340f9810682db 0x1fc238816d002a 0xf7c15883bd0f52)) (q (w 0x48c1c681a102a2 0x3de05680f706da 0x1eac136827b020d 0x48c1c680f70f9e) (w 0x6841de83df02a2 0x1ea403f82b106da 0xf8c1c640f7815a 0x28c07785fa820f)))) (q (q (q (w 0x8f430085eb0346 0x53430c81fb13e2 0x5b647480a282a3 0x5420d1c0f70c5d) (w 0x27c430083dd0b6e 0x7ec4d841518c32 0x10240a841f7847a 0xfdc0d083bd015a)) (q (w 0x1fc30881a30562 0x243c00a87be82a3 0xe342e480cb13a6 0x257c38381230712) (w 0x5441fa83f70546 0x2b403f82b106da 0x7b4466407f81ee 0x43c229841a815b))) (q (q (w 0x42c23e842081ef 0x11f4213412388a6 0x4120a8c4530216 0x112444041a1881e) (w 0x249c0bf82b48347 0x10b40994223841a 0x9a413985a6844f 0x26417483a484af)) (q (w 0x181c149885084e3 0x2643a8429d8c66 0xcfe07586008563 0xf0e0ee81e302f5) (w 0x5ea113c22709a1 0x22f2206c2ad0556 0x66c29a440f8806 0x104e3ff83a08823))))) (q (q (q (q (w 0x106e30888a90c4d 0x32069c0b301a5 0x13402585fd0882 0x3dc30d442d808e) (w 0x108a238c2bf0c3e 0xb9c3ab863b0892 0x146e15f8775021e 0x41a28ec2e10741)) (q (w 0xf5c1b682e31156 0x147e101889c820f 0x22722b3c2751191 0x1d340bd456983f6) (w 0x138c2fa457b851a 0x99c353458d913a 0xaa411345918842 0x89e115822d0a76))) (q (q (w 0x1686352840d0d05 0x21c1f1826113cd 0x6ac09945c9811a 0x1776278892a8bab) (w 0x23922f4c07f0c15 0x125c1c4810703a2 0x167c2f889ed059e 0x165c2ce85ab0aa6)) (q (w 0x6ac0f980310266 0x1944115822f085e 0xfdc1fa836d074a 0x41e03f82a30e0e) (w 0xb241c680110611 0x17ae164893c83a3 0x125c1c683631395 0x16ac2a985f1059e)))) (q (q (q (w 0x6ac09985970b3a 0x1b942868341085e 0xa8c32f80970a8a 0xdb41d0802f00fe) (w 0x1b6c2d042cf8c86 0x180a217c1fb114e 0xe322d0c6370d02 0x1d5c2c845fd8bd6)) (q (w 0xc841834591843e 0x187e24885408c0f 0x1ad416389a508e6 0x17841c389150b0e) (w 0x161e28389090b6e 0x102429188b10d75 0x18fc1898267051e 0x34c006800f0096))) (q (q (w 0xfcc2ff861d11c2 0x32189c33f048e 0x322ffc0750e3a 0x3c2b4860501a6) (w 0xc4c47585ff0126 0xfcc1d2875105d2 0xcfc1fa8507048e 0x26c00080928627)) (q (w 0xf4c1ef831300ee 0x17a41b685870712 0x141c48483f707ea 0x64f685790ada) (w 0x187408784490b21 0xb1c3a8841b0c36 0x11c2189c24706da 0xc2c20d842d06ca)))))) (q (q (q (q (q (w 0x28c01e8247058e 0x1c8419f8313073e 0xdb42838001071a 0x5b2000c5e9048e) (w 0xcfc4e98321048e 0xe9401383088627 0xc4c1f182e985d2 0xfdc1fa836d070e)) (q (w 0x1682216c0010bd2 0x244c14e847101ee 0x134428d82ff0a72 0x24c03b807b074a) (w 0x169428585bf0aca 0xfd416082c70b6e 0x42f4824707ee 0x10b41c48017057e))) (q (q (w 0xd942fc400186da 0xc2c20d847110d2 0x172445583a5004e 0x91c1fb83f5058e) (w 0xdb421683890bd2 0x106a000c001010e 0x256203dc619058e 0x1ec1c64087881a)) (q (w 0x17a41b6800100f7 0x24dc084840c8003 0x172448740938d4a 0xdb42f581d1071a) (w 0xe7c04c82a30e0e 0xfd41fb8001020e 0x15cc4fc87ea8003 0x141c320809b054a)))) (q (q (q (w 0xdb41d0802f0f86 0x129c20b40f78c86 0x27cc0d785bf092e 0xc441e0891709a2) (w 0xc4c18681f90bae 0x15d42bc855f0712 0x23400880150ae2 0x17a42aa809b0592)) (q (w 0xe84173802f0f86 0x24cc321807701ee 0x1862008c00106da 0x4403d408d8836) (w 0x416785e906da 0xc840b640018c22 0xe340478007067e 0xfd4000836d05d2))) (q (q (w 0xdb41c486190482 0x23c19f80a2800f 0x150449d82b48023 0x1fc003860a80f7) (w 0x10342ac817a800f 0xc2c25783668137 0xad401380e70a7a 0x5fc0c383a5019a)) (q (w 0x17ac45580b10312 0x84c0f881ef020a 0x1fc1b6827510b6 0x16ac2e283870002) (w 0xc542ca85ad0afa 0xb241fb83f5064a 0x26b2013c9d3058e 0x1e9415a40b18536))))) (q (q (q (q (w 0x3de19f88c6819b 0xdb41cd83830e5a 0x41e120800109ea 0xfdc1fa8325004d) (w 0x196c04780f6804f 0xe0c1208107004e 0x1c00084f50736 0x640d040078c32)) (q (w 0x9dc29182130312 0x3de24884ae804f 0xab4206828d0821 0x41e26d84e30472) (w 0x182a0b6c28d01b1 0x27e2003c07f000e 0xe2404480910aae 0x163c0134187871a))) (q (q (w 0x61c283838713f2 0xe8401787430682 0x244350402786da 0xe2c46282530112) (w 0xbc0d780270d22 0x190432183a10e86 0x403f836d0a0e 0x11342c64027800e)) (q (w 0x190c209838c830f 0x686003800106da 0x155413981f10b25 0x1a1c152850d1192) (w 0xbc192836d13ea 0xb9c16382c90f86 0x7e4017856683f3 0x1c321836d0742)))) (q (q (q (w 0x9e0d080270002 0xe2c00384130c85 0x1e000802706da 0x13442de89311269) (w 0x14ec153859f1166 0x8ac2cb859d034e 0xe7c1738227045a 0x9e1fb81ed06da)) (q (w 0x9842f586070629 0x9c1d281d1012e 0x1c1b680ad00fe 0x9e1fb83f50002) (w 0x1fe35785d50a89 0x9e0038027059d 0xe241fa83f70bd5 0x9c1c58089015a))) (q (q (w 0xb3c000800706da 0x13b42b14001800e 0x9e3168611000f 0x2b622788df087d) (w 0x9a0d0c7350875 0xc944e940278002 0x7e607588ea83a3 0x78c113c94102d1)) (q (w 0x70439a835502f6 0x8c4227864d0bea 0x13b411a820109c6 0x94e227882c845b) (w 0x184a14ec10b0dbd 0x401382430476 0xb3e24d843a804f 0x5aa174c0010c59))))))) (q (q (q (q (q (q (w 0xa8c15c42ff83ba 0xc4619183068573 0x1082189c293043d 0x5ea190c47908a6) (w 0x1b7c0bd43c1890a 0x6cc35288af0eaa 0xbfa208c16702d6 0x1d1431542ff88ae)) (q (w 0x2384006804b05fe 0x87c147826701d6 0xbfe283821b03fe 0x18a406983f30c79) (w 0x138429282cf07a6 0x99c147815d09ae 0x2cc33980a30ac2 0xdb407588e1001a))) (q (q (w 0x57c322862b021a 0x3cc28380eb0146 0x18020aec2e905fe 0x5760ae836d0e2e) (w 0x12c17fc0470019 0x5ec0fe88528827 0x574317441b851e 0x12c12484fc82bb)) (q (w 0x1d5c10d800d09b2 0x1154087844111c2 0x574174862701d6 0x10840fe82988493) (w 0x115442887570436 0x1c6c3014299821e 0x10b610f829904ce 0x10b2238c84b0c05)))) (q (q (q (w 0x10b6174815d0492 0x924216810f08e1 0xa3c10f424982ba 0x59c0d98299085b) (w 0x43c220841302d6 0x574124863708aa 0x25e4315415d85d2 0x1b1a14cc6290493)) (q (w 0x113c14c447187a6 0x11c05644a788ae 0x225c14c813b02ce 0x86c35284d9094e) (w 0x189c1cd821f0eae 0x6dc0238168894f 0x138c21d80ad036f 0xa4c20d88530276))) (q (q (w 0x3cc42186288837 0xba40ae84a709b3 0x113c084841a8a17 0x2b420084148837) (w 0x17ea056c2c70736 0x7140ed82b901ce 0x113c056804702d2 0x1504245843a815b)) (q (w 0x1a9436880ac83b7 0x42407982670516 0x2b61cd841b0c02 0x1b4400681b70c99) (w 0x8640fe81ff02f6 0x113c0868109015a 0x57425386190a16 0x1362013c02705d2))))) (q (q (q (q (w 0x129c01382e909d2 0x9e31382e902ba 0xb72056c10f0821 0x104c05641b78d5a) (w 0x9c22a84410517 0x2222013c15d05d2 0x67c0bd415d89d2 0x104615286408573)) (q (w 0x87c0fe810902f5 0x11a44a441098432 0x9e01386108827 0x182220dc8950711) (w 0x9e0008027029a 0xe82234c2dd0d45 0x18aa253c2ed07ee 0x142e30c84d991fa))) (q (q (w 0xa2e22084530515 0x13441c682090829 0x9c1b684030413 0xf0c1134415858e) (w 0x61c100864d06aa 0x1c320c3c13f113a 0xa94066422787ee 0xb1c36b8744819b)) (q (w 0x72c07b435588c6 0x8b609f822c81ef 0x21e404c80970445 0x146e0f682770546) (w 0x18a229dc409029a 0x189c1168507082a 0x148a20ac24d0736 0x141c268820d0816)))) (q (q (q (w 0xdb430c862703da 0x9c20a855984ee 0x3220ac62f0a92 0x3ac0fc80d31372) (w 0x1a441e983a107e6 0xdb439182e70c02 0x8b4314824304ee 0x152401382430736)) (q (w 0x158607589b883f3 0x105430c853b004d 0x6cc0a541f983f2 0x7e60fc862e882b) (w 0x14ee1ed83d50ce1 0x8e22b3c98708e5 0x23f41744569855a 0x1154479456d83f2))) (q (q (w 0xa6412182528aeb 0x189c2b682e903f2 0x7e60fc82e90aea 0xa662048559004d) (w 0xa640a6851b0c31 0x7e631781f9004e 0x131408f895b0c9d 0x123417388ff086e)) (q (w 0x42c0f081608533 0x1caa28dc04d010e 0xe342f583f50a1a 0x129c3a88099012e) (w 0x21e4013455986da 0xc5430383888adb 0x2641cf88c10bd6 0xfd41fb836d0ada)))))) (q (q (q (q (q (w 0xb044e9456d8112 0x1fa2bac38d0716 0x2442a985970546 0x190c04b8099029a) (w 0x1fe1b6863d004e 0x15e604c80970bf9 0x3622bec2fb0885 0xb3c0bd458784ce)) (q (w 0x103411c84e30402 0xa64314458f89e2 0x18ac121839b045a 0x164617481f90a8e) (w 0x16442b6c56d0c31 0x15e443c4593804e 0xfdc1b685930af3 0x164430c802707ea))) (q (q (w 0x68c20381b68b27 0x275448e80f30c4e 0x158431e86290cda 0x68e126836d0706) (w 0x1fc0d1885b0c01 0x164c2c8861903da 0x1fe0fc82e9004e 0x18a20d1c2430459)) (q (w 0x15b20dbc24d04a6 0xba4013807f09b2 0x7660ec875e83f3 0x18a4008804d0bf6) (w 0x1fc174824d04a6 0x6da0fcc1f9004e 0xba4116c36d0c7a 0x15e20fcc1f900fe)))) (q (q (q (w 0x9c1b683f707ea 0x142c013c22d03f2 0x18620fcc07f05d2 0x1fc17481b70532) (w 0x9c17441b783f2 0x106a013c1b700fe 0xb1c20182090a0a 0x6de07c864a80ff)) (q (w 0x189a061c0c30741 0x17620fcc629107a 0xf4c1c3853708c2 0xd641ad80de8413) (w 0xf2c397422d893e 0x12840de81c10386 0xa66163874084a7 0x1792116c22d04a5))) (q (q (w 0x2641d1425384fe 0x47623c811c870f 0x5ea0d0c1a1087d 0x13c4492441b8902) (w 0x101c47c8834887f 0x634210449f88a2 0x151c37f418d916e 0x112c03f86288943)) (q (w 0x189c2a3836d0942 0x12860dc83ca80ff 0xc6c0bd8357059e 0x136c28885130902) (w 0x11c429985370fee 0x180433f839b09d2 0x151c1b68981011e 0xcfc4a386290896))))) (q (q (q (q (w 0x260404786190546 0x176a03fc07f06da 0x189c163807f04ce 0xcb4473407f8c22) (w 0x1d3c26d841f0842 0xcb622884790a8e 0x154420f84010869 0x114437f44358252)) (q (w 0xb9c21a44718a8e 0xdb423886290c32 0x11e4414849f07a6 0x38a21ac38308a2) (w 0x10d403f4471881a 0x20c203fc62d0c16 0x91427f4435888a 0x10342d8449f89da))) (q (q (w 0x13fe26f87d889b3 0x1b62285c55d04ad 0x95c10645518242 0x3ec1b683870aba) (w 0x29a1c3c55103da 0xb342ed456d848a 0x23042ae831504ae 0x21e2166c0890122)) (q (w 0xb362a882cd0132 0xf022a8c56d0c31 0x136c45b43c18a26 0x48435b456d8a5e) (w 0x14cc1e085368af3 0x4ac0ac43c1851a 0x96c14b4591807e 0xb26164855c84b7)))) (q (q (q (w 0x186411687030875 0x101c0fc86ff013e 0x10a42748711088e 0x1c622c9c6270736) (w 0x121414b840d04ba 0x193a12ec52f0a66 0x137c28287190536 0x15d41e980bd04ba)) (q (w 0xfdc1fa86190cb6 0x164c314863d0ab2 0x260428c862b0c4e 0x5042b4425d86da) (w 0x164e4be86268ad3 0x1b1c2ed82670411 0x82631382c706da 0xbec0a383570941))) (q (q (w 0x8b421d84390072 0x101c0fc86ff013e 0xe6c2048711088e 0x97410484e90852) (w 0x233c4828970813f 0x82624682e70442 0xb9c10480c30c31 0x27c31586290187)) (q (w 0x27e305825d06da 0x12bc23086e11069 0x260431381d506da 0x45436f422d86da) (w 0x6e400680df0136 0xcfc0d683cb0166 0xd5c1a98039017a 0x180413a82b4822b)))))))) (q (q (q (q (q (q (q (w 0xbec1d0853d022a 0x10e421d82e10072 0x111c203822d0916 0x189c0ea839b09d2) (w 0x1c620d6c36d1302 0x8b6206817b0402 0x8b40be8477095d 0xd942fd80ef0ece)) (q (w 0x15d412283dd1116 0xfdc1fa86190cb6 0x123431e855907e6 0xdb44c081ad0c52) (w 0x14d20d6c1d50a32 0x11842ed826709fe 0xe1c30c82450bb2 0x164c16380890122))) (q (q (w 0x1d4c027425d8812 0x36426d805100ae 0x13dc146819b0a6a 0x44053876709b2) (w 0x13b412282090c52 0xfd419f82cd0c32 0xd242c9825d07e6 0x82604786010812)) (q (w 0x118423b817d116d 0x75444584af06c6 0xb361a4851904bb 0xd5e245851d0871) (w 0xb36203836d059a 0x101c1668357122d 0x18f431484e9088e 0x972166c62706da)))) (q (q (q (w 0x189c28c8447080e 0x82416683f50692 0x97604f862b035a 0xbea061c36d0185) (w 0x10e421d8039022a 0x111c203825d0916 0x189c061862909d2 0x6b404786010412)) (q (w 0x182c04f839b0c56 0x83203fc07f0c22 0x13c42b4409f81ea 0x2041e683808187) (w 0x45626f80c28103 0x15f20d6c03f02b1 0x19603480650386 0x1c2a0e1c0230b5d))) (q (q (w 0x9043324209876a 0xb3627887ee84bb 0x1a221abc4ef1001 0x91c145438189e6) (w 0xe1e120851a8517 0x1921e6c45111f5 0xa9c3f140658376 0x61e22681868377)) (q (w 0x19ca083c4d5020d 0x2416f44a18526 0x13941cb841d108e 0xfbc10c84df0a6a) (w 0x1e5216fc293043e 0xa0c378441d9176 0x13de27488a489b3 0xf3227fc9810c4d))))) (q (q (q (q (w 0x10e21e6c83309aa 0xdb427f434b8696 0x1a28dc3cd09ff 0x147630c82070c1e) (w 0x151c14982990c4d 0xa661c1824b079a 0x146e1c1824b0a35 0x15661b180410d3d)) (q (w 0x3ac00687530145 0x92c18984a1022e 0x1286203844709d2 0x3cc4c9830502b5) (w 0xafc20f842308c2 0x3241c7456983aa 0x18042b482b50576 0x101c250862b03aa))) (q (q (w 0x146c15184ff088e 0x4a43ad40c98a3a 0x146c064862b0c52 0x32603f860b0a3a) (w 0x14cc29b85130835 0x9c064441b851a 0x134c26f82388193 0x32606482e889ff)) (q (w 0x26e206875d0135 0x146e18385590611 0x13b4122856300fd 0xac425383e28a3b) (w 0x18a4313860111e2 0xe0c27b83cd0532 0x1e0214cc24b06da 0xa4c075877d07a6)))) (q (q (q (w 0x31430043cd858e 0xf3631383cd07c7 0x128407988050c51 0x18ac0ea824b0626) (w 0x18ac0ea83cd07c6 0x182c30c82a30532 0x32403f851d0496 0x124052407f8c5a)) (q (w 0xa660ea81548193 0x1c9421b802d0aa9 0xf8e4da864e879b 0x1fa250c54710dd) (w 0x1a94084407f804e 0x129e19582dc8213 0x8ca03fc00100fd 0x10d2119c4d509c6))) (q (q (w 0x61a26ac4071172 0x90411941878482 0x5bc134892689ef 0x84c08085de8a3b) (w 0xdec33d40ff81fe 0x15661e086268203 0x38a2b4c2a50c3d 0x15c15c457d80c6)) (q (w 0x35406c8257016a 0x10ea2c9c00f0aba 0x136c28284ff0da6 0x13c42c784810a6a) (w 0x101c08886ea8903 0x3fe12b80fe8b1f 0x165613582790b4d 0xfd41b9850d078d)))))) (q (q (q (q (q (w 0x16860f7820e878f 0x134c26d850503b5 0xe642fb865683b7 0x17ca2d6c3ef0cf6) (w 0xb5418d45af81f6 0x19d41a087e085ab 0x30a1a0c3a70cc6 0x6bc32345bf89ca)) (q (w 0xd061a086630746 0xfbc288837907a1 0x7540e5892287a3 0x21e443286b70132) (w 0xdcc4fd83408397 0x53c099434187ea 0x9d4062820d0f32 0x154c2b28597012a))) (q (q (w 0x1adc15181ed0a9e 0x153c2b28094829f 0x12c423689988a9f 0x16ec0e483630966) (w 0x11b61ba894e8393 0x17ea28fc2410a3d 0x394078829b0d9a 0x322b2c8eb04ba)) (q (w 0x90428f85650ac2 0xab427f451f8c56 0xf0619b85330782 0x110c05b835907fd) (w 0x1941e5866901c6 0xf0414a828d081a 0x1562032c4f1020e 0x19408f81410db2)))) (q (q (q (w 0xfbc28f860b067e 0x196315839b0c02 0x25642fd829b135d 0xd6609f824110d2) (w 0x269407c803f0ab9 0x47c0be815502b2 0x30c11c80b902f6 0x1d41bd82030106)) (q (w 0xea05cc29b09e2 0x514022805f0796 0x14bc10086e68077 0xf0627f82390a66) (w 0x94c1e5c0850ab9 0x56407a803f134a 0xffe152827502aa 0x2ec18d806301b9))) (q (q (w 0x8e41e083e507d6 0x3400783ff023e 0xa6c2fd80b90076 0x17b415a80e501ce) (w 0x9d41ac860b03aa 0x18ac2a68065017a 0x184401dc4f10736 0x1a3c04581ca80cb)) (q (w 0x2e643c809704ea 0x1a3c10680150395 0x2ee43c809703da 0x13740ed8419072d) (w 0x99c2998537066e 0x180419f83ef0176 0xa8c2a6811f0172 0x2e631584290d6e))))) (q (q (q (q (w 0x11b413781a7068d 0xdd404b89070e0e 0x6140f6887d036e 0x1e6a05dc66d0d1e) (w 0x2ee0f680bb0132 0x19430880b90c31 0x2e613a833e80cb 0x45629981150835)) (q (w 0x15c1cb85bf02f5 0xcc41cb41b78046 0x218417b84dd0636 0x41c25b84b50886) (w 0x6dc00681450902 0x35405a80b7022a 0x9d430086f901b2 0x16ba083c4f104ce))) (q (q (w 0x206c297862708c2 0x51638f85da822b 0xd0449988db0d3d 0x133c0f880170586) (w 0x3ec34a85db0426 0x18041e587ec836f 0x47c06c81550faa 0x232c0f784d50902)) (q (w 0x65415f8213041a 0x111445b841f01e6 0x189c2038479086a 0x12942148107036e) (w 0xe6c0c3860b0442 0x6dc2e986268397 0xfbc1c8860104ea 0x88425284290396)))) (q (q (q (w 0x72e1cd81870c16 0x176a137c17700b5 0xbde30586270e26 0x111426a86550a69) (w 0x41e08382f708f2 0x6de30581b70c4d 0x11140c6834b097d 0x12640db840708f2)) (q (w 0xfac300831b04ea 0x72c08383ef07ca 0x1294214839b030e 0x1fa2083c4f10442) (w 0x4fc4ac4187868e 0x3bc2fd81d30c16 0x2e415b82bd0536 0x472083c10701ca))) (q (q (w 0x76c0b28861032a 0x47622683c3008e 0x1142fd81d3136d 0x93c05d80a3029e) (w 0x2d4006811d0c16 0x35437780d90b26 0x9d4134860107de 0x1c1c214807f04ce)) (q (w 0x47c43c80990546 0x2ee08386190d6e 0x1a3c1068015029d 0x2e405d411d83da) (w 0x21e43838099023a 0x1864214807f0546 0x1963088065020e 0x75407d878f0155))))))) (q (q (q (q (q (q (w 0x113c223860b0c4e 0x128431588a1048a 0x26a402d40ab8772 0xcc4430800d0336) (w 0x4041cc84dd0046 0x18041f780d90cf6 0x2ee1dc826704ea 0x1862080c24d02b9)) (q (w 0x75405d80ab10ca 0x128431581010c16 0x17b419f40ab8772 0x18ac080860b03aa) (w 0x2ac07283b90942 0x1a5a032c0650c22 0x188a055c6951376 0x1a52083c07f00ca))) (q (q (w 0x20fc281411d84ea 0x57622284d4829f 0x1c7c2ec416588f2 0x6de1c8841e832b) (w 0x53e1dc824b029d 0x4560a284dd0229 0x14dc26e84610329 0x45413381958a66)) (q (w 0x72e1b485fa822b 0x93e0e281d30982 0xc6a17bc7490ed5 0x127a19bc3e507d6) (w 0x136c10a43418772 0x206c1d7866f1052 0x11d210ac45108f2 0x1a543dc82c30316)))) (q (q (q (w 0xd2e20180fb0d62 0x5c3f688db0ab9 0x84c26781ef03e2 0xd6607d86950bb6) (w 0x133c1b984930695 0xd2a1c8c63d1202 0xa861fa83150542 0x9d429e83590569)) (q (w 0x18a430083911202 0x182c08a810707de 0x189c10384a50a32 0xd2e0ef8812822b) (w 0x71c15d435982ea 0x7de07781f6875f 0x154c2cf80411315 0x24cc0d584970bce))) (q (q (w 0x26432385450dca 0x25ec32982a308da 0x10c44c43c18f86 0x86c2fd80f30797) (w 0x7ec305823d03ee 0xf0420cc61907ff 0x1b7434943c18c16 0x219413385950242)) (q (w 0x12ac0ad441b8fda 0x3f40208417061a 0x16dc16188cb0aba 0x106c0b887ae88eb) (w 0xa8c38384750bde 0x106e1fa83f712f6 0x107430083c10832 0x129428c860b0c22))))) (q (q (q (q (w 0xeba08ac627022a 0x66440943af854a 0x97c06e406f80de 0x38a12dc29704b6) (w 0x1ba14bc351069a 0x77c0bd435181de 0x18c0778071031e 0xd7401e80430bf6)) (q (w 0xb5417383070612 0x5943148397057e 0x144c26e860b040e 0x77e08a881b0a22) (w 0xa6c14b880b0bf5 0xaf415a80e501ce 0x70c16a849d049e 0x240c35283970c02))) (q (q (w 0x14440ef8611083a 0x45423c881b09ba 0xd420efc2670c16 0x93c2fd834f06b6) (w 0x18042f681c503a6 0x1bc0c7825a852f 0x39c2fd836900c6 0x11e4308829701ca)) (q (w 0xd6212dc6010c16 0x39407385fb06d2 0x12741278069057a 0xcdc300825b0d4a) (w 0x99c0ef83ef07d6 0x77e305811508f2 0x23fc21b84cd1379 0x122c24c862905ce)))) (q (q (q (w 0x268212dc2bd049e 0xc2c184829f054a 0xf41738541122e 0x130403886290916) (w 0x5f426181e5088a 0xda4031835902f6 0x96c07280e70bf6 0xce4300847904ea)) (q (w 0xa8c11c861884b7 0xda41a542978536 0xaec07280e70bf6 0x55408f8069052e) (w 0x44c0bd849d049e 0x96c308821d01e6 0xfbc1f583370c02 0x19bc26984df0a0a))) (q (q (w 0x182c0ef874f0ff6 0xa32034c11508f2 0x63c0f440c38186 0x77e28287c6822b) (w 0x7a639584c70c79 0x77e39581df0ec9 0x1d94230845d0ad9 0x982127c4f50852)) (q (w 0x554042808b0256 0xc5423b80f504fe 0x1d9448b84b10646 0x135c055412b891a) (w 0xa6c0fb8611028a 0x17ec43282b50c32 0x75431382bd01ce 0xfdc09540ab8c16)))))) (q (q (q (q (q (w 0x18a20efc51903be 0x219430c81df0076 0x182c0ea84f50c22 0x18ac13380ab0812) (w 0x7a4314403b80d2 0x77e07185dd07e6 0x39407385fb00c2 0xad415e86190536)) (q (w 0x99c01d86a510ca 0x182c034862b03aa 0x16bc26e87c68077 0x93c3144145828a) (w 0x18440a2862700ca 0xec300841d052a 0x1a431581d504ce 0x454037403b8c16))) (q (q (w 0x7dc0718179069a 0x219415a86190536 0x39407385fb00c6 0x18ac0ea8267057a) (w 0x18a2037c6010c16 0x4ae095811580ca 0x18ac0ea85190c22 0x102419c86010c16)) (q (w 0xfbc1f5833700de 0x77a037c0690076 0x39407385fb00c6 0xad415e86190536) (w 0x180403786a510ca 0x75401d83ef066e 0x1a4315860b04ce 0x39c3c885fa8077)))) (q (q (q (w 0x1e1408a406f81ca 0x119c0f781f1002e 0x16bc34a85db0426 0x51607d8697040e) (w 0x136c269845f0875 0x18041f7819482f3 0x75401d814504ea 0x516034860b0c56)) (q (w 0x197c48c831f0f81 0x18620cac5330a0a 0x3dc4c98195047a 0x1d2c230827904d6) (w 0x18ac01d85370156 0x107430080690c16 0x2ae31381450c22 0x6440ce835d00dd))) (q (q (w 0x18ac23084871326 0x55408f817880df 0x8742a080f30916 0x1bc29884df0a0a) (w 0xa8c3c382bb0c52 0x189c305862b03aa 0x1b3a037c41d0c02 0x5e62438197047a)) (q (w 0x134c0cac23d0ac5 0x1bc30c81790a62 0x184405583eb066e 0xec27a8627028a) (w 0x1d9408a406f80d2 0x182c31581d508c2 0x4aa055c069040e 0x2ac29b83370672))))) (w 0x75401d8519040e 0x102430580690c56 0x11580de 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(3,136901547188405),(8,828737103931547669),(19,11342110805),(29,77380587467208199968333911),(41,72845344589573134576918664),(50,1139537713613406295),(52,9445872508950461874263),(55,77380587534775388518424663),(61,110621214004751793209720892),(63,16979255381),(64,117661972979867),(67,100616858050726),(70,92915443875892),(73,9334912789443322953897),(77,8191178622027588411537),(79,270245118056177705),(85,77380587575307785164480565),(86,76473118411300978417803400),(88,6789226038336976109631),(92,10805026869),(93,9335174014712974647349),(97,9335092936727086907549),(98,34088081924117),(100,118757994406021),(101,51131451678741),(102,8187772975),(105,999920074294010003),(107,923346238124040346),(111,999899184512630926),(123,7584186415),(127,14905424104259827433478),(128,136904701575337),(129,10773132750418941878293),(131,139103724535895),(132,1139511872942620841),(138,633901772531274972707611385885),(141,1049447026616762533),(142,454892702778335261),(145,1085493419445690537),(154,101167216959525),(167,1153058408100176040),(168,1085493417432424617),(171,7010591510949131485192),(174,72846488535441619373424808),(178,76473450461726243993059496),(182,9335043388883304947852),(185,1085497268072390852),(195,33854018585804027250196524),(197,55531914371117),(198,71335183677961894102442152),(202,16510279861),(205,1067474069577007261),(208,74357793388417197140197542),(209,1121523315171057833),(212,30239925592079),(214,26391030841351),(218,7047444454062500708488),(219,71335183677961896854233301),(221,7382458423),(223,10256777048639016419346),(225,108313439338637),(228,14610330262619115962409),(229,132505178595344),(232,4575211414528572563484),(236,7584145425),(237,1130531065322324030),(244,62129319952471),(252,1153058406153371748),(260,122060220833975),(266,77380587629366377950445736),(273,247606748421128088847904817158),(275,68725315854391),(278,136901480005804),(280,104465954168998),(281,124807321944247),(283,1107986675685302447),(292,131948308373591),(297,18135842856279375626797062),(298,33539064520742),(299,222105442885678),(302,104465886945415),(304,224851335888900),(305,1108009767241474203),(306,192970331111500),(311,918837137985609860),(312,47834259185671),(323,563003834994483255),(325,1139543212245295273),(326,139100905914525),(327,103915996954781),(331,135251876954175),(332,62125158744100),(334,9335097462319832473769),(336,1382798665925138419542511285910911044582162436),(344,463918595878346759),(348,12483657775),(356,1824004582959890438),(358,8892375605650314944687),(359,74357830281905344559308966),(362,1031444175731146949),(367,1139527816062607517),(372,16643711061),(375,463926292795170823),(378,9076798001593970188423),(379,74355727132375414616137815),(382,9076834030941080019078),(383,92918531563652),(384,418868853897297949),(391,1567320846287626268),(392,59928551669828),(393,1139511872942538909),(394,224306412503116),(400,9335137994716478775460),(406,9335174030110769184956),(411,139103053717710),(415,1318940),(416,140754200207543),(417,4058707082415199346758),(419,224854020571180),(420,7584014415),(426,563012082606972988),(427,8560329703775375245478),(446,135254628827351),(448,8191327264456402460838),(451,1031424931324543121),(456,307042983466207712221292044329),(468,122060287959238),(471,3154452512),(480,68915450196054862644101207),(481,132503634845865),(483,50583642497050),(485,2751758353),(486,33249260460533140584284164),(488,1139532766214004893),(497,508967237945114662),(511,125356607971496),(514,16322454104337234301960198),(518,12819292332),(519,88859848225856477404135430),(520,8389378095),(521,37783101318059662709833774),(522,1035927981732978822),(525,3671423181244344740444930734104605),(526,1153060607123431581),(534,828761848916770973),(535,1139511873076895913),(538,1085497268072390820),(542,8560329690577946525758),(543,8781695141205239062694),(544,125906229469331),(562,34156176249234388490338350),(564,623994323909329235074583462020),(566,51682885427219),(568,999899734134227086),(580,1135039063399170237),(591,140754200232119),(592,1139547611097522392),(593,596758434119235748101247860910),(595,116562259910788),(598,563017031214809165),(604,486444291267928132),(620,68725181423645),(635,124807321936041),(637,9335174030110970544343),(644,68725584339004),(645,2250741493062791380996),(650,9076816018191838306482),(653,279801652587444636142385905670),(654,30225322444884697820577798),(659,12617949238),(669,37782363340203724858834988),(679,3099179116718851145732),(680,136903694483510),(681,216055242866692),(682,243207025469734916),(683,218254266122244),(685,213858904293420),(686,222652312633348),(687,3318039),(689,135252279746741),(691,33853944789819433645621292),(692,8188207151),(693,3318037),(695,3186967),(697,3252503),(698,37480021204837825673134100),(699,1153060608666992819),(700,30240126918697),(701,9335043388884110278813),(702,999912929481719953),(703,3350811),(707,990879889488969789),(708,3350817),(710,8560329690579155214505),(711,8560329707623531487365),(712,56628070391815),(713,4462595626620964457488358242926598),(714,222105442828317),(716,3252519),(718,3350823),(719,216057927548972),(720,32989308690452),(721,217707194990636),(722,213861052039244),(723,222105241501740),(724,14765711573),(725,216060075294796),(726,77380587588826833606058141),(728,1040435979876753580),(729,3252549),(730,3285319),(731,222657145061452),(732,218259904036963),(733,217709342736460),(734,224307217989731),(736,3187055),(737,4132476041012858945552),(741,3318109),(743,1121531562716496053),(749,454900949786730537),(754,18135842856281025699545094),(757,3320796782121629925382),(766,27203967257159738794852358),(771,51132458647620),(783,67077793103919),(784,1135007172124975158),(798,56631157776466),(800,8389378110),(802,563012082606972964),(803,6308913214),(804,56631157776406),(807,67077793439806),(808,60477300727830),(812,34088551882774),(814,8892267485169968095374),(815,8188051511),(816,55531511914532),(819,32989040255012),(821,135802304004277),(822,30240126828564),(824,3320765255823988736044),(827,1153060607526084765),(828,118757793079431),(829,1139529467276443805),(830,105015844151461),(833,855785096552505513),(834,77380586962747861326274601),(837,46733808001044),(838,828762944334258270),(839,32989040254996),(840,8389361724),(841,3691397158),(842,454896551270432809),(844,45633759518740),(845,201766424133708),(846,33854018585810625662386222),(850,139100905971886),(852,101167352160420),(853,139102919516317),(855,34088551882790),(856,463926291520200745),(857,9076653869361651892396),(858,8389492828),(859,3691421734),(860,68723033915412),(862,68723033899040),(863,68727664943149),(864,4612235519708495314993),(865,136904768684215),(866,3726656680788855595061),(867,55531511914578),(868,29140078370836),(869,563017029805252677),(870,62126567981073),(874,136901480063140),(876,508962286787174438),(877,101167217918125),(881,6308741171),(882,51681207705638),(884,4501510013224797978668),(885,8560320698775009263749),(886,68727664902197),(887,990895282853224595),(889,72845455256526777146785932),(890,1031445275444158597),(891,115461003124883),(892,117110270566547),(893,136904768676021),(894,1121531562716471480),(896,990912327162527901),(898,62126433837088),(899,47832917008403),(900,1121531562716471465),(902,8389378103),(903,1153058410315186389),(906,14430150852),(908,136901949841586),(909,68725181480989),(913,562997787881807901),(915,9445872477612233072813),(916,62127104729096),(918,562996688168853533),(919,1121523316177813670),(920,1108004270018969747),(922,131957435981998),(923,8117414164280978440349),(924,4095641104608263618604),(925,56630687752199),(926,131398552305702),(927,508967237945180222),(929,8389509214),(930,563017031214735420),(931,563012082606833700),(936,56630687973398),(937,9076843046387410083975),(940,43985028849681),(943,62129319575569),(944,101167352037439),(945,74357498236005667501957255),(948,901179),(949,56631627538470),(950,1139540462862303355),(951,9076870068535266418886),(952,8389509182),(953,1130533264211607716),(955,8412665660499171803277),(956,563012082606710825),(957,6308716599),(958,564567155771016743521914978461),(959,3136320334185749331972),(961,382843355748802580),(962,31131979875570177766735876),(964,118209647976595),(966,45633893752854),(969,125358017388709),(971,62129320009798),(972,3691388975),(974,563012082741321813),(975,68916889244808477129572509),(977,8389361723),(978,8187682863),(979,37480832969667858198544428),(980,68726255427661),(982,2287643990610569142309),(984,463909248687333417),(985,1121522765549723795),(986,68726255394893),(987,56631425687559),(988,59380540940324),(989,56631426277455),(990,59380540940356),(993,770107),(997,8389091360),(1000,108312969494662),(1001,1769964133459124242),(1002,22542538678277),(1003,9076838520244908998791),(1005,118761684983879),(1007,55531042119757),(1010,74355948493304295439278116),(1011,33853944789827131569438764),(1014,222105241526313),(1016,68726255476821),(1017,9335115471767049961629),(1018,8191327264451435749414),(1020,1026939476592181380),(1025,609136625549358428175966994566),(1027,1040453574210543748),(1028,8117490733720645378193),(1029,8892267488468502978700),(1030,56628540227631),(1031,140754200223925),(1032,727939573918184966781059522583),(1035,68727060881502),(1036,563012083211083824),(1038,55531042029576),(1039,74357424381469331744735392),(1040,8892375604549394137252),(1041,9076770962951963558023),(1042,130298906689604),(1043,7969961814929762754695),(1045,8892375604550803300525),(1047,136901480038575),(1049,9335174032860353700024),(1050,1121526065091354820),(1051,450660955346235410771977764998),(1052,1108004270019092678),(1053,9445818464107209556049),(1054,1153058409308528824),(1056,55531914567716),(1057,56631627522084),(1060,549493036112338997),(1062,4026982432),(1063,999912929481842848),(1066,9194487876),(1067,14026326084),(1068,29140413816852),(1069,46732801359901),(1070,1040450275608510662),(1071,77380587539282839456940213),(1072,9335178530960543547549),(1073,136901815607474),(1074,4026982448),(1075,1108004270019068111),(1076,12349415569),(1077,118761551708365),(1078,72846488539946319787458735),(1080,8188182583),(1081,67077793439799),(1082,999917878962151559),(1083,3691397142),(1084,3691421718),(1085,139102651064477),(1086,454893802491289620),(1087,32988570296337),(1089,43985162919943),(1090,7584202769),(1091,1108007568822436055),(1093,62129789599785),(1094,68723033915428),(1095,136904701567145),(1096,1107986675685179539),(1097,968378385771675814),(1099,9335174032860353724600),(1101,563005483322351657),(1102,1040432681274720425),(1103,118760477753477),(1104,136904768659639),(1105,74355948497810644651122708),(1110,1121528813736091831),(1115,71335183677961894102401192),(1119,1040457421293019305),(1121,999917878961766535),(1125,47833319546887),(1128,14832083004),(1129,563003835330240562),(1130,9335097462319832539309),(1131,59928753053766),(1132,135802035544228),(1134,12148088977),(1137,117110539174035),(1139,116561924366501),(1140,9194569796),(1143,454892702778163205),(1146,1153060608667254963),(1147,121510263562405),(1151,60480052543575),(1152,60480052568151),(1156,563017029469773901),(1157,1918587496001439842308),(1160,62127776063527),(1162,68727664771117),(1164,3505273228957730586668),(1165,124809335447748),(1167,267425577478554614063253798956),(1168,1139547611097129129),(1172,17531416839961858464342022),(1173,135252212621487),(1174,3431499767861163425820),(1175,8707908163811694452869),(1180,1918587497101152796676),(1181,13503521126143398363185),(1183,68727060881470),(1185,454892702644117512),(1186,9076870068535266394247),(1189,56630687957060),(1190,549493036447842323),(1192,12282405028),(1194,3691380768),(1195,62129319895102),(1196,104465886945446),(1198,454910295165779973),(1199,56630687752233),(1201,224854221955118),(1202,56631157776446),(1203,68723168157744),(1204,56629546901545),(1205,463926292661051433),(1206,238717171281231877),(1207,10805035056),(1209,486445391383273513),(1210,8389492796),(1211,56628540252201),(1213,463926292795285545),(1215,62126568210473),(1216,55531042127892),(1217,68723436593188),(1218,6912958551),(1220,255045269358174298333732028420),(1222,8187945039),(1224,143617668984422448746939432964),(1225,62129655382057),(1226,68726724976693),(1227,34155475182880996567924780),(1229,62126568210477),(1230,68727060545581),(1233,30829748429675369062522886),(1234,27112497196),(1237,3763586205431351590988),(1241,454910295635566633),(1242,67627347927078),(1243,26391030702085),(1247,279256165937225769),(1248,25994192765705135744663556),(1249,118209782194323),(1250,50583239294981),(1251,14647097629632178044934),(1252,62128782958640),(1256,441403896880578610),(1257,4575211414528572620828),(1259,68727664844845),(1266,8389492795),(1276,1783494178157273166),(1279,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2651216,get4 s2651216 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2651216 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac06083c7132d 0xce415a82bb04f2 0xa8c0ea80f71326 0x213a060c52708c2) (w 0xf41f985fb036a 0x56c32f80e501ce 0x1f9207bc2a30576 0x17407b8619081a)) (q (w 0x3cc089811702f6 0x137c2828513043a 0xcdc060853109a6 0x184442f83d307d6) (w 0x75401d80bd022a 0x1bc30580690c56 0x14dc055861080bb 0x17430083ef083a))) (q (q (w 0x1ddc06c403b8076 0x114051405d8f3e 0xa4c1f7805c80d3 0x14fc0d7849680bb) (w 0x109c203845c80df 0xafc23080f3084a 0x10c3ac84b302b6 0x153429b40ab83ae)) (q (w 0xc1c00982d28183 0x246c20f40138616 0x182c4af861881ef 0xfdc15041138c52) (w 0xc9c17783910596 0x146435880fb0f72 0xdd42aa4115894a 0x32095c63d0c92)))) (q (q (q (w 0x38c1e6805f00ea 0x17e1f9829b0a7a 0x7140a9873d097d 0x17ec095805f056a) (w 0xc241ae80410086 0xafc16d88cb060e 0x189c23c80f705ce 0x97c070405f822a)) (q (w 0x664030840d02f6 0xfcc03ac07300e2 0x104021812b0bf6 0x8844658309007a) (w 0x101410640f785ce 0x133c26583750f6e 0x25b2095c63d0c92 0x16cc1b382d303a6))) (q (q (w 0xc7c2d585bb0b8a 0x1d42fd41458616 0x3dc0a2803d0086 0x1fc02f84bd0976) (w 0xfcc1738115094a 0x99c09583f507ee 0x74c2fd40758442 0x1d407280ef057a)) (q (w 0x15418d407584ce 0x1c4030806302f6 0xf402185fb00e6 0x1ce0a2830880ab) (w 0x17c25e84bb00a9 0x1cc02185fb01de 0x1fc09583f707ea 0x17e1738115094a))))) (q (q (q (q (w 0xd7402a84bd0319 0xe5c15f83070612 0x144402f8275067e 0x14d426d84dd0a26) (w 0x189c23c822100ea 0x1844173860b022a 0x79420640558076 0xda4031807101c6)) (q (w 0xf402185fb01de 0x4ac1f983f500e6 0xcdc300833904ea 0x129403f805507de) (w 0xb9c30581150442 0x215c25f40558c22 0x6cc0de82bf0236 0x14b43528231072e))) (q (q (w 0x86423c84d7081a 0x86c1ff81950db6 0xb9c01d81fb047a 0x15742ca405580aa) (w 0x44c02a862880bf 0x1542a6803a80ab 0xe74268405589ea 0x100c48089650a72)) (q (w 0x1d63c6875080e7 0x1dac03a822500e5 0x1e9c18340738546 0x2fc05740e38f7a) (w 0x4c415b8259000a 0x95c2bf81ef041e 0x16dc18a87390b36 0xfd429c80e30586)))) (q (q (q (w 0x21c14d817d12ca 0x6ac249811f12b2 0x53417389010ed6 0x1cc25285190c32) (w 0x10bc30840058c4e 0x1cc30c8241000a 0x189c02a82490c4e 0x13141cf8430800b)) (q (w 0xa8c32885410a8a 0x1a0c0844073891a 0xab404940878476 0x8044714087810e) (w 0xa7420f817b0fa2 0x97427b86830642 0xa8c30c82410127 0x2be23c84530536))) (q (q (w 0xa741ae865d00b5 0x136c006830700ce 0x36418e82c50636 0x34c1e888610b26) (w 0xcfc48c855d07de 0x9d413982570c02 0x1c1c111851d04ce 0x5340f6880d0e76)) (q (w 0x11e422982e70812 0x16e057896507e6 0x90423c84530125 0xafc42a816a8127) (w 0x10341e181510216 0x186412080930556 0x16e173845300b6 0x193c1c382a30c31)))))) (q (q (q (q (q (w 0x10dc2fd84c5023e 0x18ac246888511fe 0x1402a82e700b6 0x18ac039808c80b7) (w 0x16c20486110516 0x1862002c055000a 0x143144055810e 0xf0202dc107000b)) (q (w 0x146430586270836 0x13d401d854d094a 0xcfc02e407380b6 0x17602d80730c02) (w 0x1864278819500b5 0xada02ec00500ba 0x1a92039c29f04d6 0x8aa043c52b10da))) (q (q (w 0x7ac2cc86931022 0x99c0c082190b46 0xa8c03982b70576 0x39c46e85fa80e7) (w 0x91c084819f00e6 0x1540a680050852 0xb7a02ac05b00ba 0x16c02a8601048e)) (q (w 0xa9415a405580ba 0x1ce03b854e80bb 0x1841ae88e900d9 0x20da036c6a5010e) (w 0x8640bd81430142 0x137c28981db0726 0x3bc036853509ba 0x182c0e281d30bf6)))) (q (q (q (w 0x484020805e80db 0x5540ad82b500bf 0xafc0e188cb00da 0x108420f870701e6) (w 0x111423c82a311aa 0xec0028055080e 0x88405e860b00b6 0x1b601d84f50a9a)) (q (w 0x13c411e82370d49 0x3203bc6190a4e 0x45c0ed86ef0286 0x1084430833f0af6) (w 0x111423c82a311aa 0x1402a8077080e 0x1b42a686010526 0xec02d807709ea))) (q (q (w 0x17c0ad406d800a 0x12fa02fc86502aa 0x17c0e281d30396 0x3cc38382bf1196) (w 0x126421a82a3083e 0x18042a68407088a 0x1b41f783370a52 0x1402a84f500ee)) (q (w 0xee305805b0076 0x91c22082ff0159 0xec224858f00b6 0x184a002c00500aa) (w 0x183431a863912e6 0x1564b986268077 0x154318811d0c09 0x19ec30881ed0c16))))) (q (q (q (q (w 0xec1dc870f09ae 0x25ec31c403b800a 0x1402ac6350c1a 0x17e4bd862680b7) (w 0x182c02f86950c61 0x14c4133861103da 0x118402d870f09a6 0x1b64313403b8076)) (q (w 0x184431481290c56 0xec02a85470c16 0x14316403b800a 0x154450861880ab) (w 0x17c314403b8076 0xee424f86190c16 0xec22d84590a8e 0xec0a780548077))) (q (q (w 0x16c2a3862c80b7 0x153402d405f800a 0x14b41c9406d80be 0x92c2e784d70cd6) (w 0x17c22c806d0772 0x1c3a01dc03b00b6 0x15427485470896 0xee42d6405b8076)) (q (w 0x3ec13a866680bf 0x53c1a086110c32 0x182c313805f0c02 0x1e4a02dc05b00aa) (w 0x218c272839510d6 0x86a02fc3b9043e 0xe4c1cc84e50236 0xee402f82910a5a)))) (q (q (q (w 0xec27486fd00ca 0x2ea01dc05500b6 0x7b434a8275067e 0x92c12286110c32) (w 0x15430586270076 0x1561db86c28077 0x151202dc0fb1081 0x8c41c0829b07e6)) (q (w 0x19624c876e80bf 0x1842036c6990715 0x4844c840778496 0x23623086ec810f) (w 0x16ec4fc83d90a9d 0xe40a340938aae 0x150201cc43b0872 0x9b448c40a1936a))) (q (q (w 0xa0404f40ad84f6 0x2ae1b280aa813f 0x5042d881c1087d 0xcac25140af82ea) (w 0x1431140bb862e 0x132c4c0400580fe 0x7144b3405b80b6 0x38e13b866681a7)) (q (w 0x181a07bc4790869 0x9941fc4109864a 0xea417089688227 0x25a43ed86e4822b) (w 0x270208dc1290546 0x4760f680890122 0xe2a095c089138d 0x1b04432413186e2))))))) (q (q (q (q (q (q (w 0x14da0a0c5070546 0xe52061c8f50186 0x64c39b41438766 0x23fa0a2c19b084a) (w 0x123c3a14147891a 0xd7c44541519392 0xa142914153891e 0x1b1a0adc3470826)) (q (w 0x320bcc521098e 0x23c3454045808a 0xbcc032418190b6 0x50e1bb814280cb) (w 0xeb41e4835305a9 0x6362778377100e 0x64e1f683e70635 0xe4a0cbc27d10fd))) (q (q (w 0xee4053419987ce 0x9f4426419b848a 0x167c2c180e8833b 0x6f617d8802836b) (w 0x10fa0e1c36b1015 0x12ca057c0af0e6a 0xf3c28b41cb839e 0xe520e7c26309ce)) (q (w 0x6361bb8393031a 0x221a032c4ef00c9 0x264a0edc4eb076e 0x16cc00941df88c6) (w 0x796246873e8027 0x7de1fd83fd0635 0x150a032c44500c9 0xac178406f80de)))) (q (q (q (w 0x26a015c307061a 0xbe442e409b81da 0x88e27988908433 0xb72112c4ef0755) (w 0x16da011c0230662 0x146a11bc9a50652 0x188a11dc37306ea 0xbe43b142498002)) (q (w 0x13c43eb424f89e2 0x976278819484b7 0x12a41a283bd0d39 0xad42a18541034a) (w 0x1a4428386ed0652 0x80433e41a584ee 0x12443da80ac84bf 0x2b628381df0e8a))) (q (q (w 0x11e40b988f701ed 0x98e264869283bf 0x148c03d83290d35 0x14941de85070d22) (w 0x1dc432083450a0e 0x9961b1811280f7 0x157435a82c50621 0x125439c85a70212)) (q (w 0xad40c1852284ff 0x10ac114428184f6 0x9fc1ce81f3050e 0x1904383807507ea) (w 0x9fa03ac73b05ce 0x14f4236863d06e6 0xb9c39d8075054e 0x11cc165830680eb))))) (q (q (q (q (w 0x9fe2db8349067a 0x42435a832311ad 0xcf444185568213 0xdcc1ba867104fe) (w 0x178c3a183a70742 0x169c1a385a31232 0x76e1fd81da84ff 0x207a05dc32f0175)) (q (w 0x534055428590ce 0x10ec0d980388157 0x26ac26841b3897e 0x56c1f086b4850f) (w 0x171c18a85070826 0x129c0d9415b8b4a 0x101c2778117021e 0x6ce2228173086a))) (q (q (w 0xa2e19e833b0e85 0x138c100812302f5 0x69c0d784368247 0xa461e98586834f) (w 0x1e308824b000d 0x1a4a14ec2030e31 0xdc42f542a1810e 0xaae1c7838b06de)) (q (w 0xb0e23783db0a41 0x342162c2d70731 0x14437942cb84ce 0x72e23581ca80a3) (w 0xe60c3819f0071 0x1502169c3250d95 0xb5e151812904c6 0xb7e20384451055)))) (q (q (q (w 0x143c0f982a704b1 0xa9e26b819484b3 0x6c2177c3e70e01 0x7c44a641b18f32) (w 0xbe6141897485e3 0x189217dc0350461 0x48c44e4005800a 0x101c22382cd0486)) (q (w 0x18440f5888c8247 0x1b0a17fc0f304ba 0xc5e1dc8311888e 0xc4218ec54b1079) (w 0x2bc45f4311876e 0x2be2238243027e 0x97449081650659 0xb6616c831a82cb))) (q (q (w 0xc72188c3110c31 0x189218ec619048a 0x228418fc62300fe 0x18642238311063a) (w 0x8540db81648623 0x101c2a384790942 0x11f41164165888e 0x101c22382cd106a)) (q (w 0x20417f84e6836f 0xb7418c80d70a2e 0x22dc0ae802502ee 0x13a437684610842) (w 0x13643008507088e 0x6dc18b84070c46 0x97430881650c5e 0x9630c8311115a)))))) (q (q (q (q (q (w 0x18640128123015d 0x4fc1218230804b 0x70439a858c8103 0x10fc040844f0486) (w 0x2062278243027e 0xedc30a80270c2d 0x20422784e90e12 0x1de430840818202)) (q (w 0x35e1bb87f8815f 0x9406b889f0285 0x3cc32240d78772 0x48e27485628203) (w 0x48c0574143847e 0x176a057c60b0c4e 0xb1c1db80a70172 0x2bc317807f0c4a))) (q (q (w 0x48c308860b0c4e 0xec3bc862e815f 0x184430580d70c4a 0x2bc31186270246) (w 0x9404086190c56 0x152040c619048a 0x228431140558896 0x20402a8618815f)) (q (w 0x2e6078860080ab 0x18bc06bc2c71135 0x15431280af00fe 0x189c30c80810896) (w 0x223c0d14025804a 0x9630c80250c16 0x186401281430c21 0x1ba4171827e804b)))) (q (q (q (w 0x2060f686b880ab 0x2be27087530019 0x11605280c90089 0x48e18d81930589) (w 0x113c27487090c45 0x472013c625004e 0x7b41158229005a 0x1adc08f8356823b)) (q (w 0x9e44780268287 0x188a0aec2a30049 0x53c10f81f90202 0x99c13b86110496) (w 0x12942a580270852 0x182c0ae897f0a32 0x4ac1074101804e 0x1cb413880e90b0a))) (q (q (w 0x24ea0a7c36d03da 0x17040de81bb0672 0x160c2c080690b3e 0x101c110842901d2) (w 0x1c6c2fd80e50c4e 0x71c0a786110496 0xad415b81d3039a 0x9c305815d09d2)) (q (w 0x94080862b0896 0xee431183b70c4a 0x89c34e887080d3 0x92c3be828f033e) (w 0xf543088601067e 0x26cc16183d307be 0x188c03484090a4a 0x10a41db83b90c4a))))) (q (q (q (q (w 0x141c01280270c16 0x26fc30840698202 0x57427480690b9e 0x112c01280270c16) (w 0xe2034c1010c56 0x138c43884290916 0x1bec3128863044e 0x9dc13d826d0c22)) (q (w 0x18ac225806904ce 0x88427485070202 0x189201cc025004e 0x225c1db824b020e) (w 0x1a6274844b0942 0x19ec00780af0149 0x180404383ef0dde 0x9d413482730d6e))) (q (q (w 0x188c1dc85cf0c22 0x94274807f0e0e 0x111c01d40af84ce 0x9d419f80ae8077) (w 0x188c1dc85cf0c22 0x188c01d84e900fe 0x14c201dc60b00fe 0x13e418d85330666)) (q (w 0xeac05382f309ba 0xedc27488870752 0x2be13381d512de 0x123c232818b123d) (w 0x1514262850d0922 0x2bc1f9877b0a86 0x2be01284470c4e 0xedc2e7887d0c21)))) (q (q (q (w 0xc6a080c02509d2 0x22dc1f98483110e 0xbcc24581750a8a 0x101c397843b0342) (w 0x188c09581010c4e 0x168c08f812710f6 0x9cc35b85790c02 0x173c308827504d2)) (q (w 0xec31283b7015e 0x1a4315802509d2 0x18ac0ea82b50c16 0xe4317860b00d2) (w 0x26fa012c15d004e 0xde40cc402784ee 0x9e15180268073 0x21c401dc3450225))) (q (q (w 0xd5409a874680d3 0x4840c340af858e 0xfa41f8831a8203 0x1a44063820e820f) (w 0x31e13e81ed033a 0x5ca089c191125d 0x184209ac47905aa 0x3bc064414f901e)) (q (w 0x5760ff86108193 0x12c20b2c2451045 0xc320c5c4910f4a 0xe920c8c2d306c6) (w 0x69c11d828700fa 0x206418183050aae 0x187c0c581c9095a 0xd2428384910f4a)))))))) (q (q (q (q (q (q (q (w 0x264a0c5c041007e 0x62c209815b06c6 0x118c2dc415b8692 0x157403e84d11326) (w 0xc0c0e585a70b46 0xe840f484110746 0x141c0ad837307ea 0x8120adc041007e)) (q (w 0x85c308418b840e 0x66610d86108327 0x18420d0c21d0c21 0x91c30841a3843e) (w 0x4360868610834f 0x18420dbc23d0c21 0x7f430841bb83f6 0x7061448610837b))) (q (q (w 0x1842087c10f0c21 0x81c08c4117822e 0x72614986108233 0x18420e5c6d50c21) (w 0x1b6c30841f98e4e 0x7f6352861083f7 0x18420ffc7890c21 0x19dc30842058d52)) (q (w 0x8564958610840f 0x184210bc42d0c21 0xc4c308421b91b2 0x6560ca8610843b) (w 0x184210fc25d0c21 0x254430841b38366 0x8f615386108477 0x184211fc2df0c21)))) (q (q (q (w 0x1a2c47740af815e 0xec320424385a2 0x2aa01dc5070a82 0x682123c4a509ea) (w 0x15720e0c1bd0382 0x2552043c087035a 0xa0448c424b83a6 0x18ba12ec5070c82)) (q (w 0xca4239407f80fe 0x9dc29286ed04e3 0x5e6231817884f7 0x1aba143c2a30239) (w 0x8c20d7c1ab035e 0x7d404e4289881a 0x1ec4349822f005e 0x168c0c385730252))) (q (q (w 0x3ec138402f8546 0x5be0b78983132a 0x65202ac50700a9 0xfb4404419589e6) (w 0xa3e018892884e3 0x199a149c2690b41 0x47c449417f82fe 0xb0e391807e854f)) (q (w 0x26942d384950ee1 0x1abc0168658858b 0x90e0488242805b 0x141426288250a69) (w 0xb7e1b0877e85a3 0x2072043c0870b4d 0x37a018c0290062 0xa9448c42e3833e))))) (q (q (q (q (w 0x24fc40b84ad0ed2 0xbfe28386bf091a 0x4e2dd85c30025 0xa2c24983f70685) (w 0xc0e24683e28517 0x2082182c2a30349 0x16e216cc31b05b2 0x16ec20580930562)) (q (w 0x199c37686910a12 0x9dc28389091092 0x89c044809106da 0x15f2049c2770d1e) (w 0x5ac305430d81de 0x43e087860a82d7 0x1d7a188c15d0331 0x18ac31485fb03ae))) (q (q (w 0x11e023860a83af 0xc4e1db80250f65 0x176a0b3c1670c15 0xb1c02d83850d8a) (w 0x7341a343178d0a 0x258c15b82bd053e 0xd140c34319875e 0xc7626486e310e2)) (q (w 0x55a00ac01500e5 0x8140fd80f3081a 0x7ec20640738376 0x18020abc1bb05f6) (w 0x85410b85fb01ce 0x28c024801d0436 0x32024c1b701ca 0x28c11e81570dee)))) (q (q (q (w 0xf40394157836e 0x28c434860b036e 0x180407385fb036e 0x126072804902ae) (w 0x152039c7730a69 0x1563e1827f05ce 0x5920abc3fd10e9 0x89c03f416589da)) (q (w 0x33628380cc836f 0xa2a022c0f10089 0x93430541fb85da 0x182a10ac503040b) (w 0x784305422788ae 0x78e0f1860a83c3 0x182a11ec4550c15 0x1124305424d88a6))) (q (q (w 0xa2e226860a84ff 0x182a0f3c1e70c15 0x13430541dd83ba 0x12e025860a809b) (w 0x182a086c10d0c15 0x4dc30542418482 0x4e609c860a826f 0x182a09dc13b0c15)) (q (w 0x42c305413f827e 0x446088860a8217 0x182a0afc15f0c15 0x69c305413d827a) (w 0x58e0b1860a834f 0x182a0b0c1610c15 0x5340a4416982d2 0x4660a681188293)))))) (q (q (q (q (q (w 0x13a176c14d08b1 0x1294055404f829a 0x53608784228157 0x13ac1db82050a01) (w 0x7cc0d5831c85f7 0x21c44eb822b045e 0x320d5c5070546 0xc76120804b0446)) (q (w 0xc8627982410469 0x7760f181dd02f5 0xb1c33082910bb5 0xc08240fb81f6) (w 0x157c2ad809d0b16 0x84412b826904e6 0x474115812f041e 0x462001c1ed0452))) (q (q (w 0xf6420940218042 0x32082c2f90d22 0xa0c0824119808e 0x846139899a820b) (w 0x32115c23d05f5 0x596272837b02ca 0x1baa12bc7050c55 0xa0e13f84070222)) (q (w 0x17c1f9811f0fe9 0x77202fc48d0d1a 0x90419081690402 0xa4616d87148403) (w 0x85217cc1a70345 0x1b0a10ac547044e 0x4340d142fb847a 0xc8e01b88388643)))) (q (q (q (w 0xbda18ec13f0639 0x11c025800d0406 0x9431484ed040a 0x80c10280a88407) (w 0x18aa17dc2fb0c4e 0x17ec31781d9042a 0x29c19f80ef033a 0x186410280250c52)) (q (w 0x814053419d85f6 0x764072819c83b3 0x5ac20a8166833b 0x8d412f816883b3) (w 0x78c0b541698462 0xcbc2344215844e 0x189c11e8421029a 0x85c30083df02f2))) (q (q (w 0x5d431184e30316 0x854315800b02ee 0x202005c205008e 0x63c0c980118022) (w 0x536102823d02d6 0x2c0a6876b0c4d 0x18a408f814b008e 0x1fc1cd831f004a)) (q (w 0x5d40ce83b90c46 0x78c0b1400b8c32 0x1ca42fd414b844e 0x18a4173803d009a) (w 0x255c315404d804a 0x186400582a30296 0x2e10280250c52 0x13f43cb823d0c4d))))) (q (q (q (q (w 0x18a40a5862b0a96 0x1bda0a5c4ed004a 0x11f4300842109c2 0x80c0e586270586) (w 0x24fc3158227042a 0x4f4006829d0536 0xb9c102800b0296 0xe6c18f80250c52)) (q (w 0x6741dc862300fe 0x5ec09c800c8017 0x8140cc81bd02ba 0x24e049807e827b) (w 0x4f20a5c1370459 0x6741dc86230126 0x24e005814b0c32 0x8f431580af0c4d))) (q (q (w 0x340238167044e 0x188c03f82050622 0x2be049819d0772 0x58a008c2050021) (w 0x134315822701a6 0x188c03f82050022 0x2bc049819d0772 0x4414486188023)) (q (w 0x2e102800b0126 0x42c008c8430c4d 0x1864118840d009b 0x24e07980250c52) (w 0x42057c0e300fd 0x9431480af021e 0x3cc0ce83b90c46 0x1340a540af8016)))) (q (q (q (w 0x3cc05786190126 0x81401286290016 0x2e0ce83b90c46 0x18a407981110021) (w 0x6741dc8623004a 0xd944a540118016 0x78408985fb057e 0x854315823d02d6)) (q (w 0x1fa026c0250c52 0x52c0b340938f3a 0x8141138215015f 0x8f402680ae81a7) (w 0x34c31580930c4e 0x188c10280250c52 0x2c025819d0772 0x24c313404d8022))) (q (q (w 0x764113823d0c56 0x240258011009a 0x6741dc86230016 0x2610280250c52) (w 0x242a005c04102b1 0xe241c683df0faa 0x1d4415880970bd6 0x261403f836d036e)) (q (w 0x92c2fd40118252 0xee405380e501de 0x1c30c80110c46 0x94314800900ee) (w 0x944bb8628800f 0x1084046862e8023 0x100426284511066 0x1bb411b893e809b))))))) (q (q (q (q (q (q (w 0x3bc0eb40778d22 0x1dc317831f0336 0x18ac0f4834907ea 0x18a41cd84c5009a) (w 0x186412284ed004a 0x13600480070022 0x188a03bc1470c55 0x20cc450862f11a6)) (q (w 0x18a4026807708a2 0x186412284ed004a 0x3d400480070022 0x1a54106862701e6) (w 0xbb2026c009000e 0xe4c2a381650dea 0xfbc1a088a10772 0x9d43178601063e))) (q (q (w 0x1864026802504ee 0xe6c00480070022 0x9403b8628809b 0xd40a44077899a) (w 0xcfc41780a3046a 0x11444508623011e 0x7ac12284ed004a 0x1c008861900ee)) (q (w 0xbdc31440778012 0x186412284ed004a 0x7ac00480070022 0x13602680770c4e) (w 0x7c40f780f91311 0x1b241078213099a 0x24012862905ce 0x1360038277009a)))) (q (q (q (w 0x18ac24680b103c9 0x18bc18f83410a8e 0x4430c8245009a 0x18a400482e7000e) (w 0x122003c39b004a 0x263e587a302de 0x245400981971259 0x2416287ed13ae)) (q (w 0x261408485b70bc2 0x7ec000850705ce 0x18bc4af861905fe 0x1c316839b000a) (w 0x1af4087823a8013 0x4631387e70306 0x94418581dd1075 0x103c24587390052))) (q (q (w 0x141c3b5890113ae 0x39c008402985ce 0x25d423080290026 0x1674110854904fa) (w 0x4240fd8985062a 0xbfc315800905ce 0x18b4002862f0002 0x1f9a008c39b000e)) (q (w 0x1ad448a84610052 0xc542ce8011125a 0x88417389850212 0x15240fd80010a0e) (w 0x1431782ff0c56 0x241cd80070c5a 0x21c414080748013 0x141c00486190546))))) (q (q (q (q (w 0x18b41cd80050c5e 0x1d840d24009800e 0x46314813f0482 0x90427881bb0469) (w 0x440048629027e 0xe6c002862f0012 0x18a2008c0070c5a 0x18aa009c009043e)) (q (w 0x10940b980f30532 0x1184124840705b6 0x8e408f85070dda 0x4c0d2829b09e2) (w 0xe6c002862f0022 0x2431480070c5a 0x12600382e88053 0x188c1bd81cf0105))) (q (q (w 0x101c014800d0092 0x69414d825b09e2 0x18bc00486290026 0x1c316839b000a) (w 0x275c48c80548053 0x149437683290ef2 0x252024c50704ee 0x40a8810505e2)) (q (w 0x3e42b585bd03aa 0x83c4d283470ace 0xa40f5809f111a 0x33419480490c4e) (w 0x694376829f0a4a 0x141c008801304ee 0x1c31680050c5e 0x1862008c0090736)))) (q (q (q (w 0x143178011060a 0x24003862d0736 0x86c4a2800c8027 0xa0c0d3810f0622) (w 0x1ea014c40704fe 0x562024c2a30282 0x10c0e980ab0202 0x56c0c8825c8087)) (q (w 0x61a026c5070922 0xc6c031804d05c6 0xbbc02185fb04e2 0x9f41368601067e) (w 0x122c014804904ce 0x21c414083f307ee 0x188c00982a30cbe 0x186400486290a0e))) (q (q (w 0xe6c002862f0022 0x18b400080070c5a 0x24640374029800e 0x17c4283846f08c6) (w 0x11bc34e4043868e 0x5c413689e50282 0x61a024c50710e2 0xa044388141019a)) (q (w 0xbe2026c2a30a0e 0xb4c20b80ad01e6 0xa0412e81870086 0xc6a021c3f70a0e) (w 0x15c02c800d00ce 0x35405b80b502f6 0xeea02ac6ef01b2 0xcc18d80a507da)))))) (q (q (q (q (q (w 0x2cc05b800d00ce 0xcd4137403381be 0xcc07080d1055e 0x984074800f00d6) (w 0x1ad423783150b12 0x26406f805507a6 0x12443cc81ab0576 0x180419f8043033e)) (q (w 0x124026826704fa 0x1c1c1f983f507ee 0x4c151865f10e2 0x4430c80290c4e) (w 0x1431785070012 0x16003862d0736 0x1e00c80170cd9 0x12c0af83110019))) (q (q (w 0x9b40da4009808e 0x5a40b3400f84fa 0x11e410f81b28023 0x121408584208027) (w 0x11c025800c802f 0xa600286248033 0x62019c3bf13a1 0x18c18d40439386)) (q (w 0x90418e80108093 0x9fc203824f027e 0xcbc24481a28023 0x9fc08784210846) (w 0x6f40c9404d880e 0x15e044813080ab 0x702033c0f11011 0x6e40bd815501e6)))) (q (q (q (w 0x6f428a406b823e 0x1d64db89c480df 0x1de0fa837109a1 0x149429183db0acd) (w 0x1fe19c867080f7 0x21aa041c0f100a5 0x1802046c377076a 0x9dc13a862f10f6)) (q (w 0x80411180188127 0x28a04ac28b027e 0x12403840978482 0xc6a024c0ed0106) (w 0x79c029804906d2 0xaa40d785448093 0xe3c003855280a7 0xb40df811d0ae2))) (q (q (w 0x228a003c05703da 0x15e0be8273081a 0x26a038c0170fe5 0xfc4033408387fa) (w 0x1aac041831a80cf 0x14c2041c483090a 0xc6a04cc4dd052a 0x3741fe80cf0386)) (q (w 0xa5415680610136 0x18635580ed051a 0x18c02883fd08e1 0x1ca028c0ed06d2) (w 0x136c01181450042 0xc6a010c53501b2 0x14403086ab00ce 0xb34011816c80a3))))) (q (q (q (q (w 0x11fc203844502e6 0x8c47381728047 0x8e0ef80f708f2 0xa8c4df802d0a15) (w 0x3b402440618af2 0x11e420380708093 0x9fc21040638516 0x4dc20686b280cf)) (q (w 0x5e1198231002e 0x25dc30c824500bd 0x6a448881b080bf 0x22c4e040718552) (w 0xb72039c1ed010a 0x5ac213804b0176 0xab420681e30216 0x11e4120824d002e))) (q (q (w 0x2161208094802f 0x22e142837f0089 0xff41d880990135 0x20c061810705e6) (w 0x55c006408389de 0x8141db80a8812b 0x26631683130032 0x941db805f0c51)) (q (w 0x17e315862d0132 0x13ac10282270a01 0x21ac18d4099876e 0xedc275837710ce) (w 0x25ac313409b83b6 0x18a41db84fb08a2 0xcfc2a8409f804a 0x27c31784d9004e)))) (q (q (q (w 0xedc04c809b0c46 0x19a013c62d00be 0x9c014405f880e 0x141c364827a804f) (w 0x7b40d7807080cf 0x10c4147843280e3 0x272428682648133 0x1e642b4807100a6)) (q (w 0x1e41e287d280a7 0x165c34782b7017e 0x4cc13482590f86 0x84401680531346) (w 0x14e0f686930546 0x132426685690131 0x5fc4324071891a 0xa1c00a407984e6))) (q (q (w 0x31c0408667005a 0x20613b82a310f2 0x10f204cc0650269 0x1adc0a1811f07e6) (w 0x1034449409b8546 0x29e17a800c813f 0x125409282a50141 0x7b403988588143)) (q (w 0x17ea039c2a3005a 0x1aac024838d05be 0xf43ef802d023a 0xb1c18483070486) (w 0x1804170887b0c46 0xc14039809b0c5e 0x21430c828b0546 0xa431586270c52))))))))) (q (q (q (q (q (q (q (w 0x17ec13a80b88093 0x25c07286cd056e 0x88c11880190536 0x1862042c241027e) (w 0xa4024808500a6 0x131c2b440498c52 0xb3c0ef8062810b 0x180408f862b10f6)) (q (w 0x1cc35b862f00a6 0x1864203827f0102 0xa431484ef0022 0x12600280118092) (w 0x561068015041d 0x14e1da83770449 0x1862024c4290091 0x18e014839b0102))) (q (q (w 0x21e401680930029 0xe0c0f682a300e6 0x5630c80290736 0x1434003830f0ae9) (w 0x15742e5837100ee 0xc201895d01fe 0x20340168623023a 0x540f682a300e6)) (q (w 0x1864014839b0022 0x3ac04b400380c6 0x10c01440078006 0x2a2003c0070006) (w 0x6200ac0030482 0x12400a882705fa 0xa400184f30482 0x1c400b862a802b)))) (q (q (q (w 0xb1c149820f0c4e 0x13643c180570c5e 0x18043118275011e 0x440038015076a) (w 0x88427982410092 0xe014839b0006 0xe34187803303a1 0x21f41b881310b7a)) (q (w 0x17344ff812b00c2 0x24c4b185a30c46 0x1cc09389bf04d2 0x15e44bb82a30102) (w 0x18640f680790d6e 0x32003c0030736 0xc8c43386f90246 0x46279837d06ee))) (q (q (w 0x16406d82cb0569 0x139404f8893052e 0xc6c2fd83ad03a6 0x19e44618037006a) (w 0x13cc1be800302ae 0x27a00ac0eb014a 0x1094315811f08fa 0x7c00e824702b2)) (q (w 0x17ec027862703a6 0x22c4b584e509c2 0xc2798629050a 0x3ac052803d004e) (w 0x18ac22282d8802f 0x7431385fb048e 0xb84006881d0192 0xc43383ad0dee))))) (q (q (q (q (w 0xf4279837d004e 0x18aa00cc0eb014a 0x189c1238423088a 0x7c00d801d01f6) (w 0xdfc022800d0bf6 0x5400b801909c2 0x3ac05280110c46 0x460138003000e)) (q (w 0xddc104886b03ed 0xc0e3805c802b 0xb944c6830a802f 0x5c1298671007e) (w 0x1b2416084c907ae 0x60442d806d0526 0x543118019811e 0x1c008860104ea))) (q (q (w 0x213c2bd40118006 0x12140fb831b081a 0x1aac00180210906 0xb041b7807e802b) (w 0xfc41c7838b0636 0x18bc355801507a6 0x16c313826704ee 0x18ba00dc0030c46)) (q (w 0x74c03385fb00a2 0x6c12b82bd0e0a 0xa4c1d783190bc6 0xc311805b0d92) (w 0xe2c042862a803b 0x5431483d30046 0x9dc00d862f0142 0x188c02d862704ce)))) (q (q (q (w 0xa6c15340158006 0x3a40e982b5035a 0x17942cf81eb0b06 0x7400a8017041e) (w 0x2f400182930d92 0x20c314401581d6 0xc5c0aa86270f0a 0x144315854d03aa)) (q (w 0x82c31783cb0bf6 0x13d413b827304d2 0x2240138003000e 0x441da86230122) (w 0x141c06b807a8037 0x7342fd80510c5e 0xaf4382829f03a6 0xc00b8257056e))) (q (q (w 0x14ec0a8807a803b 0xca401d829f0566 0x35c28489750d22 0x7e00b80030a0e) (w 0x18a412380230c55 0x74c4a185910c4e 0x4ac2c1803f01d2 0x9c00185a30b3e)) (q (w 0x8607580bd0c46 0x74c31580510bf5 0x8414f82b512fe 0xc00b801f0c5e) (w 0x5e1cd8623003a 0x5540f5811f013d 0x5f407a81cd041a 0x1c00a801b002e)))))) (q (q (q (q (q (w 0x1e0088003076a 0xe00182750031 0x188c00180070c01 0xe0148011076a) (w 0x219a003c03905a9 0xed408781a70436 0x18a2008c00306ee 0xed404c86190236)) (q (w 0x16a419b801107ca 0x1cc400640158c5e 0x5e277821905e6 0x18a400cc48d05ad) (w 0x4400a86190c56 0x18bc2d48337002e 0x6541da83770522 0x2c2a940158006))) (q (q (w 0x2740178571039a 0x8bc17581f300fa 0x4a44b484950d26 0x2e15182d70926) (w 0x1ba00ac0150051 0xf2444340178006 0xed42d4821b0636 0xc08781a70022)) (q (w 0x460028625011a 0x19041f981150c51 0xed40c6401b8546 0x541da801b0522) (w 0x4600280110c4a 0x14641c9862111a1 0x1c0ff80948037 0x1c5414883b50036)))) (q (q (q (w 0xc3128377002a 0x560018194800f 0x140088625000e 0x4600181a6800f) (w 0x6e006804b03b1 0x4e40fe805502f5 0x11c0b5816703f2 0x4ec0fe401d8006)) (q (w 0x6c025832102ce 0xc188801d001a 0xff408b80a6801b 0x41c0d084d309ba) (w 0x7fc06085770a62 0x68a00ec0030392 0xc0cc401f8006 0x8e00181bc8043))) (q (q (w 0x7f2013c0030391 0xc0ff402d8006 0xce001814e805f 0x24e201ac003040d) (w 0xc10e40378006 0xf600181b28073 0x43a01fc003047d 0xc08640438006)) (q (w 0x1260018310808b 0x4a004c0030011 0xc08140138006 0x136001804c8097) (w 0xc02001c00300d5 0x1edc2fe404f8546 0x133426781f50f76 0x47c11782290dca))))) (q (q (q (q (w 0x32c02781c502c2 0xe3a028c2a307ae 0x3142ca81310592 0x4bc0b081c510ca) (w 0x156151811f025a 0x5ac0ee80230041 0x44024801b008e 0x6e12680430852)) (q (w 0x18ac00d80050015 0x1504016876c8037 0x4c0ef848b0936 0xae2009c00708f2) (w 0x279418d8187002e 0xd1401e846108f6 0x1dc438682810916 0xa8c009862f0a0e))) (q (q (w 0x101c01f806509de 0x1c314862b0052 0x14ac00f40138036 0x4402f827f001a) (w 0x4402640178086 0x14341de85428037 0x4e0098618803f 0x2402880550605)) (q (w 0x180400b800d0c52 0x4411580390a9a 0x1c31184a50086 0x110a004c2a30026) (w 0x122c18682f30006 0x120c25781f70636 0xd400e8461090a 0x12942a6840703aa)))) (q (q (q (w 0x18b427782470bf6 0x4c00c8629004a 0xa82001c62f0012 0x1d41c58131099e) (w 0x13c062827904d6 0x7544bf80030c02 0x1c311862f0012 0xaea001c2a30026)) (q (w 0x6c12381d5001e 0x18a4248899d0282 0xcc316893f0ee2 0xa8c00185190a96) (w 0x18a2001c013094a 0x4316802510e6 0xc7c312862f0a0e 0x4c00386230006))) (q (q (w 0x484131861e8003 0x13c15540038546 0x6140434007818a 0x55412a804103ea) (w 0x1a004c1590d26 0x430c40078546 0x1fe2000c029002a 0xddc38a83b5113e)) (q (w 0x464051400d8002 0xe401780eb008a 0x25a4314400f8022 0xea4008805305c2) (w 0x2341da800d03ee 0x3630c86230c4a 0x3600680150c49 0x260426380690c8d))))))) (q (q (q (w 0xa8c1ee801f0196 0x6fc2b7858a8023 0x133c1b881890096 0xe241c784b90cc2) (w 0x1ea401d4013858e 0x1804007862f002f 0x189c009801f0022 0x5a007c0010546)) (q (w 0x16d401540138fe2 0xfe44e985d10fbe 0xb4432f8871068a 0xb1c15183d3003e) (w 0x8a40188036802f 0x198426780fd10ee 0x9c00b8389071e 0x4c31782c70c02))) (q (q (w 0x4e00086270546 0x198426787ad0189 0x4c0088389071e 0xa8c007800b058e) (w 0x400686270c32 0x2401880068017 0x644bf81530026 0xa8c00781d50006)) (q (w 0x2c00686270c32 0x1431280150002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h48 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h112 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2651216 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1274 121),Z2488,(R (R Z3952 u48 48) u112 112)⟩,⟨(R u65 Z450 65),Z1518,Z2794,(R u65 Z450 65)⟩,⟨Z903,(R u36 Z1822 36),(R Z3102 u122 122),Z903⟩,⟨(R u21 Z1078 21),(R Z2112 u97 97),Z3469,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1341,(R Z2589 u122 122),Z4063⟩,⟨(R u76 Z611 76),(R u32 Z1558 32),(R (R Z2856 u117 117) u127 127),(R u76 Z611 76)⟩,⟨Z941,(R u37 Z1907 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z941⟩,⟨(R u21 Z1130 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u76 Z1428 76),Z2645,(R u36 Z157 36)⟩,⟨Z674,(R u36 Z1723 36),Z2909,Z674⟩,⟨Z980,(R u37 Z1970 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z980⟩,⟨(R u85 Z1170 85),(R u37 Z2284 37),Z3670,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1487 85),Z2753,(R u79 Z334 79)⟩,⟨(R u79 (R Z773 u75 75) 79),Z1765,(R u121 Z2942 121),(R u79 (R Z773 u75 75) 79)⟩,⟨Z1036,(R u36 Z2018 36),Z3327,Z1036⟩,⟨Z1220,(R Z2351 u48 48),Z3816,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1296,Z2541,Z4017⟩,⟨Z469,Z1532,(R Z2803 u117 117),Z469⟩,⟨Z920,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z3111 57),Z920⟩,⟨(R u21 Z1083 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3475,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2594,(R (R Z4134 u48 48) u112 112)⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),(R u63 Z1571 63),Z2863,(R u76 (R (R Z615 u74 74) u75 75) 76)⟩,⟨Z945,(R u37 Z1913 37),Z3198,Z945⟩,⟨(R u21 Z1141 21),(R Z2218 u75 75),Z3525,(R u21 Z1141 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1435,Z2677,(R u76 Z178 76)⟩,⟨Z687,(R u36 Z1727 36),(R u57 Z2925 57),Z687⟩,⟨(R Z985 u81 81),(R Z1983 u167 167),(R (R (R Z3313 u96 96) u112 112) u127 127),(R Z985 u81 81)⟩,⟨Z1189,(R u101 Z2304 101),Z3746,Z1189⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1501 32),Z2767,(R u79 Z346 79)⟩,⟨(R (R (R Z799 u12 12) u15 15) u48 48),(R u36 Z1774 36),(R u121 Z3027 121),(R (R (R Z799 u12 12) u15 15) u48 48)⟩,⟨Z1040,Z2047,Z3417,Z1040⟩,⟨(R Z1230 u96 96),Z2365,Z3821,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4041 u48 48) u112 112)⟩,⟨Z479,Z1544,(R u63 Z2815 63),Z479⟩,⟨Z925,(R u37 Z1875 37),(R u121 Z3137 121),Z925⟩,⟨(R u85 Z1106 85),Z2154,Z3493,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1388 u75 75),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4141⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1608 32),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z644 u5 5) u15 15)⟩,⟨(R Z957 u17 17),(R u101 Z1938 101),(R Z3206 u122 122),(R Z957 u17 17)⟩,⟨(R Z1154 u151 151),(R Z2222 u75 75),Z3613,(R Z1154 u151 151)⟩⟩,⟨⟨Z287,Z1447,Z2684,Z287⟩,⟨(R Z718 u74 74),Z1732,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z718 u74 74)⟩,⟨Z992,(R u101 Z1988 101),Z3318,Z992⟩,⟨(R u32 Z1197 32),Z2325,Z3754,(R u32 Z1197 32)⟩⟩,⟨⟨Z404,Z1507,Z2771,Z404⟩,⟨(R u76 Z814 76),(R Z1791 u33 33),(R u121 Z3040 121),(R u76 Z814 76)⟩,⟨(R u21 Z1050 21),(R u57 Z2074 57),Z3424,(R u21 Z1050 21)⟩,⟨(R u57 Z1245 57),Z2375,Z3825,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1337 u74 74) u122 122),Z2579,(R (R Z4056 u48 48) u112 112)⟩,⟨Z532,(R Z1550 u96 96),Z2838,Z532⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),Z3158,(R Z930 u81 81)⟩,⟨(R u85 Z1110 85),(R (R Z2169 u74 74) u122 122),Z3501,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1393 u75 75),Z2641,Z4151⟩,⟨(R u79 Z656 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2900,(R u79 Z656 79)⟩,⟨Z968,Z1958,(R u63 Z3225 63),Z968⟩,⟨(R u85 Z1166 85),(R u76 Z2265 76),Z3663,(R u85 Z1166 85)⟩⟩,⟨⟨Z293,(R Z1470 u157 157),(R Z2696 u100 100),Z293⟩,⟨(R Z723 u74 74),Z1757,(R u121 Z2938 121),(R Z723 u74 74)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z3322,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1202 32),Z2339,Z3773,(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z411 1),(R u32 Z1514 32),Z2790,(R u1 Z411 1)⟩,⟨Z897,Z1811,Z3096,Z897⟩,⟨(R u85 Z1066 85),(R u121 Z2096 121),Z3430,(R u85 Z1066 85)⟩,⟨(R Z1256 u17 17),(R (R Z2404 u15 15) u48 48),Z3902,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1277 121),(R u57 Z2490 57),Z3953⟩,⟨(R (R Z455 u74 74) u75 75),Z1519,Z2796,(R (R Z455 u74 74) u75 75)⟩,⟨(R Z904 u17 17),(R u36 Z1825 36),(R Z3104 u122 122),(R Z904 u17 17)⟩,⟨(R u21 Z1080 21),Z2117,Z3470,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1352,(R Z2591 u122 122),(R (R Z4115 u48 48) u112 112)⟩,⟨(R u76 (R (R Z612 u74 74) u75 75) 76),(R u63 (R u32 Z1560 32) 63),(R (R Z2858 u117 117) u127 127),(R u76 (R (R Z612 u74 74) u75 75) 76)⟩,⟨Z942,(R u37 Z1908 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z942⟩,⟨(R u21 Z1131 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521,(R u21 Z1131 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1429,Z2646,(R u36 Z160 36)⟩,⟨Z681,(R u36 Z1724 36),Z2911,Z681⟩,⟨Z981,(R u37 Z1971 37),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z981⟩,⟨(R u85 Z1171 85),(R u37 Z2287 37),Z3689,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1490 85),Z2764,(R u79 Z335 79)⟩,⟨(R u79 (R Z775 u75 75) 79),(R u36 Z1770 36),(R u121 Z2943 121),(R u79 (R Z775 u75 75) 79)⟩,⟨Z1037,(R u36 Z2023 36),Z3328,Z1037⟩,⟨Z1221,(R Z2353 u48 48),Z3817,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1305,Z2548,(R (R Z4025 u48 48) u112 112)⟩,⟨Z476,Z1533,Z2806,Z476⟩,⟨Z922,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z3112 57),Z922⟩,⟨(R u21 Z1085 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3488,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2607,(R (R Z4137 u48 48) u112 112)⟩,⟨(R u76 (R Z616 u75 75) 76),(R u79 Z1591 79),Z2875,(R u76 (R Z616 u75 75) 76)⟩,⟨Z946,(R u101 Z1932 101),Z3199,Z946⟩,⟨(R u21 Z1142 21),(R Z2219 u75 75),Z3555,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u76 Z1436 76),Z2678,(R u76 Z181 76)⟩,⟨Z690,(R u36 Z1728 36),(R u57 Z2926 57),Z690⟩,⟨(R Z988 u81 81),(R u101 Z1985 101),(R (R (R Z3314 u96 96) u112 112) u127 127),(R Z988 u81 81)⟩,⟨(R u32 Z1191 32),(R u101 Z2317 101),Z3747,(R u32 Z1191 32)⟩⟩,⟨⟨Z353,(R u32 Z1503 32),Z2768,Z353⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1775 36),(R u121 Z3028 121),(R u79 (R u76 Z804 76) 79)⟩,⟨Z1041,Z2053,Z3418,Z1041⟩,⟨Z1235,Z2372,Z3822,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4047⟩,⟨(R Z480 u12 12),Z1545,(R u63 Z2823 63),(R Z480 u12 12)⟩,⟨Z927,(R u37 Z1879 37),(R u121 Z3138 121),Z927⟩,⟨(R u85 Z1107 85),(R (R Z2166 u74 74) u122 122),Z3495,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1390 u75 75),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4144⟩,⟨(R u79 Z645 79),(R u32 Z1614 32),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u79 Z645 79)⟩,⟨(R Z959 u17 17),(R u101 Z1939 101),(R Z3207 u122 122),(R Z959 u17 17)⟩,⟨(R u85 Z1156 85),Z2252,Z3635,(R u85 Z1156 85)⟩⟩,⟨⟨Z288,(R u21 Z1449 21),Z2686,Z288⟩,⟨(R Z719 u74 74),(R Z1737 u33 33),(R u121 Z2935 121),(R Z719 u74 74)⟩,⟨Z995,(R u101 Z1995 101),Z3319,Z995⟩,⟨(R u32 Z1199 32),Z2329,Z3756,(R u32 Z1199 32)⟩⟩,⟨⟨Z405,(R u32 Z1511 32),(R Z2776 u53 53),Z405⟩,⟨Z883,Z1808,(R u121 Z3041 121),Z883⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2076 57),Z3425,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u57 Z1248 57),Z2382,Z3854,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1338 u74 74) u122 122),Z2583,Z4057⟩,⟨(R (R Z533 u12 12) u15 15),Z1553,Z2839,(R (R Z533 u12 12) u15 15)⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3166,(R Z932 u81 81)⟩,⟨(R u85 Z1111 85),Z2170,Z3505,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1422,Z2642,Z4152⟩,⟨(R Z669 u69 69),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2902,(R Z669 u69 69)⟩,⟨Z969,(R u37 Z1960 37),(R u63 Z3227 63),Z969⟩,⟨(R u85 Z1167 85),(R (R Z2270 u100 100) u112 112),Z3665,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1475 85),(R Z2697 u100 100),(R Z296 u69 69)⟩,⟨(R u79 Z766 79),Z1758,(R u121 Z2939 121),(R u79 Z766 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z2000 101),Z3323,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1214,Z2346,Z3774,Z1214⟩⟩,⟨⟨(R u1 Z414 1),(R u32 Z1515 32),Z2791,(R u1 Z414 1)⟩,⟨Z898,(R (R Z1813 u97 97) u100 100),(R Z3099 u122 122),Z898⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2100 121),Z3443,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1265 121),(R u79 Z2421 79),(R (R Z3909 u48 48) u112 112),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1282 u81 81),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3954⟩,⟨Z465,Z1520,Z2797,Z465⟩,⟨(R Z906 u17 17),(R u36 Z1831 36),Z3105,(R Z906 u17 17)⟩,⟨(R u21 Z1081 21),Z2124,Z3471,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1355,(R Z2592 u122 122),(R (R Z4124 u48 48) u112 112)⟩,⟨(R u76 (R (R Z613 u74 74) u75 75) 76),(R u63 (R u32 Z1562 32) 63),Z2859,(R u76 (R (R Z613 u74 74) u75 75) 76)⟩,⟨Z943,(R u37 Z1910 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z943⟩,⟨(R u21 Z1133 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u76 Z1430 76),Z2674,(R u76 Z172 76)⟩,⟨Z683,(R u36 Z1725 36),(R u57 Z2923 57),Z683⟩,⟨Z982,(R u37 Z1972 37),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z982⟩,⟨Z1182,(R u37 Z2291 37),Z3690,Z1182⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1493 85),Z2765,(R u79 Z343 79)⟩,⟨Z777,(R u36 Z1772 36),(R u121 Z2944 121),Z777⟩,⟨Z1038,(R u36 Z2030 36),Z3412,Z1038⟩,⟨Z1224,Z2361,Z3818,Z1224⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2551,Z4031⟩,⟨Z477,Z1536,(R u63 Z2811 63),Z477⟩,⟨Z923,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 (R u57 Z3117 57) 63),Z923⟩,⟨(R u85 Z1103 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3489,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2610,(R (R Z4138 u48 48) u112 112)⟩,⟨(R u76 (R Z617 u74 74) 76),(R u79 Z1596 79),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u76 (R Z617 u74 74) 76)⟩,⟨Z954,(R u101 Z1936 101),Z3200,Z954⟩,⟨(R u21 Z1143 21),(R Z2220 u75 75),Z3557,(R u21 Z1143 21)⟩⟩,⟨⟨(R u76 Z184 76),(R u76 Z1440 76),Z2680,(R u76 Z184 76)⟩,⟨(R Z692 u142 142),Z1729,(R u57 Z2927 57),(R Z692 u142 142)⟩,⟨Z989,(R u101 Z1986 101),(R (R (R Z3315 u96 96) u112 112) u127 127),Z989⟩,⟨(R u32 Z1193 32),(R u101 Z2320 101),Z3749,(R u32 Z1193 32)⟩⟩,⟨⟨Z400,(R u32 Z1504 32),Z2769,Z400⟩,⟨(R u79 Z805 79),Z1782,(R u121 Z3029 121),(R u79 Z805 79)⟩,⟨(R u21 Z1044 21),(R u57 Z2067 57),Z3420,(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),Z2373,Z3823,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1325,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4054⟩,⟨(R Z481 u12 12),Z1546,(R u63 Z2824 63),(R Z481 u12 12)⟩,⟨Z928,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3150 121),Z928⟩,⟨(R u85 Z1108 85),(R (R Z2167 u74 74) u122 122),Z3496,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1391 u75 75),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4145⟩,⟨(R u79 Z647 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2890,(R u79 Z647 79)⟩,⟨(R Z962 u17 17),(R u101 Z1940 101),(R Z3209 u122 122),(R Z962 u17 17)⟩,⟨(R u85 Z1157 85),(R u76 Z2253 76),Z3647,(R u85 Z1157 85)⟩⟩,⟨⟨Z289,(R u21 Z1452 21),Z2688,Z289⟩,⟨(R Z720 u74 74),Z1755,(R u121 Z2936 121),(R Z720 u74 74)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),Z3320,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1200 32),Z2335,Z3765,(R u32 Z1200 32)⟩⟩,⟨⟨Z406,(R u32 Z1512 32),(R Z2777 u53 53),Z406⟩,⟨Z894,Z1809,Z3052,Z894⟩,⟨(R u85 Z1060 85),(R u57 Z2080 57),Z3427,(R u85 Z1060 85)⟩,⟨(R u57 Z1251 57),(R u63 Z2394 63),Z3866,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1339 u74 74) u122 122),Z2586,Z4058⟩,⟨(R (R Z534 u12 12) u15 15),(R u32 Z1554 32),Z2842,(R (R Z534 u12 12) u15 15)⟩,⟨(R Z934 u81 81),Z1905,Z3168,(R Z934 u81 81)⟩,⟨(R u85 Z1112 85),Z2183,Z3506,(R u85 Z1112 85)⟩⟩,⟨⟨Z141,(R u76 Z1423 76),Z2643,Z141⟩,⟨Z671,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2903,Z671⟩,⟨Z970,(R u37 Z1961 37),(R u63 Z3231 63),Z970⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3666,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1478 85),(R Z2698 u100 100),(R Z298 u69 69)⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R Z1760 u97 97) u100 100),(R u121 Z2940 121),(R u79 (R Z771 u75 75) 79)⟩,⟨Z1018,Z2011,Z3325,Z1018⟩,⟨Z1215,Z2347,Z3810,Z1215⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1516 32),Z2792,(R u1 Z420 1)⟩,⟨Z899,(R (R Z1814 u97 97) u100 100),(R Z3100 u122 122),Z899⟩,⟨Z1076,(R u121 Z2102 121),Z3446,Z1076⟩,⟨(R u121 Z1268 121),(R u79 Z2426 79),Z3910,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1288,(R u121 Z2516 121),Z3957⟩,⟨Z466,Z1525,(R Z2802 u117 117),Z466⟩,⟨(R Z908 u17 17),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u63 (R u57 Z3106 57) 63),(R Z908 u17 17)⟩,⟨(R u21 Z1082 21),Z2135,Z3472,(R u21 Z1082 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1358,(R Z2593 u122 122),(R (R Z4133 u48 48) u112 112)⟩,⟨(R u76 (R (R Z614 u74 74) u75 75) 76),(R u63 Z1566 63),Z2862,(R u76 (R (R Z614 u74 74) u75 75) 76)⟩,⟨Z944,(R u37 Z1911 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z944⟩,⟨(R u21 Z1140 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u76 Z1434 76),Z2675,(R u76 Z175 76)⟩,⟨Z684,(R u36 Z1726 36),(R u57 Z2924 57),Z684⟩,⟨(R Z983 u81 81),(R u37 Z1974 37),Z3301,(R Z983 u81 81)⟩,⟨(R u32 Z1187 32),(R Z2299 u173 173),Z3742,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1500,Z2766,(R u79 Z344 79)⟩,⟨(R u32 Z791 32),(R u36 Z1773 36),(R (R u121 Z2945 121) u122 122),(R u32 Z791 32)⟩,⟨Z1039,(R Z2035 u48 48),Z3415,Z1039⟩,⟨Z1227,Z2362,Z3820,Z1227⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2560,Z4034⟩,⟨Z478,Z1543,(R u63 Z2814 63),Z478⟩,⟨Z924,(R u37 Z1873 37),(R u63 (R u57 Z3118 57) 63),Z924⟩,⟨(R u85 Z1104 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2613,(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1601 u96 96) u127 127),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z640 u5 5) u15 15)⟩,⟨Z956,(R u101 Z1937 101),(R Z3205 u122 122),Z956⟩,⟨(R u21 Z1144 21),(R Z2221 u75 75),Z3602,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z190 u100 100),(R Z1442 u96 96),Z2682,(R Z190 u100 100)⟩,⟨Z705,Z1730,(R u57 Z2928 57),Z705⟩,⟨Z990,(R u101 Z1987 101),Z3317,Z990⟩,⟨Z1195,(R u101 Z2322 101),Z3752,Z1195⟩⟩,⟨⟨Z403,Z1506,Z2770,Z403⟩,⟨(R u79 (R u76 Z808 76) 79),Z1785,(R u121 Z3039 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1046 21),(R u57 Z2070 57),Z3422,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),Z2374,Z3824,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1336 u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4055⟩,⟨Z528,(R Z1547 u96 96),(R Z2829 u53 53),Z528⟩,⟨Z929,(R u101 Z1889 101),(R (R Z3155 u117 117) u127 127),Z929⟩,⟨(R u85 Z1109 85),(R (R Z2168 u74 74) u122 122),Z3500,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1392 u75 75),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4146⟩,⟨(R u79 Z648 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2896,(R u79 Z648 79)⟩,⟨Z967,(R u101 Z1941 101),(R Z3210 u122 122),Z967⟩,⟨(R u85 Z1159 85),(R u76 Z2259 76),Z3661,(R u85 Z1159 85)⟩⟩,⟨⟨Z290,(R u21 Z1462 21),Z2691,Z290⟩,⟨(R Z722 u74 74),Z1756,(R u121 Z2937 121),(R Z722 u74 74)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z3321,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1201,Z2336,Z3769,Z1201⟩⟩,⟨⟨(R u1 Z408 1),(R u32 Z1513 32),(R Z2778 u53 53),(R u1 Z408 1)⟩,⟨Z896,Z1810,Z3095,Z896⟩,⟨(R u85 Z1062 85),(R u121 Z2093 121),Z3428,(R u85 Z1062 85)⟩,⟨(R u57 Z1254 57),(R u63 Z2399 63),Z3868,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1340 u74 74) u122 122),(R Z2588 u122 122),Z4061⟩,⟨(R u76 Z610 76),(R u63 (R u32 Z1557 32) 63),Z2851,(R u76 Z610 76)⟩,⟨Z936,(R u37 Z1906 37),Z3178,Z936⟩,⟨Z1129,Z2188,Z3517,Z1129⟩⟩,⟨⟨(R u36 Z151 36),Z1424,Z2644,(R u36 Z151 36)⟩,⟨Z672,Z1712,Z2908,Z672⟩,⟨Z971,(R u37 Z1969 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z971⟩,⟨(R u85 Z1169 85),(R u37 Z2281 37),Z3668,(R u85 Z1169 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),(R Z2699 u100 100),(R u79 Z331 79)⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R Z1761 u97 97) u100 100),(R u121 Z2941 121),(R u79 (R Z772 u75 75) 79)⟩,⟨Z1031,(R u36 Z2017 36),Z3326,Z1031⟩,⟨Z1218,Z2348,Z3811,Z1218⟩⟩,⟨⟨(R Z429 u137 137),Z1517,Z2793,(R Z429 u137 137)⟩,⟨Z901,(R u36 Z1819 36),(R Z3101 u122 122),Z901⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),Z3449,(R u21 Z1077 21)⟩,⟨(R u121 Z1271 121),(R (R Z2429 u112 112) u127 127),Z3945,(R u121 Z1271 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
