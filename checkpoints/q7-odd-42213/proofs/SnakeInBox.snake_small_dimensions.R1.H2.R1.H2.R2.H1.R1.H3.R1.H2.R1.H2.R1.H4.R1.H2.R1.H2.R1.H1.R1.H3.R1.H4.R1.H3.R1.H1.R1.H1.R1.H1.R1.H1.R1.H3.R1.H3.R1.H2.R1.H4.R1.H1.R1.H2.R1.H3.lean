import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532067) (lf 14430150867) (lf 3342667)) (node (lf 112709673787525) (lf 1482805) (lf 15504023779) (lf 12214255651)) (node (lf 12282159239) (lf 103915996946589) (lf 130307497500845) (lf 1925187)) (node (lf 125906229502117) (lf 5436399685) (lf 139105067180221) (lf 125906229502117))) (node (node (lf 4630585349) (lf 12684992653) (lf 118761551708356) (lf 3178861)) (node (lf 13892968591) (lf 846777897163456660) (lf 1062977070778040484) (lf 917539)) (node (lf 14698127515) (lf 1564855) (lf 1076488969238724782) (lf 138552693194836)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 2105597) (lf 88859811120685952352403462))) (node (node (lf 1543577607) (lf 11745419407) (lf 972895731106496662) (lf 12214992950)) (node (lf 12013756563) (lf 855784546461073558) (lf 1071984270166999238) (lf 136350717116456)) (node (lf 10335993998) (lf 5704884293) (lf 67076786634802) (lf 15435956326)) (node (lf 26391030841352) (lf 15906480325) (lf 3244315) (lf 26391030841352))) (node (node (lf 1122313) (lf 97318457409704) (lf 68725718605909) (lf 12215091254)) (node (lf 117108525670533) (lf 16845889723) (lf 876643) (lf 116560447045686)) (node (lf 29139809902597) (lf 1630279) (lf 8389615675) (lf 29139809902597)) (node (lf 8560081976655523119240) (lf 13893165199) (lf 3309867) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 3288703013) (lf 14430134419) (lf 3244381)) (node (lf 95118293049477) (lf 32988906012708) (lf 55531981545509) (lf 1597603)) (node (lf 963870385950048390) (lf 851282596235411612) (lf 1067481769849749676) (lf 1597552)) (node (lf 8412490009117514285188) (lf 5369282628) (lf 139105000063164) (lf 8412490009117514285188))) (node (node (lf 2508919334607006007301) (lf 1433647) (lf 118761551593620) (lf 3162479)) (node (lf 936828446616682632) (lf 34088551858198) (lf 1892455) (lf 16912769148)) (node (lf 86322065875085) (lf 499761) (lf 62129722499121) (lf 15772336214)) (node (lf 127005875314855) (lf 1925327) (lf 3187075) (lf 127005875314855))) (node (node (lf 4764917767) (lf 16040452239) (lf 16711885015) (lf 14362476630)) (node (lf 3556941843) (lf 136901614280873) (lf 1071983720075411622) (lf 13087703092)) (node (lf 1335331) (lf 5704818693) (lf 1859795) (lf 1925232)) (node (lf 128104447402149) (lf 1695823) (lf 3227941) (lf 128104447402149))) (node (node (lf 2751537157) (lf 3691421747) (lf 12839492372788973043788) (lf 14362574934)) (node (lf 954862087049461892) (lf 1548349) (lf 1925347) (lf 12214689846)) (node (lf 55528894275589) (lf 5839052807) (lf 2056411) (lf 55528894275589)) (node (lf 385069) (lf 7583965263) (lf 3277117) (lf 385069)))) (node (node (node (lf 1335431) (lf 7315234853) (lf 51132995510293) (lf 3211615)) (node (lf 918828892453707908) (lf 101716973740197) (lf 55531914428452) (lf 14362632278)) (node (lf 172041) (lf 4228341815) (lf 62129856897071) (lf 16913031292)) (node (lf 30239321546759) (lf 647245) (lf 17248936127) (lf 30239321546759))) (node (node (lf 13221568645) (lf 4228243495) (lf 51682885648406) (lf 3342703)) (node (lf 936845489248239752) (lf 105015777091751) (lf 60480052543526) (lf 13087604776)) (node (lf 86321998758028) (lf 581699) (lf 62129789599792) (lf 126459138850916)) (node (lf 127005875298439) (lf 5436448837) (lf 3260675) (lf 127005875298439))) (node (node (lf 13355786375) (lf 62125695688745) (lf 6376104027) (lf 1925264)) (node (lf 5704425477) (lf 136351858458792) (lf 136904835899561) (lf 126455917625396)) (node (lf 811043) (lf 97926681115943859833552900) (lf 2039929) (lf 16913358972)) (node (lf 101716705222821) (lf 6375989319) (lf 3211559) (lf 101716705222821))) (node (node (lf 92918464454789) (lf 3691405331) (lf 17181638864) (lf 1925276)) (node (lf 3691175943) (lf 4094074925) (lf 62129722662989) (lf 138550679928886)) (node (lf 88255274414894044026257412) (lf 98531217821735768159698950) (lf 68727732019293) (lf 88255274414894044026257412)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 3342661) (lf 10994736881380318609442)))) (node (node (node (lf 873787397950718084) (lf 15906250925) (lf 50583239688212) (lf 3318163)) (node (lf 11745239183) (lf 846777897163571364) (lf 130307766132933) (lf 15436374118)) (node (lf 155037179535378) (lf 12819325111) (lf 16040911055) (lf 14227955796)) (node (lf 56628540137479) (lf 876635) (lf 17181917374) (lf 56628540137479))) (node (node (lf 13221666949) (lf 12819243183) (lf 119311441649815) (lf 1278096)) (node (lf 10134659219) (lf 855785096552530086) (lf 131407277777063) (lf 126455112319016)) (node (lf 10403111055) (lf 1630403) (lf 1007667) (lf 136354743648356)) (node (lf 26940786663461) (lf 7315497029) (lf 3178765) (lf 26940786663461))) (node (node (lf 11208417415) (lf 7583703085) (lf 4501428942933745877018) (lf 1277987)) (node (lf 99516339626131) (lf 12819341499) (lf 136355080077480) (lf 136351522422836)) (node (lf 1859747) (lf 125908377182341) (lf 140754200232120) (lf 1859747)) (node (lf 128105521225897) (lf 14027448519) (lf 3162411) (lf 128105521225897))) (node (node (lf 92368641532036) (lf 12148170899) (lf 17181638864) (lf 11274616867)) (node (lf 47832446984199) (lf 11658900734477227950124) (lf 68726792429613) (lf 14362894422)) (node (lf 99517145063557) (lf 1035945575865442498) (lf 68727664902236) (lf 99517145063557)) (node (lf 1925293) (lf 6107603027) (lf 3195211) (lf 1925293))))) (node (node (node (node (lf 155655) (lf 1925307) (lf 14698586323) (lf 3178833)) (node (lf 95118293082253) (lf 33538661834789) (lf 8634112179769926238370) (lf 12215148598)) (node (lf 14429642887) (lf 139100905971885) (lf 139104127393965) (lf 1597547)) (node (lf 125905692565637) (lf 4765294601) (lf 140754468946156) (lf 125905692565637))) (node (node (lf 2483200005) (lf 15906349229) (lf 118761551708308) (lf 3244397)) (node (lf 927837190414786694) (lf 1499191) (lf 1044961022799544484) (lf 1335408)) (node (lf 102814874558611) (lf 1564847) (lf 62129856946257) (lf 125358687682646)) (node (lf 100617059377319) (lf 1925325) (lf 2105593) (lf 100617059377319))) (node (node (lf 2617319431) (lf 16040452263) (lf 118761685827734) (lf 1179715)) (node (lf 14161240211) (lf 101717107974313) (lf 1071984270166999206) (lf 138549740404776)) (node (lf 12751945878) (lf 6778626117) (lf 2056419) (lf 136354877866086)) (node (lf 26391030824968) (lf 13758931085) (lf 3277083) (lf 26391030824968))) (node (node (lf 2751537159) (lf 97318457376912) (lf 68725718556749) (lf 1278019)) (node (lf 117110136348821) (lf 12550824091) (lf 1007723) (lf 117659958689846)) (node (lf 55528894308389) (lf 5839118407) (lf 2072827) (lf 55528894308389)) (node (lf 8560118005452542083208) (lf 16040714383) (lf 3326251) (lf 8560118005452542083208)))) (node (node (node (lf 1335429) (lf 4094042157) (lf 14698569875) (lf 3277149)) (node (lf 112710479093893) (lf 32988906012692) (lf 59930162274341) (lf 14227767331)) (node (lf 188437) (lf 1135011022429913260) (lf 1135037413930401964) (lf 16643981379)) (node (lf 1368103) (lf 4698177544) (lf 140754468831420) (lf 1368103))) (node (node (lf 9463472261) (lf 3288719399) (lf 1761367) (lf 3211631)) (node (lf 7674638247921714299016) (lf 30239925518358) (lf 56631493189671) (lf 98967321215016)) (node (lf 103914386186389) (lf 4161241136) (lf 62129789829200) (lf 14362214486)) (node (lf 127004935774343) (lf 1794243) (lf 3195139) (lf 127004935774343))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 16711885013) (lf 15302000740)) (node (lf 5704425491) (lf 101717040857256) (lf 136904835916005) (lf 116560312827956)) (node (lf 303139) (lf 6778560517) (lf 1859763) (lf 16643981419)) (node (lf 101716705222823) (lf 5436465223) (lf 3309861) (lf 101716705222823))) (node (node (lf 73733) (lf 3959857203) (lf 1576312102422495310) (lf 15302099044)) (node (lf 1237015) (lf 4094124085) (lf 2056427) (lf 15772074038)) (node (lf 88253503491431971867082756) (lf 6912794631) (lf 2056379) (lf 88253503491431971867082756)) (node (lf 483373) (lf 7583965261) (lf 3277119) (lf 483373)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 50583239802948) (lf 3244383)) (node (lf 9731956871) (lf 103916265447589) (lf 486444291670442020) (lf 15301640227)) (node (lf 1476558856) (lf 4228309039) (lf 62129856700463) (lf 117661971955796)) (node (lf 56628540153895) (lf 745549) (lf 16846282943) (lf 56628540153895))) (node (node (lf 11074117765) (lf 7449468967) (lf 47834259308566) (lf 3252619)) (node (lf 1543675923) (lf 105015777091735) (lf 56631426072614) (lf 116559507521576)) (node (lf 103364630364308) (lf 680003) (lf 62129655382064) (lf 15301697636)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 3293443) (lf 6715398561535624495238))) (node (node (lf 10134610055) (lf 7583703087) (lf 8255152219) (lf 1179760)) (node (lf 5704687637) (lf 4228358203) (lf 136355080093924) (lf 12080472116)) (node (lf 1351843) (lf 125908377247941) (lf 141303956054201) (lf 16643981424)) (node (lf 128104984289445) (lf 7449731143) (lf 3227943) (lf 128104984289445))) (node (node (lf 79174032212100) (lf 92484965266054652776169490) (lf 1769680) (lf 1278064)) (node (lf 5838659591) (lf 8389107765) (lf 68727060930637) (lf 14227767363)) (node (lf 99517413531813) (lf 127008023109831) (lf 68727732019261) (lf 99517413531813)) (node (lf 1433773) (lf 114912791199888) (lf 3211591) (lf 1433773)))) (node (node (node (lf 1089541) (lf 12684992677) (lf 119311307530437) (lf 3342687)) (node (lf 13892722831) (lf 846777897163571348) (lf 130307766132901) (lf 1925155)) (node (lf 155037179789339) (lf 1564859) (lf 16040911023) (lf 15772319828)) (node (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 17181819070) (lf 88858040197222780681601030))) (node (node (lf 13221798021) (lf 11879702671) (lf 118211661586583) (lf 1335440)) (node (lf 10403094675) (lf 855785096552530070) (lf 128108608413863) (lf 11275165736)) (node (lf 12819062935) (lf 1728707) (lf 811091) (lf 138553766936676)) (node (lf 22542605918217) (lf 7315628109) (lf 3293453) (lf 22542605918217))) (node (node (lf 13355901063) (lf 7583703081) (lf 14698569883) (lf 1335452)) (node (lf 117108525670547) (lf 12685107355) (lf 1925227) (lf 138550545711156)) (node (lf 1351717) (lf 954875284410613892) (lf 136904768684216) (lf 1351717)) (node (lf 128105521160329) (lf 16040730831) (lf 3195179) (lf 128105521160329))) (node (node (lf 147339658756109) (lf 12550856883) (lf 1859683) (lf 11275624488)) (node (lf 12282159251) (lf 103916399665309) (lf 110016382146554406048989228) (lf 15301640259)) (node (lf 125906229469349) (lf 963883583311200390) (lf 68727664902204) (lf 125906229469349)) (node (lf 1433763) (lf 5704933395) (lf 3244363) (lf 1433763))))) (node (node (node (node (lf 9518817198302440767492) (lf 1053944579064430754) (lf 14295916691) (lf 3211601)) (node (lf 112710479126669) (lf 29140480991253) (lf 1876069) (lf 1597475)) (node (lf 14429905047) (lf 139100905971869) (lf 1135037413930598604) (lf 1925315)) (node (lf 125906229436549) (lf 5436399625) (lf 1153060609606910140) (lf 125906229436549))) (node (node (lf 4630683653) (lf 15906218125) (lf 972894631594852500) (lf 3309933)) (node (lf 114908697059465) (lf 34638307581975) (lf 1062975421309026468) (lf 16644333688)) (node (lf 120407060603027) (lf 516157) (lf 62129856946225) (lf 126458199326806)) (node (lf 127005338443943) (lf 1695939) (lf 17249050873) (lf 127005338443943))) (node (node (lf 4764803079) (lf 12819226767) (lf 118211594469526) (lf 1597584)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 1044962122311188646) (lf 100067638165556)) (node (lf 12751945870) (lf 5167947781) (lf 2056403) (lf 138553901154406)) (node (lf 97318121824421) (lf 15906480269) (lf 3326235) (lf 97318121824421))) (node (node (lf 73735) (lf 97318323159184) (lf 1567303803656110156) (lf 1597596)) (node (lf 117110136283269) (lf 16845856923) (lf 1941739) (lf 125356540198966)) (node (lf 55528088969221) (lf 6912860231) (lf 16980599003) (lf 55528088969221)) (node (lf 8560118009301034123400) (lf 1071971074416623758) (lf 3277107) (lf 8560118009301034123400)))) (node (node (node (lf 1597573) (lf 7315267629) (lf 8043744303020015894674) (lf 3293533)) (node (lf 112711552966797) (lf 29140413874196) (lf 59380406698052) (lf 14228414548)) (node (lf 1543675913) (lf 1135011022429847708) (lf 1957999) (lf 16644595832)) (node (lf 30239724216359) (lf 5369282568) (lf 17249034479) (lf 30239724216359))) (node (node (lf 10000343173) (lf 4228259887) (lf 52232641372183) (lf 3260783)) (node (lf 936845489248256140) (lf 34088551759894) (lf 61029808136231) (lf 100066832859176)) (node (lf 103914386137229) (lf 1597507) (lf 62129789829168) (lf 136353804124246)) (node (lf 127005875364007) (lf 1053962173398220994) (lf 3227907) (lf 127005875364007))) (node (node (lf 10134560903) (lf 1450033) (lf 136354006221012) (lf 15436218470)) (node (lf 46732801122323) (lf 136351858475188) (lf 128108608659625) (lf 117659824472116)) (node (lf 319523) (lf 55531042086981) (lf 1728691) (lf 16644923512)) (node (lf 128104984289447) (lf 6376005711) (lf 3326245) (lf 128104984289447))) (node (node (lf 335881) (lf 3557187603) (lf 192420910940238) (lf 15436316774)) (node (lf 3691175955) (lf 8389107771) (lf 1941613) (lf 12214730806)) (node (lf 88255274414894044227608610) (lf 56630687948871) (lf 16846119099) (lf 88255274414894044227608610)) (node (lf 483375) (lf 1513271052884099148) (lf 3350935) (lf 483375)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 50583239802900) (lf 3277151)) (node (lf 96216999387271) (lf 103916265447573) (lf 59380406452260) (lf 15302156388)) (node (lf 1269787) (lf 1432179320012849198) (lf 61029808201775) (lf 125358553464916)) (node (lf 56627600613383) (lf 876621) (lf 17181917422) (lf 56627600613383))) (node (node (lf 13221601413) (lf 7449600047) (lf 51682885550102) (lf 3187075)) (node (lf 3422724115) (lf 101717107859607) (lf 60480052314150) (lf 117659019165736)) (node (lf 103364630364300) (lf 811075) (lf 1007715) (lf 15772450916)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 3326211) (lf 8486285992611741450374))) (node (node (lf 11208351879) (lf 3288703017) (lf 6376087635) (lf 16644178040)) (node (lf 46732801122309) (lf 4228341787) (lf 128108541542568) (lf 15772057652)) (node (lf 1368227) (lf 117111747289221) (lf 140754200363224) (lf 16912449648)) (node (lf 101716168319113) (lf 7449862223) (lf 3260711) (lf 101716168319113))) (node (node (lf 92368171745412) (lf 12282405043) (lf 2097368) (lf 16644276344)) (node (lf 5838921751) (lf 8389107757) (lf 68727060930605) (lf 14228676692)) (node (lf 95119098552453) (lf 127007486173319) (lf 68727731888189) (lf 95119098552453)) (node (lf 1417379) (lf 1728595) (lf 3342663) (lf 1417379)))) (node (node (node (lf 1409359877) (lf 11611185293) (lf 117112149942421) (lf 3309923)) (node (lf 113811198713999) (lf 828761849185206420) (lf 130307497435301) (lf 1335403)) (node (lf 10537361555) (lf 12819292335) (lf 131407143362735) (lf 14227996756)) (node (lf 88859811084653856798556166) (lf 1695949) (lf 16779165886) (lf 88859811084653856798556166))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 118761685926086) (lf 11275468840)) (node (lf 14161191059) (lf 828762948696850582) (lf 131407143526599) (lf 15771959336)) (node (lf 12819062927) (lf 1859779) (lf 811059) (lf 15435915366)) (node (lf 26391030841380) (lf 14027432133) (lf 3277077) (lf 26391030841380))) (node (node (lf 13356032135) (lf 97318524493969) (lf 16846119067) (lf 11275567144)) (node (lf 117110136283283) (lf 16845873339) (lf 893035) (lf 12214362166)) (node (lf 29140078370853) (lf 1026932878448541828) (lf 2056315) (lf 29140078370853)) (node (lf 6789194545579406164104) (lf 14027448463) (lf 3244331) (lf 6789194545579406164104))) (node (node (lf 86321394720901) (lf 12282388627) (lf 6913040483) (lf 12080021539)) (node (lf 14429642899) (lf 139100906021045) (lf 139104127590605) (lf 15302418532)) (node (lf 125905424130181) (lf 1035941177349128326) (lf 68727664771132) (lf 125905424130181)) (node (lf 1532079) (lf 6107619411) (lf 3260747) (lf 1532079))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 14698602707) (lf 3178845)) (node (lf 112711552868493) (lf 33538661720085) (lf 59930162520133) (lf 1335363)) (node (lf 118209782145159) (lf 139100905906333) (lf 1135037413930598572) (lf 917571)) (node (lf 6641602578041397330052) (lf 5436383241) (lf 140754468946108) (lf 6641602578041397330052))) (node (node (lf 4630814725) (lf 8707709976289488437388) (lf 117112082825364) (lf 3342701)) (node (lf 792713258540826760) (lf 34088551858214) (lf 1062977070777794724) (lf 16912449571)) (node (lf 981886983818403986) (lf 516145) (lf 62129856716849) (lf 14362173526)) (node (lf 100616656707719) (lf 1794255) (lf 3162371) (lf 100616656707719))) (node (node (lf 2617434119) (lf 16040583343) (lf 14564384981) (lf 14228258900)) (node (lf 1220629) (lf 136901614297257) (lf 1071984270166769830) (lf 12080144436)) (node (lf 12751913102) (lf 6778691653) (lf 2056371) (lf 917611)) (node (lf 101716168335525) (lf 1062963875027648652) (lf 3178789) (lf 101716168335525))) (node (node (lf 2751537159) (lf 1466419) (lf 1567320846287716428) (lf 14228357204)) (node (lf 954848892909928580) (lf 9224227824150620029082) (lf 1958123) (lf 126456051843126)) (node (lf 55528894341157) (lf 6912925767) (lf 16980598971) (lf 55528894341157)) (node (lf 8560118009301034107016) (lf 1712209) (lf 3309875) (lf 8560118009301034107016)))) (node (node (node (lf 1204359) (lf 4094009381) (lf 1744981) (lf 3342685)) (node (lf 918828891648401540) (lf 32988905898004) (lf 59380406698020) (lf 14362001443)) (node (lf 188425) (lf 1564735) (lf 62129856897103) (lf 16912449603)) (node (lf 56628003282983) (lf 5369266184) (lf 17249034431) (lf 56628003282983))) (node (node (lf 11074084997) (lf 7449485359) (lf 51682885648454) (lf 3285391)) (node (lf 936845489248256136) (lf 105015777091763) (lf 60480052543558) (lf 11274838056)) (node (lf 846763051944411276) (lf 565315) (lf 508967238280806448) (lf 138552827412566)) (node (lf 127005338427527) (lf 1679437) (lf 3252619) (lf 127005338427527))) (node (node (lf 11208302727) (lf 3288719401) (lf 1794139) (lf 1179755)) (node (lf 3556941829) (lf 136351858475176) (lf 136904835915945) (lf 125356405981236)) (node (lf 417827) (lf 55531042021381) (lf 137454121795762) (lf 16912449643)) (node (lf 128105521160359) (lf 7449747535) (lf 3162407) (lf 128105521160359))) (node (node (lf 92918464454791) (lf 3959873587) (lf 17248755921) (lf 1278059)) (node (lf 5838659603) (lf 68723570860085) (lf 68727060930661) (lf 136351656640566)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 2072701) (lf 88255274378863047984037892)) (node (lf 876603) (lf 14027448465) (lf 3178821) (lf 876603)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 46734747664404) (lf 3293535)) (node (lf 113809185431687) (lf 101716973625493) (lf 130307497681061) (lf 15435874339)) (node (lf 155035032051730) (lf 12819325111) (lf 13503516619794991923246) (lf 126458065109076)) (node (lf 56628540203047) (lf 745551) (lf 140754267521214) (lf 56628540203047))) (node (node (lf 11074183301) (lf 4058562945784431820814) (lf 119311441748119) (lf 3219847)) (node (lf 3025491222364862709779) (lf 105015642742935) (lf 131407277777095) (lf 125355600674856)) (node (lf 103364630315148) (lf 1614019) (lf 1007699) (lf 15301738596)) (node (lf 1384489) (lf 6241755205) (lf 3350935) (lf 1384489))) (node (node (lf 13355835527) (lf 62125695672361) (lf 8255168603) (lf 16912613500)) (node (lf 10182981059645083369476) (lf 4501284810151336230938) (lf 136355080093864) (lf 12080513076)) (node (lf 1466531) (lf 125907840311429) (lf 140754200363192) (lf 138555109113976)) (node (lf 128105521160357) (lf 6375989263) (lf 3309863) (lf 128105521160357))) (node (node (lf 92368641532038) (lf 12550840499) (lf 2097360) (lf 16912711804)) (node (lf 47832446984211) (lf 68723570810925) (lf 68726792429645) (lf 14362001475)) (node (lf 125905692598437) (lf 127008023044231) (lf 68726792364093) (lf 125905692598437)) (node (lf 1532077) (lf 5839167571) (lf 3162443) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 119311307415701) (lf 3342691)) (node (lf 11745222791) (lf 846776247694688404) (lf 1062977070778040516) (lf 1925283)) (node (lf 12550643867) (lf 12819292335) (lf 16040714415) (lf 136353669906516)) (node (lf 88859811120682653817520134) (lf 1679555) (lf 17249050873) (lf 88859811120682653817520134))) (node (node (lf 1105927) (lf 12819226791) (lf 118761685926038) (lf 12080775220)) (node (lf 14161207443) (lf 855785096552431766) (lf 131407143297191) (lf 11275206696)) (node (lf 104463940632718) (lf 1613893) (lf 679987) (lf 15772467302)) (node (lf 22542538801160) (lf 15906513101) (lf 3326229) (lf 22542538801160))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 137453652033690) (lf 12080873524)) (node (lf 99516339626117) (lf 12819325083) (lf 909419) (lf 13087719478)) (node (lf 55528357437477) (lf 1026937276495052932) (lf 8389615707) (lf 55528357437477)) (node (lf 8560118009301034123428) (lf 16040714439) (lf 3260715) (lf 8560118009301034123428))) (node (node (lf 95117487743109) (lf 6863008549520194945170) (lf 106993846205060452603936802) (lf 12080930868)) (node (lf 118209782145171) (lf 139100906021021) (lf 139104127590573) (lf 15436636262)) (node (lf 99517413499013) (lf 1035945575395639430) (lf 68726725247036) (lf 99517413499013)) (node (lf 1925295) (lf 5839151123) (lf 3293515) (lf 1925295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa823acc367085d 0x1d6e06f817f0602 0xa823aec2750575 0x10c23afc0df02f2) (w 0x14dc209476187ee 0xd1c24a47638af2 0x16c1f2476589de 0x1d9e11c823d028e)) (q (w 0x9a43b4c0d30515 0x1db612480a28ed7 0x14223b7c54b0985 0xf0414f817b02e6) (w 0x16523b8c54d083a 0x14e415447738a8a 0x1dde29f84308eeb 0x1de62c185450845))) (q (q (w 0x160a3bdc2690551 0xfdc20a477d8ac6 0x175631785d48eff 0x17e23c0c47d095d) (w 0x158c2c347838c6e 0x158c18185868f0b 0x167c2aa47878b42 0x1e2e19082be8f13)) (q (w 0xaea3c6c53b0921 0x1e4613a878f8642 0x5cc0bd87350409 0x6ac02f479382a6) (w 0x1e5e2d087848f2b 0x16223ccc1730409 0x9a4146479b878a 0x178430c85fe8f3b)))) (q (q (q (w 0xa6a3cfc1f10736 0x16dc2f147a184f2 0x100421145e383e2 0x1e9629e84908f47) (w 0x8123d3c3050b0d 0x1c3400c47a9842a 0x6a4263470d8d4a 0x1eb6182829a8f57)) (q (w 0x109a3d7c3190409 0x167c2ab47b18a9a 0x1ed616485568f67 0x105a3dbc4ed0b15) (w 0x153415e47b987ee 0x1ef62b2845e8f77 0x7c23dfc53f082d 0x49422f45e18bc2))) (q (q (w 0x9d43d641258816 0x1eb60b182888817 0x18ae1cd87830c55 0x16b23c1c5630b29) (w 0x142ee87c18c66 0x128c10f850a8f87 0xc0c10247c5893e 0x1f042fd47c785fa)) (q (w 0xa723e0c39b000a 0x9a414447998f32 0x1f2e29a848e8f93 0x117a3e6c2750539) (w 0x13f425047cf8242 0x1f4e29e82a68fa3 0x8123eac269054d 0x16d217fc2ff060e))))) (q (q (q (q (w 0x9e406243078b6e 0x16de29d848c8b6b 0x86c10247d78826 0x1d7414e829b062e) (w 0x9ec2a747d984ea 0x1e8606c87a08fb7 0x8123eec0d90815 0x37c20547df84f6)) (q (w 0x1f862b2854e8817 0xa2a3f1c2f30ed5 0x13bc37647e585e6 0x15ac10247e78dca) (w 0x1fae12d81c08fd3 0xbcc3f6c4f50af5 0x1fc6036838c8fdf 0x123f9c3470825))) (q (q (w 0x10522d6c5af0b5a 0x15f22d7c28d0a7e 0x47c0a147f585e6 0x1fe6174857c8fef) (w 0x1b3a3fdc06d0715 0xd1c37247fd868e 0x20061dc85788fff 0x5540d687df0575)) (q (w 0x200e06384188fbf 0x812402c2750531 0x34c3ce4807834a 0x1f0e3e181f09013) (w 0x2012405c10f0715 0xb143e6480d8302 0x204629c828a901f 0x1fd63fa82f301a6)))) (q (q (q (w 0x12322eec5dd03e1 0x17ec1cd48138a6a 0xc0417d82048bf7 0x151c16e8798902b) (w 0x14dc2be479989d6 0x20661a38388902f 0x1f3a40dc547053d 0x1efc146481d8ad2)) (q (w 0x208601b829a903f 0xa6a411c02f00e9 0x34c14648258436 0x20a6069865e904f) (w 0x4da060c0c104fd 0xb14402427f80fa 0x20b608f82e69057 0x1d72417c06d0c79))) (q (q (w 0x13fc2504831858a 0x20d619f84169067 0x169e2d485a70009 0x16722d4c0f50865) (w 0x13ac3f448378642 0x1fe63fc829a8fd3 0x20e60a5814f104d 0xeb241dc5690b39)) (q (w 0x158c2cb483d8242 0x210619c837a907f 0x108a421c2690555 0x14fc1554845818e) (w 0xd6425148478866 0x88c16e830c9093 0x2136179857a9097 0x4ca427c163037d)))))) (q (q (q (q (q (w 0x20c0564851823a 0xa2c29c857c90a7 0x213e036884e90ab 0x215e202827d0a9d) (w 0x216606d811d0189 0x4ca42dc31b0b39 0x2ec0a0485d8242 0x2186277857890bf)) (q (w 0x153a431c401087d 0xc2a172c2e505c6 0xc642ce42db85b6 0x5540fe856b0366) (w 0x216e2b5885a8633 0xc32432c2410145 0xfdc2d448678436 0xdec1ec847690d3))) (q (q (w 0x15521bdc05d0672 0x21ae25d837b0892 0x2a2436c2c50aad 0x20f2437c031006a) (w 0xce40a3814307c2 0x21c603681c0907b 0xf04250487384b6 0x10a243bc4a310eb)) (q (w 0x62c4384879867e 0x21f61ec847290f7 0x21aa43fc06d0225 0x14f4247486b8b46) (w 0x12ba441c28d1103 0x1562442c4330a76 0x152c25248878896 0x222e04c80ae9113)))) (q (q (q (w 0x132c446c4810989 0x22460418136911f 0xc32449c51b0409 0xdc06f880505b2) (w 0x9d4410882a912b 0x225e203843c9043 0xaf244cc33f0949 0xa8244dc05b00ba)) (q (w 0x87409b489d82b6 0x228629d84b2913f 0x156a451c4810985 0x13b42c248a58892) (w 0xfdc3fe8416914f 0x22ae277857a9153 0x1252456c3610991 0x132c2ad48af89de))) (q (q (w 0xa6c16c88669163 0x229c24a4867853a 0xa8414d815b0a8e 0x22ce0d682b8914f) (w 0x10d2450c8a10865 0x111c43148b586ce 0x2276063889c90c7 0x1ea245bc3670865)) (q (w 0x14426247a98472 0x22ee04f81469173 0xa7245ec54b0531 0xf1404848bf8a96) (w 0xc1e18380048123 0xaf2460c2190949 0x2640a348c38362 0x1ebe18f87ae918b))))) (q (q (q (q (w 0xa72463c1fd0619 0x90c15c48c9830a 0x158c18f85971197 0x1d7411f82bc8b2f) (w 0x209414e423f84ea 0x2336286859c904b 0x12ca467c7af0eb9 0x1f62468c36708fa)) (q (w 0x165c3e347d9847e 0x87405548d384ea 0x3c00380e691ab 0x236602c82b891af) (w 0x166246dc2190941 0x14e42ae82a9061e 0x237e2a184a491bb 0x1fa4102831b0b31))) (q (q (w 0x238e1a3873a91c3 0x2396019821d0311 0x21923b6c3e30ed9 0x54c472486580aa) (w 0x1486273852091cb 0xdf21bcc33906f1 0xcf4241437d8672 0x103619d840c8907)) (q (w 0xd721adc33706b5 0xcdc1af435d866e 0x6ce0aa81b286bf 0xdfa0dac1550369) (w 0x1394282437f8672 0x142627285088a0b 0x141a285c4e50a15 0x54c0c4450789ca)))) (q (q (q (w 0x61e0a981868313 0x212a060c2e30181 0x54c3d442e38b02 0x13ee26e84fa8f53) (w 0x66a0cfc14d033d 0x5340d0419b829a 0x6760a6819c8343 0xd42139c14f04e5)) (q (w 0xcc41b84351865e 0x5ae0a5816a86e3 0x11fa28bc4df0a2d 0x52c0b7447f89c2) (w 0x5c60a5817082df 0x20820b6c14b02d9 0x16944434821858a 0x1dc627287709097))) (q (q (w 0x123b3c23b0ecd 0x16ac00245b38b66 0x162d880048b57 0x7c22d8c5d903e1) (w 0x177c0f845d98bb6 0x176e2f2827283e3 0xe6a139c5e704e5 0x17e41cd45df8bee)) (q (w 0x179e2fe839a8bcb 0xe6a2fbc5ff0735 0x187c23f439b8c02 0x11fe30e847e8bf3) (w 0x18a22e7c6350b9d 0x18d42d845fd8c6a 0x177e31a85de8b63 0x17622d5c6370b55))))))) (q (q (q (q (q (q (w 0x18dc2f245d98c6e 0x172631985c88bcb 0x18b22e9c6330ba5 0x18bc00245ff8c5e) (w 0x7c631781f0800b 0x16ea2f3c62f0bcd 0x186430645bb8c32 0x183630c86168c03)) (q (w 0x17da2d9c6190b65 0x17b42e645f78c32 0x17162f685c48b9b 0x622dfc5ed0b7d) (w 0xe9400c45ed8e0a 0xcee19d8018874b 0x6219bc3370031 0x1c0c00c46178d0a))) (q (q (w 0xcb619680188c33 0x6219cc3390031 0xe7c00c433d867a 0xeae1d58018873f) (w 0x6230ec6b10031 0x1bd400c461f8dfa 0x18b638880188c53 0x62317c7090031)) (q (w 0x1b7c00c46338df2 0x18de37f80188c6b 0x62342c6c90031 0x199400c46458c8a) (w 0x5e00b83ac8033 0xeb2332c6890759 0x4c1d6400d801a 0xeb634f86648027)))) (q (q (q (w 0x120a2f6c69f0bd9 0x55c060448382b2 0x185e0a486168183 0xcb230cc69d0c31) (w 0x56419e432d8d0e 0x17e60a885f8867b 0x187223fc15108fd 0x1a5430f461d8cf6)) (q (w 0x18a634686288c3f 0x18ba316c6a90c59 0x1a44319462f8d46 0x18d634186348c67) (w 0x1a1231bc6990c6d 0x18ec32246658cfe 0x6632d80188c77 0xa32322c7df057d))) (q (q (w 0x58c44146858a7a 0x1ac627684a48d13 0x1b260b187a50511 0x1f0a36fc2f30ced) (w 0x58437ac26d04d6 0x62237cc28f0516 0x1bf614e8825005e 0x3400980170e19)) (q (w 0x6a426246ff8e9a 0x1c1611185868e07 0xf042a287098a12 0x1c463bc84230852) (w 0x15ac412830d0535 0x9a4145474d8a8e 0x5ec13c829c8fbf 0x239e1b386d09107))))) (q (q (q (q (w 0x10d41ff83690b59 0x5e414e48e98862 0x23b6179865e91d7 0x130a384c7090b05) (w 0xcfc21348ef8352 0x22ac29c87ac91e3 0x23d613382a891e7 0x29a47bc3e70161)) (q (w 0xa62122c239048a 0x239409b48f9806e 0x123c29a857891f7 0xfec1fc87c091fb) (w 0x1efe3df828a8f83 0x23fe0c781950f85 0x622480c5630b31 0xa6414d8037043e))) (q (q (w 0x240e2c585870a8e 0x16b2482c18b0379 0x364314490781da 0x242e13b882c9213) (w 0x14b2486c50d0b29 0x6f2487c4dd09be 0x1f3a488c14d0296 0x24562b28913880e)) (q (w 0x9e420480fd0189 0xaa248bc0d9023a 0x23d414f49198216 0x247613882a89237) (w 0x14fc154491f81da 0x248e0ad829e9243 0x17a2492c5670b0d 0x51a17cc2f903e2)))) (q (q (q (w 0x142de45e98126 0xf0401d835c8b7b 0x24a60718422924f 0xe3a495c07d0161) (w 0xaaa496c06d068e 0x13b4295492f8322 0x24c04180a69263 0x54424786929267)) (q (w 0xf5429549358296 0x241e0788906926f 0x123249cc0d70225 0x15ec3a7493b89de) (w 0xd7249ec4dd09c6 0x4dc21383c3006a 0x138c2bc493f81c6 0x250e2b0857c9283))) (q (q (w 0x25160b885b30b95 0x251e07e81030e19 0x2526199832f0825 0xa8414f8275059d) (w 0x253601284949297 0x2402301c5df0c05 0xcbc3fd494f8642 0x138424749518662)) (q (w 0x255629e84b292a7 0x255e116822b0559 0x6fa4a0c4dd1281 0x1f5a4acc14d0296) (w 0x250a4adc4f7069a 0x1b44ac495d85da 0xec4409857892b3 0x16f406b495f89ee)))))) (q (q (q (q (q (w 0x16f602484b281af 0x16f24b0c47d091d 0x11f424645bd808e 0x25360b2894c92c7) (w 0x16b430580cb08d1 0x161a234c5fb0bce 0x12324b2c29f0a8e 0x100421349678776)) (q (w 0x254e26e895292d3 0x25ae27c820b0af5 0xcda4b6c8130af5 0x15dc24a496f8076) (w 0x13e43e5896a92e3 0x25ae063829e89f3 0x3400b80130c3d 0x59403481c292e7))) (q (q (w 0x25d647d894a82cb 0xb024b7c15312dd 0xed43eb4977820a 0x138424649798762) (w 0xdcc1f2497b89ba 0xec41da876292fb 0x17dc31284fa876b 0x25fe17a87c28c4b)) (q (w 0x260612782550bc1 0x5c00680130c65 0x17ac18a49838e52 0x17ae2a1859c862b) (w 0x104a4c2c1030885 0x1f4056498787f2 0x262e06e84229313 0xb1440288210311)))) (q (q (q (w 0x263e19f838a931b 0x1e3a3c6c78d0825 0x264e13a8991820a 0xa624cac3df0b39) (w 0xa724cbc15702a6 0x39400c49998a8e 0x2394097499b81c6 0x4c317499d853e)) (q (w 0xce24cfc749002e 0x3744cd49a181ba 0x130412181b29337 0x13a424149a3898a) (w 0x23e647c829a8907 0x1e0c4d2c2470a41 0x102419d49a79202 0x26ae04281369353))) (q (q (w 0x263616288d31319 0xa6a4d6c31d1165 0x29a4d7c0e3102a 0x87c41549b18126) (w 0x158c469898d0b0a 0xa7a10fc2c50b3e 0x5aa4c6c8e50a9a 0x38c14f49b38b9a)) (q (w 0xd0c27b848c936b 0x26de1e0835c89ef 0x26e6198832f0711 0x26ee1898197054d) (w 0x241c4dec1990555 0x26fe2f085dd0b66 0x27061e783cb095d 0x270e19783350919))))) (q (q (q (q (w 0x2b24e2c15b0539 0xae2015c0af0056 0x21ac26149c78346 0x10324e4c4c110d7) (w 0x16942ac49cb817e 0x273e2d18558939b 0x153a4e8c4ef0a59 0x13bc4b649d3881a)) (q (w 0x275e1a3838a93ab 0x22e24ecc4ed094d 0x3430e404f809e 0x275617989d49173) (w 0x276e2878365095d 0x6224eec04d0c39 0x127a0c4c29d104a 0x232a4efc4cb0902))) (q (q (w 0x40430e48cb848e 0x36430e49e181f6 0x9d446c883093c7 0x279602c81b491b3) (w 0xc1a4f3c4cb0aad 0xe6c47480ef01e6 0x1ec01449e98bf6 0x166446587e893d7)) (q (w 0x12424f6c7af0b36 0x27be23e8491868e 0x20324f8c4470f45 0x37c464480d8602) (w 0x27d608082bc93e7 0x278a2dbc5b7082d 0x115420a49e381be 0x53c153445588a2)))) (q (q (q (w 0xcc42d449f7829a 0x34c20b49f98666 0x153a4fdc32f0666 0xbcc47949fd8902) (w 0x108401c842293ff 0xa6c13c896e9403 0x1bca501c4270542 0x9240a34a05882e)) (q (w 0x222414f4a078b36 0x28264fc86f69113 0x5ec14f4a0b888e 0x26e61f389b8941b) (w 0xa7a4e1c4ef1385 0xcc42194a0f830a 0x7142614a118666 0x285628c84c89427))) (q (q (w 0x109a50bc11d0cc5 0x3841964a19893a 0x111c2124a1b8176 0x287e2008a1d86b2) (w 0xcbc19881110715 0x287c3798a21882e 0xcbc199811d065a 0x288e33189f90dee)) (q (w 0x288c05d80df0659 0x28741964a238cc6 0x1bcc2008a1b023a 0x198c51186c713f6) (w 0x1c1a50dc9f90dee 0x1c3c50d86fb1386 0x282c50046fb8dba 0x270c2008a089387)))))))) (q (q (q (q (q (q (q (w 0xc143cb49c3865a 0x27ec36386631413 0x1bec36e89c30de6 0xc8c2cc46fb942e) (w 0x285e2d285631387 0x240250dc5a50f4d 0x14342574a1d8b3e 0x28961f384729447)) (q (w 0x1552513c4cb0aa9 0x16c21f4a298b46 0x15cc2464a2b887a 0x28b608184448ae7) (w 0x11d2517c35b0945 0x3d41554a318b46 0x10a424c85549467 0x26942cc47798ef2))) (q (q (w 0x99c2a749a58b2a 0x1d9e3b380ae946b 0x81251bc5451455 0x2a4057808304ba) (w 0xe2c03086430126 0xcc44a886af1372 0x28e619787010d0e 0x1bee37d8663023e)) (q (w 0x28e4196807d0c85 0x4cc09882fb122e 0x1b7437d89f90dee 0x31c0718a048c87) (w 0x1b1c19783330c86 0x1b7450586f313f6 0x89428546438cc6 0x1bee24084a28dbb)))) (q (q (q (w 0x190e32189b908e5 0x117a4dcc5a108e9 0xf6c2cd4a058ad2 0x10842a285829417) (w 0x1fb251cc3bd077e 0x88c28547ed85ea 0x28f62038a2a9477 0x15fa51fc25b0a61)) (q (w 0xbcc1444a4185e6 0x29161be843c9487 0x702523c407087d 0x6a40f14a498316) (w 0x293619082c09497 0xf9c23b4a4f8a9a 0x294e2d0877c94a3 0x61a52ac1a90579))) (q (q (w 0xcc44054a57843a 0xcc41998433065e 0xa6a52cc6f71017 0x111c52c4a5b8586) (w 0xb0c0bd87cc94b3 0xccc1978a2094bb 0x18a2510ca590de6 0x1c6c009800d002e)) (q (w 0x242e18d890a94b3 0x110c21f83771351 0xddc04987949353 0x297e04281308f2b) (w 0xaac18880b30f85 0x10ca059c2a71376 0x112c2aa47c387ee 0x298e01d818694c3))))) (q (q (q (q (w 0x12bc25982330335 0x299e240870294cb 0xfac2bc83b70711 0x38c14e4a6989e6) (w 0xc1a535c275058a 0x16d2536c0cd01aa 0x217a537c40501ba 0x16842cc485f8172)) (q (w 0x1ebc41f4a718a8a 0x3d43bb82a894e7 0x88c16c820494eb 0x267a53bc5870b06) (w 0x7724cfc749001a 0xa2a53cc037005a 0x97c0f046f58dea 0x129253dc07102ea))) (q (q (w 0x60c1ab8a7d8a02 0x1a8c2b487e9133e 0x299e2668a66933f 0x172407c892f02dd) (w 0x29fe2f085dd0b66 0x1482540c2110afd 0xa22541c24907c6 0x10ca540c2f71502)) (q (w 0x2a1607c82ab0096 0x290a543c3670965 0x22da544c14b029e 0x40430b4a8b87ee) (w 0x2a3e06c8658951b 0x19e253cc21714f1 0x205432c4a9192b2 0x2a1a549c69b0292)))) (q (q (q (w 0x123a543c151029a 0x96c4884a9589de 0x23ae07288ea9223 0x20940e487af0571) (w 0x9d434d8149053a 0x69c4fa41c98586 0xb0c0e480dd0c2e 0x2a5e3458a9104ea)) (q (w 0x2a5c07281c91521 0xb0c54841c98d16 0x5440a58490952f 0x2a1c4c8868e9533) (w 0x2a6434984cd0d2e 0x2a440e48a9704ea 0x81410b88f88393 0x5e401681e7062e))) (q (q (w 0x1d740d38a8f0c2e 0x1a6c0a482bd047e 0x79e16181c904ea 0x2a340bc802d03c5) (w 0x2e416181c9056e 0x185c06f86588393 0x2e40e482b900b2 0x726161827503ce)) (q (w 0xc7415f80fb1519 0xa740bc8a930346 0x72416182750536 0x78e0d688a28393) (w 0xa720e4c1c91521 0x6141ad41e78a9a 0x185e006835a862f 0xb3a451c1811065)))))) (q (q (q (q (q (w 0x1bc3ca4a8d836e 0x2a3e1e0835a8f2b 0x1674548c5450889 0x273a54bc3611527) (w 0x5345194a9b8892 0x7243408a33829e 0x2a7e2d18556953b 0x12c4259850d152d)) (q (w 0x185a0a8c151029a 0x5ec25184a10782 0x1a2c54c8693099a 0x111422383730c2f) (w 0x150c2a28569087e 0x29ec1ad4a978d36 0xb9425083c1040a 0x2a64349817b0946))) (q (q (w 0x51c0a1868b0eda 0x12f41bb84b7097e 0x52421f8445088e 0x101c30b44bd8d36) (w 0x146434d85490802 0x2a5c2ce851b097a 0x256433c81510d2e 0x27dc1878a9d0d1e)) (q (w 0x53c0a682ab01d6 0x21020a6c1c90d02 0x726261815187be 0x12f60a68a890cf9) (w 0x1c0a30bc50d0a55 0xb1c2ad46938392 0x53441c867c8edb 0x27de17487b692b3)))) (q (q (q (w 0x2a261e282250a11 0x298234bca870d2d 0x15142134a878b4a 0x2a660638878952f) (w 0xeec54ec3b30a65 0x81413d882c9543 0x6a426684c30a36 0x1a6c0a487af0902)) (q (w 0x1a0449a84ff0d2e 0x1a844888a330cf2 0xba432c858909da 0x52c0a785630512) (w 0x53433e84bd0d4e 0x12f6422828c8293 0x19f441c84470d15 0x19660a4868f029a))) (q (q (w 0x19640a5814f0979 0x1a2c200814d0cfa 0x5260a4868f12b2 0x17e20a5c33508fd) (w 0xf1436e414d866a 0xcd616288d8829f 0x1d3223fc1030f29 0x118c4ad44bd8ac6)) (q (w 0x19662a1899e8bf3 0x1e227cc20909f1 0x99203bc077000e 0x262a03cc26303e6) (w 0x167c3c24263880a 0x19e61d9897884cb 0xed233ec3b312bd 0x151450c43b588c6))))) (q (q (q (q (w 0xc142c3858b12ca 0x249c213468181c6 0x1e9c4b2858b0a8a 0x4da345c0e3060a) (w 0x5a4146468f9512 0x1a6e2d087828d2f 0x162a350c2c70aad 0xb142ac46a78782)) (q (w 0x1d3607a887e8dbb 0x1e561ff80ef0865 0x113423a483986ce 0x1f4e3e984b091b3) (w 0x12ba116c22f045a 0x244623e822f86ce 0x44a478c3f511e1 0x1cd44b9492781ea))) (q (q (w 0x25662b1854e926b 0x66a4adc53b0829 0x1844236495f8086 0x13c424649658bca) (w 0x2682278c53b0686 0x101c222497381ca 0x3dc13882aa92f3 0x118c40084129317)) (q (w 0x15f4012897e933f 0x25fe0a484150826 0xe324d0c2330a2d 0x8240b84a19879a) (w 0x34c06589449467 0x6fc089820901a2 0x25160a4806d0382 0x16721bcc37900bd)))) (q (q (q (w 0x1f2c4554a898a36 0x139c44947cb89de 0x1e0a551c4c91127 0xd243e047838b3e) (w 0x15dc27984150832 0x8cc2984aa58292 0x111c2104aa78456 0x296e13a8a5a9553)) (q (w 0x1da2555c2f50af9 0xfbc006476984d6 0x16844a74aad87e2 0x1c2427f8582955f) (w 0x2ace2a484269563 0x23fa37cc1490df1 0x5242d348ff8292 0x160a480048b4f))) (q (q (w 0x1f022d5c1490b55 0x52418347c18292 0x16b60a485ac860f 0x17822d9c1490b65) (w 0x5242f145e18292 0x17760a485dc8bc7 0x17622d8c1490b61 0x5240f845d98292)) (q (w 0x23a60a488e883e3 0x26023cfc1490f3d 0x52417c49818292 0x11a60a4846885f3) (w 0x241a06bc14901ad 0x5244df49078292 0x27a60a489e8937f 0x1bd2059c1490165))))))) (q (q (q (q (q (q (w 0x52453646f58292 0x5260a48a7e94db 0x1db253fc0db0c39 0x13443984ab589a2) (w 0x175c0ce4ab7899e 0x16cc2f04ab98b66 0x2af61b584b29577 0x130a55fc76f0579)) (q (w 0x2b0624081a9099a 0x2b0e0b785b30b95 0x66e2ee85d30335 0xe6a4e6c4491399) (w 0x58c1464ac5860e 0x79401781de958f 0x894111813683cb 0x201e0aa88069593))) (q (q (w 0x2b2e2ef860708c9 0xa2414580231585 0x60e0c184a69587 0x201218ac1f10629) (w 0x1ebc2ce4acd8586 0x2b461a08ac4959f 0x109a475c2c311d5 0x3d41544ad381ca)) (q (w 0x62c2644ad584d2 0x2b66028884095af 0x70a56dc0c70f39 0x74c5094add82c6) (w 0x1322509c4e909ce 0x13a427381b11136 0x28b61bb8a2c95bf 0x2262570c1930fa9)))) (q (q (q (w 0x34c0894ae382b6 0x2b9e27a879e95cb 0xaea574c1930381 0xe224f2c2b913ca) (w 0x2b8c1c54aeb86ce 0x139426c806d0386 0x1d42571c6bd09d2 0xe41ad4aed8b12)) (q (w 0xe8c15084a515df 0x127a578c4e909ca 0x7e4531c4a114c6 0x10c2579c4e909ca) (w 0xba414f4af581ee 0x139c275883695ef 0x7fc0fc826095f3 0x1cd43c984a095f7))) (q (q (w 0x13a4272820303fe 0x13a427388ee95fb 0x37c06c85ec91df 0xcac17482a10ce2) (w 0x139c275859d061e 0x7140e581ab049a 0x24842d441c595f6 0x71426141cb81ea)) (q (w 0x2bb20e2c4e909ce 0x2bb6174892185e6 0x13942758aff8656 0xc3c2ce4b01849a) (w 0x2c1627384eb1607 0x2c140e28b010da9 0x13942758920838b 0x72c394492185d2))))) (q (q (q (q (w 0x1d7c06c833906ee 0xa8433883610d3e 0x284c26489210daa 0x7640e684e909ce) (w 0x2bec0e2832b05d2 0x21020e2cb05049a 0x100455441cd8892 0x284e3dd843e8d3f)) (q (w 0x2aa60e281050dd5 0x34c1a38aed0f7d 0x9d422386d50e36 0x13ac5548a551426) (w 0x1cd40ec81a909ca 0x1bac47784e71582 0x1b52509cafb038a 0xafc13a830f15fe))) (q (q (w 0x284c420805b15be 0x6a447784c903b2 0x139c27581c50dd6 0x93427484e50752) (w 0xa1c20c41c595f6 0x139c275859c8753 0x284e582832a91df 0xae2554c24d1242)) (q (w 0x22da56fc2c304ea 0x8c0b54aed81d6 0x83c109848e95f7 0xd2c0b5848e8427) (w 0x19f41f6893b09de 0x17742e481b705f2 0x84c26d85d90c0a 0x14b429985110a1e)))) (q (q (q (w 0x1d443a482ed09de 0x11f412684e70d36 0x2c1419581c50e7e 0x2aa436a8afd049a) (w 0x13ac2d185948427 0x9b447f42f989ce 0x3e4450460584d6 0x84c13048a186de)) (q (w 0x1772109c1ff03f2 0x11842bc4aa98b92 0x2c0c1954aff8abe 0xd645788b0185d2) (w 0x129412684e709d6 0xa82581c4e909ca 0x93427384eb1602 0x2c1e07186709603))) (q (q (w 0x1294581835b1602 0x2c0627484e50746 0x2c0436a82f31425 0x1d440e981d909a6) (w 0x7e42d185a104c2 0x84c0e2824d03fe 0x7e61908598838b 0xa9a109c30f0b35)) (q (w 0x1652269c19312aa 0x71627384eb038a 0x11124aac3f70fe5 0x284e08287bb8f76) (w 0xb42580c06d0385 0x56c5804b0384ea 0x2c2e2f186309613 0x14c2586c5110f3d)))))) (q (q (q (q (q (w 0xd1c3dc4b0f8702 0x1af2589c0d31623 0x22ac1958afd04b6 0x29942d985d6962b) (w 0x299606987be8baf 0x16b258bc4ef0a65 0x15c1be4b1982ca 0x2a5258ec1471637)) (q (w 0x105a54ac47d02c6 0x56c2524b1f868e 0x2c8e48385dc9643 0xd42592c26b0511) (w 0x1efa593c3070be2 0x11ca594c0d3068e 0x11844c34b2b888e 0x1882597c347165b))) (q (q (w 0x9540e146218b62 0x180c1f64b3182be 0x3ec42c43ed8796 0x1622301c40504fa) (w 0x13ac5798859860a 0x13ac42c4af389ca 0x22b426b485989ca 0x58c39a8af315c6)) (q (w 0x62c0e188590daa 0x139c338887100da 0x1af412d82f909d2 0x1b41c748598e92) (w 0x17740c885ac915b 0x2bce12d853295c7 0x2bc2599c25b0655 0x1b5419082cf1612)))) (q (q (q (w 0xc3c19582e905e6 0x1d4435e840f11de 0x1af412d82f910b2 0x13bc39a8af18e92) (w 0x2cd63a488590ea2 0x38c584cb091295 0x248433886d5166f 0x1af4582832b05d2)) (q (w 0x96c59a871b05f2 0x1e7a490c7490d7a 0x7043758b2f031a 0x1cd42ce806d0642) (w 0x139c2758af1076a 0x14b41e7870109b6 0x21643a889210a66 0x1af2490c6bd0e92))) (q (q (w 0x1c6a17cc2f9166e 0x19c436a82f91242 0xba417682f305ea 0x21643a88b050656) (w 0xbe63a486bd04b6 0x1af62af84510af1 0x21663b0810b0efd 0x248607780f3060d)) (q (w 0x2bc62b082ef0af5 0x1d463a884e514a5 0x2c1453a8af90dd5 0x2cde02d8840966b) (w 0x1b5439a84cd1629 0x1d2417c876b1156 0x17b4063827e962b 0x194429d847f082e))))) (q (q (q (q (w 0x1d2417c83471276 0x1cd42668afc84ff 0x1b54338891704fe 0xbe458a82e905e6) (w 0x17b61a3893a84ff 0x62c26184cd0e6a 0x9fc29c8535054e 0xbe43a484e909ce)) (q (w 0x3ac51a82a884ff 0x13a4275840110c6 0x4c409e80a689cf 0xd6c01a80390062) (w 0x1e4c3388651094a 0x1dac45586d50e6a 0x13941d1820303fe 0x1d2417c81c509d2))) (q (q (w 0xe409b41c58e36 0xe8e1d1835b006a 0x1292275c47d0bd9 0x13ac2f6c7350f26) (w 0xbcc36a86710746 0x13a427281c505d2 0x1c6c13f873f05f2 0x80c477874909ce)) (q (w 0xcaa0e2c6eb03fe 0x12921d1c2f504b2 0x202439a86d502f6 0x105c19f8027069e) (w 0x15844dd89bf01a2 0x139426d85390a6e 0x71417c870109d2 0x1c6c13f873f0746)))) (q (q (q (w 0x1d440e2c91f09ce 0x1bac59a87290e92 0x119a13fcb0515f2 0x16b21a7c5e70c16) (w 0x94c3cf44e786d2 0x11402188468bcf 0x136c4b2404581ea 0xcfc2f646518e02)) (q (w 0x114435e898709de 0x13a4272820303fe 0x1d243a8827f05f2 0x16ac29c8a8489cb) (w 0x11b43288611133e 0x16a41e887510e02 0x344065827f07ee 0xb5408d44e989ca))) (q (q (w 0x247c13880b70237 0x841cd85c5060e 0x1dfc4938463008a 0x16a41e884e90f72) (w 0x136c57c86eb01ea 0x13941fb827f0e02 0xb5636a87290ea2 0xba439a815b0f95)) (q (w 0x9d452d8a5d053a 0x1d243a882f90586 0x13962ec85d089b7 0xf540e583270a61) (w 0x15fa274c3cd07a2 0x13cc1928327153a 0x136e58384da8bdb 0xba419287931235))))))))) (q (q (q (q (q (q (q (q (w 0x114435e857d09de 0xbe410181ff0abe 0x7fe3a4875104fe 0x15ec2bc83291539) (w 0x194427985ed0eea 0x13a433880e303fe 0x136c37580f504fe 0x1b5438d87490ea2)) (q (w 0x2b520ffc72905aa 0x1ca457c86eb160a 0xecc29541ff83fe 0x712101c4f30af2) (w 0x1d4457c86eb160a 0x6720e2c1ff0e92 0x41443141ff89ca 0xb561fb899e84ff))) (q (q (w 0x6e619581b90fa9 0x12c217cc1991141 0x106226dc231046a 0xddc26444e58692) (w 0x17dc0af85e089d3 0x18c07981128bdb 0x19c602581c08ca3 0x1b561ea83cd0a61)) (q (w 0x1bae06f80d90c3d 0x10ca380c6bd12c9 0x240238dc76107a2 0xdbc21947298b42) (w 0x6d21b7c921060e 0xc840a380550482 0x42c5084735949a 0x7bc2ed85408e7f)))) (q (q (q (w 0x42c38d41ef89c6 0x17844ae84610bf6 0x3441fb85b30b5a 0x183c23345db8196) (w 0x10cc217892108aa 0x105420b83b7065e 0xe5c233471b87ee 0x10cc0318670872f)) (q (w 0x7ba338c921060e 0x11844ae41ef89c2 0x15f23a4c5fb0bba 0x1e4e23087518abe) (w 0x11a23dcc10b0ec1 0xda433c897b08a2 0xfdc49683470fe6 0x10cc234c3d101a2))) (q (q (w 0x1ee43e5c3f70216 0x25ec1cd48a19622 0xfdc3388347165e 0x23be2fc80cb01a2) (w 0x1d1c194879312c9 0x10cc1e888ef04b6 0xfdc45085f90216 0x2c4439f8b110f72)) (q (w 0x7b43a486c28f73 0xc144ba41ed83d6 0x2286597839a8e93 0x1abc1fb842f06c6) (w 0x1abc45048ef8d76 0x23bc2168a190d76 0x24843a486c30bf2 0x31c2428551021a))))) (q (q (q (q (w 0x2c44068865d0d5e 0x15443a448ef8f72 0x228618388a09237 0x246c36185f906d2) (w 0x23bc3b0843307a2 0x344063848507ee 0x197435d86af0196 0x22823dcc7b91622)) (q (w 0xd1c234867912f6 0x32c06883d1125a 0xab419381c088d3 0x2c44234819100c6) (w 0x1d841fb85a913f2 0x8ac0d0446981ea 0x177a33cc1bf0386 0x119c38d860707a2))) (q (q (w 0x105420b83b708aa 0x18c089471b87ee 0x6fa477c921060e 0x3cc03184330096) (w 0x5c40f5827280c7 0x172c22986790a82 0x1b41b189e90ba2 0x24842d585b3029a)) (q (w 0xcc407980ef01ea 0x293248dc3b7085e 0x261e376897584ea 0x3d400281ef1235) (w 0x10bc19880f301de 0x26fe1b383491237 0x15ea4bac9750de1 0x26fc20b4a198ac2)))) (q (q (q (w 0xfdc2178281082a 0x7a40d049bf8ec2 0x19e451981710382 0x17442e5836703d3) (w 0x34408685ab0b66 0x3d43dc8281137e 0xcc43b080f301de 0x246a4dfc3f7085e)) (q (w 0xe6a48dc42f06ce 0x140f787f1079a 0x3bc07a832f1242 0x96c4c341ef885a) (w 0x6fc07a818b01d6 0x7bc01080270386 0x105c22a8651076e 0x26fc1fb84150502))) (q (q (w 0x261e08581ef90fe 0x19c41838a3300c5 0x172c0f446718b9a 0xda42d585b30ba2) (w 0x2844219806d06ce 0x7a61fb80d10196 0x9bc4c089c50385 0x5342d9854104ce)) (q (w 0x115c036836706d2 0xa8c167846d0732 0xf44063855103d2 0x19c430d89bf0866) (w 0x34406589871422 0xfdc14087b903de 0x2054507861c83df 0x6c40d6811d13c6)))))) (q (q (q (q (q (w 0xc8452687350286 0x1ee435b867b0cba 0x3d4356827501d6 0x261e0e281ef0ec2) (w 0xfc4090811d1171 0x1cd431e81430362 0x11342398321149a 0x1544490839b0792)) (q (w 0x1aec357842b081e 0xfdc20a8417076e 0x9d44c380eb08aa 0x7140f780f50d5a) (w 0x22e61fb84170692 0x261e21983830225 0x105c4c388b90cb9 0x105a45cc1ef07ee))) (q (q (w 0x22e24c3c3f7130e 0x2abc0f649bf8216 0xe6c22b854104e6 0x16cc18385ad0296) (w 0xfdc356836706d2 0x7b61e886bb0d5e 0x2054361822912fd 0x99c137829b060a)) (q (w 0x52c1cd84570a82 0xd9c1b485b3060e 0x15440f682a3059e 0x1aec357828107ee) (w 0xd040e283d10cf6 0x10441fb84330ec2 0x32c06880c70f72 0x7bc4df88b90cba)))) (q (q (q (w 0xe6c1b4830683db 0x10cc1e886bb0d5e 0xfbc1f249c588a2 0x814286809f0026) (w 0x47c047852b0c3a 0x4dc35f8121023a 0x252c0c281810266 0xecc1dd86c3060a)) (q (w 0x104c4e283af08c6 0x1adc33d855103da 0x32c06880c70f72 0xd843b088b90cba) (w 0x7bc1fb89bf0866 0x15dc14741ed838a 0x21c4118832a83df 0x9ac14185e11302))) (q (q (w 0x119c1cc84530a82 0x16cc0a588ef0c1e 0x17441b3867902ba 0x3cc07783830b56) (w 0x3d41db842f0662 0x1d8420b84151236 0x138c426414b87ee 0x11844f4828389ba)) (q (w 0x2c4448d83630296 0xedc21783310ec2 0x52e1fb8415082e 0x1b141c1caaf0db5) (w 0xca414786d68f73 0x8401381c304b6 0x42c1fb84170296 0x28920a5c1ed0ec2))))) (q (q (q (q (w 0x10ac21687f1089a 0x52c2a8840f130e 0x34c36387ca9173 0x18c2d982728f97) (w 0x2574243848b0a82 0x114422b86bd0826 0x10cc1e8896507ee 0x11a43e585f90216)) (q (w 0x1b4c36380cb07ee 0x42c0f4806381a6 0x103c46c41e981a6 0x1b6c234c5a104e7) (w 0x1f2e069842b0aa2 0x22e40f681e90295 0x25fc0c6894483d3 0x114422b895d06d2))) (q (q (w 0x3d42d483d108da 0x186c36987cb03d2 0x1b1c0a580630ce2 0x22e406581ed01a6) (w 0xb443c5406387ee 0x3ac49386c50297 0x9c0df818b0226 0x7b41fb80d1082e)) (q (w 0x7a603180690aa2 0x70c0f48329051d 0x3440348417004e 0xa3a031c3f700c6) (w 0x1f920f4c2f102ce 0x2abc3c786c304ce 0x261c07580f50d5a 0x18c35580d305a2)))) (q (q (q (w 0x2c7a0f6c55103da 0xc8c41f467181a6 0xbb450c47cb8a36 0xd241b18ac4907f) (w 0x23be12d890e9173 0x70a48dc1b10989 0x1e9a00ec01d0046 0x25162b186610b42)) (q (w 0x26fe27184e10a81 0x14aa4e2c5d10cf1 0xa3a4f4c3cb07a6 0x17a507c15d05e2) (w 0x8cc297405f8126 0x1b92297c2510382 0x9442ee4a11955e 0x11842fd425184ae))) (q (q (w 0xbbc5924a3388c6 0xe5e1c88396946b 0x22e252dc5390af1 0xd3a54ec34106d2) (w 0xcc52b4aa19542 0x2a82562c4a514af 0xae2550c6d508a2 0x2da57cc15702aa)) (q (w 0x19c1c540b781ee 0x64c25a4afd86d2 0x2c1e4778746960b 0x247258ac51b0d35) (w 0x13b459040f781ee 0x2c861e68388923b 0x1912102c1c50409 0x7143ec4645838a))))))) (q (q (q (q (q (q (w 0xbfe0e282fe8fb3 0x1f1240ac1c51029 0x71441e47c5838a 0x1ea60e287a8907b) (w 0x1f1a3d7c1c50f5d 0x71447047c7838a 0x234e0e288d291c3 0x32467c1c5119d)) (q (w 0x714009400d838a 0x5e0e280168027 0x87a4d7c1c5135d 0x7144f6421f838a) (w 0x29de0e28a7693db 0x2ab2539c1c514e5 0x7145674aad838a 0x7160e28806959f))) (q (q (w 0x1992403c21102e1 0x40415f4b25801a 0x2ce61e88964966b 0x18a59dc3130bc1) (w 0x1040e04063836e 0x2cfe1a3897a967b 0x16241e28ac90a11 0xf162b18305026e)) (q (w 0x2d0600680170c69 0x18525a1c0170c59 0x11b4189831103e2 0x5c009863683e3) (w 0xd842194b45801a 0x2d26143857e968f 0x2a125a5c0d30829 0xf3449b4a8584d2)))) (q (q (q (w 0x24de27786bd12ca 0x29b2590c3d11641 0x4c5924b4d950a 0x54c14e4b25802e) (w 0xe4c2364b4f82ae 0x5c30e43918722 0xc8c1024393801a 0x2d361fb8b4c96a3)) (q (w 0x1bc25a9c07d0079 0x1dd25aac6c51482 0xee416a857f064a 0xa225abc3f70826) (w 0xb0c0f64b598a72 0x2d76321896496b7 0x121c25585e30299 0x3dc4c585410626))) (q (q (w 0x3d45ab40b5816a 0x10cc086838c890f 0x2d74255c3d1079a 0x22225abc77f07ee) (w 0xba44aa86e502f6 0x2d5c35e879309da 0x104c19f877f018e 0x16a2444c1ed07ee)) (q (w 0x2d761fb8b5787a2 0x8cc4508b0f09f5 0x12c2d6897f0c46 0x2d41928329055a) (w 0x1e4c55580f50866 0x2d744b284570d7a 0x943218889016b 0x25743bf83f70826))))) (q (q (q (q (w 0x22261fb84130682 0x1d1437dc4cd0df5 0x255439d817b06ce 0x1b0c2d48413067e) (w 0xfdc44486f100c6 0x340098b429113 0x12bc26686e69143 0x1b941e883d5094e)) (q (w 0xa240ad848b12ca 0x15f43c985390a6a 0x1b145aa82f309da 0xcfc32180630d5a) (w 0x25fe1fb88890826 0x105420980250169 0x190c4bf895d07ee 0xee42438b54816b))) (q (q (w 0xfdc4448413016a 0x2b0c104832a816b 0xbc42f042098512 0x34c36d448785d6) (w 0x222420a80b512ff 0x12ac4b240b587ee 0x12ae3bf83f71292 0x2b3c286852b0e6d)) (q (w 0x157417482a102e6 0xee416a8b4f0afe 0x2974255834d0762 0x104c3bf80c703da) (w 0xb5605a8b5b07ee 0x2d6c16a84570ff1 0x1dfc06380b504ea 0x104c24287fc85ab)))) (q (q (q (w 0xb543bf80d307ee 0xee645b86d0869b 0xfdc1b0842d14ce 0x42c219442d8d9e) (w 0x7b4069834d085a 0xb543bf83f7016a 0x18b440a875e85ab 0xae408080fb0346)) (q (w 0x9d4190878f15f2 0x2974063877e869b 0x1b0c05a89550e76 0x1b6a05ac06305aa) (w 0xfdc16a80b51696 0x3e41b48432816b 0x166c541814685ab 0x115e1918a06885b))) (q (q (w 0x1b5a255c8b70e61 0xefc23b477f81a6 0x23623fcc5830e12 0x10ac23448898b42) (w 0x142205ac0b50aa2 0x4dc2c48083010a 0x25261918a8888d3 0x145a503c50d0b35)) (q (w 0x1e12555c52b04a6 0x69c15c478585fe 0x5ec28487af073e 0x2b342c4899702e6) (w 0x9d418287dd0816 0x2c844b2440b8ac6 0x104423184510c86 0x16a43304509816a)))))) (q (q (q (q (q (w 0x18d40458b408fbb 0x81419188ba961f 0x2c3c0088013011a 0x4dc08f811d0242) (w 0x26432048bb8266 0xde2587c323028e 0x13340ed81cf0126 0x129c32084a5117a)) (q (w 0x14ac37284ed02f6 0x37c31a86ed126e 0x1a0c40a88bb01b2 0xf341e48643161e) (w 0x105c19f85a907aa 0x1f0c07587dd0a12 0xfdc215896507a2 0x118c0f6864308a2))) (q (q (w 0x2aac5504379816a 0x186c2ff836f0eaa 0xecc1dd846d0c2a 0x3440658451069e) (w 0xf441a783b7082e 0xfdc1bc86f110d2 0xdbe32180b508a2 0xb542d64379928a)) (q (w 0x184c20b80d10196 0xf441a7846d076e 0x2d422883f710d2 0xdbc32183790ade) (w 0xde60bd86fa86df 0xcb44b283d10f85 0x3ec0d188150ebe 0x40457c82b901d6)))) (q (q (q (w 0x118c22883210f1e 0x9d45ad80b503da 0xf4407587c28a13 0x142433189650f1e) (w 0x118c5ad827508a2 0xd32284c36f016a 0x234c3cb434d8816 0xd3433b865b0b42)) (q (w 0xdbc28481ed16b6 0x11442318964869b 0xdbe43483d1016a 0x103c1b788890db5) (w 0xd3436385510856 0x102e04c80a686df 0x2592284c5a10f09 0x1e1605a85ff88a2))) (q (q (w 0x19940388aad1255 0x51c08e81210126 0x3ac190863f0286 0xf4436a8433049a) (w 0x1b1c1fb86d70f0a 0xdbc36280630d56 0xd3405a865f08c6 0xd361a6836f0f72)) (q (w 0x16b407b811b016d 0x2d341468417004e 0x17141fb8a8504d2 0x20c08f8204816f) (w 0x46e17f81370266 0xedc30d8a6d082d 0xdbe228896508da 0xe5c30780b70c11))))) (q (q (q (q (w 0xfdc542845106de 0xdbe2e3816e816f 0x15ec2d3848b0422 0xa2c1478539004e) (w 0x34c07980ef14ca 0xbcc3e1839780c6 0xd34228896507a2 0xd344fd80b508c6)) (q (w 0x16c40cf82368b8b 0xca419282f10b9e 0xf54303826b095e 0x1a1414783d107ae) (w 0x41a78467051a 0x105c38d83b7004e 0xfdc2e280d313f6 0xd3405a845100c6))) (q (q (w 0xa2c133878e8003 0x1b0c55786ac833f 0x2d42e280b6846f 0xd3400082a30c86) (w 0x2d60bd8acc8003 0xa842a3817b08d1 0x1d8205bc3050536 0x5cc566434d81ea)) (q (w 0x119e54e841687af 0x3400b80130031 0x17162a3859888d3 0x176a307c00110b1) (w 0x14ac29884f504a6 0x24841cd83cb07a6 0x10bc024833101a2 0x119c2edc76107ee)))) (q (q (q (w 0xcc43b086ed01de 0x3ac3c883f7085e 0x119e23184610ec2 0x1e4430dc9450de1) (w 0x183c3b080eb08ce 0x6a447344678002 0x1d84075842f0f16 0x41fb84670d8a)) (q (w 0x157c22c446783da 0x16b42e08117153a 0x1054209895d01a2 0xfdc21780490662) (w 0x105a08bc76101de 0x1bb422cc5db1172 0xcc408b846308c2 0x3bc1fb842f0092))) (q (q (w 0x45e5ad861b0ec2 0x118c23084590dad 0x45c07787b910b2 0x1d8421783310092) (w 0x12600083f708ce 0x12208bc3231029 0x1992024c001069a 0x16843aa445984fa)) (q (w 0xe5e179839688cf 0x170617881670511 0xe5a2edc04d03b9 0x34c024439793f6) (w 0x154421588d88c1f 0xe5c20786f10b42 0x299c3a2461b8ec2 0x105c1b0836711c6)))))))) (q (q (q (q (q (q (q (w 0xe5c0f68aaf07ee 0x186c3b083f7085e 0xd3400080490c1e 0x2c5428440018002) (w 0xfbc1f888a08093 0xe4e009839283db 0x6721cbc0131681 0xd241c5460f8462)) (q (w 0x23c2a3879a8c37 0x4dc14d80b702e6 0xae2047c75f0542 0x14c0a140b78352) (w 0x152c15c4685828a 0x1e1605c86648e37 0x2b423c8c2e70409 0x344183479b8692))) (q (q (w 0xcbc3cd47c38196 0xe223cdc417065f 0x1041c547dd8766 0xa2242cc3690866) (w 0x1fdc10248b98422 0x83c0b748bb8f5e 0x29b6146828b126f 0x1cf41a383790e65)) (q (w 0x1aec27084df045e 0x2a8619f80630002 0x10444bd8a0d0e65 0x2a8420b4a0d818e) (w 0x15e41748a0d1543 0x1aec36984dd0af6 0x138c2a0826700c6 0x283600084e107ee)))) (q (q (q (w 0x56c0bd89530e65 0xa7c182866e9557 0x28343a78aa1018e 0xfdc271854104ce) (w 0x1aec3698aab09c2 0x1d3a031c00100c6 0x9a4374884d155e 0x18c27083f70a82)) (q (w 0x600084dd09c6 0x54c33f880f0d49 0x20543d789c680c7 0x271e13a829b104a) (w 0x283608080fb0e19 0x133c0e4c1c90989 0x1b4447384b49543 0x2a7c15c84cf0316))) (q (q (w 0x16642cd85470a1a 0x271c36c85a30642 0x133c1dc4ad180c6 0x2c3e2688a9e8773) (w 0x271a568c00115a1 0xae25a0c00100c6 0x2d0e40a81a3063e 0x120c2a780bf0675)) (q (w 0xcd415c81a91697 0x5e425e88cf0f5e 0x271c33a880f104a 0x31c000827514ba) (w 0x20a40638ad0938f 0x40638063138e 0x1ebc40a83d6938f 0x69c50682bf063a))))) (q (q (q (q (w 0x2d0406c80df0e1a 0x19d21ebc0010d4a 0x2d0a1ebc3d70002 0x68c3f44ad184ea) (w 0xcf419d82b90a9e 0x20ac0b981010f5e 0x37c06c827515a2 0x2b441908af895a3)) (q (w 0x20ac0b988ce95a3 0x8fc15e8155102a 0xf5c13a8b4115a2 0x9d441287ae919f) (w 0x6a43cc8b4a95a3 0x2b4419a82b90346 0x2974407829b02f2 0x1eba3ccc3d704ea))) (q (q (w 0x19b253cc2b714f2 0xae40d483f715da 0x2e4073882114f2 0xf5c13a840f0f32) (w 0x39c5a74799919e 0x103c3cc80150016 0xc844184799919e 0x5121ebc3d70f32)) (q (w 0x97c31f47999506 0x233e2d285869063 0x436c8b0f1151 0x155a1ebc3d7138e) (w 0x5dc41949c7899e 0xb1c16186d89067 0x4221ebc00107ae 0xb543e14a79809a)))) (q (q (q (w 0x2d06063841695db 0xfc437f4b438542 0x11cc0908b4b87de 0x20541918099028a) (w 0x56c5a14b4d8d4a 0x1d4c32a8b4d0eca 0x10ac1fb840f089a 0x242a5a1c001068e)) (q (w 0x812485c2050fd2 0x2d5c4b241238246 0x45a18674969b 0xd1c5a0808e9687) (w 0x43ab830507ee 0x158c2d087f8811f 0x404786748ff3 0x29e40ee408f9686))) (q (q (w 0x2a0c121823d028e 0xa742a389490b3a 0x90e191817b1106 0x37c09586850e19) (w 0x2054191824301b2 0x672121c42b0d4a 0xf242e985210952 0x242c103879f0bba)) (q (w 0x8f42ed81468d0b 0x62c2ce8685013e 0xaac18783110626 0x151c386803f0552) (w 0xa643af80d904ce 0x118433a82430542 0x1bbc32181b708c6 0x439c817b0d4a)))))) (q (q (q (q (q (w 0x90e12186748bb7 0x90c15080c70829 0x1ce40bd83f70bb6 0x437780f50002) (w 0x24ca047c08f07ae 0x282433a424380de 0x1a1600087570bb7 0x1a123afc4ff0409)) (q (w 0xc8c2ce408f811e 0x220e40a890a8d0b 0x1282485c3c10a15 0x16a2499c4a3151e) (w 0x258c3734a7986ce 0x1ffc54f84cf0fce 0x45c3364b438de2 0xd9c43441178b32))) (q (q (w 0xa742a3811710d3 0xfdc5a08b4f0542 0x45e5a185a3068e 0x45c5a0c4cf153d) (w 0x26942b48934822f 0x192c23b83ef07e2 0x45c2d18a9f099e 0x1bb208bc08f07ae)) (q (w 0x1d025a1c6f10eca 0xd1c07a8a8b115e 0x1d125aac08f1682 0x2d5407a8a8b1682) (w 0x56c04783d71686 0x2a742d44117822e 0x22dc55b4a9d882e 0x45c37280f5153e)))) (q (q (q (w 0x45e04783d707ee 0x31c3308305114d 0xd1c1fb85a5082e 0x229c182866c956f) (w 0xd1c1fb8417018e 0xfdc53c85a5138e 0x23c1eb8ab7011e 0x271c25548a7822e)) (q (w 0x1b941fb80f50b4a 0x23c1eb8117114e 0x12ae111890a822f 0x128c2508039151d) (w 0x242e0308112914f 0x23e0478b0f022d 0x2b9a08bc25f0485 0xee454f424389e6))) (q (q (w 0x1b641eb86c501ea 0x23e1fb808f0002 0xee629983cf0a59 0x1bbc32183f71699) (w 0x118423180010592 0x416486ef069a 0x1bfc2278b4c94f3 0x104c1f783f10682)) (q (w 0x11cc00083f70caa 0x76c0ec80ae951f 0x2b9e180829e956f 0x10ac22682c9151d) (w 0x1bbc321840f0592 0x1d8453c80010592 0x416486ef01ea 0x11344dc87568ec3))))) (q (q (q (q (w 0x29e6000840f0856 0x29e2547c51f0b39 0x23c1eb82c90ec2 0xe6c1b1838a811f) (w 0x4441fb82d50f86 0x1d86208846108c6 0x23c1eb86c50c86 0x1b3c4aa808f1152)) (q (w 0x19fc0244a79811e 0xecc57586d10db6 0x190c2288b21069e 0x1044047882907ae) (w 0x29e41eb86c5069a 0x255404788a9011e 0x2a72024c08f0d9e 0x11843b0891f07ee))) (q (q (w 0x1d861ad87c4869b 0x15a431f83f1155a 0x168c2cc84770a86 0x103c2b7834d061e) (w 0xbfa1a6c0010db2 0x285c17f48a9848e 0x91c53b49558f2e 0x29e62b18a1d0f06)) (q (w 0x2a7636d85a50cfe 0x134400086d9069a 0xf5c32186c50092 0xd36000808f0db2) (w 0x1f142a184811349 0xf5e2d183f107de 0xcfc2d184770c7e 0x13441fb856f0826)))) (q (q (q (w 0x1a6c123850895d7 0x2bac36d8b0f9202 0x1b642d1867f1052 0x23c1fb84150002) (w 0x1ed2024c34d0092 0x146434d408f89a2 0xd1c40988aa869b 0x2d061798aeb89de)) (q (w 0x2d0e00087530092 0x204617988111099 0x43ab8b430e71 0x2d3603281129687) (w 0x238c20b4b5581e6 0x2d0e2d18b4296af 0x1d0a5adc33f13b1 0x21025aec3f7116e))) (q (q (w 0x299c560805b0a32 0x2d7621580eb16ba 0x2d7e0a38a830b39 0x29325b0c6d512c9) (w 0x16741f8854710ca 0x48454183dd0dfe 0xc840a1814708e6 0x5dc46d81e096c7)) (q (w 0xb0456c827b040a 0x2b042c885190a36 0x299c24084cd0352 0x103c2268b5d16c6) (w 0x19d43528b430856 0x1f8c02448db8002 0x11b42d686129687 0x45a186ee8c27))))))) (q (q (q (q (q (q (w 0x236e000875711b6 0x1efa5a1c1a91541 0x168c46d4b5d804e 0xafc2c8876e91b7) (w 0x133c5b1c1a914aa 0x3ec080862c96cb 0x2da62668a4a96cf 0x1e7a5b5c14f026d)) (q (w 0x105a5b6c46308c2 0x188427d4b6f8912 0x1fde18d87f68c43 0xb025b8c3f10ca9) (w 0xc843774b73863a 0x9ce215827296eb 0x4045a14b7791b6 0x2de626886a09687))) (q (q (w 0x232c1ed89c70a41 0x16642cd84770a8e 0x236c5bb82c70642 0x2df6589804896f7) (w 0x2ab401c81210261 0xf5c1f8835b006a 0x134433084770c82 0x236c207876b0dca)) (q (w 0x2df402482f316ee 0xb1c4e343d796f6 0xfdc5bc8b5696f7 0x1dac1928ad496fb) (w 0xf5c5be86f116ff 0x2ddc46d804901a6 0x236e04c820487af 0x2dde12f825d0409)))) (q (q (q (w 0xf5a5becaa902dd 0xc4c55d4b818b42 0xc4459d4b838622 0x161c4e182fe9677) (w 0x9ca4e1c5630d4a 0xfac1a742739702 0x2e1e1948532970b 0x2e264808b1514ed)) (q (w 0x2e2e34186e70ac6 0x1a0c50b85090cc1 0x2c7c5088b79171b 0x9cc5c080d307ee) (w 0x161a1ebc04907ae 0x2dfc1eb4a1185fe 0x5444d143d78092 0x70c2e9825096f3))) (q (q (w 0x6ec0894b7f8cf2 0x3d413482ab1012 0x1d3436241bb81a6 0x2e3e07a88429703) (w 0x1a2614789f70d11 0x81240dc8e51035 0x86c0c3482d905a 0x27de04f820491cb)) (q (w 0x20b25c8c51b0985 0x2e3a416c2c1035a 0x24dc3b54b8f8326 0x7145c849379012) (w 0x1ebc41641c5840a 0x48404686fe905b 0x2d42046c133026e 0x5644e94b518636))))) (q (q (q (q (w 0x29ca4e9c01502ae 0x13545144b918a36 0x2a411d82609727 0x1ebc322423b8162) (w 0x159e2b3875e8c8b 0x2de23afc3611345 0x2abc1654b95800e 0x1c261df8708972f)) (q (w 0x2c7c335869512a9 0x2e5c2ab4b9987ee 0x2e5e0698b990996 0xbfc2c385670b15) (w 0x2e661fb87588acf 0x91c1d389d30a11 0x103c3c18a1d134a 0xc223c1c5630856))) (q (q (w 0x158c3cb8ab105b2 0x1e0c50e89a5073a 0x160a184cb970ac6 0x140c2c545838e12) (w 0x2dca281c2ff040a 0xcfc57e4709835a 0x274e0ad81c28f07 0xc2250ec381082d)) (q (w 0xe0c5c043098b4a 0xe0e18486ab0ade 0xe0c33f89551051 0x146c0f143098612) (w 0x2ac62878b0c8707 0x1dca586c15d0511 0x16844e14b738a32 0x2e0618489c38cea)))) (q (q (q (w 0x30e061845b0819 0xb9e13d87db05ce 0x23aa033c0670381 0xccc3e0445b84ea) (w 0x23ae1638b648f83 0x90a3eccb4f0fb1 0x137c558424389ba 0x8b60cb822c9563)) (q (w 0x12745018007136d 0x151c2c4854d084e 0xc1407182a10536 0x1a06340868a893b) (w 0x27d2345c4dd1549 0x265c10f49f58362 0x1eca501c2c5060a 0xb1450187b38996))) (q (q (w 0x2c07380629407 0xa04207821f002a 0xc2416287b31406 0x87e3e3858680c7) (w 0x12a43a6859f1715 0x158c50d865c8f67 0xc2403187b31407 0x165c19089e480c7)) (q (w 0xc2413a82c50b3e 0x167c53c406380c6 0x280c3a68b8c8b2f 0x240a031c30900c6) (w 0x1b4c02447b3860a 0x1a744aa866e9207 0x1bfa031c06307ae 0x151c16049558a3e)))))) (q (q (q (q (q (w 0x29e65a387029407 0x18c3a582731701 0x1ebc46288ba954b 0x2d1e5858516918b) (w 0x18e03185db1549 0xa322edc1210285 0xc8c5474aa582c2 0x132c28c89c8951f)) (q (w 0xfbc23b4b658902 0x169450b821e9717 0x158c50d865b0ac6 0x206c2c4421f8612) (w 0xc26182868f026e 0x31c33a83051611 0x1d4c360825b00c6 0x240c10fcb81043e))) (q (q (w 0x1cca031c06301a6 0xf5c26f873d1222 0xb242d2808f138e 0x178a031c21f00c6) (w 0x87a047c25904a6 0x4031874b04e6 0x1f1c492820480c7 0x5c006833c843f)) (q (w 0x9ec0e242738026 0x1ebc15c85898a96 0x7f4284468f8352 0x206e3418661038a) (w 0x1bd2344c1630d11 0x24960f4828f02d2 0x271e12d81631601 0x285e3608a870d65)))) (q (q (q (w 0x112c50dc5a508e9 0x2e0607d86649613 0x11ca5c6c361131d 0xdc2144b9787de) (w 0x158c382877c9737 0x55c0aa82bc8e0b 0x2dfc135828c973b 0x2e7e0d6820496ff)) (q (w 0x16ca5c5cb8b0c79 0x58433c4ba180d6 0x19165ce86448cf3 0x2e7603e80e1026d) (w 0x48409c8aad0151 0x1ab25d2c1311747 0x5842d94ba780da 0x8a45bf86f9090e))) (q (q (w 0x1a2437285670dda 0x1ba434186430952 0x168435686c5141e 0x19845d3811301de) (w 0x121e55786ad0ca2 0x129237cc09b028d 0x8125bfc4fd06a6 0x6a434942398472)) (q (w 0x2e9e08b88c48d27 0x2ea619e83390e05 0xacc3d781751495 0x292e08080fb1752) (w 0x2e4628487051721 0x1e925d1c07d1745 0x1a5e0b486970696 0x23a41fe84f10bf5))))) (q (q (q (q (w 0xef41ae44f18862 0x23a626687f88f4b 0x1fe424088331035 0x16845c4481b91d2) (w 0x2e2634188e98ac6 0x121e2438aaf1035 0x206e3d7827b0581 0x1f7a5d4c26b0515)) (q (w 0x3d413482a9064a 0x2eb633f88e89757 0x1762243c4871756 0x2ae42e883ff137e) (w 0x11410782d3033a 0x249c3ef8231003e 0x9a43ce8ad50556 0xb4e07a82a30c86))) (q (q (w 0x21424dfc0db0cc9 0xfbc52c485181b6 0x2ec626782ca975f 0x2ece1f98aad06b9) (w 0xcda5dac25b15b9 0xd4c1d68013002e 0x23c41c54bb786b2 0xcc4199842e91e3)) (q (w 0x27162d589c48663 0x18a25dcc5ef06a1 0x4cc09b807d023a 0x159420187ce9777) (w 0x58c0ae8148977b 0x133c47586a08293 0x112c513871091d7 0x1f2c2b34bbf8b4a)))) (q (q (q (w 0x2e265578b889783 0x5225e1caaf0cc1 0x526151864304d2 0x2ae4542836911e1) (w 0x44419282890292 0x190c06480cf018e 0x9a407a82ab0546 0x23c656a83130622)) (q (w 0x12a4478869d11d1 0x2224243cb89090e 0x49400b48898856 0x2e2628c8bb691e3) (w 0x158c34687cb1421 0x18c24386670b3e 0x1f2e5d684879112 0x1302444c0310151))) (q (q (w 0x73e2a184c9039e 0x2a2508c3ff15e9 0x3e44974af58126 0x1eb644087ac925f) (w 0x1b263648a99051d 0x22621aec35d0841 0x100c211488189da 0x9a40c982aa9133)) (q (w 0x2eb6201854e9533 0x2f160ab8159075a 0x158c53bc32314ed 0x2f262a28420978f) (w 0x166a5e5cab90555 0x28041ae4bcd978e 0x2aee1378aba86bb 0x64c1b380f5108d)))))))))) (q (q (q (q (q (w 0x22141878a06979f 0xd725e8c0f50396 0x26dc5e4435d8a8a 0xa54072858b0b0e) (w 0x160c51c835c936f 0x160e225877886bb 0x162c2c384991791 0x44a24cc44b150e)) (q (w 0x13b43d64779818e 0x58c2c3877d05d2 0x62c501477d8ac6 0x28e61b387fa8f5b) (w 0x1df639b877d0dad 0x19fa543c21704c1 0x7c0b84997932e 0x24fc4c681369793))) (q (q (w 0x143c1b68780927f 0x1e06466852c86db 0x17ba3a4c0e30e91 0xd8c27848cd8b4e) (w 0xe24010835089e3 0xd9c5e8498d871a 0x33c064830697a7 0x24c6498849e97ab)) (q (w 0x127a5ebc2c30939 0x153a5ecc3bf077a 0x71417e82770ee2 0x2f4c35647718ac6) (w 0x14343828a730d72 0x2f6e33d86b71222 0x17c41a881630f71 0x70c0ca8027060e)))) (q (q (q (w 0xec43be825b0382 0x1b441c8a390fe2 0x15bc4a88367179e 0x1ab23becbdb00c6) (w 0x14343c38a7317a2 0x19ec35b83671222 0x29ce5e78bc28f0f 0x1df63be86810f0e)) (q (w 0xd9c2b78bd1046d 0x1e1e55786ec846f 0x1ee40ca8161164d 0x1e1c12d88710386) (w 0x1b451c87f10762 0x20e411b8951179e 0x1214031856f06ce 0x24842f841958efa))) (q (q (w 0x1a0453982368efb 0x2bca0cac5a1032a 0x294c2d084ed14a2 0x2bcc5ad88ac846f) (w 0x1ae411b87408f0f 0x2f1c5384195832a 0x14f426d4a718b42 0x29ce201881c89b7)) (q (w 0x2f42593c1010581 0x20e42eb48e791ce 0xf5430945d786ce 0x22d444280cf07fa) (w 0x2eac17c89f90b52 0x184e41c836701ea 0x2f3440e851f072d 0x1a0c330850914e2))))) (q (q (w 0x294c27e8aaf0b42 0xe342ea895e872f 0x259423683eb0c2a 0x22dc29d83fd0966) (w 0xe5a2eac367116a 0xe2a1cbc7f90c26 0x18442d5834500d6 0x137c1ea846d12ca)) (q (w 0x190c442843507fa 0xa8c07a82f90b52 0x17521a2c83906ce 0xccc26f85110a1e) (w 0xcce1b388b7110a 0x1ee45e18bd71289 0x6541cb856f068a 0x32b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,85771705958532),(14,26391030702085),(21,936845489248256133),(34,47832446869511),(36,761166616981053492),(39,1044962122310688903),(47,7305658333200229924999),(49,16979255381),(51,26391030841351),(59,11275468937),(60,11879645328),(70,74961001721437225405808760),(71,1842034377115516977),(72,1067447680156934276),(89,17614360195764021198591594200123359236),(90,1031427681043259561),(91,8523251547150365376681),(96,100067639189659),(97,117661972979867),(107,25389877416323669033009156),(123,47832917008403),(139,779215654804922503),(141,9334836216703174738065),(145,6420241645857810899091),(146,137453651599507),(164,17614035657403322253988199937570127876),(165,9150409318259068551318),(166,224307217989731),(167,16913375373),(168,131406002446470),(178,55528558764037),(181,10773132750418941878276),(182,10773348927599370633253),(183,10773348923201055662084),(184,10773348927599370608644),(193,8707908163811694452869),(195,810742502202318980),(196,68915560935102388437680260),(202,1139537163856961623),(205,262460819745340580137078677510),(206,10847144907794660253702),(207,6789226060324322844692),(208,10847144912193109417990),(217,819750800968704134),(218,1035923583082487942),(220,2287666511357753499685),(221,391859900516835369),(226,70126220951326327857029282),(228,8560329705974331129990),(229,47833453936695),(230,1121515618052923526),(231,9261337508720391168169),(241,8781695141208258961583),(242,8560118009301034123397),(243,950360688592978068),(244,55528894341140),(246,1135026966891733116),(247,4612176961917619044372),(248,32040039506528529589657644),(252,17181917367),(255,262474118076930293647676858374),(257,563017031214809165),(258,102266259734690),(260,2028404387190916764624879892971526),(265,17181818943),(271,9445872475962495828130),(278,56628540219439),(279,60480052543575),(283,16979468329),(284,860289795288826018),(285,7674620246167789863048),(287,828762948898250902),(289,309519165997544756919495245870),(290,860283745827127432),(296,14610330271413866733609),(305,118761551470739),(306,16980582588),(313,124809201172684),(319,14430150839),(321,8389484597),(361,3763527634444456624148),(362,47834259185671),(365,1135011022027194523),(369,138004615635100),(370,124258908332187),(371,619038331847659695132846284983),(380,56630687752199),(383,1139514621251829917),(387,1842008532686258180),(388,9335079421529151479956),(394,3910993502292410744876),(395,8449563661043385147557),(396,1071959526927032454),(406,80273342496835),(407,32039855016569794759639046),(408,6308945987),(409,4169428079252357840918),(410,1121500773102297223),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,6912925751),(422,16980435151),(423,37480611536681379444654146),(424,11953940565911115702276),(429,116561924366468),(430,9445872501803837989073),(431,125358554259588),(438,508963389520404559),(439,14315123785353289572356),(440,12027736550504854511622),(444,1040457421158785193),(445,140751851282599),(446,126457663250566),(447,126458200121478),(449,1044962122512392367),(456,23488880717),(457,981897982156013608),(461,15053020595190753755202),(463,923326993851793540),(465,68727060545581),(466,932334193106534532),(468,3394583752918373408805),(469,986377388634980484),(470,119860593524899),(474,68725181653069),(476,62129655373872),(482,1139536062198292628),(491,92915846799445),(502,33853834064321745101840450),(517,792729751416569992),(518,981902380739747986),(534,140752924950678),(554,52232909922324),(555,17181302934),(556,6752319077325906935860),(557,959367338091946117),(563,17247993968),(564,119860593524892),(575,1040449722765156487),(577,15436906723),(579,1139537711398051893),(584,55531914567716),(588,9445872513349582495932),(590,1139527816062607517),(597,138554371514557),(606,1130504673687732372),(617,463909248687333417),(621,56629077106735),(626,50583239294981),(627,14647106646730057334788),(628,8781690634858912858247),(629,563012082741321813),(632,2292174759029812583531766740074500),(635,68726255534157),(636,68726255132717),(637,13429734148748914294828),(641,77380587431177754084917405),(642,138554371768524),(643,138554371768492),(644,139099899183261),(645,138554371571884),(651,1648378493358686254),(656,131407076245678),(663,4169450593401734242312),(691,9445872502350774812829),(697,4612240016713468903485),(705,9445872513349582495892),(708,70126220757667695589400738),(715,16980582562),(723,1751936540138848260),(724,47834259308599),(725,1769950938648330244),(726,1787965337157812228),(727,414377898519330836),(728,1751958533056086060),(729,1823994134176776196),(730,7748447747163028619411),(731,486444290798026772),(733,3318029),(734,56631425687559),(735,3350805),(736,55528894382125),(738,17181425843),(740,3252517),(742,3350821),(743,3186983),(745,3252519),(747,255045269985399631134366679044),(748,1769972931565568044),(749,120409275211926),(750,1783483730447679532),(751,14352044320389790793794),(752,1819512527466643500),(753,1842030525603495980),(754,14499618272979467206722),(755,2292174755704676234238832587186220),(756,104463672156295),(757,15973769406),(758,17614319690372888063741565640026431525),(763,14942340130748496445506),(764,68726255427661),(765,14610298737421724516418),(766,3187055),(767,3911137636723550945346),(768,3318109),(769,117110270566547),(770,2150190453584401461496005454520324),(774,3318111),(775,10847144917140509089798),(779,131399223705680),(780,80273342496875),(781,46733941866501),(782,756685010740740136),(783,1026900988382969956),(784,277331515939669825596911108140),(786,2271899778577775274351287710793772),(788,954843394345042004),(789,13540387581146570522690),(790,1134987379439861884),(791,80273342496880),(793,963850593599782998),(794,819735405523927094),(795,1035908187637710950),(797,80274013601924),(801,1491011),(802,1040432681274671254),(808,47831507435527),(812,9261296962578238447728),(818,810728206269186100),(824,55531042127925),(828,727939572700690847966047551493),(830,68726255394893),(832,1153060607123431581),(834,16779165871),(836,9445872431973909471252),(837,2535581007851702181243768159764486),(839,70126220762173494240026786),(841,70126220951341721758015622),(843,55528894136325),(845,2072814),(847,14430150852),(848,1153058409375260841),(851,1153060606586691772),(856,1031448572636463213),(862,68726725271643),(868,65289853027061926973480996),(874,62128782958640),(878,1153058408301519029),(879,138548934582325),(885,8412530535465772695652),(890,2150098844208105591415719610859524),(892,113812205387921),(893,1040457421158686884),(894,68915560935102388437680265),(895,1117012568181407864),(896,37782916837110875511423042),(897,8560329705973257527465),(898,17181941933),(900,1040432131183337622),(902,1116972980930379896),(904,9445872501803837989012),(909,1022421581367271590),(916,2072766),(922,1035928531555909782),(927,5839020053),(932,76473708702623680414679197),(934,47832447131668),(936,68725651497020),(940,56631157776466),(941,828761848849604741),(942,855785096552554646),(943,70126220951324128565051463),(944,76170886956420412948971652),(945,563009333223923780),(946,563012082606972964),(947,62871780360216891752513671),(948,46733271195701),(949,46733271162933),(950,1121523865061089449),(951,1071984270166614182),(952,344405138409455877815175270558468507246754),(953,17181819091),(954,67624126308374),(955,51682885394454),(956,9999400968),(957,34088551882774),(958,1463717712080592900),(959,98963563388949),(960,1126004368031449136),(961,108307734142983),(962,6641507992001781465140),(963,8560320664683437228073),(964,139104932921560),(965,101167352037526),(966,454914145604108324),(967,101167352135830),(968,619027450555899340452879679642),(969,68725584339004),(970,5839044627),(971,2072764),(972,131407076114586),(973,262470492295757778017409187846),(974,30240126828564),(975,262470492037476332793191841836),(976,846777897163399315),(977,118761685950612),(978,125358352932996),(979,1153060609606459549),(980,105015844151461),(981,8781695141206178586793),(982,1130507972356784167),(983,105015642783906),(984,117111143162004),(985,77380587534759446472622237),(986,1153058409375244457),(987,140754468438125),(989,7932991765588678590614),(990,139102919475354),(991,382843355748802580),(992,32039670540121858879045636),(993,1842018981268070406),(994,9298203974172413624516),(995,1139514621721690274),(996,32989040255012),(997,139103724535895),(998,828762948898160788),(999,137453652033693),(1000,9335097462319832735908),(1001,495452588020785190),(1002,34088551882790),(1003,486444291267928132),(1004,828762948898046100),(1005,1126024165750956215),(1006,51132458647620),(1007,32989040254996),(1008,1139534965237235890),(1009,68725181440053),(1010,68723033915412),(1011,1026920778988101686),(1012,138000387637410),(1013,62125158744072),(1014,68727664943149),(1015,563017031214342189),(1016,5369282601),(1017,55531511914578),(1018,68725651447861),(1019,12550643862),(1020,2072804),(1021,4698177577),(1022,1026919676791791668),(1023,1026920776303419446),(1024,563017029805252677),(1025,81919790981188),(1026,846777897297813668),(1027,10773389486384832880644),(1028,46732935602212),(1029,712771),(1030,8449437548707872874653),(1031,1121496924677243028),(1032,68726724927508),(1033,67627213692996),(1034,851279847053607069),(1035,68725651431484),(1036,55531042111558),(1037,6899906536868322492566),(1038,14698561693),(1039,382843355278901268),(1040,1121499673590669445),(1041,92370050818182),(1042,828761849185280148),(1043,46732801359908),(1044,98966516178965),(1045,1121499673590669476),(1046,5071174386037333283627667668836502),(1047,11275468809),(1048,810745251316965428),(1049,9335097462319832473769),(1050,108307600261140),(1051,16779165879),(1052,6912925715),(1053,15973703870),(1054,918843738142515350),(1055,8389492795),(1056,117661570228358),(1057,30240126844950),(1058,118761551708181),(1059,391851654179504150),(1060,8560320698775009263749),(1061,139104932765880),(1062,68727664902197),(1063,55528894308390),(1064,117110606110867),(1065,7674638263315883761806),(1066,563000534983155732),(1067,1126024165952250003),(1068,47834259292167),(1069,1949883),(1070,120409140994196),(1071,10000425102),(1072,563017031214735452),(1073,14430150806),(1074,113260906021007),(1075,76169374120719644240347284),(1076,56630687998007),(1077,9187550532977523704007),(1078,1153058409375260853),(1079,936857034120347781),(1080,3221561382),(1081,7583637542),(1082,8560320698774472663204),(1083,1044961022799618212),(1084,118761551200325),(1085,11207573545),(1086,14497210567),(1087,2751643668),(1088,1031448570488528965),(1089,815247201609728157),(1090,495452589698629654),(1091,140754200207544),(1092,7674732823513889079429),(1093,936845491261546632),(1094,1044962122512515238),(1095,1121523316177813670),(1096,846771848238760081),(1097,1076487317018214562),(1098,623979512796944334466520883333),(1099,120411020517574),(1100,120411020501140),(1101,896317493198864519),(1102,846777897162416149),(1103,846771848775704724),(1104,1135026966690889852),(1105,9335097462319832539309),(1106,136904768676024),(1107,8560320698774942154901),(1108,9335128966624020021405),(1109,563017031214735420),(1110,5369266217),(1111,563012082606833700),(1112,1121523316177961144),(1113,8523251547150365376687),(1114,56631157776406),(1115,56630687973398),(1116,490925348289396781),(1117,6752292051881731268758),(1118,1022420481855627428),(1119,1022418282630906004),(1120,8449626707038779580580),(1121,8523224525002509566087),(1122,6752283039184582787217),(1123,1135011021691650204),(1124,8449437547608159715461),(1125,1076461478293684399),(1126,1463706163987136516),(1127,139105000169660),(1128,56631627538470),(1129,77380587359119061139497122),(1130,62870636653088117823225992),(1131,116558702747783),(1132,140754133106900),(1133,837764099563724943),(1134,140745743196182),(1135,1130533264211607716),(1136,140749166706850),(1137,1135032458745126981),(1138,851279296895164548),(1139,77379738768314737189380148),(1140,16980435106),(1141,1121523313090568342),(1142,98966516506685),(1143,7584178217),(1144,1126013170231779475),(1145,4612194980714644938793),(1146,98410451886102),(1147,792713258406576209),(1148,846777897163571333),(1149,8412562066711552172180),(1150,563009333827960868),(1151,2150190453584585897409895756611588),(1152,17181941950),(1153,810740847498403892),(1154,91812442480676),(1155,1787965339640979460),(1156,64079746868077093224218708),(1157,9194094612),(1158,17181917295),(1159,7584178224),(1160,60480052568151),(1161,137453652074653),(1162,139102919516317),(1163,118209647976595),(1164,34088551858197),(1165,8560329705973257527431),(1166,1031448572636012581),(1167,4161200147),(1168,1842020080779714564),(1169,846776247694557221),(1170,262473816140686350512724017158),(1171,47832446959624),(1172,972894631594729629),(1173,7674638254518985359493),(1174,55531042111529),(1175,391843407506776071),(1176,70126147164355526617055312),(1177,8560320698774942154884),(1178,1026940575633997924),(1179,88255274563518880117227524),(1180,83418980840613072718594052),(1181,563012082607079492),(1182,16912310332),(1183,68916630877785510250782868),(1184,8389484636),(1185,68725651243067),(1186,139100436209718),(1187,1117010915222388856),(1188,16779108527),(1189,9150431836806961201300),(1190,486444287844851717),(1191,17181941943),(1192,548905),(1193,7181475876),(1194,9150661540731338219640),(1195,30239858483222),(1196,139103389237426),(1197,54432000286740),(1198,8389361723),(1200,59380540940324),(1201,59380540940356),(1202,3911137635074283503682),(1203,454917444675936324),(1204,118211795779732),(1205,846776247694688277),(1206,563009333827764284),(1207,108312969494662),(1208,4612140933121606918180),(1209,7859209291242790887558),(1210,9297974255951700525110),(1211,968378385771675814),(1212,120410953269398),(1213,7181475908),(1214,8781690628811129479310),(1215,1135006070466060309),(1216,1819512527466668073),(1217,981902380337037398),(1218,118761685827719),(1219,47834460241940),(1220,7674638254518985408645),(1221,47832447107091),(1222,11953940565911384195142),(1223,13221019656),(1224,118209849516210),(1225,118209849516213),(1226,137452846637246),(1227,103366442377268),(1228,1130504673687797908),(1229,117110136283270),(1230,564557484106178380711255556244),(1231,563017029335531597),(1232,1648378493358686247),(1233,70126220951332925597876358),(1234,140754267455694),(1235,140754468782286),(1236,8523368657781697724548),(1237,923341288241266833),(1238,1040432681274720431),(1239,64382089111547529435299997),(1240,792713258406576263),(1241,15089670863666976956420),(1242,7859159751647963676829),(1243,633901773084893518285124313237),(1244,2072792),(1245,56628540227631),(1246,463901001544548359),(1247,64381941429492603098791988),(1248,56631426162767),(1249,16980574328),(1250,2068969203979667413389927084244996),(1251,62129185398825),(1252,1121527164670107874),(1253,981902380739747991),(1254,139104932782264),(1255,16711876792),(1256,563012083211083824),(1257,90712930852872),(1258,563012082606833717),(1259,55531042029576),(1260,1044961020786016365),(1261,62129319985231),(1262,6198786132583686111272),(1263,1121526065091354820),(1264,824251100920053800),(1265,6678478045741919027240),(1266,69520245219352135872135336),(1267,1153058409308528824),(1268,62129655373895),(1269,663558833156491877500904865797),(1270,9445561728687987327138),(1271,56631627522084),(1272,14430150804),(1273,8449437547608159789189),(1274,1040432681274720391),(1275,837764099563708551),(1277,5704802357),(1278,1126026915805282482),(1279,563012082606710825),(1280,118761551708293),(1281,1130507972356915350),(1282,14698561690),(1283,17181425775),(1284,16980025501),(1285,140751515803838),(1286,1116993323036344440),(1287,29140078370836),(1288,51682885427219),(1289,968382783885336742),(1290,1040455772629680294),(1291,9335097428777613557800),(1292,68726724984891),(1293,16980582616),(1294,382851053739630612),(1295,1031442526463230085),(1296,1777731),(1297,131398552535110),(1298,1769553),(1299,1153058409308528856),(1300,16712007896),(1301,118761685926023),(1302,127008023134343),(1303,70126147164364328817426564),(1304,2040024),(1305,119688268305299409180672066),(1306,68723436593188),(1307,138003206561927),(1308,56630687858729),(1309,138554371571901),(1310,120411020517511),(1311,62129789599785),(1312,68726725247029),(1313,68723033915428),(1314,8486475169637500305542),(1315,120411020517526),(1316,91812442480648),(1317,574474000741979680196495859848),(1318,100617260679318),(1319,116010759012502),(1320,2097233),(1321,2072812),(1322,8523224525002509721750),(1323,98967322140813),(1324,981901280825409620),(1325,68726725247027),(1326,1031424932129874068),(1327,923324245609709713),(1328,140754200363221),(1329,71335183677961894102401192),(1330,46733808074805),(1331,1040457421293019305),(1332,563017031214538822),(1333,9187437916045448609949),(1334,88255274419400942389723140),(1335,959366236768223379),(1336,16980271266),(1337,14698586269),(1338,51682885484599),(1339,1153060609606541474),(1340,574474002033251765351130742806),(1341,8560068465856640852101),(1342,8449626711987856973988),(1343,64381498707634834069553192),(1344,563000534513369133),(1345,16040902799),(1346,391858251249393671),(1347,103915728519336),(1348,137454457176239),(1349,56630687997974),(1350,136351858475049),(1351,16778911919),(1352,138003139313814),(1353,1071974922103275670),(1354,4612194981816908029993),(1355,138003005079700),(1356,463901001746030614),(1357,16711868600),(1358,136901278269492),(1359,16712007864),(1360,75264155684703894810968198),(1361,69823804902881143901438114),(1362,238718270792957957),(1363,62127776063527),(1364,1319612968828518444),(1365,99517145063531),(1366,119860794368133),(1367,2072759),(1368,279808000370424893023302664236),(1369,124808865546388),(1370,1121522215793647785),(1371,8597119588787312271502),(1372,252559716987521837668862312452),(1373,2150098842696874529921138170052612),(1374,56631425810439),(1375,71939646596753318401589398),(1376,1071983720276615337),(1377,2028404386586195586886435954900998),(1378,71335072983970160288530573),(1379,454892702778335252),(1380,130303739011220),(1381,32039965719555534293139522),(1382,846777347407683748),(1383,1126030761008660642),(1384,7047484999105946861716),(1385,959382182505652357),(1386,47832917008437),(1387,1071983720075411495),(1388,117661570228361),(1389,81917307691044),(1390,454892702644117512),(1391,855784546662424742),(1392,463904850171043881),(1393,17613609726801645310645872814238875652),(1394,46732801130504),(1395,6678523090535292575892),(1396,463901001410486280),(1397,563012082606972988),(1398,123615875171915711308554261),(1399,116561924366485),(1400,68726724976693),(1401,62129655382057),(1402,936828446482432135),(1403,815249400095998013),(1404,104465954168995),(1405,10773132750418941878293),(1406,47833319546887),(1407,68726725238869),(1408,3221561380),(1409,1116994424695840936),(1410,495452588557656105),(1411,876585),(1412,16980582613),(1413,1652879341253935148),(1414,270245118056177705),(1415,140754468225181),(1416,55531176370196),(1417,55531176370229),(1418,16980435119),(1419,563012082606932016),(1420,119989614136318801356144646),(1421,126457663250575),(1422,1035941177349095574),(1423,55531042127892),(1424,6375989316),(1425,262463237744594295481530769412),(1426,981897982156111924),(1427,855784546461073543),(1428,55531041947701),(1429,14430150864),(1430,68725584339012),(1431,68726255476821),(1432,55528357437448),(1433,62126568210473),(1434,855785096552431751),(1435,117661570228375),(1436,3911137635074149244994),(1437,1819512527802261548),(1438,216195324652478471),(1439,7181475925),(1440,563012082606972981),(1441,75264155684703895750516887),(1442,1035947774888738918),(1443,33551602663459632861003820),(1444,4612172457768235868181),(1445,1117012568382251128),(1446,1476558855),(1447,101167217795220),(1448,12819202210),(1449,59243416400319521383055493),(1450,5838635015),(1451,9298185902040080334868),(1452,67623992074276),(1454,3136216737647807332357),(1455,137454390067350),(1456,34156065541748348334653488),(1457,77682044239922806981468310),(1458,136904701681871),(1459,1135007721545826428),(1460,69823915520293541906776200),(1461,1135037410843009172),(1462,2535563671855448907461402672087084),(1463,3726688205987186515988),(1464,136353469276280),(1465,140752992231631),(1466,136352260620342),(1467,837766848812695697),(1468,591805464999363113123472277638),(1469,1153058409308151977),(1470,262473513614020486333089488900),(1471,9335083949870810767524),(1472,6752319061932744146996),(1473,262463237929061735117369688068),(1474,307043285808307049324398362690),(1475,62129655382077),(1476,8818584124655801114821),(1477,140751381266472),(1478,13356277768),(1479,463918594066391081),(1480,9445872503450890420381),(1481,1121522766355038376),(1482,591805464999363113123472277637),(1483,14497210513),(1484,56631157776469),(1485,972894630655074437),(1486,959370085260206213),(1487,8523233532201361793186),(1488,1823994134176800774),(1489,5792975780109901430917),(1490,47455910003196924232007813),(1491,55314591976535659935572103),(1492,32989308690452),(1494,1126024166355148978),(1495,8043735294171023548500),(1496,9187528014426543669428),(1497,8412697197243113504965),(1498,508962286787174408),(1499,1031444175731146949),(1500,14315123807345938309124),(1501,64080005122493576140341332),(1502,139102919499933),(1503,1139547610426286228),(1504,9445872503453977428125),(1505,16979820598),(1506,1126017018657079459),(1507,140754468462754),(1508,10773348927599370608649),(1509,16948995721480035981189144502956244996),(1511,56630687752233),(1513,140744401281079),(1514,1842008535035191302),(1516,1044961022799651021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166c23b83db1689 0x1a645388bc7103a 0x294c27e866d0b42 0x6560ca83978ff2) (w 0x652278c4f10869 0x2d3c47445d58f96 0x17540ca82a3059e 0x1a045e146138aa2)) (q (w 0x184e2d085d50c26 0x2f0a30ac67b11d1 0x38c0ca86150e9a 0x184e2ea8613018e) (w 0x2b7a30ac1b1164d 0xd6425246838352 0x20cc3b847b9830a 0x12040bd84a106f2))) (q (q (w 0x1fe430985d5099a 0xd345e24379832a 0x5ec5bf83790ac6 0x1fe430985d50902) (w 0x2ed43a94195832a 0x298403681950e72 0x16840ca8063142e 0x2c2436c437989aa)) (q (w 0x19d21bcc19506f2 0x17561bc8681032a 0x112c42589b70e21 0xde62d083790baa) (w 0x1f2a2eac2810f95 0x112c4258bbf136e 0x19d2309c3790b4a 0x184c1bc87cb0e92)))) (q (q (q (w 0xbac1444379832a 0x2ae42e881690bb2 0xaa407c85c1033a 0x67613487d501ee) (w 0x174655582c303bd 0x168441987af1201 0x1744369884d0e9e 0x1a7426e8481099a)) (q (w 0x28a22e8c1a909c6 0x58c24845d98996 0x1dc62248a288e93 0x1d1c487824d0ba1) (w 0x1cf43998b070d76 0xd1c38c45d18dd2 0x1c9c4bd833f0d3e 0x41437445d18ba2))) (q (q (w 0x99646982649067 0xd840c58a4f0889 0x138426f84af0962 0x137c257495f8dd2) (w 0x111c21e49b789c2 0x20cc4af49f98802 0x14aa2e8c5d10e4e 0xb02419c47707ce)) (q (w 0xfd4222487b90f6 0x285e121857a92bf 0x2132527c18d15c5 0x14ec2174a7189da) (w 0xaaa555c9c1079a 0x3240678a4f120e 0x1740d9490784d2 0x269a02ec4c30982))))) (q (q (q (q (w 0x245446c41b38b42 0x113246ccbbd0aa2 0x19a42a88475032a 0x111c33349a791b2) (w 0x236623a88d9134e 0x16de3fe85b70d9d 0x269e0ab81590a9d 0x2b7e36580630d99)) (q (w 0x2b8e0ca80630c51 0x2e7a593c34712c5 0x2d1624084c902aa 0x29625adc0630d19) (w 0xdfa5bfc98300c6 0xdcc260437f8872 0x13bc5614b9f8a32 0x28341604ac389ea))) (q (q (w 0x243c3a34bab84ea 0x120426584c0977f 0x2f1e5db84209787 0x27c2586c2f71619) (w 0x3fc06249f181c6 0x10f25e6c40904fa 0x1b825e8c3390676 0x1c725ebc6e300c6)) (q (w 0x132c2514bdb93fe 0x15842af824297bb 0x2f86179832a97bf 0xc842cd850d1109) (w 0x22125f1c3670b46 0x168c0fc490d921a 0x280c0c588d097cb 0x2f8c07583210b32)))) (q (q (q (w 0x1c825f1c5a30e2a 0x2f6e14087cb17b6 0x9d415c84b90b35 0xc842d1886d058a) (w 0x1acc5ed86cb17cf 0x168c5f1871716f6 0x29c42534b7b8e2a 0xa3c145815b0a72)) (q (w 0x22b43554a7185e6 0x2c7a5edc6cb0ffa 0x13123a4c7490a76 0x2b7a5f1c15502b2) (w 0x269a56fc6cd032a 0xfc42394be98802 0x55400881c897d7 0x11442174bed82b2))) (q (q (w 0xedc3ee4bef87fa 0x1a8c27c85e68fbb 0x260433d84cd0c3e 0x17dc008800b002a) (w 0x2fa227cc69d0d0e 0x133434a45e78ac6 0x28fc295867b09de 0xd4c2b48bc497d3)) (q (w 0x14b427684a5176e 0x54266861d04b6 0x5640a980110016 0x28642af84f8978b) (w 0x187c27788ab0a5a 0x2fa41f583e9178a 0x2c00a85190d46 0xe2227cc50d0022)))))) (q (q (q (q (q (w 0x12924e0c9c106ca 0xf8c5494bc589fa 0x12d21f1c14707c2 0xdf2549c19906d6) (w 0x205c20a4be987b2 0x5640a9887697e3 0x2fce250850b10ef 0x440ab899b0539)) (q (w 0x2f3c30e4bf582a6 0x5416282c90c6a 0x2d6a5fbc0110016 0x7d45f946138c26) (w 0x1d225adc15902a6 0x13cc3b1474981a6 0x15d414543418682 0x112451845758a72))) (q (q (w 0xd761ae84788ec7 0x27425f9c9d10d51 0x143430e8bf984b6 0x2c00a85d90c3e) (w 0x5643b18aa10022 0x184a5fdc01102aa 0x17645fd86a91542 0x1a440ac81550022)) (q (w 0x2fcc30f46138ec6 0x1874265806304b6 0x112c5508bed0d1a 0x5640aa850d0c26) (w 0x1a44008800b002a 0x2bc31d46138ec6 0x132442083d907c2 0x7d40fd826100ea)))) (q (q (q (w 0x184c26184cf0ec6 0x44005815502b2 0x38c1864613802a 0x55c0fa8997053a) (w 0xc3633f820102a6 0x112c18682c91725 0xc3614084850c26 0x2e4c2248bf70d21)) (q (w 0x184c31b84850592 0x2e4e008800b002a 0x2a7c348804909a9 0x2e4c140869d1536) (w 0x184c242830d0d1a 0x1a441eb868c861b 0x168c34e8a9b110e 0xd9c07a890c910f))) (q (q (w 0x18a44d384010d22 0x221c16386350fc6 0x19ec2d186130c6e 0x54008800b13fe) (w 0x221e2ae88aa8c27 0xc3433282f30c26 0x4400580150d52 0xf0c1de80b0861b)) (q (w 0xefc058461386b6 0x184c252850b029e 0x2e4e0c98870921b 0x5640a9890d0c75) (w 0x1d40fa81fb04c2 0xc3434a8b5b09a2 0xc36008800b002a 0x168c186844b08e9))))) (q (q (q (q (w 0x2c00a8018861b 0x2c241864bf38022 0x2fde22484749613 0x2c2434680630c66) (w 0x2c008830d0b4a 0x764486430d802a 0x2934584c2cf03b6 0x157423989a7086e)) (q (w 0x13b4285857b07e2 0x1a5425284a3132e 0x55c0fa8b1f0c76 0xa040ac815502a6) (w 0x1a3420b833f0ade 0x4400a800b061a 0x2ff60828a4c97f7 0x2c245ffc15502ae))) (q (q (w 0x265e5ad89970c76 0x2fec29b88ab0d2a 0xa040ac815303ea 0x54005830d0ade) (w 0x54c0ab896b0022 0xaa41298b2297f7 0x50c187832b0746 0x18ec584829d0256)) (q (w 0x11cc31a84370692 0x1a74343815717fe 0x2c186868d17e6 0xefc5ad8011002a) (w 0x12942b781f50a16 0x269c0ac8153067e 0x14e42ae8537082e 0x1a545fd8a190af6)))) (q (q (q (w 0x1f0221bc68d15d6 0xe24035806507d2 0x1a7422283610716 0x2e8459d49a787ea) (w 0x44c15582a90086 0x2ffc31a89a701d6 0xfec29f869d0d0e 0x54005833f082e)) (q (w 0x13b427a84a50022 0x54c5f88463086e 0x1a34575869502b2 0x98403a890c886f) (w 0x2d3c31d8b0914ba 0x1a545ad8437018e 0x5640a981f515d6 0xc342b7868d03f6))) (q (q (w 0x7ee00880150016 0x5640a981f5132d 0x2c186856f0502 0x7ec1748011002a) (w 0x2c7c29d893a886f 0x104449d490d868e 0x1046277853d14b6 0x54c0ab896b1219)) (q (w 0x2c00a861f05d2 0x1a340fd84370022 0x7ec50486a883f7 0x7ee5f989f117e6) (w 0x1a645f684f90991 0x16a445b843786c2 0x18d407a815902aa 0x54008800b0d22))))))) (q (q (q (q (q (q (w 0x13cc300846489f3 0xaa43f6857b1676 0x14fc29b83fd102e 0x1a7431a80f509f2) (w 0x18a4071829f05d2 0x1aa40a981570002 0x1c340fd869115c6 0x440058015061a)) (q (w 0x1e0c06b44f997e6 0xffe1fa83ff084e 0xffc45b84370865 0x3ac0368113003a) (w 0x96c195830f0582 0x55427c82c30c3a 0x2fd4140868702b2 0x18a4071829f05d2))) (q (q (w 0x1aa40a981570002 0x1c340fd869115c6 0x440058015061a 0x2141d6415997e6) (w 0x196c53986f9026e 0x1dac18780c70c52 0x18d40848ad50fbe 0x2b8c35482f30856)) (q (w 0x7ee00580150022 0x2adc5f683330c6d 0x6dc53983ad07de 0xb0416880eb0272) (w 0xa8c215815715f2 0x196c09b80850266 0xc2c31d81fb02aa 0x564332820103ea)))) (q (q (q (w 0x2c186870d15c6 0x2ce209cc011002a 0x15ec219845109e6 0x14e429f87770afa) (w 0xb04075869d0d0e 0x18ec0fd81570642 0x8040fa830b05e6 0x5643328ae30d52)) (q (w 0x554005830d0e1a 0x18a20abc011002a 0xa2c06380d30272 0x18ec0fd832102ae) (w 0x8040fa830b05e6 0x5643328ae30d52 0x54005830d0e1a 0x2ffc31a41398022))) (q (q (w 0x4400580150fbe 0xbcc3cb86a882af 0x1a34069815705d2 0x4e431981590cca) (w 0x7d600880150016 0x1004223884502ad 0x7d42f386a905e6 0x56433281390c66)) (q (w 0x4e600a800b0022 0x12320abc44706b9 0x23120acc53b0f6e 0x142423441f5820a) (w 0xe941d581b3162a 0x18720fdc139073e 0x1b4100c935099a 0x802186c113163e))))) (q (q (q (q (w 0xc340688411149e 0xcb430c833d098a 0xe7c1d283390756 0x9bc29f818b0272) (w 0x1ac06880288403 0x16cc03d816d0692 0x16c42f085b90b8e 0x13ac0cc81970326)) (q (w 0x9bc4cf82010c6e 0xab4154853f04d2 0x41431a8775123e 0xcb430c844501d6) (w 0xe8c09c833b0672 0x7ec31684470c52 0x4e419d8339087a 0xf4c3f8861c8053))) (q (q (w 0x1184252879f02f6 0x15f427684f30a46 0x16742ae87ed0af6 0xcb430c833d0a1a) (w 0x15f203dc139066e 0x13d45ef879f08c2 0x14c429683b507d2 0x24d43b5866500f6)) (q (w 0x18d4189831115d6 0x27e43168629020a 0xc9419384450e52 0xcb430c8029061e) (w 0xe7c1d283390756 0xd02014c1390676 0x3442d9407b88c6 0x1b457241fb8196)))) (q (q (q (w 0xc3635889348403 0x2d62199c083025d 0x59e3f782f702ce 0x10921a0c44b139d) (w 0x18a41aec44b1336 0xcec19b86190092 0xe7c1d280291306 0x12614081390756)) (q (w 0x4e419b833b06b9 0xeb626a8a9e86bb 0x2092208c27513d9 0x168c208880d01ce) (w 0xb141ae8049075a 0xeb65f3813904ea 0x13b427789df1269 0xd8c1f488188823))) (q (q (w 0xfdc1968aec884b 0x118420b84250736 0xcb430c857908c6 0x187c1a3863507ee) (w 0xce419e89a30996 0x18b42088049075a 0xd74314833716fe 0xe7c1d280291306)) (q (w 0xd1c40981390756 0x10444d184cb0c3e 0x12419c8337067a 0xeac0148b7f0c5a) (w 0x18a409c83a5073e 0x18da196c3ad06ba 0xeb431a832d179e 0xa44c180490c3a)))))) (q (q (q (q (q (w 0x4e41d5839f074a 0x260c30c83d68093 0xeac1cf83a50052 0x142c252432d8272) (w 0x86c44f435d830e 0x3a410dcac9094a 0x11a42078337067a 0x4e41d283ab073e)) (q (w 0x18744ff893506ba 0x199419b833d065a 0x260c031862d0092 0xeac1cf83a50052) (w 0x85446040498272 0x18a42258420865b 0x4e419b833b0092 0x22ac186884c8093))) (q (q (w 0xa2c147853902b6 0x31c4cd866505e6 0xcec19b833d084e 0x2b8c31680010c52) (w 0xe7c1d280291306 0x12438681390756 0x13040d484d88093 0x1af4217430d8992)) (q (w 0x14dc219435d87fa 0x153c22e8016874b 0x252a1d5c48106e6 0x29740c287b91476) (w 0xb8c25243ad8902 0xb92208c29305c7 0x2eaa212ca6f080a 0x1c340d886a50f5e)))) (q (q (q (w 0x2eb221bc185085f 0x14dc3f944698ad2 0x3242d544f98af2 0x3dc56a80d68af3) (w 0x1c4206bc2a30c86 0x175a2d5c44b0b06 0x2e6a2dcc06b00ca 0xf74053403b8076)) (q (w 0x96c0de43dd8162 0x179e12d8be08baf 0x293a30cc3730879 0x9a4521462985de) (w 0x18de11883148c6b 0x4da31dc04d1045 0xd4216dc13105b6 0xba40ac43b18762))) (q (q (w 0x2e120acca65082e 0x12045ee465b87d2 0x1a6616288a48d0f 0x2d4a2b9c5350ae5) (w 0x21ac5e1469d86b2 0xfbc59246b18902 0x168c5b9470d87e2 0x1e0e30b84c88e23)) (q (w 0x2f423dbc3210d89 0x1fbe4d4810301fa 0x204e08380ff0cc9 0x18fa0abc5a502ad) (w 0x2fdc36648458e1a 0x227e1de847690d7 0x512452c26f149d 0x48459248c18242))))) (q (q (q (q (w 0x95e12b853292d7 0x12045e1837b0985 0x28043c2437b8996 0x2f1c5238a2b0846) (w 0x1e1622384010c32 0xdf644b8a3d06f9 0x111244bc0fd0cc9 0x1942d64997820a)) (q (w 0x1e642ce499f80d6 0x10f63b9843c8f33 0x10f23dbc0f50f6d 0x1aaa21ec3db07b2) (w 0x13bc57949039206 0xe6c12c89b29347 0x276c4d18533004e 0x13bc4b0896309ee))) (q (q (w 0x2e74476496188fa 0x29cc365496385d2 0x16f44de49a38cbe 0x24ae038892a934f) (w 0x26a606887c10825 0xaf2220c3770881 0x26fa4d9c27d01fe 0x40c22049bd81c2)) (q (w 0x225e08188968883 0xf9c1c483611309 0x26f4210833f1656 0x108620087a30cbe) (w 0x51c0a1809b12d5 0x25ae04980ac8f47 0x2692210c4470841 0x185c2ce49858ad2)))) (q (q (q (w 0x158c53b85988c2f 0x111c43e89f8937f 0x273e4cf85fa90fb 0xd6a4f6c2df0471) (w 0x16da01ac0350786 0x15e21e1c6cf09de 0x151c15c4579819e 0xf2c55545b78b3a)) (q (w 0xb6410b82389403 0x1fb429c8b0c8473 0x132424084d8947b 0xd840e0818b098e) (w 0x6dc456838b0a4e 0x143456b452780da 0x22b612d8a3f0382 0x44a52dcac5078d))) (q (q (w 0xd74565482f905e 0x26564ca884094bb 0x2061aa8081078d 0x29de38781950de5) (w 0x9d414d82b50b69 0x2aae12382c08b6b 0x131255bc1ad03c6 0x1024007848102a2)) (q (w 0xb64158829a82a3 0xa4c4994ac584ea 0x2424082e70eba 0x2fc20484050a8a) (w 0x2b140a884c2817f 0x2fe24080bd017e 0xb041ef80ff1081 0xb8400784c50986)))))))) (q (q (q (q (q (q (q (w 0x120413a80bf0a9e 0xa5e14b88a682a3 0x16d406e80b90eba 0xb9416e82e102a2) (w 0x9d424080bf0a9e 0xa7c06e88a6817f 0x8140c084a10446 0x5413a8481035a)) (q (w 0x164c2a74151817e 0x2e405e82e18582 0x12040a884c304ea 0x1284111829e82a3) (w 0x3ec55b42e78302 0x2fc0a882e7040a 0x2fe13a8481002a 0xa7c28582fd0409))) (q (q (w 0x1284453835705ce 0x6c419c81850946 0x130c26081e302aa 0x54605f82750902) (w 0x1ebc06187c70f21 0x228c4ac85630a36 0x30e0a882750902 0x142c3e283170941)) (q (w 0x1fa42a7840d0742 0x30c05f82750902 0x60445382e68187 0x30c0f1c2750902) (w 0x2adc59b84c48187 0x120406181ad0a3a 0x1a8a061c15104ea 0x30e06181398272)))) (q (q (q (w 0x5462518849066d 0x13040d88339030a 0x2fb405f84810986 0x12431743178186) (w 0x544351c1850b6b 0xb9c20e84a282a3 0x164c3d7854f0302 0x6c4262805b0582)) (q (w 0x2fc13a848102a2 0x30e18b80c317da 0x4e424080bf02a1 0xc5e1bb891a85cf) (w 0xa7c25082fd0a15 0xcdc01c896f06ae 0xa4317441d8902 0x107425181850c5f))) (q (q (w 0x2f8c0d681e3040a 0xb9c05f8275098a 0x107624080c3062e 0x101c2a785810a15) (w 0x229c1ab829f001a 0xce40c284a30942 0xb9c05f827503c6 0x10741b98481062e)) (q (w 0x21dc51740bf8186 0xb9c05f800b02a6 0x2fe24080c3062e 0xeac5e680d90ce5) (w 0x4e41bb83390812 0x14043d740c384ea 0x30e1d080c282a7 0xc7c3f481810949))))) (q (q (q (q (w 0xcfc061801702a6 0x1024160854f0ff6 0x9d4240833901fe 0xddc25d83610272) (w 0x2fc26686bf06e6 0x153c203800c8187 0xc7c3d786590a02 0x1fec19f84a512ee)) (q (w 0xd8409c82750902 0x1afc0c283730976 0x1f820f1c0bf099a 0xd5c5e242e7880e) (w 0x78c0614317801a 0x78e0c283168187 0x78c014840912b1 0xddc13a848105ce))) (q (q (w 0x2b9a18bc0c306e6 0x36416087af0302 0x107609c827501fe 0xa7c18087af12ed) (w 0x107419c818501be 0x2fc25d813904ea 0x8ec417441d86ee 0xefc14f80c7005a)) (q (w 0x1294208814f0a02 0xce42a7818506ae 0xb0407580ff0876 0x133413a84810572) (w 0xddc05f84bb0272 0x54a18bc317083a 0x12921dfc3170272 0x293220ec18506ae)))) (q (q (q (w 0x26cc21dc2750566 0x12041df841d0052 0x30c1bb80bf0976 0x28ec25240c3862e) (w 0xefe2b4854e862f 0x5a2c0c00d080e 0xefe13a8409077e 0x30c1df85810671)) (q (w 0xddc09c82750902 0xff421940c386e6 0x17bc2f885df1242 0x9c1d883eb07d2) (w 0x96c3fd8b010fe2 0x1bcc38c8361077f 0x133424286b30e26 0x19a22c0c0c3017e))) (q (q (w 0x4e4568465980c6 0x23e401c82e28f23 0x2e419c818501be 0xe9c4e5854f0f22) (w 0xae444d82bd1082 0x4e425d82750902 0x19a2171c0c3017e 0x37c3c8c6750002)) (q (w 0x1e401a88888fc3 0x205451d824b094a 0x1f8414f8791060a 0xe7409c8339030a) (w 0x16c42083d907c2 0xa4c18283168fc3 0x458086b4862f 0xacc07d87e0905f)))))) (q (q (q (q (q (w 0x133426582750902 0x30c05f84bb096e 0x502171c58105c6 0x1fec35a45818242) (w 0x12ec1718a4c8fc3 0x1d4a171c275017e 0xb8c38e872b0002 0x30e05f84cb0186)) (q (w 0x16c171c0fb0671 0x6140c087af0582 0x3ac1d2487784ea 0xba440a857b0e12) (w 0x21dc252829f09da 0x9d4240867301c6 0x6543aa838b067e 0x12ec03683610186))) (q (q (w 0x1d4c26686bf0272 0x222639580bf0996 0xd6418b81270289 0xe9c1f080fb0672) (w 0xb0402d8841073a 0x12040fe831d0572 0x4e425d80c304ea 0xeb41714127817e)) (q (w 0xa5402d8841073a 0x132c13a82b90582 0x49c3e384bb0186 0x197218bc0bf0272) (w 0xc5c187832b04b6 0x13341748127102a 0x49e44480bf0272 0x9d432e88771369)))) (q (q (q (w 0x12ec266825b062f 0x222406180bf0272 0x25441df431d824e 0x13342428bbf062e) (w 0x2fc09c84bb06c2 0x49c44480c3081e 0x11c49c4127863a 0x14b411981a10006)) (q (w 0x17c427685cf0b7e 0x9c1d884a50bde 0x21c458087f102b6 0x1f8412d806d067e) (w 0x121415181270d6a 0x133414084810952 0x2fc061840f06c2 0x21dc25240039112))) (q (q (w 0xb041d5835302a6 0x287c19c80ff14de 0xc1bb840112e6 0x9d424084bb0186) (w 0x1112001c0bf0272 0x30e200800301fe 0x287a093c1070889 0x30c317415381ca)) (q (w 0xc200812702a6 0x604181829e8187 0x2d140d68aaa824f 0xc09c8275040a) (w 0x11bc058863882a7 0xc8428c859b04c6 0x88403a84a5176e 0xa7c1118301042e))))) (q (q (q (q (w 0x109422e81530302 0x2fc266827514de 0x215c06e800f0012 0x232c5a241a18902) (w 0x682110c2dd040a 0x15ac55141a181f6 0x13242b48b888607 0x10443dc83370362)) (q (w 0x60414f83010446 0xc09c82750902 0x4e418143178342 0x120413a854f0006) (w 0xb74351829e863b 0xc7425c81b1168a 0x68400180bf062e 0xb7624082750a9e))) (q (q (w 0xb7441282210535 0x4e413a84810a9e 0x224c5a242218006 0x19d216ec0030272) (w 0x9d421b829f05f6 0xb740d080bf0996 0x2b2c1f48af2862f 0x15ec229865d0ce6)) (q (w 0x288433b857f127a 0xba417d84ed0852 0x103c240829f094a 0xc760ca8353075e) (w 0xcde35a87eb0e55 0x18521d5c18114f9 0x104609c82750f5e 0x109624083530756)))) (q (q (q (w 0xc5c17d831d0cd1 0x109419d8185053e 0x133413a822105ba 0x68406180bf0272) (w 0x30e24083530756 0x30c0728411073d 0xd4c1d581a10272 0x11a400940c38902)) (q (w 0x30c13a82218a32 0xc24081b10992 0x13fc17e82dc862f 0x6143dc83ad053e) (w 0x30c18b85b501ca 0x2fc26582750902 0x88c25240c38342 0x22540c2803911f2))) (q (q (w 0x414461875d0b6a 0x230a0d0c2750902 0x68446485b5020e 0x205433941a184ea) (w 0x6b40df815b053e 0x1b409c82750316 0xb7421d897685bb 0x1c74000872b04ea)) (q (w 0x2fc26686bf0186 0xbf60d88a4c85bb 0x41433980df0b6a 0x1cac13a81a105ba) (w 0x686061871d0002 0x3fc16ec4090889 0x439581a1062f 0x68606180030e3a))))))) (q (q (q (q (q (q (w 0x132416082471029 0x56c0c58669053e 0x9d416e882f10e2 0x120407d825b0002) (w 0xc05f8139099a 0x41c417431d8342 0xa74464815b0b6a 0xc0411d43ad84ea)) (q (w 0xc408286490f22 0x61414f84a5006a 0xf9c27686150b6a 0x13242868a3f0a5a) (w 0x12041d682b50566 0x4061800304ea 0x13340d084cb04b6 0x21ea159c31d017e))) (q (q (w 0xa7c174832b061e 0xb0218ec25b04ea 0x6040de818b0f5e 0xeb609c827502b6) (w 0x104617d830102a5 0x96c15983ad0639 0x104414f42b38342 0xeb60018316863b)) (q (w 0xb0425c81b10631 0x133413a81530f5e 0x19720a9c0bf0272 0xc6605f84cd0822) (w 0xc6414f818102a5 0xacc35a810504ea 0xace05f84cd0002 0x16d411e82491311)))) (q (q (q (w 0x132414f8101102a 0x191c0c5815b07ce 0x21c458088ad0cce 0x4e413a848100da) (w 0x30c359825b0006 0x8f607d80bf099a 0x2c04333815b0639 0xacc359825b047a)) (q (w 0x13340d080c304ea 0x62c526423d817e 0x9d4124c25b10e2 0xeac1fa88348567) (w 0x14642c983930a9e 0x1324160897902a6 0x1ad432e89e30362 0x120415986b30002))) (q (q (w 0x684061800304ea 0x8f406380bf099a 0x408286b482a7 0x3ac43f41a18d66) (w 0x3ac43f81a08567 0x133411e80c702a6 0x16d20a9c0c3017e 0x20b20d0c0d901be)) (q (w 0xa7c06281810a8a 0x4e413a8411023a 0x3143c8871e818b 0x132c0a980c3075a) (w 0x60421740c5817e 0x8f605f84cb030a 0x8f414f84110ce9 0x132c0a98275018a))))) (q (q (q (q (w 0x146c40a40c5817e 0xa7c15a84c90cea 0x4e413a84810f9a 0x2fc26581530006) (w 0x614506423d818a 0x132c0a980c5047a 0xacc36040c5817e 0xbf40d0423d818e)) (q (w 0x54c062823d0cea 0x2fc26684cb04ea 0x2c041828922818b 0x18c395866904b6) (w 0xc145dd4153818e 0x54c32386670202 0x54e13a82b3018e 0x8f635980630d69))) (q (q (w 0x2fc266810502a6 0x1c720a9c0c50186 0x92439542b38492 0x8f413a82b300c6) (w 0x30c0a982dd0493 0x31405f84cd0006 0x78c07381268007 0xd342d087a70f5e)) (q (w 0xb9c00185630e52 0x30c06281530492 0x9d405f84cd0272 0xc842e240038902) (w 0x6c41e3846f149a 0xc24084a514ae 0x4040098bb714ce 0xb443dd40bf8b6a)))) (q (q (q (w 0xc08080bf089a 0x16d40d8888f14ce 0x9ec16882b8817f 0x2fc28082050f5e) (w 0x299c44784c90a36 0x4c0d880030902 0x127a05fc1390b6a 0x206c10240c3976e)) (q (w 0x133437d838302ee 0x11345db814b018b 0x6c41bb805b0006 0x151c157859881cf) (w 0x272420689e705c2 0x39c22585a30996 0xddc09c81b10902 0x2fe2da80bf00b6))) (q (q (w 0x1b2c36c80010d99 0x1c7c031872c81cf 0xc2ec82d0824f 0x16c05f81b10f16) (w 0x2edc06240bf8b6a 0x12840bb81c48297 0x31417083c104f6 0x103456084cd0902)) (q (w 0xddc02d80bf0296 0x16d400981b10272 0x6c41ba8a14817f 0xb0458182be818b) (w 0x1b5c49d86da8297 0x15ac0e241538d9e 0x132c35841c58a86 0x92629f82d483c7)))))) (q (q (q (q (q (w 0x10cc1b083810f05 0x1254247853b08f6 0xaa430782aa855f 0x7ec1fd8b1e8567) (w 0x1ac2e385cb0b4e 0x16844df42d580ca 0x1b4424088ac85bb 0x28fc5ed8361095a)) (q (w 0x21c403681b7071a 0x12b436842e184b6 0x1b12173c50d0a4e 0x1b3a17ecae91426) (w 0x17f428b4319923a 0x18c20b8c1710b8e 0xa944d081130f86 0x197c0fa86c50322))) (q (q (w 0x5c4103820f0656 0x120418c852d0466 0x39c363867f0da2 0x2c044388551081e) (w 0xcfc4eb86cf04b6 0x18fc1f4838b0692 0x16da0b8c06d071a 0x13b4296850d0642)) (q (w 0x2ba426b86c5094e 0x1b3c19f81710952 0x6dc2a889d70716 0x56c438818b00da) (w 0xb9a0b8c25b1602 0x83e29685330702 0x105a170c52305c1 0x17d42f287c307f2)))) (q (q (q (w 0xbf41b842e78be6 0xfac1f4838105ce 0x12c10782e10a62 0x21c40c5817106c2) (w 0x1b1c369825b05a2 0x6dc20780e70002 0x10620b8c06d0aa2 0x3442d6420f9352)) (q (w 0x1672170ca330196 0xb9e2ae85351446 0xdfa17ec11f0289 0x38c4de431980b6) (w 0xdfe2d28582863b 0x16aa1d6c5a50931 0x167c13244118b4a 0x1096070869c84cb))) (q (q (w 0x1e32181c5430605 0x38c49f442f868e 0x10ee03685b8886f 0x562198c33109e1) (w 0x103c1ff415981a6 0x53c56482da87ff 0x3c00380be88a7 0xe742408a670d26)) (q (w 0x342da445d8742 0x1266090811d08d3 0x15f2278c1f3118d 0x24d227fc55f08a2) (w 0x112c518452387e2 0x1a406881128a4f 0x15ae52885328a9f 0x160e03181950e2d))))) (q (q (q (q (w 0x286a2c9c5a108ed 0x28dc522459f8892 0x9822d5c545073a 0x1aca0fbc1f703fa) (w 0x12d20fec6c3032a 0xe2a130c231046a 0x20da1d8c38d0762 0x12ce28684b30f5a)) (q (w 0xf1a2dbc0010ead 0x1d3c1eb435f86be 0x1f40708ba48b73 0x171613f86f08b7f) (w 0x1b0c3b185b90e5d 0x16e429387208b73 0x11dc1f886568b73 0x1d322f7c5a30b97))) (q (q (w 0x1c3af45f3818e 0x1f1419f835b0716 0x9bc5988a4e8bfb 0x1fa2307c2a9055a) (w 0x166c103862f8a36 0x16cc1878b3b0b32 0x32c3a2860f06d2 0x1b43a6838b01a2)) (q (w 0x1d3c1a380f5179e 0x168c2dc86a90e1e 0x132c2f785fc8c1f 0x2f3c03687450902) (w 0x103c15185b9036e 0x11ca2f7c60f0e76 0x1cec49683e70892 0x1c842f7872f0b72)))) (q (q (q (w 0x61416545fd8a4e 0x183e45887ef0d0e 0x1d143078b8d111d 0x17f4438818b0326) (w 0x6dc354875504b6 0x1cbc224806d0546 0x16e429387210bde 0x2a2c4d687448bdf)) (q (w 0x19dc40a87d901d6 0x1cbc35480c70536 0x2c4454e8275058a 0x1c84224872f0e76) (w 0x17f62f786f10896 0x1f643d7880d11ad 0x1d7411f82bd036a 0xc13a86a901d6))) (q (q (w 0x17f40018745116e 0x1bc40db8a9d058a 0x1cbc1fb85b90bde 0x17f622587210892) (w 0x168c0fc85470f1d 0x1cd2307c5ef0de2 0x183c2a981f90a8e 0x6dc3a28a8b01d6)) (q (w 0x1cbc2dc85ef0de2 0x183e22587210892 0x7e42b485cb1141 0x2d942d185ef0de2) (w 0x17f40698b570c1e 0x112c397872107ee 0x13412245cb8892 0x20540d0823f1166))))))))) (q (q (q (q (q (q (q (q (w 0x203c32b8677025a 0x1aa4580815b100a 0x1d2454e8275058a 0x16e412d85ef0de2) (w 0xb143aa855b09aa 0x1bc40db8749153a 0x1cec2e585b90bde 0x62601d8188847f)) (q (w 0x6dc1628275101e 0x16e42e585ef0de2 0x16e2122c23f0e42 0x27d431645fd938e) (w 0x9142ad80e509aa 0x2a74162827504c6 0x1cec2dc81b70bfa 0x1bc42e5823f0e42))) (q (q (w 0x2f9211fc7550bde 0x17bc37882458a8e 0x168c51387348ab7 0x1bc42dc81b70ab6) (w 0x156e11f85cb0bde 0xb1413a89f30ced 0x172c10086da8b97 0x1c842ad80eb16ce)) (q (w 0x1bc411f85b90a4e 0x2654551423f8bde 0x16de11f85b68ab7 0x1e622dcc2f11551) (w 0x16622e5c5690242 0x5dc16d45ef8ad2 0x114c4ef84a1006a 0xfec19745fd8902)))) (q (q (q (w 0x183e20c841507f2 0x1caa318c2750579 0xfb4496469d921a 0xd1c3fd85f9165e) (w 0x1c9c37b8aeb07db 0x8cc4e883ec8d47 0xbb44c085dd10e2 0x1bdc0fd85ad0d46)) (q (w 0x32c0368b310e4e 0x12c19b43ed81a2 0x1b41a381b70ff6 0x196a19bc69d07da) (w 0x106449683ed87f2 0x1c9c37b872b163e 0x19a232dc337068e 0x1cbc32d80c70612))) (q (q (w 0x1d2436681b7066e 0x5c436c4337890a 0x1b2a34eca9d0cb7 0x1b6456f869d0842) (w 0x1fea34ec6db153a 0xc741b08429067e 0x10042238a2b13f2 0x17b4247431d8cbe)) (q (w 0xcac29a855f046a 0x27441e78a191156 0x13bc579867d04b6 0xe1452484c6846b) (w 0xe1c0e0438586c2 0x1e7c43082330ae6 0x13641c2835d1596 0x19f411a82ed05ea))))) (q (q (q (q (w 0x2744579850d079e 0x1b4c365831d0d9a 0x13bc0db84850d8e 0x154412d869d0da2) (w 0x149c36c431d82e2 0x1a7218ec6cb063a 0x48c332435d962e 0xfc03e80830452)) (q (w 0x16b409981370bc6 0xe6c17482ed05ea 0x31c4a680cb1466 0x24343eb8b2f12da) (w 0x13bc36386d30cfe 0x18fc48688290d3a 0x1ff41ae83eb07d2 0xc7412d869d090a))) (q (q (w 0x14440c784b08247 0x1b3407788b4831f 0x2bfc35e86cb0842 0x2ac4369887111fe) (w 0x11f40b284f70d8e 0x1a74277812304b6 0x1b1c36982348247 0x48c4e841658d3a)) (q (w 0x1b4598816505da 0x1b5c091c69d04b6 0xd0c33e838e82cb 0x1b3c2d189e6846b) (w 0x2f3c36886d70246 0x240c0db82cb0d8a 0x48c29386ca8247 0xc761aa84288247)))) (q (q (q (w 0x2f942b4870d08ed 0x48e09185a30c7e 0x21aa1aec8cb13c9 0x1782091c5a30246) (w 0x10e453341fb83f6 0x6a43c5438591d6 0x1cc0188182879f 0x77c5b4825f0432)) (q (w 0x133402d868f02ee 0x18fa039c1a914ce 0x20c40ee418380e2 0x60c5c041df8352) (w 0x60e1e781df009a 0x2b7c15784ef0db5 0x77e09186d90d9a 0x77c4d981070051))) (q (q (w 0x56c0ba86d701d6 0x1cc36781a90306 0x812014c67f079e 0x2dc2a3827b1512) (w 0xa633f80290f5e 0x25da039c0fb1499 0x6a433f87af0b12 0x2dc53d863e816f)) (q (w 0x280c2ce40b78352 0x12dc22241758642 0x6a452681750a9a 0xdc205bc105016e) (w 0xe2c1c785f50796 0x29320bac10d0f86 0x2dc409847f08b2 0x78205bc1a90c7e)))))) (q (q (q (q (q (w 0x162431f8b7702ee 0x1a4c027822104f6 0x120456084cd08ba 0x6a405b80e70cfe) (w 0xf9c46a41838246 0x13c02b852b03c2 0x1dbc34987030a1a 0xabe12f81a90a96)) (q (w 0x7843db815b03bd 0x1c0c02d804f0582 0xabc12f86cd0d26 0x60c36784ef0c7e) (w 0x48c36c8adf0db6 0x19921b8c1a9016e 0x56c0f0806f00e6 0xabc1b8847b091e))) (q (q (w 0x1b6c2778a7b04be 0x18fc0d480b715be 0x48c36c81830d9e 0x185c1f4896480e7) (w 0x54c1a583310d7a 0x13bc36386d309ee 0x54e36d86cf0dae 0x54c29d847b14f1)) (q (w 0x1ebc2c482c101d6 0x2b7c33f8073038a 0x1b640d480b70d9a 0x1ce36b81830246) (w 0xc3428682031595 0x10cc2288b2106c2 0x14ec24488610862 0x27442041c58a6a)))) (q (q (q (w 0x1fa425b805b0496 0x11ec0e2409d8606 0x3ac0ef809d02a6 0x1b3400086c70582) (w 0x6a405b8adf0db6 0x60c36786d70c7e 0x76436981230db2 0x19fc3d7802900e6)) (q (w 0x25428d824a813b 0x152c13d855b040a 0x19fc3d7809d0a8e 0x76431f81a9016e) (w 0x2c204ec02900e6 0x1e7c2278b25010e 0xf9c1f483eb04a6 0x143428c852b0a5a))) (q (q (w 0x21e10386c70da6 0x7640ed809d0b3a 0x13bc31f883f00e6 0x1b6c36b81830d9e) (w 0x2dc09186d915be 0xf8405541538052 0x23b4420808307b2 0x280c0e788ab00b6)) (q (w 0x27404381530aba 0x20fc03981d903b6 0x60c36784ef0c7e 0x1b6456f86db0dae) (w 0xa40d480b70246 0x59435540298642 0x29f459240738052 0x1fa43ed4087976e))))) (q (q (q (q (w 0x1534043809d840a 0xae4539851b0a32 0xd840c5815b0992 0x19fc1df88711602) (w 0xb4424086c70da6 0x1cc36780e70002 0x1aac36b825b0cbe 0x48c36c80290d9a)) (q (w 0x1e140b286ce80e7 0xfa42ef40878d56 0x196a055caff0a56 0x1cc04386cb0246) (w 0xa601486ab0dae 0x1ce22284bf0b39 0x265a014c3210051 0xc845af40878a8a))) (q (q (w 0x39c0828545016f 0x54e0918029081e 0x111441e839d1639 0x197c0a981050642) (w 0x48c014840f01ce 0x194466898c81cf 0x1b4c1c6896100d6 0x17fc50086d70d8e)) (q (w 0x114436386d31072 0xd9c3ee8adf0db6 0x39c36584210d9a 0xa436881230db2) (w 0x1aac0808ba682a7 0x21844b183bf0cca 0x1b341b382e70afa 0x9fc19086030dae)))) (q (q (q (w 0x1b4c33f863f0cbe 0x1b4407386cb0d8e 0xb7436d81530052 0x9fc36541538cfe) (w 0x12cc11740e781ce 0x22d429d80eb0f6e 0xa436883670eb2 0xa607386cd02a6)) (q (w 0x16c2073c98f078d 0x13d412b41538626 0x2c7c1b0895e82cb 0x89404841839032) (w 0x1b141a286d08123 0x1b120e2c0290d9a 0x73e368802911ce 0x1c320edc0f11699))) (q (q (w 0x1b34000863f1346 0x77e23981230db2 0x27a421883eb12c9 0x14dc2af83a50a66) (w 0x8963f684f504b2 0x7c62af81f10ee9 0xfac2798b870af5 0x8845db8a5a845f)) (q (w 0x131426484cd0a32 0xaa4240818b04ce 0x1b3c4288665055a 0x13b41748963064a) (w 0x114435e84ff10c2 0xd8c0f8822f12ca 0x197c539863f06c2 0x1b2c07a8225038a))))))) (q (q (q (q (q (q (w 0x1b3456f86db0002 0x1b6401486c50dae 0x71636986c70246 0xc9c11783fd16c1) (w 0x7140e583a50866 0x1b1436986c701ea 0x2b7c36d86d70052 0x71636681230db2)) (q (w 0xd8c29b83fd142d 0x10c41888313064a 0x1b1c0e28a75086a 0x1b6c36b86cd01ea) (w 0x1b1409186d915be 0x15a442241c58052 0x1b1453a830f0b32 0x80c4b241f18052))) (q (q (w 0x1b4c187859b0a1a 0x2c2a110c6d70d8e 0x14ac29989a10416 0x2a9c13782430af6) (w 0x1b4c11082ad0552 0x3d446e83e70d8e 0x1b5c0e784a903e2 0x71423780290d8a)) (q (w 0x1b6456f86db03be 0x2f2a105c6cd0246 0x255c29f804500d6 0x10cc3ca87f1071a) (w 0x88607a83630daa 0x884105844f1089 0x11bc0e784a903e2 0x1b340ef81c507ce)))) (q (q (q (w 0x1b5c01486c50d8e 0x101c40e865e838b 0x73e0e2863f0e1a 0x27620efc3a71309) (w 0x2a0c1e1852d099a 0x31c01c80370a1a 0x97c5bb82db10b6 0x1c449580a9049a)) (q (w 0x1aac2b7867f00fa 0x1b5c09186d902e2 0x7c60e28b2b0d96 0x4c405880c71215) (w 0x1994102811d0106 0x82e33f80930132 0x82c0a3885316a1 0x7c444b87f716ee))) (q (q (w 0x1b2c32f81710d56 0x1b5c0e2867f1656 0x18fc0e781230db2 0x91c284865e839f) (w 0x73c36d87290d36 0x19fc58741cf8cfe 0x13ac07881748417 0x1ff410586db0786)) (q (w 0x10ac36b86c70d9e 0x218c36580290d8a 0x5d60e281cf01d6 0x16ec0b6834913d5) (w 0x17742f085c90b5a 0x15aa0b6c6c70da6 0xcac174822709da 0x50405281dc8417))))) (q (q (q (q (w 0xa9c08a84770316 0x5b4137856105ae 0x43c10582530652 0x97c04181770216) (w 0x81c0b8863f0d56 0x247c0788b51059a 0x121416e86db00f6 0x1b1436b867f02ea)) (q (w 0x1b2c09186d90052 0x7140e780eb10c6 0x1c3402b80a2822b 0xf7c22b8477028e) (w 0x166c2a28569088a 0x3ac0e281150b32 0x7c43324115839e 0x50c1f88093023a))) (q (q (w 0x73c07587a3028e 0x39a0b6c5a10db6 0x23c4222850106c2 0x2b4332809b0812) (w 0x7140e780eb03e2 0x20c2c785a10db6 0x39e33f816d16a2 0x714386846f148d)) (q (w 0x45c07381cf01d6 0x43c5bb816d16a2 0x18fc1e186ab0fee 0x1b5c33f810b02e2) (w 0x1b6408a85a10db6 0x3ac43186cb0246 0x18fa073c1c5039e 0x456073830f02da)))) (q (q (q (w 0xddc23b870d0145 0x12d422b86d1028e 0x1434222836107be 0x16642cd85450ad2) (w 0x39c18782a5022a 0x73c07580290d8a 0x2c6a014c65f038a 0xedc40040e787c2)) (q (w 0x45e19b8712822b 0x2ab2091c249125d 0x1d9a0b6cb2b14e6 0x187c009804d07de) (w 0x5d65a8814482e3 0x81430f856d0249 0x26c04c8093126a 0x1f404280830d2a))) (q (q (w 0x4740b88204824b 0x51417e81470242 0x2140418695024a 0x28cc209412580fa) (w 0x2d4409241718b5a 0x1892092c6950106 0x24d20e2c79f04a6 0x2f605e809b103a)) (q (w 0xb64102822306bd 0x36c05e83f1026a 0x26408e81250d2a 0x6e60dc87c8817b) (w 0x47409280bd0261 0x4c205ec11d0282 0x49405e81cf8172 0x4940e740bd823a)))))) (q (q (q (q (q (w 0x2f408e8143023a 0x73e5e78730817b 0x22920f8c4bd0051 0x16dc390420b84e2) (w 0x36c2da42218e5e 0x56c56d424981c2 0x654031871c84af 0x41c07f85b484e3)) (q (w 0x9ee06985ae81ff 0xabe33480010ccd 0xb364c1800114b1 0xb6639280010e2d) (w 0x2a82186c5830e49 0xdc0e380e9001e 0x112c2658481114e 0x3c5bc805c838f))) (q (q (w 0xdc0c380e903e6 0x71c45384cb0902 0xa5c22584cb0902 0x112c26584810856) (w 0x71c22486e2838f 0xa5e16588b0838f 0xd7e1498035026d 0x1764225844917ad)) (q (w 0x12840c28a6286e3 0xe743e2850b06b6 0x13040f981af1082 0x176240805d0986) (w 0x13b424f835f0941 0x120412d852d0cc2 0x17428686ad0dda 0x71c265844b0892)))) (q (q (q (w 0xb2c1b885d913ce 0x1b8c1eb85a313ce 0x1ba422584490dc2 0xbac3b441c78bb2) (w 0xd7e5a188ea8597 0xdc62408ab5070a 0x1dc21c2c3570019 0xf7c0e643b78996)) (q (w 0x1d841d080be839b 0x2d940e6800f000e 0x112c26584811392 0xefe0068760839b) (w 0x1fa4280889f093d 0xefc2d181390b32 0x73426282b10bde 0xe0c2258a9f0b46))) (q (q (w 0x1764265848116ca 0x2bbc09b41cd838e 0x299417486a70cd2 0xac6389833f006a) (w 0x1b415889d30d0d 0x1cac35a825b0896 0x17640e687cb0b4a 0x71c0018029076e)) (q (w 0xd7a0e3c1c706e2 0x7362a587030872 0xb1c5b185910572 0x133c350876d0352) (w 0xae40e682be8563 0x133c3b681a9058e 0x1c40998638839b 0x4ec525833d005a))))) (q (q (q (q (w 0x152c52a810101f6 0x73409c8239058e 0x7941714133899e 0x6a416381390266) (w 0x130c55f805b099e 0xb1c0d482b10f56 0x21440244133899e 0xf5c371413b973a)) (q (w 0x1ba422584490dc2 0x2d5449241338266 0x7962678a28839b 0x294449641338266) (w 0x1b9429386e10b46 0xac609986ad038e 0xafe5a085270d65 0xfbc29142e393fe))) (q (q (w 0x168c19084770bde 0x4cc0e382e30c96 0x38c0c442e38562 0x9d4162844b14d6) (w 0x203c0ad87648313 0xd7e4fa81a0867b 0xb1435b8275067a 0x2cca0c4c1890d66)) (q (w 0xba440a88b3061e 0xb1409c82750536 0xb1413a818906be 0xac40e382e30052) (w 0xb144fa41898266 0xec407433d84ea 0x98c19e804901ca 0x241415c403b8896)))) (q (q (q (w 0x15bc407886702b6 0x12612d8275058a 0x19ac3348b1116f5 0x110c25d863084c7) (w 0x98c2248699020a 0xb1401d8049018e 0x197415881c70312 0xa201dc1890266)) (q (w 0x1a2201dc03b05c6 0x2fdc38940498b4a 0xa42d2804901a6 0x2fdc39140498f96) (w 0x1263e585a50092 0x71c024859f0479 0x12601d823f0266 0x1ecc0c4c6590ccd))) (q (q (w 0x71c02482c5139a 0x8fc2d282b10266 0x1a2439140498076 0x31c01481570d6a) (w 0x112c20883790dba 0xec11f85a50092 0xee09982b1038e 0x1cac3a481570e39)) (q (w 0x12601487370f96 0x1afc39b87490051 0x58c36441578e3a 0xb8e049807484c7) (w 0x55c22582f304c5 0x1cdc0148049047e 0x27d42da40498d7e 0x26b440a88210f42)))))))) (q (q (q (q (q (q (w 0xb1413a81390ce6 0x4cc0e3803b0092 0x27fc397403b8562 0x4ce04d88528093) (w 0x4da0abcb7b0e25 0x37c48441c7902a 0x34c4c342638cce 0xcf61da879e8563)) (q (w 0xa7a1afc2690fc9 0x321b8c27901ba 0x8ac0ce431d863a 0x3e401185b2833b) (w 0xa2414585c11676 0x190c3ea82ab1316 0x229a07cc2690546 0xde62fe88e102ee))) (q (q (w 0xab21dbc8870b31 0xa8c32182a90416 0xefe28c859a8417 0xa8c32182f70c51) (w 0x21e44b642898512 0x2f42da43c389de 0xf6643a8686879f 0x190c0dc892f1705)) (q (w 0x2a8a1f0c2690546 0xd1c3594409835e 0x26419181448823 0x220c40a83328827) (w 0x36408e84130667 0x4844a4833281b3 0x20c44143338ad2 0x1022097c413025e)))) (q (q (q (w 0x4440a830105f6 0x4e00984688023 0x105c06880cb02e1 0x190c1c5836306d2) (w 0x5c61fb806d0546 0xc3c19285a3076d 0x2bf406bc03b01ae 0xec3a684ef129a)) (q (w 0x35e1a580d6876f 0x1d3406b819110e1 0x96c38a803b076e 0x31c184818881af) (w 0x35c11f874d0856 0x45c39140d78e3a 0x4e00b8012822f 0x120402e8b950ec1))) (q (q (w 0x4c403e83f2802f 0xf6202ec0070932 0x27f2184c4cb0902 0xc240c082910c5e) (w 0x2fb400b83a1081a 0x12041648b79001e 0x5e01d82a30996 0x1f4427e82930b15)) (q (w 0x14742b28b7e8523 0x1a1c149821f0b0e 0x5c451829106b6 0xec1518b79000e) (w 0xb242658bed0902 0xa4518855306f6 0x28c422484cb153e 0x87e26787b4802f))))) (q (q (q (q (w 0xfdc58882e10fe5 0xa8c321836906c6 0xfdc07a84330076 0x56c57b42918076) (w 0x124c49e8267018e 0xd1c1fb85411622 0xa4427084e309ba 0x2272148c56f0052)) (q (w 0x2bac48688af05d2 0xb2439582e1868e 0xa414883370d6a 0xcdc10f86b48523) (w 0xa4411f85a500c6 0xb2454f421f8052 0xc260148291899e 0x192a1a5c0f50415))) (q (q (w 0xefc49a847707e2 0x1fb41a5830f0bde 0x1cdc03185b70e66 0x5c41a485a311ba) (w 0x1adc01d80f50e66 0x1c8c03185b70612 0x5c63b18017043e 0x1c4c01481b701ad)) (q (w 0xa4435940d78076 0x5c3b1817101ae 0x5e518844b0052 0x26fa06bc22b03fd) (w 0x121c0b8c5a50d22 0x87e22480170502 0x8ae39b87490d7d 0xa8c2aa8bb10ab1)))) (q (q (q (w 0x87c00b82810076 0x33c563421f8b4a 0x9a414482aa8523 0x87c3f1872e8513) (w 0x1d8c38980170076 0x1240f286b48613 0xc24225872b002e 0x1c8a0f2c763043e)) (q (w 0xc2422581e50bb2 0x112c14b41e58ec6 0x5c140803b0546 0x1774483874c852f) (w 0xaac0c682a30c86 0x2b2a184c26901ea 0xc4456a434b86c6 0xede2ef8bb886f7))) (q (q (w 0x9a4586837b0611 0xa5c0dd871886f7 0xec0db837b0e66 0x1c520ddc01703ca) (w 0x133c2d18a610562 0x5c01d80f50d6e 0x1aca1bdc1e50376 0xde43334297852e)) (q (w 0x5c14085a314c2 0x132c2408139043e 0x1dac0f1851b052e 0xec0dd837b05e6) (w 0x143441941bb802e 0x6ec27789c90b46 0xa5e2258a2883c7 0x9cc1bcc3f108ed)))))) (q (q (q (w 0x1f3c2d185950a32 0x15242a186670c8e 0x6ec0f18b13052e 0x5a0f1c01703ca) (w 0x78c26781bb057e 0x9ce232894083c7 0xbbc0648953149d 0x213c5868291158e)) (q (w 0x6ec0f1816311e6 0xec13482a30c86 0x32414441bb802e 0x9a4563829102c6) (w 0x6ec11f41e381ea 0x133c35f41bb843e 0x22e42bd421f8376 0x2c34184428985ee))) (q (w 0x241c2ee429184d2 0xa8c3218b0d0fbe 0xef45d9429784d2 0x10a421184790e22) (w 0x31c2d1844b1132 0x1cdc1158ac70e3a 0x9a426784cb043e 0x87e0dd803b002e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,127008962437301),(2,1805979735667294212),(6,119860593524869),(8,69823804902882793772785799),(9,14631420108),(11,16711999540),(12,85771705958532),(14,26391030702085),(20,1474612),(21,936845489248256133),(26,14228693133),(29,16711999542),(34,47832446869511),(36,76170222351147474696445993),(39,1044962122310688903),(46,7711666876494554235013),(47,7305658333200229924999),(49,16979255381),(51,26391030841351),(57,75566387090065758589608086),(59,11275468937),(60,11879645328),(61,68727060734029),(64,8707822583874506072197),(67,138003139313847),(70,74961001721437225405808760),(71,1842034377115516977),(72,130302598029444),(78,8338874177855457427618),(85,7890166854986534314240735395283010),(89,17614360195764021198591594200123359236),(90,1031427681043259561),(91,137454390010006),(94,8412422443576889213028),(95,571997517196726891597939228804),(96,100067639189659),(97,71335183677961896652873934),(98,1040455772629557383),(107,262474118076943804446558969862),(108,815240603533205649),(115,15436669071),(123,47832917008403),(124,32040260853936719080628262),(127,118209782145156),(138,68727664648261),(139,1026938377012428841),(141,9334836216703174738065),(145,47832447131655),(146,1026907036435193956),(147,1139547059529613432),(151,56826191972911715701653649),(153,7674777876554673528977),(156,163),(157,7859159738451609305201),(164,17614035657403322253988199937570127876),(165,9150440845105727586454),(166,224307217989731),(167,16913375373),(168,574473397570477072627467960454),(169,14352044305545041469484),(171,9187505487084369928276),(172,9445872431976057176117),(178,563012081197359145),(179,563012082606710829),(181,10773132750418941878276),(182,968391028410294405),(183,10773348923201055662084),(184,139104932773974),(186,94568872886414),(193,7932775547170254880788),(195,810742502202318980),(196,139102583947420),(199,508963389318750249),(202,139102516093015),(205,262460819745340580137078677510),(206,144296673280162957671068393711234342780967),(207,6789226060324322844692),(208,99516339626118),(217,16980426958),(218,1035923583082487942),(220,279256165937225769),(221,16711999601),(226,18112881625602677411431079099358388268),(227,6678505070088999305356),(228,8560329705974331129990),(229,47833453936695),(230,262473816915476627055050080276),(231,8486529149602854527017),(237,3691151367),(239,17181753563),(241,37782843027612182946160681),(242,16711999574),(243,950360688592978068),(244,55528894341140),(246,1135026966891733116),(247,4612176961917619044372),(248,1130504672009945140),(250,7932924204995788906641),(251,12550807720),(252,17181917367),(253,262468980437398880948345544710),(254,6198664521646495924264),(255,262474118076930293647676858374),(256,46732801286166),(257,563017031214809165),(258,102266259734690),(260,2028404387190916764624879892971526),(261,32038821863774984626946052),(263,32039928803546090068017158),(265,17181818943),(269,8449626707038511014036),(271,16712016103),(272,138552828133500),(274,37783101304547213754867734),(278,56628540219439),(279,68727664943181),(282,68726255362056),(283,16979468329),(284,105016045478050),(285,7674620246167789863048),(286,1139528367697362984),(287,16913473660),(289,309519165997544756919495245870),(290,16711606451),(292,117108525670534),(296,14610330271413866733609),(299,90719708962869),(304,56629546967087),(305,954862636805177428),(306,9335173998771600531618),(312,139096342003799),(313,12839496884085181808716),(317,50583239565348),(319,14430150839),(321,8389484597),(324,563017027187785773),(328,37782842964545845244370985),(331,309517048569435384261571362857),(343,117661972529273),(344,47834460495894),(345,88859811125191751070040070),(357,5704736821),(358,8043744303019680432249),(361,3763527634444456624148),(362,1319610221861552137),(364,1035945576267456614),(365,9297969755651077996684),(366,2072738),(368,6789217039384729919573),(369,756684461588947076),(370,124258908332187),(371,104461859872838),(380,56630687752199),(382,104466155282574),(383,1139514621251829917),(385,9261305965379312730274),(387,1842008532686258180),(390,1139537163924217958),(394,3910993502292410744876),(395,118210789040275),(396,126458401448087),(398,8043753310768690528389),(406,1031448572636569773),(407,32039855016569794759639046),(408,34156065568772145859969028),(409,69823546571889723156103313),(410,1121500773102297223),(411,963825851366547497),(412,896305396087570564),(413,950348591616016516),(414,20771337592412197324946041076980236332),(416,16711852216),(418,6912925751),(421,262471399174612451026816000066),(422,16980435151),(423,37480611536681379444654146),(424,11953940565911115702276),(429,116561924366468),(430,72241804080033096134967464),(431,68723168157716),(438,508963389520404559),(439,14315123785353289572356),(440,959370086870974611),(444,17181548689),(446,1035948325315731662),(447,1139547610292068500),(449,1044962122512392367),(450,1031444175261311109),(456,23488880717),(457,981897982156013608),(459,16980426854),(461,15053020595190753755202),(463,923326993851793540),(465,68727060545581),(466,67625804152854),(468,3394583752918373408805),(469,8449626711987857039533),(470,1139547610292068540),(472,11953940565910712549380),(474,68725181653069),(475,2150183033198864486649485104529412),(476,62129655373872),(481,65289853238766847614820412),(482,1139536062198292628),(487,8412422442476639387748),(491,92915846799445),(494,932341889620869256),(496,2150150837689829395888759013261316),(497,118211393077398),(502,307043285808307046575753535554),(511,4320519702126633306262720460529668),(517,792729751416569992),(520,954855486757838888),(521,11745312913),(526,8707894651364148945029),(530,69218862224589580804358277),(534,140752924950678),(535,55531511914532),(539,8412674667698426544285),(541,3800470679780835377161),(542,1153040266292764879),(544,1040450275608510599),(553,1135037410306138260),(554,52232909922324),(557,959367338091946117),(563,17247993968),(577,15436906723),(584,55531914567716),(588,927853683961716870),(590,1139527816062607517),(597,138554371514557),(617,463909248687333417),(621,56629077106735),(626,50583239294981),(627,14647106646730057334788),(628,8781690634858912858247),(629,563012082741321813),(632,138551150108828),(635,68726255534157),(636,563009333827960917),(637,13429734148748914294828),(639,68725852823612),(641,77380587431177754084917405),(642,138554371768524),(643,138554371768492),(645,138554371571884),(651,1648378493358686254),(656,131407076245678),(659,2040021),(663,4169450593401734242312),(679,46731995824133),(691,9445872502350774812829),(698,563017579627978772),(700,1769950940997263366),(704,120407060562062),(713,2072784),(715,16980582562),(723,1751936540138848260),(724,47834259308599),(725,1130529964804464845),(726,1787965337157812228),(728,1751958533056086060),(729,1823994134176776196),(730,9798992004),(731,138546787311701),(732,10810269442293295915054),(734,56631425687559),(735,7859020123564625952901),(738,1135025317892554806),(740,3252517),(741,126458535592093),(742,3350821),(743,3186983),(744,7181353014),(745,3252519),(746,139103723774005),(747,62125158744100),(749,120409275211926),(750,1783483730447679532),(751,14352044320389790793794),(752,1819512527466643500),(754,14499618272979467206722),(755,563012079989465129),(756,104463672156295),(757,15973769406),(761,81919455191081),(763,14942340130748496445506),(764,68726255427661),(765,14610298737421724516418),(768,3318109),(769,117110270566547),(770,2150190453584401461496005454520324),(774,3318111),(775,3911124121526621863942),(777,7822306793146197016708),(778,1040435979809603719),(780,1040450275608510671),(781,46733941866501),(782,756685010740740136),(784,277331515939669825596911108140),(786,2271899778577775274351287710793772),(789,13540387581146570522690),(790,1134987379439861884),(792,828762948898177174),(793,963850593599782998),(794,68723168157732),(795,3910993502292410728487),(797,92370050932873),(801,1491011),(802,1040432681274671254),(808,47831507435527),(824,55531042127925),(828,727939572700690847966047551493),(832,1153060607123431581),(833,1040435979809628329),(834,16779165871),(837,2535581007851702181243768159764486),(843,55528894136325),(845,2072814),(847,14430150852),(862,68726725271643),(874,62128782958640),(879,138548934582325),(885,8412530535465772695652),(890,2150098844208105591415719610859524),(892,113812205387921),(894,68915560935102388437680265),(895,1117012568181407864),(896,37782916837110875511423042),(898,17181941933),(900,1040432131183337622),(909,1022421581367271590),(916,2072766),(922,1035928531555909782),(927,5839020053),(934,47832447131668),(936,68725651497020),(941,828761848849604741),(944,76170886956420412948971652),(945,2040023),(948,46733271195701),(949,46733271162933),(952,16712007895),(953,17181819091),(955,51682885394454),(956,9999400968),(957,34088551882774),(958,1463717712080592900),(959,98963563388949),(960,1126004368031449136),(963,8560320664683437228073),(964,139104932921560),(965,101167352037526),(967,101167352135830),(969,68725584339004),(971,2072764),(973,262470492295757778017409187846),(974,30240126828564),(975,262470492037476332793191841836),(976,846777897163399315),(978,125358352932996),(979,1153060609606459549),(980,105015844151461),(983,105015642783906),(984,117111143162004),(990,139102919475354),(991,382843355748802580),(992,32039670540121858879045636),(993,1842018981268070406),(994,9298203974172413624516),(995,1139514621721690274),(997,139103724535895),(998,828762948898160788),(999,137453652033693),(1001,495452588020785190),(1002,34088551882790),(1007,32989040254996),(1009,68725181440053),(1011,1026920778988101686),(1012,138000387637410),(1014,68727664943149),(1015,1040450275608117380),(1016,5369282601),(1018,68725651447861),(1019,12550643862),(1020,2072804),(1021,4698177577),(1023,1026920776303419446),(1025,81919790981188),(1026,846777897297813668),(1027,10773389486384832880644),(1028,46732935602212),(1029,712771),(1032,68726724927508),(1034,851279847053607069),(1035,68725651431484),(1039,382843355278901268),(1041,92370050818182),(1043,46732801359908),(1045,1121499673590669476),(1051,16779165879),(1052,6912925715),(1053,15973703870),(1055,8389492795),(1056,117661570228358),(1057,30240126844950),(1059,391851654179504150),(1060,8560320698775009263749),(1061,139104932765880),(1062,68727664902197),(1063,55528894308390),(1064,117110606110867),(1065,7674638263315883761806),(1066,563000534983155732),(1067,1126024165952250003),(1068,47834259292167),(1069,1949883),(1070,120409140994196),(1071,10000425102),(1073,14430150806),(1074,113260906021007),(1076,56630687998007),(1078,1153058409375260853),(1079,936857034120347781),(1080,3221561382),(1081,7583637542),(1086,14430150863),(1088,1031448570488528965),(1089,815247201609728157),(1090,495452589698629654),(1093,936845491261546632),(1094,1044962122512515238),(1096,846771848238760081),(1104,1135026966690889852),(1107,8560320698774942154901),(1108,9335128966624020021405),(1109,563017031214735420),(1114,56631157776406),(1115,56630687973398),(1117,6752292051881731268758),(1118,1022420481855627428),(1119,1022418282630906004),(1120,120409275211918),(1122,6752283039184582787217),(1125,1076461478293684399),(1127,139105000169660),(1128,56631627538470),(1129,77380587359119061139497122),(1131,116558702747783),(1132,1153060607525593172),(1133,837764099563724943),(1135,1130533264211607716),(1137,1135032458745126981),(1138,851279296895164548),(1140,16980435106),(1143,7584178217),(1144,1126013170231779475),(1146,98410451886102),(1147,792713258406576209),(1148,846777897163571333),(1149,8412562066711552172180),(1150,563009333827960868),(1151,2150190453584585897409895756611588),(1152,17181941950),(1154,91812442480676),(1158,563012082606972948),(1159,7584178224),(1160,60480052568151),(1161,137453652074653),(1162,139102919516317),(1163,118209647976595),(1164,34088551858197),(1167,4161200147),(1168,1842020080779714564),(1171,47832446959624),(1172,972894631594729629),(1174,55531042111529),(1176,70126147164355526617055312),(1179,88255274563518880117227524),(1181,563012082607079492),(1182,16912310332),(1185,68725651243067),(1186,139100436209718),(1187,1117010915222388856),(1188,16779108527),(1189,9150431836806961201300),(1191,17181941943),(1192,548905),(1194,9150661540731338219640),(1197,54432000286740),(1198,8389361723),(1202,3911137635074283503682),(1203,454917444675936324),(1204,118211795779732),(1205,936845489248239751),(1206,563009333827764284),(1207,108312969494662),(1208,4612140933121606918180),(1209,7859209291242790887558),(1210,9297974255951700525110),(1211,968378385771675814),(1212,120410953269398),(1213,7181475908),(1214,8781690628811129479310),(1215,1135006070466060309),(1221,47832447107091),(1224,118209849516210),(1225,118209849516213),(1227,118211594469559),(1228,1130504673687797908),(1229,117110136283270),(1230,564557484106178380711255556244),(1231,218257487446025),(1234,140754267455694),(1235,463924641380319239),(1237,923341288241266833),(1239,64382089111547529435299997),(1240,792713258406576263),(1241,968375087236694163),(1243,7181492294),(1244,2072792),(1245,56628540227631),(1247,17181941922),(1248,56631426146372),(1249,16980574328),(1250,2068969203979667413389927084244996),(1254,139104932782264),(1255,32039854985043497655091209),(1258,563012082606833717),(1259,55531042029576),(1261,62129319985231),(1262,6198786132583686111272),(1264,824251100920053800),(1265,6678478045741919027240),(1266,69520245219352135872135336),(1270,860284847150874779),(1271,56631627522084),(1272,118211795656861),(1273,8449437547608159789189),(1275,837764099563708551),(1276,14430150854),(1277,5704802357),(1278,1126026915805282482),(1279,563012082606710825),(1280,56630687965263),(1281,1130507972356915350),(1282,14698561690),(1283,17181425775),(1284,16980025501),(1285,140751515803838),(1286,1116993323036344440),(1287,29140078370836),(1288,51682885427219),(1292,68726724984891),(1294,382851053739630612),(1298,1769553),(1301,118761685926023),(1302,127008023134343),(1305,119688268305299409180672066),(1306,68723436593188),(1308,56630687858729),(1309,138554371571901),(1310,563012079385419817),(1311,62129789599785),(1312,68726725247029),(1313,68723033915428),(1314,8486475169637500305542),(1318,100617260679318),(1319,2150098843603716459575852614696964),(1321,2072812),(1326,20771378196847903958446244107160961090),(1327,923324245609709713),(1328,140754200363221),(1330,46733808074805),(1332,563017031214538822),(1334,88255274419400942389723140),(1336,8560320682276428357652),(1337,14698586269),(1338,51682885484599),(1339,558512880086581315),(1343,64381498707634834069553192),(1344,563000534513369133),(1345,16040902799),(1346,391858251249393671),(1347,103915728519336),(1349,56630687997974),(1350,136351858475049),(1351,16778911919),(1352,138003139313814),(1353,60480052191239),(1354,4612194981816908029993),(1355,138003005079700),(1356,463901001746030614),(1357,16711868600),(1359,16712007864),(1361,69823804902881143901438114),(1362,238718270792957957),(1364,1319612968828518444),(1366,119860794368133),(1367,2072759),(1368,279808000370424893023302664236),(1369,124808865546388),(1372,252559716987521837668862312452),(1373,2150098842696874529921138170052612),(1374,56631425810439),(1377,20771479616315401206964439781539463174),(1379,454892702778335252),(1380,130303739011220),(1381,32039965719555534293139522),(1382,846777347407683748),(1383,1126030761008660642),(1385,959382182505652357),(1386,47832917008437),(1388,117661570228361),(1390,454892702644117512),(1392,463904850171043881),(1394,46732801130504),(1396,463901001410486280),(1397,563012082606972988),(1399,116561924366485),(1400,68726724976693),(1401,62129655382057),(1402,936828446482432135),(1404,104465954168995),(1405,10773132750418941878293),(1407,68726725238869),(1408,3221561380),(1410,495452588557656105),(1411,876585),(1414,562979093835259945),(1418,16980435119),(1420,119989614136318801356144646),(1423,55531042127892),(1424,6375989316),(1425,262463237744594295481530769412),(1427,59380540940373),(1428,55531041947701),(1430,68725584339012),(1433,62126568210473),(1434,855785096552431751),(1437,1819512527802261548),(1438,216195324652478471),(1439,7181475925),(1440,563012082606972981),(1443,33551602663459632861003820),(1444,4612172457768235868181),(1445,1117012568382251128),(1448,12819202210),(1454,3136216737647807332357),(1455,137454390067350),(1456,34156065541748348334653488),(1459,1135007721545826428),(1461,1135037410843009172),(1462,2535563671855448907461402672087084),(1463,3726688205987186515988),(1464,136353469276280),(1466,136352260620342),(1470,262473513614020486333089488900),(1477,140751381266472),(1479,463918594066391081),(1480,9445872503450890420381),(1481,56628540211241),(1483,14497210513),(1484,56631157776469),(1486,959370085260206213),(1487,1044962122311327951),(1489,5792975780109901430917),(1492,32989308690452),(1495,8043735294171023548500),(1498,508962286787174408),(1499,1031444175731146949),(1502,139102919499933),(1504,9445872503453977428125),(1508,10773348927599370608649),(1511,56630687752233),(1513,140744401281079),(1514,1842008535035191302),(1515,1139528367697477686),(1516,1044961022799651021),(1520,68723637919792),(1524,126457864577158),(1525,14497194129),(1527,51133398310982),(1532,563012083211083817),(1534,118209782366374)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c53082b10e39 0xec0f280f5043e 0xa200bc0170376 0xecc558403b8592) (w 0x29c20ddc52d0a66 0x175a0f2c7bf067e 0xc440a9421f8326 0x3ac122873482a7)) (q (w 0xd9c1fb8433002e 0x4da115c0170d72 0x21bc0588099150e 0x91603e80390062) (w 0x12942a185490f9d 0x16dc5a08a3b0d6e 0xdc01486b3047a 0x4d406f80e10072))) (q (q (w 0x2ab435f849900ba 0x1f400383ef07e2 0xf1c1c940378d6a 0x8ec058809b0432) (w 0x5c0ef40398152 0xafe47c8028847b 0xb2603580cf0225 0x65e0cb819903f5)) (q (w 0x209a07ec0fd0c39 0x34c29e853b16de 0x29c0288be883f7 0xc26073808310a6) (w 0xdee35980010d69 0x7f21dfc0e114fd 0x8bc23241fd8002 0x8be29b83fd102e)))) (q (q (q (w 0xd8c1ecc4ff08d9 0xc9411784330862 0x89459d86010c1a 0x1abc00b86c10002) (w 0x1ad407a86bf0d76 0x10261a286b8845f 0x5aa117c6b5045e 0xa2206c49513aa)) (q (w 0x38c014442193e2 0x110e32e82f30873 0xa2228c3a706f9 0x8e4053427984f2) (w 0x24c24c40a7828a 0x1be40a1814717d6 0x38e07181c688af 0x4fe0958239027d))) (q (q (w 0x24c57a804d028d 0xe4c2c883e4838f 0x1604028841f078e 0x11dc2398af5009a) (w 0x19ec0e389ed0432 0xa6222cc093015a 0x1114190854d059e 0x116407485a3089a)) (q (w 0x71c3d4847308ee 0x144003800f023e 0x24c57a804d015a 0x4fc09a40e9826a) (w 0xb430e80b90176 0x2e633d80ad0152 0x4b405882170475 0x2e4026813e8177))))) (q (q (q (q (w 0xb8c096867b015a 0x217c4ee40b98176 0xfc41c980a50b02 0x2d0435b40a587de) (w 0x1b0c51d86b311be 0xa447280db11e2 0x2644f1861d05fe 0x1afc05280a70126)) (q (w 0x4b405c83f107de 0x65438c40a58cf6 0xfc45d740b98e9e 0x4b650480288177) (w 0xfd43e588b70e2d 0x16043de871301d6 0x164c05d8121122a 0x4fe09682810126))) (q (q (w 0xbfc0168099014d 0x16d4467807d00ba 0x159446c88f10e3e 0x11bc1f780bb0932) (w 0x164c09f868d07e2 0xfac1c740a79372 0xc040144115822a 0x5fe0bf8028827f)) (q (w 0xa20b9c1730051 0xa7401441c78532 0xa763ad80288533 0xa214dc29b0051) (w 0xa7c01442c5858a 0xa861508028853f 0xa206fc0df0051 0xa5401440dd81ba)))) (q (q (q (w 0x3960728028852b 0xa20bcc1790051 0x9d401442c38586 0x9de13b802884eb) (w 0xa2171c2fb0051 0x604014417b82f6 0x6160c280288303 0x61a168c28105a1)) (q (w 0xa0418541878502 0xa4e149802885f7 0xa217fc3050051 0x201401443018f4e) (w 0xc2e4158028860b 0x30222cc8150051 0x21b401440c18502 0x11a63e3802888bb))) (q (q (w 0xa223cc8d30051 0x22fc014447f917a 0x12264948028890f 0xa2247c9170051) (w 0x252c01444938dfa 0x12ce4d780288933 0xa225ac99b0051 0x26740144335866a)) (q (w 0x12ee4c98028896f 0xa225ec9e30051 0x1f3401444bf93e6 0x132e3408028898f) (w 0xa2267c9730051 0x2b4c014445b88b6 0x138e566802889c3 0xa2284c9750051)))))) (q (q (q (q (q (w 0x1bac014451d928a 0x154e44180288a47 0xa22aac2810efd 0x2d401445598f42) (w 0xf161e28028816b 0xa224ec49d0051 0x10dc014455b8d06 0x9961328028886f)) (q (w 0x25fa16dc28105b5 0x107401445658502 0x5460a88028883b 0xa21d5c3ab0051) (w 0xc01441a18342 0xa0614084528007 0xa2229c6310051 0x79c014456b9332))) (q (q (w 0xdc61b8802883cf 0xa2131c2630051 0xccc01440d981b2 0x4be09780288667) (w 0xa2008c0110051 0x38c01442e185c2 0x8400f881e8053 0x1c7c00b87168043)) (q (w 0x3545ae828e81c7 0x15ce0ae828e8adb 0x160608080fb0c65 0x2a922c1c4bf055d) (w 0xfb41c74589819e 0x163e00f8419082e 0x164e22c88910aa5 0xe7a2cfc8cb0a41)))) (q (q (q (w 0x50c37f8093023a 0x28342e586f9028e 0xa7a1cfc1390642 0x128a13bc27705c6) (w 0x23ec24c42e3890e 0x121e33a82f305d2 0x4be097841308b1 0x19e52780670b65)) (q (w 0x13bc27a8aa9100d 0x1c842e2872e8b4b 0x16de03185b68b5f 0x11841fd83e9139d) (w 0x106420b838b0712 0x1794308846a8713 0xc3c5038b0487f7 0xabc33a446b89a6))) (q (q (w 0xd1c4b8842e8b77 0x17161dd84fa8b83 0x175e179857d109a 0xba4179858b0e5d) (w 0x54e0a9836e8bb3 0x15fc2b084ef16f9 0x17121b7c57d1502 0x7ac51a8af102c6)) (q (w 0x17163e0867083d7 0x58429e818f0de9 0x63e147828b02ba 0x125e24b8a3b0931) (w 0x1ae2132c2c504c9 0xfd416d88b70006 0x2acc213807d0436 0x27841ac80e10c7a))))) (q (q (q (q (w 0x178e13f86b501d6 0xd6407084810435 0x15445d85b5036a 0x178c0a581470482) (w 0x180c55783210cf6 0xcfc3d845e38cba 0xa416889d50576 0x22ec2da808901c2)) (q (w 0x52c0a3824100aa 0xe9202ac6030642 0x22ac2bf83430696 0x1af45ce82e912da) (w 0x1afc27783310cba 0x103c35786bb0c7a 0x9fc35a8aaf0d86 0x278400d80eb0d6e))) (q (q (w 0x22402a86be8113 0x1b0c32e867b0d6e 0x126202ac5e3155e 0x1972044c45902fe) (w 0x111c2008a2b077e 0x52e22384010846 0x72c137804b01ad 0xaa415682250656)) (q (w 0x1ab407a8345045e 0x1ad435786bb00aa 0x1ad40fe85510d7e 0xfc0ff40d78296) (w 0x3d41a2822f055a 0x154c356861d0452 0x6140c0805510a2 0xbcc17a8499086e)))) (q (q (q (w 0x35c17482ed0886 0x154433d86bb0cba 0x1560a586b503fa 0xa7a06bc17f053d) (w 0x149c360414b8302 0x12c0cd405580aa 0x7f633d82dc8397 0x10f44d285ab0725)) (q (w 0x89622481df08e2 0x150c26b8bd908ed 0x12a41ce8225134a 0x77c5c58392845f) (w 0x18f2117c4a9045e 0x2db43a8433197d6 0x4142f4434b8f3e 0xd5c18786ad0c3a))) (q (q (w 0x17dc1e3832b1676 0x11842768529091e 0x1aec4ae8a190ed2 0xebc02a86b30d5e) (w 0x21c3564357810a 0x984189859d06c2 0x94c290832b061e 0x21e35f84a90452)) (q (w 0x1abc35d83570695 0x98602a86b3075e 0x9645a8855d0f01 0x81e10387ed09ea) (w 0x81c1ce808704c1 0x682130c67b0d7e 0xba4179813701d2 0x2141f4826106af))))))) (q (q (q (q (q (q (w 0x1afc361865d0c7a 0x13b450c426183fa 0xcfc1b283c70696 0xefe1d7838f071a) (w 0x1bd404c84bd0b25 0x19408880a915ea 0x21c1df806100d6 0x2141308357040e)) (q (w 0xe74198846f0c7a 0x1974357867b0d76 0x1afc02a86b30d86 0x17aa035c1fd045e) (w 0x86419584a1061e 0x8ec541824d042a 0x125a043c0a90162 0xb425184a70502))) (q (q (w 0xb603a88230062 0x1443b085490889 0xb60168007009a 0x14340fb87a90b39) (w 0xd8407384af015e 0x40c07e40758952 0x152423d8075088a 0x53c3e284a70a86)) (q (w 0xb4043803500fa 0x15432e863d09ae 0x12a40fe822f0b46 0xfbc2288392810f) (w 0x18f404380fd88de 0x1872043c22f0952 0x3fc08182cf0ab2 0x152423d8075088a)))) (q (q (q (w 0x53c3e284a70a86 0x3f402a803500fa 0x1d62d184a909ae 0x85410c8aef094d) (w 0x1d4058823b026e 0x197407e84d7005a 0x12a411785a300aa 0x1b0c04382f305d2)) (q (w 0x1ac016c63d03fa 0xbcc06981e480d7 0x1ac5cc86b480eb 0x244a035c0550d66) (w 0x1b041bd80878ad2 0x18f207ec055002e 0x2e2c1c9847707e2 0x20fc59140fd81fa))) (q (q (w 0x154c27681130452 0xe41d583c700c2 0x120433d833f0692 0x1b0c35d80550d66) (w 0x2141d086af03fa 0x107430e403987e2 0x15ec22284ed0206 0xe2429b83f506c2)) (q (w 0x1ec2408039082e 0xdec247867b040e 0x18f404283f106ae 0x1aec02a86b30d7e) (w 0x1b0c00b86c10d5e 0x18ec0a3403983fa 0xc8c04c823b0ad6 0x31c2c981f31292))))) (q (q (q (q (w 0x19ec04283f10072 0x1974356863d059e 0xfbc4be4039802e 0x164c1c980a10a3e) (w 0x3a2030c67b0666 0x504008846f0252 0x40c1bb80930fde 0xe403081a101be)) (q (w 0x3f41bd84810cf6 0x1b0432e80550c7a 0x1acc35687e3002e 0xe60fe86c300aa) (w 0x18614582671321 0xc17982d101a6 0xdec0fe86c30072 0x5c36080550d66))) (q (q (w 0x1ae03586b90073 0x9ea074c3e90a55 0x24c207ec0d303de 0x15441e686bf09ae) (w 0xf441ea84af08f6 0x1ae40358b21067e 0x168c11240ff8072 0x26ac01641298072)) (q (w 0xba4063865d0c7a 0x1ec1fd845509fe 0x1aec21580ff0d7e 0x7f4361806b0d5e) (w 0xe435c81290d82 0xdec016c0550d66 0x5c204403980aa 0xb435a80390d82)))) (q (q (q (w 0xe42d186c080d7 0x4d405281308073 0xe4c46281210106 0xfc41f789e106b6) (w 0x18f401c8477006e 0x1ab402a802d0cf6 0x1dea016c65d00d6 0xa7a01bc7d5008e)) (q (w 0x8c58f40399006 0x125429d81fb02d6 0xd844eb406b891a 0x1ac23d82d50982) (w 0x22a42c5406b891a 0x1b0c2d0869b0e52 0x1adc33d84ed09de 0x7ec24640a5805a))) (q (q (w 0x1543598411014a 0x2aa07fc02d0d6e 0x103403585c70a1a 0xf14361807b0fda) (w 0x154426c86af0d76 0x31c29a8b270d72 0x123429d8b1f0046 0x1acc20880a5092a)) (q (w 0x3fc01686b700aa 0x1e2427586c280d7 0x1adc02a86b30892 0xb400b84d50d72) (w 0x10ba016c06b0d82 0xf2c4eb406b8752 0xb435f40a5871e 0x2ae2bb8418805b)))))) (q (q (q (q (q (w 0xd9c2d4822b0d59 0x1b0400b86b907ee 0x1ad402a86b30002 0x1cb2016c65d005a) (w 0x259c2e24055916a 0x7ec0b4806b12f6 0x2cfc399406b868e 0x190c03385e081ff)) (q (w 0x6540c440678546 0x20244e0806a8253 0x11f44d383471652 0xc44033406b84d2) (w 0x127433440678626 0x4d628282268263 0x2af205ac0b50059 0x9b40b0818f11fe))) (q (q (w 0xa2c147853d04d6 0x3b407885a682d3 0x2b9402182b28313 0x171c2e781891086) (w 0x43714043926e 0x9a4021418f8dc2 0x5ee0bd802c8087 0xa6a0f2c54d038d)) (q (w 0x62c42341ef8a8e 0x3d426084c306c2 0x6760ce87d483ef 0x11620fdc17309c5) (w 0x9d457c82b90346 0x13c44f241fd8586 0x4da10ac275057e 0x9d439a42258342)))) (q (q (q (w 0x8ac161878e8457 0x116406b422b84ea 0x7ec2a9422f8aa6 0x7f457c82b90346) (w 0x7ee19082750586 0x11dc1de84e10899 0x8ba0fec00d08ea 0x166c2a281fd0a3e)) (q (w 0x7f606f800b0b32 0x2841258ba300f1 0xbc0c28553096e 0x37c005829f02fe) (w 0x2e5c18c83e482ff 0x2841258079155a 0x2c2c6817f08b2 0x2a3c044855280f3))) (q (q (w 0x7f406f800b00f2 0x54428340798b96 0x11341aa8ab3078e 0x22c06f800b08e6) (w 0xef403b803c8017 0x37c26b800b07e2 0x4323400b8116 0x2a01ec6490caa)) (q (w 0x22c09b813f0526 0xb1415a8079001a 0x37c0fd8aaf04ea 0x40407d85b50b96) (w 0x2e190822b020a 0x25bc5d184e10079 0x15142b581450926 0x166c41b82410b46))))) (q (q (q (q (w 0xae41ae89e5097e 0x7ec2da80df0016 0xc84082810101f6 0x852005c22b04ea) (w 0x199c2dd82c507ae 0x44a006c6690cde 0xb403688b707fe 0x6c00680e508b6)) (q (w 0x40407d86690032 0x19b41908aaf020a 0x8ac075800b0cc6 0x2d1c11988708017) (w 0x81c41f8bf90772 0x19dc33984ef04b6 0xc254866f0cd6 0x156c0168aaf0272))) (q (q (w 0x812006c00b0642 0x2d1c42d82290112 0x2fe441f83b90a1a 0x81c016825b09de) (w 0x13640d681c88033 0x2ab412280291566 0x192c38a833300fa 0x12a40008b070032)) (q (w 0xb400b81390006 0xc8430a81a10ab6 0x25242c9401984ea 0x1ce4455855d00ef) (w 0xc00c8655090e 0x6842ad80170272 0x6613a83210c2a 0xa60148a971291)))) (q (q (q (w 0x1f455682450e3a 0x1d4c32980010666 0x68400c8139002e 0xc842ad82750c2a) (w 0x91454b80768033 0x88432b8a73155a 0x18540d080190272 0x2abc190855b04ea)) (q (w 0x91401481168033 0x1924199807d155a 0xb400681a10032 0x3ec2ad81390b6a) (w 0x9d41908615020a 0x16d200cc00b0006 0x11640d0811d01ae 0x29340aa81431176))) (q (q (w 0x9d419086150e12 0x3400580190053 0x160400082628017 0xcdc391400d8202) (w 0x1de0ad89ee8033 0x16ba03cc1290cd1 0x6545eb408991c6 0x267c1c6408b8dc6)) (q (w 0x35e2db8a768143 0x98a05cc5b70171 0x168c11e4129896a 0x5fe082858082ab) (w 0x2f20d6c0e10639 0x137c5a340098012 0x7ee26e8620817b 0x18920a8c13902a1)))))))) (q (q (q (q (q (q (q (w 0x5406c41fd89ba 0x36626e85a4802b 0x7120a4c1610291 0x3440104161841a) (w 0x71612f802c8043 0xb20b9c1730059 0x1334016420789a2 0x856163802c841b)) (q (w 0xb2114c25d0059 0x74c01641d983b2 0x1c6038802c83a7 0xb2037c06f0059) (w 0xb0c016417982f2 0x75e0eb802c8457 0xb20d1c1a30059 0x6ac01641a5834a))) (q (q (w 0x6a60d4802c8357 0xb20bbc1770059 0x744016417d82fa 0x7560ea802c83a3) (w 0xb20d3c1a70059 0x774016403b8076 0xb60f0802c83bb 0x61a0dac1b70369)) (q (w 0x6dc26b4187836e 0x8be0db84d483c3 0x128a0dbc1b705a1 0x6a4262423382f6) (w 0x2c9c0558b288477 0x299211ec0d3068e 0x34c07e848b0156 0x3f617988548157)))) (q (q (q (w 0x2633580090c95 0x12c1b382c91571 0x9060bb802c8097 0xd3c09b83af15dd) (w 0x105c17486df07f2 0x1c3c19f803514ca 0x91639085650e9e 0x144412c83290de9)) (q (w 0xd241c0852b0a66 0xfe427684170eaa 0xfc4042834f078e 0x183c32b870f075e) (w 0xd943a7856506d6 0xc5c316425d8cee 0x228212fc06f00e2 0xfc4130c3ef12f2))) (q (q (w 0x20c184825f0162 0x19dc08281f5038a 0x103c11086a90de2 0x186a12fc6570952) (w 0x2aa453640218042 0x9a403582f11376 0x1d3c165825f0ed6 0xa82010c0210aca)) (q (w 0x1c4058425f8342 0x28c03fc07f038a 0x11bc1bb8339028e 0x10fc4cb83df036e) (w 0x25242cc859d013a 0x280c2a5854d04fa 0x1aa43c582c10a12 0x28e19080170546))))) (q (q (q (q (w 0x1fec0db80030111 0x1cc1b085470576 0x10ac00b82a3132e 0x22605181a90642) (w 0x15142cc887308cd 0x6a40c583210112 0x2a3c2a940898146 0x28e06f829d0ad6)) (q (w 0x37e3a580170e79 0x19d2131c0930369 0x1952135c655010a 0x112c135427b810a) (w 0xa4e5a5865484d7 0xd4c149826b078d 0x3a2135c3a10896 0x3ac46240e98a1e))) (q (q (w 0x10e409b42b38dde 0x2b2c2bf8a4105d2 0x1c2c3a5840f01d2 0x16a415988b6856b) (w 0xad41fe83670d4a 0x14043ab86750caa 0x9ac27684fd029e 0x1d4c3968743075e)) (q (w 0x9ae1a9869f0896 0x17c41b083510715 0xfc0d58307098a 0x32421384050676) (w 0x103c0638111019e 0x1c2c3528269051a 0x15c0548654851b 0x1bbc11d884100a2)))) (q (q (q (w 0x53c0ad817d051a 0x2f6411984a309fa 0xebc1ce820d0186 0x12041d08353090a) (w 0x19140708a0c80a3 0x2141e385010502 0x6dc33a865507e2 0x1a7c39685d500a2)) (q (w 0x15e135844b06a6 0xf1c10e8033030d 0x17cc1404187894a 0x1bbc33a8b71030e) (w 0x120439685d500ae 0xd4c34f826b00a2 0x10e433a40578896 0x109c54681e6830f))) (q (q (w 0x13c57a8654843b 0x10140c2849b0b6a 0x53c0c38427043a 0xc240805109fa) (w 0x1a7c225826b00ae 0x112c13d405186a6 0x19d41a98051078e 0x112c1d082930896)) (q (w 0x15e0f3842680a3 0x9b430280471389 0x58c56386970226 0xf0a023c84f00da) (w 0x21220c3c7df018e 0x79e106848102fa 0x47408f89f70b69 0x259208fc143028e)))))) (q (q (q (q (q (w 0x5ec263421d8766 0x26ec0ce820884d7 0x6e401b832b01ee 0x1e7201bc31304d2) (w 0x2ea2012c027004a 0xf44218402785de 0x2f429540f78866 0xbd4527416582ca)) (q (w 0x834446419d85da 0xfac56542098352 0x16d43d7833484f7 0x26c2146c17902e6) (w 0x20e44cf429380de 0x6bc1bb83028567 0xad60c987d2835f 0x26fa15fc53b0b79))) (q (q (w 0xafc30742c18272 0xafe0368113082a 0x1cea161ca2b1489 0x1d1439086f100d6) (w 0x1d145e786f080d7 0xb3e2678422858f 0x98a168c7730889 0x41c22942638132)) (q (w 0x161a083c22b034e 0x8ac09c856308f2 0x23e047839a85e3 0x1e72181c22b0975) (w 0x190c06a80250b1e 0x7145a840258546 0x99c0bc829e81ab 0x40c15481a10b6a)))) (q (q (q (w 0x4a183c48f01d6 0x1bc218cc3e30bb6 0xb74378431d8606 0x41419083188663) (w 0xd94307824504ba 0xb74010856506d6 0x8619880010ba2 0x6cc34d83db08ed)) (q (w 0x4e401042458b42 0x8455786768043 0x1d12010c1390662 0x4e41988021155e) (w 0x1dac2dc89368043 0x1d543a780250596 0x97609c848505ba 0x4e412e82dd00d5))) (q (q (w 0x1ae13489bb0546 0x1ac12ec3970e89 0x26e411040218042 0x862a88021089a) (w 0x177c31389db0bad 0x14f40b785c70b9a 0xa2c14784630422 0x34c3fa88110aea)) (q (w 0xbcc3c9856d13f6 0x144c298406b847a 0x177c2d883e904a6 0xa3c108816f0b8e) (w 0x1ec06982cb1022 0x1e4c4fd874115d6 0xbcc2b6806b05e6 0x256a010c0210506))))) (q (q (q (q (w 0x1ae4ed80e90aee 0x5be2d082f10a39 0xac0484211863a 0x18e41268585015a) (w 0x91c1ed832b08d2 0x1a6c180830f1506 0x16842b181b30e52 0x40c2da40918272)) (q (w 0x26411481470056 0x1fc4b585b48057 0xac2a98083038a 0x4e424785cb03da) (w 0x6ce1878677015b 0x25e413081330025 0x2c9c39d8501060e 0x20c184822709da))) (q (q (w 0x2b45a88173027e 0x6cc195824d0cee 0x4e410880910cae 0x56c12f86768267) (w 0x2d439d847d0922 0x5bc37881070456 0x6ce0d9865682df 0x684108c54d053d)) (q (w 0x7141848293088a 0x2b41838b510106 0x2b45a881730272 0xba409c81b30cae) (w 0xba40b787970cee 0x1e2056c25d0266 0x8842d085630602 0x2b601080ad0267)))) (q (q (q (w 0x4ac04f81030281 0x4ae09c84590342 0x2bc04280970025 0xfbc009409792d6) (w 0x25e04b814187e2 0x51c2a280e70889 0x25410240e796be 0x11bc4b580af0106)) (q (w 0x25c1d381df06fa 0x2e8a04ac13900de 0x16d40b7c12f00e2 0x2520d9c48f0206) (w 0x40c3fb80e701aa 0x4e40d081070c82 0x39c191859281ab 0x35409c86410366))) (q (q (w 0x40c07340d58606 0x2812113c1a103bf 0x25404b82df080e 0xd24002423d80de) (w 0x46408785c3071e 0x9bc16b85290552 0x190c3c98561107e 0x282087c91f0546)) (q (w 0x190c11685dd06ca 0xfa432680a18546 0x93411e810f011e 0xc3c1d1832b123e) (w 0x31c0d081db044e 0x190c2b7893d0f26 0x46603d80d50546 0x2ac41a583e90a61))))))) (q (q (q (q (q (q (w 0x190c3c9856f127a 0x14ca116c07b0546 0x13d429b82e7143a 0xc3c193822d0fda) (w 0xaaa11ec3130622 0x14e4173852d095a 0xc3c11687ed09ea 0x282123c3130622)) (q (w 0x96404780a187d2 0x3ac11e80cb048e 0x24f43c9864d01ce 0x1ec15186430ade) (w 0x1e6a047c311061e 0x3c4076853701d2 0x91c3f684f50216 0x1e4c2b7893d045a))) (q (q (w 0x39a074c3130622 0xc3c04780f18366 0x23e06a81190272 0xab415481991575) (w 0x39c2da80eb0036 0x1934151864303be 0xd410d422d891e 0x4fc14f854b026e)) (q (w 0x192c0bd822d16a2 0x247c2b7893d0272 0x43c2928a92806b 0x2841a5410f907e) (w 0x190c2b7893d021e 0x247c1d1807b0546 0x214a050c32b04a6 0x2d4409e85b5155a)))) (q (q (q (w 0x9dc09080e7012a 0x5ec247812f0366 0x94c01a80a10e62 0x23c1d1832b049a) (w 0x35409c8aeb0232 0x6840d98652806b 0x23e09c80e703be 0x194c04180950449)) (q (w 0xc6c195813f049a 0xd4047830f16a2 0xc9c07440358272 0x19cc18186610142) (w 0x192a01ac0350cda 0x190432680b509d6 0x4e411380f0811f 0x3a6041822481ab))) (q (q (w 0xc6c07481c50129 0x25609c80d516a2 0xba404783030cc2 0x1cdc03b82a0811f) (w 0x41c11580b50342 0x23c3a086ed0ce6 0x2bfc0dd407785d2 0x76c035868b0c1e)) (q (w 0xab2035c2a30c86 0x190c035810b032e 0x254326406b8546 0xca4035408f8cda) (w 0x1ae17a82ed064a 0x1ac33780950c9d 0x1de03b82e9011e 0x1dc33980950ca5))))) (q (q (q (q (w 0x2b4010803505d2 0xaec2c1800c806b 0x8ac13a826b0642 0x23045cb8012801b) (w 0xc3c22b810900a6 0x2fac006818f0142 0x1544157803d002a 0x439584eb0e46)) (q (w 0x1ac05a818e801b 0x1c8c226800d05d2 0x1cac16c872709d6 0x42a880ad006a) (w 0xe1c20b400d8042 0x35409f8b508043 0x4140734035812a 0x12b4173406b8642))) (q (q (w 0xc9c561857b0a5a 0x210c3bd8199061e 0x32405387210216 0x1b8413487df0cce) (w 0x1c74379864700d6 0x914390406b8e2e 0x199a035c06b05e6 0x1ac09c8647006a)) (q (w 0x172c05d4035801a 0x191c190866708e6 0x15441a2844d0dc2 0x3401a87170e26) (w 0x9c0fd8810801b 0xa2c26d8314806b 0xa4c1e7406b804e 0x1de092817903a6)))) (q (q (q (w 0x23e23085770375 0x2bfc1dc833d0a65 0xcfc2a58038812b 0x77201cc4a70942) (w 0x1062050c2b70472 0x29e0c18b1f07da 0x4a056c5a10581 0xcc205ac31b0a06)) (q (w 0x243c01240d580ea 0x10c3f1876b0652 0x12a4242864301aa 0x2f0433940d5841a) (w 0x35403a84670eaa 0x2d0419840d5841a 0xd1c05340f18dca 0x943bd804301d6))) (q (q (w 0x34c3b587e3064a 0x3fc32184a901e2 0x5643aa402581aa 0x1cdc3f1834708ce) (w 0x4e406a80250dda 0x1d41104025801a 0x3409c820d05ba 0x88203ac0250087)) (q (w 0x1d439187f91682 0x9600080250e56 0x2ff203ac1050111 0x1d4179828b04ce) (w 0x340d480d3155e 0x2e4403c4089804a 0x1c8c5a082210b42 0x94044872b0086)))))) (q (q (q (q (q (w 0x9600681390002 0x2c2021c62b0a2d 0xaa2044c083038a 0x8c19285c70312) (w 0x125417a8afb0a7a 0x29e1a3890d091a 0x8ac0d483210571 0x40c02f40d584ea)) (q (w 0x17e1bb81ab00de 0x15ac078c9490aa5 0x1fc46d40ff853a 0x1f403887f70152) (w 0x17c0d085b502de 0x195c043801503da 0x3401282dd0cee 0x21c33040a98272))) (q (q (w 0x2e7c1e0835b070a 0x8340bd84a10946 0x3401284810006 0xb5405285de8007) (w 0x2434011816b0b8e 0x118c4b682f50b82 0x1f9c3728aff09f2 0x174432186ed0ffe)) (q (w 0xb8433940238002 0x1ebc14e80a58cd6 0x26cc08382b90b6a 0x8c13a822b0352) (w 0x4e400680250006 0x3ac03940038152 0x62c15382ab061e 0xb413385470a9a)))) (q (q (q (w 0x88c1ad8031053e 0x229c1e0850b0432 0x8340bd84a10946 0x192a011c00d0902) (w 0x3c2018c52300be 0x41e15081ef02e6 0x17ac2b580770985 0x146c0d289490c96)) (q (w 0x41c09f845916a2 0x194a03bc2e10062 0x16d2087c1a100be 0x25242b581af02f2) (w 0x43c083813f08b2 0x1de0528077091e 0x130c2a381d7053d 0x146c0d289490bd6))) (q (q (w 0x192a052c55316a2 0x41e33581f30b26 0x16d43258aad0055 0x154c5a88949035e) (w 0x21c2478031020e 0x14f448c402b8cd6 0x2bac486893b064a 0x194a015c02b068e)) (q (w 0xc605281f30b26 0x76412580990ca5 0x146c0d285eb0986 0xc409f845916a2) (w 0x1dc0158673021e 0xb7405480030046 0xe012800d0272 0x34011c13911d1))))) (q (q (q (q (w 0x9406a800c8057 0xabc4538ac88063 0x128425183c10a16 0x34240820d02f6) (w 0x2baa03bc02b004a 0x9427786f7014e 0x1dc3918031031e 0xc01582210e56)) (q (w 0x2ec03f40038002 0x7d4043827d0b6a 0x199c190897700be 0x340d481390c8e) (w 0x13bc0b040258006 0x9c2ba80f70406 0x1434295853101fa 0x20ec1f380c707ea))) (q (q (w 0x11cc02e844f140a 0x2e8c0a2809b059a 0x40407d85b500e2 0x11345f5845701d6) (w 0x191c37987190aa2 0x9438983210cce 0xc38e8aaf0e42 0x14dc54281fe804b)) (q (w 0x59c45580f915e2 0x16d2018c2f309de 0x2141e3811d070a 0x2e7c009828114be) (w 0x17c0438481041a 0x181c12985b080ef 0x157c56584650772 0x22ac1a18af11482)))) (q (q (q (w 0x1c544ea84ef02ce 0x191c04380bb00ee 0x1c64179835f018e 0x199c390871d0de6) (w 0xac01286e1001a 0xc40a940778006 0x14dc14482691486 0x210c1188ab9150a)) (q (w 0xb4c07a80cf0192 0x1c8403b871315aa 0x9437082690056 0x1bcc38c800d0952) (w 0x23da012c0030e3a 0xae296852b049a 0xc8c04c82290495 0x3a2018c51b034a))) (q (q (w 0xc4333855308b2 0x9409c864700be 0x89202fc003001a 0x11640e280830526) (w 0x191c2dd80310aa6 0x9400681390aa2 0x1caa001c00300be 0x2a442cc400d8002)) (q (w 0x11ac18780eb06c2 0x2192012cae11532 0xf8c0a38a0304c6 0xc8402fc105016e) (w 0x29609c833080ef 0x294053c0770005 0x179c069806a814b 0xc05282f3147a))))))))) (q (q (q (q (q (q (q (q (w 0x39a052c0010ba2 0x2b8454c830f01d6 0x253a052c003014a 0x12c2054c75508ce) (w 0x14f430280350a2a 0xa2c23180ab03fa 0x1fd4408856d0f26 0x27ec50780a905e6)) (q (w 0x119a01ac5550e8e 0x1bb4012876b05e6 0x9600180a5006a 0x1d142f3830f00bd) (w 0x940018741155e 0x1b9c3f1825c806b 0x1762012c025006a 0xc3c2968b3309da))) (q (q (w 0x96c34d89010a1a 0x1ac2f340358b42 0x283c557822105e6 0xb64393818f01a6) (w 0xc01280010e56 0xba43cb822080bf 0x57405986f506be 0x2ba410f8041003e)) (q (w 0x9a40c98a991376 0x1bdc393825b00be 0x401282d90e56 0xddc2da40258006) (w 0x15a400988f112f2 0x153403940418026 0x3b4527405f8f16 0x96c16588710402)))) (q (q (q (w 0x29611b800280e7 0x9405280750de1 0x1da431b887080eb 0x17a054c42b0ba2) (w 0x17e4c881050a8e 0xbcc51e80a90bcd 0x1d603a800304b6 0x20242c4815d00e5)) (q (w 0x190c13480a50e9e 0x1ce00180750546 0x293c2d98b3d1085 0x15b406683111676) (w 0xbcc1af85e7160e 0x2c34151864304b6 0xc03a826900e6 0xbcc0db806080e7))) (q (q (w 0x1bb2030c5550aa2 0xb743aa80610fc6 0x186001813900e6 0x20da039c4fd14a5) (w 0x29c446f82b90972 0x63c19f826702b6 0xa2c14784ed061e 0x2f841af87230f7e)) (q (w 0x88402482f31022 0x96c0db80d3006a 0x9400185510002 0x96030800d00c2) (w 0x144400f80d90129 0x96c15a821f15d2 0x220457f401f8746 0xbb400f4035965a))))) (q (q (q (q (w 0x4fc0a5401f9666 0x14641b982d080c3 0x29603b86f080eb 0x11642c9847f114d) (w 0x28c1c240a98272 0x28e0d085b505c6 0x864176808f0071 0x214c1d18b3308b2)) (q (w 0x24c187832316a2 0x1e1c1f380a303be 0x123c32086e502b6 0x2a342758b01010e) (w 0x29401281390dce 0x15440f08951048a 0xc03b800304b6 0xe405386608073))) (q (q (w 0x24c22c82248073 0xc640a380850132 0xa7427485b4811f 0x123c0478b510b22) (w 0x1de407f85b4811f 0x29624780eb0206 0x23c03a83790025 0x56c2408641014a)) (q (w 0x21c458086e50316 0x1544546825b05c2 0x9401c82dd0de2 0xc03680870272) (w 0x2940828028814b 0xa633080250072 0x96c438818b17f9 0x94001802904ea)))) (q (q (q (w 0xe65c987448053 0x28c0ef83230151 0x19343988087091e 0xb845808ae902b6) (w 0x784012813900da 0x91412d8039151a 0xc2a880290546 0x96c5c9866c8073)) (q (w 0xe601c80030052 0x31c51f80210385 0x71c14d850d02b6 0x15142a683f50b3a) (w 0x2414264402184b6 0x840e3859102b6 0x102010c25b0a9a 0x2522020c07506f2))) (q (q (w 0x1d622c812b0ad6 0xddc07580210889 0x11fc15081a10ef2 0x96c580815b00da) (w 0x16743bc856a8043 0x2ccc28d830f054a 0x56c01082e908b2 0x4e403688711602)) (q (w 0x96c01c8029004a 0xa7407840218006 0x28e0d085b503de 0xddc07581e50889) (w 0x29615081a10ef2 0x1164599851b0425 0x840ad80a505d2 0x4e412d806d1602)))))) (q (q (q (q (q (w 0xa8c5468039004a 0x862a880030052 0xa9400d819d1665 0x9e408985b501da) (w 0xa840e380c711ae 0xe6a00dc2a30c86 0x44c06c87c30772 0x2ccc18882a50a9e)) (q (w 0x56c01a801b05d2 0x21c45808191031a 0x19bc335825b0902 0x1b433b807b05c2) (w 0x8409c82dd0c86 0xa8c54680250072 0x6e2a880030052 0xafa010c0250015))) (q (q (w 0xf4c137810b16da 0xad426982a7055a 0x21c41278255064e 0xca404840298326) (w 0x64c43880290eaa 0xd63a387070e82 0x23a01cc0750149 0x40c22280410a92)) (q (w 0x10624785b506ee 0x1f4556802f0161 0x6fc126818b0082 0x194c01c815b1602) (w 0x21c2a88a8d00da 0x9401a81390ce6 0x6c00180210dda 0x400586e28037)))) (q (q (q (w 0x1392010c01b004a 0x2f240de402f803a 0x17ec0c685c90382 0xd657f83b9012a) (w 0xee429683b50085 0x28fa020c25b15e6 0x1b41f4838d07a6 0xa402082430087)) (q (w 0x2ccc3c983110626 0x8439381330dee 0x6c0018001004a 0x17ec58c80348053) (w 0x2bfc57983b9076a 0xbc0ce403584b6 0xfc01a857710e2 0x7c48f87250146))) (q (q (w 0xba419282f505da 0xabc01e80150052 0x841518a8d0266 0x437b872704b6) (w 0x9400181390aa2 0x3600d800d0036 0x179c187805f00ed 0x2abc3908551036e)) (q (w 0x34001871d0dc2 0x6e00686e10016 0x3400182370e39 0xd7c0648066803f) (w 0x2c3438c825b0bce 0x9a438e858904d2 0x7c39080030036 0xe438b4021801a))))) (q (q (q (q (w 0x2c04574866702b6 0x4e42a8825b151a 0x1c7400d80210546 0x6e006800300da) (w 0x1c82010c52f02c9 0x2d8200fc00d003e 0x1834508839109fe 0xdc1888b3b0292)) (q (w 0x2c3417985e70c6a 0x174239402584d2 0x9c2da80c7172e 0x2fac18a810101f6) (w 0x21c4226823108ae 0x179c1878a3d0aa2 0x7c38c86670c8e 0x1b84001871d0036))) (q (q (w 0x1bcc38c8025001a 0x1c7400d8713003e 0x1c7412d8003001a 0x10c2012c003001a) (w 0x2bcc1dc857f043a 0x1fb427a85370abe 0xf62014c25b05ea 0x2c370402f8daa)) (q (w 0x249a012c025001a 0xba00ec069003a 0x96c5278a11064a 0xa459d860d0622) (w 0x1142d9402f81ea 0x2cec017898b0382 0x96c00e80f50052 0x96c014801d0416)))) (q (q (q (w 0x1c64012801d81ea 0x6c389801f0de6 0xe001800d0e3a 0x250a006c3210de1) (w 0xbcc14b401b85de 0x6e200fc3130622 0x714429402585e6 0x165404d83db16a2)) (q (w 0xa609c89a50b32 0xbe03780710b69 0x42c06781530ef5 0xbcc1af86351156) (w 0x21f416140358fda 0xe600184470802 0x1dea01fc17d0849 0x95c25140418216))) (q (q (w 0x1161068bb712d2 0x1765658a810f3d 0x15a422f80c113f9 0x12040018401008a) (w 0x1fbc0b68660808b 0x4e400184470c82 0x29cc0d640678072 0x4e400186770fde)) (q (w 0x1e940b683f280d3 0x1142148473077a 0xc20084470c32 0x19aa022c0670072) (w 0x19cc3f7818703ce 0x31c02281390006 0x2b4034835f05e6 0xe420084470c32))))))) (q (q (q (q (q (q (w 0xc13f80670006 0x28ac16789f88073 0xe409c8401088e 0x7c01240398006) (w 0x96190805e803f 0xcfc08980c712d1 0x3ac01c87fb00da 0xc4fc836110c6)) (q (w 0x20c5a8811e8073 0x1282022c13900fa 0x744309405f841a 0x128424f817d03aa) (w 0x150c2ae857b09da 0x81c00b80290aae 0x19e3f186e68053 0x111c51582490845))) (q (q (w 0x1a63b1871f0802 0x2241848317005d 0x1be09c81f5038a 0xf7404b807d0b69) (w 0x2140094071805e 0xbc5a580710162 0x1d63f1875680e3 0x1ee03b82450dde)) (q (w 0x9437780ad00e9 0x1d8c0db806900f6 0xd3458a80b4804b 0x21c12287290b42) (w 0x1f8c37740758272 0x19545a5806f00f7 0x1be04380750eae 0x8ec13e807f017d)))) (q (q (q (w 0x2e7c0d48bfd03ea 0x1ec09c8481041a 0x1ce403786551696 0x1d43ab87531682) (w 0x1d8c0348025010e 0x102a012c7630cea 0xbdc2b940698452 0x1d609c820480df)) (q (w 0x116203dc1390fd1 0x4e43d7408f8272 0x25609c84b28123 0x2b3a051c1391545) (w 0x4e42a940a58272 0x2a609c88ba814f 0x2312055c1390acd 0x4e408d40b18272))) (q (q (w 0x2d609c82648167 0x27205bc13916a1 0x4e40ba409d8272 0x30609c85928177) (w 0x47a066c1390b2d 0x4e414640d58272 0x28609c80a081b3 0x297a073c0b701a9)) (q (w 0x1c437f80db023a 0x86c01982da81b7 0x16d41408359094a 0xacc1c640338492) (w 0x17e240805e81d3 0xb6c283841f078d 0x1ce40f180db038a 0x1d2c37f808500a2))))) (q (q (q (q (w 0x5043ab80250e5a 0x21610b885280a3 0xf941ba813b05f6 0x14428c809b10b6) (w 0x1d4c32a814108e6 0x19d43778a730e86 0x9439687430baa 0x1cc539895481b7)) (q (w 0x166c3fc86750156 0x1ce2d08705016e 0x11b4308857906bd 0x2ae17c82f309fe) (w 0x11cc02883c900aa 0x3d438586550282 0x9439686ef0eae 0x36c039867514e6))) (q (q (w 0x17a202acaaf00a3 0x15424080330202 0x19d402886030642 0x20437f40738caa) (w 0x2940588519141a 0x1c40e2850700f6 0x1cc39c89ff0062 0x180c53986550282)) (q (w 0x1d5c02887530cea 0x834261407180aa 0x1d0a039c4810352 0x2acc019407180e2) (w 0xe7c00380e106b2 0x12a433a86030caa 0x296301803280f7 0x154038807b00a1)))) (q (q (q (w 0x1f403f82da80f7 0x29cc1cf814101c2 0x1ec39c89ff0cea 0x12a402a87570caa) (w 0x146028875300e2 0x15601282b10e59 0x3ac07a8b750285 0x19545a5812100aa)) (q (w 0x1c7c33a844d08e6 0x146012872d00a2 0x2a7a02ac1b51405 0x50423b4071840e) (w 0x168c0aa863900f7 0x5c4397407f80a2 0x144066823e81b7 0x38608085b4819b))) (q (q (w 0x3d4055850f1109 0x3d421a40ab86ce 0x149c02840ed86ce 0x3e604482da81e3) (w 0x167a07dcb4911f9 0x11dc2cd85471416 0x5c2d181f90642 0x406190842c81ff)) (q (w 0x1fc02885a30051 0xbcc3248b410e46 0x940788713019a 0x1bcc05580ec8053) (w 0x1c203fc0170e2e 0x1fc3708157042a 0x3340788051004a 0x85407f40718052)))))) (q (q (q (q (q (w 0x19e00b806700ff 0x168c0aa807b0c81 0xe32076c8690157 0x1fc07640ff87d2) (w 0x334028807100ce 0x1ec32440298052 0x14401285a302aa 0x1c603d864c80cf)) (q (w 0x1fe00b85a302aa 0x168c0aa807b0c8d 0xfa42878a3e81db 0x28e448780ef065e) (w 0x1184328825b1516 0x1fc07687f501a6 0xa406680f100ce 0x3ac080402980a2))) (q (q (w 0x168c3ef86ed1516 0x1c7406680d305e6 0x14400b874101e2 0x9601280290e56) (w 0x19a2014c30d0e89 0x2592028c677032a 0x10d41f483eb07fa 0x8c4025838d0b52)) (q (w 0x2b5406481111086 0x1fc2033c2d301ea 0xeda03fc36307d2 0x33616488b707fa) (w 0x34e25781cb0961 0x5a2076c1a30571 0x1cba078c06f05e6 0x8e01280390046)))) (q (q (q (w 0x1c8c52681e702fd 0x204414584ef04ce 0xd7c37181a905e6 0x7a080c0250072) (w 0x7e01280390e4e 0x1b8c0db82f3033d 0x1b408980eb003e 0x8c01c85510202)) (q (w 0x14ca080c0250006 0x157c2b883b904f6 0xc4c1b78035064e 0x33c13480410c6a) (w 0x1f40bf403585e6 0xbc04480b105b6 0x50401a86e30c06 0x1bdc393840f0c92))) (q (q (w 0xd6063856f0072 0x106012800314e6 0x129401980c5176d 0x1c8c580848102b6) (w 0x180c024828104b6 0x29cc020801f0dc6 0xe408080c70cd2 0x9400180230ade)) (q (w 0x8e01280390e4a 0xba43ef8aaf0dc5 0x9401c872f0f2e 0x94c29280d28067) (w 0x13d429e806b17c2 0xbcc1af88110516 0xcc01380390e4e 0x1c9c01980f1004a))))) (q (q (q (q (w 0x9401180390dee 0x16845de807a8067 0x9401c872f0c92 0xc53980350083) (w 0x1c6c2504035804a 0x2c04438815b0316 0xc8414081b704b6 0x2a5400f87230dc6)) (q (w 0x12a42a8803503c2 0x19a4020856f018e 0xc01180330072 0x19e42d6401f804a) (w 0xe6413940238ba6 0x8c45f04033872a 0xcc2ee825110e2 0x44c07780230c12))) (q (q (w 0xce037874d0ca2 0xedc2fd84e70715 0x940008115006b 0x2b2c1b180fe8083) (w 0x82024c001046a 0xd42b083eb09e6 0x1fc03680010082 0x267c3044021804a)) (q (w 0x29042af84650092 0x275427788ab0686 0xd617980250002 0xdb427b8a5d01f5) (w 0x26dc000847d09de 0xec2020c02506ce 0x16fc5b340498efa 0x50401780890162)))) (q (q (q (w 0x19dc32b8a730c06 0xc0ca82d30de2 0x19da035c025003e 0x940018481014a) (w 0x58c34b89c480df 0x51c049806f0e76 0x195c07580ef001a 0x1d3432881130de2)) (q (w 0x10ac014806b00da 0x7c06b8003032a 0x2d9c058406b804a 0x5040178089007e) (w 0xd143788a730c06 0x654215873b00a2 0x66a037c0250006 0x10ec175811301e6))) (q (q (w 0x14441a281e9039a 0x1bc23e891111a2 0x65432b80d70172 0x152037c0250006) (w 0x51c5af80990126 0xb1c08980eb001a 0x195c037806d171e 0xc0ca806b0952)) (q (w 0x2d9a006c025003e 0x22405882db00fa 0x29cc3018141005e 0x19c378865700ab) (w 0x31c06b80b9032a 0x94215800300a2 0x1bc45b386f880d7 0xf841ac8bb7061e)))))))) (q (q (q (q (q (q (w 0x57453984a51666 0x96c580815b050e 0x2e439d84810502 0x195c06480cf018e) (w 0x1440ca802900d6 0xc00f842b001a 0x1ac0368bb5004a 0x1bc2035c01f001a)) (q (w 0xc0ca834500aa 0x42c0664055804a 0x1fc41f5825b15ba 0x1540368a3900fe) (w 0x14403583670cae 0x2e406b800d018e 0xc0ca80010856 0x1b92006c025003e))) (q (q (w 0x19aa02ac6e700be 0x15ec276866d00be 0xa3c29c815b1156 0x17a035c2f30516) (w 0xa3c276864b02b6 0x2042037c2f31022 0x1934037807f89de 0xfc07080b080df)) (q (w 0x180c0a0802f0112 0x13bc01fc73114e6 0xb4c00186e71022 0x56c02a4093804a) (w 0x204414784ed09de 0x71412040a585e6 0x3c05f8403013a 0x7241c1851915b2)))) (q (q (q (w 0x79c10680730412 0xb6a007c1a90902 0x50430a80890492 0x29cc1908125005e) (w 0xbcc145800904ce 0x1fc0128003032a 0x1bc04980a5001e 0x7c21582d300d6)) (q (w 0x1ae00680250006 0x8342da80c50185 0x29cc301848103ce 0x193401a864b0502) (w 0xc0ca86390c82 0x1be012828300ce 0x26c05d82e500e9 0x30c0bb84730836))) (q (q (w 0x83402a8141093e 0xa040188a730902 0x1b9c33080350dca 0xa0c0338003032a) (w 0xd43354055804a 0xc215866d001e 0xfa033c0250506 0x941418003006a)) (q (w 0x50407c403f80ce 0x245398125005e 0x19c01f800f006a 0x1cfc141806f00aa) (w 0x10ac03580c70192 0x9400f8003032a 0x9c0194009801a 0x1b401289510002))))) (q (q (q (q (w 0x1504490814c801f 0x157c1fe84ff0862 0x2b7414382850042 0x33c03689511602) (w 0x3c141825b0192 0x26006801f0012 0x2fbc29e89db1595 0x204407e828b09e6)) (q (w 0x941b389b70002 0x29a4565400f85e6 0xe9427f88170a1e 0x445a88b7110a) (w 0x860128367136e 0x172013c10d0091 0x143c2888a6905de 0xe94010853f07fa))) (q (q (w 0x26dc00088b7110a 0x9a010c02506ce 0x8400780cf0082 0x202c1b380250002) (w 0x26004800d003e 0x92006ca2d0b69 0x13fc3bb400f8072 0x293430580eb08ca)) (q (w 0x1a5c2458859000a 0x56c0d4805f0e6e 0xeec133853f04da 0xa2c14786ed09da) (w 0x1d0416980fd1022 0x9c43aa82f30e0e 0x122c1c54005804a 0x19402f884d0e6e)))) (q (q (q (w 0x12c55c8281074a 0x18d4421803702b6 0x1d54179874101ea 0x1c1c3a3867304e2) (w 0x1406480cf018e 0x3c39580250002 0x1f4070401f8012 0x50404482db0152)) (q (w 0x29cc3298031005e 0x31c00f86ed0c06 0x9c43a08673000a 0x3c39580010e3a) (w 0x7aa002c0250012 0xa445ea801b0c4e 0x188a00dc74d0246 0xeec27d80ef0046))) (q (q (w 0x283c4088113008e 0x6c036865101fa 0x860d88b34803f 0x4c16d809b0109) (w 0x16d40408b9d00fa 0x29cc19081410042 0x194c00f80c70502 0x1bb40db86730c06)) (q (w 0x1d5438e80050036 0x3c39582710002 0x1c1c01285510e82 0x1caa002c0090e8e) (w 0x24012800f8072 0x182450080e88037 0xeec5f784651596 0xc84173884d0afa)))))) (q (q (q (w 0x1d541a282f30dda 0x6c138800106ce 0x1400487470e0e 0xe43714005804a) (w 0x6e01c872e8013 0x1c8a00fc08b0de1 0x8a444540218072 0x9601c86688047)) (q (w 0x4e42e89ab0025 0x1439784210ced 0x6ac027802c804f 0x28ec10c837102a2) (w 0x17c11983c10a16 0xd140148481041a 0x14013842b02f6 0x1444a4808e805b))) (q (q (w 0x56c063856b0542 0xd140148b010e9a 0xb4546875504b6 0x9c21585510546) (w 0x2c00f4029800a 0x9c2158029005b 0x10840124027800a 0xa60028027032a)) (q (w 0x10e417f82110911 0x27c0574033800a 0xcc017846f0452 0x132c05988510276) (w 0x1e4324843905fe 0x5ec00281950e56 0xce0148027000a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,1736825),(2,53),(4,100063679004726),(5,1499188),(6,1040449725516628100),(7,8121090134),(8,69823804902882792161992756),(9,927844887868637329),(10,86321528971316),(11,2040039),(12,1026938368556703785),(13,138546787590230),(14,37783101304547213754949673),(15,963870384137904182),(16,125352446558294),(17,936844939492393000),(18,10469974102),(19,1135033014473949305),(20,1031442526463033465),(21,5350186360097976729708),(22,963838498098823220),(23,80274080735272),(24,127005338247208),(25,1031441420978692136),(28,1761401),(29,136901613223976),(30,136353804877968),(33,7583948841),(34,86321730297997),(40,963887428715643001),(43,7859195782093310427188),(47,1062976521021718568),(48,8449410521610939695156),(49,16979255381),(52,788209658779205672),(56,140752925180006),(59,126458267099177),(61,17181655185),(67,14698602653),(68,7674624743720103247912),(70,74961001721437225405808760),(71,103915527053364),(72,12819292332),(74,7859141735599918260276),(75,8043573135993176391815),(80,472950223541218124266982146088),(81,8523413684433733386406),(83,95669055627316),(85,16711598134),(86,253),(90,139104932519988),(91,1564844),(94,4095636594410358423596),(96,783712656758546484),(106,855778497737703556),(108,9187302798158673117224),(109,136903559970902),(110,117107988783156),(111,8053940326),(113,116556286443604),(114,117107988668468),(115,94568537309316),(118,7010591510958326538280),(123,47834259382294),(139,1026938377012428841),(147,1139547059529613432),(148,81922609545268),(150,16979828788),(152,9335016388727627497524),(154,623990696098668047984193994892),(159,103915459944500),(160,14631444625),(167,16913375373),(170,2040027),(171,9187505487084369928276),(185,95118829191208),(188,90718635196456),(189,125905154768936),(192,125905692565556),(194,125905155432500),(199,963886880704634934),(202,139102516093015),(208,86321663098932),(211,100616522227752),(226,97318390079528),(227,846777896962129972),(228,8560329705974331129990),(231,8486529149602854527017),(243,1040457422299242536),(246,1135026966891733116),(247,1130506872912248884),(248,1130504672009945140),(251,8781695141208056848439),(259,136904835899432),(262,128108608659496),(263,32039928803546090068017158),(277,101717106917416),(279,128108541542441),(281,8560320698773867495464),(287,16913473660),(314,12282388532),(316,12013690932),(329,792713258406567976),(330,103916265185332),(332,828760198978109492),(334,828757449729155124),(336,846777896022474804),(354,136901614297140),(355,9298194941127789568041),(368,6788964831207721967668),(382,104466155282574),(386,846777897297674292),(389,1121499673590530100),(406,1031448572636569773),(416,16711852216),(418,6912925751),(429,116561924366468),(440,959370085729984564),(447,1139547610292068500),(470,1139547610292068540),(476,62129655373872),(497,118211393077398),(521,11745312913),(528,118211795460148),(540,117108525670452),(544,1040450275608510599),(555,972881983653986449),(558,1153058409375260724),(577,15436906723),(583,118208037281844),(597,138554371514557),(607,8449437545957482864692),(629,563012082741321813),(645,138554371571884),(659,2040021),(684,846777895552704564),(693,1130504672546816052),(726,1787965337157812228),(730,9798992004),(731,8322211925),(733,136353804877980),(757,15973769406),(764,68726255427661),(801,1491011),(834,16779165871),(896,37782916837110875511423042),(900,1040432131183337622),(934,47832447131668),(945,2040023),(952,16712007895),(1011,1026920778988101686),(1023,1026920776303419446),(1055,8389492795),(1061,139104932765880),(1067,1126024165952250003),(1076,56630687998007),(1081,7583637542),(1107,8560320698774942154901),(1109,563017031214735420),(1120,120409275211918),(1143,7584178217),(1146,98410451886102),(1158,563012082606972948),(1174,55531042111529),(1187,1117010915222388856),(1188,16779108527),(1204,118211795779732),(1206,563009333827764284),(1249,16980574328),(1254,139104932782264),(1298,1769553),(1302,127008023134343),(1305,119688268305299409180672066),(1337,14698586269),(1338,51682885484599),(1349,56630687997974),(1350,136351858475049),(1351,16778911919),(1357,16711868600),(1359,16712007864),(1381,32039965719555534293139522),(1396,463901001410486280),(1408,3221561380),(1445,1117012568382251128),(1461,1135037410843009172),(1481,56628540211241),(1489,5792975780109901430917),(1499,1031444175731146949),(1511,56630687752233),(1513,140744401281079),(1525,14497194129),(1532,563012083211083817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3620083590019 0x4c201ac0050015 0x6542a882a3151a 0x140198029004e) (w 0x9e0028029005a 0x9c014c23f0ead 0xce2108674805b 0x9c3ab812d0ce9)) (q (w 0xa541d64027800a 0xb4002837f1096 0x12ac2514027804e 0x9c2b7820d00be) (w 0x8a016c00502f6 0x10e400a80c1005e 0x16c0084023800a 0x25240a381ef0212))) (q (q (w 0x5406083230132 0xa62008c0050872 0x16d201bc27901ba 0x1084339403f8526) (w 0xfa020c0050e56 0x53c28583710432 0x79c01682330782 0x1d04240820d00be)) (q (w 0x5ec2b78653068a 0xfe0208005004e 0x1924023c1410045 0x126002842114e6) (w 0xb45b5404b804a 0x9c2b7848100be 0x13e002843902f6 0x1934023ca73008d)))) (q (q (q (w 0xaa027c04f00ab 0x53c2868371005e 0x17c0fb802d09da 0x18e43368481041a) (w 0x5ec1a2856f009e 0xfc002804b004e 0xb600280328057 0x8a019c005006d)) (q (w 0x19d432a8a731696 0x19b2015c02b006f 0x1b457487250842 0x192201fc00504b6) (w 0x13e00284210022 0x344b484410251 0x13c3348401088e 0x1204580815b0066))) (q (q (w 0x103c020825b007e 0x1401582a3151a 0x1d042408010801b 0x10ac15186530ce6) (w 0x23bc00e4033979e 0x9c546800d0066 0x3601582a30c86 0x1984013c0470c81)) (q (w 0x2a3c5db402b801a 0x3040ad856b00ae 0x96c5468b0114e6 0x190400284390056) (w 0x34330800d0dda 0x2e29380050016 0x4fa006c5b701b5 0x140e3402b800a))))) (q (q (q (q (w 0xfe00282988067 0xa82020c0050539 0x1421c4047800a 0x15e00280dc809f) (w 0x9d202ec00501c9 0x140c0405f800a 0x19e002818480cb 0xc2a035c0050609)) (q (w 0x14047406f800a 0x1d6002845c80e7 0x7c203cc005091d 0x1404a407d800a) (w 0x20600284be80ff 0x1562042c005014d 0x1405a408b800a 0x24e002856a811f))) (q (q (w 0x5204ac0050589 0x140d04015800a 0x26e00282e08133 0xea04ec0050181) (w 0x140bd403b800a 0x2960028178813f 0x5ca053c0050455 0x1406c40a9800a)) (q (w 0x1860028060815f 0x1c4a002c0050259 0x153451640b1979e 0x11e02380330132) (w 0x10ac00787630ea5 0x5c43487408133 0x2c38e80010ea6 0x26637680990e56)))) (q (q (q (w 0x1c7a059c03b1399 0x2c00140b58006 0x22403480848173 0x1160178141008a) (w 0x251c0428ba30825 0xbc0a080450112 0x1cb432a808700f2 0x2e433a80b9005f)) (q (w 0x1a64348742808b 0x724133818b0555 0xd6c285800700c2 0x128445384a30782) (w 0x16ec0348481041a 0x3d42158063013e 0x11400580b50002 0x81c01d8a9e808b))) (q (q (w 0x19c0734045808a 0x21cc04c406180ca 0x11405c87430326 0x3542a3808080c7) (w 0x1cc01583231292 0x19c030804680cf 0x151c4a48084808f 0x11c4a380810082)) (q (w 0x2e40228063151a 0x28a020c0b90cea 0xbf41ad8097065a 0x16c02c804d1182) (w 0x115c0848053000e 0x2fac00a84810016 0xac47a8032800f 0x1c18780b700ca)))))) (q (q (q (q (q (w 0x2a3433a844d007a 0x18c39680f5008a 0x1e00580410006 0x264022825b1725) (w 0x5c2d1815500e2 0x1d8c3774007800e 0x5621580070012 0x540c780ab0ddd)) (q (w 0x1e01a800b000e 0x2e02b805d0b69 0x5602e80a5007d 0x83a00fc01f0ddd) (w 0x1c335402b8bf2 0xf603d864a8067 0x1ce437283450041 0x2b400d403f800e))) (q (q (w 0x10ac1a2801e8037 0x270c3ab401f8036 0x13ac007401f803e 0xfc0128049016a) (w 0xb4396401f803e 0x19d400f802e804b 0xd14013401f803e 0x405a83450cc2)) (q (w 0xdc05a4001803e 0x437780f51516 0x1f442b4001803e 0xc7c076401f8b6a) (w 0x7a013c0a700be 0xd4000400b8016 0x2a4050806a8003 0xaf415c804d0122)))) (q (q (q (w 0x5403f800b034e 0x2e01380a700be 0xa00ac0310139 0x154336401f8096) (w 0x7b4011402d8006 0x8e0018a730cae 0xee453a83eb0e01 0xfe19483250a66)) (q (w 0x14dc2af80f71595 0x25b4455857f0686 0x192c01fc4ef007e 0x8c00a86530c9e) (w 0x65401680f5009e 0x1c3218003081e 0x19bc01f86728047 0x401180510cd6))) (q (q (w 0xc01c840f0c86 0x7e003801f01ea 0x198402780150c81 0x7c00086e70006) (w 0x5433a802f002b 0x8e00a8036803f 0xb604280730119 0x2a40e280830269)) (q (w 0x1134042807317d6 0x49c3a186550062 0x401186750856 0xd40038015003e) (w 0x401d83408003 0x2a6c5e98712802b 0x5438b86e10b46 0x56000803b002e))))) (q (q (q (q (w 0x400680b3047d 0x21a4395401f802a 0xec00b87411536 0x55401e40238dda) (w 0xec04d80070b46 0x400a8023003e 0x1bc04580ae802b 0x9c000803b00e6)) (q (w 0x2a6c0ab401f802a 0x5c241803b0016 0x2e00380150002 0xca011c01f0ce5) (w 0x7c01480230136 0xec00a800b011e 0x4a000c0010aa2 0x2e28c851b00e6))) (q (q (w 0x27400583230bd5 0x19cc063800b8022 0x2f3c3a086530e9a 0x154401c800f151a) (w 0x1d4c01a80010dda 0x1ce2007c71d0a4e 0x92008c0070042 0x13c00540138036)) (q (w 0x2b416386570cee 0x454680130856 0x10c05e8bf88017 0x57c0c9818d107e) (w 0x96c00481c30382 0x9400084ef00da 0x272004c00b0022 0x143432080930d0a)))) (q (q (q (w 0x1b943308bf9009e 0x70c0ad88ef003a 0x4036864304b6 0x2a340058009000e) (w 0xd400080b5001e 0x8bc3b881168013 0x1c0008009002e 0x1b82005c0090a4e)) (q (w 0x149c07181570162 0x242a8800b0856 0x103c004c0070002 0xa4546809a8017) (w 0xc39c8753000a 0x2c00380010012 0xf8c384802c801f 0x31c190810500ee))) (q (q (w 0xa4007805f121a 0xc3a98739000a 0x1c00580090002 0x1600580030cea) (w 0x1ce42268a251259 0x2400080050006 0x8ba001c0070016 0x40018771002e)) (q (w 0x400c8005800e 0x73a005c0070012 0x1c0058003002e 0xd14005400f8002) (w 0x16b4519802a8023 0x32c068836306d2 0xd1c036874d0716 0xa8c3218005001a))))))) (q (q (w 0x442a880df001e 0x24000800b0006 0x1b9404a8a9e8017 0x1232007c0070006) (w 0x168c03a87ff0fce 0x5c117800f08fa 0x2c0018005001a 0x1600480070002)) (q (w 0x168c04a822f0aad 0x5c00580050dce 0x380010006 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u57 := Z2912
  have u121 := Z2913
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1069 85),(R u121 Z2093 121),Z3670⟩,⟨Z286,Z1288,(R u121 Z2516 121),Z3985⟩,⟨(R u79 Z555 79),Z1543,Z2798,Z4092⟩,⟨Z927,(R u36 Z1819 36),Z3193,Z927⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1110 85),(R (R Z2164 u110 110) u122 122),Z3810⟩,⟨(R u79 Z346 79),(R Z1340 u122 122),(R Z2589 u122 122),(R Z4009 u120 120)⟩,⟨(R u79 Z648 79),(R u127 (R u79 Z1598 79) 127),(R Z2855 u120 120),Z4122⟩,⟨Z962,(R u101 Z1891 101),(R u127 (R u112 Z3293 112) 127),Z962⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1167 85),(R Z2220 u123 123),(R Z3902 u8 8)⟩,⟨(R u65 Z449 65),(R Z1393 u123 123),(R Z2641 u123 123),Z4031⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u36 Z1723 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4150 u120 120)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z3445,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z141,(R (R Z1230 u96 96) u120 120),Z2335,(R Z3945 u14 14)⟩,⟨Z503,(R u85 Z1488 85),(R u37 (R u21 Z2719 21) 37),Z4054⟩,⟨Z897,Z1765,(R u57 Z3112 57),Z897⟩,⟨Z1038,(R u101 Z1997 101),Z3524,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R u121 Z2106 121),Z3745⟩,⟨Z290,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2551,Z3992⟩,⟨(R Z562 u76 76),(R Z1547 u96 96),(R Z2802 u120 120),(R Z4096 u120 120)⟩,⟨Z932,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z3209 u110 110) u122 122),Z932⟩⟩,⟨⟨(R Z61 u130 130),Z1129,(R (R Z2169 u110 110) u122 122),Z3818⟩,⟨(R Z401 u80 80),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2594,Z4014⟩,⟨Z702,(R u32 (R u16 Z1620 16) 32),Z2875,Z4128⟩,⟨Z971,(R u101 Z1896 101),Z3318,Z971⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),(R u112 Z2255 112),(R Z3908 u8 8)⟩,⟨(R u12 Z462 12),Z1435,(R Z2646 u123 123),Z4037⟩,⟨Z830,(R u36 Z1727 36),(R u121 Z2942 121),(R Z4155 u120 120)⟩,⟨Z1019,Z1958,Z3491,Z1019⟩⟩,⟨⟨(R u12 Z155 12),(R u57 Z1239 57),(R Z2354 u14 14),(R Z3951 u14 14)⟩,⟨(R Z509 u76 76),Z1500,(R u101 (R u85 Z2745 85) 101),Z4059⟩,⟨Z903,(R u36 Z1774 36),(R u127 (R u121 Z3143 121) 127),Z903⟩,⟨(R u21 Z1044 21),(R u36 Z2017 36),Z3602,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1083 21),Z2135,Z3752⟩,⟨(R Z298 u69 69),Z1316,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3998⟩,⟨(R u16 (R u12 Z576 12) 16),(R u32 Z1554 32),Z2813,Z4100⟩,⟨Z944,(R u37 Z1873 37),(R u127 Z3246 127),Z944⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1140 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3825⟩,⟨(R Z405 u80 80),Z1372,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4021⟩,⟨(R (R Z719 u80 80) u110 110),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4141⟩,⟨Z982,(R u37 Z1906 37),Z3323,Z982⟩⟩,⟨⟨(R u65 Z118 65),Z1189,(R u37 Z2278 37),(R Z3913 u8 8)⟩,⟨(R u12 Z474 12),(R (R Z1446 u76 76) u96 96),Z2688,Z4043⟩,⟨(R u21 (R u1 Z849 1) 21),Z1737,Z3052,Z4159⟩,⟨Z1026,(R u37 Z1969 37),Z3500,Z1026⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R u112 (R (R Z2482 u110 110) u111 111) 112),(R Z3956 u14 14)⟩,⟨(R u12 Z520 12),(R u32 Z1511 32),Z2765,Z4063⟩,⟨Z908,Z1791,Z3166,Z908⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2052 112),Z3641,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1106 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3756⟩,⟨(R u79 Z334 79),(R Z1336 u122 122),Z2579,Z4004⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u127 Z1592 127),(R u127 Z2849 127),Z4118⟩,⟨Z956,(R u37 Z1885 37),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z956⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),Z2205,(R (R Z3896 u8 8) u14 14)⟩,⟨(R u65 Z434 65),(R Z1389 u123 123),Z2627,Z4027⟩,⟨(R u79 Z761 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z4145⟩,⟨Z990,(R u37 Z1911 37),Z3372,Z990⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1197 32),(R Z2299 u173 173),(R Z3941 u14 14)⟩,⟨Z491,(R u85 Z1475 85),(R (R Z2699 u100 100) u120 120),Z4047⟩,⟨(R u85 (R u65 Z875 65) 85),Z1758,(R (R Z3101 u122 122) u123 123),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1033,(R u101 Z1985 101),Z3517,Z1033⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u121 Z1271 121),(R u112 (R (R Z2487 u80 80) u110 110) 112),Z3981⟩,⟨Z532,(R Z1525 u14 14),Z2771,Z4084⟩,⟨Z923,(R Z1812 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z923⟩,⟨(R u85 Z1064 85),(R u57 Z2070 57),Z3663,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1073 85),(R u121 Z2096 121),Z3689⟩,⟨Z287,Z1293,Z2537,Z3986⟩,⟨(R u79 Z556 79),Z1544,Z2799,Z4093⟩,⟨Z928,(R u36 Z1822 36),(R (R Z3205 u110 110) u122 122),Z928⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R (R Z2166 u110 110) u122 122),Z3813⟩,⟨(R Z349 u69 69),Z1341,(R Z2591 u122 122),(R Z4010 u120 120)⟩,⟨Z650,(R u127 (R u79 Z1599 79) 127),Z2862,Z4125⟩,⟨Z967,(R u101 Z1892 101),(R u127 (R u112 Z3296 112) 127),Z967⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1168 85),(R (R Z2221 u111 111) u123 123),(R Z3904 u8 8)⟩,⟨(R u65 Z450 65),Z1422,(R Z2642 u123 123),Z4032⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R u36 Z1724 36),(R u121 Z2939 121),Z4151⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z3446,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1233 u96 96) u120 120),Z2346,(R Z3947 u14 14)⟩,⟨Z504,(R u85 Z1490 85),(R u37 (R u21 Z2720 21) 37),Z4055⟩,⟨Z898,(R u36 Z1770 36),(R u127 (R u121 Z3132 121) 127),Z898⟩,⟨Z1039,(R u101 Z2000 101),Z3525,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),(R u121 Z2109 121),Z3746⟩,⟨Z291,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2560,Z3995⟩,⟨(R u16 (R u12 Z566 12) 16),(R Z1548 u96 96),(R Z2803 u120 120),Z4097⟩,⟨Z936,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R Z3210 u110 110) u122 122),Z936⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),Z2170,Z3820⟩,⟨Z402,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2610,Z4017⟩,⟨Z703,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4129 u120 120)⟩,⟨Z972,(R u101 Z1898 101),Z3319,Z972⟩⟩,⟨⟨(R u1 Z104 1),Z1180,(R u112 Z2261 112),(R Z3910 u8 8)⟩,⟨(R u12 Z463 12),(R (R Z1441 u76 76) u96 96),Z2675,Z4039⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1728 36),(R u121 Z2943 121),Z4156⟩,⟨Z1020,(R u37 Z1959 37),Z3495,Z1020⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u57 Z1242 57),(R (R Z2403 u48 48) u63 63),(R Z3953 u14 14)⟩,⟨Z512,(R u32 Z1501 32),(R u101 (R u85 Z2746 85) 101),Z4060⟩,⟨Z904,(R u36 Z1775 36),(R u127 (R u121 Z3144 121) 127),Z904⟩,⟨(R u21 Z1046 21),(R u36 Z2023 36),Z3610,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3753⟩,⟨(R u79 Z331 79),Z1325,(R (R Z2566 u58 58) u178 178),Z4001⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1558 32),Z2816,Z4114⟩,⟨Z945,(R u37 Z1875 37),(R u127 Z3252 127),Z945⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3854⟩,⟨(R u1 Z408 1),Z1373,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4023⟩,⟨(R (R Z720 u80 80) u110 110),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4142⟩,⟨Z983,(R u37 Z1907 37),Z3325,Z983⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1191 32),(R u37 Z2284 37),(R (R Z3914 u8 8) u120 120)⟩,⟨(R u12 Z475 12),(R u21 Z1449 21),(R (R Z2694 u100 100) u120 120),Z4044⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z3097,(R Z4162 u120 120)⟩,⟨Z1028,(R u37 Z1970 37),Z3501,Z1028⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1256,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),(R (R Z3957 u14 14) u120 120)⟩,⟨(R u12 Z521 12),(R u32 Z1513 32),Z2767,Z4081⟩,⟨Z920,Z1808,Z3167,Z920⟩,⟨(R u85 Z1060 85),(R (R Z2060 u100 100) u120 120),Z3644,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1107 85),Z2145,Z3757⟩,⟨(R u79 Z335 79),(R Z1337 u122 122),Z2580,Z4006⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u127 (R u79 Z1595 79) 127),(R u127 Z2850 127),Z4119⟩,⟨Z957,(R u37 (R Z1888 u5 5) 37),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z957⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1158 85),Z2211,(R Z3899 u8 8)⟩,⟨(R u65 Z437 65),(R Z1390 u123 123),Z2630,Z4028⟩,⟨(R u79 Z762 79),(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z4146⟩,⟨Z992,(R u37 Z1913 37),Z3378,Z992⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1200 32),(R u101 Z2320 101),(R Z3942 u14 14)⟩,⟨Z492,(R u85 Z1481 85),Z2700,Z4048⟩,⟨Z883,(R Z1760 u100 100),(R (R Z3102 u122 122) u123 123),Z883⟩,⟨Z1035,(R u101 Z1987 101),Z3519,Z1035⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),(R u121 Z1274 121),Z2488,Z3982⟩,⟨(R u79 Z550 79),Z1532,Z2776,Z4087⟩,⟨Z924,(R Z1813 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z924⟩,⟨(R u85 Z1065 85),(R u57 Z2074 57),Z3665,(R u85 Z1065 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),Z3690⟩,⟨Z288,Z1296,Z2541,Z3990⟩,⟨(R u79 Z557 79),Z1545,(R Z2800 u120 120),Z4094⟩,⟨Z929,(R u36 Z1825 36),(R Z3206 u122 122),Z929⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1112 85),(R Z2167 u122 122),Z3816⟩,⟨Z386,Z1358,(R Z2592 u122 122),Z4012⟩,⟨Z651,(R u32 (R u16 Z1609 16) 32),Z2863,Z4126⟩,⟨Z969,(R u101 Z1894 101),(R u112 Z3302 112),Z969⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1169 85),(R (R Z2222 u111 111) u123 123),(R Z3905 u8 8)⟩,⟨Z455,Z1424,(R Z2644 u123 123),Z4034⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u36 Z1725 36),(R u121 Z2940 121),Z4152⟩,⟨Z1016,(R u101 Z1941 101),Z3449,Z1016⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1234 u96 96) u120 120),(R (R Z2351 u14 14) u48 48),(R Z3948 u14 14)⟩,⟨Z505,(R u85 Z1493 85),(R u101 (R u85 Z2736 85) 101),Z4057⟩,⟨Z899,(R u36 Z1771 36),(R u121 Z3137 121),Z899⟩,⟨Z1040,(R Z2009 u111 111),Z3559,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1080 21),Z2112,Z3747⟩,⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3996⟩,⟨(R u12 Z567 12),(R Z1550 u96 96),Z2806,Z4098⟩,⟨Z941,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u127 Z3239 127),Z941⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),Z2188,Z3822⟩,⟨(R Z403 u80 80),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2613,Z4018⟩,⟨Z714,Z1659,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4130⟩,⟨Z980,(R u101 (R Z1904 u69 69) 101),Z3321,Z980⟩⟩,⟨⟨(R u65 Z116 65),Z1182,(R (R Z2273 u76 76) u100 100),(R Z3911 u8 8)⟩,⟨Z469,(R (R Z1443 u76 76) u96 96),Z2677,Z4040⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,(R u121 Z2944 121),Z4157⟩,⟨Z1022,(R u37 Z1960 37),Z3496,Z1022⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u57 Z1245 57),(R (R (R Z2406 u15 15) u48 48) u63 63),(R Z3954 u14 14)⟩,⟨(R u12 Z515 12),(R u32 Z1504 32),Z2753,(R Z4061 u120 120)⟩,⟨Z905,Z1782,(R u121 Z3150 121),Z905⟩,⟨(R u21 Z1050 21),(R (R Z2035 u8 8) u48 48),Z3613,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1103 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3754⟩,⟨Z332,Z1326,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4002⟩,⟨Z618,(R (R Z1579 u15 15) u63 63),Z2825,Z4116⟩,⟨Z946,(R u37 Z1876 37),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z946⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1144 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3866⟩,⟨(R u1 Z414 1),Z1375,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4024⟩,⟨(R (R Z721 u80 80) u110 110),(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),Z4143⟩,⟨Z985,(R u37 Z1908 37),Z3327,Z985⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1193 32),(R u37 Z2287 37),(R Z3915 u8 8)⟩,⟨Z479,(R u21 Z1461 21),(R (R Z2696 u100 100) u120 120),Z4045⟩,⟨(R u85 (R u65 Z868 65) 85),Z1756,(R (R Z3099 u122 122) u123 123),(R Z4163 u120 120)⟩,⟨Z1029,(R u37 Z1972 37),Z3503,Z1029⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1265 121),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),(R Z3958 u14 14)⟩,⟨(R u12 Z522 12),(R u32 Z1515 32),Z2768,Z4082⟩,⟨Z921,Z1810,Z3168,Z921⟩,⟨(R u85 Z1061 85),Z2064,Z3651,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1108 85),Z2152,Z3773⟩,⟨Z336,(R Z1338 u122 122),Z2586,Z4007⟩,⟨(R u79 Z645 79),(R u79 Z1596 79),Z2851,(R Z4120 u120 120)⟩,⟨Z959,(R u101 Z1889 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z959⟩⟩,⟨⟨Z87,(R u85 Z1159 85),(R (R Z2217 u111 111) u123 123),(R Z3900 u8 8)⟩,⟨(R u65 Z441 65),(R Z1391 u123 123),Z2632,Z4029⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),Z4148⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1932 101),Z3417,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R u101 Z2322 101),(R Z3943 u14 14)⟩,⟨Z495,(R u85 Z1482 85),(R u37 (R u21 Z2710 21) 37),Z4051⟩,⟨Z894,(R Z1761 u100 100),Z3105,Z894⟩,⟨Z1036,(R u101 Z1988 101),Z3521,Z1036⟩⟩,⟨⟨Z284,(R u121 Z1277 121),(R u57 Z2490 57),Z3983⟩,⟨(R u79 Z551 79),Z1533,Z2796,Z4088⟩,⟨Z925,(R Z1814 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190),Z925⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),Z3666,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,(R u121 Z2102 121),Z3742⟩,⟨Z289,Z1305,Z2547,Z3991⟩,⟨Z558,Z1546,(R Z2801 u120 120),(R Z4095 u120 120)⟩,⟨Z930,(R u36 Z1831 36),(R (R Z3207 u110 110) u122 122),Z930⟩⟩,⟨⟨(R u1 Z45 1),Z1128,(R (R Z2168 u110 110) u122 122),Z3817⟩,⟨(R Z400 u80 80),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2593 u122 122),Z4013⟩,⟨(R Z669 u69 69),(R u32 (R u16 Z1614 16) 32),Z2869,Z4127⟩,⟨Z970,(R u101 Z1895 101),Z3317,Z970⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1170 85),(R u112 Z2250 112),(R Z3907 u8 8)⟩,⟨Z459,Z1429,(R Z2645 u123 123),Z4036⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u36 Z1726 36),(R u121 Z2941 121),(R Z4154 u120 120)⟩,⟨Z1017,(R Z1957 u110 110),Z3488,Z1017⟩⟩,⟨⟨(R u36 Z151 36),Z1235,(R (R Z2353 u14 14) u48 48),(R Z3950 u14 14)⟩,⟨(R Z507 u76 76),Z1496,(R u101 (R u85 Z2742 85) 101),Z4058⟩,⟨Z901,(R u36 Z1773 36),(R u121 Z3138 121),Z901⟩,⟨Z1041,Z2011,Z3560,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1081 21),Z2117,Z3749⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3997⟩,⟨(R u16 (R u12 Z570 12) 16),Z1553,Z2812,Z4099⟩,⟨Z943,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u127 Z3241 127),Z943⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1133 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3823⟩,⟨(R Z404 u80 80),Z1368,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4020⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1666 1) 37),(R (R Z2882 u52 52) u184 184),Z4131⟩,⟨Z981,Z1905,Z3322,Z981⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1187 32),Z2276,(R Z3912 u8 8)⟩,⟨(R u12 Z473 12),(R (R Z1445 u76 76) u96 96),Z2682,Z4042⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4158⟩,⟨Z1024,(R u37 Z1961 37),Z3498,Z1024⟩⟩,⟨⟨Z173,(R u57 Z1248 57),(R u112 Z2478 112),(R Z3955 u14 14)⟩,⟨(R u12 Z516 12),Z1507,Z2764,Z4062⟩,⟨Z906,Z1785,Z3158,Z906⟩,⟨(R u21 Z1057 21),(R u112 Z2046 112),Z3632,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3755⟩,⟨Z333,Z1328,Z2574,Z4003⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1591 79),(R Z2832 u63 63),Z4117⟩,⟨Z954,(R u37 Z1879 37),(R u127 (R Z3259 u123 123) 127),Z954⟩⟩,⟨⟨(R u65 Z69 65),(R Z1154 u151 151),Z2200,Z3868⟩,⟨(R Z429 u137 137),Z1384,Z2626,Z4026⟩,⟨(R (R Z723 u80 80) u110 110),(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),(R Z4144 u120 120)⟩,⟨Z989,(R u37 Z1910 37),Z3328,Z989⟩⟩,⟨⟨(R u65 Z127 65),Z1195,(R u37 Z2290 37),(R Z3916 u8 8)⟩,⟨(R Z484 u14 14),(R Z1470 u157 157),(R (R Z2698 u100 100) u120 120),(R Z4046 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,(R (R Z3100 u122 122) u123 123),Z4165⟩,⟨Z1030,(R u37 Z1973 37),Z3505,Z1030⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u121 Z1268 121),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),(R Z3959 u14 14)⟩,⟨Z528,Z1518,Z2770,Z4083⟩,⟨Z922,Z1811,Z3178,Z922⟩,⟨(R u85 Z1062 85),(R u57 Z2067 57),Z3661,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),Z2158,Z3774⟩,⟨(R u79 Z343 79),(R Z1339 u122 122),(R Z2588 u122 122),Z4008⟩,⟨(R u79 Z647 79),(R u127 Z1597 127),(R u127 Z2852 127),Z4121⟩,⟨Z960,(R u101 Z1890 101),(R u127 Z3291 127),Z960⟩⟩,⟨⟨Z88,(R u85 Z1166 85),(R (R Z2219 u111 111) u123 123),(R Z3901 u8 8)⟩,⟨(R u65 Z447 65),(R Z1392 u123 123),Z2639,(R Z4030 u120 120)⟩,⟨(R (R u79 Z771 79) u80 80),Z1712,(R u57 Z2928 57),Z4149⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z3420,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z139,Z1220,(R (R Z2325 u110 110) u111 111),(R Z3944 u14 14)⟩,⟨Z502,(R u85 Z1487 85),(R u37 (R u21 Z2716 21) 37),Z4052⟩,⟨Z896,(R Z1762 u100 100),(R u57 Z3111 57),Z896⟩,⟨Z1037,(R u101 Z1996 101),Z3522,Z1037⟩⟩,⟨⟨Z285,Z1282,Z2511,Z3984⟩,⟨Z554,Z1536,Z2797,Z4090⟩,⟨Z926,(R Z1815 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z926⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),Z3668,(R u85 Z1068 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
