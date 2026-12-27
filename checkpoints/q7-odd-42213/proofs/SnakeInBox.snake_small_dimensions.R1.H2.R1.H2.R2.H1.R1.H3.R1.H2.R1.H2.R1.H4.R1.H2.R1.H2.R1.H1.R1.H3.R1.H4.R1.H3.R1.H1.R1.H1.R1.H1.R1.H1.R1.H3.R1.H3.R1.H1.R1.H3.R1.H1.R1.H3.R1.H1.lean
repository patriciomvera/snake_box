import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2695783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 12684992677) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 9731956871) (lf 138552693194836) (lf 9731956871) (lf 9731956871)) (lf 34638307680279) (lf 139103322218715) (lf 3309861)) (node (lf 1270064576834273307) (lf 175926021685280) (lf 1603340847750594628) (lf 3473751)) (node (lf 125905424130181) (lf 7315628109) (lf 7584210991) (lf 85771570872336))) (node (node (node (lf 1122437) (lf 117659824472116) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 1540282755446259734) (lf 1153060608667254972)) (node (node (lf 7674638256168252850312) (lf 15301656676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228358203) (lf 6510338139) (lf 3375413)) (node (lf 14966841505) (lf 6778691653) (lf 1612345298024710182) (lf 3342691)) (node (lf 100617059377319) (lf 7449731143) (lf 141303419347121) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 12214689846) (lf 13355786375) (lf 13355786375)) (lf 7583703057) (lf 136904298930389) (lf 3187075)) (node (node (lf 1745029) (lf 16913358972) (lf 1745029) (lf 1745029)) (lf 4094074909) (lf 53332690051153) (lf 3408193)) (node (lf 1319057) (lf 6912794631) (lf 1958123) (lf 3211631)) (node (lf 128104984289447) (lf 7583965263) (lf 2056439) (lf 16644276252))) (node (node (node (lf 9731907717) (lf 1597547) (lf 9731907717) (lf 9731907717)) (lf 3691405331) (lf 51133398294557) (lf 3211535)) (node (lf 1761431) (lf 4228341815) (lf 141302345474265) (lf 3244363)) (node (lf 1351717) (lf 1695949) (lf 132507057823917) (lf 3187075)) (node (lf 1532079) (lf 123709085556881) (lf 136905775456473) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 123156577386536) (lf 1335429) (lf 1335429)) (lf 15906349229) (lf 186923151433810) (lf 1711436586065559612)) (node (node (lf 13892706439) (lf 14362173526) (lf 13892706439) (lf 13892706439)) (lf 1396146124410372118) (lf 123709890928845) (lf 3375401)) (node (lf 981886983818403986) (lf 1597507) (lf 130307766132933) (lf 3277149)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 132507191861423) (lf 98965710602256))) (node (node (node (lf 1351813) (lf 12080472116) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 9076798002144061571270) (lf 210014908956734)) (node (node (lf 1237139) (lf 16644866148) (lf 1237139) (lf 1237139)) (lf 94905178124558541550665754) (lf 6376087639) (lf 3506485)) (node (lf 999903581619568790) (lf 55531042021381) (lf 136904835899561) (lf 3457381)) (node (lf 819750800968704162) (lf 100949364644900102929432590) (lf 9445818464107210014896) (lf 98966515908636))) (node (node (node (lf 13355901063) (lf 138550679928886) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 1117015867454570708) (lf 3293443)) (node (lf 954862087519223940) (lf 8389107741) (lf 1585320401457348640) (lf 3522881)) (node (lf 15100813469) (lf 117661570228418) (lf 68727060930661) (lf 3408241)) (node (lf 8560081976655523119240) (lf 5436448785) (lf 2056419) (lf 12080021539))) (node (node (node (lf 15944059559941) (lf 2031683) (lf 15944059559941) (lf 15944059559941)) (lf 12282388627) (lf 53332555767837) (lf 3358995)) (node (lf 14429642899) (lf 516143) (lf 8302034753247350751392) (lf 3359055)) (node (lf 55528894308389) (lf 1695939) (lf 139104127590605) (lf 3416479)) (node (lf 1053944579064430754) (lf 1008921229322190992) (lf 140754200477912) (lf 1335398)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14564368595) (lf 139105067049149)) (node (node (lf 82209907429028706310520840) (lf 138552827412566) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 100617327796375) (lf 123709890863261) (lf 3506473)) (node (lf 51131384569869) (lf 811075) (lf 1044961022799544484) (lf 3375457)) (node (lf 56628003282983) (lf 15906611405) (lf 62129856946225) (lf 116557896908816))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 9076798002144061472918) (lf 141304224751841)) (node (node (lf 1286291) (lf 16107044966) (lf 1286291) (lf 1286291)) (lf 12819325083) (lf 15101321435) (lf 3424567)) (node (lf 2214830097) (lf 954875284410613892) (lf 136355080077480) (lf 3408231)) (node (lf 26940786663461) (lf 14027448463) (lf 9445818463007429755056) (lf 116558702215196))) (node (node (node (lf 2751537159) (lf 14362894422) (lf 2751537159) (lf 2751537159)) (lf 797232803100295312) (lf 6107586587) (lf 3416479)) (node (lf 1252030384766599174) (lf 139100906021045) (lf 123710025212121) (lf 3375433)) (node (lf 303139) (lf 4765294601) (lf 68727060930605) (lf 3506545)) (node (lf 385069) (lf 6510223377) (lf 1859763) (lf 1597475))) (node (node (node (lf 95118293082253) (lf 117661971955796) (lf 95118293082253) (lf 95118293082253)) (lf 1387141674136125476) (lf 68725718556749) (lf 3326235)) (node (lf 14429905047) (lf 12819292335) (lf 9445746396616225063072) (lf 3391829)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 8855504637150434525356) (lf 3539325)) (node (lf 7315267629) (lf 6107603027) (lf 1024123) (lf 16107044899)))) (node (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 4228243471) (lf 52232641372183) (lf 1153060609606910172)) (node (node (lf 6493974569610265067656) (lf 15772418144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1107986125593821334) (lf 139103053652125) (lf 3244331)) (node (lf 12684861595) (lf 1859779) (lf 61029808136231) (lf 3490145)) (node (lf 56628540203047) (lf 5436465223) (lf 13577312605488510795824) (lf 9664512016))) (node (node (node (lf 4764917767) (lf 117659958689846) (lf 4764917767) (lf 4764917767)) (lf 7583703085) (lf 14564384981) (lf 141304157634784)) (node (node (lf 1286277) (lf 16108052592) (lf 1286277) (lf 1286277)) (lf 4094124061) (lf 14967070935) (lf 3359035)) (node (lf 1297089471455658000) (lf 5839118407) (lf 909419) (lf 3539303)) (node (lf 1333088032240467976) (lf 16040714383) (lf 811091) (lf 10469818396))) (node (node (node (lf 9740061023700435124228) (lf 15302418532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3691421747) (lf 53332555817045) (lf 3547567)) (node (lf 12282159251) (lf 139100905906333) (lf 141302345490649) (lf 3490121)) (node (lf 1351843) (lf 180324605132808) (lf 110016824881924623630434348) (lf 3424627)) (node (lf 1417379) (lf 132506252353743) (lf 16712130743) (lf 14228414548))) (node (node (node (lf 112711552966797) (lf 14227955796) (lf 112711552966797) (lf 112711552966797)) (lf 169328817643556) (lf 105180088500219139439820828) (lf 3211553)) (node (lf 1777825) (lf 4228259873) (lf 1053967672365564066) (lf 3539285)) (node (lf 95119098552453) (lf 7315529805) (lf 7584211047) (lf 3441023)) (node (lf 7315365933) (lf 14430150867) (lf 1007675) (lf 16912449571))))) (node (node (node (node (node (lf 155653) (lf 13087604776) (lf 155653) (lf 155653)) (lf 11611185293) (lf 1744981) (lf 68727732019261)) (node (node (lf 11745239183) (lf 123159664394326) (lf 11745239183) (lf 11745239183)) (lf 30239992635415) (lf 123709890977949) (lf 3211559)) (node (lf 10537361555) (lf 1441185969645944864) (lf 1603340847750594596) (lf 3490135)) (node (lf 125906229502117) (lf 7315496973) (lf 7449927759) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 123157382692916) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 12617996332616565440534) (lf 7449862207)) (node (node (lf 7674638256168252833928) (lf 15301697636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8254890043) (lf 53332690001999) (lf 3391797)) (node (lf 14966841499) (lf 5704818693) (lf 1612349146650951718) (lf 3375461)) (node (lf 96218610196615) (lf 5302181903) (lf 141303419314353) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 15772074038) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 15101272277) (lf 3195139)) (node (node (lf 1745077) (lf 16644964464) (lf 1745077) (lf 1745077)) (lf 8389107765) (lf 53332690051105) (lf 3440961)) (node (lf 1843361) (lf 56630687948871) (lf 1925347) (lf 3285391)) (node (lf 128104447402121) (lf 62128917192783) (lf 2023651) (lf 138548935098396))) (node (node (node (lf 11342520453) (lf 1925315) (lf 11342520453) (lf 11342520453)) (lf 12282405043) (lf 68725718605853) (lf 3244303)) (node (lf 12282159239) (lf 516155) (lf 141302345474209) (lf 3260747)) (node (lf 29140078370853) (lf 1679555) (lf 139104396091597) (lf 3219847)) (node (lf 1925295) (lf 132505178579089) (lf 141303956185305) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 125355600674856) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 186922681647172) (lf 14020088513050138345532)) (node (node (lf 13892968591) (lf 15772336214) (lf 13892968591) (lf 13892968591)) (lf 1396149973036613654) (lf 139103322218709) (lf 3408169)) (node (lf 1286173) (lf 565315) (lf 130307766132901) (lf 3293533)) (node (lf 8412526040113556504708) (lf 14832738501) (lf 131407344681134) (lf 100065222246416))) (node (node (node (lf 1613957) (lf 15772057652) (lf 1613957) (lf 1613957)) (lf 12819226767) (lf 8191327264458147414166) (lf 210014103650366)) (node (node (lf 1269907) (lf 138553766936676) (lf 1269907) (lf 1269907)) (lf 12819341499) (lf 6376054863) (lf 3522869)) (node (lf 999903581619536014) (lf 97926681115943859833552900) (lf 136905372803241) (lf 3506533)) (node (lf 783718705347707014) (lf 14027448519) (lf 8892402629997261095088) (lf 100066027552796))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 1794139) (lf 3318163)) (node (lf 1237015) (lf 33538661785629) (lf 12986944728738600452128) (lf 3547567)) (node (lf 123705863938193) (lf 113263053914246) (lf 62129722662989) (lf 3441009)) (node (lf 1044928033423917192) (lf 62128917192781) (lf 2056403) (lf 12080930868))) (node (node (node (lf 9887797121270329483268) (lf 2031811) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6863008549520194945170) (lf 68725987057741) (lf 3211543)) (node (lf 118209782145171) (lf 4228341815) (lf 9445746397716005191840) (lf 3490127)) (node (lf 55528088969221) (lf 1794255) (lf 139104127590573) (lf 3441021)) (node (lf 1417261) (lf 1080978823360118928) (lf 136905708339416) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 14295916741) (lf 141304224653501)) (node (node (lf 82209907429036952849072140) (lf 125359358771296) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 855784546461073558) (lf 139103322218653) (lf 3522857)) (node (lf 10478164998020239958042) (lf 1614019) (lf 1062975421309026468) (lf 3408225)) (node (lf 30239321546759) (lf 15906480269) (lf 62129722499121) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 12214362166) (lf 4764803079) (lf 4764803079)) (lf 3288719377) (lf 9076798001593970114710) (lf 141304224686305)) (node (node (lf 1482899) (lf 2031718) (lf 1482899) (lf 1482899)) (lf 16845889723) (lf 123710025162959) (lf 3473719)) (node (lf 53328528777233) (lf 1026932878448541828) (lf 136355549880488) (lf 3424615)) (node (lf 22542605918217) (lf 14966972615) (lf 1007715) (lf 117658213859356))) (node (node (node (lf 1140924421) (lf 15033172035) (lf 1140924421) (lf 1140924421)) (lf 1080961229026328744) (lf 14967087323) (lf 3449251)) (node (lf 1252047976952643590) (lf 139100906021021) (lf 141302345490653) (lf 3408201)) (node (lf 319523) (lf 5436383241) (lf 68726792429645) (lf 3539313)) (node (lf 483373) (lf 7583965201) (lf 1728691) (lf 1335363))) (node (node (node (lf 112710479126669) (lf 123159530176596) (lf 112710479126669) (lf 112710479126669)) (lf 169328817643570) (lf 51132995575837) (lf 3490077)) (node (lf 118209782145159) (lf 105015844192430) (lf 1859683) (lf 3424597)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 3359103)) (node (lf 4094009381) (lf 5704933395) (lf 8389615707) (lf 16107462768)))) (node (node (node (node (lf 4630585349) (lf 12080144436) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 1540282755446358086) (lf 1153060609606910140)) (node (node (lf 7674566190327676371080) (lf 131956428636256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1107989974220062870) (lf 9298167940976811278492) (lf 3309867)) (node (lf 12684894365) (lf 1613893) (lf 1612349146651181126) (lf 3514795)) (node (lf 56628540137479) (lf 6376005711) (lf 1657386792661942320) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 3288670225) (lf 136904298930391) (lf 141304157569248)) (node (node (lf 1482909) (lf 2031723) (lf 1482909) (lf 1482909)) (lf 8389107771) (lf 14967038159) (lf 3391803)) (node (lf 1319069) (lf 6912860231) (lf 876643) (lf 3178861)) (node (lf 1333091880732508168) (lf 8781650092566125265038) (lf 811059) (lf 10469859356))) (node (node (node (lf 9731907719) (lf 835651) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 68725987057755) (lf 3383707)) (node (lf 14429642899) (lf 851282596235411612) (lf 123710025179297) (lf 3539273)) (node (lf 1368227) (lf 180325276237832) (lf 110016824868412175078228012) (lf 3506547)) (node (lf 1532077) (lf 123709085573265) (lf 16577650871) (lf 14362001443))) (node (node (node (lf 918828892453707908) (lf 15772319828) (lf 918828892453707908) (lf 918828892453707908)) (lf 12685058213) (lf 105181121531399715726917660) (lf 3293473)) (node (lf 1777801) (lf 4094042145) (lf 1876069) (lf 3359063)) (node (lf 125905692598437) (lf 5436448781) (lf 62129856897103) (lf 3473791)) (node (lf 11879686309) (lf 14698586323) (lf 16980599003) (lf 16912769148))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218149) (lf 51132995625029) (lf 1711436586065690716)) (node (node (lf 13892722831) (lf 125358687682646) (lf 13892722831) (lf 13892722831)) (lf 1396149973036711974) (lf 139103053766869) (lf 3227943)) (node (lf 12550643867) (lf 175926021586976) (lf 1603336999258325028) (lf 3539287)) (node (lf 125905692565637) (lf 14027432133) (lf 7449927727) (lf 10939924496))) (node (node (node (lf 1155205) (lf 125356405981236) (lf 1155205) (lf 1155205)) (lf 12819226791) (lf 119311441748119) (lf 210014909087838)) (node (node (lf 1812127763) (lf 15772450916) (lf 1812127763) (lf 1812127763)) (lf 4228341787) (lf 6510338135) (lf 3424565)) (node (lf 855771900466610318) (lf 6778560517) (lf 136905372803301) (lf 3391845)) (node (lf 100616656707719) (lf 7449862223) (lf 132506789224625) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 131953610063926) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 16711885013) (lf 3227907)) (node (node (lf 12147990661) (lf 138554572243056) (lf 12147990661) (lf 12147990661)) (lf 4094009373) (lf 53332689952801) (lf 3473729)) (node (lf 15100813457) (lf 56630687883271) (lf 2056427) (lf 3342703)) (node (lf 792726454291169416) (lf 6510223437) (lf 2023635) (lf 11274616867))) (node (node (node (lf 11342585993) (lf 16107044931) (lf 11342585993) (lf 11342585993)) (lf 12550840499) (lf 53332555767885) (lf 3490065)) (node (lf 14429642887) (lf 4228309039) (lf 141302345441489) (lf 3293515)) (node (lf 55528357437477) (lf 1794253) (lf 139104396091565) (lf 3375485)) (node (lf 1532067) (lf 132506252353681) (lf 1153058410315186392) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 11275124776) (lf 1204359) (lf 1204359)) (lf 1433647) (lf 1531274456545771588) (lf 1711436585126035516)) (node (node (lf 18143082831881) (lf 131955757547606) (lf 18143082831881) (lf 18143082831881)) (lf 11437260579116744491030) (lf 123709890928797) (lf 3424553)) (node (lf 51129505521691) (lf 581699) (lf 1062977070778040516) (lf 3211615)) (node (lf 1368103) (lf 15906480325) (lf 1974385) (lf 9664225296))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 9076798002144061571222) (lf 1720442135247568958)) (node (node (lf 1728659) (lf 876646) (lf 1728659) (lf 1728659)) (lf 12685107379) (lf 12913153249393756520526) (lf 3359031)) (node (lf 999903581216882830) (lf 125908377247941) (lf 136355549880548) (lf 3539301)) (node (lf 819750800901554310) (lf 14966989007) (lf 9445818464107209818288) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 14228676692) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 6376104027) (lf 3326211)) (node (lf 47832446984211) (lf 68723570810925) (lf 1585320401457250336) (lf 3178821)) (node (lf 15100813457) (lf 117661100425350) (lf 62129722662957) (lf 3457393)) (node (lf 1044931881915957384) (lf 53331750395921) (lf 2056371) (lf 12214255651))) (node (node (node (lf 9887797121271134789636) (lf 16912449603) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 53332555702301) (lf 3293463)) (node (lf 12282159239) (lf 4228309039) (lf 9445746397716005126304) (lf 3178833)) (node (lf 55528894341157) (lf 1925327) (lf 130307497500845) (lf 3473789)) (node (lf 4094042157) (lf 1728595) (lf 140754200363224) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 16644374568) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 990910679573217476) (lf 141304224522429)) (node (node (lf 82209907429036952849072136) (lf 15033221216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1107989974220161190) (lf 139103053717709) (lf 3162411)) (node (lf 10478164998020239958028) (lf 1630403) (lf 1062977070777794724) (lf 3440993)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 1657386792662171728) (lf 123154966773776))) (node (node (node (lf 1543626759) (lf 13087719478) (lf 1543626759) (lf 1543626759)) (lf 7583703087) (lf 123709622509781) (lf 141303956250849)) (node (node (lf 1745043) (lf 16912449638) (lf 1745043) (lf 1745043)) (lf 1548349) (lf 15101321431) (lf 3506487)) (node (lf 6509830173) (lf 1026937276495052932) (lf 1925227) (lf 3457383)) (node (lf 10920688686960707141640) (lf 13893165199) (lf 1007699) (lf 123155772080156))) (node (node (node (lf 2751537157) (lf 15033983072) (lf 2751537157) (lf 2751537157)) (lf 1080961229026328720) (lf 9224371956933029675162) (lf 3482023)) (node (lf 1252047979033059334) (lf 139100905971885) (lf 123710025212065) (lf 3424585)) (node (lf 417827) (lf 180325276237892) (lf 68726792429613) (lf 3359091)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 1126035161941164210) (lf 1597603))) (node (node (node (lf 112711552868493) (lf 125358553464916) (lf 112711552868493) (lf 112711552868493)) (lf 169328347856932) (lf 68725718556701) (lf 3522845)) (node (lf 1777815) (lf 4228358193) (lf 6913040483) (lf 3473749)) (node (lf 88255274414894044026257412) (lf 1679437) (lf 9298226494919463764140) (lf 3383707)) (node (lf 3020201997) (lf 6107619411) (lf 8389615675) (lf 2031651)))) (node (node (node (node (lf 2483134469) (lf 13087703092) (lf 2483134469) (lf 2483134469)) (lf 7449468943) (lf 1540282755446358038) (lf 1153060609606779068)) (node (node (lf 7674638247921714299016) (lf 16644833376) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653868811560468630) (lf 1826911) (lf 3326251)) (node (lf 121508719730829) (lf 5704884293) (lf 1612349146651181094) (lf 3539297)) (node (lf 88858040197222780681601030) (lf 7449747535) (lf 1657386792527724592) (lf 131951059927056))) (node (node (node (lf 10134560903) (lf 125356540198966) (lf 10134560903) (lf 10134560903)) (lf 7583703081) (lf 15101272279) (lf 141303889133792)) (node (node (lf 1745053) (lf 2031851) (lf 1745053) (lf 1745053)) (lf 68723570860085) (lf 1008928926708973774) (lf 3350935)) (node (lf 10805813393) (lf 6912925767) (lf 1007723) (lf 3309933)) (node (lf 1333091880732491784) (lf 1712209) (lf 679987) (lf 15771861020))) (node (node (node (lf 92918464454791) (lf 1597542) (lf 92918464454791) (lf 92918464454791)) (lf 3557187603) (lf 53332555816989) (lf 3178761)) (node (lf 1237127) (lf 1135011022429847708) (lf 123710025113761) (lf 3162443)) (node (lf 1466531) (lf 180325276221448) (lf 139104396091621) (lf 3252619)) (node (lf 1925293) (lf 132505178595473) (lf 141303956300009) (lf 14362632278))) (node (node (node (lf 1216014781417381894) (lf 131955623329876) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 103366241173668) (lf 105181121517887267174711324) (lf 3178789)) (node (lf 118757994446984) (lf 1441185969645944864) (lf 59930162520101) (lf 3408215)) (node (lf 99517145063557) (lf 6241755205) (lf 62129856897071) (lf 3506559)) (node (lf 12685025453) (lf 14698602707) (lf 16980598971) (lf 98967321215016))))) (node (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 12684992653) (lf 1531274456545771588) (lf 1711436586065690684)) (node (node (lf 11745222791) (lf 14362132566) (lf 11745222791) (lf 11745222791)) (lf 1396149973036711958) (lf 139103053766813) (lf 3309863)) (node (lf 14698127515) (lf 175925887369248) (lf 1603340847750348836) (lf 3178845)) (node (lf 6641602578041397330052) (lf 14832771277) (lf 110620845065368920025317422) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 12080431156) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 118211661586583) (lf 210014909087806)) (node (node (lf 10109185075051814371347) (lf 131956697071716) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 8254906427) (lf 6510338127) (lf 3473717)) (node (lf 999887088542466190) (lf 55531042086981) (lf 132506789388457) (lf 3424613)) (node (lf 100617059360903) (lf 7449731087) (lf 9445818464107210014928) (lf 92369446043676))) (node (node (node (lf 11208417415) (lf 16644489270) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 16711950553) (lf 3252619)) (node (node (lf 14295670941) (lf 16913465468) (lf 14295670941) (lf 14295670941)) (lf 8389107757) (lf 1585320401457348688) (lf 3506497)) (node (lf 10805813393) (lf 118211393151111) (lf 1941613) (lf 3375473)) (node (lf 1044931881915957412) (lf 7583965261) (lf 2023603) (lf 11275624488))) (node (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (lf 12550856883) (lf 68725987057749) (lf 3522833)) (node (lf 14429905047) (lf 516151) (lf 9445746397716005191888) (lf 3342667)) (node (lf 29139809902597) (lf 1925325) (lf 132507057627309) (lf 3391869)) (node (lf 1925307) (lf 1080987069898670284) (lf 140754200477928) (lf 835619)))) (node (node (node (node (lf 1335431) (lf 11275165736) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 186923151433796) (lf 141304224768189)) (node (node (lf 26939175854089) (lf 16644751446) (lf 26939175854089) (lf 26939175854089)) (lf 105015642841255) (lf 139103322218701) (lf 3457321)) (node (lf 51131384602653) (lf 680003) (lf 1062977070778040484) (lf 3318163)) (node (lf 30239724216359) (lf 13758931085) (lf 62129856946257) (lf 13087408144))) (node (node (node (lf 1105927) (lf 16644472884) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 9076770979996205891734) (lf 141304224751857)) (node (node (lf 14161207443) (lf 1925222) (lf 14161207443) (lf 14161207443)) (lf 12685107355) (lf 123710025195735) (lf 3408183)) (node (lf 1318945) (lf 125908377182341) (lf 131957033566376) (lf 3359079)) (node (lf 1384489) (lf 16040730831) (lf 9445818464106941382832) (lf 13087506460))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 6376087635) (lf 3350935)) (node (lf 47832446984199) (lf 68723570810909) (lf 1585320401323032608) (lf 3227973)) (node (lf 1335331) (lf 5436399685) (lf 68727060930637) (lf 3482023)) (node (lf 1044931881915941000) (lf 7584096337) (lf 1859795) (lf 12215148598))) (node (node (node (lf 86321394720901) (lf 16913031292) (lf 86321394720901) (lf 86321394720901)) (lf 33538661834789) (lf 68725987057693) (lf 3326231)) (node (lf 14429642887) (lf 12819325111) (lf 9445746397715736690848) (lf 3375445)) (node (lf 55528894275589) (lf 1794243) (lf 139104127393965) (lf 3506557)) (node (lf 3288702989) (lf 5839167571) (lf 2056315) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 1761367) (lf 139104127525053)) (node (node (lf 82209907429036952849055752) (lf 15033262176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1107989974220161174) (lf 139103053717661) (lf 3195179)) (node (lf 10537361549) (lf 1728707) (lf 61029808365607) (lf 3473761)) (node (lf 56627600613383) (lf 1695823) (lf 1657386792662171696) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 116560447045686) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 136903762043093) (lf 141304157634800)) (node (node (lf 12147990675) (lf 16107044971) (lf 12147990675) (lf 12147990675)) (lf 4094124085) (lf 15101321423) (lf 3522871)) (node (lf 6509830161) (lf 1630279) (lf 893035) (lf 3506535)) (node (lf 1333091880732508196) (lf 16040845519) (lf 1007667) (lf 125354795368476))) (node (node (node (lf 2751602697) (lf 15301640259) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 1810525) (lf 3514795)) (node (lf 1237139) (lf 139100905971869) (lf 123710025179345) (lf 3457353)) (node (lf 811043) (lf 1477224662940811272) (lf 110016382146554406048989228) (lf 3391859)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 16712130775) (lf 14227767331))) (node (node (node (lf 112710479093893) (lf 14227914836) (lf 112710479093893) (lf 112710479093893)) (lf 1387141674136125476) (lf 68725718491165) (lf 3178785)) (node (lf 14563860617) (lf 4228358177) (lf 106993846205060452603936802) (lf 3490133)) (node (lf 99517413531813) (lf 6241787981) (lf 1957999) (lf 3408255)) (node (lf 7315234853) (lf 5839151123) (lf 1007707) (lf 2031779)))) (node (node (node (node (lf 4630814725) (lf 116560312827956) (lf 4630814725) (lf 4630814725)) (lf 91277957943850287122137102) (lf 1540278906820018198) (lf 1139548160517701820)) (node (node (lf 7674638256168252850316) (lf 138553498501216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1531963) (lf 53332690034775) (lf 3457327)) (node (lf 8117414157133615939724) (lf 6778626117) (lf 13208364209366475784230) (lf 3228003)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 132507057856721) (lf 16644177936))) (node (node (node (lf 11208302727) (lf 12214648886) (lf 11208302727) (lf 11208302727)) (lf 62125695639569) (lf 16711885015) (lf 3162371)) (node (node (lf 1482885) (lf 16912449643) (lf 1482885) (lf 1482885)) (lf 4094074925) (lf 1843297) (lf 3375425)) (node (lf 15100813469) (lf 5839052807) (lf 1941739) (lf 3342701)) (node (lf 97318121824421) (lf 6510223439) (lf 1666398938913718322) (lf 131951865233436))) (node (node (node (lf 11342520455) (lf 1925187) (lf 11342520455) (lf 11342520455)) (lf 3959873587) (lf 68725718605909) (lf 3178765)) (node (lf 1499287) (lf 1564735) (lf 141302345490593) (lf 3195211)) (node (lf 1859747) (lf 12175328519692063703106) (lf 132507057823949) (lf 3449251)) (node (lf 1433763) (lf 132506252353741) (lf 141303956299993) (lf 15033172003))) (node (node (node (lf 1216014783430647814) (lf 16644735060) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1499191) (lf 123709890978005) (lf 3227941)) (node (lf 1270064574820999186) (lf 175926021685296) (lf 59930162274341) (lf 3424599)) (node (lf 125906229469349) (lf 7315497029) (lf 7584211023) (lf 3539327)) (node (lf 15906250925) (lf 14430134419) (lf 1135045110511911098) (lf 100066832859176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x106a464c33d0835 0xa6a465c3430946 0xa5a149c2930b8e 0x17c4314429b84c6) (w 0x233e1f7841c919b 0x234630285b5080d 0x1c92469c5b50c51 0x235e3a488d58ed2)) (q (w 0x1b4446cc7750df5 0x14842dd828891b7 0x195432b87350d6a 0x65421087010e06) (w 0x1dd43564655867a 0x23763b487668d5b 0x238630288df8e26 0x754176818f0509))) (q (q (w 0x191c33e869902e6 0x1431f86450c82 0x23962bc862691c7 0x10542ae802b0665) (w 0xfee1fd85fb0c32 0x239e31485b7050d 0x194c32b87790d6a 0x2052474c6ff0e06)) (q (w 0x16c02f879f0476 0x12dc258837291d7 0x23be1f7840891db 0x1d94478c7750ee5) (w 0x35c06e801691e7 0x10ac2e2843091eb 0x10c646e87488857 0x42247bc5950c0a)))) (q (q (q (w 0x209247cc26904ce 0x23ee41688310aba 0x3f247ec5c10c31 0x13d428d48ff8286) (w 0x1bec3ba86ee9203 0x24163b486c09207 0x1c42483c7630dbd 0x242e3b989098eea)) (q (w 0x240c205490d899a 0x196c3aa85be921f 0x24463af86a48eab 0x244e39a874f0e01) (w 0x141248ac6ad0d41 0x1da437849178b72 0x1bea48dc7131233 0x247620d89099212))) (q (q (w 0x1b1c48fc71b0e31 0xc0c491c4cd1243 0x249e48286a2924b 0x9d2494c91f0995) (w 0x1bca495c6510d46 0x12d4216492d8ebe 0x106c2da8624925f 0x5fc45281e89263)) (q (w 0x18a2499c15902ee 0x1dd435f493585ce 0x24e63ba8764926f 0x1afa49dc66b01a1) (w 0xc14142893d8d5a 0x1ea406187b0927f 0x250e09d81269283 0x1ff24a2c5b70c49))))) (q (q (q (q (w 0x252640289478186 0x1cbc4a5c7750e8d 0x21fa4a7c59b129b 0x18824a8c82f0186) (w 0x192c33649538aba 0x19b632b86728c97 0x19ce44080c31061 0x255641680c310f9)) (q (w 0xd7c34d870f0dc9 0x175c2f4495783aa 0x256e0d2829892b3 0x24c24aec5d90bd1) (w 0x18721d1c3a3074e 0x193c34e43a7856a 0x234c20d469d83aa 0x257e0d282929263))) (q (q (w 0x7a24b0c5bb0a09 0x2f440f49638bfa 0x25064a089658176 0x19ba4b3c9210609) (w 0x7ec0f4466f8c9e 0x25ae3b486a292d3 0x21ae3fb886b002d 0x12644b6c5630c41)) (q (w 0x1bdc38d86a892df 0x25ce205827512e3 0x1d3c37a497584b2 0x102c4bcc72912ef) (w 0x246c267497b8a0a 0x24de49b877292fb 0x103a4bfc927060d 0x1c6c37b497d92fa)))) (q (q (q (w 0x260e4b8840a9303 0x18724c2c5d3085d 0x56c0e5498789be 0x151c310498982b2) (w 0x263625a842a9317 0x1c8c4c7c7750e5d 0x264e2fb86289323 0x26562e285d30531)) (q (w 0xa624cbc48f09cd 0x16f4205499984ae 0x1a6e34d81d49337 0x166c4a5c94b0ee5) (w 0x189a4cfc62b133b 0x92c2d849a19296 0x24dc47249a38aca 0x269e469841c934b))) (q (q (w 0x3843ee885111e9 0x26ae23781149353 0x23d642687d911e9 0x1f3c4d6c5db0531) (w 0xc024d7c15b02ba 0x24443b549b1927a 0x26ce3af876a9223 0x9e4488c9110c11)) (q (w 0x8f44bf8278936b 0x11bc30449b782d2 0x26ee2f886089373 0x182414286ad0ec9) (w 0x24d24dec5f105ce 0xb9c14249bf893a 0xb9c4d882849383 0x241648287669387)))))) (q (q (q (q (q (w 0x1da434549c58602 0x1d7c36149c78d46 0xe342b949c98d1a 0x244648882709397) (w 0x270a4e6c2cf08de 0x9ca4e7c2c1026a 0x241c3a049d18b7a 0x24c23a0c58706be)) (q (w 0x194c32b87790e06 0x129414286b10d6a 0x1d7c37f493185ce 0x106c4eac77913a7) (w 0x16dc2de893513af 0x1b52498c4a51262 0x276e38a89d98ebe 0x277e26689dd86b6))) (q (q (w 0x1ac63bc875f0d61 0x19124f0c629050a 0x1434c89e38eba 0x1444102857293cb) (w 0x8140e749e78a1a 0x27ae16a81e893d3 0x27aa346c75f0d19 0x278c37049eb85a2)) (q (w 0x13324f1c35f000a 0x238426349ed923e 0x19443b3860891c3 0x27c646f860893df) (w 0x96413849f3899e 0x27de3ae86e093eb 0x106a4fcc5b30a05 0x1da436949fb894a)))) (q (q (q (w 0x121c22a49fd8de2 0x15a42874455820e 0x28062dd828493ff 0x7a2501c2590509) (w 0x141216cc2d305b2 0x242c3144a0582d2 0x49c15882f2940f 0x193c3264a098256)) (q (w 0x7fc2d089ca8c9b 0x5fc28781cf0a22 0x101c2dc85008b43 0x193e32886f10e4a) (w 0x1ad4392c71b0e05 0x282e0b481b69397 0x2332506c26703d1 0x1de4264860905ee))) (q (q (w 0x196c32987110eca 0xfbc20d86fb0dfe 0x280a32dc4670be2 0x11a42044a0f85ce) (w 0x132449083009423 0x247648e84c89427 0x182250ac3ef0835 0x249c1804a17938a)) (q (w 0x133a50dc2731433 0x27c42644a1d879e 0x288621b85e4943f 0xc1c511c9050c0d) (w 0x8f40dd4a258586 0x28a64e58288944f 0xb0c515c5510c0d 0x28be38d86d8945b))))) (q (q (q (q (w 0x28c60dd835b0d22 0x270a519c4b90859 0xf542664a3584b2 0x28e6190840e946f) (w 0x1daa51dc321080d 0x18142078a3d925a 0x143c28885470636 0x18242da8408947f)) (q (w 0x195c3b586f71483 0x195e35286a90ca6 0x191632386450009 0x16f432986f30811) (w 0x195c30482730ed6 0x102448189fa8c8f 0xfa42d346a587de 0x16bc1c4857487d3))) (q (q (w 0x41409445758b52 0x196e252865a8de7 0x209237bc0cb0515 0xc8441e4a438642) (w 0x291e1bf8604948b 0x1c5432986d506a9 0x98c13e4a49899e 0x1a4e32c86929497)) (q (w 0xd6a35bc6590d6d 0x41408f4a4d879e 0x1aae32c86aa949f 0x292a4f2c9e503a9) (w 0x276c2674a518306 0x294e32b827293b7 0xf3c1aa4a558b6e 0x1a6634c81d494af)))) (q (q (q (w 0x140252cca3d0811 0x1b841af4a5b8b66 0x2976482860c8dc3 0x1d3252fc5b50c11) (w 0x298638b874d8e9e 0x2922531c4cf0b3a 0xd52532c3cf0642 0x11a44be4a678642)) (q (w 0x29ae1e7897c94d3 0x282a536c8d50da5 0x23543454a6f847a 0x167432c875294e3) (w 0x1d3c36b46598d92 0x29d64fe840a94e7 0x29de32886f1081d 0x15ac2874a798636))) (q (q (w 0x29f62db862894f7 0x1253fc465080d 0x102231fc6410c7e 0xc1a320c6510de2) (w 0x1d3c3474a818d82 0x2a0e23484c88d1f 0x2872542ca29083d 0x129448e4a1d8e26)) (q (w 0x2a261f789fa950f 0x24d2545c4690f55 0x194e37f86530ef2 0x285a37fc7110991) (w 0x181a546c5f105ce 0x26c45014a8f8586 0x2a4624e842c9363 0x9cc549c5b70c11))))))) (q (q (q (q (q (q (w 0x19443518767152b 0x1a8e16189b08ca3 0x27a3b3c9090999 0x129440349b1849a) (w 0x2a662db8272952f 0x2a563b786a91529 0xf9a54dc4450bd5 0x51c04c80a100e6)) (q (w 0x2a7649084ce87cf 0x1a9254fc7750da1 0x10fc2f54aa188d2 0x2a963ba86889547) (w 0x16ba553c0650141 0xecc0954aa98c5e 0x2ab60a080fc9557 0x9c2529c2cf14a5))) (q (q (w 0x15243024a199432 0x2ac61fc842c955f 0x1c6c1e88719099d 0x8ec18386c70e33) (w 0x2ad648484c69567 0x241e1af89070e19 0xc1a55bc2410605 0x272c20f4ab98476)) (q (w 0x93c553428d851a 0x2be05784009397 0x2a9e312894b0b2d 0xa5a55dc5810462) (w 0x17c449a4abd81be 0x1792560c4a5157f 0x111c2f54ac3888a 0x2b1e1d584e8958b)))) (q (q (q (w 0x101a564c5470b2d 0x11d45294acb947a 0x2b363ba872294a7 0x191a567c12f0601) (w 0x140a568c2cf08ea 0x2b5613a8ad38b76 0x11d44778a3d0c11 0x10dc2f54ad7859e)) (q (w 0x26864d0859695b3 0x2b6e28d85b30c59 0x150c43180af0ba9 0x146a057c54506e2) (w 0x11d44774add8b72 0x186c285827c95bf 0x17b42f485c10b8e 0x256621d895895c3))) (q (q (w 0x282571c45709d9 0x15e43124ae58106 0x2ba623a840895cf 0x18923b9cacd0ee5) (w 0x1d7c3bc499d933a 0x2bb622085e895d7 0x1c9a577c9fd06b9 0x2bc630389b39366)) (q (w 0x10a2579c0291495 0x102a57ac3fd095e 0x21aa48bc321122e 0x136c2174af781d6) (w 0x240c20444db8866 0x1c6c39b4af9919e 0x181c49c872e95f7 0x24e627a85490a3a))))) (q (q (q (q (w 0x11d457eca590c11 0x107a580c5f115ff 0x2c162918b039226 0x148436ccafb0db1) (w 0x9940c4827c95f7 0x1da43984b0783b6 0x12402582989613 0x160c2c289569617)) (q (w 0x2c3e2dc8520961b 0x1d2a588c8db06b1 0x1ccc2cb8b138ebe 0xa5c11281aa962b) (w 0x255a58bc5d3132a 0x154417582ed0952 0x189c312839b06f2 0x1d1c3bc859b0b2e))) (q (q (w 0x1cbc39987750ebe 0x15e42f881950a46 0x2c6e3a3859a9633 0x3f258acb150a39) (w 0x15e449c4b1d807e 0x152458a49398be2 0x165a58ac4f50af2 0x1cdc2904b1f91ae)) (q (w 0x1c0e38185bb0e36 0xa32590c5b30a35 0x182a146c41f0e06 0x2c8e2068703947a) (w 0x1402393c75f0e4d 0x2bac3994b2592f2 0x26762f8899c95d7 0x23b640e882b11d9)))) (q (q (q (w 0x1cd2593c27b0a25 0x2c2437847358e9e 0xfbc521840a8de3 0x2ca61ec84ee9613) (w 0x26ba595c4b509dd 0x12cc2774b2d81ce 0x12442784b2f87b2 0x2a96552872e9663)) (q (w 0xa62599c5490c0d 0x1ca259ac18d0196 0x8407e47298e9e 0x1b5658986d4966f) (w 0x15c1e9835d0b3a 0x2ce6587841e9627 0x21da59dc55d0c35 0x221a59ec87d0af2))) (q (q (w 0x223259fc87707de 0x2b3437d4b41867a 0xc8420f85050df7 0x25a2566c4f5067a) (w 0x174413e49698446 0xe4e1c9807a9687 0x101a326c64d0009 0xd7236bc6d712ee)) (q (w 0xcf4146497780ae 0x2d1e041812a968b 0xa625a4c4750c11 0x2d2e131829b044a) (w 0x7a25a6c9370c55 0x2d3e2e085fd1696 0x15e42cd86d506b5 0x13d428e46d587a6)))))) (q (q (q (q (q (w 0x2d4e53a835896a3 0x6345aac2df0525 0x2d662bc859696af 0x1e725adc4df01f9) (w 0x1b225aec23d0476 0x2d7e18186c98d96 0xbc414982270255 0x2d8e110829296c3)) (q (w 0x28a5b2c3d30b39 0x13d42904b6787ca 0x185c2d64b69867a 0x2db62f7861e96d7) (w 0x2c162bc833d1609 0x2dbe3d0823f1189 0xd625b8c0ad0ba9 0x2da4190872f153e))) (q (q (w 0x2a7e02382948e5f 0x1cca5b9caeb0c55 0x127427547338ebe 0x2be61f78af896eb) (w 0x189a5bbc1ff0a1d 0xb243d54b798be2 0xb243dc4b7b9092 0x27dc3674b7d916a)) (q (w 0x1b2418246cf86be 0x2dfe2e4851293ef 0xc844554b818c32 0x9c10181889707) (w 0x56c0d4402782b2 0x9ae0ae826a8353 0x162a2ffc5450bfd 0xc541a4458b8a82)))) (q (q (q (w 0xd2e18a834a8693 0x100227cc31909f1 0xc4c1984401862e 0xcce18983328663) (w 0x6b219ac3130669 0x56c0d541ad82b6 0xd3618a834c8357 0x15ca2b8c53f0ae1)) (q (w 0x5640c445738a7e 0x61e0ac81868313 0xa6a0c5c1590315 0x175c5104b858bb2) (w 0x2e1e2ec85e69443 0x25a256cc5d715b1 0x14dc2ad496982b2 0x156629b85588ab7))) (q (q (w 0x6722abc5370aad 0x54c0cf419d82a6 0xcae185832a833f 0x161a0b8c15102e1) (w 0x14ec27b45878a72 0x5ce0a8817289ef 0x2af20bac15102e9 0x7945834abd8bb2)) (q (w 0x2c5e2e28b16960f 0xe8a1fdc36f07f5 0x8fc58943a38956 0x2c3629c8b0c847f) (w 0x12471c15111c5 0x190c00246498c92 0x29e33480a6800b 0x752321c69503a9))))) (q (q (q (q (w 0x1a7c10f41d58d2e 0x19a635c82a8843f 0xd7a154c6bb0551 0x1b7c1af46958dba) (w 0x1a7e371835e8d2f 0xd7a35cc6e506bd 0x1ba41d4435f8dce 0xea637583a88d77)) (q (w 0x13da36ec71f09ed 0x1d5c2df44f78e42 0x1b8e3ac85be8dbf 0x29a2dfc75b0b7d) (w 0x1dd433440a78eea 0x1aee3ba86ba8cd3 0x1b7a154c7690551 0x1d3c10f46df8ed2))) (q (q (w 0x1b8e3af86e2843f 0xea2332c71b0cc9 0x1b2c33a43a98e36 0x199e36586668ceb) (w 0x1a52321c7610c85 0x1d8c00246958ec2 0x7563b181d4800b 0x19fa34bc7630d2d)) (q (w 0x1d74342467f8eba 0x1b2e3ae86dc8d0b 0x19ea34fc7430d3d 0x1c3c385467b8e1e) (w 0x192638786488dbb 0x19c235cc70f0d71 0x218c00b46718d7a 0xda61b480168d7b)))) (q (q (q (w 0x5a18bc317002d 0x1f4400b43138626 0x1b9e43080168dcb 0x5a184c309002d) (w 0xc6400b4315862a 0xd8e1b180168633 0x5a1b7c36f002d 0x216400b46e99006)) (q (w 0x1c2e42680168dd7 0x5a387c86f002d 0x214400b471b90ce 0x1c8641a80168e3f) (w 0x5a3a1c85d002d 0x207400b474f90aa 0x1d663c780168eaf 0xdca00bc7af002d))) (q (q (w 0x1f541b94015802a 0x2e00583728eb7 0x1d6a008c01106e5 0x1fbc35e43738fde) (w 0x13e60af84f88d7b 0x1b9a372c14f0dc9 0x1f4c18446e78fda 0xc660af83188613)) (q (w 0x1b2a27bc15709ed 0x1f1c37446cb82ae 0x1bae3f286ea8dd3 0x1c3a385c7d90e15) (w 0x1fcc38d470f8ff6 0x1c7e3ee871e8e37 0x1d0a390c7cf0e41 0x1f843a747438fd2)))))))) (q (q (q (q (q (q (q (w 0x1d5e3e587568e9f 0x5a3acc7850eb1 0xd941fd40178f4a 0x168629485a087f7) (w 0x9c23adc16915a9 0x1f0a3aec16912c2 0x27923afc2c10586 0x59c3b0c25d04b6)) (q (w 0x1d723b1c27904e6 0x21aa3aec96b11aa 0x22f40058011002a 0x38c06c886a8ed3) (w 0x1c9c56982708eeb 0x181c3b8876b0d56 0xa1a3c2c1690a92 0x82430e478f8d6e))) (q (q (w 0x88c12a47a58ae2 0x1f460fd818a8f5f 0x2d43eac0c10dd1 0x9042a48b648fdf) (w 0x7c41bf89569007 0x207628185050a6e 0x209a41ac33d104d 0x1ea2426c82d0af2)) (q (w 0x1862428c2c30592 0xf6427347a58f4a 0x216647488ce90ab 0x217607180d90ead) (w 0x16cc35387290a05 0x15240b4878504e2 0x218e4bf827090c3 0x1e163c285b710c1)))) (q (q (q (w 0x262430c5f91269 0x9f2115c2230456 0x2c1c13288678052 0xfcc1f889e290df) (w 0x25fe1e7835c92c3 0x15c24f1c9db06b9 0x187413e8391040a 0x15c62e085c70c36)) (q (w 0x25ac48c899b04e5 0x18740ff89629337 0x295432349638c42 0x175c21b85e88c8f) (w 0x6440cb89e494ab 0xa4102818893cb 0x188430e85cd04fa 0x2b560c681b695a7))) (q (q (w 0xd7a4c9c4a11325 0x3fa583c3c30796 0x173430f40a5814a 0x2c4e2e5842e81ff) (w 0xc1a5b2c19516a1 0x14e42cb4b89847a 0x5440db4b8b8a6e 0xff422a4b8d82a6)) (q (w 0x156a22ac5fb0972 0x13225c7c6b90e7a 0x12844c98b919216 0x9841434b9388b2) (w 0x2e5e22c8406972b 0x11645ccc4a10991 0x23c446984089737 0x132438987111232))))) (q (q (q (q (w 0x2e7e2fe861c973b 0x2d425ccc45d1731 0x6542904ba18af2 0x12ec25c87689747) (w 0x2e9e2bc851a974b 0x1b241834ba989ea 0x2eb62db82849757 0x2625d7c1930511)) (q (w 0x239a5d8c08100e2 0x1c7438886b711e2 0x2ece2a4850091cf 0xc2c188885710da) (w 0x14f430388be976b 0x17c45994bb78a6e 0x2eee29e86049773 0x21aa5dec5f50c11))) (q (q (w 0x2bda5dfc0e901de 0x84c3134af781e6 0xc2c20342138422 0x1cec2ac4bc1861e) (w 0x7c45e1c5370d2a 0x1bb634a86ec978b 0x27aa2acc1f10ab1 0x8a60ad85410452)) (q (w 0x2eea5e3c5bb0a41 0x7b43064bbb8a6e 0x2ef615d8bbc83db 0x146a01cc0390a41) (w 0xe25e4c39f074a 0x13d42804039806e 0x156434e873e9797 0x14e431245598a6e)))) (q (q (q (w 0x17e43144bcd8a7a 0xe042804bcf85c6 0x2f4e27a803897a3 0x129c266839d0c49) (w 0x2f5e171830097ab 0x1baa5ecc5650311 0x2f6e00580150022 0x2f520f6c1f103d9)) (q (w 0xb7c3144bd58b66 0x2f7e078829c97bb 0xcdc5f0c49d0855 0x14dc29d850097c7) (w 0x2f9e2fc862697cb 0x27e04283dd013d 0x2fa635c873d0aad 0x1a6a5ebc2bb17ad))) (q (q (w 0x1c7a5f5c22f046e 0x222c00a800b0022 0x2fbe4e481ba97db 0x2bdc2164bf1860a) (w 0x27742674af78bb6 0x2f3e5e7895693bb 0xc125f9c2ef03d1 0x121c3b44b4d969a)) (q (w 0x2a940dd4bf58932 0x2fe62fd876897ef 0x10aa4d9c9b30a01 0x27144dd4bfb866e) (w 0x2ff62fe861a938b 0x6225c8cb911199 0x287a5ffca4b15e6 0x11bc50f4c018be2)))))) (q (q (q (q (q (w 0x301635b87389807 0x285e23782c9142d 0x1ae2511ca230601 0x102a603c4a70942) (w 0xfc45cb4c099232 0x6ec4e482fc972f 0x302e3aa86ee9393 0x1482490c9210991)) (q (w 0x2fde27a819517ee 0x1322606c18d0531 0x119c4244c0f88de 0x119c2a4864e9823) (w 0x1afc35682869827 0x154452e8306982b 0x24141834a5d858e 0x306648d840e982f))) (q (q (w 0x2fc227cc54309f1 0x26bc58b4bf1832a 0x1022213c27f084e 0x306e26489af9236) (w 0x26962f889a50609 0x140c5a881b10b2d 0x242c3124c1d8e9a 0x17c43124c1f8992)) (q (w 0x308e0fd80989843 0x9f2612c63b0bd1 0x171c30d886717b2 0x154c2804bd98b82) (w 0xc2c1aa4c27863e 0x2f242664c29861a 0xb940cc82849793 0x30b60cd82889857)))) (q (q (q (w 0xe661ce83990a35 0xcdc1aa4bc99792 0x30c60fb8170985f 0x30ce2eb843f0bd1) (w 0x2a0a61ac3d10999 0x17c447b4a83826a 0x1b7c3bb48f78af2 0x15e42f88aa6986f)) (q (w 0x30e631885e8954f 0x30ee3bb88dd1665 0x26862a485f11341 0x186226ac4d5130d) (w 0x10042ea49878c66 0x30fe01f86e8987b 0x310622385d91871 0x18aa621c55d0c31))) (q (q (w 0x16e45914c458efa 0x16d43054b238b66 0x1ca44c0876d081a 0x189a305c5010e56) (w 0x17c42bc852316ae 0xcf436a4c47867a 0x10f4070892e8dab 0x312619e89de925f)) (q (w 0x1832625c8df0995 0x26ce16185491366 0x313626489090839 0xa4a627c33d1239) (w 0x10bc216804b0242 0x39c2164c5187f2 0x17c44f7877698a7 0x11bc16788cd18ab))))) (q (q (q (q (w 0x316631785e898af 0x316e0738995085d 0x30fe59b8c3f01f9 0x317621683b30695) (w 0x175c1ff8c5f885e 0x318e06e80fc98c3 0x146a632c05b0282 0x18aa633c57b0676)) (q (w 0x2cc3744c698af2 0x166c53084ce98d7 0x31be07280fc98db 0x255a5eccbd90ae1) (w 0x18a41d085810bf2 0x2364478841b0c56 0x31ce4a6852298e3 0x1ba2587cb0f1191))) (q (q (w 0x311263ac0b10172 0x311646485790e4a 0x28ea63bc2f11579 0x196a63cc8c91206) (w 0x14942f34c7b867a 0x31fe1fc842e98fb 0x98c2ec8a9f1709 0x31f63178c7c953f)) (q (w 0x1082640c98f16d1 0x11c0d54c83867a 0x321e0c68292990b 0x2f0a503ca070991) (w 0xe8c35d4c8983ee 0x23c446c857f0672 0x1aee489851a8747 0x322e2ae88fd18f9)))) (q (q (q (w 0x14825d9c4f51765 0x32c0c684211226 0x1652646c297052a 0xc844bd4c8f9296) (w 0x122c3104c9189ea 0xa4c021812a9927 0x325e5758626992b 0x2c1264ccb250815)) (q (w 0x3cc63f4c9b87de 0x327e27a8502993b 0x7b616381ed060d 0x113e226844f0811) (w 0x1e12650c25904e5 0x38421647858586 0x32962338bc09947 0x23a625282e711d1))) (q (q (w 0x14ac42d8ba31001 0xc341aa83cf10ca 0x1cd453983110616 0x32a646c89fa994f) (w 0x2a1a655c14309d5 0x32be2348cad826a 0x2f02541c4a51505 0x25c41394bc188ea)) (q (w 0x32ce05f83089963 0x295e185830d14ad 0x13b265ac14509d1 0x271265bc63307ca) (w 0x1aa65cc2c908ea 0x22c095406b8cbe 0x32ee52b88648117 0xd52563c4b3158d))))))) (q (q (q (q (q (q (w 0xc2265ec4ed077a 0xf6465fc0150016 0x1ee0eb807a9983 0xec627783b10255) (w 0x330e188830b1409 0x2e8a662c205030d 0x3302663c311061a 0x12dc0454cc187be)) (q (w 0x332624b861e8117 0x9ca3c7c78f0e09 0x23645444ccb8d56 0x329c37a4ccd8dde) (w 0x215c2928cba999f 0x1bd453987291986 0x32ee185830f080e 0x1cb2668c6ef0815))) (q (q (w 0xecc2174cd38d56 0x10dc2164cd5885a 0x1a841394cd78bae 0x1dcc2804cd98eaa) (w 0x1a9c39485048ee7 0x305660a830099b7 0x295a66ec43f0855 0x8ec1824cdf94e6)) (q (w 0x330642f8cc099c3 0x15e44728aeb0a35 0x216c671c311061a 0x189a672c86d0be2) (w 0x1aac13a4ce785ce 0x10a4024842c99d3 0x333e6678ca499d7 0x33b607783470855)))) (q (q (q (w 0x175c1fc843719d5 0x33c62eb8aa299df 0x338a679cb730a35 0x18d42f24ce385ce) (w 0x143a67ac5d70876 0xcc42884cf78aba 0x11c21749ff93fe 0x33ee0a484ea99f3)) (q (w 0x235e28088d70b29 0xa1a652c9031949 0x33fe12c8cfd85ce 0x338a652cca510d9) (w 0x18d443688650be2 0x14942f64ce38c62 0x340e35b89c09a03 0x6544984d058e72))) (q (q (w 0xc3c18689fa9a0f 0x219412785ae9a13 0xf441e785770f1a 0xc341aa851b077a) (w 0x2b022d7c3110616 0x18bc43689fb13aa 0x1b42685c30f061a 0xc341e783551952)) (q (w 0x131a686c30b061e 0x172c6754d0f877a 0x96436f4d118b82 0x33060088cc09a27) (w 0x32fa68ac14309e1 0x15745fe4cbf8022 0xf6442f8cc097fb 0x217c65f4cc1870e))))) (q (q (q (q (w 0x32fc25b84ee997f 0x32c42054cc19982 0x12bc2598cbe9963 0x346636f86ae9a2f) (w 0xe2420a85cb0c31 0x338c42d4d1b870a 0x347e0a184ee9a3b 0x240c5e04d219a3a)) (q (w 0x1eb44ac884f0836 0x1244269884b10da 0xc3c1868489091e 0x2192481cd21093a) (w 0x3454173863519ca 0x240c68a86311206 0x28ae1638a2a9207 0x2f06248813f09d1))) (q (q (w 0x20ca690ccc710b5 0x216a481c8691206 0x263c188830d174e 0x9041e9859a9a47) (w 0x349e0a6878d1a4b 0x13c422984b7197d 0x240c2bc8d2709de 0x114e42d8d230e8e)) (q (w 0x13bc27884b11981 0x240c22988650286 0x114e43488331a3a 0x240e419898f1a41) (w 0xef448186d11851 0x2d4184490388a6 0x14ac4324cbf8182 0x1cdc5178c289983)))) (q (q (q (w 0x15e4188830d0a36 0xef4691c85b1a3b 0x14ac2f6445388a6 0x240c400845310ca) (w 0x216c4198ce310d2 0x2764361445390d2 0x21a422384529207 0x338e11e859a88a7)) (q (w 0x1662694c2c30c19 0x337c38045998e9a 0x232446d8c2899bf 0x1eb2695c30f079e) (w 0xf3c6914d2d8176 0x18aa691c45310a6 0x24c44274d2f921a 0x114c429830d1866))) (q (q (w 0x2004419885b032a 0x34c669188650a56 0x212c42780e11561 0x2afc6678ac1093a) (w 0x34c431785dd10da 0x200469087350ef6 0x114c42988330a56 0x17aa667cd2310ca)) (q (w 0x34ce6678d318bae 0x20cc6998d0b109d 0x348c432845310a6 0x179a667cccf0bda) (w 0x219421f884f1a16 0x333c22988531a46 0x13046144d339066 0x1cdc4648a3b145e)))))) (q (q (q (q (q (w 0x216c42b86f50e02 0x34cc2928ca71a42 0x21942298853061e 0x213c222884b1a46) (w 0x329e4198ccf087e 0x329c400852b0bcd 0x219421f884f1a16 0x333c22988531a46)) (q (w 0x16bc4004ca79066 0x1c045398735198e 0x329c2f0885b13f6 0x333c21f884f1a16) (w 0x214c419830f061a 0x114e691886508a6 0x16be1f180730145 0x16a22f0c2d712a5))) (q (q (w 0x16a2419c5b1075e 0x4d41804ca78b12 0x333e1a58428998f 0x28ca229c45310d1) (w 0x48407e4a3387fa 0x34861fe842c9a17 0x1432691c2690531 0x17aa662c511198a)) (q (w 0x114c4348d338bb2 0x34ae2528d2a9a6b 0x34de2298c4110a6 0xb3c364823d0605) (w 0x3f44368739025e 0xfc16f8d370a42 0x265414b884f031a 0xc4418685d307f2)))) (q (q (q (w 0x34e622980e30bb2 0x214c1e789db1851 0x138e22b812f09c6 0xf4c1ab8a2f1529) (w 0x3f4027805b0f1a 0x38c185830d09c6 0x3f2271c45708a6 0x176464e804118a2)) (q (w 0xb3c27149db81c6 0x276c4278d3710da 0x206c3d68d39082a 0x30406180bd0612) (w 0x114c2ec85e9016a 0x311a271c85b1002 0x114c377898f11e2 0x37c185830f0816))) (q (q (w 0x311e2298d3710da 0xb7c11e85791699 0x12c07e8293025e 0x12741d9834b0082) (w 0x216c400842f085a 0x33ca628c45301ce 0x10ac16f849d0af2 0x2c5c2e98b0b052e)) (q (w 0x311c42780e718a2 0x219442d84e31096 0xc342ec85250a52 0x34d422983110fa6) (w 0xef427644e390d2 0x213c66f89fa99e7 0xc34221843910a6 0x18cc4a94cdf861e))))) (q (q (q (q (w 0x34e62ed829c9a6b 0x176463e8ca51a11 0x34ac4324ca588a6 0x214c427884b194a) (w 0x21a4223843f088a 0x17a2271c4e310b6 0x102c4254ca5888a 0x1764185830f194a)) (q (w 0x95c6464d2b88a6 0x23342f882df0dbe 0x1df4695862f10da 0x12944fd86fd0e4a) (w 0xc44187830d0dde 0xc3465484530bb2 0x18bc2f34c8d861e 0x21a4646885a9953))) (q (q (w 0x1eb2686cd0d10ca 0x12c1a54d2b88d2 0x10b421783b31a77 0xa4c69ec2970ba6) (w 0x10fc22980e70bb6 0x3164233886c9a7f 0x32ee400852f1976 0x4bc05c8d2b12f9)) (q (w 0xc2443280fd079e 0x69429581c318c2 0x176c18585eb1976 0x21a421f845301ce) (w 0x34ae686884f09c6 0x39c0d28c611965 0x10aa659c43f08a6 0x342e585803f1a16)))) (q (q (q (w 0x10fc07385db0356 0x32cc6a0c225051e 0x34fc2298d2b1036 0x343442788691096) (w 0x21941e78d1c9967 0x206c65d852b10b6 0x32cc14c82630bd6 0x114c07385db1096)) (q (w 0x213c434843f09c6 0x276c65f4cb39a1a 0x213c434843f08a6 0x206a4edccb31a1a) (w 0x2ccc16182c91a5a 0x17c45da87290eda 0x215c2f4863510ca 0x21b422385d909c6))) (q (q (w 0x114c4ed88531882 0x2ed4660880089c7 0x6f24edc8571986 0x12c65f4cb38476) (w 0x33062e982969977 0x21a2661c48b0829 0x10462d44e389c6 0x27da686c5db007e)) (q (w 0xb7c67249f785be 0x3396229803f0526 0x23644fd814310a5 0x214a68ec30f061a) (w 0x30a4237858f1a4e 0x1b443a389bb0c0e 0x339407e8d1d0eca 0x300a614c5f10c02))))))))) (q (q (q (q (q (q (q (q (w 0x345c07e8853025e 0x176c2168d0d093a 0x21443d68c29109e 0x32fc06180bd0826) (w 0x17c4271832d08a6 0x176454d4c0399be 0x634290885a9853 0x213a66fc311061a)) (q (w 0x17c43aa4ce5885a 0x337c14c82571a2f 0x17645da8723131e 0x114c188830f10d2) (w 0x9e25dacc030c02 0x276c601c72d0d56 0x5a443485d91536 0x276e27d860108a6))) (q (q (w 0x34762ec852b1535 0x114c4ed880110d2 0x206a4edcbb510ca 0x2ac24edc9db0186) (w 0xb244a04ab18bb6 0x276c693c4030586 0x17642928a9a93b7 0xa5c12b82729a57)) (q (w 0x215c69588689a5b 0x114c5da886513b6 0x216c69b884e93b7 0x3164432804b085e) (w 0x138c01582690612 0x21b422985d90ba6 0x33925dac44513b6 0xf54492849d094a)))) (q (q (q (w 0xb7c632878d0482 0xb0409a8bb50526 0x2f440d83090f5a 0xac2e9826304d2) (w 0x2194620885309c6 0x114c2ec844518b2 0x337a3c6c9db10da 0xc344fd87010e6a)) (q (w 0x32ec2174925861e 0x214c492884f07f2 0x21b42ec84451882 0x2496229886913b6) (w 0x1764492878d0531 0x32fa3c6c45310d2 0x1e36229878d01c6 0x216c2928c4710c9))) (q (q (w 0x138c01583350bd6 0x114c2ec878d1096 0x3424492c853088e 0x295c646886493b7) (w 0x1c04539885b124a 0x342c14b492593b6 0x31442e98995162e 0x17ac292852910ca)) (q (w 0x39c21f802b066a 0x138c3e98925109e 0xcd622985d90f1a 0x3f2271c23b05f9) (w 0xcd4434478d825e 0xc441868ba6866b 0x2c00a870a924b 0x1c2a4edc87b0022))))) (q (q (q (q (w 0x1c2a52bc0b3017e 0x14945514ba78172 0x130c4f04bb58bb6 0xb9c2f889c3137a) (w 0x5fc132827c988f 0xcf40d9835898a3 0x11341af4c8d96d2 0xbb44ab4cbb8702)) (q (w 0x11042f24cbf85d6 0x3396016818699bf 0x3426287850d0402 0x342e23385f1183d) (w 0x187a158c2b10211 0x2c9e2e785cb164e 0x186410482ab03d1 0x1d8413942098c3a))) (q (q (w 0xac615881268ec3 0x26e62f882cf1371 0x34ae073843d0855 0x19fc0678baf02e5) (w 0x2ebe34d86990c92 0x1412498c33d1261 0x1a5c49d4d378642 0x350e35f82fe9a7f)) (q (w 0x2e32566c3ef1599 0xb2450f4b8d847a 0x3b43724d4588de 0xbc44f58af30152) (w 0x2dc2076c14f0fd6 0x7a437284f90566 0x1fac0a78177034a 0x1b9227cc5d904c6)))) (q (q (q (w 0xbc44f58af30166 0x1f6a372c14f0fd6 0x2dc621f8b9d094a 0x15e41ea894f16a1) (w 0x31943f8878316ba 0x4d42348b7118b2 0x310406187df0fae 0x1f9c16f81530f46)) (q (w 0x13e437287e30f8a 0x9f42ec80ed0532 0x1fac17889eb15e6 0x3b605d8263029e) (w 0x2fca27cc5790fcd 0x27ac13e80ed0306 0x98c3f5814f05e2 0x53e06f8b8481db))) (q (q (w 0x7f40e240ed81da 0x1e0e58185208dcb 0x54c3f5c33d0a41 0xb7c55e494f82ae) (w 0x147439a877b0c4e 0x2bce0ab81530af2 0x18d43f887e70be2 0x176413184470bd2)) (q (w 0x1f5a581c0ed0ff2 0x235428283210186 0x2e125b8c15702a2 0x10fc0738c5b1a82) (w 0x253c29087db066e 0x14943f18b710e62 0x54c57987f10a56 0x17c42ec826302ae)))))) (q (q (q (q (q (w 0x2bce3f380ed0ff2 0x10fc3eb8c7b0fb5 0x1f9c57985eb1536 0x1f7c07687f90bb2) (w 0x39c21740ed9606 0x55c0a88d3695e7 0x2fce07882989607 0x282581cb030fc5)) (q (w 0x1fd26a0c3e5029a 0x18c461940ed81da 0x1f9c682894e9a8f 0x1c126a4c15502a6) (w 0x35243e64d4b9a06 0x30cc3ed4d4981da 0x353e3fa8d491a9b 0x1fc25c6cb8d0fe1))) (q (q (w 0x14742bc87f50c5e 0x54c4e086b30e6a 0x1f343f3815702aa 0x14726a7cd4f01da) (w 0x1ac43134b7396e6 0x17c44e082e71aa3 0x3b43e6815502a6 0x166a6a9cd4f0ff2)) (q (w 0xe341984d55879e 0x14945b887e29aaf 0x175c2f485eb0c76 0x1abc21f84bf1a9e) (w 0x55407687cd1382 0x13e43f840ed82a6 0x3b43ef89590c6a 0x127457340ed9aa6)))) (q (q (q (w 0x3b46a487da89f3 0x17c4252862481db 0x2dc623388ee8f9b 0x1fd26a4c5570c0d) (w 0xf4426740ed81da 0x18c0bc81ce9a9f 0x354e22385ec82f3 0x262a6acc6ab04e1)) (q (w 0xbd4138498b856a 0x5440aa82749ab7 0x283a6aec0ed0f92 0x18726afc7390d6e) (w 0x1aac39c4d618926 0x5543f3894f04ea 0x253e07687c902a2 0x13c2495c92b0d15))) (q (q (w 0x17dc36f4d63875a 0xe041bb859c9acb 0x35a64b884089acf 0x18226a6c94f1a99) (w 0x119c6b5c5f10ee2 0x1fe43ef86ab0586 0x353431786351aba 0x1e8a6a6c0ed0f92)) (q (w 0x1f7c2f889cd017a 0x55431786350ff2 0x1f246a687d702a2 0xd4429047df81da) (w 0x1a3c39481b90a0a 0x54c35086a7131e 0x1f9c13a815702a2 0x1f7c51085250fc6))))) (q (q (q (q (w 0x3b43e4815102aa 0x253c3ed8d4d0fae 0x1f142958ad88fbf 0x1f6c6a687d70fbe) (w 0x1a3c5c687df929e 0x356439c47e38d4e 0x1f9c2bc82c10a3a 0x55c0a8815502a6)) (q (w 0x1f7c3f880ed0f92 0x1f6a076c0bd0f46 0x2c0a0a8c94f1a62 0x3b607687d70a52) (w 0x253c3ed843f02a1 0x1ca43f187c501da 0x162a076cd5d0d4e 0x5462d485b1075e))) (q (q (w 0x13ba0a9c02d0661 0x2b9a0aac14d07ca 0x3b43fa415795d6 0xebe18886ca81db) (w 0x335a188c31109ed 0x30c52b44f787f2 0x1e8e1c38d1a8d97 0x322a3e2c5db1939)) (q (w 0x14dc65d47c98c5e 0xfee24283fa8faf 0x31823edc5db18b5 0x14dc5c747df801a) (w 0x1f9e09a8a168fc7 0xe8a3f8c23914b9 0x129462243a38956 0xe8e1e083a28feb)))) (q (q (q (w 0x1fe622c846506bd 0x17824a7c4f51409 0x96467445e18926 0x5a412c892a939b) (w 0x1cb41a885049257 0x24ac4e6c1b9139a 0x5a427a81950a42 0x6544e685209257)) (q (w 0xc443aa49cd89ea 0xcf406682810c9a 0x106c20e88cd067e 0x9fc22988d911e2) (w 0x1bbc2044a0581da 0xfbc1908323140a 0xc442a48586940b 0x7e42df869d0e8a))) (q (q (w 0xcf414082a105da 0x2f3430286090672 0x106c20e88cd0c4a 0x260446c88f10ede) (w 0xfbc50284070dde 0x5bc13a428181da 0x16fe57784068b0f 0x9e23a2c3ef0642)) (q (w 0x115c15a840912e2 0x32a2502c6190c36 0x1bc45b44a178a56 0x295e64685049443) (w 0x1bd44c78a730e52 0x13d41f78a3b0dde 0x2bbe1c6862094bb 0x1434287838b02a5))))))) (q (q (q (q (q (q (w 0x2e1a581c55d0f92 0x336c13a4b8d8a56 0x182451e8ae8971f 0x147262dc5b70b7a) (w 0xcf428d4a019402 0x2f6a645c4f518c3 0xb543104bdb914a 0x6940e54c8d8aca)) (q (w 0x1c0644c9d80be 0xcf420f4cbb801a 0x4b409d810899af 0x984144412d8256) (w 0x291c2034cdb819a 0x33a646e891908e2 0x1e7268dc67d02e9 0x7126a6c3cf07a2))) (q (q (w 0x35c3a74d5d8346 0xb0c6234d6d81ba 0x358c2754c4784b2 0x35be249861e9ac7) (w 0x35c61ef849109d9 0x83e10782170b35 0x16542cd81f10fc5 0x24364868ae69ae7)) (q (w 0x34a6bac2c70c11 0x35de1438285006e 0x35e6023804b0855 0x35ee01e80410855) (w 0x35f62fb84a90c49 0x3b425484ab12ad 0x1dc436482fe9aff 0x175c31785e49b03)))) (q (q (q (w 0x2c660768b189b07 0x1d8a586c0ed1619 0x3b44f2476381da 0x2076076881c93cb) (w 0x1231fc0ed0c7d 0x3b44b0400581da 0x1936076864c92c3 0x1922322c0ed0c89)) (q (w 0x3b434d464981da 0x1a76076869c8d37 0x190a34cc0ed0d31 0x3b40ea464381da) (w 0x2f3e0768bce83ab 0x2faa4abc0ed12ad 0x3b42ac4beb81da 0x31c60768c708ab3))) (q (q (w 0x1d8265fc0ed197d 0x3b45d7476181da 0x2ebe2948d3281db 0x223a6c2c5d718b1) (w 0x21aa6c3c4450872 0x6940e64d898162 0x14a44504d8b80be 0x363e21f88709b1b)) (q (w 0x3646440862f10f9 0x2e326c9c44510f9 0x2e44354d958c5e 0x1a1c0cf4d978162) (w 0x1a7c38446878c92 0x366e1a085209b33 0x7126c7cd871b1d 0x6340e24d9d80ca))))) (q (q (q (q (w 0x36861e887a09b3f 0x230a2d5c58b0b55 0x2e826d1c527079e 0x6840f44ba1831a) (w 0x17042e685fd0532 0x369e32486809b4b 0x51c6d4c06501f9 0x1a64342819c9b57)) (q (w 0x1f046d5879e833b 0x36b6255862a8d0b 0x267a6d7c43b1871 0x116460d4db1879e) (w 0x12943154db3893e 0x36de02f80fc9b6b 0x5400580110e9d 0x19341af4db99132))) (q (q (w 0xc1c1708bea9b77 0xce41aa4dbd8602 0x4d46074dbf877e 0x37062dd851c981f) (w 0x16141768d511405 0x3ac2164d518332 0x2bba6e1c3ff0bb6 0x5a413a4aef8716)) (q (w 0x73401181c69b8b 0x2b5c2db8a528047 0x2ac60738ab09b8f 0x11e634a870708f1) (w 0x14526e4c34b0855 0x1449d4185830a 0x75c0f082da9277 0x128c24f86e09b97)))) (q (q (q (w 0xa5c0d08a0c9b9b 0x13a2506c5d90526 0x9ca1c8c3910712 0xc746dd4dcf8582) (w 0x374e01583309ba3 0x1de26eac5d918b1 0x65431381b70d1a 0x143a6ebc5f10af2)) (q (w 0x14fc1b3850d02a6 0x14544524dd98a86 0x17c425282809bb7 0x377e05480fc9bbb) (w 0x378606c80e30d79 0xb3c23a85490c15 0x378e0ca8a028c17 0x379606680cf1b75))) (q (q (w 0x26826f3c5f111c9 0x39435e4de98af2 0x17526f5cddf01fa 0x3042098de104d6) (w 0x377c07e8dd30186 0x144c45e85e30bba 0x6ec0b0804f0a1e 0xd9c0f38545036e)) (q (w 0x104e40885430a7e 0x175c67783f9199d 0x2fee5fd85229bc3 0x31826f6c55112ad) (w 0x6ac14a4def8b76 0x37ae0608dea9be3 0x2ea26f9c1950375 0x263c4954df5866e)))))) (q (q (q (q (q (w 0x321414b492b8d12 0x98c6f84295852a 0x2972642c5d9153e 0xcf41aa4df18642) (w 0x271e4e381bc9bef 0x33264608cc90f79 0x18626fcc1610a1d 0x1ef26fdc53f0a8a)) (q (w 0x11bc43d8dfd817a 0x143c672850c9bff 0x124022812c99cb 0x10c0964e01801a) (w 0x24ba701c00d008e 0x11c58e4e0587f2 0x18d41f285a6963b 0x39c07e4e079132))) (q (q (w 0x1240228a089c13 0xc6c1908dda8093 0x23a42104ddb8a7e 0x2c418a4e0b894a) (w 0xb5c4604e0d8172 0x10e46514e0f8f7a 0x1274252888b07f2 0x2294499850e9c23)) (q (w 0x150c29f81e703c6 0x384e05d87bc9267 0x318270ac9950859 0xa4a70bc8e50b66) (w 0x386e16f8e1981be 0xad416082c31991 0xa2a664c53f0a8a 0x2bc14c4e1d8832)))) (q (q (q (w 0x1cc2057c5d904c6 0x111c45e4e1f9336 0x388e2bc8d549c43 0x2304127862f07d1) (w 0xcf43fa865b1172 0x150421f888b07de 0x22bc29f836d06ce 0x21ec17383e99132)) (q (w 0x389e07882929c4b 0x38a615b82bf0d39 0x38944218e1b07d1 0xfa671088bd10f6) (w 0x236447888d31191 0xfa2712c6bf1c43 0xbfa1f4c8bd088a 0x37ec4604927924e))) (q (q (w 0x22e46f488c09c57 0x3282716c6350c62 0xbfc717c6c112d6 0x30c4158cc91c63) (w 0x8b4699884305ce 0x377c01486bc9c67 0x1940e5814118ca 0x78c0ee862f04aa)) (q (w 0x38d61f488bd0bda 0xb0c718c2e71c61 0x8b471a88c11c6f 0x22f41f48d331086) (w 0x9f405d82dc9c6b 0x11d462d8c0a9c73 0x2ec3de82c915d2 0x302e1f788c10be2))))) (q (q (q (q (w 0x18c445c87f51131 0x24cc27a8c0b0c5e 0x222c1f78e351056 0x210c17385eb0bae) (w 0x17b4719887b1a66 0xfa645e88af07d2 0x222a605cd331085 0x18d42eb88991262)) (q (w 0x94c45785ed0bd6 0x22bc0ca81e303ba 0x24c61f48c0b1022 0x37ec2d384571a1d) (w 0x236446087110c5e 0xfbc19e88c90cb6 0x10fc43d888b094a 0x22bc29f8541088a))) (q (q (w 0xfa412989311817 0x150470381e303ba 0xfa412982510a7e 0x24ba1f4c1e303ba) (w 0x253a498c3f90bb6 0xfa445e4d0f8642 0x2c3e19e8b0e87d3 0x2ce61a280cf1671)) (q (w 0x381e22b84671c55 0x1af2715c1351c25 0x2e435e4e338162 0x1a6271acddf18ca) (w 0x117c3024e3b8cfe 0x2f1c1424e3d8be6 0x38fe35b898f178f 0x151417f82b50c35)))) (q (q (q (w 0x1bec6874e418a7e 0x2bc1f7882b0836 0x222c19e8aed10f6 0x5145718a5c8df7) (w 0x2bb424e887b0642 0x1bee20b85d90df6 0x111c0a686f701f9 0x2da402787390d6e)) (q (w 0x210c0ca82e717ee 0x944408822d0df6 0x149445285a50b46 0x78c0ee8253067a) (w 0x1dfa2d2c8af07d2 0x21ec4698cc91ab2 0x1bde2528a8913f6 0xbfc6878cc910f5))) (q (q (w 0x1c1437e86c911aa 0x98c41581690dee 0xa4c14c82df04ae 0xcf46838843045a) (w 0x341c42180df115e 0x149445288af067a 0x226468388430bb2 0x774129833d0b4a)) (q (w 0x22bc40883e903c6 0x94c2d18c328b4b 0x222c1f481e303ba 0x28ec43d45a58b4a) (w 0x239470884c30b6a 0x1b2448c88f1060a 0x36c43a987490e8e 0x23046d788991aaa)))))))) (q (q (q (q (q (q (q (w 0x14a4452822d1bd2 0x169429588b90af2 0x1bde2eb88af07d2 0xb7c1738e271085) (w 0x28ea37bc6f70df7 0x2976245887b07de 0x23043188dfb08ae 0x35542cb88990a92)) (q (w 0x1cc44c789190e8e 0x229427a822d18c2 0x14ac45c85790a52 0xfa645783e90b4a) (w 0x169621f80e10855 0xfa61f486f71115 0x22f22e3c5c704f9 0x1adc70e43e987d2))) (q (q (w 0x6a402587c48def 0x12c67c47c58356 0x23644c78b0e95c7 0x7040df850e961f) (w 0x33e61f485430a7e 0x36be0e081bf0a29 0x22e26f4c57d12ad 0x11a46ca832114d6)) (q (w 0x1ef416e88991c56 0x1af420080c50876 0x175420880ad10f6 0x176469982631496) (w 0x78c2a281dd035a 0x6fc2a1837103ce 0xfa40e08933117a 0x2e7424e8e02815b)))) (q (q (q (w 0x79c0f182f305ce 0x2b40d2884306e2 0x119c70740c587d2 0x21ea062c0c508d2) (w 0x31671580c50186 0xfa40e08d531179 0x22f411682e71c5a 0x69442181c11266)) (q (w 0xb7645783e9015a 0x210c0c6822d127d 0x95c71580ad034a 0xb7444c80c504fa) (w 0x210c17383e9037e 0x2b61f480ad034a 0x31611682e70609 0x63435f86ad1381))) (q (q (w 0x2b4415825907d2 0x111421f8c3c85bb 0x3140978b1d0bbe 0x6b4006826b05ba) (w 0x79c0f1854504fe 0xfa445e854306e2 0x10fc69940ad815a 0x2b442183e90382)) (q (w 0x302439840c5917a 0x10461908b6905bb 0x222c1f78cf9114a 0x176454d887b018a) (w 0x63445780ad1086 0x2b61f481c1117a 0xcf46ed8ccd080d 0x21ec4458e0707de))))) (q (q (q (q (w 0x111c222843f1132 0x22f445780ad0bda 0x2b61f481bf0382 0x22946878a711415) (w 0x634457822d0a4a 0x94c40888bd07d2 0x31605681e303ba 0x18d444c8c0b18c9)) (q (w 0x77412981ab04a2 0x22f41f481e3015a 0x6a42ec80c50bce 0x22f41f481e3015a) (w 0x17546198400818b 0x17642a1854504c6 0x22f4062882b0352 0x78c05681ab001a))) (q (q (w 0x6fe201837107d2 0x10040df85a31545 0x31441582630baa 0x150c1b885450806) (w 0x6ac00681dd04a6 0x78c05681a90bb2 0x30a2062c8bd07d2 0x77412988bd0b46)) (q (w 0xfa40f180ad0352 0x1f120dfc0c510f6 0x6fc65241c1886e 0x6a42ec80c510f6) (w 0x22f41f481e3015a 0x282c5528b50815b 0xfbc3fa88ae818b 0x10fc44c887b1116)))) (q (q (q (w 0x16a445c8447088a 0x17b429f8541015a 0x2e1c42141a985ce 0x30c41541a98352) (w 0x4d436483011992 0x2f431587bd0efe 0x15e4614884305ce 0x129431788b9115e)) (q (w 0x18c444c8cf11116 0x236c53341bf8352 0xf3c19e88c9114a 0x22bc43d83ef1bb2) (w 0x222c252862f1172 0x6a4318889919e2 0x263c63041bf837e 0x133448687110b66))) (q (q (w 0x94e2528579079e 0x21ea1f4c23d1021 0x2304061840198f6 0x33c444581bf115e) (w 0x9c40b081c68f8b 0x6340ca86ab1022 0x2afc12c8c470efe 0x100246dc2c3015a)) (q (w 0x129446d88431852 0x6fc4608cf11116 0x10063e2882b115e 0x1aac3e2c2c31941) (w 0x379c49fc77f11b7 0x24cc1f44a7185ce 0x384a1f4cb3305fe 0x210c538882b0592)))))) (q (q (q (q (q (w 0x18d445c88af0bb2 0x6fc46084011132 0x29c441583e90352 0x1dfc3bb86c911ba) (w 0x22bc42182e71bce 0x17c431a88b90bb2 0x23040d484011132 0x63450741a9837e)) (q (w 0x111c0d485ea837f 0x2c320d4c4011132 0x329443d43e988b6 0x24ce0b082788803) (w 0x1db44c787271839 0x2a8e27a87650ed6 0x1ccc46485b918c1 0x12943e6877913a6))) (q (q (w 0x2a9669d8e148f9b 0x2c5a605cae30355 0x3854216842b0096 0xf3c25284c6983b) (w 0x30f452e8898987b 0x1cc439b8919123e 0x29762bc84571916 0x186452e8c331115)) (q (w 0x2294457853f0a8a 0x6a429588b90a52 0x165c17a88e48a8b 0x23743a3877b1666) (w 0x1524398898f0e6a 0x1dca52ec5f10af2 0x1bec43d8de70642 0x2d44445818d14aa)))) (q (q (q (w 0x15242bc8a5d1916 0x14ac45c85451182 0x22bc29488a509ea 0x253463045458352) (w 0x140453683548ee7 0x105405e849a94db 0x1ef40328e348937 0x4bc09b81350f36)) (q (w 0x18ac0c686fa9993 0x1c444c788f116a2 0x1b645334ccd899a 0x38421583371752) (w 0x333424e8de110f6 0x15e429488a506da 0x3324129888b079e 0x151431888990bc6))) (q (q (w 0x2044457852b1172 0xd3c2ca45458352 0x1dec46a874d0a02 0x63437d8de70eee) (w 0x2ea46458b511116 0x1514460854914ba 0x229445c84f50af2 0x2044294852b115e)) (q (w 0x16f446445458352 0x236454484008db3 0x381c20048118e22 0x210c2ec8811098e) (w 0xef42a28d07094a 0x2b429f85410b5a 0x22e4457888b067a 0x634057882a8803))))) (q (q (q (q (w 0x1a4c46a81bb1a1e 0xc841aa86db0da6 0x210c2ec8aed10f6 0x1e6c02b823b17ee) (w 0xcf4200889907ca 0x229445785451116 0x16b41de81a90a4a 0x2b429f88b90a82)) (q (w 0x2ffc41540ad9866 0x6bc0ee82b50586 0x23040d485250a8a 0x2be45c80ad0c5e) (w 0x230419e865b1bfd 0x2b431a88990c5e 0x37f20eec8b9115e 0x2bc0ee8a1f026a))) (q (q (w 0x196c683887b1086 0x22bc2a2833d094a 0x23042f886351132 0x2be45c80ad0c5e) (w 0x303c6f5813b0f79 0x10bc48f834b0082 0x127431480e10efa 0xfe40e08de10df6)) (q (w 0x15140d7836d03c6 0x18d444c85e30bba 0x18bc46085f10352 0x2bc44588b9015a) (w 0x119c60c84c88383 0x2c2c1798e0083bb 0x10b421585d30696 0x79c0f1849d01c2)))) (q (q (q (w 0x1af20f3c37106da 0x319407087df166e 0x178c09781370f36 0x2b431a88990352) (w 0xbce057888b1172 0x70443d832103b9 0x18bc4608525114a 0x2264057888b03ce)) (q (w 0x2b42ee85e30c6a 0x2b617981a91172 0x27b2057c921060d 0x175c21f875103ce) (w 0x94c2bc888b1aaa 0xf3c2a2823d115e 0x152c4ab41c1815a 0x2cdc71941dd8a9a))) (q (q (w 0x4bc21f80e118ca 0x4d43de81370f36 0x14bc0d441c18382 0x2b42c68545035e) (w 0x2c3c06f8c8683cf 0x341c3a382df1086 0x15e419e8d551b62 0x2b42a2823d115e)) (q (w 0x7060e0888b094a 0x17c4183893715cd 0x30e441588c10586 0xb9c42185d9190a) (w 0x78c2bc8b4d05be 0x70444c80ad047a 0x94e4578545035e 0x1814179ca3d1475))))))) (q (q (q (q (q (q (w 0x10064eb8ae686e3 0x23fa2a0ca5d1751 0x1ccc63046fb809e 0x10043bc85b90f7b) (w 0x204619e857915ce 0x31940d58d230d79 0x2cdc02786d50f36 0x210c0a180df11fe)) (q (w 0x14d40f1833d1632 0x78e45781af10be 0x104e0d781950825 0x3f459b8d0d0d79) (w 0x104c42180e70fbe 0x2b9c097877f0d26 0x1514056823d04a6 0x17c40f385e9115e))) (q (q (w 0x22642238c391182 0x374c28942538382 0xd9c1738dd702c2 0xd9e11e85430a7e) (w 0x210c0738aa51a55 0x94c24e8de106ce 0x22bc2a280ad06da 0x111c61c88c103ce)) (q (w 0x222a0f3c1c11132 0x30e446081e703c6 0x111c2a280ad047a 0x39020e0c1c11132) (w 0x2c6439c88c10d92 0xb9c0ca833d0a46 0x17642eb88431116 0x22bc2bc81c10bba)))) (q (q (q (w 0x8f40d4885f0a6a 0x9c2056c545015a 0x6a612c8de3122a 0x2fc20e0c16904e1) (w 0x360459941e385ce 0x94e49b82fe83cf 0x1141a543679bce 0x104e190840a86db)) (q (w 0x14d62828c310a01 0x189229fc25b04e1 0x106a2a1c4a70b06 0x151619e83f50952) (w 0x14822eec6430e75 0x1bb41eb46bd93ca 0x1bb628c81ba87af 0x1e6e0b583290a09))) (q (q (w 0x131a415c2e317cd 0x64c3224843879e 0x8f42ce485f8d32 0x222e11e82fe90f7) (w 0x181a44cc3f70c89 0x2b9a452c5f5057a 0x8e417f48af8be2 0x1332460c2c71173)) (q (w 0x11942674921960e 0x67c0ea868293db 0xba4171869a947b 0x2d3659088e4954b) (w 0xfbc6744bf18af2 0x2ffe08c8d6e97ef 0x30c613c81630ec5 0x148a056c0ad1179))))) (q (q (q (q (w 0x321614988bd831a 0x2f0a664c3bd0b7d 0x16cc28e4b9b9736 0x33a62bc8ae7199b) (w 0x280a67cc0cf0c89 0x2ce26b7c2ff0362 0x86c28e4b398336 0xc8c2074215842a)) (q (w 0x374e09b8ce08437 0x375e6e785bd1421 0x1a6a6ecc6ab1232 0xe6c2cd416582ca) (w 0xb245a44ddb874a 0xc9c5e884069693 0x1a7c384847a97a3 0x1c261f784128d3f))) (q (q (w 0x104a6f0c5550c0d 0x17bc3124deb9232 0x18cc2f04dfb8c3e 0x1cec2fa8d488bc3) (w 0x37f62fa86069a93 0x22da6ffc5791ae5 0x14f45474e018b2a 0xb0413c4e078a6e)) (q (w 0x5b413c4e0f82d2 0xb1c6f04e11857e 0x6c60d88b509bc3 0x36ea709c2bb1bf9) (w 0x255a70ec3230672 0x1d52713c3430322 0x2d5c63442a38546 0x2b45a74e2b99d2)))) (q (q (q (w 0x58c15f8278969f 0xd461a881ba9c5b 0x24ea719c1f10379 0x1604315493b866a) (w 0x9640b188e29c6b 0x2040264e4182d2 0x17e415086289c87 0x1c1c19c86949c8b)) (q (w 0x156a23dc37d08f6 0x117c37047078702 0x124c3db4e4788e2 0xaf429f4e499126) (w 0x14fe10c807e857b 0xa9e14282a70ea9 0x2e02725c5b70c09 0x34d431982b51266))) (q (q (w 0xc41ad49338aba 0xc7419f8e1c9a6b 0x11346b3869e9c3b 0xafc17f4d679bb6) (w 0x9be13787549c9b 0xb2e0b182cb04f1 0x6546f186230a45 0x393e18e84068eab)) (q (w 0x394619f805106b1 0x1432729c1950a45 0x3345ca4e558b92 0xe6e1cd8354972b) (w 0x16820f4c0ad03d1 0x2b42ba45a1815a 0xb6605682d88aeb 0x25a24f3c0ad13cd)))))) (q (q (q (q (q (w 0x2b44f54969815a 0x2e056800a93d7 0x424b1c0ad12c5 0x2b400a4011815a) (w 0x8260568208802b 0x3692506c0ad1419 0x97c15340ad815a 0xa8e12f82a2854f)) (q (w 0x1d5a6d2c0d70e1d 0xb9434d4e578016 0x396e48c8a3a9cb3 0x397600580150e41) (w 0x59272fc0150e1d 0x443a141658c92 0xe6a730c00b002a 0x4472b439b873e))) (q (q (w 0x158428a4e57802a 0x165a2b0c52702f6 0x543744e638e9a 0xac40954e658016) (w 0x39a606e80891ccf 0x397a735c5b704e1 0x1a6a72fc00b0022 0x1e9a736c2b7057e)) (q (w 0xcfc20f4e6f8592 0x13d42824e71819e 0x4ec0a187b49ce7 0x4ec0a087809ceb) (w 0x39e604180989cef 0x1d3a4afc0e312bd 0x7a273dc0b10172 0x292a73ec2450496)))) (q (q (q (w 0xbbc0f44e7f82fe 0x21c0264e8185e2 0x4400b404d8346 0x28da741c00b002a) (w 0x5b41384a37826e 0x349409c4e85857e 0x39960088e649d0f 0x36ea72ec0111cb9)) (q (w 0x17c0e24e898652 0x85c0cf4e8b8346 0x37461918dd0833f 0xc2c6e84e8d8816) (w 0xd52748c40b1d1f 0x3a0470c437786ee 0x27ac11181c49d27 0x3a5e1888d649d2b))) (q (q (w 0x235448c84f517a1 0x189c2c882fe97a3 0xb0c3038a2d154a 0xf642764e998be2) (w 0x1bcc0f44e9b8c66 0xb7c64246f39d02 0x84e10982fe990b 0x106a74ec5810b2d)) (q (w 0x395274fc33d1622 0x395662185270aba 0x32746c582ef12d1 0x36dc3904ea192be) (w 0x9cc0f981729d47 0x67c3154ea584ea 0x193474b419f9406 0x3a5e19183211ba2))))) (q (q (q (q (w 0x339a753c4ab1ba1 0xb3c3814ea991e2 0x2da2381cae908ea 0x335a755ccd71226) (w 0x20d44808ead9226 0x29842cd4eaf904e 0x364620870e9d63 0x11a44d74eb381c6)) (q (w 0x171a4d7c3ef1506 0x3a52372c1770dca 0x1b947404e9584f6 0x17c4af81a50532) (w 0x37c05f80b310d6 0x2bfa75ac7f704c6 0x397a57fc5f10592 0x26bc57f8db91882))) (q (q (w 0x5c1b7836306d2 0x3ade1f780bf0166 0x148a75cc6351719 0x3aee2bc8de715d6) (w 0xa640ad81a51d6d 0x3ad42ec826301be 0x1df46744eb58176 0x3ade38087250e6a)) (q (w 0x1fd26b0c6311ac1 0xbc410447f587de 0x1fd441186310926 0xb7c3e58d95105a) (w 0x3f422388228413 0x1d5c41a805f0cb6 0x82441880b90276 0xa6413485cd104e)))) (q (q (q (w 0xa4c75a882f0bb2 0x2884584420981be 0x2b1441147f5904a 0x20d43fa865b0a52) (w 0x209c0c6882f0bb2 0x2a244114a219d6a 0x1cdc5c387250c62 0x20d43fa85230a52)) (q (w 0x36544268827031a 0x8245108831105e 0x13cc51f42099d6a 0x2ea2510c5210b66) (w 0x20d44128b090de2 0x2e1c4168529104e 0x208c41886311d72 0x28fe1f789af15fe))) (q (q (w 0x1ea250ec9191439 0x3ad44178209147e 0x28fe57388268413 0x26ea584c4311665) (w 0xb2423a8eb585e6 0x3af612f8d7e9d73 0x1f0275fc4830ed1 0xfbc05d8ec19d72)) (q (w 0xf6c1f087689d87 0x353e09b8d4e9d8b 0x13c2763c245039d 0x3b2e3198ec987ca) (w 0x20c3b489eb12d9 0xf944e584b70962 0x32de3fb8cb70c66 0x2364766ccd71165)))))))))) (q (q (q (q (q (w 0xc842058ecf8dde 0x12dc3b44ed187de 0x3b56193869e9da7 0x18c02f80b310d5) (w 0x3a6e25b8e9a9daf 0xfbc76ccc090d81 0x349276dc2e70606 0x1d340498957043a)) (q (w 0x1bbc37a86670746 0xae4088840b0df2 0xf4c1208edb058a 0x24e230847307de) (w 0x9ec121852d039d 0x1364504411193d6 0x282210ec24312c6 0x26426b83e100f6))) (q (q (w 0x204088821d0142 0x23fc05980bf10d6 0x2ec3fb8065196e 0x3574435407b8286) (w 0x3b5c05980bf04f6 0x231c3fb89eb048a 0x17ec2b187688223 0x3a6c088861d0c42)) (q (w 0x4460a188c70c66 0x4c408880931185 0x1f04190807b0f3e 0x115c76880cb0176) (w 0x231c27d884708a6 0x3b3c51d4093913a 0x39a4435421d87de 0x12dc26bc0b3017e)))) (q (q (q (w 0x14b6240848f0ed2 0x231c0a180bb0222 0x34942bc88b28ccf 0x14b4461807b0f3e) (w 0x87406580bb0cce 0x50c51d86f50e9a 0x227446384fb07de 0x1294626407b8126)) (q (w 0x2ec3e0846907de 0x87650e8a3a8127 0x2ec3e081350125 0x2ec4d787c08127) (w 0x129447488ce8a5b 0x3b0c296807a8ccf 0xcf4459407b8412 0x28761f78afe92c7))) (q (q (w 0x357605d8cb78f82 0x2ec2761caff0f81 0x18cc6214bb180ba 0x2c862bc8b209daf) (w 0x230c39a877d17e1 0xcf408887010e4a 0xfbc22b88b319ae 0x149c287411185ce)) (q (w 0x3b3c2044edb8aba 0x44642383ef0222 0x2272767c56b03d1 0xd22049c1110126) (w 0x21c0268e951556 0x4aa026c9eb0346 0x21c0e281118446 0x15ac26c81e90346))))) (q (q (q (q (w 0x1da2555c61f0c3a 0x120424784d109ae 0x314413e85cd1556 0x21ac02f88ff009a) (w 0x2cc3fb8143017e 0x7a2026c17f0176 0x13cc62884d194f6 0x6340d1852113d6)) (q (w 0x22cc20c8da30396 0x263c38984c9099e 0x21ac377891900be 0xfbc09a80bf0812) (w 0x227423480b30fee 0x1f0420b80cb009a 0xcc2026c17f0176 0x134049438b8716))) (q (q (w 0x1ec4548d5d118e 0x2d0c268404d8412 0x73c11089eb18a2 0x35c390407b8396) (w 0xbce17986088127 0xfbc05d8eb90f55 0x37447f44d19092 0x2fc00b8a7b80be)) (q (w 0x111c1f78eb90166 0x314629585ea9557 0x14ac6aec6350bd9 0x2fc53d870e9b47) (w 0xb745d44e958166 0x3a5276ec33d05bb 0x13422380bb1556 0x296e52d8aae9557)))) (q (q (q (w 0x3b1a268c20909a1 0x119c6ee4e958a56 0x3b1c75c87b49d8f 0x1dbc52d4eb987de) (w 0x152437a89810e52 0x2ec75c4edf9476 0x1c3a268c4d11556 0x87275cc06300be)) (q (w 0x1c4c541421d826a 0x1f0c2348a3b1232 0x2aac268889f0176 0xcf451044d187de) (w 0x263c0e5883f031a 0x2ba439086ef00be 0x5fc0598475017e 0xfbc41e87ab0a52))) (q (w 0x1d944788de69443 0x1eda555c2e71507 0x143a770c3ef15fe 0x2b142e185111aae) (w 0x3b8e2018ee10a52 0xfbc7638aff0f69 0x2ec51080bf1dc6 0x2886104804d09a2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,1044931881915957381),(19,125355601207437),(28,1612345298024325127),(36,8191250685120124027015),(38,74960079298628308670521396),(53,14315015698960621871108),(61,626467786025364097802358243464),(69,8301967182757513920662),(73,819738154302996534),(79,8892262985418631422092),(82,1270064574820999191),(83,15237379927543069720595),(86,76473819180403598646591638),(87,3579091739246187642912),(98,33249260523574189116170278),(118,28317776298909169624835092882556359134184931999748),(127,1139540462862303411),(136,8191151602079091572878),(150,67103426624814250410000526),(167,136901949841589),(168,9445818463007429492910),(169,116561924366501),(170,9445818456959444779153),(171,1616859344019447902),(178,17614319630945720442027993338986151940),(184,10773132750418941878276),(185,10773348923201055662084),(186,10773348927599370608644),(188,1044931882184417413),(194,8707908163811694452869),(195,810742502202318980),(196,1026915284316102788),(197,1026919682631049348),(206,262460819745340580137078677510),(207,63476925073646439125459124735344705542),(212,31132127521588059002183716),(213,95668787273862),(214,100067236438150),(216,108202919603131817482592293),(223,170435509936181),(224,11363649245956354228265),(234,1769972931565568044),(238,2292182188181463838263381710028846),(241,3800277003554703802376),(243,37783433377473434231472176),(244,102266259734690),(246,14020966716625668907040),(260,824251646380515380),(263,1657386790648406055),(265,14094753691269226528815),(266,1612345298024652847),(269,186923151433733),(270,34155881083315910609616925),(271,128452426897000134244352014),(276,1139542110049312935),(277,7047444454062500708488),(287,508966136084504593),(297,210560637960240),(309,837769598330101906),(311,124826092322162294972129317),(320,37783433291900095187034167),(326,255041945254946268964603609110),(329,104465886920854),(330,9076653868811560534184),(333,1107989974220185750),(337,15237452002731642806327),(339,124833028297934009629335590),(340,126035017979635242799349786),(344,549711270947254737214635131022),(350,1387177408666705956),(357,1387137825308483613),(364,1139514621251829917),(366,34155954888302755465183300),(377,37783433323425292444385340),(388,80273342496835),(392,224307217989731),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(405,11953940565911115702276),(408,116561924366468),(409,125358017388676),(410,67),(420,14362984647),(421,13826056326),(422,14362927238),(424,10920792285145970581542),(431,15053020595190753755202),(433,923326993851793540),(435,4612194981814290841648),(436,932334193106534532),(438,13826056335),(439,986377388634980484),(440,37783433354955438108090450),(441,119860593524899),(443,1477231810236170308),(453,121510263562372),(456,8744770122914773704864),(457,1067447680156934276),(460,1612345298024800335),(461,180326282944580),(465,227056735150159),(467,1153060609606778941),(468,129661352860747545828704270),(471,218259904036963),(472,633893310382795283698187239574),(491,2271892347914856037619194541916176),(499,594278926303732229409510375560),(500,2535576054278599099717986134999084),(509,9445872508950864920789),(512,36876406926329292692013126),(520,3800484190580992786470),(521,186923755413586),(531,7933050320630171631750),(533,999917878962077846),(536,3121521),(551,186923352809557),(553,1491011),(554,139102919516317),(572,2150173130585465956269840052797468),(573,20605184107796781495978786224519790620),(589,623989487689483388551901577412),(616,623976489928646154524820152372),(618,9335178524913900683425),(619,74961592152374266240958620),(621,74357239909522245437104278),(625,11806195463339110563857),(635,1121518367436087446),(636,1720497661390233703),(662,1116992219900469333),(666,881501563282706316697627066372),(671,1216014784571498502),(672,563012082741321798),(673,1720442134777831503),(674,188023401308247),(683,13429734148748914294828),(684,307042983687456031321362907180),(685,13429788191944442740780),(688,1085493417432424617),(696,77380587620358628872519861),(697,1135039063399170220),(698,633901471333153050184327233708),(707,1387164214124494853),(709,16040706222),(716,15680241429891399680048),(720,636377351706831180215142916232),(722,136904097587398),(725,72846488539933675269521582),(727,72845344589573134576918664),(735,3394583760616229994504),(739,135802303979684),(750,1643872141999194156),(752,9335137994716411764893),(767,138555311210682),(773,309519165702432884385586257949),(799,1751936540138848260),(800,229254349103186),(801,1751958533056086060),(802,1787965337157812228),(803,563000536660934709),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,15385071001765033975876),(808,1878069770264739893),(809,188574432215095),(810,3800452665381587591190),(811,1391681010508931132),(812,1445717610041311280),(813,563003285574426694),(818,3514641),(819,436896998315450390),(820,124826092160020613624643610),(822,3514653),(823,3350807),(824,3350811),(825,138546787287092),(826,3547421),(829,3318049),(831,3252517),(834,9150557930998248734736),(835,252559716987521837668862312452),(838,3449129),(839,3481897),(841,3547433),(842,14352044320389790793794),(843,14499618272979467206722),(844,1783483730447679532),(845,1819512527466643500),(846,1842030525603495980),(847,2515281263158786803703400460992540),(849,4611965271844411719712),(850,436899747228983366),(853,3547445),(854,3383607),(856,3137847),(859,3547447),(860,14942340130748496445506),(861,1544795152240623686),(862,487301963791058876397327476192998517260292),(868,3547457),(869,12147802196),(871,11990861078954968186946),(874,4169428079251954999304),(875,1481734860644696132),(876,1540287703718486067),(878,3318109),(879,1878068121400131634),(880,14610298737421724516418),(881,1896082519909613618),(882,9113506819064171118728),(883,80273342496875),(884,756685010740740136),(885,1026900988382969956),(886,89464606292576719952224264),(888,2941269),(889,549700692219197857197966205078),(891,130869725246509817381969958),(893,123709554868233),(895,1855536379099578400),(897,37783433354946641343717405),(899,13429788191944442880044),(900,186923755429973),(901,954843394345042004),(903,1134987379439861884),(908,1932097572630167569),(909,1080944183911415920),(911,963850593599782998),(912,819735405523927094),(914,3514711),(915,3449189),(916,3481957),(919,31133566489239492101455880),(921,3449191),(922,3481959),(928,2271904730338006202848682145497134),(929,80273342496870),(930,3726656681889508229128),(934,3481969),(935,1008886589873487968),(938,886458763679809570224178896937),(939,810728206269186100),(940,657604719426961424),(941,13135468948546837192745),(942,15385039458423552778281),(943,138548934582325),(944,6247244621162532862840330510188548),(945,6247244621162532862840330510475270),(947,1544788004810915872),(948,136354073264332),(953,1661888742552256599),(954,136351724003460),(961,31133455808773400576704534),(962,563012082606710825),(966,118757323243553),(967,1544768760739938326),(973,13134536697925339521029),(977,9445872495206566863053),(978,77380587633869427754893516),(983,1080968925809049744),(990,1896075923175522391),(994,169333179736117),(996,1139547611097506012),(998,563010433473847383),(1000,1026919682966593668),(1002,959359089405640744),(1003,15053034108739421585474),(1005,972895730301067430),(1007,1121515068900688019),(1009,307042076661112988414421516332),(1011,563017030140674077),(1013,1612345298024849446),(1015,117109263745064),(1016,563012082002665504),(1018,68915413009818994476482598),(1020,123314344747336099095494722),(1025,1657393389933207569),(1032,549501283859152983),(1038,59152694578462176571797440854736879652),(1045,25636487227),(1049,9445818463007429746864),(1050,98961885552692),(1057,1585329197751713884),(1062,131953475838004),(1064,98966516506685),(1066,77380144799411771899838671),(1068,3468379745758382317590),(1070,824257697989820468),(1071,17613609726801645310645872814238875652),(1072,210013029621815),(1073,2213848007116409045024),(1075,103366241173637),(1077,136349240836228),(1079,1026924081684324520),(1085,1657386792527724585),(1093,1441214007326769193),(1100,14647106653327127003140),(1106,1711436585125765173),(1111,1720443784716410974),(1116,1441214007326769197),(1118,1612380483202375750),(1120,1441220607819104301),(1124,1540287703718486098),(1125,12618036870511105556559),(1126,210015110283326),(1127,1540282755446382614),(1128,114860497212369227316109380),(1129,210013029818430),(1130,3416421),(1131,34156213174253781957345348),(1132,3383639),(1133,238052656472117),(1134,3416445),(1135,3121505),(1136,37783433354953239219109968),(1137,3456759802112509794809503356636015011421011972),(1138,1720442135448969278),(1139,1589822349669490710),(1140,1544788004340949014),(1141,136348636864561),(1142,1013432525396541492),(1143,186923151450197),(1144,3383679),(1145,3137917),(1146,116558367064148),(1147,4612194984565821636688),(1148,981885336094474395),(1149,8744567407048492089396),(1150,1153060609405583580),(1151,123709554868360),(1152,1612349146651205702),(1153,2695489),(1154,3121473),(1155,12950091770787864870978),(1156,2892119),(1157,3137889),(1158,36876406926330942429200416),(1159,188571949088836),(1160,37783433282875301464260644),(1161,2941271),(1162,2548021),(1163,1603468391099310116),(1164,3416405),(1165,2892117),(1166,29319919527919614859722784),(1167,3514721),(1168,8276094662233603991441755060322336),(1169,1445708813008764960),(1170,196820165517379),(1171,169878707732528),(1172,15827743316089871400992),(1173,10957829906074121445417),(1174,3449173),(1175,135255031472338),(1176,123709488275639),(1177,762647537650246966185656090677),(1178,210014908956727),(1179,3137857),(1180,4612194981816908087334),(1181,243207025469734916),(1182,2629943),(1183,210564865777717),(1184,5637570588),(1185,999885439275024526),(1186,210014103650355),(1187,117109263073320),(1188,92364614303784),(1189,3137905),(1190,3023207),(1191,13134545706772720951337),(1192,16643686452),(1193,9445872508951536042172),(1194,131948912214068),(1195,262470492037476332793191841836),(1196,140754200305879),(1197,9076622340864785694855),(1198,140754200232119),(1199,104465886945415),(1200,262468981064678267941168398340),(1201,16643711047),(1202,10536779828),(1203,194067963445280),(1204,105015844151461),(1205,3416373),(1206,9445872508950931939516),(1207,9445872508949925167261),(1208,2793781),(1209,3136315825087020679204),(1210,3136315825087154921508),(1211,1477224662806372369),(1212,2924885),(1213,3726683702387559399460),(1214,3579082728199984545824),(1215,1477242806694608904),(1216,3514709),(1217,169880251416644),(1218,9076770979995400429718),(1219,9335178533710866424028),(1220,127554691555464),(1221,1153060607592603709),(1222,1013428677844189334),(1223,3383655),(1224,2941285),(1225,210013231210558),(1226,116010759012502),(1227,77380587521269540660576461),(1228,1107986124788383795),(1229,1878047778421571637),(1230,4612194985664729186352),(1231,4169459608299785142320),(1232,4612194985665198800944),(1233,77380587593332631719485609),(1234,4612194981814290743328),(1235,14094852755069543628822),(1236,10134519894),(1237,85838345315539250143535116),(1238,968374537145335958),(1239,53332153114653),(1240,72845455256526777146785932),(1241,37783101282035264676986933),(1242,4612235508163488948260),(1243,4169419057209629024288),(1244,1711436584387518493),(1245,208915598639164),(1246,4612100382582146220070),(1247,210021687181367),(1248,170427993702438),(1249,270246217567748128),(1250,563000535117430816),(1251,1391638675888308232),(1252,18740564029510922006691848),(1253,8892267485169968095374),(1254,886454532439467932373360123940),(1255,3578916077419572281373),(1256,169330361204789),(1257,3449175),(1258,3137879),(1259,1724930340168548422),(1260,3449161),(1261,981901280825409620),(1262,3579082725450534092808),(1263,3579091732649788833800),(1264,4501428926438655279142),(1265,3579082725450399875080),(1266,2150190453584585897409895756611588),(1267,76171182117838041390874820),(1268,8744801622820511883400),(1269,1139514621721690274),(1270,12986944723789992796192),(1271,1878069772278267964),(1272,1589839396126556220),(1273,37783433305410893599178784),(1274,1387141674270367780),(1275,238057085599776),(1276,1603349094557589540),(1277,1540284404713799750),(1278,2793801),(1279,76473118411324070242320516),(1280,108210298332287599078989862),(1281,1396149973036736550),(1282,633901773896640259145234554916),(1283,4501442454832206561312),(1284,8191174119527472611470),(1285,10920927384338698674214),(1286,75262642858011976906588310),(1287,170427993727014),(1288,1531277205324840989),(1289,3579091739246321958944),(1290,1540282755446382662),(1291,1139547611433148585),(1292,2287666510258040504352),(1293,279256165802983456),(1294,68725315903517),(1295,37783433305411993916112928),(1296,5111615405497609228276713548062772),(1297,4612235516959716245536),(1298,4612235516959112167456),(1299,1333127614860410888),(1300,1544764912113598486),(1301,1711436586065731629),(1302,14020088513050473570349),(1303,3514697),(1304,2951794330158475034632),(1305,1108005919353659542),(1306,270246217769074720),(1307,1585329197751713809),(1308,186923755470933),(1309,1531279404817883218),(1310,262474118076930293647676858374),(1311,14094123187324817489972),(1312,14021056788618216644668),(1313,1026919676791791668),(1314,1026920776303419446),(1315,14020088513049064480837),(1316,3579082725450534387744),(1317,103366375415972),(1318,1477242806694625288),(1319,8117414171977224265868),(1320,1031427681043259565),(1321,562996686222671901),(1322,140754200223957),(1323,7261984150550986895125064903589929),(1324,209463139803218),(1325,940942028867029695485570678852),(1326,1616860993286889573),(1327,1711436584052219964),(1328,3023201),(1329,34156139337732942207516704),(1330,34155881083315910609518624),(1331,1477236208819634246),(1332,3579051200253008281629),(1333,4169401060405453291552),(1334,3984951637365066612804),(1335,10920981453922841731110),(1336,563012082740944949),(1337,3481929),(1338,180875367694404),(1339,229254349103172),(1340,229261395591253),(1341,123709555024007),(1342,210013029646387),(1343,12544222866021097775172),(1344,228702445502496),(1345,1715940185089040446),(1346,26297162157928486757777430),(1347,3579082729299630407712),(1348,1540284404713824326),(1349,6715317457704702353462),(1350,563000534983172128),(1351,1711436586065690677),(1352,9076770979996205498463),(1353,1711436584052031539),(1354,1927609366165815349),(1355,963862685744357416),(1356,169333045559349),(1357,136905708339413),(1358,1445708812874547232),(1359,1121500773102297223),(1360,436896998315573277),(1361,115154353777909426801123369),(1362,222108462866476),(1363,4612194984565821653040),(1364,76473745654672370307825840),(1365,1715940185089040439),(1366,118757323317384),(1367,14020088513050473963612),(1368,999917878962200759),(1369,3579082714453471658001),(1370,1544788004811014224),(1371,11806425148020893155345),(1372,1441184868859117585),(1373,4501514520122959978537),(1374,136901949841586),(1375,210015110283319),(1376,1720443783642538039),(1377,1153058410315186389),(1378,136905708339425),(1379,68010194893611054185111712),(1380,1657454962584436784),(1381,1715922041267961924),(1382,3800484190580992409622),(1383,175932665479228),(1384,563017029335293981),(1385,77380587534779238151790760),(1386,1333157302144147492),(1387,4612235505416387600413),(1388,136904768676053),(1389,115465624137406452391788606),(1390,1612349146651058246),(1391,1531292598621872157),(1392,77380587629359780008001717),(1393,9076770979996205637767),(1394,7674638264415596716168),(1395,1720442135448969310),(1396,1531292598487629853),(1397,3137895),(1398,1153058410315129045),(1399,1153060606586691772),(1400,1607853794636169276),(1401,9076770979996205891767),(1402,9076811514592278274246),(1403,74961592143371466979074180),(1404,423388948346871830),(1405,1481740908830965798),(1406,4612235508165166907452),(1407,68725181661213),(1408,562996688168910877),(1409,76473745654669071571763412),(1410,4169428079254236872726),(1411,123314603042287727034376258),(1412,13614260143428863828028),(1413,1107994922022486151),(1414,33551491928950896100589612),(1415,1860043277261791270),(1416,188570942341128),(1417,9261373529272213880982),(1418,4612194981816907989030),(1419,7785350250207089180806),(1420,20771479608898944531284343423091736617),(1421,1855545176266244144),(1422,118758464290951),(1423,1607847196761096240),(1424,1612356294147891270),(1425,37782916805584029322084412),(1426,1535786853340037188),(1427,76473265985273361317003445),(1428,77380144799411771631329440),(1429,9445746394417134698656),(1430,118209782243382),(1431,77380144799408473029337248),(1432,77379554463061318959366301),(1433,14020088513050473963580),(1434,1107986125592780823),(1435,118757994446981),(1436,13209409044479287418887),(1437,9445872513900143747260),(1438,131955623321684),(1439,117661972086867),(1440,1080981565830127687),(1441,124807187701924),(1442,31133049957874784706805782),(1443,8191210148874247389329),(1444,1711436586065502237),(1445,1107986125795221654),(1446,115465624150921100168577086),(1447,76473819180408546650243222),(1448,1612349146651205670),(1449,382851053001408520),(1450,100616455241791),(1451,100615380787239),(1452,1657386792527913008),(1453,9482639886412911132808),(1454,131951059410985),(1455,1950092727538810912),(1456,999899734335553686),(1457,855784546394038422),(1458,13208364209366676987945),(1459,72846082459336082153635976),(1460,1612345298226176038),(1461,633901773564607947792964886704),(1462,1139540462862303355),(1463,9298239956233342033961),(1464,1531292599292977237),(1465,4058747620860099018790),(1466,9445746396616224669791),(1467,8560320698772593418404),(1468,210015110414398),(1469,1135007172124975158),(1470,138548934918205),(1471,1130533264211607716),(1472,77380587570812985120686244),(1473,1135032458745126981),(1474,1121500773102297238),(1475,140754200363191),(1476,1441214007192395808),(1477,202317723689008),(1478,1153058409979240617),(1479,3726683693039764258852),(1480,4612122919274463871008),(1481,436899197338763296),(1482,1396163717401862163),(1483,1531277205727518788),(1484,1585320401255530525),(1485,479138177930515798609600180125229056884768),(1486,3579091739247865479200),(1487,1153060607593251003),(1488,1612380483403702373),(1489,13208332681418425950249),(1490,136354408882380),(1491,954849442464317524),(1492,1612350795918647366),(1493,238048294338592),(1494,1396183508611162150),(1495,1121522215793647785),(1496,53199119397689495685046407),(1497,13134644792563942072388),(1498,1121528813736091831),(1499,208924121587772),(1500,1711436585461653564),(1501,208915598762076),(1502,208915598639163),(1503,136353871487108),(1504,8302034751047790600349),(1505,307042983687519092713074475052),(1506,307042983687519092713074475057),(1507,108210298300744259745538086),(1508,108211847827261846859669536),(1509,1603340847884836932),(1510,25636462686),(1511,7748142940296344128765738736795692),(1512,15385048483766427336781),(1513,1612345298225651719),(1514,14094897793815267631136),(1515,175930249535520),(1516,77380587620352029118341288),(1517,1026940575633997924),(1518,210019539697758),(1519,9076766462650871070886),(1520,972895730300797023),(1521,972895727079120967),(1522,195720251220036),(1523,210014103388219),(1524,2271899778577775274351287710793772),(1525,1819512527466668073),(1526,981902380337037398),(1527,1445681871416770568),(1528,14094924823110015828030),(1529,1108003718115508390),(1530,1139547059999326365),(1531,15385147574503235821645),(1532,1139548711078707404),(1533,886432171481282684980134993958),(1534,9445872508951535780027),(1535,9335178530961348599963),(1536,4612122919274463854624),(1537,196266852524068),(1538,2941239),(1539,14942340134597927993410),(1540,229253879316548),(1541,74356907868128917054619815),(1542,1107986125593690151),(1543,1585335794821480477),(1544,9297978721614351212598),(1545,126035128889805808591347780),(1546,2287666511357552099350),(1547,209460992016416),(1548,194069977014340),(1549,3579091739247865643040),(1550,609133602681357521548565823638),(1551,4501501003276764282912),(1552,210015110414430),(1553,52292129844532700460974216),(1554,9298280544712867447000),(1555,1603350193599430733),(1556,136904768659639),(1557,1396172513025081391),(1558,11437445226701466550279),(1559,180333262274628),(1560,762603103169254499858438758406),(1561,17181909207),(1562,1585320401456857105),(1563,1724945734069534770),(1564,1139547611433017560),(1565,14130768977492731273276),(1566,1585329197751697495),(1567,65288193117387850612097064),(1568,139104932864183),(1569,9445872513900143747292),(1570,4169428083102863474750),(1571,563003283426680870),(1572,31133418946813199999303688),(1573,14056855885013754445856),(1574,29319919527919614859411478),(1575,31133418946815949248544800),(1576,1121531563320475817),(1577,9076798002144061571255),(1578,210564866080828),(1579,4612122919272450531357),(1580,1139547611433148632),(1581,4612100396326377119773),(1582,74356907868128918732193926),(1583,9076770979996205498502),(1584,1612349146651181143),(1585,118757994332295),(1586,14496702599),(1587,1612350795918622799),(1588,1720437186975481918),(1589,815243900524462120),(1590,34156213124709237045723168),(1591,972895727750545543),(1592,562165247648998981496703378317034425663532),(1593,1661888742552027174),(1594,92369513922600),(1595,136901480038575),(1596,31133566520768538924982354),(1597,563006584780415061),(1598,1139547611433148645),(1599,9076770979996407218326),(1600,1860043277731553318),(1601,1540287703718486038),(1602,108205613039440712989982783),(1603,104465886789671),(1604,307042983687519092713074475045),(1605,1612349146651205719),(1606,9445872508950931742893),(1607,1724940787072729168),(1608,463926292661288996),(1609,9445872506202488479932),(1610,8191210153272293900423),(1611,197370525368382),(1612,3984951637365402255428),(1613,4169428079254438199318),(1614,1044935730206638215),(1615,1603340847884836900),(1616,169328817659957),(1617,1108007568621101266),(1618,140754200477909),(1619,77380144848956864486310063),(1620,1139547611433148648),(1621,1153045214564942040),(1622,3579082729299630407709),(1623,3579060210201981927453),(1624,3136315825087490465842),(1625,1333088032106094600),(1626,8302034753247350751377),(1627,1116978477884170325),(1628,562996686826504221),(1629,116560313417863),(1630,812166045325699549844598210628),(1631,262470492037476332793527459884),(1632,1108001519562055830),(1633,9335065929974743187652),(1634,70126147164355531113824388),(1635,1441205211233746973),(1636,7711153400711058325512),(1637,238048294379570),(1638,1612356293946564646),(1639,74357129233564152391909510),(1640,226505100247108),(1641,2924853),(1642,9076770979996205965462),(1643,1540287703248683030),(1644,4501446951832616607794),(1645,1396163716931960851),(1646,1121518367435964566),(1647,9445854497302006997205),(1648,1441185968370745361),(1649,1657386792661942313),(1650,71335183677961894102401192),(1651,210014909087799),(1652,14094924823110016024614),(1653,9076798002144061571207),(1654,999917878962151559),(1655,1121518367436087431),(1656,16712007895),(1657,9445746397716004733009),(1658,1121528813937500375),(1659,9335137996365948010660),(1660,119989097627488584571437060),(1661,9445746397716005191837),(1662,170427993702422),(1663,170427993726998),(1664,1153058409979617496),(1665,238047958810662),(1666,197366028582950),(1667,3800466176181476450345),(1668,71335183677961894706446504),(1669,4612181467719021535264),(1670,972895729294057607),(1671,13134545706773861802025),(1672,1130525566757953671),(1673,15385134050509878386741),(1674,1153045214430691536),(1675,1860055372158091314),(1676,1400686560898859058),(1677,14315123789751604518916),(1678,1121528812662087849),(1679,1153045214564909264),(1680,9076798003793396162710),(1681,1107986124788383891),(1682,202317723713553),(1683,14295212093),(1684,1711436585126035509),(1685,1013431976379072695),(1686,93096364764195256132927541),(1687,4058720597062372016160),(1688,136904768684247),(1689,136904768684215),(1690,1477224662940442631),(1691,1603336999258464292),(1692,7932955736241568268438),(1693,13826056359),(1694,74356907868117922542313622),(1695,2150158270771006118239627001348102),(1696,8892344050210917433480),(1697,226503556562992),(1698,4612235510914549547037),(1699,139104932864215),(1700,7870515798429769397531877688434732),(1701,188569935560742),(1702,131951059804241),(1703,193520556802065),(1704,549495783079452719),(1705,140754200363233),(1706,1657386792662081584),(1707,130306356584580),(1708,1950091627557437476),(1709,11363478105322022117412),(1710,1121528813937500376),(1711,197366028607526),(1712,9335178538108174434461),(1713,9445746396616225054880),(1714,1878054926790836274),(1715,61147003104703471915626179280941482012),(1716,169880721203282),(1717,237502900961340),(1718,123155436830816),(1719,792375319181330021054232731685),(1720,77380144799411770892746909),(1721,61147003104704680988997221355635703874),(1722,1711436586065559597),(1723,93702007797182400056147986),(1724,999917878961823879),(1725,999917878961578119),(1726,210014103625815),(1727,262472003526792244406432153644),(1728,209461126332464),(1729,9335174030110970544343),(1730,1139547611097399511),(1731,14564368470),(1732,136349979033732),(1733,1044935730676441223),(1734,1121524411662123108),(1735,136903760986196),(1736,9482747966750479745108),(1737,1121528263174127700),(1738,1139547611097129129),(1739,16644284550),(1740,12876304794493026664514),(1741,1612345298024448007),(1742,792726454291169425),(1743,792726454156722215),(1744,1134986279256858705),(1745,1121528813467664553),(1746,1134990128218931324),(1747,1319590975911280644),(1748,972870438983221393),(1749,972870438781894801),(1750,1720435536634175550),(1751,8707894634869595381927),(1752,4169459609949992108080),(1753,3579078225700204462112),(1754,1720435537305329726),(1755,972870438983221383),(1756,1008926177124515936),(1757,262470492037476332790507159556),(1758,122113314174699270299787296),(1759,1477234009930588228),(1760,1612349146650796070),(1761,999917878961954963),(1762,1387164214124494889),(1763,562997787881807901),(1764,8191327264457878585478),(1765,103915929854108),(1766,119687567288493311217205314),(1767,169328347856925),(1768,262470492295739758674184388614),(1769,1441205211233591313),(1770,1139547611097399479),(1771,12545173132139743846429),(1772,15976758422209103831069),(1773,1657386791655301168),(1774,4612122918174616887351),(1775,118757994422408),(1776,1711436586065633325),(1777,11437445230550093045801),(1778,2150158273491163044391432973639684),(1779,1720443784716410942),(1780,18777597050402363529304283675741339692),(1781,229254953082962),(1782,20771479616327491572077834781940203566),(1783,1612349146651090995),(1784,3800484193329906098217),(1785,10920936392637465042952),(1786,1612398075589746789),(1787,1477237308465479748),(1788,1062977070778040357),(1789,115461750888668854173417566),(1790,1711436585125773371),(1791,61147003104702565368812895754579968066),(1792,13577884562641187070032),(1793,8191336257911895941255),(1794,135255031472341),(1795,208915598762037),(1796,972895729294246024),(1797,436896997308817430),(1798,109412279885958),(1799,1387164214124421149),(1800,169331569106989),(1801,208915598770235),(1802,74357129233564150579642518),(1803,115465624150921100168716350),(1804,12752183462),(1805,12282282047),(1806,262470492369558261266127536146),(1807,1616839000034082869),(1808,1860043277261791294),(1809,1657386792192319536),(1810,1445712111543705662),(1811,144296839210555928168030771995941166981159),(1812,1842030525804879918),(1813,115465624466195064988426334),(1814,169328347815977),(1815,176475643240501),(1816,32989040255024),(1817,10920963408737201324040),(1818,1720437186371239983),(1819,68723168157744),(1820,9297996782198054027428),(1821,1319612968828518444),(1822,1711436585126027349),(1823,130881457447797740938911782),(1824,421967748591690496340153399992239440052228),(1825,7305658333200229924999),(1826,210013029638203),(1827,119688268305299409180672066),(1828,9335079443514820132892),(1829,1711436585126035507),(1830,1441185969176182829),(1831,1531274456545771597),(1832,1477228511097069575),(1833,13208364209364596613161),(1834,77380587593330983257538729),(1835,981897982156111924),(1836,14905446627756328017964),(1837,1878056576125411410),(1838,981897982156128310),(1839,1135026966690889852),(1840,119860593524838),(1841,1914091971422289968),(1842,981897982156013608),(1843,67103426489689768914469006),(1844,67103426701361150826791047),(1845,1387176309222187044),(1846,1819512527668027438),(1847,756690507694317608),(1848,1540278906819895303),(1849,1603338098971279396),(1850,10805313564),(1851,10804756496),(1852,6494042131851214160008),(1853,123155839500384),(1854,1085469776657326242),(1855,1031427681043259561),(1856,105015642783906),(1857,981897982155915292),(1858,1387164214124494893),(1859,111231801238099578249814044),(1860,17614319690375003757757909580850020358),(1861,792729753027379335),(1862,6896281735733863701920085933441030),(1863,32039855016569794759639046),(1864,841831266569075158925791346694),(1865,100616858026146),(1866,9187564012436163166344),(1867,567608602364085761357231023489148872966150),(1868,1000371018179327175831755505717),(1869,9335137992517053178016),(1870,1657386792527462447),(1871,3800452665383399751688),(1872,127555631128711),(1873,534845109331796899711249580086),(1874,93098061459254595981475844),(1875,2150170653798582344832527269773318),(1876,227057339318327),(1877,3800484190580791099414),(1878,1616848896913981462),(1879,54405720621265925586714646),(1880,1589832798251384880),(1881,9187491959238963527804),(1882,4612140932572992127036),(1883,1544796801508032550),(1884,1135000024628928636),(1885,4612194981814827728934),(1886,2150170652891482066175843270770732),(1887,9150598491985956929693),(1888,9150287690828062826578),(1889,1116978477884153938),(1890,1117016417277452433),(1891,563003285574426679),(1892,77380144799410672119316625),(1893,76473450434699700238286993),(1894,1540367417841696790),(1895,9335119980315284979874),(1896,1116948238764253206),(1897,1117016417613070540),(1898,168797668312490710580357389383408701423644),(1899,9335178533710396661980),(1900,176477321183300),(1901,9335137994716478775460),(1902,34155954888303855178235972),(1903,37783101282031965672456260),(1904,8412417927879613669461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695783,get4 s2695783 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695783 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ec510817f1dc1 0x170c2d04a2189a2 0x14a42238ac50bda 0x3b84550889e9dc3) (w 0x2ec3e188b5067a 0x288445580b31d72 0x30e2268c04d09a2 0xc8476e4a21888e)) (q (w 0x2a861f788951136 0x1ee410ec4690439 0x2ea46444ee19162 0x2e5c28285011b7e) (w 0x23545e88a730e6a 0x232437e87011232 0xc8477084f5067a 0x114c55084a507de))) (q (q (w 0x291476e88449543 0x345276ec3ef107e 0x3b863d286190712 0x1bea771ca7b0e85) (w 0xcf466b83590196 0x29cc77183ef0642 0x102437786f511b2 0x28842e08ee108ae)) (q (w 0xfbc31884471b46 0x180450b8aa09dc7 0x3a544f54ee58176 0x18bc2f680fb1312) (w 0x3b942e38aa10a56 0x2fc77180bb0c02 0x1b243a945c78166 0x4c469283031543)))) (q (q (q (w 0x3a2c11682430f2e 0x27ac6c682e70af2 0x15c42f688a7056a 0x18c42238da31442) (w 0x3a2e05d87b70fca 0x11a4450833d1959 0x2fc3758e8b1126 0x171c41e87b70166)) (q (w 0x32422e3c3ef0176 0x246c61e4cad87de 0x30f2745ca3b1237 0x1ee444a88b108d2) (w 0x1ee44d788949d2b 0x3b8c1f78c911dcb 0x5f40b080bb0166 0x82402684d10b8e))) (q (q (w 0x30f448489fa9dc7 0x37442074909914e 0x1c4c5c980cd1232 0x30f41738135189a) (w 0x242419c833f094a 0x285c45383ef08d2 0x242405d87b69213 0x3492484ca211126)) (q (w 0x32bc4494c4d8e8e 0x111c6d185709dcf 0x9ec3db8ee70c62 0x2424450833d0176) (w 0xfbc2e38ee3107a 0x1344026820908a6 0x5fc4c4807a84f7 0x17c18c89fe80f7))))) (q (q (q (q (w 0x5fc059807b00c6 0x134201827b0a52 0x244c645404d89a2 0x335c4ea88e484f7) (w 0x14ac31785ec89a3 0x143c0158d568ae3 0x24262e185c78a22 0x244e1a2819b0519)) (q (w 0x17e412f8c3717cd 0xa1c2db86269313 0x30de6028b5093ff 0x31c25d8c2491761) (w 0x66428e4d57954a 0x153c6f64ee38afa 0x20d45888cd69bdb 0x124400a4b11904e))) (q (q (w 0x37446044ee78906 0x12a43bb80cd019e 0x10046f384d10956 0x20d441685f105ce) (w 0xfbc2238da3104e 0x100476388228803 0x20c4104881908a6 0x101a200c04d105e)) (q (w 0x2a841824b25964a 0x115c37884069dd3 0x3b844128a431752 0x15c42e08529105a) (w 0xfbc2238a210bda 0x1bc63188835104e 0x163c0e5852b1059 0x14040b0818d009e)))) (q (q (q (w 0x3abc7558b1106aa 0x209452184f5159a 0x20d4413882f07de 0x20bc37884008b1f) (w 0x29cc2c746f1809a 0x233c37e870111aa 0x1343788823094a 0x28ec6df87f88b1f)) (q (w 0x1c04326891914e6 0x232474f80190dfa 0x1e22566c3ef195a 0x1b446df4b11826e) (w 0x2b344134cad8746 0x12942c780cd019e 0x208c104881908a6 0x13452188250de2))) (q (q (w 0x14340c0838a8413 0x1f2463e85c31db6 0x13ec300882d11f6 0x20d4544438b8a52) (w 0x209c4268c608b1f 0x1cd43be8a3f0b66 0x12942c787010e4a 0x100c417838b0b1a)) (q (w 0x1bc441184010412 0xc8476f404d809a 0xe2e19889e68413 0x1c9439a877d15b5) (w 0x12ac2c1841b0e02 0x111c2f444018686 0x163e5c685d91136 0x2114378c4471b45)))))) (q (q (q (q (q (w 0x179a2c7c58f1076 0x14a40bf88fb9212 0x18c02f8318959b 0x2cc293807b1db6) (w 0x124475f4adb82fe 0x2c961908b249d57 0x1adc39a8def050d 0x3abe66b87050e02)) (q (w 0x3afe240848f1cad 0xc841f7890f19ad 0x3b860b08c909dbf 0x2da4027818d038a) (w 0x3024369873106b2 0x168c4598321067a 0x3b840e54eeb87de 0xd645b4804f031a))) (q (q (w 0xcf460486d30e62 0x1aba770c32107de 0x96417382871812 0x3bb60b789749813) (w 0x2852777ce470c8a 0xce455f89d593aa 0x33c77783398956 0x3b844594eef819a)) (q (w 0x3022775c8a91dd6 0xfbc7774c0987de 0xba41094eef8642 0x38440b787610427) (w 0x1ddc37c86ab04f2 0x3846205899b0d82 0x2ccc3b5892d0815 0x3bce1f78ef18642)))) (q (q (q (w 0xc8477985b31931 0xb0c779c54907de 0x326277bc04d1deb 0x3bdc4614c998642) (w 0x3bae46388a91dd6 0x2c438d805f18c5 0x2b4473a87bf0172 0x3a72568c447097e)) (q (w 0x3bc45684c63846a 0x17c402682c307de 0x322a74ec63515a3 0x22d42bc83211c3e) (w 0x2c475c4e1f809a 0x3ae60a4844701fa 0x2e475c80dd1b49 0x13470f8da58ebe))) (q (q (w 0x3bc619e8ba89c3f 0x102c4bd826f0ddd 0x18d470f88c484df 0x1baa70fceeb1d3a) (w 0x37c05888ff00be 0x2bfc3db84470172 0x16445474aff87de 0x1dc431382ff0b23)) (q (w 0x25ac35588f10d82 0x96417382730d42 0x18d44538aff107a 0x22ac2f8804d0586) (w 0x3a0270fceeb1c3e 0x21ac4af8c9d02f6 0x1f043fb80b10172 0x18dc29385f115ae))))) (q (q (q (q (w 0x3a764638e1f009a 0x7260bd8b770391 0x2dde122824b0de5 0x1c943708cd7075d) (w 0xc7425584a90dbe 0x302442c86af0d6a 0x17c412c83ef050e 0x3a9c2054c0985ce)) (q (w 0x1aa44788981157e 0x191c139845f0d42 0xfbc60480cf019a 0x96416188691dd7) (w 0x3baa77bc04d09f6 0x211a775c2590586 0x387c4638e9d1dee 0x14a42238d329d3b))) (q (q (w 0x35c05c87209def 0x302456b87ab01ba 0x1342f88ef708a6 0x1de277cc0cb09f6) (w 0x3a0450647bd8f7a 0x2c405c8ea29df7 0x3bac56b87ab0292 0x13422385f108a6)) (q (w 0x387c77c8ef709f6 0x2e43874ea39d3a 0x373c3e180dd01ae 0xb9c14386af12d6) (w 0x32c77b884904b2 0x35f474640d7809a 0x23c44c080cf019a 0x100435086a91d5e)))) (q (q (q (w 0x9641738dcf0af2 0x3ae442487c3116a 0x1341f784471a66 0x1342746c86d0a52) (w 0xa4c63082df0b66 0x326c380818d0e6a 0x13462bc83ef19ae 0x3a8c46280d71d19)) (q (w 0x35e70f8e9d0c6a 0x24a70fc5c30a21 0x2da4459409381ba 0x35c31c4e8d831a) (w 0x3b1c75a883c8c73 0x3a7623382c307de 0x3a8e4498ee11129 0xb0c1f78a591375))) (q (q (w 0x1347518a5988ce 0x13f43034ea38a56 0x25ac46e86df04e2 0x3ae677782f289fb) (w 0xb9c27e86af050e 0x20ec44982590be2 0x3b8619a82c307de 0x18ea74ece9d0099)) (q (w 0x3a8e31c80d71d46 0x1bf2777cc9716a1 0xfbc19088c91336 0x232277bc4a51156) (w 0x2c2c18a427b84f6 0xadc586827a9df3 0x119422c8ef7057e 0x1294455886d07de))))))) (q (q (q (q (q (q (w 0x31e61f78c789def 0x13425288b51dee 0x3a8c45580d7113e 0xcf453a8a669d47) (w 0x299e1f78321079e 0x284477bc9711b9d 0x243c4644efd84b2 0x362a77fc3ef0642)) (q (w 0x127409d8e7b16ee 0x15845064b778fc2 0x102c314831b05be 0x1bf439289190efa) (w 0xcf43da8b770836 0x1f8429483ef15ae 0x37c31d88950be2 0x35c31c8ea3009a))) (q (q (w 0x3baa5bbc04d14b2 0x35c41d804d09f6 0x2dde5bb84531d46 0x72c110c2210359) (w 0x332c3bf4f01839e 0x191e16186469e07 0x29640264f0588ce 0x13c74f4b7796ee)) (q (w 0x15840bd831b039e 0xafc58645618496 0x12942b08efa9d3f 0x1fec44f85290c76) (w 0x3a8c1f780df116a 0x18e631c8b7701ae 0x1a746e887f9080d 0xafc15b8c2b1326)))) (q (q (q (w 0x332c35b89190efa 0x33c38286fd0e4a 0x382c5448401019a 0x13412c83ef05ce) (w 0x3a8e45a8e0b867a 0x227c31c884910da 0x255a06bcb7701ae 0x155a31cc47108be)) (q (w 0x2ad446445dd8bba 0x16cc35d4ab5879e 0x1aee408833d1192 0x38aa5bbc579094a) (w 0x1c0439287350efa 0x3c2664888b29e0f 0x71429381611152 0x6941778e7d039a))) (q (q (w 0x1fdc058886b12be 0x17c6c44f0b8172 0x34926c4c0b91e16 0x9243bd879f0e9a) (w 0x22cc0e2857911ca 0x69416f8e8102f6 0x1fdc058886b12be 0x22ca785c8c30172)) (q (w 0x1e7c786c2410daa 0x3c2c787c04f00ca 0x36244618ef51152 0x17c41f78ad70f82) (w 0x1aba6c4c04d118e 0xfbc604828709fa 0xb9c12c85f10586 0xfbc75c8eea89fb))))) (q (q (q (q (w 0x211c27e85f10586 0x13446388691b12 0x2ba677b8ae889fb 0x23cc5604c0984b2) (w 0xf7c2784d899376 0x35c5c684fc9d73 0x3bd637884fc971b 0x373a77bc73116d1)) (q (w 0x14a45c34f1192d6 0x3bd45688afe9e27 0x2bfe06b84fd1e26 0x229c41e8a711b19) (w 0x111c2f6852915a2 0x2bfc27e80d7009a 0x111c4ae4ad19dea 0x9646d28cb095ff))) (q (q (w 0x14a45c18aff1092 0xfbc56884470bda 0x2b4627e80d7009a 0x226c6d2ca5d1de1) (w 0x82277aca59112a 0x3bd4026420988ce 0x29644494ef5971a 0x13f4789804d1dea)) (q (w 0x13277acad101ae 0x3a72770c4fb1dc2 0x20ea74ecee109f6 0x179a770c4531dd6) (w 0x29647704eeb8a52 0x3bd4568804d1d3a 0x2e3453388c494b3 0x227c78988ab116a)))) (q (q (q (w 0x296406b84fd15a2 0x35c751884881af 0x29644368ad1113e 0x13f629588b081af) (w 0x29660ac815b038d 0x1bbc4c78ef11165 0x230c19083ef0816 0x2b465758c6894cf)) (q (w 0x35c44e863314cd 0x2bae2528efe94cf 0xc12533ca671166 0x8d42c086771d0e) (w 0x2e5473886870c7e 0x1adc46c874d141e 0x1bbc37a82c10d92 0x102c658816f0df2))) (q (q (w 0x96419083ef12ea 0x29d44bf467785ce 0x187c2f78f0a92ff 0x1bcc16c856b01f6) (w 0x2d8427086330fee 0x29d60a180df09b2 0x16cc0c68e1b11c9 0x263c4788c610a46)) (q (w 0x7125c6c579067a 0x194749817b0492 0x15ac1038b6c9d0f 0x4a416f8e810c4e) (w 0x2ae01280c90156 0x28c1168ac91b5d 0x148c39a877b0156 0x1e7c0328e87031a)))))) (q (q (q (q (q (w 0x1d1c2058d250636 0x15e453a8b8d0dde 0x138426c88b3067a 0x1fdc1f7840309ca) (w 0x50c06f86331186 0x2ac78788fe8157 0x18cc461826d01be 0xcf4783841a8157)) (q (w 0x81e46188b30193 0x232409b83d10ecd 0x37c4d788b30d0a 0x2ac44e84a507de) (w 0x100c20b80ab0892 0x112600c83588157 0xadc35b8a7311c6 0x32c437c86f5057e))) (q (q (w 0x136612c89750816 0x374425485f71021 0x3abc06780cd09b2 0xfbc19e85790802) (w 0x1a0c0cf44e185ce 0x1a8400286ad11e2 0x9644ba82750646 0x138445944e585ce)) (q (w 0x18cc461868590d2 0x22ca3b3c04d01ae 0x1d9c44e88691c16 0x35c45480ab108e) (w 0x1aba055ca67009a 0x3a8443547679e22 0xc12533c0b90162 0xbfa53ac1370482)))) (q (q (q (w 0xc7434f46598cb2 0x2464564c40b0812 0x12ac06b860107de 0x374426c4b6d8952) (w 0xa1c5ca8e710832 0x12a45b686af0dfa 0x13412c83ef0956 0x1d341074b6d85ce)) (q (w 0x283c0cf86870ef6 0x83e002868305ce 0xa1c13982f70999 0x236435b86ab0e22) (w 0x1a1e12c88cf0e0a 0x373c2058ed50811 0x3a226d7c96b1232 0x11ec20f4e87864e))) (q (q (w 0x1c946e7840b0812 0x1abc35a896b1232 0x107e12c83ef050e 0x3bb223dcd650eed) (w 0x90c0f44d658652 0x1e3c4674e898492 0x18ac28c819e8f1f 0x1a0c46c88f11512)) (q (w 0x5bc35b8005141e 0x102c4ba86f90dde 0x33406782e707de 0x36cc49040058cce) (w 0xfbc15f82f70d3a 0x16dc1378e10833f 0x9be12e8e870b76 0xd7c34c854b18c5))))) (q (q (q (q (w 0x1aac2c3864d0c8a 0x32c437c82bf056e 0x40228cce870816 0x1672080c273056e) (w 0x1d2428c4587846a 0x1a6a137c26f1b5e 0x134445945198b0e 0x25ec2dd827689a3)) (q (w 0x120424787688b0f 0x1e7c1248e928d07 0x71411683030262 0x1f04160858702c2) (w 0x13c16f84ed0926 0xd541ac8293077a 0x1aac4c78a731d1a 0x1be437786f50d92))) (q (q (w 0x1fdc1f783210816 0x227420c80cb093a 0x1f042498cbc8b0f 0x32c437a82c114e6) (w 0xc84490c89d0816 0x50c2c3884704b2 0xfbc44e8ed10832 0x127405580d7009a)) (q (w 0x258c20d4587894a 0x102c37788d912c7 0x161e2c383ef0642 0x15fc6d686b1041d) (w 0x6bc22c87f9160e 0x2a2632682e7009a 0x396265ec3210009 0x37c4234dad85c2)))) (q (q (q (w 0x12a4173841e9c23 0x21a43008e11083f 0x395426888c29cb3 0x102c204831b08ae) (w 0xfbc76686fd1232 0x161c45480ab108e 0x13472c841f01ae 0x134606b88690c02)) (q (w 0x3a6c76b83df17f1 0xd5418e8d7297f3 0x2e342bc86d10e8e 0xef45fc88c31166) (w 0x22a4434860109da 0x3a041dc812a89db 0x15741ec89a30b4e 0x2e3445943b98a4e))) (q (q (w 0x1da437783b91186 0x115c240848f0812 0xfbc25584a909da 0x50c24e88a90fee) (w 0xee620c80cb108e 0x1aa44c0844f1d4d 0xc8c32486811d4a 0x33c06681431242)) (q (w 0x134420c83b904b2 0x1340d783ef093a 0x35c2c380ab10d2 0x395410343b9913a) (w 0x2be420584570636 0xfbc46786fd1232 0x1022268ce11108e 0x1bf430c891908ae)))))))) (q (q (q (q (q (q (q (w 0xcf42b0841b015a 0x81c293855d1166 0x134406587f707de 0xb9c3c740ad908e) (w 0x17f473e44d184b2 0x15745fc8ed70b62 0x132276c7f70a4e 0x13b42b0c8c30d0a)) (q (w 0xee4056889d0286 0x35c05585871152 0x1f046b48dce89db 0x13b42d8c4570926) (w 0xfbc1dc80ad04b2 0x161c45480ab009a 0x1294056c89d01ae 0x299c29382068773))) (q (q (w 0x26bc3e0884701be 0x2b42c388a907de 0x3c0c49a42078772 0x310c4a985ef056a) (w 0x2ac06b856104b2 0x1341dc85871152 0x39f465344ed840e 0x20ca2b0c2d305b2)) (q (w 0x15742b08bfd1cfa 0xf2c63845618a4e 0x1c4c15f8993098e 0x1bbc48c8ccb11e2) (w 0x158446184090df2 0x115c24c84870ed2 0x21a406b82e709da 0x161c45480ab0fee)))) (q (q (q (w 0x3bf43e082590772 0xfbc02680ad040e 0x73c0bd88928157 0x3f420585e30642) (w 0x1e5403281410492 0x15e437787471a4a 0x37c77d8895171a 0x18bc44d87e107de)) (q (w 0x2b605580d70c62 0x33c137810b16d9 0x107c066862f1136 0x2b441d84a90956) (w 0x1804055863110a6 0x81e1f7804d01ae 0x1ed41608dd11961 0x107c06780cd040e))) (q (q (w 0x12a4255885307de 0x2b441d804d04b2 0x2ac06b86310c02 0xfbc6228894840f) (w 0x18c4173862f1136 0x18c410380ad1076 0x1294056c0d70156 0x1c6c0bd8c9c840f)) (q (w 0x3d405c80b11df6 0xc8445385291a66 0x18bc3f988450f7e 0x2be423480d70156) (w 0x1bf448c840b015a 0x9be1f78207119e 0x9243a18d8d1b15 0x1e6405c80b10642))))) (q (q (q (q (w 0x3c1c3f48efb0f72 0x2ddc41f43b981be 0x9bc51b83b909db 0x2b457c84690156) (w 0x246420588d90e22 0xfbc10388cf0dfa 0x362c4b48c9c84df 0x229c14c852904ce)) (q (w 0x1c6c77f895f034a 0x176405c80b11162 0xee64d788450f7e 0x178c6c581fb1939) (w 0x2c43a1805f01fa 0x3bec3dc813b0172 0xfbc06480ab0fd2 0x32605689af040e))) (q (q (w 0xf541208eb1146d 0xee406484ec8ac3 0x35c055862f07de 0x9bc0658207015a) (w 0x32410384d08193 0x382c458426f809a 0x32419a80d70c5e 0x238a1dcc0ab015a)) (q (w 0xafc15b80190d6e 0x14658897f0df2 0x2ddc27282590816 0x81c06683b9015a) (w 0xcd4064826f019e 0x161f781af009a 0x83c54486410d5d 0x2ddc002820f8646)))) (q (q (q (w 0x2b40d783ef079e 0x3340678335040e 0xee402680c904de 0x36fc3fc84c6800b) (w 0x6453987130c9a 0x25d44bf86f51232 0x33406783ef0816 0x2252056c3cf0d0e)) (q (w 0x2252064c5ed088e 0x13ba103c83f1882 0x15e435d426f888e 0x13465c3883e8773) (w 0xfbc48744ed89fa 0xf2402c45878642 0x19741af835906aa 0x36bc31f864d0da6))) (q (q (w 0xcd46e884d91aca 0x33420c805984b2 0x12ac254841f019e 0x180402681af07de) (w 0x3221e4c33501ae 0x145c507441f89fa 0x1adc3be86df0c5a 0x1c1437e87250bee)) (q (w 0xcf42008a1500b2 0x1e3c06780cd083e 0x163c12c82e70792 0x180402681af07de) (w 0x16600280d70156 0x107e2298d9510c9 0xc8426cc64d0621 0x13f66588cd90646)))))) (q (q (q (q (q (w 0x145e6ca8f13114d 0x145e28b8eff09d9 0x1a9441e84571885 0x13b42e0833d1dfe) (w 0x211429584a50bce 0x35c05580050a2e 0x32f2276c059094a 0x170c76d4517894a)) (q (w 0x58445888a11dd6 0x33428b8e0b09ca 0xfbc2768667019e 0x107c002804d035e) (w 0x16425280d70156 0xc845c68cd080b3 0xfbc7898c411126 0x14a476e883c883f))) (q (q (w 0x107c41d84470bda 0x2ac06b82070b1a 0x355a06bc059000a 0x116477d86b903d6) (w 0x233c61e80cb08ca 0x1bbc48c85870e26 0x2284190840b195a 0xcd43f4883f1e26)) (q (w 0x2ddc25280050156 0x35e1f7805901ae 0xee433b8d8d0191 0x2ac0d783ef0792) (w 0x13413f8453000a 0x83a002c0d700b2 0x199c05680cf019a 0x1425283cf16ee)))) (q (q (q (w 0x13402c81af07de 0x1606b827f08a6 0x179202cc32105b9 0xb6430e40c98a52) (w 0x165453084cc81af 0xb764c789cc841f 0x10721e4c1671c81 0x1d5420d441d9452)) (q (w 0x107e35688d9131e 0x13960b4832112e5 0x17dc46c8e1d13f5 0x9cc65884fd0d42) (w 0xa8c1e444ed87de 0x136437c86ef0d6e 0x1aac139827502ce 0x2a12151c2590df2))) (q (q (w 0x378a19fc193067e 0x176441f43c985ce 0x13f61e8897689b3 0x145e1f7891b0811) (w 0x21122c3c5251141 0xb722c7c83d0a4a 0x140c39687230d26 0xa9a16ec4f502d2)) (q (w 0xfbc74542a78d5a 0x29cc39a8a568c7f 0x13d437e870111aa 0x208c4128a4313f6) (w 0x190619e83ef0ffa 0x209c4118b771059 0x19de3a68d548cbb 0x1394342c5bb12f5))))) (q (q (q (q (w 0x1d6a272c1690642 0x228a343c2791316 0x17ec30e46bb9932 0x21e04381e88bf7) (w 0x107606781930839 0x273236fc58112ad 0x5a4359868f0e6a 0x263c4788ce88eab)) (q (w 0xec625b83b08eb7 0x2b923c7c56503d1 0x29f413a4833848e 0xb9c3aa8de291c7) (w 0x22546b087b88eab 0x373c48a8de2921f 0x29f248ac25905ce 0x3a04643491b926e))) (q (q (w 0x342459d4921836e 0x18bc2ae85c10b86 0x7ec28749378a4a 0x96c35e497599ca) (w 0x2c324c5c5bb04ba 0x18a6314862505c6 0x16cc2fc8b0d18c1 0x1cd43be8e2d0c52)) (q (w 0x1c9423284590d56 0x232435287050e02 0x215c2c389a3867a 0x28a625283ef09ca) (w 0x2f7251bce811579 0x28a45c34a5791e2 0x19044134a298c5e 0x1392320c4bf1452)))) (q (q (q (w 0xcf46834a2987de 0x199c06684ed14c3 0xfbc2528259083a 0x20f453088a089db) (w 0x6543fa4a679452 0x299c3fac819104e 0x310444946418c82 0x39d42784a679452)) (q (w 0x106c7248b749513 0x1ad435087251b9e 0x228419e8de3083e 0x96417384470286) (w 0x299c514883d1126 0x299e320862f07de 0x299c3fa8c411045 0x2bbc0a946418c82))) (q (q (w 0x2cec2e4850d0a1e 0x54e292855d0c5e 0x4aa3fac93718f9 0x1fd43204a679d02) (w 0x2b9662088088c83 0x9ba575caeb1019 0x106c0a183bd093a 0x37ac36986fd06aa)) (q (w 0x2bac404880d067a 0x2bae31783ef0642 0x190457587f51015 0x1fd622b86a48c83) (w 0x38b42328459179d 0x1614575c4a50d4a 0x15743fa8dfb0b06 0x1df438286ab067a))))))) (q (q (q (q (q (q (w 0x22a445988c90e4a 0x21a441788151452 0x190444e84a51176 0x16dc2a147f587de) (w 0x834575caeb04e6 0x1df43fa82b505b2 0x232438287250d56 0x26bc3e088b3067a)) (q (w 0x22ec1f7889d094a 0x20bc40a87f710d2 0x161463047f58c82 0xc6c72888b30ec6) (w 0xb2c13c81610a26 0x1bd4355898f14e6 0xb0420486f90dde 0x16c424985bb0f82))) (q (q (w 0x2cec4a985c908ae 0x157443488bb07de 0x1d8e3198a291152 0x23bc22784ab0d3d) (w 0x1aa446c89810836 0xc6c18e89330d42 0x113e25f860107de 0x1be402886ab1861)) (q (w 0xfbc227840b16a6 0xb6410688b3067a 0x21a445d810b0926 0xad451488a90fee) (w 0x20bc40a87f50ec6 0xcf435e444f8c82 0x58c0b3898f1166 0x97412d8a050dde)))) (q (q (q (w 0x16c430884090b76 0x21a445d83ef08ae 0x18cc51488a90aba 0x1544f245b18ec6) (w 0x97412d852116a6 0x32c419e87310b76 0x2e0418d88b31336 0x17f416d81eb0402)) (q (w 0x22ec1f785b11886 0x28a4454855d10d2 0x20bc3b182b50c66 0x190440a87f5089e) (w 0x113e09f84f08403 0x3f22d8cb1f193d 0x17f4767464181be 0x15a424c86188d3f))) (q (q (w 0x1d8e35c8aa48d7b 0x106a3fac5791cc5 0x24ce0cb83451d6e 0x24cc10382590839) (w 0x1c5c38385989267 0x36cc60d873b160e 0xbdc321869d033e 0x129430083ef05d2)) (q (w 0x67e15b82bf066a 0x1a742bf87f91835 0xfbc15f819f05ee 0xba41718335094a) (w 0x16661bc87e2833f 0x20fa4a9cce30b2e 0x2341824a058af2 0x87c35f81b500fa))))) (q (q (q (q (w 0x283c35986ad0d1e 0x39b43318581031e 0xb9c11e86490c8a 0x1e6c0b281b680fb) (w 0x340a046cb391dc6 0x6d65b9877f0b76 0x1e9210fc6ab1c59 0x111c22746638712)) (q (w 0x187434f862095df 0xc8c4c5469f85b2 0x198e33186189317 0x2be645083b9114d) (w 0x18a457585ef074d 0x1df434f8e2d041a 0x115c23284590d56 0x232435287050e4a))) (q (q (w 0x1fcc45b88b1067a 0x255a1d3c4a507de 0x2bae35583a31c5a 0x19643a9874705c6) (w 0x18742a382b510f6 0x192258fc23d0c32 0x107473680cd0646 0x9642768667015a)) (q (w 0x2c7c2e68c77107e 0x22b43f4869f041a 0x2ddc22b846508b2 0xcd41d38517079e) (w 0xfbc27284a515f2 0x1efc5bb87b8815b 0x2b61f789af015a 0x1aac3a68e2d12a5)))) (q (q (q (w 0xe9e11e86f90dea 0xb6c74082ad1579 0xab630c861d0ad6 0xb7c129c25311c9) (w 0xab42e685ef157a 0x2b2422b810b0582 0x12a441d83a711de 0x15e41dc84e10956)) (q (w 0x225c449823d112a 0x2b444d88530fc2 0x2b61f784e50c02 0xb640f4856f0c41) (w 0x12a41d38ac8855b 0x15e457c82db8956 0x22844518857114e 0x10761f784e50c02))) (q (q (w 0x106c43d834f0815 0x1aa446c874d1302 0x151c61886a10d4e 0xfbc4878619056a) (w 0xbfa487c8ad10b6 0x1be41d386c90c46 0x1dcc4564953847a 0x1dce29c853b1716)) (q (w 0x232412c81951a95 0x1dda57cc8b1108a 0x17bc20589351d2e 0x334487857f0546) (w 0xb9c42c820d133e 0x1fa4103869f04b2 0x8f449987730772 0x13ac1de849d15f2)))))) (q (q (q (q (q (w 0x31040a48aef066a 0x42c249841d088e 0xa8e25f83ef09ca 0x96420f86a11b9d) (w 0x22c43df8845067a 0x9646e7441d87de 0x1a7e3dc8207083f 0x1a7c2bc8d7d074d)) (q (w 0x1bbc35588f10746 0xfbc27286010df2 0xb9c493490f866a 0x1ee4103869f0582) (w 0xee424e8caa8d3f 0x243c47784570d3e 0x111c620841d047a 0xfbc05684bf0546))) (q (q (w 0x138462087fe815b 0xcf45bb80591012 0x200440783ef101a 0x293202cc0ad1026) (w 0x268c45840ad80a2 0x226c252886507de 0x2baa151c0590c62 0x1d4c3a382e305d2)) (q (w 0x129411e8d55133e 0x2a9432c441d879e 0x23c45e646598fc6 0x8f46aa841d0e8e) (w 0x1ae432c441d894a 0xa4c3478ad48cb3 0x58c7168e810d4e 0x20fc06f865903d6)))) (q (q (q (w 0x1ae473684ed0fd2 0x107429c85810afe 0x2ddc28b846508b2 0x8f43008335079e) (w 0x1d4a20ec3ef09ca 0x8f42cd8659043e 0x7a41338abc843f 0x2a8417f44ed9d02)) (q (w 0x1f8c55285970cb3 0x5045b084ed03d6 0x1ae410f83d30f2a 0x2b2406f84730582) (w 0x12a441d83a711de 0xee4270849d0956 0x1f8444b88950af2 0xfbc272841d10a6))) (q (q (w 0xe9e11e86310c02 0xf041d1857f1635 0x13861e38354883b 0xa8e02c83a70545) (w 0x20321d3c2351cd9 0x18c440483ef16ee 0x166151881300b2 0xa8e1f784bf0cb9)) (q (w 0x13c4137848f11d9 0x19760a184470c62 0xef4729894d19c5 0x20d4620865d1032) (w 0xa8c411884d104e 0x80402c882d0ffa 0xa8e2bd8de880b3 0x4dc34fc923060d))))) (q (q (q (q (w 0x24ce0b18270921f 0x286a4cfc92704f1 0xfbc16d491b9236 0x1b7c6d842db8c02) (w 0x145c0cf846508b2 0xadc15f841d094a 0xc144bb8138833f 0x29cc33d831d078e)) (q (w 0x1bd47368d7f0d92 0x2b242c086230df2 0x107430084a905b6 0x67c15b82bf0582) (w 0x67e11e83ef09ca 0x67c16dc3b91165 0x20bc43488bb07de 0x80402c88c3102a))) (q (q (w 0x25ac53e8272833f 0xbfc35f86c111e2 0x188e02881ba8a2f 0x58c36287e31cc5) (w 0x1b7e11e899f05fe 0x2a940b189c71c59 0x1ae410f83530dbe 0x12a44a9840b063a)) (q (w 0x67c45985790772 0x18041f784e5083a 0x8f441788691176 0x80402c88c3102a) (w 0x80602d886a833f 0x2ac210fc0cf067d 0x37c049433f8872 0x139618789608127)))) (q (q (q (w 0x38522acc1f10ab1 0x11d462d46df8bb6 0x25860068e6892a7 0x7724bbc5371bd9) (w 0x33c48941dd8a6e 0x267e2928b029227 0xa02151c5390545 0xbac4c442818be2)) (q (w 0x268e0b489cc9313 0x135a186c30d1c4d 0x2e2c6b344d786d6 0x27361858e96938f) (w 0x17b428480c10665 0x11042e28415071a 0x2bb42e0848b0c32 0x4f45d845c58c62))) (q (q (w 0x25861b58960949b 0x320226bc0bb09ad 0x32445a986ef0366 0x170c4cf4aa18826) (w 0x1bec0dd499f98fa 0x306a37dc0cb0d26 0x336c0464ab187de 0x23644c782a70e52)) (q (w 0x1bbc37a86b70d26 0x13d40ca83ef0df2 0xa9e22b8df0811b 0x2b4a208c3ef0821) (w 0x306a16bc2d70926 0x2b563d5813508d2 0x31a2575c12f16e9 0x27220dac579036a))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a4e4c1310476 0x6cc2084a45948a 0x1eda576c3ef1922 0x2be61f78893195e) (w 0xcf457c83211541 0x2a861f780bb1dca 0x313a581c403133e 0x22c4252813508d2)) (q (w 0x2c6e1f7889b0f7e 0x2af409a89f70e39 0xfbc5bb87b91d2a 0x27ac52849f79636) (w 0x1f8455e8c771d02 0x2ec58d823d13ee 0x27de58182631542 0x20ec25280bb15a9))) (q (q (w 0x31044fbc3ef13ee 0x163c5768a4494a3 0xfbc201858d133e 0x25841b44a45867a) (w 0x12042478e5d0166 0x12740a180bf09d6 0x20fc52288450772 0x1f3c22380bb0bda)) (q (w 0xfbc4fb863114a2 0xcf42088af893ef 0x267c05d8ee5032a 0x1543264a458806) (w 0xc8431f897f0ff2 0x1546dd463f87de 0x16642cd497f878e 0x1bd43a685970b33)))) (q (q (q (w 0xc14162810f081e 0x22c2528ced905fe 0x18fa550c89b14c2 0x199c45080cf019a) (w 0x234209463f94c2 0x1dcc31f8893112a 0x2a8411e83ef083a 0x3a5409a8966811b)) (q (w 0xb9c53080bb0f72 0x103a31fcaa1047a 0x24643a38a51138e 0x334398898f1d1e) (w 0x15e458285230952 0x65419e8913188a 0x1dcc27d863f112a 0x2a8411e808d083a))) (q (q (w 0xcd41f78601148a 0x592046c9f705ce 0x27043cd897b031e 0x5962db85b30bf2) (w 0x141c2dd81b31381 0x19341af83791932 0xc845a9835500aa 0x1ca453986f90d6e)) (q (w 0x10420d9c4130dea 0x2dac7654411832a 0x1e642bb814307ca 0x1e62283c8c90c5a) (w 0x12ac0aa81b3067a 0x8ec283849d0952 0x2f940b282ff045a 0x23c43948b951ce2))))) (q (q (q (q (w 0x1bd436486b711b2 0xc8420986f90dde 0x59615a82e707de 0x1bac63289c90f2d) (w 0x23fc05f804f0166 0x65419e828d0196 0xad40b285870f6e 0x111c16b8bd90bda)) (q (w 0xb9c19a83ef1442 0x267c4fb808d0c62 0x14bc2f641658806 0x5940468631088e) (w 0x195437d87048367 0xb5e45881951192 0x246453e89cd0815 0x1b0406780cd11e2))) (q (q (w 0x1dcc17f88590d7e 0xfbc16b841d0772 0x1dcc45b42d785ce 0x24645ca8e711d22) (w 0x1afc36086ad11b2 0x12ac283c3ef05fe 0xb5e17382d70952 0x2fc63280b30e35)) (q (w 0xad416b823d16ba 0x5940d9844715c2 0x2364fb808d0c62 0x24644cf84131015) (w 0x23241dc86fd1026 0x5961f78403094a 0x2343ff880d15ca 0x2340b2880c8367)))) (q (q (q (w 0x2e546d3817082cb 0x6464c86b703ee 0x324427a8b530df2 0x244c19e83210826) (w 0x16c635417187de 0x90447f80bf0f0e 0x12a475785070196 0x204c15a83b90af2)) (q (w 0x5c4405899f15c2 0x202431884470802 0x6cc173880d02ca 0x164136808d1002) (w 0x1e3a02cc3ef0806 0xb6430e86210bfa 0x14dc29d86ba811b 0x2f940024165800a))) (q (q (w 0xc8420986f50e52 0x228c002417187de 0xb5e4cf88448367 0x5961f7852902c9) (w 0x22dc44b8b771159 0x144208d951882 0x1ddc5e6450787de 0x20a444b8d13094a)) (q (w 0xfbc002853d0a76 0x354a283c0590a0e 0x1640b285070c62 0x242407d85ea8a0f) (w 0x6ca03dc07b02fe 0x594201807b02e2 0x38c202cc0590a0e 0x1a3c4d1407b8582)))))) (q (q (q (q (q (w 0x12c47694165931e 0x22ec055819e82e3 0x164296819f80b2 0x2aa0d9c059113a) (w 0x1a0a283c0591176 0x2d844f58ad309ae 0x258c24e80df0286 0x104c37788d90a0e)) (q (w 0x67c3fb83ef09f6 0x1640d98633108e 0x9f40c18b4e89af 0x2d8a283c2631676) (w 0xf642c485ad12d2 0x120419887690a26 0x2d3c2e18c43091e 0x27ac16882d51696))) (q (q (w 0x157405f87750a0e 0x100c31984d71152 0x164423819f0fee 0x2d1c37942d58366) (w 0xf1c6bf44d79d02 0x230c1f782da8a0f 0x325216ac05905aa 0x3c2445481831d02)) (q (w 0x219c0b080b310d6 0x50c5b089eb04fa 0x6cc16a849d01be 0x1fdc1f7884704c6) (w 0x1bba16ac059033e 0x22ca16dc6f91c7e 0x104616a841100b2 0x1044055c0ab1029)))) (q (q (q (w 0x3a3a208c0591176 0x334205840908c2 0x244c200828d05b6 0x1f04459833d032a) (w 0x22a456d85e1102a 0x67c45d83ef0822 0x230c0d982d505ce 0x3014290441180b2)) (q (w 0xa0c1a88a148a5b 0x1de434989cd13a6 0x17dc49a877f0eee 0x33c06683ef1d1e) (w 0x16fa1a8c2e710b2 0x16261e3864500aa 0x43c1628c710d32 0x17dc2c080bb0f82))) (q (q (w 0xbfc49a862b1c8a 0x1bbc36488f1060a 0x33c1a8840b0df2 0x22ec1f78859019a) (w 0x8f420e82e710d2 0x1640cf82d50822 0x29cc270835e86a3 0x102c02a86f50c9a)) (q (w 0x33c20c8e8f16a6 0xbfa20cc3ef019a 0x10245648305021e 0x1abc35689190d7e) (w 0x1a642c48d7e89c3 0x2ec3e0810f058a 0x1be4364830505fe 0x64c0c78e8f0816))))) (q (q (q (q (w 0x2e54143828b04be 0xd44254841909c2 0x21a445d83ef0c02 0xb540d984bf05ce) (w 0x104411e841d033e 0x1064146410f80b2 0xcf41dc81950952 0x21a445d83ef021e)) (q (w 0x8f420e82d505ce 0xd62087c0590822 0x2aa0cfc35512fe 0x16602c88bb021e) (w 0x238a055c1070251 0x1a2c34488f112d6 0x43e48d8300820f 0x255a0d9c22d1b3d))) (q (q (w 0xb44437428d8bee 0xf5454e8a7485ab 0x6545a24351826e 0x4460888a088823) (w 0x1c0435b8735178d 0x1d3435944198e0a 0x162666688e489c3 0x1a722dfc2671d11)) (q (w 0x2a622f0c239046a 0x12c4275462d85ee 0x174414b463f8902 0x2e7c0f446558b86) (w 0x32c67f466793d6 0x1aee15b85588d17 0x1a1a2acc25b0ab1 0x1a1e0b4896b11aa)))) (q (q (q (w 0x23b237dc63119bd 0x13a23c7c4eb0f46 0x1254732479787b6 0x3ac4266479b890a) (w 0x5740ad829890b3 0xc041d3830490cf 0x21409543a7954a 0x492471c4b710df)) (q (w 0x8140c548f991f2 0x7a248dc1c70046 0xf1c2ca42238446 0x14fe29f809492c7) (w 0x1a6a4b3c2391549 0xc1a4b4c2b9058a 0x258a4b3c30112ce 0x258e6be835f0a96))) (q (q (w 0xe9c4b381d11cd9 0x17602e8e42874f 0x276a4b3c25b04e5 0x8e4718497f87b6) (w 0x125c06b49c7857e 0x4400a831281af 0xcbe197832d06e6 0x3b60b4816301d9)) (q (w 0x33fc47486b1134d 0x2faa474c4a505ce 0x269e183830105c6 0x9fc229825901d9) (w 0xbb40c78a0281db 0xf3c11e869e9393 0x8f412087868d3f 0x2d4060874e939b))))))) (q (q (q (q (q (q (w 0x26e040809a93ef 0xdcc18b83131985 0xf7c008800b002a 0x122c2788d6307f6) (w 0x50c1b9c6330886 0x29161998cc29443 0x294616080bd0f69 0x702493c9270381)) (q (w 0x2d438d4a7584b2 0x15940fe85ac9533 0x2a7616087aa8acb 0x23640e085bd13f5) (w 0x2b4e39687230d56 0x14b22b8c4450ae1 0xa2654282890b72 0x1412296c19516d1))) (q (q (w 0x2da2542c16b064a 0x23644c78421166a 0x3045224ad5867a 0x2b6e222895c948b) (w 0x17b2570c2b504e5 0x172c5224ae5888a 0x2bb62e58cc2948b 0x122c33187a31489)) (q (w 0x1bee2e086fa8cc7 0x324c30e850915d9 0x122c30e86fb0916 0x323433345098882) (w 0x1bee12781cc8ccf 0x133a4b4c9691b79 0xc12522c3c508da 0x25a41728aed845e)))) (q (q (q (w 0x2be602b8cb292d3 0x492576c2e915d9 0x91c0f442af855e 0x20442da83b8848f) (w 0x2c0e6cc847c9023 0x2c162bd83431201 0xc1a58dc3bf0999 0x35f258fc2c5046e)) (q (w 0x30454c4b358af2 0x50404189ca9533 0x56c6ce87588107 0x4c004800f02b2) (w 0x272e0668cf88eb3 0x2ce629c8c8b1159 0x2cee29b85391c01 0xd6c1aa801b0655))) (q (q (w 0x4d406b87b88037 0xfdc49d40d78fd2 0x2d162d98ae68657 0x2f2c1aa83791785) (w 0x263c4788e16968f 0x12c47304b4f8af2 0xb9c1608a1296a7 0x202454b87a7026a)) (q (w 0x208c53087fc96c7 0x29844594b6b904e 0x2b945b6c89d102a 0x2dde408881296eb) (w 0x105c404880d152e 0x224c4958a6e9703 0x29be0ca8a611542 0x38c40de805500f9))))) (q (q (q (q (w 0x41c06780cd083a 0x5a417388e9047a 0x22b445088b1094a 0x1f619a8a6f112a) (w 0x1f44138a611045 0x2dd45b6862f1702 0x10845e9832a80fb 0x1a1c37e87311192)) (q (w 0x1541954107867a 0x6f4464842117a6 0x23644c78e2105ea 0x1cb43918ad30d26) (w 0xcae252833d02d2 0x1a8416f8c87161d 0xb042528e0f021e 0x2f145d54a6f826a))) (q (q (w 0x9ec22e87050b06 0x204419e8a8713f6 0x29ba543c135094a 0x2f43e04a6f81be) (w 0x20bc4238a6f1543 0x227445488151166 0xb8c174881c94df 0xe5c08783f5015e)) (q (w 0x1eac72e8a87026a 0x115c24b8495153a 0x18bc1fd831f020e 0x21142828a85193e) (w 0x5a425288110656 0x20643ff883d09ea 0x1114614883b107e 0xcd4300807d14de)))) (q (q (q (w 0xfd423d899280fb 0xc7c1cb8de488f7 0x140c5e58e6502de 0x13d440785470ac6) (w 0x115c24b8b62903b 0x2b843104993882e 0x1c8c23d881d1326 0xb9c4748e210d42)) (q (w 0x203454b880b09ea 0x207612c84171012 0x23c439489f91269 0x151c6e286a10d4e) (w 0x284a4c9c16904b2 0x125c15a8dcb01ae 0x35e30c861b08ae 0x1ee43bf82c11ab1))) (q (q (w 0x35c2f780bd126a 0x5a417384a51326 0x35e12c8a611142 0x24d60ca8d5f0a59) (w 0x207406b88951126 0x11141fd8b6b066a 0x1f4298852f0c5e 0x2bc1fa8bc481af)) (q (w 0x397409a8a87072e 0x125c24a8a9d0f56 0x2a1418f810708ae 0x1294195894f193e) (w 0x20643ff84f502d2 0x35c2c7883b107e 0xfec2c683350c02 0x14bc317844512ba)))))) (q (q (q (q (q (w 0x204203ec07d0a62 0x198c68a40af894a 0x338a06bc4430916 0x1d1c0de894f06a6) (w 0x1cc44c7869311aa 0x15e411e8ef10e72 0x22a440a88c302d2 0x1f451080d70c62)) (q (w 0x35c2e288b281af 0x171441740d780fa 0x1f6061807d01ae 0x35e09a81370f01) (w 0x2a02083c2e70ffd 0x319454c43538eba 0x1e9a298c79d07f7 0xc7c5a3475d817a))) (q (q (w 0x234c3158401161a 0x1b44408833d10c2 0x379240ece210e46 0x160c5a3831f064a) (w 0x20743bc87331916 0x1a8436887231d0a 0x23a423d88111c42 0xcf412c84a505ce)) (q (w 0xc84609447b89ea 0x22dc1e78b3a903b 0x2e3c2de897a91d3 0xa4a4c9c1690642) (w 0x10944ca4a139a76 0x265646e8e06884b 0x1b7c16f849d0c55 0x23944564a6f8526)))) (q (q (q (w 0xb7c69e4a818a7a 0x1d1c4788a6f1502 0x361444b88b711d2 0x39c2ed85391882) (w 0x176c69e4a81887e 0x22b2542c43f01ce 0x63429c853b16e6 0x147a543ca8505be)) (q (w 0x10ac19b88ad192e 0x14e429e8a87093a 0x63421f80e70a76 0x1dda28fca8505be) (w 0x98c4148a6f132a 0x2a0445f851f0532 0x39c2ed8539087e 0x182a28fc8411176))) (q (q (w 0x2744204460b8642 0x2a063a68d72932b 0x287a28fc51f1111 0x217a542c46f059e) (w 0x18d4462418f831e 0x1644313485f913e 0x1a8435588f10ee2 0x17c412c82731c62)) (q (w 0x38425a84f68b23 0x1e5e25b8796950f 0xa6254bc37f0aad 0x32ec74082630dca) (w 0x1dba372c95f034a 0x22044dc846f0e32 0x166a38cc8731b2a 0x1b143a6887d167a))))) (q (q (q (q (w 0x21f412083d50606 0xb0443981350e32 0x10bc25d834a8e33 0x1e444c78c4c95a7) (w 0x2cf443a814116a2 0x14ac2948b3710fa 0x6341348d330e16 0x176470c829712be)) (q (w 0x1c62570c0df10ee 0x1e4447f8ae105be 0x1b2c40f87b10282 0x37c320813b0dca) (w 0x70c69946e58fb2 0x17c38582690532 0x176406f86e500c6 0xbb40cc8eee8dcb))) (q (q (w 0x1c662408caa85db 0x211c12c876719fd 0x5740af85d48ecf 0x207c02c882095c3) (w 0x714285818a9677 0x23545e5450b839a 0x2d8e1908bca968f 0x2dae3ee80590fb1)) (q (w 0x276a579c5db15e5 0xd2a4edcbed00b2 0x1c625b6c3ab0022 0x17045894b75895e) (w 0x129c2bf862a9627 0xb1c15d8d7e9703 0x2e2e31e8620970f 0x235439981b10a05)))) (q (q (q (w 0x15e455387770ef2 0x6c62a484f5115e 0x10a2499c2cd1265 0x79a5c6c315062e) (w 0x20da0f3c2e70be2 0x156a5cac83900b2 0x282a2adc69d0e7e 0x1ce434986ab1ab6)) (q (w 0x63440f8b6902d2 0x2af4149829b04ae 0x282e06f85d905be 0xc041828aed0d75) (w 0x253c64f86bf063e 0x5a4252832b1c42 0x1bfa35dc60104fe 0x199c25284571c42))) (q (q (w 0x282c35d881f1696 0x21f42ec87d901be 0x1aee43a86011b22 0x1bfe223863512b9) (w 0x50c14c8b1d0d95 0x176413180bf11ea 0x48458e48f5888e 0xa645c286cb1af2)) (q (w 0x363c2ec826301ce 0x36443334b9f90e2 0x132460784571102 0x250471081350e22) (w 0x21f455e8c7705be 0x98c1368877015e 0x2e7c47a8873094a 0x18ec2f346678fb2)))))))) (q (q (q (q (q (q (w 0x6dc2e68c0c91eb 0x2e7e15a82fb0c36 0xbfc0e0822f0ab1 0x1a8418f8547173e) (w 0x253c64f86bf0d12 0x282c35d832b1c42 0x21d40b480df04fe 0x17646c7887718fa)) (q (w 0x31044398dd5100a 0x199c40f858d1b22 0x363c25288811b2a 0x22046208dd510e6) (w 0x7044e986d88657 0x388446686a10ef2 0x282c333881f0586 0x38b42ab455990ee))) (q (q (w 0x116c23586b90e7a 0x1d943508609151e 0x388235dc5f10586 0x1aec36ccb0f16ae) (w 0x212c2ac87cd0b06 0x1634333881f10f2 0x129443b832b01be 0x92c0bc870a8ab3)) (q (w 0x257c14b8a0d04d2 0x14ac06f85d90fb2 0x362c011870a82f3 0x9a4133828f1cfa) (w 0x50405140238fb2 0x1e4403281cf0406 0x21d2101c3bd07a2 0x13c56a81cf02f6)))) (q (q (q (w 0xcf426689df0e22 0x8c10184a510ee 0x201429585d902f2 0x2c43d842038ab2) (w 0x1f6477d428f826a 0xa3c5d387b08d77 0x92c101428f826a 0xa640d286bb051e)) (q (w 0x37c29581790046 0x21cc2ac88050bb2 0x343438540238dfe 0x26e20bccb3701fa) (w 0x1e443d8823b182e 0x5e409781410276 0x207c40287df0586 0x37c37f88730656))) (q (q (w 0x8c6c788710cce 0x8e0118d8f0dca 0xbfa0bccc1d10e1 0xf2c2ad42038586) (w 0x6dc671859702c6 0x1d6c06286890e8e 0xb8c1748293031a 0x8f443c8db105be)) (q (w 0x12742528178851f 0x31044398b3d051e 0x207c2ec87d91102 0x8c43e88770cce) (w 0x25720bcc6e5100a 0xa3e30080230c76 0xa4c1348b1d0e15 0x50c16f8021052e))))) (q (q (q (q (w 0x1764147836711fe 0x1b94402823d10ee 0x5e4161802310fa 0x35520bcc667103e) (w 0x2bc6c7428f98e6 0x21cc011887d10ee 0xd9a011c179088e 0x37c0114179847a)) (q (w 0xcae21d8da28047 0xf2e1b083850b55 0x2daa2acc5251989 0x29622d5c5c51a8e) (w 0x76471c46678a56 0x7960f2815902ba 0x71c780806504a9 0x56c0ac800f03b2))) (q (q (w 0x334c69b415b83be 0x8b4120875883b3 0x6a617381a883bf 0x240098b2d0e41) (w 0x5a40d44255801e 0x14ac37586e90353 0x4c538871b0a4a 0x1fa4161800f0012)) (q (w 0x1aec0f287ca8d77 0x1aee12a860119e2 0x1f943898a79164d 0xf3c1f6821d099e) (w 0x1fcc5708469026a 0x185436580170fc2 0x351c62c860f0c26 0x4c619827d0176)))) (q (q (q (w 0x564007800902ba 0x1aca0aec43f0bae 0x378c11e85790cee 0x4c29486e90e86) (w 0x876173800f0012 0x1d1c215898f1be9 0x36c46aa849d1352 0x105c2bc852f03be)) (q (w 0x2400986eb0fe6 0x1fcc10e87e9001e 0x351c62c85eb0fc2 0x1d5c173843f0bae) (w 0x4c004800f02ba 0x57635d87fb04aa 0x77e6f18c050a59 0x11ec71082c31a85))) (q (q (w 0x199c3f0822d094a 0xb9c0ef87c70de2 0x219a0efc7ed0fa6 0x4c39085d90126) (w 0x1b2a10ec00f0012 0x1f7400781e500b2 0x77c10e41e582ba 0x7943ab815d0fba)) (q (w 0x1fa40098009001e 0x332c3b841df8fee 0x8742f882590c0e 0x151c2ae87fb0586) (w 0x77c3f285250a1e 0x7943ab815f02b2 0x4c004800f0fee 0x1f8423d86ea82b3)))))) (q (q (q (q (w 0x1fb40ad85ab0a52 0x1fec13f815d0fba 0x1d5c3e9821d14e2 0x2400787f703ca) (w 0x56e0ac87f30026 0x1adc39a877f0b11 0x1ba40ca8de30d66 0x15e410e82e702b6)) (q (w 0x2400781e50eae 0x1fdc0ac87f30026 0xf845e040098fd2 0x4e1be8376801f) (w 0x13a20acc9070959 0x2b4c19f415b87c2 0x10e41fc85db01ce 0xe6419d835482bb))) (q (q (w 0x426084812682bf 0x35520efc3ab0695 0x306426341e59dd2 0xc742a788d0843b) (w 0x1a840b286a684ab 0xdde1c384ea82cb 0x15e42f88b090b2d 0x1c9c5b143878a92)) (q (w 0x11fc27543998ed6 0x26322d5c4af08f7 0x21aa307c43d01c2 0xc5c18a842f087e) (w 0x175c43546138012 0x184e20b89a90c26 0x140230ac45f0c11 0x11c412a434f869e)))) (q (q (w 0x1236246841484ab 0x28b4166816d1cd5 0x134061870a8ccf 0x184c5f6826d0dce) (w 0x241b7836306d2 0x78415982948cef 0x30c4ed86770bfe 0xda41b1836f0c26)) (w 0xc5c2ec82630baa 0xf0c3190012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,92915846799445),(4,163),(5,119860593524869),(7,8302034751047588880529),(8,119860593524871),(9,180326148710470),(10,119860593524883),(11,702641815212294172),(13,99143871148965503710101574),(17,136903426236500),(19,125355601207437),(28,1612345298024325127),(36,8191250685120124027015),(38,761166616981053492),(44,16979255381),(46,7305671852795540676743),(53,14315015698960621871108),(61,30240126926877),(62,1139536064345866327),(65,1085481871151014033),(67,837764099563708551),(69,8301967182757513920662),(70,77380587593326032367927453),(73,10134519862),(77,7674566190327542120583),(79,8892262985418631422092),(82,1270064574820999191),(83,15237379927543069720595),(85,8191340761509778399382),(86,12101573072442370629639),(87,62129319977047),(98,33249260523574189116170278),(100,9445854497301805596841),(107,85771571437601),(118,421967749017621098016838501415330152333316),(127,1139540462862303411),(128,93097692479337125516640283),(131,100066832932904),(132,549711270762787296477539614862),(135,423372453860253728),(136,8191174121176740053134),(150,67103426624814250410000526),(167,136901949841589),(168,9445818463007429492910),(169,9335174030110769184956),(170,9445818456959444779153),(171,1616859344019447902),(172,262472306053458114634320543810),(173,68010268698602297154076817),(174,118211795673222),(175,13209345994085242626116),(178,11400551763843150684201),(184,136354543165644),(185,10773348923201055662084),(186,10773348927599370608644),(188,4612194981814290841641),(194,8707908163811694452869),(195,810742502202318980),(196,1026915284316102788),(197,1026919682631049348),(199,2150098843603716459575852614696964),(206,262460819745340580137078677510),(207,446469242895869996771437017549746372493318),(212,3800484175735572308009),(213,95668787273862),(214,100067236438150),(216,4612194981816908365865),(217,761198506106298407),(218,4169428083101185531942),(223,170435509936181),(224,11363649245956354228265),(228,70126147164342885991891080),(234,1769972931565568044),(236,1391667816772050980),(238,279807395833728110513388732462),(239,14027382918),(240,9187302806954766811268),(241,3800277003554703802376),(242,4169459609947844509728),(243,4612194980714644955184),(244,102266259734690),(246,14020966716625668907040),(256,1116972981668618372),(257,1441220604396478512),(259,1139547601768284214),(260,4612194980717128228946),(263,34156213174251582665654304),(265,1720550987703746607),(266,1612345298024652847),(269,186923151433733),(270,3579091739247865626692),(271,3210102794234831904775),(272,100067437764742),(273,860289795288826018),(276,1139542110049312935),(277,7047444454062500708488),(287,508966136084504593),(291,8892168410377017901201),(297,4501514517372033531952),(298,14021056788619625930829),(309,837769598330101906),(311,9445854485756463677600),(317,4058747622509366665298),(320,4612109407375734775863),(324,31133049903827740552118294),(326,304565289076457720656460890156),(327,34156213151733582917926950),(329,104465886920854),(333,1107989974220185750),(337,279808000370424893023302664236),(339,8153924806872417345577),(340,126035017979635242799349786),(342,633901772789696058665725083805),(343,7010614031154278482062),(344,549711270947254737214635131022),(350,1387177408666705956),(357,1387137825308483613),(362,1139536062601142440),(363,76473745600614877771989046),(364,1139514621251829917),(365,12581143367518601535526),(366,3984960646211910934569),(374,4501501006575768625199),(377,37783433323425292444385340),(388,80273342496835),(390,17614360255194815450199064448174727207),(392,224307217989731),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(405,1121528813467656361),(407,1031444175731146949),(408,116561924366468),(409,125358017388676),(410,67),(412,562997787882020919),(415,122060220833975),(420,14362984647),(421,13826056326),(422,14362927238),(423,13134568224772871299143),(424,508960090381336593),(425,30527885972708529082277920),(431,15053020595190753755202),(433,923326993851793540),(435,4612194981814290841648),(436,932334193106534532),(438,13826056335),(439,986377388634980484),(440,37783433354955438108090450),(441,1139543211977121952),(443,77379554490087315038904480),(451,4612194981816908087344),(453,623994323909329235074583462020),(456,8744770122914773704864),(457,1067447680156934276),(460,1715930838569099349),(461,180326282944580),(465,227056735150159),(467,14906410425567597207584),(468,129661352860747545828704270),(471,218259904036963),(472,77379554463060768196919446),(476,508963389050642514),(484,1396172513025105961),(485,72846488539932025398100142),(491,2271892347914856037619194541916176),(499,594278926303732229409510375560),(500,2535576054278599099717986134999084),(509,1080982672120094832),(512,463918595878543422),(520,31133049957874784706830358),(521,186923755413586),(524,12654930343813439741990),(526,62128246087728),(527,169328482099229),(530,977399330800853158),(531,7933050320630171631750),(533,999917878962077846),(536,3121521),(548,1477219165248200709),(551,9445746396616225063069),(553,1491011),(554,139102919516317),(572,2150173130585465956269840052797468),(573,77379554490088964776173728),(582,8302007727800893079709),(589,623989487689483388551901577412),(616,1153058409374597174),(618,9335178524913900683425),(619,549700692145365843807141281937),(620,136905774383158),(621,74357239909522245437104278),(624,3023159),(625,11806195463339110563857),(626,32039670540121858879045636),(630,1121496924207546530),(635,1121518367436087446),(636,1720497661390233703),(638,1477234008655208465),(643,2292174757216165572668443964325932),(644,77380587629359780612186300),(645,586837986777181534616590286980),(651,423372453860253744),(652,1000366777087442415700165476396),(655,7181353014),(662,13208332683068834242601),(664,1080982672119824400),(666,881501563282706316697627066372),(671,45199228305374108293393178722989834246),(672,563012082741321798),(673,1720442134777831503),(674,188023401308247),(683,13429734148748914294828),(684,616566985794377865346520776836),(685,307042076882518952194490089516),(688,508967237542723601),(690,77380587593335930254500013),(696,1139547611097374889),(697,1135039063399170220),(698,633901471333153050184327233708),(707,1121528814003601508),(708,115465624150921100168511526),(709,16040706222),(711,9187527987483609169974),(712,4612194959274168213557),(716,500916249433740749382317311395753122725932),(720,636377351706831180215142916232),(722,136904097587398),(725,77379554476576516559511712),(727,72845344589573134576918664),(728,34156213174254881670037540),(735,6752314572629116993681),(738,139104932864213),(739,1044961022799675556),(750,277331515939669825596911108140),(752,1842034377115516977),(765,1153060607593504956),(773,37783101282035264207101981),(775,15101255878),(777,118207298977924),(778,14020088513048997437500),(785,1333091880732508167),(788,945823066051981443245023969324),(790,1387176309423513633),(796,2535563671855448907461402672087084),(799,9445872500154771898528),(800,118759538032776),(801,1751958533056086060),(802,1787965337157812228),(803,68725651447861),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(807,15385071001765033975876),(808,1878069770264739893),(809,188574432215095),(810,124807321936022),(811,1391681010508931132),(812,202864056565808),(813,563003285574426694),(814,9335174021313266614324),(817,633901773527669425848832401617),(818,3514641),(819,114859316620751259287593005),(820,124826092160020613624643610),(822,3514653),(823,3350807),(824,3350811),(825,138546787287092),(826,3547421),(827,815244451085598852),(829,3318049),(831,3252517),(833,1139547060267884750),(834,3726625153942196477988),(835,126039962567322489535766569),(837,170434436194357),(838,3449129),(839,3481897),(841,3547433),(842,14352044320389790793794),(843,14499618272979467206722),(844,1783483730447679532),(845,1819512527466643500),(846,1842030525603495980),(847,4169401061503286976544),(849,4611965271844411719712),(850,436899747228983366),(853,3547445),(854,3383607),(856,3137847),(859,3547447),(860,14942340130748496445506),(862,9445872513899338244253),(868,3547457),(869,12147802196),(871,11990861078954968186946),(874,4169428079251954999304),(875,1481734860644696132),(876,15237834846086183501911),(878,3318109),(879,8191327264456335212694),(880,14610298737421724516418),(881,1896082519909613618),(883,80273342496875),(884,756685010740740136),(885,1026900988382969956),(886,89464606292576719952224264),(888,136905372737705),(889,549700692219197857197966205078),(891,130869725246509817381969958),(893,8892375571561427640456),(895,136905372737719),(897,37783433354946641343717405),(899,13429788191944442880044),(900,186923755429973),(901,954843394345042004),(903,1134987379439861884),(908,9445872500154973249752),(909,1080944183911415920),(911,963850593599782998),(912,819735405523927094),(914,3514711),(915,3449189),(916,3481957),(919,31133566489239492101455880),(921,3449191),(922,3481959),(928,2271904730338006202848682145497134),(929,80273342496870),(930,3726656681889508229128),(934,3481969),(935,1008886589873487968),(938,463926290647785513),(939,810728206269186100),(941,1860048775423967270),(942,117109262975004),(943,138548934582325),(944,6247244621162532862840330510188548),(945,32039854985043497655459884),(947,1116992766703018006),(948,136354073264332),(953,62129588330544),(954,136351724003460),(961,31133455808773400576704534),(962,563012082606710825),(966,118757323243553),(967,42540427871886548373991834366963351604),(971,8302025743848468381841),(973,9335047913926496157736),(977,9445872495206566863053),(978,77380587633869427754893516),(983,1080968925809049744),(990,1724939137335443543),(994,169333179736117),(996,1139547611097506012),(998,563010433473847383),(1000,1026919682966593668),(1002,959359089405640744),(1003,15053034108739421585474),(1005,972895730301067430),(1007,1121515068900688019),(1009,307042076661112988414421516332),(1011,563017030140674077),(1013,1612345298024849446),(1015,117109263745064),(1016,563012082002665504),(1018,1914091971288031280),(1020,123314344747336099095494722),(1025,1657393389933207569),(1032,62129319952471),(1038,15385147569556373119061),(1045,25636487227),(1049,8892267488468502978696),(1050,98961885552692),(1057,1585329197751713884),(1062,131953475838004),(1064,98966516506685),(1066,77380144799411771899838671),(1068,34156213124710336557350944),(1070,824257697989820468),(1071,9482761497890326970464),(1072,210013029621815),(1073,2213848007116409045024),(1077,136349240836228),(1079,8191286718314249896081),(1085,1657386792527724585),(1093,1441214007326769193),(1100,14647106653327127003140),(1106,1711436585125765173),(1111,1720443784716410974),(1116,1441214007326769197),(1118,1612380483202375750),(1120,1441220607819104301),(1124,1540287703718486098),(1125,12618036870511105556559),(1126,210015110283326),(1127,1540282755446382614),(1129,210013029818430),(1130,3416421),(1131,34156213174253781957345348),(1132,3383639),(1133,238052656472117),(1134,3416445),(1135,3121505),(1136,37783433354953239219109968),(1137,8301967182756507205777),(1138,1720442135448969278),(1139,1589822349669490710),(1140,202326246514785),(1141,136348636864561),(1142,1013432525396541492),(1143,186923151450197),(1144,3383679),(1145,3137917),(1146,9298280544712867512544),(1147,4612194984565821636688),(1148,539799287857172058024212349070),(1149,9445854489605224169636),(1150,1153060609405583580),(1151,123709554868360),(1152,1612349146651205702),(1153,2695489),(1154,3121473),(1156,1112516666679001252),(1157,3137889),(1158,36876406926330942429200416),(1159,3579091732649117876241),(1160,37783433282875301464260644),(1161,3800421137435886804999),(1162,463901001746030621),(1163,1603468391099310116),(1164,3416405),(1165,71637415128336662732808358),(1166,29319919527919614859722784),(1167,3514721),(1168,732915817959602118987337768996),(1169,1445708813008764960),(1170,196820165517379),(1171,30527664611779644701933609),(1172,15827743316089871400992),(1173,10957829906074121445417),(1174,3449173),(1175,135255031472338),(1176,123709488275639),(1177,11363757328498919055401),(1178,3800484190578979282985),(1179,76473745681695617137934504),(1180,4612194981816908087334),(1181,243207025469734916),(1182,2629943),(1183,210564865777717),(1184,5637570588),(1185,999885439275024526),(1186,210014103650355),(1187,117109263073320),(1188,92364614303784),(1189,3137905),(1190,3023207),(1191,13134545706772720951337),(1192,16643686452),(1193,562996686692442141),(1194,131948912214068),(1195,262470492037476332793191841836),(1196,140754200305879),(1197,9076622340864785694855),(1198,140754200232119),(1199,104465886945415),(1200,999912927468421255),(1201,67798376576657329583401236832008650818),(1202,10536779828),(1203,169328817692725),(1204,122113314174696520581120029),(1205,3416373),(1206,9445872508950931939516),(1207,9445872508949925167261),(1208,2793781),(1209,3136315825087020679204),(1210,71335183677961894102442152),(1211,309519165997544756919495245870),(1212,2924885),(1213,3726683702387559399460),(1214,3579082728199984545824),(1215,68010121088617062100770900),(1216,3514709),(1217,169880251416644),(1218,9076770979995400429718),(1219,9335178533710866424028),(1220,495449840583925815),(1221,487301963791026689956416772804038889930793),(1223,3383655),(1224,2941285),(1225,454917444138868777),(1226,12545173129390964834357),(1227,77380587521269540660576461),(1228,1107986124788383795),(1229,1878047778421571637),(1230,4612194985664729186352),(1231,1139547611097506004),(1232,4612194985665198800944),(1233,108209781791927237838544937),(1234,4612194981814290743328),(1235,14906410421716219404320),(1236,10134519894),(1237,85838345315539250143535116),(1238,968374537145335958),(1239,53332153114653),(1240,72845455256526777146785932),(1241,37783101282035264676986933),(1242,4612235508163488948260),(1243,4169419057209629024288),(1244,1711436584387518493),(1245,208915598639164),(1246,4612100382582146220070),(1247,210021687181367),(1248,170427993702438),(1249,270246217567748128),(1250,563000535117430816),(1251,62126098391085),(1252,1396146124611772457),(1253,14647106643980540108804),(1254,92368641335345),(1255,3578916077419572281373),(1256,169330361204789),(1257,3449175),(1258,1724930340168572998),(1259,1724930340168548422),(1260,3449161),(1261,9335034403677772824780),(1262,3579082725450534092808),(1263,3579091732649788833800),(1264,4501428926438655279142),(1265,3579082725450399875080),(1266,2150190453584585897409895756611588),(1267,76171182117838041390874820),(1268,8744801622820511883400),(1269,1139514621721690274),(1270,12986944723789992796192),(1271,1878069772278267964),(1272,1589839396126556220),(1273,37783433305410893599178784),(1274,1387141674270367780),(1275,123159597596768),(1276,1603349094557589540),(1277,1540284404713799750),(1278,2793801),(1279,14094708648675883016214),(1280,108210298332287599078989862),(1281,1396149973036736550),(1282,100063142338614),(1283,4501442454832206561312),(1284,8191174119527472611470),(1287,170427993727014),(1288,1531277205324840989),(1289,927850937397469334),(1290,1540282755446382662),(1291,1139547611433148585),(1292,2287666510258040504352),(1293,279256165802983456),(1294,68725315903517),(1295,37783433305411993916112928),(1296,139104395993301),(1297,4612235516959716245536),(1298,4612235516959112167456),(1299,1333127614860410888),(1300,454911396824916009),(1301,1711436586065731629),(1302,14020088513050473570349),(1303,3514697),(1304,2951794330158475034632),(1305,1108005919353659542),(1306,270246217769074720),(1307,1121496924475981986),(1308,186923755470933),(1309,1531279404817883218),(1310,262474118076930293647676858374),(1311,14094123187324817489972),(1312,14021056788618216644668),(1313,1026919676791791668),(1314,1585320400316006429),(1315,14020088513049064480837),(1316,3579082725450534387744),(1317,103366375415972),(1318,779215654804922503),(1319,8117414171977224265868),(1320,1008923420962299957),(1321,562996686222671901),(1322,140754200223957),(1323,227061969928286),(1325,940942028867029695485570678852),(1326,1616860993286889573),(1327,1711436584052219964),(1328,463924093772029993),(1329,34156139337732942207516704),(1330,34155881083315910609518624),(1331,67102135271651103980306574),(1332,3579051200253008281629),(1333,4169401060405453291552),(1334,3984951637365066612804),(1335,115460385735011465050636398),(1336,563012082740944949),(1337,3481929),(1338,11363649245956488470569),(1339,229254349103172),(1341,123709555024007),(1342,210013029646387),(1343,12544222866021097775172),(1344,70617752574672206583436846660133158978),(1345,1715940185089040446),(1346,37783433305411991298637853),(1347,136904298914005),(1348,77379554481080115716161564),(1349,6715317457704702353462),(1350,563000534983172128),(1351,1711436586065690677),(1352,9076770979996205498463),(1353,1711436584052031539),(1354,1927609366165815349),(1355,13429734148748914237484),(1356,131955690618992),(1357,136905708339413),(1358,819740898182479925),(1359,1121500773102297223),(1360,16644743196),(1361,115154353777909426801123369),(1362,222108462866476),(1363,4612194984565821653040),(1364,76473745654672370307825840),(1365,1715940185089040439),(1366,118757323317384),(1367,14020088513050473963612),(1368,3579091739247999885344),(1369,3579082714453471658001),(1370,34155954870293305429254226),(1371,11806425148020893155345),(1372,1441184868859117585),(1373,4501514520122959978537),(1374,136901949841586),(1375,210015110283319),(1376,1720443783642538039),(1377,1153058410315186389),(1378,136905708339425),(1379,68010194893611054185111712),(1380,56494705102122083274512523221138948124),(1381,1715922041267961924),(1382,9445854487954815623337),(1383,175932665479228),(1384,1616854395545960510),(1387,4612235505416387600413),(1388,136904768676053),(1389,140754200207543),(1390,1612349146651058246),(1391,1531292598621872157),(1393,9076770979996205637767),(1394,140754200363221),(1395,1720442135448969310),(1396,4612068869479248314397),(1397,9445746396616224137249),(1398,175925014896672),(1399,9445854485756329459869),(1400,1607853794636169276),(1401,972895731106496695),(1402,9076811514592278274246),(1403,74961592143371466979074180),(1404,162730472669201),(1405,1481740908830965798),(1406,4612235508165166907452),(1407,140754200305847),(1408,562996688168910877),(1409,2515281262251981731506388558430236),(1410,13208377720165559361615),(1411,123314603042287727034376258),(1413,1107994922022486151),(1414,33551491928950896100589612),(1415,1860043277261791270),(1416,810727104273874977),(1417,1130522268155822230),(1418,4612194981816907989030),(1419,7785350250207089180806),(1420,20771479608898944531284343423091736617),(1421,1585320401457242144),(1422,118758464290951),(1423,1441176622521909277),(1424,1612356294147891270),(1425,37782916805584029322084412),(1426,3984951637365872042066),(1428,77380144799411771631329440),(1429,9445746394417134698656),(1431,77380144799408473029337248),(1432,77379554463061318959366301),(1433,14020088513050473963580),(1434,1720437186975457367),(1435,118757994446981),(1436,196819762847831),(1437,1139528367697461300),(1438,131955623321684),(1439,117661972086867),(1440,1080981565830127687),(1441,124807187701924),(1442,1720437186975522910),(1443,1878060425154437188),(1444,1711436586065502237),(1445,1107986125795221654),(1446,115465624150921100168577086),(1447,1860048775423909950),(1448,1612349146651205670),(1449,1013432525530955878),(1450,100616455241791),(1452,1657386792527913008),(1453,9482639886412911132808),(1454,131951059410985),(1455,1950092727538810912),(1456,999899734335553686),(1457,1603340847884836949),(1458,13208364209366676987945),(1459,72846082459336082153635976),(1460,1612345298226176038),(1462,119860794851527),(1463,9298239956233342033961),(1464,1531292599292977237),(1465,4058747620860099018790),(1466,9445872500154771898583),(1467,8855193816749140795432),(1468,210015110414398),(1469,1135007172124975158),(1470,138548934918205),(1471,1130533264211607716),(1472,1720437186572705854),(1473,1135032458745126981),(1474,1121500773102297238),(1475,309517049860838085356178350126),(1476,1441214007192395808),(1477,76473708756679523212951740),(1478,609133602681357510002217107588),(1479,3726683693039764258852),(1480,4612122919274463871008),(1481,436899197338763296),(1482,1139528367697477686),(1483,1531277205727518788),(1484,1585320401255530525),(1485,479138177930515798609600180125229056884768),(1486,3579091739247865479200),(1488,1612380483403702373),(1489,13208332681418425950249),(1490,136354408882380),(1492,1612350795918647366),(1494,1396183508611162150),(1495,1121522215793647785),(1497,13134644792563942072388),(1498,1121528813736091831),(1499,208924121587772),(1500,1711436585461653564),(1501,208915598762076),(1502,208915598639163),(1503,136353871487108),(1504,8302034751047790600349),(1505,307042983687519092713074475052),(1508,108211847827261846859669536),(1509,1603340847884836932),(1510,25636462686),(1511,7748142940296344128765738736795692),(1512,15385048483766427336781),(1513,1612345298225651719),(1514,14094897793815267631136),(1515,175930249535520),(1516,77380587620352029118341288),(1517,1026940575633997924),(1519,9076766462650871070886),(1520,972895730300797023),(1521,972895727079120967),(1523,210014103388219),(1524,2271899778577775274351287710793772),(1525,1819512527466668073),(1526,981902380337037398),(1527,1445681871416770568),(1528,14094924823110015828030),(1529,1108003718115508390),(1530,1139547059999326365),(1531,15385147574503235821645),(1533,886432171481282684980134993958),(1535,9335178530961348599963),(1536,4612122919274463854624),(1537,196266852524068),(1538,2941239),(1539,14942340134597927993410),(1540,4612068869479382556701),(1541,74356907868128917054619815),(1543,1585335794821480477),(1544,9297978721614351212598),(1546,2287666511357552099350),(1547,209460992016416),(1548,194069977014340),(1549,3579091739247865643040),(1551,4501501003276764282912),(1552,210015110414430),(1553,52292129844532700460974216),(1554,9298280544712867447000),(1555,1603350193599430733),(1556,136904768659639),(1557,1396172513025081391),(1558,11437445226701466550279),(1559,180333262274628),(1561,17181909207),(1562,1585320401456857105),(1563,1400679964164792358),(1564,1139547611433017560),(1565,14130768977492731273276),(1567,65288193117387850612097064),(1568,139104932864183),(1569,9445872513900143747292),(1571,563003283426680870),(1572,31133418946813199999303688),(1573,14056855885013754445856),(1574,226506979524625),(1576,1121531563320475817),(1577,9076798002144061571255),(1578,210564866080828),(1579,4612122919272450531357),(1580,1139547611433148632),(1582,74356907868128918732193926),(1583,9076770979996205498502),(1584,1612349146651181143),(1585,202317723697199),(1586,14496702599),(1587,1612350795918622799),(1588,1720437186975481918),(1590,34156213124709237045723168),(1591,972895727750545543),(1594,92369513922600),(1595,136901480038575),(1596,3800484194429753286741),(1597,563006584780415061),(1598,1139547611433148645),(1599,9076770979996407218326),(1601,1540287703718486038),(1602,108205613039440712989982783),(1604,307042983687519092713074475045),(1605,1612349146651205719),(1607,1724940787072729168),(1608,463926292661288996),(1611,197370525368382),(1613,4169428079254438199318),(1614,1044935730206638215),(1615,1603340847884836900),(1616,169328817659957),(1617,1108007568621101266),(1618,140754200477909),(1620,1139547611433148648),(1621,1153045214564942040),(1626,8302034753247350751377),(1627,1116978477884170325),(1628,562996686826504221),(1631,262470492037476332793527459884),(1632,1108001519562055830),(1633,9335065929974743187652),(1635,1441205211233746973),(1636,7711153400711058325512),(1637,238048294379570),(1638,1612356293946564646),(1639,74357129233564152391909510),(1642,9076770979996205965462),(1643,1540287703248683030),(1644,4501446951832616607794),(1645,1396163716931960851),(1646,1121518367435964566),(1648,1441185968370745361),(1649,1657386792661942313),(1651,210014909087799),(1652,14094924823110016024614),(1653,9076798002144061571207),(1654,999917878962151559),(1655,1121518367436087431),(1656,16712007895),(1657,9445746397716004733009),(1658,1121528813937500375),(1659,9335137996365948010660),(1661,9445746397716005191837),(1662,170427993702422),(1663,170427993726998),(1664,1153058409979617496),(1666,197366028582950),(1667,3800466176181476450345),(1669,4612181467719021535264),(1670,972895729294057607),(1671,13134545706773861802025),(1672,1130525566757953671),(1675,1860055372158091314),(1676,1400686560898859058),(1677,14315123789751604518916),(1678,1121528812662087849),(1679,1153045214564909264),(1680,9076798003793396162710),(1681,1107986124788383891),(1682,202317723713553),(1683,14295212093),(1684,1711436585126035509),(1685,1013431976379072695),(1686,93096364764195256132927541),(1687,4058720597062372016160),(1688,136904768684247),(1689,136904768684215),(1690,1477224662940442631),(1691,1603336999258464292),(1692,7932955736241568268438),(1693,13826056359),(1695,2150158270771006118239627001348102),(1696,8892344050210917433480),(1698,4612235510914549547037),(1699,139104932864215),(1700,7870515798429769397531877688434732),(1702,131951059804241),(1703,193520556802065),(1704,549495783079452719),(1705,140754200363233),(1706,1657386792662081584),(1710,1121528813937500376),(1713,9445746396616225054880),(1717,237502900961340),(1718,123155436830816),(1719,792375319181330021054232731685),(1720,77380144799411770892746909),(1721,61147003104704680988997221355635703874),(1722,1711436586065559597),(1723,93702007797182400056147986),(1725,999917878961578119),(1726,210014103625815),(1727,262472003526792244406432153644),(1728,209461126332464),(1729,9335174030110970544343),(1730,1139547611097399511),(1731,14564368470),(1732,4612122918174616682551),(1733,1044935730676441223),(1735,136903760986196),(1736,9482747966750479745108),(1737,1121528263174127700),(1738,1139547611097129129),(1739,16644284550),(1741,1612345298024448007),(1744,1134986279256858705),(1746,563012082741321815),(1748,972870438983221393),(1749,972870438781894801),(1750,1819512527802261548),(1752,4169459609949992108080),(1754,1720435537305329726),(1755,972870438983221383),(1756,1008926177124515936),(1760,1612349146650796070),(1761,999917878961954963),(1762,1387164214124494889),(1763,562997787881807901),(1764,8191327264457878585478),(1765,103915929854108),(1766,119687567288493311217205314),(1767,169328347856925),(1769,1441205211233591313),(1770,1139547611097399479),(1771,12545173132139743846429),(1772,15976758422209103831069),(1773,1657386791655301168),(1774,4612122918174616887351),(1775,118757994422408),(1776,1711436586065633325),(1777,11437445230550093045801),(1779,1720443784716410942),(1783,1612349146651090995),(1784,3800484193329906098217),(1785,10920936392637465042952),(1787,1477237308465479748),(1788,1062977070778040357),(1790,1711436585125773371),(1791,61147003104702565368812895754579968066),(1793,8191336257911895941255),(1794,135255031472341),(1795,208915598762037),(1796,972895729294246024),(1798,109412279885958),(1799,1387164214124421149),(1801,208915598770235),(1805,12282282047),(1807,1112516666678870180),(1808,1860043277261791294),(1809,1657386792192319536),(1810,1445712111543705662),(1812,1842030525804879918),(1813,115465624466195064988426334),(1814,169328347815977),(1815,176475643240501),(1816,32989040255024),(1817,10920963408737201324040),(1818,1720437186371239983),(1819,68723168157744),(1821,1319612968828518444),(1822,1711436585126027349),(1825,7305658333200229924999),(1827,119688268305299409180672066),(1829,1711436585126035507),(1830,1441185969176182829),(1831,1531274456545771597),(1833,13208364209364596613161),(1835,981897982156111924),(1837,1878056576125411410),(1838,981897982156128310),(1839,1135026966690889852),(1840,119860593524838),(1842,981897982156013608),(1843,67103426489689768914469006),(1846,1819512527668027438),(1847,756690507694317608),(1849,1603338098971279396),(1850,10805313564),(1851,10804756496),(1852,6494042131851214160008),(1853,123155839500384),(1854,1085469776657326242),(1855,1031427681043259561),(1856,105015642783906),(1857,981897982155915292),(1860,837766848812695697),(1863,32039855016569794759639046),(1864,841831266569075158925791346694),(1868,1000371018179327175831755505717),(1871,274853821881965740856231542837),(1874,93098061459254595981475844),(1876,227057339318327),(1877,1117016417478754461),(1878,1616848896913981462),(1881,9187491959238963527804),(1882,4612140932572992127036),(1884,77380144799410672119685280),(1885,4612194981814827728934),(1886,2150170652891482066175843270770732),(1887,9335065932723052249140),(1888,9150287690828062826578),(1889,1116978477884153938),(1890,1117016417277452433),(1891,563003285574426679),(1892,77380144799410672119316625),(1903,463926292795531286),(1905,13208377720165357772847),(1907,1013431426018943123),(1912,1612350795918647383),(1913,4612194980716457140284),(1915,1873554076613664806),(1916,74356280534697629862477956),(1920,8560108998253152895110),(1921,210560503685170),(1922,68725986992181),(1926,1116954835833462792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695783 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c23a80bb1d05 0x184c061870b13b6 0x241b7836906c6 0x3a3c36b819e852b) (w 0x12a41f780cf019a 0xa544088c9b0956 0x1c843a1833d032a 0x1ba4061870b03c2)) (q (w 0x2fb418486e70cee 0xdbc1b183690c26 0x29c43ab419f8012 0x2fb402c870f033e) (w 0xdbc1b483630c26 0x1437441e18012 0x2fb43738004852b 0xdbc1b183690c26))) (q (q (w 0x15cc28942b38012 0xb7c1b34513830e 0x144c0eb81ab0526 0xb0c11e878517b6) (w 0x78439082b30dd2 0x1d5c18983190b1a 0x2fb402c870f033e 0xdbc1b183690c26)) (q (w 0xa520f0c0cb0012 0x16438786e70f0a 0xd8c1b4861317da 0x1d0a14ac00906de) (w 0x262c13941e183c2 0x246439a82c30816 0x1c1437e87010d56 0x144c19e8cd703d6)))) (q (q (q (w 0x279c29487430dd2 0xc2437383190b1a 0x67c3ab83ef0626 0x184c5f680590e1e) (w 0x241b7836306d2 0xa5437541e183c2 0x7860cf875703c2 0x184c5f680af0e85)) (q (w 0x263c6f78272852b 0x18243b887650d56 0xb3c3a185f10af2 0x330c00b84570e1e) (w 0xc4c220848d082a 0xda43098bed062e 0x1d5c004836f06c6 0x67e0f0870b033e))) (q (q (w 0xda40cf82951b71 0x67e004836f06c6 0x31820f0c4450935 0x67c43542958af2) (w 0x12dc0a18960833f 0x12362578cea8567 0xfbc20389fd1bed 0x16d42d98b248937)) (q (w 0x15ce3e4807c8a27 0x1c7a2eac5130c09 0x1c7a2ffc0b3017e 0x1c7a33bc0d901c6) (w 0x1c7a35dc06100b6 0x2e2236bc05f00c6 0x2bf2372c60d120a 0x195c13b85b70b7a))))) (q (q (q (q (w 0x237454981c084ef 0x4dc55c465792d6 0x1f4e07084f68eb3 0x75c0fd820502a1) (w 0x7ee11e8d5482a3 0x28623ecc23d036d 0x8f40f247e58586 0x65419e82888fd3)) (q (w 0x80e11e82028513 0x1db413885b71665 0x327c39687290d56 0x13d45c747ed8a92) (w 0x1fde2448eb88fe7 0xc1a433c0811845 0x3402468c2c90262 0x5a43f949078c6a))) (q (q (w 0x25862578d208fe7 0x262e1ec863509cd 0x1c4a4c6c4b9065d 0x286a4f3c71d1bb2) (w 0xb244fec2e704b2 0x283625a8dc89417 0x111c27b8d0d16b5 0x1afc5a788b49433)) (q (w 0x1e845ae8131060a 0x17c02d82df102e 0x1f0c58e80fd0526 0x2f425f885f0c6a) (w 0x25747598a191122 0x30405a870f088e 0x22d250cc1430b8a 0xbf435f86ad1bc6)))) (q (q (q (w 0xb9c3af823b0262 0x31943d042fd8f86 0x2314718824114b3 0x2d438784470de2) (w 0x100c339875f0182 0x296253cc5c5017a 0x1c3c53c881705fa 0x2d40608673017a)) (q (w 0xbf620185c5088e 0x171417e8a191091 0x19ce3af851685fb 0x2402372c8510dc9) (w 0x12946004a19906a 0x29e6237894094b3 0xb9c1b34a938806 0xf6423f8e569573))) (q (q (w 0x1fdc476826f09d6 0x122c3c7865c95a7 0x19760a184450c62 0x18d40a1844715a5) (w 0x13c41ef88ec8f1f 0x1d144104ad389d6 0x207c4838c33104a 0x50c56984570f1e)) (q (w 0x1e2402b83bd088e 0x2b5637887fd07ca 0x2b864288c55157d 0x209457ecdf1104d) (w 0x2b545958821120e 0x2b4c3fe881f08ae 0x50c22386f10f1e 0xfbc1dc88268f1f)))))) (q (q (q (q (q (w 0x50c137849d0773 0x30cc410878f105a 0x272c0ca8c9a95a7 0xc8c4ae86e11032) (w 0x206c413849b063a 0x20a402687fd105a 0x20b41dc84a90956 0x30cc41084470f1e)) (q (w 0x2aba1dccad3077a 0x2aae2f888251556 0x20d43fe823d1631 0x20644138aab0a52) (w 0xee440f895d05fa 0x206c2f68c331042 0x1e3c41684471052 0xaec71d81748773))) (q (q (w 0x183400c81f31856 0x23740dd81b71c96 0x1d4c3a486b70d26 0x7ce0ca823d10f6) (w 0x190c77185bb1855 0x6dc00c81750cfa 0x1adc349898f0376 0x65411e87530e8e)) (q (w 0xf841ed8e569557 0x1fc01a828a95a7 0x199404b809105ee 0x6dc34486910d5a) (w 0x34a01ac17500da 0xa1414585bb0fd6 0xbdc29f406d832a 0x1ab44c7866500da)))) (q (q (q (w 0xc00086890d22 0x1e2402b80350376 0x19ac32f867d15a6 0x112c0ea86430cc2) (w 0x338c151857b0afa 0x20a440d82bb1556 0xef40ca823d09f6 0x7cc2a785511572)) (q (w 0x42c27d8829077a 0x23b2000c827047a 0x4577826f0922 0x524223895d1032) (w 0xd62948d528003 0x127427584570001 0x2ae40da812f10a2 0x65411e82e7134a))) (q (q (w 0x257440c80350ffa 0x14944168447104e 0x30cc17e8b3a8003 0x197459d406d9062) (w 0x246000807f9062 0x33b413781df0855 0x94a069c4470966 0x186415a85ef05ce)) (q (w 0x3afc72b85690c42 0x15c0f141759062 0x34c097814d0f12 0x384416823d104e) (w 0x8f40488b7502ea 0x149441680011062 0x257440c80350ffa 0x1dfa000c447104e))))) (q (q (q (q (w 0x379c0da8b190dee 0x206c3c7882d047a 0xd43fe81951052 0x17942eb8821104e) (w 0x111c4ae881905ce 0x17942eb807f0002 0x2702000c4470002 0xd62bc81951b82)) (q (w 0xa7c21183791afd 0x3a24065859b0b2e 0x28ac0e680fd045a 0x6340cc814d00ca) (w 0xa5429187890b72 0x206c3e588351a4a 0x23742bc85f11052 0x1dec3a689d30eee))) (q (q (w 0x111c2f585d71042 0x1ccc01a87fd0a52 0x379c3bf86b70ef2 0x20b4318883105ce) (w 0x4e201ac0010c6a 0xb1c69281d50cf2 0x26943a382bb0592 0x8f42bc8b4f06ce)) (q (w 0x20a40c681911c36 0xba4171897680ff 0x165c6f38d7d0782 0x1cd43a3877b19c6) (w 0x20d403f8523131e 0x1fe11e85791036 0xb7c14b85d3125d 0x3434309409181ce)))) (q (q (q (w 0x26940978b3701fa 0x208407387df0122 0x14a43fe823d00fe 0xd440c85d91a66) (w 0x18d44168447097e 0x209c00086311062 0x20b431a878e8003 0x1fe64b8b64806b)) (q (w 0x1b2048c3ab0c1d 0xdc2036c8310c62 0x1dac39385010b72 0x290c069c5f1155e) (w 0x40bac8250a92 0x1b4060881f08ea 0x6de01a80b90f52 0x207c0268afd0ff9))) (q (q (w 0x115c1dc41f39052 0x2082145c4d304a7 0x200c3c4429f896a 0x1db43ab8c650e9a) (w 0x214441689bb016a 0x20840f98ca50c6a 0x111c40c85d9096a 0x2b840008825036e)) (q (w 0x1d1440f41f3893a 0x12bc05e80571042 0xf7c1f28e570f12 0x1ff42788d63077a) (w 0x209422386f10c6a 0xa2e0a4828b0002 0x2abc3b288f1137d 0x17c40f9828b105a))))))) (q (q (q (q (q (q (w 0x2082151c001104a 0x25043ab8d0d11de 0x206442e80fd0162 0x2abc3b5892d0546) (w 0x42c0a4828b105a 0x20940db844703e6 0x1ff20f9c5f10002 0x17c3c48a43047e)) (q (w 0x2c44a0875700b6 0x111c085814901fa 0x6dc40c885d0002 0x2c745aa88cc847f) (w 0x2d43b2875711e2 0x329426f88511666 0x8fc3d48475103e 0x111c40c85d910ba))) (q (q (w 0x7cc2f8849d036e 0x8fe00088250a92 0x17c455f88511875 0x8fc24e8001104a) (w 0xb1c31c428b817a 0x26840f3857f0576 0xa8e11e8abb05ce 0xa8a17bc57f0c71)) (q (w 0xa2c40f85490be2 0x209424e81f3047e 0x7ce40d88290002 0x1ff4414804d053d) (w 0x136145881f03e6 0xd20f9c14d1d91 0x32aa01ac06d009a 0x136223803504a6)))) (q (q (q (w 0x1b607280db0ead 0x10ac19b8541104d 0x297450c423f80da 0x8fc4108827109a) (w 0x18d441686311062 0x441281b7006a 0x278a000c04d088e 0xfdc68c403580ae)) (q (w 0xa72026c26119b6 0x146c0c68337130a 0x2eb403f41b78a3a 0x2d9439c86b7032a) (w 0xb9c0ca81b480ff 0x2bc2b8882c847f 0x20c420b8b3b104e 0x1ff4530882684a7))) (q (q (w 0x2bc413425384a6 0x20c463e828b905a 0x1f46ca828a853b 0x105c59d85d9053a) (w 0x94c40c428b9062 0x14ac6c142538516 0xa7624e87d28517 0xcdc21780c100d9)) (q (w 0x31a43bc87331752 0x2a6c2948825053a 0x10dc145882d07f2 0x20c412988210bae) (w 0x3c44af8c5e80db 0x1b416f82e71032 0x20842eb843707f2 0x10fc62f406d84a6))))) (q (q (q (q (w 0x3c44af82970ba6 0x175c16f82e71032 0x2e32145c2531042 0x4ec05c80b11b6e) (w 0x175c3e5843f01c2 0x34bc24e82531042 0xa761e785790516 0x2f9c2da8e4f12ad)) (q (w 0x1c4448c88f111ca 0x133c11c82350e26 0x34bc2538b9318da 0x1ea214fc3cf0af2) (w 0x206c14f8469053a 0xa2c036881f1052 0x10fc0708daa80db 0x4d409b87a90f12))) (q (q (w 0xa763178c328517 0x20c4145806d105a 0x1b641382531042 0xa2e62c852f0bd5) (w 0x7ee416884d03f5 0x2802151c3ed1521 0x20821dcc6b70e66 0x175c2f48253087e)) (q (w 0x29ba211c2531042 0x8fc6748819031a 0x63436f881889a7 0x10ac19b85231ca6) (w 0x23c407084d3093a 0x7ec3a3843f131e 0x108c317882d109a 0x209c41882531042)))) (q (q (q (w 0x208a036c06d0ffa 0x1b603681fb8002 0x2402129c4b509d5 0x1dac4c78727069e) (w 0x28fa1a7c4f50eca 0x119c263871111e2 0x108e1e7806d0be2 0x131a269c4671561)) (q (w 0xee43bc450193e2 0x207a1dcc6270efe 0x176c21944238846 0x176c629452381e2) (w 0x15a60708d208a7f 0x15a232ec001105d 0x10a22b4c5d7087e 0x197e2eb843707f2))) (q (q (w 0x2d32330c14d1b51 0x19e62bc898f11e2 0x395a37bc0391859 0x146a3a2c4b90976) (w 0xfb42dc8429066e 0x1de03b83948eaf 0x34dc5b18bd11911 0xc7453f478f91aa)) (q (w 0x213602d809a8fd7 0x214625383bf098d 0xa6242ec4e5080d 0x23b62ed826901d6) (w 0x160c46488990dc1 0x2d1c3a44899894a 0x2406401854911df 0x25024c2c63b14a9)))))) (q (q (q (q (q (w 0x295c14949a58806 0x2b844dd88190eca 0xb2403685f11a76 0x208c54989a50216) (w 0x42178cd5093a 0x20bc03685d709ee 0x26961fc843901c2 0x33bc27b80a90629)) (q (w 0x10404d40a98cbe 0x2a606080a88cbf 0x2a124dfc2e71ba5 0x274450849f18be2) (w 0x1c4c48c871d0d56 0x15e4477859693a3 0x2a941c086b891df 0x189c30386090956))) (q (q (w 0x23c43b88d7d1842 0x28062f886a10d56 0x88e15581fd0445 0x2262155c1351a89) (w 0x108419283f517a6 0x1ccc61385051192 0x1ddc3bc88d513a6 0x1f3419e84f5094a)) (q (w 0x226419284488a0b 0x1084613803707ea 0x14145b488c91916 0x1ddc46a84a5067a) (w 0x1de439989d913a6 0x1ccc19a8b3909ea 0x19437d40378ef2 0xcdc45e8bde8893)))) (q (q (q (w 0x3c4216842b0ba6 0x67e0cf871a8a0b 0x1bee4038a271119 0x201a38dc2b51711) (w 0x164403489981e2 0x254c52948bd900a 0x22341f78ae892a7 0x286643e88c50f7e)) (q (w 0x289e43f8059111d 0x3992329c6531429 0x234251fc47f0912 0xde44ab4a438476) (w 0xc1c180860d0422 0x12f20f6c1ed177a 0x181a1b2c36106ca 0x12f616382ff03e2))) (q (q (w 0xe742ab832506a9 0xe8e29c86b90746 0xe8c1ce8d350c89 0x106c1fa83f712ae) (w 0x35fc39f8c210842 0x236434d869d0d32 0x111c32043a391e2 0x12243b443f58286)) (q (w 0x24144dd447f88fe 0xb9c16482ff0913 0x19de0738676920b 0x238a2b4c4b90ad1) (w 0x18c428448e3828a 0x294e2ed8bde8a13 0x1122246c3fd0919 0x126415644498a56))))) (q (q (q (q (w 0x156e29b855a855b 0x135a4a9c2cf12a5 0xe341e544d7827a 0x295e09b8ab28797) (w 0x7b20dbc5db036d 0x2e1c6a441ed9776 0x161429c8695161a 0x2a16005819e94ff)) (q (w 0xc5418b8af30e41 0x17cc22686089557 0x221402c88749563 0x27b61e289ec9567) (w 0x1d3a55cc5f1155d 0x33ea55dc0db01ca 0xcdc3074ad38906 0x2ba617383b895ab))) (q (q (w 0x3382577c52519e9 0xddc5954af38262 0x1045064afd896a 0x183c21e814301fa) (w 0x156c2ca4a0d81c2 0xf6c25984e89613 0x358c5a984ea9633 0x22cc31884410926)) (q (w 0x2c96443805910ee 0xf64331811b0a11 0x2c9426e87191cc2 0x22cc22086310f46) (w 0x113c443805910ee 0x22cc22084930c62 0x46e443805910ee 0x18c4249813f04a5)))) (q (q (q (w 0x344466742538876 0x113e2e585c106c2 0x398226ec4b50235 0x4fc22a84e90122) (w 0x3982048c11b0926 0x46c04884b3095e 0x250c6888bfe8123 0x183c07081df008a)) (q (w 0x4fc08d8bc10722 0x46a048c09109ba 0x2aa048c091087a 0x12c423d40ab8276) (w 0x22d411f88c48237 0x1d7c50d4391920e 0x11ee12c812f0292 0x220226ec8bf0009))) (q (q (w 0x205c45f82fd000a 0x1dec4ff40059122 0xb9c39c87350d6e 0x263c56a8ba88a13) (w 0x198e2bc8d250e8e 0x19438cc0e101f9 0x22ac33187a1029a 0x17ac4628529116a)) (q (w 0x142eb843b0656 0x232445a4005902e 0x2e0c20586ef11b2 0x111c24e80050722) (w 0x1064464432b87de 0xe461f78195067a 0xcac331c2fd1101 0x1b5636a88b48657)))))))) (q (q (q (q (q (q (q (w 0x22aa4ffc23b00ae 0x241c27588b5054e 0x50c4ff88c510be 0x111c1958005097e) (w 0x1c3a153c2fd1102 0x2fc632832b8166 0xa9e22382a70f42 0x233c25484ab1591)) (q (w 0x233e1f7886d117e 0x100416d84a91d21 0xfbc0ca833d0722 0x87c45f80cd116a) (w 0x141f7883104b2 0x1c946e788ce843f 0x1abc35a896b1232 0xb9c25f821f19fe))) (q (q (w 0x198c153883104b2 0x2cac1d58e5e843f 0x111c307856915fa 0x2bfc42442a78286) (w 0xa9e1538891043e 0x21241c8c21f1121 0x19ca200c0e101be 0xffc216849d0162)) (q (w 0xb9c002823d0e1e 0x100425f82a710be 0x3f2331c4470bae 0xb9c23d8401088e) (w 0x10459b86628ce7 0x100422386730c1e 0xe461c882e708f6 0x50c59b8b1d0e1d)))) (q (q (q (w 0xb7c14b829304d2 0x1e8436a889088f7 0x3f4027805b1a1a 0x6345f782fe8cc7) (w 0x9a405882990ebe 0x2cdc02786630e1e 0x50c2ec823d01fa 0xe4442485d908f6)) (q (w 0x12fc153885f088e 0x23fa002c401000a 0x2cc05f870f007e 0x111c2ec82630532) (w 0xa9e002806d0802 0x10410f860f1121 0x3f459b80b30e1e 0x1b415388490286))) (q (q (w 0x162238401000a 0x3a3a10fc57900fd 0x245a153c4a90956 0x25ca1c8c91911aa) (w 0x7742ca44018d0a 0x1adc3648d6e83bb 0x198e1348abc88f7 0xcaa339c005118d)) (q (w 0x33c3c1432b817e 0x26bc3e14345868a 0x19cc44f80bb0d0b 0x19cc683889e8d6b) (w 0x1b5640b88b5067a 0x1bf42c184590f1d 0x13d4464827b1be2 0x21b429288b51156))))) (q (q (q (q (w 0x163440b88c707de 0x9ee339889f094a 0x1ad646386b500d9 0x1e0e36a80df1091) (w 0x934038803f0131 0x31dc74081ab0086 0x17642e886550532 0x25d45b083ca8f1f)) (q (w 0x1564198838d06ca 0x10021b2c0b90f1e 0x1e3e4558b8302d2 0x4dc3e187a106ca) (w 0x105c3fd812f026a 0x19cc44f83ef0806 0x9b436a8849118e 0x20c63c188170d6a))) (q (q (w 0x15c4ef833d1169 0x19cc44f87a11b42 0x51c1b2485f902e 0x9b420184170ff6) (w 0x1ad43c1878f10be 0x231c40b86d51092 0x227c252883107de 0x19cc44f86850ce6)) (q (w 0x2bc45a427b84f6 0x2314339889f0d0b 0x227a13dc4dd04f6 0x2cc77c44dd8ce6) (w 0x18ea339c263017e 0x146788c330a56 0x220413d8891118e 0xfcc74746b58186)))) (q (q (q (w 0x1b56207840907e2 0x37ca3c1c2631359 0x149434988b516de 0x8742668b830e3a) (w 0x3684234849d0266 0x1f0c6bd88490f42 0xcac0278d0d00b6 0x1ad440b80fd0176)) (q (w 0x33c421f8005113e 0x220413d8891118e 0x9ec44880e10186 0x2162099c0c31102) (w 0x22d44628b6f0dda 0x1a4c2158525093a 0x278c38e83371706 0x368402b84cf13ba))) (q (q (w 0x1f0c23481410f42 0x4bc35a88170176 0x1444f843f0266 0x220413d889119e2) (w 0x224446380e10186 0x4ce061888104f6 0x87622f847107ad 0xd7c65f866f1aed)) (q (w 0xcae2de83f107e6 0x22141e883210069 0x36046fe4035826e 0x207a1ebc2bb05c6) (w 0x1b441746b5934a 0x20bc0fd8a790ddb 0x1ea409a86e48f1f 0x1e3c32e882312ca)))))) (q (q (q (q (q (w 0x7ea32ec6ed0a92 0x15242ce8749103a 0xf3c0fd46e58dda 0x20bc32e823d0dca) (w 0x15f40c8851c83f7 0x197623386b48a3b 0xdc62a9847106e1 0x2cc2123c24d048d)) (q (w 0xfb421646b5827e 0x1bb625a84e68dcb 0x2a323c7c4751209 0x18ec2f247fb88ea) (w 0x5d431d80c8903b 0x1b423386010b1a 0x20b2064c0011046 0x207c2eb80c918a2))) (q (q (w 0x197403640c9934a 0x17520bac0011046 0xfb420443998732 0x2464070842f0bab) (w 0x269455f881f0eee 0x12740ba85d700da 0x6ac09d8b1c8cbb 0x10bc2e98297044a)) (q (w 0x3242eb80e70fb6 0x441182ab0f52 0x17c432e8819093a 0xfc460d465d80da) (w 0x342c15d82c7161a 0x28e23edc5f1143e 0x217e38988319232 0x5d400088230992)))) (q (q (q (w 0x21b64d2881f093a 0x1cc32f87cb1c19 0x395c3c487a907c6 0x4bc2b48137026a) (w 0x208c0fd882d10da 0xecc06487fd0002 0xcac20441fb8cba 0x1d146ba885106ea)) (q (w 0x1adc48c88dd123e 0x2afc3bf87770efa 0x108c4168bb51032 0x4411881b1052) (w 0x17c424e8175082e 0x209403689a5103e 0x2c444ee41fb83f6 0x1f7c18b833700c2))) (q (q (w 0x175c3e5842d0856 0x13c000882302ea 0xf3c07081fb1af6 0x1b52195c0011046) (w 0x1c4c02883b39232 0x31b426789dd0af6 0x208c1e781751052 0xcdc4d2881f0002)) (q (w 0x8f441380e10856 0x7ec06487fd105a 0x20b419580e10f1a 0x20645858b1680a3) (w 0x28ec377898f1746 0x10ac2e983ed066e 0x269440f80e1085a 0x1494412882709ea))))) (q (q (q (q (w 0x5d42eb87cb00a2 0x34c40fd80c90ffa 0x8dc60b8de080a3 0xaac4a040c9858e) (w 0x25020bac5f1094a 0x3ab45d141fb826a 0xcae14485bb0b7a 0x4411865b00d9)) (q (w 0x1444108423906a 0x16d44f7465d9282 0x2964410465f8e26 0x11bc164813500a2) (w 0x4411806d0cba 0x1461738cc68003 0x20842228423103d 0x2922000c001087e))) (q (q (w 0x26c2036c3bf0676 0xf3c617442380e2 0x1d1609b8c348cbb 0x233425e84a914fd) (w 0x133a3c4c5830be2 0x7b623782c903da 0x11ac26383790c09 0x1816172864286f3)) (q (w 0xe4a34bc46b0d2d 0x4417420b8416 0xdb61da836c8003 0xe4e05f86770535) (w 0x2fb21dac4e51475 0x291a240c481091e 0x2ec00047a986fa 0x16aa3fec7b30f97)))) (q (q (q (w 0xbac15445ab886a 0x2202154c5f904be 0x18cc4cb42eb88d2 0x32743e88d8a9033) (w 0x1aac23d89f48fa3 0x206e5908ae688f7 0xb3c50885b513e5 0x119c26787131232)) (q (w 0x224413d8880903f 0x208e23384089043 0xa4a269c4a509a5 0x1ec201ec03f007a) (w 0xfa2412c46708de 0x39b44d343e988d6 0x10fc410482795da 0x2dd2414cd331852))) (q (q (w 0x2a3a416c6310876 0x1444f482f8b6e 0x21b602c8882906b 0x1882467cc07074d) (w 0xfbc10449058926 0x20be41782728413 0x1eca48bc3e11cc9 0x124b2c7b100b2)) (q (w 0x25ac13c49739882 0xb8c493497582d2 0x1eca4cbc25b056e 0x269e16089a5817a) (w 0x10024d6c7851121 0xc840b489930b72 0x17fe2ff80009327 0x271416f80f11709))))))) (q (q (q (q (q (q (w 0x1645b8827a9363 0x7b655881ec93df 0x296a152c2a512ad 0x27d62a488d511ba) (w 0x27fe1fc84370829 0x243a523c0c30001 0x17cc280490f8482 0x144c381450188b6)) (q (w 0x1642381c54908ea 0x1adc0df4a4985ce 0x29661e8897c837f 0x24641da4a5b826e) (w 0x152c2bf80530066 0x298c63689e30e26 0xc841e78d4f14ca 0x1c7a019c241026e))) (q (q (w 0x1ac467f40538172 0x10bc24e80cb0c56 0x1d1a1dac2e70852 0x235c2ca85b31d52) (w 0x29964f384ce93c7 0x9ba436c86d10e5 0x155a1bbc44706ee 0x1cf40e8822f124e)) (q (w 0xe041d286b90e82 0x181c55f8627089a 0x113630989da845f 0x1dfc4dd8bb7045d) (w 0x114c2f8847b0ee2 0x8be161825904fe 0x33522abc2c30b21 0x64c36a473d8196)))) (q (q (q (w 0x1d060a0884c8327 0x8ba426c0bd0f6d 0x11bc546422f85ce 0x2a3a493c1350592) (w 0x36b414349f993f2 0x29fe233894094f3 0x12fc558c63b1865 0x8be300822e9593)) (q (w 0x21d256ac46714ed 0x2012585c05900fa 0x4d45344b118642 0x2c5e4c9887094d3) (w 0x205a43dc74910f5 0xb243d94b219cde 0x2a160088a84964b 0x120e2488ee70906))) (q (q (w 0x34a542c0151509 0x15fc69740d38a92 0x2cb61df8d2e964f 0x2aba598c3a502b1) (w 0x2abe23883271596 0x2382069c32101a5 0x238624f845b0be6 0x1eca599c5f10fcd)) (q (w 0x286a493c891124e 0x12545424b39856e 0x28f45074a85890a 0x2b861368ae0947b) (w 0x1aac394877113f1 0x27e616182710d4e 0x292259dc4a70da9 0x151c6fc4a498586))))) (q (q (q (q (w 0x1f961618a230fca 0x1d3433388a50a31 0x1abc359896b11ba 0x23cc5dc45198a92) (w 0x3282511c8af0ccf 0x12d44424b478592 0x2d4e2f88a24969b 0x16c25aac6310bc9)) (q (w 0x16c611c854d02da 0x1f625abcc37141d 0xb8430247d9832a 0x16456f827a8c0b) (w 0x2bd62eb8af495bf 0x3992569c4b115a5 0x12741bb826f07b2 0x17c453886531026))) (q (q (w 0x16441a844715a6 0x524406833d097e 0xddc57f87fe86ef 0x2c744cc827286ef) (w 0x2cdc0f5819f1402 0x37c5b080b10de6 0x15e424e87ff0bb2 0x204c161881114e2)) (q (w 0x203c40083770c6a 0x20d440684470f8e 0x1f2c0a484bf00b2 0x6160ff818486ef) (w 0x194e409849d1021 0x26663bf873917e1 0x1052569cb2f1cc9 0x153c00d4b5b865e)))) (q (q (q (w 0x5bc5c74b618a92 0x16d460f416f8652 0x1e9c59087fa8653 0x31c00047fb8c02) (w 0x180459082c3018f 0x204c2bc880c96cb 0x262e259898a96d7 0x202a40cc3df1031)) (q (w 0xfa44ff8de1065a 0x1dfc4dd862508ae 0x17c440688010ee2 0x13dc24e810f05c6) (w 0xb0c4fe87ff01e2 0x95c69d8d38865b 0xb7c19686ab04e6 0x31fc27b849d021e))) (q (q (w 0xd844fe87ff01e2 0x10dc40b82c30bae 0x2dbe09a875c865b 0x1f7c374432d865a) (w 0x2e41f180730e82 0x4d409b87a70f0e 0x10ba374c0e1087e 0x2af42e982931a76)) (q (w 0x1ba44e282df020e 0x2014233843f01c2 0x175c1b082c3065a 0x31941a5432d902e) (w 0x12746a7842b0f0e 0x119c56a87db0e26 0x203440088051622 0x38421f837506c2)))))) (q (q (q (q (q (w 0x149440580c30dd2 0x205c196800119e2 0x10ac02584268187 0xcb6073853f0dbe) (w 0x2c6a061c0c31591 0x7bc15243618946 0x44c108849f0946 0xc041838c0f1356)) (q (w 0x2a5436087130cda 0x7be161846f0ca2 0xdd440788010eba 0x205c4a38b6f100e) (w 0x31ec40642a58186 0xa9440280c3100e 0x7b460740c3902e 0x2ec3d38b21026a))) (q (q (w 0x1dbc46586470002 0x260436488d90e26 0x27bc37c86ef1232 0x205c40083ef08ce) (w 0xdec08a41ed901a 0x2a54389866d099e 0x11bc09a81ef0ca2 0x25245b280bd0f4e)) (q (w 0x203c40081ed100a 0x12e473241ed902e 0x1fbc67580e519aa 0x1ffa0f7c80507f2) (w 0x4d423389b10ff6 0x405d8b210f4e 0x10fc0f784670c8e 0x205c0f688070bae)))) (q (q (q (w 0x2e1400040bb8186 0x7b625d8e648187 0x53e16f814f020d 0x37c3318c3f0525) (w 0x39920f7c4470286 0xa9625a8a33001e 0xdee08c82230249 0x2902213c3e112fd)) (q (w 0x45224fc6f90ee2 0x1b7e23a849f0cea 0x9aa0bbc1770001 0x9f4000426b84da) (w 0xa6e14d800084fb 0x205bc0b70001 0x2fc00040b38166 0x5f60be8000817f))) (q (q (w 0x2131c2630001 0xb44000426584ca 0x5fe0bf800085a3 0x61a0c1c1830001) (w 0x9b40c5418784da 0x1ba652580008317 0x22d0c5a10001 0x2d2c00046f993d6)) (q (w 0x1f6e5a180008ebb 0x2114c2290001 0x2f6400047ef953e 0x1b2e36580008ff7) (w 0x2465c26d1b95 0x2b3400049479cfe 0xb5616a80009293 0x246a49bc26d126d))))) (q (q (q (q (w 0x9b4285491b84da 0x156613685588a17 0xd923c1c7830001 0x4cc000436584da) (w 0x19ce33980008267 0x1f421c9c3930001 0x53c000426d84da 0x189c59888cc8003)) (q (w 0x58c13c414f8be2 0x23f648d88fc8fa3 0x1f5a467c6c9119d 0x34bc18084cf1c52) (w 0x246e17d82728faf 0x246c69784a70fad 0x1d1c6aa8595046a 0x222435f86a10e22))) (q (q (w 0x9d23ebc3cf109e 0x6340e2816104b2 0x246e03286ad141e 0x6aa4bfcb1d0e3d) (w 0x3f414c8b1d0386 0x21dc02c88869357 0x255c19389f49363 0x152446e8e3d0c72)) (q (w 0x63c31186488c73 0xb340b687ec831f 0x11bc62589b88c47 0xb0416f829a8fdb) (w 0x271611e8b89060a 0x20ba4f5c5b50555 0x35c2417c96b11ba 0x14b458549f5827e)))) (q (q (q (w 0x18cc6198871120e 0x29063788805088e 0x292e49b852516a9 0x111c525875510e9) (w 0x292e43f86f1100a 0x1e4453e849d02a9 0x1dec1738af31382 0x1cd43d886c90d6e)) (q (w 0x292c52087cb0e72 0x1bc42238805032a 0x2e8a520c63310fe 0x292e4c782850b76) (w 0x30ca13dc05904f5 0x2c435d4a7d8c6a 0x69c62f4a9f81fa 0x69e2e985db0522))) (q (q (w 0xa464b589191329 0xd8a4cac1631c65 0x3052566c0b90162 0x87a579c2590582) (w 0x26b4446421f85ce 0x20e2588c6310c6a 0x6546234b319a66 0x22444418b311687)) (q (w 0x1794443862f0c6a 0x207640e8b31900e 0x176425f860111e9 0x221247acb431072) (w 0x1dac1b287271a1e 0x295c304813b0f26 0x37c4a984670f66 0x207447a8d8f1b0e))))))))) (q (q (q (q (q (q (q (q (w 0x17c416186010fba 0x2d0c41c85d9097e 0x8f47114365900e 0x2214292888d103b) (w 0x1db4393874d1a1e 0xb0c23386090ed6 0x2d435d47278be2 0x1d643c981410c82)) (q (w 0x149444289750d82 0x18042228adb0c76 0x1c9c43884bf0586 0x201c5a1883906ca) (w 0x182a1b2c887111e 0x387c2f5460b89ea 0x6cc5ab46bb8a52 0x310441c85791c62))) (q (q (w 0x1aec442860b1122 0x17fc3d988710582 0x2e406080290056 0x1bc44468007088e) (w 0x24144484029910e 0xad416082c30f66 0xb740b2854714ea 0x38c41fa883882cb)) (q (w 0x111c483888d047a 0x343a0d9c7b30582 0x221470786a70e52 0x17fc3d988710366) (w 0xa440380b90182 0x860108007110e 0x31044d686ff1119 0x201c58881651072)))) (q (q (q (w 0x1e4a014c885110e 0x20bc3a488030cc2 0x19dc44882c30a92 0x223401084471882) (w 0x29c444641658de2 0x59441c88870de2 0x5bc4c0885c8367 0x1ecc1cb841f0d52)) (q (w 0x186422b84930902 0x96444485470a96 0x1aac48d879285bb 0x1cb4391822d0482) (w 0x66c16e8b6311de 0x1704190857916ae 0xbf43188c3910e2 0x59441c81b31122))) (q (q (w 0x111c01486f1111a 0x223c443888509ea 0x23945f3828c8053 0x8e41e083c711e2) (w 0x23bc46b8723046a 0x15e427a832116c6 0x111c53d85fe82cb 0xa3652388708367)) (q (w 0x18d403f85791119 0xacc240407f910e 0x1b2427142dd8c32 0x7cc396812f0f26) (w 0x167c30b8b6309e2 0x1fec16e82b50a8e 0x170410f888d05ce 0x2b2a16ec885100e))))) (q (q (q (q (w 0x11d44de89bb0b7a 0xc8416e8891164a 0x17fc03f85ed0bd2 0x291c43887cb0f66) (w 0xb9c0d98807032a 0x1fe4428447110e 0xa644468a5d1741 0x176413186ff1122)) (q (w 0x1fc41c8c410cee 0x223c01088870052 0x199c6f34029910a 0x16dc6828ccc80ff) (w 0x15e40d9c2e70772 0x6542238907111a 0xb764438aff1072 0xee417ec7351999))) (q (q (w 0x283c2bc84818d66 0xb7440344e385ce 0x167e0ca8ae885bb 0x182e16187cb1649) (w 0xa4c134814312fd 0x182c1b382df052e 0x167c41c86770bb2 0x22342f8823d0af2)) (q (w 0xb7431886351122 0x842238887100e 0x1682010c88f0052 0x29c416ec0b30dae) (w 0x20e431885c31122 0x2ebc44685ed0bd6 0xa401086f10a52 0x864478887088e)))) (q (q (q (w 0x63409b84490f25 0x220c12c8c470fca 0x14ac2f882e70042 0x180444782dd111e) (w 0x3d402182ae8053 0x72c1118e7d01f2 0x1b5c0e7827d1e02 0x191c3ee80b302fe)) (q (w 0x17442f58d8f08ce 0x220c13f80290b86 0xa6447852b0042 0x34dc3958981081d) (w 0x19412781cf02c2 0x2b543898d4f0f26 0x2a6c43884670642 0x13d429580211106))) (q (q (w 0x139207ac88f110e 0x27cc36f83cd00d2 0x2c9401784a71602 0x17fc50387930f66) (w 0x3f409781410276 0x3c02034c5f11112 0x1a44d480dd02fa 0x14ac173827f1106)) (q (w 0xa444280f50bbe 0x223c30080210c76 0x1e4c1908a5a80d3 0x2214441806900ca) (w 0x1804010863b0052 0x2c9424483028053 0x93c3c987cb026e 0xa41464069845a)))))) (q (q (q (q (q (w 0x2a4c23388708053 0xa601088830052 0x3c1449380bd10e1 0x180401088830052) (w 0x21c42958ae48053 0x221c5388f05111a 0x3d60108883111e 0x1942d489e90ae9)) (q (w 0x353c31387930aee 0x14ac03487130eee 0x34c190888d15aa 0x21c44a48467110a) (w 0x17c401480f5148e 0x220c300888f05ce 0x119c1cc40298042 0x15241cc40698a92))) (q (q (w 0x9cc4b88a3881eb 0x6fc396417d84b2 0x151c73e8b6311fa 0x187430c87b305a6) (w 0x18bc3ee845708d2 0x221c44285c10a56 0x260437b86d4837f 0x1cac3578731072e)) (q (w 0x121c5b1864f13b6 0x18743d985470ac6 0x5f415a82c10c36 0x18bc4448259037e) (w 0x285c01088830b82 0x2214190888709ea 0x5f64478403133e 0x151c51c897916c5)))) (q (q (q (w 0x20a0dfc5c10c36 0x353c2678793077a 0x4d40df86f91832 0x5f43e587b308d2) (w 0x18bc4cf88850642 0x220c44387dd142e 0x20e201888f0042 0x4d40bec2e7053d)) (q (w 0x6fe443884f1112 0x220c041888d0ffa 0x11a43fe42af8042 0xabe0108883055e) (w 0x2e045f389c712ad 0x138c3eb819911e2 0x213c44482e70af2 0x220c22c846504b2))) (q (q (w 0x20c44688870042 0x17402942d3855e 0x2c467f83370196 0x6343c986ad0cf2) (w 0x15e427183510fae 0x1ecc443825905ce 0x223416982af037e 0x224401088830106)) (q (w 0x30438f40538052 0x1940a08c651bbe 0x90409b81e480bb 0x17602e87928107) (w 0xb9c01088830106 0x22442b8888d0af2 0x363c438888f110e 0xa6447802900a6))))) (q (q (q (q (w 0x18243b5892d1471 0x347443885f108ce 0x20e44478baf110a 0xb0c01088830052) (w 0x1d34401805c80a7 0x1524161860d0eda 0x14c446806910e2 0xa441c8baf110a)) (q (w 0x223c44380211106 0x6fc23789a4837f 0x14c446806910e2 0x2ebc44280211106) (w 0x223c44380291072 0x8544d3830280a7 0x2d444158341033a 0x1b244c788f11752))) (q (q (w 0x4dc69287530e8e 0x6bc44188890482 0x221c2bc85b109ea 0x36545d78885111a) (w 0x20e444780531122 0x17602e80210052 0x6fe6d580b90ced 0x37c09d86d701f9)) (q (w 0x85623487b30162 0x1e4c0df8a690f65 0x21c419082150066 0x365444683cf00ba) (w 0x2ebc44280531122 0x223c01088831112 0x37fa019c0291072 0x284422885b918ce)))) (q (q (q (w 0x24644c7874d0226 0x1c5c190831d0cea 0x25f438e87130e22 0x213c1e784cf103e) (w 0xb0409a8469110e 0x73c0b0827680a7 0x285c295824f1122 0x11a41608053111a)) (q (w 0xa642df81c480bb 0x19dc058871f034a 0x44e05c80650fba 0x362c2948a4d0315) (w 0x69414c82671d12 0x2e433b80b10e3e 0x1743d987dd0226 0x17640198d8f00ca))) (q (q (w 0x8444180291072 0x88c285405d911e 0x1e9430c861d0ade 0x6946ca826d0bc6) (w 0x1ebc6c5411392be 0x174408985290392 0x6944af82990b9a 0x1f7407d80b10e3e)) (q (w 0x22446ca86770bb2 0x84441845708ce 0x17444780331b1e 0x31b2089c0291072) (w 0x365444682410af2 0xf4409b888f110e 0x84441805d0f26 0x6fe08980291072))))))) (q (q (q (q (q (q (w 0x224416185f113e5 0xf4409b8113037e 0x84441805d0f26 0x207c44841138172) (w 0x1ecc029888d142e 0x1e4c09b83d10226 0x220c0198d8f00ba 0xa441c85d90042)) (q (w 0x19dc4ad4033911e 0xcc13180bf0bfe 0x223c01488390bb2 0x14e3948e728067) (w 0x14944cf8d870bd9 0x11bc6a7405d8c5e 0x1ecc46886c7123e 0x5043c9823b0276))) (q (q (w 0x844418033100e 0x363c23480348227 0x176441c4035911e 0x220c01a828b03c6) (w 0x4ec3d9812f0042 0x221c08988910476 0x5043c98057111e 0x338a0dfc033100e)) (q (w 0x726362874d0af2 0x4ec3d982c10eb2 0xf440198807110e 0x8444181410f26) (w 0x22440df805d111a 0x221a0f1c88f0226 0x72644688070392 0x5840ca86e91071)))) (q (q (q (w 0x6f640381bd0df6 0x16741c182190ab5 0x19943a98097012a 0xad40de86910d26) (w 0x374c1838b1f0542 0x201c11d88870392 0x11a414f4095911a 0x25204bc87105be)) (q (w 0x6fc27d805d03c6 0x220c447805707a2 0x4bc01988070042 0x5043c9813b0f66) (w 0x221204ac1131122 0x18bc63e8ca5162e 0x223c2ec8033100e 0x2ac701871e8227))) (q (q (w 0x99c3d9849d0172 0x198c14989c51c56 0x1b244c788f1052e 0x37c3a9874705be) (w 0xf3c2bc8ce303ca 0x220c4438113111a 0x176401988070042 0x27b435c4113911e)) (q (w 0x247c4138bc9172e 0x1cac364898f1302 0xc84687872d0e46 0x31644428d8f09ea) (w 0x44c11e888d18fa 0x84441884f1112 0x221c2ec8033100e 0x130c59d4113911e))))) (q (q (q (q (w 0x24644c788f11c56 0x15e467187490e8e 0xbc02e888d079e 0x2c458b871f110a) (w 0x2e454f8d8f1b0e 0x4dc3d9879301be 0x221c4448113026a 0x25440380211106)) (q (w 0x2fb2089c88f0066 0x121c08e822d013e 0x18443d982ff0d7a 0x363c0a98dd7056a) (w 0x1f2449b8b311586 0x1e4c4d188850a4a 0x1cd435f862f137e 0x22344b589190d1e))) (q (q (w 0x138c35786b30d5a 0x20e40ca82e7141e 0x220c44788870226 0xcc04a88070042) (w 0x27c1b28890813f 0x27e01980211106 0x11a466388310d81 0x1fec17387b3056a)) (q (w 0x37542f488390f96 0x22140198a4710e2 0x27c448862f00ba 0x44e0108883111e) (w 0x270c36085bd1cb5 0xb9c09a8469198e 0x1be4374411d832a 0xef40518833004e)))) (q (q (q (w 0x3ec4188713099e 0x1e4c123811d1072 0x1f7409a8469006a 0x201c5238871012a) (w 0xcc16a8885110e 0x27c02e80211106 0x27c3e54027911e 0x2a942898626806b)) (q (w 0x2e6435c8b0d1786 0x29dc3898777148a 0x9c03682c50572 0xd43d9813508d2) (w 0x220c42788890226 0x221419088870042 0x2244523887100ba 0x9e447809f111a))) (q (q (w 0x84441846f14fd 0x20e40ca89c280bb 0x201c04f825704c6 0x9c59288870066) (w 0x220c01a87b3026a 0x28e414641138042 0x22144dd876b125a 0x1e4a08ec09f00ba)) (q (w 0x2d7c116823b0132 0x127c36f804300ce 0xa6407d85ff1b1e 0x149433b82df0bd6) (w 0x176408e80bf0726 0x223c04a8033100e 0x2c9404f805d111a 0xd43d98135004e)))))) (q (q (q (q (q (w 0xce08980211106 0x4d40198a8d1071 0x220c01a87b3164a 0x27c013805d0042) (w 0x291c04b8abc804f 0x1f2c13187b3026a 0x220c443884f1112 0x9c447809f0042)) (q (w 0x213c444817c8067 0xcc41c8027110e 0x4d423480211106 0x1ecc14680211106) (w 0x1aca013c09f006a 0x12046f1403385fa 0x3a041494035832a 0x2560ca8a3480bb))) (q (q (w 0x59c2dd851d0ec1 0x25e13c827302c6 0x106a04fc7e30b39 0xd0c46c898f15ba) (w 0x2052089c4a30af6 0x54e404811d8176 0x6f63c383bd1969 0x1f520dfc4b903d9)) (q (w 0xfe421780ef01d2 0x3a640a85d7086e 0x35543c3822d0139 0x2ea44c787471a4a) (w 0x204a04ec80d0af2 0xe14405809d1b0a 0x1054020838f065e 0x6fc404879b0696)))) (q (q (q (w 0xfe425a84b90976 0x3a41b68337086e 0x10dc1fc8ca3102a 0x205204ec8150bae) (w 0x2ec40484b50fa6 0x28b204ec815013a 0x17c43558a010ee2 0x1ffc5388a4681d3)) (q (w 0xb7c0f741c9901a 0x20342bc85f10c4e 0x9ca0e4c1c9102a 0x1de439982950b76) (w 0x15e452380e90392 0x201c4068801101e 0x110465541c9813a 0x347a0f1c8150c6a))) (q (q (w 0x18d40f18a3f07b2 0x205422081c91026 0x122c65541c99a4e 0x11040e480050c62) (w 0x111440a41c9902a 0x1794292807c83c7 0x2bc40941ed8c5e 0x2ec0f185d903da)) (q (w 0x2744038815101a 0x27f20f1c1c91012 0x1ffc52381ed8582 0x724404813503c6) (w 0x201c057880c83c7 0x7be0e48809013a 0x201c0f785731025 0x78c3d38497013a))))) (q (q (q (q (w 0x20540e488090176 0x2bc2e288088393 0x2054406809d100e 0xeb41db85a683c7) (w 0x14942ae87c90f36 0x78c409862f0392 0x274403807d102a 0x1dfc3558ca083c7)) (q (w 0x72424e8107119a 0x1ffc0f188170586 0x7be40a8adb148e 0x20240f7863516ed) (w 0x72424e81e30176 0x2054406809d100e 0x3f46868c74813b 0x1f2c53887ff01ce))) (q (q (w 0x3bc0ef8af48393 0x3c15284e91cca 0x175c0a58b19096a 0x201c40a87870876) (w 0x1d342bc88111a4a 0x1e9c23388090ef6 0x1ddc46e89bb08ea 0x3e04e8805115e)) (q (w 0x3c59082c30f95 0x10fc0db400f8c02 0x2b9c2d98815131e 0x18ac08380f105be) (w 0x165a077c8070af2 0xafc11c827103ee 0x1034383859683bf 0x9cc13a801f05ea)))) (q (q (q (w 0x1cfc33f81df1d4a 0x1d1c0ef869d0d32 0x30c07786a10dde 0xb7c174810701e2) (w 0x18ac41585b70b6a 0x20542bc880f15ce 0x274402827b100e 0x174c0d38c0a81df)) (q (w 0x201c2eb8293052e 0x69e04e880504f6 0x78e403843f1029 0x201413d8815034e) (w 0x22620d3c00f013a 0x7be04e880504f6 0x146c01dc03b0339 0x1fac584419d96e6))) (q (q (w 0x16e46208809079e 0x205c2bc880f033a 0x246404e8805102a 0x1d343bc87330eee) (w 0x9fc27d80ef0ef6 0x6fc56687a6833b 0x1e1c486813518ca 0x20241968083079e)) (q (w 0x20542bc87c71882 0x7a40c186e8837f 0x6fa0fbc75d0df2 0x201c2fc81bf83c6) (w 0x187c2f781be83c7 0x8d42a382ff056a 0xb7c0f1819d18c6 0x1b2440381ef034e)))))))) (q (q (q (q (q (q (w 0x3bc3bd874d0efe 0x274402827b102e 0x2af20cec4fb001e 0x3c406181df04ae) (w 0x165c0fc82ff05be 0x20542bc819d0472 0x1dfc35586c9100e 0x9ec077877b0e9a)) (q (w 0x13ec007809d100a 0x165c0fc82fe833b 0x38a43e541a78472 0x1c1c234873f0f4e) (w 0x355417d85930996 0x151c31086311012 0x27440284fb101e 0x6fe15a81a7102e))) (q (q (w 0x2024318814d09e1 0x165c1de89cd079e 0x10fc40b81bf0b2a 0x274402827b100e) (w 0x1e9c65087ca837f 0x6fc6a38809198e 0x201413d8807102e 0x66436486ab013a)) (q (w 0x6743ff8107036a 0x1dec3be874d123e 0x15e427d80ef0efe 0x241a007c00f102a) (w 0x2ec404819d888e 0x205400788130f92 0x2bbc05d8808801f 0x6fe1748e34836b)))) (q (q (q (w 0x1652007c00f1019 0x33b473241df8782 0x1e9c21f856918ea 0x1fe41ba817d026a) (w 0x2004407869d0ab6 0x2ec300809d100a 0x7e432c8d5483c7 0x78e2bc81e30472)) (q (w 0x16dc14380cb19b9 0x23c433c8ce7066e 0x16543a987470d6e 0x1ffc40a810703c6) (w 0x78e1e7880d0af2 0xcb20f7c31d081d 0x78e0f181f9887e 0x85624e84a7102a))) (q (q (w 0x10ec57a848d0695 0x141408342198bae 0x263c33c810785be 0x5140ad426d8af2) (w 0x9b43a38d250f0e 0xe5c1cf82191cca 0x10ec4068579093a 0x2c6448b415b8bae)) (q (w 0x12b40a2844b09d2 0x1c344048417093a 0x16543c381f103aa 0x10ec4078d250b36) (w 0xad456741d59012 0x17bc318861d09d6 0x15e46f38627102e 0x1d1c47887530d92))))) (q (q (q (q (w 0x15e43a3898f020e 0x752083c5d70876 0x56c0838d25037a 0x85440488150876) (w 0x15e4007849d09f6 0x2c84180415b901a 0x139c097814b0c62 0x86473241d589d2)) (q (w 0x1e1c0ea83e107b6 0x1d3440a843b1a4a 0x2f9c3bf877b0d92 0x756171880d0af2) (w 0x1d346b9846503dd 0x20ac3bb877b1232 0x129c40a80bb0c02 0x75440483cf0942))) (q (q (w 0x127404e88051002 0x16920eac80d0af2 0x35543a38679066e 0x7c62bc82e9046a) (w 0x856406849d102a 0x8d469281bd0b35 0x127440a843b020e 0x854404880d0af2)) (q (w 0x3c27d81d502b6 0x56e3e481b4820f 0x10a4273844f16d9 0xe9441541b58b96) (w 0x20520decbe90bba 0x41e083881302b6 0x2ec40483771009 0x201c04e88bd102a)))) (q (q (q (w 0x20ac4bb415b820e 0xef44098b6b11ee 0x50c27584e90c6a 0x1b244788213088e) (w 0x11d430487710eca 0x17c40ad87a71642 0x203440484a90956 0x22f413d88150176)) (q (w 0x3c24e8107100e 0x3e04e88051002 0x2d240008b4f0ec9 0x201413d8dc70be2) (w 0x399a000c80d013a 0x38430783ff06da 0x201c2eb8569125e 0x9ea000c7a70002))) (q (q (w 0x440941079b8e 0xdac10c4001833a 0x2034329880682b7 0x20eac19d096a) (w 0x4aa000c1d50286 0x440a41d586da 0x20340e488128003 0x205c21e881515de)) (q (w 0x40a4800f0926 0x20141bb88148393 0x7244034215813a 0x1b52000c001042a) (w 0x3ac21941c9805e 0x47210cc5db07fe 0x9b600088090c02 0x127441581f103c5)))))) (q (q (q (w 0x205440680ef0af2 0x9ec403871111e2 0x1dda077c09d100a 0x78c41582b70522) (w 0x201c406857903e2 0x3bc263849d04f6 0x121c24c8e65072e 0x115c27d826d102e)) (q (w 0x27440283cf001e 0x3be40a80011012 0x14940f1c43f1b05 0x201c0778813102a) (w 0x205c04e880504f6 0x12740fc40ef84da 0x279c4fe84c90ffe 0x20143d381350582))) (q (q (w 0x115c0778815013a 0x201c0008809001e 0x274402826d04f6 0x1ffc16f839281df) (w 0x1e9c09a817d053e 0x203c63e88130f96 0x202400784571002 0x175c07788170002)) (w 0x2014136827b100e 0x640a880d013a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15369306152),(2,138555177050236),(4,163),(5,119860593524869),(8,119860593524871),(9,180326148710470),(10,119860593524883),(11,702641815212294172),(13,99143871148965503710101574),(16,15101247574),(17,136903426236500),(19,1753174),(20,117659086274615),(25,1400687111460151334),(26,4058747601066272399401),(27,14130768967046565470295),(28,1612345298024325127),(29,262464748901864310168371920935),(30,104465886683271),(36,8191250685120124027015),(38,4501446954581060010003),(40,1441205211099488285),(41,1914086473259843620),(44,16979255381),(46,824253300950188182),(52,4612194981816908390485),(53,14315015698960621871108),(54,3800466178930859606048),(59,71334740861516989099909253),(61,30240126926877),(62,1139536064345866327),(63,4612194981816908103740),(65,508967237542461457),(67,837764099563708551),(69,8301967182757513920662),(70,77380587593326032367927453),(72,139103321694310),(73,10134519862),(74,3800299525401936732192),(75,59489200073339399239978221249753325574),(77,7674566190327542120583),(78,14295564328),(79,500916249433715984838396036813523138248748),(82,1270064574820999191),(83,15237379927543069720595),(84,1121518367436087458),(85,999919526551462038),(86,12101573072442370629639),(87,62129319977047),(89,1204276),(91,10537295924),(93,1135044006570106920),(95,1089588),(97,1121500773102043188),(98,33249260523574189116170278),(99,14295474228),(100,4612235513110284541984),(105,563012082607030357),(107,85771571437601),(116,6267574086694400671307309401997365),(118,421967749017621098016838501415330152333316),(122,4612194981816908349525),(127,1139540462862303411),(128,93097692479337125516640283),(131,47834460495901),(132,549711270762787296477539614862),(135,423372453860253728),(136,8191174121176740053134),(137,15237519568273341603919),(141,9445746396066469290144),(142,138549740183592),(150,67103426624814250410000526),(153,16912449588),(167,7748189985644835847037650700091454),(168,1153054011328667813),(169,138553498861608),(170,9445818456959444779153),(171,1616859344019447902),(172,262472306053458114634320543810),(173,136904298946775),(174,118211795673222),(175,13209345994085242626116),(178,279807093786799207034005241918),(183,3726683702385613094917),(184,136354543165644),(185,10773348923201055662084),(186,563003285574418484),(187,95119098552372),(188,4612194981814290841641),(191,125905424130100),(193,125905692565556),(194,8560320682279919001733),(195,774711505958502453),(196,1026915284316102788),(197,1026915284114505781),(199,551306617997863196301680782492595401146372),(201,841831266642862133020062982183),(206,136905372770529),(207,131951194325124),(211,13578244852260778000429),(212,3800484175735572308009),(213,95668787273862),(214,100067236438150),(216,4612194981816908365865),(217,60480052191270),(218,5192918378791788830481437419045079),(219,7261637493191042687327402715832418),(222,519970068058180081307268407388601273663532),(223,210014304976943),(224,11363649245956354228265),(228,12544394014352481099854),(234,999908531435208854),(236,1391667816772050980),(238,61146779990768680132836224800051904558),(239,1657386792662171727),(240,623997043697225916068012851396),(241,1139547611097530583),(242,4169459609947844509728),(243,4612194980714644955184),(244,102266259734690),(246,30240126795805),(247,186923151433805),(249,9445818456959310561425),(251,626472017265755274699053645876),(253,53331951517729),(256,1116972981668618372),(257,11806479219254102499369),(259,1139547601768284214),(260,4612194980717128245333),(261,130302598029444),(263,34156213174251582665654304),(265,1720550987703746607),(266,1013402285671899176),(268,999917328065290387),(269,186923151433733),(270,20771459326487225480858085001590751248),(271,508963389520142377),(272,100067437764742),(273,105016045478050),(276,1139542110049198132),(277,7047444454062500708488),(279,4612190477664437837865),(287,508963389050380329),(291,1085469776657268881),(297,1139547610023649437),(298,14021056788619625930829),(305,12282388532),(306,12550823988),(309,837769598262722613),(311,9445854485756463677600),(315,4612100396326377136164),(317,8322211925),(318,103366039732276),(320,4612109407375734775863),(324,3800421122591674408982),(327,34156213151733582917926950),(328,1878051627853119541),(329,104465886920854),(330,1612350795918622807),(333,1107989974219931700),(334,139104932995287),(337,9076770979992178516051),(339,32040039493021579400593414),(340,1878034033922203674),(341,563017030140936221),(342,77380587431177754084917405),(344,549711270947254737214635131022),(345,123708950937735),(350,1387177408666705956),(357,1387137825308483613),(360,139100906020916),(363,76473745600614877771989046),(364,1139514621251829917),(365,12581143367518601535526),(373,9298113844446847803421),(374,4501501006575768625199),(377,37783433323425292444385340),(379,20771479621279251839931340023090495532),(388,80273342496835),(390,17614360255194815450199064448174727207),(392,224307217989731),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(404,4058720597063177494560),(405,3800421130838347161622),(407,1031444175731146949),(408,116561924366468),(409,125358017388676),(410,67),(412,562997787882020919),(415,122060220833975),(418,31133455808773399570071559),(420,14362984647),(422,14362927238),(423,14056914439506230026321),(424,508960090381336593),(425,30527885972708529082277920),(431,15053020595190753755202),(432,1585320400987480096),(433,923326993851793540),(435,4612194981814290841648),(436,932334193106534532),(438,1630351),(439,986377388634980484),(440,4612235513112969232461),(441,1139543211977121952),(444,114860939934234693262360653),(445,57128275853864432787701902),(451,4612194981816908087344),(453,623994323909329235074583462020),(456,229254953082916),(461,180326282944580),(465,4605550354733372429246883586282656626857328684),(467,14906410425567597207584),(468,129661352860747545828704270),(471,218259904036963),(472,77379554463060768196919446),(473,15385061989617507090438),(474,609131789255712101701691826229),(476,4501501006573151379494),(484,1396172513025105961),(485,8892375591354717569198),(491,68726724976688),(499,594278926303732229409510375560),(500,309518561313305554164122075180),(506,136904298651784),(509,1080982672120094832),(512,3726625153942196494372),(520,31133049957874784706830358),(521,186923755413586),(524,12654930343813439741990),(526,62128246087728),(527,169328482099229),(529,72845455256526777952116878),(530,977399330800853158),(531,8302016734450324480084),(533,999917878962077846),(536,3121521),(550,626463554157918757325051576452),(553,1491011),(554,139102919516317),(572,2150173130585465956269840052797468),(573,15975159623998408925225),(575,1117016417478811854),(577,1080987620459790493),(589,3800443658184346435652),(606,14020966716627682312237),(616,1153058409374597174),(617,563003285574426656),(618,9335178524913900683425),(619,67102135271651103778979985),(620,136905774383158),(621,74357239909522245437104278),(622,16912449632),(624,3023159),(625,508963386433118246),(626,32039670540121858879045636),(630,1121496924207546530),(635,1121518367436087446),(636,1720497661390233703),(638,1477234008655208465),(640,4612122919274396909628),(643,2292174757216165572668443964325932),(644,197369719611414),(651,423372453860253744),(652,1000349550337257283003001471029),(654,13208377720165357707305),(655,7181353014),(657,999917328870719671),(662,13208332683068834242601),(664,1080982672119824400),(666,881501563282706316697627066372),(671,999917878962176183),(672,563012082741321798),(673,1720442134777831503),(674,188023401308247),(683,563012079989481525),(684,616566985794377865345715175477),(685,37480722248663321169739820),(688,508967237542723601),(690,77380587593335930254500013),(692,16711901399),(696,1139547611097374889),(707,1121528814003601508),(708,115465624150921100168511526),(709,16040706222),(711,9187527987483609169974),(712,4612194959274168213557),(716,500916249433740749382317311395753122725932),(719,549499634591391785),(725,9445746396066402181280),(727,72845344589573134576918664),(728,4169459613248996679725),(738,139104932864213),(739,1044961022799675556),(746,186931137445973),(750,277331515939669825596911108140),(752,1842034377115516977),(765,1153060607593504956),(770,1751958533391704108),(775,15101255878),(777,118207298977924),(778,14020088513048997437500),(785,4612194981816908029997),(788,945823066051981443245023969324),(790,1387176309423513633),(796,567611759503734255396903468784800263159852),(799,9445872500154771898528),(800,118759538032776),(801,1751958533056086060),(802,1787965337157812228),(803,68725651447861),(804,1823994134176776196),(805,3318039),(806,1842008532686258180),(808,1878069770264739893),(810,124807321936022),(811,126035128835757662777286697),(813,563003285574426694),(814,1477290086768582724),(815,1589839394113216572),(817,136901949841555),(820,124826092160020613624643610),(822,3514653),(823,3350807),(824,3350811),(825,1107994922022354996),(826,3547421),(827,100615448461398),(828,1860048775423770686),(829,3318049),(831,3252517),(833,1139547060267884750),(834,1134975283402383447),(835,126039962567322489535766569),(837,170434436194357),(838,3449129),(839,3481897),(841,3547433),(842,14352044320389790793794),(843,973058653721318497156032217154),(845,1819512527466643500),(846,1842030525603495980),(847,4169401061503286976544),(849,4611965271844411719712),(850,436899747228983366),(853,3547445),(854,3383607),(856,3137847),(858,9445746394416664912029),(859,3547447),(860,14942340130748496445506),(868,3547457),(869,8993275956),(871,11990861078954968186946),(874,12544263402266236141574),(876,15237834846086183501911),(878,3318109),(879,4612068857383210950668),(880,14610298737421724516418),(881,1896082519909613618),(882,9076798002144061079635),(883,80273342496875),(884,103366375276596),(885,1026900988382969956),(886,9445746396616225120464),(888,136905372737705),(889,549700692219197857197966205078),(892,1139514621251829812),(895,136905372737719),(897,37783101282028117180194845),(900,186923755429973),(901,954843394345042004),(903,1134987379439861884),(908,118761685516424),(909,1441255792191021088),(911,963850593599782998),(912,819735405523927094),(914,3514711),(916,3481957),(919,31133566489239492101455880),(922,3481959),(926,9076770979996205965335),(928,114358941220999),(929,80273342496870),(930,193520556818449),(934,3481969),(935,1008886589873487968),(938,463926290647785513),(939,886439425257565840973453123667),(940,1441205211099373585),(941,1860048775423967270),(942,1107986125392363572),(943,138548934582325),(944,6247244621162532862840330510188548),(945,32039854985043497655459884),(947,1116992766703018006),(948,136354073264332),(953,62129588330544),(954,136351724003460),(961,968374536339898420),(962,563012082606710825),(964,4259959615288724256426998186333583670711435326),(966,118757323243553),(967,562996686356873245),(971,8302025743848468381841),(977,9445872495206566863053),(980,1711436586065436741),(990,1724939137335443543),(994,169333179736117),(997,1286196),(998,563010433473847383),(1000,1387141674136084521),(1004,10920981455022487576612),(1005,124807187562548),(1007,1121515068900688019),(1009,307042076661112988414421516332),(1011,563017030140674077),(1012,4169459609947844452384),(1014,37782510954689810357551133),(1015,1121500773101920308),(1016,563012082002665504),(1017,3800484180133484576809),(1018,1914091971288031280),(1019,77380144799408472895103136),(1020,123314344747336099095494722),(1032,62129319952471),(1036,9335137992517187469517),(1037,14094924823110016024646),(1038,1657386792192319529),(1040,138552828133500),(1041,1531292599292960850),(1042,954848891298914397),(1044,1135044010865778812),(1045,25636487227),(1046,1139547610023682263),(1047,1878069771338481717),(1048,229254953140309),(1050,138555176222816),(1057,1585329197751713884),(1062,125358620573724),(1064,193520556802127),(1066,77380144799411771899838671),(1068,34156213124710336557350944),(1071,194070581051477),(1072,210013029621815),(1073,2213848007116409045024),(1075,52292129844532700326723719),(1077,136349240836228),(1078,1139533865390080096),(1079,8191286718314249896081),(1085,1873559574641508393),(1093,1441214007326769193),(1106,1711436585125765173),(1111,1720443784716410974),(1116,1441214007326769197),(1118,1139528367697362984),(1120,1441220607819104301),(1124,1540287703718486098),(1125,103915594154037),(1126,210015110283326),(1127,8782563164870165105533010263318560),(1129,210013029818430),(1130,3416421),(1131,34156213174253781957345348),(1132,3383639),(1133,238052656472117),(1134,3416445),(1135,3121505),(1136,4612172460519565484112),(1137,1013423728363749521),(1138,1720442135448969278),(1139,1589822349669490710),(1140,202326246514785),(1141,136348636864561),(1142,118209782268051),(1143,4169450606049742061616),(1144,3383679),(1145,3137917),(1147,4612194984565821636688),(1148,539799287857172058024212349070),(1149,9445854489605224169636),(1151,123709554868360),(1152,4612194981816908152849),(1153,2695489),(1155,1121528813736173784),(1156,1112516666679001252),(1157,3137889),(1158,36876406926330942429200416),(1159,4169401061504629309457),(1160,37783433282875301464260644),(1161,3800421137435886804999),(1162,463901001746030621),(1164,3416405),(1166,29319919527919614859722784),(1167,3514721),(1168,732915817959602118987337768996),(1169,1445708813008764960),(1170,196820165517379),(1172,15827743316089871400992),(1173,10957829906074121445417),(1174,3449173),(1176,123709488275639),(1177,11363757328498919055401),(1178,3800484190578979282985),(1180,4612194981816908087334),(1181,243207025469734916),(1182,2629943),(1183,210564865777717),(1184,5637570588),(1185,999885439275024526),(1186,210014103650355),(1187,1031427681043161140),(1189,3137905),(1190,3023207),(1191,13134545706772720951337),(1192,16643686452),(1193,68725181423645),(1194,131948912214068),(1195,262470492037476332793191841836),(1196,140754200305879),(1198,140754200232119),(1200,9076811514592278274198),(1201,67798376576657329583401236832008650818),(1202,1139528367697264668),(1203,169328817692725),(1204,122113314174696520581120029),(1205,3416373),(1206,9445872508950931939516),(1207,9445872508949925167261),(1209,136904298651772),(1210,1878056573977665577),(1211,309519165997544756919495245870),(1213,3726683702387559399460),(1214,3579082728199984545824),(1216,3514709),(1217,169880251416644),(1218,9298280541413258748117),(1219,9335178533710866424028),(1220,495449840583925815),(1221,75264524615085071064031439),(1222,8449613206687674122437),(1223,3383655),(1224,2941285),(1225,55531041890345),(1226,10920963413135516311560),(1227,454896001514602537),(1228,1945617168343810110),(1229,1878047778421571637),(1230,4612194985664729186352),(1231,1139547611097506004),(1232,4612194985665198800944),(1233,108209781791927237838544937),(1237,609136927227217343842343977110),(1239,53332153114653),(1240,139102583947366),(1241,37783101282035264676986933),(1242,4612235508163488948260),(1243,4169419057209629024288),(1244,1711436584387518493),(1245,208915598639164),(1246,4612100382582146220070),(1247,1441205210763829265),(1248,170427993702438),(1251,62126098391085),(1252,1396146124611772457),(1253,14647106643980540108804),(1255,3578916077419572281373),(1256,13023838211936069525533),(1257,3449175),(1258,1724930340168572998),(1259,1724930340168548422),(1260,3449161),(1262,3579082725450534092808),(1263,3579091732649788833800),(1264,4501428926438655279142),(1265,34156213174253780749287479),(1266,2150190453584585897409895756611588),(1269,563003286044172317),(1271,186923486994517),(1272,4612122919271846379549),(1273,37783433305410893599178784),(1274,9445818456959444689053),(1275,123159597596768),(1276,4612172462716038299684),(1277,1540284404713799750),(1278,32989040255008),(1279,1121517267924459716),(1280,765084727268989092659156451372),(1281,1396149973036736550),(1282,100063142338614),(1283,4501442454832206561312),(1284,8191174119527472611470),(1285,562980193548107805),(1286,15101255886),(1287,170427993727014),(1289,927850937397469334),(1290,1540282755446382662),(1292,623994323245169848737755209778),(1293,279256165802983456),(1294,68725315903517),(1295,37783433305411993916112928),(1296,139104395993301),(1297,4612194981816908365884),(1298,4612235516959112167456),(1299,139104865665236),(1300,454911396824916009),(1301,1711436586065731629),(1303,3514697),(1304,2951794330158475034632),(1305,1108005919353659542),(1307,1121496924475981986),(1308,186923755470933),(1309,1531279404817883218),(1310,51509735024640776620070014376976121862),(1312,76473450434695294607851575),(1313,1441220602986995729),(1314,1585320400316006429),(1315,1744948),(1316,68727060488245),(1317,1022632168001088806074351689766),(1319,8117414171977224265868),(1320,1008923420962299957),(1321,968378385771675814),(1322,140754200223957),(1324,3579082728199178944529),(1326,1616860993286889573),(1327,1711436584052219964),(1328,463924093772029993),(1329,34156139337732942207516704),(1330,29319845709414272392757277),(1331,67102135271651103980306574),(1333,4169401060405453291552),(1334,3984951637365066612804),(1335,115460385735011465050636398),(1336,563012082740944949),(1337,3481929),(1339,229254349103172),(1340,122112945239815046994165782),(1341,123709555024007),(1342,136905372737751),(1344,70617752574672206583436846660133158978),(1345,1715940185089040446),(1346,1139542661952872654),(1347,136904298914005),(1348,77379554481080115716161564),(1349,6715317457704702353462),(1351,1711436586065690677),(1352,9076770979996205498463),(1354,1927609366165815349),(1355,13429734148748914237484),(1356,131955690618992),(1357,136905708339413),(1358,819740898182479925),(1360,16644743196),(1361,115154353777909426801123369),(1362,222108462866476),(1363,4612194984565821653040),(1364,76473745654672370307825840),(1365,65289927088805083517845558),(1366,118757323317384),(1367,37783433377473435775156301),(1368,1135044011402985687),(1369,1139536064413335652),(1370,34155954870293305429254226),(1371,11806425148020893155345),(1372,1711436585461653596),(1373,1008924524165496928),(1374,136901949841586),(1375,210015110283319),(1376,1720443783642538039),(1378,136905708339425),(1379,68010194893611054185111712),(1380,1135044011402911841),(1382,112710814769286),(1384,1616854395545960510),(1385,42540184482970700091045944135030931496),(1386,1878069770600489028),(1387,4612235505416387600413),(1388,136904768676053),(1389,140754200207543),(1391,186922815889437),(1392,5755947152634022387765),(1393,9076770979996205637767),(1394,140754200363221),(1397,9445746396616224137249),(1398,175925014896672),(1399,1121528813736173783),(1400,1607853794636169276),(1401,2287643992258695634966),(1403,74961592143371466979074180),(1404,162730472669201),(1405,1481740908830965798),(1406,9445746394417134674080),(1409,2515281262251981731506388558430236),(1410,13208377720165559361615),(1411,123314603042287727034376258),(1413,1139536061325410391),(1414,33551491928950896100589612),(1415,1860043277261791270),(1417,1130522268155822230),(1418,4612194981816907989030),(1421,1585320401457242144),(1422,118758464290951),(1424,1134999475543580712),(1425,37782916805584029322084412),(1427,34155733495845924578508832),(1428,77380144799411771631329440),(1429,9445746394417134698656),(1430,4058720597062304907296),(1431,77380144799408473029337248),(1433,68725986803741),(1434,1720437186975457367),(1435,118757994446981),(1436,279255616047169568),(1438,131955623321684),(1439,117661972086867),(1440,1080981565830127687),(1441,4612149942519012433961),(1442,1720437186975522910),(1443,1387177408398270493),(1444,1711436586065502237),(1446,1026944425064693846),(1447,1860048775423909950),(1448,1612349146651205670),(1449,563009330606374944),(1452,1657386792527913008),(1453,69219120722233432773116110),(1454,131951059410985),(1456,812186593374793230411278975046),(1457,1603340847884836949),(1459,72846082459336082153635976),(1460,1612345298226176038),(1462,119860794851527),(1466,9445872500154771898583),(1468,210015110414398),(1469,1135007172124975158),(1470,138548934918205),(1471,1130533264211607716),(1472,1720437186572705854),(1473,1135032458745126981),(1475,309517049860838085356178350126),(1476,1441214007192395808),(1477,76473708756679523212951740),(1480,4612122919274463871008),(1481,436899197338763296),(1482,1139528367697477686),(1484,1585320401255530525),(1485,479138177930515798609600180125229056884768),(1486,3579091739247865479200),(1489,13208332681418425950249),(1490,136354408882380),(1492,1612350795918647366),(1497,13134644792563942072388),(1498,1121528813736091831),(1502,208915598639163),(1503,136353871487108),(1505,307042983687519092713074475052),(1508,108211847827261846859669536),(1509,1603340847884836932),(1510,25636462686),(1511,7748142940296344128765738736795692),(1514,14094897793815267631136),(1515,175930249535520),(1520,972895730300797023),(1521,972895727079120967),(1524,2271899778577775274351287710793772),(1525,1819512527466668073),(1529,1108003718115508390),(1530,1139547059999326365),(1531,15385147574503235821645),(1533,886432171481282684980134993958),(1537,196266852524068),(1538,2941239),(1539,14942340134597927993410),(1540,4612068869479382556701),(1544,9297978721614351212598),(1549,3579091739247865643040),(1554,9298280544712867447000),(1555,1603350193599430733),(1556,136904768659639),(1557,1396172513025081391),(1561,17181909207),(1564,1139547611433017560),(1568,139104932864183),(1569,9445872513900143747292),(1572,31133418946813199999303688),(1574,226506979524625),(1579,4612122919272450531357),(1580,1139547611433148632),(1582,74356907868128918732193926),(1583,9076770979996205498502),(1584,1612349146651181143),(1586,14496702599),(1587,1612350795918622799),(1588,1720437186975481918),(1590,34156213124709237045723168),(1591,972895727750545543),(1595,136901480038575),(1596,3800484194429753286741),(1599,9076770979996407218326),(1601,1540287703718486038),(1602,108205613039440712989982783),(1605,1612349146651205719),(1607,1724940787072729168),(1608,463926292661288996),(1616,169328817659957),(1618,140754200477909),(1620,1139547611433148648),(1626,8302034753247350751377),(1627,1116978477884170325),(1628,562996686826504221),(1632,1108001519562055830),(1635,1441205211233746973),(1636,7711153400711058325512),(1637,238048294379570),(1642,9076770979996205965462),(1644,4501446951832616607794),(1645,1396163716931960851),(1649,1657386792661942313),(1651,210014909087799),(1654,999917878962151559),(1656,16712007895),(1657,9445746397716004733009),(1659,9335137996365948010660),(1662,170427993702422),(1670,972895729294057607),(1671,13134545706773861802025),(1675,1860055372158091314),(1677,14315123789751604518916),(1681,1107986124788383891),(1682,202317723713553),(1684,1711436585126035509),(1685,1013431976379072695),(1686,93096364764195256132927541),(1687,4058720597062372016160),(1689,136904768684215),(1691,1603336999258464292),(1692,7932955736241568268438),(1695,2150158270771006118239627001348102),(1696,8892344050210917433480),(1699,139104932864215),(1702,131951059804241),(1703,193520556802065),(1704,549495783079452719),(1706,1657386792662081584),(1710,1121528813937500376),(1713,9445746396616225054880),(1717,237502900961340),(1718,123155436830816),(1721,61147003104704680988997221355635703874),(1723,93702007797182400056147986),(1725,999917878961578119),(1727,262472003526792244406432153644),(1729,9335174030110970544343),(1731,14564368470),(1732,4612122918174616682551),(1735,136903760986196),(1736,9482747966750479745108),(1737,1121528263174127700),(1739,16644284550),(1741,1612345298024448007),(1746,563012082741321815),(1752,4169459609949992108080),(1754,1720435537305329726),(1761,999917878961954963),(1762,1387164214124494889),(1766,119687567288493311217205314),(1773,1657386791655301168),(1774,4612122918174616887351),(1775,118757994422408),(1776,1711436586065633325),(1777,11437445230550093045801),(1779,1720443784716410942),(1784,3800484193329906098217),(1787,1477237308465479748),(1794,135255031472341),(1795,208915598762037),(1796,972895729294246024),(1799,1387164214124421149),(1801,208915598770235),(1808,1860043277261791294),(1810,1445712111543705662),(1812,1842030525804879918),(1813,115465624466195064988426334),(1814,169328347815977),(1815,176475643240501),(1816,32989040255024),(1819,68723168157744),(1825,7305658333200229924999),(1827,119688268305299409180672066),(1830,1441185969176182829),(1838,981897982156128310),(1840,119860593524838),(1846,1819512527668027438),(1850,10805313564),(1851,10804756496),(1852,6494042131851214160008),(1853,123155839500384),(1856,105015642783906),(1860,837766848812695697),(1863,32039855016569794759639046),(1868,1000371018179327175831755505717),(1871,274853821881965740856231542837),(1874,93098061459254595981475844),(1877,1117016417478754461),(1882,4612140932572992127036),(1885,4612194981814827728934),(1886,2150170652891482066175843270770732),(1888,9150287690828062826578),(1889,1116978477884153938),(1890,1117016417277452433),(1891,563003285574426679),(1903,463926292795531286),(1912,1612350795918647383),(1913,4612194980716457140284),(1915,1873554076613664806),(1916,74356280534697629862477956),(1921,210560503685170),(1922,68725986992181),(1926,1116954835833462792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695783 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5a007cec704f5 0x3be2bc85b509f2 0x42c6852f19e1 0xa7408e417d902a) (w 0x47640a817d1026 0x12d409f89f515a5 0x56c0be88130c6a 0x205408e88090876)) (q (w 0x47410a8806823b 0x27408e88bd02a6 0x475a880a823b 0x11d402c8b2107de) (w 0x1e9c04e880504f6 0x33c4403409d823a 0x4d4535411d813a 0x14bc08e413f88d2))) (q (q (w 0x29f440340018002 0x201a08ec001013a 0x2ec317809d1866 0x2054000811d1012) (w 0x276247896c8003 0x21da05dcc83111d 0x289a08ec0591482 0x3bc204415386e6)) (q (w 0x114c0c7869a81df 0x29ec365417d84fe 0x1645238a27088e 0x38a44b1418f8052) (w 0x1afc3a3877b0602 0x2d3c25581990e6a 0x20442718ef10af2 0x9fc22982e71166)))) (q (q (q (w 0x7c645488c31176 0x1dec1de882b03b9 0x66439a874709d2 0x2d3c24e84ab0952) (w 0x20442718ef10af2 0x7c409782e71166 0x9fc2298a211186 0x171422188a90916)) (q (w 0x1e420c7c18f0052 0x18fc1378d25084e 0x2d3c24e87470286 0x111c1738b3d1022) (w 0x18c4014805910fa 0x289c3788a271362 0x87c43e4029831e 0x1f408e8b0b10ee))) (q (q (w 0xa4000802100b2 0xb94170817c8043 0x1f60ab8ba88053 0x28e419080530de9) (w 0x1cc433818680a7 0x18a42528478823b 0x17c46458de10b06 0x5f60de862882af)) (q (w 0x15e44c788f10b11 0x7764a38000831f 0x366a0f8c5f30c29 0x9740b3809713ca) (w 0x9cc13c85bb04b6 0x7e66088836812f 0x85641282eb0f85 0x22ca136ca8b106d))))) (q (q (q (q (w 0x2a5a137c88f1022 0x104c2058a8f097a 0x260436087710e76 0x1aa44b586ab0d2a) (w 0x32842c8845f08e2 0xb0c2f883390c8e 0x1643c9428787de 0x172430d428b8f22)) (q (w 0x1574292862f0a1e 0x21644678752851b 0x306a14fc23d19c6 0x323c31342a18652) (w 0xabe0a0886e854b 0x20e7c1cf0001 0x30145d1417f82fe 0xb16073875c8573))) (q (q (w 0x1d1a169c32114b1 0x2bc43b42d5831e 0xbae011887e85bb 0xbd613d88250d49) (w 0x28c202fc05f0001 0x263c4d142fd832a 0xca6687892b0e46 0x36e21f80db0fbd)) (q (w 0x420e5c1cb0001 0x1a72196c495090a 0xc0418382e3046e 0x5a1a5caed1c52) (w 0x1e7a00bc74f026a 0xa642ec87c10262 0x37c131805b007e 0x223c50e88c686cb)))) (q (q (q (w 0x291c3e08951144e 0xacc506836507ea 0xdbc37f876886cb 0x2cc1b1819f06d2) (w 0x1f2c1b28009017e 0x220c50e813286cb 0x22721bbc87310da 0x5c6328377087e)) (q (w 0x4c43ca8a470166 0x2fc1b287cb0f6a 0x1ecc19e82f48707 0x31943dc87c1087e) (w 0x2cc4a080d7002e 0x2fc1b287cb148e 0x259200bc383026a 0x18cc04e42f58b8a))) (q (q (w 0x91c0ff8b8a813b 0x414115809903d2 0x4ac08b843d0232 0x16c0408c651286) (w 0x2c40a380b90e42 0x8aa08cc0e10f9e 0x16c4a1812b022e 0x2e418a8049008a)) (q (w 0x3840a3843f0856 0x1263e781190162 0xb64566805b0455 0x1cc0a38123023e) (w 0x20f45bf861e822f 0x1f2c1bd811d1326 0x20404c80070f9e 0x51c04d83850712)))))) (q (q (q (q (q (w 0x3a24000805b00e6 0x20404c8125020a 0x51c05e883700b6 0x397408b807301c2) (w 0x2b343e784550976 0x115425d8e5d0f9e 0x12605e8b950092 0x1baa04cc0090625)) (q (w 0x42ac87210eaa 0x3984317857115b6 0x26418c819f0ed2 0x241b1836f06d2) (w 0xdbc2268a470e1e 0x241b483630e1e 0x45e25d8cec8137 0x9ea08cc65b04f5))) (q (q (w 0x5143cb411d89a6 0x48e6a382f4823f 0x9ea092cad704f5 0x14dc2ee414597ee) (w 0xa06140827a85eb 0xd12176c58505d9 0x14dc5f443138336 0xc6619c827a862b)) (q (w 0x87219cc2c3105d 0x17c4109421d88ce 0xd161ea890e8427 0x6d2076c16701d9) (w 0x14ac00041b58b82 0x926124800086cb 0x2125c24b0001 0x14a4000417782ee)))) (q (q (q (w 0xe0e293800086f7 0x2127c24f0001 0x90c0004245848a 0x19603280008487) (w 0x2031c0630001 0x68400041c38386 0x68e0d180008343 0x20bdc17b0001)) (q (w 0x69400041818302 0x71e0e38000834b 0x20e2c1c50001 0x6bc0d54001839a) (w 0x6260d781888357 0x9420c3c1af030d 0x6bc29941cd835e 0x6be0d7852e84a3))) (q (q (w 0x61a1c2c17f0a21 0x8162868511040a 0x13d45b489911a6d 0xd942238d5c8713) (w 0x1c84007871e8727 0x1c2c1b28d3319e2 0x26418b836303c2 0x1d3c004836f0c02)) (q (w 0x26c0cf886b0726 0xe7e19e81188733 0x1c2c1cc843f0e3e 0x67c1c9874f03c2) (w 0x1d0c04d86010132 0x241b78363062e 0xe7c385439990d6 0x111c222871f0e9e))))) (q (q (q (q (w 0xe964358743087e 0x1c7a1d6c2c91b11 0x34cc67887211bba 0x1d3c0f0870b08ce) (w 0x2640cf85ed0c6a 0xd8c18b809b0c02 0xe94435800906de 0x391c0b58644876f)) (q (w 0x37c41c4804d0626 0x160c309871f07de 0x1b9c18485f10b3e 0x149437584f50136) (w 0x291c385819f076e 0x21ac3a18399032a 0x1bfc233874e809b 0x13438f87211be2))) (q (q (w 0x26c523870b0c26 0x149437583990e86 0x1360cf886b076e 0x1c2c0f086351949) (w 0x2aac2ec871f1452 0x180404c81a90e42 0xdbc1b183170e86 0x149437583a50012)) (q (w 0x26c161819f076e 0x1364358399009a 0x2fca04cc14b16cd 0x129c3fc409b8bb6) (w 0x7a20b5c4cf099a 0x206a0cfc24b048a 0x206a0d4c77d0e6e 0x35543a3898f11e2)))) (q (q (q (w 0x28bc1d48357011e 0x15ec19d83d10352 0x7862338d28811f 0x17c0e18d230099) (w 0x2c02641c380c6 0x262a005c0150022 0x15ec0ef40158876 0x6943ba829283bf)) (q (w 0x20e4641883e8613 0x3f4071804c8627 0xf402643179bbe 0x2c40264357862e) (w 0x127419b881a86c7 0x694079829286df 0x31fc66a8a128733 0x22e21d2c5db07f2))) (q (q (w 0x19407e43a9857e 0x3f46868362876f 0x1321b1cb3701ce 0x80a071c0e301b2) (w 0xf3616f8de3127a 0x3b21eac37b19e1 0x39c1d240ed85c2 0x30ac07687d885c3)) (q (w 0x1ab4347828519b6 0x65412c86a10d4e 0xa1662e8c7e81db 0x29bc24e818d17f5) (w 0x15e44c788f11c56 0x7560ea842a874b 0x67a15cc2b91bc5 0x26e04d800104ce))))))) (q (q (q (q (q (q (w 0x23c46348be30cf1 0xf6e060831687b3 0x34ca1f0cc6513ed 0x2b445d443ff86f6) (w 0x31fc27b8337093a 0xf6435f440d8bae 0xa161fc8284884f 0xfe462f804118fd)) (q (w 0x8940d540418bae 0x9a407588ed052e 0x634397887281d7 0x9a40e182991852) (w 0x17c031874f01b2 0x22542ec833d009e 0x226c1b281ca81b3 0x1ca45b48bb3031a))) (q (q (w 0x58437786f5131e 0xfbc1908c910826 0x224c06c889504f6 0x2adc3ca422587fe) (w 0xb7c4cc86c907c2 0x6943da82930582 0x27dc52380bd025e 0x36444a833d01fa)) (q (w 0xd9444d83ff1126 0x37c11288731852 0x20ec52889fc81b3 0x17c4fb422581b2) (w 0x3046b643e181fa 0x4bc112441387c2 0x1ed2112ca470826 0xbca1bbc7cb06ee)))) (q (q (q (w 0x105c1bb441388ea 0x17c73d4429844a 0x37473d444981fa 0x30243da8e750892) (w 0x21cc13d83ef0852 0x36606c883b044a 0x8860e782210395 0x37c06e8d6d0302)) (q (w 0x3dc76f889306f6 0x111443988950196 0x92c0e740dd81b2 0xe341c540f786ca) (w 0x224c1bd850f070a 0x1f2c3da847501ea 0x21cc44a85d104d6 0x3dc44d800d03b6))) (q (q (w 0x260c3e240f580be 0x7fc13e85150636 0x7f61bd81cf03fa 0xc845b489911765) (w 0x226c07a81fd1126 0x6340d6805f01ee 0x9ec20b886d112a 0x364222887307de)) (q (w 0x71a07ac83b03ae 0x1ed20d6c3650496 0x2d3c3e587651692 0xb9c0d6889b14e2) (w 0x17c444a883b01ea 0x364222887304f6 0x15041bd889281eb 0x6b444d863b0bce))))) (q (q (q (q (w 0x3da0d6c5d9112a 0xb7c75d889b01f6 0x6340d2874f0cc6 0x225419e80f5035a) (w 0x21cc13d841710da 0x9ea07ac0d9088a 0x68427641ad850e 0x89617381ac83fb)) (q (w 0x105c44b885306ee 0x20ec06c844510e6 0x9ae3f080f503fa 0xdec44d85411125) (w 0x13402f81cb06ca 0x9ec44a833d0166 0x9ac06c844510e6 0x9ec5388894850f))) (q (q (w 0xe1606c844510e6 0xd940e3822d1c6d 0x21cc13d83851136 0xa1c13580d9088a) (w 0xa1c02e883a850f 0x3743f080f504d6 0x3d6648889280bb 0xa4c740826b82f6)) (q (w 0xfbc44a87e11076 0x13d40ec428782c2 0xb0c12c889304e2 0x7660b0817702f6) (w 0x40c08280870099 0x6b2043c1290256 0x285424e808705be 0x1ed473a86a111b2)))) (q (q (q (w 0xb0c12c8c0904e2 0xcf444b87e110a6 0x41613d83ef112a 0xe2439182831a2d) (w 0x224c27a8edf1a6e 0x22540ec810502fe 0x1114439827b07de 0x1740b080dd01b2)) (q (w 0xa1c13581fc820b 0x1740b081051076 0x21cc1f788950fc2 0x17606e80d9088a) (w 0x22540b0818101e9 0x364222887307de 0x2bec6fb40dd80ba 0x143c18d83d309e6))) (q (q (w 0x9240ff81850f2a 0xdec0e581cf031a 0x225407b889b067a 0x4166d2827a81eb) (w 0x3dc094c1fd0395 0x3d409440f786ca 0x226c082889306f6 0x21cc44a87e101ee)) (q (w 0x17403180d9088a 0x41444940f581ba 0x8841b2837b1136 0x1c03180dd01ea) (w 0x364222887300ba 0x291c1bb405d912a 0x58414640d9882e 0x9cc13a889f056a)))))) (q (q (q (q (q (w 0x1abc4b582590f8a 0x138c50788931136 0x37644a8195126a 0x166c41582e90a0d) (w 0x1b243a3877b1116 0xa5439c898f0e6a 0x226c11e85791022 0x28da07ac89710a6)) (q (w 0x22543f080f503d6 0x17406c80dd1076 0x3a207ac5bb04ae 0xe043c440e98af2) (w 0xce4328877b0c4e 0x1cd416f86c911ba 0x148455e87390e62 0x5a40b389e50b1a))) (q (q (w 0x16ec12e825b01ea 0x38b4139827904ae 0x225419e889710a6 0x17c402e80dd1076) (w 0x55a07ac0d90586 0x96c3348709021a 0xcf41d18315154a 0xe0435c88f1131e)) (q (w 0x17c454782c31376 0x248207bc8d90a8a 0x4160f58163046e 0xe8c2c180f717ad) (w 0x37c1c081051402 0x1dc410989bb151e 0x1a3c53989810d82 0x25ac35580e911e2)))) (q (q (q (w 0x3d435086a70d52 0x1f8442985f10586 0x20ec44a833d112e 0x3d602e80d901ba) (w 0x2d6207bc3c70fc5 0x19e2086c5790b32 0x4a62bc898f190a 0x1a243a381050219)) (q (w 0x107425480df0252 0x226c27d823d1022 0x2b6c614862f035e 0x20ec07a889f10da) (w 0x17419e80d901ba 0x105c3f08853112a 0x2cc026405d913a 0x37602f806301b3))) (q (q (w 0x2de207ac3651951 0x138a082c2e90b0a 0x5b4281410d832a 0xb342aa8af10aaa) (w 0x55e4c988928253 0xfc0f48177039d 0x12cc42a41778346 0x15940e685ac8303)) (q (w 0x66c36a41858b16 0xb601681868347 0x7361c1817f0a29 0x16b20bbc177038d) (w 0x2a0ecc3df0ace 0x10d459785ab0fee 0x46c25b800a83fb 0x15ac0bd850e83ff))))) (q (q (q (q (w 0x17c031804c8427 0x70e0e180fc84d7 0x3ce0d280f30f05 0xd7a138c05d1105) (w 0x2e418b42738bc2 0x214005427580ca 0x237452f88228507 0x882143c4671232)) (q (w 0x3f2025c1cb0096 0xd04056428d84d6 0x89e11381aa815b 0xa214ac7db0b8d) (w 0x2cdc1ab40298436 0x89e0218226862f 0xce610180170609 0x346a14dc0e70535))) (q (q (w 0xb0c48843778c0a 0xe26161847a870b 0x1d82170c43905c1 0xe5c005438b9cda) (w 0x74c18a88a4871b 0xe8e060804c83a7 0x10ca1e3c1470b5d 0x176c1a381a5084a)) (q (w 0xd6c19b8218868f 0x28210cc04f04d6 0xa0e09e83c70506 0x147a1e3c065049e) (w 0x109629e853919ce 0x16bc14183dd0015 0x1243c54283849e 0x2e402640499092)))) (q (q (q (w 0xe6414b82690853 0x18b431542698bb6 0x3a0469643998c4a 0x10d600481eb057e) (w 0x299a225c4c30731 0xf7404284230976 0x4f6004813d01e2 0x130c1eec34b0ff1)) (q (w 0x38b4586444d894e 0xd7a227c46508b2 0x12841e284c50696 0xf8c3a08acc88a3) (w 0x404053447980e6 0xd0432680d504ba 0x13f41ad8323080a 0x19bc338845900ae))) (q (q (w 0x11e400540a787a2 0x3560048455027a 0x40649981c105e9 0x4f62c082311aa9) (w 0x255a118c25b1671 0x160417ac96b086a 0x9cc1d381e50d82 0x15fc10744058d72)) (q (w 0x151c5528957180e 0xb640f4861f03d6 0xa4c2e682670342 0xba417182df052e) (w 0x129c59344358012 0x11e4118840488f3 0x10161e7846508b2 0x266c13c84ff0ab5)))))))) (q (q (q (q (q (q (q (w 0xbec11c82350b2a 0x1dec6d886ab0e9a 0x2e042bf877f0eee 0x16047144481879e) (w 0x1fe41398db10a2e 0x130c23284590902 0x1e6421f8274890b 0x1aac4b3848484eb)) (q (w 0x31a46d8877f05f6 0x4dc26182750af2 0x105c13f851f025e 0x147c2ed8405066a) (w 0x3c419a841704fe 0x15e43a38d5485f7 0xbe40c682750eb6 0xa4c09781370986))) (q (q (w 0x115c17d82df086a 0x176c23284590c02 0xf3c20b827f0a3e 0x33b213ac0f1066a) (w 0x2e943b48d97068e 0x9a417882ef055a 0x9d431e82f988aa 0x9d600484bf01e2)) (q (w 0x36c09d826b0c81 0x9d613a88c3087e 0xbe600480e705f1 0x38421f80db0519) (w 0x16040f242fb8276 0x10921a3c27312ae 0x1c62202c8e91296 0x36c13584258276)))) (q (q (q (w 0x8c44e38346886b 0xf3c232845908f2 0x218415b8f02868f 0x12162618259090a) (w 0xbec4234487868e 0x121e22984870913 0x101424382e70911 0x9d613a8601082e)) (q (w 0x9d613a82fb1185 0xd1a202c0650849 0xe344ab434785ce 0x17ec15a82bf12de) (w 0x8c44fe82b5071b 0x24173808d041a 0xad415b838c890f 0xe36004808d041a))) (q (q (w 0x28f20f1c36503c5 0x239c4ef86b70062 0x5ac58683a10e3a 0x255c60383bf1a5e) (w 0xb9c1188e291cda 0x3542018c9fd057e 0x2c3461581990066 0xafc01888b304b2)) (q (w 0x21a445d89fd0462 0x1164232827503c6 0x1154141403185ce 0x4bc09b879f00ca) (w 0x9d40f180310067 0xc613a81e3108e 0x5ae07382df04d1 0x43c36084a705e9))))) (q (q (q (q (w 0x8c443488bb0602 0x34bc58688b2821f 0x39b44ab8c07077e 0x21a445d810f057e) (w 0x43e11880e70bb6 0x2d8c04d83831151 0x8646cb88b3034a 0x276448f84cd093a)) (q (w 0x1b0436186c711aa 0x1e7c1e88233060a 0x2f0c004816b01aa 0x744434858d0c02) (w 0x78c018816b021e 0x26e22c846504ea 0x161404d84a71659 0xc4459816b021e))) (q (q (w 0x1164232827503c6 0xefc2c18d2e8063 0x2f545e4409b894e 0x43e38e87390efe) (w 0x9d40f180330061 0xf441e3879e8063 0x2f443f41d1877a 0xe9a119c0310433)) (q (w 0x11f408786dd0d92 0x363c2f2410f9606 0xc420b862f06ca 0x2432134c2330bae) (w 0xf3c08784a10bee 0x19f40018ea4821f 0xec32189e31aee 0x63c1d482350b6e)))) (q (q (q (w 0x1aac35b81e50c4e 0x192c3a388f11056 0x16543a986c9074e 0x33042914003879e) (w 0xb7c173883701e2 0x4c19b80030bae 0x165424e874b13b2 0x43c1be8381041e)) (q (w 0xf3c4258879082e 0x1e446c784048007 0xa009c417026e 0x21f443b810b0c02) (w 0x8cc0098269167a 0x361a001c0bd0062 0x4847044013882e 0x211c087c2e10063))) (q (q (w 0x27f4423423393fa 0x2d4135823315ee 0x8ce1fc81350582 0x21fc3e080130182) (w 0x4e00187c108d2 0x9a60708e7701f9 0x1b4432e42758ac2 0x2a9407083d90856)) (q (w 0x9ac13a849d180e 0x15e406d85b10642 0x119421f83d50f6e 0x1efc3dc87bb0f5a) (w 0x14213ac1e308d2 0x38413682e7084e 0x21dc20b82eb1b1e 0x78c3d882c110fa)))))) (q (q (q (q (q (w 0x78e001801304ea 0x1eaa13ac3651b05 0x103416f82e705c2 0x2d43db804d01ca) (w 0x1efc3dc843707aa 0xafe4fe88448507 0x103404785b10ec5 0x20fc41e878b0af2)) (q (w 0xb0415f81ed0a3e 0x484170828308ba 0xdd407e8c65025e 0x9ac026833301ca) (w 0x9d41ea80b5066a 0x10dc060849d0636 0x4c0f180a913fe 0x2422b84170006))) (q (q (w 0x21fc2378aa08007 0x4e00188c708ce 0x2612047c2190f81 0xbec10a41e3897e) (w 0xc00981e303db 0xa0e1b28ad883c7 0x3a040f48267052d 0x2b640f642678012)) (q (w 0xc00981e306ca 0x5a4601894e8007 0x78e05e87b88027 0x21340f6c4bb1319) (w 0x27fc18d81e30026 0xa5e00482c30152 0x21dc1758b4303f1 0x119c237808f052e)))) (q (q (q (w 0x23e00184570c02 0x7b429f8095108d 0x4c454813507f2 0x2f43e082c10636) (w 0xfe46c384151166 0xc22b841710fe 0x1d34716809e812b 0x8f436086c512d6)) (q (w 0x1aac478844a813f 0x15e43a98747053e 0x21a445d83cf103a 0xc461809508ca) (w 0x15ec67142979166 0x27e362809f0e9a 0x1c7419d86c907b9 0xf4402b874513be))) (q (q (w 0x25ac4ec80a6857f 0x1afc36086c30ff2 0x1e7c15f844d094e 0x22ec20b827f01aa) (w 0x22cc23487c110d2 0x231c14b8003012a 0x8c474f40a7811e 0x211c173803513fa)) (q (w 0x119422c8869014e 0x29e00180951166 0x17e4118c96b089d 0x280c01a89e10d5e) (w 0x211c12c819505ce 0x4dc261879f01aa 0x231c4348003014e 0x25423487c1011e))))) (q (q (q (q (w 0x228204ac2971166 0xb0409a835303da 0x2a44ff831b03c6 0xd8a053c009047a) (w 0xb9c2424297887e 0x38414b883f068e 0x21dc23487b90276 0x22b40018457014e)) (q (w 0x254458885b011e 0xbd63178a54857f 0x172467b802d0a19 0x161c016c55d1886) (w 0x2340eb89931142 0xbd443b84690f72 0x115c45a82bf0c5e 0x2404a808f0006))) (q (q (w 0xbd60118836857f 0x1f217dc87d021a 0xbea180c7f30b6e 0x30a441e42fb817a) (w 0x43418081ed035e 0x27fc18d80a9093a 0x175c0728c7f066e 0x115c06080b5009a)) (q (w 0x229a180c009086e 0x1efc160801303da 0x2a44ff831b0602 0x255a180c00908ae) (w 0x13040df882b0596 0x27c478896b0786 0xc1c4db86bf0d82 0x11b422e82c1026a)))) (q (q (q (w 0x21f459e87b1047a 0xbec18088791096 0xafc04a808f0006 0xbee0738296837f) (w 0x8dc72643018276 0x1134430862b161a 0x1ab435b86bf0efe 0x8de0ca82e7141e)) (q (w 0x1aac47889451b89 0x2c1c67187530e8e 0xc2c4bd4307980e 0x1a6c34e8307061e) (w 0x265c2d880c50322 0x8f42bc816909ea 0x1aac4788398818b 0x1d4c3a3829f089a))) (q (q (w 0x15e41e7881d013e 0x27e22c8465018a 0xcd420b810d0a3e 0xc0411b8844818b) (w 0x11640628865116e 0x27c3df40c588ca 0x11a406287ad0f76 0x2540478003037e)) (q (w 0x1abc1e4409f857e 0x36440118687106e 0x115c2c680bd1102 0x23c04a82bf013e) (w 0x7b44ff40c58006 0x64644088ab0152 0x220443a85251b05 0x23c062843f017a))))))) (q (q (q (q (q (q (w 0x273a062c09f012a 0x163c3db8259032a 0x18bc6c1895d0a4a 0x6440dfc43f0b1a) (w 0xc6c00941918012 0xa74440875f13fe 0xc22b80c50322 0x27c15f8095011e)) (q (w 0x18bc292802c818b 0x1fcc2de8400805b 0x2184118419182d2 0x11ec26186af0efe) (w 0x121c01a838d141e 0x20f4451819505ce 0x264c232845908ae 0x18bc6c1895d0a4a))) (q (q (w 0x7e2118c335087e 0x11642018bb5046e 0x8c445f833508ca 0x22ac5c1819083f3) (w 0x9b20c8c23103f2 0x10fc0df895d0eaa 0x100c0c882150c5e 0x25415f809f018a)) (q (w 0x2252001c003011e 0x7b4449408f8122 0x2f46a38872812b 0x2bbc5a6409f8006) (w 0x1e62062c417012a 0x7f4347814b15f2 0x9e444a86a70c6a 0xc6c06281690026)))) (q (q (q (w 0x2416180a913fe 0x2c1ef86b4818b 0x5431a815b0297 0x3140c8c8730876) (w 0x3141418190818b 0x22540098094818b 0x6465388836812b 0x2f4011887710fa)) (q (w 0x115c04f8835018a 0x1d54449409f8006 0x257413a883b005a 0x2340eb808f087e) (w 0x52a016c0090c5e 0xb421d8015105a 0x1a2c1ec402d8c5e 0xbea046c2e70d5a))) (q (q (w 0x42c086883b1cea 0x52e44d808f018b 0x10d20dfcc4d0f29 0xc016843f0296) (w 0x1b2438d402d88ae 0x338c0da87530c3a 0x13ac273812f077a 0xb6129802c8297)) (q (w 0x362eb800d01d5 0x2a9c4ce83c112ed 0x1ac40a740eb8af2 0x214c44b82e7141e) (w 0x4ec17d883b032a 0x11220a7c895082e 0x10fc0a7813b01c2 0xb441a847108be))))) (q (q (q (q (w 0x2832016c09f0006 0x53e307809f958e 0xb422b81490876 0x6d66ef804c805b) (w 0xa4c10981a104cd 0x91c0ec41a18caa 0x6142fe81e90b16 0xf7c04e89871196)) (q (w 0x18c400a800b0ac6 0x25204ec009105a 0xb8204ac31b14a2 0x27f4206883b05be) (w 0xf840978a51112a 0x226c1ea8893087e 0x2542eb8a9b06ca 0x2a44ff80c11576))) (q (q (w 0x1eaa04ac00910e6 0x1bb20c2c7bf021a 0x18d40ad800b07be 0x229a0ebc43f002a) (w 0x12bc18d832f0026 0x21f405489ff0966 0x1f7c1ab41d98012 0x39c05480c109be)) (q (w 0x2421f802315b6 0x7a4702883683d3 0x764086817905be 0x22820ecc1d70bae) (w 0x1e1425984af065e 0x21dc45880a913fe 0x20d43af81d703b2 0x75e00480951a8e)))) (q (q (q (w 0x76626f826b18dd 0x2a465280b51532 0xe4c21f85d710fa 0x76402641e98012) (w 0x2a40608ca5016a 0x2a6004843f0bae 0x64643b80230321 0x351c41a81e90152)) (q (w 0x55a04ac09503ae 0x156a0abcd830a4a 0x383c5ac82e305d2 0x1a843a3888b0596) (w 0x20ec07383a50d7e 0x55c44d823d021a 0x225441a82c1087e 0x9cc55282fe82af))) (q (q (w 0x1ddc0af882b0d72 0x266c36086d30e62 0x15e42d883210af2 0x9d4449889b09ea) (w 0xb0441a815707aa 0x1ed4230847308ea 0xcd421f8897112a 0xf7c23a8a8882af)) (q (w 0x56c04e800b106a 0x10fc22b80150c6a 0x12d40a5401582ae 0x61448a88450af2) (w 0x10fc318882d1882 0x3473a8316813b 0x6140bc80e705be 0x20d43af84750f7e)))))) (q (q (q (q (q (w 0x55c21f8457013a 0x81c41a409d802a 0x8f423a82c11c62 0x5404e88b10f72) (w 0x288c6338158802b 0x1efc3db84f514ba 0x117c23887b90f76 0x351c41a875f08ea)) (q (w 0x55c00a839307aa 0x105c0168335012a 0x53a00ac00308ae 0xd8a016c149087a) (w 0x115c016409581ce 0x2760018015113a 0x20645ba81810015 0x39c3b3414b8c66))) (q (q (w 0x12d40a5414f8196 0x5341db414b887a 0x10f40a1809e829b 0x12d40a7843d0856) (w 0x227404e87c108ae 0x39e2001c003002a 0x15e415240158486 0x22d42338876813b)) (q (w 0x1d6c01d81a8813f 0x55e16687d0829f 0x17e42a68211029d 0x21646978711123e) (w 0x15e4266890d041e 0x5662c082f6829f 0xf4434a806b0229 0x12842538675078a)))) (q (q (q (w 0x17c44f8877113e6 0x34e2035c2cf1372 0xdb429185d3044e 0x60600482d882bf) (w 0xda20ebc0090df1 0x2474041d98012 0x7e600486f283d3 0x135a0fec0090559)) (q (w 0x2411142078012 0x8460048ef8841f 0x7da109c0090ce5 0x2404341f78012) (w 0x67e004819e810f 0x2d6a004c00902ed 0xfe466a8a33150a 0x2724270813c82ef))) (q (q (w 0x4ae0af812a827b 0x1d1a0afc0b504d5 0x274443f4223874a 0xc20b8d87099e) (w 0x142113c2c1026a 0x8c6160808d0d7e 0x211c1d28711099d 0xc07082270462)) (q (w 0x89e45983cf026a 0x227211bc9d1099d 0x89e3e088c3044e 0x90e160813513f9) (w 0x1a8420f42478f82 0x10f446187c1011a 0x166a129c8b3044e 0x90445985790446))))) (q (q (q (q (w 0x39c0a6879f07a6 0x94c42388c3087a 0x94c4234223844e 0x50c158812a8483) (w 0x370c2ed80e712c2 0x94e695836d087a 0x9041138223096a 0x26ec46d87708447)) (q (w 0x2cba113c8c70582 0x18cc0a586830286 0x89c0a5c43d0446 0x91c44e87c10006) (w 0x7b400988a8844f 0xcb420a831b0466 0x361c1fc87c10582 0x23e2003c007082e))) (q (q (w 0xb7c3cf8a530282 0x1fb462b83d11466 0x11457187c1026a 0x1c463849d18fe) (w 0xfe420b8d8719aa 0x57419f85db01ce 0x22744598227108e 0xf145cd8bca800f)) (q (w 0x25f403687290e26 0xc840b686f51232 0xcc2009c0531472 0x73c28a80630796) (w 0xbc40f4824b02f6 0x1162ae83830342 0x132442886c108a1 0xb044e88291046e)))) (q (q (q (w 0x4c4544053826a 0x16344348601008a 0x1aa022c87f1166 0x1b7c13b81f5003a) (w 0x22ec0298045118e 0x21fc09a82c110d2 0x89c42385db01ce 0x1c44e80030446)) (q (w 0x254c46340078f82 0x1ae0a58006803b 0x72003c931000d 0x211c003887f00d6) (w 0x21aa003c7c1044e 0x28403783ab1c86 0x282408881030456 0x12ec04282af024e))) (q (q (w 0x7f200ec0e10276 0x1cc00a8181149e 0x19400e8bf50ed2 0x231c0c6879f08aa) (w 0xb9c78284e306a2 0x1c09d8003108e 0x1a00ac43910fe 0x2a0c4dd406b85f2)) (q (w 0x5ac03588c70586 0x230c0038003002a 0x2041f340159166 0x194116801d1b2e) (w 0x6343a3879f0b36 0xb9c271808d0106 0x4ec00a8095108e 0x15e444e83cf000e))))))))) (q (q (q (q (q (q (q (q (w 0x5631e88b31186 0x214405686d510fd 0x246445d80030872 0x247c3a589d90e92) (w 0x2d1200ec81d0ea2 0xb7c09581b7093a 0x263c478801d07b2 0x43440e88470e8e)) (q (w 0x15e409d80e1002a 0x227446188b3000e 0x22ec0e48d96802b 0x3f4058826a803b) (w 0x150c485885080d7 0x283c04d81a280db 0x176c022406f85ce 0x1adc48c806f108e))) (q (q (w 0x744267871d0e26 0x22ec001803308aa 0x1c21c887f1166 0x24b400e404581c2) (w 0x17c44dd806d0ed6 0xc02288c70586 0x10e443f88b3000e 0x160c48c801c808b)) (q (w 0xb9c4e080350d5e 0xc003819504b2 0xd0419d83b2803b 0x4dc6a789dd0e26) (w 0x211a036c05707a2 0x1e7c003801d01aa 0x7600188bb00da 0x7600e8647118d)))) (q (q (q (w 0xc21c887f008a 0x2f400340459166 0x1adc48c806e81ab 0x744267871d0e26) (w 0x3c14463803308aa 0x21fc09d8095108e 0x1c45d800301aa 0x35400e887e8067)) (q (w 0x22cc00180450066 0x365a00ac89d002a 0xb475584b319da 0x1e0038015087a) (w 0x1adc48c81931405 0x11e4267871d0e26 0x301c2404015879e 0x39b41f8831d12ae))) (q (q (w 0xa44204840f056e 0x7648c896b1c5a 0x1c5c25384a11501 0x25f41508321063a) (w 0x272016c3cf099e 0x14dc29e851f05ce 0x116415803a8067 0x23c40468b511752)) (q (w 0x31b43888235131e 0x1be2bc85b1099e 0xcdc06585091751 0x175c17383b5081a) (w 0x20fa04ac57907f2 0xd3c47b409d93fa 0x3562a48ab90af2 0x58c49286ab012d))))) (q (q (q (q (w 0x18244da87310ee2 0x27204bc5f10ca2 0x3f427b812105c2 0x1ee409a82c101c2) (w 0x27606d826b087e 0xcdc09789290351 0x13dc24e8c7f01fa 0x40e070843f0bae)) (q (w 0xc61708031067d 0x1efa081c3cf0205 0xc408188450486 0x9ac00180bd013a) (w 0x276003843f01b6 0xc84212813f0f71 0xf5421f88771142 0x8c404182688207))) (q (q (w 0x1e32041c57905ce 0x20f4037811181c2 0x105c08180330106 0x36c13583d5087e) (w 0x3bc450406f879e 0xc8448c898f11e2 0x133c4be87130e22 0x1bc0118e09025e)) (q (w 0x9ac1ea843f0bae 0x1c00183cf01b6 0x3f4097801280df 0x22c443e88a701c2) (w 0xc300809d00de 0x9ac1ea8335087e 0x175c612800701b6 0x20ea009c007087e)))) (q (q (q (w 0x9ac21f8031012a 0x224c44d889501b6 0xcec03e403187aa 0x28ec27285b50736) (w 0x1b44377819b0a96 0x234271816f02ca 0xc8427a825905ce 0xe94377840e80df)) (q (w 0xc84037883b01ce 0x226c449803110e6 0xc0098897112a 0x1c1ea8335087e) (w 0x152459189b28027 0xb0c43b88a10642 0x1d9407383a48063 0x35453889bb107a))) (q (q (w 0x2112018c2c30062 0x1dc435587c507ea 0xc42f882c30c12 0x20d406d826b07aa) (w 0x10fc2eb8c39097e 0x1c00180130152 0x4d439e8af28027 0x2f405387b9150a)) (q (w 0xc61fc843f0bae 0x22d410182c31c5d 0xc608682e70062 0x23c463f836f09ed) (w 0x20743a380e1131e 0x1be21f85d7107e 0x2b6c0d781770c75 0x1bc073807d9852)))))) (q (q (q (q (q (w 0xc621f85d70062 0xdd415b855b10f5 0x264c71889c7003a 0x2e402681170022) (w 0x14c3dc80150ad2 0x21dc09e82e71e0a 0xcd406d843f115a 0x299200ac23d079e)) (q (w 0x43400a401d826a 0xc043dc40158062 0x214436a406f907e 0x24644ec891f015a) (w 0x20743a4874b0ea2 0x2360a382fa8107 0xbd400e808300dd 0xf3c01880150a3e))) (q (q (w 0xb7c18b4015882e 0x1afc5c4888b025e 0x20ec16080e7074a 0x2254062810d0f6a) (w 0x5606d843f002a 0x183c5958afd16d9 0xb0c1c48d6a803b 0x1ec3dc403185ce)) (q (w 0x8f401888b50122 0x760a1801c80df 0x75203dcd47000d 0x38425a8143079a) (w 0x10fc037807b000a 0x1be00180070026 0x12d40a1829704a5 0x20e41f807b81ce)))) (q (q (q (w 0x154409c867b1549 0x1d345c48b591a4a 0x26ec3b8876d0d92 0x14161836712a6) (w 0x15e454382f51a8e 0x105c28f823d097e 0x4c00a806f0106 0x14200ac003000e)) (q (w 0x72402640518582 0x1efc05e887d0172 0x160c48c86bf00a2 0x270401a86af0d5a) (w 0x36c12c819505ce 0xbea01ac8b71162 0x14c03687bf1cee 0x1be45b88b1066a))) (q (q (w 0x39c037807d0045 0x175c44d8035108a 0xc40024035887e 0x1c00980031a8e) (w 0xc403d88448063 0x1c0018015006a 0x2343e140138026 0x224a00ac8490f42)) (q (w 0xd942f540319262 0x1f0a01ac43f0bae 0x1ee424806f8486 0x4541f180670e81) (w 0x2b843d5878b026a 0x2a54360866d0eb2 0x43c3af807b0ca2 0x127400880bd18b2))))) (q (q (q (q (w 0x13dc142804119aa 0xd421f85d707f2 0x21da008c56901c2 0x2782020c8a11326) (w 0xcdc033c2b90b66 0x964216842f093a 0x102443a407b832a 0x1a3c39a83ed1346)) (q (w 0x1abc359807b1232 0x10617380411bc6 0x10441b89930b1d 0x1634292843f0bae) (w 0x10600880e1006a 0x1ea03ec22f1169 0x220435789190baa 0xb9c03e8b431bc6))) (q (q (w 0x2124323883680f7 0x175c0208d8300f6 0x38401a843f0b1a 0x16f41c240418022) (w 0xb0c2f8816905e6 0x5203dc8b51142 0x147c19a805300da 0x9fc03d8647082e)) (q (w 0x1045da8c590046 0xd421f85d70022 0x5603e883e8023 0x26d45da81690061) (w 0x20d457085f11076 0x294424e8c59017a 0x38421f85d709ee 0xc60088a7d006a)))) (q (q (q (w 0x149441d83291125 0x10fc3178d8312ba 0x191c41a4041912a 0xd401888730082) (w 0x1c009801114fa 0x5c465a40038006 0x1e42b68394800f 0x4e178808a8023)) (q (w 0x210a018c1510315 0x10623789b911be 0x166c5b0857b0d9d 0xde408040538b3a) (w 0x1d9435087110c0e 0x131c32f8ab480db 0x6540334079879e 0x1892033c259067a))) (q (q (w 0x248c028407b93ae 0x2f45134051826a 0xc12187c1118e 0x1f449f8ac080fb) (w 0x331a03ec003111e 0xe8a041c4a51c4a 0x236040808b816a 0x50403280918142)) (q (w 0x1334116879f077a 0x1afc38883030e8a 0x22a04ac4a51c42 0x25416f8293034a) (w 0x26bc43f80df1166 0xc44781350582 0x86204ac07d108e 0x223c04ec33d0232))))))) (q (q (q (q (q (q (w 0x22cc04a87c10006 0x15c1e88c48812b 0x59c5f58862814f 0xfdc068893b0c96) (w 0x2324054c1970b7a 0x22ec46c8b0f0176 0xb8c09a807d094a 0x223c04a82c10106)) (q (w 0xd841af407d8006 0x1c441a58a451732 0x22ca056c1350d7e 0x22ec43480ad00fa) (w 0x1f604a8003111e 0x22ca030c0610401 0x1f04001888f013a 0x4dc053407d80fa))) (q (q (w 0x11bc4f5891c812b 0x3194045409d826a 0x2460a08090814f 0x358c3d18ec507d5) (w 0x231a05dc48b09e2 0x230c08d80bb0aae 0x227422182e70286 0xdfc6b940bb80fa)) (q (w 0x13a41de8df70b2a 0x12a425586d10e8e 0x9bc2bc8b4f093a 0x122c01084fb1166) (w 0x110c05d86370c02 0x22ec43481ad10fe 0xc44781431186 0x211c173807d113a)))) (q (q (q (w 0x1dc00880868177 0x1de112887e8023 0x93c032808d1a81 0x231c50581310f3e) (w 0x227405d88471442 0x21a403b8aa100fa 0x211c001888f1176 0x50c0af83da80ef)) (q (w 0x1dc43f80878886 0x41c046c07d113a 0x3132062c003111e 0x22cc3cf8579169e) (w 0x3560bd81c50492 0x7a406a8ef31151 0x365c0d2829305be 0xc447827b0586))) (q (q (w 0x1ac07d807701be 0x22740a4807701be 0x23406287c100fa 0x21c44e408d9186) (w 0x22a2062c07700fa 0x7140b0817b1922 0x69414981e90496 0x17c409287c11b2e)) (q (w 0x31443f827b07de 0x223c03b808d1166 0x1de03b80df0006 0x17c40928d970f81) (w 0x17c062887f04f6 0x1de001888f00ee 0xbf2046c9cb1c8d 0x50c44e40c5867a))))) (q (q (q (q (w 0x23ac71840d580fa 0xb0406a80fd0116 0x227422188470f82 0x2d1a077c0bd00fa) (w 0xdcc35788c712d6 0x22743e080d519fa 0x32c05e825900fa 0x2ee05d884701de)) (q (w 0x106420385451d1d 0x3be19e83ef05b6 0x211c45d88690449 0xc44780bb10fe) (w 0x13cc18d82048177 0x22a46308df70182 0x1d2c4ba898f13b2 0xef467187490e8e))) (q (q (w 0x9bc2bc849d09d2 0x1dc44788b304a2 0x35403e889d0886 0x230c43f80030582) (w 0xb7c364833881f7 0x18dc4dd83b10ee2 0x115c23f848b118e 0x227422180bb01f6)) (q (w 0x35403b823d00fa 0x37c461887f0582 0x3ee43f8aa10176 0x3f612b83af19b1) (w 0x3a6412a81f10d71 0x1b143b686f50ef6 0x15c78641018586 0x12746798ce28207)))) (q (q (q (w 0x1d34459826f0af2 0x18dc11e841d0202 0x52402c88bb10d2 0x230c13d81070f82) (w 0xc44780fb00ee 0x238a087c07d113a 0x1b243cf888b05be 0xb0c4dd87710206)) (q (w 0x1f0408784570906 0x1dc461827b020e 0xc447807d113a 0x3ee05d80fb01be) (w 0x223c221810710fd 0x40e03e889d0006 0x2654231847702f9 0x25d434681051376))) (q (q (w 0x1b0436188f111ba 0x4c45218b530d7e 0x231c16785f10476 0x21a4083887f06e6) (w 0x163403e889d1176 0x354001888f01f6 0x1dc02b87c11166 0x25d477b410f8f3e)) (q (w 0x168c0c385151152 0x82c03a838f031a 0x1843a08e430122 0xc44780b50116) (w 0x1c06081f300ee 0x1f444e80fb07ca 0x40c001811f0692 0xdcc46382cf021e)))))) (q (q (q (q (q (w 0x227445980d501f6 0x2de2003c7c100fa 0xb7c47883bb0aee 0x238c0428765069a) (w 0x11fc4dd82b3096e 0xb3c06f800708ae 0x41c43f8373118e 0x1f0406a8003111e)) (q (w 0x2ec07d810f07ca 0x2f4003c07d113a 0x2240d5829280eb 0x76c058836b025a) (w 0x37c00984b703f2 0x1f444e80070292 0x2a3a044c0770176 0x23740a28545062a))) (q (q (w 0xbfc35f86c111b2 0x7e40f5808905be 0x16341cb84b70026 0x21a4514823b0292) (w 0x223c13d82c30be2 0x227407d80070006 0x1d443f80df00fa 0x4e05d80771166)) (q (w 0xc6c1ac899b0da5 0x1da41ef855f0022 0xb0c19e81490156 0x3ec001888f04f6) (w 0x2ec06f807d113a 0x6f45474011800e 0x23740a28545020a 0x1b0446c88f11c42)))) (q (q (q (w 0x7a417f81eb0d7e 0x9ec16185f105be 0x7c40b186288113 0x1a4c46e877d15f2) (w 0xdd438286fd0e4a 0x21a424e81711192 0x9ec16185f107de 0x223c03b807510fe)) (q (w 0x24603e889d0006 0x22a402b80130021 0x163411d8a290112 0xc44780bb01f6) (w 0x21fc04888691176 0x46459807700ea 0x9ec00884570c8d 0xc447807510fe))) (q (q (w 0x1c412680988023 0x37c058820700c2 0x18941ce821c8027 0x1df418d840706aa) (w 0x1c941ca891914e6 0x1cc2af86fd0e02 0x4c24e81711192 0x21fc1f78a291152)) (q (w 0x163445d886900ea 0x5240a988c70be2 0x223c19e80bb000e 0xf9403b88b30006) (w 0x1f444e80110f3e 0x108c103401381f6 0x3aac06f8171010a 0x1e7c1f280130922))))) (q (q (q (q (w 0x3ec00381490022 0x1e05d807d113a 0x27ca008c1311415 0x1ee2009c2cf08de) (w 0x1e52030c7bf015e 0x1e4c3ce8799015e 0x223402087b280e3 0x1044f880608083)) (q (w 0xf3c00940418006 0x22442f8888d0f66 0x10434288c48027 0x4e0018013094a) (w 0x10622282dd1b25 0x12940a0834500e1 0x9c02e80610582 0x1b6438840738006))) (q (q (w 0x211403880df0e8a 0x1cc45882430282 0x9c02e8061094a 0x1a7c0e140718006) (w 0x20fc26c8c2901be 0x2bc1e789b100a2 0xc01384a5000e 0x35344ef40518582)) (q (w 0x211432083fb009e 0x22c45a0887d0486 0x1c252804100a2 0x184001802700b2) (w 0x18409a8003004e 0x4d40098003004e 0x1c4013805d00c2 0x2b6c01140138006)))) (q (q (q (w 0x166001802680a3 0x25da030c445014d 0xdec2f640718956 0x17145ca8021088e) (w 0x17144d840738c62 0x2e5203ac0070006 0x1cc03a85c5021a 0xc25f8007106a)) (q (w 0x184008879880e7 0x18641f810710ee 0x304049815f11fd 0x1d6220806114e2) (w 0x29c42f88125106d 0x186030807500ef 0x206a03aca49107d 0x153c4c788f11afe))) (q (q (w 0x2e2451286bf0aa2 0xba417185f1047a 0x29c3c5407d82f2 0xb04538807d0262) (w 0x1d419e8441066a 0x21da03ac23d0ee6 0x184083807500ee 0x9c009800700e6)) (q (w 0x25cc00340618006 0x8c59f870280e7 0x111c1ff88a1010e 0x25da03ac003000e) (w 0x14846338d29042e 0x17d44c7876f18c2 0x1bbc4c085b30be6 0x8c23a8adf024a)))))))) (q (q (q (q (q (w 0x1c03a833d010e 0x1d60018027066a 0x4c403bc2571435 0xfc3cc82df0532) (w 0x37c045805b007a 0x16e2ec82c107ea 0x118c23b8d7f01d5 0xb8c174809702ae)) (q (w 0x8f4160817901d2 0x41c011805b0ee6 0x1c0018027066a 0x1840398075047a) (w 0x171443e405b8026 0x1c25f883504f6 0x2864008853080c3 0x1804003844704b2))) (q (q (w 0xc013805b00c2 0x1dc14c40118026 0x4c401e803f05be 0x37c1fd879d0116) (w 0x176422382c107ea 0xfc4a9887c807f 0x16c0308011108a 0x4c0038003004e)) (q (w 0x12fc09188348023 0xfe0088013000e 0x1ee41ff85410f6d 0x29c43d5405b8882) (w 0xc3d9833d00b6 0x1efa02dc0070f72 0x1e02030c7b914e2 0xc840658901029a)))) (q (q (q (w 0x111c1ff87b71dbe 0x1843d587b10f72 0x1c00187b300b6 0x443df8013007e) (w 0x16c0c287b880b7 0xf404540618022 0x5e409782df07b6 0x1eec3d6833d00fa)) (q (w 0x11043dc87bf0586 0x4c00187b300c2 0x1c008805b007e 0x25dc3fa81008027) (w 0xba4171841d0952 0x8f4161881102f2 0x1eec3d687b900c3 0x16c00987b10f7e))) (q (q (w 0xc00887b3007e 0x33f43588db48023 0x4e2bc825905ce 0x4401fc10b03c5) (w 0x1924716838a80b7 0x3b414780550afa 0x65406780c5019a 0xf3c19e8335047a)) (q (w 0x9c057805a80e7 0x26c202dc00304e2 0x9ec17a88810026 0x4e0038003004e) (w 0x32c09d804100d5 0x9c13d80110026 0xbd408680070006 0x16c44089b110e6))))) (q (q (q (q (w 0xc003802704f6 0x4c05e887c8027 0xc013827b0022 0x17b41bd80208027) (w 0x10617a84470c62 0x2f443e82f5021a 0x4c25f8005011e 0x1c001802704f6)) (q (w 0x10c447440138022 0x25340ef405b9c0e 0x332c36d4075960a 0x1cc144407784b2) (w 0x44c34a407384b2 0x6c02986cd0e8e 0x42029c33d079e 0x82443b407d817a))) (q (q (w 0x18ec2684085912a 0x214450837b001e 0x1f4300800710ee 0xc01382710026) (w 0x44c35082bc810b 0x73c34a864302c2 0x8b411a82390d9a 0x11ac02780530036)) (q (w 0x1dc03c850106b6 0x8c1bd8837094a 0xcf419a82c310ea 0x15440f0401b879e) (w 0x9dc4c081730ede 0x19fc23382c313de 0x2ad418e83231b9a 0x6c1f784670936)))) (q (q (q (w 0x1c19a83cf00b6 0x9c138801300fa 0x29e200dc0850006 0x9644e585190c46) (w 0xc7c41b86e10d72 0x29b44708023064a 0xcf41e7806900ea 0x13d42a4807d000e)) (q (w 0x21400d801300b6 0xc0138271066a 0x27c32388768037 0x8e009807d0c02) (w 0x16c03e807305e9 0x9c0118013000e 0x6c0098f050006 0x46200dc00304e2))) (w 0x223443e88b11682 0x6c03e889b0006 0x1f40c880068037 0x238026))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1044931881714384936),(1,1761333),(2,138555177050236),(3,2031669),(4,70124560519167615516966952),(5,14631420108),(6,1121514516997365801),(7,53332153114679),(8,16107405365),(9,16107143221),(10,9297978729861292138537),(11,12281348129),(13,16107962421),(14,1153045214296473815),(16,1139536065151549495),(17,131948979322933),(19,1753174),(20,462833202598483576843790686165953319084050),(22,307043285955899017412364222496),(24,77380144830940264134639669),(25,508965588677869648),(26,136905372655656),(27,14130768967046565470295),(28,1612345298024325127),(29,262464748901864310168371920935),(30,104465886683271),(31,14295474278),(32,76473745582601580787171368),(34,7748152847442734786274139283193895),(36,8117387133884368863248),(37,8560185566593643773992),(38,9798992004),(40,140754199961684),(44,704565),(46,15033172055),(47,9195020328),(48,2535581006945671939862292165206057),(49,9195003944),(50,9731907624),(51,31133308234809814777503785),(53,972865490979569704),(54,4594123672353767642172445292335061995740315689),(55,9297861642867714744373),(56,2535581007852071170179983087190062),(61,4501501001627026997318),(62,16107872309),(63,4612194981816908103740),(65,3800466176180939620381),(68,260006136689892916067456058516089998843952),(70,20771337599840442171142082630437232644),(73,10134519862),(74,3800466180030907883537),(77,463924093235216416),(78,4612122919274128392221),(82,1270064574820999191),(83,14497259665),(84,1182079706314332495876739316379832845141803031),(86,1020094632484433333944683143197),(87,62129319977047),(89,1204276),(91,10537295924),(95,1089588),(97,1121500773102043188),(99,14295474228),(100,4612235513110284541984),(105,563012082607030357),(107,85771571437601),(108,8993669172),(109,16711868563),(110,9194340392),(113,12282159236),(119,144296839251120750095675443377735066599430),(121,968374534258720808),(122,1139547611433148456),(123,2515298598248603967193475201908780),(126,982978495124484669053679927349),(127,1139540462862303411),(128,1049810936415307019229506060341),(132,549711270762787296477539614862),(136,118761685319713),(141,9445746396066469290144),(142,53332153114656),(148,4612235513113841410093),(153,16912449588),(166,1013428673481678888),(167,18777495630926100830656551799692263456),(170,9445818456959444779153),(172,2535581008456939921866618655162412),(173,136904298946775),(178,279807093786799207034005241918),(186,563003285574418484),(188,4612194981814290841641),(191,125905154768936),(193,125905692565556),(196,1026915284114505769),(199,1860048775423705126),(206,136905372770529),(207,132503634845736),(210,100616522227752),(211,13578244852260778000429),(215,131957033566249),(216,4612194981816908365865),(217,60480052191270),(218,972865489570152580),(223,15201126002225622925408),(224,11363649245956354228265),(226,792724804889280552),(227,1044931881714614312),(229,1044926384022028328),(230,8892393618947298459688),(231,1044931881580167208),(233,63140865378312755687914631901024313397),(234,8191327264456804925590),(235,139100905914420),(236,113809252466820),(238,1031427681042202664),(241,14295023644),(242,4169459609947844509728),(243,4612194980714644955184),(247,186923151433805),(251,76473634920136141930938420),(253,53331951517729),(255,77379554494590914934702240),(263,12819341489),(264,9076694401208206639236),(265,135253286379572),(266,1135023664799686749),(269,186923151433733),(271,508963389520142377),(272,8560108995502494761000),(274,3911101603527679991861),(276,1139542110049198132),(287,508963389050380329),(289,53330005368861),(290,132503030849576),(295,132503030603816),(298,14021056788619625930829),(305,12282388532),(306,12550823988),(307,1107986125325435030),(310,7822239228153448603702),(311,136353804066910),(312,15034138720),(317,8322211925),(318,103366039732276),(320,423388948346871863),(323,1878069770600489020),(325,1139528367697166352),(326,972865490509774888),(330,8560320691076750147636),(333,1108003718585311284),(334,139104932995287),(337,9076770979992178516051),(339,32040039493021579400593414),(340,1878034033922203674),(341,563017030140936221),(344,549711270947254737214635131022),(354,1108003718115483700),(360,139100906020916),(361,3726679202636423757841),(362,1661890391819403302),(363,76473745600614877771989046),(365,12581143367518601535526),(366,954825249919787092),(373,14228578388),(374,549495786166476847),(377,37783433323425292444385340),(378,136903425425462),(388,9150440845103512715304),(390,17614360255194815450199064448174727207),(392,224307217989731),(393,12618536816799457394710),(394,277331515718263861816842534956),(395,7969849224387779281042),(396,47834460708919),(405,3800421130838347161622),(410,67),(431,15053020595190753755202),(434,136905372803112),(438,1630351),(440,4612235513112969232461),(443,262473513798528463865146286084),(444,114860939934234693262360653),(445,136904835899432),(449,132506789388328),(450,4612235508163019161636),(451,4612194981816908087344),(456,229254953082916),(457,136905372737576),(463,56631359103061),(470,4612122918174616641565),(473,15385061989617507090438),(476,4501501006573151379494),(490,136904567349288),(491,68726724976688),(492,124829560837006695655596094),(500,309518561313305554164122075180),(511,1121522215793647656),(520,31133049957874784706830358),(521,37783433323421443952181277),(524,12654930343813439741990),(526,62128246087728),(532,10537287814),(533,999917878962077846),(553,1491011),(606,14020966716627682312237),(618,9335178524913900683425),(620,136905774383158),(621,74357239909522245437104278),(622,16912449632),(638,1477234008655208465),(654,13208377720165357707305),(662,13208332683068834242601),(666,881501563282706316697627066372),(672,563012082741321798),(674,188023401308247),(685,37480722248663321169739820),(719,549499634591391785),(738,139104932864213),(739,1044961022799675556),(775,15101255878),(796,567611759503734255396903468784800263159852),(800,118759538032776),(803,68725651447861),(811,126035128835757662777286697),(817,136901949841555),(824,3350811),(827,100615448461398),(828,1860048775423770686),(839,3481897),(841,3547433),(843,973058653721318497156032217154),(846,1842030525603495980),(849,4611965271844411719712),(853,3547445),(854,3383607),(859,3547447),(860,14942340130748496445506),(868,3547457),(881,1896082519909613618),(882,9076798002144061079635),(884,103366375276596),(895,136905372737719),(914,3514711),(922,3481959),(930,193520556818449),(934,3481969),(953,62129588330544),(961,968374536339898420),(962,563012082606710825),(967,562996686356873245),(980,1711436586065436741),(990,1724939137335443543),(997,1286196),(998,563010433473847383),(1004,10920981455022487576612),(1005,124807187562548),(1011,563017030140674077),(1012,4169459609947844452384),(1015,1121500773101920308),(1016,563012082002665504),(1019,77380144799408472895103136),(1038,1657386792192319529),(1040,138552828133500),(1042,954848891298914397),(1044,1135044010865778812),(1045,25636487227),(1048,229254953140309),(1050,138555176222816),(1071,194070581051477),(1078,1139533865390080096),(1111,1720443784716410974),(1120,1441220607819104301),(1126,210015110283326),(1129,210013029818430),(1130,3416421),(1131,34156213174253781957345348),(1132,3383639),(1134,3416445),(1138,1720442135448969278),(1143,4169450606049742061616),(1144,3383679),(1145,3137917),(1149,9445854489605224169636),(1151,123709554868360),(1153,2695489),(1155,1121528813736173784),(1156,1112516666679001252),(1161,3800421137435886804999),(1164,3416405),(1167,3514721),(1180,4612194981816908087334),(1181,243207025469734916),(1192,16643686452),(1194,131948912214068),(1195,262470492037476332793191841836),(1196,140754200305879),(1202,1139528367697264668),(1204,122113314174696520581120029),(1220,495449840583925815),(1223,3383655),(1228,1945617168343810110),(1231,1139547611097506004),(1232,4612194985665198800944),(1237,609136927227217343842343977110),(1240,139102583947366),(1245,208915598639164),(1246,4612100382582146220070),(1247,1441205210763829265),(1248,170427993702438),(1257,3449175),(1258,1724930340168572998),(1272,4612122919271846379549),(1276,4612172462716038299684),(1277,1540284404713799750),(1282,100063142338614),(1283,4501442454832206561312),(1286,15101255886),(1295,37783433305411993916112928),(1299,139104865665236),(1300,454911396824916009),(1301,1711436586065731629),(1312,76473450434695294607851575),(1314,1585320400316006429),(1315,1744948),(1317,1022632168001088806074351689766),(1326,1616860993286889573),(1328,463924093772029993),(1329,34156139337732942207516704),(1336,563012082740944949),(1339,229254349103172),(1342,136905372737751),(1352,9076770979996205498463),(1358,819740898182479925),(1361,115154353777909426801123369),(1362,222108462866476),(1364,76473745654672370307825840),(1366,118757323317384),(1367,37783433377473435775156301),(1368,1135044011402985687),(1369,1139536064413335652),(1371,11806425148020893155345),(1372,1711436585461653596),(1375,210015110283319),(1376,1720443783642538039),(1378,136905708339425),(1380,1135044011402911841),(1386,1878069770600489028),(1389,140754200207543),(1394,140754200363221),(1397,9445746396616224137249),(1414,33551491928950896100589612),(1415,1860043277261791270),(1417,1130522268155822230),(1418,4612194981816907989030),(1421,1585320401457242144),(1422,118758464290951),(1428,77380144799411771631329440),(1433,68725986803741),(1434,1720437186975457367),(1435,118757994446981),(1439,117661972086867),(1444,1711436586065502237),(1447,1860048775423909950),(1452,1657386792527913008),(1454,131951059410985),(1466,9445872500154771898583),(1468,210015110414398),(1469,1135007172124975158),(1470,138548934918205),(1475,309517049860838085356178350126),(1476,1441214007192395808),(1480,4612122919274463871008),(1481,436899197338763296),(1482,1139528367697477686),(1484,1585320401255530525),(1486,3579091739247865479200),(1489,13208332681418425950249),(1498,1121528813736091831),(1502,208915598639163),(1503,136353871487108),(1510,25636462686),(1511,7748142940296344128765738736795692),(1520,972895730300797023),(1539,14942340134597927993410),(1555,1603350193599430733),(1556,136904768659639),(1561,17181909207),(1574,226506979524625),(1579,4612122919272450531357),(1586,14496702599),(1588,1720437186975481918),(1590,34156213124709237045723168),(1595,136901480038575),(1596,3800484194429753286741),(1616,169328817659957),(1627,1116978477884170325),(1628,562996686826504221),(1636,7711153400711058325512),(1649,1657386792661942313),(1656,16712007895),(1659,9335137996365948010660),(1662,170427993702422),(1682,202317723713553),(1685,1013431976379072695),(1687,4058720597062372016160),(1689,136904768684215),(1691,1603336999258464292),(1695,2150158270771006118239627001348102),(1699,139104932864215),(1703,193520556802065),(1713,9445746396616225054880),(1725,999917878961578119),(1727,262472003526792244406432153644),(1736,9482747966750479745108),(1746,563012082741321815),(1773,1657386791655301168),(1776,1711436586065633325),(1779,1720443784716410942),(1784,3800484193329906098217),(1801,208915598770235),(1808,1860043277261791294),(1814,169328347815977),(1827,119688268305299409180672066),(1850,10805313564),(1886,2150170652891482066175843270770732),(1888,9150287690828062826578),(1889,1116978477884153938),(1903,463926292795531286),(1922,68725986992181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695783 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xcd411280df107d 0x5240358053915a 0x2e4049405b888e 0x29c4223814900d6) (w 0x6c02c802300b6 0x8e00380110026 0x63472380fd0531 0x1a3c02781bb0c8e)) (q (w 0x20fc26c81010c82 0x5240298225083a 0x22b443b8b3f088e 0x6c161807d0022) (w 0x1c0118785047a 0x9c00985f1066a 0x1dcc030404f8006 0x13c53882f5047a))) (q (q (w 0x1c011801300fa 0x4e0018027066a 0x22bc59a807116b1 0x1d943b688f10e9a) (w 0x229c1ff88448047 0x22dc4328edf044a 0x111c03580cb1162 0x2d74044404f8292)) (q (w 0x2e4026831718ca 0x28a442280df0162 0x22c445b8865044a 0x21f40278149088e) (w 0x4c001888d00fa 0x4600d80070022 0x46c0ff8b290015 0x2f32009c4410fee)))) (q (q (q (w 0x6e29c853b0f7a 0x12ac2c1834300f5 0x20fc12187b8809f 0x21dc614803f807e) (w 0x14e003801106ca 0x1c008836515c9 0x212405e806e80b3 0x1c31783651052)) (q (w 0x1a84650405b8022 0x129416182e71c42 0x1eaa030c003004e 0x129404e8061017a) (w 0x16c0018027067a 0xd94614805300b2 0x73a02cc0070022 0x19405c824f0062))) (q (q (w 0x1c444cf87450f22 0x38843d88d911102 0x1294173824300c2 0x1634029805905ea) (w 0x441b28003004e 0x198c18b4031800e 0x315c4f882df025e 0x23c45e7405381be)) (q (w 0xe142a986a108b6 0x129419a89f90382 0x17c41618003004e 0x195c37e405982d2) (w 0x16f412d89fb07d2 0xcd427a812900b2 0x17c41618003004e 0xc5202cc5830b0a))))) (q (q (q (q (w 0x181c1bc845b1c5a 0x1aac46e87110c12 0x108438286fd11b2 0x129419a80110b1a) (w 0x1642c185f10586 0xc013833d0f9a 0x19ac34b838480b7 0xcd449d80d102ce)) (q (w 0x1b41bc81d280c3 0x65c58787650e22 0x15144fd83f700c2 0x129419a80110b1a) (w 0x16142f882c314c2 0xcf43e680590b06 0x16602d8003004e 0x1b43be82e31199))) (q (q (w 0x163402c88d90e4a 0x17c416184a50022 0xc01387cd0b0a 0x18bc028803e80b3) (w 0x78a01fc0070022 0xfc00a88b500a6 0x129401880110b1a 0x1c2228003004e)) (q (w 0x212424b8048802b 0xc4c05489fa807f 0x2b417188d9161e 0x1eac54e81350106) (w 0x298419e8335007e 0x9c252801b012a 0x29c3d0403f8006 0x4401f8adb0c5e)))) (q (q (q (w 0x129404a8007088a 0x34fa01fc003004e 0x26ec1bc803908b6 0x236446e87350e22) (w 0x160c4fd86fd0e02 0x1f342dd85bd04ba 0xb0c2f8805b00b2 0xcf4530801b007e)) (q (w 0x12940188335002a 0xbd200ac003004e 0x5400dc87714c2 0xc0138031000e) (w 0x115c57586a2802b 0x96417389bd00ce 0x4a018c1950586 0x44009c6350286))) (q (q (w 0xc00a8271000e 0xbd431a80308073 0x111c001802710ee 0x20d400880070726) (w 0xe443b82f51482 0x44003801504e2 0x3c01340158006 0x9c782827a8063)) (q (w 0x2a01cc0150006 0x13c46b183df0962 0x9ec23a8e7509d6 0x18d422b8027002a) (w 0x9c400384470022 0x9ea003c0030072 0xc01380150c8e 0x2c6c35c4003800e)))))) (q (q (q (q (q (w 0x4d45228b99180e 0x2e5ba801c800f 0x28346bd80b103b1 0x10f425a88ff166e) (w 0xc523401181c2 0xb9c0ca82d4802b 0x1efc3d587b9103a 0xb9c2bc87e8803b)) (q (w 0xfe2bc859e8073 0xf2024c6ad1495 0x6940e381cb041e 0x14619b8ba2807b) (w 0x31a029c52519e1 0xcf419540598006 0x6e400f835880b7 0x7e368868900aa))) (q (q (w 0xac122800901b1 0x7343ed81d705a2 0xe0c0bf855d19ee 0x127450f40098006) (w 0xad42e385cf0866 0x67c06b826504fa 0x3940e7804b049e 0x5fc484882500be)) (q (w 0x17c400a87cb0706 0x18c110402b8006 0x2cc0158055809a 0x4cc001838302fe) (w 0x2600180270012 0x1c440e2818d031d 0x4d463684cf045a 0x15e417383cf08d2)))) (q (q (q (w 0x21fc42388c30f82 0x543e580dd1166 0x26001800902fe 0xc23487cb0f71) (w 0x4d400389688057 0x18600187ca800f 0x1ae4389831d14ed 0x2e4c2348969000e)) (q (w 0x1b02031c2e7026a 0x13401780630766 0xc23480bf0166 0x1f04017c1350136) (w 0x21fc17388bb00c2 0x114c42388b3002a 0x3c42340098012 0x26004801510fe))) (q (q (w 0x33c4031c27b004d 0x541bd899f10fa 0x21f2033c0030266 0xc0998015133e) (w 0x184017801c80d3 0xa7445b88b105ce 0x9c033813308a6 0xc004806904f6)) (q (w 0x2400a813305ae 0x5d4013402f8006 0x19e001852519e2 0x33c4013802f001e) (w 0x20fa034c0090a4a 0x9c0338069073e 0x24292802f19e2 0x1a6558802680cf))))) (q (q (q (q (w 0x19c422887d001e 0x12fc00a802f0c02 0xe41ea402f8012 0x5443b80af10e2) (w 0xbc004800303f6 0xc00a82948073 0x9ec1ea802680cf 0xb9c0ca818e80d7)) (q (w 0xf3c01584ce80db 0x1afc363891f00da 0xb9c035823d060a 0xae0048039005e) (w 0xf3c26782870e25 0x5fc1bd8067056a 0xc233802f0012 0x1f6418886e280cf))) (q (q (w 0xddc34e826107e6 0x2ef430182e50052 0x23745c483050436 0x14dc36486931232) (w 0x298c38e87130e2a 0x1fc411e83cf099e 0xac033800308ce 0xa601c802f09f6)) (q (w 0x241ea80610039 0x7609a802f0b1a 0xa401c827b004e 0xc42c68ac88053) (w 0xa4300802f0012 0x18413640298072 0xf3c00a8a0518da 0xbc00483d5047a)))) (q (q (q (w 0x9a004c01d0052 0xa441f8009015e 0x67443f4009805e 0x2400a887d10e6) (w 0xa6001827c803b 0x2fa015c0030165 0xc131402f8006 0xe600181828063)) (q (w 0x2552033c00312a1 0xc374406b8006 0x1c600180c280df 0x2da039c00303ad) (w 0xc11440758006 0x1e600187ee80ef 0x1e0a03dc0030a69 0xc099407d8006))) (q (q (w 0x21600182128107 0x5fa043c00303ed 0xc00b40898006 0x22e00182c4802f) (w 0x772047c00301b9 0xc07940918006 0xe001829a8127 0x2e319843d0015)) (q (w 0x9ec013829d113a 0x2560418009003a 0x226c4468d471185 0x9ec0418009012a) (w 0xf5444e4095803a 0x136a04cc271012f 0x2c7448485c70b9e 0x11c0258015087a))))))) (q (q (q (q (q (q (w 0xac02a805f0396 0x32dc01340478112 0x18404c8393008e 0x25400e83830012) (w 0x9c4029889c808f 0x144307404b8012 0x26ec2dd8765131e 0x1f0423a82c9137a)) (q (w 0x14653e819500c2 0xb6c20d82a70815 0xcf406780cd0832 0x65422384111176) (w 0x334077405387de 0xc6423a805b1226 0x241c03088bb0f82 0xfbc0ca82e700a6))) (q (q (w 0x6540244053804e 0x12c02880528093 0x11e00e8095008e 0x124077801f0119) (w 0x6542f8804f05ce 0x334067833d07de 0x2424562401f80b6 0x22400a804b86f6)) (q (w 0x2444d88c3009f 0x5240084051808e 0xbc632804c8023 0x1efc3c78b5d00a7) (w 0x226c22380db0022 0x7c44640558012 0x22dc02888c300aa 0x742298095008e)))) (q (q (q (w 0x740048894803b 0x67400e88b2808f 0x7600e88b1008e 0x20ec422819d108d) (w 0x25a00ec009003a 0x376c07b40478012 0x338c2cb85f7034e 0x8fc01f86bf0e8e)) (q (w 0x8f4173806d0af2 0x13ec023889500a3 0x11e004801d08a6 0x180431d8c331139) (w 0x2400e858d008e 0xfb454888d2808f 0x16e01f889480ab 0x742c6863b11f5))) (q (q (w 0x22741bd8089002a 0x54023800910da 0x21b441085f100b6 0x740048015008e) (w 0x394017804c808f 0x16cc28d83370856 0x15e46348627093a 0x53202dc98f11e2)) (q (w 0x34943cf802f177e 0xf54015805b0e8e 0x22cc00e8579087a 0x11c04182e71a8e) (w 0x23603087c080db 0xb9c02d87651692 0xf54015887f1166 0x742f88015087a))))) (q (q (q (q (w 0x33f202dc06d008e 0xaec1548671014a 0x1b64ab835f04be 0x14204acd471165) (w 0x16c00e845309f6 0x2560238083012a 0x21dc3c780110f71 0x2542f8803f002a)) (q (w 0x11c02d801d047a 0x2d2412a806c80b7 0x1ddc0cc86b71182 0x266435f87650dde) (w 0x2d3c2548de70772 0xb9c18c8579067a 0x20842f888b304de 0x9c513887f1176))) (q (q (w 0x16c00e8453002a 0x11c00a80890096 0x208402889b0808f 0x16c023845309f6) (w 0x21da025c015003a 0x1843dc4051807e 0x8f401f878f00b7 0x7402385f100a2)) (q (w 0xac201fc04b002a 0x4c455b404786da 0x146015804c8097 0x752036c03f108d) (w 0x56c06d8011008e 0x183c070814300da 0x2441d843d096a 0x1140c74011807e)))) (q (q (q (w 0x11647885790cf2 0x24423804f1075 0xb8c0114009807e 0x2dec5a4817905d2) (w 0x8f42f880610f56 0x20e45ca801d08a6 0x4441f883700c6 0x2601f8009002a)) (q (w 0xf4008c02f00a1 0x83c0e2401d86f6 0x4402f81a50612 0x240488089005e) (w 0x244044801c8047 0x99a00ec0090046 0x22c039806f0072 0x176c20b802f0cee))) (q (q (w 0x5417540238012 0x8c04140398012 0xf616f80028047 0xc401782111a55) (w 0x1f0201fc0090bb6 0xb7c023c0611972 0xe42ed80170006 0x21a011c0090046)) (q (w 0x2403885db05de 0x13c5da8ab0809f 0x13e004802301e2 0x22c01f84df1355) (w 0x176c018802f01c6 0x10ec4ac8d330012 0x24011800d009e 0x76013800d803a)))))) (q (q (q (q (q (w 0x9ec011c0611d85 0xfe00e803907de 0x38c63b81431355 0x13e0178447158a) (w 0x9c400485d90062 0xe401f811d001a 0x260048017003a 0x28c040802500a1)) (q (w 0x93c0a080650142 0x133c6a783bd0f3e 0x1843e0846910be 0x232006c0091152) (w 0x13f2006c00d026a 0x20c200ec9bf1206 0x1c4c003402588d2 0x1843e080250d82))) (q (q (w 0x22a442388bb08a6 0x1e00488c3001a 0x11a409a885f099d 0x1c1e780610f82) (w 0x2444e88a900ce 0x4d423482d2800f 0x3e41fe8108801b 0x10ac219804303b6)) (q (w 0x214037804d0312 0x1f40158073005e 0x9600485db0116 0x2e72008c0930021) (w 0x39c0418025093a 0x2ccc2ed800305be 0x4403087c108d2 0x5c2ed800305be)))) (q (q (q (w 0xe62ed803c804b 0x19c00380251139 0x1d42144007911e 0xd601a8006804b) (w 0x281c16f80790049 0xd401340258be2 0x1c4c1908ad4806b 0xf615584c90f62)) (q (w 0xd6003803500d1 0x20ac2ca81ef0ab5 0x1c5c48c88f10e9a 0x8d411c87130e22) (w 0x4d42348c6d099e 0x15e41e780610f6e 0x180443a88a1114e 0xfe00485d701ea))) (q (q (w 0x23940b083910eed 0x187c07f85ef0052 0x10e0708aac8053 0x10fc006808f0f3a) (w 0x1e42028c87d0f7e 0x38402183d9189a 0x262202fc2e70af2 0x255c24e80e10dca)) (q (w 0x15e427a809b1a5e 0x10fc0884069879e 0x1a4106807280db 0x152c2a384570052) (w 0xb9c5c981650a9a 0xcd4300805f005a 0x6403d40298af2 0x1b44391835d1a6e))))) (q (q (q (q (w 0x2a940f28235008a 0x152c2a68c070d02 0xbd419088d7029e 0x10fc047806d0052) (w 0xf3c2bc84f5066a 0xcc2eb80f500a2 0x175c07a8051079e 0xd40138015007e)) (q (w 0x1e6200cc061000e 0x10fc006808f0086 0xfc00c87b910ee 0x1c01a8027002a) (w 0xf640df400d80c2 0xb9c2bc80e10086 0x64008883a8033 0x226c44a843f011e))) (q (q (w 0x9c00685d701ea 0x1e02006c007006a 0x1edc190801d00a6 0x17c417387e70f62) (w 0x38415140118012 0x1eac41e82f30556 0x66004808316f6 0xb7c0428be11721)) (q (w 0x6400b80e70006 0x15200cc0830be2 0x39c001877705be 0x4400c82f48007) (w 0x85406d843f0bae 0x6bc619862f0106 0x34030800919e2 0xbca008c015000e)))) (q (q (q (w 0x6542f889bd0b7a 0xbcc001883a8033 0x11d4190801914ee 0x17c4164801510e6) (w 0x175c21f829d0106 0x1c44a88931136 0x4403087b5001a 0x6540d940038012)) (q (w 0x33c200cc5790023 0xc2c6801d835e 0x9c0048007001a 0x1e00488a88007) (w 0xc006c27b00cd 0x1f0423783ac8053 0xc01b8ac0805b 0xb2019c0070052))) (q (q (w 0x21da016c00300b2 0xa4001802d001e 0x47443f402d8066 0xc4238017002a) (w 0x18bc572402d805a 0x18c041806b06ca 0xce0018417005a 0x2aa400080770c39)) (q (w 0x93c0328457077a 0x4d414584c9099a 0x18438889650e8a 0xb9c1b285c11c42) (w 0x21dc43e8d9101ea 0x18c25280331042 0x60018417005a 0x18c000801505e9)))))))) (q (q (q (q (q (q (w 0x6001802d082e 0xaec15486710149 0x160c586842106be 0x1f3419e85451bc2) (w 0x3c43b887510f2 0x23744e9891f06f2 0xaac3bb87790efa 0x114c2f884a5157e)) (q (w 0x54001800904fe 0xcf404e40338002 0xd600488a10f6e 0x2441e8c79107d) (w 0x9401e8034806f 0x17c42528037002e 0xc012c2f508ce 0xb40008033002a))) (q (q (w 0xce20180668003 0xc43f83ef0045 0x6a011c0290066 0x472014c41700c6) (w 0x119c0078037002e 0xc25280290036 0x600a80230002 0x105c000806305b9)) (q (w 0xb7200dc0150006 0x400a8003001e 0xb400a801b004a 0x17400140018006) (w 0x221400580018002 0x244558009114e 0x1c2e28ab28007 0x44558003082e)))) (q (q (q (w 0x29f445440038012 0x2444288a70002 0x5400f8874800f 0x215c37f8393107a) (w 0x2445080011146 0x229c00180071152 0xac14640038012 0x1e21e814301c2)) (q (w 0x2c461400f8002 0x2e00080831a8e 0x26ec3b280491165 0x1f04164806708ea) (w 0x29f4307833700c2 0xb9c007800b0002 0x6c00e88c28037 0x21fa00dc009001e))) (q (q (w 0x5c00a8039008e 0x72012c8470047 0x3c00d802514fa 0x9c00480010016) (w 0x9ec0308ec08017 0x2c00a887f07de 0x24010401b8006 0x9ec4ea88cc803b)) (q (w 0x6c1c98000804b 0x4009801a8053 0x240108b948027 0x309c75e8abe8043) (w 0x23743bd84bd1382 0x1cd436486b711aa 0x65417687390e62 0x21dc43c84f50a5a))))) (q (q (q (q (w 0xb9c00185f10016 0xcf423a805a805b 0x42012c0250502 0x3322008c01f0a72) (w 0x13ac277805708ae 0x111c0aa81430f32 0xc84012849d0022 0x2c173802d07de)) (q (w 0xa400d80010c6a 0x1843d540118006 0xbd441f8df108ea 0x4c01080050022) (w 0x2c20b80030002 0x1622980290036 0x1400d86ff0001 0x2e1c20987be800b))) (q (q (w 0x941b882ed00c2 0x22c445b88650006 0x21f413d85f107de 0xb9c0058005002a) (w 0xc402780008007 0xc422800b8bb2 0x64001c01b000a 0x7400388b3000b)) (q (w 0x4642380830002 0x8f40f382c90119 0x2400188a9001e 0x3e4238011004e) (w 0x34ac58984d51639 0x1cc0178085009a 0x39c045802b00fa 0x9c000843d0bb6)))) (q (q (q (w 0x8c0134011801e 0x3e00780110106 0x2441e80051141 0x33c40d780068023) (w 0x3c01380030b1a 0x2d22003c0090002 0x21d41738de711e6 0xc41e87b71142)) (q (w 0x562007c0090be2 0x2de45158ab91c26 0x1afc36088f111ba 0x4e00185490be2) (w 0x1641b800510ed 0x660038da50005 0x2a8c28e87a9170d 0x297447781b1070e))) (q (q (w 0x210441f857909ea 0x1374020887e8037 0x105c00084bf04f6 0x11d4069401d800e) (w 0x22a443f80610f82 0x2400a801d0006 0xbc63281b4803f 0x1e64223814300ca)) (q (w 0x1ee45be80130096 0xb9c00c88ad10ee 0x7430080030002 0xb8c11c803a8003) (w 0x1fc1c3893905d2 0x210441f8b7b0a82 0x7c030800f0002 0x114c001801d0c02)))))) (q (q (q (w 0x2abc6bf4001802a 0x15fc31c8777157e 0x6a007c2c70b02 0x15242f8823d08a6) (w 0x1c00a800504f6 0x4e00080110006 0x79c4d088ad001d 0xf5c00982e7043e)) (q (w 0x9ec1f785f10a92 0x411e8011000a 0x114c0038003002a 0x1600680068003) (w 0x23bc25483270619 0x1c0d88541162a 0x32400a887f1176 0xf5c2f88001002e))) (q (w 0xc2a4801f047a 0x22cc00488a9000a 0xc00580008007 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h76 h79 h92 h100 h115 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),Z2112,Z3158⟩,⟨⟨(R u79 Z331 79),Z4122,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1353,Z2358,Z3495⟩,⟨(R (R Z642 u5 5) u15 15),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R Z2562 u52 52) u58 58),Z3721⟩,⟨Z925,(R u37 Z1913 37),(R u63 Z2815 63),Z3896⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4040,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z404,(R Z4141 u115 115),Z404,Z404⟩,(R u21 Z1449 21),(R u63 Z2385 63),Z3563⟩,⟨(R u79 Z760 79),(R u36 Z1726 36),(R (R Z2618 u52 52) u59 59),Z3774⟩,⟨Z967,(R u37 Z1970 37),Z2900,Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4059,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1202 32),Z2261,Z3318⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4159,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,(R u32 Z1512 32),Z2437,Z3615⟩,⟨(R u79 (R u76 Z808 76) 79),(R u36 Z1775 36),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨Z1022,(R u36 Z2017 36),(R u121 Z2935 121),(R Z3958 u60 60)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4093,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1251 57),Z2336,Z3384⟩,⟨(R u79 (R u76 Z545 76) 79),(R u32 Z1554 32),Z2473,Z3665⟩,⟨Z883,(R u101 Z1889 101),Z2792,Z3866⟩,⟨(R u85 Z1066 85),Z2052,Z3086,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1111 85),(R (R (R Z2140 u10 10) u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z344 79),Z4127,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1365 u28 28) u59 59),Z2366,Z3508⟩,⟨(R Z669 u69 69),Z1659,Z2579,Z3746⟩,⟨Z932,(R u101 Z1934 101),Z2842,Z3901⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4044,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u85 Z1168 85),Z2217,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4145 u60 60),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1470,(R u63 Z2394 63),Z3569⟩,⟨(R u79 Z773 79),Z1732,Z2688,Z3780⟩,⟨(R Z984 u115 115),Z1983,Z2907,Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4063,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R Z2270 u100 100),Z3325⟩,⟨(R u74 Z510 74),(R u32 Z1516 32),(R (R Z2458 u44 44) u64 64),Z3619⟩,⟨(R u76 Z816 76),(R (R Z1812 u100 100) u115 115),Z2764,Z3827⟩,⟨Z1038,(R u36 Z2024 36),(R u121 Z2939 121),Z3983⟩⟩,⟨⟨⟨Z258,(R Z4097 u60 60),Z258,Z258⟩,(R u121 Z1277 121),Z2342,Z3401⟩,⟨(R u79 Z551 79),(R u63 (R u32 Z1562 32) 63),Z2483,Z3680⟩,⟨Z898,(R u101 Z1894 101),Z2796,Z3875⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2059 u100 100),(R (R Z3101 u92 92) u122 122),(R Z4004 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u74 Z2147 74),Z3194⟩,⟨⟨Z376,Z4131,Z376,Z376⟩,Z1381,Z2370,Z3514⟩,⟨Z691,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3758⟩,⟨Z943,(R u101 Z1939 101),Z2863,Z3907⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,Z2221,Z3302⟩,⟨⟨(R u76 (R u74 Z486 74) 76),(R Z4150 u115 115),(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,(R u85 Z1487 85),(R u79 Z2412 79),Z3575⟩,⟨(R u32 Z791 32),(R Z1760 u100 100),(R (R Z2697 u100 100) u115 115),Z3786⟩,⟨Z990,(R u101 Z1988 101),Z2911,Z3950⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4084,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1229 u96 96),(R u37 Z2294 37),Z3331⟩,⟨(R (R Z533 u12 12) u15 15),Z1533,Z2462,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1822 36),Z2768,Z3831⟩,⟨(R u21 Z1044 21),(R u36 Z2029 36),(R u121 Z2943 121),Z3990⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,(R (R Z1310 u28 28) u58 58),Z2346,Z3449⟩,⟨(R u79 Z557 79),(R u79 Z1596 79),Z2487,Z3708⟩,⟨Z904,(R u101 Z1901 101),Z2802,Z3879⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),(R u63 (R u57 Z3106 57) 63),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1143 21),Z2188,(R Z3205 u122 122)⟩,⟨⟨Z400,Z4136,Z400,Z400⟩,(R Z1391 u92 92),Z2375,Z3521⟩,⟨(R u74 Z703 74),(R u101 (R u65 Z1704 65) 101),Z2613,Z3762⟩,⟨Z954,(R u37 Z1959 37),(R Z2883 u64 64),(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4055,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1197 32),(R u76 Z2253 76),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z4155,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,(R u32 Z1503 32),(R u79 Z2421 79),Z3589⟩,⟨(R (R Z799 u12 12) u15 15),(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3792⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z2000 101),(R u57 Z2926 57),(R Z3954 u115 115)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4088,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1239 57),Z2330,Z3339⟩,⟨(R u76 Z541 76),Z1546,Z2467,Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2777,Z3837⟩,⟨(R u85 Z1061 85),Z2045,(R u121 Z3029 121),Z3996⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2351,Z3470⟩,⟨(R u76 (R u74 Z604 74) 76),(R u32 Z1614 32),(R Z2537 u115 115),Z3715⟩,⟨Z921,(R u37 Z1908 37),(R u63 Z2811 63),Z3883⟩,⟨(R u21 Z1085 21),(R u121 Z2093 121),(R u63 (R u57 Z3118 57) 63),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4021,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),Z2117,Z3167⟩,⟨⟨(R u79 Z334 79),Z4124,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1355,Z2359,Z3500⟩,⟨(R u79 Z645 79),(R (R u32 Z1630 32) u64 64),(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨Z927,(R u37 Z1915 37),(R u63 Z2823 63),Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4041,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R Z2196 u59 59),(R u63 Z3231 63)⟩,⟨⟨Z405,Z4142,Z405,Z405⟩,(R u21 Z1456 21),Z2387,Z3564⟩,⟨(R u79 Z766 79),(R u36 Z1727 36),(R (R Z2619 u52 52) u59 59),Z3775⟩,⟨Z968,(R u37 Z1971 37),Z2903,Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u76 Z2262 76),Z3319⟩,⟨⟨(R u76 (R u74 Z501 74) 76),(R Z4162 u60 60),(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,(R u32 Z1513 32),Z2439,Z3616⟩,⟨(R u79 (R u76 Z810 76) 79),Z1782,(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨Z1025,Z2019,(R u121 Z2936 121),Z3959⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4094,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1265 121),Z2339,Z3385⟩,⟨(R u76 Z546 76),(R u63 (R u32 Z1557 32) 63),Z2477,Z3666⟩,⟨Z894,(R u101 Z1890 101),Z2793,Z3868⟩,⟨(R u85 Z1068 85),Z2053,Z3095,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R (R (R Z2141 u10 10) u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1366 u28 28) u59 59),Z2367,Z3509⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),Z2580,Z3747⟩,⟨Z934,(R u101 Z1936 101),(R (R Z2858 u115 115) u127 127),Z3902⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4045,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u85 Z1169 85),Z2218,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4146,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u85 Z1475 85),(R u63 Z2399 63),Z3570⟩,⟨(R u79 Z775 79),Z1737,Z2691,Z3782⟩,⟨(R Z985 u115 115),(R u101 Z1985 101),Z2908,Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,Z2276,Z3326⟩,⟨Z512,Z1517,(R Z2459 u64 64),Z3620⟩,⟨Z818,(R (R Z1814 u100 100) u115 115),Z2765,Z3828⟩,⟨(R Z1039 u92 92),Z2025,(R u121 Z2940 121),Z3984⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4098 u60 60),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1282,Z2343,Z3424⟩,⟨Z554,(R u63 Z1566 63),Z2484,Z3686⟩,⟨Z899,(R u101 Z1895 101),Z2797,Z3876⟩,⟨Z1076,(R Z2060 u100 100),(R (R Z3102 u92 92) u122 122),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),(R u74 Z2152 74),Z3199⟩,⟨⟨Z377,Z4133,Z377,Z377⟩,(R Z1388 u92 92),Z2371,Z3515⟩,⟨(R Z694 u10 10),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3759⟩,⟨Z944,(R u101 Z1941 101),Z2875,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4051,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1190 32),Z2222,Z3304⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R (R Z4151 u60 60) u115 115),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,(R u85 Z1488 85),Z2413,Z3577⟩,⟨Z792,(R Z1761 u100 100),(R (R Z2698 u100 100) u115 115),Z3787⟩,⟨Z992,(R u101 Z1995 101),(R u57 Z2923 57),Z3951⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4085,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z1230 u96 96),(R u101 Z2304 101),Z3333⟩,⟨(R (R Z534 u12 12) u15 15),Z1536,Z2464,Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1831 36),Z2770,Z3832⟩,⟨(R u21 Z1046 21),(R u36 Z2030 36),(R u121 Z2944 121),Z3991⟩⟩,⟨⟨⟨Z288,Z4115,Z288,Z288⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2347,Z3456⟩,⟨Z558,(R (R Z1601 u96 96) u127 127),Z2488,Z3710⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z2803,Z3880⟩,⟨(R u21 Z1081 21),(R u57 Z2074 57),(R u57 Z3111 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4036,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R (R Z2191 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨⟨Z401,Z4137,Z401,Z401⟩,(R Z1392 u92 92),Z2379,Z3524⟩,⟨(R u74 Z709 74),Z1712,(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨Z956,(R u37 Z1960 37),(R (R Z2884 u52 52) u64 64),Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4056,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1199 32),Z2255,(R (R Z3314 u96 96) u127 127)⟩,⟨⟨(R u76 (R u74 Z497 74) 76),(R Z4156 u60 60),(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,(R u32 Z1504 32),(R u79 Z2426 79),Z3591⟩,⟨(R u79 (R u76 Z804 76) 79),(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨(R (R Z1014 u28 28) u52 52),Z2009,(R u57 Z2927 57),Z3955⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4089 u115 115),(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1242 57),Z2332,Z3341⟩,⟨(R u76 Z542 76),(R Z1547 u96 96),Z2468,Z3660⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1843 36) u44 44) u52 52),Z2778,Z3840⟩,⟨(R u85 Z1062 85),Z2046,(R u121 Z3041 121),Z3997⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4119,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u74 Z1331 74),Z2353,Z3473⟩,⟨(R u76 (R u74 Z606 74) 76),(R u32 Z1620 32),Z2541,Z3716⟩,⟨Z922,(R u37 Z1909 37),Z2812,Z3884⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z3137 121),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1109 85),Z2122,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z335 79),Z4125,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1363 u28 28) u59 59),Z2361,Z3501⟩,⟨(R u79 Z647 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨Z928,(R u101 Z1932 101),(R u63 Z2824 63),Z3899⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4042,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u85 Z1166 85),Z2200,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4143,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1461 21),(R u63 Z2388 63),Z3566⟩,⟨(R u79 Z771 79),(R u36 Z1728 36),Z2684,Z3776⟩,⟨Z970,(R u37 Z1972 37),Z2904,Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4061,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u76 Z2265 76),Z3321⟩,⟨⟨(R u74 Z502 74),Z4163,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u32 Z1514 32),Z2444,Z3617⟩,⟨(R u79 Z812 79),Z1785,(R u101 (R u85 Z2746 85) 101),Z3825⟩,⟨(R Z1036 u92 92),(R u36 Z2022 36),(R u121 Z2937 121),Z3981⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4095,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1268 121),Z2340,Z3397⟩,⟨(R u76 Z547 76),(R u32 Z1558 32),Z2478,Z3668⟩,⟨Z896,(R u101 Z1891 101),Z2794,Z3873⟩,⟨(R u85 Z1069 85),Z2057,(R Z3099 u122 122),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4027 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1129,(R (R Z2142 u10 10) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z358,Z4129,Z358,Z358⟩,(R Z1367 u59 59),Z2368,Z3510⟩,⟨Z675,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3752⟩,⟨Z936,(R u101 Z1937 101),Z2859,Z3904⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,Z2219,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4148 u115 115),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u85 Z1478 85),(R Z2404 u15 15),Z3572⟩,⟨(R u79 Z776 79),Z1755,(R (R Z2694 u100 100) u115 115),Z3783⟩,⟨(R Z988 u115 115),(R u101 Z1986 101),Z2909,Z3947⟩⟩,⟨⟨⟨Z139,Z4082,Z139,Z139⟩,Z1224,(R u37 Z2278 37),Z3327⟩,⟨Z528,Z1518,(R (R Z2460 u44 44) u64 64),Z3632⟩,⟨(R u76 Z821 76),(R (R Z1815 u100 100) u115 115),Z2766,Z3829⟩,⟨(R Z1040 u92 92),Z2026,(R u121 Z2941 121),Z3985⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4099,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,Z2344,Z3428⟩,⟨(R u79 Z555 79),(R u63 Z1571 63),Z2485,Z3689⟩,⟨Z901,(R u101 Z1896 101),Z2798,Z3877⟩,⟨(R u21 Z1078 21),Z2064,(R (R Z3104 u92 92) u122 122),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4031 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),(R Z2164 u122 122),Z3200⟩,⟨⟨Z378,(R Z4134 u115 115),Z378,Z378⟩,(R Z1389 u92 92),Z2372,Z3517⟩,⟨(R Z697 u10 10),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3760⟩,⟨Z945,Z1957,(R (R Z2880 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4052,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1191 32),Z2250,Z3307⟩,⟨⟨(R u76 (R u74 Z489 74) 76),(R Z4152 u115 115),(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,Z1500,(R u79 Z2415 79),Z3578⟩,⟨(R u32 Z793 32),(R Z1762 u100 100),Z2700,Z3789⟩,⟨(R Z1010 u28 28),(R u101 Z1997 101),(R u57 Z2924 57),Z3952⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4086,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1232 u96 96),Z2325,Z3335⟩,⟨(R (R Z537 u12 12) u15 15),Z1544,Z2465,Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2771,Z3833⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,(R (R u121 Z2945 121) u122 122),Z3992⟩⟩,⟨⟨⟨Z289,Z4116,Z289,Z289⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2348,Z3458⟩,⟨(R u76 (R u74 Z595 74) 76),(R u32 Z1608 32),(R u57 Z2490 57),Z3712⟩,⟨Z908,Z1905,Z2804,Z3881⟩,⟨(R u21 Z1082 21),(R u57 Z2076 57),(R u57 Z3112 57),(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4037,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1145 21),(R (R Z2193 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨Z402,(R Z4138 u60 60),Z402,Z402⟩,Z1393,Z2382,Z3525⟩,⟨Z717,(R u36 Z1723 36),(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨Z957,(R u37 Z1961 37),(R (R Z2885 u52 52) u64 64),Z3914⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4057,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1200 32),(R u76 Z2256 76),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u76 (R u74 Z498 74) 76),(R Z4157 u60 60),(R u76 (R u74 Z498 74) 76),(R u76 (R u74 Z498 74) 76)⟩,Z1507,(R Z2429 u127 127),Z3613⟩,⟨(R u79 Z805 79),(R u36 Z1773 36),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R (R Z1015 u28 28) u52 52),Z2011,(R u57 Z2928 57),Z3956⟩⟩,⟨⟨⟨Z173,(R Z4090 u115 115),Z173,Z173⟩,(R u57 Z1245 57),Z2333,Z3351⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1550 u96 96),Z2470,Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2790,Z3854⟩,⟨(R u85 Z1064 85),Z2047,Z3083,Z3998⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u15 15),Z4120,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R Z1336 u92 92) u122 122),Z2354,Z3488⟩,⟨(R (R u76 Z616 76) u92 92),(R u32 (R Z1627 u28 28) 32),Z2548,Z3718⟩,⟨Z923,(R u37 Z1910 37),Z2813,Z3885⟩,⟨(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z3138 121),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1110 85),(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z343 79),(R Z4126 u115 115),(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1364 u28 28) u59 59),Z2365,Z3505⟩,⟨(R u79 Z648 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3742⟩,⟨Z930,(R u101 Z1933 101),Z2829,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4043 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),Z2211,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z429 u10 10),Z4144,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u21 Z1462 21),(R u63 Z2390 63),Z3568⟩,⟨(R u79 Z772 79),Z1729,Z2686,Z3778⟩,⟨Z979,(R u37 Z1974 37),Z2906,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u76 Z2268 76),Z3322⟩,⟨⟨(R u74 Z504 74),(R Z4165 u60 60),(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1515 32),(R (R Z2456 u44 44) u64 64),Z3618⟩,⟨(R u76 Z814 76),Z1809,Z2753,Z3826⟩,⟨(R Z1037 u92 92),(R u36 Z2023 36),(R u121 Z2938 121),Z3982⟩⟩,⟨⟨⟨Z247,Z4096,Z247,Z247⟩,(R u121 Z1274 121),Z2341,Z3399⟩,⟨(R u76 Z548 76),(R u63 (R u32 Z1560 32) 63),Z2482,Z3670⟩,⟨Z897,(R u101 Z1892 101),Z2795,Z3874⟩,⟨(R u85 Z1073 85),(R Z2058 u100 100),(R (R Z3100 u92 92) u122 122),(R Z4003 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3188⟩,⟨⟨Z359,(R Z4130 u60 60),Z359,Z359⟩,Z1378,Z2369,Z3512⟩,⟨Z687,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3756⟩,⟨Z941,(R u101 Z1938 101),Z2862,Z3905⟩⟩,⟨⟨⟨Z88,(R Z4047 u60 60),Z88,Z88⟩,(R u32 Z1187 32),Z2220,Z3301⟩,⟨⟨(R u65 Z447 65),(R Z4149 u115 115),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1481 85),Z2409,Z3574⟩,⟨Z777,Z1758,(R (R Z2696 u100 100) u115 115),Z3784⟩,⟨Z989,(R u101 Z1987 101),Z2910,Z3948⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1227,(R u37 Z2287 37),Z3328⟩,⟨Z532,Z1519,(R (R Z2461 u44 44) u64 64),Z3635⟩,⟨Z830,(R u36 Z1819 36),Z2767,Z3830⟩,⟨(R Z1041 u92 92),(R u36 Z2028 36),(R u121 Z2942 121),Z3986⟩⟩,⟨⟨⟨Z284,Z4100,Z284,Z284⟩,Z1293,Z2345,Z3430⟩,⟨(R u79 Z556 79),(R u79 Z1591 79),Z2486,Z3707⟩,⟨Z903,(R u101 Z1898 101),Z2799,Z3878⟩,⟨(R u21 Z1079 21),(R u57 Z2067 57),Z3105,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),Z2170,Z3204⟩,⟨⟨Z379,Z4135,Z379,Z379⟩,(R Z1390 u92 92),Z2374,Z3519⟩,⟨(R u74 Z702 74),(R u101 (R u65 Z1703 65) 101),Z2607,Z3761⟩,⟨Z946,Z1958,(R (R Z2881 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4054,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1193 32),Z2252,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R u74 Z491 74),Z4154,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u32 Z1501 32),(R u79 Z2417 79),Z3579⟩,⟨(R u32 Z797 32),Z1765,(R u37 (R u21 Z2710 21) 37),Z3791⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1998 101),(R u57 Z2925 57),Z3953⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4087,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1235,Z2329,Z3337⟩,⟨(R u79 (R u76 Z539 76) 79),Z1545,Z2466,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1841 36) u52 52),Z2776,Z3835⟩,⟨(R u85 Z1060 85),Z2035,(R u121 Z3028 121),Z3995⟩⟩,⟨⟨⟨Z291,(R Z4117 u115 115),Z291,Z291⟩,(R (R Z1313 u10 10) u58 58),Z2349,Z3469⟩,⟨(R u76 Z600 76),(R u32 Z1609 32),Z2511,Z3713⟩,⟨Z920,(R u37 Z1907 37),Z2806,Z3882⟩,⟨(R u21 Z1083 21),(R u57 Z2080 57),(R u63 (R u57 Z3117 57) 63),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4039,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1154,(R (R Z2194 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1447,Z2383,Z3540⟩,⟨Z721,(R u36 Z1724 36),(R Z2617 u52 52),Z3769⟩,⟨Z959,(R u37 Z1969 37),Z2897,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4058 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1201,(R u76 Z2259 76),Z3317⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4158,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,(R u32 Z1511 32),Z2435,Z3614⟩,⟨(R u79 Z807 79),(R u36 Z1774 36),(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨Z1016,(R u36 Z2016 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3957⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4092,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1248 57),Z2335,Z3372⟩,⟨(R u79 (R u76 Z544 76) 79),Z1553,Z2471,Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),Z2791,Z3861⟩,⟨(R u85 Z1065 85),Z2051,Z3084,Z3999⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),(R Z4121 u60 60),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1341,Z2356,Z3491⟩,⟨(R (R Z640 u5 5) u15 15),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2560,Z3719⟩,⟨Z924,(R u37 Z1911 37),(R u63 Z2814 63),Z3886⟩,⟨(R u85 Z1106 85),(R u121 Z2106 121),(R Z3155 u127 127),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
