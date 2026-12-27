import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2692545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 6107619411) (lf 3162371)) (node (lf 684626317392527492) (lf 3288719377) (lf 16980353243) (lf 3424567)) (node (lf 1220741) (lf 1564735) (lf 1612345298024710182) (lf 3539303)) (node (lf 122608365592731) (lf 1695949) (lf 1007699) (lf 138548666662936))) (node (node (node (lf 2483101701) (lf 15302418532) (lf 2483101701) (lf 2483101701)) (lf 385059) (lf 120960373522580) (lf 3490065)) (node (lf 87420906365063) (lf 3959873587) (lf 6510338127) (lf 3408201)) (node (lf 100615985504407) (lf 17181425840) (lf 136355080077480) (lf 3449251)) (node (lf 1859747) (lf 7315628109) (lf 1126035161941164210) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 3288702989) (lf 9076770979996205891734) (lf 3293473)) (node (lf 7674638247921714299016) (lf 12148162708) (lf 1585320401457348640) (lf 3424599)) (node (lf 18143619768341) (lf 11953940561512599404548) (lf 7315497005) (lf 3539327)) (node (lf 125906229469349) (lf 7449731143) (lf 1024123) (lf 15435874339))) (node (node (node (lf 22541666164743) (lf 2031723) (lf 22541666164743) (lf 22541666164743)) (lf 7449485359) (lf 6241869907) (lf 3195179)) (node (lf 29138736029715) (lf 1107986125593821334) (lf 1603340847750594596) (lf 3539297)) (node (lf 155035032051730) (lf 127007486173319) (lf 7449927759) (lf 138548129792016)) (node (lf 56628540137479) (lf 663631) (lf 1711436585126035516) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 123157516910646) (lf 1106053) (lf 1106053)) (lf 1333091880732508196) (lf 1728659) (lf 3252619)) (node (lf 756688309946753156) (lf 11215841098488869093392) (lf 16980386013) (lf 3391803)) (node (lf 30238247673875) (lf 12819325111) (lf 9076870068535266394310) (lf 3375473)) (node (lf 999903581552427150) (lf 1695939) (lf 679987) (lf 12080889908))) (node (node (node (lf 4630814725) (lf 1597547) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 47834326425623) (lf 3277079)) (node (lf 96217938911367) (lf 12148170899) (lf 123710025195679) (lf 3539273)) (node (lf 118209782161559) (lf 565315) (lf 876643) (lf 3391869)) (node (lf 29139809902597) (lf 15906513101) (lf 16577781975) (lf 12214255651))) (node (node (node (lf 9597689991) (lf 15772418144) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 16711885015) (lf 3309861)) (node (lf 1204243) (lf 1499191) (lf 141302345441489) (lf 3359067)) (node (lf 1261025489527685140) (lf 1026932878448541828) (lf 139104127590605) (lf 10939924496)) (node (lf 125905692565637) (lf 14027448519) (lf 1007675) (lf 1335403))) (node (node (node (lf 2751537157) (lf 16913465468) (lf 2751537157) (lf 2751537157)) (lf 11879702695) (lf 16846135515) (lf 3326251)) (node (lf 10268876947) (lf 4228358203) (lf 130307766132901) (lf 3342691)) (node (lf 12550660251) (lf 5436399685) (lf 131407344877742) (lf 92369177608216)) (node (lf 100616656707719) (lf 6510223437) (lf 139105000063196) (lf 16644374568)))) (node (node (node (node (lf 1204359) (lf 15772074038) (lf 1204359) (lf 1204359)) (lf 1333091880732491784) (lf 14564352149) (lf 3350935)) (node (lf 11611021453) (lf 97318390276241) (lf 1810637) (lf 3309887)) (node (lf 47832447000599) (lf 12819226783) (lf 9076870068535266164902) (lf 3482023)) (node (lf 1335331) (lf 1925339) (lf 2023635) (lf 14362591318))) (node (node (node (lf 10000375941) (lf 16912449603) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 1540278906820018198) (lf 3473689)) (node (lf 927837191354310790) (lf 6863008549520194945170) (lf 122610245099679) (lf 3260747)) (node (lf 100615985488007) (lf 1614019) (lf 1925347) (lf 3506557)) (node (lf 55528894341157) (lf 13758931085) (lf 141303956299993) (lf 1335363))) (node (node (node (lf 11208351879) (lf 15301697636) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 136903762043033) (lf 3326247)) (node (lf 10134659219) (lf 1396149973036711958) (lf 1153045214564909264) (lf 3293533)) (node (lf 119307280507017) (lf 6912925767) (lf 1067481769849749676) (lf 13087408144)) (node (lf 8412526040113556504708) (lf 14966972615) (lf 1135045110511911098) (lf 16912449571))) (node (node (lf 2751668233) (lf 12819226791) (lf 1810525) (lf 3375413)) (node (lf 12147925139) (lf 16845889723) (lf 1062977070778040484) (lf 3457381)) (node (lf 14832328845) (lf 1477224662940811272) (lf 7315529777) (lf 13087473688)) (node (lf 127005875364007) (lf 6510223377) (lf 210014909087806) (lf 13087703092)))) (node (node (node (node (lf 1597587) (lf 14362894422) (lf 1597587) (lf 1597587)) (lf 1044931881915957412) (lf 14564237461) (lf 3514795)) (node (lf 13758472325) (lf 1466419) (lf 53332690034775) (lf 3227973)) (node (lf 87421443301523) (lf 17248542897) (lf 136904835915945) (lf 3473779)) (node (lf 811043) (lf 6241787981) (lf 2056371) (lf 1294443))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 118211661586583) (lf 3293467)) (node (lf 82209907429028706310520840) (lf 1387141674136125460) (lf 1843297) (lf 3359055)) (node (lf 6715326495144419672198) (lf 1613893) (lf 7315693645) (lf 3408255)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 140754200477912) (lf 15033172003))) (node (node (node (lf 13356032135) (lf 15435915366) (lf 13356032135) (lf 13356032135)) (lf 1062946280693858444) (lf 136904298930329) (lf 3457321)) (node (lf 12013723795) (lf 105015642742935) (lf 106993846205060452603936802) (lf 3440993)) (node (lf 972861642219094152) (lf 56630687883271) (lf 7449927759) (lf 126453501706256)) (node (lf 30239321546759) (lf 16040714383) (lf 1711436586065690684) (lf 11274838056))) (node (node (lf 84122371432581) (lf 16040452239) (lf 1567320846287716428) (lf 3506485)) (node (lf 99516071190661) (lf 68723570860085) (lf 1892455) (lf 3408231)) (node (lf 14765211788) (lf 647245) (lf 1657385143260282928) (lf 126454038577176)) (node (lf 8486322024707362447522) (lf 114912791199888) (lf 17249050873) (lf 126455917625396))))) (node (node (node (node (node (lf 548869) (lf 12214362166) (lf 548869) (lf 548869)) (lf 26940786663433) (lf 5839151123) (lf 3187075)) (node (lf 756683911430455428) (lf 3288703017) (lf 1810651) (lf 3473719)) (node (lf 1482901) (lf 4228341815) (lf 1612349146650951718) (lf 3309933)) (node (lf 855771350710796430) (lf 1679555) (lf 1007667) (lf 1294371))) (node (node (node (lf 4630585349) (lf 15435874371) (lf 4630585349) (lf 4630585349)) (lf 483363) (lf 120960776175764) (lf 3358995)) (node (lf 113809185431687) (lf 3691405331) (lf 6376087639) (lf 3424585)) (node (lf 118208171548823) (lf 17181425840) (lf 1925227) (lf 3187075)) (node (lf 1351717) (lf 100344827939109294114897932) (lf 16712130791) (lf 11275624488))) (node (node (node (lf 2617434119) (lf 125359358771296) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 9076798002144061472918) (lf 3326241)) (node (lf 936845489248256140) (lf 99517749035156) (lf 1585320401457250336) (lf 3473751)) (node (lf 13745439023113) (lf 15369609413) (lf 68726792429645) (lf 83572547584016)) (node (lf 125905424130181) (lf 5302181903) (lf 8389615707) (lf 15436374118))) (node (node (node (lf 1677795335) (lf 2031851) (lf 1677795335) (lf 1677795335)) (lf 4228243495) (lf 6376087579) (lf 3244331)) (node (lf 29138736029701) (lf 1107989974220062870) (lf 1603336999258325028) (lf 3162467)) (node (lf 155037179535378) (lf 127008023044231) (lf 7449927727) (lf 10604445720)) (node (lf 88859811084653856798556166) (lf 6510223439) (lf 1153060609606910172) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 125356540198966) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 14698602707) (lf 3260675)) (node (lf 1155085) (lf 11879702697) (lf 1843421) (lf 3178813)) (node (lf 47830433718291) (lf 12819325087) (lf 9076870068535266394278) (lf 3408241)) (node (lf 53328528744465) (lf 1794255) (lf 1666398938913718322) (lf 12215107638))) (node (node (node (lf 10000343173) (lf 1925315) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 52232641372183) (lf 3375385)) (node (lf 113810124955783) (lf 12550856883) (lf 123710025162959) (lf 3162443)) (node (lf 100615985488019) (lf 581699) (lf 1007723) (lf 3416479)) (node (lf 55528894308389) (lf 14027432077) (lf 16577781943) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 16644833376) (lf 10134560903) (lf 10134560903)) (lf 90673421238059478307602444) (lf 14564384921) (lf 3211559)) (node (lf 1543675923) (lf 34638307680295) (lf 1013431976714764496) (lf 3178845)) (node (lf 1261021641035644936) (lf 1630279) (lf 139104127590573) (lf 92368640737296)) (node (lf 125906229436549) (lf 14966989007) (lf 16980599003) (lf 1925283))) (node (node (lf 22541666230281) (lf 12819243183) (lf 16846151899) (lf 3457325)) (node (lf 10268876947) (lf 4094124083) (lf 128108474179749) (lf 3375461)) (node (lf 14698143899) (lf 4765294601) (lf 131407344681134) (lf 98966247473176)) (node (lf 127005875314855) (lf 794705) (lf 140754468831452) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 16644489270) (lf 1335431) (lf 1335431)) (lf 128104984289445) (lf 14161584277) (lf 3416479)) (node (lf 13758505101) (lf 11879686289) (lf 2072797) (lf 3350935)) (node (lf 47832446984211) (lf 105015911309471) (lf 9076870067985174806694) (lf 3539313)) (node (lf 303139) (lf 1053962173398220994) (lf 2023603) (lf 15033679968))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 1540282755446259734) (lf 3490073)) (node (lf 1187857) (lf 1482805) (lf 122609976598687) (lf 3293515)) (node (lf 118208171532423) (lf 1630403) (lf 2056427) (lf 3539325)) (node (lf 55528357404677) (lf 15906611405) (lf 141303956185305) (lf 1597603))) (node (node (node (lf 13355835527) (lf 15772450916) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 16711950553) (lf 3375401)) (node (lf 10403094675) (lf 1396146124410372118) (lf 1153045214430691536) (lf 3318163)) (node (lf 84122707067016) (lf 5839052807) (lf 1135037413930401964) (lf 117657408552976)) (node (lf 1368103) (lf 16040714439) (lf 2072701) (lf 16912769148))) (node (node (lf 84122371432583) (lf 11745419407) (lf 68725987057755) (lf 3391797)) (node (lf 10268876933) (lf 12550824091) (lf 1044961022799544484) (lf 3506533)) (node (lf 10335977612) (lf 180324605132808) (lf 202317522370640) (lf 117657945423896)) (node (lf 127005338427527) (lf 123709085573265) (lf 210014908956734) (lf 117659824472116)))) (node (node (node (node (lf 873787397950718084) (lf 15033172035) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044928033423917192) (lf 120960776290500) (lf 3547567)) (node (lf 13758734477) (lf 3691421747) (lf 6510338139) (lf 3342661)) (node (lf 100615582834835) (lf 1556656) (lf 136904835899561) (lf 3506547)) (node (lf 1351843) (lf 7315529805) (lf 1859795) (lf 1925278))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 9076798002144061571270) (lf 3326235)) (node (lf 97316511015053) (lf 1387137825643986964) (lf 53332690051153) (lf 3457359)) (node (lf 7895918115861830975622) (lf 6778626117) (lf 7315693613) (lf 3441023)) (node (lf 95119098552453) (lf 1695823) (lf 136905708339416) (lf 15033720928))) (node (node (node (lf 7305658333200028598407) (lf 15772467302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 1117015867454570648) (lf 3506473)) (node (lf 12013756563) (lf 855784546461073558) (lf 15504023779) (lf 3473761)) (node (lf 118757524684936) (lf 98531217821735768159698950) (lf 7449927727) (lf 9664552976)) (node (lf 56628540153895) (lf 8781650092566125265038) (lf 1711436586065559612) (lf 13087604776))) (node (node (lf 92918464454789) (lf 8781505959783715618958) (lf 15101305051) (lf 3522869)) (node (lf 10268876933) (lf 68723570810925) (lf 1612349146651181126) (lf 3424615)) (node (lf 14765162636) (lf 876621) (lf 202317522141232) (lf 10201423896)) (node (lf 8486285992611741450374) (lf 123159329751184) (lf 17249050849) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 13087719478) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 1761491) (lf 3195139)) (node (lf 756688309476966532) (lf 3288702993) (lf 16980353243) (lf 3506487)) (node (lf 12147925125) (lf 4228309039) (lf 128108608413863) (lf 3342701)) (node (lf 999903581552459926) (lf 1794253) (lf 811091) (lf 1335454))) (node (node (node (lf 2483200005) (lf 15436636262) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 1761367) (lf 3178773)) (node (lf 96217938927759) (lf 12282405043) (lf 6376054863) (lf 3457353)) (node (lf 100615582834823) (lf 2097328) (lf 893035) (lf 3219847)) (node (lf 29140078370853) (lf 14027432133) (lf 16712130775) (lf 12080021539))) (node (node (node (lf 4764917767) (lf 126458870415456) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 9076798001593970114710) (lf 3178789)) (node (lf 936845489248256136) (lf 99517749035156) (lf 1585320401323032608) (lf 3490135)) (node (lf 18143619768329) (lf 13758931077) (lf 68726792429613) (lf 10604380176)) (node (lf 99517413499013) (lf 7449731087) (lf 8389615675) (lf 876579))) (node (node (node (lf 22541666164741) (lf 16912449643) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 104576584825608357357961242) (lf 3260715)) (node (lf 1243006692703223812) (lf 9076653868811560468630) (lf 1603340847750348836) (lf 3228003)) (node (lf 155037179789339) (lf 963883583311200390) (lf 7449731119) (lf 10200834072)) (node (lf 88859811120685952352403462) (lf 6510223437) (lf 140754468946156) (lf 11275165736)))) (node (node (node (node (lf 1335429) (lf 126456051843126) (lf 1335429) (lf 1335429)) (lf 1333088032240467976) (lf 14430134419) (lf 3293443)) (node (lf 24740152582149) (lf 11879702673) (lf 15101305037) (lf 3211583)) (node (lf 30238247673863) (lf 12819292335) (lf 8781695141208057757862) (lf 3441009)) (node (lf 158331889188880) (lf 1925327) (lf 2056439) (lf 1294403))) (node (node (node (lf 11074084997) (lf 2031683) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 1540282755446358086) (lf 3408153)) (node (lf 113811198828687) (lf 12282388627) (lf 123710025162911) (lf 3195211)) (node (lf 118208171532435) (lf 680003) (lf 1941739) (lf 3441021)) (node (lf 55528088969221) (lf 14832738501) (lf 16577650871) (lf 548899))) (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 136904298930391) (lf 3227943)) (node (lf 1812127763) (lf 34638307581975) (lf 1153045214564942040) (lf 3244381)) (node (lf 1261025489527685128) (lf 5839118407) (lf 130307497500845) (lf 98965710602256)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 16980598971) (lf 2031651))) (node (node (lf 1677860873) (lf 11879702671) (lf 14967070875) (lf 3178801)) (node (lf 12147925139) (lf 4228341787) (lf 130307497435301) (lf 3391845)) (node (lf 102815008776339) (lf 5436383241) (lf 7449976881) (lf 100065759117336)) (node (lf 127004935774343) (lf 6510223377) (lf 7449862207) (lf 100067638165556)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 128104984289417) (lf 14832836805) (lf 3449251)) (node (lf 112711552868493) (lf 11879653521) (lf 16980353229) (lf 3547567)) (node (lf 47832446984199) (lf 105015642808479) (lf 136904835916005) (lf 3359091)) (node (lf 319523) (lf 1679437) (lf 2056419) (lf 15302115428))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 1532067) (lf 12617996332616565440534) (lf 3522841)) (node (lf 26939175854089) (lf 33538661720085) (lf 1008928926708973774) (lf 3342667)) (node (lf 118209782210711) (lf 1728707) (lf 1941613) (lf 3359103)) (node (lf 55528894275589) (lf 14832738445) (lf 1153058410315186392) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 16644866148) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 15101272217) (lf 3408169)) (node (lf 12013707411) (lf 1396149973036613654) (lf 1859683) (lf 3375457)) (node (lf 972861642219094152) (lf 6912794631) (lf 1957999) (lf 123154966773776)) (node (lf 30239724216359) (lf 13893165199) (lf 68726792364093) (lf 98967321215016))) (node (node (lf 92918464454791) (lf 16040452263) (lf 68725987057741) (lf 3424565)) (node (lf 12147957909) (lf 16845856923) (lf 1062975421309026468) (lf 3539301)) (node (lf 120956615032972) (lf 180325276237832) (lf 202317522370608) (lf 123155503644696)) (node (lf 127005875298439) (lf 123709085556881) (lf 210014103650366) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 15033983072) (lf 1089541) (lf 1089541)) (lf 1044931881915957384) (lf 120960776290452) (lf 3383707)) (node (lf 918828891648401540) (lf 3959857203) (lf 53332690001999) (lf 3227975)) (node (lf 118207768879251) (lf 17181425840) (lf 128108541542568) (lf 3539315)) (node (lf 1368227) (lf 6241755205) (lf 1859763) (lf 2031774))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 8191327264458147414166) (lf 3211553)) (node (lf 792713258540826760) (lf 1387141674136010772) (lf 53332690051105) (lf 3359063)) (node (lf 7896026202252887867526) (lf 5167947781) (lf 8389501005) (lf 3473791)) (node (lf 125905692598437) (lf 6376005711) (lf 140754200363224) (lf 15301640227))) (node (node (node (lf 1122313) (lf 16644882534) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 1794139) (lf 3522857)) (node (lf 7748434236364146507923) (lf 1107989974220161190) (lf 1876069) (lf 3490145)) (node (lf 118757524668552) (lf 127008023109831) (lf 909391) (lf 15771762704)) (node (lf 56627600613383) (lf 1712209) (lf 14020088513050138345532) (lf 117659019165736))) (node (node (lf 92919001325701) (lf 1450033) (lf 139103322218715) (lf 3359031)) (node (lf 12147957909) (lf 1423171021246464044) (lf 1612349146651181094) (lf 3457383)) (node (lf 105014032031895) (lf 876635) (lf 202317387923504) (lf 15771828248)) (node (lf 8486322024707295297670) (lf 123159329734800) (lf 17249018081) (lf 15772057652))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659958689846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 1794259) (lf 3227907)) (node (lf 756688309946753158) (lf 3288670225) (lf 15101305037) (lf 3522871)) (node (lf 1237015) (lf 1432179320012849198) (lf 127008828350631) (lf 3285391)) (node (lf 999903581552459918) (lf 1925325) (lf 811059) (lf 11275583528))) (node (node (node (lf 4630683653) (lf 1925187) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 52232641470535) (lf 3277077)) (node (lf 113810124972175) (lf 12550840499) (lf 123710025195735) (lf 3490121)) (node (lf 118207768879239) (lf 1597507) (lf 909419) (lf 3375485)) (node (lf 55528357437477) (lf 14832771277) (lf 16712130743) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 15033262176) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 15101272279) (lf 3227941)) (node (lf 936845489248239752) (lf 12148048020) (lf 141302345490649) (lf 3539287)) (node (lf 18143619751945) (lf 15369543813) (lf 110016824868412175078228012) (lf 9663963152)) (node (lf 125906229502117) (lf 100949364644900102929432590) (lf 1007707) (lf 1925155))) (node (node (node (lf 1677795333) (lf 16913358972) (lf 1677795333) (lf 1677795333)) (lf 7449600047) (lf 14967087323) (lf 3309867)) (node (lf 1243022085866012676) (lf 1531963) (lf 130307766132933) (lf 3309923)) (node (lf 10671579283) (lf 1035941177349128326) (lf 131407143362735) (lf 10939990040)) (node (lf 127005338443943) (lf 663629) (lf 140754468946140) (lf 15771959336)))) (node (node (node (node (lf 1597573) (lf 12214689846) (lf 1597573) (lf 1597573)) (lf 1333091880732508168) (lf 14564352197) (lf 3326211)) (node (lf 9731940485) (lf 11879686313) (lf 16980353229) (lf 3277119)) (node (lf 47830433718279) (lf 12819292319) (lf 9076843046387410583718) (lf 3457393)) (node (lf 158336117121040) (lf 1794243) (lf 2023651) (lf 1597598))) (node (node (node (lf 13221568645) (lf 2031811) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 1540282755446358038) (lf 3424537)) (node (lf 927837190414786694) (lf 12550824083) (lf 123710025097375) (lf 3244363)) (node (lf 118209782145171) (lf 811075) (lf 1958123) (lf 3473789)) (node (lf 29140078338053) (lf 15906480325) (lf 141303956300009) (lf 1597475))) (node (node (node (lf 13355786375) (lf 126459138850916) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 123709622509721) (lf 3309863)) (node (lf 82814444134824463330082835) (lf 1396149973036711974) (lf 1153045214564942032) (lf 3277149)) (node (lf 1261025489527668744) (lf 6912860231) (lf 139104127393965) (lf 100065222246416)) (node (lf 8412490009117514285188) (lf 14027448463) (lf 16846119099) (lf 2031779))) (node (node (lf 2751602697) (lf 16040468655) (lf 9224371956933029675162) (lf 3211569)) (node (lf 1220755) (lf 94905178124558541550665754) (lf 1062977070778040516) (lf 3424613)) (node (lf 10403094669) (lf 180325276237892) (lf 7449747505) (lf 10201096216)) (node (lf 100617059360903) (lf 663569) (lf 210014909087838) (lf 12080144436)))) (node (node (node (node (lf 1335443) (lf 14362001475) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 14832836757) (lf 3482023)) (node (lf 11610988677) (lf 797232803100295312) (lf 1826911) (lf 3178821)) (node (lf 10256777044238822162438) (lf 860289795624386718) (lf 128108608659625) (lf 3391859)) (node (lf 417827) (lf 5436448837) (lf 2056403) (lf 15436333158))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 1925307) (lf 119311441649815) (lf 3195163)) (node (lf 26940249612297) (lf 1387141674136125476) (lf 1008928926708908190) (lf 3490125)) (node (lf 118209782145159) (lf 1859779) (lf 8389501029) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 15906480269) (lf 140754200477928) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 138553766936676) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 16711884953) (lf 3424553)) (node (lf 10403111059) (lf 105015642841255) (lf 6913040483) (lf 3408225)) (node (lf 118757524684948) (lf 56630687948871) (lf 909415) (lf 125353990062096)) (node (lf 56628003282983) (lf 16040845519) (lf 1711436586065690716) (lf 100066832859176))) (node (node (lf 92919001325703) (lf 16040583343) (lf 1567305453124927564) (lf 3473717)) (node (lf 1253525) (lf 1126004372998078618) (lf 1062977070777794724) (lf 3359079)) (node (lf 14765211796) (lf 180325276221448) (lf 1657385143260282928) (lf 125354526933016)) (node (lf 6715398561535624495238) (lf 123159329751244) (lf 141304224751841) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 15301640259) (lf 1409359877) (lf 1409359877)) (lf 1044931881915941000) (lf 118761350267028) (lf 3211535)) (node (lf 1216014783430647814) (lf 3557187603) (lf 6510338135) (lf 3375433)) (node (lf 87421443301511) (lf 2097342) (lf 136355080093864) (lf 3252619)) (node (lf 1466531) (lf 7315497029) (lf 1728691) (lf 16912728188))) (node (node (node (lf 1105927) (lf 16644751446) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 9076798002144061571222) (lf 3277089)) (node (lf 936828446616682632) (lf 12148162724) (lf 1585320401457348688) (lf 3408215)) (node (lf 1253401) (lf 6778560517) (lf 8389500973) (lf 3506559)) (node (lf 99517145063557) (lf 6375989319) (lf 2056315) (lf 15302156388))) (node (node (node (lf 1140924423) (lf 138553901154406) (lf 1140924423) (lf 1140924423)) (lf 4228259887) (lf 6376104027) (lf 3162411)) (node (lf 1220629) (lf 1107989974220161174) (lf 1603340847750594628) (lf 3514795)) (node (lf 1269787) (lf 118211393151111) (lf 909359) (lf 16644177936)) (node (lf 56628540203047) (lf 6510223439) (lf 14020088513050138345532) (lf 123156577386536))) (node (node (lf 92919001391241) (lf 3288719401) (lf 15101305051) (lf 3408183)) (node (lf 12147925125) (lf 1423205656064114732) (lf 13208364209366475784230) (lf 3506535)) (node (lf 105014032031887) (lf 12175328519692063703106) (lf 1007715) (lf 16644243480)) (node (lf 1384489) (lf 1728595) (lf 141304157634784) (lf 16644472884))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17a2435c3510859 0x164c171486d8926 0x1c8436c42db85b6 0xb1a437c62f05c7) (w 0xb7a0e2c0ff038a 0x6fc1634871854a 0x17042f9487381fe 0x21de129817290eb)) (q (w 0x1bb243cc5810be5 0x21ee38586ed8e56 0x1af243ec3b10139 0x220634f887f8e6e) (w 0x161c16948838866 0x186437e86850a02 0x10cc36186c50c2e 0x19f230bc35103b6))) (q (q (w 0x221e31588858e6e 0x222614d814905a2 0x1b5c445c72b0e51 0x1304447c5d7111b) (w 0x1a448c54308ea 0xb3a449c06100ca 0x6dc112830503aa 0x180c30486450cc6)) (q (w 0x191600386010c0e 0x22562c9859d0a15 0xb4244bc5570be1 0x1a1444cc5f30b06) (w 0x1b1430a86190e76 0x1624217489b8d82 0x227e2cb841c913b 0x1cd2450c29b05a1)))) (q (q (q (w 0x229639388a38e6e 0x229e0b380ed02e5 0x22a608c811f0035 0x10f621e85910885) (w 0x175c221c88b0e15 0x17f442648ab8ae6 0xc4411c48ad8bf2 0x135c27d48af8616)) (q (w 0x187c39286ac9163 0xc000809f06fe 0x27e39b86d48007 0x22ce261861f8e6a) (w 0x1c5630e87150b15 0x130a33ac7210ce9 0x1c4436148b58daa 0x1cd42f748b78dfa))) (q (q (w 0x27c35e48b98c3a 0x22ee36f86dc813f 0xaea45ec5c10bdd 0x16042f7401f803e) (w 0x17c2460c42d117f 0x214c11c48c38b82 0x23160cd81b90382 0xb0231bc7250c6d)) (q (w 0xa3c11c48c78b26 0x232e33e82ce9193 0x562466c7370e11 0x1cac38548cf81fa) (w 0x199c36986b291a3 0x16e2469c22506fe 0x169c2dc48d58b4a 0x236615482c091af))))) (q (q (q (q (w 0x230246dc0f10035 0xb1a1e1c3c3078a 0x184433443c58372 0x101420e4669844a) (w 0xc3c0f482da9183 0x237e2c384e291bb 0x8e2470c34b0859 0x127c26148e38b9a)) (q (w 0x186436e84c291cb 0x239e2ab85f48dbb 0x8e2474c4930839 0x1cac33948eb849a) (w 0x1f3c417801a91db 0x7ac2d58510905f 0x23c629b877691df 0x23ce0cd819d0435))) (q (q (w 0x1bda47ac5350bd5 0x23e637588f78e6e 0xb8247dc5c70be5 0x89247ec5910b3e) (w 0x233439a46678cce 0x17d447fc57b119b 0x240e46685f09203 0x13ea482c1ed0439)) (q (w 0x135c2ab861d0dee 0xa3c0dc821e920f 0x242e43c842e9213 0x6a486c28b0439) (w 0x4743c2c7850f1e 0x1e423c7c123024e 0x1e3c3db88191152 0x1eac2d682e09153)))) (q (q (q (w 0xb02487c19d033e 0x19d43964911854a 0x244e390872c8ceb 0xaf448ac6750bb5) (w 0x246608288da922f 0x176248dc0c50ea5 0x9a418d491d914a 0x1cac32a491f84e2)) (q (w 0x3cc0ae49218ce6 0xf4423684b49247 0x10b2236c1890306 0x187435e8925893e) (w 0x24a60c48762924f 0x16ea495c0c50e85 0x106a496c5050b46 0x1c84360492f88e2))) (q (q (w 0x24c6216873b0d83 0x1b64499c7210d45 0x130c49bc375126b 0x1cec39086809273) (w 0x24ee2f982cf0d03 0xdd402e806f1255 0x1a8c1ba492b8d3e 0x1bc3a1493d8c2a)) (q (w 0x1a7c49583750526 0x198c38f8606927f 0x13bc4784941800e 0x9f42a983390afa) (w 0x1c24495893f06de 0x1e041f5877d0d3e 0x41c180892891e3 0x1af439a84330be6)))))) (q (q (q (q (q (w 0xd2c478861d1253 0x23c63c085c1093e 0x24a62e0849f1251 0x2dc2af823f0511) (w 0x14dc2be85730bb2 0x180c33686970682 0x11d4239837f0d56 0xdbc26184bf0046)) (q (w 0x1b54384872706ea 0x1dec494861d0d3e 0x17041f5849f0ede 0x13cc12a8552816f) (w 0x95410f492989de 0x2da495c55304a2 0xe042fc878111e2 0xf241e885b70776))) (q (q (w 0x141c199836507aa 0x14142d1834b00b2 0x2de49684490ee6 0x1c34478c7210cad) (w 0x24fe2be8209125b 0x11d4447c88f097d 0x176a4a2c53d1287 0x25262628947911a)) (q (w 0xada4a5c3471251 0x1c7c357494d8536 0x25462bf84e0929f 0x11ba4a9c2a50585) (w 0x1ec10f4955890a 0x232e30e88ca92af 0xb3a4aac16b12a9 0xa6c16749598b0e)))) (q (q (q (w 0x25760d584e292b7 0x1682307c6110c1d 0x22ec25f46118556 0xc3c3b1495f8e7e) (w 0x258e19c84ee92c3 0x1a14362c6df0d89 0x4f606b813c92cb 0x82246cc0ed11b1)) (q (w 0xaac11c49678356 0x25ae07f891092d3 0x13924b6c5c10bad 0x168c2db496f8356) (w 0x25ce44684c492e3 0x256a4bac5371015 0x25de393861d0cfa 0x16d24bcc3eb0989))) (q (q (w 0x2594169497b8892 0x44414d843312cb 0x1a9a4bfc49f12fb 0x260e32d89818dbe) (w 0x53c31ac61b0c69 0x261e0388374930b 0x130a4c4c3eb0af9 0x181c003498b87e2)) (q (w 0x9a418e498d8c12 0x74c106498f84e2 0x264e0b481849323 0x1e424cac06b0299) (w 0x1c41b94997893e 0x266e08381489333 0x236a4cec39f0bad 0x25a416f48db806e))))) (q (q (q (q (w 0xdba4b4c19d03e2 0x267e36c86150d46 0x195a4d0c2a5057d 0x186c32e42e385c6) (w 0x1a1a32ec20f0caf 0xaa400d46878c36 0x8e24d1c2c110e6 0x14dc3fb49a583ce)) (q (w 0x26a629b87e0934f 0xc6c4d5c3010be1 0xdd24d6c27d0ada 0x26c603889af87d6) (w 0x19ea4d9c16902f1 0xa5418d461b8c36 0x25064a08224936b 0x13124dbc1c71341))) (q (q (w 0xfac1b749b9926a 0x198e33182249377 0xdfa4dec57f09bd 0x1c4438749bf8d5e) (w 0x15f44e0c6db0e1f 0x166416249c3898a 0x18b24e3c5e7138b 0x1a824e4c6730e56)) (q (w 0x17e42db49cb8dda 0x273e38886a4939b 0x36c15849d18c62 0x274e49a84c281b7) (w 0x14144eac5a31399 0x2766047817a93af 0x1d2a4edc1890f11 0x13c24eec07100da)))) (q (q (q (w 0x17e42da49df8a96 0x180c300800693c3 0x180e038820c8c03 0xc6a4f1c3010635) (w 0x236c16049e5861e 0x196246dc2a51342 0x279e31886598e22 0x10c24f4c97f1029)) (q (w 0x67446d49eb92ca 0x6744d181f691b7 0x27b6086814c9347 0x18243038893000e) (w 0x1c0d4820c9127 0xdfc35786090c0e 0x1a3418346078aba 0x18be390862e8c13))) (q (q (w 0xaea357c33306c9 0x27c60a789ef9392 0xb4a4f9c4930bd5 0x267c26149f58536) (w 0xc04236499f87d6 0x1e2c43c89f7820e 0x1af439a89250866 0xfac26186d50c3a)) (q (w 0x27e625c834b100e 0x24640f581e71345 0x2466199819d00b2 0x13ca46dc8db03ed) (w 0x162421849a3868e 0x27f6038814c93f7 0xccc48c891f11b5 0x26c246dc059033a))))))) (q (q (q (q (q (q (w 0x38c0a749198d3e 0x28060d5820c93ff 0x280e30e867d05a5 0x168c502c4490b75) (w 0x27a44204a078a0a 0x282602c86ae93d3 0x27de16789f705a5 0x9f402e806d1235)) (q (w 0x246e29b857d06ea 0x6c505c16702ed 0x24a44a584150832 0x1a7c384891b106e) (w 0x16ec4fb867d0c3a 0xe041ea83c907d6 0x25fc41e87911412 0x12e42d183330536))) (q (q (w 0x141c2828059033a 0x2dc4eb8a0713d2 0x26ea48dc34b03a6 0xd2c1c089290672) (w 0xccc1b2869f1022 0x275c283850500b2 0x11b41ea836492ff 0x21d43c581070602)) (q (w 0xccc35e87350866 0x201c24f84b90696 0x283602e80c493ef 0x15f41ba874f04fa) (w 0xf244fc83eb0316 0x25fc4ba8a0907aa 0x27dc30e869f0e12 0x2dc4eb89e900b2)))) (q (q (q (w 0x201c24f834b03a6 0x30a48dca071236 0x160c2ed497f8122 0x184c33987290572) (w 0x25c14980c28c27 0x4ac0b4801b0472 0x27a6187846d030e 0x1a8c219814506e9)) (q (w 0x1b6430e86150d7a 0x185624f84bf0daa 0xccc3c889e90ea5 0x5ea4f4c059033a) (w 0x5a40808239012e 0x27de09581870036 0x187434f89b10f0e 0x41c16c84330d7a))) (q (q (w 0x1640ce834b0666 0x27e6187846c85b3 0x17bc201810f0c0d 0x1cd432d89250866) (w 0x1a9c30e86190d7a 0x1e0c03889b10d3e 0x27e43c387990f1a 0x11c423a847305b2)) (q (w 0x74c1a583eb0c2a 0x62c4f4849f0b82 0xe341ea83c907a2 0x12e402c833306ca) (w 0x10cc04f84c285b3 0x14dc23889c2813f 0x27a303c9f7050e 0x181c41b4615893e))))) (q (q (q (q (w 0xfac30a87dd13d2 0x1640ce834b0666 0x12e44fc8107061e 0xf241c681f103d6) (w 0xccc1b283d507a2 0x35c00d894b00b2 0x12e4187818713f2 0xe042838505033a)) (q (w 0xd941e883d5071a 0x532283c0590666 0x127c4e9460793a2 0x1e441f587871362) (w 0x112416c85070696 0x2dc28285a30b76 0x246c0f881eb13ae 0x41c187818885b3))) (q (q (w 0x187435e84330f3e 0xf541e889b10d3e 0x11244208365093e 0xccc16c87eb0b76) (w 0x141402c85a30696 0x246c0f589d7016e 0x141e1a3842285b3 0x1f7230ac0711401)) (q (w 0xab42d04619893e 0x59c06e461d8812 0x102415686bd81de 0xc0408389da9387) (w 0x1cec36185f30866 0x1a8c35287210e22 0x1f542e0849f1362 0xd2c16c87f31002)))) (q (q (q (w 0xf4446d89d7016e 0x62216cc35d07aa 0xc043c48187027a 0x44424f84331136) (w 0x7ac48d87f30fda 0x2dc02c834b05b2 0xd741ea83d111b6 0x4f64c286e0816f)) (q (w 0x2dc1998a0706c9 0x17042ee40b780b2 0xd9622b85ba85b3 0x28022eec4510b75) (w 0x19ce339872b0caa 0x19f4352c7370ca5 0x236e0b581768cfb 0x175a48dc03502f5))) (q (q (w 0x101421f49858a6e 0x275e41e845713a7 0x276e17a82f30b41 0x27a629f82fb0bb1) (w 0x2da057c273015d 0x2de2d1850506ca 0x27de2f788cd0ae9 0x13c24fcc55f04fe)) (q (w 0x108a503c4f3075e 0x24b41074a0f8672 0x284e202841e9423 0xb7a50ac7370dd5) (w 0x161c2704a178242 0x1bbc50dc2bb1433 0x1cb434a87210cf6 0x279c0a7467b8e66)))))) (q (q (q (q (q (w 0x83a34ac071041e 0x240c2ba4a1d80e2 0x287e21d87f29207 0x4ee00b80130275) (w 0x2886218858509f5 0x12242dc85910835 0x113446a4a2388a6 0x166412682be91ab)) (q (w 0xdd2512c2510bca 0x155c2f74a2787de 0x1cd650a87349453 0x1cea47fc8ff0bdd) (w 0x114c2dc4a158e42 0x143a516c5fd1457 0x28be2d1851509b6 0x1bba518c5fd11a9))) (q (q (w 0x12ac21d49139226 0x102c253843a9467 0x28de2068440946b 0x175a51cc12f105d) (w 0x1b7c37f4a3b8afe 0x28fe2ab8502947b 0xafa51eca3d0d4d 0x290611582a7039e)) (q (w 0x290e02b805905c1 0x5ea522c3d30ad5 0x158c4694a4784a6 0x1c843864a498ac2) (w 0x293637d85751497 0x23f416f827103f5 0x128c4694a4f8b3e 0xe6c29f8303060a)))) (q (q (q (w 0x15d42f885ef077a 0x1c84384873b0af6 0x140c37b86fb0e6e 0xef62ab85c103b6) (w 0x13f2528c7090af5 0x135c2ab8537149a 0x57401682c2949b 0x23e42704a5381f2)) (q (w 0x295e2ab84fa94ab 0x1bba52cc57f09f5 0x285437d46ef8e42 0x23fe2e088fe942b) (w 0x1bf252dc6c30859 0x11fc26646fd8e22 0x1a9635286f694bb 0x144a37bc5370bb1))) (q (q (w 0xdb42724a5f8696 0x110428282e094c3 0x1bc638886f094c7 0x29960ad802b02ad) (w 0x16ea533c4710845 0x1a8a534c5a30a2a 0xddc2be86a39496 0x29ae03783ef1497)) (q (w 0xc7c1928293115d 0x74c1a5850e94db 0x29c60f882dc94df 0xbda539c3090471) (w 0x111c4e94a7582d2 0xac01682c693a7 0x29e62ab84fc94ef 0x143a475c26b11d5))))) (q (q (q (q (w 0xa9c4754a7b809e 0x29f619282c1058e 0x1a9e36f86a706e9 0x15f253fc0fd083d) (w 0xafa540c5d70886 0xce41bb4a838b3a 0x2a1e1f78376950b 0x1a544c3a909a5)) (q (w 0x1704540460f8c1e 0x2a3603783769517 0xb82547c301063d 0xa1c3a94a9183ea) (w 0x2a561a885029527 0x31254bc0a50311 0x72c1614a998142 0x15ec35183749537))) (q (q (w 0x13f254ec3ef0aae 0x16ac5384a9f89ae 0x2a862d5887094e3 0x1ca639488d10ae9) (w 0x622468c30105b9 0x2a8e18a82db04e6 0x2a961a884d70a01 0x235a553c2870e85)) (q (w 0xa1c3b04aa98bfa 0x2ab614387589557 0x2abe02680510179 0xc8a558c2870ead) (w 0x28542fa4ab3915e 0x1bee39086fa956b 0x574390c02f083d 0x164455cc0fb156f)))) (q (q (q (w 0x2af618782da9577 0x55a48ec91d10e9 0x139c2f14abf8242 0xdfc4a786989583) (w 0x2b0e2ca84f4929f 0x29f42cc852d0bc9 0x73a53ec31f0582 0x21f2562c03304a6)) (q (w 0x144057487d806a 0x2b160cd8ac4815f 0xac20fcc19d03f1 0x14cc2e842b1833e) (w 0x15a629785688ba3 0xd221b3c33306cd 0x6740fb43498662 0x7f60ce81fc83ef))) (q (q (w 0x15aa0fdc19d03f5 0x14b42a8456b8a5e 0x154e29685528aa3 0x7320e7c19b039d) (w 0x66c0e841cd8336 0x2b1e2d3887083a3 0x36a4bdc5a512f5 0x169c2db40db85e6)) (q (w 0x28162d28a0485e7 0x2912475c19b11d5 0x3d41604a458a5e 0x151e29285469593) (w 0x78a0f2c19503c9 0xca41a041e3832a 0xd6e195835a8683 0x6da26cc52909b1)))))))) (q (q (q (q (q (q (q (w 0x4c446e41b78326 0x285e2d38a1691bb 0x25a2511c5f71445 0x14b449549698b56) (w 0x290611a8a409257 0xf0a527c591149d 0xa1c53543c3894a 0x29262938a4894d7)) (q (w 0x1a322c1930c89 0x1814003460d8c1a 0x1e30580068c0b 0x892067c623019d) (w 0x1984112460b8cbe 0x89633282248c47 0xbba125c66b0495 0x1aac1bf42ef8d12))) (q (q (w 0x1986356837e8cbf 0xdfa332c6b106fd 0x1ad41bf466b8d66 0xe8e35b83a286ff) (w 0xf1a344c6b9078d 0x1b2423243c78d76 0x1aae37284d888cb 0x1362356c6e909b1)) (q (w 0x1b8c26c46b18dce 0x1ace38b858a89b3 0x162a35ac71d0b15 0x1c642c546b78e36) (w 0x33e39b80ce8b17 0x1192344c7370d11 0x1cac17744658e6e 0x1ace39586b285df)))) (q (q (q (w 0xf1a125c7110495 0x1b7c31043c78e22 0x18ce36f86328c43 0x182a1d1c6df0745) (w 0x1c8c32f460b8e46 0x136639184d88cbf 0x188a302c7250c09 0x1c9433046238e4a)) (q (w 0x191e38f86468cc3 0x1a62326c71f0c99 0x1c7c34e46998e3e 0x1aae38f86aa8d3b) (w 0x892003c707000d 0x1c1c33242258e0e 0x18e636986388ccb 0x1b42320c6d30c81))) (q (q (w 0x1b4c30646b98da6 0x19ae369866a8c1b 0x194231dc6930c75 0x1a4c32146518d26) (w 0x1a4e415801a8c87 0x6a1c4c3890035 0xcc400d4335866a 0x1aee3d7801a8663)) (q (w 0x6a364c8290035 0xccc00d4327864e 0xcde19b801a8667 0x6a1c1c3830035) (w 0x1f6c00d438f871e 0x1b4e410801a8da3 0x6a36fc8330035 0x201400d46e39032))))) (q (q (q (q (w 0x1b9e412801a8dcb 0x6a374c7710035 0x1fc400d4707903a 0x6e3a8801a8e23) (w 0xe4a00cc0190725 0x3c1c947178f66 0x5600a8392801f 0x1a4a1c9c7cb0e2d)) (q (w 0x67c06d46938f96 0x1aee0c886ba81b7 0xc9a364c7c90d91 0x68419b43278f62) (w 0x1ab60cc86ac866f 0x1362358c1990d61 0x66435544d98332 0x1b463d186d08d57))) (q (q (w 0x1b7a369c7bf0da5 0x1edc37146df8fa6 0x1b963d586e48dc7 0x1ba2373c7c30dcd) (w 0x1eec38346e98ece 0x1c463d387108e0f 0xb6a00dc7490035 0x6ac50d471792d2)) (q (w 0x1c6e29a84f48e33 0x1c760d588df056d 0x1c7e14f829d1281 0x1c8e15e82b90352) (w 0x1c7647686ed0e39 0x3c00a8019105d 0x46c198472590c6 0x46c417472b824a)))) (q (q (q (w 0x286415b4737824a 0x1ccc396861b0dde 0x1d260d585370bb2 0x1d460f585ab0a1d) (w 0x1dc63a0868705a1 0x1ebe20e85970bcd 0xd443fc47b38912 0x100c1a9898c8f97)) (q (w 0x1fe23edc42f0866 0x102419847f18aae 0x2066496857c900b 0x1ac1f8881d8422) (w 0x1bc42704821850e 0xadc2bf88258cee 0x20a629b81ab0e92 0xc7c146829314e5))) (q (q (w 0x160c414482b864a 0x41c22047498e92 0x20ce1a589b09053 0xa9c4b4c037057d) (w 0x9ac11c8a1b9482 0x29f4192831f144a 0x26263878988944b 0x29061638ac502f5)) (q (w 0x1bb44458a3b09c1 0x29ce1f583769477 0x15424dcc9b906ed 0x179c15f83b304aa) (w 0x2b2e2c685930bca 0x17ac2f3825111c5 0x169422485b891c7 0x75c0ee8940959b)))))) (q (q (q (q (q (w 0xdc12a81ce959f 0x179c2cc82bf0582 0x286c1604ad18bd6 0xa3411c4a1b854e) (w 0x4244c64ad38526 0x155c0ed84fc95ab 0x126c47d4ad789ae 0xf8c1f4837e91f7)) (q (w 0x336066816287c7 0x17a20b1c5c70bdd 0xb142a88ad98b32 0x5ec56280910126) (w 0x2b7629c857295b7 0x15bc1f1849b02c5 0x17c42e4866882c7 0x15be47d856f07c6))) (q (q (w 0x29d256fc1db153d 0xb341074ae1854e 0x17b42614ae3829a 0x64c1044ae58af6) (w 0x102c4aa4ae7832a 0x3724aac5cb0962 0x59c154840d025a 0x2b4c3af40dd81da)) (q (w 0xc6c076c7cf10c6 0x195c31a8ae295d3 0x2bae50d8ad295c7 0x2b8c370871315c9) (w 0x45c003862895c7 0x19ac3818546822f 0x1c0e15182d08c53 0xc3c16f4ae58212)))) (q (q (q (w 0xa94577c13515db 0x29c0614af18b5a 0x2bd6050818895e7 0x108456d825710f9) (w 0x124c08185e902f6 0x2b6e20281ff0b32 0x40c0bd8ac50589 0x2b6e0ff8adb0926)) (q (w 0x11e2003c0070c4d 0x140223cc65f0d96 0x1c4108462783b6 0x2be6081841c95ef) (w 0x2bee25984b10e49 0x295a56dcadb107d 0x15742b94afd89ae 0x2c060ec82d295ff))) (q (q (w 0x284581c0910179 0x66427087bc960b 0x43456a4b078326 0x15bc181866895ab) (w 0x228c44c416382c6 0x15be37086d50d0e 0x20c444cc53709bd 0x2c2e13e83249613)) (q (w 0x207a586c4b90bfe 0x2c26194832f1612 0xbf2587c5c10ded 0x2b6c58642fd8d16) (w 0x2c461808320961b 0x10841d880350691 0x2c56081817b1627 0x176a58bc52b0bad))))) (q (q (q (q (w 0x167c58a4b198b8a 0x29060818a409637 0x21544b6c53712d9 0x2c7e45188bc963b) (w 0x14dc58e89890e5d 0x2b6c42a8b0d10d2 0x4b4099882e9313 0x28e609b8a38963b)) (q (w 0xce403883eb1495 0x11c420281030842 0x21a429b8b0d1312 0x262656d8855107e) (w 0x292e12f82610be1 0x139256dc0df029d 0x14a42704b0d804e 0x2c5e2928b169643))) (q (q (w 0x2c8e0ca81930419 0x1402003c00701cd 0x97454f4045808a 0x10c02240e784c2) (w 0x2c360d68b0c808b 0x2c9629585270bdd 0x17ca593c0711645 0x10142104b298b92)) (q (w 0x2c862928b209657 0x2cb62a2823f0bb1 0xdd2597c9bd0bb1 0xec1984b3187be) (w 0x15144a88b2c9667 0x254603089ec8a8b 0x3c00c80150da5 0x2cb619c8b2a93db)))) (q (q (q (w 0x21c259ac6330291 0x37c59648718b5a 0x2cde0818420965b 0xc042f94b39880a) (w 0x2cce0cd8b329677 0x30a59ec5c90be1 0x124c3b0417182e2 0x3c00a86e2967f)) (q (w 0x24425a0c83d0032 0x24d41bb4b438206 0x10fa5a3c4c3168b 0x131251cc5ad1472) (w 0x2b6c5954937926e 0x2b6e37083390c6a 0x17ca5a4c4c3168e 0x2b944494b4b8e82))) (q (q (w 0xcec3438635137e 0x13144dc86e1067e 0x17342f4489380e2 0x2c7457d843c95cb) (w 0x18c44e78376969b 0x2d4619f8372969f 0x2b7c34e895106b5 0x17b44df863511ee)) (q (w 0x224c19d86e10daa 0x1c449b89b9098a 0x1c921adc49b0942 0x15542f7469d872a) (w 0x254604780c29127 0xd225a9ca1b0ba1 0x2d5620e841f075a 0x2d5e4d0896b039d))))))) (q (q (q (q (q (q (w 0x1c025acc00f0691 0x126c3354b5b8d0e 0x126c4df4b5d8942 0x232c3294b5f8942) (w 0x1014224841c9197 0x20a61a5882896c3 0x83c4f3c9e70299 0x2d9629b857c96c7)) (q (w 0xafa5b3c3c907ed 0x130a5b4c19f0336 0x2db60a78b6b90de 0xd6e2e0835b111d) (w 0x2dbe238810316c1 0xb1a5a2cb45097d 0x2d841d683490076 0x10142248103083e))) (q (q (w 0x2dce2e0888e96e3 0x175a5b8cb711311 0x9d40fb4b758b86 0x293a5bbc50f0a12) (w 0x10e61648439121e 0x15d2487c9690581 0x1c3c2708a9f0402 0x293e206833492d3)) (q (w 0x2de6260861f0bdd 0x5ea0b1c1630ae5 0x40c1604b7b8126 0x2dfe05080bc96fb) (w 0xb025c0c67d0419 0xd6c23881031636 0x20ec40b87b507d6 0x2d0c40388370a6e)))) (q (q (q (w 0x1cf40b1435b96e2 0x1bf413f82830e12 0x155c56b8a4d11ee 0x15aa0b1c53703b6) (w 0x16745be4b1b879a 0x2f40278b1b0a26 0x1b8c0508aaf0186 0x22bc0e28091114e)) (q (w 0x1d4c575831b0622 0x168c1ad818b0f22 0x20f40ff81631072 0x20ec40b87b50f6e) (w 0x2d0c4038989106e 0x124c568416396e2 0x2dc40b188410bf2 0x5320b1c1ff1312))) (q (q (w 0x150c26f41c580c6 0xd2c21d435b8676 0x26261d78348914f 0x2b46195832906dd) (w 0x16e2178c2f10ba1 0x262a575c5a508a2 0x41c16d4b718316 0x155c2e088aa9707)) (q (w 0x155c2e089f6970b 0x2e1e2fb85b893ef 0x240e29b85c11205 0x2e1e22c85a7170d) (w 0x55a548c5ab1521 0xd4454e4b898252 0x2e3602783669717 0x1b4253dc04d14f5))))) (q (q (q (q (w 0x21fc2174b8f805e 0x16042174b918daa 0x2e565c884c09727 0x10fa5cbc53509bd) (w 0x1e40ae4b998252 0x17e42dc4b9b81e6 0x4a447e8440973b 0x10fc1e88366973f)) (q (w 0x16942068ba18882 0x2e9608f815a9747 0xd3c27d4ba780e6 0x270426245598ab2) (w 0x12c0ae4ba98af6 0xbc0ae4bab82ae 0x25ce4b985e0975b 0x17a25d7c54b0bd1))) (q (q (w 0xa4c18d4bb184a2 0x2ed630c84be9767 0x2ede28480b70a15 0x2ee6079807902a5) (w 0x2eee28a84db09dd 0x4c43684bbd8a6a 0x10142204bbf8256 0x2f0e0fa8a2e9783)) (q (w 0x7ea5e2c3510865 0x136c5db4bc780aa 0x16da5e4c5a30a2a 0x2b325e5c5a30a2a) (w 0x15742f74bcd8bf2 0x42c087860e979f 0x2f464df837f0fb6 0x15741a683c30d11)))) (q (q (q (w 0x13ea1e1c8a310fe 0x2f4e2198689916e 0x22625eacad30649 0x22dc280489989ae) (w 0x2336466857297af 0x106a5ecc5571452 0x2b4c18d4bdb8672 0x2f7e0368b8a97bb)) (q (w 0x2a1a460c4471181 0x23dc5104be180da 0x1a7c1ba4a2190fe 0x2f9624485ea97c7) (w 0x2f025f3ca150be1 0x135c2704be9826e 0x12642008b9497d7 0x22342f04b9588e6))) (q (q (w 0x178623a853d12f2 0x22360ca8197059d 0x16825f6c1110861 0xa6c15c4bef89b6) (w 0x2cd659a867897e3 0x10725f9c5fd0999 0x14025fac41b0072 0x248a5fbc6830dfa)) (q (w 0xaa45994bf980fa 0x10845fdc2c70582 0xca419589ba97fb 0x2f22600c9cf17ff) (w 0x11645f94c038aaa 0x301e4928816980b 0x302600c800f064d 0x302e26883cf0311)))))) (q (q (q (q (q (w 0x1a7a606c5c10e29 0x16a42204927924e 0xcbc1958626981f 0x304627684208c4f) (w 0x1102609c61b0de9 0x55a60ac43f07a2 0x112421f4c1788b2 0x19c415c4c198b4a)) (q (w 0x16d260ec7151837 0x19541084c1f8b46 0x10741d6841e9843 0x208c31387d89847) (w 0x309e2fe85b8984b 0x26045684c2988b2 0x30b627d8c2b8dfe 0x30be22c85fd0b79))) (q (q (w 0x2662618c27d1621 0x1ada4ccc6ff1302 0x145460f46b78d8a 0x30ce2438422983f) (w 0x30d621d8057087d 0x2e7261bc04f02b5 0x112461a4c398b4a 0x177261dc5a5080a)) (q (w 0xf5c2b545dd8b4a 0x30f6287850903e6 0x110261fc1330889 0x21ec2b94c4180aa) (w 0x300452d4c4389be 0x296e24f832d0656 0x30061b9888117d9 0x206a622c5a30b71)))) (q (q (q (w 0x272c5844c4794b6 0xca6194832b06de 0x295e197832b14ad 0x2492624c06d0299) (w 0x20c2625c32d0656 0x28a42e08c4d8bf2 0xd7c2224c4f893e 0x314e07b88e898a3)) (q (w 0x30d262ac8af0635 0x17aa62bc58d0b2e 0x102420e4a899512 0x302600a8c0898b3) (w 0x302262dc4af0f19 0x95c2a94c09904e 0x317e254878c98bb 0xea420d85970bc5))) (q (q (w 0x17f42694c61874a 0x24c0bc4c63891a 0x318e631882c98cb 0x134462f8c5b1811) (w 0x11fc2374c5b98c6 0x20b42fe8c5a88df 0x316e075832688ff 0x1a7a62fc5190b75)) (q (w 0xcac6164907920e 0x208c616c557065e 0xf7441685b90b46 0x114c41685fd08fe) (w 0x2ffc40d447f905a 0x301a5ffc9cf08fe 0x14742d185b90892 0x2ffc361832d0656))))) (q (q (q (q (w 0x2ffe0ff847f1036 0x14544118c2b0c4d 0x206c1f5880317fe 0x241c568462788fe) (w 0x11fc40d83eb0656 0x1464411851b103e 0x2b42313c6270fb2 0x311a483c3eb124e)) (q (w 0x25ec40b492788fe 0x2c22313c627124e 0x17bc41185551792 0x1b14376873f189e) (w 0xcb4195842d0d7e 0x170423f881b093e 0x249e31385f91062 0x2c2428d85151849))) (q (q (w 0x1a8434f86ed11ee 0x205c4018a0515a2 0x206c1f585d3124e 0x11fe3138c4d08fe) (w 0x316a313c8b30be9 0x3dc5b0480381f6 0x13cc20c82c2924f 0x301e249841a97ff)) (q (w 0x10ea612c02f0691 0x11fc4164c2b86ce 0x311e205843e88ff 0xd9a626c5a70b75) (w 0x110421f83d1186e 0xf742674c4f8252 0x206c483881698b7 0xcb419584550896)))) (q (q (q (w 0x318e2d682e4920f 0x3022633c4570b71 0xf4421184670922 0x4a4202843f0882) (w 0x205c225847f0b5a 0x119c25b4c6994b6 0x31a461b880298d7 0x16b422584050882)) (q (w 0x296c40b847f0252 0x30de02c836694b7 0x10fc22083d10a0a 0x31a616f859f0b76) (w 0x2aa2616c3eb1859 0x296c40d8c6d88b2 0x200a52dc82d08fe 0x167c16f4c6f80b2))) (q (q (w 0x31ce244841a98e3 0xb0a63ac1eb05c1 0xe40ac4c7781fa 0x13c5cf4159805e) (w 0x12da5cfc5ad009a 0x169c1b24c79870a 0x17f4616881a98f7 0x169c5348c671046)) (q (w 0x30b6483882d08fe 0xc9c40184091845 0x140441181f50692 0x11fc197832b03a6) (w 0xa64606432794b6 0x1bac47b832705c2 0x56441685a71612 0x11fc197832d120e))))))))) (q (q (q (q (q (q (q (q (w 0x241e61685d314b6 0x308c1e884811811 0x101421f8441083a 0x20c423f85ad0896) (w 0x29a44114c09920e 0x1b0c37e8501064e 0xcbc196832b124a 0x3022193c1d308ae)) (q (w 0x205c202844118de 0x206c52d8159064e 0x20c42d38457170e 0xc9e23f882d120e) (w 0x115c19388fd18a5 0x241c418847f105a 0x20b422b815c864f 0x4943958803005e))) (q (q (w 0x296c23f87b1064e 0x1cae32681e4864f 0x13ca0b6c16d05ed 0x227416948038832) (w 0x10fc1b18a4e920f 0x5d2527c5a9087a 0x12362468a5b8126 0x2322604c26f0ad5)) (q (w 0x16ac16e48c98516 0x18462d58610981b 0x30b6181830511a5 0x732637c4530b69) (w 0x136c3a84c7d8076 0xdd40a284c298ff 0x2b965728238828b 0x3c00a80190dd1)))) (q (q (q (w 0x22741684c818efa 0x320e43f88850222 0x321601b802b042d 0x176a38fc71f0571) (w 0x153427a4c8785f6 0x31fe28b8c7e9913 0x191c08a8b01036d 0x191e33386630c1a)) (q (w 0x1aea485c49f1215 0x322e0ab8a6501d2 0x322c08c8b9b0d75 0xa1c1034b9b974e) (w 0x1f434187a10cb2 0x1d1c3d486bb05a6 0x1e0c5cd81210232 0x574083805d0096))) (q (q (w 0x64c0cb819502ae 0x260c1bb420788ae 0x2a9445b84329737 0x14643e088b786a2) (w 0x4c43c14ba7832a 0xa9416080d10d76 0x1a9427e4c8b92d6 0x2b1c18787828d4b)) (q (w 0xd442804ac79916 0x1382645c199032a 0x14543de8c8d8a6e 0x23dc647cc8b0f82) (w 0x115c53f4c918dda 0x2c1c48985d69927 0x1102489c7bd0a6e 0x13ac53f4c958252))))) (q (q (q (q (w 0x2b1c3e64c7798ee 0x325e1438ae6958f 0x10ba64ccc8b0f81 0x1ac0a748bf917e) (w 0x2e7e5cf815a9937 0x6442fd80f514f9 0x327622985bc94fb 0x32863e68c9f8bf6)) (q (w 0x1ed4651c11105a5 0x834329888511aa 0x64c0cb819500e2 0x29f43b28ac70f52) (w 0x288a53ec7cd0bf6 0x1be437684e30672 0x1ef43e087b5154a 0x1e8428d851911aa))) (q (q (w 0x17ec3e68ca114fa 0x288e0cc8193032a 0x168c3e0849f116d 0x127c5d348b7832a) (w 0x2ffa45bc8b70b6e 0x16dc2de858f0b26 0x22dc3de851b0382 0x1ee456387a90222)) (q (w 0x2b343da4a7d9446 0x25942174a7d94fa 0x17422b88ce92cb 0x41c37f898106ea) (w 0x22dc552835107d6 0x146c28c87bd0f82 0x1ed451187b9032a 0x22de53e876515d6)))) (q (q (q (w 0x22dc467c4570b79 0x2b9a45bca7d0eca 0x1e8434186591616 0x2a3c44648b7916e) (w 0x22de56387a9116e 0x1f32511c27d0641 0x2c9c3d048b7916e 0x22de2fc88b694fb)) (q (w 0x1f325d3c27d0635 0x2ad427e48b7916e 0x2ffe496857a956b 0x2c8a650c6810be1) (w 0x1f0403885570d4a 0x65428d85150f42 0x125c51446a58332 0x1bf435d873d1876))) (q (q (w 0x31dc27e8bad0552 0x1d942ab80fd14fe 0x244c28a86a50f82 0x6640ca840516de) (w 0x16ec45b87d10b82 0x3262154c5a50892 0x1a9647b8a2b0b46 0x14dc35286eb09c1)) (q (w 0x3272352c1990326 0x29b43c146bb8bfa 0x1c0432b8c970e8e 0x14543d087c11916) (w 0x17f43e381910a36 0x64615487b50d76 0x1f440c886a50f79 0x17f415487b5116e)))))) (q (q (q (q (q (w 0x22346188ae68323 0x1c0434386570d4b 0x1e0e65187648e8f 0x323a3e3c659164d) (w 0x19fc34186ed0dfa 0x56a446c1990326 0x4443b2810708ae 0x1ea40cb819505a6)) (q (w 0x2b9e15487b5158e 0x83432a8c910ca5 0x6544468ae700ba 0x22dc3e881990326) (w 0x322a446c2a90f6a 0x1ef43e0853714aa 0x22343d0851b0a32 0x22dc3e881990326))) (q (q (w 0x2c52446c2a90f6a 0x166c2e0891308e2 0x1f042aa85a3176e 0x1ed41f58c8b0ae6) (w 0x6443dc888d0552 0x1c2c37588f709ba 0x66429b84e10dda 0x295645b87d10326)) (q (w 0x2b9e0cb81951945 0x17bc5148c030f81 0x6640ca8a7896df 0x168c1b2878294f3) (w 0x1a1c37d8a790f82 0x65c0ca87410e76 0xaa43da8ac70f52 0x127c2f74783911a)))) (q (q (q (w 0x1e0c563c5c1111b 0xaa43da81910f72 0x155c154c8b70fa2 0x2f2452a87bc8f07) (w 0xaa42aa87830f82 0x6463e681910f72 0x2c1a154c07d02b9 0xb4a3c1c7bd0a6e)) (q (w 0xf4c35748b79702 0x257a5c0c50b14ab 0x127c3de8b6f07d6 0x122c19c87b909c6) (w 0x64c20e841f08e2 0x187c5b74c778332 0x15ca30fc913097e 0x2f243878c8f8aaa))) (q (q (w 0x2f645b787c10e7a 0x127c30f85d5160e 0x31dc22987b907d6 0x64c15d82b701be) (w 0x1acc1ff86ed11da 0x65c0cc81910f4a 0x31de28d878296df 0x2dbe2e08b6f0f99)) (q (w 0x1f02648c3a909dd 0x107253cc5a314f2 0x244c38a847107fe 0x1e0c37580f70b82) (w 0xd9464587c10a2a 0x1be40cc819714f2 0x1e0e3e6845716de 0x1a3c1838111120d))))) (q (q (q (q (w 0x157423984750cca 0x127c563861f10ea 0x88c11081950b82 0x1afc33f87c50f5a) (w 0xfac3c187650e72 0x29e42dd84530f72 0x8863e68b6f0df2 0x322c3e0851914f9)) (q (w 0x19543c187650442 0x8863e68b6f0df2 0x16f2111c2ab05b9 0x186c15b461f88b2) (w 0xedc12b85508f07 0x1f1624f84be8f5b 0x1f423e3c7c70ced 0x179a489c221193e))) (q (q (w 0xd444be4a798926 0x1ea43e08765093e 0x16f42d385a308ae 0x6443d281950b6e) (w 0x1f442fc89130f72 0x165c21049138442 0x37c249886d12fb 0x2e7253ec3390a6a)) (q (w 0x8843e88b6f88ae 0x29f42714c978b4e 0x186c37682bb160e 0x1f0455287010df2) (w 0x65428d85190f7a 0x1e940cc8193032e 0x244c11087d10322 0x138429a89f28e03)))) (q (q (q (w 0x1f0428a87bd14fb 0x194c37688f71916 0x1e842fc8b270caa 0x1f440cc81930e02) (w 0x325c3b289130442 0x17406f8154960f 0xb4c59182bb020e 0x65434386570c36)) (q (w 0x6443d28193032e 0x1c043d08b070f52 0x1644633415588ae 0x2c8e11087d10bf2) (w 0x19dc44286590d49 0x107c06f82bb0ce2 0x1bd427183391646 0x64c0cb845702aa))) (q (q (w 0x1c043d085f90332 0x8843e88b070f52 0x29f20aac1910f4a 0x1d94573867f0dda) (w 0x17e40cc819302aa 0x8843e88b070f52 0x1f043a38c8a82ab 0x17e40aa87bd0a2a)) (q (w 0x2c1c3d487010f42 0x55611087d11226 0x1f32110c3cb09a5 0x2e6c593415582aa) (w 0x122c3dc83eb00e2 0x37c20f841d0672 0x5543da8449080a 0x1e940c981970576))))))) (q (q (q (q (q (q (w 0x1ed20c8c7c70322 0x301a0cbc155140a 0x31dc27187d10672 0x155c27e86f90dda) (w 0x146c28c87bd0f82 0x6540c887a1032e 0x112420281990326 0x81a0aac1550f6a)) (q (w 0x5560aa876501ee 0x36c0b585d10b41 0x285451440db93b6 0x64e2388bf48323) (w 0x1dba0aac1550f99 0xcbc3584195864e 0x66619786aa832f 0x1362103c32f0d59))) (q (q (w 0xedc62e4327865e 0x1a962028c1889b3 0x3182355c5a3176d 0x168c5f746ad874e) (w 0x1c062d68be88d63 0x18a23a3c0111745 0xe45d646298a4a 0x1dbe2d58a628ecb)) (q (w 0xf0a2a2c23d0a89 0x2404443c3894a 0xe041fd4087810e 0x163c288408987fa) (w 0xf841e143fb8a1a 0xff60688a368787 0x17ac4e385971821 0x143608184930bce)))) (q (q (q (w 0x165c210803b1311 0x40c2f389c70bd6 0x1eb40bd45118926 0x25023d2c5eb0f43) (w 0x97c17480cb008a 0xb4c10482bb056e 0x1a1c32b861b12b6 0x1ea60aa81db0536)) (q (w 0x1ea4104823f056d 0x76c14d86570c36 0x99c46582088f53 0x39e56f81db01ce) (w 0x9c02280cb0c19 0x221415d84e305a6 0x195432988ed0dda 0x135c164847f0536))) (q (q (w 0x1160aa81db0356 0xa6c30d801f0f51 0x138a00fc2c908fe 0x7e00f86f506d6) (w 0x14043338045041a 0xa6c07384d703b6 0x55456f85270356 0x2b7c293801e808b)) (q (w 0x135c0ed8501041a 0x39e0da82ba803f 0x7760ee80610419 0x241a1b5c3af0bd5) (w 0x10c23d4c88510fe 0x1ed61a884030216 0x1ee615d8c1309c5 0xb3a3dec51b0431))))) (q (q (q (q (w 0x13f23e0c2e905d6 0x13ac1a447c792b2 0x14dc4b944eb8076 0xd4427d47cd87d6) (w 0x52a3e8c4d709f7 0x214c4f648cb8222 0x244e085842e920f 0x14dc4bc8a3b0dad)) (q (w 0x25661a884309283 0x161419d853909bd 0x2a945ad82d292e7 0x44c15182d2938f) (w 0x28de2cf8b5493db 0x5400780190035 0x884266475d8eba 0x974132857a8443))) (q (q (w 0x29f62c08bce94c7 0x1c6256fc44718e5 0x90c3144ae78dda 0x28a2314c5730af6) (w 0x13c21e48b39166 0x14ec4694b078096 0x55427184e1073e 0x171c25185ee873f)) (q (w 0x128c25288d29647 0x166c2104b2782aa 0xef60aa83bc9737 0x1c8a524c1551491) (w 0x554567472382aa 0x18060aa8600959f 0x183a302c1550c09 0x5544c6460f82aa)))) (q (q (q (w 0x18360aa860c931b 0x19a2333c1550ccd 0x554331466982aa 0x182e0aa860a8cc7) (w 0x892311c1550c45 0x5543ed422582aa 0x45e0aa81168fb7 0x1a469c15511a5)) (q (w 0x55456a400782aa 0x2e8e0aa8bd095ab 0x1c7a5d6c1551859 0x554323471f82aa) (w 0x191e28d8c4c82ab 0x2ede3bf844b107d 0x2edc22484570ee5 0x16ec2d1880c976f))) (q (q (w 0xcec26f4bcf989a 0x3cc4174bd191a6 0x193c0f14be981d2 0xd542804bef8c1a) (w 0x304644a82e0980f 0x306641b81ab0fb9 0x15ea480c3eb1201 0x543834c2d87d6)) (q (w 0x31764248019001e 0x256a630c60f06fd 0x77c2b183051942 0xdae1d6836a83bf) (w 0x8621d6c1ab0575 0x5ea2b1c21d005a 0x6744d24c7784ae 0x197c3658476934b)))))) (q (q (q (q (q (w 0x325e12883209917 0x326624e8499137d 0xbda63ac5ab18e9 0x297a17bc5950b3a) (w 0x40c1634c9f83a6 0x144c22486ae9947 0x8b40e7800903ee 0x168c29882330a5e)) (q (w 0x58c62e4ca5871a 0x328a654cc81194f 0x16e428c8b57194a 0xc6411685b71796) (w 0x4441684ca58b46 0xc3c3cd4cab8536 0x2072657c811195b 0xfac29b80710356))) (q (q (w 0x219c48385190fce 0x2f2c4b88c8118ba 0x9f46338a2b0bca 0xe441c683870a66) (w 0x1ff42d183190a5a 0x14cc2f2481d994a 0x327c50e4ca58a5a 0x32c6298852f130e)) (q (w 0x1aba659c48b0999 0x6ac1084cb5809e 0x2fec2cf8a7e996f 0x29fe07e8bab0582) (w 0x14bc28580590a11 0xd8c61f4bfb8a62 0x32e63578512987f 0x271a40ec81d10c5)))) (q (q (q (w 0x244414c881103b6 0x241c0df87e7121e 0xe341c383910396 0xc5a4e3c0f9058e) (w 0x271c5a081230252 0x29dc07c8153020e 0xe341c382370466 0x115c43140f98722)) (q (w 0xb0406c8692938f 0x3e407a8bab02ae 0x3e640e885b138e 0x29de0ad80d102b9) (w 0x256c65dc67d041d 0x17410a87e703b6 0x32ec168421584fa 0xc5a65ec29b03b6))) (q (q (w 0x56c53b8693023e 0x8dc11982c9042a 0x1ff440e885b0602 0xc6443185bd01f2) (w 0x46c0928692862f 0xc5c46b8810997f 0x2fe418bc31910c6 0x85610a89229983)) (q (w 0x574429803909ed 0x82402e81a30356 0x1a0c32c8215197a 0x33043f381db05a2) (w 0x41c65688110536 0x14b413e831714ca 0x1ff440e885b0602 0x76c4ad403981f2))))) (q (q (q (q (w 0x8562ab8c2c81f3 0x225a01cc9c70071 0x271e45183178b82 0x9f4481c5571205) (w 0x219c40e885b0602 0x32aa656c319194a 0x20f42e085571942 0x204446285a50ffa)) (q (w 0x146c17984f10b6e 0x14c429682370466 0xe4401c8c810602 0x207442d8387071a) (w 0x214c18c8ca510ce 0x2d02462c863195a 0x221416a8111159a 0xe1c0ed8a1d0ca6))) (q (q (w 0x32bc1808391071a 0x320443188c50fce 0xc6440e885b0072 0xe441c6838704fa) (w 0x207609a879a8073 0xb7440848c59682 0x1a4a650c1d303b6 0x1a4e53b815b024e)) (q (w 0x104c65f82b10b41 0x29dc0ad80fd01f6 0x16cc2d7877d02ba 0x13c427a8863143a) (w 0x82410781a300ba 0x14c429682370a66 0x3ec65f42378fce 0x1c42d9877d02ba)))) (q (q (q (w 0x32b602e87e70a3e 0xec65f80711901 0xe341c38cad09e2 0x13e4298852d0722) (w 0x1f9c0ed881105b6 0xdc65f4cad83a6 0x1c42d9877d02ba 0x32b427784f50a3e)) (q (w 0x13e4298852d00ba 0x1f9c0ed881105b6 0x127c4624cad83a6 0x31741f5855711fe) (w 0x147c2fc85fd10ce 0xe441c6838704fa 0x8440d184f109f2 0x76c40882db195a))) (q (q (w 0x14b413e823703a6 0x1f9c42980390a62 0x17f410a8c5c846f 0x8dc32b871310c6) (w 0xe441c6838704fa 0x30ec2028c2a842b 0x329443342378b4a 0x30ae01c831e918b)) (q (w 0x30aa656c53f11a5 0x3ec3494215842a 0xd2c57e469382ba 0x16b41528ca0995f) (w 0xc0c12480449943 0x23b414d80f9056e 0x138432988f7110a 0x135c0d586550dda)))))))) (q (q (q (q (q (q (q (w 0x32962fc8ca4997b 0x32fe652853710cd 0x2f1e16e8bc705bd 0x19543768cbf09c1) (w 0x1f9c0d5886309ae 0x207416d4cbf842a 0x8240e981db1022 0xe413e81ab197e)) (q (w 0xe445a087e7042a 0x204240ec387071a 0x219a650c1db1942 0x32a265fc5f9149a) (w 0x328465f8aeb11aa 0xe341c88b4109ba 0x20743fe4ca1870e 0x1f9c01c827d1942))) (q (q (w 0x2b2240ec863042a 0x127c4fb4ca18b26 0xe1c2fe8c5d0a6e 0x219a654c391071a) (w 0x196457b4cbf994a 0x32a418f4cc18cee 0x9f44318ca510ce 0xe610a881d0072)) (q (w 0x218a10accbd0411 0x234a40ec867194a 0x138412282e908be 0x1bdc2ac82630bae) (w 0x135c526853706b6 0x32a62e088270a46 0x20f465ec35106dd 0x146c2778a050672)))) (q (q (q (w 0x241a661c5310a5a 0x24cc2f88cc31952 0x1bb444588f71146 0x15ec38587090e1a) (w 0xe341c383ef11fe 0x1d742e085570722 0x218c1c38391071a 0x207401c829504fa)) (q (w 0x195c4998cb08073 0xfac2be87130e1a 0x14dc2dc85fd18ba 0x168c13e8b9d10ce) (w 0xe1c1c88515120e 0x216c28c87e7071a 0x16cc615475d8072 0x248415b475d8eba))) (q (q (w 0x20760d5829b0422 0x21242fe844d0b79 0x14245fd86ab0d5e 0x14c41c6852f0eba) (w 0x1d7601c885b0b46 0x10ca490c1110f51 0x1ac1074bfb8222 0x32a60388a849857)) (q (w 0xe44640875d10c5 0x31723aec387071a 0x16e2658cc2f0d56 0x30940ae4cc588b2) (w 0x11c422b80f70846 0x241c29b85c1111e 0x331e1c683870722 0x31741f5849f197e))))) (q (q (q (q (w 0x168c65885151852 0xe341c3852f10c6 0xe442d85310722 0x48c4eb4cbf8eba) (w 0xfac66384970f36 0x2e744338c2918ba 0x14bc658851508a2 0x2d042d4875d0a62)) (q (w 0x216c1c3838d0722 0xe665f88630072 0x1d762788c7d09dd 0x8b6298852d045a) (w 0x1aca296c4030d65 0x44c217479b8332 0x30a622686ae93af 0x10fa56fc40515bd))) (q (q (w 0x9242704c7d91fa 0x4d416d4cb1848a 0x5e40188176997f 0x76c0d582149993) (w 0x1e0e3c18740842b 0x1c025c1c3011705 0x7e60fd81f900b2 0x7e2620c0591881)) (q (w 0x23e402241f98892 0xbec17c81ab17d6 0x214c022c5370e92 0x8b63f387fd045a) (w 0x2b1c39d86c11789 0x20f42ab849f0222 0x1aac42d85b70b4a 0x1df4462852f0a62)))) (q (q (q (w 0x327442448c5919e 0xbcc40848c5918a 0x32841b248c5918a 0xd241f58cc291f3) (w 0x20425e2c38717f2 0x107c5e28c7b045a 0x115c47c859101ee 0x2b1c39d893306ca)) (q (w 0x17e443385dd107a 0x2124355885b0aae 0x2314298852f0bfa 0xfac455422d8efa) (w 0xd440a284328bbb 0x24cc39f88bb07d6 0x155c563873b0d82 0x8b424f85f910ce))) (q (q (w 0x14c429786ab10b6 0x51646285fd1092 0x5160a28a051079 0x13ea116c59118a5) (w 0x22cc36a857f11ee 0x127c2ab83eb0986 0x2316306864e8a5f 0x24cc5d1833f06ed)) (q (w 0x1c9c396887f0786 0xc9247cc8270a46 0x127c66340398072 0x107a5e2c3eb09ba) (w 0x101407b8693184a 0x13741c38bc5107a 0x1072349cca510ce 0x2f1608182c10b3e)))))) (q (q (q (q (q (w 0x234c1e1834d1231 0x2f143fe82fb05f2 0x11cc23a88f90dee 0x127c4fc888f08e2) (w 0xfac29b88270a46 0x10ea47cc0710b82 0x28ec24b86a11066 0x24661f58537111e)) (q (w 0x2fd45e2c3490835 0x6ac202891908e2 0x23e441e81630ffa 0x16cc2e086930efa) (w 0xe1c28c87e70072 0x13746528867028a 0x14dc1f58bd8870f 0x2e12349c5c1093e))) (q (q (w 0x1ff629b877d87d6 0x16e434984491079 0xe1c42d8ca510ce 0x2fac10084fc91f3) (w 0x8da100c6ed0df6 0xe341f58bd9092e 0x246629b85c110b6 0x1cbc47b86ef12d1)) (q (w 0x25a626b87270e5a 0x16cc34989191079 0x5141c3885b11f2 0xe21c3cca510ce) (w 0xe1e1c388490bfa 0x1baa349c35115f9 0x1bfa47ccbeb138e 0xf845d646a78d4e)))) (q (q (q (w 0x15d418b8b23047a 0x1cf41ad8beb0ae6 0x23dc37e86ed0e12 0x14dc2ab87d10df2) (w 0x216c408883d09ae 0xe1c2d185a70b4a 0x329443388270a46 0x1cf45888316870f)) (q (w 0x161427d45238dfa 0x1cec36086fb10d6 0xb4a413c49f158e 0x20a60ed85031052) (w 0x20a4408830f197d 0x1d0439d86870df6 0x125c25b82991452 0x10140fc82370b42))) (q (q (w 0xe441c682330a66 0x16bc28d87e70a62 0x209c41e85c10b66 0xe42fe88490aae) (w 0xe1c429851510b6 0xe60a28ca510ce 0x199c1808b5d1275 0x1f120a2c2f90636)) (q (w 0x3dc0ab41f987d6 0x14ec29c88d28467 0x226c44e8770870f 0xe464988a28871b) (w 0x1cec2c286fb09f5 0xd442ab8a290722 0x14c6039815a8723 0xada299c33914cd))))) (q (q (q (q (w 0x4f44bc47718356 0x1f9e5ad8502827b 0x3232408c05306cd 0x198a41ec4d70356) (w 0x127c5fd484995aa 0x216e0708c6090a7 0x17ba433c29d056d 0x132a44ec4a10ac2)) (q (w 0x10b248cc4ad088e 0x24c61a884010946 0x1024156812b0d79 0xddc1ce84c48d7b) (w 0x74c16e43e587ca 0x1906320818e938f 0xdda301c1db0c05 0xfac25f4a6780e2))) (q (q (w 0x198c0ec898c96b7 0x170c22f85d697f7 0x130c23983e2984b 0x43c30744c18982) (w 0x1944c64c538216 0x32360ed82d498f7 0x32762e282f90bb1 0x157c3314ca191a6)) (q (w 0x32fe2e08a28994b 0x330e2bd82430ae5 0x192a663c3a10ae5 0xe642b94ccb8c46) (w 0xe44314ccd8bae 0x218e66581e28073 0x2f92667c02f0845 0x4042834cd18bf6)))) (q (q (q (w 0x33562bf84fc99a7 0xbfa66bc5571452 0x13f217fc60b0d16 0x15f2345c26304ce) (w 0x112c11942498492 0x184087814a99b3 0x84412e81e499b7 0x1ac1084cdd841a)) (q (w 0x33860b4818299bf 0x338e1bf83530c1d 0xb7a395c72b0cc5 0x2cee2c685bf1676) (w 0x3396050807300b5 0x339e29585290e29 0x17cc1e085c706fd 0xc3c18f45c78bea))) (q (q (w 0x2ca61818b2899d3 0x6ac14d81a50c89 0x33ae050805a8c8b 0x33b62e482e90be5) (w 0x9fc10782650aed 0x33be33581968aef 0x198a678c34d06a2 0x219a679c28304fe)) (q (w 0x19440f2486785f2 0x19461a6835106fe 0xb7267ac5830bad 0x140a67bc19f033a) (w 0x44c3814cf983b6 0x33ee2a581cc8e07 0x22ba11cc0390471 0xe44a548af8072))))))) (q (q (q (q (q (q (w 0x1c5e01c87169297 0x23aa494c0391251 0xe453648eb8072 0x2ace01c8ab294db) (w 0x2892007c039001d 0xe44154a258072 0x238e01c88e29057 0x52569c03915a5)) (q (w 0xe400c40158072 0x2d6601c8b588033 0x2f525eec03917b9 0xe44644bd58072) (w 0x2b9601c8ae49193 0x269262ac03918a9 0xe641b740398072 0x33f61508714934b))) (q (q (w 0x10c2165c2cb0e29 0x1b7a67fc11506a6 0x171467e4d018232 0x340e007871099fb) (w 0xbf2682c13105b5 0x5437342fd8c16 0xbf2683c00f0032 0x546814d098b8a)) (q (w 0x17c1ba4d038032 0x22bc464831a80bf 0x3c00c86d09a17 0xc7c18488c89a1b) (w 0x160c15b4d0f864a 0xb0a688c5db0b07 0x1392689c19f0336 0x4ec1704d158a6e)))) (q (q (q (w 0x5a411c413b833a 0x5ec0bb80911a2f 0xc5418982389a33 0x343600a8d0c9a37) (w 0x15ea68ec3090471 0x98c0f14d1f8ab6 0x27b64f687031a43 0x342a691c1eb1819)) (q (w 0x167416e4d0b82d2 0xc3c2d581eb0ea2 0x349e68581769a4b 0xc6c1da82950139) (w 0x342c4578d2702e6 0x342e2fd8d0e876b 0xc7c192828f115d 0x34761868d1c9a4f))) (q (q (w 0x34a609581310e0d 0xada695c55f0be1 0x264c11c4247848e 0x157c2ba49939a36) (w 0x34b61808ba68aeb 0x34be098812b105d 0x14645c0cb810a1d 0x34ce522850a9a63)) (q (w 0x34d627b84d90079 0x140a69bc02714e5 0x155c18b8d39942a 0x34f665a821c9a77) (w 0x22543a882771489 0xb842ce82db0a32 0x14644b84d3f8b4e 0x17bc60187f89a83))))) (q (q (q (q (w 0x1b43af4c039452 0x46408f882e9a87 0x21cc1e283b49a8b 0xfcc1fa8724878b) (w 0x2f5e5eb8bec90e7 0x1d7a6a3c4af0e49 0x1d45824d498316 0xf0c1a68be2960b)) (q (w 0x29662ab8a589a97 0x1b926a6c54b0471 0x1dc5d24d4f8232 0x26f64de8984974b) (w 0x354636981190f29 0x14646a9c5fd12e1 0x15d652585749aab 0x2faa62fc5a318bd))) (q (q (w 0x6e411c4d578dd6 0x356616082c7054e 0x32b2582c2911609 0x9f45ef4cad8a7a) (w 0x35762fc8d409ab7 0x17c26afca6d0e99 0x2d3c0a6426584ca 0x35864e78374969f)) (q (w 0x1e7c680c11f1a01 0x35962aa83fa9ac7 0x2f4a69fc1eb1a7d 0x34c21abc4a506ae) (w 0x163c2794d6783d6 0x353e08f8d4e9ad3 0xcca6b5c1a317d5 0x9a40fe4a439486)))) (q (q (q (w 0x2f8a0fec21f0436 0x86e2ab83511442 0x2ef2134c51b0b75 0x1a225dec5730672) (w 0xe441a8886b0afe 0x62c1f884c48d13 0x232418c822290d7 0x2f8e2d38d668447)) (q (w 0x56c53b81250da5 0x5d60b5817494ef 0x33126b3c51b0b6d 0x193464c4cc58b4e) (w 0x35b62b181d09933 0x16f2698c5a31a61 0x356c3a74d6f8a36 0x35961a58d649ae3))) (q (q (w 0x15ca6b9c3f10af5 0x127c42546a38d46 0xa2c4714d758bf6 0x35e612282fe9aef) (w 0x15ca6bdca451791 0x13426bec3c30e12 0x155c34444d188b2 0x224e44986aa8d13)) (q (w 0x19126bfc8f7003d 0x9ac47146458352 0x1e92135c325063e 0xd4c4f54d818a2a) (w 0xcc0b94d8383b2 0x361e02986ae9b0b 0x16dc4b885a71019 0x203428a880a92e3)))))) (q (q (q (q (q (w 0x362e18787929b13 0x1bd437586571afd 0x35fe26b81ab09c2 0x30b26c6ca5516ed) (w 0x62c4ca4d8f8e1e 0x21bc0c58c9a932b 0x1e5264dc18b1316 0x36463df875714da)) (q (w 0x78e0f181b11995 0x3374108864d19e5 0x238643f88e09997 0x364e16e898f178d) (w 0x1c626cac16710ed 0x191415d471991ea 0x365e4e4814a91eb 0x8e26ccc8af0f39))) (q (q (w 0x7644b24d9b8152 0x33a43ce4d9d822a 0x258a6d0c8131b3f 0x33ec27949638a6a) (w 0x1542874cfb89de 0x36961558c0c9b47 0x23ce47988c90439 0x82a6d3c74119ad)) (q (w 0xc6c16d827d03a6 0x23dc4518cd68417 0x34ce699850e99af 0xc82570c30b15c1) (w 0xc3c67b4d779aee 0x36a64e482bc99ef 0xc7a605c4af1815 0x30426d5c1c71a3a)))) (q (q (q (w 0x26c3924c118b56 0x26e0bb817b02d6 0x13c20b0c63702c1 0x359231bc75d049a) (w 0x155445c4d6583a6 0x36b62e58d0c9173 0x224a6d7c25702e5 0x179a449c5950b7e)) (q (w 0x1cd45904dad9b5a 0x4840ad4735964a 0x35362e68d4c9b63 0x15542ab8bc90ef1) (w 0x178c2ca875c9b67 0x3e434088e69b6b 0x155c5e4880c91cf 0x1840a64db78aaa))) (q (q (w 0x79646281e49b73 0x35362f38d4d0bd5 0x142c28481f50d5d 0x152c2f54dbb8ad6) (w 0x59623181649b7b 0xf841e1855d14a1 0x294619c8cfa88c7 0xee24c1c98314e5)) (q (w 0x69415b4cfb8126 0x3ce07989d89b7f 0x32e24ecc1151b05 0x2a605680a904f2) (w 0x8da056c1211a9d 0x16b463e42378892 0x4ee0cf813a98fb 0x33c265ccd131ab1))))) (q (q (q (q (w 0x1494656432f865e 0xe1e2928386995b 0x2cea054c2730151 0x144f64b3b8b32) (w 0x33c61f08d4a93db 0x194200fc1ab003d 0xcac2e3465186a6 0xe7e590839e8b8f)) (q (w 0x13b45fe80091311 0x16642f4859f0842 0x40c16384930582 0x139c5fa834897fb) (w 0x164420d83af0b7a 0x163424485e308a6 0x14422f1c5f71456 0x14a4197450d8a1a))) (q (q (w 0x14461958650865f 0x232a2e3cb250b8d 0x9bc11c465180e2 0x344e1e485089197) (w 0x352e2e5847d0bcd 0x7e47b8659003d 0x353e2c6859905c9 0x264a6a3c4a91a8d)) (q (w 0x18aa54bcd1b152e 0x6a415d4d839406 0x2f5c2c389ea9b83 0x76c51f4bd78222) (w 0x260c1084a3f86a2 0x370e1f984ce9307 0x1c926e2cd47099d 0x1c3c3414dc787e6)))) (q (q (q (w 0x372e43e817a9b93 0x373623e84a90999 0x373e2c7859d05bd 0x27c603881ab13e1) (w 0x1c6647686ed0e31 0xa7c0858b350575 0x3746087842e966b 0x31ba573c8ed15cd)) (q (w 0x37344834dd38bee 0x134c11087950d5a 0x375e2e585e69bab 0x132a5edc59717b5) (w 0x10244744dd987e6 0xcfc4624ddb81de 0x52c5398cdd0216 0x18b432a86a119b6))) (q (q (w 0x1b8447248c580e2 0x1c41f5814f0c6a 0x21b45ed895c91cb 0x2b44462495d8b0e) (w 0xfac24987190d42 0x62c2fc8d910356 0x20ac3a648e591ca 0xfac24f8b6d0316)) (q (w 0x1e9c3f685f900e2 0x9aa472c4f911ca 0x178c568c7bb0926 0x23942e98bdb915a) (w 0x3646437814891cb 0x1b46eec82b0e95 0x109430c87a316da 0x377c0c58ddc9bbf)))))))))) (q (q (q (q (q (q (w 0x17e42f187df07d6 0x2bca6eec7a30fae 0x2446dd8b1b0c6e 0x18de26d82270a96) (w 0x2394579c51513a9 0x33a43b148e59bba 0x2396472876d0bf2 0x2db603883eb16d9)) (q (w 0x36ee24f877f0fd2 0x179c19085cd01d9 0x62c3ce830f0926 0x25726ddc77f1b76) (w 0x1bb457382bb0a6a 0x6ac22d88c511da 0x20b427c842510aa 0x231624984b90efe))) (q (q (w 0xd1c4d180370845 0x7d431b850a92bb 0x2574697882f0e2e 0x376c26d84930b56) (w 0x167c273841a8c6f 0x7d46a782e50bd2 0x18dc6698d2f105e 0x124c462845b1bb6)) (q (w 0x326c3af879d061e 0x109425c8dbb1aea 0x16ac3f4877f0ffe 0x215231bc8e51026) (w 0xa3447148c58e32 0x15c44b74dbb8642 0x19dc19f86f106ee 0xa7432582bb0c0a)))) (q (q (q (w 0x8446658cdd0216 0x19543508cdb0296 0x215446281ab0c5a 0x2316038882d10c2) (w 0x371428983c90e49 0x15240f8826f0b96 0x33446a683210bce 0x16ac3e7879d061e)) (q (w 0x136c42585fb0912 0x122440984f9118a 0x1fa431b884b0bf6 0x9be47287ff0efe) (w 0xd0231bc49f1675 0x100446948c5873a 0x2cee0f8823891cb 0x336e047810102f5))) (q (q (w 0x3126eec0a70311 0x377e05381890796 0x12246f0c5fb04d5 0x379628c82f29bc7) (w 0x14645f180570ea1 0x379e1f3857297c7 0x37926b0cd610c61 0x2ccc10b4de58bf2)) (q (w 0x321422d841f005e 0x34bc2cf82ab1192 0xc3c55e82dd0256 0x1f3c0f585ab11ba) (w 0x379446ec4250f3a 0x2cce6f287cf1a16 0x9bc5998d5d1025 0x136c0e189a284df))))) (q (q (q (q (w 0xcdc19987509667 0xcec1f383a2990b 0x14e46f343a38a72 0x237a685cb2306fe) (w 0x237e0da80e7067e 0x1f6c2008973137d 0x127c1e18de5885e 0xe941a44de990fe)) (q (w 0x4ee67b813a9bd7 0x303267bc29d0571 0x155418085130b3a 0x10cc45f88790696) (w 0x16ac43f88a3085e 0x155452f842c9bdb 0x2fba52fc5f510f2 0x359445f4def8806))) (q (q (w 0x37c642987a91acb 0x37ba505c0ef1415 0x320c3d4842f060a 0x444164847f10fe) (w 0x15c029846c9bdf 0x21fc4518df09be7 0x31a6f8c49f0222 0x172c12b854f1b8e)) (q (w 0x36ec5f285e7115e 0x95e24487cf0bf6 0x1e722a7c6871695 0x1743af829504ae) (w 0x52c03681110296 0x95e2fd8d410222 0x221465583011aed 0x12243e782570c56)))) (q (q (q (w 0x61a12bc5fb1a82 0xf341e5827b1a2e 0x345e3848c8e9697 0x3140498b4b07ed) (w 0x2c1405088af017a 0x282c14a882f03da 0x1d7c3ce849319b6 0x52c0a4805d0316)) (q (w 0x95c42587cf0222 0x21540738dee960b 0x1ea44298517008e 0x18ac476887f1be2) (w 0x212c24f8b050c5a 0xa6c0ff811109f2 0x95e1378d5d04ae 0x95e12b8d5d0ffd))) (q (q (w 0x378a582c6330ca1 0x100c47a4d418f9e 0x11fc24f8303085e 0xa6c16981d90592) (w 0x221443f8cab11eb 0x444316862b11da 0x3504425865110c2 0x35de13782570fd2)) (q (w 0x134c11083f51b59 0x1b43a584530912 0x36b6088814b0ca2 0x134c11086ad1a19) (w 0x1e1c22984891b9a 0x1c646ea4dc78bf2 0x17e42298489183e 0x95c3168d771b8e)))))) (w 0x17e412b826f1b5a 0xdad9aee 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,32039854985043496312889349),(3,2435204416456364179460),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,128463605808585524549951529),(28,1040433780048076967),(34,4612149944718035689513),(47,1477224662940393479),(67,92369178460297),(68,15034097808),(77,9150575965739267907732),(79,29319919505397767626555414),(84,74357461319992923332534415),(86,716156463525953590),(87,113260906021007),(91,1121523314164293729),(102,155037179535383),(103,124824616366432827151122451),(109,623996137076612135549507199131),(110,118209647992979),(115,11363649242107861958661),(118,136351925542928),(121,120956547899525),(124,11437445230550093045801),(139,25994340335139282386731012),(157,1108003168359571608),(158,3579082699059235029000),(162,131710254885193724396592478924178396604193934647066662),(170,28317776298909169624835092882556359134184931999748),(172,972885831676248197),(176,216057927393298),(177,8412530502476195242009),(178,155037515333659),(182,9224227823600260079763),(184,8154397726069541183630),(186,990912325216272524),(200,197370525311070),(201,118761349750877),(202,548888),(203,222108194734179),(204,218259904036963),(219,10773348923201055662084),(226,1261025489527685127),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(238,10920936384940078211079),(239,549495783079452719),(241,17614340000011127101951973209923690502),(242,252559717282696764445979361284),(251,819750800968704134),(252,193520556802135),(253,1035923583082487942),(254,70126183859670450447646854),(256,8539926918379562255679575762018345),(259,224307217989731),(261,89467521238471766490513416),(266,3800484172986658979881),(269,463918595743858696),(272,1153045214430691535),(273,77682560532580239504883874),(274,1806001728584532012),(278,139104798572697),(281,14496768150),(283,1121522765952377038),(284,102266259734690),(291,11363685274753373192237),(292,1657368647431487533),(293,128452353101016640017170444),(299,626467481986074222374982721556),(306,1720442132025958439),(308,1121531562515169449),(309,140754468700322),(311,76473081297118850762326036),(340,972870438513442949),(344,837769598330101906),(357,124826092322162295106363431),(364,1711436585126035516),(365,104465886920854),(369,2892073),(375,126035017979635242799349786),(376,138555311210687),(377,140754200363191),(379,124807321968794),(382,3910984495093021786156),(383,4575269945379467411500),(395,210015110357054),(403,213861857525859),(404,138553766576195),(407,3689794720588882346055),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(416,1459221259950268420),(420,125358017388676),(427,4058747620859629395990),(429,1603350193599430733),(434,136905708339353),(435,126457663250566),(437,140754468577477),(447,15053020595190753755202),(449,923326993851793540),(451,32946955232168386186657838),(452,932334193106534532),(454,14130629346659406372886),(455,986377388634980484),(456,67077122277463),(457,119860593524899),(463,7220787912409933663549492291813412),(465,1932099771653791756),(470,11363649242107862130708),(474,6346441158764224741508),(478,2535563674877837207445473226784809),(481,27716673615),(482,815244452159545492),(483,128452427041132916653998094),(497,15053020599039849799746),(498,12987985061900783452168),(509,1071984270166769830),(510,9076770979995400183955),(540,69521167678161807717236870),(542,999917878962077846),(545,3121521),(561,5839118384),(562,124826092304153396034289690),(566,67707742001203571594543246),(567,9224385468831423414426),(572,37480611536681379444654146),(575,1491011),(582,1013422626436186257),(608,1010265462141159845005571407904),(616,9445854485756463677593),(620,16913375373),(629,128106796458149),(637,1612349146651181143),(643,1031445275443626117),(646,17181941941),(648,262470492369517728868474404903),(657,1616933015526547559),(662,15385134050510213890067),(663,56631359103008),(664,972861642219069575),(665,118757188673605),(674,14021128846212858257453),(675,13429788191944442740780),(679,170982246170686),(680,130307430383788),(681,138554371571884),(684,196819494387791),(689,1044931881915957381),(692,16040902830),(693,16040706222),(695,1589822349669490710),(698,1720577375983206447),(699,111232096363470263503101960),(705,1387176309222187044),(709,1909593318791725106),(739,15054263590886797008958),(744,138555311210682),(750,4612235518062315184220),(752,563003284903133216),(753,16980582625),(768,1751936540138848260),(769,10920936392636995239961),(770,1769950938648330244),(771,1481701871268839432),(772,1765445692438265902),(773,1751958533056086060),(774,1823994134176776196),(775,1842008532686258180),(776,9224412492627606724791),(777,15385147558008749203476),(778,10920927384338228887577),(779,3800452665381587591190),(780,963862685744357416),(781,3547445),(782,1126035161940942995),(783,1153058409375604889),(784,3514641),(785,1769972931565568044),(787,4058720597062372016160),(788,7464233776522707283905759834374210),(791,3449113),(793,3514649),(794,3547417),(795,14094442976435948494935),(796,3318043),(797,3350811),(800,222657547345936),(801,3350817),(802,51509734935509093791522631834990166022),(803,1121522215793647785),(806,3252519),(808,10330568524684251570196),(811,3547433),(812,3481897),(814,1950085029682266120),(815,14352044320389790793794),(816,14499618272979467206722),(817,1783483730447679532),(818,14794766178158820032578),(819,1819512527466643500),(820,1842030525603495980),(821,14942340130748496445506),(825,11400542730254677229576),(826,3121461),(829,14056905428455328612372),(830,2548009),(832,3137847),(835,3547447),(836,56631157776466),(837,1612345298024652847),(841,196819494412375),(842,1771072099553707761684),(844,3252549),(846,136354073264205),(849,180877045629008),(850,136904097587350),(851,197367706468360),(853,9187550532977523703905),(854,1153060607324987597),(855,117661570228358),(856,9224493560170953719986),(857,1878068121400131634),(858,1945622115810689074),(859,1544801748974714930),(860,3318109),(861,16712007905),(862,12282224787),(864,3449175),(866,3514711),(868,80273342496875),(872,756685010740740136),(873,1026900988382969956),(878,1932097572764778528),(879,1134987379439861884),(881,963850593599782998),(882,819735405523927094),(883,1035908187637710950),(884,684627416702812184),(886,3416421),(887,3449189),(888,3481957),(891,1711436586065633340),(893,3449191),(894,3481959),(896,972895730301067399),(897,1396163717401862163),(899,1008886589873487968),(903,3481969),(904,810728206269186100),(906,1860053722890649650),(907,1040435979809554582),(908,1032519373351505834276999733268),(909,1031448572636463213),(910,15385039458423552778281),(911,51177427936563469212387987540404125700),(912,972892978166177925),(913,51177427936563469212387987541813526534),(914,136354073264332),(916,209464347951152),(917,262474118076966323544475885574),(922,58830650851364),(923,1116993323170717828),(931,9187514495383337353363),(932,563005482785480745),(936,8560329705973257527465),(942,71335183677961894102401192),(946,118760477499525),(951,576949881743031782161245421718),(952,11363649245956354228265),(958,563009333962219612),(961,1724911646188912676),(962,86871217586308),(967,118207768879236),(973,126045163959114853190877234),(976,130307430514836),(978,1153060608130384020),(980,15237433991081509568534),(982,15906668685),(983,1153060607593480340),(985,1153060607929024660),(986,1540287703248216083),(988,30528992813381748808515604),(990,9187509969790390550692),(992,1396149423549374502),(994,1585320401323090000),(995,108210298332287599078989862),(997,1035926876180766772),(998,4612140935322240778272),(1000,1612349146651205719),(1005,119998505593084561080893444),(1011,1400679964164538406),(1016,126455917699124),(1022,563006585048932444),(1025,8560320698775277699221),(1026,950367834143244420),(1032,126457663250575),(1036,163284725137456),(1038,30527590802285351592599560),(1040,3984933591627522580497),(1042,1391671665264181284),(1043,563010433473847383),(1044,487335862005628162752420601185521883299881),(1045,140749770604689),(1047,136349240836228),(1049,1477290085694382105),(1054,13134644787066249322537),(1060,2150098843603716468584700197396484),(1065,12618009843414642122777),(1069,17614096554156082120614521895129235460),(1073,262474118076930293647676858374),(1075,1387177408666705956),(1077,1585320401322582033),(1078,16980590828),(1079,2892057),(1080,968378385771700374),(1081,1117016417277452433),(1082,210015110283326),(1083,95118830026900),(1084,210013029818430),(1085,3023205),(1086,108313439240333),(1087,3383639),(1088,2810185),(1089,1481735960290443286),(1090,3383607),(1091,2547993),(1092,18740379584583234373206036),(1093,3416445),(1094,1720442135247593559),(1095,37783433354953239219109968),(1096,37783433323428041827393568),(1097,115461677160245954446368862),(1098,1071984270166614182),(1099,210014909030462),(1100,1603350193733673028),(1101,1544786353395785750),(1102,1720442134777831503),(1103,138003475005588),(1104,1396149973036736534),(1105,3383679),(1106,3137917),(1107,9076798002144061571143),(1108,84122774044758),(1109,4612235518062315143248),(1110,141303955292256),(1111,105014904504479),(1112,1612349146651205702),(1113,4501469478079372591136),(1114,1855536379099480096),(1115,16624574878776999966588936),(1116,227065191153758),(1117,3514721),(1118,210015110414430),(1119,14094852763866106617878),(1120,123709823836308),(1121,210015110414398),(1122,1459221261091119108),(1123,16577372308),(1124,102266461036706),(1125,1076462577402609826),(1126,210563859578960),(1127,140754200363161),(1128,1107986125593821247),(1129,262470492037476332793191841836),(1130,140754200305879),(1131,140754200232119),(1132,1482899),(1133,120960977199252),(1134,74961924220775995832205399),(1135,13135468944695324999685),(1136,1860096053819924562),(1137,9445872497403173912738),(1138,2150150844642001512495154605703212),(1139,3800452651637692342313),(1140,139102718148756),(1141,105015844151461),(1142,3416373),(1143,8781695141206178586793),(1144,3449129),(1145,1044937379474096264),(1146,3813849430261146534221214675475467361233059860),(1147,3383655),(1148,4612172463818771251236),(1149,210013231210558),(1150,116010759012502),(1151,563010432869728304),(1152,495449291633442864),(1153,563006585048645680),(1154,8560329678483520290951),(1155,1026940575633997924),(1156,1044934630963486856),(1157,14094852756718811070486),(1158,1044931332160143496),(1159,12148162693),(1160,12282405012),(1161,12617996332616565071891),(1162,1391681012522254396),(1163,37783433282875301464145940),(1164,1013430876867526815),(1165,120959500714117),(1166,4612235516961863745596),(1167,1433767),(1168,15237433991081509568537),(1169,118757524570245),(1170,1540284404713799750),(1171,136903963369625),(1172,9298203974172413624516),(1173,9298226493818341236872),(1174,3023145),(1175,118761350266973),(1176,188023401308247),(1177,3449161),(1178,2892105),(1179,3579082725450534092808),(1180,3579091732649788833800),(1181,4501428926438655279142),(1182,231452566929416),(1183,3984857034282483630116),(1184,4612140935322240581664),(1185,37783433354953239219011661),(1186,4612235510914549940301),(1187,1589839396126556220),(1188,37783433305410893599178784),(1189,9298203974172413624453),(1190,1387141674270367780),(1191,11990861078954968186946),(1192,936845489248256133),(1193,100617461989524),(1194,139102919516319),(1195,8560081976655388745861),(1196,1540287703248683030),(1197,1396149973036736550),(1198,8560320698775479451781),(1199,1724931989905834064),(1200,105015642619928),(1201,1044961022798831685),(1202,28412966863738020437475350),(1203,10920927384338698674214),(1204,14056914439506230026281),(1205,12282404997),(1206,208915598712924),(1207,13134568224770857803817),(1208,1153058409374597174),(1209,195719848419405),(1210,1026920778988101686),(1211,1715905546580041766),(1212,193520556802080),(1213,140754200363223),(1214,138003474841748),(1215,936845491127328910),(1216,3514697),(1217,3578974621465345032200),(1218,1711436586065633372),(1219,1477224662940590105),(1220,130307430326404),(1221,1585320401456857105),(1222,1787965337157812228),(1223,17181302951),(1224,1333157301674344456),(1225,67102135280663800927477910),(1226,10330613552982870114321),(1227,117658348167263),(1228,1616830753696718873),(1229,1261090910939324436),(1230,14020088513049064480837),(1231,436900845599621152),(1232,12282405028),(1233,1044961022799282309),(1234,1477231810236170308),(1235,1026919679476473908),(1236,1026913082406707240),(1237,210019539697774),(1238,210014909079601),(1239,180326417088520),(1240,1477234008789426201),(1241,120958829715596),(1242,12752068753),(1243,125906363785389),(1244,3579082725450399875080),(1245,180326417088580),(1246,114861087508179586625798212),(1247,14610298737421724516418),(1248,3023201),(1249,100615985479827),(1250,138000857333908),(1251,1107989974220161063),(1252,2531609),(1253,2924873),(1254,139104933036264),(1255,3481929),(1256,2695449),(1257,1108009218291196054),(1258,139104932921575),(1259,12617996332616565317651),(1260,3210102794234831904775),(1261,1108009767241474203),(1262,92368640614409),(1263,9335097462319832473764),(1264,1139547611433074904),(1265,1441855),(1266,12282364063),(1267,1337586683192983560),(1268,1711436586065240109),(1269,26297162157928486757777430),(1270,93702598165064096694992915),(1271,1265540635704983572),(1272,30527332525343723378384916),(1273,17181941996),(1274,1396146124611698710),(1275,563009333962194992),(1276,549498534475718697),(1277,1540278906014556182),(1278,1261030437799796758),(1279,10330415389651463372805),(1280,10920927384338228887560),(1281,1860016886029533206),(1282,16712007895),(1283,1044961022799618212),(1284,117661570228391),(1285,14765252755),(1286,936845489248256009),(1287,120960775782469),(1288,1661854653530554376),(1289,118761685811348),(1290,3137895),(1291,9187334333253817720985),(1292,1603340847750209572),(1293,125356876406952),(1294,1333091880732508185),(1295,609133602681335011797570863156),(1296,15237506057473788264470),(1297,17181425713),(1298,9445872501801488810146),(1299,180324604715016),(1300,210014909030494),(1301,140754200477921),(1302,16712122593),(1303,1121523316177813670),(1304,16711950551),(1305,74357239914028594649227462),(1306,9076811514592278274246),(1307,1026939474309972100),(1308,74961592143371466979074180),(1309,15385147566807594008612),(1310,2941257),(1311,1612345297286389801),(1312,125359090999464),(1313,74356280534697629862477956),(1314,16040648878),(1315,120957890240660),(1316,33551491928950896100589612),(1317,210014908588079),(1318,563006585048530982),(1319,69823657410009289765077124),(1320,626467786025566765833172058181),(1321,972877037260972165),(1322,131406002446470),(1323,24025817155),(1324,196820836606022),(1325,990904628299333777),(1326,1153045214564933848),(1327,7748727293939270622022410609287230),(1328,13134568224771730079753),(1329,202315508604967),(1330,118757524684933),(1331,1477224662806372377),(1332,136904701681880),(1333,59378191638545),(1334,140748361293969),(1335,9076843046387409543207),(1336,1040435979809603759),(1337,180326417072136),(1338,1126004372998078623),(1339,68916741535716559060762724),(1340,17181942010),(1341,9076843046387410083975),(1342,210013029818447),(1343,14496997529),(1344,4612235516961729675312),(1345,15235195044),(1346,180333128056840),(1347,180324470497288),(1348,9445872500154839007437),(1349,563009333223882800),(1350,1477224662806372369),(1351,2097215),(1352,1040432131183132807),(1353,963849490866249769),(1354,1612349146651090982),(1355,67102135271651103913197713),(1356,7674638255618496987271),(1357,1031423832416747653),(1358,463909247747497992),(1359,1612349146651205670),(1360,1040435979809628310),(1361,999899734335545494),(1362,1612345298226176038),(1363,684626311486185496),(1364,136904298922167),(1365,1134986279256465449),(1366,1035907085977919529),(1367,792725353370058887),(1368,1026899886588960809),(1369,1153018273174143135),(1370,4058747620860099018790),(1371,972892978501812357),(1372,118761349914757),(1373,135804182798469),(1374,100616455315606),(1375,972878135497531540),(1376,77380587633865579531305157),(1377,1130533264211607716),(1378,125355601207437),(1379,1720443784515035223),(1380,12148162713),(1381,1153060609405518005),(1382,17181909207),(1383,2150190453584585897409895756611588),(1384,140754468733024),(1385,102266460979345),(1386,14647012062339038109700),(1387,1612345298225913897),(1388,139104060407987),(1389,106695821116695312054034440),(1390,1657385142790520909),(1391,139103322169540),(1392,137451504312479),(1393,1967591821003108708940709036761096),(1394,9335115471767049961634),(1395,15385071001762416369684),(1396,136352194052112),(1397,140754200223897),(1398,1107986125593763990),(1399,1108003718115508383),(1400,118209782390943),(1401,139104932913381),(1402,8191210140077483237511),(1403,1333091880732491801),(1404,120960776290485),(1405,1117015317564457119),(1406,196819494412358),(1407,202317387923535),(1408,11437229051169969717255),(1409,792728651904958600),(1410,15827698258649697951764),(1411,999917878961578119),(1412,195729983045699),(1413,2097201),(1414,13134568224769045602309),(1415,208915598712892),(1416,17181311039),(1417,1026941675413602445),(1418,125359091237045),(1419,208915598762076),(1420,1711436584052031547),(1421,16040730798),(1422,1117010915759415428),(1423,227057540644958),(1424,195720251220004),(1425,210014103625815),(1426,25636462686),(1427,262472003526792244406432153644),(1428,210013029621815),(1429,120960709066900),(1430,120960708026389),(1431,114861087508179586625601596),(1432,1477234009393643528),(1433,1044962122512277637),(1434,26296092093637178211598355),(1435,120960373522613),(1436,120960709066933),(1437,8523233532201361793186),(1438,210014103388219),(1439,121505699561488),(1440,981902380337037398),(1441,1499317),(1442,3579091739247529984008),(1443,3579091732649654616072),(1444,544758600627463339920993755144),(1445,4239536171769933726358021562687630),(1446,74961370777932934717628548),(1447,2951785314162053398536),(1448,1477236207812411397),(1449,9298289542015040790696),(1450,1026939476390346884),(1451,1026921332502528168),(1452,1026940575633998021),(1453,193520556818524),(1454,14942340134597927993410),(1455,14610298741271156064322),(1456,136903963369620),(1457,14508622639543973983731720),(1458,1657393389127729200),(1459,123159329734855),(1460,1482915),(1461,1265564827913945120),(1462,3579091711206761898004),(1463,139104933036185),(1464,1585320401456799761),(1465,4612172460519766851664),(1466,1711436585126035547),(1467,609136625549358428175966994566),(1468,4501501003276764282912),(1469,120960037585041),(1470,1482930),(1471,6493970066010503446663),(1472,74357498236005668575559814),(1473,100616454529047),(1474,563009333962178640),(1475,1139547610023387289),(1476,972895729294188692),(1477,463918593596334088),(1478,126457663250569),(1479,7268773850052505419816),(1480,1589822351347433494),(1481,1540298698834763798),(1482,4612122917624860639254),(1483,1603411766250586180),(1484,74357129233564152391721113),(1485,124809335308436),(1486,139104933036248),(1487,7969961814377993781383),(1488,74357424381469331744276614),(1489,56826646987983072070380302455355416580),(1490,972870438916137095),(1491,1556529),(1492,4058720595962860273696),(1493,118757524668551),(1494,262470492037476332793527459884),(1495,1139548160047939757),(1496,1139548159443607725),(1497,12752101521),(1498,106393368089208984949096488),(1499,14563328024),(1500,84122707042437),(1501,1121526065091354820),(1502,111230362923552006816268357),(1503,6752265023136403062824),(1504,1108004270018969750),(1505,9187519006128649724039),(1506,8412706208290927378564),(1507,74357424264358147099312296),(1508,1121527164602982497),(1509,140754200355045),(1510,16980582615),(1511,1121523865060425782),(1512,484580037223544979833145699940831188074540),(1513,33249260510085932839911446),(1514,140749971931281),(1515,31133049957879182753316889),(1516,549498535080083536),(1517,139104932036704),(1518,104466088214673),(1519,463918593596399633),(1520,180324470562833),(1521,75264155684703895750516887),(1522,140754468831457),(1523,197370525368382),(1524,136349710721158),(1525,1603340847884836900),(1526,12617964804669589348377),(1527,252559716987521837668862312452),(1528,1387141674270367764),(1529,1121520017173348568),(1530,120960776290437),(1531,1400676115538296870),(1532,118758598451333),(1533,17613609726801645310645872814238875652),(1534,2072757),(1535,163284859355184),(1536,26297162157935633918795784),(1537,945861454095721041457677320244),(1538,1121520017173348505),(1539,1612345298024448007),(1540,16040706225),(1541,77379554463060768196911254),(1542,1040435979809603750),(1543,8523368657784919343254),(1544,8781695141205171814550),(1545,2924853),(1546,9076770979996205965462),(1547,1121520012542263444),(1548,8412679160296561352741),(1549,1855516035382657044),(1550,36875853429412795251048468),(1551,1153058409308528856),(1552,1873523836016951304),(1553,118761350340756),(1554,1711436585126060123),(1555,136905708282072),(1556,9187491977934352736390),(1557,10920688686960707051537),(1558,202317522280496),(1559,136904768757913),(1560,17180385329),(1561,1013428677173084308),(1562,9076798002144061571207),(1563,126457663250599),(1564,139104932790487),(1565,136904097587335),(1566,74357498236005669179801735),(1567,74357461301979076927676551),(1568,9076770979996205637767),(1569,4058770140507771895876),(1570,140754200355032),(1571,9076798003793396162710),(1572,1261025489527685137),(1573,188022998622275),(1574,136904768684215),(1575,74357424381469331744546969),(1576,74357129229057803783684231),(1577,15089828501747556081668),(1578,96768567296159),(1579,1130525566757953671),(1580,120960775782547),(1581,1153045214564941905),(1582,1008926177124515936),(1583,136904701575337),(1584,262470492037476332790507159556),(1585,7932955736241568268438),(1586,120960037634193),(1587,140754200477849),(1588,616568496471987494822306177174),(1589,1008928926910234782),(1590,136904298651801),(1591,1153058410315186401),(1592,1108001519562055830),(1593,1139534415280095428),(1594,1040432131183288470),(1595,130306893258900),(1596,1008928925903593630),(1597,119988322751631005075972102),(1598,8191327264456335212694),(1599,1040457421293019305),(1600,981897982155882520),(1601,15237433991081979469849),(1602,574474000446768720772995268740),(1603,14020088513049064284205),(1604,8449626711987856973988),(1605,32040076413534073967444034),(1606,11437445230550092947478),(1607,202326179414096),(1608,8560320698774741164228),(1609,1121511769090990233),(1610,74356907868128918665355417),(1611,140753394712749),(1612,89162190343223924555874370),(1613,3579091711206292094993),(1614,1711436585125765173),(1615,9076870067985173766183),(1616,517249969098023311461261407400700556984364),(1617,1482916),(1618,1783486482448072748),(1619,4624944052664238853412622015209497),(1620,1477288985041903641),(1621,11437373172956055117849),(1622,37782953658532082238308398),(1623,196825936879717),(1624,1603336999258267693),(1625,140752589668568),(1626,117661570228361),(1627,10920927384338698674184),(1628,99517480640660),(1629,1400645875143065608),(1630,1477237308465479748),(1631,210015110357086),(1632,1391638675888308249),(1633,202317522141229),(1634,1153058408905498777),(1635,1657385142253649997),(1636,14765211781),(1637,6003855716798971411809181540352006),(1638,114861530230045052840542285),(1639,990910675210543237),(1640,16980476129),(1641,125908847100037),(1642,1612356293946564646),(1643,227056064118822),(1644,14429659286),(1645,14765138053),(1646,732949363068065805943653335046),(1647,10920688686960572833809),(1648,855786744209129614),(1649,2150158273491163044394182490865668),(1650,59847953106113079178043527),(1651,227056332455986),(1652,17181368479),(1653,59847953106111429574983815),(1654,210013029638203),(1655,262474119626695511910847709250),(1656,5839118344),(1657,1783483730447704105),(1658,1711436585126035507),(1659,1387141674538803220),(1660,13208364209364596613161),(1661,8707854109071898083473),(1662,15237573608719084118071),(1663,1540278906819895303),(1664,9297875169613139968124),(1665,981897982156111924),(1666,855784545655709831),(1667,1035947774888738918),(1668,37783470239414393355223084),(1669,8276169015705129729179693307510850),(1670,981897982156013608),(1671,140749770662050),(1672,114859316620739711664037924),(1673,74357719601440902302277839),(1674,1603350193599184932),(1675,226515435225168),(1676,8117351107838478549137),(1677,860288145685758111),(1678,105015642783906),(1679,1657381293090275375),(1680,10847144917140509089798),(1681,1040435979809603753),(1682,8560329690579087990943),(1683,140748831080607),(1684,8264965591174996852832),(1685,210014908694575),(1686,516145),(1687,1116993323573371012),(1688,75264155684703894810968198),(1689,9076843046387410387110),(1690,623991905946860888497117528197),(1691,1477234005500821509),(1692,1724939137335214118),(1693,563006582968270886),(1694,70125593671962976278880422),(1695,1121523313090568342),(1696,16980574433),(1697,136349105725449),(1698,1116980129031184516),(1699,1117016417612955807),(1700,1116971878934913049),(1701,140754468741339),(1702,9445872502353861918882),(1703,1130507972356915350),(1704,8412404431376664789092),(1705,136904768807137),(1706,136904701649065),(1707,1855542427017584676),(1708,815247201408401556),(1709,797193764732084241),(1710,139104932913321),(1711,9445543702743329701904),(1712,154486752985096),(1713,1134991228871409788),(1714,7748727289708029658852625431715862),(1715,1153058410315161769),(1716,1112516666678870180),(1717,1603372184301789285),(1718,574473093641755076055350427813),(1719,1153058409174204585),(1720,55012655588442697659498521),(1721,1657385142521823249),(1722,1157564209098907735),(1723,5132063717805465761081350491938836),(1724,4575269945379467411493),(1725,9187519006128716759137),(1726,495455338477781071),(1727,3984960646211910934569),(1728,77380587629361980038152340),(1729,1265541735216627734),(1730,90720045269125),(1731,117661570228367),(1732,9187527987482938081334),(1733,123158121603168),(1734,4990064567963310287404147288637574),(1735,233653603672112),(1736,1589788262325731348),(1737,77380329289352912462823592),(1738,779213455915909267),(1739,1391626030229389320),(1740,136352261046434),(1741,6862963503626974257287),(1742,28412966863738020437499911),(1743,17181900983),(1744,17181900854),(1745,74357498236005667501695111),(1746,1040435980078080166),(1747,1945751858518409254),(1748,1265544484197007380),(1749,9445764390671420268706),(1750,5132021626030741328730060159655956),(1751,130303738986644),(1752,972878135497531528),(1753,9187509956592358137880),(1754,5192923327529889708908190853595304),(1755,9187509973085032554550),(1756,10330361346455935041543),(1757,9445872497404046229649),(1758,1153060608197492909),(1759,11363464594523139973161),(1760,11363433067675876753413),(1761,9445746397716005118097),(1762,77380403053827703516528799),(1764,3023159),(1765,990900231460782224),(1766,9445872500154771898527),(1767,124807321936022),(1768,12617996332616565071879),(1769,1139547611433074913),(1771,140754468700379),(1772,8302034753247350743185),(1773,16980312211),(1774,8191286718314182787217),(1775,62568921720526025079791752),(1776,139103322210466),(1777,16980385954),(1778,59157582658987022389330033718050603012),(1779,202317522370637),(1780,8377516611656371974833502456823812),(1781,125358352932996),(1782,124830114095222513684111382),(1783,8376887734489120844798876685746180),(1784,124830151204845509595815961),(1785,8265105224756295360647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692545,get4 s2692545 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692545 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc180854f1955 0x1d2c24985e71b76 0x1e8c088814b00da 0x237c6f74dc7893e) (w 0x214c28a80470fc2 0x1bb443f8df10f52 0x371c316862b11da 0x17e408884f9093e)) (q (w 0x2452848df8fbe 0xd2c1e986af06e6 0x136c28a8a2f0a16 0x23d2528c5a31086) (w 0x74c528849f164a 0x273c1d68cab05a6 0x23b4442887f1146 0x1c4316862b0c62))) (q (q (w 0x44421288df0ca2 0x35dc137829b04ae 0x1ab468148df9b5a 0x1e246e684d30442) (w 0x29462fc84530912 0x11fc539833f1bd1 0x1fdc3fd81110592 0x10cc0e9834b145e)) (q (w 0x29443fa849f0f52 0x18c4376887f139e 0x1944038862d0c56 0x95c46f87ff0faa) (w 0x10ca12bc26f0222 0x95c3bf48df808e 0x134c3568c8094a3 0x12243b18dcd0442)))) (q (q (q (w 0x171a640c5f708a6 0xcec19f842d0c1e 0x1ddc33887b910fe 0x15543228bc90576) (w 0x1c0c2bf85c91b3a 0x11fc2f988790bea 0x127c14d877b0592 0x179c20a84f28e07)) (q (w 0x307c44982bb0346 0xeb43bb84db0a2a 0x161419f87b89a07 0x21fc24f842f1bd2) (w 0x35de33b86f10ce2 0x280467980691319 0x45408982cd12ce 0xa6c164847f1aee))) (q (q (w 0x6ac18186770cb2 0x138426a86aa9aef 0x340c3bd8d769b3b 0x127c2fc8d5d0ed2) (w 0x331c3144d778536 0x2c8c1f583c303f2 0x174c3bb8bc90aaa 0x1c3c33882c908fe)) (q (w 0x340c33c88bb0cee 0x127c2fc8d5d0ed2 0xa6c5288c810eea 0x18a613782570ed6) (w 0x18a44428d770e05 0x127c14d8d030ce2 0x35743b48c810eea 0x29442fc876b04de))))) (q (q (q (q (w 0x36f46da462984ae 0x7e42b984710a6a 0x14545e4855507d6 0x1c3c45d83ad0eee) (w 0x1d0439e873f0c36 0x35742fc87690c52 0x32043ba876b0536 0x95e12b826f14a2)) (q (w 0x142c1e980150d5d 0x108401c83430a1e 0x16342cb85cd0b96 0x9be244851709b6) (w 0xe4c00a80190661 0x1082314c3470686 0x3c5ac8019066a 0x1072381c393002a))) (q (q (w 0xcec6714a5188b6 0x10b2591c37706ea 0xb6a195c32b065a 0x6ac66e432d80ae) (w 0x320622d88e896b3 0x179c3d2854b04dd 0xf9c654426f99a2 0xffc20089bf0842)) (q (w 0x2c8a654c42f0fb6 0x125c25184a518b6 0x21f468e8dba98b7 0x165c210817b18ee) (w 0x1f3c24989f30bce 0x331e12b80df1026 0x3202668c6970681 0x21fc212842f07fe)))) (q (q (q (w 0x116c5078b469903 0x10940a1814107d6 0x212c249825701be 0x29cc22d8a0e99c7) (w 0x338c640869f00e2 0x212c24988dd0fd2 0x331c2fd88131aea 0x237612b80df084a)) (q (w 0x552507c10f1b71 0x9ba0aac1ab034a 0x214a137c4930bf6 0x21fc3d48def008e) (w 0x242a663c49f0222 0x32ac44d86870e82 0x3522485c49f0222 0x104417814d19b6))) (q (q (w 0x2942671cbef007e 0x282c671896507fe 0x18ac48583050f3a 0x11fc0888425198e) (w 0x212c24f829b0592 0x13e421281ff04de 0xa3468c426f8926 0x1e744ca875f0636)) (q (w 0x212c088890b0602 0x18ac3e784931bc2 0x3784425849f1902 0x1f3c249826f0fd2) (w 0x38c46e811101be 0x37ba137c25701c2 0x21fc08887a911be 0x9be13787fe851b)))))) (q (q (q (q (q (w 0x114c3d948dd9aba 0x2d641a048df8bee 0x180430286970c96 0x29cc0fc8353073a) (w 0x1a7c32980711362 0x17e4568490b8daa 0x238a568c8df14a3 0x37b40f8831d0926)) (q (w 0x17e42d184250276 0x21fc21788790602 0x37a2471c8a3093e 0x202c2498ca91396) (w 0x2c9462588e30fae 0x15545e484330782 0x228c43f849f117e 0x18dc53c43c195a2))) (q (q (w 0x362444946378bf2 0x1f5c2498b590bce 0x130c37086570c6e 0x127c2fc84f907d6) (w 0x50c0a086050c96 0x312c1e08107021e 0x384071887f1146 0x9aa1e0c0df15a2)) (q (w 0x17e42d184250276 0x18de36a81f908e2 0x18dc23f890b0fad 0x37c56883c109f2) (w 0x95c13780e101c6 0x36ec43e43c191ba 0x1e4c0bd8c77115e 0x179c2cb84210f76)))) (q (q (q (w 0x37c2e988ad13e6 0x237c12b826f0926 0x18de12b80df04de 0x23762fc8d811be1) (w 0x1b54261814714e5 0x108419c88dd0d3e 0xfac24985e70b2e 0x18dc2fc849f01be)) (q (w 0xf061e0825704de 0x124c31bc5f904d5 0xf0413787a711bb 0x11fc14d815484df) (w 0x4443c541558592 0x17e1f7805e8783 0x128c471c401085d 0x2b463b38de29217))) (q (q (w 0x654300862501c9 0x15ec2a08ca481cb 0x26fc67983e70afa 0x189620189d68a83) (w 0x224a4ebc26f0efd 0x124c2f387a50a2a 0x1dd424f88a30bf2 0x15ca449c0df11be)) (q (w 0x27cc3d285351b66 0x1b5438481f908e2 0x1dd41f585f91126 0x9bc12b80df11be) (w 0x7544ad425793ae 0x3ec3834893860a 0x28405f48df81d6 0xe941e6801493af))))) (q (q (q (q (w 0x2c0608a8b0096b3 0x31ca625cd1d0e2d 0xa6c3b84c818692 0x1204203841a994b) (w 0x331e6c181489953 0x338e0a489c917e1 0x340e2c8859f05b9 0x2dba630c33f18c1)) (q (w 0x2492116c457045a 0x23d464149258b12 0x18ac476888510fe 0x35840a748f58c5a) (w 0x35266d4814e9907 0x2fda303c60706e9 0x27ae4f582d30b0a 0x44424f88f50ca1))) (q (q (w 0x2f5c2c489ea91eb 0x2f5e19c896e8b13 0x2a925fbc5970835 0xcfc2714aa583b6) (w 0x2fd464041ad835a 0x4442c444e38912 0x1622640c1db0b13 0x106a6b0c1db06a2)) (q (w 0x1ab41c980150662 0x352c2cb80fb01d6 0x11542f387b309a6 0x172c53c47b38912) (w 0x35de22a82209a97 0x1c923d9c4890f66 0x35dc26986ad1a96 0x1942356c48908aa)))) (q (q (q (w 0x2eb416849ef93de 0x165c54484e29a97 0x31ca271c4890bce 0x16346e94a898b2e) (w 0x172c5608ca89aef 0x179c2738a888b97 0x179c6bb848917ca 0x3082544c4530912)) (q (w 0x52a035c28700d6 0x48455e4ac181be 0xe442c08688957b 0x1a265fb85e68723) (w 0x1e9a5f2c1db19ad 0x165c5894b6996d2 0x3dc3d0817b10da 0x27144364b138926))) (q (q (w 0x40c0bd87a1158a 0x2b160398152938b 0x2fde034833f14e5 0x1e8624987a110d9) (w 0x27fa610c06518a5 0x124c4e24ca980ca 0x35de1538bdc938b 0x13d427b84db0a3d)) (q (w 0x84419c85350346 0xa1c0378a8d0afa 0x7260e484f4951b 0x1e8210bc295042d) (w 0xd346f24d81913e 0x36a600e87109b13 0x36b629285270ae5 0xdd41b780230681))))))) (q (q (q (q (q (q (w 0x16342ca85128047 0x38c070860e86df 0xf1608183c49b67 0x36d61d483a509dd) (w 0xc2647983091b49 0xeb2479c4970721 0x17ec3d94da581be 0x36e608286e88f67)) (q (w 0x244a5a8c06716a1 0xb3428149138806 0x337a6dec8f71442 0x28242854cdf850e) (w 0x36242194a098a12 0xb1627682c49b13 0x72e0e5834709e9 0x17e442e8d750721))) (q (q (w 0x35d624f839089db 0x233c6e3c84b10ba 0x18641c848cf89da 0x373621287df0fc6) (w 0x1dd2467c51d119d 0x1e926e9cd611aea 0x375606f87a58926 0x211442c877911ea)) (q (w 0x13b44678dcd1ba6 0x1dac6b087d49b9b 0x233e4678dcd0ff2 0x20242d3851d0b6d) (w 0x233c2768d751096 0x217428e89709b9b 0x233e46784ed1b9a 0x2b424b8c60b0cd9)))) (q (q (q (w 0x138a3d9c8cf0f66 0x178c3f444e388a6 0x6b40708c5a95a3 0x1bfc37687191302) (w 0x122434983910df2 0x135c430882d00e2 0x13b456885e310aa 0x138a0d6c8cf0f66)) (q (w 0x6b442e84e38bee 0x138c3ff41ad919e 0x13b428688cf035a 0x27145898256835b) (w 0x3dc0ae44ed835a 0x5745d58b8e8a1b 0x1c661f58dac8bef 0x2a6a3d9cc3705b5))) (q (q (w 0x11c449348cf820a 0x2a6e638843e938b 0x31f418084970be9 0x141421e4ad185b6) (w 0x17d444b849710b2 0x30da44bc5270a56 0x10fc22084b3016e 0xc0416f87990b3e)) (q (w 0x1c244518ad1112e 0x2e1c4238c4d0e32 0x114409485ad0a4e 0x4a42d68c68912f) (w 0x10143b74b1388a2 0x149c2948ab510b2 0x74c2288129189a 0xb5e58982d70602))))) (q (q (q (q (w 0x141442c8be709fd 0x125c21e834b189a 0x14a4293852b05ae 0xc040e984510252) (w 0x27142eb42d79626 0xb5c56887391116 0x1494228889710ca 0x218409485270a56)) (q (w 0x41c0a542d7901e 0x14a609a879889ff 0x218422685ad184d 0x2c8244bc80f1076) (w 0x14a422049c58dda 0x14a62d684050892 0x2ad616f82ab17b9 0x22ca294c52910c1))) (q (q (w 0x4d43524ad187d6 0x1c62589c4970f32 0x2c4c1f584c31382 0xf541e489509383) (w 0x16461b86c915a6 0xb6c15682ab016e 0x1d6c09a830f15da 0x14a44e0818b0f32)) (q (w 0x14a643085ad0f92 0x211a4e0cc6b17e9 0xb5c3bd88970a52 0x2fea16bc80f1076) (w 0x11ec265452983aa 0x12bc6ec48978952 0x110425983669627 0x2b541694b8f887e)))) (q (q (q (w 0xa6c07080e30a52 0x142402c81f697cf 0x164c53a4bfb8a16 0x6842d04c278b1a) (w 0x17ec6eb4c37833e 0x1ab43bf447d88fa 0x343c51246ad8bf6 0x289412b81ac944b)) (q (w 0x28966d589a0835b 0x36ec1908d5b0ebd 0x152c3bf885d1a3a 0x95c24485eb1512) (w 0x343c0d685fb144a 0x178c3e741ad8bf6 0x8841c941ad835a 0x111c56f848906d6))) (q (q (w 0x8421c9c5fb0f6e 0x6ac0388a0104ba 0x6b41c98de28913 0x20410e41ad88fa) (w 0x20941d643938ac6 0x2096256879c88fb 0x136c289819d1675 0x2a262d68c94944b)) (q (w 0x6b45c3813f0d59 0xf2400a8366835b 0x12842ae85f48d5b 0x7841ac85888beb) (w 0x6ce0d984e086b3 0x27dc39c82010e75 0x14dc26b8cbf0aae 0x5b62e6816c8403)))))) (q (q (q (q (q (w 0x162631484870835 0x234a56fc2fb1b7d 0x15f41048399048a 0x82414182fc8413) (w 0x230608188c08413 0x2cee19983350875 0x2a325c3c4711671 0x1c142a34a8d87de)) (q (w 0xfa456e45478cd2 0x2b7628a84f28e0b 0x7c438b82771821 0x29242b94c5b844e) (w 0x31a62528d0a9493 0x28ba495c02f1255 0x8be117819d1af6 0x31ae1a883eb013d))) (q (q (w 0x6840ce80131701 0x31c6245841a9703 0xd224d2c39d1349 0x28c43dd4c959846) (w 0x343e228882e9a17 0x1b8c4548cd90ecd 0x1d9c009800d002e 0x356e22b823299b3)) (q (w 0x1a9a6bdc7670f9e 0x35d43dd46a787de 0x16445aa4dab985e 0x319c28d8dbb81ee) (w 0x1eec0ed85fd0f46 0x341a88d7513d6 0x20bc3b384570536 0x41c009800d002e)))) (q (q (q (w 0x1f3a6bdccd91af6 0x33643b38d7b1b56 0x229e24b88a699b3 0x1e126bdc3c906cd) (w 0x2e0c5104dab815a 0x2e0e4518557062e 0x5c6dfc30f0f09 0xb6a6e6c013001a)) (q (w 0x33643728dcd1b56 0x674009800d002e 0x281a5b4cb690ece 0x13c42a981a10336) (w 0x336609a8784940f 0x340cf801718c6 0x1b9a6d5c19d0026 0x5c6068dcd9aea))) (q (q (w 0x674009800d033e 0x10ca0cfcdab0f6e 0x36fc0cf4c0d869a 0x4c00680170dca) (w 0x168c6478512833f 0x323e1f581a1033a 0x26fc3e18539105e 0xd2c1a8834d0e16)) (q (w 0x10cc3ed86ed0802 0x3400b8d89085e 0x36ae3e487b10026 0xf244d783d51419) (w 0x323c00d834b0d5e 0x14dc2be827d050e 0x34c436884ed0fa6 0x674009800d002e))))) (q (q (q (q (w 0x137421283eb0342 0x1f3c361870f139e 0x6c02e8216941b 0x2a940c583750f46) (w 0x28343738b6906a2 0x4c00680170986 0x273c1f5819d0336 0x21fc36a86c30dfa)) (q (w 0x34c43e74217833e 0x6840ce801309da 0x1c2c6474a0d884a 0x14dc26f87cf0dda) (w 0xcfc3e18a0d0fa6 0x36ac2c2834b06a2 0x137410b842f0866 0x1e8c14a87bc842f))) (q (q (w 0x31ac0c58c810036 0x8bc3738b6906a2 0x66c009800d002e 0x85c3df819f033a) (w 0x66c1148a06842f 0x85c417419b8342 0x686009800d002e 0x4443b381071ab5)) (q (w 0x5c417819f0342 0x2caa0d0c013001a 0x85e06f8147150a 0x1b9a114c9710511) (w 0x1f4c0cd8515197e 0x1ef6009800d002e 0xd2c5178be50dcd 0x4c00680171362)))) (q (q (q (w 0x359c3d14971833a 0x24cc3de85f912e2 0x12fc36a86d91146 0x1b8c2d2819f07d6) (w 0x4c00b800d0342 0x2f64373419f8f9e 0x179c11785350b7e 0x3400b85f90bd6)) (q (w 0x228c3de45eb8026 0x106c19c8a730d3e 0x1b44224840500e2 0xfac2f5819b0a36) (w 0x5c00681a10dc6 0x67c23887cf0026 0x114453487c2833f 0x1f3c0cf876716d2))) (q (q (w 0x5c00681a10dc6 0x17e41b5419f8026 0x106c1a483850ba2 0x30dc224800d046a) (w 0x1f4a1b5c5a5080a 0x1b5c44589850926 0x16fc1b58471097e 0x16941f58405186e)) (q (w 0x1b4c0d086e30f9e 0x4c0068017033e 0xe142348bc4833f 0x10142d28c370ba2) (w 0x3400b849f0dc6 0x6860cf82350026 0x684224849f0f6d 0x3400b882f033e)))))))) (q (q (q (q (q (q (q (w 0xe2c2e841a18026 0x8d42d28237186e 0x3400b882f080a 0x8bc41742358026) (w 0x68424f86e3046a 0x125c009800d002e 0xc0c59e41a1833e 0x1b8c5e6882e845f)) (q (w 0x5c0cf81a1093e 0x2dd20cfc013001a 0x286407341a188e6 0x8d60da88ed0dda) (w 0x7e338801f0ced 0x176418b82451759 0x222c39e835b17d6 0x1bf41ab84a30dda))) (q (q (w 0x135c0888bd30df2 0x1a4c2ab85c116d2 0x1edc37386e506a2 0x28ac56685a30b4e) (w 0x1ec4009800d002e 0x178c3e985370f92 0x1eec2fe819f0f76 0x3400b86d3033e)) (q (w 0x122c21142458026 0x67c2f187ba86d7 0x1ec60cf8d0a8bd7 0x358437285a70275) (w 0x146c36887b10f6e 0x2da409f85eb0336 0x4c00682450dce 0xd74614413b802e)))) (q (q (q (w 0x14545178c1f1702 0x17f4122813b0b46 0x67c3dd819d0026 0x66e1d384cc8277) (w 0x23020cecaf10f09 0x128c6e8419f8916 0x38423b860d0802 0x21f2122c6b901c6)) (q (w 0x4ec41744cd80fe 0x360098017001a 0x5ea009c2b51a29 0xc3c172401789b2) (w 0x2a5a09dc5ad026a 0x113421d45eb826a 0xda426f46b98b4a 0x2bf426b8bd906d3))) (q (q (w 0x170428d86d30a6e 0x15662ac88d28f63 0x11043dec5a5105d 0x1e3c00683350666) (w 0x145441747c99a1e 0x142413a856a9183 0x1ae429049718a1e 0x23b46d246b9895a)) (q (w 0x280432a8449083e 0x1b9414d86d100e2 0x31740b18711105e 0x79c36887850d72) (w 0xe0c198838f03e2 0x1f243748425066a 0x1ef44b888c10da6 0xcdc00683330712))))) (q (q (q (q (w 0x146441746b983a6 0xe243de897103ee 0x1ae419b800d0666 0x33cc0308c7a8d73) (w 0x259c106829f053a 0x1482030c1ab075a 0xe243de89711182 0x7ac19b800d0666)) (q (w 0x112420f49678d72 0xcd419880df140f 0x17442fc831c941b 0x168450d82bf049a) (w 0x1b7a18ec2a516ae 0x112429b8a19973a 0x1c44500865515ce 0x259c0388a0d063a))) (q (q (w 0x74c35c81eb0da2 0x1ba4180838f066a 0x25c446086d30f92 0x3419983890f7a) (w 0x336416d431d866e 0x174235cc31d0602 0x112420d85a10926 0xacc35c82b1105e)) (q (w 0x8c419a8331071e 0xccc18e85130ad6 0x341c483370f7a 0x1b445188ca6863b) (w 0x1c4441784250a32 0xccc4b888c1063a 0x1f2437487bd066e 0x341c783890706)))) (q (q (q (w 0x1ae6518882e863b 0x23060068d270f09 0xfac0c5828715c5 0x1ba4536801b00e2) (w 0xe2435c8c5d0f92 0x1b44006838f0706 0x364a3e4c7851182 0x23043e486e5054a)) (q (w 0x1f2618e87bd0602 0xc6c39e827d1b1d 0x155c21d84971452 0x16842df87250892) (w 0xc0419a8333066e 0x317418e86e70f7a 0xe3c1c183890d72 0x20a436848c1801a))) (q (q (w 0x1a1c37686fb0f62 0x28a43a087390e76 0xccc21d85bb092e 0x155c3de800d066a) (w 0x1ec62e0831d0dce 0x16cc49487fd0da5 0x17e436f8b870f62 0xc743738331066e)) (q (w 0xe0c1c486b918ba 0x1b943e4800d071e 0x20bc4608299033a 0x359c5f286d0833b) (w 0xac411585e50aa2 0x17e451485bf0b42 0xcdc24b8cbf0dbe 0xc7437387bd066a)))))) (q (q (q (q (q (w 0xe3c1c48725033a 0x228c372800d0706 0xac62248b3a833b 0xe2439287bd033a) (w 0x6760068383071e 0x31743848ba71859 0x1b9c2ab83011462 0xe3c1c48725063a)) (q (w 0x6760ce800d0706 0x1a0c34386fd1b4d 0x4d42248440863b 0xcd419982b1096e) (w 0x341c783891462 0x1c940ce84b78f7a 0x341c783830712 0x154643a8a18833b))) (q (q (w 0x146c3738c8d0da1 0x16ec4c2890714d2 0x17044508711170e 0x1a1c4458b9d0dbe) (w 0x41c2a887410e72 0xcd419983310882 0x12dc37285a5033a 0x341c783830712)) (q (w 0x23ac192419d8892 0x125c15844b7863e 0x67600685a5033a 0x20ba158c4470835) (w 0x15fc23e419d833a 0x6ac33d898519ea 0x6c42c1447d8a6e 0x2cda2a8c9e905f6)))) (q (q (q (w 0x2d4c2d0458388e2 0x1ae6081841e8bcb 0x1ec62d1851912e1 0x341c48333066e) (w 0x1f2628d89288f7b 0x6745a087bd1b99 0x341c783830712 0x317422986b88f7b)) (q (w 0xe2419a83310f7a 0x1ff6006838f0706 0xbc42e88231178d 0x1b942d382a50b42) (w 0x1b4419b84f91ac2 0xa9453485e485e3 0x222c4b645e58b46 0x194428a862d0da6))) (q (q (w 0x168c2f286e516ee 0x1b7c06f82f10dce 0x106c639841f08e2 0x1b44199833708a6) (w 0xcd464986e90ffa 0xe240ce8b410662 0xbc6006838f0706 0xb640d385771a11)) (q (w 0x28ec32c870f130a 0xfac31686311116 0x29b43c242d98a6e 0x16cc16c89950036) (w 0x13b436f85830d72 0x2ddc08885150da6 0xccc36483370dca 0x1ff436880710566))))) (q (q (q (q (w 0xcc419a8c930dd2 0xbc462e819d1682 0x341c783830712 0x31746e68b430b46) (w 0xe240ce8b4105e2 0xb66006838f0706 0x14d429b8bbb120d 0x31dc52384f485e3)) (q (w 0x160e3d886e68aef 0x168c12b851906c9 0x31742298c728bcb 0x1e162298c708d73) (w 0xcc42ab882718ba 0xe240ce8b41066a 0x1b7c006838f0706 0xe2419983370b06))) (q (q (w 0x1ef435c4583801a 0xe24198838f0b06 0x160e00683350706 0x3419a83310f09) (w 0x6c41586e48d73 0x37c374882111ea 0x106c21084570b66 0x1704178888f08e2)) (q (w 0x1b4c27681ab0dbe 0x1b9c2d189710a2a 0x1b2419b8d75093e 0x1c4419a83330662) (w 0x2d042c186d105b2 0x1ae462e83eb033a 0x341c783830712 0x6762ab84fa8037)))) (q (q (q (w 0xdaa16cc57511a5 0x6c41742f188aa 0xe0e2538c3486d7 0x24a21c7c5810861) (w 0x100467e45839922 0x1e403986e28d73 0x1dc03e86e28d93 0x1ba607086048da3)) (q (w 0xb1c61184eb083d 0x23b44458d1089d7 0x27b464c86248f63 0x3840d58b348f7b) (w 0x115c64a8c928ffb 0x230603a89049053 0x1312475c9e70421 0x76c4fa490588ea))) (q (q (w 0x28ea4fac11112cf 0xa6c4f74a0d8a6e 0x31c1e780bc93df 0x28662588c46817b) (w 0x27ae0ed835113d5 0x27e24e83df013d 0x18c0f08d830299 0x6ec45789b483c3)) (q (w 0x291e2028a068377 0x101401d8037140d 0x119c1e886288077 0x16a42028a4f0882) (w 0x14241eb843a88cf 0xf5c21e4a078b52 0x10c0a64a8587a6 0x368c5bb404380c6))))))) (q (q (q (q (q (q (w 0x1c44f38a00952f 0x120c05e800e93cf 0x120c0074aa58922 0xd745194acd8922) (w 0x135c3dc4a338b52 0x34406b81728f73 0x2b8e17c852881af 0xd0259ac0370551)) (q (w 0x6ac3dc4b37872e 0x2d062538c468f73 0x18a256ec4db15b9 0x7c3b84b538962) (w 0x3dc178401f8536 0x1dc622b815685e3 0x2d5e11f823d0579 0x57420e802f1009))) (q (q (w 0xbc624582f11756 0x178c22c87d301ee 0x2dd608e8440900b 0x15ac05b8cb51219) (w 0x24361eb85a312e2 0x2dde261886f13f9 0x21fc4908a6f0865 0x3dc20e4a6f8222)) (q (w 0x30ca5c3c4711703 0x2a3c4814bc78686 0x9f429149039616 0x187a291c3bd19f2) (w 0x1f2c291461f8a36 0x1fbc57587f30fe2 0x1fb460f87f90ff6 0x187c3ea845911ae)))) (q (q (q (w 0x187e09187888a47 0x148e2fe85231009 0x1f2e2fe84591889 0x1fdc3e589030ff1) (w 0x148e40285230bfa 0xd923e5c5fd1205 0x1fe42d182570a2a 0x1fe2547c8011aea)) (q (w 0x2a3c27685e51aea 0x187c35245e59002 0x2914608461f892e 0x1e22547c43718b6) (w 0x4b459d4c23826a 0x2872527ca4f0266 0x26244f94b0b9616 0x1014249841b17ea))) (q (q (w 0x200459dc5f90892 0x1f1a614c5e50fe6 0x76c3e3c6870df6 0x17c43f687410e76) (w 0x27ca619c301061e 0x124c20d897b09ce 0x20042fc8449080a 0x139e61485e50fe6)) (q (w 0x140626b89990a01 0x139c3fa85e31001 0x9f45ef8d5e89cf 0x1f543c48c330646) (w 0x1dac2e085fd0f4e 0x28c43f987f10a46 0x1fda291c4e70ff2 0x1fe4291851b1206))))) (q (q (q (q (w 0x148e35d85fd09ce 0x179628181d31705 0x1aee2d6813513a5 0x22c2400c3d51021) (w 0x1cb447b86ef06d2 0x255a1b4c4d70e4e 0xebc4954811852a 0xebe0e184f109e6)) (q (w 0x22c66ba8a050fe5 0x228c4c28c030fed 0x240e36b86d51116 0x24ae27385c103f2) (w 0x1fdc19f806706ed 0xf0c4998c031746 0x1b5436c887f1146 0xfac2e087fb0fde))) (q (q (w 0x139c495847308ea 0x2304505801a92af 0x2dc43a68789052a 0x1dac495847112ae) (w 0x168c50283650fe6 0x140a00dc8b10ff2 0x2f72458c9b1147a 0x17042f9830705ce)) (q (w 0x2fdc6c44999861e 0x1cec37686c11266 0x269c4fc89990e72 0x1e9c3fd87ef0fee) (w 0x1e243f684e70b82 0x139c2e089029333 0x251e4a384be9207 0x62c4ca83f116d5)))) (q (q (q (w 0x269e1438c2a932b 0xbf6181830505f9 0x1fda481c90316b5 0x1104314834b0a02) (w 0x1e2425981330962 0x140619c840503b6 0xd8c22081330f11 0x1c4461d85010ff2)) (q (w 0x2d8420d8bf501de 0x14062d28471080a 0x17c43a087c70e75 0x1284656877c8f8f) (w 0xc1418187ef0936 0x240c27385c10f8e 0x249c3b5477d83b6 0x1df63be84710a02))) (q (q (w 0x1df4493c8270fe5 0x13e43f887ff09ce 0x101449789848efb 0x127c33f87f31116) (w 0x234c150893b059e 0x138419c81a7175a 0x1fec3f7853709be 0x1fdc273835b0b82)) (q (w 0x1bdc3e0820886b7 0x195c385872f130a 0x1bd437686f10d0e 0x17043fd87ef06b6) (w 0x157427387f70a6e 0x69c141893e8413 0x17b44a18bac86b7 0x10145fa492f8b82)))))) (q (q (q (q (q (w 0x293c4c28471127f 0x127c33f87f31116 0x24bc49d82cf092e 0x1fbc10485870f12) (w 0x168c2e087a70ff6 0xd6c2af855d0ff2 0x139c3fb853707d6 0x11cc24d888e8413)) (q (w 0x1fdc29b85c10412 0x1fe453483eb09ce 0x24f2104c7ff0efa 0x175c545872d0406) (w 0x1a943f9435b8b82 0x21d40838497093e 0xa8434388a305a2 0x234c49786a90d3e))) (q (q (w 0x1fbc101828306ea 0x11d42af855d0ff6 0x139c1f5835b08e6 0x1dac02e850c8407) (w 0x1c3449989b1135e 0x1fdc29b82030afa 0xfac10484e714d2 0xd2c3ff877d0ff2)) (q (w 0x125c24f8a1e8407 0x137c4e58a6686b7 0x2e1c20d876b0672 0x13541ad888f08e2) (w 0x74c10185130b36 0x155429b820907d6 0x29a43fb85a30b82 0x1ffc273877d0ff2)))) (q (q (q (w 0x1fdc29b84e68407 0xfac2b9420994d2 0x1ffc104873d0e1e 0x140430f876a86b7) (w 0x2b1c45e87f30bba 0x1fe4101820906b6 0x1ffc27385c10efa 0xc3c09a8a9a8407)) (q (w 0x2bba104c4970f12 0x34e465f435b8b4e 0xd2c28287f90fe2 0x167c0e985bb0882) (w 0x1e241878aed05b6 0x169c27382091846 0x8263ff82030fda 0x139c3fc87f1104d))) (q (q (w 0x1c440c9892a8a03 0x167c156850103ea 0x1ffc2d38aed05b6 0xc3c10487f3093e) (w 0x19aa0c9c2030fda 0x11d4239869119e2 0x29a4495899900e2 0x1d343fd87ef0a02)) (q (w 0x1fcc24f8107132a 0x1dac3ff84e70412 0x1fb43c481930242 0x4b41c441938406) (w 0x10fc11b878917ea 0x11c42d284051876 0x2f6445587f3092e 0x1fe43f883eb104e))))) (q (q (q (q (w 0x1e9c3fb853718be 0x1f543ff84e70b82 0x169449342038326 0x29a42dd87f90fe2) (w 0x1ffc27382030a36 0x21d20c9c1930faa 0x5ac0c34203871a 0xe36141857c8413)) (q (w 0x1f5400d81bb1021 0x16cc6f88709071a 0x2dc45d6874d14da 0x35d44ab84750ff2) (w 0x1fcc3b5849f1256 0x1e9c3fd844908ae 0x1fbc65687890326 0xc0c3ff84e7060a))) (q (q (w 0x126c481401b87d6 0x6ee3ff84e708e6 0x1dac280c34d10a5 0x1b0422484570fe6) (w 0x157425088bd0e76 0x6a282c7ff09ce 0x6e0c985050376 0x6ee24f81110405)) (q (w 0x112422b87f30ed6 0x1ffc00d819309ce 0x2e8c0fa8da88037 0x41c1a682db1386) (w 0x1fec3f7842f085a 0x34fc4d887d4885b 0x14163f981070852 0x19453380270295)))) (q (q (q (w 0xd346928ba30faa 0x10b428284330696 0x1e241878a6d0b66 0x1d3431a86c11266) (w 0x11cc3fc87410e76 0x255c43a8b7108ea 0x1fcc24f892b1aea 0x139c3d387fb0fde)) (q (w 0xfac00d87ed0ffe 0x11240c9442d8326 0x115c3b545058ffe 0x64c3ff8505085a) (w 0x22540988a54885b 0x169c05b82dd05b6 0x252c1c089708a1b 0x4ac4cc871109b6))) (q (q (w 0x169c2e981070262 0x1c4678866b0d22 0xc042868d250faa 0x1fe400d87ed085a) (w 0x1e2453685b31aea 0x1dac4ab8b710e9a 0x1fec0c987a708ae 0x24ac23a87ef08e6)) (q (w 0x139c28287f3093e 0x2dc43a68ab50ffe 0x127c22b876b12ae 0x64c3d385050fe6) (w 0x1ffc00d87ed0b4e 0x28b200dc42d0602 0x1fd429181938b46 0x168200dc7ff0036))))))))) (q (q (q (q (q (q (q (q (w 0x34406a843f08d6 0x119c06c85a081ab 0x35420e841f08d2 0x35626d85a9080a) (w 0x1082216cd910989 0x16b4222446781de 0x18c4c64469826a 0x16b45cc446b80ce)) (q (w 0x1124202843a89cf 0xe9c5b385058b4a 0x14361c08c78874f 0x1b52291cbb30e2d) (w 0xd8c60745a199ae 0xab409782e08bbb 0x1024233461f8b5a 0x1c4607d872088cf))) (q (q (w 0x24e2390c0fb199d 0x110421f834b092e 0x1a9406883328e9b 0xc1a3b5c5051876) (w 0x17cc45e826719da 0x17ce33586910b82 0x31220bac48302e9 0x28406146918316)) (q (w 0x1e264d98ad28efb 0x2d823d3c3471655 0x10142248bf50ed6 0x1fb65db841c8fab) (w 0x1fbe376888b165d 0x1ba23f8c2770ad5 0x166416e46e981c6 0x1fd6091815a8fe7)))) (q (q (q (w 0x1fde60a8b8d0881 0x1fe6569830b19c1 0x5a417280af0305 0x27740a540af8556) (w 0x40148cdc8ff7 0x197c32586970682 0xe2c2b540018cc2 0x123c2f447ff8ba2)) (q (w 0x20460e38c88891f 0x34413c9b71a39 0xa942d581f505ba 0x240e0928a9090a7) (w 0x249e00688271541 0x249c068890f06d5 0x214e152891110a6 0x13ba487c1350f0d))) (q (q (w 0x120c20d49118c52 0x8c42e84927880e 0x3c46dc492b948a 0x24f608f8ac4925f) (w 0x250e1688d2105a5 0x99e43a82671179 0x31a4abc169030d 0x145c59949998f12)) (q (w 0x26de2d38b9c9367 0x1aea4e1c5f915d5 0x3f449746bb895a 0x272e2d38aec925f) (w 0xe0a0b6c30b02d9 0x10345ba43838816 0x120624085ca93a7 0x28922a3c5250a8d))))) (q (q (q (q (w 0xd7450345cb8b56 0x287e2d48a4e940f 0xe9a092c125173d 0x15841ab4a258796) (w 0x158607e882886af 0x1f6a04fc34d013d 0xf3c5a547db8656 0x78608681e0879f)) (q (w 0x17ca195c32b1b11 0x7fc54645f3964a 0x2fc13680b09053 0xefc5d640b1818e) (w 0xefe68e8d2284db 0x1aca51ec00f06d5 0x1b92527cce719de 0x295619983351512))) (q (q (w 0x2a262e1845f0bb5 0x1bbc2be823d09c1 0x1614397870f0e5a 0x2a3668e82dc847b) (w 0xbae17582e905a1 0x22bc54dc09102f1 0x2ad60778c589543 0x2fb4655826d085d)) (q (w 0x9b6088888510fe 0x15a2562c5fd063d 0xd7c0c483db04ee 0x2e6c279435f8266) (w 0x2bb609b8c628ad3 0xdce1ba8b3706e5 0x52a52ec4a914b9 0x27460368be113a2)))) (q (q (q (w 0xbca577c9cb0f3d 0x1e040888815115a 0x2c9642084b9185e 0x2d441c88c5318d1) (w 0x1bf44c087090e7a 0x1a4c2ab86ff11ee 0x20c443288050f02 0x146c42f835110ae)) (q (w 0x21043f58b250a32 0xdfc1ac860e964b 0x1b144ac87b512e6 0xd5c5e986ff0946) (w 0x215c26b87d116a2 0x16f446b851b102a 0x1bac34f883110ca 0x155c42083511442))) (q (q (w 0x1e044568c5f10be 0x1fac25c8453100a 0x22b446a4357964a 0x1f1a1abc4b906ae) (w 0xb521acc1db0aae 0x210216aca1d0cfa 0x20143c08d611462 0x22b42dc435786ae)) (q (w 0xd5c42f85a30972 0x2aa440a435788a6 0x25c233ec45306ae 0x41c57747b58d5e) (w 0x11be0b5846e8fa3 0xe246ac18b0ec1 0x285a46bc21d1212 0x15c2364909855a)))))) (q (q (q (q (q (w 0xf4c05482770d5e 0x127c30b43d3948a 0x155448046178222 0x1c442cf8a5292b3) (w 0x49c08e86de942f 0x15842cf8ac88dbf 0x285c6b1456194d2 0x294e07e815702ba)) (q (w 0x294e529845710d1 0x53a184c1eb0611 0x2412577c1491842 0x127424c837f07c6) (w 0x127c13344c18982 0x156c0eb84fc920b 0x156e1a68b3089fb 0x221443f89fb05a1))) (q (q (w 0x2c961a2842293f7 0x2cc61ef834d1271 0x11d425f839b0bad 0x2cce29f838c8737) (w 0x8a259bc27d12a1 0x2d2e2b9857b0486 0x2d460b9816917b9 0x26725b3c5f9063d)) (q (w 0x11d4545499d873a 0x2dd65a1881496d7 0xbba5c1c2930641 0xa862e482a10606) (w 0x1a7c3848bbd06ed 0x14542aa8df107d6 0x21a41ab884d1792 0xc042b781f885df)))) (q (q (q (w 0x286c5208bdd08e2 0x1f4c24f89950ec2 0xbbc1ab884d0222 0x21a40388d6110be) (w 0x294c3c08b750fd6 0x1bb443f832a85df 0xa8c01280068b93 0x194c169814b0c06)) (q (w 0x41c5f2831d0c56 0xd542828441092e 0x155c0ed88b10696 0x112428a885f00e2) (w 0x58c2028a050b4a 0xd5c42682ef1082 0x1fac3c08b7510d2 0x1e159883114a6))) (q (q (w 0xa8e5418803058d 0x1b4a177c11f1aa1 0x241a1abc6bd0262 0x241a3e9c4a9095e) (w 0x236a401c4b30962 0x144c42748318906 0xa543f081f70c2e 0x20dc421831b1016)) (q (w 0x7de3bb82f70462 0xa5442786170fc1 0x12c02a80c50a26 0xd5c3bb880b03ee) (w 0x309c17b818305de 0x7de41b884302d2 0x321c1f488e512c9 0x12fc160801b0536))))) (q (q (q (q (w 0x80c39386d50606 0x215c3bb85c11242 0x124c08382ef01b2 0x282c405818308e2) (w 0x13436986bd02ce 0x96c062827b03a6 0x20dc0fb823915a6 0xf5c1e583d11086)) (q (w 0x214424b87d31006 0x29c1dd808f103e 0x22bc0498831120e 0x31206cc7bf0122) (w 0x1b4c0258055079e 0x61c0c48ad302ce 0x29c45780d912ae 0x2443df8831120e))) (q (q (w 0x1f8202ac08f0126 0x202c18d829511ea 0x200c1ab8843106e 0x21440c381830fa6) (w 0x1ddc0b780df0126 0x284081801b01ee 0x23c02a80ef0da6 0x15604887bf115e)) (q (w 0x36643c8a7d1759 0x2b4c14988af12ad 0x30604780c082df 0x28a20c1c5dd06d5) (w 0x3ac1b541f794b2 0xbbe09385dc84f7 0x9f412185430289 0x76c6bf801f03be)))) (q (q (q (w 0x7e2e0829b042a 0x5160818d770581 0x85608080ef06d5 0x175a121c5c11239) (w 0x12a423742f78cf6 0xf2e17c8bf086af 0x11c42ea8bd70845 0xf4614f852c879f)) (q (w 0xfa609b812f06d5 0x11be026804b05b5 0x1e02296cb430035 0x188c304454394a6) (w 0x1aac49586b08c13 0x17f440489710822 0xaec14c8d6714d2 0xe1426d85a301be))) (q (q (w 0x6c20c89290702 0x136c28c81a30382 0x19ec20c8adc8cf7 0x36dc44687410c36) (w 0x17f440a88090b82 0x29a45e588070bf2 0x13c41a185528cf7 0x73428a84db15ba)) (q (w 0x15ac1ec897e8d63 0x13c2369c2271636 0x17723dfc8771b5e 0x6223e9c363152e) (w 0x114c404480380ae 0x1b4c1da487794d2 0x2dc43a7878b052a 0x2b1c24f873f1176))))))) (q (q (q (q (q (q (w 0x2bcc40a87ab0cf6 0x136c43b86ab0aaa 0x115c3b689b30a2a 0x19ee5348449100e) (w 0xada3d5c0e310b5 0x1cec30d86c1124a 0x29ca42dcac70e82 0x1aac2aa83eb177a)) (q (w 0x21e6387851509b6 0x223639d873d1266 0x1db44038071158e 0x205453484570892) (w 0x21dc355855515e6 0x19ec3eb851509b6 0x7d41968bc28cf7 0xd1c1d98bba865b))) (q (q (w 0x145426d895d1296 0x21de5f18d3e8767 0x136c2d187ff0c39 0x214c358822b044e) (w 0x1d762a9875c8fff 0x21da458c3cd07ed 0x7ac3238c7f151e 0xe22323c51509b6)) (q (w 0xe045e1894b0ffe 0x145426d856b148a 0xe265e585f9001a 0x9dc517832d0d5d) (w 0x11241c481f10ace 0x243da432d94d2 0x24a412a81cd0702 0x136c2d18bbb15ba)))) (q (q (q (w 0x174430e43898a2a 0x1d741b5838b0456 0xd0c1a381f50d5e 0xcb41c4850b0a12) (w 0x214c28a84db0b46 0x14545028bcb0bf2 0xe2633e884c865b 0x19ec323832d0cf5)) (q (w 0x1d4421b8876865b 0x168c16e82db0b3a 0x142628c8c4d03d6 0x7ac00685a30445) (w 0x30a111c51905e6 0x32e40e842f384a6 0x20464280d105e6 0x158c10c821d0096))) (q (q (w 0x2c6c0f5800d0446 0x167463a87f107b2 0x142413b8a450ea2 0xc22040c519065a) (w 0x31d4040815182a2 0x9dc52287510b3a 0x2062848519189a 0x8641c982f3077d)) (q (w 0x7ac00681510446 0x10dc35783d50792 0x225402b8519189a 0x7ac04088ef1822) (w 0xf143c540818a32 0x199a0a8c081001a 0x228c4f48c9d120a 0x19ac36b86d51116))))) (q (q (q (q (w 0x127c2e0809f0986 0x282c1b5421d87d6 0xa54460822399b6 0x1d3c3c582778a32) (w 0x11cc23a821d0316 0x1db41f5888f08e2 0x11fc28c85a306ca 0xcb44058537101e)) (q (w 0x20542e081510036 0x5460408809093e 0x54410ec449100d 0x1a8453941518102) (w 0x19c19f80e3046a 0x33c46308b46846b 0x9dc3a7806d0316 0x223c238847308ea))) (q (q (w 0xf0408785c1093e 0x14dc407847f0216 0x20541b2876d02a2 0xcb440585a30a32) (w 0x874040880907d6 0x2062298d5d0102 0x20428c84f9179d 0x54631a899a8103)) (q (w 0x876143881919bd 0x28ec57380df079d 0x26c2179c1ab0dda 0x1a845008ccb008e) (w 0xc260d580710caa 0x134a1c9c9f911a5 0x2ae452a43bf87ea 0x115c0068127023a)))) (q (q (q (w 0x3ac52a43c1880a 0x291a1e7c40516aa 0x17741e7815901f6 0xf042028457065a) (w 0x2adc5aa4159801a 0x1d3c03c83348783 0xce4535815d1756 0x170444784710846)) (q (w 0x102422b83eb093e 0x205429b80f70782 0x115c0ac880709da 0x1f5c196880b001a) (w 0x2cba1e0c8090102 0x1bb444588a30be6 0x11cc53386a10d3e 0xf3e2e0888f08ea))) (q (q (w 0x40c35f8ae70035 0x108c21bcba301be 0x11d41e78339067e 0x33c4447847108e6) (w 0x205429b849f0b82 0x202c407847f09da 0x14263eb807107d6 0x125c49988330a09)) (q (w 0xfac4b6888f0e5a 0x17722f9c5c10a6e 0x143437285dd8266 0x2fd420d8349156a) (w 0x342f984710faa 0x201c20287d71016 0x20241e0876d0a12 0x2052284c32d0102)))))) (q (q (q (q (q (w 0x168c2dc85090bf2 0xcfc21b84208a13 0x11c423984750672 0x1704678888f079e) (w 0xfac407847f093e 0x202c29b87d700e2 0x1b5443f8ba2879f 0xfac49c84c3069a)) (q (w 0x2334563443780e2 0x16cc35585550be7 0x191e196880b0a6e 0x62c3a78a6d0f15) (w 0x10dc44581a08cf7 0x130c19f833b0dae 0x127c323867b168e 0x205429b83cf0b36))) (q (q (w 0x1424224880709da 0xfac1e0876d00e2 0x203c23f800d1012 0xcb440580810fae) (w 0x23f21e0c5a3145a 0x8721e7c1f50262 0x114c554421d87de 0xdac0988a90886f)) (q (w 0x1426152896b11b2 0x60a323c30d14e1 0x376c5fa818387d2 0x19ee22484050926) (w 0xfa40c182ad0edd 0x1d3e2ad8b228dcb 0x50c235809f137d 0x124c5b0414381c2)))) (q (q (q (w 0xd7425984448ea3 0x2ddc4538606888b 0x1d36038874d020e 0x223c24b890f0d49) (w 0xfac2e08bf508e2 0x11242028a050dca 0x1d763f087eb0a6e 0x1d743c385f919d1)) (q (w 0x167c05b84408ebb 0xcb43ae476f85b6 0x187a3aec3c10102 0x2de2d189d3016e) (w 0x60c1b581f511f9 0x30544e086e48f6b 0x168c2028a050d4a 0x2dc53287b48dcb))) (q (q (w 0x2de1e084510252 0x168c1ad830f0edd 0xf043b1835b826a 0x2de2128bb7016e) (w 0xf04224835b0dc9 0x58c00d435b8326 0x974023872a8dcb 0x1c430389e711d6)) (q (w 0xbca3b7c1ab07d6 0x1d2417c83090892 0x109416b84f90a6e 0x25ac00d8bcd0f3e) (w 0xf041ad813507d2 0x4d43ca875d016e 0x2de1e0832d06b6 0x273c37083e50001))))) (q (q (q (q (w 0x18c431a84990cb2 0x27f45a78b77013e 0x1e2418d400180e2 0x2d421adc30f08e2) (w 0x1f1437086351582 0x62c3ab805506b6 0x207c00684f90002 0x1e54187807110a2)) (q (w 0xcb405b883707d6 0xb8c50e40018782 0x1d5c558818b1316 0x8ac0e9849f17ba) (w 0x40838c4b05b6 0x3441b8795061e 0x619680b70782 0x260459081a10e9d))) (q (q (w 0x195432d86ed1116 0x43c306864f19ba 0x367202ac0710216 0x1bb417986d30b66) (w 0xc2462582931056 0x41c02a82d70ea6 0x2dc1e0800d09f2 0xfac19685d30652)) (q (w 0x6ac29b8821046a 0x108202ac74905f2 0x1e4419c8223079e 0x2b9c68a847101be) (w 0x1d4c18486ed1476 0x2dc1e084f905ae 0xbe40d585371042 0x2204195410b8e92)))) (q (q (q (w 0x12f40d080e10e9e 0x1bb44458a3b15ce 0xfac0d583090ede 0xbec29b823500e2) (w 0x2c82087c74905f2 0x42c0878dad10f6 0x13e42e9832900aa 0x1561f581ab065a)) (q (w 0x26c4070804703c9 0x52c2448a0117ee 0x1bcc31a86571302 0x194a085c0710dea) (w 0x1ba43258cdd1bd2 0x1c40d589b106a6 0x43e071810b10ca 0x38c0878de90d3d))) (q (q (w 0x271a085c10b10ca 0x196415d80610532 0x52c316863111da 0x21943cf830f0216) (w 0xacc27c826f0652 0x1c41f581ab027e 0xa740238cca8217 0x273c15d80611362)) (q (w 0x18b431888ed0cb2 0x375403881ab0296 0xb5c40b88410bf2 0xf042d184f90216) (w 0xcb405b800100aa 0x21042fc87a480c3 0x1b7432d410b81be 0x1e7c187820b093e)))))))) (q (q (q (q (q (q (w 0xacc0a0810b04de 0x42e0838071027e 0xb6c1d681d30ce5 0x1e7c3e8830f0532) (w 0x1c409f82b304de 0x33a43c8410f820e 0x42c08788410bf2 0xfac0d583c100c2)) (q (w 0xcb405b800100aa 0x46c03c836a8003 0x1dc402ac15d1756 0x55a030c0f708ae) (w 0x2a4c2be405580aa 0x1d24179870b00c2 0x2edc5b788410a6e 0x15746be410b8ee6))) (q (q (w 0x199c23a84730cd6 0xfac2e089f9111e 0xbec17c8997021f 0x1e7c3cc85370e92) (w 0x1cd4087411b832a 0x1d2417d82f9093e 0x43e0d581950a6e 0xb6c0d0c1f506d5)) (q (w 0x115c090890914ca 0x46c187810f0f02 0xfac2d1810b09da 0x43e1878d048217) (w 0x336c0bd824f052d 0x42a08dc1010636 0x2041e080b70002 0x16cc532410b865a)))) (q (q (q (w 0x7d4355836b063e 0x48448482db1b9e 0x23fc2aa8795061e 0x127c3bb83eb050e) (w 0x29dc039836a83cb 0x115c02a80fb01d6 0x20dc3bb81e50eae 0x42c41b84ed10ae)) (q (w 0xf04040832d0002 0x13b43ee4001816e 0x2ad42fb842280ab 0x1704447847101ee) (w 0xfac29b84570c32 0x21fc1e18ba280e7 0x11c408d410b88e6 0x148c118888f177e))) (q (q (w 0x18641878bdd0b82 0x340c5874b0f0e 0x224408541e58ed2 0x130c2e086d5111e) (w 0x14dc3ec87e50c32 0x8d40f287dd07d6 0xf041f580730ed2 0x2dc02a87eb0a6e)) (q (w 0x20419680010fc2 0x1e4a000c3c10a5a 0x11c439040558a12 0xa1c1f780831502) (w 0x3dc5d5875502ba 0x170422b87df00c2 0x20d427683890a6e 0x2041e0884302b2))))) (q (q (q (q (w 0x1860008193065a 0x2bdc13e8d8b0635 0x14dc0d582f30caa 0x190450740738e92) (w 0x122466f8ccb0cce 0x1c40d5862d0caa 0x272c08d8d28816f 0x167c3238793061e)) (q (w 0x6ac68a83390842 0x2b9c23880df0fbe 0x20d405b86ed1476 0xbec17c80730892) (w 0x6ac42384f90e92 0x6c3ef80610eea 0x14dc04083c100aa 0x64c19680011086))) (q (q (w 0x95c33d883480e7 0x1540308073109a 0x60c980010782 0x2fd202ac0ef0665) (w 0x12644714061959a 0x79c145821880e7 0xeb46098d148103 0x222c4de40b78356)) (q (w 0x106a085c5370dda 0x6a08dc4050892 0x1ef459141599946 0xcec442887f139e) (w 0x5345a7862b0c62 0xb2423f809f172a 0x29bc68b41e58222 0x82e00085a30d56)))) (q (q (q (w 0x93e38585c90e11 0x8a216bcc0d1745 0x1bb44458545193a 0x15cc13082d70d7e) (w 0x14dc11a824f0afa 0x524443894285af 0x11fc33581430c9e 0x44404f829b0592)) (q (w 0x2b34592409f80c6 0xd4c219400f801e 0x170c4a342e3822a 0x1e0c2f7430988e6) (w 0x2f2427885550346 0x14d429b877709b6 0x127c000829b0b82 0x234142824a865b))) (q (q (w 0x190c307818d035e 0x18941bf8bad0986 0x21fc1e188bb05c6 0x1c9c397873108ea) (w 0xcb412185d9111e 0x4164847f0612 0xfac2e0849f0ef6 0xc6c13e8578811b)) (q (w 0x2eb41e1855d0e12 0x1dec164847f0602 0x90e1f58afe835f 0x157c2bc82810319) (w 0x90c1bf88d30c86 0x1cfc38788bb0986 0x11d40d788750e7a 0xb2423f888f08e6)))))) (q (q (q (q (w 0x170424f877b0002 0x22e436a41af87d6 0x17543bb84bf1792 0xbec17c81af0a6e) (w 0xfac2e0849f011a 0x1d9c1e28762811b 0x281404687728487 0x317c22987750a32)) (q (w 0x90c00d82570f02 0x23628c8a050ee6 0x1d446ed810106d5 0x92e4f48ca08487) (w 0x228c38a823d01b1 0x1aac26a824b0e4e 0x17cc2aa855f0aba 0xfac447847308ea))) (q (q (w 0x414d82c908fe 0x36629b849f0b82 0x14642d183650119 0x1dcc6178834811b) (w 0xa062fe8c6e847b 0xcb614083650ee9 0x1741688d2d196d 0x3dc119815d020e)) (q (w 0x1d24179867f0caa 0xcce29b87df0536 0x158407e8a1702b9 0x115c199801b01fb) (w 0x14540c987751086 0x23400085a3065a 0xcb428a84e28327 0x64c1c48b6f0eea)))) (q (q (q (w 0x66c26841938b46 0x32c45e8419b88b2 0xcce0658528865b 0x2fd407582ef0661) (w 0xbbe2028b610236 0xb2423f82fb15c5 0x8ca1adc2b70663 0x2c3419943c18246)) (q (w 0xeb416782d105f2 0x1d24343861b0dde 0x1ccc39682830536 0x29fc4b68a8b0036) (w 0x14dc1f582ef08e2 0xc041e087870f32 0x3404682c908fe 0xb3e0c9800108a2))) (q (w 0xfac545847105dd 0x9f400684510a6e 0xb3e0c982cf0636 0x55a177c1070465) (w 0x48c2ee8a6504f6 0x29a41678795080a 0x2cf88a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999542),(1,32039854985043496312889349),(3,138550613180540),(6,163),(7,981903479848206469),(9,107599010086621373790593045),(10,119860593524871),(11,138554371702932),(12,119860593524883),(13,1474612),(15,2535563674878353837876727033274409),(17,12102523333613684621382),(28,1040433780048076967),(29,136903627415685),(33,1261029338288168967),(34,4612149944718035689513),(42,896305396288897156),(47,180324604715015),(48,118761350348933),(53,1873519987390619665),(57,1540284404982276118),(64,1044962118888399012),(67,92369178460297),(68,15034097808),(70,136904701190168),(77,9150575965739267907732),(79,1182078346846541850575458190196417847210745865),(84,74357461319992923332534415),(86,716156463525953590),(87,609128766018722270408799862928),(88,62871743390167550533894278),(91,37782658411533966114103316),(94,932341889620869256),(96,7674638247921714266245),(102,155037179535383),(103,124824616366432827151122451),(106,571997517233665424536315781252),(107,10134642828),(108,5050894465307572598210773339791413),(109,623996137076612135549507199131),(110,118209647992979),(114,108097937136992260),(115,11363649242107861958661),(118,136351925542928),(121,120956547899525),(124,11437445230550093045801),(126,1121523315305259161),(133,1878069770868981828),(135,100616455315591),(139,25994340335139282386731012),(141,136903963369668),(146,972895729294188679),(157,968374537145335967),(158,3579082699059235029000),(161,144295842289559089480941568138818778996745),(162,104465752670353),(168,1950141653927010324),(170,421967749017621098016838501415330152333316),(172,1343540),(176,216057927393298),(177,8412530502476195242009),(178,155037515333659),(182,1139513522008613011),(183,8191151594932198842510),(184,8154397726069541183630),(186,120407194763404),(193,69823436044574058253271172),(200,197370525311070),(201,136904700592152),(202,548888),(203,222108194734179),(204,218259904036963),(205,9445854485756463653017),(206,196819494387799),(207,15101255861),(208,1040432130444902532),(214,16980385975),(215,41376906981795504939551104215082696728),(217,13134568224772871004165),(219,10773348923201055662084),(221,4612122915424159850521),(226,1261025489527685127),(228,8707894651363544899717),(229,1062975421308903557),(230,810742502202318980),(231,1026915284316102788),(232,1026919682631049348),(238,10920936384940078211079),(239,549495783079452719),(240,3800277004653611393031),(241,17614340000011127101951973209923690502),(242,11419163619995190346291624106210063443505585389572),(251,1720571877149884486),(252,193520556802135),(253,1035923583082487942),(254,70126183859670450447646854),(256,563006585048907817),(257,4612109404625277739030),(259,224307217989731),(260,999919526551478414),(261,41376927459830160175256884833294090265),(266,1220742),(267,99140034744109927093182485),(269,463918595743858696),(270,486411302160506897),(272,1153045214430691535),(273,120956950552710),(274,1806001728584532012),(276,32038674262801896899411984),(278,16980582553),(279,210014103363639),(281,14496768150),(282,3984951636813498490885),(283,1121522765952377038),(284,102266259734690),(286,9187523501475093987352),(289,1139547609419669638),(290,67299104108408413215215053980158861333),(291,11363685274753373192237),(292,1657368647431487533),(293,517249969381982002508687944186045084901422),(295,111527318024108413041164292),(299,1139537711398584407),(306,1720442132025958439),(307,210015110283311),(308,1121531562515169449),(309,140754468700322),(310,562164084249966782458080325710832329916441),(311,9335092931777203462169),(315,9187519001178901045393),(317,84122639843460),(320,136905708339425),(326,1022569303526504009374862876676),(336,1878034033922203674),(337,1044961022195441828),(340,972870438513442949),(344,1013430876867543236),(354,8744788123567038808212),(357,124826092322162295106363431),(359,9187518998429047955480),(362,18740379562070184911118358),(363,766327098276616451696929212334692220584961894597752176656),(364,520012603617721477036034394184955246100524),(365,104465886920854),(369,1540282755446136839),(373,1396149423549374486),(375,14496768023),(376,1013428674287050900),(377,1032507279370438801957878931497),(379,309521886043794948979329105940),(382,3910993503941745344556),(383,4575269945379467411500),(388,4612122919274396909628),(395,210015110357054),(398,170980971102246),(403,213861857525859),(404,138553766576195),(405,881516675039932465394288345092),(406,484580037223544979833145699940831389499438),(407,3689794720588882346055),(408,2535563662182935433296210846433284),(410,950348591616016516),(411,124804368744580),(416,1459221259950268420),(420,125358017388676),(427,1126023616599310495),(428,549495783549231145),(429,419248647384101933708902064080137991897092),(431,569519521387300352600518541447),(434,136905708339353),(435,126457663250566),(436,14056914439506230026321),(437,9798992004),(439,1130534363857469606),(441,12102523333613012975620),(447,15053020595190753755202),(449,9076811514592278274183),(451,32946955232168386186657838),(452,138555176222816),(454,1657384041869320233),(455,1540298698364862486),(456,6912983127),(457,166075741785529244452582701966620921004073),(461,114860939934234693262360653),(463,7220787912409933663549492291813412),(465,1932099771653791756),(467,9187487477084511199441),(470,11363649242107862130708),(471,9298203974172413337733),(473,9298280536465791975557),(474,6346441158764224741508),(478,2535563674877837207445473226784809),(479,9445746396616225038481),(480,118761685508249),(481,27716673615),(482,99517145039007),(483,128452427041132916653998094),(485,11363757331797789548564),(488,15385134050510213914643),(489,609138741169542768072821629087),(497,15053020599039849799746),(498,12987985061900783452168),(500,118209782145156),(509,1071984270166769830),(510,9076770979995400183955),(534,29319845686869884097708052),(539,16711950519),(540,69521167678161807717236870),(542,999917878962077846),(545,3121521),(546,74357461270451130555687062),(561,5839118384),(562,124826092304153396034289690),(563,14765555859),(564,8191322758108935544991),(565,1787965337627672585),(566,67707742001203571594543246),(567,104465886683271),(572,37480611536681379444654146),(574,4612140932570844307476),(575,1491011),(576,9445872504553489522904),(582,1013422626436186257),(583,139105000063181),(603,17181393061),(608,1010265462141159845005101645856),(614,7268791877096472420489),(616,9445854485756463677593),(620,16913375373),(627,8191327264458147291289),(629,1049457474527469716),(630,139103523110999),(637,1612349146651181143),(638,1612345298024521769),(639,1261090910469521416),(640,12618009843415246102553),(642,136904097587398),(643,1031445275443626117),(646,123160269267102),(648,262470492369517728868474404903),(660,2150098843603716459575852614696964),(662,1499188),(663,56631359103008),(664,972861642219069575),(665,118757188673605),(672,980559736200540834082450784297),(673,138550612819992),(675,37480722248663321169739820),(679,170982246170686),(680,14020912673430744506413),(681,138554371571884),(684,59485103001838242485635442527357485100),(685,1477234009930588168),(688,9187518998980683047044),(689,1044931881915957381),(692,8560320695475333529748),(693,16040706222),(695,1589822349669490710),(698,1720577375983206447),(699,8449626720234194182292),(705,9298203974172413665476),(708,69219305189674169667272909),(709,1909593318791725106),(720,194070715285542),(739,15054263590886797008958),(741,71939609694265668510605484),(744,138555311210682),(750,8523368657784919023751),(752,563003284903133216),(753,16980582625),(754,1022646678062650957788982468678),(757,67103315912816914985115793),(761,4612181473766536831056),(762,210013231112254),(768,1751936540138848260),(769,10920936392636995239961),(770,1769950938648330244),(771,2951794321361308139528),(772,3910993502292410744876),(773,1751958533056086060),(774,1823994134176776196),(775,1842008532686258180),(776,9224412492627606724791),(777,15385147558008749203476),(778,10920927384338228887577),(779,3800466176180469702681),(780,963862685744357416),(781,3547445),(782,1126035161940942995),(783,118209782268051),(784,3514641),(785,1769972931565568044),(786,1540282755446136851),(787,4058720597062372016160),(788,125908712800453),(791,3449113),(793,3514649),(794,3547417),(795,139104932823202),(796,3318043),(797,3350811),(802,51509734935509093791522631834990166022),(803,127005875388591),(806,3252519),(808,10330568524684251570196),(811,3547433),(812,3481897),(814,1950085029682266120),(815,14352044320389790793794),(816,14499618272979467206722),(817,1783483730447679532),(818,14794766178158820032578),(819,1819512527466643500),(820,1842030525603495980),(821,14942340130748496445506),(826,3121461),(830,138555177050236),(832,3137847),(835,3547447),(836,1153060607593480388),(837,1612345298024652847),(840,1261061223655587857),(841,196819494412375),(842,1771072099553707761684),(844,3252549),(846,136354073264205),(849,180877045629008),(850,136904097587350),(851,197367034945544),(854,1035947775090065607),(855,117661570228358),(856,623997043955529854551355359364),(857,1878068121400131634),(858,1945622115810689074),(859,1544801748974714930),(860,124826203002631686776643639),(861,123709488029855),(862,12282224787),(864,3449175),(866,3514711),(868,7895895594564756512854),(872,7895967656007152246870),(873,131403452096657),(879,9298127371192272715900),(881,963850593599782998),(882,8412152194057900466201),(883,1035908187637710950),(884,14499438108649850052614),(886,3416421),(887,3449189),(888,3481957),(891,1711436586065633340),(893,3449191),(894,3481959),(896,972895730301067399),(897,8412706209390170570900),(898,1657385142790660173),(899,1008886589873487968),(903,3481969),(904,972892978501722245),(906,1860053722890649650),(907,1040435979809554582),(908,24696938593),(909,1031448572636463213),(910,15385039458423552778281),(911,51177427936563469212387987540404125700),(912,990910675546087557),(913,51177427936563469212387987541813526534),(914,136354073264332),(916,209464347951152),(917,262474118076966323544475885574),(923,1116993323170717828),(931,9187514495383337353363),(932,563005482785480745),(934,4990007617582793082260203461935129),(936,139104932782228),(946,118760477499525),(949,9187478466033005797508),(958,7674638255618497020039),(962,136904298873028),(964,8117364618637360636044),(967,118207768879236),(973,126045163959114853190877234),(976,139104999997588),(979,1031445275376517253),(980,15237433991081509568534),(981,2150158270771006118239077379776518),(982,15906668685),(983,1153060607593480340),(984,15385147558008749203492),(985,8486430124843791212694),(988,31133566403653505653219348),(991,8560320698772324827284),(992,1396149423549374502),(994,1585320401323090000),(995,4501501006573151379494),(996,76171514145718918536790185),(997,1121520010662830181),(998,4612140935322240778272),(1001,40878466961410820707946165641032302727),(1002,1121518367771648162),(1005,14648255077280829849604),(1011,1400679964164538406),(1014,990907376675242008),(1015,15385147566807593812028),(1016,16040706239),(1017,1130538759152394406),(1018,972895727683575944),(1019,74357424381469331744276617),(1020,6530877072654057218190),(1021,10330933365181262250004),(1022,30528586917451534510006291),(1024,15436669071),(1025,8191250689517163757703),(1026,136904298406012),(1032,8449626711987857039533),(1038,30527590802285351592599560),(1040,3984933591627522580497),(1042,136354543165655),(1043,1031429330310701218),(1044,111233277801860082050605073),(1045,140749770604689),(1047,136349240836228),(1048,14698143892),(1054,13134644787066249322537),(1060,2150098843603716468584700197396484),(1065,127008962437301),(1069,309518258860444672981253660708),(1073,262474118076930293647676858374),(1075,1387177408666705956),(1077,1585320401322582033),(1078,16980590828),(1079,2892057),(1080,968378385771700374),(1081,1117016417277452433),(1082,210015110283326),(1084,128460470519690019455377416),(1086,108313439240333),(1087,3383639),(1089,1481735960290443286),(1090,3383607),(1092,18740379584583234373206036),(1093,3416445),(1094,14131327483777693523976),(1095,37783433354953239219109968),(1097,1396146124611772457),(1099,1013430327178821791),(1100,1603350193733673028),(1101,1544786353395785750),(1102,1720442134777831503),(1103,138003475005588),(1104,1396149973036736534),(1105,3383679),(1106,3137917),(1108,84122774044758),(1109,4612235518062315143248),(1110,141303955292256),(1111,105014904504479),(1112,131406673617100),(1113,4501469478079372591136),(1114,1855536379099480096),(1115,16624574878776999966588936),(1117,3514721),(1118,210015110414430),(1119,14094852763866106617878),(1120,8560329678483520364679),(1121,210015110414398),(1122,1459221261091119108),(1123,16577372308),(1124,102266461036706),(1125,1076462577402609826),(1126,210563859578960),(1127,125906229543045),(1128,1107986125593821247),(1129,262470492037476332793191841836),(1130,9297807599672186118169),(1131,70126220771179594251575432),(1132,1482899),(1134,16980582562),(1135,1008890439170834528),(1136,1860096053819924562),(1139,3800452651637692342313),(1140,139102718148756),(1141,14508622630536774728990728),(1142,3416373),(1144,3449129),(1145,14966120535),(1147,3383655),(1148,4612172463818771251236),(1149,210013231210558),(1151,563010432869728304),(1152,495449291633442864),(1153,1040432131183157383),(1157,188022595969046),(1158,5050911796774265298680938992312417),(1160,8707908163813708087502),(1161,1540282755445891091),(1162,1391681012522254396),(1163,37783433282875301464145940),(1164,1013430876867526815),(1165,120959500714117),(1167,1433767),(1169,118757524570245),(1171,14698610884),(1172,9298203974172413624516),(1174,3023145),(1175,99515802632216),(1176,188023401308247),(1177,3449161),(1178,2892105),(1179,3579082725450534092808),(1180,3579091732649788833800),(1181,4501428926438655279142),(1182,716156463324733575),(1183,120960776331397),(1184,4612140935322240581664),(1185,767611684168060962188527058950),(1186,4612235510914549940301),(1188,37783433305410893599178784),(1190,1387141674270367780),(1191,11990861078954968186946),(1192,936845489248256133),(1193,100617461989524),(1194,139102919516319),(1195,999903583431549070),(1196,1076413643564236848),(1197,1396149973036736550),(1199,1724931989905834064),(1200,105015642619928),(1201,1044961022798831685),(1202,28412966863738020437475350),(1203,11437445226701668032534),(1204,14056914439506230026281),(1205,12282404997),(1206,208915598712924),(1207,13134568224770857803817),(1208,9076843046387410649286),(1209,195719848419405),(1210,1026920778988101686),(1211,1715905546580041766),(1212,193520556802080),(1213,140754200363223),(1214,138003474841748),(1215,936845491127328910),(1216,3514697),(1217,3578974621465345032200),(1218,1711436586065633372),(1219,1477224662940590105),(1220,130307430326404),(1221,1585320401456857105),(1222,1787965337157812228),(1223,17181302951),(1224,1333157301674344456),(1225,67102135280663800927477910),(1226,3579091711206292111377),(1227,117658348167263),(1228,66498594654009828322672776),(1230,1711436586065436741),(1231,436900845599621152),(1232,12282405028),(1233,1044961022799282309),(1234,180326148710470),(1235,1333088032240377873),(1236,1026913082406707240),(1237,210019539697774),(1238,210014909079601),(1239,180326417088520),(1240,1477234008789426201),(1242,12752068753),(1243,139104932790455),(1244,3579082725450399875080),(1245,180326417088580),(1247,14610298737421724516418),(1249,139104932782233),(1250,229255355867172),(1252,2531609),(1253,1121496924475875478),(1254,139104933036264),(1255,3481929),(1256,306258520033099793),(1258,139104932921575),(1259,7674561686727914750087),(1260,3210102794234831904775),(1261,1108009767241474203),(1262,92368640614409),(1263,9335097462319832473764),(1264,1139547611433074904),(1265,1441855),(1266,12282364063),(1267,30527332484809677464608790),(1268,1711436586065240109),(1269,3800421122591674408982),(1270,93702598165064096694992915),(1271,26296165957179615255666708),(1272,30527332525343723378384916),(1273,17181941996),(1274,93695551441256352915464217),(1275,563009333962194992),(1277,15237402456538739040278),(1278,1261030437799796758),(1279,10330415389651463372805),(1280,10920927384338228887560),(1281,1860016886029533206),(1282,16712007895),(1283,70126220951342823417462991),(1284,74357719601440902302318798),(1285,14765252755),(1286,1878069770868981796),(1287,10330568516987066195975),(1288,1661854653530554376),(1289,118761685811348),(1290,3137895),(1292,9076784491345179041942),(1293,125356876406952),(1294,1333091880732508185),(1295,69823657410009289765150852),(1296,15237506057473788264470),(1297,17181425713),(1298,9187487476534352683215),(1299,180324604715016),(1301,140754200477921),(1303,1121523316177813670),(1304,16711950551),(1305,8523409190731657134287),(1306,9076811514592278274246),(1307,1026939474309972100),(1308,74961592143371466979074180),(1310,981897982155833478),(1311,1612345297286389801),(1312,125359090999464),(1313,74356280534697629862477956),(1315,136903627669652),(1316,7464194160325460987491691713216556),(1317,210014908588079),(1318,563006585048530982),(1319,567659611894114294978831787170373013356594),(1320,139104932855904),(1322,534855082711522775972787028022),(1323,24025817155),(1325,990904628299333777),(1326,1153045214363582623),(1327,7748727293939270622022410609287230),(1328,13134568224771730079753),(1329,202315508604967),(1330,118757524684933),(1331,1477224662806372377),(1332,136904701681880),(1333,59378191638545),(1334,140748361293969),(1337,180326417072136),(1338,1126004372998078623),(1340,17181942010),(1341,9076843046387410083975),(1343,14496997529),(1345,15235195044),(1346,1076479072627450006),(1347,180324470497288),(1348,1711436584253612092),(1349,563009333223882800),(1350,9076622340864987152546),(1354,1612349146651090982),(1355,609136625549358428175966994583),(1356,7674638255618496987271),(1357,120957890150545),(1358,463909247747497992),(1359,1612349146651205670),(1360,8117427669032143896721),(1361,999899734335545494),(1362,8154253593838028390533),(1363,684626311486185496),(1365,1134986279256465449),(1366,1035907085977919529),(1367,792725353370058887),(1369,1153018273174143135),(1370,14765719699),(1373,135804182798469),(1374,100616455315609),(1375,972878135497531540),(1376,1261089810957910024),(1377,1130533264211607716),(1378,16711950526),(1379,1720443784515035223),(1380,12148162713),(1381,1153060609405518005),(1382,14832746629),(1383,2150190453584585897409895756611588),(1384,549495785898360864),(1385,102266460979345),(1386,14647012062339038109700),(1387,1612345298225913897),(1388,139104060407987),(1389,106695821116695312054034440),(1391,11363757328498919055401),(1392,137451504312479),(1394,9335115471767049961634),(1395,15385071001762416369684),(1396,136352194052112),(1397,140754200223897),(1398,7932955736241568268423),(1399,1012719580152844817852717539348),(1400,118209782390943),(1402,8191210140077483237511),(1403,1333091880732491801),(1404,120960776290485),(1405,1117015317564457119),(1406,196819494412358),(1408,11437373169107428777991),(1409,792728651904958600),(1410,15827698258649697951764),(1411,999917878961578119),(1412,195729983045699),(1413,1333206229941796889),(1415,208915598712892),(1416,17181311039),(1417,8302025743848468373649),(1418,125359091237045),(1419,208915598762076),(1420,1711436584052031547),(1421,16040730798),(1422,1117010915759415428),(1423,227057540644958),(1424,195720251220004),(1427,262472003526792244406432153644),(1428,210013029621815),(1429,120960709066900),(1430,120960708026389),(1432,3579091736498683510792),(1433,1657393387718156329),(1434,972870439318790277),(1435,936828446616625201),(1436,120960709066933),(1437,139104932888791),(1438,210014103388219),(1439,121505699561488),(1440,9076811514592278274198),(1442,3579091739247529984008),(1443,3579091732649654616072),(1444,544758600627463339920993755144),(1445,911157118285149348113598971920),(1446,74961370777932934717628548),(1449,8449613206687204286623),(1450,1026939476390346884),(1451,1387137825576951828),(1452,1076480171736342663),(1453,193520556818524),(1454,14942340134597927993410),(1455,14610298741271156064322),(1456,136903963369620),(1457,14508622639543973983731720),(1458,1657393389127729200),(1459,16980582590),(1460,10939588632),(1461,4612172460518827204656),(1462,3579091711206761898004),(1463,139104933036185),(1464,1585320401456799761),(1465,4612172460519766851664),(1467,29319919473851127208026134),(1468,4501501003276764282912),(1469,120960037585041),(1470,1482930),(1471,6493970066010503446663),(1472,120960776290457),(1473,140750240456849),(1474,563009333962178640),(1476,972895729294188692),(1477,463918593596334088),(1479,609136020532996765649718132870),(1480,1589822351347433494),(1481,1540298698834763798),(1482,4612122917624860639254),(1483,1603411766250586180),(1485,124809335308436),(1486,139104933036248),(1488,74357424381469331744276614),(1489,56826646987983072070380302455355416580),(1490,972870438916137095),(1491,1556529),(1492,4058720595962860273696),(1493,118757524668551),(1494,262470492037476332793527459884),(1495,1139548160047939757),(1496,1139548159443607725),(1498,106393368089208984949096488),(1499,14563328024),(1500,84122707042437),(1501,1121526065091354820),(1504,1108004270018969750),(1506,8412706208290927378564),(1507,1031448024223162516),(1508,1121527164602982497),(1509,140754200355045),(1514,140749971931281),(1515,13134969048988199067689),(1516,549498535080083536),(1517,139104932036704),(1518,104466088214673),(1519,463918593596399633),(1520,180324470562833),(1522,1860043277261529129),(1523,540419908405385789073630399235132445892629),(1524,136349710721158),(1525,1603340847884836900),(1527,252559716987521837668862312452),(1528,1387141674270367764),(1529,1121520017173348568),(1530,120960776290437),(1531,1477236209624621061),(1532,118758598451333),(1533,609138438975003871658447847592),(1534,2072757),(1535,163284859355184),(1536,26297162157935633918795784),(1538,1121520017173348505),(1539,1612345298024448007),(1540,16040706225),(1541,77379554463060768196911254),(1545,2924853),(1546,9076770979996205965462),(1547,1121520012542263444),(1548,8412679160296561352741),(1549,1855516035382657044),(1550,36875853429412795251048468),(1551,1153058409308528856),(1554,1711436585126060123),(1558,202317522280496),(1559,136904768757913),(1560,17180385329),(1562,9076798002144061571207),(1564,139104932790487),(1565,136904097587335),(1566,74357498236005669179801735),(1567,74357461301979076927676551),(1568,9076770979996205637767),(1569,4058770140507771895876),(1573,1040432130780577942),(1575,74357424381469331744546969),(1576,74357129229057803783684231),(1578,96768567296159),(1579,1130525566757953671),(1582,1008926177124515936),(1583,136904701575337),(1585,7932955736241568268438),(1586,120960037634193),(1587,140754200477849),(1590,136904298651801),(1595,130306893258900),(1598,8191327264456335212694),(1601,2951794321361308123144),(1603,14020088513049064284205),(1605,32040076413534073967444034),(1611,140753394712749),(1613,3579091711206292094993),(1614,1711436585125765173),(1615,9076870067985173766183),(1617,1482916),(1618,11363649245956488470569),(1620,10330415394599735599109),(1621,11437373172956055117849),(1622,37782953658532082238308398),(1623,196825936879717),(1625,140752589668568),(1627,10920927384338698674184),(1629,1400645875143065608),(1630,1477237308465479748),(1631,210015110357086),(1632,1391638675888308249),(1633,202317522141229),(1634,1153058408905498777),(1635,16624574865262901811396628),(1636,14765211781),(1638,114861530230045052840542285),(1640,1747451636101980164),(1641,125908847100037),(1642,1612356293946564646),(1643,227056064118822),(1645,14765138053),(1647,1333088032106160145),(1649,18135916674775919785852948),(1650,59847953106113079178043527),(1651,227056332455986),(1652,17181368479),(1653,59847953106111429574983815),(1654,210013029638203),(1656,5839118344),(1657,1783483730447704105),(1659,1387141674538803220),(1660,13208364209364596613161),(1661,8707854109071898083473),(1662,15237573608719084118071),(1663,1540278906819895303),(1664,9297875169613139968124),(1665,116011228913830),(1667,1035947774888738918),(1670,981897982156013608),(1673,74357719601440902302277839),(1676,8117351107838478549137),(1677,860288145685758111),(1678,105015642783906),(1679,1657381293090275375),(1680,10847144917140509089798),(1683,140748831080607),(1685,210014908694575),(1687,1116993323573371012),(1688,75264155684703894810968198),(1689,9076843046387410387110),(1690,623991905946860888497117528197),(1691,1477234005500821509),(1693,563006582968270886),(1694,70125593671962976278880422),(1696,16980574433),(1697,136349105725449),(1698,1116980129031184516),(1699,1117016417612955807),(1700,18135842811238431282331656),(1701,51509734994936261081140763764432666646),(1702,9445872502353861918882),(1703,1130507972356915350),(1704,8412404431376664789092),(1705,136904768807137),(1706,136904701649065),(1707,1855542427017584676),(1708,815247201408401556),(1712,463918594066292761),(1714,7748727289708029658852625431715862),(1715,1153058410315161769),(1716,1112516666678870180),(1717,1603372184301789285),(1718,574473093641755076055350427813),(1719,1153058409174204585),(1720,55012655588442697659498521),(1721,1657385142521823249),(1722,6913007703),(1724,4575269945379467411493),(1725,126457864577158),(1728,1139536064816021652),(1730,90720045269125),(1731,117661570228367),(1734,4990064567963310287404147288637574),(1738,779213455915909267),(1739,1391626030229389320),(1740,136352261046434),(1741,6862963503626974257287),(1743,17181900983),(1744,17181900854),(1752,972878135497531528),(1753,15089733919008555704326),(1754,1044961022799651021),(1757,1112514466782847108),(1758,124825649622825273462874167),(1760,11363433067675876753413),(1761,9445746397716005118097),(1762,77380403053827703516528799),(1763,136354878718039),(1764,3023159),(1765,990900231460782224),(1767,124807321936022),(1774,8191286718314182787217),(1775,62568921720526025079791752),(1779,202317522370637),(1781,125358352932996),(1782,124830114095222513684111382),(1784,124830151204845509595815961),(1785,8265105224756295360647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692545 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3dc0ae87110dbd 0x114416784050466 0x2e440fc42cf9386 0x1c84388847107fe) (w 0x127c3cf8d010667 0x8cc07b810702ba 0x168c22b8b9d1082 0x2dca1e7c2cf0326)) (q (w 0xa140c64489893e 0x21d42be84c3175a 0x1cc4451870f1176 0x170412587270e5e) (w 0x198431e855f093e 0x11fc2f985270aba 0x1d9421142858592 0xa1400d80f70ac2))) (q (q (w 0x223c238847308ea 0xfac2e08001093e 0xf3c22b85370326 0x57403c8752850b) (w 0x3dc2be82871152 0x1d24179870b0466 0xa143ee80fd0036 0xfac167808d0a6e)) (q (w 0x1e61e784570326 0x55c6a881070665 0x3dc24f815d1756 0x29a41678079106e) (w 0x13aa03cc19308ae 0x3f608182c10b3e 0xd0c3b188b11531 0x14d413e8aa71776)))) (q (q (q (w 0x12e424f85f311fe 0x2f246c68a7b0aaa 0x136c00082c9084a 0x1da41f585a30a2a) (w 0x1e040c9808d00f2 0xa1603c851513aa 0x1d2417c82fb035d 0x1da40c9801b0a6e)) (q (w 0x1ddc04684ed0f02 0x29020d7c079050a 0xfac29b848908e2 0x1ddc2768781035e) (w 0x64c03c808d050a 0x177449784ea835f 0x10145db8a050ec6 0xa1603c81af0ee6))) (q (q (w 0x37c3778bd7148d 0x17044b682f70e5a 0x88a167c1ab0a6e 0xb3c3b184710bba) (w 0xbcc385857d154e 0x1014142801b0e92 0x6bc3b98537176e 0x1e43b4819307d6)) (q (w 0x12cc282408d811a 0x2cec3b9419386ba 0x1e43c084dd035e 0x89c358408d811a) (w 0x6bc5028772850b 0x1e404687770a2a 0x236160801a80f3 0xb1207ac0f50035))))) (q (q (q (q (w 0x28f20d7c59f0826 0x3f42dd42c5802a 0x125c28240fd8b46 0x3f607e801a859f) (w 0x162a162c0190589 0x2a12179c4df0de2 0x2fea17bc35d152e 0x22da199c50b123e)) (q (w 0xccc1e9850f03a6 0xb241e287df00e2 0x1e4c0888425001a 0x68c00080790b46) (w 0xb042ce82991946 0x1d521aec01b0206 0x210c5ea8537043a 0x146428a85b30fbe))) (q (q (w 0x3f4006807906ba 0x328c0d18bfd0712 0x6c08182c1054e 0x143c1e9850a86bb) (w 0x3c40f6836a878b 0x346ac8d33020a 0x20d2078c0811506 0x41607e835d0892)) (q (w 0x69e14181a715ed 0x41607e84530209 0x1c4c32b89910789 0x128424d8cad0ae6) (w 0x8bc45e83050f22 0x68c44683eb0be2 0x112400382a30b82 0x2f2c5e485f90aaa)))) (q (q (q (w 0x58c03884db0a2a 0xb2423f85a303fe 0x12e407e80790002 0x1f720b1c01b020a) (w 0x58c07e82a38892 0xc6c53a88c882c7 0x29ec46b435d915e 0xdac118828b0b3a)) (q (w 0x40c46c8d590582 0x146407881bf001a 0x6c0b180f18b46 0x3c6078801a82c7) (w 0xcca0a2c1450e95 0x9342ce82a71196 0x168c651831b0582 0x37c00680010592))) (q (q (w 0xc0434881450ca2 0x127c6f882030c56 0x6c00689d5000e 0x3c408281630222) (w 0x12da003c00100f2 0x14542d98ca31436 0x3f400d80f1000e 0x69c496838c800f)) (q (w 0x11cc2e1888e81e3 0x220c2ad40fd8932 0x32b2082c49d069a 0x8bc00041458aba) (w 0x1edc46e41638aaa 0x1c159826f034f 0x34f2126c079027e 0x15ac604897104ea)))))) (q (q (q (q (q (w 0x121424a82c484eb 0x936224824c8583 0x19c4ff89c901cd 0xf7c2b286268667) (w 0xe365af89bf0cc6 0x279a199c0e30665 0xb4a1e7c10d03b2 0x23b444283ad0282)) (q (w 0xa6c50086550ca6 0xcec4df441380e2 0x17d45fb8a67131a 0x19dc45189cf11f6) (w 0x50416683ad0ce2 0xa6c164847f0212 0xeb20a0c41307d6 0x4044c444859b2e))) (q (q (w 0x17e43d789f30d12 0x1e4a244c493049a 0x307c24444958bba 0x1212126c24d0bf2) (w 0x15f2244c0e300ca 0xb4a1cbc96f072e 0xa6c343861b06b6 0x138e2ae8bac86b7)) (q (w 0x18460a81930271 0xb242d1800b0012 0x112403c813f0002 0x124400c4061880a) (w 0x250a00cc0d5156a 0x121206ac635038a 0x64e3c3813980e2 0xecc17b82850ad5)))) (q (q (q (w 0x168c26d85151792 0x1c15980010592 0x7162248c5f049a 0xdac2ee81930f29) (w 0x10145e083fd020e 0xd8c02a419381be 0xa6c2d18b550326 0x101403c8001000e)) (q (w 0x714224800d18be 0x38409c405580c2 0x5060ec83310282 0x79c1458d6d0101) (w 0x17f460f4081844e 0x643834193889a 0x18462f87d3140e 0x64c3dd8449080a))) (q (q (w 0xb242d184db0a2a 0x125438340198002 0x10140308b5501de 0x134a0c9c0190892) (w 0x122c3c280611bd6 0x64c2fe844d080a 0x1aa00cc0550032 0xefc06f875315ce)) (q (w 0x37ac49380150846 0x20dc2458ab50dc6 0x404203800e802b 0x20dc29b801517ea) (w 0x134c11087dd1832 0x122c2298c5f183e 0x9344208079000e 0x1e4200ac5fd0032))))) (q (q (q (q (w 0x37cc51740558032 0x2284169830103a6 0x36344fe862b110a 0xa6c16485a30fba) (w 0x145426d8079000e 0x6400a88351792 0x105450540618002 0xe040f687c90dc6)) (q (w 0x317c1d78275078a 0x145426d824d0b46 0x6400a88351792 0x62444689aa80d7) (w 0x21042e0855507ae 0x1e43ee8071049a 0x36340288061020e 0x2f2428a805500d6))) (q (q (w 0x136c00c8015106a 0x15ac2d180010592 0x1540358d8d03e6 0x5441a8bc90a2a) (w 0x416484db0032 0x168c02a83c50b46 0x6400a851509b6 0x1ac40b786d280ab)) (q (w 0x2405083d3187a 0x1e443a9806b1b1a 0x416485a30316 0x93400382b300f2) (w 0x2f2428a84db0f6e 0x15400c8015106a 0xc044bb85d680ab 0x1f7413b89b508e2)))) (q (q (q (w 0x1e442e085370826 0x9344208001000e 0x62c3a98055106e 0x6403c8015106a) (w 0xcdc6ca81d080c3 0x23042b18219082e 0x317c14a83c504ee 0x1e4415985a30a32)) (q (w 0x62c3a98055000e 0x6403c8015106a 0x1d22035c06103a6 0x18403587dd0282) (w 0x14dc11a883b0536 0x15441b824d1082 0x5441a80070002 0xe32030c01900f2))) (q (q (w 0x11cc23a8667060a 0x38417c860d131a 0x1d2407883cf1282 0x11fc3ee8c1913e2) (w 0xfac41d829b0592 0x1ae41b8537046a 0xc1423984750719 0xbe415a86671282)) (q (w 0x506164847f05f6 0x2d7c393855d163d 0x17842ec8473137e 0x18344c681410f9a) (w 0x8d4164847f01c2 0x2fc20a0c5c10a6e 0x34aa0c9c5d90cea 0x716182855f119a))))))) (q (q (q (q (q (q (w 0x198c4318ad5198d 0x5040c982fb05f2 0x8d414d82c908fe 0xfac29b85c1038a) (w 0x18ac0238a028283 0x434031814d0c0e 0x1ac0ff8141021b 0x1c14d84f900c2)) (q (w 0x20ec12688410002 0x5441a83eb00f2 0x5600c8055106e 0x15cc2be82610ccd) (w 0x222c3878551193a 0x14dc33f868311da 0xccc04f81e48033 0x1560888b950536))) (q (q (w 0x18600a85270be5 0xcec4bc810b0dad 0x18402a406b88ea 0x54003800109f2) (w 0x1e403583eb0a6e 0x14a42138ce680ab 0x1ff430382f90c56 0x3c44f389fd16ee)) (q (w 0xfac02a80710e92 0x14dc08882c908fe 0x414d80150666 0x18b202ac079000e) (w 0xbec17c8529138a 0x1d244f387fd029a 0xb2423f80710356 0x1ae14d83330222)))) (q (q (q (w 0x27e2fe8d270f31 0x1fba085c8470fca 0x250c33f801906da 0x18c374860d0c96) (w 0xb2423f814d0292 0x50614d83330a6e 0xcec2c085c304d9 0x222c3f785510dee)) (q (w 0x11fc316862b11da 0x5020c9c5370592 0x4440c9814901c2 0x98c431414180d6) (w 0x524315888505a6 0xa6c00280e11112 0x25cc1f0824a800b 0xd4c67f810d071e))) (q (q (w 0xcac1318c2517de 0x221443f8cab05a6 0x18b431586ed1116 0x14dc08882c908fe) (w 0x436035829b0666 0x19fc00c86ed14c1 0x1ba4306864b1286 0x5340a48063056a)) (q (w 0xbec17c8005021a 0x154035810b0282 0xb2423f84f90666 0x1e400a81110536) (w 0x14dc003800d0002 0x1ae28a8d5280ab 0x2435882271a65 0x363400382b3049a))))) (q (q (q (q (w 0x136c00a84250a2a 0x43600082c90b46 0x14646f8849f1169 0x50600a80790002) (w 0x5244bc84750285 0x1a1431988bb029a 0x2f2408681d305a6 0x2e540a087e10fca)) (q (w 0xa6c164847f07d6 0x1540008111000e 0x1f7a0a1c079002a 0x7463f0819380d6) (w 0x2fc40b182fb0c45 0x18b431588ed1146 0x250c32586e90292 0x98c698850b007e))) (q (q (w 0x13e465582d303a6 0xa6c164847f0b46 0x540888425000e 0x136c28c800100f2) (w 0x6f445787928293 0x1d5414a821f0636 0x17f46b341638a32 0x1b400685a302c6)) (q (w 0x1a14319814d00ba 0x5400081110292 0x1540a181d100f2 0x17f469387948293) (w 0x42c0a4884302c7 0x154006814303a2 0x100c0b280ce8217 0x27bc0d481550fb6)))) (q (q (q (w 0x198c3338be70c72 0x75443f82c908fe 0xa6c088888505a6 0x1ae0358846819f) (w 0x11da0a1c8510e32 0x1b340cb84c10d72 0x3844c6860d0c1e 0x338c0d485db0a7a)) (q (w 0xbe443385c5193a 0x2b7c5808143019e 0x222c442870f0dc2 0x18ac318863511da) (w 0x42c038814d0c5a 0xb2423f84f900aa 0x1e400a81110536 0x322a02ac0070002))) (q (q (w 0xdcc2008a73069a 0x65c34b8cfd0682 0x14f4070860d0c02 0x32745f881a90bb6) (w 0x33c17c88670b8a 0x22144e78adf1602 0x18ac31888ed1116 0xa6c164847f0c5a)) (q (w 0xc0c655410b80e2 0x197c6684143910a 0x526082847314e6 0x183421781970d6d) (w 0x11dc1a984011512 0x176c34b86cb06e6 0x261c2b8820e82cb 0x594300835303b2)))))) (q (q (q (q (q (w 0x32742ed853d0292 0x50c39386530d3e 0xb2423f82f90b8a 0x38408880710536) (w 0x50e085865101c6 0x1a644c6835306e5 0x194c34f820f19e6 0xb2423f80cf0a52)) (q (w 0x330456f414980e2 0x5220b2c283034a 0x50c32880e301c2 0x42e14d81650216) (w 0xfac10584bd1155 0x1ac02a801500f2 0x149c42884db0a2a 0x13e408585250a56))) (q (q (w 0x1c00a80790002 0xe41ec895680d7 0x9d4180890d0da6 0x1d6c0dd8295078a) (w 0x211c0c58bc90f32 0x1f9426d8515013e 0x1e400085a310a2 0xe60068015084a)) (q (w 0x11cc46986c10a01 0xe6c181873b13d2 0x2b1c39386d5097e 0x37c424f81bb060a) (w 0xfac164847f0b82 0xe428a8bc90aaa 0x54000800700d6 0x26d201cc07900aa)))) (q (q (q (w 0x1f843ab81bb0602 0x154000818b0072 0xe60358079002a 0x1f84421800d02c5) (w 0xed204fc03900d6 0x102406d80ef0f7e 0x1e4c1e281ed06d6 0x168c6b385fd075e)) (q (w 0x93400382b30592 0x340008015084a 0x27c0c9851509b6 0x91201cc06b0072) (w 0x2f840a580190676 0x9dc3aa806d07de 0x18cc362896d08e2 0x1a0c342888b139e))) (q (q (w 0x1e4c0e982d30cfe 0x168c42380811a66 0xa6c15982c908fe 0x540008111000e) (w 0x1ae01c84dd00f2 0x1c1f5806101b1 0x1aa030c537002a 0x1ae01c80611aaa)) (q (w 0x1f7c1f586190415 0x109403c806b1aa6 0x1ae01c8537002a 0x1a040c47505ad) (w 0x1f9401c801501b2 0x27c14087de813f 0xd4c4d2409f8b46 0x25b4182886311a6))))) (q (q (q (q (w 0x32ac1698551193a 0x186c1e189810e5e 0x1bcc37884010d0e 0x137c17986f50dd6) (w 0x44414d82c908fe 0x27a06cc5c10a6e 0x1d042ba40db9aaa 0x1a0c3438b270e1e)) (q (w 0xc6c1808cab0406 0xbec17c835d051e 0x3408882c908fe 0x42e3c985c1108e) (w 0x253420081b11759 0x186c1e187151956 0x2c3c39987270d0e 0x170406c833b0216))) (q (q (w 0xa6c164847f09f2 0x1e400a80070002 0x13542ce85950a6e 0x18406d884700d6) (w 0xb12030c039013e 0x134c1108423074a 0x1ae06f848b14ba 0x2744315833f0519)) (q (w 0xb141fa874b0ff6 0x29742698221092e 0x1ac088848b1966 0x13e42fe84530f0e) (w 0xe403c80150002 0x223a035c0610a32 0x3f42e0849f0102 0x1f7c0c5853707d6)))) (q (q (q (w 0x18428c87e500d6 0x408882c908fe 0x1e400a8055000e 0x11dc58b40618072) (w 0x1bc4385872f0e32 0xdec1be8b210dda 0x3844c685290d9a 0x122409c82f903b2)) (q (w 0x6ac3a4841302ca 0xb2423f803900c2 0x1e400a81110536 0xe602a80070002) (w 0x177c198841313cd 0x26341a689bf08be 0x15fc2c289d90862 0xcac4b784e10676))) (q (q (w 0xd6c36386f50e66 0x4e424481ab01c2 0xa6c164847f0a6e 0x273c43c40558222) (w 0x4340e982d30d06 0x1c14d81ff00e2 0x5403c80010222 0x93401c83891792)) (q (w 0x11c40f6822280c3 0x1e7c3e283c50ec2 0x37c40a086d50316 0x136c28a80610fd6) (w 0x109433e80010b46 0xe241f58079002a 0x9da030c24d0072 0x1e7c3e2876108e2)))))))) (q (q (q (q (q (q (q (w 0x37c40a086d50316 0xfac03c80010a32 0x5412680390712 0x33cc174889a80d7) (w 0x1bac65b8ca50656 0x1502040c6530ce2 0x21fc45180731652 0x104c0ec898d0102)) (q (w 0x11fc24f8b77049e 0x12241f588650592 0x4e40708071020a 0x54088806b0fd6) (w 0xe41c4806110ae 0x1c000829b049a 0x91c2ec400180f2 0x2b7c067400785f6))) (q (q (w 0x2f9c33140158536 0xb2423f8adf17e2 0x17f465940398536 0x1ae2458ab480c3) (w 0x1e6206812d087d 0x27ea040c5a51469 0x1c240ad8dbd020e 0x155c54e857b00ba)) (q (w 0x29b413e874b07de 0x1f8c1a887a3064a 0x27e22c87870002 0x17f404f8cc50fad) (w 0x33e18188a0813f 0x2a7206cc48b0441 0xc943a589dd04fa 0x43f187a314da)))) (q (q (q (w 0xd4404f87690bfa 0x106a04fc0010fc6 0x28c43ee40db8c52 0x32fa04fc787013e) (w 0x35d415140fd92be 0x27c3ef80010fc6 0x14dc29e8022820b 0x42e0e382be8047)) (q (w 0x5c2086c4910235 0x3f209cc18702de 0xc840b7849707d6 0x1f8c3d1874b014e) (w 0x11c404f87df0002 0x50624184911a1a 0x3f43b48aeb0c31 0x43f183f10316))) (q (q (w 0x5040a1c09f0fbe 0xe9c30c414188e2 0x1f8c1ee80fd092e 0x52623887df0002) (w 0x120c4bf80a71a19 0x22bc56981638922 0x1e1c0a481410616 0x27c3d181430e96)) (q (w 0x29fc00d414188e2 0x1da41e086188287 0x1f8c1f8818b01fa 0x41404f87df0002) (w 0xf745128bb48293 0x34340a4874b02c6 0x1cfc45d84910906 0xc044578319062e))))) (q (q (q (q (w 0x1f7c00087e30f46 0x5060a08471013e 0x1f8c0b1cd750fb9 0x12cc09c41658002) (w 0x1d2c0538165144a 0x124424181491a1a 0x11c404f87df0f46 0x26a209cc7870282)) (q (w 0x12cc2588bd90c52 0x35d43ee87d5092e 0x43f187a307d6 0x1f7c09c87870b82) (w 0x46c0b14141813e 0x1f7c00087e30282 0x277209cc139013e 0x1da41b58ba9166e))) (q (q (w 0x48c09683eb126e 0x30d43c3834b1002 0x1a9428285a5080a 0x343424b8619144a) (w 0x11c4248848316f2 0x43f185570fbe 0x27c08281390b82 0x1f8c29787dc8283)) (q (w 0x52604f87df0002 0x5243ea849715a1 0x170400087e30f46 0x27c09c81410fbe) (w 0x16d4000851c8273 0x1fac2fc81050b4a 0x18a408d41418272 0x4cc12141498582)))) (q (q (q (w 0x10142408149182a 0x5043c385a50b6a 0x41409c87eb0bf2 0x46ba87e2820b) (w 0x4143ee809f0fbe 0x4160918156813f 0x12440498aaf0445 0x19c071814a8273)) (q (w 0xd140ba870280cf 0x2b340478b2b0f4e 0x58e2e283d08283 0x6a081c1030035) (w 0x16421c4165833e 0x4a42738c7d087a 0x5be4b5801a80b3 0x15ea0b8c63d031d))) (q (q (w 0x2a820bac55f1496 0x22bc149897f02fe 0x26741f3837682ff 0x67e34783068327) (w 0x6a0e8c8a902ad 0x2b2400d41b98372 0x82e15f801a83cb 0x6a10cc2c30035)) (q (w 0x3fc00d421f858e 0x6fe0df801a81ff 0x6a11ac2a50035 0x70400d4243854e) (w 0x71e0e3801a8383 0x6a0e6c2b30399 0x254c00d42479342 0x93e541801a849b)))))) (q (q (q (q (q (w 0x6a06ec0dd0035 0x21c400d426d9596 0x9de59c801a84eb 0x6a140cb150035) (w 0x2df400d428595e2 0xa8e463801a8527 0x6a152c8d90035 0xacc13742a797fa)) (q (w 0x72e0e5801a84df 0x6a12bc2b304ad 0x209c00d42b389d6 0xb0e408801a857f) (w 0x6a163c8cf0035 0x150c00d42d790a6 0x6be0d7801a85e7 0x6a17bcaf90035))) (q (q (w 0x2b8400d410b8216 0xc2e2fe84d08037 0xc661078c9f06e9 0x4ae098812b0dc5) (w 0xcde24184910589 0x212209ec0710279 0xd1614d82d31126 0x37021adc3030c89)) (q (w 0xc0c1a2435d81c6 0xdb60d481a512b6 0xf8c65684751155 0x126c250866911a6) (w 0x1f1c0ef831d0606 0x20d42e0855706da 0x20ec2fc85fd1082 0x20e40d281db102e)))) (q (q (q (w 0x1964585437b8002 0x205c41d836d0d06 0xdec000883903b6 0x256c1808b6686f7) (w 0x76c3018653110a 0xdf61bd80011072 0x198c32c81dd1319 0x17041a281df0d06)) (q (w 0x20e40ed88171076 0xd7415d80e10002 0xdf44208adf10ce 0x180a0eec29b06f6) (w 0x19dc442865906da 0x76c0ee83458ce2 0xdf6693879086f7 0x31b441f438d8f6e))) (q (q (w 0x90c10c438f906a 0x111c20280da8737 0xe9e65d82d2874b 0x1b52178c45505e1) (w 0x3ec28343af97ca 0x1ea46b284328767 0x176a1dac8a310fe 0x164c10c43bf9916)) (q (w 0x1d7c0768b028783 0xb427a422b8456 0xfac455815d0a6a 0x17f42e08557106a) (w 0x2dbc63388391082 0x16442cd883f0002 0xecc1a38471083e 0xf042dc41d183a2))))) (q (q (q (q (w 0xa6c14383a68767 0x201c1d9810703b6 0x1d4c1c785fd182e 0xb403e86c90fba) (w 0x20d422c805d0056 0x2e00580011072 0x12e400584591245 0x20e43e588048017)) (q (w 0xe9e41f88370002 0x125c2bd83dd0615 0x194c32b8be50e26 0x9f40ad805d041e) (w 0x1f1c18083231152 0x17f400584590b82 0x12e41c7880703b6 0x441c85570fba))) (q (q (w 0x3352005c83f100a 0x83e34187c70dfa 0xe9c005851b0479 0x2e41f813f0972) (w 0x8f607b8bf916a9 0x9a2185c13f176d 0xe3e41f813f176e 0xfac5c285331885)) (q (w 0x135c18585370aae 0x20e407b838f106e 0x20fc00588350002 0x21042fc837c8617) (w 0xc2e41f87b70616 0x56c0ab80e90da1 0xc2c41f838d0b62 0x1b4459a81fc81d3)))) (q (q (q (w 0x3a408c88a9023e 0x16bc2d885a70002 0x1e44185883f071a 0x4fc5db814281d3) (w 0x76c10780f883fb 0x1c4c037865c81f3 0x1e445368c2d0ea6 0x2c41a87b70aae)) (q (w 0x441c87dd03b6 0xc9413e80e9107e 0x2edc07b81d0841f 0x7c41b81d1827e) (w 0x20ec10785f91082 0x1f740058835102e 0x20fc000883901d2 0x2afc4cb8200803f))) (q (q (w 0x2edc0e880f7106e 0x1f740058835027e 0x20fc000883901d2 0x265c180890081d3) (w 0xc94674831f04fa 0x155c07488410bf2 0x441c800b106a 0x7c0fe400b907e)) (q (w 0x1c7a005c00b100e 0x6940d4858709fa 0x347a00fc2bd0572 0x23543c040e984fe) (w 0x21fc45188be83a3 0x83e15f82da83fb 0x36ca13ac3e904e9 0x373a15fcaef141e))))))) (q (q (q (q (q (q (w 0x155c45f430b9a5e 0xdf643f88a3093e 0x2dea0e3c1c70431 0x124c66d42198922) (w 0x27e04f87e8871b 0x1134040838306cd 0x97466a40818b4a 0xe2c040425d9496)) (q (w 0x1a2c2ac40818002 0x15fc5cb85e886cf 0x12bc6e143838b7e 0x1c940008d06871f) (w 0xece1e68d12874f 0x5e20c8c19115f9 0x124c43681690f5a 0x9944ad43c58b9a))) (q (q (w 0x99618288851146 0xfe20a0c1010281 0x318a1c5c38b070a 0x7be09b81ef062a) (w 0x6a400f8acf180d 0xaf42c3829d053e 0x2a9c6b9401f8572 0x1946a4429f8e86)) (q (w 0x23342f8406581c6 0xf3e28d84f0862b 0x27a1e9c1270465 0x2da43e141c18382) (w 0x299403b836a87af 0x11442d2826887b3 0x90c2ff84b687e3 0xa9c25c821f03ca)))) (q (q (q (w 0x115c15943fd9096 0x7942cf82a306ca 0xa8e134809e83cb 0xdaa0a1c4550285) (w 0x10365d5815d005a 0x21143aa82871715 0x50c0f283fc8827 0x1dc04f40f581ea)) (q (w 0x7960378a9c8287 0x33e21fecd751019 0x105e2ab8cbf142a 0x4943a38a6506d5) (w 0x106e22880010252 0x1d1c532853106d5 0x16ea218c4510002 0xf6221cc1ff0a3a))) (q (q (w 0x409187f50e8e 0x4743a343d988a2 0x1e4a08ec4510002 0x10fe00087970f96) (w 0x1fd45328b070105 0x1d1414381e4889b 0x10f41a5844d0f2e 0x79604f84510002)) (q (w 0x11361f883d90f29 0x1c2222cca311011 0x2aac24b857b17ca 0x10c440a809f03ca) (w 0xe241f5841b07b2 0x48c000885f0aae 0x1fd20f2c9c30f3e 0x114400081230fee))))) (q (q (q (q (w 0x35d442f43d98b4a 0xe240f2800b0002 0x35d400541e5845a 0x10c661887c6845b) (w 0x2c1f884050479 0x36ea11ec4571aea 0x210c2fe8a2b1576 0xfc60f2853708ae)) (q (w 0x10340ae84cd01ad 0x13bc0de823301ee 0x9a428d858f079e 0x115c29a823d07e2) (w 0x15cc1f5884281af 0x226463382690bfa 0x108c20e83390b22 0x11c407b845703ca))) (q (q (w 0x1c9c37587090bae 0x146c3ca423d83ca 0x47c3c9843f185e 0x2c03b8ac702b6) (w 0x3ac07d876b06d6 0x79409f800107ae 0x17f46b7407788ae 0x464204879316aa)) (q (w 0xaa45d5815706d6 0x32bc21d40eb88ae 0x2c2d2844d080a 0x115c03b80eb093e) (w 0x228c65f849711ee 0x17042ab80d7047a 0x11bc46f407783ca 0x20243c98abf1b62)))) (q (q (q (w 0x2b460540d788ae 0x2aec3c5847b058a 0x28ac21b8c050336 0xc0424b80d70bfa) (w 0x115c0f28317197e 0x18622b8060815b 0x20243c9830f01ad 0x10d2030c49700c2)) (q (w 0xd4427d858505de 0x1b042ab806108ae 0x186056873b0df6 0x16942028c4f08b1) (w 0x115c00080610016 0x10141ec879280c3 0x1c2466640ad9462 0xa0c65688d31116))) (q (q (w 0x129425186f911ee 0xd4420b8503077a 0x170409f8195108e 0x2c56281db0aae) (w 0x3e41808303015a 0x170407a806103be 0x1dc04f855703ca 0x1e3c1a38a4680c3)) (q (w 0xf643ca823301ee 0x11422b8d750016 0x1840f28077013e 0x1014116404581ea) (w 0x1e2a022c061008a 0x295202cc49700b2 0x4740938a47068e 0x106c405823301ee)))))) (q (q (q (q (q (w 0x10141ec80590402 0x79409f800107ae 0x11403b809f08ae 0x223a022c061045a) (w 0x1474238859b0e36 0x1c84017871106ca 0x103424f8abb0552 0x48c08c800b0dce)) (q (w 0x8cc1f581e50b82 0x11407b8bab02ba 0x43cb84570002 0x2e9413d4059808a) (w 0x17f45158abb01d6 0x16241d3406188ae 0x18428e80d900ef 0x28ac2c8879714ba))) (q (q (w 0x1644228c2f0bfa 0x11622b8001008a 0x3e202cc0f705e1 0xba459e40618aae) (w 0x12cc2588c5c815b 0x27a41b3831681af 0x222c47b88a3193a 0x11d4239870b0e12)) (q (w 0x14dc26b8b850ae6 0x3662ab83eb0b82 0x3ae29e84751709 0x20e207dc54f1141) (w 0x2b0c2f441198002 0x47e09f826e823b 0x4aa093c2af02d9 0x12b406b412b826a)))) (q (q (q (w 0x55e000823681af 0x2a32007c101001d 0x23c552415b846a 0x5b624e8b3082bb) (w 0x5120cdc26104b9 0xc4c05741458abe 0x3c629d80f0815f 0xd7a0aac1a902a9)) (q (w 0x14e41cb41e58156 0x8ce147809e845b 0x27a11bc291013d 0xa2c04f41b98372) (w 0x97614a809e847b 0x27a130c51b013d 0x84c04f42698a2e 0x1fe03f809e8427))) (q (q (w 0x27a03ec07d013d 0x1d404f407b80f6 0x6fe0df809e80eb 0x27a0f3c1e7013d) (w 0x7ac04f41ed83da 0x6f60de809e83d7 0x27a0e1c1c3013d 0x7fc0fd409f83d2)) (q (w 0x73e0ff81ce83d3 0x21a0e6c1ff0399 0x7fc14b408783fe 0x9be0ff852083f7) (w 0x1472145c1ff0a3d 0x7fc041428f83fe 0x2160ff80848107 0x13ca002c1090009))))) (q (q (q (q (w 0x9540e641098382 0x143a0ffc4ef09e6 0x5c212ac5ab03d6 0x19c5f741718dd2) (w 0xaea023c04706a2 0x86071814b0042 0x234a033c0a5030d 0x11d425084bb02ea)) (q (w 0x1143bc40a58b82 0x283443441878002 0x2632148c4710926 0x2d7c0ec80cb0006) (w 0x33b43e082eb11f6 0x14ec2ae82ff05d2 0x15f4616822d1126 0x5ec04580b916ca))) (q (q (w 0x1c4c1d680df0522 0x1bb444288a30c42 0x194c32d865711da 0xa1c65b881d0caa) (w 0x1bc14d882d10c2 0x7da065c1ab07da 0xac20ecc73f0dfe 0x974063422d880a)) (q (w 0x18cc0a5805d1a86 0xa6c08882bb0cf2 0x1abc02b871680bb 0x204a02bc2551a3a) (w 0x27a44618bad0616 0x1e74445873d115e 0x129425186f90dfa 0x17041c8819d0aae)))) (q (q (q (w 0x1f3c43085fb10d2 0x95626a885d105a 0xa463af8d43144d 0xc9437f825d1302) (w 0x70c0de8255033a 0xe0448884f709aa 0x11543bf8385072a 0x8b441f885d06a2)) (q (w 0x114c1db84870686 0x1d7c6a186a6852b 0x13541a8825d033a 0x20fc22a877f064a) (w 0x114c2438343045a 0x6f4559879c852f 0x1f3c14b84f50426 0x114c1db834310ba))) (q (q (w 0x6f462a4297852a 0xa543e784f50426 0x114c1a183b70f3a 0xdd41f7875e8427) (w 0xf444c0809508d6 0xc437c86ff04aa 0x84c26a8b9b033a 0xe4425284a3137e)) (q (w 0xa5c2fd88690b82 0x1dfc4168861072a 0x20fc42e835108aa 0x114c2438343045a) (w 0x22bc47981848063 0x119c1b540958f9e 0xfd4063807b00ea 0x84e243834304ba))))))))) (q (q (q (q (q (q (q (q (w 0x33c4498819b0495 0x152443485c117be 0x20b443083950a6a 0xa5616d881284ab) (w 0x140c083811103a6 0x21741a885570436 0x1f3c10dc79d115e 0x67214bc8f707de)) (q (w 0x15340de84f509aa 0xa4434f88f7052e 0x350c3af885d06a2 0x70412784f4833b) (w 0xd0c24383b90062 0xc4439819c8063 0x20fc22a877f070a 0x114c2438343045a))) (q (q (w 0x1a7c47b821a8063 0x1d7c6a1829107de 0x84c42e83510f9e 0xc42a484d90a9a) (w 0x121c1a1822d107e 0xc622984550efe 0x62410780a103d1 0x131c3ce8d2f1546)) (q (w 0x1f3c11a831f058e 0x11543bf8d611026 0x2c20cec45310ba 0x21406980d1012a) (w 0x1e243be408586d6 0x2e6c042879d012b 0x8b441f87cf03fe 0xb40158568810b)))) (q (q (q (w 0xac4cc80b08057 0x34740ce80850012 0x1dfc6b088130f9e 0x8b441f885d08aa) (w 0x35a40ad402d88a6 0x28740d181d304aa 0x21fc47b88a319be 0x1a8434f86571116)) (q (w 0x1d7c14882870d52 0x13642a6828b005a 0xd443e783810752 0x358440981ad00e2) (w 0x217422a877f0062 0x121c1a1822d107e 0x68c66f402d88a6 0xa2c35484f70cae))) (q (q (w 0xc41a8875f0522 0x20fc42e84550efe 0x114c2438343045a 0xfd467d4031805a) (w 0x121c1a1802d0062 0xb4456989e2805b 0xc6a018c2990486 0x68c475827d1b32)) (q (w 0x22143e780310416 0xb0c088814d0c56 0x1c3c414875f09b6 0x53431889cf0cb2) (w 0xb416b88130222 0x121c1a1822d107e 0x114c22a877f00e2 0x31c02480c28063))))) (q (q (q (q (w 0x221406780148093 0x534316862b11da 0x1c441f88610222 0x288c34a40858efe) (w 0x61406f81d3098e 0x174417a897d1a9e 0x296c05740b1861e 0xe04308841102d2)) (q (w 0x15340e440c38b56 0x7c41b580c30472 0x18743e7834303ea 0x88a061c4db0b56) (w 0x1d7c04983f5012a 0x19644e7870f1052 0x108406f814f0c62 0x2c406182e50b3e))) (q (q (w 0x1f3c083879d061e 0x21440985ab00e2 0x1dfc018811f10d2 0xd0c116883f08aa) (w 0x114c1c2802d090e 0x2e8c2138372810b 0x23b4038835d149e 0x2c64df869910fe)) (q (w 0x34ac12f826316c5 0x19ac058829d0cce 0x228c4e789e91216 0x18ac318888b10fe) (w 0x33c4042814d0c5a 0x218426e83950b82 0x21a403884f9105a 0x20fc22a877f023e)))) (q (q (q (w 0xb42438343045a 0x5ea018c03108a6 0x15c409805d01be 0x152426c854d0346) (w 0x24446da810909e6 0x1f3c1c0803104d2 0x121c1a1822d107e 0xe1422984550efe)) (q (w 0x3002018c02d09b6 0x143c34d834b0682 0xcd401f81ed0c1e 0x10842c883ff0812) (w 0x37c0a380e301c2 0x20b441f87cf00ba 0x17402b881280bb 0x13642a681a30386))) (q (q (w 0x36d408484f30a92 0xe541c082691222 0xe143e7834309ba 0x2541b5405d89b6) (w 0x276c0bc40858d7a 0x3bc1b5804901da 0x2c605984530822 0x1c2420084a311c1)) (q (w 0x2a42be8c8b00b6 0x8e46788a8b03ea 0x34bc35e80af06d6 0x21c14383ef0f3a) (w 0x15340bd80b10ebe 0xe541c083b90a6a 0x136c41687cf10c2 0x12e4018805d00e2)))))) (q (q (q (q (q (w 0x11543bf811f10d2 0x121c1a1822d107e 0x16e01685ab08a6 0xedc27a82530399) (w 0xc402e84db00b6 0x114c22a877f005a 0x16e2438343045a 0x2a61db803309e9)) (q (w 0xf604381010079 0x25c2043c48719b5 0xee4043803d09d2 0x16c00486af0152) (w 0xc402e84db0702 0xd0c11684550efe 0xb42d58453090e 0x8940cf85c6807b))) (q (q (w 0xa440ba8b270cd2 0x1c4c2e0886713d2 0x23b444588a31302 0x1954329865b0cae) (w 0x13d414381a30422 0xf7443983a90ebe 0x21841ca82c9007a 0x1c41c284db105a)) (q (w 0x47c434803100ba 0x8b441f84550efe 0x114c01684870686 0x23b44338014807b) (w 0x68c10886550ca6 0xea43af84f5050e 0x1c4430838510e6 0x94c01981cc80b7)))) (q (q (q (w 0x52043c4f50772 0x18b431588ed0796 0x21c00b80df0ca2 0x21a401e881300b6) (w 0x136c41f8861023e 0x8b4016803100ba 0x11543bf84870686 0x40c0bd401788a6)) (q (w 0x5c2a484d9007b 0xc668405b890e 0x2f8412d8cf10cbe 0x260411c890b0172) (w 0x196c00d887f0c42 0xfbc66f879d0ca6 0x24c4be875f050e 0x218426e83950206))) (q (q (w 0x174038882d0f9e 0x204c08882c30062 0x11543bf801705ae 0x68c229822d107e) (w 0x22c01684db09ea 0xd0c243805b0772 0xc1d5803c8007 0x662001c487002e)) (q (w 0xffc1a4871509ba 0x107433183b1006a 0x297a00bc2f902f6 0xb6c17083010b3a) (w 0x16ac0f58ded020e 0x9ea016c8a310fe 0x4a45c48a65024a 0x125c1a581f68063))))) (q (q (q (q (w 0x27c09b82da807b 0x2f0460a87b280b7 0x1daa02ec5ad080a 0xd0c21140878202) (w 0x70c4d1408b8922 0x105a054c26909b6 0x4cc24b84410696 0x2be20285a51876)) (q (w 0xb3a058c3471425 0xd0c08640b98696 0x1f9a061c79301ae 0x20040c440cf8696) (w 0x1c041b540d1887a 0xec12640d39486 0x10145d0403b81fe 0x12c0278bc081af))) (q (q (w 0xb7c13881e88097 0x3fe156812f0c3e 0x59c0b48d9b06d5 0x212a084c1850312) (w 0xbe467b410d808a 0x49634c8340823f 0xaf2094c07516fd 0x12bc162412f9b2e)) (q (w 0x6f4278413794ba 0xdaa0bac54b02b7 0x92203ec14300fa 0x28c162419d847e) (w 0x12602480c50126 0x28e1fa83f30589 0x175452440498092 0xc6a062c47308ea)))) (q (q (q (w 0xea41fb419f84ba 0x24406380bd04b2 0x4360868774835b 0x7b403a813319d5) (w 0xd4c02f41bd86c6 0x72613981e880bf 0x144417c84990611 0xd441f58a630e56)) (q (w 0x58c30041cd86a6 0xd0434b860b064e 0x2874106827f0352 0x2ccc03881cd0c2a) (w 0x58e1a9835107d6 0x1db2028c0510391 0xa6c56f41c981ea 0x7c607a8776839b))) (q (q (w 0x31420fbc2f91631 0x1ec1b541ff8266 0x24c094407580ea 0x1ee0a082c506d6) (w 0x1e9a0a0c12d06d5 0x18a4595420b8202 0x2ccc062801e841f 0x16a062c11f07d6)) (q (w 0x9744f2405b861e 0xb1425985ea8427 0x342a4854b12aa 0xc6c2cc8bb08437) (w 0x157c13f8c2c847f 0x350c1f68b488493 0x5445e0424d8ebe 0x267c261834b0dc2))))))) (q (q (q (q (q (q (w 0x2edc5c0415187d6 0x93e20284250efe 0xb7a129c1230f39 0x3468d82390556) (w 0x18543d3885484ab 0x45c01f804306d6 0x27f40a780df01c2 0x1094478862f1952)) (q (w 0x2d4a021c071105a 0xdc0d642598966 0x4a40b3807506d6 0x8dc1138d1902f2) (w 0x3fa01bc00d0122 0x462d280010022 0x27dc47f83e11959 0x23c1b540ff8aae))) (q (q (w 0x12603a80bd0092 0x12406380930589 0xd5a024c07510e6 0x23e2058b410b1a) (w 0x227205ec1db0689 0xaec469836d0d02 0x77c0ed829b023e 0x26c2063c1cd0b82)) (q (w 0x2fa094c1d91302 0x18da05fc8011af6 0x263c3f94179801a 0x6b66a6830d0bce) (w 0x40e6c28f0b6d 0x9aa11bc5f90b4a 0x97e2fc8471001a 0x6b2131c5570629)))) (q (q (q (w 0x31a0d6c00d0bf2 0x1e6423a8473017a 0x1e5c23f879f0f16 0x80440540bd84b2) (w 0xc744b340c7902a 0x9c6094879684d7 0x4380810f0696 0x85462087d5092e)) (q (w 0x1694224847116c2 0x1e52139c00d080a 0xa6c3dc8857015e 0x2da063c449018e) (w 0x217c427880d0536 0x413980bd018e 0x46c19c87d5092e 0x11c45b0821501be))) (q (q (w 0x1c3c06240b7801a 0x1cec39e861b0df6 0x1dec3c08cbf0e82 0x405b81950ef2) (w 0x37c3ea849704be 0x2de006847116c2 0xe2410080c31085 0x97c00080b7108a)) (q (w 0x3423887d5092e 0x7644c089ba816f 0x1d640c58150817b 0x11242d28001017a) (w 0x1e0406c8776817b 0x2f4062c7790ef6 0x64205ec47f0002 0x21141c488430b82))))) (q (q (q (q (w 0x275c5e0834b017a 0x14341d8805b0266 0x2dc1518deb0692 0xce406f82150096) (w 0x11245b08bf5092e 0x11c420287d50236 0x3412f85a50002 0x47c17d88d28097)) (q (w 0x330c052405b97e2 0x19dc451870f045e 0x7846d9805b0ce2 0x12f425d829b0aae) (w 0x11d41bf85c103be 0xdd202dc4a10936 0xd3c1e38289016a 0x182c469866d07c2))) (q (q (w 0x24cc39e855701fe 0x1ca2052ccbf0e76 0x2d629f89e916ae 0x186c05a811f0149) (w 0x17042ab8cbf0e82 0x2de0368b4a814b 0x2f62e081df0149 0x31e1a783550f55)) (q (w 0x1b6423c89cf07c9 0x10c24d84a10c62 0x21842388b6d029e 0x2b9207fc071105a) (w 0x2840f7804d0456 0x86c1118ad915da 0x1af407f818b0ebe 0x174c238879d061e)))) (q (q (q (w 0xdaa08dc00d0592 0x1af412c820f03fe 0x2cac3d3879d12aa 0x1014238811b01be) (w 0xea4247411b8b5a 0x24c09c80951a9e 0x88c050818915f6 0x3fc0c5875f01da)) (q (w 0xc3c09a86bd078a 0xb242e984710f3a 0x2b207fc00d0236 0x228c27282ff0ada) (w 0x1a7c13f86ed0e3a 0xce453989830d42 0x3c407f80df1656 0xfac08d88550356))) (q (q (w 0x174c430847100e2 0x273c37083e4815b 0x1284318863508f2 0x1c45b6814f0936) (w 0x13c026836e81e3 0x2c6c1158baf10ba 0xc440bf88af11ce 0x2843fc831b0602)) (q (w 0x1d7c1c68223163a 0x1e7407884bd0316 0x174c416886108e2 0x3c600680ad1026) (w 0x16340c48baf115d 0x83c1b581ff0156 0x25545058259163a 0x37c59587a70f3a)))))) (q (q (q (q (q (w 0x34202847101e2 0x2bec0c08c6481e3 0x88c1e28c3f17ba 0x1e7442e875f0b52) (w 0x23dc32c8ad719be 0x6ac20286710cee 0x25ba07fc00d10aa 0x1bb44518383135a)) (q (w 0x29cc4c186a10d3e 0x37c595833900e2 0x21540d580ff075a 0x2b4409829b01e2) (w 0x12c3bf884b08e2 0x3c61888320815b 0x3fe10a87a706d5 0x12840ff869d08f1))) (q (q (w 0x20b443084970936 0x377c03d411b880a 0x97403a8037115e 0xde0068a0b12aa) (w 0x16a41ca81e50e49 0x126c250811b08f2 0x46e4168861092e 0x22408d818b0499)) (q (w 0x11c409980370ebe 0x2264aa85d31096 0x8541b5891b1655 0x11c450580890237) (w 0xa41a040898f3a 0x1dfc05680888053 0x335c42e40898096 0x1c92056c1d303d6)))) (q (q (q (w 0xc3c09a8afb1bba 0x282c07f415192aa 0x64620285a9187e 0x92c56a80d50e65) (w 0x14dc00c8333038a 0x16c42e819110aa 0x170423984710536 0x2d7c25084bd0976)) (q (w 0x20b423a8b5d0c9e 0x6624b879d10c2 0x1e7400c8ce91025 0x22f427188748033) (w 0x1b5444588a313d2 0x83a06ac5c10dae 0x6f425984b1042a 0x24cc10b41918322))) (q (q (w 0x217465f80bd0e76 0x11c41f584c30322 0x3545b8875f0f3a 0x2184416847508e6) (w 0x6460de8222817b 0x21540c880d910b9 0x3545b8875f017a 0x20b443084710f3a)) (q (w 0x646d0847308ea 0x32c42a401990d2 0x16a461f875f01fe 0x218402d885d14da) (w 0x17fc00c8405105a 0x125c3ce8a0b0efe 0x12c425808910d2 0x215205ec00d08e2))))) (q (q (q (q (w 0x92407f824b0a6e 0x1cb4386818900a6 0x10c187813508d2 0x1e7450580bd1026) (w 0x11c424b84bd0942 0x11cc23a882d10c2 0x6443485c1080a 0x212c3bf80890bfe)) (q (w 0x29b43af40438096 0x3543ce8b7100a7 0x343bf882d10c2 0x186c37d801e817b) (w 0x1cec06385d50a7e 0x32fc0948bd90e82 0xfac2e0847308ea 0x15ac60480f08253))) (q (q (w 0x7d41b184b30a26 0x4a442e8c3f09b6 0x20b4430847101fe 0x3c635e85ad080a) (w 0xc8411180a10ff1 0x14dc0d588210ebe 0xc3c09a80f110aa 0x204c3ce800d08e2)) (q (w 0x11cc23a8043017a 0x2242ff801910d2 0x66025884b0efe 0x338c44482fb1759) (w 0x22140038d4a8087 0x18b431588ed1116 0x10c070846b029a 0xa6c2e0833315aa)))) (q (q (q (w 0x2b540a64043937e 0x2262d48c3e8097 0x3c625384ab0749 0x1e745a683570d59) (w 0xd0c61a8c570b52 0x82c20e822d042a 0x89207fc447080a 0x186c4458551193a)) (q (w 0x1b3c2b987130e16 0x14dc64584770aba 0x28cc0078a1e8323 0x117422f8bd910ba) (w 0x6f60068447080a 0x1ab20ecc447127d 0x287c58e8b4d011e 0x6f40c8839503b2))) (q (q (w 0x12e435d8813038a 0xf742e0882d10c2 0x14dc23884470996 0x23e0068d4110d2) (w 0x111c2028bf51471 0x2154047879c8323 0x111c23884cb01fe 0x132a047c019104a)) (q (w 0xc6207fc44701fe 0x23a0dec659139e 0x9ea00cc0191462 0x2edc3f68bf507a6) (w 0x11c409f8425080a 0x50c5f440198032 0x23e3ce87f5020a 0x62c4358adb1371)))))))) (q (q (q (q (q (w 0x4cc01b875f1a86 0x1e741f58a0b0236 0x1dfc42584930032 0x8cc11e8254806f) (w 0x1e742d689e5026a 0x22940fb41059026 0x12845d688d3062e 0x2e1407e853f0936)) (q (w 0x218400c83eb01d6 0x21742e081df105a 0x11ac4ff804a8237 0x18d413280050cc6) (w 0x1b8436a82f905f6 0x17041f589791292 0x14a002c82d10c2 0x46c27c80050316))) (q (q (w 0x21a400c85ff0f3a 0x343bf884b006e 0x24545f84005820a 0xbe417d8662806f) (w 0x4f459689b88097 0x2172082c3eb00e2 0x2a6c0c0808900c2 0x3418d8301115e)) (q (w 0x2141d48ad880c3 0x54409c80930276 0x2843fc80611026 0x1d7c1c68223163a) (w 0x124c082818b0f3a 0x1014425877f0032 0x33ca030c00d000a 0x250457b8193024a)))) (q (q (q (w 0xad432b888b1266 0x1b8436b86d905f2 0x25e44dc894901c6 0xfac0388861027a) (w 0x29c19b8788820b 0x2ee00687f90176 0x4140c580530f39 0x18443485ff0b82)) (q (w 0x1dfc42580050032 0x345364005801a 0x18607880fe80a7 0xb4c5c2803f1a41) (w 0x2b541ee82151142 0x12c48c841d0c9a 0xdc13280e70f3a 0x101441688610536))) (q (q (w 0x1c9c29b85c1088e 0x25b4399861b0d0e 0x122c3bf806110aa 0x2172073c019000a) (w 0x32fc007861f0306 0x125c25584a7015a 0x10146a088690322 0x3e451848b088e)) (q (w 0x246421181d91bd5 0x204c073879d01be 0x21544b68727001e 0x3504434801900c2) (w 0x3e002848b088e 0x122c030847d10a9 0x146a088690032 0x37c245841c80c3))))) (q (q (q (q (w 0x14223840500c2 0x167c0288c62800b 0x3a028c80108d2 0x3411c4005800a) (w 0x18600688ae801f 0x2b4a056c00d1565 0x345ee40e7801a 0x4160068c5481ff)) (q (w 0x264a08dc00d1a39 0x3468c4125801a 0x4d60068c4a8267 0x1f5209cc00d1055) (w 0x340bf413b801a 0x1660068058827b 0x15a084c00d0211 0x340434057801a))) (q (q (w 0x34e00680d2810f 0x252042c00d0109 0x2844616400d801a 0x36a04ac55703b6) (w 0x101460a8a190582 0x50e1d784be81b7 0x5464498dc90491 0x12fa028c0510311)) (q (w 0x120bfc4970b42 0x112c002418184a6 0x8cc030831e8307 0x6462ff8189864a) (w 0x64e0028183011d 0x2ba403782870129 0xc0424b818502d2 0x6440980f90286)))) (q (w 0x212c0c0855707d6 0x1440e9817e8287 0x640a1830f05b6 0x21740c9818107d6) (w 0x12028c79d1096 0x8f811e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,125909182652621),(2,136353871495221),(3,114859316620756203868667949),(5,14362550358),(6,8117504228575602114695),(7,12483674284),(8,1121514516997365801),(9,107599010086621373790593045),(10,68627642574071256218709179482255990809),(11,309063388279705355926498204759180894519102941421748268),(12,14429167669),(13,137451504132148),(15,59489200056007330630532099528118837268),(16,93097618525725993520513029),(17,12102523347359526158406),(20,1459221259950268453),(21,8560320695475333308549),(22,15238051037009635106856),(24,118761685704857),(27,37783433282875301598502932),(28,422001312795365075836505977658005979996185),(29,1121514516997251124),(30,1720571885203808359),(33,170158797780159604619751045279875334406169),(34,2039961),(35,381130707746119746003516050035947564351506),(36,74961702832821663719104552),(37,14610384314609596538926),(40,1117019166459224117),(41,17181171857),(42,309517050082199002694948298777),(43,574474002033391397286987530280),(44,1843353),(45,20771337624602265640401160169958318105),(46,8486475169636157939862),(47,180325745565703),(48,12819202207),(50,18135842833758628912242693),(51,8191210148874180313233),(53,15101264019),(57,1540284404982276118),(58,80274080735272),(59,69219305189674169667272806),(60,9076798002144061153427),(61,539806844492081365497884581928),(62,84122438541352),(63,84122371432488),(64,136904298946775),(65,648593671881523241),(66,66498594748585420497453188),(67,136904097587349),(68,8523395679382683246727),(69,125908578574484),(70,11946590260),(71,1117011469272522792),(74,3800466158587813896200),(77,9150575965739267907732),(79,100616522227752),(81,123709689569425),(82,170158797820734330974146128012756572766228),(84,127008962027560),(86,140749300924575),(87,5050854846391866696798055854170153),(88,1031443076353261701),(90,93091900345844505076146196),(91,7464199112991943459746602778042377),(92,136903626842183),(93,97317450596497),(94,42540326279070568000897263726083104821),(95,8486398569956229841030),(96,7674638247921714266245),(97,9187509996182293897312),(98,623991301446859397812363632664),(99,2150190460838805019495259122638869),(101,74957127495289302143016977),(102,155037179535383),(103,1400728892902006822),(104,69521425955105634350522518),(105,74356907868114073915900036),(106,7160000107138863617761387345272885),(107,9076834030941080043654),(108,37782843036627081600974901),(109,76473634920152636752912534),(110,118208171499572),(114,108097937136992260),(115,12483698833),(116,1657381293090267177),(117,563006584780357709),(118,136351925542928),(120,1031448024693047511),(121,120956547899525),(122,1253428),(124,4058747601066272399401),(125,4501428926438655303702),(126,4612149942521629999184),(127,12752208017),(129,1220660),(130,11812569247),(132,8191210147224912838788),(133,125906028175412),(134,15033171992),(135,100616455315591),(139,25994340335139282386731012),(140,136903559790678),(141,12819292332),(142,9335115476717939490980),(143,1387177408666705940),(146,8191178623127905362070),(147,139100771573907),(148,20771337624602265603507672022404898841),(149,824246153117728854),(151,18135842811234582790307848),(153,990887586204647569),(154,127005875339414),(155,9445746398265492471967),(156,17181368465),(157,136904097628375),(158,990906280049893521),(160,968361341193601156),(162,4612185977915450081338),(164,9335174023512961245390),(168,436879403981856809),(170,51509734987502575441508606129801043986),(171,136904097587406),(172,1343540),(173,8707908163813707718696),(174,995392284404023429),(176,216057927393298),(177,2556477959495976186638413486167296655176507740193837883417),(178,15101255732),(182,436896997912608776),(183,12282011700),(184,237704436774320158508234964998),(186,9335097462319832473640),(188,16980582620),(193,136354006229045),(195,16710942744),(196,17181171752),(200,1135043460572897320),(202,548888),(203,222108194734179),(204,218259904036963),(205,1720571877149515823),(206,202315508719661),(207,12751872040),(208,1040432130444902532),(211,139104932773974),(214,9335174032859548319927),(215,1067479019929772084),(217,13134568224772871004165),(219,10773348923201055662084),(220,95118829191208),(221,4612122915424159850521),(222,8620633219990898017962821345943560),(223,90718635196456),(224,125905154768936),(225,125905155432488),(226,549498533536260143),(227,1031422182813761588),(228,100059182432280),(229,1062975421308510260),(230,9445854497301872803881),(231,1026915284114505769),(232,9297843639466133823521),(238,762646327727659063359754805273),(239,549495783079452719),(241,17614340000011127101951973209923690502),(243,127005338427432),(244,1035923583015108649),(245,127005875298344),(246,127004801294376),(248,125351036878872),(251,1711436584052023349),(252,193520556802135),(253,797232803100098601),(254,1860047125552488470),(256,563006585048907817),(257,4612109404625277739030),(259,224307217989731),(260,999919526551478414),(265,100615985438760),(266,1220742),(268,13758529681),(270,486411302160506897),(271,11007066164),(272,1153045214430691535),(273,120956950552710),(276,32038674262801896899411984),(279,210014103363639),(281,11879686184),(282,12282388532),(283,1139547610224975913),(286,11879702568),(287,1139531664755941549),(289,12550823988),(290,67299104108408413215215053980158861333),(291,12282265652),(292,202316649455657),(293,517249969381982002508687944186045084901422),(295,136354207555608),(299,1139537709519003701),(300,1031446924644360351),(302,11879456808),(304,136904835899432),(305,549498535079968830),(306,1860053720004730927),(307,210015110283311),(308,128108608659496),(309,31133308090689677959675926),(310,1153060609405517876),(311,136355080077353),(312,69519064235869315363315737),(314,968378385771298868),(315,120960709066804),(320,125359091236916),(322,118209782210612),(326,1022569303526504009374862876676),(327,128108541542441),(328,1477317026883616793),(329,1458228),(330,1116997172333822006),(335,111226783863323117767434264),(336,1878034033922203674),(337,1121531562515169320),(338,1204276),(339,2072628),(345,1049457474527199284),(351,1012719580152844824450391343129),(354,14631420108),(357,124826092322162295106363431),(362,18740379562070184911118358),(364,520012603617721477036034394184955246100524),(365,104465886920854),(369,1540282755446136839),(377,138546787024920),(379,120960776290356),(382,3910993503941745344556),(383,4575269945379467411500),(388,4612122919274396909628),(395,210015110357054),(404,138553766576195),(405,881516675039932465394288345092),(406,484580037223544979833145699940831389499438),(407,3689794720588882346055),(408,2535563662182935433296210846433284),(411,1810638),(416,1459221259950268420),(427,1126023616599310495),(428,549495783549231145),(429,51509734935510604948797150121458548742),(436,14056914439506230026321),(437,9798992004),(441,12102523333613012975620),(445,41376562066935109343094662936440152089),(446,1860043277463117846),(447,15053020595190753755202),(451,32946955232168386186657838),(452,138555176222816),(453,14698553488),(454,16979730565),(455,9445746396615620681873),(456,6912983127),(457,166075741785529244452582701966620921004073),(461,102815344263220),(463,7220787912409933663549492291813412),(465,1932099771653791756),(473,9076843046387410673871),(474,124830151204843860328374294),(478,2535563674877837207445473226784809),(479,63140865403073370083766632522994696252),(480,135800693096500),(481,27716673615),(488,15385134050510213914643),(497,15053020599039849799746),(498,12987985061900783452168),(500,118209782145156),(509,1071984270166769830),(510,1035927976363614262),(521,69521499417757328163020808),(523,4612149940870751641641),(534,29319845686869884097708052),(536,77375753956342839862763558),(539,16711950519),(540,9187586560674829631529),(545,3121521),(546,74357461270451130555687062),(561,5839118384),(562,124826092304153396034289690),(565,1787965337627672585),(566,67707742001203571594543246),(572,37480611536681379444654146),(575,1491011),(576,9445872504553489522904),(582,1013422626436186257),(620,16913375373),(639,1261090910469521416),(642,136904097587398),(660,2150098843603716459575852614696964),(662,1499188),(672,980559736200540834082450784297),(675,37480722248663321169739820),(681,138554371571884),(693,16040706222),(695,1589822349669490710),(698,1720577375983206447),(699,8449626720234194182292),(705,9298203974172413665476),(709,1909593318791725106),(739,15054263590886797008958),(741,71939609694265668510605484),(752,563003284903133216),(753,16980582625),(754,1022646678062650957788982468678),(768,1751936540138848260),(770,1769950938648330244),(771,2951794321361308139528),(772,3910993502292410744876),(774,1823994134176776196),(775,1842008532686258180),(777,15385147558008749203476),(779,3800466176180469702681),(781,3547445),(786,1540282755446136851),(788,125908712800453),(793,3514649),(794,3547417),(797,3350811),(803,127005875388591),(806,3252519),(808,10330568524684251570196),(811,3547433),(812,3481897),(818,14794766178158820032578),(819,1819512527466643500),(820,1842030525603495980),(830,138555177050236),(832,3137847),(835,3547447),(840,1261061223655587857),(841,196819494412375),(844,3252549),(849,180877045629008),(850,136904097587350),(855,117661570228358),(857,1878068121400131634),(858,1945622115810689074),(862,12282224787),(881,963850593599782998),(882,8412152194057900466201),(884,14499438108649850052614),(886,3416421),(887,3449189),(888,3481957),(891,1711436586065633340),(894,3481959),(898,1657385142790660173),(899,1008886589873487968),(903,3481969),(913,51177427936563469212387987541813526534),(914,136354073264332),(923,1116993323170717828),(932,563005482785480745),(934,4990007617582793082260203461935129),(936,139104932782228),(962,136904298873028),(973,126045163959114853190877234),(976,139104999997588),(980,15237433991081509568534),(984,15385147558008749203492),(994,1585320401323090000),(995,4501501006573151379494),(1005,14648255077280829849604),(1015,15385147566807593812028),(1016,16040706239),(1024,15436669071),(1025,8191250689517163757703),(1044,111233277801860082050605073),(1047,136349240836228),(1048,14698143892),(1054,13134644787066249322537),(1069,309518258860444672981253660708),(1073,262474118076930293647676858374),(1077,1585320401322582033),(1078,16980590828),(1079,2892057),(1081,1117016417277452433),(1082,210015110283326),(1086,108313439240333),(1087,3383639),(1090,3383607),(1093,3416445),(1095,37783433354953239219109968),(1099,1013430327178821791),(1101,1544786353395785750),(1103,138003475005588),(1105,3383679),(1109,4612235518062315143248),(1110,141303955292256),(1113,4501469478079372591136),(1117,3514721),(1121,210015110414398),(1122,1459221261091119108),(1128,1107986125593821247),(1129,262470492037476332793191841836),(1140,139102718148756),(1147,3383655),(1148,4612172463818771251236),(1151,563010432869728304),(1153,1040432131183157383),(1157,188022595969046),(1161,1540282755445891091),(1163,37783433282875301464145940),(1165,120959500714117),(1172,9298203974172413624516),(1177,3449161),(1178,2892105),(1180,3579091732649788833800),(1181,4501428926438655279142),(1182,716156463324733575),(1185,767611684168060962188527058950),(1186,4612235510914549940301),(1190,1387141674270367780),(1191,11990861078954968186946),(1192,936845489248256133),(1196,1076413643564236848),(1200,105015642619928),(1201,1044961022798831685),(1202,28412966863738020437475350),(1203,11437445226701668032534),(1204,14056914439506230026281),(1206,208915598712924),(1207,13134568224770857803817),(1208,9076843046387410649286),(1210,1026920778988101686),(1212,193520556802080),(1213,140754200363223),(1214,138003474841748),(1217,3578974621465345032200),(1218,1711436586065633372),(1219,1477224662940590105),(1221,1585320401456857105),(1222,1787965337157812228),(1226,3579091711206292111377),(1230,1711436586065436741),(1234,180326148710470),(1235,1333088032240377873),(1239,180326417088520),(1240,1477234008789426201),(1243,139104932790455),(1244,3579082725450399875080),(1247,14610298737421724516418),(1253,1121496924475875478),(1254,139104933036264),(1255,3481929),(1256,306258520033099793),(1263,9335097462319832473764),(1264,1139547611433074904),(1268,1711436586065240109),(1269,3800421122591674408982),(1270,93702598165064096694992915),(1274,93695551441256352915464217),(1282,16712007895),(1284,74357719601440902302318798),(1285,14765252755),(1288,1661854653530554376),(1296,15237506057473788264470),(1298,9187487476534352683215),(1301,140754200477921),(1304,16711950551),(1307,1026939474309972100),(1311,1612345297286389801),(1318,563006585048530982),(1320,139104932855904),(1323,24025817155),(1331,1477224662806372377),(1333,59378191638545),(1337,180326417072136),(1340,17181942010),(1347,180324470497288),(1349,563009333223882800),(1354,1612349146651090982),(1357,120957890150545),(1359,1612349146651205670),(1361,999899734335545494),(1366,1035907085977919529),(1370,14765719699),(1374,100616455315609),(1376,1261089810957910024),(1387,1612345298225913897),(1388,139104060407987),(1402,8191210140077483237511),(1403,1333091880732491801),(1410,15827698258649697951764),(1412,195729983045699),(1415,208915598712892),(1416,17181311039),(1417,8302025743848468373649),(1422,1117010915759415428),(1427,262472003526792244406432153644),(1428,210013029621815),(1433,1657393387718156329),(1439,121505699561488),(1442,3579091739247529984008),(1443,3579091732649654616072),(1450,1026939476390346884),(1452,1076480171736342663),(1453,193520556818524),(1454,14942340134597927993410),(1455,14610298741271156064322),(1456,136903963369620),(1461,4612172460518827204656),(1462,3579091711206761898004),(1464,1585320401456799761),(1473,140750240456849),(1474,563009333962178640),(1477,463918593596334088),(1479,609136020532996765649718132870),(1481,1540298698834763798),(1486,139104933036248),(1489,56826646987983072070380302455355416580),(1491,1556529),(1492,4058720595962860273696),(1494,262470492037476332793527459884),(1499,14563328024),(1500,84122707042437),(1504,1108004270018969750),(1506,8412706208290927378564),(1507,1031448024223162516),(1517,139104932036704),(1520,180324470562833),(1525,1603340847884836900),(1527,252559716987521837668862312452),(1528,1387141674270367764),(1529,1121520017173348568),(1530,120960776290437),(1535,163284859355184),(1545,2924853),(1546,9076770979996205965462),(1549,1855516035382657044),(1550,36875853429412795251048468),(1564,139104932790487),(1565,136904097587335),(1595,130306893258900),(1601,2951794321361308123144),(1603,14020088513049064284205),(1605,32040076413534073967444034),(1611,140753394712749),(1613,3579091711206292094993),(1614,1711436585125765173),(1618,11363649245956488470569),(1621,11437373172956055117849),(1622,37782953658532082238308398),(1630,1477237308465479748),(1631,210015110357086),(1633,202317522141229),(1636,14765211781),(1641,125908847100037),(1645,14765138053),(1650,59847953106113079178043527),(1654,210013029638203),(1656,5839118344),(1665,116011228913830),(1687,1116993323573371012),(1689,9076843046387410387110),(1690,623991905946860888497117528197),(1691,1477234005500821509),(1693,563006582968270886),(1696,16980574433),(1697,136349105725449),(1698,1116980129031184516),(1699,1117016417612955807),(1707,1855542427017584676),(1712,463918594066292761),(1717,1603372184301789285),(1720,55012655588442697659498521),(1722,6913007703),(1724,4575269945379467411493),(1728,1139536064816021652),(1730,90720045269125),(1731,117661570228367),(1743,17181900983),(1753,15089733919008555704326),(1754,1044961022799651021),(1758,124825649622825273462874167),(1762,77380403053827703516528799),(1763,136354878718039),(1765,990900231460782224),(1767,124807321936022),(1779,202317522370637),(1781,125358352932996),(1784,124830151204845509595815961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692545 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50e49e8bb9105d 0x14028844f011d 0x48c25680d0811f 0x155c07c83010f3a) (w 0x14422780311026 0xc642e808f000a 0xcda028c2f91959 0x4fc091824f182a)) (q (w 0xc43ce84050b52 0x1124002c0050306 0x9fc0eb8a108063 0x25445aa408f81d2) (w 0x55c3ac8a251002 0x21ac09d843b010e 0x223c45d827d092e 0x25b429b87311516))) (q (q (w 0x213c1f584050b82 0x12e42d2800110be 0x2f0401e86a481a3 0x1b5408388f71146) (w 0xfac2d28979085a 0x2d5403a80c0807b 0x55c03c8a251002 0x409d843b010e)) (q (w 0x97420285a50546 0x1d5c3ad80d8810f 0x21c24b80fc8183 0x169415184b90182) (w 0x2ad403d40e987d6 0x21c25984b1066e 0x2e7425c81d104ba 0xca4074407b8b4a)))) (q (q (q (w 0x16941518b9d00f6 0x1e3406c407b87d6 0x1ec3cf87950f32 0x16941518b9d0316) (w 0xa2201ec03d00f7 0x19bc5d48cc30336 0x1c3c58486050aae 0x1b437688f71146)) (q (w 0x1b5c36a86db00c6 0xfac03d84c51372 0x107c19c80e301c2 0xa8c068803d01be) (w 0x642d28b9d080a 0x31201ec0050062 0x2e74151803d032a 0xc400285a50002))) (q (q (w 0x1ee08080b0807b 0x1b844d880b9097d 0xfac3188635139e 0xd2c24b8270810f) (w 0x45e086a501b6 0x37c3a840b98b4a 0x21c05c81070296 0xa3c4f040b980e2)) (q (w 0x42d280b9018b 0x26c449a84be8173 0x2f04352834b092e 0x1e2a068c3eb0b4a) (w 0xdac096879712ce 0x1aa424b86871876 0xfa419c8a67168a 0x52c06f80b1083e))))) (q (q (q (q (w 0x404380d1020e 0x3a620283eb00e2 0x1c404384ff01a1 0x2cfc0608758810f) (w 0x1bb42828b09017e 0x299c5a286a1092e 0xce401780350012 0x62c20f8b6116aa)) (q (w 0x3a4043874d01be 0x42d283eb080a 0x259a017c0b900e2 0x12cc0838505019e) (w 0x12043b1814901b6 0x17e43b6897b03b6 0x1de42ab85a5136e 0x42d280c50002))) (q (q (w 0x41c1354087805e 0x2bc33380d716ba 0x54407c87630606 0x1dec0ca85a503b6) (w 0x43bc80eb0aae 0x1ec1f440b987d6 0x1db4000896100ba 0x1de45c2853f0172)) (q (w 0x21c3c083eb0002 0x42d28439005e 0xc40028019007a 0x140188c38805f) (w 0x176245813a807b 0x2e12043c5a50545 0x155c29b896d06d2 0x28c442288430173)))) (q (q (q (w 0x641c480870002 0xf40178031000a 0x1c1c10a80b0807b 0x30c3c98c3b00f2) (w 0x121c16240798b4a 0x7a058c4ab01e2 0x1ccc0d28a570c36 0x184c2ed89170df2)) (q (w 0x2c402e401f8b82 0xbc01880790102 0x2e4456405d800a 0x17f400088451086) (w 0x6402e828f0b6a 0xf401780310b4a 0x1402280050002 0x2d741f180ea800b))) (q (q (w 0x97419040198936 0x3541808b710ebe 0x218441681110406 0xbe002883f093e) (w 0xb43af86d516e1 0x11d401788130272 0x95c43485ff08e6 0x12e46ba849f10ba)) (q (w 0xb63bf8005107e 0x129434f89a51915 0xd441c88a2108be 0x2184416885d0aae) (w 0xbe002883f0222 0x15ac13c88030d5d 0xecc50489710fe2 0x7b4505882e8063)))))) (q (q (q (q (q (w 0x2a41e683c907f6 0xd5c314403d84d2 0x133c018803d0b1a 0xf613484db000a) (w 0x159c0078c7702b5 0x1c941b080ab07b6 0x59c0b4816b06d6 0x103c01e84c902ee)) (q (w 0xc4948d470832 0x350426d80a904d2 0x184033800e807b 0xd5c0b58a9b0b9e) (w 0x351c6e2872507f2 0x444588820280bb 0x1bb400987ee80c3 0x350c54389d10d42))) (q (q (w 0x1441f81110ebe 0x17c43140138a6e 0x1c9c338869f000e 0x80c14689650606) (w 0x71464584a308c2 0x4c1f7839d067e 0x44414d85c10ebe 0x20b44308005107e)) (q (w 0x33c429b802f09f2 0x1e002883f1a86 0x28c1fa840700b9 0xe3c0308497099e) (w 0x3504434883f0f3a 0x822009c25d000a 0x282c11180490142 0x4c26384c9027a)))) (q (q (q (w 0xf442a800704ba 0x21a43ce8471005e 0x1dfc016884b1a82 0x2d641e483fa8027) (w 0x160c6da838b07f2 0x18ac560405d89b6 0x125c6a383b50116 0x4446a1805d0996)) (q (w 0x334c035836b0f3a 0xd5c2c6803080bb 0x1242548897080e 0xdac0f6805d04ba) (w 0xbc03584db04d2 0x35043ce847119a6 0xbe002883f1096 0x1c9407781670919))) (q (q (w 0x101c5e240318092 0x336c5898031070a 0x1e74238800704ba 0x21544258d4110d2) (w 0xb43bf8013005e 0x155c47b85e4800f 0x159c02b401386a2 0x7ac699850b044e)) (q (w 0xbe26d82690b56 0x1a7c3ce82130521 0xbc42e83510026 0x21a43bf8005107e) (w 0xc6016884b1a82 0x1bdc64e85750659 0x1c9c37587090e7a 0x4c22f84a50dfa))))) (q (q (q (q (w 0x17041c8869309ae 0x246c21040498a6e 0x340c16d8d2f042a 0x7ac3ce830f021e) (w 0x2154024885d00af 0x21a400388130062 0x20b4016884b1a82 0x14238883f10c2)) (q (w 0x95c6a08dc6800f 0x2692016c005107e 0xc61d083990d46 0xc4430882d1915) (w 0x155c1a8839108be 0x20fc678885d1aea 0xc63bf8071000a 0x326c15580ed0641))) (q (q (w 0x16ac1878db305ca 0x204c01f81f50262 0x2ad466980bd105e 0x116c2ff837f0f3a) (w 0x12e424f847308ea 0x33c42388861105a 0x1441f802d10d2 0x52024c77f00e2)) (q (w 0x1a7c30d888b193a 0xe6453386a90d42 0x12a02ec3a1073a 0x186c35980390332) (w 0x1afc18283030d0e 0x118448582030d8e 0x44402e8c8b0946 0x1c467885c10536)))) (q (q (q (w 0x88c6978af48073 0x17666d830f1a8e 0xe74535875f0f3a 0x204c23883950742) (w 0x162c122819680c3 0x21d4304829d023e 0x1b0c39e867713d2 0x15542af81bd0e5e)) (q (w 0x1c414383ef11fe 0x19e27c80390b82 0x22c049800d0429 0x1d7c439805d0006) (w 0x128c22e847100ce 0x16ac0308c8b08c2 0xe442584db1026 0x1c467884dd09f2))) (q (q (w 0x20b44308005107e 0x21a401880490f3a 0x363bf8007005a 0x127c23984750725) (w 0x24c04240318b82 0x1e7401cccdb00ba 0x8743af804990e6 0x212c0308c8b08ba)) (q (w 0x204c17c82fb0062 0x6ac02a85370e92 0x21a4678800d10aa 0x20b40038071005a) (w 0x1441f877f10c2 0x2d4469400788e2 0x92c399861b023e 0x34bc0b48cc8801b))))))) (q (q (q (q (q (q (w 0xc6c1198125001e 0x1a04461405d861e 0x21a2033ccab00c3 0x20a40c7402d805a) (w 0x32ac409802f057e 0x1441f882d0bda 0x15cc134896280d7 0x195c1f7882917c2)) (q (w 0x1c3c39689330e66 0xafa03cc4db0e5e 0x11c1b94081831e 0xb4c4f6802108d6) (w 0x204c14d8111060a 0x230c03c8081005e 0x217441f882d00d6 0x195c31a8687000a))) (q (q (w 0x1c9c45187330c36 0x1cbc387872d1266 0x8642a86990c9a 0x38c5f8811f060d) (w 0x1a3c13388751746 0x186c01080478cca 0xdfc451887f0e66 0x20b4332863f137e)) (q (w 0x20fc39383c310c2 0x10ac0a54021800a 0x1b402f82911b66 0x1441f882d0166) (w 0x1cb449987330c6a 0x15e245805680bf 0x15c409818f0085 0x186c023874900be)))) (q (q (q (w 0x212c451887f0e66 0xdfc39888bb03f2 0x218441686650c7e 0x1c2ed87270786) (w 0x1441f877f0b82 0x1dfc42e8021005a 0x176c39888bb03f2 0x20fc003802d0b82)) (q (w 0x5c40a64021800a 0x2ccc1a9842b0e46 0xbc0388829130e 0x15cc2f68cab1026) (w 0x1704430882d0aea 0x1441f83e70a7a 0x204c08883b48087 0x17e41f8269005e))) (q (q (w 0xb9c59485cb1025 0x1834333848b0aee 0x1c8c19c833d01be 0x2ccc533834b06a6) (w 0x1554489805f130e 0x20b42ba85730086 0x195c31a868710c2 0x228c43f87330c36)) (q (w 0x1c3c39689330e4e 0x22ec0fc884b0e5e 0x20fc2e085db0e62 0x136c1f3853d000a) (w 0x1ba401b404390aa 0xa2402b866f1026 0x2f841bb824100c6 0xe8c2ba8a8b12de))))) (q (q (q (q (w 0x14f41f380430676 0x1dfc42e882d0042 0x1bbc49987271146 0x212c397870f0e5a) (w 0x176c39888bb03f2 0x20fc003802d0b82 0x1844a14021800a 0xfc14d8111060a)) (q (w 0x2a4017836b1026 0x157c42e8005107e 0xc140ea82d48087 0xdda02bc27f0222) (w 0x195c49982110052 0xa62bd87130e1a 0xfbc01cc0390ebd 0x15c409802907ba))) (q (q (w 0x282c021807104fe 0x157c32686990916 0x2c9c4df884b0f3a 0x218441684a5093e) (w 0xa642a8005107e 0x5141f080b719e1 0x3ec2eb8bad060a 0x204c39387090222)) (q (w 0x2184416802f00be 0x10e00285c1107e 0x18d41f783eb0101 0x9fc31f874111fe) (w 0x19941bf855f04ce 0x10c0388cf111a6 0x20fc430882d0052 0xa642a800510ba)))) (q (q (q (w 0x2c9c5d6855f00cd 0x10e17d82f9094a 0x1dfc17d82f90051 0xa6010802d000e) (w 0x228c1e1870f05b1 0x14dc4c287270e5e 0x20fc430882d0052 0xbe400285c1000e)) (q (w 0xa6016802105f6 0x5c431803f0429 0x994169879d007a 0x24a4409829b0222) (w 0x20fc4308269005e 0xbe42e085d3000a 0x217426d848b05f6 0x144c06481a0802f))) (q (q (w 0x15542d5898d19b6 0xd2c1a9833d0ebe 0x299c41488ab1026 0x5c00a8541130e) (w 0xde417c8861105a 0x1a1c39383e7072a 0x24cc399861b0cae 0x122c397870f0e5a)) (q (w 0x1cc445d81f91096 0x20fc2e0853d0bae 0x1dfc42e84db000a 0x8a200bc02d000e) (w 0x2a2c2ba8be112de 0x1c3c00b88550676 0x1cbc45189330dde 0xf9c2eb87270e5a)))))) (q (q (q (q (q (w 0x1c43080290a7a 0xbec17c877f0b82 0x1a3200bc02d0042 0xbb4088830702c2) (w 0x242c489887504ce 0x1c9c43f88a308ca 0x20fc20084a30b82 0x1e6c0254021800a)) (q (w 0x3ec48583050d7e 0x128c2e0829b0222 0x99c30440298802 0xf625188a310ea) (w 0x20a43af848b0091 0x1c240fc884b08ba 0xf4329869f0daa 0x21540148813005e))) (q (q (w 0x25b40fb85db190e 0x1c3bf88610042 0x5c42e802d0b82 0xa5200bc005107e) (w 0x41c08881d30602 0x228c5108a95062e 0x17042ed872711ee 0x1441f83510aae)) (q (w 0x32b41f38b848043 0x128c2e081df0086 0xe2014c2f9094a 0x23c13f8b8b07ba) (w 0x125c12d805d00e2 0x212c24583910f3a 0xf9c131402f9aea 0x17044698609195a)))) (q (q (q (w 0x20fc017877e8073 0xa44098039000a 0x129401082f905f6 0x218441683910946) (w 0x5c3bf8005107e 0x2bda003c02d000e 0x18d432b814b056a 0xc5e3401780e2)) (q (w 0x1a444378b708007 0x3c093836a8043 0xfec4ef81e703da 0xa613480a909b6) (w 0xa442a81b50655 0x1441f88610346 0x9a41da8c1a8053 0xa41cf402d8536))) (q (q (w 0x2ca42aa855f0b0a 0x7f4378890b085e 0x19c433b887f1146 0x20b401688550572) (w 0xd2c14d8d7510ba 0xa6002883f069a 0x11c42048dcb0841 0x54c0fc807d00fe)) (q (w 0xed46a281750daa 0x1c13480a909b6 0x20fc6ba885d10d2 0x2532016c0df000a) (w 0x218c0da81b31826 0x157c1c3858517de 0x242c21786251652 0x21fc45181fd0f52))))) (q (q (q (q (w 0xc0c4318964805f 0x39444d8403060a 0xadc01281b10656 0x215401786710dd6) (w 0xd341a98029005a 0x127c09f8861105a 0x20fc6ba800710d2 0x78a012c29b000a)) (q (w 0x21541ba82b70082 0xc0c16982b9005a 0x1a1c30d89cf060a 0x10cc36386c31136) (w 0xfac430829b004a 0x1441f8d75093e 0x204c0f58abc804b 0x35d442e8007004a))) (q (q (w 0x963ce8005107e 0xa623683d51b0d 0x1ea43128b290a51 0x6a460d887f1146) (w 0xb624f829b034a 0x29cc141839d1759 0x15043ed80690422 0xb444858b2903f2)) (q (w 0x19644e7870f1176 0x19e4442887f1146 0xb415e86710cee 0xbe24f829b069a) (w 0x1b1c30d802d0579 0xb624f802f0866 0x4cc6a281f319c9 0x1d7c23880f30446)))) (q (q (q (w 0x1b54384882903f2 0xbe06f86530d3e 0x15043ed80691a6d 0x253433b89cf0e1e) (w 0x242c3128b2906b6 0x221443f88a305a2 0xd2c1a68353005e 0x32941da86708073)) (q (w 0x1a01ec85504de 0xa6c4f5885d0072 0x1441f802d093e 0x351201cc82d10c2) (w 0x20a4014875f071a 0x273c387802f0602 0x1b0c43f889b0cae 0x1c01c84330d8e))) (q (q (w 0x127c14d89eb10ba 0x20fc43484b9005a 0xf44168861000a 0xa6c4f5885d093e) (w 0x960128005107e 0x166418d825110d9 0x21742d5813505be 0x204c090830f1aea)) (q (w 0x21a4003883f004a 0xb6a012c79d000a 0x6243ce402983d2 0x12e42e9802d8bfe) (w 0xe6119800e805f 0x176a01ec02f0049 0x1b54445887f1726 0x642020cb5b0dae)))))))) (q (q (q (q (q (q (q (w 0x2cca024c5d30972 0x216a02ec9e90886 0xd346788463040a 0x11d402e8bad0aba) (w 0x170410180410612 0x204c020c3eb093e 0x1441f8861105a 0x12e42e985ff1b3e)) (q (w 0x54a012c03d004a 0x3dc505803d80fa 0x41c003879d0926 0x1e74024802510d2) (w 0x14d44628a6a8093 0xd1c300811d0d2e 0x272019c01d0066 0x151a02fc5490a96))) (q (q (w 0x8ec35083a10542 0xce443e8a7314d6 0xcc02f886d12fa 0x1d7c03780cb10aa) (w 0x54408a8113105a 0x5dc0af817b0092 0x1c41f802501ee 0x18643480050926)) (q (w 0x107c23883391689 0xa8439c4063883a 0x234c31d8875019a 0x2daa033c37f175a) (w 0xa1c67880670a7a 0xfac24f830900de 0x18140348cf080d7 0x63423a863d00ce)))) (q (q (q (w 0x45408984c30f8a 0x176a033c49f07d6 0x1b5c06a888b08ea 0xc2402e806b00ce) (w 0xfac24f85c102a2 0x2534594815480cf 0x184505814280d7 0x943ce810701ee)) (q (w 0x1aa030c471000e 0x1b54343861b1146 0x5440308b5b0dc2 0x44c0248861093e) (w 0x186002883f004a 0x16ac187823f05bd 0x35d442e879d026a 0x124c0838005107e))) (q (q (w 0x9443480611026 0x1ae3d886a080c3 0x4fc430882d00cd 0x20fc0248025000e) (w 0x367a012c061000a 0x174c25c80498bfe 0x9603080251026 0xc0c030c19d05fd)) (q (w 0x1b0c44d80678e1e 0x1b6c033856e80f3 0x17540184067893e 0x3cc019875e8063) (w 0xce42a8471105a 0x21b44c1833912f9 0x1d7c02f806f050e 0xcc065875e80df))))) (q (q (q (q (w 0x1c07b817b01e6 0xb342e3403388e2 0x2d1410689af067a 0x199c0aa860d00d2) (w 0x1c3c594819d0cd2 0x1a1c32b88a31266 0x1b8436a86d90db6 0x5441f5849f03f2)) (q (w 0x42203ec1150226 0x26c39280991a8a 0xc045d683bb096a 0x1fe0bd8861105a) (w 0xd341ef802706e1 0x234c03481a90576 0x754198861b1266 0x24ec08987410e76))) (q (q (w 0x11d403f820310ea 0x2184416847108e6 0xbe42e0829b093e 0x1c07b883105f6) (w 0x1441f84b90f3a 0xd44be87a0804f 0xf2034c17b0152 0x1c07b8a0b1a8a)) (q (w 0x1e7424980f700d2 0x20fc6ba885d000e 0xbc434403d800a 0x29ac3af402f807a) (w 0x11e40a183390742 0xffc1a68d450842 0x1cc21784330066 0x127c03c862505c6)))) (q (q (q (w 0x3dc434815107d6 0x1c41688611416 0x94238802f0f3a 0x144a01ec005107e) (w 0x35e42c682e912b2 0x136c02f806f10da 0x13414380cb10aa 0xcc3af8083009e)) (q (w 0x44c08a814302a6 0x282c0bd803d020e 0x94430847101ee 0x544003879d093e) (w 0x20fc6ba885d005e 0x19a019c869000a 0x20b401981f900fa 0x1441f802510c2))) (q (q (w 0xce017815107d6 0x1f418f83010add 0x174c01385ff03f2 0x94430882d0066) (w 0x20fc25c802f093e 0x2b644814027800a 0x31dc04b80910106 0xce0bd813502a6)) (q (w 0xc6c2cf864703f5 0x25c01a811b0842 0x5ec019873701e6 0xbc003847101ee) (w 0x35d442e80271026 0xce002883f10d2 0x1c3c676824900c1 0x7e436a86db1146)))))) (q (q (q (q (q (w 0x127c01288610066 0x1441f802f07d6 0x942e98048804b 0x9601388130972) (w 0x9400380591095 0x9604f82da800f 0x40c381111019 0x1d646ba8754804f)) (q (w 0x1c4641402f8ea6 0xd60d480648067 0x32fa01ec0450ef5 0x2c1433c40498d02) (w 0x2c3b9404d97e2 0x228c6de8316809f 0x169c15140598aae 0x1860d3884080bf))) (q (q (w 0x217c2fc81890f2d 0x2f6c1c440658002 0x1c03280611aea 0x124c0bc4065800a) (w 0x19e003800110be 0x1a66b08d751011 0x163403481ad0399 0x424985f914f2)) (q (w 0x1a46ba838880d3 0x1c032800500c2 0x35d4086406580ce 0x1c030806700ca) (w 0x178c33e4065800a 0xda032c00700ca 0x128402d800d00a2 0xfac07585570936)))) (q (q (q (w 0x292006c5c103be 0x3ac00680fd08e6 0x362e081df07d6 0x6dc01182f900d5) (w 0x192434c853f195a 0x2d745af80c7170a 0x36424d84a100b6 0x17040ef83eb01d6)) (q (w 0x31c1ba403781c6 0x1cec23981471266 0xdc65f80fd1166 0xfac2e080eb001a) (w 0x20e4032883b102e 0x3600280070002 0x373c27b81c30255 0x10545c289290a6a))) (q (q (w 0xde2e984710922 0x70c1a3802b1a69 0x94371402b8202 0x1af401b802b0256) (w 0x1e4402f8261061e 0x1942e980d9106e 0x441c883b102e 0x201c1f58005000e)) (q (w 0x1441a8005001a 0xc040cf8758801b 0x127c08881bb0042 0xdac04f810e804b) (w 0x11cc0fb402b8d7a 0x99c43a86091746 0x21fc45189e9133a 0x2d1c36b86d51116))))) (q (q (q (q (w 0x62c036898b02da 0xde1f5849f0b82 0x97466d807502b9 0x14401b802e80a3) (w 0x1e5c35e802b003a 0x21644228025101a 0x1c00080051046 0x253a00ec065001a)) (q (w 0x32f42b98023133a 0x128c1a885570b82 0x1a7c3938391094a 0x10c1df40238e12) (w 0x164393802307ce 0x129425183510b82 0xfbc01140258722 0x20241098013005e))) (q (q (w 0x206c4238793004a 0x4002801d1aea 0x36032800d000e 0x53c4bc8473018d) (w 0x18cc45d89b107ca 0x1c433b8679139e 0x17406387228027 0x1c404785c10936)) (q (w 0x4c2f0835507d6 0x205c41d80011072 0x76002800700ca 0xbec33480190ccd) (w 0xfac038808f05f2 0x205c41d80011072 0x66003800500ca 0xc3c01f8aa30051)))) (q (q (q (w 0x3840838791022e 0xd400e80330c0e 0x1c41f584970032 0x20e400981dd100e) (w 0x19440b883b0002 0xd02009c005000e 0x1a6c025883d0bc2 0x1b5c6d9898d0dda)) (q (w 0x130c07180e106aa 0x4c5b68b471272 0x1c4047883b102e 0x1c000883907d6) (w 0x26c2009c065000a 0x7c39680c71266 0x128446982f903ee 0x1c404784bd0936))) (q (q (w 0xfac2e0805d01d6 0x6409480fc8033 0x20ec40b80650026 0xfac00380011072) (w 0x1044064013800a 0x442c8823004e 0x18b41e8860e8033 0x36cc097814b0352)) (q (w 0x272c14c8c1c803b 0x36cc00e81070852 0xd4c038837f065e 0x21fc4518046803b) (w 0x26c4354869f0c36 0x1d241848019003a 0x43cb88591046 0x661f585c1128a))))))) (q (q (q (q (q (q (w 0x1c3c00a81631361 0x1b6c32b861b1266 0x1b8436b86d50db2 0xbe401881f9168a) (w 0x33c402e89450032 0x442c88230b82 0x19424f807107d6 0x4c40f44015800e)) (q (w 0x8c415580bb05ba 0x169c18780ff0636 0x35d400a40198002 0x1e4a009c00d0026) (w 0x1c400084130032 0x44228d611012 0x340098005106a 0x35d43bc400d800e))) (q (q (w 0x566ba81868027 0x43402780010025 0x1140038005001a 0x114c5f9400d800e) (w 0x4e006848b000e 0x37aa00cc2610b79 0x28ac2c8878517ea 0x122c22985fd09a6)) (q (w 0x3422985fd0032 0xdec41c4019800e 0x1c00080051076 0x13200ec2c908fe) (w 0x2ab406f86b5002e 0x28c5e3820707fe 0x12a409b866900ee 0x3ec02e87970606)))) (q (q (q (w 0x125c14d85c100ae 0x15442781110026 0x64032801d10b2 0x17f426983dd0442) (w 0x1c229848b0002 0x1244fa4017801a 0x4c24b801d002e 0x201a009c01900ca)) (q (w 0x10dc4064017886e 0x125c5f9401d8002 0x74229848b0722 0x1c0068005002e) (w 0x1c246f340138026 0xa0c1818bad195a 0x34ec25184a511ee 0x105c0ef8a3f077a))) (q (q (w 0xd440ed85c10aae 0x760228762802f 0x61c01e8195002d 0x11421b876c802f) (w 0x64009804f002e 0x340038065000a 0x1e11e8038800b 0xb12006c08906d5)) (q (w 0x3d2009c8310432 0x7040ac4017800a 0x141534019800a 0xd1c12c800c803f) (w 0x40c159400d880a 0x8e2248405140a 0x21a012c00510d2 0xa9c01240278892))))) (q (q (q (q (w 0x16a42224025800a 0x21b40d784228053 0x14249810311d2 0x142498103113e) (w 0x5c4348d4108b6 0x35d4030402b804a 0x442f8389004a 0x9600282a70056)) (q (w 0xae00280f50efd 0x3a017c00502b1 0xd8404883db0ace 0x12bc1f980a702d2) (w 0x4c0bb822302f6 0x3e00281030916 0x2542ab85ff0861 0x76c03885d30b82))) (q (q (w 0x5944258019004a 0x325a009c0050056 0x13642a9817302fa 0x12440148b1d0396) (w 0x3740068277066e 0x10142e985ff0f3a 0x136c0b280250206 0x20fc002801310ba)) (q (w 0xc8400d80ec801b 0x8403183010b2e 0x174c24f81bb0bfe 0x116c081811100e2) (w 0x1e7409f84250972 0x34015802507d6 0x2eb2009c0050032 0x1a1c43f82d11216)))) (q (q (q (w 0x29ac354869f0a7a 0x15dc14c833914ce 0x2741f7823b038e 0x33c43ce800f0ebe) (w 0x1c443082c908fe 0x5ec26c81cb0222 0x212c08180030916 0x136c01285d30026)) (q (w 0xac0068d6110ba 0x14b2001c0050032 0x14b4409400d800a 0x2e3a001c0050006) (w 0x400e80af0282 0x7240c385a5080a 0xc013807b004a 0x3e5db804f000a))) (q (q (w 0x70415181030781 0x8a009c0050006 0x25200dc003000a 0x1f1c1808071174e) (w 0x862e081db0aae 0x9f41f78bff134d 0x17f402983230ea6 0xc043c88021106a)) (q (w 0x942e085570f8e 0xc000883903b6 0x3c00c801b100e 0x1424582f6801f) (w 0x54007401b8b22 0x3c6b080218006 0x90c07f40238032 0xc043ac8103011a)))))) (q (q (q (q (q (w 0x44424f81bb132a 0x6401180050002 0x3c00180250042 0x7413e80ac8043) (w 0x16e42c983bd0216 0xd4422980130bfa 0x9401e8187021a 0x4e002847f0006)) (q (w 0x114c2fe801b0b71 0x3c6b080128037 0x2112009c0210032 0x401080130036) (w 0x35d400740138006 0xc0098001101a 0x14c6b880ac8033 0x16e42c9810b0f16))) (q (q (w 0x6440484530bfa 0x3c009880d0392 0x14b400280030002 0x74c4684003800a) (w 0x4e002821e801f 0x8d200cc0050205 0x14121401b800a 0x860028246803b)) (q (w 0x9b2011c00502dd 0x141404025800a 0xa600286e4804f 0xa92018c0050525) (w 0x1417e4033800a 0xde00282f2806b 0xe6a01cc0050509 0x1413a403f800a)))) (q (q (q (w 0x10e00281be8083 0xea022c0050371 0x140f8403b800a 0x2134528884a800b) (w 0xa0c13f8666808f 0x12e08c883e8093 0x4a026c1a30041 0x1e7a009c36b0086)) (q (w 0x7c0c8404f803e 0x854009404f809e 0x101424980268027 0xa401640518006) (w 0xc00b877f1096 0xb4028883e805b 0x112400c8b54805b 0x4c0048003080a))) (q (q (w 0xba004c02d0066 0x1c2c37680139ad6 0x155c29b83eb0ae6 0x1840258837106a) (w 0x26001802d0012 0x169400d803b01a5 0x2d7402440338892 0x17e401b8201149a)) (q (w 0x1c1414f822f00a6 0x1bf4384873d0ec6 0x2b5c2ab81db11ee 0x11fc0028187007a) (w 0xc00b82c90052 0x202c01c8794800b 0xc0168009000a 0xee14789cc806f))))) (q (q (q (q (w 0x4ea01ec003046d 0x125c4b485d708e2 0x20542e0820112ea 0xca024c0030aae) (w 0x1401b80490022 0x460168009007a 0x4440680390f2d 0x240168001000a)) (q (w 0x29341418034800b 0x2c3c2e081db06b2 0x462ab853712d2 0x1040d1830111f1) (w 0x4440480230042 0x211401e83890a6e 0x40028843108e 0x160018009005a))) (q (q (w 0x2400580290ee5 0x160018005106a 0x28da004c00d1025 0xbc00c80310086) (w 0x5c212845b0006 0x35d4427400b800a 0x217a008c0030002 0x46ba801f803e)) (q (w 0x3602010c005009e 0x19440fc80df08e2 0x116c6f8862b0daa 0x185c434885d04de) (w 0x5c3bf84250042 0x5e0048003000a 0x40108617003d 0x7e0028017002a)))) (q (q (q (w 0xea011c00d1029 0x7c01185f9004a 0xc01080170002 0x5a46c281ce802f) (w 0x6419080e7007e 0xc043ce875f1706 0x44400581bb132a 0xac2e985ff093e)) (q (w 0x240018005002e 0x1e5c1be8d568013 0x11400e8007020a 0x14dc01780310346) (w 0x5408880010022 0xc400e80fe800f 0x6ec4ca83010eb2 0x127c08880070c2e))) (q (q (w 0xff2003c0150002 0x240038001001a 0x11c003c005002e 0xc5c21382ca8013) (w 0x228c02c81fd153e 0x135c00485c111ee 0x212c00088450aae 0x1c08681111086)) (q (w 0x4a002c003000a 0x2429b80050dd6 0x210c4258001108a 0xc5a002c003000e) (w 0x23dc4518a9f001e 0x442285570012 0x20242d3801b1086 0xc003884b000a))))))))) (q (w 0x1bac0268bea8017 0x211400288090016 0x2429b884b0002 0x600180071086) (w 0x122c018859f004d 0x10006 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h56 h58 h59 h63 h64 h78 h80 h92 h94 h96 h100 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u57 Z2076 57),Z3317⟩,⟨(R Z189 u100 100),(R u56 Z1192 56),(R u106 Z2361 106),Z3575⟩,⟨(R u106 (R u78 Z503 78) 106),Z1553,(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨Z766,(R u101 Z1889 101),(R u57 Z2924 57),Z3938⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4088,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1049 21),(R (R u106 Z2168 106) u122 122),Z3397⟩,⟨Z331,(R u57 Z1248 57),(R u63 Z2390 63),Z3653⟩,⟨Z544,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z2699 u100 100) u120 120),Z3861⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122),Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1079 21),Z2220,Z3473⟩,⟨Z402,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2458 u44 44) u64 64),Z3719⟩,⟨Z566,(R Z1737 u42 42),(R u56 Z2769 56),Z3886⟩,⟨Z924,(R u37 Z1970 37),(R u63 (R u57 Z3106 57) 63),Z4003⟩⟩,⟨⟨⟨Z149,(R Z4156 u60 60),Z149,Z149⟩,(R u21 Z1133 21),(R u37 Z2281 37),Z3519⟩,⟨Z462,(R Z1391 u92 92),(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1810,(R u63 Z2823 63),Z3916⟩,⟨Z956,(R u56 (R u36 Z2017 36) 56),(R (R Z3184 u58 58) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1011 u28 28) u52 52),(R u121 (R u106 Z2100 106) 121),Z3322⟩,⟨(R Z193 u100 100),(R Z1203 u32 32),(R u106 Z2367 106),Z3591⟩,⟨Z515,(R u96 Z1580 96),Z2641,Z3826⟩,⟨(R Z775 u80 80),(R u101 Z1894 101),(R u57 Z2928 57),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),Z2185,Z3427⟩,⟨Z343,(R u121 Z1271 121),Z2412,Z3660⟩,⟨Z548,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨Z897,(R u101 Z1934 101),(R u121 Z3039 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4136,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u106 Z2252 106),Z3495⟩,⟨Z406,Z1341,Z2478,Z3733⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1761 u100 100),Z2796,Z3899⟩,⟨Z928,(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63),Z4007⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z4165 u60 60),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1156 85),(R u101 Z2310 101),Z3525⟩,⟨(R u78 Z486 78),(R u21 Z1449 21),Z2580,Z3774⟩,⟨(R u78 Z647 78),(R u36 Z1819 36),(R (R Z2854 u120 120) u127 127),Z3922⟩,⟨Z970,(R u56 Z2025 56),(R (R Z3209 u94 94) u122 122),(R Z4031 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1015 u28 28) u52 52),(R u106 Z2147 106),Z3328⟩,⟨(R u78 Z287 78),Z1220,(R u106 (R u78 Z2373 78) 106),Z3611⟩,⟨Z522,(R u96 Z1587 96),Z2645,Z3830⟩,⟨Z830,(R u101 Z1901 101),(R u121 Z2937 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4099,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨(R Z352 u69 69),Z1282,Z2421,Z3666⟩,⟨Z555,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3878⟩,⟨Z901,(R u101 Z1938 101),Z3084,Z3991⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),Z2259,Z3506⟩,⟨(R u65 Z434 65),(R (R Z1364 u28 28) u59 59),(R Z2486 u80 80),Z3747⟩,⟨Z600,(R u36 Z1773 36),(R Z2802 u120 120),Z3905⟩,⟨Z934,(R u101 Z1995 101),(R Z3155 u127 127),Z4013⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1166 85),Z2329,Z3563⟩,⟨(R u106 Z495 106),(R u85 Z1488 85),(R Z2589 u122 122),Z3780⟩,⟨(R u78 Z706 78),(R (R u36 Z1840 36) u44 44),(R u56 Z2875 56),Z3927⟩,⟨Z980,(R u56 Z2031 56),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1037 u92 92),(R u106 Z2158 106),Z3337⟩,⟨(R u78 Z291 78),Z1235,Z2383,Z3635⟩,⟨Z539,(R u96 Z1641 96),Z2682,Z3839⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u121 Z2941 121),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2211,Z3447⟩,⟨Z376,(R (R Z1311 u28 28) u58 58),Z2435,Z3680⟩,⟨Z559,Z1712,(R u56 Z2765 56),Z3882⟩,⟨Z920,Z1957,(R (R Z3101 u92 92) u122 122),Z3999⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4148,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1128 u94 94),Z2268,Z3512⟩,⟨(R u65 Z446 65),Z1384,Z2511,Z3760⟩,⟨(R Z615 u92 92),Z1785,(R u56 Z2812 56),Z3911⟩,⟨Z944,(R u101 Z2000 101),(R (R Z3180 u58 58) u64 64),Z4020⟩⟩,⟨⟨Z178,(R u85 Z1171 85),(R (R Z2354 u14 14) u42 42),Z3569⟩,⟨Z499,Z1507,Z2594,Z3786⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u37 Z1873 37),(R (R u56 Z2883 56) u64 64),Z3933⟩,⟨Z984,(R (R Z2060 u100 100) u120 120),(R u96 Z3303 96),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4051,(R u1 Z7 1),(R u1 Z7 1)⟩,Z995,(R u57 Z2080 57),Z3318⟩,⟨(R Z190 u100 100),(R u56 Z1195 56),(R u106 (R u78 Z2362 78) 106),Z3577⟩,⟨(R u106 (R u78 Z504 78) 106),(R u63 Z1566 63),(R (R Z2619 u52 52) u59 59),Z3816⟩,⟨(R Z771 u80 80),(R u101 Z1890 101),(R u57 Z2925 57),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4089,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1053 21),(R (R u106 Z2169 106) u122 122),Z3401⟩,⟨Z333,(R u57 Z1251 57),(R u63 Z2394 63),Z3654⟩,⟨Z545,(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2700,Z3866⟩,⟨Z883,Z1931,(R u121 Z3027 121),Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4133,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2221,Z3475⟩,⟨(R Z403 u80 80),(R (R Z1338 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3721⟩,⟨Z567,(R u106 Z1755 106),Z2770,Z3895⟩,⟨Z925,(R u37 Z1971 37),(R u57 Z3111 57),Z4004⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4157 u60 60),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1140 21),(R u37 Z2291 37),Z3521⟩,⟨Z473,(R Z1392 u92 92),(R (R Z2565 u52 52) u58 58),Z3765⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1811,(R u63 Z2824 63),(R Z3919 u15 15)⟩,⟨Z959,(R u56 Z2019 56),(R Z3205 u122 122),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1012 u52 52),(R u121 Z2102 121),Z3323⟩,⟨Z247,(R u96 Z1213 96),(R u106 (R u78 Z2368 78) 106),Z3598⟩,⟨Z516,(R u96 Z1582 96),Z2642,Z3827⟩,⟨Z795,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4094,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),Z2188,Z3432⟩,⟨Z344,(R u121 Z1274 121),Z2413,Z3661⟩,⟨Z550,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨Z898,(R u101 Z1935 101),(R u121 Z3040 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4138 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1102,(R u106 Z2253 106),Z3500⟩,⟨(R u1 Z408 1),Z1352,(R Z2483 u80 80),Z3742⟩,⟨(R (R Z589 u28 28) u44 44),Z1765,Z2797,Z3900⟩,⟨Z929,(R u101 Z1986 101),(R u121 Z3137 121),Z4008⟩⟩,⟨⟨Z158,(R u85 Z1157 85),(R u101 Z2316 101),Z3531⟩,⟨(R u106 Z489 106),(R u21 Z1452 21),Z2583,Z3775⟩,⟨(R u78 Z648 78),(R u36 Z1822 36),(R (R Z2856 u120 120) u127 127),Z3923⟩,⟨Z971,(R u56 (R u36 Z2028 36) 56),(R (R Z3210 u94 94) u122 122),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u106 Z2152 106),Z3331⟩,⟨(R u78 Z288 78),(R u96 Z1222 96),(R u106 (R u78 Z2374 78) 106),Z3613⟩,⟨Z528,Z1591,Z2646,Z3832⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨Z353,Z1288,Z2426,Z3668⟩,⟨Z556,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3879⟩,⟨Z902,(R u101 Z1939 101),Z3095,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u106 Z2261 106),Z3508⟩,⟨(R u65 Z437 65),(R (R Z1365 u28 28) u59 59),(R Z2487 u80 80),Z3756⟩,⟨(R (R Z612 u80 80) u92 92),(R u36 Z1774 36),(R Z2803 u120 120),Z3908⟩,⟨Z936,(R u101 Z1996 101),Z3158,Z4014⟩⟩,⟨⟨Z172,(R u85 Z1167 85),Z2332,Z3564⟩,⟨(R u78 Z496 78),(R u85 Z1490 85),(R Z2591 u122 122),Z3782⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3930⟩,⟨Z981,Z2046,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4085,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1039 u92 92),(R (R u106 Z2164 106) u122 122),Z3339⟩,⟨(R u78 Z293 78),(R u57 Z1239 57),(R u63 Z2385 63),Z3641⟩,⟨Z541,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2688,Z3840⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R u121 Z2942 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z2217,Z3449⟩,⟨Z382,(R (R Z1312 u28 28) u58 58),Z2437,Z3684⟩,⟨Z560,(R u36 Z1724 36),(R u56 Z2766 56),Z3883⟩,⟨Z921,Z1958,(R (R Z3102 u92 92) u122 122),Z4000⟩⟩,⟨⟨⟨Z139,Z4149,Z139,Z139⟩,Z1129,(R Z2274 u100 100),Z3514⟩,⟨(R u65 Z449 65),(R Z1388 u92 92),(R u121 Z2516 121),Z3761⟩,⟨(R (R Z616 u80 80) u92 92),Z1791,(R u56 Z2813 56),Z3912⟩,⟨Z945,Z2009,(R (R Z3181 u58 58) u64 64),Z4021⟩⟩,⟨⟨Z179,Z1180,(R u106 Z2356 106),Z3570⟩,⟨(R u106 Z500 106),Z1518,(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u37 Z1876 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3934⟩,⟨Z985,(R (R Z2062 u100 100) u120 120),(R u96 Z3306 96),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4052,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,(R u121 (R u106 Z2093 106) 121),Z3319⟩,⟨(R Z191 u100 100),(R u56 Z1198 56),(R u78 Z2365 78),Z3578⟩,⟨(R u106 Z505 106),(R u63 Z1571 63),Z2630,Z3817⟩,⟨(R Z773 u80 80),(R u101 Z1891 101),(R u57 Z2926 57),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4090,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2170,Z3412⟩,⟨Z334,(R u121 Z1265 121),(R u63 Z2399 63),Z3656⟩,⟨Z546,(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z894,(R u101 Z1932 101),(R u121 Z3028 121),Z3983⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4134,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),Z2222,Z3488⟩,⟨(R Z404 u80 80),(R (R Z1339 u94 94) u122 122),(R (R Z2461 u44 44) u64 64),Z3722⟩,⟨Z570,(R u106 Z1756 106),Z2771,(R Z3897 u15 15)⟩,⟨Z926,(R u37 Z1974 37),(R u57 Z3112 57),Z4005⟩⟩,⟨⟨⟨Z155,Z4158,Z155,Z155⟩,(R u21 Z1142 21),Z2299,Z3522⟩,⟨(R (R Z481 u14 14) u42 42),Z1393,(R (R Z2567 u52 52) u58 58),Z3769⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1813 u100 100),(R u63 Z2826 63),Z3920⟩,⟨Z962,(R u36 Z2022 36),(R (R Z3206 u94 94) u122 122),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1013 u28 28) u52 52),(R u121 Z2106 121),Z3325⟩,⟨Z259,(R u96 Z1216 96),(R u78 Z2370 78),Z3608⟩,⟨Z520,(R u96 Z1584 96),Z2643,Z3828⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1896 101),(R u121 Z2935 121),(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4097 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R (R Z2191 u44 44) u59 59),Z3433⟩,⟨Z346,(R u121 Z1277 121),Z2415,Z3663⟩,⟨Z551,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨Z899,(R u101 Z1936 101),(R u121 Z3041 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4139,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2255,Z3501⟩,⟨(R u1 Z417 1),Z1358,(R Z2484 u80 80),Z3745⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1770 36),Z2798,Z3901⟩,⟨Z930,(R u101 Z1987 101),(R u121 Z3138 121),(R Z4011 u60 60)⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1158 85),(R u101 Z2317 101),Z3545⟩,⟨(R u78 Z491 78),(R u21 Z1461 21),Z2586,Z3776⟩,⟨Z656,(R u36 Z1831 36),(R u56 Z2863 56),Z3924⟩,⟨Z972,(R u36 Z2029 36),(R u63 Z3231 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4063,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,(R u106 Z2154 106),Z3333⟩,⟨Z289,(R u96 Z1225 96),(R u78 Z2375 78),Z3620⟩,⟨Z532,Z1596,Z2675,Z3833⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u121 Z2939 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1069 85),(R Z2196 u59 59),Z3439⟩,⟨Z359,Z1305,(R Z2429 u127 127),Z3670⟩,⟨Z557,(R u101 (R u65 Z1703 65) 101),Z2753,Z3880⟩,⟨Z903,(R u101 Z1940 101),(R Z3099 u122 122),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4145 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u106 Z2262 106),Z3509⟩,⟨(R u65 Z440 65),(R (R Z1366 u28 28) u59 59),Z2488,Z3758⟩,⟨(R Z613 u80 80),(R u36 Z1775 36),Z2806,Z3909⟩,⟨Z941,(R u101 Z1997 101),Z3178,Z4017⟩⟩,⟨⟨Z173,(R u85 Z1168 85),Z2343,Z3566⟩,⟨(R u78 Z497 78),(R u85 Z1493 85),(R Z2592 u122 122),Z3783⟩,⟨(R (R u78 Z719 78) u80 80),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3931⟩,⟨Z982,Z2052,(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4086,Z35,Z35⟩,(R Z1040 u92 92),(R (R u106 Z2166 106) u122 122),Z3341⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2387,Z3645⟩,⟨Z542,(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z2696 u100 100) u120 120),Z3841⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R u121 Z2943 121),(R (R Z3978 u15 15) u60 60)⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u21 Z1077 21),Z2218,Z3470⟩,⟨(R Z400 u80 80),(R (R Z1314 u28 28) u58 58),Z2439,Z3716⟩,⟨Z562,(R u36 Z1725 36),(R u56 Z2767 56),Z3884⟩,⟨Z922,(R u37 Z1960 37),(R (R Z3104 u92 92) u122 122),Z4001⟩⟩,⟨⟨⟨Z141,(R Z4151 u60 60),Z141,Z141⟩,(R u21 Z1130 21),Z2276,Z3515⟩,⟨Z455,(R Z1389 u92 92),Z2541,Z3762⟩,⟨(R (R Z617 u80 80) u92 92),Z1808,(R u63 (R u56 Z2814 56) 63),Z3913⟩,⟨Z946,Z2011,(R Z3182 u64 64),Z4024⟩⟩,⟨⟨Z181,Z1182,Z2358,Z3572⟩,⟨(R u106 Z501 106),(R (R Z1521 u14 14) u32 32),(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨Z762,(R u37 Z1885 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3935⟩,⟨Z988,(R (R Z2063 u100 100) u120 120),(R u96 Z3309 96),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),(R u121 (R u106 Z2096 106) 121),Z3321⟩,⟨(R Z192 u100 100),(R u56 Z1201 56),(R u106 Z2366 106),Z3579⟩,⟨Z512,(R (R Z1574 u15 15) u32 32),Z2636,Z3823⟩,⟨(R Z774 u80 80),(R u101 Z1892 101),(R u57 Z2927 57),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z2181,Z3417⟩,⟨Z335,(R u121 Z1268 121),Z2409,Z3658⟩,⟨Z547,Z1659,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨Z896,(R u101 Z1933 101),(R u121 Z3029 121),Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4135,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u106 Z2250 106),Z3491⟩,⟨(R Z405 u80 80),(R (R (R Z1340 u92 92) u94 94) u122 122),Z2467,Z3724⟩,⟨Z576,(R u106 Z1758 106),Z2778,Z3898⟩,⟨Z927,Z1983,(R u63 (R u57 Z3117 57) 63),Z4006⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4159,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1144 21),(R u101 Z2304 101),Z3524⟩,⟨(R (R Z484 u14 14) u42 42),Z1447,Z2579,Z3773⟩,⟨(R u78 Z645 78),(R Z1814 u100 100),Z2851,Z3921⟩,⟨Z969,(R u56 (R u36 Z2023 36) 56),(R (R Z3207 u94 94) u122 122),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u52 52),(R u106 Z2145 106),Z3327⟩,⟨(R u78 Z284 78),(R u96 Z1219 96),(R u106 Z2372 106),Z3610⟩,⟨Z521,(R u96 Z1585 96),Z2644,Z3829⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1898 101),(R u121 Z2936 121),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4098 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R (R Z2193 u44 44) u59 59),Z3434⟩,⟨(R Z349 u69 69),(R u121 Z1280 121),Z2417,Z3665⟩,⟨Z554,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3877⟩,⟨Z900,(R u101 Z1937 101),Z3083,Z3990⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4141,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),Z2256,Z3505⟩,⟨Z429,(R (R Z1363 u28 28) u59 59),(R Z2485 u80 80),Z3746⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1771 36),Z2799,Z3902⟩,⟨Z932,(R u101 Z1988 101),(R u121 Z3150 121),(R Z4012 u60 60)⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1159 85),Z2325,Z3546⟩,⟨(R u106 (R u78 Z492 78) 106),Z1470,(R Z2588 u122 122),Z3778⟩,⟨(R u78 Z702 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2869 56),Z3926⟩,⟨Z979,(R u56 (R u36 Z2030 36) 56),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4083,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1036 u92 92),(R u106 Z2156 106),Z3335⟩,⟨(R u78 Z290 78),(R Z1231 u120 120),Z2382,Z3632⟩,⟨(R Z538 u15 15),(R Z1605 u127 127),Z2677,Z3835⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u121 Z2940 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1073 85),Z2205,Z3443⟩,⟨Z370,(R (R Z1310 u28 28) u58 58),(R Z2432 u127 127),Z3677⟩,⟨Z558,(R u101 (R u65 Z1704 65) 101),(R u56 Z2764 56),Z3881⟩,⟨Z906,(R u101 Z1941 101),(R (R Z3100 u92 92) u122 122),Z3998⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u106 Z2265 106),Z3510⟩,⟨(R u65 Z443 65),Z1378,(R u57 Z2490 57),Z3759⟩,⟨(R (R Z614 u80 80) u92 92),Z1782,(R u63 (R u56 Z2811 56) 63),Z3910⟩,⟨Z943,(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64),Z4018⟩⟩,⟨⟨Z175,(R u85 Z1170 85),(R (R Z2351 u14 14) u42 42),Z3568⟩,⟨(R u106 (R u78 Z498 78) 106),(R Z1496 u94 94),(R Z2593 u122 122),Z3784⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 (R Z2882 u52 52) 56),Z3932⟩,⟨Z983,(R (R Z2058 u100 100) u120 120),Z3302,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4087,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1041 u92 92),(R (R u106 Z2167 106) u122 122),Z3384⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1245 57),(R u63 Z2388 63),Z3652⟩,⟨Z543,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z2698 u100 100) u120 120),Z3854⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u121 Z2944 121),(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z88,(R Z4130 u60 60),Z88,Z88⟩,(R u21 Z1078 21),Z2219,Z3472⟩,⟨(R Z401 u80 80),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2456 u44 44) u64 64),Z3718⟩,⟨Z565,(R u36 Z1728 36),(R u56 Z2768 56),Z3885⟩,⟨Z923,(R u37 Z1969 37),Z3105,Z4002⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4152,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1131 21),(R u37 Z2278 37),Z3517⟩,⟨Z459,(R Z1390 u92 92),(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z618,Z1809,(R u63 (R u56 Z2815 56) 63),(R Z3915 u60 60)⟩,⟨Z954,(R u36 Z2016 36),(R Z3183 u58 58),Z4025⟩⟩,⟨⟨Z184,(R u56 Z1189 56),(R u78 Z2359 78),Z3574⟩,⟨(R u78 Z502 78),(R (R Z1524 u14 14) u32 32),(R Z2617 u52 52),Z3791⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),(R Z3937 u60 60)⟩,⟨Z989,Z2064,(R (R Z3311 u120 120) u127 127),(R Z4047 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
