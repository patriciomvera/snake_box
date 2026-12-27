import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2696131 : Store4 := (node (node (node (node (node (lf 57349) (lf 88859811084653856798556166) (lf 7449731143) (lf 884828)) (node (lf 84122371432583) (lf 1062946280693858444) (lf 9076798002144061571222) (lf 3326269)) (node (lf 12147925139) (lf 34638307680295) (lf 1153045214564909264) (lf 15033679968)) (node (lf 120956615032972) (lf 125907840311429) (lf 130307833233612) (lf 1925187))) (node (node (lf 1409359877) (lf 26940786647049) (lf 6510223439) (lf 3293443)) (node (lf 918828891648401540) (lf 11745419407) (lf 6376087579) (lf 3293535)) (node (lf 10256777044238822162438) (lf 1107989974220062870) (lf 8707908163813707907236) (lf 14362632278)) (node (lf 158331889188880) (lf 127008023044231) (lf 7315529777) (lf 126459138850916))) (node (node (lf 7231862348606289805445) (lf 1044931881915957384) (lf 1728595) (lf 3293467)) (node (lf 792713258540826760) (lf 797232803100295312) (lf 15101305051) (lf 98965710602256)) (node (lf 118209782145159) (lf 4228341815) (lf 127008828350631) (lf 123156577386536)) (node (lf 55528894308389) (lf 1695949) (lf 2023635) (lf 55528894308389))) (node (node (lf 13355901063) (lf 1532067) (lf 1761367) (lf 3227943)) (node (lf 10403111059) (lf 33538661834789) (lf 122609976598687) (lf 10201096216)) (node (lf 972861642219094152) (lf 2097328) (lf 893035) (lf 13087719478)) (node (lf 125906229436549) (lf 7315628109) (lf 16577781943) (lf 125906229436549)))) (node (node (node (lf 9518817198302440767492) (lf 100616656707719) (lf 14027448519) (lf 7449862207)) (node (lf 92918464454789) (lf 7449485359) (lf 136904298930391) (lf 3309887)) (node (lf 12147925125) (lf 34088551858214) (lf 106993846205060452603936802) (lf 1925278)) (node (lf 14765162636) (lf 5839118407) (lf 909415) (lf 16644595832))) (node (node (lf 4630683653) (lf 26391030824968) (lf 663629) (lf 3178773)) (node (lf 96217938911367) (lf 16040452239) (lf 14967070875) (lf 3195235)) (node (lf 87421443301511) (lf 4228341811) (lf 1892455) (lf 15302156388)) (node (lf 319523) (lf 5436399685) (lf 7248412720) (lf 15435915366))) (node (node (lf 4764803079) (lf 876589) (lf 6107619411) (lf 3244321)) (node (lf 936845489248256136) (lf 3557187603) (lf 6510338139) (lf 123154966773776)) (node (lf 18143619768341) (lf 12819325087) (lf 8781695141208057757862) (lf 15771959336)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 2056371) (lf 88253503491431971867082756))) (node (node (lf 13745036271623) (lf 3288703013) (lf 51682885648406) (lf 3195179)) (node (lf 7748434236364146507923) (lf 32988906012708) (lf 53332689952801) (lf 125354526933016)) (node (lf 1269787) (lf 680003) (lf 1958123) (lf 126456051843126)) (node (lf 1368103) (lf 14832738501) (lf 141303956299993) (lf 1368103)))) (node (node (node (lf 1597573) (lf 127005338427527) (lf 14966972615) (lf 17249018081)) (node (lf 756683911430455428) (lf 4228243471) (lf 136354476007638) (lf 3342663)) (node (lf 47830433718291) (lf 105015642841255) (lf 55531981545509) (lf 12080021539)) (node (lf 122606218076303) (lf 5839052807) (lf 909359) (lf 14362173526))) (node (node (lf 11074084997) (lf 128104447402121) (lf 663569) (lf 3162391)) (node (lf 927837190414786694) (lf 3288703017) (lf 1810525) (lf 3285391)) (node (lf 118207768879239) (lf 16845889723) (lf 60480052543558) (lf 1335403)) (node (lf 1368227) (lf 5369282628) (lf 6577340466) (lf 16644923512))) (node (node (lf 9597689991) (lf 10994736881380318609442) (lf 981902380672499858) (lf 3178789)) (node (lf 1812111379) (lf 12282405043) (lf 6376054863) (lf 15771762704)) (node (lf 17593863946260) (lf 105015911309471) (lf 136904835916005) (lf 13087703092)) (node (lf 95119098552453) (lf 1925339) (lf 9224480056518695862450) (lf 95119098552453))) (node (node (lf 2751537159) (lf 7315234853) (lf 119311441748119) (lf 3326251)) (node (lf 3556941843) (lf 32988905898004) (lf 53332622835744) (lf 136349643374616)) (node (lf 12550660251) (lf 1728707) (lf 893029) (lf 14362001475)) (node (lf 30239321546759) (lf 14832738445) (lf 1153058410315284712) (lf 30239321546759)))) (node (node (node (lf 1335443) (lf 8486322024707295297670) (lf 14966972559) (lf 3195139)) (node (lf 112711552868493) (lf 12819243183) (lf 1794139) (lf 3260747)) (node (lf 47832446984211) (lf 855784546461073558) (lf 55531914428452) (lf 1597475)) (node (lf 999903581552459926) (lf 98531217821735768159698950) (lf 131407344681134) (lf 126458870415456))) (node (node (lf 13221601413) (lf 128104984289417) (lf 123159329751244) (lf 3293463)) (node (lf 44532435656713) (lf 11879702673) (lf 6510321741) (lf 83572547584016)) (node (lf 118209782145171) (lf 4094124085) (lf 135805324288167) (lf 100066832859176)) (node (lf 29140078370853) (lf 745551) (lf 2007251) (lf 29140078370853))) (node (node (lf 10134610055) (lf 1925293) (lf 6174687300) (lf 3309861)) (node (lf 3025491222364862709779) (lf 12282388627) (lf 123710025162959) (lf 10939990040)) (node (lf 119307280507029) (lf 1556656) (lf 128108541542568) (lf 126455917625396)) (node (lf 125905424130181) (lf 6241787981) (lf 16712130791) (lf 125905424130181))) (node (node (lf 22541666230281) (lf 15906250925) (lf 118211661586583) (lf 3309875)) (node (lf 3556941829) (lf 1098977826827436180) (lf 141302345441489) (lf 12080889908)) (node (lf 981886983952621714) (lf 827461) (lf 892973) (lf 15301640259)) (node (lf 56628540203047) (lf 5436465223) (lf 1153058410180968664) (lf 56628540203047))))) (node (node (node (node (lf 155653) (lf 88859811120685952352403462) (lf 7449862223) (lf 884796)) (node (lf 92918464454791) (lf 1433647) (lf 9076770979996205891734) (lf 3211583)) (node (lf 10268876933) (lf 34638307680279) (lf 1153045214430691536) (lf 15302115428)) (node (lf 14765211796) (lf 112163408068740) (lf 130307833233580) (lf 1597547))) (node (node (lf 2483101701) (lf 26391030841380) (lf 663631) (lf 3318163)) (node (lf 87420906365063) (lf 16040452263) (lf 423388948615282714) (lf 3318163)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 9003056068993060733092) (lf 15033172003)) (node (lf 158336117121040) (lf 963883583311200390) (lf 7382859856) (lf 15301697636))) (node (node (lf 1105927) (lf 1044931881915941000) (lf 712787) (lf 3326235)) (node (lf 936828446616682632) (lf 1466419) (lf 15101305037) (lf 100065222246416)) (node (lf 7895918115861830975622) (lf 4228309039) (lf 131407143297191) (lf 125355600674856)) (node (lf 55528088969221) (lf 1679555) (lf 2023603) (lf 55528088969221))) (node (node (lf 13356032135) (lf 1925307) (lf 52232641470487) (lf 3309863)) (node (lf 14161207443) (lf 33538661834773) (lf 1008928926708973774) (lf 13087473688)) (node (lf 118757524684948) (lf 1597507) (lf 909419) (lf 117659958689846)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 16577650871) (lf 6641602578041397330052)))) (node (node (node (lf 1106053) (lf 127005875314855) (lf 14966989007) (lf 901214)) (node (lf 92919001325701) (lf 4228243495) (lf 123709622509721) (lf 3326271)) (node (lf 810731505810817156) (lf 34088551858198) (lf 15504023779) (lf 16644292728)) (node (lf 87421577519247) (lf 6912860231) (lf 7449927759) (lf 123159664394326))) (node (node (lf 4630814725) (lf 97318121824421) (lf 6510223437) (lf 3227925)) (node (lf 113810124955783) (lf 8781505959783715618958) (lf 14698569883) (lf 3228003)) (node (lf 100615985504407) (lf 4228341787) (lf 61029808365639) (lf 15435874339)) (node (lf 417827) (lf 4765294601) (lf 811091) (lf 15772467302))) (node (node (lf 2617434119) (lf 483375) (lf 5839151123) (lf 3277089)) (node (lf 936845489248239752) (lf 3959873587) (lf 6510338135) (lf 125353990062096)) (node (lf 13745439023113) (lf 12819292335) (lf 9076843046387410583718) (lf 136350717116456)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 1859795) (lf 88255274378863047984037892))) (node (node (lf 1140924423) (lf 4094042157) (lf 47834259308566) (lf 3244331)) (node (lf 1220629) (lf 32988906012692) (lf 53332555735073) (lf 126454038577176)) (node (lf 155035032051730) (lf 811075) (lf 1925347) (lf 12214689846)) (node (lf 30239724216359) (lf 15906480325) (lf 141303956283609) (lf 30239724216359)))) (node (node (node (lf 1204359) (lf 127005875298439) (lf 16040714439) (lf 17249009888)) (node (lf 9731940485) (lf 7449600047) (lf 123159866687640) (lf 3162443)) (node (lf 30238247673863) (lf 100617327796375) (lf 59930162274341) (lf 12080930868)) (node (lf 122608365592731) (lf 6912794631) (lf 7449927759) (lf 15772336214))) (node (node (lf 13221568645) (lf 97318121808009) (lf 6510223377) (lf 3211543)) (node (lf 927837191354310790) (lf 3288670225) (lf 6510321755) (lf 3252619)) (node (lf 118209782161559) (lf 12550824091) (lf 60480052543526) (lf 1925283)) (node (lf 1466531) (lf 4698177544) (lf 2023669) (lf 1466531))) (node (node (lf 10134560903) (lf 1433773) (lf 6241804309) (lf 3195173)) (node (lf 3422724115) (lf 12550840499) (lf 12913153249393756520526) (lf 136349106503696)) (node (lf 13745371906056) (lf 105015642808479) (lf 128108608659625) (lf 117659824472116)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 16712114405) (lf 125905692598437))) (node (node (lf 22541666164741) (lf 7315365933) (lf 122610110881991) (lf 3178801)) (node (lf 29138736029701) (lf 99517749035156) (lf 53332488618016) (lf 1294371)) (node (lf 14698143899) (lf 1859779) (lf 7315693645) (lf 14362894422)) (node (lf 56628540153895) (lf 15906480269) (lf 1153058410315284696) (lf 56628540153895)))) (node (node (node (lf 1597587) (lf 1384489) (lf 16040714383) (lf 3227907)) (node (lf 11610988677) (lf 11879702671) (lf 6376104027) (lf 3293515)) (node (lf 47832446984199) (lf 1107989974220161190) (lf 59380406452260) (lf 1335363)) (node (lf 999903581552459918) (lf 127008023109831) (lf 7449976913) (lf 15033262176))) (node (node (lf 11074183301) (lf 792726454291169416) (lf 114912791199888) (lf 3326231)) (node (lf 97316511015053) (lf 11879686313) (lf 794717) (lf 10604380176)) (node (lf 100615985488007) (lf 4094074925) (lf 128108608413863) (lf 11274838056)) (node (lf 24741763391493) (lf 876623) (lf 2007219) (lf 24741763391493))) (node (node (lf 11208351879) (lf 1433763) (lf 6174687252) (lf 3326245)) (node (lf 10134659219) (lf 12550824083) (lf 123710025162911) (lf 92369177608216)) (node (lf 119307280507017) (lf 2097342) (lf 136355080093864) (lf 12080472116)) (node (lf 99517413499013) (lf 7315529805) (lf 16712130775) (lf 99517413499013))) (node (node (lf 1677860873) (lf 11611185293) (lf 122609976533143) (lf 3178813)) (node (lf 10182836929063844724740) (lf 1098977826827436180) (lf 1013431976714764496) (lf 12215107638)) (node (lf 10403094669) (lf 565253) (lf 7315693645) (lf 15302418532)) (node (lf 56628003266567) (lf 6376005711) (lf 16846119099) (lf 56628003266567))))) (node (node (node (node (lf 548869) (lf 100617059377319) (lf 7449731087) (lf 753724)) (node (lf 92919001325703) (lf 3288719399) (lf 9076798002144061472918) (lf 3244351)) (node (lf 12147957909) (lf 30239992635415) (lf 1859683) (lf 15436333158)) (node (lf 14765211788) (lf 125357547602052) (lf 130307833036972) (lf 1925315))) (node (node (lf 4630585349) (lf 22542538801160) (lf 6510223439) (lf 3326211)) (node (lf 96217938927759) (lf 12819226767) (lf 14832853147) (lf 3342687)) (node (lf 100615582834835) (lf 4228358203) (lf 9003074083391570215076) (lf 15033720928)) (node (lf 1335331) (lf 1035941177349128326) (lf 7382859824) (lf 15772450916))) (node (node (lf 1543577607) (lf 385069) (lf 745555) (lf 3178785)) (node (lf 7674638247921714299016) (lf 3691421747) (lf 123160135155916) (lf 13087408144)) (node (lf 7896026202252887867526) (lf 1432179320012849198) (lf 9076870068535266394310) (lf 126455112319016)) (node (lf 55528894341157) (lf 1794253) (lf 2056419) (lf 55528894341157))) (node (node (lf 7305658333200028598407) (lf 1053944579064430754) (lf 52232641372183) (lf 3326247)) (node (lf 12013756563) (lf 29140480991253) (lf 1843297) (lf 117657945423896)) (node (lf 118757524684936) (lf 565315) (lf 876643) (lf 123157516910646)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 2039929) (lf 8412490009117514285188)))) (node (node (node (lf 1204357) (lf 127004935774343) (lf 16040730831) (lf 901182)) (node (lf 92919001391241) (lf 3154436111) (lf 136903762043033) (lf 3350935)) (node (lf 1237015) (lf 30239925518358) (lf 1876069) (lf 11274616867)) (node (lf 105014032031895) (lf 5302181895) (lf 7449927727) (lf 125358687682646))) (node (node (lf 9463472261) (lf 97318121824393) (lf 794705) (lf 3277077)) (node (lf 113811198828687) (lf 1450033) (lf 16846119067) (lf 3309923)) (node (lf 118208171548823) (lf 12819325107) (lf 56631493189671) (lf 15436374118)) (node (lf 811043) (lf 5436399625) (lf 811059) (lf 136354877866086))) (node (node (lf 4764917767) (lf 876591) (lf 14698602707) (lf 3293473)) (node (lf 1204243) (lf 3691405331) (lf 6510338127) (lf 126453501706256)) (node (lf 18143619768329) (lf 12819292319) (lf 9076870068535266164902) (lf 100067638165556)) (node (lf 88255274414894044026257412) (lf 1925327) (lf 1859763) (lf 88255274414894044026257412))) (node (node (lf 22541666164743) (lf 7315267629) (lf 51682885550102) (lf 3260715)) (node (lf 29138736029715) (lf 29140413874196) (lf 53332622934096) (lf 10201423896)) (node (lf 155037179789339) (lf 1614019) (lf 2056427) (lf 15772074038)) (node (lf 25841275035655) (lf 13758931085) (lf 141303956185305) (lf 25841275035655)))) (node (node (node (lf 1335431) (lf 6715398561535624495238) (lf 13893165199) (lf 3162371)) (node (lf 11611021453) (lf 4058562945784431820814) (lf 136354006220952) (lf 3195211)) (node (lf 47830433718279) (lf 105015642742935) (lf 59380406698052) (lf 12214255651)) (node (lf 855771350710796430) (lf 56630687948871) (lf 7449927727) (lf 136353804124246))) (node (node (lf 10000375941) (lf 128104984289445) (lf 123709085573265) (lf 3227927)) (node (lf 1187857) (lf 11215841098488869093392) (lf 6510321755) (lf 3187075)) (node (lf 100615985488019) (lf 16845856923) (lf 56631426072614) (lf 16644333688)) (node (lf 1859747) (lf 5369282568) (lf 2056437) (lf 1859747))) (node (node (lf 11208302727) (lf 1417379) (lf 5570600981) (lf 3227941)) (node (lf 3422740499) (lf 12148170899) (lf 123710025195735) (lf 10604445720)) (node (lf 17593863946248) (lf 860289795624386718) (lf 136904835915945) (lf 123157382692916)) (node (lf 99517145063557) (lf 1679437) (lf 16712114357) (lf 99517145063557))) (node (node (lf 1677795333) (lf 11879686309) (lf 119311441649815) (lf 3211569)) (node (lf 1677893637) (lf 134152566751396) (lf 141302345490649) (lf 1335454)) (node (lf 12550627475) (lf 1613893) (lf 7315693613) (lf 15033172035)) (node (lf 56627600613383) (lf 8707854109071898083468) (lf 1121531563521933528) (lf 56627600613383)))) (node (node (node (lf 873787397950718084) (lf 26940786663461) (lf 8781650092566125265038) (lf 3252619)) (node (lf 13758472325) (lf 16040468655) (lf 6241869907) (lf 3342667)) (node (lf 10256632912558071889926) (lf 1107989974220161174) (lf 9003074085041039229124) (lf 1597603)) (node (lf 999903581552427150) (lf 118211393151111) (lf 7449976881) (lf 15772418144))) (node (node (lf 13221666949) (lf 1044931881915957412) (lf 123159329751184) (lf 3195163)) (node (lf 97316511015049) (lf 11879686289) (lf 6510321741) (lf 10939924496)) (node (lf 118208171532423) (lf 1423171021246464044) (lf 131407143526599) (lf 13087604776)) (node (lf 55528357437477) (lf 876635) (lf 2056439) (lf 55528357437477))) (node (node (lf 13355835527) (lf 1532079) (lf 5503483924) (lf 3162407)) (node (lf 10403094675) (lf 6863008549520194945170) (lf 123710025097375) (lf 98966247473176)) (node (lf 119307280490633) (lf 17181425840) (lf 136355080077480) (lf 15772057652)) (node (lf 125906229502117) (lf 6241755205) (lf 16712130743) (lf 125906229502117))) (node (node (lf 2751602697) (lf 15906218149) (lf 9076798002144061571270) (lf 3244349)) (node (lf 10268876947) (lf 134152566636692) (lf 1153045214564942040) (lf 1597598)) (node (lf 14832328853) (lf 6778626117) (lf 7315693613) (lf 15435874371)) (node (lf 56628540137479) (lf 7449747535) (lf 138004414546106) (lf 56628540137479))))) (node (node (node (node (lf 155655) (lf 127005338443943) (lf 4058707078566841466894) (lf 7248511036)) (node (lf 84122371432581) (lf 4228259887) (lf 9076798001593970114710) (lf 3277119)) (node (lf 99516071190661) (lf 34638307581975) (lf 6913040483) (lf 1294443)) (node (lf 120956615032972) (lf 1630279) (lf 1957999) (lf 16643981379))) (node (node (lf 2483200005) (lf 26391030841352) (lf 6510223437) (lf 3350935)) (node (lf 113810124972175) (lf 16040583343) (lf 14967070931) (lf 3162467)) (node (lf 118207768879251) (lf 4094124083) (lf 9003074085041038983332) (lf 15301640227)) (node (lf 303139) (lf 1035945575395639430) (lf 7382630448) (lf 136354743648356))) (node (node (lf 2617319431) (lf 483373) (lf 679955) (lf 3211553)) (node (lf 936845489248256140) (lf 3959857203) (lf 1826911) (lf 117657408552976)) (node (lf 1253401) (lf 12819325111) (lf 9076870068535266394278) (lf 11275165736)) (node (lf 55528894275589) (lf 1925325) (lf 2056403) (lf 55528894275589))) (node (node (lf 1122313) (lf 1417261) (lf 51682885648454) (lf 3162411)) (node (lf 14161240211) (lf 33538661720085) (lf 53332690051105) (lf 123155503644696)) (node (lf 118757524668552) (lf 581699) (lf 1941739) (lf 125356540198966)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 141303956300009) (lf 8412526040113556504708)))) (node (node (node (lf 1335429) (lf 127005875364007) (lf 14027448463) (lf 770110)) (node (lf 684626317392527492) (lf 7449468967) (lf 136904298930329) (lf 3227975)) (node (lf 30238247673875) (lf 34088551759894) (lf 59930162520133) (lf 11275624488)) (node (lf 105014032031887) (lf 6912925767) (lf 909391) (lf 126458199326806))) (node (node (lf 10000343173) (lf 128104984289447) (lf 6510223377) (lf 3326229)) (node (lf 927828394321764486) (lf 3288719401) (lf 9224371956933029675162) (lf 3342691)) (node (lf 100615582834823) (lf 12819325083) (lf 61029808136231) (lf 1925155)) (node (lf 1351843) (lf 5436383241) (lf 679987) (lf 16643981419))) (node (node (lf 4765048839) (lf 876603) (lf 14430134419) (lf 3326241)) (node (lf 1543675923) (lf 92484965266054652776169490) (lf 6376087639) (lf 9664552976)) (node (lf 18143619751945) (lf 12819226783) (lf 9076870067985174806694) (lf 12080144436)) (node (lf 99517413531813) (lf 1794243) (lf 1728691) (lf 99517413531813))) (node (node (lf 1677795335) (lf 4094009381) (lf 119311441748167) (lf 3309867)) (node (lf 1677893651) (lf 270245118056103956) (lf 53332622934048) (lf 15771828248)) (node (lf 10671579283) (lf 1630403) (lf 1941613) (lf 136351656640566)) (node (lf 56628003282983) (lf 15906611405) (lf 9445854497302812360920) (lf 56628003282983)))) (node (node (node (lf 1597575) (lf 8486285992611741450374) (lf 16040845519) (lf 3187075)) (node (lf 13758505101) (lf 11879702695) (lf 136354476007576) (lf 3244363)) (node (lf 47832447000599) (lf 135801968320663) (lf 59380406698020) (lf 12215148598)) (node (lf 999886538786652302) (lf 56630687883271) (lf 131407143362735) (lf 125359358771296))) (node (node (lf 11074117765) (lf 128104447385737) (lf 123709085556881) (lf 3277079)) (node (lf 26940249612297) (lf 11879702697) (lf 761947) (lf 3219847)) (node (lf 118208171532435) (lf 1126004372998078618) (lf 60480052314150) (lf 98967321215016)) (node (lf 1351717) (lf 5369266184) (lf 2007267) (lf 1351717))) (node (node (lf 13355786375) (lf 1532077) (lf 6241689621) (lf 3260709)) (node (lf 5570224147) (lf 12550856883) (lf 123710025195679) (lf 10200834072)) (node (lf 17593863929864) (lf 17248542897) (lf 136904835899561) (lf 125356405981236)) (node (lf 125906229469349) (lf 5436448837) (lf 16443547829) (lf 125906229469349))) (node (node (lf 2751537157) (lf 11879686285) (lf 135804250415255) (lf 3277107)) (node (lf 3556974613) (lf 134152566751380) (lf 141302345474265) (lf 11275583528)) (node (lf 102815008776339) (lf 630853) (lf 893005) (lf 15033983072)) (node (lf 30239724199943) (lf 1695823) (lf 1153058410315186392) (lf 30239724199943)))) (node (node (node (lf 1089541) (lf 22542605918217) (lf 1712209) (lf 3260675)) (node (lf 13758734477) (lf 12819226791) (lf 6376087635) (lf 3211615)) (node (lf 10256777027746147745798) (lf 1107986125593821334) (lf 9003074085041039229092) (lf 14362001443)) (node (lf 53328528744465) (lf 127007486173319) (lf 7449747505) (lf 136354475212896))) (node (node (lf 13221798021) (lf 1044928033423917192) (lf 123159329734800) (lf 3277083)) (node (lf 114910844559497) (lf 11879653521) (lf 761933) (lf 92368640737296)) (node (lf 118209782210711) (lf 1564735) (lf 131407143526567) (lf 117659019165736)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 2023651) (lf 29139809902597))) (node (node (lf 11208417415) (lf 1925295) (lf 6174572564) (lf 3211559)) (node (lf 14161191059) (lf 1482805) (lf 122610245099679) (lf 100065759117336)) (node (lf 84122707067016) (lf 17181425840) (lf 1925227) (lf 136351522422836)) (node (lf 125905692565637) (lf 7315497029) (lf 16577781975) (lf 125905692565637))) (node (node (lf 2751668233) (lf 15906218125) (lf 8191327264458147414166) (lf 3309885)) (node (lf 99516071190675) (lf 1499191) (lf 1153045214564942032) (lf 14362591318)) (node (lf 10335977612) (lf 6778560517) (lf 130307497500845) (lf 15436636262)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 7315628093) (lf 88858040197222780681601030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc823d9c38f08cd 0xbf218cc3190b86 0x76c179c2f30b76 0xb4418e43218212) (w 0x1ede0ea82f28f6b 0x110c23447b98212 0x15c41bc851a8f77 0x1efe07b82ea8f7b)) (q (w 0xe3c23647c1858a 0x14842db85268f87 0xd0c0f583088a43 0x194433581cb04a2) (w 0x185430d86170c3a 0x8b41ac45278012 0x1f1e15480b08f8b 0x1f262e185cd0a8d))) (q (q (w 0xf4a3e5c5890c19 0x11a23e6c4dd09ae 0xb1418547cf8b5e 0x1f4e221845a8fa3) (w 0x1f5607f81070039 0x1f5e09181290039 0x11fe23f85c10909 0x12161a4834f04c9)) (q (w 0x17e62fc85b30bed 0x14623ecc6b70d29 0x178c18e47db8b56 0x1f7e26d84808fbb) (w 0x9923f0c44308b9 0x6bc0e781d70f4a 0x18f635b863c8fc7 0xbda3f2c6330239)))) (q (q (q (w 0x18cc08f47e78b86 0x1fa6082815e8c67 0xbb23f5c2bb04c9 0xa3418447ed858a) (w 0x188c31c428d8522 0x188e2c485a68523 0xefc33786a30d35 0x176c2f9463984a2)) (q (w 0x1fc6104831e8fdf 0xbda3f9c5dd0be5 0x101430547f585aa 0x1fde0e782f2880b) (w 0x19c612886270ce1 0xc623fcc5b90905 0x57a3fdc34d0412 0xb6418e47fd81fa))) (q (q (w 0x18d635986348fff 0x99231dc6270c75 0x1e2400e480184ea 0x17842a647898e6a) (w 0x81418c48038416 0x201e2b886e8900b 0x15c4404c5890b45 0x6bc0d8823e9017)) (q (w 0x203e26d847e901b 0x20462e085cf063d 0x1172409c0fd0039 0x19bc12848158b5e) (w 0x205e08281668cdf 0x1bf637a86fd0039 0x20660968131024e 0x1c843b987d70dfd))))) (q (q (q (q (w 0x178c18f47d79032 0x6c40d987171037 0x204e0818812903b 0xd6240fc06702cd) (w 0x58a410c29f052e 0x147c37448239026 0x59a412c56f0ae2 0xfac2c248278206)) (q (w 0x12a625484e29053 0x20ae0ce81950822 0xbaa416c4cb08cd 0x1acc30d482f8b5e) (w 0x148c13e85849063 0x9f412148338a3a 0x174241ac58504f2 0x20c434b48378bfa))) (q (q (w 0x892418c3bf0012 0xcc42fe48398056 0x20ee16c85d1063a 0xbe241ec2c505d1) (w 0xde422c483f85a2 0x20b2421c4bb1083 0x21161c3882d8886 0xc22423c5ad0611)) (q (w 0x70428c4849858a 0x189631386249097 0x90c29182791051 0xd62313c1d70a3e) (w 0x11bc16d85d10662 0x7642fa8265003a 0x1ba4291822b03a6 0x6c41b7837506f2)))) (q (q (q (w 0xe1c1d886ef00c6 0x21362d585149053 0xde41d8484f88b2 0x20a42e986e910a3) (w 0x1764103842d070e 0x20a637285410a76 0x17d2429c2d105ed 0x1b5442ac19d08ea)) (q (w 0x14ec2ec82a1053e 0x1ba242bc8450dca 0x1804412857103be 0xb6416b801d04ca) (w 0x1b52412c6ef06de 0x209418e8859869a 0x85425d85f508ea 0x18c0d885d910ae))) (q (q (w 0x20a437285410a76 0x4fc36a4825908a 0x216e0e087bc90af 0x174c42ec6dd0dd2) (w 0x20a436d88250baa 0x4043fa4825908a 0x21163dc801d1053 0x99242fc1c10445)) (q (w 0x3440b5486185ae 0x216c36d40d188b6 0x219621684ec90c7 0x20964128867898e) (w 0x2092434c5ab08b9 0x17542f848258976 0x21b60e0851a90d7 0xd6a437c5d90be1)))))) (q (q (q (q (q (w 0x15c43004871868e 0x1ba443ac4bb10e7 0x21e62b8876690ef 0x13ca43dc44308cd) (w 0x45c236487d885a 0x1fc1da487f8996 0xaec242835a9103 0x221621685a89107)) (q (w 0x117a443c43309e1 0x15bc300488986f2 0x1d9a446c51f1117 0x3dc444488f9112) (w 0x186c00448918976 0x174c446461b8c3a 0x22362e9851c8c3b 0x6dc0e0861d0f19))) (q (q (w 0xbb42d7845a8c3b 0x22562e985f09127 0x17f244bc3790765 0x5c40cc489984ae) (w 0x1d5c03f88969137 0x227e2728492913b 0xeca450c4cb0dfd 0xde43ab48a380fe)) (q (w 0x229e1bc8766914b 0xc72454c3df0c01 0x22ae0d8820f10c2 0x82c456c3790e85) (w 0xf1c41d48af914e 0xfc00e8383078a 0x117a41dc88d0a3e 0xb4417a48b181d6)))) (q (q (q (w 0x22d619885d09167 0x6c413288ab05ae 0xb443ae48b7841e 0x1ee416a801c9173) (w 0x15c43ab48bb85ee 0x22fe07b845e917b 0x20ea460c601117a 0x11d4445883b8ba6)) (q (w 0x110446085d30bea 0x18c0d885d906de 0x20ea460c5410a76 0x174c2fa847508de) (w 0x230422c483b86de 0x230e19f860c9183 0x231e2ce88c586b2 0x10b41da48c9855a))) (q (q (w 0x22bc466c07f1197 0x11d423788b6915f 0x148c2fa856704fa 0xdd445785d3111a) (w 0x17641c382ff1182 0x22be25d85410a76 0x1fb2460c1710309 0x5c413248cf81ee)) (q (w 0x6c40ce81990542 0x2232468c1b1090a 0xe0a469c4bb1116 0x147c12183eb0112) (w 0x85436082bb03a6 0x23442798253033e 0x1be4216875d0362 0x174c25d806306de))))) (q (q (q (q (w 0xdd425d88bf11a6 0x17d4239847511a6 0xafc1ac40898ba6 0x2346266860e917f) (w 0x1a4c12883bf0686 0x72c44948d38cce 0x86c46986170ca2 0x1c9c3d18821042a)) (q (w 0x11141bd837906ee 0x6c422f845b06ca 0x181419c833b00c6 0x3dc44784bb01ee) (w 0x22f4300488f8976 0x22bc044888f117b 0x12ec2a0853b0bb2 0x223e25d88bc8113))) (q (q (w 0x22ca044c0891049 0x20ec10a48af83ba 0xf142e885fd04ba 0x741c1844f05aa) (w 0xdbc446851f007e 0x20ee2e980630362 0x20ea469c4bb1115 0xfc0eb8383078e)) (q (w 0x224469888d0a3e 0x150429d85d906de 0x19ac128483b8ba6 0x1a5e34b83be8cd7) (w 0x12ec22f88cd1159 0xdbc04485d5108a 0x209403181b1070e 0x1ef438148ad9076)))) (q (q (q (w 0xa8414f885511a7 0xbdc0db82d1042a 0x17d4239884505fa 0x175403181b106de) (w 0x20ec29d85d90112 0xbda044c8ad01d6 0x3dc17642fd8076 0x39607282dc9077)) (q (w 0x1afa422c0930311 0x116242ac07f00f6 0x185400448ad8972 0x1fc11246158c2e) (w 0x23561a683588c2f 0x55a46bc0eb05ed 0xab41ac48d980fe 0x176424985f491b7))) (q (q (w 0x11aa46ec53b09ca 0x3dc3e948df822e 0x223a471c4bb11c3 0x223e47185d50ba6) (w 0x223c472c8730f19 0x20ea447c5d30976 0x2372473c1a70356 0x2264128089111e)) (q (w 0x20960d888bb0429 0xd12447c11302a9 0x1a5435b88bb8d06 0x5cc1e948dd877e) (w 0x23ae1b783a291d3 0x1bda476c2c50619 0x16bc18648ef833a 0x16bc23548f188d6))))))) (q (q (q (q (q (q (w 0x23c608b88f091e7 0x232a47ac0f302ad 0x70411248f7870e 0x23ee19f835891f3) (w 0x62247ec095018d 0x132c23648ff8136 0x15b444c88b69203 0x39c22845c78b8e)) (q (w 0x22de22885d09133 0x17d2481c10d02bd 0x4341864905891a 0x6c40f48823120f) (w 0x17ac044806306de 0x4b44114909858a 0x24362f588229217 0x12ec2e988790c01))) (q (q (w 0xdbc48649099212 0x240437f490d8256 0x2434411810d0266 0xe1c0d885eb1212) (w 0x208e044806306de 0x20ac0b78311116d 0x10542e3836f032e 0x123437f83a30796)) (q (w 0x18c1b785d90bea 0x22427285410a76 0x22642e843119046 0x65c19780e50bfa) (w 0xf2c20a836f1056 0x6c424687930746 0xb7c272806306de 0x10441d140e58bea)))) (q (q (q (w 0x241437f80e50b8f 0xe8a072c06306de 0xc442fa8411091a 0xe1c2ec882d01ca) (w 0x150429d806306de 0x20da072c8230112 0x12c430042dd85ba 0xcd419985d08623)) (q (w 0x66c19688b48667 0x48c22882dd0666 0x105441686ff0256 0x17d424683a30796) (w 0xdbc1c385d90362 0x2242a0853b00c6 0xb76072882305be 0x18c1b7847b0b8d))) (q (q (w 0x1c2409683a2865b 0x39419682dd079a 0x396044806306de 0xb762bc833b0c05) (w 0x434196c06702bd 0xefc3ec869e866b 0x171e15080b088f7 0x1be23ecc5d50be9)) (q (w 0x18c1b781b11216 0x14ec2ec848d0fb2 0x1d4a411c0e50112 0x208c0728387105a) (w 0x1f54410882481cb 0x17541b780630362 0x17540d887d510a6 0x18c1b7808901ca))))) (q (q (q (q (w 0x1f563de878c81cb 0xd6c197888306a9 0x1314409818306c2 0xe8c1e683c10796) (w 0x6c410a85f7091a 0x14ec031836f0bb2 0xe8e072808909ca 0x1d4c3ea861d0e7d)) (q (w 0x12ec2468387105a 0x17dc30ec5d30baa 0x14ec2ec820b0be2 0x17de07280890a82) (w 0x17e42ec861d0be1 0x3942fb83a3040e 0x22629d85410112 0x6740cc841511d1))) (q (q (w 0x147a072c36f0f9a 0x150629183a387d6 0x147a2fbc40909f5 0x4ac18e461d8ade) (w 0x1f562d685168f9b 0xa84059481385da 0x208e03f82268167 0x50a412c39b0925)) (q (w 0x14c2416c019002a 0x1fba41bc46b0b56 0x10c41da47ef8912 0x22662c4860a9107) (w 0x17642a8850b0a95 0x1fbe30887ee916b 0x136423e48b78baa 0xb4417e88b291d3)))) (q (q (q (w 0x113426a847c85fb 0x4e422784829203 0x1f6c22e49058bc6 0xdd4292490986f2) (w 0x62426081789217 0x24361b0827702fe 0xe3c487c5890a6d 0x244e28385329223)) (q (w 0x95c16981e505e9 0x184031831e922b 0x24660db82f2922f 0x18e248dc4130b31) (w 0x14d248ec5930b2a 0x142c2a3491f8b56 0x248e14f82169243 0x24962e78811063a))) (q (q (w 0x1624493c1f30a6d 0xc7448b89229253 0x248e0998483063e 0x14c2495c5890a65) (w 0x16242d2492d8b12 0x24c626d8500925f 0x248c499c1331039 0x135426084fc9247)) (q (w 0xa5c0978216926b 0x24de18d831d0362 0x153a49cc5710c05 0x24f62c3893b870e) (w 0x146a49fc33f0c1d 0x14ec18f49418ae2 0x58a4a1c1330906 0x17d24a2c165005e)))))) (q (q (q (q (q (w 0x17642a889478ba6 0x252e08282f29293 0x1f44a6c431076d 0xd8415e8484929f) (w 0x83c18d495186b6 0x255648f846a92a7 0xcda4abc34704c9 0xc4179495982e2)) (q (w 0x3ac48c495b805e 0x257e063809092bb 0xa7c18a805f0429 0x258e1c7846a92c3) (w 0x20024b2c0eb05e5 0x15c2a548018532 0x25a6054819c92cf 0x146a4b5c54f0ab5))) (q (q (w 0x173417a496d9232 0x173417c496f8b6e 0x189400449718b6e 0x25ce13c85248c4b) (w 0xd6a4bac07d076d 0x121437d4977867e 0x25ee095870892f3 0x6724bec213063d)) (q (w 0x78417c497f814a 0xa8c18d49818bae 0x1ed414f831e9307 0x10c4311498585a2) (w 0x254e2f08952930f 0xc624c4c5e10f69 0x6724c5c1e9067e 0x26361a983190542)))) (q (q (q (w 0xe3c4c7c5070a69 0x264e095870a9323 0x1fca4cac0a70839 0xc6a4cbc5d50c22) (w 0x10c435c499980be 0x24ce17f89329337 0xc624cec50b0a89 0x4ac0b1499f869a)) (q (w 0xdc13d81e49343 0x1f1e20d87c69347 0x171a059c05b0165 0x6c44b045c780b6) (w 0x268e0d789a292c3 0xe922fec56d0bf9 0xdc422843a586de 0xe0e1b6838288a3))) (q (q (w 0x8521c2c36d0709 0x6c410c42158362 0x85e0d882168433 0x16621d3c36f074d) (w 0x159c2c045998ad2 0x16162b385848b03 0x7922c1c5670b05 0x6bc0f141e5835e)) (q (w 0x79e0d781e683c7 0x1ed24d2c5d51165 0x175441f49a78bba 0x20060d78800907f) (w 0xbda48dc5691235 0x6a40ff49a9820a 0x80e0d4820283ff 0xb3a100c1a90401))))) (q (q (q (q (w 0xd9c1cc42cf8356 0x7260d381c88733 0x72a284c5650a11 0x69c0e641cb834e) (w 0x1fee09d87fa839b 0x22aa3e6c5dd0f99 0x159c41a48ab8bc2 0x9861308914906b)) (q (w 0x101248ac5c11249 0x177c4a1440589a2 0x24762b1891c924b 0x2432313c5d50c4d) (w 0xbfc491490d84ae 0x250e3b689789247 0x22293c1a70a4d 0x186400446218c42))) (q (q (w 0x2630f80088c33 0x94230fc66704a1 0x19b412846678cd2 0x19a633b82ce84a3) (w 0xefa167c679059d 0x1a541df466d8d26 0x19e634c83be8cef 0xefa349c69b077d)) (q (w 0x1aac28443bf8d3a 0x1a6635785088d2b 0x142234dc6a90a11 0x1a9c284469d8d5a) (w 0x18c635a86308a13 0x187a32ec6b50cb9 0x1ad4336461f8d6a 0x142635a85088cdb)))) (q (q (q (w 0x1862329c6b70ca5 0x1adc33346198d6e 0x19de35b86768ccf 0x18aa34dc6b70d35) (w 0x1acc32a462b8d66 0x198635986608cab 0x1a52347c6b30d1d 0x1ac432b46958d66)) (q (w 0x2635880088caf 0x19e2128c6b104a1 0x1a8c32046798d62 0x1936351864c8c83) (w 0x1882350c6a30d41 0x1a8c34946218d46 0x1a2e346868a8d27 0x190a32dc68d0cb5))) (q (q (w 0x1a3433246438d1a 0x18be346862e8ccb 0x193a340c68d0d01 0x1e1400e464f8d1a) (w 0xf261e4801c8d1b 0x721b8c3710039 0x1c6400e436d86da 0x1a9e3c1801c8d47)) (q (w 0x721b1c3630039 0xdcc00e436f86de 0xf0e1e1801c86e7 0x721e7c3cf0039) (w 0x1dec00e46a98e7a 0x1ab63b9801c8d57 0x72357c7610039 0x1b8c00e46b18efe)))))))) (q (q (q (q (q (q (q (w 0x1ad63bb801c8d67 0x7235bc7510039 0x6c1e9401d8d8a 0x1b1638e83d28037) (w 0xf4a008c01107a5 0x1ccc3624017802e 0x1a36399868c87a7 0x1a9a351c1a50d45)) (q (w 0x1c6c1b146a78e62 0xdce0da837286c7 0x1a6217ec5d505f9 0x6b434e4699835a) (w 0x14260d685088d3b 0x1a5234dc1ad0d35 0x1c3c3544695835a 0x1aae39486aa8d53))) (q (q (w 0x1aba356c7210d59 0x1cb435846af8e2e 0x1ace36c86b28d63 0x1ada35ac7250d69) (w 0x1af400e46b78e26 0x1af64558318803b 0x248a313c5570c4d 0x1c5c4a146c58bc6)) (q (w 0x1c660e088128dc7 0x4400b801b0f11 0x4941b6471d8f62 0x17842a5473d825e) (w 0xbaa3b0c20b0ea3 0xb5417c4773858a 0xe3c3ac477783ae 0x112c1c8861a8ef7)))) (q (q (q (w 0x1d623bfc46908da 0x49435b47838b12 0x10c42d44785825e 0xacc03c82289027) (w 0xae415e89569157 0x1832491c36106b6 0x17142a789438b0e 0x25e601d82f492af)) (q (w 0x622130c26105a6 0x20c24d5c2f31346 0xc2a4d6c447088a 0x10b41db47d58faa) (w 0xbcc0db8518935f 0x117c22c80eb0b56 0x205640a82ea9363 0x986169826105ed))) (q (q (w 0xae615e82b904c9 0x14ca4d9c10f0c35 0x26d6283858903e6 0xefa4dbc4c90c1d) (w 0x54a4dcc4250856 0x168a4ddc227060e 0x7cc48949bd8ae6 0x27061698958937f)) (q (w 0x109421589ad08b5 0x34425149c389d6 0x1b40a789c281a3 0x1a742d849c380e6) (w 0x3bc4d689c58c42 0x9c0f981f10602 0x270c11482271376 0x1692212c4250856))))) (q (q (q (q (w 0x88a4ddc5610ac6 0x3a24e1c1a9034e 0x5bc16a844f026e 0xae436949c78202) (w 0xae24e4c7350f62 0x2431b49cb84c2 0x52418549cd8242 0x2746274860e939f)) (q (w 0xc2a4e9c44508b5 0x275e08789d5859a 0x4fc4ecc34d0639 0x27762f182d113b7) (w 0x11724efc50f0b61 0x132427749e181d6 0x28c0ce49e38966 0x279e13a81e493cb))) (q (q (w 0x6dc4f4c07f0451 0x27b6283892c93d7 0xeda4f7c0930195 0x12024f8c07f06f2) (w 0x4f44f249f3892e 0x27d604a80c093cb 0x168a4fbc9dd0ecd 0x1c9a4fcc5610ac6)) (q (w 0x27ee0d381ad0a2e 0x14524d9c1131365 0xab41b049fd8ae2 0x2806272861313ff) (w 0xd941b589fd0ef1 0x280e25d84f293fb 0xcf2502c5610c05 0x12ec3004a078cf6)))) (q (q (q (w 0x282e077861a9413 0xc2c220810d13e5 0x19bc34e82cb0b62 0x18243d086930bbe) (w 0x16442c784c70992 0x13942d384ed0b12 0x27424f9c9f71376 0x15dc2bc89f3084a)) (q (w 0x26ec4e181470c02 0x21d438189f70976 0x12ec43e442593fa 0x109650084251387) (w 0x16c24e8c33f06b9 0x138423f49f38596 0x280643a878c93ef 0x21cc3d34425884a))) (q (q (w 0x4dc09e8788941b 0xa1c144860c941f 0xda41b284589423 0x28561bc884e9427) (w 0x228a50bc0290a35 0x145a50cc36706ca 0x15843004a1b8aca 0x6a40d38224943b)) (q (w 0x15ec1be884e943f 0x288602685348af7 0x288e03980f502ad 0x14c2512c5070a2d) (w 0x28a61ff8a278806 0x1452510c04b1441 0x70c50b4a2b8a0e 0x282e5058696942f)))))) (q (q (q (q (q (w 0x287a516c5630c15 0xf8428a4a2f80fe 0x12cc25c83be9463 0x28d62be851a9467) (w 0xdb250dc5611435 0x17fc28d4a37807e 0x28ee28385b09473 0x89251ec06d111d)) (q (w 0x5c3554a3f804e 0x8a2520c0110036 0x1ed2521c1c300e6 0x131c3074a458bc6) (w 0x28de0d78a36948f 0xc8a524c10d08fd 0x131c23f4a4b827e 0xf5c1ed884e949b))) (q (q (w 0x4341c38a4c87af 0x15842b28514949b 0x29461ed8600949f 0x6c00880170d59) (w 0x111422c4a538f26 0xc3c30489be94ab 0x1f6e3ed8458937f 0x295e26684c90d25)) (q (w 0x296626684c90d2d 0xbd252dc3870765 0x26c252ec1b3035e 0x172c2a54a5f86f2) (w 0x12ec52f4a61890e 0x202e216880a94c7 0xd62427c571109d 0x3ac22d4a65927e)))) (q (q (q (w 0x121c2e7844105ee 0x4f405180c100ae 0x121419080950d56 0x1b2c4e389cb06b2) (w 0x12ec52f87a50e06 0x86c0cf85db14ba 0x219c21289c30baa 0x5cc0bf44258976)) (q (w 0x1514151821490cf 0x207448a49cb8a96 0xbda40ec2ff08f2 0x8742d2491592f2) (w 0xdc210ec5171226 0x25c0c44979889e 0x141c2c4821c94cf 0x10962128a00843b))) (q (q (w 0xe62534c40d0b31 0x19540e44a6b8d22 0x29b61c3847c8393 0x18844d981fd0619) (w 0x14c2537c66f0cd6 0x117a538c3fd07f2 0x17f2539c37f01ea 0x38c22843318662)) (q (w 0x176c24685f281c7 0x221e0cf888694eb 0x2c253bc10d0631 0xa960cc8197054a) (w 0xd6a53cc5710b49 0x17844be4a7b869a 0x29f6099816292fb 0x162429b898b0c19))))) (q (q (q (q (w 0x29fe02b83a49317 0x1f7e245812d0fbd 0x153a4b3c05512cd 0x4cc2404a8180aa) (w 0xa8c2a182169507 0x21c0b34a8580c6 0x622544c103150f 0x2a3604d8a8b8206)) (q (w 0x2a3e09988110905 0xe92548c4c709d9 0x113c24184810822 0x4a40b24a938bb6) (w 0x162c1c58530952b 0x41c0f082f2952f 0x58c02981669533 0x2a7601981669537))) (q (q (w 0x2a7e15085e1042d 0x1aa248fc91f0f65 0x151a550c0fd0206 0x147a551c5450112) (w 0x110c3d94aa58a16 0x40c043815e954f 0x1544285888c9553 0x260e15389829557)) (q (w 0x2ab609a813b0d51 0x22d2557c1010d51 0x26644d34ab18426 0x85a4ccc2d10bba) (w 0x142c5514ab380be 0x17c255ac5d90aa2 0x182a55bc5d90aa2 0x4543124ab98b1e)))) (q (q (q (w 0x1a5c1df877f0222 0xe2420284068eff 0xae41b044058b1e 0x2aee32a8696880f) (w 0x141c55ec3790a31 0x2b0615c8358957f 0x2532561c34d0ded 0xd1c4004ac580f6)) (q (w 0x16c0ce4ac79166 0x1ec4414ac98632 0x2b2e08489809107 0x2aba426c84d08b9) (w 0x127c22d4aaf8212 0x6ac1844acd8936 0xd9c46f4acf8352 0x3dc22e4ad186d2))) (q (q (w 0x2002569c36506d2 0x2b561b0835b065e 0x2b5e2e9850b0ba1 0x209a56cc61109f9) (w 0x12ec5094adb8116 0xd941b383b29427 0x2b7e24784fc95bb 0xbca570c5df0a8d)) (q (w 0x13642fb4ae383ae 0xda41b3846a8bef 0x2b9e20f83b095cb 0x8ac2a34ae989fe) (w 0x2bb62eb877695d7 0x11aa577c5df0905 0x3ac1b387711206 0x2bc61b4836508ba))))))) (q (q (q (q (q (q (w 0x2bc42458a130ee9 0xd941b383b300ce 0xd9c40f83b295e3 0xda44f08af106ca) (w 0x2b54179481f86ca 0x2bc650c873a95ab 0x6dc1b583650a31 0x2b8c57847798ef2)) (q (w 0x207c37082f30ef2 0x1de61b2836913c2 0x2b4e40f8ad30dc1 0x14023bcc7790e9e) (w 0x10442414af1886a 0x123c0b144118902 0x2bd6046815e95e7 0xbda2f7c5d90bdd))) (q (q (w 0x18442fc4af78baa 0xb142d84af9891e 0x17be2a885ee95f7 0x2bf623e80610901) (w 0x166257fc39d08fd 0x152c2a28211082e 0x2c0e09e84869603 0x24b2582c05f0905)) (q (w 0x672496c36b06ce 0x2b9c2814b078252 0x2b9e04282408a07 0x2bfa584c48506b1) (w 0x9fc2c24aff8262 0x2c3628585229617 0x13ea587c1cd0451 0x13042574b118986)))) (q (q (q (w 0x2c4e2268afc895f 0x1df258ac5550be9 0x4140b14b17925a 0x250e4a18ab49633) (w 0x60a58dc1b70a41 0x11342404b1d820a 0x2c86075815e963f 0xe92591c5e30645)) (q (w 0x82c18f4b2580c6 0x15402b8a8e964f 0x175c17c4a8f8bc6 0x3fc17c4b2985a2) (w 0x80a595c5d703ae 0x9ec0f14b2d8cc2 0x5de0bb8336965f 0x1b82598c1d71651))) (q (q (w 0x235a50cc81f1432 0x1f3c18648d785a2 0x12041d089789667 0x6024bcc5df08fe) (w 0x16620c0c4c3012e 0xb4c17a429d853a 0xadc3f54b3583ae 0x2cde2f0831a8fd7)) (q (w 0x23aa59cc44308d5 0x2cee2a385490bbe 0x2cf61f0849b077d 0x2cfe1a083430c71) (w 0x7fa5a0c03f03c5 0x14d62988535051e 0x13c25a1c50b0ec1 0x18920a6c3b5029a))))) (q (q (q (q (w 0x18125a2c0f101f2 0x6c3594b478976 0x2d263778011002e 0x1f3e08b87cf0615) (w 0xc6402c812b015d 0xbc11d40af8b8e 0xcec3024b4b8076 0xe6c20c8486969b)) (q (w 0x12440b14b4f8162 0x4cc245847e96a3 0x15fe2bf852496a7 0x181a5a1c5531685) (w 0x181e19d82e904e2 0x46c186804f08d5 0x251407e86a296ab 0x110c2d84b5782c6))) (q (q (w 0x6ac246871f16b3 0x132c3dd4b5b835a 0x4ac186871496bb 0x6a40b1810d0de6) (w 0x1a8a5adcb5b0356 0x1dde042808b0eee 0x258a5adc0eb16b5 0xd4c3794b5f8886)) (q (w 0x1a8c09d86f296c3 0x2d9608486a296c7 0x27ee393857113f5 0x1b125b3c2d11351) (w 0x24ac39546c5924a 0x2da62eb8b66924b 0x2da45b5cabd0e4d 0x24925b6c1ad034e)))) (q (q (q (w 0x6a4517870d0aa6 0x6b40d38b6b035a 0x1fc60a087f0924b 0x24965b689250dad) (w 0x2dae0d681a71579 0x2dbe07f81070d45 0xc7c104810116c9 0xbc11f4b7185a2)) (q (w 0xc545b1cb6303aa 0x2d9218ac0db124a 0x36c18a831b00be 0x2d8a18ac2d116e2) (w 0xc5449280db062e 0xc542d982f4862f 0x2d8418c4b6385a2 0x3743514b61840a))) (q (q (w 0xd4418c83370412 0x73c5b082650de6 0x16f418b8b630076 0xb4439781a5062a) (w 0x6b40d58b5881bb 0x1a8c0ea823c862b 0x261418d81390532 0x178c3f88925040a)) (q (w 0x1edc351429985a2 0xb442f187f10272 0xc5e06e83150e3e 0x9923dbc0dd0f6d) (w 0x113c074832f0fee 0xc5c3da87b70d46 0x1c7c2f187f10532 0xb4439781a5062a)))))) (q (q (q (q (q (w 0x83c49040dd81ba 0x2db451786d68533 0x55a06ec0dd0e1a 0x2a3c0b2431780f2) (w 0x1ede0868164865f 0x1fc60d581a90619 0x248619f82ad06b9 0x674154841b0b31)) (q (w 0x1fc608b87f0924b 0xe0a4c2c3df0761 0x131c44c4b5987d6 0x2d8e265889896c3) (w 0x6b60d681a91255 0x1f4a495c4cb0c15 0x22c3514b658976 0x122c0b18167024e))) (q (q (w 0x2dc6045816696db 0x12ec52f8ae30e4d 0xe845b78b6d0e46 0xc3419a8a1e96db) (w 0x37438a81ab0352 0x2dbc5b6870d066b 0x41419a4a1f8742 0x2db625d8864866b)) (q (w 0x2a643934b6f898e 0x4c409386a316d6 0x177c50f8b6f090e 0x1bce3ef86f28d47) (w 0x177c37986a30e45 0x16e42e789a88d47 0x2b0404746a38d46 0x20d412b89670066)))) (q (q (q (w 0x147c29183eb0b0a 0x175c285855303ae 0xcfc2ef872f034a 0x1c54517870d159e) (w 0x27ec35186d701ba 0x3743f887148d47 0x37419a86d681bb 0x20d219ac6a30e3e)) (q (w 0x148c3bb86f387d6 0x154c0eb81050a3e 0xcd406e870d0dae 0x1c7c4fd85d70a16) (w 0x1bcc29140dd8d46 0x175c59a43358a3e 0x3740d6872a8d47 0x6b622285b081bb))) (q (q (w 0x151c379c41311d5 0x4bc042815e8e47 0x1cae39187608e4f 0x17e23bbc2d70635) (w 0x17742fa47f1891e 0x374473871093f7 0x21c643887ea943f 0x2d0c28585530e45)) (q (w 0xbb2517c20b0bc2 0x37438881a70356 0xbb45ad86d69533 0x1c440d381ab11ce) (w 0x178414c40dd81ba 0x11b449e860a8533 0xc6418d810d0b9a 0x88a388c4cb0bc2))))) (q (q (q (q (w 0x287c36b48e793fe 0x2cd601f8382927b 0x1cbc0d2887106c1 0x1c544bb8ace834b) (w 0x6a447341a5834a 0x69438641a7834e 0x37430941a5834e 0x287c36b848b034a)) (q (w 0x2d5a06ec3150e3e 0x4cc06e8165151e 0x69649e83150e3e 0x24f20d3c0eb0fd9) (w 0x6a4186810d02c6 0x69438a80dd0356 0x1b8206eca9901d6 0xdac34e41a5903e))) (q (q (w 0x6ae1b586948353 0x142218ac36b0d31 0xdac34d450986d6 0x1a661f98b0a8d2b) (w 0x69234dc5d91545 0x175c457469d95a2 0x1b862ec8ad68daf 0x15ea386c5611679)) (q (w 0x4c549457b897e 0x1c7e01e8a9c8e2b 0x255a397c5df169d 0x1344202481f8b7a) (w 0x10fc1e0843c880b 0x15242df854c887b 0x152616a8b2a887f 0x29421ebc3d907ad)))) (q (q (q (w 0x132c3d9454d897e 0x1016211840490e3 0x212a473c1c10fd9 0xc542d8493d8a0e) (w 0x46418189c492af 0x11a43078391071e 0xdec06e877908ce 0x110c22c844306f2)) (q (w 0x71e0e382ec938b 0x17c250fc4431081 0x7cc1864a938bba 0x2a7608b87ba9533) (w 0x45c551c07f02a5 0x112c088846a959f 0xc9c1844ad1871e 0x211c2994ad7864a))) (q (q (w 0x54a144c289050e 0x1e945204847822e 0x2c2e2d5845a9483 0x119c08883951061) (w 0xc32418c0dd0f76 0x1162595c119059a 0x3ea59ec4bf1152 0x2d3e06e86150c52)) (q (w 0x2a1a5abc2690399 0x3fc0b14a87820e 0x45c5994b5b824e 0x2dce2b8881296d7) (w 0x5c008801b0039 0x46c5a74b758da2 0x26b25bbc1170232 0x15dc22d845f06f6))))))))) (q (q (q (q (q (q (q (q (w 0x169a5bcc0dd0bfe 0x47a5bdc285051e 0x2df618583090096 0x2dfe02f806308fd) (w 0x2e06029805708fd 0x145c1ef85750c71 0x18e25c1c0dd0a32 0x2e1606e84cf09a2)) (q (w 0x425c3c2c70f7d 0x13ba5c4c437086a 0x24725c5c4f107b2 0x37430a491d81ba) (w 0x2606e80088c2b 0x26b230cc0dd0c31 0x37431249ad81ba 0x186e06e861a8c4b))) (q (q (w 0x19ba310c0dd0c41 0x374338466f81ba 0x19ae06e866a8ce3 0x199a30fc0dd0c3d) (w 0x374128466781ba 0x273606e89cc84a3 0x282a31cc0dd0c71 0x3744d94a0b81ba)) (q (w 0x29be06e8a6e9367 0x2cfa3bfc0dd0efd 0x3745a24b3f81ba 0x2d162ab89fa81bb) (w 0x1e825c6c0fd0f11 0x1e225c7c5550aae 0x8025c8c0fd0206 0x19ba5c9c6210cc6)))) (q (q (q (w 0x1f2418f4b958c42 0x82c2a98546972f 0x70439f4b998a16 0x23411d4b9b8f1a) (w 0x72c3108658973b 0x19ac33081fe973f 0x2e8621685a683ff 0x6c00880170d69)) (q (w 0x18941df4ba38f3a 0x2e9e1738604974b 0x2ea618685ad0a65 0x2eae0fc83431091) (w 0x113c2f181390901 0x2ebe0e082ec975b 0x2ec612080310479 0x58213fc27f0311))) (q (q (w 0xc725d9c1311702 0x2ed62e785c10266 0x2ede4bc83a508fd 0xba41758027173d) (w 0x183414788489773 0x12dc59f86391777 0x2ef619d8339097e 0x2efe30583fb0b45)) (q (w 0xb9c28d4bc18b1e 0x14da5e1c37908ba 0x6ac1c881fb0b2a 0x18e41df869701ba) (w 0x13441c4846683f7 0xe4406e8314978b 0x18643f24bc7871e 0x7160e282e88fcb))))) (q (q (q (q (w 0x177c10683a10a95 0x2f2e0678b4e9793 0xc6418e820510c1 0xf9c27d48618bba) (w 0xddc5d24bcd87de 0x1c7e38f8382979f 0xcda593c5e1164d 0x117219bc5c50b9a)) (q (w 0x1e042af857b135a 0x24ee0f4893a97a3 0x1a34021837917a1 0x1d2452180eb0212) (w 0xab42aa8a790b1e 0xf1c1e88ab71482 0x17641ab886b079a 0xbcc2ea82f505aa))) (q (q (w 0xf4417981051692 0x1ef2521c3cd078e 0xf445208bd1836e 0x2adc52183cd078e) (w 0xc2a521c3570baa 0x2f561628bd3822e 0x1db45ebc34d0e11 0xde455587a497b3)) (q (w 0x2d2407b845d06ea 0xf441e683c7091e 0x1d225edc4430ace 0x2f76520855510b6) (w 0xf1c2b48ab50d36 0x2f7e2b583d1079a 0x1e742448bdb0f25 0x7041144bdb97be)))) (q (q (q (w 0x2f6c3ae4bdf80fe 0x2f742fc4bdb9486 0x290c3ae8bdb1292 0xd5c1e883cd078e) (w 0xafc5b98b749487 0x2f7610a854e97b7 0x10ec5f0ca470a01 0x147a21dc3cd078e)) (q (w 0x10ea59ac51d166a 0x2cd221dc357067e 0x2cd62b58567078e 0x23ac4bd87df06a9) (w 0x5944b0854f00c2 0xf34131825f0ad2 0x24ec4114be38ad6 0x2f962b585691102))) (q (q (w 0x258407184790a9d 0x2f94377816517c6 0x1d242b583d10ad2 0xc2c3db86ee81c7) (w 0x1db43c982c517aa 0x2fc07185e10bbe 0x2f8419f82ad083e 0xd5c19f843b057e)) (q (w 0x132419c8638817f 0x1e042af85910c0a 0x15dc2bc84ed0806 0x7a42a340e38976) (w 0x2e8407185a88877 0xf345d182ad085a 0x2e62071c3d1078e 0x2fc07144798bc2)))))) (q (q (q (q (q (w 0x1ede265860e817f 0x12025f0c05711d5 0x21243b64a47948e 0x16cc2a38b9903d2) (w 0x15c43d28553166a 0xcfc2b585690b52 0xafc5ba8431055a 0x2f8e1e383d1079a)) (q (w 0x131c2cd831109fd 0xed420f860f0c1a 0x15ac2b4854f070e 0x240c1854be5867e) (w 0xe0c019803d058a 0x177c292876d092a 0x7a45f285b30bc2 0xf1c1148227036e))) (q (q (w 0x240e19f856b0ace 0x43410f81a702bd 0x19c162830b1092 0x240c03f86ef17b2) (w 0xab4071885b0f4a 0x1d241ab80bf067e 0x1db205fca4317c6 0x22cc16180e397a6)) (q (w 0x8d43a441a785ea 0xe1c0a9843f00fe 0x7a417b88df01d6 0xc2c18782c30b5e) (w 0x69e0d38569022e 0x8d457549039692 0x1512575c56b0ad2 0x15a45f1c54700c6)))) (q (q (q (w 0x245c2a74be78ad6 0x245e2b585690426 0x59422188df1691 0xe8402b80610f26) (w 0xf441e683c7070e 0x294c3fc82f497d3 0xc3c1118117036e 0x25843a481651692)) (q (w 0x153c0f4822f00aa 0xf1c2b482ad17d2 0xcfc2b583d1079a 0x1fe648b876d17ce) (w 0x144c4b0c33d0c05 0x19f4520845d037a 0xbcc30d85d701d6 0xb340db802305ea))) (q (q (w 0x88c11385af0596 0x7a411787490612 0xf441e683c7055a 0x2fa63b6875d0f02) (w 0x15c03087e90929 0x1fe45f4854f0742 0x15a40218be7122e 0x1fe63ae833f0ad6)) (q (w 0x12c425d8ae90f39 0x175c520837914be 0x23ac239846f0ba2 0xf441e683c70ada) (w 0x1e7248bc3870ad6 0x297c25884bb0a06 0xf442eb8a4106f2 0x140e1c383cd078e))))) (q (q (q (q (w 0xbdc2e880df0d19 0x15b62b5856d122a 0x140c2a7822f0429 0xbfc2b5825f0ad2) (w 0x2ba4281854495d3 0x1d741ab856b0ad2 0xab45ed4503817e 0x2ba61e883cd078e)) (q (w 0x15ac2b489170a9d 0x2f6e08286ee922f 0x140c48b8ae90429 0x175c520825f05fe) (w 0x1d741ab87f90ada 0xf341e383d1017e 0x2f6a281cbd91486 0xbdc3b68793034e))) (q (q (w 0x140c2d985e10bbe 0x69e05f875d067e 0x140e12c8aeb03c9 0x140c17981051205) (w 0x2cf434b81ab0a1a 0xf1c22184cf0b62 0x1e042af83d1079a 0x1834201800b0a52)) (q (w 0xe8458145038c1e 0x131c2818a530adb 0x98c12f860f06aa 0xcfc1e883cd078e) (w 0xb442e782c30eda 0x170c2dd80bf0eba 0x11d45ee4503834e 0xbcc0af816715d6)))) (q (q (q (w 0x15ac12f8569020e 0x1fc5f247f992b6 0x183424b828f0402 0x7a402586210cc6) (w 0x1e04184830b13ae 0xb0c2e18529067e 0x140c346801f06ae 0xf341e88b4905aa)) (q (w 0xb443b68a43078e 0x240e05f875d034e 0xcfc185810d148d 0xb0c2e187f91206) (w 0x1a34168876d0b9e 0x1d740d382d50a06 0x23ac2a747f9817e 0xbcc57582151207))) (q (q (w 0x1e4c5e986ef020e 0x1db4281868d0ff2 0x170c16182d505a2 0x15a405f875d034e) (w 0xcfc2b583cd04be 0x69e0f98990817f 0x2712281c1f30611 0xb1428147f98996)) (q (w 0x245e0e08a408a07 0xab415f898716e9 0x26461e883cd078e 0x290e0b280db02cd) (w 0x291e092812f0d19 0x121a581c5891741 0x7044494bd38b72 0x2f6e19f87ca97b3))))))) (q (q (q (q (q (q (w 0x29e205fc0bf0f56 0x7cc1134a798b12 0x2fa60db890a97cb 0x15ac2b38229076e) (w 0x294c09f870897d7 0x2fbe07b815297db 0xc6c3b64bf1821a 0x14da5f9c1e903e6)) (q (w 0x89c2c485a7075a 0xab42d985bb17e6 0x1a325fac749017e 0x2fde52181650262) (w 0x2fe629485e50ab5 0x1c7e2f6871f0ddd 0x14945fc87b11046 0xf1c11181b70a3e))) (q (q (w 0x1ec63a4856b0ace 0xf1c2ad807f0e3d 0x1fc5a4471f8e92 0x1c7c28f803f148e) (w 0x159c1e883cd078e 0x1db418c85290ad6 0x1c7e0f4874903e6 0x1bbc0b3803b148d)) (q (w 0x14942ad807f0bda 0x159c033871f0a3a 0x1db418c85290ad6 0x1c7e0f4874903e6) (w 0x162430584cb17d9 0xf1c2ad86111746 0x147c29483d1079a 0xc6438f8229036e)))) (q (q (q (w 0x1ec40f481f30eda 0x15ac2b382ad17ea 0x1c7e3a487a5017e 0xd6a3d8c5d31669) (w 0x18e238fc71f017e 0x7cc5b54bed8af2 0x2fe6096870897eb 0x1d7452289b50ed9)) (q (w 0x2fc5fc83791096 0x212e38f87490a0e 0x2d242128bdf0eb9 0x1d2428682ad1096) (w 0xf1c1e683d114a6 0xb445f9484b8e3e 0x2f943b64a458bc6 0x89c0e0875d148a))) (q (q (w 0x1fc3a44a458452 0x1db4473875c97bf 0x2fdc09980eb020e 0x1bbc245816502ce) (w 0x1c7c3a4806717be 0xab4425879d148a 0xf445298749017e 0x212e38f83c7079a)) (q (w 0x291618d8ab30639 0x89a5f2c5c31351 0x16cc4d44bf380f2 0x69c3b682d1126e) (w 0x1d2438f8529017e 0x2afc38f41a79096 0x2fde0db82f4926f 0xb443da8ab30635))))) (q (q (q (q (w 0x24dc1688bf69567 0x2fc12f8ab30b66 0x45c4df49378a52 0x24dc3b681f317ea) (w 0xf341e381a71692 0x1c7c425874907a2 0x2f7c4bd86ee834f 0x88c11481e90632)) (q (w 0x1c7c0e080bf055a 0x212e0d3875d0e92 0x212c3b681f30445 0xab40d3875d0382) (w 0x69e4c887490e3e 0x17543ae81c1119d 0x18444428ba28e3f 0xab42b8871f0be6))) (q (q (w 0xf442a88a410bb2 0x15543a483cd078e 0x2cda38fc1a70f56 0x8a40f481c11172) (w 0xab438f876d044e 0xf442a88a41017e 0x1d2403f83cd078e 0x1c7e0d387ab0aaa)) (q (w 0x2fc38f85ed06b5 0x184424485f88e3f 0x2f9c34d88eb0f3a 0xf342b4871f0a8a) (w 0x69c3d585d90ad6 0x1ec15f86d08e3f 0x212e44083b50e92 0x7a411788230e91)))) (q (q (q (w 0x24de26d87089173 0x212a4c8c07f17d5 0x177c2a78387085a 0x69c3d5856b0ad2) (w 0x2dd4218884a937f 0xf441e683c7057e 0x8a45f483b29567 0x15ac2b3855d00fe)) (q (w 0xe1c2dd8ab30e92 0x15a4156854f166e 0x2d2438f80bf0ad6 0x17841e383cd07a2) (w 0xab445c81a70f56 0xf1c1e683d11692 0x2ace01e83829173 0xf1c2eb82f30a4a))) (q (q (w 0x68a5efc56b0ace 0x26cc5298649137e 0x3dc0a9884702ae 0x1e045ef875d037e) (w 0x97c12c82c1016a 0x1db441181e90aba 0x1fc11481b71172 0xf341e88b490e3e)) (q (w 0x1c7e3a482ad078e 0x22e62a98ae91481 0xf1c1e683d10e3e 0x23b238fc1a70f56) (w 0xbd43c9875d022e 0x16cc2e185df0eda 0x15143b081e90456 0x10c44258387087e)))))) (q (q (q (q (q (w 0x15ac2b482bf16ea 0x2d240d387ab0e3e 0x212e1e383cd07a2 0xbd428f89170eb9) (w 0x6dc2a387c90b66 0x1fc113822903d2 0x15a4156884b0e92 0xf445a4856b0ace)) (q (w 0x69c3d583c7079a 0x16bc46f471f8e3e 0x16cc575484b861a 0x15ac2b385210a3a) (w 0x2e8c2b88884922f 0xf341e382ad0c22 0x221605f835b07a2 0x147a4dfc61106b5))) (q (q (w 0x151c3d28ae98b66 0x8a40f481b70382 0x15ac2b38569044e 0x147c5a0851c95d7) (w 0x15ac2b382591683 0x15141158ae897d3 0x10c41d88387087e 0x159c2b4891706ea)) (q (w 0x2dd40d387ab0ad6 0xf1c1e883cd057e 0x57c07581c6922f 0x46c1a0866f0c42) (w 0x157c2ef87931656 0xc3408683090f02 0xe1c4284ae9858a 0xc241498ae90a8a)))) (q (q (q (w 0x82c116876d058a 0x15ac0d387ab03d2 0x15d42d3871f0ad2 0xafc5ba84310b52) (w 0xf4448b8a41055a 0x8fa574c3cd078e 0x2cec02b800b03ce 0x15a412c8ae9087e)) (q (w 0x69c3d5856b079a 0x1e4a48bc2df122e 0xc7408681331672 0x15145f38387042a) (w 0x1e9428f85b30b76 0x7a4111885f036e 0x15ac3a4856704be 0x18459d4ae98ad2))) (q (q (w 0x10fc03383cd02be 0x239c07585690ad6 0x17845f4876d1482 0x2bac57485470b66) (w 0x15a415689170e92 0x15ac1e883cd078e 0x1c7c0d387ab017e 0x112c2d8491785be)) (q (w 0x19bc18a862115d3 0xba419d83390ce2 0x16c2575c21f00ee 0x149c33580d70356) (w 0x6fc03883430682 0x89c18683090372 0x157c42f82c50446 0x143457540d78f02))))) (q (q (q (q (w 0xb143c0855f0aba 0x4b43c981f103d6 0x87c3f680eb02be 0x19c15681a701ae) (w 0x1c7c48b87490e12 0x4b4574879295d7 0xd0433587090356 0x2ba62af810d0616)) (q (w 0x36426381690331 0x46422584690e12 0x153c47b8ba29673 0x2ce452985df0916) (w 0xf341e3856901e2 0x1eac05f856b07a2 0x8a40e081b915d2 0xb1415680d703d6))) (q (q (w 0x2ba40b281a70e3e 0x1c7c06b81eb058a 0x8a40dc81c1034e 0xddc1d94ae9855a) (w 0x118c24f83990d2e 0xc2c307858f0b62 0x6a434883410c1a 0x186c31086250a4e)) (q (w 0x204043868c88c7 0x6fc23180cd15d2 0x2bac11481c10372 0x157c15680d703e2) (w 0xb0416281a70f02 0x1c7c12f82590e92 0x15444428a4088c7 0x1eac1e883cd078e)))) (q (q (q (w 0x118e48b8463034e 0x118c3b6897b0631 0x57a231c71f017e 0x2ba64bd88858206) (w 0x1ffe3468a470ffd 0x89c0338ae90e3d 0x1ffc15681e90e92 0x1eac23185390426)) (q (w 0x2fc38f8917034e 0x14e406b876c8a73 0xab43a4846303d2 0xf4448b88b9034e) (w 0x69c3d583cd078e 0x17844bd87b481af 0x1c7c0d387ab017e 0x6721e8c0d70eba))) (q (q (w 0x14e6030846380ba 0x67405880bd0fd1 0x1c7c05f83cd04be 0x25145ad836e817b) (w 0x1ccc09680bd08e6 0x2f61e688eb0e3e 0x1c2405e80d70eb9 0x131c29c8708817b)) (q (w 0x1e4c1c380bf10f6 0x69c3d580bd0742 0x2fe2d98be4817b 0x1d7229cc3790f49) (w 0x57c38f80d7020a 0x8bc10a805f00aa 0x1d7405f854f0a8a 0x97c2b480d707a2)))))))) (q (q (q (q (q (q (q (w 0x69c3d5871f0ad6 0x1f9423540bd817a 0x69e24488ea81af 0xc621e8c8110901) (w 0x9cc28b471f8256 0x4b40af451784de 0x22e609f83188e67 0x245e0c280350305)) (q (w 0x1a424bdc5bb0635 0xde449e46918c4a 0x18ce30c8632927b 0x255248fc38f123d) (w 0x1a324aac3970236 0x19543354a4781fa 0x2bae25b860095d3 0x2ce62d985c305e9))) (q (q (w 0x1f9259dc0eb1599 0xcfc53b4b7581e2 0x154116821694ef 0x2c160318b0497cb) (w 0x11725f3c0bd06c1 0x2fae07b8be986f2 0x168a5fac3790fc1 0x1e942b88bf7885a)) (q (w 0x1a6c3d585890f62 0x18443ce856b0ad2 0x188433147b197ce 0x12ec50f4bfb8a6a) (w 0x2ffe230849297fb 0x21d43ce861117cd 0x27b61c789ec9803 0x2442601c3790a29)))) (q (q (q (w 0xd3445c4c0583e6 0x301e263860a9173 0x25143468c099702 0x17b409681650e2a) (w 0x1e742c4892b0f26 0x15443d58be70c22 0x302e3d88c010f4a 0x2f7e5ef81b70449)) (q (w 0x19bc19f8a570c1d 0x2eac302833906b2 0x1bbc03f8bdf0eba 0x157c0f987091816) (w 0x155c3a480bd0f02 0x12ec40485790aee 0x1e7421685510f56 0x30043d28be70c22))) (q (q (w 0x2c1410b4bdf8f62 0x4fc52283190b9e 0x2f7c3b68709069a 0x1e742c4892b0f26) (w 0x2f9c2f385ed0c22 0x1e942ab85510f56 0x1ec63d8825f1802 0x2e82582c3250c71)) (q (w 0x15cc31c4bdf8a5e 0x25144bc45738aea 0x2040b24575825a 0x300602e83a497cf) (w 0x26cc3354c0b833a 0x303e25a84ec981b 0xd62608c10f02a1 0x2f5e5eb8c13817a))))) (q (q (q (q (w 0xba260ac9ad08b5 0x164c3054c17858e 0x12dc52a4c19899a 0x54a60ec3791837) (w 0x30860888c1f81de 0x70e0e1837f0a31 0x263e0fa8397131d 0x13ca611c4d1077d)) (q (w 0x309621383b707ba 0x2052613c9b302a1 0x2f4532481581ee 0x1574570849494cb) (w 0x13ec03f822703d2 0x16a420f8a65098e 0x12c4286856b0ad2 0x1d243ce85710c02))) (q (q (w 0x68a570c7b10dde 0x30ae3378c298c9a 0x157c3078c2d864a 0xac415782b31272) (w 0x68a617c74915c2 0x30ce1df8c318c9e 0x2f0425f87810abe 0x15c4300849b0566)) (q (w 0x30de192860c986b 0x30d46174c398c72 0x1eaa570c74915c2 0x1d242b88ae1043a) (w 0x1db446a870895c3 0x1e042af84b7167e 0x30d63028c2f817a 0x3bc0b54c3b8b1e)))) (q (q (q (w 0x1904222845b0946 0xc942ff866f0c72 0x16a42bc85771876 0x164430787810abe) (w 0x5ae377860b0b1e 0x12dc31c826f13d1 0x30f61ec87810abe 0x204c114826f1855)) (q (w 0x166c301832500fe 0x183c305859102d6 0x5ae37787490abe 0x2b3431c8339170d) (w 0x26442eb875d01ee 0x15e42bb85910b1e 0x1e042af85a90b4e 0x30bc30649918dde))) (q (q (w 0x181430185790b36 0x2c3a617c54d07f6 0x1944014814f01ee 0x18e430f8a55159a) (w 0x3052587c7810abe 0x89c039806d029e 0x15e42ff8b0f0516 0x157c30483250b4a)) (q (w 0x134a587c6ef0f02 0x6a434f85b10886 0x1a4c33b8327182b 0x166c300849b187a) (w 0x30bc587860d0b22 0xfec3c0855f0a9a 0x153637787a51322 0x5aa61fc2cd0b61)))))) (q (q (q (q (q (w 0x5ae57087490a9a 0x15dc1fd8b0f185d 0x24bc44c85a70f96 0x2b843a4816b0b12) (w 0x12dc25f8b0482d7 0x163c2ce86010c06 0x1e042af860f0c16 0x180c618870c8a9b)) (q (w 0x2b862a687810c0a 0x30ca582c55f1859 0x18342ce86010936 0x1e042af8ae1160a) (w 0xabc158854d0566 0x2c3e1ff888095c3 0x30b62bb84bf0c01 0x1bbc2a68b0f15c2))) (q (q (w 0x185a570c2b1055e 0x2b840b5461783e6 0x2c143014ae18e92 0x2b842cf85a10c1a) (w 0x5ac15982af0562 0x30ec307416b8e92 0x19040684ae18c16 0xc9431c866f088a)) (q (w 0x157c2bc8ae10bfe 0x163c2c8860f0f02 0xc9461e40d18c16 0x1bbc30086030b52) (w 0x19042bb80d08c83 0x183c30585910b1e 0x16c4165876c81a3 0x1c24269844311aa)))) (q (q (q (w 0x19dc31c81a90d3e 0x157c302849b0d26 0xcf2320c0bd0f02 0x187c566867b01ee) (w 0x19ee3c0855f0c72 0x6a43108a3d0ed9 0x1c242d880ef11aa 0x2f43c0849f159a)) (q (w 0x19dc60a4ae19446 0x19ec1938ae10d26 0x1904570c7810abe 0x15c42bc85890b22) (w 0x34437785a90b4e 0x2c1614588228c83 0x166c30685791869 0xc94582867a982b))) (q (q (w 0x15e42cd860d182a 0x23540714b058dde 0x1a7c193870909a6 0x16443048677187a) (w 0x180430185a50936 0x1e042af8641160a 0x38e06886ef017a 0x19061fd858f0b4d)) (q (w 0x3443208c2d01c5 0x19ea068c74902d6 0x2c3c071cc35064a 0x16742d085770c1a) (w 0x1bbc15882af0a9a 0x2b842cf89f0960b 0x12fc07187cb0c1a 0x2c145e086010c06))))) (q (q (q (q (w 0xac415786ef0a9a 0x153603f83b681c7 0x1d240b580e301a1 0x38e145822681a3) (w 0x5ae33581f10c35 0x26442cd89d10c19 0x1e942728613017a 0x1ec42b884bb10ca)) (q (w 0xabc2ce8c389323 0x219426484cd1322 0x1e042af84bb0c0a 0x34450485770af2) (w 0x126c30040d18e92 0x44408a86249323 0x18e419c860293a3 0x2c16135863895c3))) (q (q (w 0x2cfa587c33f1825 0x175c2924c158af2 0x168a617c7a50fc6 0x186a618c5a704da) (w 0x12e42794c358722 0x124023884a8973 0xdd4617484b822e 0x126c4c88a550ae2)) (q (w 0x15ac2b3826304be 0x1f52617ca6501a2 0x6dc3f1833f0ae2 0x97c07582f306b2) (w 0x45c06880bd04c6 0xcac0b647d58dde 0x18944eb82cd01b2 0x94195c3bf0c86)))) (q (q (q (w 0x1f4c42384bf1096 0x237c1ff87d50fc2 0x157c5eb876d022e 0x30bc2218a650f02) (w 0x190e3ae86ef0f26 0x1c223eac6670cbd 0xf642d147e18ff6 0x2cfa3f1c5770c02)) (q (w 0x133c30487e305ba 0x29943c0855f09a2 0x2f5c3b686ef17aa 0x19da321c7930c86) (w 0x163c269869f185a 0x30bc1ac833f0c1a 0x299405e87810abe 0xfec1ff83b0985f))) (q (q (w 0x190c2308c2e9873 0xcec19c867a985f 0x2e643d2857b1272 0x1f2c2c8858f0f56) (w 0x1bbc2b48b0f0c1a 0x30bc3ae8a6501a2 0x802321c6430bc6 0x12c2c8867b8faa)) (q (w 0x212430687cb0616 0x1f0419d8339161e 0x34410d86ef0abe 0x1d74321876d058a) (w 0x184c1b040d1985e 0x34427280bd0c87 0x110c59e40d18f62 0x1ec65fc80d08ddf))))))) (q (q (q (q (q (q (w 0x85447580bf0a9d 0x15ac1e6825f0ad2 0x15c54047d581a2 0x15a408280bf02be) (w 0x342540c0d10ad6 0x8c42a24c2f820a 0x2fc3ea88eb0a9e 0x15ac1e685691502)) (q (w 0x344617815f08c2 0x8c61bd8624817f 0x258c1d9811b0232 0xefc05f87ab071e) (w 0x57c03384430dde 0x1db406887810abe 0x24645c140bf985e 0x26043d287810abe))) (q (q (w 0xb0c2d682cb051e 0x4a4185830f0d1a 0x30bc05f810d0246 0x183c3068403099e) (w 0x1db40688709161e 0x2e0434640bf97ae 0x1f560688165128a 0x1f54096835506b1)) (q (w 0x1e4c2458b5b126e 0x98c12f8bd7017e 0xc8a05fc0d1017a 0x2d545d242638bc2) (w 0x110c25b80f1178a 0x9c16287810abe 0x1dcc30182e907c2 0x2fc3ae82c50c0a)))) (q (q (q (w 0x2e121aacbd70eda 0x183c424860d051e 0xce43778359067e 0x1e042af83550676) (w 0x1db405f875d017a 0x3f43ea40bf97ae 0x122c49b87b102c6 0x1e7406880bf0f26)) (q (w 0x2fc2658a64817f 0x178455487fe851f 0xc64057805b042e 0x97c1a6812b033a) (w 0x153a057c0d1079a 0x22c442425f8b66 0xa2c149853286ab 0x2df40048636879b))) (q (q (w 0x57c01983828abf 0x199a1e3c0d1078e 0x68432383410686 0x177c47b854e8f3b) (w 0x15a40f481f30f56 0xa3c3c980bf0ad6 0x152429c83b68ad3 0x214368868d085e)) (q (w 0x344033808b011a 0x14e606887e9017e 0x1db23d5c37b08bd 0x7942b485d710a6) (w 0x57c0338031044a 0xbcc0db874904b2 0x14e412ccc2f01a2 0x1ec613985a88a73))))) (q (q (q (q (w 0x291a3eac4450945 0x1c223ffc0d10206 0x157a057c4c7015e 0x1dc10f82ed01e2) (w 0xcfc42481f10ad2 0xa3c06881470f02 0x1d743a48c13058a 0x2994057876d04b2)) (q (w 0xcfc0f48848815f 0x1fb40db83590476 0x1ffc04287e10eda 0x2f606880bd01d6) (w 0x16cc59a82370a49 0xe1c1bc84870f4a 0x10bc22783b5076e 0x23404286d10d1a))) (q (q (w 0xf1c0af80670116 0x159c29c875d017a 0x131c14787930ad6 0x2bc06880bf14ca) (w 0x344147879317f2 0x2be07c861a811b 0x2f6036811502a5 0x2f2a05fc04f044d)) (q (w 0x1eec23380d1809a 0x11aa11bc1a50886 0x27443128259872e 0xf1e24d8a54851f) (w 0xdf61be8a3108b1 0x14e612786690b61 0x158c50d821f1225 0x20c41ca8a268acf)))) (q (q (q (w 0x15ae200860a8ad3 0x186c29c85690d2d 0x15aa2b4c4430012 0x1b405f468d87fe) (w 0x2fe4e8862508d6 0x181229cc5650a71 0x126c50546d1896e 0x21041c883d7149e)) (q (w 0x3d422189f106f2 0x12cc34b43d787fe 0x119c5c584ef07f2 0xefa259c44309e2) (w 0x30741df4709899e 0x15f430147498c4a 0xb3c194860e8afb 0xa14101475d8b62))) (q (q (w 0x1d223b6c2250452 0x2429c857b0ad6 0x44408a8bf501ea 0xb7c22187bb08ce) (w 0x139c2b38c328f03 0x11ac0a8807907fe 0x2b342b481111842 0x263c3c082df08b6)) (q (w 0x110c283837d0386 0x3bc26785688acf 0x263c0e1837d0ace 0x1e0416f84430a0e) (w 0x1e4e1ff866c8acf 0x11ac3d2c04f0449 0x1db2036c11500da 0x1864235865f0296)))))) (q (q (q (q (q (w 0x3d4221806d07ae 0x144c30047e181de 0x20c615981a28fff 0x274405f822102aa) (w 0x133c26883bf0c9e 0x3d42218457149e 0x1162442c7e101de 0x1f8422188850ffe)) (q (w 0x25743f047ff8af6 0x159e3c0856717ea 0xdac22e895d0a31 0xf5c5fa436b86ca) (w 0x45c3dd844311be 0x110c1b5856707af 0xdfc25b856886d7 0xb7c221845b08ba))) (q (q (w 0x141c08a81110e76 0xd343da85e10e8a 0x235c39c810d0dee 0x17843a2850706fa) (w 0x1bdc1a687b50b66 0x1ce422187bb021a 0x2ab4564437d86d6 0x42455786f7069a)) (q (w 0x131c39c850d1356 0xdf4221845b0962 0x12c4439437d86d6 0x3ac28cc50d1356) (w 0x212c195437d86fa 0x211c56683dd06fe 0x237c1ff845b08ba 0xcae08b87bb0886)))) (q (q (q (w 0x133c59f85170af9 0x13c2d6830f0acf 0x237c1ff874916aa 0xcac07a80ef0886) (w 0x45c3dd873b0e8e 0xcae1b5837d0af6 0x16c40e68247059d 0x1fc32f86590eda)) (q (w 0x274430c8621062a 0xd9c08a8111022e 0x11741c7837b08ce 0x1eec221846705be) (w 0xdae1c7876c848f 0x73411382450405 0x2a9c122c76d16ae 0x186432f86210cb2))) (q (q (w 0xb7c221846706ce 0xcac12380f50296 0x1eec08a8111022e 0xefc332876c848f) (w 0xdf62b1852f0802 0x14e444083fb077d 0x45c1b289d10012 0x20c22b4c4650222)) (q (w 0x8a427383bf0c9e 0x1dac46a87068afb 0x8a415684d10afa 0x15a4012802b1446) (w 0x91c56682df022e 0x11741ee8365017a 0x1e06551844308b6 0x308a2b4c4cf0ad1))))) (q (q (q (w 0x15a422c47e18936 0x45416f84430fc2 0x2431285390dde 0x3d412382df0886) (w 0x1e0408a811701de 0x14e63c0814b15ba 0x2fc3128b5700d9 0x1964122406d8cb6)) (q (w 0x2fe30c86210cbe 0xefc127824912c1 0x153431083d90cfe 0x115c24d870d0722) (w 0x2b94036846b07fe 0x110c16f80f501de 0x133c50e83be8ad3 0x15a422c83770fc3))) (q (q (w 0x2b94036846b07fe 0x110c16f80f501de 0x20c627d879a8ad3 0x212e1128b57044d) (w 0x91c3c085390ad1 0xeac0a942478656 0x5c40ca453988d6 0xa5c02d82650ad3)) (q (w 0x235418c86d7155e 0x1ce437b8853069a 0x175c387810d022e 0x14e422e46d7811a) (w 0x1d0c36b85398886 0x36bc2470656 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(54,67958809740890541419412225864440627204),(68,1121523314164293729),(70,235),(87,14647012061239258005510),(89,113260906135695),(94,391835709247488007),(95,16949685350642450149446969670903054340),(104,21460868502577773818322948),(107,1764772678842775185929809761976324),(110,1842008535035191302),(113,283753167957860360),(114,70730462401132714161070230),(166,3579091732649788776471),(181,17613609726801645310645872814238875652),(187,9224227823600260079763),(192,1013422626436186257),(210,548888),(211,9187491977934352736390),(212,222108194734179),(213,218259904036963),(214,6577414194),(225,55531914207237),(226,454896551270432813),(227,454892702778163205),(228,14646949005897947717636),(229,10773348923201055662084),(230,10773348927599370608644),(241,810742502202318980),(242,1026915284316102788),(243,1026919682631049348),(253,1182075624919913482014584689157125260693569557),(255,262460819745340580137078677510),(256,10847144907794660253702),(257,10847144912193109417990),(266,819750800968704134),(267,1035923583082487942),(268,1035927981531652230),(270,59380540940329),(280,1842010185175023622),(283,3468379727613890043908),(290,48855051561269917769169213553247305732),(291,815243897369600025),(296,1806001728584532012),(300,463918595878076423),(303,9039976579837755703462),(304,1099003665954807976),(305,8523251546600273920150),(319,130306893258900),(324,463901001477644326),(326,30239925592079),(327,1012666085185398941849200246788),(328,3318039),(332,8781695141208258961583),(334,16040706225),(338,67102983763327300746215558),(348,1053944579265675409),(359,14905230450026009223186),(366,434221),(377,12148048020),(382,136901480063109),(392,1810540),(394,224307217989731),(395,184665178586120209),(396,104465886920854),(400,12148121733),(405,815243898309500953),(406,84122707066889),(407,7969961814377993781383),(408,16846110911),(409,9076897086833086128283),(410,73753035317191151713550472),(411,124807321968794),(426,92919001432197),(433,80273342496835),(437,727935039856061095214273593350),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(446,151100326269488195393682426418529642283014),(449,13691822212),(450,15302434948),(460,12027736550504854511622),(465,73753035317191154129739940),(466,126457663250566),(467,126458200121478),(479,15053020595190753755202),(481,923326993851793540),(483,6376087620),(484,932334193106534532),(486,56631426015279),(487,986377388634980484),(488,74357129233564150579642518),(489,119860593524899),(491,3726634152344485699609),(514,712783),(515,1153050159950872721),(520,9076770979996205965462),(530,8412530502476195242009),(541,9076870068535266394151),(542,15034097808),(543,1071984270166769830),(552,119861130453138),(561,8191250689517163823239),(572,1071983720276615337),(573,12950091770787864870978),(575,999917878962077846),(578,1053947327709200543),(596,1008928926440472731),(599,9224385468831423414426),(601,119687567288492761461309472),(604,53331683287072),(641,463904850171043881),(644,213861857525859),(651,55531914371117),(652,99517077815397),(656,1062977070777794724),(659,144296340263207871467024375518977994047492),(666,88859848212345678522023942),(668,47830433710100),(672,9003056068993060806820),(676,1031423831812808851),(678,43985028849689),(687,1744450652739608897723787269685252),(691,17614319710185067032923434926490509367),(692,855786744209129614),(693,6308880455),(694,74357461301979076927676551),(697,269902968825080357342314709038),(698,69823657410009289765150873),(701,827469),(702,144295510043414800307995968981077332336648),(703,73752924623204367514050724),(704,15906668748),(705,15906668716),(706,15906472108),(716,16040706222),(739,113260906021007),(759,9445854496202428293336),(763,8302025743849005637831),(764,140754200363224),(766,16846110906),(771,50581092057133),(778,1751936540138848260),(779,463901000940683289),(780,1769950938648330244),(781,1787965337157812228),(782,9003056068993060470893),(783,1751958533056086060),(784,1823994134176776196),(785,6912868400),(786,1842008532686258180),(787,75264266378685733825486984),(789,3252501),(791,3350805),(792,3186967),(793,25994340200031293565616132),(794,3252503),(796,262470492037476332793191841836),(797,3350807),(798,3219739),(800,6375989296),(801,16644833456),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(811,3285285),(813,3350821),(814,3186983),(816,3252519),(818,3350823),(819,1769972931565568044),(820,14757656497436332810258),(821,1783483730447679532),(822,14352044320389790793794),(823,1819512527466643500),(824,1842030525603495980),(827,14499618272979467206722),(828,14794766178158820032578),(829,262474118076930293647676858374),(832,3350845),(837,3350847),(838,647239),(839,3252551),(840,1472713363241877508),(841,14942340130748496445506),(842,216060880781411),(843,14610298737421724516418),(844,1941645),(845,9187550532977523703905),(846,5839020087),(848,3318111),(849,125906632220841),(851,80273342496875),(852,756685010740740136),(853,1026900988382969956),(854,963850593599782998),(855,819735405523927094),(856,1035908187637710950),(857,684627416702812184),(858,1008886589873487968),(859,810728206269186100),(862,8634116662475879710870),(866,576945348234292206312541716633),(872,745532),(875,815243897369468948),(880,9224493560170953719986),(881,105015575674934),(887,712781),(889,131406002446470),(894,86871217586308),(900,123314344738325600836091970),(902,15053034108739421585474),(904,8523251546599468048471),(906,9187514495383337353363),(908,486444288650321940),(910,1117012568181407864),(911,855784545655709849),(913,609136625549358436973200851078),(915,824251650810216583),(917,4990047236500344315675665480597638),(919,571993285661066193087746924678),(921,968361341327933576),(926,7268841412844082880644),(932,262473816583480273020737601540),(936,8560329705973257527462),(942,122105123766299442291310610),(944,8560329705973257527465),(950,88859811120683203371794438),(953,32989040254996),(955,1107989974488637606),(956,67),(957,1035926876180766772),(959,2150168177918503742550628370685956),(961,126455917699124),(962,6752319063033396625460),(964,1116972980930379896),(969,117571947095157761389420610),(974,32038858757263131509194768),(978,319778115947659271),(981,6174179333),(984,43984559145005),(985,56631157776466),(986,1107989974220185750),(987,6510272574),(988,12148088965),(989,6308945942),(990,827428),(991,32988906012697),(992,32989040255001),(993,56631157776406),(994,104464947404937),(995,131401304367238),(996,1071984270166614182),(997,843838),(998,9187334333253817720985),(999,423386197889835033),(1000,34088551882774),(1001,6174728212),(1002,51683221266458),(1003,84122774044758),(1004,1121531562716496053),(1005,55531511775268),(1006,968378385771675798),(1007,9076811512392851906713),(1008,123313938896445180343844930),(1009,901197),(1010,19949268380100378662846468),(1011,135806062076052),(1012,99516071198856),(1013,1053944579265732770),(1014,30240126828564),(1015,136905574064343),(1016,1153058409375604889),(1017,1153058410180837559),(1018,134152566505619),(1019,99517413531796),(1020,53332488675383),(1021,100616656642183),(1022,84122707058824),(1023,16949705707340848939275955004919455765),(1024,1053947328648847525),(1025,8781695141206178586793),(1026,855784546259771542),(1027,125354527006744),(1028,7248601168),(1029,6913040481),(1030,127554691555464),(1031,8302007728899599098006),(1032,116010759012502),(1033,7248150545),(1034,37387422310425),(1035,118759403757704),(1036,118207768879236),(1037,968374537145335958),(1038,69521167678161807717236870),(1039,1130530513351917630),(1040,1433767),(1041,26391030841369),(1042,8523404687681248616600),(1043,118757524570245),(1044,16376045715),(1045,67707742001203571594543246),(1046,963859941059395735),(1047,45633759518740),(1048,8191345279406277746784),(1049,73753109117679898526843076),(1050,1067480668727222408),(1051,495452589698629654),(1052,310770916827136005),(1053,29140413874201),(1054,32989040255012),(1055,1121496924677243028),(1056,6778749010),(1057,6778789970),(1058,120956212355205),(1059,391843405828882440),(1060,34088551882790),(1061,88255274414892394825711620),(1062,59380406452244),(1063,6778748996),(1064,6778650694),(1065,134152700993684),(1066,92368640614409),(1067,968374535400382488),(1068,105015642619928),(1069,6778429481),(1070,1026919681287856152),(1071,454892702644117542),(1072,616564868735153834017265303702),(1073,756688307060383768),(1074,6510329948),(1075,120407194763404),(1076,6644334612),(1077,1153058410315186357),(1078,486444289657053225),(1079,1153058410180968679),(1080,56631359103058),(1081,827484),(1082,827489),(1083,125354526908440),(1084,125356540272694),(1085,6308945990),(1086,6510313504),(1087,436896997308817433),(1088,43985163067417),(1089,4697825297),(1091,53332622385169),(1092,6778748948),(1093,1941596),(1094,9187541525778134745284),(1095,247715573369208839),(1096,55531847196697),(1097,50581091942420),(1098,1153058410315186405),(1099,6778568712),(1100,843870),(1101,999903583431549078),(1102,8412525984030879195161),(1103,119311374155873),(1104,117658348167263),(1105,38487470710809),(1106,125356405727284),(1107,125356539945014),(1108,6174646341),(1109,22542404493329),(1110,53331817504836),(1111,1099004215442186413),(1112,9999974468),(1113,134152700993700),(1114,1121523316177813670),(1115,136904298913973),(1116,118209782268063),(1117,1765445692438265902),(1118,125356405915700),(1119,12752068753),(1120,120958829715596),(1121,1564782),(1122,1441902),(1123,11812053041),(1124,892977),(1125,6510133256),(1126,53331011903513),(1127,30240126828569),(1128,6510207038),(1129,15302115364),(1130,12282364063),(1132,22542136057876),(1133,1556529),(1134,2150158270771006118244577152778286),(1135,391858252256043033),(1136,50583373783065),(1137,53332152852505),(1138,125358687617110),(1139,454893802491289620),(1140,74357239914028594649227462),(1141,117661570228358),(1142,30240126844950),(1143,8191210145025285537832),(1144,391851654179504153),(1145,47833453846550),(1146,238708374114467845),(1148,454892702174330888),(1149,1441855),(1150,936845491127328910),(1151,120957890101381),(1152,9076811514592278274246),(1153,609138438938087858917432672390),(1154,972895730301067411),(1155,83016819294246),(1156,6778290196),(1157,9003074083391569952837),(1158,9445746370773809004690),(1159,6912786470),(1160,6912925734),(1162,134152566751365),(1163,14765211781),(1165,16040648878),(1166,33551491928950896100589612),(1167,56631157776422),(1168,17180385329),(1169,1153050159749546129),(1170,1076482369484218518),(1171,495452588557656105),(1172,56629546901545),(1173,7382769751),(1174,843843),(1175,7248601136),(1176,9445746394417134698655),(1177,118209782243481),(1178,1153045214363582679),(1180,827452),(1181,9076870067985173766183),(1182,56631627259945),(1183,1564766),(1184,6778552356),(1185,1121523316176986174),(1186,118757524684933),(1187,1121531562716602584),(1188,136904701681880),(1189,12148048025),(1190,4563542024),(1191,4563738641),(1192,1153050158340235409),(1193,1040435979809603759),(1194,463918594066268167),(1195,1837524729771737138),(1196,1126004372998078623),(1197,12147826821),(1198,12147007509),(1199,515036255277526834930227658884),(1201,56630687973398),(1202,12148047893),(1203,9076843046387410083975),(1204,8191210148874180280455),(1205,614092617205154558101236809894),(1206,815232903663099972),(1207,15235195044),(1208,124806717800596),(1209,73752924623199418436657316),(1210,43985028849681),(1211,2097215),(1212,69823657410009289765077124),(1213,1108020211259728038),(1214,1040432131183132807),(1215,8191210148874180280465),(1217,1108016912255041711),(1218,59928753053766),(1219,6912606225),(1220,1040435979809628310),(1221,100615381114950),(1222,999899734335545494),(1224,7248535643),(1225,1116993323170717816),(1226,71939277558301698171330705),(1227,1121520016770392245),(1228,1121500773102297223),(1229,83572548050968),(1230,9076870068535266418886),(1231,100616455315606),(1232,972878135497531540),(1233,125355601207437),(1234,136901480063140),(1235,1121500773102297238),(1236,134152566751385),(1237,1026941673467609236),(1238,32039596730626465721270276),(1239,6510116872),(1240,99512581062724),(1241,14647012062339038109700),(1242,56631627276329),(1243,6510305342),(1244,15053020599039849799746),(1245,876592),(1246,60479918178381),(1247,16711950526),(1248,1126004372998103199),(1249,794656),(1250,51683221233719),(1251,118209647992979),(1252,1116994974048518160),(1253,609136625549358428175966994566),(1254,25994340335139282386731012),(1255,2287643990609495269397),(1256,15089828501747556081668),(1257,6174760980),(1258,34088551628819),(1259,34088551653395),(1260,1107986125593763990),(1261,1108003718115508383),(1262,118209782390943),(1263,490947890224078898),(1264,9999892548),(1265,6510305312),(1266,8191322747111201710215),(1267,1026918033095172228),(1268,26391030824985),(1269,90712930852889),(1270,6913040471),(1271,936845489248206981),(1272,55530706247705),(1273,53881573171255),(1274,792728651904958600),(1275,7969961827575153287318),(1276,876624),(1277,1121530463204868279),(1278,1867843),(1279,2097201),(1280,125358687658070),(1281,6510215200),(1282,876604),(1283,1747430194417139756),(1284,884833),(1286,136354743648348),(1287,9150553421901131186296),(1288,401455),(1289,794691),(1290,7248584796),(1291,486444287844851717),(1292,548905),(1293,7181475876),(1294,876636),(1295,6778749015),(1296,56631425687559),(1297,22542136057861),(1298,59380540940324),(1300,56631426277455),(1301,59380540940356),(1302,876638),(1303,8523427204028507168902),(1305,15053020599040051101762),(1306,55529900974116),(1307,108312969494662),(1308,454914694219014180),(1309,56631627497522),(1310,247720521641435143),(1311,184668476852469765),(1312,1026940575633997924),(1313,118757524660360),(1314,74357424264358147099312296),(1316,999917878962077719),(1317,74356870862035935812698271),(1318,972895723387936791),(1319,7181475908),(1320,6174679117),(1321,981902380337037398),(1322,6174761028),(1323,14942340134597927993410),(1324,14610298741271156064322),(1325,13355221000),(1326,16376045731),(1327,12147531868),(1328,609136625549340423124380074134),(1329,12147531873),(1331,120960037585041),(1332,16040730798),(1333,15053002578593220976646),(1334,9076798002144061571143),(1335,144296838723706290810476723457673614475268),(1336,56631426162767),(1337,55531511422981),(1338,1153058410180829337),(1339,100616454529047),(1340,6913040432),(1341,17181368479),(1342,972895729294188692),(1343,126457663250569),(1345,74357129233564152391721113),(1346,131404995559591),(1347,972877035583185029),(1348,118757524643973),(1349,120956547858565),(1350,120957890142341),(1351,7969961814377993674887),(1352,122602056810576),(1353,1153058410180968631),(1354,972864940955205767),(1355,6913015887),(1356,463901001544704022),(1357,118757524668551),(1358,51682885427225),(1359,9113515823514512384134),(1360,756688860038086696),(1361,22541666271252),(1362,9003074085041173471396),(1363,6912983127),(1365,1121526065091354820),(1367,815243901531111464),(1368,9187519006128649724039),(1369,13691822229),(1370,1121527164602982497),(1371,1153058410180960485),(1372,770127),(1373,10810269458237556883522),(1374,6778798116),(1375,6913040420),(1376,1053946778892910737),(1377,105015642751016),(1378,4563607569),(1379,9003065055298708742321),(1381,125906229543045),(1382,6376087572),(1383,391843406902665236),(1384,56630687506451),(1385,548917),(1386,1153050159615271060),(1387,33539064520742),(1388,1121520017173348568),(1389,118758598451333),(1391,9445854485756463775897),(1392,2190762707686417882119095995187244),(1393,125906229469332),(1395,8560081976655523029127),(1396,1319612968828518444),(1397,884827),(1398,1031423831812767891),(1399,8523368657784919343254),(1400,9445746397715736682641),(1401,1121520012542263444),(1402,761192459732680849),(1403,136901345820820),(1404,136904768757913),(1405,53881573138485),(1406,9076798002144061571207),(1407,8191327264457945718919),(1408,74357498236005669179801735),(1409,6913007664),(1410,2150158270771006118243477641109550),(1411,8191210140077684539527),(1412,1053939081371992223),(1413,6644531220),(1414,9003056070092773687460),(1416,1013431976446263501),(1417,9076798003793396162695),(1418,9187586568371612352681),(1419,1884227),(1420,118759403757718),(1421,1062977070777794597),(1422,120958427021465),(1423,9076798003793396162710),(1424,84122706968597),(1425,7932955736241568268438),(1426,126457663250599),(1427,1040432131183288470),(1428,1031424932129833108),(1429,47832447107091),(1430,14647174191377277050886),(1431,810740302977540228),(1432,1031424932129874068),(1433,423386197419933718),(1435,1040435979809603750),(1436,16577372324),(1437,9999999067),(1438,671821),(1439,262470492037476332793527459884),(1440,604186074354943536044875022504),(1441,1040457421293019305),(1442,9187577552925013500073),(1443,794684),(1444,981897982155882520),(1445,792726454291046533),(1446,6174449709),(1447,19949194593122984313012228),(1448,9150593984534481649812),(1449,8302034750497363517593),(1450,391858251249369095),(1452,15906414724),(1453,972895729159970963),(1454,6510272534),(1455,6912925718),(1456,1826919),(1457,6913007703),(1458,6510272532),(1459,134152700993689),(1460,125906363785369),(1461,423386197419933721),(1462,794718),(1463,1826913),(1464,972870438513442949),(1465,6778388497),(1466,163424407639697964630605348868),(1467,26296571794562482562048004),(1468,32947139645559330348105734),(1469,5369094183),(1470,84023517582450822507331602),(1471,999917878961823879),(1472,999917878961578119),(1474,262472003526792244406432153644),(1475,32989308690457),(1476,8634089656273022886021),(1477,53332622811168),(1478,9150274193225535225976),(1479,1121524411662123108),(1480,1116976830227726456),(1481,252559716987521837668862312452),(1482,262463237744553761983627837444),(1483,74357719601440899416244374),(1484,9076870067985376010409),(1485,8412679160296561352741),(1486,6494015113553259995281),(1487,247607956756593339174915981316),(1488,7382769712),(1489,1008926177124515936),(1490,262470492037476332790507159556),(1491,50581091950613),(1492,495452587550883862),(1493,56628540252207),(1494,999917878961954963),(1495,454892702778335252),(1496,1044931881915957381),(1497,8191327264454321799303),(1498,968389931113570457),(1499,549710667369995814319500083332),(1500,2028404386586195586886435954900998),(1501,34088551882799),(1502,32039965665502442019020853),(1503,7382859855),(1504,884815),(1505,486444290596642869),(1506,5839142991),(1507,30226798337544528532512789),(1508,8560329705974398263431),(1509,19949194593124084025966596),(1510,1067476821644869837),(1511,262470492037444807593115566084),(1512,1351781),(1513,9076901588234025877654),(1514,391847256133115929),(1516,454914143456403476),(1517,1564775),(1518,4990062091780815668180820811907206),(1519,463924092698230823),(1520,117661570228361),(1521,9076870068535266394247),(1522,1035925232752582793),(1523,972861642219069575),(1524,6778667028),(1525,55530840563737),(1526,269902968419197943425664499758),(1527,29138736037896),(1528,83016684871688),(1529,216195324652494865),(1530,6778707988),(1531,7382859873),(1533,2089330846582459044890558647549956),(1534,6778789975),(1535,123159866179671),(1536,126457663250575),(1537,7248584802),(1538,56630687752233),(1539,1826926),(1540,972895726207033454),(1541,69521425910060841983795350),(1542,2150098843603716468584700197396484),(1543,53332622925904),(1544,247715573369307155),(1546,269902968419197943425664540727),(1547,32989308690468),(1548,6913007695),(1549,745540),(1550,827483),(1551,13745371897864),(1553,123314344738327250707513410),(1554,53331481591816),(1555,119988322814685248619708420),(1556,222657547345936),(1557,32040076255883895471611920),(1558,77),(1560,7382630445),(1562,14647106646730057334788),(1563,7382474811),(1564,6375989316),(1567,53881573138451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696131,get4 s2696131 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696131 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119c1c783150eb9 0x1cec31082df0886 0xed41fd87088ebb 0x1cec3a384571152) (w 0x27443ae84650766 0x1cec08b81150296 0x1b5c07780f50656 0xe443124709848e)) (q (w 0x18943f0475d877e 0x3d439d84570722 0x110c23583ff01de 0x91c36b87090f76) (w 0x5bc0f086a88f03 0x2d5416186f705f6 0x60c1df86250086 0x1e0422c84b10936))) (q (q (w 0x3bc07a87470e76 0x1eec221846b07fe 0x3ac42987390e12 0xcac3a185d70dae) (w 0xbee1bb8247848e 0x91c17d84bf08b1 0x17fc17842478886 0xcae2b583be85f7)) (q (w 0x12dc1c48a2d0efd 0xd9c22d845d07ba 0xcaa2b5c44308ce 0xcae3ad8367096e) (w 0x183c19282930689 0x1c2630286d78c16 0x1f862bd87818656 0x914442c52f0c15)))) (q (q (q (w 0x3dc0a587e11096 0x197c34186590ad6 0x45c4e886190c42 0xd9c3dd81150222) (w 0x1db22b5c44308ce 0x1994297c60b0a5e 0x89422184670656 0x28b420086388657)) (q (w 0xcec3f0c3670c16 0xcac41d82f1058e 0x8941148285096e 0x116c22e83dd0056) (w 0x4542b580f500e6 0x110c3dd8467022e 0x20c41df432b848e 0x220424a841f07f6))) (q (q (w 0x51c230846513a2 0x2b3429c8365098e 0x116c22e83dd0962 0x15ae19585e50886) (w 0x308a167c621059d 0x1d6c3a789d1099e 0xefc14787fe9063 0x20c423583ff099e)) (q (w 0x3bc22183d70af6 0xa3e07b875b0e9e 0x133c26886ef077d 0x1d6c147806d07af) (w 0x15ac07b80ef0e9e 0x1b619582470886 0x143ad84d10af9 0xf741958a23159a))))) (q (q (q (q (w 0x3d422e802b08b6 0x1b403982470886 0x197c298876c851f 0xa1431c86670806) (w 0x1ea22b5c2250452 0x1c1c298834d04c6 0x9ac2b585630ed6 0xbc416185ad058e)) (q (w 0x8a40f4828f1076 0xac0868465044a 0x2b34423815307ba 0x3d4039845b08ba) (w 0xcac03680050002 0x12ec22d40058886 0x1d6c0a484b280db 0x4545b280f50c36))) (q (q (w 0x110c23383670222 0xe241df42638f76 0x1b2147c36713a2 0x132c221826301ee) (w 0xa3a002c247000a 0x98e1ee8747096e 0x182c30782930fc1 0xb1c25b833b051f)) (q (w 0x98c015883b05e2 0x11741ee87bb08ce 0x110c39b80f708b6 0x2fd2131c005048e) (w 0x16c191432b81ee 0x1d140b785e10d52 0x20ec16185ad0a6a 0x19944e8801f0056)))) (q (q (q (w 0x1ce408a810d0e76 0x67461186f7022e 0x1ce437b834d0332 0x14e4086811708ca) (w 0x1cec13184c7159a 0x116c22e83dd0e8e 0x110c002873701ee 0xa4c46e4247848e)) (q (w 0x12ce165866e84c7 0xc522bec1051355 0xc1442547e18cb6 0x199412247ff8b62) (w 0x20c628483150ca2 0x35605f80d50b62 0x1ffe18a86590ffd 0x235e1bd83891749))) (q (q (w 0x134221837b01a9 0x110c2338aa70756 0x18843ff40d58f76 0xeac221837b0c4a) (w 0x3540268119071e 0x6943dd844308ce 0x2fd4221845d048e 0xe540f7863881ab)) (q (w 0x1ffe596866a872b 0xc7246ec2130a95 0x6c413248f7927e 0xc7418f83470696) (w 0x8451f4913811a 0x8401382289233 0x25862b285b0926f 0x182a4c0c5d710a5)))))) (q (q (q (q (q (w 0x69425f84b706fa 0x840138225009a 0x119c16f80d5046e 0xdf612387bb0886) (w 0x8941be83070c1d 0x91c11b8021004e 0x8de16f87bb01aa 0x1164233802901a1)) (q (w 0x91c0d284430f76 0x34611b82df01aa 0xbc211bc0f916e9 0x1f921bec1b904d6) (w 0x110c233804d034a 0xd04307498f8f76 0x7040dc85271417 0x13416281190fda))) (q (q (w 0x289e22187bb08ce 0x110c1bc8bc70b61 0xa41bc80be9463 0x291e0d28bca947f) (w 0x289e3f681bf144d 0xdaa532ca7b0e05 0x6e4293436b8756 0x2fa540c1c1058a)) (q (w 0x8941c780270e92 0x57c18c806703d2 0x2fe075875b0e9a 0x246431287490629) (w 0xc1c18185b10a56 0x2cf419f8401017e 0x1d6c067860f0c16 0x91c0d280d50dba)))) (q (q (q (w 0x119c026810d01a2 0xa3a05fc7bb0886 0xb2417584b70672 0x116c22e83dd08ce) (w 0x198429740d18886 0xb1c142837d0cd6 0x9417682250452 0x1eec233804d037e)) (q (w 0x34206ac44308ba 0x263c16482ed0372 0x69411b8a2d01aa 0x1eec2218467009a) (w 0xcec1a1866a81a3 0x28c03240d58c1e 0x2a0406a82e8846f 0x289c07c861b1416))) (q (q (w 0x28b406882c50232 0x1eec233804d017e 0x2fe12381a50886 0x19ac1ca86610ed9) (w 0xc9430740d1844a 0xa3e34981a881ab 0x16c41bec389071e 0x16c2297c3dd072b)) (q (w 0xabc33547498352 0x12dc34b498f8562 0xce460b4a27897e 0x92c51d8202954f) (w 0xe3c1d58a3e8407 0x3e40df87ec9477 0x2aa602d8216947f 0x2ab61bb839111ad))))) (q (q (q (q (w 0x8923d2c0490f49 0x1e94235804b008a 0xf7e1ef85a88f4b 0x2b262928037165d) (w 0xf7e4dc83df077d 0x2b760d981b10635 0xdfc38682c90c49 0x116c22e871905da)) (q (w 0xffc06b47198382 0x1c641bf82c915cb 0x694221845d05da 0x46406c47198382) (w 0x158c1a2860c961f 0x235c06b4b2d849a 0xb1c0048687165a 0x35e0d284430592))) (q (q (w 0x6ac0f7891d0a6d 0xed2343c6970c72 0x87e18a8537043e 0x14bc2d884d10d0d) (w 0xbb417581b90672 0x116c25f80d712c2 0x110c0d2845d159a 0x235e157822681af)) (q (w 0x7b631c807103da 0xb1c1708a0509a2 0xb863d281b9034a 0xfec48ec0450769) (w 0x14bc0f68b2d88d6 0xb844b082eb0672 0x12fc06b87a50372 0x69422e8acd08b6)))) (q (q (q (w 0x158c46240d78886 0x7b4068856a83db 0xb1c19d82ad050a 0xbc411282290b5a) (w 0x40df802505da 0x117456684bf01ae 0x34622181a508b6 0x197c3f2836b08d5)) (q (w 0x110c17287a50c32 0x35e0d280f101f2 0x1e9430d8ae5144d 0x69407880f90886) (w 0x35c22c8a0503db 0x34422182e505c6 0xb8606e83d681af 0x110c06b8961034a))) (q (q (w 0x2e9c3d242e581a2 0x344221845705ca 0x11aa172c247017e 0x18dc1b5c3ff023a) (w 0x110c06e8009077e 0x2607880f9034a 0x6ac0fa8397121d 0x25840d28a270b62)) (q (w 0x12fc00484d10886 0x258417284590936 0x2fc12380d101ae 0x7b442040d18886) (w 0x70450d87a50e32 0x2fc123844301a2 0x100c312821e81a3 0x11ac343811907f6))))))) (q (q (q (q (q (q (w 0x6e419c852f0b62 0x1fb456682eb097e 0x258451f845b08ba 0xb8422182c516aa) (w 0x258405f8247034a 0x34422182c516aa 0x217c143884881af 0xcec310866f03d6)) (q (w 0x1fb417480f10672 0x25845aa80d70382 0x110c06882c5147e 0x912068c247034a) (w 0x35e23589630756 0x2cb20f6c5890e91 0x12c235421f87fe 0xe44122c0711096))) (q (q (w 0x410f86930cb2 0xb8602d8a9e850f 0x33c32c866301ad 0x1f9451d846a81af) (w 0xb9601481a50886 0xddc143869301ae 0x35e0d284430052 0xb3c59481b70f49)) (q (w 0x93c4b087a301a6 0x2752167c0eb034a 0x30fc11843978232 0x892118c4430352) (w 0x2cac312802b004a 0x14bc0f982308a5f 0x14be0f886248463 0x1212132c08d04c9)))) (q (q (q (w 0x23435e4485811a 0x189e04686268ad7 0x39231bc08d1065 0x23440040e5811a) (w 0x1af604689508d0f 0x248a008c08d0021 0x23415c4719811a 0x5e04680168573)) (q (w 0x2b0200dc08d0035 0x23456a4749811a 0x20ce0468ac69003 0x1faa203c08d080d) (w 0x2345c447eb811a 0x23160468b0890bf 0xec2046c08d10c1 0x246407d43d987b2))) (q (q (w 0x9c40e648619656 0x16c41938668839b 0x73432886570a12 0x287406b89910da2) (w 0x1c0148457000a 0x2fc068821f0f4a 0x20c20e6c4430436 0x34c23585b10756)) (q (w 0x1422182e5019e 0x734014821b01a2 0x69406787e4839b 0x1d6c167876a843f) (w 0x195c1ff8244859f 0xb3c314862d0cda 0x694003800101f6 0x11ac0698394848b))))) (q (q (q (q (w 0x87e0d2821f169e 0x198c33b829106d5 0x84013876d0cbe 0x9140d2821f0006) (w 0x1e8c4c0876a843f 0x12fc075821f0eb6 0x110c0e684590936 0x86c05f800501a2)) (q (w 0x87e1c8846a839b 0xa4622182458236 0x2cfa167c62507ad 0x133c302860104e6) (w 0xffc1488b4f072e 0x2fc2218b7708d6 0x86c00281a501a2 0x28740148457039a))) (q (q (w 0x2e12148c37708ae 0x2d3c16589370562 0x7c40f58c3f0b62 0x289c31788610356) (w 0x34422183d7097e 0x86c05f8005034a 0x110c0e6829108b2 0x73610d80bf09a2)) (q (w 0xb0c148c5d71351 0x1bb43ad89610f46 0x1422181cd05cb 0x1aba0e6c21b01a2) (w 0xae4160829b160e 0xb4c16a81dd03c2 0x1bec4d482f306b2 0x29743e5833f16ce)))) (q (q (q (w 0x1ba21b5c57d0bae 0x18b61b586df1302 0x57c033877b0765 0x1b743a686f90256) (w 0x35c22c84b10c5a 0x1422184cf09a2 0x86c05f84c701a2 0x35e0e6852901d6)) (q (w 0x2cac4aa8919059d 0x69405f80d703e6 0xb940e6821b000a 0x86c06880050886) (w 0x73600886b681af 0xc6418e82e10339 0xb86168812b069a 0x16c43b581ab144d))) (q (q (w 0x26a41b588530586 0x12c42be85d7020a 0x7a409d831886d7 0x4040db82230d66) (w 0x2b2c42988b3055a 0xb442eb834d11aa 0xdac36f86e90daa 0x2a2a1b5c1a50436)) (q (w 0x99435b835904ee 0xa840b8816f00b6 0xc640cc819d0362 0x1d3437c812b069a) (w 0xdae258836b0dba 0xf5c34982870461 0x140d280d10886 0x86c05f84d1099e)))))) (q (q (q (q (q (w 0x11741b582e5097e 0x34400284430fa6 0x2fc26880d7098e 0x34c2d840d78436) (w 0x1804317850f01f6 0x110c22c837f07ae 0x140d280d1017e 0x8c63e980d70436)) (q (w 0xa1e373857d0ea9 0xb9611383ad0b51 0xb94110859f076d 0xcf419282030c1a) (w 0x24e42ff851b037a 0x1c06780d308d6 0x70c283876c800f 0x3ec0008021004e))) (q (q (w 0x19943178681000e 0x2fc0d2844307ae 0x86c00280d101ae 0x281a003c23108ae) (w 0x1c5f440d38c3e 0x286a003c0d70886 0x1d6c08282f3036e 0x1400382038dda)) (q (w 0x1e06b821b01a2 0xde459f81bd1469 0x4641cb846b07fe 0x15ec00281a50886) (w 0x2fc24d80d7000e 0x1e9416742218436 0x1405f81a50886 0xdfc11882210436)))) (q (q (q (w 0x69416742e581ae 0x88410d8005017e 0xb3e06b837f0462 0x11ac18783ff0acd) (w 0x1444167811b03e2 0x140d2844305ca 0x2fc06b80070af6 0x35c4a082cf8436)) (q (w 0x11ac3c9862885cb 0xb940138b7701f6 0x126c11082cf08ba 0x34405f84430462) (w 0x15ec10d8005034a 0x1410180d7000e 0x1606b821b01a2 0x1b6a003c379149d))) (q (q (w 0x116a05fc005048e 0xb145aa40d181ee 0x6c00b81cc81af 0x1ae03583b4839b) (w 0x1214101c7eb06b1 0x4400d86a88443 0x91e0e982428463 0xd841ad83470fd5)) (q (w 0xb962d987e6859f 0xdae3a680f70dbd 0x102288ca210a69 0x19c418a40418126) (w 0x159e2a98b0c8a6b 0x1d52314c52d0401 0x14da316c6e701ee 0xb0c2d8462f8516))))) (q (q (q (q (w 0x6cc0d782f88caf 0x1d5c07b86e88cd3 0x175c0eb85668d03 0x6c4416831e8acf) (w 0x3f408186b48edb 0x1e9608b85388f27 0x72a3f2c17104c9 0x185428982710ca2)) (q (w 0x2054178802b0c06 0x1407b81150222 0x18a631485b08fcf 0x20562eb81d71165) (w 0xbcc17281cf1225 0xd4c1a88264905b 0x20c61ee845c86a3 0x2562101c1710405))) (q (q (w 0x28c36048618b76 0x248e0b78182921f 0x22c042816f0d6d 0x8c24a8c15f0306) (w 0xd1c1324231802e 0x16362c685a692ab 0xe5c4eac28b0401 0xdf432b43979656)) (q (w 0x12c42be85190522 0x258c1cb8aad08b2 0x91426780eb08d6 0x131c37b82e10e72) (w 0x19943778443017e 0x195e002873b07ae 0x19c503c37b0765 0x1194067815f0c4a)))) (q (q (q (w 0x1cec1eb8657021a 0xb8439c824501d6 0x1405f84c70dee 0x14641be46578886) (w 0x271418184b70b62 0xe3c3a289890e72 0x1eec233833f021a 0x3ac32b86ef0c1e)) (q (w 0xc0e00284430e76 0x189408c8963072d 0xb843318739048a 0x133c37b8693077e) (w 0x1d0a170c73b098e 0x110c22e837916d2 0x46425b8aac872f 0x1eec23383970e72))) (q (q (w 0x116c1ee837b05c2 0x1cdc5e2830308ba 0x14221873b017e 0x27441fc83be85c3) (w 0x3d427889e31716 0xc0e1b384cb0292 0x25b21cbc1191559 0x1ba42b8887308ae)) (q (w 0x3ac36f8b310caf 0x25b61058b368cc7 0x134426783670eb9 0x198c07a80ef0dde) (w 0x27441eb475d85c2 0x1d742358779138b 0xb84221866301ea 0x3ac57186568cc7)))))))) (q (q (q (q (q (q (q (w 0x3d412286248caf 0xb84221865701de 0x198e331869d07ae 0x1a7637d86e30405) (w 0x1d760b887eb11a9 0x1d744f1c3790e05 0x60c0d781cf0d3a 0x12c41708ae305e6)) (q (w 0x1d76221845d08b6 0x1660cd80590331 0x1bec38b869d0dc6 0xe7c5f0823a8d3b) (w 0x1b8e2c3820d0a9e 0xcfc3e5860d0ed2 0xaec4b78b3906b2 0x1184357869d039e))) (q (q (w 0x25b4358469d898e 0x235435582ad14f2 0x205416887fb069a 0x42434e881513c6) (w 0x11743ae82e10202 0x88234ec6630886 0xbcc0e7822182e2 0x121402c475d8306)) (q (w 0x1b8c37540598442 0x25bc59c87cb0c1a 0x99c0e782bb167e 0x1d7408086b300b2) (w 0x1e9436c86d50f72 0x131c17084610d3a 0xd9437784d1099e 0x198c22d84b108ba)))) (q (q (q (w 0x8840c142678886 0x271410f86248cc7 0xf5c22180ef01ea 0x87e13386dd0e9e) (w 0x1a761ac82bb0cc5 0x66401a80db0d6d 0x1a7415d8221030a 0x1d343fd834d06b2)) (q (w 0x87c22d87a50962 0x99c38986dd0df2 0x87e26382e10886 0xd641f882bf0141) (w 0x884242866302fe 0xc341a1862884cf 0x289c38446298616 0x195c07a861b0d0a))) (q (q (w 0x1eec0268367019e 0x110c233860b0802 0x1b8c54e86568dc7 0x6a232bc2e1043e) (w 0xca44ef85b10a56 0x14ae30580d50c06 0x182c200836504c5 0x14ac1cb844308ce)) (q (w 0x182c1b284010d26 0x12fc25b845d08ce 0x110c30787d30f76 0xe5e10f865704c7) (w 0x186c23386850f01 0x1eec08a89d10dde 0x3d454e874f0886 0xe5c13186dd01de))))) (q (q (q (q (w 0x2dcc00e4115843e 0x57c09181290d56 0x231415682bf0466 0xbcc0ea81cf15c6) (w 0xbcc57181b711a6 0x87c0d782f2843f 0x87e08a82e1020a 0x8ce042812902bd)) (q (w 0x57c102820b17c9 0xd34095871f06b2 0x12c447f8662840b 0xb342d8837d1082) (w 0x11ac35b801f0c4a 0x51c0d2810d0246 0x1d3412282330e26 0x25421bec443040a))) (q (q (w 0x186c1bd84590962 0x57c04586b7019a 0x8143a6824506fa 0x8cc0a381a50886) (w 0x6941eb86ef0d2e 0x1be426884cf028e 0x33610f811505c2 0xd6c1b082bb0909)) (q (w 0xe5e1ca846a86fb 0xde43128119059a 0x10c3fd874d06f6 0x117408180fd0d6e) (w 0x33407583d70dde 0x110c267821f0df2 0x4540a381a505c2 0x195e1a58954819b)))) (q (q (q (w 0xd643e28239087d 0x183c305833f0b0e 0x57c23383870ef6 0x33422187bb021a) (w 0x45610f82e1022a 0x33408a80eb04c5 0x117401083b2819b 0xdec5e7402186f6)) (q (w 0x3bc07a8624822b 0x8e62c8860c843f 0xe4423580450765 0x110c25b839484c7) (w 0x246c5cc42e186ce 0x221cac5e11686 0x98c22e80f7097e 0x116426780cd0886))) (q (q (w 0xcb41db40098886 0xd4444d826484c7 0x1a161018198865b 0x267c0cc81b10405) (w 0x1b8e263812b069a 0x258c1c38b430e09 0xb0c593470988d6 0x1c7e0d487050b62)) (q (w 0x1c2408684651316 0x1a4c22183790e06 0xd9426884cf07ba 0x7ea371c0090dc6) (w 0x1bbc30081fb8a1e 0xb8c19d83390b62 0x33422186050fa6 0x134400486e306ca)))))) (q (q (q (q (q (w 0xb2417046e3899e 0xb861bc8365155a 0x57c491808b0d5d 0xa145c247098466) (w 0xce42ff85a50a6e 0x16c417781ed0352 0x1abc02181150592 0x72c384810301fa)) (q (w 0xb84235810d05ba 0x1bec002837b06f2 0x133c26886ef0d26 0x3341b283d70cb6) (w 0x115c25886e30886 0x7ec2d842858012 0x18045a682e30672 0xa140fdc6050fa6))) (q (q (w 0x133c06684430dde 0xa16004836509a2 0x271436c834d0d09 0xdec170846b021a) (w 0x110c37784cf098e 0x16442d242e386ca 0x2414282e285df 0x18bc5c242e3819a)) (q (w 0x1c7c19c87cb0b12 0x43423287e705ba 0xb8c36a832b0a72 0x1bbc3498443050a) (w 0xd9422b84cf09a2 0x133c0fd80cd0012 0x1bbc004836509a2 0xbba171c443019a)))) (q (q (q (w 0x17fc33783d79422 0x14e43f3833b0672 0xdac06883dd0d26 0x110c14282e30dbe) (w 0x134426780cd05be 0x992068c00906ca 0x5c40b786a9151a 0xc640ce819900b6)) (q (w 0x1c3c258898d069a 0x1bbc0fd87390256 0x133c26380cd0886 0x1bdc004836509a2) (w 0x2600280d1017e 0x3c407c861b144d 0xd1205fc45d08b2 0x19dc34986830a56))) (q (q (w 0x2fc14986ef096e 0x119c026860b0802 0x2e52068c44315a6 0x2d3406a80f101f2) (w 0xa4c068860508b6 0x1eec233860b009a 0x334221860f15a6 0x79c11e40098012)) (q (w 0x12dc17040d19762 0x110c5e286ef017e 0xa1613781ca83f7 0x712170c33f11b5) (w 0x1c342d883151786 0x199414583410cce 0x18a4186830b0cbe 0xb142218465071e))))) (q (q (q (q (w 0xefa0e2c4d10ef2 0x464312811507b2 0x140e2846b0042 0x243bc844301ae) (w 0x1626884cf019a 0x110c06b81fb10f5 0x140048779019a 0x133c2688114800b)) (q (w 0x3c43bc80d708b2 0x24221800508b6 0x28c443d4021819a 0x1422c845b0042) (w 0x3343bc8443058a 0x236c4dd40058012 0x262b1860d067e 0x14cc3d44005800a))) (q (q (w 0x15942b181e90416 0x1c4c41f87348043 0xb4457b40cd835e 0x4ec09a878881af) (w 0xb941a887b4826b 0x35c09a82f3039e 0x1c8c2a541c58f72 0x151a171c55503f7)) (q (w 0x2b6c3c242e59236 0x4ac37c4401891e 0x11ae153891a88cb 0x110c3dd830308cd) (w 0x3ac0e2870a8607 0x3ac06680eb01ae 0x14ae30882ce838b 0x2bca314c4cb0eaa)))) (q (q (q (w 0x21c43ac44018802 0x22c35b82d9164e 0x10043aa846502be 0x34a200c4430e4e) (w 0x18be149846584e6 0x1b7429583030ea9 0x1d7c07586290802 0x1407580cd038a)) (q (w 0x71609a870a819b 0xc6c1058abf0d61 0x177409d83510d56 0x1ee40e24303836e) (w 0xb4441641c5800a 0x18a60e786568803 0x82418f83191672 0x71420081010f12))) (q (q (w 0xb4400287350f72 0x26641818142838b 0x73c16884610cae 0x40408289a5102a) (w 0x18a44d241438212 0x35c52e8143134e 0x1d8206bc1c50baa 0xc642aa87c908d6)) (q (w 0x50e2ee831f0b9a 0x110c295806d0ea9 0x33406b875f0e26 0x155443740cd800a) (w 0x71603d86d281af 0x82609181290f11 0x99e3dc87f704cd 0x99c181c0eb17e9))))))) (q (q (q (q (q (q (w 0x1438580050e6a 0x10d421b871c8803 0x5d60ba82648c53 0x1c2a32dc4dd0e39) (w 0x22c3c44665800a 0x414341c23302be 0x12dc1cb46858a92 0xb0c3e98443097e)) (q (w 0x175c17982f501d6 0x1de400287a703ae 0x1a1437843978802 0xe5c08681170e16) (w 0x10043d380cd0ede 0xb0c17a4397800a 0x48c35744018616 0x1b8e0428a948d0b))) (q (q (w 0x1fe2377cbd11295 0x2b8c3b347098976 0x48c381471f820a 0x41457187238d56) (w 0x123c5798a9b15b6 0x22c3134727820a 0x152411989710d6a 0x4143cb870103ae)) (q (w 0x33438f87270e12 0x1e5a2a4c6ef072e 0x2d6428f46ef8e12 0x1c9e2c385468e3f) (w 0x237a3aec30305e5 0x1e843748781871e 0x334221875d0ece 0x7a411f475d8a92)))) (q (q (q (w 0x1e96308886e8f0b 0x17543ae87c58aaa 0x2d8c3b4475d872e 0x1e043cc47e78eca) (w 0x1f9c22187090dce 0x1d7424985f50aaa 0xe5c2ea80cd08c2 0x1d765e88b390a92)) (q (w 0x258c5c787a50f41 0x1ba408b85d50886 0xe5c066875d0ece 0x45c5af47818a92) (w 0x1bbe37787668f4b 0x1d7606687810eba 0x2d723c0c5d91629 0xf45ac47f7822e))) (q (q (w 0x21aa3fcc5230a3e 0x2b8c3fc85bf0c22 0x20b60eb85570baa 0x16fc2e187f905f1) (w 0x17d44168492907f 0x1d742ab81d7107e 0x15241cb85d508c2 0xb4c0e78264872f)) (q (w 0x2fb22a4c2f705e6 0x48c35b475d8aee 0x123c56d8af30466 0x110c3aa86f913c2) (w 0x1c2445280050ebe 0xe5c066874d0dba 0x21be4b18758905b 0x12141ad487b8aaa))))) (q (q (q (q (w 0x1844469c2bb1137 0x237e37c87130486 0x9d4171800b03cd 0x1d6430883610456) (w 0x45c23088df16be 0x237e3a685b70b66 0x259c171822d06c1 0x118446f861110de)) (q (w 0x1d34416811710f6 0xe5c002875f019a 0x8b62db85b30886 0x6a3c2c1b70f09) (w 0x1d52437c4c10986 0x1d62116c397045a 0x1d3408b8b5f0f8a 0xe5c002875f019a))) (q (q (w 0xe5c4168755045a 0xe5c066874d0e12 0x1f163848754845b 0x20b610385990a89) (w 0x21ee2ec82e311d6 0x1b0446fc2ad130d 0x35c3ac86bd06c2 0x174c38986f90c22)) (q (w 0xe5c002875f045a 0xe5c066874d0f8a 0x8b635e86c0819b 0x1fe21cbc3830c6d) (w 0x54a3e2cae312de 0x161c21f48ff80de 0x1a0c27b892292a3 0x3dc378868382c6)))) (q (q (q (w 0x82c171495581d6 0x2361a8808c85c7 0x2c82342c1290d09 0xa5c10c497180ce) (w 0xc324c5c243047e 0x2e3434149a583d2 0x264c38583550ff6 0x1c024c9c0050f3e)) (q (w 0xd624d3c12b0c22 0x2361a6808d0576 0x269c30887010e4a 0x6340c149939326) (w 0x2b6c27b818d8d3a 0x1c2c10487350206 0x1a76002879f000a 0x133c08c811508b9))) (q (q (w 0x110c44c8b5f09a2 0x16615d8058934f 0x2b9c2a98be90f4d 0x269c3d6820d00b2) (w 0x10c042816509ea 0x255434180fd0f12 0x1dbc385869d06aa 0x33422187350f3e)) (q (w 0x264c0a381a5000a 0x1164258818c86ab 0xcd20c6c44306f2 0x6343cb81d90a16) (w 0x1e643c985eb0bda 0x1c940868b5f15b6 0x4a409186b50116 0xcd61aa86110e02)))))) (q (q (q (q (q (w 0x46408d8115017d 0x22645af84d1099e 0x51c0d286838886 0x18dc1e0887a8d3b) (w 0xdd41bc87970a16 0x8cc03386c9129a 0x1c04230815f15ea 0x21ee066869d0f32)) (q (w 0xcdc0ca805d1601 0x1fac1ab80590442 0x57410682410576 0x17a42f6887b0f26) (w 0x1e6438087250bd6 0xcd430887650d3a 0x166066899306aa 0x5940b180850f25))) (q (q (w 0xd5419a861100b2 0x2d2c16b87ea80b3 0x1eb42f0820b0636 0x886002873516be) (w 0x1e9c5af8a2f0f59 0xd3409a8221031a 0x1cd408684610276 0x1e144674221800a)) (q (w 0xb143d38553061a 0x514005810a866b 0x19c0a9414581b6 0x1eb40a2818d066a) (w 0xb7c110876f16be 0x1bc407b8735021a 0x1c2c00280cd08c2 0x18e2110c059000a)))) (q (q (q (w 0x88219ac4bf096e 0x19c44ab42218c22 0x1f041a083430676 0x110c5af832b17aa) (w 0x251a1aac0cd058a 0x2fd43cb87858aae 0x21ee002879f0bba 0x251e3cb89490f31)) (q (w 0x21ec0a2818d16be 0x18b439284610926 0x1c04002879f05be 0x16411080cd021a) (w 0x1eb45b08198828b 0xd344cf820b0406 0x63600287350e16 0x6343b7811706a9))) (q (q (w 0x184400286f1000a 0xcac2498946831b 0x143cf846116be 0x2343b286e7022e) (w 0x6343cf87250e02 0x3340028059028a 0x5162658b6c80b3 0x10cc279405980b2)) (q (w 0xd5c3bb418d833e 0xd4c19142038fd6 0xd84469870a8443 0xd4e00280590e6a) (w 0x2a4a171c5dd05c5 0x17e21aac5570ba6 0x155c44a44338aaa 0x21ee1be87048eef))))) (q (q (q (q (w 0x12144ac48958e5a 0x1b541b082bb0fd6 0x2be436c85bb0b6a 0x1c02469c0d70aaa) (w 0x2254469872506fa 0x141c2b88c02912b 0x210c1a98059112a 0x2ec40f345078886)) (q (w 0x3341958506912b 0x141e394852a8657 0x1ba2295c3550f2e 0x155c5c787670d3a) (w 0x2be437448d3819a 0x1a743cc49478f2e 0x1baa34ecaf90fce 0x35c34e86df0d06))) (q (q (w 0x69446989470ba6 0x1641a9832b0a56 0x1ca4167452b819a 0x35c3f346838ece) (w 0x1c2434185d306aa 0xcac1a9805909ca 0x25dc185452b8a56 0x1d9c341c2c5022e)) (q (w 0x1b0a283c7970a0e 0x1bec35e836111be 0x35c34187170ed2 0x16428385d306aa) (w 0x334295832b06a6 0x166066852b11c6 0x2542195c1b71075 0x2ba40e54353870e)))) (q (q (q (w 0x141e21783b486ab 0x2a02295c91b1569 0x46c12c4683837e 0x96615682288237) (w 0x116234ec4850331 0x1bcc4e547e786ea 0xc5e0cf83168de7 0x1ca436586bd0e05)) (q (w 0x251e07b8ace91a7 0x4524a8c0f71545 0x2a4132411586ca 0x255e1ba89ae92ab) (w 0x9024bbc2d7166d 0x152a406c80d0fd6 0xd244e042e585ca 0x233c14287c09327))) (q (q (w 0x269e1a68adc850b 0x2e5a3e2c1d70f89 0x27c38e49c18bc2 0x1c760c1818902e6) (w 0x8821a9c1e906a5 0x1c44654221841e 0x27160dc82e89197 0x882422c1031089)) (q (w 0x12ac22842218bc2 0x2e440c440e781ce 0x277e04087888957 0x2b405482a91205) (w 0x1a160958684815b 0x26b22f7c5d30bdd 0x177c530490386d2 0xf462f183d0935b))))))))) (q (q (q (q (q (q (q (q (w 0x1db24f0c2cd161d 0x19a42a4476d8366 0x15d626d85748cd3 0x20fa1b3c3671559) (w 0x15843ae483f8b66 0x15ce2b085728ebb 0x2b23e2c5d70f89 0x7e414440ad8542)) (q (w 0x278e1a0860c8513 0x27821b2c36507bd 0x122c2ba43df8896 0x248e07e89228aeb) (w 0x2de21b2c9bb06c9 0x133c08a49bb8ac2 0x196e26b865a93c3 0xcb250dc2730b49))) (q (q (w 0x6624bfc35112fe 0xf8c1c14a2f82e6 0x16fc2e6831c9463 0x28ee1538394946b) (w 0x1b52527c2c905d9 0x6c418f4a6194f6 0x217c0614a818366 0x67242fc1730316)) (q (w 0x322545c4dd014e 0x2a36053819d0816 0x2a5613882690b51 0x1d820a1c20b0285) (w 0xb8e2aa82e300c2 0x259c10585e10e55 0xdcc1b787608e57 0x28ee51d847892cf)))) (q (q (q (w 0x1db242fc09310bd 0x18f40b6476d934e 0xbaa250c4690942 0x128432f463d858e) (w 0x2e4c100844b07be 0xa2c0378075064a 0x2f5418688470ee6 0xf7e08b8779058a)) (q (w 0x11a41a1844b1725 0x45c3bc87cf1666 0xaac3f2819a8943 0x11b2155c40d0816) (w 0x18418c404f809e 0x2ccc02784a08f9f 0x10c4035404f822e 0x133c224846880d7))) (q (q (w 0xd0c0f588488943 0x269e20b84fa908f 0xe7c2a7841b00c9 0x30e05180c280cb) (w 0x15aa1cfc62103d9 0x13d40ce4a9f8cae 0x242e2b7890a955b 0x119a55fc2c51531)) (q (w 0x12a40ce4ac18b56 0x12a60528a8d032a 0x23c2546c1cf05e9 0x1afa478c1f3071e) (w 0xd0433740c5818a 0x2b2e52e8712958f 0x183256ac1f31751 0x162456a49219242))))) (q (q (q (q (w 0x2b7612b874895ab 0x15aa572c08102bd 0x156a56ec34d15ba 0x6dc29285210a16) (w 0x16a411483750ade 0x25d6159807d12ea 0x6bc0d88b9d0039 0x2ba600c800f002a)) (q (w 0x147257ac3870a6d 0x25da1f1c3e707c6 0x228a1a3c80d068e 0x9a449743e7871e) (w 0xe3c5688bfa84d3 0x20dc183853692ef 0x2c0630f867295a3 0x27e2583c4a50989))) (q (q (w 0x70455e4b09885a 0x3f454786a6961b 0x4cc0b1894502ca 0x2a3e584879b0916) (w 0x2c94587c4150339 0x2a3e547876a962b 0x2c862b285630a65 0x11f2592c13f0e0d)) (q (w 0x1a2c3524b298b72 0x93c1dd84d3068a 0x183451683bd049a 0xc72126c4e50ac6) (w 0x183419f8707027e 0x1e4416885e30ac6 0xd162208486849f 0xeee2b285630a61)))) (q (q (q (w 0x1c1c09f8021133d 0xef607b88d88043 0x1a2e516888109d2 0x1a2c1c3849708fd) (w 0x1c1c09f80210e8e 0x1bb42f28a2d098e 0x934127875b0f36 0x863b58791151e)) (q (w 0x1a2e3ad83bd0e8d 0xd3418e82d70e91 0x1a2c0cf87070d9e 0x1a2e2f18731164a) (w 0x1c1c398813f0119 0x116a046c7af0d16 0x84046468b905e 0x1bb4126879b049e))) (q (q (w 0x863b58791151e 0x1d62046c0f30c35 0x7ac0b5424d9286 0x29c41fd8ac082d7) (w 0x5ac4d9830c849f 0x1a9616280ed01e6 0x852417c5b510c1 0x21862a3854500c6)) (q (w 0x16f62de85c312b1 0x1d5a4a1c37b08b9 0x253a538c8a5109a 0x16cc4bd4a8f86f2) (w 0x2ec4047824092f7 0x28ae1bc8a2a9583 0x25ae1c3858712d5 0x282592c4db0e15)))))) (q (q (q (q (q (w 0xd60c28183006a 0xe92595c4db0df9 0x2bc2596c409002e 0xafc1b04af189b2) (w 0x2ca62d98b28965f 0x1d4a1d3c475074d 0x1f72598c75b019a 0xcec4e247dd869a)) (q (w 0x2cce1378638938b 0x2cd62e185cf08f9 0x2d2e1b7837108f9 0x26f25a6c43112e9) (w 0x1544291442b8856 0x15ac15389c0937b 0xd825a7c253041e 0x20d2419c35b1066))) (q (q (w 0x109439f48358066 0x22942a6873696ab 0x2d662d58be896af 0x13041e94b0d961a) (w 0x6c429588b496bb 0x10dc588452b84b6 0x2d762618b5c96c3 0x6d40d8801503f5)) (q (w 0xf661ee83d883f7 0x157a23dc47b09a5 0x157e16280f101f2 0x186a057c0f1015d) (w 0xec407880f90726 0x13b452b837708be 0x19ac33786711466 0x1b625b3c7310e36)))) (q (q (q (w 0x14da131c42f04c6 0x98a5b4c1fd0726 0x116a5b9c45f01d6 0x4545bac0f1088e) (w 0x18242648b6916e6 0x2dce217873109da 0x3ac3b9826f05d9 0x2d9c5b984b10312)) (q (w 0xd0c00e80a1085e 0x13840ce80a70682 0x54007801904aa 0x28ba5b9c33f058a) (w 0xcfc5b983d309be 0x11141e68638945f 0x1b4398871b0b56 0x1dcc176832504de))) (q (q (w 0x299c00e4b73858a 0x64258845704c6 0x299e0758015001e 0x2c42178a910339) (w 0x540078019003a 0x1e74277425b84b6 0x19da3cec731098e 0x13bc0d086470faa)) (q (w 0xc323eac7310e36 0x18640fe8393123a 0x21f40d084e90c8e 0x1e740cc81690faa) (w 0x299c303825b016a 0xf0419f82c50e36 0xf545b980f901e2 0x1ab436c87d7145e))))) (q (q (q (q (w 0x1bd400a8019001e 0x11fc20a83a48343 0x122c26d819d04b7 0xab41134607802a) (w 0x684392479d86b2 0x1bd4294833f0c0e 0x1f5c00a80190d5a 0xed20d0c6d9001e)) (q (w 0x1c94156842f17be 0x19c294860706b2 0x1c92303c6d902ca 0xe1c1d285f70a0e) (w 0x5f4303819308fe 0x59403380150a52 0x10540cb417d8db2 0x2d9a0c9c47f054a))) (q (q (w 0x136c392842f1416 0xbb41378193098e 0x7e4162817d0ee6 0x1b643eb86f50d5a) (w 0x3c00c8015003a 0x8ec1568b0282fb 0x5f4245815d0e4a 0x1b6435681b1035e)) (q (w 0x5f600a800f0032 0x240c32889f30c3d 0xdec1bb83790396 0x1dcc176826304de) (w 0x1c9421783b50a5a 0x58c0af848b00ce 0xb14398801d02fa 0x1ab438781f903fa)))) (q (q (q (w 0x5400786d90fae 0xafc574417d8032 0x7f42af817d016a 0x68428188490e1e) (w 0x116a0bec6d90e36 0x3ac4a1861b144e 0x46c398871b15e6 0x2d7c08681190886)) (q (w 0x1c9208cc17d0db2 0x1cd40be81190e12 0x11f208cc17d000a 0x29b208dc4ed098e) (w 0x10241d2417d898e 0x68634286fc8327 0x16243e58a77106d 0x141e1a686fc84c7))) (q (q (w 0x14b600a800f0032 0x1abc29681a10631 0x5400780190232 0x1f5a08cc6d90362) (w 0x68600786d9000a 0x1ca4296c5d71595 0x181e3898a630bef 0x181c392848b1631)) (q (w 0x1c4c00286ad0342 0x6400a800f0db2 0x175452e41a18232 0x46438981a10e6a) (w 0x11fa0d0cc190233 0x131c26886ad0fae 0x181e00a800f0032 0x182a342c4d10c15))))))) (q (q (q (q (q (q (w 0x1a14356848b0c0e 0x68439283a50b26 0x1b6400a800f0032 0x46608c83f70a52) (w 0x16140da81af0a81 0x4fc37e41a18a3e 0x6cc00c8b230a83 0x181e0d88015001e)) (q (w 0x6459b8b630d61 0x6c400a800f0366 0x1abc28386070e42 0x141e00a800f0032) (w 0x6d40d782550341 0x95600287888343 0x187a303c8750d55 0x2c0415a46858682))) (q (q (w 0x1aa447881188e6b 0xd041a185728fab 0x2c322b9c60d0b46 0x64303483781ee) (w 0x1d72303c015001e 0x18041a0891d8686 0x1ac43e584c9099a 0x5400780190bbe)) (q (w 0x4541d84a2f8e36 0x1aa41c3844700e2 0x151c2a9854f13e6 0x1cb40d585870eba) (w 0x2cfc3e5860d0472 0x18042bc85770d2e 0x6c400a800f0032 0x1434398871b036a)))) (q (q (q (w 0x121c3eb849694bb 0x29b62668b6c94cf 0x28bc53684c914b9 0x643c480050d5a) (w 0x141c2168015001e 0x297625d860716da 0x4642ab807f0d51 0x174c29586b10342)) (q (w 0x54007801914ba 0x155c3ea4a5d8c0e 0x174c29581a10d62 0x95400a800f0032) (w 0x141c00a800f0032 0x299c594452b8c0e 0x18042b785250b72 0x6d40d784bb145e))) (q (q (w 0x1ab430384c709ca 0xe1c1db83750a56 0x3c52e8507076a 0x2db421680150032) (w 0x1ac42b788088a0f 0x14ae00a800f0032 0x154429589570a49 0x297428385d30342)) (q (w 0x10b40da81af0c0e 0x12d625a86008a0f 0x3c00c8a2b0d55 0x87c5f4452b802a) (w 0x10a442084b7077e 0xecc1c483910a9a 0x1acc390807f0886 0x1cc438d848f0912))))) (q (q (q (q (w 0x3c283872506f2 0x1ada1c8c019002a 0xe442f985d510b6 0x1844295872d0bb2) (w 0x1aac28387250ae2 0xe4600a800f0032 0x1cc42218beb0199 0x155451586b08a57)) (q (w 0x14ac35684890bf2 0x141c39286110ae2 0x14ae00c8015001e 0x46457c85550e59) (w 0xe44387852b0db2 0x6435585070e4a 0x1c921c8c015001e 0xe442e985070fde))) (q (q (w 0x1abc2ee876c8a57 0x1aa4295872111e2 0x4640a381a10aae 0x3c1c885d30d62) (w 0x69a0d0c019002a 0x22d42f781fb0736 0xe440d085d90aa2 0x1c940d880150c22)) (q (w 0xf9427e41a18a0e 0xb7c49c85f683f7 0xf9616f852c8723 0x1bf2295c4570c01) (w 0x5400c800f13ba 0x2cfc5ac85168a5b 0x19dc34f84d30c1e 0x12dc29686af1782)))) (q (q (q (w 0x6bc17980eb0c02 0x15c423087310e36 0x6400786ab0af6 0xe441f28507002a) (w 0x6bc4a586d88723 0xe44002872087cb 0x6400781a10f12 0x68412a4391802a)) (q (w 0x6860078019002a 0x2f345888a310a49 0x2c7c2dc839b07a6 0x1bd43eb87df08fe) (w 0x177c24581b5035e 0x5400c800f0d5a 0x3c00a86ad1656 0x2f045de41b58032))) (q (q (w 0x24e41e9c87304ab 0x1abc0da86ab0ae2 0x1b6408c872d1266 0x141c39287310e36) (w 0x68435683910d6e 0x6d600a8019001e 0x1cc438d857107a5 0x6400783910d6e)) (q (w 0x17fc12a43d3802a 0x1adc398871b04ab 0x5400c800f0722 0x145e02381528a0f) (w 0xac2938113061a 0x141c22d845f088e 0x233c07b833907a6 0xb14398871b0f82)))))) (q (q (q (q (q (w 0x3c1c886b705ba 0x6d60da80150032 0xc8a1c8c6990311 0xc8e2f1813f069a) (w 0x6cc0da86af0dfa 0x3c0d086ad0362 0x25fa007c0150032 0x122423e4015827e)) (q (w 0x153c35840198bb6 0xc3c2c3858903d2 0x43409f86af0c1a 0xdc41b78373090e) (w 0x4b440741a1801e 0x177c35841b18916 0x68637e81a10f96 0xdc41b787d7090d))) (q (q (w 0x2db45d141b388c2 0xf0c1e783c90916 0x1ac20dac4c7001e 0xdbc24185df1132) (w 0x6d440c800f06e2 0x25c41db41b5898e 0x295c519837708be 0x19bc3388899099a)) (q (w 0x16245d085a304da 0x1ac421683410686 0x178c2ef8ba30d5e 0x6d423f84870916) (w 0xdbc1b186a71032 0xf0c1e783c906e2 0x63415a41b5801e 0x156c33a870d0436)))) (q (q (q (w 0x9b428e86670ce2 0x15cc2d18a410ade 0x1a9c1b9842d1742 0xf241b683cf06c6) (w 0x1ac42c4800f0786 0x16cc1e9c4cd0992 0x178c35783430682 0x176c2ef81b50d66)) (q (w 0x14b603d82b48a0f 0xffc33a8881076a 0xf841368b3f0cce 0xd0c1a085a30b4e) (w 0x11ea1f0c49b0b12 0x126c1f084290846 0x249c2a486a887c3 0x3ac07b83a90d6e))) (q (q (w 0x29423d8acd14aa 0x10a42188423003a 0x3c23083630d4e 0x3d4310401d8dfa) (w 0x2a5c269454981de 0x1a842a48acd1616 0x168c2d3826d0cde 0x6745b483e1003a)) (q (w 0xd8c35384770a0e 0xd042d9833f08c2 0x16240da86b30686 0x1abc37e85df0d62) (w 0x14c200ec4c70bc6 0x117c58581530756 0x3dc13386b68757 0x1aa41d5c3ab01d6))))) (q (q (q (q (w 0x1a9c1e98ad507c2 0xd042d9846106c6 0x176c0da86b30686 0x1bf42ef86b10b12) (w 0x11fc08685e30d5e 0x131c007836f003a 0x762ef86b11132 0x221c0c684cd0e19)) (q (w 0x153441c89b287a7 0xad456a81f300fe 0x199c338867507a6 0x2e842d1826d0cd6) (w 0x22621e9c589085a 0x2b5435483ab07c2 0x2e8c26d8487021a 0xd8c353858907a6))) (q (q (w 0xf24230837106de 0x7400783c3079e 0xd0c1a081b50d66 0x20b42a543ab8dfa) (w 0x2f04599851a87a7 0x24e460e83790af6 0xf4c2a986ab0ae2 0xdbc1b186a706e6)) (q (w 0x212a1e9c00f0792 0x191c329861903e2 0x1adc2eb8b4d0346 0x55407b80ef01ea) (w 0x157403f850d02a6 0x4341e986a91396 0xdcc5d184db090e 0xf241b8836f06c6)))) (q (q (q (w 0x7400783c3079e 0xbfc0da86b30bca 0xf4e37e83430682 0x139422b84970235) (w 0x125c241411b82a6 0x3c1b8836f021a 0x10b44d7811b09ca 0x74007837106de)) (q (w 0x46e0da86b300fe 0x3ac07b89810d6d 0x434595848687c3 0xf4c35783e102a6) (w 0x1aa403f811b1746 0xdbc2a885530f12 0xf0c1e783c906e2 0x740da86b3001e))) (q (q (w 0x151415185988237 0x642ae43d38a96 0x1a944c743e189b6 0x70447382230562) (w 0xf845d184250d6e 0x1abc35483410dfa 0xd8c353820f040e 0x11841b883c3079e)) (q (w 0x46c35581b50d66 0xdbc1e4801d07a6 0xf860f48373001e 0xcfc10a822f06b1) (w 0xdbc1e4801d07a6 0x8be1f08373001e 0x741e9811b0ab9 0xdcc007836f0792)))))))) (q (q (q (q (q (q (w 0x17f21f0c22f0416 0x175416885d104c2 0x11dc47c86b688ef 0x82c35483e100fe) (w 0xf3c1b881e9045e 0x46c35581b50d66 0xdbc1e4801d07a6 0x23ea08dc373001e)) (q (w 0x7408d854f053a 0xdcc007836f0792 0xeac2a086ae8237 0xdbc30584c7090e) (w 0x162400e800f06e2 0xd8200ec11b0d62 0x68208dc35b0d0e 0x7600e860f098e))) (q (q (w 0x7452986a70199 0x3c1e783c30792 0x97452241a185be 0xf3c0d083310bfa) (w 0xdc42ee82d10ba2 0x6d62ea8373001e 0x15bc2b88aab1481 0x17f42a88260845f)) (q (w 0xb442e881b507a6 0xdc41b783730bba 0xf241e781a10baa 0x108c42841b5801e) (w 0x15f45a443318712 0x110c1b18245043e 0x12dc22e8331077e 0x1a9c30084b1097e)))) (q (q (q (w 0xde4357844306c6 0x17644e585510d56 0x6840da836f06e6 0x74529836d045e) (w 0x3c1e783c30792 0x6d460286ae845f 0x8bc35881a10d52 0xf241e1801d14a6)) (q (w 0x14920d0c00f079e 0x1fca0dac1e30b0a 0xb9c301422f891e 0xcc61bc8be90a36) (w 0x2e8a1b1c27512e5 0x294c1b0861110e2 0xf3c1e183c9003a 0x1ac40da8363001e))) (q (q (w 0x174c31b85510aae 0x684221836d06e6 0xf0c1e4801d14a6 0xcc20dac00f079e) (w 0x110c0da86ab0ae2 0xf0c1e4801d14a6 0x68435b800f079e 0x1514105855c8343)) (q (w 0x1452941b58a9e 0xf3c1e183c9003a 0x760d08789001e 0x2ae20d0c4d515f9) (w 0x4bc356436d8c82 0x2043564373824a 0x22c3564389810e 0x1bc4bb43ab810a))))) (q (q (q (q (w 0x109c25c43c380ea 0xf8626f8b1e879f 0x11de48982d704c9 0x177c2a2841708f9) (w 0x236076808c8973 0x141e2ef839b11d1 0x25b22a0c06f111d 0x15ce105880d05ae)) (q (w 0x38606d80e102fd 0x5aa252c4a502f1 0x3b407985f78672 0xc343f6883d138a) (w 0xec5b84607858a 0x1a66309835a8c33 0x26f226ac4d5163d 0x1f62350c5d30a16))) (q (q (w 0xa5c11b46a5891a 0x12a6051882b0952 0x120a353c4db176d 0x27fc53c46b1824e) (w 0x1b662ab87f08d67 0x29d43a9877b1251 0x1fcc3a685ef0eb2 0x1b6439b848f0ba6)) (q (w 0x184435946d98c22 0x1c3649f835a8deb 0x1c3238dc58f0669 0x1be2386c4c70c22) (w 0x1c3456f472589b6 0x12c436c88bc8e1b 0x49c35b46d98e1a 0x184436c470d8262)))) (q (q (q (w 0x1cc624687808db3 0x11d45a7891b1381 0x1dee09f86f88edb 0x25e409e81371695) (w 0x1f66461835a8fab 0x8b23f8c5d30fdd 0x230c1af82ad130e 0x1e0c30887130df2)) (q (w 0x15c410e435f8eb2 0x20b603d86dc901f 0x98a41cc2bb03cd 0x3002131c53703d2) (w 0xffc23d4851882a 0x148c1f5883490e3 0xeda1f5c1d90a3e 0x30d4513452380ea))) (q (q (w 0x223e165816a906b 0x34a474c2b317e5 0x227247cc3410686 0xac42d4489d870e) (w 0x1a6c2db85f491f7 0x17744ed45f58bb2 0x34612980d09253 0x932499c27311f1)) (q (w 0x15dc2bc8b3f0f96 0x1d3c43986010eae 0x133426484bb0eb6 0x2c52126c75f16da) (w 0x173c18c84870112 0x1be4494834d027e 0x1d342ee8b6d098e 0xf4a126c75f049a)))))) (q (q (q (q (q (w 0x5143a9493f8782 0x174c55b424d849a 0x1c941888ad892af 0x12242f787570ae2) (w 0x9343aa835f0c22 0x253c11649718ebe 0x1d5c37c871306f2 0x1d54308835f12ae)) (q (w 0x1cda116c75f049a 0x1d4c3ad822d019a 0x12b42fe422d92e2 0x3a2126c3330ba2) (w 0x178c243433385b6 0x1bc30d435f827e 0x143a944ad80ea 0x2a0a4b9c48b12e3))) (q (q (w 0x4fc0cc49778bc6 0x263e1e584c492ff 0x1d5c285825f1699 0x25342d481e90a26) (w 0xacc03e82270452 0x1f2a12fc5e50e6e 0x144e30288091266 0x11fa499c1370d6d)) (q (w 0x121a4dec4c70ef6 0x1be24edc5cf0626 0xddc45649ff8362 0x30e04080c2915b) (w 0xec41db80490731 0x133421084ec9457 0x1804317860a8843 0x18be3078605064a)))) (q (q (q (w 0x8fe1208839047d 0x20e628585531791 0x28be07a890308b1 0x12c4210811508b1) (w 0x26dc4eb809f0312 0x1d340ce833f090a 0x173c22083230216 0x1d6c5898481039a)) (q (w 0x2dfc0a380430026 0x1741ce800b0e26 0xe84577405d88fe 0xb6409c831e813f) (w 0x1794116431f8bc6 0x24ce09e8932873b 0x1a2634986890dad 0x1fec1058b0f0749))) (q (q (w 0xae236bc99f069a 0x12b434b47fb9182 0x267e15385989183 0xe601c83ed0705) (w 0x28ce3ab857114e1 0x21361bc85711099 0x93a522c12d02c9 0x29fc241424f87f2)) (q (w 0x8c3f643f98822 0x15a2208c8f501e6 0x15721a4c2b90692 0x7a421f854f0a16) (w 0xecc2cf8387044e 0x15a603f821b0a9a 0x89c2d281e90e4d 0x23d656483f48e4f))))) (q (q (q (w 0x144242ac85502a5 0x119e23684670b56 0x14462f083a111b9 0x175c0f083810a49) (w 0x17f41e5859891bb 0x175c0ee857e94a7 0x175c45786568aff 0x84c18d800f115f)) (q (w 0x25f252ec2d10bc2 0x22bc4c44a67825e 0x245400e4989801e 0x260452e898901b6) (w 0x724c0c5d705a2 0x4fc37b49898212 0x2626080898894bb 0x1d7a536c0390a49))) (q (q (w 0x25c43af497392e6 0xfcc1f68aaa94e3 0x246c12e85fc87db 0x111425b84a287e7) (w 0x119619284648947 0x138e1e083c509c5 0x7253ac12915c9 0x175c0f082f705aa)) (q (w 0x27541864a7785e6 0x208c39b49d58616 0xed43ab859f08f2 0x2734025804d112e) (w 0x1d3c0ab80ef01ea 0x11e62c382ff000a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,991319),(3,876645),(4,107),(7,163),(8,119860593524869),(10,67103315912816914985115793),(11,119860593524871),(12,9187491980683735875782),(13,119860593524883),(14,9798992004),(16,7181353014),(26,990904079751528592),(28,1613965),(32,7231862348606625349765),(39,30831076779902308186267652),(44,11342266455),(46,334874739508619322476615842337515750457369),(50,609136323133350497794323972231),(53,4697759751),(54,6510231572),(68,1121523314164293729),(70,14647012061239526465542),(79,8523368657784918950023),(86,74357461319992923332534415),(87,1787965339506745350),(89,113260906135695),(94,391835709247488007),(95,32039559837133920256040966),(97,7674561691126296838279),(98,515036255277526834930159779856),(102,92915846799412),(104,70126110063690805383864486),(105,3910984495093021786156),(106,6308732987),(107,1153058410180960425),(110,1842008535035191302),(112,10134642828),(113,283753167957860360),(114,8301953676907440758934),(115,14363025563),(138,3911115110478472429574),(140,10939588632),(141,17181393061),(154,9150409306713055330424),(161,1121523313090568342),(162,794711),(166,3579091732649788776471),(181,2150098843603716459575852614696964),(186,783720904035360915),(187,9224227823600260079763),(190,9076770979996205047879),(192,1013422626436186257),(198,53332488167441),(201,126457864577158),(208,74357239927539943622721671),(210,548888),(211,9187491977934352736390),(212,222108194734179),(213,218259904036963),(214,6577414194),(216,1013428126947205273),(217,609133602644225326126745043076),(218,614092617205145552003372990647),(225,55531914207237),(226,1116971880478351369),(227,454892702778163205),(228,14646949005897947717636),(229,10773348923201055662084),(230,981897982156111924),(241,810742502202318980),(242,1026915284316102788),(243,1026919682631049348),(246,1819515279064580146),(253,9445746397715736699085),(255,262460819745340580137078677510),(256,10847144907794660253702),(257,77682560532580239504883874),(258,824251651212910740),(260,9150301217023463555192),(266,819750800968704134),(267,1035923583082487942),(268,1035927981531652230),(270,59380540940329),(271,1842008533156143110),(272,8523220018653901873302),(278,12080578612),(279,9445854496202025263257),(280,981897982156013608),(281,761195758468890759),(283,59847953106111429574983815),(284,507951),(287,70126110063686956488917124),(290,47834259185671),(291,8560320671284534255752),(294,9076897086833086054555),(295,56630687965263),(296,1806001728584532012),(298,3911128614679748206645),(300,97309530816520),(301,69521425955105631666036870),(303,4827785473815717062048392008859665),(304,1099003665954807976),(305,824219211861254214),(306,102266259734690),(307,815244452159545492),(308,59380540481573),(319,130306893258900),(322,88255274428409790911946756),(323,68917036850263168278495256),(324,56628540219439),(326,30239925592079),(327,262474119626695511910847709250),(328,125906229543065),(332,8781695141208258961583),(334,16040706225),(338,67102983763327300746215558),(341,4239536171769933726358021562687630),(348,102266460979345),(359,140749770662050),(366,434221),(368,516145),(369,75264155684703895750516887),(370,9076843046387410387110),(375,7248150575),(377,12148048020),(381,490943490231140372),(382,136901480063109),(385,10000048215),(392,1810540),(394,224307217989731),(395,436871705521192977),(396,104465886920854),(399,118209782268051),(400,12148121733),(401,968374537145335967),(405,90713266470937),(406,67102135280663800927477910),(407,7969961814377993781383),(408,59380406566965),(409,7748474768760792842387),(410,32039965665502441817620524),(411,124807321968794),(418,9076798001593164415059),(419,8560329682331811233928),(420,6530877072654057218190),(424,860288145685758111),(425,1044962114592628775),(426,262473513614020486333089488900),(431,8191322758108935544991),(433,9003042556542897758381),(434,15052980062794107363376),(435,3911115115426409390098),(437,819754098428919829),(438,647216),(439,896305396087570564),(440,950348591616016516),(441,7896030706402270937174),(446,140748831080607),(449,13691822212),(450,15302434948),(452,7895895594564756512854),(456,15906603156),(458,1040457420286312617),(459,9003056068993060798596),(460,12027736550504854511622),(462,16711581748),(463,274852914892408079909744852996),(465,73753035317191154129739940),(466,126457663250566),(467,1035947224662728838),(469,7895967656007152246870),(477,7181492294),(478,29139809861657),(479,15053020595190753755202),(481,255045269985399631134366834697),(483,6376087620),(484,932334193106534532),(486,56631426015279),(487,6510190624),(488,8191327264456335212694),(489,9076843046387410649286),(491,884783),(492,6241755206),(495,30830818381368988665061396),(496,9076784491345179041942),(497,9003056068993060839629),(498,12148039704),(499,463918594938707993),(501,9003056068993060511877),(502,1121523316177870989),(505,138004750090439),(508,74357424381469331744276617),(512,9002826349666929926166),(514,712783),(515,140749971931281),(520,247727118711201797),(528,6510313551),(530,8412530502476195242009),(533,60479918317645),(537,1153058409308422313),(541,9076870068535266394151),(542,15034097808),(543,1071984270166769830),(552,119861130453138),(561,8191250689517163823239),(562,4021867624267893866542),(563,88859848194340626935234600),(565,16040648895),(571,9076622338665963864214),(572,38385170504941902329976641846807552008),(573,262472306053458114634320543810),(575,999917878962077846),(578,105014904504479),(592,6107619350),(593,6308978714),(594,995397782834733202),(596,4543789646985221825997339110736007),(597,9150575936599994974328),(598,1787965337627672585),(599,9224385468831423414426),(601,14905446623357811671084),(602,7248552027),(604,574474002033400409435856822470),(618,9076811514592278274198),(625,123160269340877),(641,463904850171043881),(643,8523409190731657134287),(644,213861857525859),(648,8560329705974398378119),(649,3911173664970948141108),(651,175654130839355399),(652,99517077815397),(656,1062977070777794724),(657,43985028718597),(659,144296340263207871467024375518977994047492),(661,7248322581),(662,91880170278820815613141001),(663,123615100273534084885659652),(666,32040297805993102333558828),(668,47830433710100),(672,30238717452295),(676,1823994134646661126),(678,43985028849689),(687,212945636320753040922190716934),(691,1040457421158785193),(692,614092617205145487671338278937),(693,1040435979809554582),(694,74357461301979076927676551),(697,8560329686181041479816),(698,8523409190178344132761),(701,827469),(702,1026941673467609241),(703,8449626711987857039533),(704,15906668748),(705,15906668716),(706,15906472108),(710,56630217932847),(716,16040706222),(734,135802438246559),(739,113260906021007),(759,1153058409308528856),(762,9187550532977523621985),(763,17613609734229285804612571495567343620),(764,140754200363224),(766,16846110906),(771,262463237633904821090702794774),(778,1751936540138848260),(779,463901000940683289),(780,972870439318790277),(781,1787965337157812228),(782,9003056068993060470893),(783,1751958533056086060),(784,1823994134176776196),(785,6912868400),(786,1842008532686258180),(787,9187509997278986576008),(788,9150598490336890331256),(789,3252501),(790,1008905282778824725),(791,58280425259060),(792,3186967),(793,25994340200031293565616132),(794,3252503),(795,9003056068993060798660),(796,262470492037476332793191841836),(797,3350807),(798,32989308690452),(800,6375989296),(801,16644833456),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(811,105015642783906),(813,9150598493085333971064),(814,3186983),(816,3252519),(817,8117342104487715922068),(818,16644292695),(819,1769972931565568044),(820,1098977826559041684),(821,1783483730447679532),(822,14352044320389790793794),(823,1819512527466643500),(824,1842030525603495980),(827,14499618272979467206722),(828,14794766178158820032578),(829,262474118076930293647676858374),(832,1026919681288339477),(833,2150098843603716500108249126813702),(834,14352044305544840069164),(835,105015844151461),(836,262471701406026817888745660470),(837,50581561843732),(838,647239),(839,3252551),(840,1472713363241877508),(841,14942340130748496445506),(842,216060880781411),(843,14610298737421724516418),(844,16644833470),(845,9187550532977523703905),(846,8191129076934062063766),(848,1121523316177797284),(849,125906632220841),(850,9187586561773468557465),(851,4564077015905960722182135312597124),(852,756685010740740136),(853,1026900988382969956),(854,963850593599782998),(855,819735405523927094),(856,74356907868128918665109651),(857,17180713061),(858,1008886589873487968),(859,810728206269186100),(862,140748361293969),(866,576945348234292206312541716633),(872,745532),(875,8191250685669544288406),(876,1121520014354227252),(880,9224493560170953719986),(881,972870438916137095),(887,1026943872557416535),(889,4990064567963310287404147288637574),(890,136904297996389),(894,86871217586308),(900,6510272567),(902,7932910683750807928884),(904,8523251546599468048471),(906,9187514495383337353363),(908,140749770604689),(909,33551602622920639144902700),(910,74961518311336082700140664),(911,73753035317191153592598660),(913,8412404431376664789092),(914,1013432526134738996),(915,609136625549358378688950116360),(917,609136625549358436972127133833),(919,571993285661066193087746924678),(920,9187577554024457904281),(921,968361341327933576),(922,32038674262801896899411984),(926,7268841412844082880644),(932,104466088214673),(936,8560329705973257527462),(942,4021795574920528740398),(944,8560329705973257527465),(950,70126220910809875941351590),(953,32989040254996),(955,1153058410315161769),(956,67),(957,968374537279430708),(959,2150168177918503742550628370685956),(960,1121530463137759401),(961,126455917699124),(962,1121531562515169449),(964,1116972980930379896),(969,1008890439170834528),(974,104456356413448),(978,56630687752217),(981,6174179333),(984,43984559145005),(985,56631157776466),(986,1107989974220185750),(987,6510272574),(988,12148088965),(989,6308945942),(990,827428),(991,32988906012697),(992,32989040255001),(993,56631157776406),(994,127558718234793),(995,131401304367238),(996,1071984270166614182),(997,843838),(998,9187334333253817720985),(999,896320791733649543),(1000,34088551882774),(1001,6174728212),(1002,609136322985817104540134269060),(1003,84122774044758),(1004,2097262),(1005,55531511775268),(1006,968374537145278614),(1007,9076811512392851906713),(1008,161085299392611),(1009,901197),(1010,783720904035393691),(1011,13221199954),(1012,99516071198856),(1013,102266461036706),(1014,30240126828564),(1015,136905574064343),(1016,136904567431383),(1017,1153058410180837559),(1018,134152566505619),(1019,53332152868889),(1020,9003056068993060470933),(1021,8117364618637360636044),(1022,84122707058824),(1023,262474118076966323544475885574),(1024,140749636329620),(1025,8781695141206178586793),(1026,855784546259771542),(1027,125354527006744),(1028,7248601168),(1029,6913040481),(1030,1044937379474096264),(1031,6913040425),(1032,116010759012502),(1033,7248150545),(1034,125906363785385),(1035,118759403757704),(1036,118207768879236),(1037,968374537145335958),(1038,69521167678161807717236870),(1039,1130530513351917630),(1040,1433767),(1041,26391030841369),(1042,8523404687681248616600),(1043,118757524570245),(1044,16376045715),(1045,67707742001203571594543246),(1046,810731499300200457),(1047,134702926618783),(1048,51132794249236),(1049,140753864417461),(1050,262471399063891447040415252484),(1051,55528894308377),(1052,1040457422433755271),(1053,29140413874201),(1054,32989040255012),(1055,1112516666678747300),(1056,6778749010),(1057,6778789970),(1058,120956547899525),(1059,30240126918697),(1060,34088551882790),(1061,88255274414892394825711620),(1062,827412),(1063,6778748996),(1064,15436669071),(1065,134152700993684),(1066,756683903913345044),(1067,968374535400382488),(1068,105015642619928),(1069,6778429481),(1070,1026919681287856152),(1071,68007944116079295816859781),(1072,609138438975003871658447847592),(1073,756688307060383768),(1074,6510329948),(1075,120407194763404),(1076,6644334612),(1077,1153058410315186357),(1078,486444289657053225),(1079,123709890871443),(1080,262472306053458114634186285122),(1081,827484),(1082,827489),(1083,125354526908440),(1084,125356540272694),(1085,1153047959786766438),(1086,6510313504),(1087,436896997308817433),(1088,43985163067417),(1089,4697825297),(1090,56631157645351),(1091,53332622385169),(1092,6778748948),(1093,1941596),(1094,9187541525778134745284),(1095,2150098842696874520912291057254404),(1096,55531847196697),(1097,50581091942420),(1098,574473093641755076055350427813),(1100,843870),(1101,140749032407199),(1102,8412611612896938762265),(1103,119311374155873),(1104,117658348167263),(1105,38487470710809),(1106,125356405727284),(1107,125356539945014),(1108,6174646341),(1109,22542404493329),(1110,6510231629),(1111,1031429330310701218),(1112,9999974468),(1113,134152700993700),(1114,1121523316177813670),(1115,136904298913973),(1116,118209782268063),(1117,1765445692438265902),(1118,125356405915700),(1119,12752068753),(1120,262470492037476332790977019913),(1121,1564782),(1122,96768567296159),(1123,11812053041),(1124,892977),(1125,53331011903495),(1126,53331011903513),(1127,30240126828569),(1128,6510207038),(1129,140752789995536),(1130,12282364063),(1131,25841275027464),(1132,22542136057876),(1133,1556529),(1134,8707894651364148945029),(1135,11879112721),(1136,50583373783065),(1137,53332152852505),(1138,125358687617110),(1139,454893802491289620),(1140,22542538711057),(1141,117661570228358),(1142,30240126844950),(1143,8191210145025285537832),(1144,463918594066292761),(1145,47833453846550),(1146,40546241087151246336802813209816236200),(1147,1107986125593690206),(1148,3910993503941745344556),(1149,59378996977705),(1150,936845491127328910),(1151,13745371906055),(1152,9076811514592278274246),(1153,3911083585281550499844),(1154,972895730301067411),(1155,83016819294246),(1156,6778290196),(1157,9003042556540749717573),(1158,9445746370773809004690),(1159,6641544017500331999248),(1160,6912925734),(1161,1107986125593870486),(1162,134152566751365),(1163,14765211781),(1164,22542538678277),(1165,16040648878),(1166,32946549349748971776983095),(1167,56631157776422),(1168,17180770353),(1169,120956950618259),(1170,1076482369484218518),(1171,495452588557656105),(1172,1121514516997619871),(1173,7382769751),(1174,843843),(1175,7248601136),(1176,9445746394417134698655),(1177,7932910687049342812212),(1178,1153045214363582679),(1179,26391030702085),(1180,827452),(1181,9076870067985173766183),(1182,56631627259945),(1183,9076843046387410641094),(1184,6778552356),(1185,5503090693),(1186,118757524684933),(1187,391843407708102681),(1188,136904701681880),(1189,12148048025),(1190,4563542024),(1191,4563738641),(1192,29139809804310),(1193,1040435979809603759),(1194,6862963503626974257287),(1195,140754200355045),(1196,1126004372998078623),(1197,12147826821),(1198,12147007509),(1199,515036255277526834930227658884),(1200,7181320242),(1201,56630687973398),(1202,12148047893),(1203,574474000446768720772995268740),(1204,8191210148874180280455),(1205,614092617020655560278764544071),(1206,1040435979809603753),(1207,15235195044),(1208,117659824758836),(1209,9150598489785188425780),(1210,74962403858631658106593297),(1211,8191327264458147291289),(1212,69823657410009289765077124),(1213,134702926586022),(1214,1040432131183132807),(1215,8191322747112812437658),(1216,127008962437301),(1217,1108016912255041711),(1218,59928753053766),(1219,6912606225),(1220,12147925126),(1221,70126183859670450447646854),(1222,999899734335545494),(1223,123160135065804),(1224,7248535643),(1225,137451504312479),(1226,71939277558301698171330705),(1227,1121520016770392245),(1228,1121500773102297223),(1229,83572548050968),(1230,9076870068535266418886),(1231,16040706239),(1232,972878135497531540),(1233,125355601207437),(1234,91812912316438),(1235,8818557098110100308175),(1236,134152566751385),(1237,1026941673467609236),(1238,70126220933327874010955926),(1239,6510116872),(1240,99512581062724),(1241,14647012062339038109700),(1242,56631627276329),(1243,6510305342),(1244,15053020599039849799746),(1245,4021741525127594672134),(1246,65289927250955014155001908),(1247,16711950526),(1248,8781695141205171814550),(1249,794656),(1250,29140413947945),(1251,118209647992979),(1252,1116994974048518160),(1253,609136625549358428175966994566),(1254,25994340335139282386731012),(1255,2287643990609495269397),(1256,15089828501747556081668),(1257,6174760980),(1258,88859811125191751070040070),(1259,34088551653395),(1260,1107986125593763990),(1261,74357129229051205103542439),(1262,118209782390943),(1263,74959046177398833338679416),(1264,32040039493017731109896198),(1265,7382458423),(1266,8191322747111201710215),(1267,1026918033095172228),(1268,26391030824985),(1269,90712930852889),(1270,6913040471),(1271,936845489248206981),(1272,55530706247705),(1273,53881573171255),(1274,792728651904958600),(1275,7969961827575153287318),(1276,876624),(1277,1121530463204868279),(1278,1867843),(1279,8302003215952914882612),(1280,125358687658070),(1281,6510215200),(1282,876604),(1283,4697686021),(1284,884833),(1285,6308716599),(1286,136354743648348),(1287,9150553421901131186296),(1288,401455),(1289,794691),(1290,7248584796),(1291,486444287844851717),(1292,548905),(1293,60477233561645),(1294,876636),(1295,6778749015),(1296,56631425687559),(1297,22542136057861),(1298,59380540940324),(1299,1783483732796751938),(1300,56631426277455),(1301,12027736550504988786756),(1302,876638),(1303,262471096500386141205076025350),(1304,14027366532),(1305,125356405587988),(1306,124807321936022),(1307,108312969494662),(1308,454914694219014180),(1309,1040457420823257257),(1310,247720521641435143),(1311,30240126869509),(1312,1026940575633997924),(1313,118757524660360),(1314,972895727683575944),(1315,1918569482702643314692),(1316,999917878962077719),(1317,74356870862035935812698271),(1318,972895723387936791),(1319,29139474219027),(1320,6174679117),(1321,138004749828270),(1322,6174761028),(1323,14942340134597927993410),(1324,14610298741271156064322),(1325,13355221000),(1326,968374536474124328),(1327,12147531868),(1328,140749770522648),(1329,12147531873),(1330,140752790675556),(1331,1040432131183157383),(1332,16040730798),(1333,15053002578593220976646),(1334,9003074083391569952909),(1335,144296838723706290810476723457673614475268),(1336,136353804615732),(1337,55531511422981),(1338,716156463324733575),(1339,125906229297286),(1341,17181368479),(1342,972895729294188692),(1344,135252212474006),(1346,131404995559591),(1347,972877035583185029),(1348,118757524643973),(1349,8301967182756440096913),(1350,1098977826827509929),(1351,6778331153),(1352,122602056810576),(1353,1153058410180968631),(1354,5369077797),(1355,6913015887),(1356,463901001544704022),(1357,118757524668551),(1358,51682885427225),(1359,1040432130780577942),(1360,756688860038086696),(1361,22541666271252),(1362,9003074085041173471396),(1363,3959857188),(1364,1035923583082487951),(1365,1121526065091354820),(1366,77681785922458677188673678),(1367,815243901531111464),(1368,9187519006128649724039),(1369,13691822229),(1370,1121527164602982497),(1372,770127),(1373,10810269458237556883522),(1374,6778798116),(1375,463901001746030614),(1376,70124191552762044587573382),(1377,105015642751016),(1378,4563607569),(1379,14905446627756126617644),(1382,6376087572),(1383,391843406902665236),(1384,4058747614811174461495),(1385,548917),(1386,56628540153878),(1387,33539064520742),(1388,1121520017173348568),(1389,118758598451333),(1390,8523220009856735035537),(1392,2190762707686417882119095995187244),(1393,125906229469332),(1395,8560081976655523029127),(1397,884827),(1398,1031423831812767891),(1400,9445746394417134690449),(1402,109408789782566),(1403,136901345820820),(1404,136904768757913),(1405,53881573138485),(1407,8191327264457945718919),(1409,6913007664),(1410,2150158270771006118243477641109550),(1411,123160135041179),(1412,876641),(1413,6644531220),(1419,1884227),(1421,1062977070777794597),(1422,120958427021465),(1424,7181492262),(1425,7932955736241568268438),(1426,1117016417613045880),(1427,1040432131183288470),(1428,1103503968993730758),(1430,1035947775090065607),(1431,17181253777),(1432,117659825152052),(1434,999917878962077875),(1436,16577372324),(1437,9999999067),(1438,671821),(1439,262470492037476332793527459884),(1440,604186074354943536044875022504),(1441,1040457421293019305),(1442,9187577552925013500073),(1443,794684),(1446,9150684064774372007953),(1447,1044962119425319062),(1448,9150593984534481649812),(1449,8302034750497363517593),(1450,68916667739741308687400985),(1451,8412526037908828094489),(1453,972895729159970963),(1454,123709890871459),(1455,6912925718),(1456,1013431976446238865),(1457,6913007703),(1458,6510272532),(1460,60480052191239),(1461,423386197419933721),(1462,794718),(1463,1826913),(1466,6174449683),(1469,5369094183),(1470,84023517582450822507331602),(1472,999917878961578119),(1475,32989308690457),(1480,1116976830227726456),(1481,252559716987521837668862312452),(1485,8412679160296561352741),(1487,247607956756593339174915981316),(1488,7382769712),(1489,1008926177124515936),(1493,56628540252207),(1494,999917878961954963),(1495,454892702778335252),(1496,1044931881915957381),(1497,8191327264454321799303),(1498,968389931113570457),(1500,2028404386586195586886435954900998),(1501,34088551882799),(1503,7382859855),(1504,884815),(1508,8560329705974398263431),(1513,9076901588234025877654),(1514,391847256133115929),(1516,454914143456403476),(1517,1564775),(1518,4990062091780815668180820811907206),(1520,117661570228361),(1521,9076870068535266394247),(1523,972861642219069575),(1524,6778667028),(1527,29138736037896),(1528,83016684871688),(1530,6778707988),(1531,7382859873),(1534,6778789975),(1535,123159866179671),(1538,56630687752233),(1539,1826926),(1540,972895726207033454),(1541,69521425910060841983795350),(1542,2150098843603716468584700197396484),(1543,53332622925904),(1544,247715573369307155),(1546,269902968419197943425664540727),(1548,6913007695),(1549,745540),(1551,13745371897864),(1554,53331481591816),(1555,119988322814685248619708420),(1556,222657547345936),(1557,32040076255883895471611920),(1558,77),(1560,7382630445),(1563,7382474811),(1564,6375989316),(1567,53881573138451)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696131 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xddc2cd86890c05 0x225e2c783b3076a 0x1cdc575859d1045 0x153c1ca847b03d2) (w 0x172c1108b3d036a 0x4fc1af85cf0882 0x13943a7875b0df2 0x6d626385870bc6)) (q (w 0x8863c1847902a9 0x22621caca2f08bd 0x12743a7875b08f6 0x10a41c5800508ba) (w 0x186a23cc42d0752 0x11e451380ef01ea 0x1d6c21483a9072a 0xe2c1c986dd0e9e))) (q (q (w 0x18041ed898488f3 0x5c40cd43d987b2 0x12763fd80ca87b7 0x1a921d3c061074d) (w 0x4cc1b946a58bb6 0xd2e1a5880486e7 0x2762066c2df0199 0x4fc3ee48058bba)) (q (w 0x68622681a08fbb 0x292a226c44f0d61 0x1b644b946b18bc6 0x12e61cd84b88db3) (w 0xcba3eac5df0fa9 0xd344bf432f825e 0x11962b0846492e7 0x1f6a4bfc12b15b9)))) (q (q (q (w 0x131c0d947db86f2 0xaae20782aa8367 0x157a1e1c07f0785 0x28b4344455f834a) (w 0x261610d8b4c8d13 0x724b6c65712d9 0x5cc0b789d98022 0x258414785b0945b)) (q (w 0x159c0eb871e851f 0x20f238fc50b0bae 0x28be19d860304e2 0x2012525c49b0c09) (w 0x44c10f4a798b76 0x304253fc15702aa 0x1d40378625043e 0x131c4bc4a7f94fe))) (q (q (w 0x49c09886b49507 0xc9c192830a956f 0x2b2e08382f29593 0x61256ec8f10f31) (w 0x2b962428adf812a 0x2ba603980f502a5 0x7ee26d81fb1261 0x122c4a286e30d4d)) (q (w 0x15c3534aef825a 0x6c4245894502ca 0x178c3b446a7825a 0x2bf6566847a95e7) (w 0x182a00ccb2d0031 0x14da1fec3fd07f6 0x8ba145c28b0526 0xbca149c12b14f2))))) (q (q (q (q (w 0x26fc1b082610d0e 0x2c0647583d294f3 0x1f32257c173095d 0x28ec2b947cd85b2) (w 0x23ac030882a8ae7 0x246c20980ad054e 0xf040058396815b 0x20ae28583d31396)) (q (w 0x13140c14a3b815a 0x672586c3c10796 0x111c08a44e389c6 0x2c3e22f845b088a) (w 0x2c4617981dd0909 0x29e240dc2d11035 0x1f6a53cc5d50c22 0x1462589c1b70962))) (q (q (w 0x3dc3a980eb0436 0x29ae10f8a6a8a33 0x2df228cc5191099 0x111c1df8b3f0c76) (w 0xd1a58ac5af088a 0xec29243478416 0x2364275862e8077 0xecc330802908ce)) (q (w 0x109c1e186970efe 0x11240a68117049e 0x132c3d9846d0b56 0xe3c36e874f0eb6) (w 0x1adc1518174829b 0x272c3a88093012a 0x6240c180430a8a 0x12c43608a6b0a0a)))) (q (q (q (w 0x228c28a842301d6 0x2d5c5198a15158a 0x1d3c389855d114a 0x177c00285710436) (w 0x1794538850d113a 0x5d636e8759045a 0x8b20c1c31109f5 0x1c9427d42a3800a)) (q (w 0x12c425d87550db2 0x21cc0ba82a30ea6 0xc462b885a9083e 0x211406a870d1505) (w 0x180449c84b1066a 0x1d6c38986d91782 0xabc3ac85710e9e 0xc4415986c10562))) (q (q (w 0x8b42f28a7102ea 0x8b45048754845b 0xc2a116c80f0ae2 0x174c5a2431191e6) (w 0x119e1f8817e8787 0x1812236c3c1131d 0x15ca275c60108ca 0x178428585530e56)) (q (w 0x1c3661486588ae7 0x2f04513826f0391 0x21cc49c894101ea 0x1d3c3ad884d0ae2) (w 0x22e437c41c986f2 0x1cae10582a30ea6 0x23341c389bd0c15 0xe740a38755092e)))))) (q (q (q (q (q (w 0x1be409f89248ea3 0x1834305833f098e 0x1dfe15187530b0e 0x7342b784c311e9) (w 0x108c23d849915d6 0x228c4408375083e 0xc8c1c3839b0b76 0x17843a7875b0a9e)) (q (w 0x13943a987370a16 0x2bac23d41cd8df2 0x168621185a10933 0x15bc1af85b90a49) (w 0x15342d1838706ea 0x8940db85a1076a 0x1be40e681e91046 0x1d4430584e5098e))) (q (q (w 0x1fc285874f0eb6 0x1d4c3ab8c2d0e6e 0xe1c2cd8880839b 0x1d6c23d81b515d6) (w 0x1d4c61687370e9e 0x1dfc0e6858f073a 0x6d627282a30e56 0xea4327825f0345)) (q (w 0x128c44b83bf070e 0x4fc26d819902d2 0x6d4307833f0df2 0x1d3c3ad84e50442) (w 0x15a42c78c2d00fe 0x178417f8737039a 0x1d7c15187530efe 0x26f20b4c39d0e56)))) (q (q (q (w 0x12ec466862f070e 0x1d6c0b48755092e 0x1cac15187530e6e 0x1cdc1168147073a) (w 0x131c47b41698e56 0x251435b897905b2 0x4cc2f08713065e 0x1d540b486dd0916)) (q (w 0x6d61ce875f12e2 0x674109897f0e5d 0x1be41a68bb50632 0x4cc54f8253098e) (w 0x2db40b486dd0e26 0x5a61ce81b514e2 0x18ec025844b0239 0x13a41df891f0f66))) (q (q (w 0x2944276411d884e 0x2ed424b41b5897a 0xe9423f835f039b 0x4fc0ce80a70146) (w 0x10bc36084cb0ea6 0x12ec27784f3098e 0xd341ce84e502d2 0x1b5c10b42218df2)) (q (w 0xc644c6848700b6 0xd340ce85e3176a 0x17412d425f827e 0x67412f86dd092e) (w 0xd342728169073a 0x18ba02ec13f0bc6 0x1be402e84c70eb6 0x4740a3814c80bb))))) (q (q (q (q (w 0x1ecc3e1824f0892 0xbfc3a7875b09da 0x1d4c11081690eb2 0x1743a984cb00ba) (w 0xab44f4405d8976 0x1adc06f83f8823b 0xcbc0b18165128a 0x1743aa848b0266)) (q (w 0xe740b48a710bc6 0x5360b4878280bb 0x1f2c19f877b0631 0x1d64538853703d2) (w 0x8860a6839d02d2 0x11e4127c8db0b4d 0x5343ac805d0442 0x230c1ce875f02d2))) (q (q (w 0x2c544f9405d829a 0x19fc360833d033e 0x295c35e82730356 0x181427686f914b2) (w 0x184c28986010842 0x1d6c38984bb185a 0x1402e874d0e9e 0x1d54216839d0ebe)) (q (w 0x212a0a6c737045a 0x195430d81f100e2 0x5a602e874d0e9e 0x1d54216814d1405) (w 0x940158228829b 0x8862bc88fa804b 0x1d3425d834309d5 0x10ec56b425b80ba)))) (q (q (q (w 0x1d742ef850b0aa6 0x161c3c188bd0b22 0x1d3c30286010c1a 0x1d544db8421029a) (w 0x1d52151c05d0e9a 0x1d7212dc2a304b6 0x12ec12d42a38992 0x2cc40a6425b8eaa)) (q (w 0xe1c1a2414d84b6 0xd1636c814c84b7 0x2c3c213c11311fd 0x19f4564833c885f) (w 0x3bc22b81690c0a 0x2ba4110854d02a6 0x1743a6817500fe 0x9b439a4175828e))) (q (q (w 0x11262d185a70877 0x86c2a981c90ead 0x4542ce8aea8897 0x112c39b85691046) (w 0x172c2a2854f03d2 0x434089810f090e 0x177c2c785870eb6 0x11e61ce805d0e9a)) (q (w 0x5d40a9859b0a55 0x161c294807f0ad2 0x1d5a251c39d0bbe 0x1cdc0e4844b133a) (w 0x177c2c384790946 0x11e64ff814c8897 0x1c9423c844b0db9 0xe743af8971029a))))))) (q (q (q (q (q (q (w 0x72611681c88897 0xf4c2b783f70931 0x8b62a981d90a3e 0x68c07781690c91) (w 0x26140aa815302d3 0x172c116873700fe 0x1f5423e810d003e 0x1d6c389847f1652)) (q (w 0x143f184e50e9e 0x131c0e487570bbe 0x29c40d886dd0c16 0x1d7c22586f9029a) (w 0x16645ee422d873a 0x67436080a7014a 0x1742dc8471130a 0x86c28585df073a))) (q (q (w 0x54c218816888e3 0x121c086817502aa 0x1394005801f08e2 0x1d5c2ef833f0a52) (w 0x1b7403f822d0392 0x182c2638a710362 0x112c30686f9029a 0x26144874169873a)) (q (w 0x121c0ce85b908e2 0x177c19f81691266 0x182c26381c90eae 0x53453881b10dba) (w 0xe74225860d0df2 0x12dc2754169845a 0xf4c1fb847b02eb 0x142c0b487370aa6)))) (q (q (q (w 0x6c436e81c90eae 0x1d6c0028a710bbe 0xd0c3f184e50e9e 0x182c0a6860d0df2) (w 0x1d7c02e874d0896 0xd0c0ba4169873a 0x72602e874d02eb 0xad40a980b702a1)) (q (w 0x199c33786750a92 0x14dc2bc830703fa 0x1a345e08641124e 0x6c436e81c908f6) (w 0x1be4305800514e2 0x18343f183410686 0x1d6c0b487590f06 0x139402e874d0e9e))) (q (q (w 0x5a61ce875f029a 0x5820e4c39d14e1 0x19aa0b0c345025a 0x275c256814b1592) (w 0x7f40b086dc83fb 0x166c07583b500ce 0x2bac5668a4b0af2 0x13943a7875b08f6)) (q (w 0x1d342c78591029a 0xf64230860f00ba 0x60a0fec169070e 0x1be20c1c41f0b36) (w 0x18ba0e4c1c903fa 0x1d3c3ad8579066a 0x1b720fec58f0b22 0x68c0c18a7f0916))))) (q (q (q (q (w 0x193c13588130b52 0x180c57583bf0c72 0x1d6c53884db03fa 0x163c2c884e50e9e) (w 0x1be40a6805d0e9a 0x5a41c3839d07b2 0x1d340e486090682 0x5d4306418380ba)) (q (w 0x5d60c1805d0e9a 0x5843ea85b90075 0x1be438983450fbe 0x2f042b785df098e) (w 0xff41da806706ea 0x30e4452850b070e 0x1394002817508f6 0x182c3a7875b029a))) (q (q (w 0x60c3af87e314e2 0x14b201dc169073a 0x19d401d86dd00fe 0x19041da85790cce) (w 0x5d423d83fd1782 0xd041a1860b000a 0x1d6c0c1860d0fc6 0x139402e874d0e9e)) (q (w 0xe1c1ce875f029a 0x2dec21d403b82d2 0x14dc4f185a70b46 0x1d343ad80b5124e) (w 0x1e0c3ac838700ba 0x5860b4841f0076 0x1c4c1da8aef1059 0x249c39b8409029a)))) (q (q (q (w 0x1be40b086c1083e 0xe1c3068ad10ea6 0xec3ac878302d2 0x13aa0b0c05d0e9a) (w 0xe1c306853703f2 0xec3ac878302d2 0x302a0bac05d0e9a 0x13ec23d83a707ee)) (q (w 0xf640ba84b1096e 0x584272874f0eb6 0x1be444c84c7067e 0xe1c3068ad1029a) (w 0xec3ac878302d2 0x2bda01dc05d0e9a 0xea02ec2d501fe 0xf74454414d8d46))) (q (q (w 0x5a6094872282c3 0x5bc13284a90d55 0x5a4394819502e2 0x1ca42424175812a) (w 0x135c26e8a408307 0x138426f8a408393 0x17c15580c883fb 0xd2202fc6ab00a6)) (q (w 0x1eec08683590176 0x2543948351098e 0x1d9c04b81fd0f1a 0x25c0fe878d153a) (w 0x20435540bb898e 0x7240ca817502de 0x1ba40b4809703fa 0xcca064c0930176)))))) (q (q (q (q (q (w 0x99435584a701fa 0x29405181911482 0x25c04a8729014e 0x24c05d86e902d2) (w 0x2ec24280c88177 0x290205dc0950e52 0x5cc0b782b900be 0x25c0cd83db033a)) (q (w 0x25424280bb0126 0xb6c4ac405f8e52 0x290413286ab0bf6 0x17c05380a50146) (w 0x25c04a8729090a 0x58431c405f8126 0x6dc4458280812f 0xaf41a68767119e))) (q (q (w 0x3f4374805f0962 0x18e2052c1010076 0x183c30684030472 0x60c0528ae48177) (w 0x17c0bf816f0e52 0x2ae459f40a582de 0x21943cb40c98c1e 0x12c426380a710de)) (q (w 0x3840c28199032a 0x29602f816f014a 0xfd4085827f0b05 0x1e5c26184370186) (w 0x1aac02f838516de 0x10e2070c2df014a 0x1b434080c30816 0x17c07081c90f2e)))) (q (q (q (w 0x17e16f80a50d56 0x1e3426d8b6f0f2d 0x7202fc05f0886 0xb34447406d813e) (w 0x38614f82188187 0x1a0c3f6814b0449 0x2afc1a0810f0226 0x12ba080c1f31092)) (q (w 0xa2414a416989ae 0xd0c146859503f2 0x60e19c860482eb 0x720c2c1c10c0d) (w 0x10640ca41919536 0x4e400e419b8332 0x3dc44941418282 0x15bc1ba8b1a8383))) (q (q (w 0x15402983188393 0x180c13882f083f3 0x76c56541fd8676 0x86633388ba83b7) (w 0x21d422d84430f19 0x18443b2422d8976 0x147c0f08b408513 0xf0431b85850706)) (q (w 0x1514129821111d6 0x84628588610a8e 0xaa4146c0610339 0x246c37d899f034e) (w 0x255c27a882b0826 0x15442e985d90422 0x69e4a487650912 0x69c2ec82890eed))))) (q (q (q (q (w 0xa262a8871e834f 0x2f8422f848d06d5 0xf4c12e8207101a 0xdd425d85d90b32) (w 0x1a6c14483830782 0x174c4a483eb034e 0x67214ac5510a16 0xaa437d876308ea)) (q (w 0xf4c4cf84c70996 0x18dc1e084ed0b32 0x176425d842d052a 0x69c34d89490ba6) (w 0x166214ac5510a16 0xfc12983830782 0xaae2e9888d1682 0x267c154819d0df5))) (q (q (w 0x209423984751236 0x13942e985d91056 0x154428581a70d36 0xa5614a8949091a) (w 0x161c14a892b0ec5 0x154428581a70d36 0x84c3e78ab0834f 0xbac0768bb8852b)) (q (w 0x50e171814285b7 0x50a171c5851681 0x82c1e18b430eda 0x1db2178c5510a16) (w 0x12344fd4333950a 0xe0e14a88ea868b 0x22d414a876d11d5 0x25241078597054e)))) (q (q (q (w 0xa562a8850b0d36 0x252206fc0df1619 0x61a1c2c147113e 0x2acc494800d02f2) (w 0xe144ed83970072 0xb8c31b84c504ae 0xf041e584170a96 0x176414a85991236)) (q (w 0x1a6c27289810ba6 0x61e0d385510a16 0x174c1a289290da9 0x39c06f42958aa2) (w 0x294c2e8829508a2 0xf041e582e304ae 0x26042ec89830b32 0x142c34d82f109ca))) (q (q (w 0x2c0206fc5d30aa2 0x9f40f183c10016 0x176455586a10c6e 0x39e2a8850b0ba6) (w 0x246c2a5831302bd 0xf401982e304a6 0x26042e985d90702 0xbc42a8850b0d36)) (q (w 0xf045a78598807b 0x39c01e83970e7a 0x3c27289810926 0x142c34d82f11292) (w 0xf606f85d30aa2 0x152c1e9841713b5 0x61c06f803d0666 0x176434d894905e2)))))))) (q (q (q (q (q (q (q (w 0xf60d385510a16 0xf2c55984c50311 0xf4a06fc0390782 0x176406f899f0706) (w 0x255c30885510a16 0x23ac2368188830f 0x151c2a282130f26 0x12340738039030e)) (q (w 0x154428585d90dce 0x255c30889491302 0x51c249894881cf 0x61e4ab861101ce) (w 0xf4a0f1c37514b5 0x142c2ec81e301be 0x39c2a8874100fe 0xf4a06fc9570c22))) (q (q (w 0x9f41e08a9f08ea 0x37c55586a10c6e 0x17640078949030e 0x37e2a8850b0ba6) (w 0xe5a073c3810021 0x37c0d341878022 0xf60d382f1007a 0x25ec3b0846b0a8d)) (q (w 0x82c2aa85d90b6e 0x1d8423a814281bf 0x176418d83190b9a 0x50e2aa89fb0416) (w 0x82c00785d90405 0x69e2aa80df1526 0x79a0f1c27b018d 0x259c06d81e30cd2)))) (q (q (q (w 0x8f41208053011e 0x82c00781a71762 0x2c9c4cf841b14d2 0xa9c48d87610b9a) (w 0x155401e80df0286 0x36e0ad834680a7 0x1d842e68b2700a6 0x15544fd82a71236)) (q (w 0x25b2029c0df0286 0x69c11e8ac103c6 0x1024105800f01b6 0x27ec23a88eb082a) (w 0x1f24030855501be 0x82c02988031382 0x21d43b340538aaa 0x36e0298765007a))) (q (q (w 0x1d8c066836b17e9 0x1dac06d848f0912 0x336029803d0ece 0x184406dc8750ec9) (w 0x14c01e87670866 0x10943b24053819a 0xec2ea84610fde 0x2132066c767106e)) (q (w 0x210c3b28a7901d6 0xec06687630886 0x14c3b38739106e 0x2ff43b340cd807a) (w 0x229c43640df807a 0xf43b385710076 0x2a6c3fa86ae8287 0x229c4a786c3150e))))) (q (q (q (q (w 0xf407581430baa 0x1ce406f8765091e 0x2fd406686df00a6 0x1bea06fc03d0ece) (w 0x33436f800f0aea 0x1d9c06d80df0ec6 0x4f404f40cd807a 0xd8448682c0813f)) (q (w 0x195c2dd895281b7 0x184448685f301b6 0x74043800f0bb2 0x59c54d8163024a) (w 0x14c5fa80eb1342 0x253c35c40db819a 0x1b6c30883790e32 0x334029800f01b6))) (q (q (w 0x1b145cd87bc81b7 0xec2dc85bb10c6 0x18444cb85f30bf2 0x33401e85d901b6) (w 0xa4c38140db80a6 0xf406d86e90c22 0x184441940db819a 0x21b401d40df8baa)) (q (w 0xde42b886db01be 0xf406d848f0dd2 0x299206dc0cd00a6 0xf4066884d0c22) (w 0xea06dc0db01ee 0x36e06680db01be 0x20a400e813b12f9 0x37e16885d505fa)))) (q (q (q (w 0xed2036c14100d9 0x49603f84f102fa 0x120a09dc8750e85 0x50e18c85cf0112) (w 0x56e029803d0275 0x17642268089063d 0x74109881082fb 0x4cc0be894500da)) (q (w 0x50a036c0cd091a 0x4fc2ec8929069a 0xf403688768287 0x20dc44388d280db) (w 0x131c27083d30bda 0x173418c808913b6 0x2774494834d0076 0x25f44c440898bb2))) (q (q (w 0xec2ea82d105ee 0x3340ad806d106e 0xf403680890e06 0x1c0a044c0cd02b6) (w 0x33404488750286 0x109401d4089807a 0xbf441b803a8287 0x1b406680890282)) (q (w 0x22409f870302b6 0x1e32036c0cd007a 0x20dc01e806d028a 0xd6c2f689448113) (w 0x28d4109869b003a 0xd3409587cd0632 0x1ba430585870e06 0x22442d878d0996)))))) (q (q (q (q (q (w 0x22603680cd007a 0x2243a18bfd0e7d 0x2260368053007a 0x175417b80eb0459) (w 0x1b4044803b05a2 0x1c02036c0cd007a 0x216c3a0408981be 0x334044803b0f2e)) (q (w 0x14c06d806d007a 0x130c2608010807b 0x14e41b86f68023 0x5fa036c6110865) (w 0x12240364089960e 0x3362ea878080db 0x189a06dc98914ed 0x142c38f85670066))) (q (q (w 0xadc11e40df8aa2 0xfac1444141840e 0x56e2f585550a16 0xe5a0bec405167d) (w 0x2ad41f580ad127e 0x15542ec85d30a16 0x78e16e8ae0834f 0x23920f3c7090079)) (q (w 0x12ec27286ff034e 0x2be43c541a783ce 0xdf436a42038dca 0x8b600786e70c22) (w 0x2be4120c79b00b1 0x69c1018555045a 0x130c0c341a78aaa 0x12c2af41878982)))) (q (q (q (w 0x80e162830b0612 0x15c437485d31549 0x150c068422d8ade 0x21da068c91b053a) (w 0x69c03686e71292 0x1b443b86e684f7 0xaa40ce4289834e 0x267c36a847508e6)) (q (w 0xe5c1e083d30b32 0x174c2858ab507d6 0x1b9c2aa85d90512 0x9ee0d3827b00da) (w 0x17d4068c0d107a5 0x12e44a486a50bb2 0x1cc42db848d0b72 0xa260d3855504f6))) (q (q (w 0x213c42684530661 0x2adc0b142938ae2 0xa24036879315b6 0x123439885b71792) (w 0x69e2aa81a704f6 0x9ee4a488730f2d 0xea144c1310039 0x1c0c45b829590b6)) (q (w 0x1bdc00785751292 0x69c13d82a78aea 0x3c153427b801e 0x2adc04386c8854f) (w 0x3ac0b18167129e 0xa1c1bc82c5175e 0x12c415387970e82 0x69c01e894904f6))))) (q (q (q (q (w 0x22dc2f7885c84f7 0x9ec36d86e70c22 0x1224373427b834e 0xa1a13dc27b091a) (w 0x216c42082878962 0x110c0d387410a1a 0x1c02153c27b0f16 0x1544108882b015a)) (q (w 0xa9c3cb85d30a16 0x69c01e82ff0bb2 0x175414a42a784f6 0xa5630885d90be6) (w 0x184435e894d0d7d 0x19c37b8379001e 0x1cfc5fa80eb02ce 0x175401d8863052a))) (q (q (w 0x184413d85d90be6 0x29e214ac1a7054e 0x216c01d850d0606 0xa5424786e50db6) (w 0xa560d382a704f6 0xf041f681870311 0x4c005810b072e 0x1544108886b0de6)) (q (w 0x123c37485d30a16 0x184401e82ff0bb2 0x289c5874013834e 0x2bec18a81ab01ba) (w 0x61e20280dd8ef2 0xec22182450f46 0x17bc3c685f30baa 0xf42ec85290026)))) (q (q (q (w 0xa54153861104f6 0xc2c061830e8027 0xa244bc40c38ef2 0x1de419d85f68423) (w 0x844093897884f7 0xa2643a80128423 0xea14ac12d13ed 0x2a4410842a79362)) (q (w 0x12ec381812d128a 0x4c144842d001e 0x642108c48d1292 0x205c0828b5b12b6) (w 0xbc609689448323 0x2ad441580ad0dfd 0x1e34056c50b0aa2 0xbfc2ec85d510ea))) (q (q (w 0x8440d384e5007a 0x174c05642fd8026 0x84427282ff0bb2 0x2b601e81a70026) (w 0xec056885b0f19 0x8440d3873f05fa 0x79e0f38012815b 0x297c01d40ad815a)) (q (w 0x15bc155822c8423 0x142c0d3842d0b46 0x1ba455a85870aa2 0x4e05680130512) (w 0x4c41583a101b5 0x69c01e82ff0bb2 0x15442e981e70dca 0x4e05682890dd2))))))) (q (q (q (q (q (q (w 0x2b607880f904f5 0xea06dc3a30d41 0x41401d41a795ee 0x44437836e83cf) (w 0x8b608b86fe8023 0x276213dc8a30e81 0x2d543c54017802e 0x1184212813a8513)) (q (w 0x1e5c21287428277 0x1d045fe874285fb 0x21bc26080168607 0x14643c643138986) (w 0x5e00d80168663 0x26aa00dc4410a0d 0x2182199c84d01d6 0x1b841f985fd04ba))) (q (q (w 0x741cb82d5078a 0xbfc2ea882b0a16 0xcca12ec5d9007a 0x4ec3cb88730962) (w 0x18444a480cd0026 0x4ee2ea85d90be6 0x3bc13d883510e5 0x2b3c1bc840501ea)) (q (w 0x1c243bc87970f36 0x184409d82890606 0xf42ec89490be6 0xec06685d50026) (w 0x4ee201847a819b 0x36e2a8850b01b5 0xde4426895d1281 0x4c0a38bfe84f7)))) (q (q (q (w 0x9ec01d4289819a 0x7843fc82f284f7 0x20ac23783a104ba 0x142c2a880df04bb) (w 0xa243c5827b0f2e 0x175401e82ff0bb2 0x100206fc03b019a 0xd84130833f0d0e)) (q (w 0xf43c68117137e 0x175406b88b70026 0x29e2144c61112ae 0x4c01e8acf01d6) (w 0x18444ab85d501ae 0x1afa181c03b01be 0xc0c1308407158a 0x175406b828906f2))) (q (q (w 0x37c3088957001e 0x2b3a130c0130076 0xcc439f428981d6 0x22dc06b895704c2) (w 0x175400980df0c22 0x97424940df8076 0x51c01e82ff0bb2 0x139406685d50026)) (q (w 0xec2a8850b01be 0xbf443a80de84bb 0x37c272801304ba 0x25643f5425d8076) (w 0x1c0a130c48506b2 0x2a3413082fd90ea 0x745e485c50b9a 0x124c0ad88290f72))))) (q (q (q (q (w 0x13940668013028e 0x35c2aa800f01be 0x2ffc12e803b0baa 0x13940668013028e) (w 0x15dc52b40cd81be 0x56e2bc860081bf 0x163c3ae425d8186 0x288c10f8c268607)) (q (w 0x1d02199c779147a 0x21521a2c797106e 0x1364578847f021a 0x12e406843478736) (w 0x183a1b5c5b70b72 0x110424084c70686 0x19aa1b7c03d0bb2 0x2d1c19c836f138a))) (q (q (w 0x116c01e80cd058a 0x12ec4a8810d1366 0x21d43d1874301ee 0x33401e8779003e) (w 0xc5c365436f8026 0x4344bc870300be 0x33400980f70e52 0x4c066874312a2)) (q (w 0x17d202fc36f10ea 0x17c2aa878106d6 0x17e06682df0bb2 0x180419d85610cd5) (w 0x7c4d984bb168e 0xd04243844f003a 0xc34424810d0686 0x209420b854b03d2)))) (q (q (q (w 0x51c3bc8bc901a2 0x34627282c505be 0xdae07b85170cf5 0xcec1b588730f45) (w 0xd0c1a084bb168e 0x26b4086830b061a 0x86c1628529082e 0x50644a814086d7)) (q (w 0xdac2cc829d04a6 0x1764068853d0a7e 0x33416f8013007a 0x5021b5c55500be) (w 0x5061298207056e 0x23c15f832b0479 0xb1416f8147047e 0x2c40ce82fc811f))) (q (q (w 0x23c5d882bf06ae 0x10fc23a84730742 0x9fa047c2df0282 0xa04017858107de) (w 0x26e0e8809b0486 0x183c09b84c70549 0x26c35580a502de 0x98415d8359067e)) (q (w 0x17342e2800f0e06 0x23e047820d1122 0x744121802d0501 0x121c09b801d118a) (w 0x8342e5800f09c2 0xcdc0c5841c805b 0xafc1ab87eb087a 0x10fc270802d090e)))))) (q (q (q (q (q (w 0x23c1e088250b02 0x17641b5869b0b96 0x3c02f84e5028e 0xf406682fd0aaa) (w 0x34434d402d8026 0x176401680d70b6e 0x17c0668013007a 0x1084587402d8aaa)) (q (w 0x1e8c3a189510226 0xf425d80f710ea 0xb60168013019a 0x33416f82ab0a3d) (w 0x222c2a8850b0ba6 0xd6202fc4bb156a 0xe5c1e0899f053a 0x142c2e9805f07d6))) (q (q (w 0xb60168ab50aa2 0x24c423f84091481 0x43438184db03f6 0x23e578885480bf) (w 0x23c52081fb0e05 0x33407b883700be 0x122430889350026 0x1d0c0fd805280bf)) (q (w 0x14c1a3823080a7 0x33407b893500be 0xd1430884890026 0x332029c0cd0026) (w 0x1b43cb83790526 0x5bc34e405380a6 0x74c23a84730e02 0xe5c1e080db07a6)))) (q (q (q (w 0x3c3c083eb0d6a 0x174c2ec806d1072 0x17e02985510a16 0xe6c5d188670e01) (w 0xe41cb800b1396 0x6dc3fc86a101b6 0xf417f85d9119e 0x142c2e980cd0026)) (q (w 0x17e02f80530aa2 0x17c24486110bdd 0x68c53f405380a6 0xb6016805280bf) (w 0xd8415f8ac50d8d 0x1e3419883790e7e 0x255c01680130c22 0x124c3c040538c22))) (q (q (w 0x14c2e98013028e 0x176437f8a3b005a 0x142c2e9803d05fe 0x14c3c58ab50aa2) (w 0x14c3c58a01005a 0xd0c11c402d805a 0x45c07b853880a7 0xb401e80cd00db)) (q (w 0x136c3c640138026 0xfac1cb402d8e06 0x17cc2e98558807b 0x2402047c0130bf2) (w 0x261c35f409b8bb6 0x1c3c1b086bd055a 0x184437b80130e8a 0x18c4108216814b))))) (q (q (q (q (w 0x4fc2e7831906be 0xcfc59f87390fba 0x131c26684c90f96 0x20242bc85771132) (w 0x2d8c216873f0dee 0x4c3a287470e76 0xa12052c0a50e82 0x1aa2066c6210cb2)) (q (w 0x205c082895b1536 0x35e220845a81a3 0xea06dc12d02c5 0x3cc0a94105922a) (w 0x259401d414180ea 0x746002873e8317 0x23f406080570325 0x2072060c851012a))) (q (q (w 0x25dc1e8847f00c6 0xb5401d40638266 0x164450885a6840f 0xb1c49c82da847f) (w 0x2b92130c2dd0672 0x121415e88fd031e 0xaae2a987c484ff 0x5860b08429076d)) (q (w 0xea0e7c1cf0075 0xbd401d42d59352 0xbe617c803a85eb 0xea190c3210075) (w 0xbdc01d432b8f6a 0xbce179803a85ef 0xea085c2df0215 0x3fc01d41098212)))) (q (q (q (w 0x41e083803a81ff 0xea198c5d50075 0x75401d43378bae 0xb46168803a83ab) (w 0xea169c2d30075 0x77401d41d783ae 0x7860f0803a83bb 0xea1a2c8b30075)) (q (w 0x25bc01d434792b6 0xdbe4e3803a86d7 0xea1c0caed0075 0x277401d438390a6) (w 0xe764cc803a870b 0xea1d1c9ab0075 0x2b8c01d43a7955e 0xf6e400803a87a3))) (q (q (w 0xea1eecb1d0075 0x2ce401d43eb96b6 0xfbe531803a87db 0x18b21f9c57d0075) (w 0xa4401d43f585be 0x100640a803a8523 0xea133c2670075 0x20fc01d44079296)) (q (w 0x102e414803a8813 0xea209c6690075 0xf9401d44158fd2 0x105e45b803a87cb) (w 0xea20cc8af0075 0x15fc01d441b91ba 0x10964c4803a883b 0xea219ca770075))))))))) (q (q (q (q (q (q (q (q (w 0x206c01d44399302 0x10f6565803a8877 0xea21fcb110075 0xb7c17141db83b6) (w 0x17602e803a85bf 0xea0c8c1910075 0x34401d42e39326 0xee155803a81a3)) (q (w 0xaae22e85af1075 0x78a225c2b30451 0xf5e5e08aeb07ae 0x11462bd844d8ae2) (w 0x1e32235c7710f22 0x11b60f3827b07a2 0x14243368c391131 0x12dc25f85b10ca2))) (q (q (w 0x3e422984570396 0x1e443b9883d0c0a 0x28bc162821b0ee2 0x1e4412a40f98ec6) (w 0x13dc33144578ee2 0x1f5c15d810315b6 0xcfc1ad83590dfe 0x11be390810d0fa2)) (q (w 0x66405884f50dc5 0xadc0b8819b032a 0xdf41ac88bf0fd6 0x2ee56680ba8163) (w 0x2c419f860f0406 0x51c3b887910dfe 0x11b4390846f145e 0x115c30085770ec6)))) (q (q (q (w 0x1d8c23680f90672 0x11b43b8879108a2 0x1f2c089867a8163 0x3e63e888490472) (w 0x2dc05c862313a9 0x5440a981a300d2 0xac12a845e80d3 0x191433080691366)) (q (w 0x3e41a1861f0cd6 0x86c3b8879109ca 0xcec19c82c501ee 0x2c437288cf0f82) (w 0x2cec13340698ec6 0x1c843c886ff08f6 0x100c2d78b3d0ee2 0x1394306860f0616))) (q (q (w 0x99a05cc0690ec6 0x1ec36340f981d6 0x3e40a9833f117e 0x1c8403480b90dfe) (w 0x149205cc0b10dca 0xdd419b81d706d6 0x180422f878d0ade 0x4ec307419590e6)) (q (w 0x9ac409419b8c1a 0x22fc36385ff11f2 0x12dc25f819b067e 0x13943c88771032a) (w 0x2e4116872101f2 0x1a405886e50ec6 0x1fac0a6878d1272 0x12fc0cd833f06b2))))) (q (q (q (q (w 0x8b407c8195096e 0x2c437280690172 0x1dc4390879109ca 0x22ac0d140698ec6) (w 0x4a421940b18666 0x1b940f3841507e6 0x9bc11480670162 0x1d741df864b0c06)) (q (w 0xdb459f8a270cf2 0x1e442728359055a 0x12c4034873f0ee2 0xd0c19f84bf096e) (w 0x2c63b186ff0682 0xc543b9845315f5 0x163c5e089270bfe 0xcd4338868d089a))) (q (q (w 0xd0c1a080b1145e 0x1cfc3b187710f22 0x12fc0cd84bf00d2 0x1dc43c884e5096e) (w 0x9cc3c888f88163 0x1d8c05886050c02 0x2bc022830c8173 0x1a0a022c2c5015a)) (q (w 0x116c3f6844700e2 0xed2022c605008a 0x2c5407cc3fd0d1a 0x8920a6c2e708b6) (w 0x54a0cac7ed015a 0x6fc173814d1366 0x19ac05c8045032a 0x1dc43c883430682)))) (q (q (q (w 0x1cfc30282730ec6 0x2c4300857700d2 0xce405680ba808b 0x2b630782731092) (w 0x2e6139879101a5 0x24dc0678903073d 0x2b5c0f889bb0b1e 0x2b405c8ac9064e)) (q (w 0x183411c859d0b1e 0x18044398577008a 0x1dc43c880b10c0a 0x116034873f0ec6) (w 0xd8a034cafd1131 0x2a7c1ac831d0b76 0xdd4056c50b0bc2 0x182c19f85870ad2))) (q (q (w 0x1e3c2f08afd0c1e 0x13944a8810d00d2 0x1143b887210f22 0x21343c68c2d0bca) (w 0x1a43c740b181ee 0x1394058873f0ae6 0x30b402287710f22 0x1a607b884d0f1a)) (q (w 0x163c1b682e10c19 0x25ac290406980d2 0x169c1da85b703d2 0x89c1ba81b70ade) (w 0x112c4098431130a 0x1794159807d129a 0x24ec1da407d8436 0x40c02040b1844e)))))) (q (q (q (q (q (w 0xdcc3fe86ac8083 0x14942dd8a670082 0xdd405f40418a16 0x19c03889030082) (w 0x166c3c7850b0162 0x1dc43c885870b12 0x1060df81b70ade 0x1c41d78903017d)) (q (w 0xe2415c89ee8173 0xc6416c82d706e6 0x2e411381e90636 0x18342d3833f083e) (w 0x1c843c881bf0082 0x1061b68c2d0ee2 0x8fc2d385890ffd 0x8a402380770172))) (q (q (w 0x78a05ccaa70446 0x2e40208aeb05de 0x1b1c16e82ff06da 0x30b4226878d00fa) (w 0x78a020c7910ee2 0x231c05dcaeb1782 0x1dc43c882ad1422 0x24ba0a6cc2d017f)) (q (w 0x6dc3c7855b0c3a 0x2e42d985bf0bc2 0x1e340a6836d0082 0x1a422682dd0dca) (w 0xbfc3b887910bca 0x10610d8c2d008a 0xa4417a89eb0dc9 0x236c02282d1066e)))) (q (q (q (w 0x10413d878d0832 0x1e32020c0450e42 0x10439f827b0802 0x22fc3634069808a) (w 0x1f2c2d3833f0862 0x15cc3c780bf0b12 0x1cfc034846b0f1a 0x1060228c2d0082)) (q (w 0xb1418688471819 0x6fc0dc88490682 0x1e3c0f987710f22 0x185c3c740458026) (w 0x2c12022c0450026 0x16944c883251422 0x182c30686031782 0x1043c540698fc6))) (q (q (w 0x174c359878c8173 0x4c308822f0f1e 0x2fe3c580b90f2a 0x1c6415689870d8d) (w 0x1f620a6c72106c2 0x1844009878f0b12 0xbe20dcc795032b 0x108c46041e385a6)) (q (w 0xecc1d884b7088e 0xfca111c45f08ba 0x2e440af422d8962 0x1b4c4e489f4845f) (w 0x13d4243425584ae 0x28e43ed42e18906 0x12ec05c42ef86f2 0x13b411f82a28173))))) (q (q (q (q (w 0x181419c86010842 0x43455f42a3885a 0x594033822685ff 0xc6e405878c844f) (w 0xc9e009878f0eee 0x6e43c588a11131 0x8143ca80130f1e 0x1e3415d8246840b)) (q (w 0x17b443a834b08ee 0x814193815d02b2 0x1e540dc878b0e42 0x5741e1831a82bb) (w 0x6e43c580130f1e 0x2cfc3e5415d8f2a 0x91e26484cd040b 0x202444c85790aee))) (q (q (w 0x1dc43c8842d0637 0x5743b181b90f16 0x5763ca80130f1e 0x91a193c1b71579) (w 0xf542d188990af2 0x1e342168557007a 0x16cc3b887910d66 0x1e2c2ee87630b7e)) (q (w 0x4c3c785890372 0xeaa01ec79502ba 0x17a40b2816301fa 0x91e0ae8795007a) (w 0x4a41d586191315 0x4c12381230fae 0xf42f385e90bba 0xf637f815d0f2a)))) (q (q (q (w 0x19bc30580df0c01 0x2eac1a084bb138a 0x1e4416285890a06 0x1cfc0dc878b0ee2) (w 0x1e54009878f007a 0x2634554819c81bf 0x5761a6812b0632 0x1e3c44c84c71142)) (q (w 0x1e2c3ca803d0026 0x10fc4b4403d8372 0x226437f87d7098e 0x10cc0f081dd04ca) (w 0x1e3c390880b0f1a 0xb4c0dc878b0026 0xbcc3ca833105aa 0xf43b180df03ce))) (q (q (w 0x1ab42488a9a807b 0xb5410382f303c2 0x10419b85e503ce 0xabc2c640df807a) (w 0x21fc442804e8373 0x13e07984cb16d6 0x1d2a0dac1b50d11 0xcd43024247814a)) (q (w 0xc0a1a5cb8705ab 0xd2c06a85ff13a6 0x7f42c8858f0176 0x2ee07b860b185a) (w 0x1b6c39d87470872 0x1d1c05d40d58e8a 0xcd205dc6db0e76 0x7f630085a904d6))))))) (q (q (q (q (q (q (w 0xefc218864f00bd 0x163c2328aeb03fa 0x183c3058c2d0686 0x282c272873b0e8e) (w 0x180c2bc82d480bf 0xd0c305858f03fb 0x282c05d805f0c1e 0x1cec3a380d50e72)) (q (w 0x62202fc8990db6 0x1d0205dc0930212 0x1bda02fc05f16da 0x1c3c5b687410aea) (w 0x4c3a581d100be 0x67202fc8990e8a 0x18e445685af120e 0xd3c150873915ae))) (q (q (w 0x1cec3a382830532 0x12ec3008b4704e6 0xa8c21c40d583d2 0x2182141c4bb0e76) (w 0xa0c285854701aa 0x18344f1891c81ab 0xa0c39c80d50b0e 0x132426686010dee)) (q (w 0x17c263873b0976 0x2bac09d40d58bbe 0x1cec3a383d900d2 0x4ee2b7846100be) (w 0x4ea141c3d907ad 0x142c2a2838701aa 0x19c062413b8bbe 0xa841d883b30862)))) (q (q (q (w 0x151c5f18215052e 0xaaa062c545070e 0x2eb424586db01ee 0x28dc51880c50872) (w 0xdd401c81b7007e 0x131c09d851d0a3e 0x2f8c06a874100be 0x25da01fc5df0a16)) (q (w 0xbec0e040c58916 0x724111413b81ee 0x1d1c61682830276 0x4ee36d80f70e76) (w 0x1d0402f84c7018a 0x142c2a2838701aa 0xfc19b85b90bbe 0x23b408688ee818b))) (q (q (w 0x1ce410a829f0542 0x7a401f8337018a 0x17c2638be30a8e 0x134a01fc5df0a16) (w 0x2bec222813b07fe 0x1bdc0d5869f0fbe 0x28bc1a1866b0cce 0x14343a3873913c6)) (q (w 0x177c294846100be 0xcdc2dc80d50e82 0x31601f85870c1a 0x1bdc1af8a850d61) (w 0x131c306833f018a 0x16e401f858700be 0x94c16f40c58b76 0x13ec20683e30b32))))) (q (q (q (q (w 0x30b443841c98916 0x2b3439d87470276 0x72402f86db01ee 0x142c230805f098e) (w 0x31401f80d50e82 0x177c1cd882a81ab 0x147c09b8a368277 0xaa42b7819d0a3a)) (q (w 0x20ac2cc80690742 0x177c285873b0e8e 0x161c30686f7067e 0xfc02f84c70276) (w 0xfe06a8439018a 0x316040813102bd 0x14ec23f81cd090d 0x4c2638ac30632))) (q (q (w 0x15bc5e040d58bbe 0x2b341ba847b0a4a 0x11040ef80f708ba 0xdc419686db0b72) (w 0x84c1078b53090e 0x1cec38787470a76 0x177c2858461098e 0x5bc18c84e50872)) (q (w 0x30b4263834d12e6 0x17c52e80d50dee 0xe44536403f807e 0x78419b81090312) (w 0x4ee485845e81ab 0xd0c1a084270cf5 0x1f4447680f7145e 0x4f436d86a901aa)))) (q (q (q (w 0x1d1c37b812d026e 0xfc39c850b0a52 0x12ec0cd4137821a 0x34c2bc8aeb0c02) (w 0x30b4230873b0e8e 0xb2c0fe82cb0472 0x1834201803f0e72 0x1d1c39d823900be)) (q (w 0x1a540d686768393 0xc2c02582010cbe 0xb140e441ad8612 0x183411c8403035a) (w 0x143439d8747185a 0xfc39c852900be 0x72607b8202835b 0x26ec293837b1871))) (q (q (w 0xb1405787730fda 0x3dc21341cd945e 0x111c3ef81cd0db6 0x19ac0d58afb0882) (w 0x1cec3a38069145e 0x1ac15a41cd8e72 0x121c3ae838706da 0x1ae2bc8441088a)) (q (w 0x93422780d506e1 0x10c03585b10586 0x131c0cc850b0e1e 0x1bdc0e68337026e) (w 0x199c33a85df067e 0x1a42bc866b0356 0x1d1c02f86090e76 0x1ce40d683410686)))))) (q (q (q (q (q (w 0x1ae294850d007e 0x35661c8c1b167d 0x186c09bc447187d 0x6ac03580d506f6) (w 0x30b403485790cd6 0x14a4286873b0e8e 0xd041a1805f0c12 0x1ae01f8739035a)) (q (w 0x1324266875d17ed 0xd04035874101ab 0x1ce40d686090686 0xfe02f873b007e) (w 0x1d142c4873b01a9 0x168c136866680d7 0x134c214869f0b4e 0x122c27d40d588f6))) (q (q (w 0x1cec3a380d4835b 0x2baa06ac58908c2 0x3dc19b851d0ade 0x14c40d685050db6) (w 0x156c263841f0752 0x126c52a8375159a 0xfc3a2858900be 0x183419f824f035b)) (q (w 0x1ac3a0858901aa 0x1ae01f874500be 0xcdc0b680af01b1 0x186c28e863f060e) (w 0x15bc128866b03fe 0x168c13680470c1a 0xdec2d685ab0a0a 0x190429b83b506ea)))) (q (q (q (w 0xffc61c8a290846 0x1d1c2ad806b0772 0x1d142c4805f0e76 0x6841d2406b807e) (w 0x26e2ed84890136 0x1d12035c0a500d5 0x1efc36d40d58f96 0x1ce437b838504be)) (q (w 0x3541a083250652 0x10b411f40d5898e 0x10a40d6847a8343 0x1cec3a3823f07f6) (w 0x1ac0d0874108c2 0x29402f803f01aa 0x26a01fc24703a2 0xbe202fc0130796))) (q (q (w 0x10c587406b83c2 0x26e3a380eb074e 0x178c2278139090d 0xcdc04d838281ab) (w 0x2aea0d0c03f0962 0xac0e5844506ee 0x3dc0e0845b08be 0xc3c0fb80d2835b)) (q (w 0x2e4a069c1131592 0xcf41258ad70f96 0x3d406985490cfe 0x1ce447c89d7085e) (w 0x1cec3a381ad0342 0x180430282730a1a 0x3420d0c03f0962 0x34636d8291040e))))) (q (q (q (q (w 0x2eac3a2801b01b9 0x1d1c58780af0cd6 0xfc258850d0e76 0x12c3e8401b87ee) (w 0x4b4072404b9092 0x12c19f86f70362 0x1ce406883390036 0x122c57f8aa114fa)) (q (w 0x9cc26c81a10db6 0x14302873f0c02 0x8c41fb80a50e96 0xfc25884c30982) (w 0x12c439d82a28037 0x34600d8741007e 0xe601c83e90111 0x1bdc044c4850d31))) (q (q (w 0x3440f382f303ba 0x6c052870f0db6 0x16bc4e783ce814b 0x26dc08a8459072a) (w 0x10bc47c80ef01a6 0x9cc3a383830e72 0x26c21086010c0a 0x9cc21081ad066e)) (q (w 0x1cec3a386050c02 0x1d0401f84b10a1a 0x2c3a00dc0a50036 0x22c417c403f815e) (w 0x3ac0db82f28137 0x146c2d58be90526 0x6c3a183790a2a 0x6e00d87430ae2)))) (q (q (q (w 0xbca003c0070f45 0xd0c5dd40a583aa 0x25d42d9807c81a3 0x6a072c21b0bca) (w 0x44c30a41158802 0x11c4ea41a1821e 0x19740d088ed17de 0x2b1a023c2850ca2)) (q (w 0x1d8a0e6c343145e 0xb1402341d1800a 0x101c58983f283bf 0x1e3439081e704ce) (w 0x6a0fbc6ff01be 0xa1c10841ff8486 0xbcc05281e10f2e 0x59a100c107028e))) (q (q (w 0x41c100848b068e 0xfac00e410783ee 0xdbc38042018916 0x7dc08382010d6a) (w 0x4c46048164820f 0x64624681908403 0x83e2db85cd05ed 0xbcc1ac81b704b1)) (q (w 0x57c03380850036 0x1052109c13103ce 0x1e5a10ac131010a 0x16b41488407064e) (w 0x6c0f983090586 0x112a10ac33f042a 0x57c0db86c900ce 0x4c40f38407018a)))))))) (q (q (q (q (q (w 0x153c032829c818b 0x196106836b0476 0x3ac03281b71211 0x21401d815f0f2e) (w 0x177c1d080c50036 0x84c09882150f32 0x3160eb801a80cb 0x1d9421d80550829)) (q (w 0x7dc083813100ca 0x122c0f38a9a80ab 0x1560fb810700aa 0xab42f284e50c85) (w 0x41e08c872c80cb 0x101a032c06500a9 0x19c0328229036e 0x108458a40658036))) (q (q (w 0x7841794119834a 0x4c41f786fd0e06 0x79c0af812d024e 0x19602a81f700ca) (w 0x101a109c1e10879 0x844355421583aa 0x57c09381310976 0x15410a81e707a2)) (q (w 0x99a108c1f700ca 0x8560a383e503ce 0x101c0db87db0e05 0x85437e80ff0702) (w 0x194108808b010a 0xf72032c0550976 0x139430981e707b6 0x2140d940ff8962)))) (q (q (q (w 0x4b452283eb128a 0x21d43d0889905fa 0x176c2468013001e 0x7dc02a8065141a) (w 0x2514042801c8367 0x12342ed87848423 0x6cc0eb8406842b 0x6cc0c880fe8367)) (q (w 0x1a1a07fc05503ee 0xa441b0835b05a6 0x139430981b3880e 0x15603287a700aa) (w 0x19609381310f11 0xde4286822d054d 0x7dc0c880ff00aa 0x11841048b5080ab))) (q (q (w 0x1402a40ff80aa 0x6bc0ed80888323 0x2260c880ff05e6 0x3fe2da85c905ed) (w 0x6460bf84a507e5 0x2820ebc7850035 0xdc4d183f1165e 0xf6c12b83dd02fe)) (q (w 0xde17981b30236 0x208454d85ed15cd 0x29420987eb003a 0xcc401b82f3035e) (w 0x2860d382d300ba 0x64617989a30321 0xf140bc846707b9 0x7454d85ed072e))))) (q (q (q (q (w 0xb4c05081910426 0x184c19881a700ba 0x15202ec037041e 0x17401b86110cca) (w 0x1fac1038176806f 0x8cc24288c5003a 0x6bc07f81cf014a 0x257a02ec03705e6)) (q (w 0x57c0b1818f09f2 0x28600e812301d2 0x2a6c052c4f70745 0x279c1ac83610142) (w 0xdc0d380890b72 0xbcc17b83371346 0x2940b340a180ba 0x2840ed83471136))) (q (q (w 0x69c17b8089066e 0x17401b82f3035e 0x110c11688408143 0x15400280550f4e) (w 0xb4c08d861100ba 0x2a6a052c2f30142 0x99409480a9155a 0x84c0ee843f003a)) (q (w 0xb4c08d8207035e 0x29401b82f30142 0x59c018801c814b 0x2d7c3cc40319536) (w 0x4343dd84cb0153 0x224009834702be 0x3fe02a80a5006e 0x1b24091c2b3130d)))) (q (q (q (w 0x138c1cb41778f32 0x287c3774179887e 0x1440bb84bb02f2 0x740948a7502be) (w 0x4c01885ed01fe 0x81c08d80a50112 0x2842dd82d305a2 0x118401b805d0036)) (q (w 0xbcc0d7820f00aa 0x204c2b887968063 0xc201bc2b300fa 0x21400d403183ce) (w 0xb1454c801a80a3 0x1af44c386c280ab 0x4c08387690df6 0xb3c047405d828e))) (q (q (w 0xd84156805d0bba 0x123c0a38013020e 0xd8446f86c880bb 0x1743cc87650e32) (w 0x5140a38013020e 0x131c0ae870080bb 0x4c3cc889900b2 0x5143b286110f36)) (q (w 0x1c2402cc05d0c22 0xdf437a870280bb 0x18440a38013020e 0x184443d8af90aae) (w 0x9040a38013020e 0x30143cc408580ba 0x21400d805d0026 0x5d80b2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,991319),(3,1867883),(4,107),(7,163),(8,8302030241950000758918),(9,2040039),(10,67103315912816914985115793),(11,14631420108),(12,5050889511737605900083867646828748),(13,1376296),(14,9798992004),(16,7181353014),(18,37936372719621),(22,1026944425064693846),(24,1253428),(26,990904079751528592),(27,9076806957108526653457),(28,123160134983828),(29,127008962322484),(30,117658012811350),(31,119989798720869623115718662),(32,123709420413014),(34,75263527864814021894283289),(35,2069053387529632863505359615238148),(37,34088551882759),(39,29319661106850702196678677),(40,84121834545192),(41,450607),(42,756661365938495510),(44,136899466027062),(46,136904231297111),(47,136904298946775),(49,69521425955105633880834201),(50,9150553418602596302968),(52,60480388153410),(53,9003042530151397105716),(54,47832447229977),(62,1108011410535030801),(66,136900540309591),(70,14647012061239526465542),(71,1153058410315055272),(75,262470492037444807595800248364),(77,9002812838870061187124),(79,8523368657784919023751),(84,1035951066040688662),(86,69823915574340586665427094),(87,1787965339506745350),(88,609138438938087785239549386760),(89,113260906135695),(92,117655865106518),(93,120956010930228),(94,391835709247488007),(95,963870935839670358),(96,1035937327514755217),(97,32038821863774984626946052),(98,125905154768936),(100,32040002613039282860253228),(102,2028404385075038267321706375856132),(104,3691421743),(105,262462028929455148593148272647),(106,999917328065290387),(107,14160723988),(109,972895727683575956),(110,262474119626618944118568951814),(111,1031441972680376372),(112,1035932929870848134),(113,283753167957860360),(114,1031390840490369041),(115,1031444175261311109),(124,647176),(128,32040334546334672830668825),(130,134152365056052),(132,10000310324),(133,684629066775560245),(138,125906362728488),(140,2150175606163165493669442332491800),(142,97309530816537),(145,6912548881),(146,4990007617582793082260203461935129),(154,9150409306713055330424),(155,6577119251),(157,73752924623181821686546452),(160,29138736037893),(161,8412152194057900466201),(166,1153039164632784982),(173,753709),(176,630792),(180,1126023616599310495),(181,2150098843603716459575852614696964),(186,56628540227631),(190,262470492369517726120299388972),(192,1013422626436186257),(193,6174498869),(194,262473816140663832514251661334),(195,262474119626641464315729059846),(197,11006279701),(198,53332488167441),(201,126457864577158),(202,136904298905686),(205,32040076400021075927777342),(208,14351864157159685283844),(210,548888),(211,136901144248372),(212,222108194734179),(213,218259904036963),(214,2150183033803105981472073587163161),(216,1013428126947205273),(218,29319919518907466728841270),(220,56630217924649),(224,50581091942425),(225,55531914207237),(226,1116971880478351369),(227,454892702778163205),(228,387343656505745429),(229,10773348923201055662084),(230,1819512527802261557),(231,95119098552372),(232,117659958976566),(234,92919806599220),(235,1121531562515169320),(238,125905692565556),(239,252569993594925886657697882116),(240,125905155432500),(241,1098981124422664244),(242,1026915284316102788),(246,1819515279064580146),(252,104465886683271),(253,9445746394417134674079),(254,3911061060685270564910),(255,1044931881580167208),(256,972895727280775278),(257,3173119234095066578965),(258,262474421489120950804388700204),(259,12013690932),(260,9150301217023463555192),(264,7969754632302258962569),(266,1121522215726424217),(267,1035923583082487942),(268,3910993502292410744876),(270,59380540940329),(271,1842008533156143110),(272,5369077801),(275,7969682573052107628582),(279,9150274193775425273976),(283,59847953106111429574983815),(284,507951),(287,655407),(290,47834259185671),(294,9076897086833086054555),(295,12751585360),(296,1806001728584532012),(298,9150364261369926058000),(301,9076798001589942640711),(302,32039928699950651905589252),(304,2435235959247418368006),(305,824219211861254214),(306,102266259734690),(308,59380540481573),(317,827444),(319,8117504246168929165457),(322,88255274428409790911946756),(324,671084176925335577),(325,56629546967087),(326,8191250689517163757703),(327,252569994480491213132006965298),(329,6778552373),(330,7969961827575153287321),(334,16040706225),(337,53332488503349),(338,67102983763327300746215558),(348,102266460979345),(360,12282388532),(361,12550823988),(362,32039412209133736467742764),(365,2028404386586195586886435954958342),(366,434221),(368,77682560721752317327098006),(369,137451504132148),(370,9076843046387410387110),(375,6778495012),(376,972895727683575941),(377,11007066164),(378,134152365310004),(380,1098976176620339252),(382,15302115425),(383,680100172273197097),(385,4095668126205356752942),(392,391851654649405462),(393,15101305038),(394,224307217989731),(395,436871705521192977),(396,104465886920854),(397,3911173667719727300663),(399,118209782268051),(400,11610923060),(401,968374537145335967),(405,1107989974219931700),(406,67102135280663800927477910),(407,972895729294188679),(408,16712114228),(409,15091224611585800798233),(410,32039965665502441817620524),(411,16443547700),(418,134152700854324),(420,6530877072654057218190),(424,860288145685758111),(425,1044962114592628775),(426,262473513614020486333089488900),(431,8191322758108935544991),(433,9003042556542897758381),(434,15052980062794107363376),(435,3911115115426409390098),(437,15235055668),(438,647216),(439,118208171499572),(450,118209782210612),(456,15906603156),(458,32039928772019792627572742),(459,9003056068993060798596),(460,12027736550504854511622),(462,1121500773101920308),(466,126457663250566),(477,7181492294),(478,29139809861657),(479,15053020595190753755202),(483,6376087620),(484,932334193106534532),(486,56631426015279),(489,9076843046387410649286),(495,30830818381368988665061396),(496,9076784491345179041942),(499,463918594938707993),(502,16577232948),(506,1008889885857587221),(508,74357424381469331744276617),(510,663631),(514,712783),(516,1112516666678607924),(517,16375767092),(520,247727118711201797),(523,136904298913844),(524,1031429330310545460),(525,8707894651364148551732),(526,8449626711987856973876),(528,6510313551),(530,10000318516),(531,30238247649287),(533,60479918317645),(537,125904014590004),(543,8449469062358915776564),(548,33249371109465787843543056),(550,477437090939289653),(552,58280894808117),(561,8191250689517163823239),(571,9076622338665963864214),(573,262472306053458114634320543810),(575,999917878962077846),(578,105014904504479),(590,66498594654009828322672776),(592,6107619350),(597,9150575936599994974328),(598,1787965337627672585),(601,14905446623357811671084),(602,7248552027),(618,9076811514592278274198),(629,50581763162158),(641,463904850171043881),(648,8560329705974398378119),(656,1062977070777794724),(657,43985028718597),(659,144296340263207871467024375518977994047492),(663,123615100273534084885659652),(666,32040297805993102333558828),(672,30238717452295),(676,1823994134646661126),(693,1040435979809554582),(694,74357461301979076927676551),(698,8523409190178344132761),(701,827469),(734,135802438246559),(739,113260906021007),(764,140754200363224),(781,1787965337157812228),(783,1751958533056086060),(784,1823994134176776196),(786,1842008532686258180),(788,9150598490336890331256),(789,3252501),(792,3186967),(793,25994340200031293565616132),(794,3252503),(796,262470492037476332793191841836),(798,32989308690452),(800,6375989296),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(811,105015642783906),(813,9150598493085333971064),(816,3252519),(819,1769972931565568044),(821,1783483730447679532),(823,1819512527466643500),(824,1842030525603495980),(828,14794766178158820032578),(829,262474118076930293647676858374),(833,2150098843603716500108249126813702),(834,14352044305544840069164),(837,50581561843732),(838,647239),(839,3252551),(840,1472713363241877508),(841,14942340130748496445506),(843,14610298737421724516418),(846,8191129076934062063766),(851,8302003220349753483417),(855,819735405523927094),(857,17180713061),(862,140748361293969),(872,745532),(890,136904297996389),(900,6510272567),(902,161084896190480),(904,8523251546599468048471),(906,9187514495383337353363),(908,140749770604689),(909,33551602622920639144902700),(910,74961518311336082700140664),(915,609136625549358378688950116360),(919,571993285661066193087746924678),(921,968361341327933576),(932,104466088214673),(942,4021795574920528740398),(953,32989040254996),(956,67),(974,104456356413448),(978,56630687752217),(981,6174179333),(984,43984559145005),(987,6510272574),(992,32989040255001),(995,131401304367238),(997,843838),(1001,6174728212),(1002,69823657410009289765150852),(1006,118209782366367),(1007,9076811512392851906713),(1008,161085299392611),(1009,901197),(1010,783720904035393691),(1011,13221199954),(1014,30240126828564),(1015,136905574064343),(1016,136904567431383),(1017,1153058410180837559),(1019,53332152868889),(1020,9003056068993060470933),(1021,8117364618637360636044),(1026,1121496924475875478),(1027,125354527006744),(1028,7248601168),(1029,6913040481),(1033,7248150545),(1036,118207768879236),(1039,1130530513351917630),(1041,26391030841369),(1043,118757524570245),(1047,134702926618783),(1048,51132794249236),(1050,262471399063891447040415252484),(1051,55528894308377),(1053,29140413874201),(1054,32989040255012),(1056,6778749010),(1059,30240126918697),(1061,88255274414892394825711620),(1062,827412),(1064,15436669071),(1067,968374535400382488),(1068,105015642619928),(1069,6778429481),(1071,68007944116079295816859781),(1074,6510329948),(1075,120407194763404),(1076,6644334612),(1081,827484),(1082,827489),(1083,125354526908440),(1084,125356540272694),(1086,6510313504),(1088,43985163067417),(1089,4697825297),(1091,53332622385169),(1092,6778748948),(1093,1941596),(1100,843870),(1107,125356539945014),(1122,96768567296159),(1124,892977),(1125,53331011903495),(1127,30240126828569),(1128,6510207038),(1130,12282364063),(1131,25841275027464),(1132,22542136057876),(1133,1556529),(1136,50583373783065),(1137,53332152852505),(1139,454893802491289620),(1140,22542538711057),(1141,117661570228358),(1142,30240126844950),(1144,463918594066292761),(1148,3910993503941745344556),(1153,3911083585281550499844),(1154,972895730301067411),(1157,9003042556540749717573),(1160,6912925734),(1161,1107986125593870486),(1163,14765211781),(1164,22542538678277),(1168,17180770353),(1169,120956950618259),(1171,495452588557656105),(1172,1121514516997619871),(1173,7382769751),(1174,843843),(1175,7248601136),(1176,9445746394417134698655),(1180,827452),(1181,9076870067985173766183),(1182,56631627259945),(1185,5503090693),(1186,118757524684933),(1187,391843407708102681),(1191,4563738641),(1192,29139809804310),(1194,6862963503626974257287),(1200,7181320242),(1201,56630687973398),(1209,999917327058460826),(1213,134702926586022),(1218,1117026863374737425),(1219,6912606225),(1222,999899734335545494),(1224,7248535643),(1226,71939277558301698171330705),(1229,83572548050968),(1231,16040706239),(1234,91812912316438),(1235,8818557098110100308175),(1239,6510116872),(1241,14647012062339038109700),(1242,56631627276329),(1243,6510305342),(1244,15053020599039849799746),(1247,16711950526),(1249,794656),(1250,29140413947945),(1252,1116994974048518160),(1254,25994340335139282386731012),(1256,15089828501747556081668),(1258,88859811125191751070040070),(1259,34088551653395),(1261,74357129229051205103542439),(1263,74959046177398833338679416),(1264,32040039493017731109896198),(1265,7382458423),(1266,8191322747111201710215),(1268,26391030824985),(1270,6913040471),(1272,55530706247705),(1273,53881573171255),(1276,876624),(1278,1867843),(1280,125358687658070),(1282,876604),(1283,4697686021),(1284,884833),(1287,9150553421901131186296),(1288,401455),(1289,794691),(1291,486444287844851717),(1292,548905),(1293,60477233561645),(1294,876636),(1296,56631425687559),(1298,59380540940324),(1299,1783483732796751938),(1301,12027736550504988786756),(1302,927853684095934598),(1311,30240126869509),(1313,118757524660360),(1314,972895727683575944),(1315,1918569482702643314692),(1316,999917878962077719),(1318,972895723387936791),(1319,29139474219027),(1323,14942340134597927993410),(1328,140749770522648),(1332,16040730798),(1335,144296838723706290810476723457673614475268),(1337,55531511422981),(1341,17181368479),(1342,972895729294188692),(1343,1842008535169499161),(1344,135252212474006),(1348,118757524643973),(1349,8301967182756440096913),(1351,6778331153),(1352,122602056810576),(1354,5369077797),(1355,6913015887),(1361,22541666271252),(1363,3959857188),(1375,463901001746030614),(1382,6376087572),(1383,391843406902665236),(1385,548917),(1386,56628540153878),(1388,1121520017173348568),(1390,69521499201579596099428377),(1391,120957890150545),(1397,884827),(1401,1112515566226948150),(1402,109408789782566),(1404,136904768757913),(1405,53881573138485),(1406,262472306053440095837630251028),(1407,8191327264457945718919),(1409,6913007664),(1412,876641),(1413,6644531220),(1415,477432143270805510),(1419,1884227),(1424,7181492262),(1425,7932955736241568268438),(1426,1117016417613045880),(1430,1035947775090065607),(1434,999917878962077875),(1439,262470492037476332793527459884),(1443,794684),(1454,123709890871459),(1455,6912925718),(1456,1013431976446238865),(1457,6913007703),(1458,6510272532),(1460,60480052191239),(1462,794718),(1466,6174449683),(1470,84023517582450822507331602),(1472,999917878961578119),(1475,32989308690457),(1480,1116976830227726456),(1487,247607956756593339174915981316),(1488,7382769712),(1493,56628540252207),(1497,8191327264454321799303),(1498,968389931113570457),(1503,7382859855),(1504,884815),(1513,9076901588234025877654),(1514,391847256133115929),(1516,454914143456403476),(1517,1564775),(1523,972861642219069575),(1527,29138736037896),(1528,83016684871688),(1538,56630687752233),(1539,1826926),(1543,53332622925904),(1546,269902968419197943425664540727),(1548,6913007695),(1549,745540),(1551,13745371897864),(1554,53331481591816),(1557,32040076255883895471611920),(1558,77),(1560,7382630445),(1563,7382474811),(1564,6375989316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696131 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc02a810d044d 0x15600d8031091e 0x143402a87a9030d 0x4c1b082ad0ab2) (w 0x91402e8af90c22 0x21401880590886 0x25145f3801c80ab 0x16624680130e2a)) (q (w 0x184449e88750f31 0x4c018821b011e 0x15401e85db091a 0x1c54108405d8bca) (w 0x1234009812d148a 0x4c0938714810b 0x1bd43804089891a 0x21443a80130e0a))) (q (q (w 0x15401e805d0036 0x3ac06b405d8bca 0x4b452280db07f2 0x123400988990e0a) (w 0x179402a803d0bb6 0x2e0404840a18976 0x1aea052ca45128a 0x4c05287050246)) (q (w 0x1c12052c01b091a 0x43409686fb157e 0xc400d8063014a 0x1c0a031c48d0026) (w 0x2062042c215010a 0x21403180591512 0xf424680a1098e 0x16602e85e500aa)))) (q (q (q (w 0x4c3cc87f10f41 0x1c04178801c80c7 0x21404786110402 0x17402c80630b12) (w 0xf424685db0112 0x202202ac5e500aa 0x4c3c740598aee 0x1b1c00286d280bb)) (q (w 0x1f54084806a80c7 0x13b41c384c7166a 0xec00d807f076a 0x28844a8403b866e) (w 0x9bc54b81ad161e 0x70434588891616 0x54a035c77901ee 0x1a5c58784ad1442))) (q (q (w 0x2b3454b844706ee 0x216585845b08be 0xbe409e81e10d5d 0xed41c38b3508fe) (w 0x22619b80eb029e 0x53c04488a7076d 0x1ac1b780850113 0x13cc37d84ed098e)) (q (w 0x1d8c216876b0ef2 0x3dc044406b800a 0xec5f884808113 0x2c3c3b3844100de) (w 0x34044888908b6 0x13b426384210faa 0x1dac38b84f30df6 0x1da400287630bbe))))) (q (q (q (q (w 0x125c25d842d00d6 0x363b784e5028e 0xee101804b161d 0x42025c5c313b5) (w 0x2a0423b401196ba 0x2262c8830280d7 0x322047c1a50c65 0xaec00d40a186d2)) (q (w 0x3260e7801a814b 0x6a06bc2b70035 0x155c00d40db857e 0x41e2a9801a81ff) (w 0x6a084c22b0035 0x22c00d411b846a 0x20e041801a8117 0x6a094c1d50035))) (q (q (w 0x82c00d4145841a 0x5760e9801a829f 0x6a0bbc1d90035 0x8ec00d4179847a) (w 0x63e10d82168037 0xb020c8c21b03c9 0x86c2ae41af8436 0x73e10d85588367)) (q (w 0x152a048c21b0121 0xc620e9c5e1029e 0x5240c241d5829e 0x8c176414991ce) (w 0x1baa011c0f302a6 0x15aa079c01300aa 0x74c32b88eb00c2 0x6162c58bbe80c3)))) (q (q (q (w 0x720ecc4db0d39 0x4be5218165025e 0x4be09781f90039 0x2a9c17580270395) (w 0x194c3338339058e 0x7960bb817883b7 0x251419780fd0039 0x293a0f3c13314fa)) (q (w 0x1340a941f781da 0x1440b240498092 0x11fc428819c809b 0xc7414f818e83f3) (w 0x80616c8139063e 0x5bc0b889550039 0x1e7a101c199033a 0x1fb2105c055000a))) (q (q (w 0x18f2014c02b0052 0x6fc114402b8672 0xdec5cf407380e6 0x8360ae801a837f) (w 0x146028808b0039 0x83e13c827d03fd 0x17943b2800d0dbd 0x82e105878a801b)) (q (w 0x722108c26b0f61 0x17fc5854213867e 0x2db210aca97030a 0x2e63c880b9010a) (w 0x147c1ba85cd0135 0x26e2b783370a42 0xd6210bc0050f15 0xcec1aa421b81b6)))))) (q (q (q (q (q (w 0x88e3b987ed0056 0xa4a113c20b0dcd 0xa4023422b86f2 0x3dc504845f0ae2) (w 0x1de437282c50976 0x8b611586e8808f 0x31419b87f905e5 0xbd2118c50b020e)) (q (w 0x4f411b423385a6 0x8d61d081450106 0x63a11bc3931195 0xe341da423b8542) (w 0x2d1a11ec42300e2 0x60c33542418672 0x90e5698b750c36 0x4ee25d813b1411))) (q (q (w 0x91e60d890b15d5 0x10ca125c36b0ff1 0x1f44034257884a 0xd4a12cc2b31026) (w 0x208c44085a70366 0x1794159843100fa 0x8a6137822880fb 0x6840a586511095)) (q (w 0x2514097414b9232 0x68602d823a825f 0x63a053c0a70625 0xc436f418f80b6) (w 0xb34067830c84bf 0x9b616289c484cf 0xe92139c0310dd1 0x6a13cc851051a)))) (q (q (q (w 0x23b213ec2ad00ce 0xe1c06a42839366 0x3560338051076a 0x72143c13302bd) (w 0x3f40818b0f0086 0x354143428d81d6 0x3a42e1848681ab 0xed4227816f070e)) (q (w 0x1ccc096806700a2 0x131c27480d50df6 0x1184010828d10ca 0xddc4d740678842) (w 0x169c2248b3f016e 0x18241a083431862 0x13a401dc4c90076 0x219421081a508c2))) (q (q (w 0x270c25d8a1d00ce 0x35c42b806a80cf 0x178c42c8359014a 0xec276406b8dbe) (w 0x1ac21081a5085a 0x118403386ed0976 0x1824127403b9386 0x9bc0d64067867e)) (q (w 0x10840e0868b1112 0x3dc23080210976 0x6fa05bc03b15a6 0x2b4c5ba845f1112) (w 0x233c213826f0976 0xec07b80b70f82 0x286425d82a28077 0x2e8206ac03b016f))))) (q (q (q (q (w 0x215a074c591055e 0x4b438541ad8266 0x174c07f85f0837f 0x99416b831c8383) (w 0x72127c00f06a2 0x10dc00b428782de 0x73c2f8428d886a 0x26340c7819c8523)) (q (w 0xcb20c7c13f0632 0x4fc46a898d014a 0x7fc04180e08527 0x233c0db821b02f2) (w 0xcec31c408381b6 0x1e62070c7730056 0xc620bcc0131132 0x4fc40282790096))) (q (q (w 0x4c1fb8701069a 0x1e6c230847b098e 0x12fc25b81790eea 0x1f042ff818482f3) (w 0x11220c2c7990eca 0x11ea14cc3b500f6 0x1e6c2308899030a 0x1e6425f84b70eea)) (q (w 0x12ec37381790026 0x6162e981ce82f3 0x221c0e7c6bd0da5 0xa7e00786f10e16) (w 0x1e7a150c46306bd 0x5e60bc82a38976 0x16242d185ff0f81 0x152c4d989a4854f)))) (q (q (q (w 0xb141fb839b144e 0x1c6c2d142a98bbe 0x180c02983390676 0x5cc07385210ade) (w 0x142c08382a9122e 0x7c0bb82a70f5a 0x1c2c3c387af0962 0xe6c5e9839680a7)) (q (w 0x39e28585df0782 0x5bc0ec8adf0549 0x39c1e983a1003a 0x1eb42ef850b020e) (w 0x12c40298a0f054e 0xa1a029c00f0e16 0x4344d98199003e 0x68c3d68151046a))) (q (q (w 0x11ec13f864f1132 0x108c3698a27077e 0x1184029841f0862 0x1e1c3d784e50962) (w 0x1c2c25f84b701ee 0xa4c3b74053801e 0x14e007870b00a6 0xe6c00e829d03c9)) (q (w 0x74c288831f0a8e 0x39e2f1850b029e 0x14e0bc80530de1 0x14c0e9c22b0f4d) (w 0x148a029c179164a 0x41c07341d986f6 0x173c11d832281cf 0x4fc0ce885105c2))))))) (q (q (q (q (q (q (w 0x171c19141e58bc6 0x67431485cf081e 0x4fc4b9817306be 0x67427f8851069a) (w 0x1c2c0f2c34d03ca 0x8ee08684b10016 0x2ae055810b0e39 0x794101819d02de)) (q (w 0x1c2c007834d12e6 0x1dbc4a8810d0476 0x1e1c3d784b10202 0x1eb402981790de2) (w 0x796320847a8217 0x3dc2c8858f01c1 0x182a11dc4bf096e 0xd620f2c2b303ca))) (q (q (w 0xa1e00787fb04fe 0xa1c3148173122d 0x8ec0f286d30126 0x1ebc27284b108c2) (w 0x1c2c25f84b70f0e 0x12dc11d81e48527 0x254101423b897e 0x1af427c828704fe)) (q (w 0x283c3ea823b0da6 0x12c4230870b0526 0x1bc43c387af09ca 0x8ee007817900a6) (w 0x1f1c15984310161 0x127213fc07f0da6 0x2a2c314871d005e 0x2c13f80150126)))) (q (q (q (w 0xd340ce85df0962 0x1dbc4b98173027e 0x72017c00f0e16 0x5bc01782030156) (w 0xd3409f8973033a 0x5e402984b10e16 0x3c378823b0ede 0x3c01980ac805f)) (q (w 0x42c285802e8067 0x1e9a017c179164a 0x14c378802f106e 0xd840528656805f) (w 0x22643824053801e 0x1fcc0c285f88157 0x136c05540ad8026 0x12240098ad9098e))) (q (q (w 0xbe0bc84b1005e 0x59c0b1812700a1 0x19402640ab805e 0x122c05581031722) (w 0x1c2a026c02f0546 0xcfc57f847f04f2 0x1eb444c8503098e 0x2e4424581e70ede)) (q (w 0xbc151810300ca 0x6c4385404d809a 0x2e44151804d0742 0x2ecc0c9404d805e) (w 0x1c2c26d81b109f6 0xa8c026848b0962 0x3c2ba404d805e 0x134085c70b0157))))) (q (q (q (q (w 0xbc02a802f0546 0x29406b824e805f 0x1362f188d5027e 0x73a0b3c76f0e16) (w 0x184c385887d033e 0x3c378879f005e 0x3c3f2803482f3 0xce419d866a806b)) (q (w 0x64e5ec87a6830b 0x3320d8c00f0d79 0x10c40a9810f03b2 0x109c3c386d3038a) (w 0x1c3414241c581ee 0xb1407b802302a2 0x43c3d580cc8047 0x8e07b84270046))) (q (q (w 0x139401180b50389 0xbc3c3817910e6 0x57414040238de2 0x59a066c095016b) (w 0x1a0c46740238046 0xce44a88427021e 0x2c8a0aec0f70c0a 0x21441af85cf0342)) (q (w 0x674150872e82cf 0x11043f383628343 0xa6c19681a10b72 0x5c41a6819d0572) (w 0x686007850b12e6 0x15dc222808903c9 0x32a0e2c60108b6 0x18a4019c01d0066)))) (q (q (q (w 0x1b4c00a80950146 0x5cc0b381a1038a 0xd344b9819d02de 0x1e1c3d7846109b6) (w 0x434385800f09ca 0x1ebc0ae876f12a2 0x181419c81930f0e 0x5e401786f101ee)) (q (w 0x3c13240238046 0x5e600784848197 0xf220c9c00f0571 0x3c3a441a1801e) (w 0x73e00788c4838b 0x1c620f2c00f0cad 0x3c196423b801e 0x560078014849f))) (q (q (w 0x1062132c00f0fa9 0x3c1a44279801e 0xa0600786a684ff 0x80a143c00f087d) (w 0x3c0304203801e 0x5626d8014801f 0x8a030c1670339 0x5e41ad4167837e)) (q (w 0x184c0dfc361014a 0x2c0a14dc70b0527 0x714369429d8566 0x131c0cc8171053a) (w 0x1dbc28184ed067e 0x1e7c0b3842d005e 0xd34548806082e3 0x59c216802f02e2)))))) (q (q (q (q (q (w 0x1c2c3cf87ad0536 0x58c07e805082cf 0x144413417182ca 0x8c0b8812700ca) (w 0x19601181670916 0x1c2c09684db03f1 0x79c3b78503067e 0x19401181670916)) (q (w 0x2941ac40658f5a 0x30b431c41678406 0x2db426684c90306 0xbc16289c5108e) (w 0x29ea0f3c7af0f0e 0x79c3b7829d8c26 0x1d720f3c70b0f3e 0x79c14d42a18672))) (q (q (w 0x79c085806483cf 0x7a413e40238046 0x134041876880cb 0x270c0cf87050d9a) (w 0x4c43a87a101fe 0x86c06681788107 0x15bc43c86c301b6 0x3340f2410b809a)) (q (w 0x1bec35d80db0436 0x1964142810b0e06 0x20242b0856f14ae 0x67c439889900b2) (w 0x10b4041887d03b2 0x13410286de8107 0x306426485790daa 0x1bac44c80591012)))) (q (q (q (w 0x10b458b80830dda 0x20e011802f0026 0x1363b2804d0e01 0x612066c0f70ee6) (w 0x1341428bab0caa 0x3343cd887303b2 0x1b245ed821a809b 0x1b9c3cc804d0862)) (q (w 0x1224009802f0106 0xb5c0e2404d8046 0x5743b4834d1252 0x4c3d487050d9a) (w 0x306426482a0819b 0x6e444c88090c0a 0x2c5c07b8317019a 0x18e2066c013085a))) (q (q (w 0x10b430283390372 0x306402c86ed162e 0x226440485790992 0x4c06686eb085a) (w 0x42e0f788d6819b 0x1820f2c1f50a6d 0x434380834d180e 0x1d943cc858912a2)) (q (w 0x1863cd877502ba 0x4c24480cd0dce 0x136011802f009a 0x20a0f3c8730f41) (w 0x20e011802f019a 0x33643981d70f2d 0xb449881fb0031 0x17c00984610e06))))) (q (q (q (q (w 0xd6a00cc8730c22 0x16e400c405380a6 0x3342ed87ef03ae 0x20c026802f0bb6) (w 0x184402940198046 0x1860098060819b 0x1de43d4815d0ed1 0x7be60384fc82bb)) (q (w 0x14045968a4912a1 0x7bc18984c309b2 0x1844056815d0b12 0xbc030805f0026) (w 0x8c00c8083009a 0x136c17f81f8805f 0x1b7c281833f0daa 0x1bac3738611015a))) (q (q (w 0xcfc0fc405f8026 0x134017805e80c3 0x15401180190106 0x26e402c40198046) (w 0x1e52011c4c914ae 0xbe378801900da 0x1361c7858904c5 0x151c1298597001d)) (q (w 0x41c2f0814f05ca 0x1343d6400f8a16 0x74c00c8795001e 0xa7a017c02f0ede) (w 0x1e5427284cb0c26 0x1cc4e8405f8032 0x12dc1df82b312a2 0x2362036c4bf080a)))) (q (q (q (w 0x19e4325806d0346 0x17c07b84bf096e 0x1e5420287af0f0e 0xbe378802f0032) (w 0x208a02fc4d11131 0x1bc2039c2af03d6 0xbc00c879511c2 0x20e10c87ca805f)) (q (w 0x5f2056c0a50195 0x219460784bd05ba 0x1dbc21684cb0c1e 0x643ca87af0f0e) (w 0x32c53d870a8197 0x1e52065c4e50c26 0x5e4101415d8e12 0x7be04389de82fb))) (q (q (w 0x5e41ab817b0169 0x83205ac19d032e 0x16c0b3817906ae 0x41c3e587ac82cf) (w 0x2d419f8179041e 0x2e440ac8167033a 0x24443d640b58206 0x7fc00d810703d2)) (q (w 0x2740528034820f 0x41c06d80d70312 0x2d40af820902ee 0x13d427b892300a2) (w 0xbc0df80190f2a 0x209a01ac0cb0f3e 0xbc0b882090116 0x22c01a81d28117)))))))) (q (q (q (q (q (q (q (w 0x110c0c340358e16 0x9fa045c89910b6 0x131c045409d8146 0x1dbc22182450f5e) (w 0x22e01a80190f2a 0x216c159898701b9 0x2d62028443048a 0x196c0cb80a71245)) (q (w 0x1b4c0f7816f0302 0x1e7c01787af016a 0x1dbc01a870b0196 0x952053c0190f2a) (w 0x22c081817d0146 0x1b4c017815f045e 0xd43b7870b016a 0x22e3d780190f2a))) (q (q (w 0x22c0408b91014d 0x1e543d780b50da6 0x1dbc00c8035005e 0x24c42f817e8103) (w 0x2d43698103010e 0x1e543d7870b0412 0xbc3b78019006a 0xd604080cb0f3e)) (q (w 0xd6402d82770955 0x13d44c6819d049e 0x4ac1a68a7b0632 0xbc065879f006a) (w 0x16c27b8a7a80b7 0xd438580cb0f3e 0xd3407e812e80b7 0x1c2c02d812b02c6)))) (q (q (q (w 0x1bb2017c035005e 0xf4372403580aa 0x2062ee81d680b7 0x382043c1bf0e09) (w 0x10b402c84c9099a 0x1d92045c8991756 0x60c31c404d809a 0x6e427384c9099a)) (q (w 0x226421682dd00b2 0x2d65b180f2814f 0x1844065c1bf0dfd 0x6402240db8032) (w 0x15436a4045805e 0x38660280f281bb 0x1e34040808b0ec5 0x1e443c780f71016))) (q (q (w 0xbc009878b0ee2 0x22e00c81470926 0x1e843fb80810ed1 0x1d92081c0130f32) (w 0x2d8c3cb80810f4a 0x51c249802f0206 0x79a040c08b0032 0x27b43cc81038976)) (q (w 0x4c04580810a1a 0x2d402d4081805e 0x64040808b844e 0x29c0ab4081805e) (w 0x1e443c780f700fe 0xbc009878b0ee2 0x1e62053c0190102 0x13205ac01311c6))))) (q (q (q (q (w 0x2d42c4892b11e2 0x22c040802f014e 0xba026c02f0032 0x1da2040c04d01b6) (w 0x26fc029833f17aa 0x14e00980f30c22 0x1e9430881bf0df5 0x204017804d00a6)) (q (w 0x14e017804d019a 0x13406e8611037d 0x1d8a029c053005e 0x1e3c3088045029a) (w 0x4c029804d0032 0x1b43e94045805e 0x18443b4823b0d9a 0x4c3be87a9128e))) (q (q (w 0x17c4f0406d81ee 0x1dac08883e71132 0x14c05e88f116be 0x14c022806d01ee) (w 0x1aea02fc02f009a 0xd6c156834d130e 0x17c30883610476 0x134017804500da)) (q (w 0x301436f404580a6 0x298202fc0f300aa 0x16c02f80550c22 0x1340178019008a) (w 0x1c2402d401980a6 0x11602783de805f 0x614026c67b0505 0x71c137833901a2)))) (q (q (q (w 0x1de4162842705da 0x1de4026866a809f 0xec0228046809b 0x131c22280a0808b) (w 0x764132845d0852 0x1c040ef801f0052 0x20ec027878b04de 0x1e643cd80050f82)) (q (w 0x1de4162804507ea 0xa600c85e5092e 0x1b9c00280d50dc9 0xa600c8029008b) (w 0x1e9401d80f70171 0x9a2023c0190ef2 0x9c0768a6f04e2 0x1de4162883d05d6))) (q (q (w 0x1a42ff8084809f 0x278c02787791132 0x23416281750b12 0xb140ba87790cd6) (w 0x14e2c489e316d2 0x14c02ac26b1435 0x16240ba89e3009e 0xa416280470f36)) (q (w 0x8e0118898808f 0x1b9c5b1803b0dc9 0x482014c029008e 0x132c0a983b50092) (w 0xbac164860f095a 0x11e31a842d1426 0x26bc0cf82b506c9 0x11c07684ad184a)))))) (q (q (q (q (q (w 0x19cc4db88d10d26 0x19bc338861f0432 0x2e1c023ca130cd6 0xb6c21583be809f) (w 0x3b417480270c4a 0x8fc027405b85d6 0xed2027c2dd085a 0x28aa024c06f0092)) (q (w 0x1a3c4db87b7012e 0x163c19c81850432 0x13c1088a130b22 0x8fc10c405f885a) (w 0x84402f8c370c1a 0x13e014842d009e 0x13a007c0e7001d 0x1bc1da404f9612))) (q (q (w 0x132402d405f8726 0x11c16388991832 0x17c2c48c31047e 0x30dc0414047885a) (w 0x162411f8c31008e 0x13c4968b09085a 0x6fc38040478052 0x16e2f2804f8c26)) (q (w 0x11e023805f8032 0x131c0f48af50095 0x1f7409f88990632 0x1b92025c589069a) (w 0x21640ea8711035a 0x11c36f814f0dce 0x1b602386eb0052 0x1b9436f804b0da9)))) (q (q (q (w 0x11c373806d16c6 0x11e05b80298052 0x392025c1b10e01 0x12c3cb86c90862) (w 0x643cd8a190292 0x38c11c404b877a 0xac615406d855e 0x1fc03682dd01ee)) (q (w 0x1d942f080370103 0x1e6c3cc83bd0096 0x63c10b40378032 0x1d9419f84c70e02) (w 0x14a408087cb1132 0x11c3cd8613006e 0x640148a190bca 0xa402280188053))) (q (q (w 0xc09081408053 0x1162ef8af2806f 0x104406882610099 0x16c2023c2dd0a82) (w 0x7dc22381cb0fc2 0x1bc03a89cd0592 0x3dc115815102ae 0x11e569804705ba)) (q (w 0x12434683350485 0x10c444181d9047e 0x12607b802b05ba 0x16441b68afd0c15) (w 0x68c32381db1422 0x3dc616822b0092 0x13940238ad305ba 0x12404040478052))))) (q (q (q (q (w 0xa427280499432 0xef2023c047077a 0x2402340498092 0x8fc1d6828a8013) (w 0xac0ab80530432 0x11e07b82dd0f96 0x194c31880370395 0x68c17686470c8a)) (q (w 0xa2c21885ad0726 0x14c10c823f079a 0x1a42b882dd0f96 0x3dc01580470b12) (w 0x2401484e5125a 0x11e1c981e4806f 0xa42728049006d 0xeb41838bee806f))) (q (q (w 0x27e41dd860d0a66 0xdc2b185650042 0x2600c80050012 0x62010c0d70159) (w 0x10c43674037800a 0x28c019404993f2 0xce15e8095051a 0xc000811f13a9)) (q (w 0x18d4162822b0446 0x1bb43b981850cc2 0x8b2000c0d10012 0x4001c6df001e) (w 0x6400280090dd6 0x194434281c88003 0x1bb441e80270396 0x18e461c80a0801f)))) (q (q (q (w 0x2bec616844508aa 0x3c19c81850356 0xb7400086ed034a 0x24375800301a2) (w 0x600c80050456 0x2bc57e82150ee5 0x5d44f18b690cd6 0x1f8c01484e5058a)) (q (w 0x1bb40d282dd1132 0x1ac001c0090b12 0xdc00080090dca 0x111411e8b3e8003) (w 0x4dc2d8852716fa 0xac0c286350356 0xb740d287730fda 0x8ac6168847058a))) (q (q (w 0xb9c16a400f947e 0x5ac038823d044a 0x7240e683410c42 0x28fc013c00f01e2) (w 0xb7437681a5108e 0xca015c0090002 0x540ce817302de 0x1b540d684db12e6)) (q (w 0xac36f8859045a 0x1b942ef82590d72 0x1bac00080190052 0x5600c80050012) (w 0x2264263818f0da9 0x1b9400186df10b2 0x5429480010012 0xb644894001806e))))))) (q (q (q (q (q (q (w 0x362001c5e30272 0x29344934009888e 0x7200ac899157e 0x49c0988051104e) (w 0x10400c402982e2 0xac24580288057 0x64002805f0002 0x184c01b80ca8053)) (q (w 0x6401484e50bca 0x1bfa014c0290076 0xae00c85e5053a 0xa045c080fd0341) (w 0x136c0b28163128a 0xa2019c12d0916 0x1c0200ac589002a 0x3543cc403781aa))) (q (q (w 0x1a342c989268077 0x54382404b8052 0x3c10981f8809b 0x1ea406a879909b6) (w 0x51c026812d002a 0x5601484610002 0xee000848b0075 0xcd42c48047007d)) (q (w 0xd04136804b0cd6 0xec0f985031642 0x51c0d28847002a 0x1bec00ac0290002) (w 0xfe06a87648077 0x1d9426d80610f95 0x4b400a876901aa 0xfa01dc0010076)))) (q (q (q (w 0x400a803b0916 0xee1cd8294802b 0x8f457d8445167d 0x73433586210356) (w 0x9a01fc0f10682 0x11840008147034a 0x28fc13680150a52 0x9e3838029108e)) (q (w 0x724023c40315f9 0x51c0d2860f0c1a 0xec00b404b8002 0x409685df07c2) (w 0x3c01f804a8077 0x211c2288a3f185a 0x40a381a50f36 0x354136852908c2))) (q (q (w 0x14d2007c029002a 0x211c0258afb0682 0x11041ea8961089a 0x3c24587df0076) (w 0xb1406a826d004e 0x11840008147034a 0x542ef85290052 0x1d92013c6fb001f)) (q (w 0x3c01380d50156 0x31a007c001002a 0xaf405980170132 0x804001831f0736) (w 0x24400e828d120a 0x13544a28165065e 0x178c01480370916 0xe000800f0266))))) (q (q (q (q (w 0xd345da87df0539 0x400785e30006 0x2bea001c0190bca 0x8c18a85770232) (w 0x114433786710c02 0x211c13684bb0482 0xa40a381a50f22 0xc000820b03a2)) (q (w 0x10400c80050032 0x6400280190006 0x56001802b001f 0x400a84e5017d) (w 0x640028003001e 0x1b92001c0310003 0xc3a007c00101be 0x12ca00ac3111276))) (q (q (w 0x66187830b03d6 0x2c0c2c486131241 0x9e04d86008047 0xa648c8267011d) (w 0x8dc0f98ad5161e 0xc6c375402b8842 0x97c3bc8231085a 0xde00080030dda)) (q (w 0x4643ae82cb051d 0x88401584210992 0x12ec6168b6d0c02 0x3a421686ed0a1a) (w 0x97c3bc8003006e 0xc4378402b8002 0xc4002802a8063 0x4013402b8002)))) (q (q (q (w 0xdac075813a804f 0x419b80c505e6 0xe54012861a8063 0x34c2bb859d0d2e) (w 0x275c4db860d11a2 0x1814300815b11f2 0x1de401584bb143a 0x32012c0010062)) (q (w 0x94272802b028e 0x9610f8b0e801b 0x74507809d06b9 0xdbc0ee81e102f2) (w 0x139414d40318002 0x142c4458524806f 0x8c30987ad0062 0x1b4c38584e5066e))) (q (q (w 0x12ec22f8375062e 0x5e201dc0370002 0x219c2628039083a 0x272404980bb06ba) (w 0x27c0cf801d0da6 0x78c17c85cf024a 0x13940a38497066e 0x42ef850b06de)) (q (w 0x1b4c26388868073 0xe40f0803104ca 0x125c01186130f5a 0x1c2c21684e5028e) (w 0xdc01d80eb0002 0xac006876f02ba 0x8e0008232801b 0x120a015c24b05e5)))))) (q (q (q (q (q (w 0x173c09e81790182 0xbd421281c50326 0xc600082f30046 0x741ac813d0139) (w 0x102c0ee81e102f2 0xc201bc001066e 0x9e01b80270bda 0x3fc00083370055)) (q (w 0x2c3a015c001018a 0x131c0be81dd0316 0x2c25d88991832 0x4f400082570086) (w 0x3cc01a825701ba 0x342f2802f0002 0x32005c00104be 0x132460a402f8056))) (q (q (w 0x306444c80590b46 0x2c243068589085a 0x3ac18b40318b12 0x6c41ad86cd050e) (w 0xcdc01340358002 0x9e00085db0026 0xd4013818d0d99 0x1c243c787050976)) (q (w 0x1de401780130062 0xefa013c00b001a 0x226460c84c9004a 0x10c012c4bb00b2) (w 0x1da43b5877904ae 0x9c006842d0026 0xbd2005c0010016 0x4190400d8002)))) (q (q (q (w 0xbe000832a804f 0xbca018c00105f1 0x410340358002 0xe600080fa806f) (w 0xcc201dc0010679 0x419b403f8002 0x13600082d08097 0xdaa028c00103c1)) (q (w 0x41b740538002 0x17e000834480b3 0xe72030c0010285 0x4082406b8002) (w 0x1d600081a680df 0x291a040c00107d9 0x420440838002 0x236000840a8117))) (q (q (w 0x105a047c00111f1 0x413c40918002 0x256000841a8127 0xa1a04bc00109d5) (w 0x417140998002 0x27600083848137 0x9ea04fc0010849 0x405d40a18002)) (q (w 0x29e00080c48147 0x322055c0010251 0x408a40ad8002 0x2ce0008230815f) (w 0x97a05ac00104e5 0x412b40b78002 0x6000814a8173 0x2ee00580030dcd))))) (q (q (q (q (w 0x281a05ec83108b5 0x19ac1c58621095a 0x66a05fc3350cde 0x1d2060c60d0ac6) (w 0x2f423d407581d6 0x14cc56683ff0b56 0x2f62c48899124e 0x3160f98ad50002)) (q (w 0x1e7a02dc00b00b5 0xae005805b0056 0x131c123805104c9 0x1de4025860f0336) (w 0x1c0428584610f36 0xab4114405b8016 0xcfc04b835d066a 0x3e402d834103fa))) (q (q (w 0x125c03f8c2d00da 0x179430980c50f32 0x11843cd87790a1a 0x2ec015800b028e) (w 0xcfc03f879c80b7 0x1e640f985890c1a 0xac02d879f0026 0x85c015c00b0176)) (q (w 0x22c0eb405b8016 0x1e7c07f80a70926 0xac005820b00b6 0x1e7c0098adc80b7) (w 0x1e2c113805b000a 0x19a015c00b0056 0x1f2c19f821b1336 0xc37585890c16)))) (q (q (q (w 0x19e00186f080b7 0x2202dc0b300b5 0x2fc0b6810f059a 0x2da42a48acd010a) (w 0x26128863f0cde 0x25c464836d0669 0x15e400440858af2 0x162430589e300d2)) (q (w 0x122004c7cb0686 0x1f2c19f80090436 0x91a004c05b0ef2 0x66a024c04b00a6) (w 0x204c0d140bb8f52 0x7f4135864f14fe 0x163c0448b3f077e 0xa62044c3430682))) (q (q (w 0x182c23d868d07fa 0x2ec1a083430112 0x243d48c2d0092 0x29c230800b0ef2) (w 0x1522004c0b300b6 0x19340d188d90a82 0xac4157866e80b7 0x16c418281548177)) (q (w 0x186c48186490346 0x19bc54a81bb0852 0x27a441181f103d6 0x16c03f80bb06da) (w 0x2fe0878c1e8177 0x31e0f98b210189 0x11e30680470c1d 0x2b5405e8b690051))))))))) (q (q (q (q (q (q (q (w 0x1bb437581f30b12 0x7b418280008053 0x12dc24f805b04ba 0x183c02380c101ea) (w 0x2ea000cc2d0c1a 0xd0405dc05b0352 0x1fc3d480bf0002 0xc4c28029018e)) (q (w 0x2c3bc804b0a1a 0x242f2802988c2 0xe4404a8a2c817b 0x4404f801d122e) (w 0x16428583a10736 0x166c2ce80b08023 0x183c06085871322 0x97204ac1610c1a))) (q (q (w 0x126c03880770106 0x183c02380c1012a 0x28c00e4047985a 0x279404b80590962) (w 0x11c19f834300e3 0x1bb436a86b909b6 0x11e2ef84610006 0x1de03f80bf0175)) (q (w 0x281402d867f0075 0x2541a080770492 0x177c4c2804700fe 0x179405e85290a16) (w 0x2c3bc804b0a1a 0x11e015800908c2 0xac04880290011 0x161c008854e8053)))) (q (q (q (w 0x18342ef850b03d2 0xa4009870b0056 0x114c3004011808e 0x5ac0d485790b62) (w 0x2a8c07a80ef0a92 0xd04183830103e2 0x14a43bc850d0022 0x4c00186f10f5e)) (q (w 0x4600480470052 0x186c3378a2702b5 0x3d44a1405b8c42 0x16bc165805b0107) (w 0xc3c184858f0226 0x1de44eb860d0472 0x4c00186f10f5e 0x25e00880470052))) (q (q (w 0x15b412680370039 0x20c50784410332 0x177c009801f803e 0x43c089805a806f) (w 0xc4028801c8107 0x10c55180eb00b2 0xc3416182cd00b6 0x1ebc3bc804b0106)) (q (w 0xdc018c0030de2 0x1bc4285804b0b1e 0x1c2c26d80090006 0xac02380290026) (w 0xd0c1a0833f0022 0x12c00f4037812e 0xc37885df0a16 0xa4009870b09b6))))) (q (q (q (q (w 0x25c19f802b008e 0x108c1ff83b4803f 0x1bc403f801f0062 0x4c38580090006) (w 0xd0400880470052 0xdc30580970686 0xecc12d845c8013 0x1e52008c37b01ea)) (q (w 0x14007401f80ba 0xaa014c0670012 0xc600280090082 0x110c05989630f59) (w 0xa40188795022e 0x18440e040318012 0x29c01880ff0116 0x1043ca40318056))) (q (q (w 0x19a01bc0090056 0xa344ca4047800a 0x17045b08169002e 0x207c4a7801500c6) (w 0xe1c1b381e90b0e 0x133c188830f0c1a 0x12544eb860f098e 0x1c2c3d78117028e)) (q (w 0x1447887ad0a16 0xac0188029006e 0x15404740158012 0x1284304875d0c06) (w 0x101408b807308d2 0x1ebc00a83410886 0x1de40148037000a 0x3840ca40158062)))) (q (q (q (w 0xac0048031002a 0x26fc1448098802f 0x65400b88f10e0a 0xac01880150026) (w 0xcc37d40098012 0x2400587650dbe 0xdb40328536802b 0x162423d868d01f2)) (q (w 0x1da444c8c2d0092 0x1dac3bc80a70166 0x5e230800b0012 0x11ec10c83250da1) (w 0x30b4034857901f2 0x1de408587cb1132 0x1fc00584610ed6 0x16240048015002e))) (q (q (w 0x1b419f80708053 0x1b0c37d84db012a 0x4c285876f00fa 0x1fc0148769008a) (w 0x1de42308015002e 0x5600580090eca 0x3fc04586110be1 0x1dbc3b2804b014e)) (q (w 0x24005801503a2 0xa600486fa802f 0x18440d881230d85 0x4c3b480170052) (w 0x1d9400a81d10ede 0x2bc004c00b0012 0x27400186d48017 0x3e0048047001e)))))) (q (q (q (q (q (w 0x17c1ac81b70239 0x2c049800f0096 0x1ac05c400b8012 0x26004800b0126) (w 0x2e05280ad0035 0x27c00e80ab0069 0xa4c00482fc801f 0x21d405a4015809e)) (q (w 0xea00bc00900c2 0x26cc287867d13e6 0x66c061849f078e 0x18040ad808f0c1e) (w 0x6e2bd860514e6 0x3042b8808900d1 0x1b9c2bd801b096e 0x1e5c3ba879b0006))) (q (q (w 0x1c9a00dc009002e 0x2fc297401d8a0a 0xccc0d1807911d2 0xa61df86970c9e) (w 0xae1bf88690385 0x1c0200dc01b0029 0x5c00d8765013a 0x28043c54015802a)) (q (w 0x21da00ac009002a 0x1e8c01240178012 0x1de443a8009085a 0x3c02180170206) (w 0xc01f8013011a 0x1e5a00bc009002a 0x5e00480170142 0x3ca00dc2750321)))) (q (q (q (w 0x184012c0b5136a 0x27438140318012 0x5c01887670067 0xde4058009002a) (w 0xdc3b4809d0e09 0x5c00a80130062 0x17c0db8a248063 0x1e642b889b50eca)) (q (w 0xfc00980310f2e 0xc60048017002a 0x179401e80610dc9 0x54018878b002e) (w 0x2b401a40158012 0x6d200bc09f039e 0x27f45e08939096a 0xc600485710996))) (q (q (w 0xc400480050f4d 0x1d2018c0150e12 0x22643b48b65009a 0x132c01880130e12) (w 0x20143804031802a 0x5201ac04d021a 0x4c0544037800a 0x89c08b80370f3e)) (q (w 0xee00a803108c2 0x4c3cc803516bd 0xec3b280370f3e 0x1e9a00ac031002a) (w 0x10400a40318122 0xde00186ec806b 0x21201dcb5f0e09 0x1d9c03489e30686))))) (q (q (q (q (w 0x1de42c487cb0f46 0x236c497403d8012 0x1f2c19f803d0ae2 0x2fc0088690807b) (w 0x220c03d868d0732 0x10c11a813d0d96 0x1c0c01687a10bbe 0x3a008c009002a)) (q (w 0x1ba4381801100b2 0x1de43b380090006 0xe0508009007a 0x2d43d184e50189) (w 0x2007c009002a 0x177c03e80770682 0x2d43b3800f0f42 0x1de400a84e50f46))) (q (q (w 0x62000c0090006 0x6f401c8b3f019e 0x18ac42682ef142e 0x15ec5758a270d26) (w 0x2f043bc8037016e 0x443989390ae2 0x3d4015400f8006 0x13942bd8aeb0052)) (q (w 0x3c2b88bc1002a 0x4600180010ef2 0x27c428a859f0039 0x1da40d988a700fe) (w 0x1de40348011008a 0x3c2b8821d0bca 0x1c00480030002 0x2401840018012)))) (q (q (q (w 0xcc00a80010142 0xd4000c0a10012 0x7c37a878c8007 0x400a80030f2a) (w 0xe00280018012 0x1bc006801b11a9 0xd62002c009009a 0x6dc011400797b6)) (q (w 0x841ab8a25105e 0x1e0df8571000e 0x12c44cf8a69134d 0x15c30084950a9e) (w 0x51402980810016 0x5c1ac8253015a 0x1e9c2b88461039e 0x2400a80010006))) (q (q (w 0x46c08482e48017 0x16f441780230b8a 0x35c01083570136 0x6fc00387ad0016) (w 0x19c3d381470e16 0x1c0a003c0090006 0x21c3598009037e 0x1c00980150c22)) (q (w 0x101441a83b28017 0xde442080f501de 0x1e9c2218acf00fe 0xc00080670f5e) (w 0x36004800b0ef2 0x2400680250015 0x45c56a87a0801f 0x1b32008c0090002))))))) (q (q (q (w 0xec0d886b3151e 0x3c08b86110022 0x2c000800d0026 0x1acc3b44001802a) (w 0x1dbc3b380130c22 0x2400180150002 0x4d401381ae8003 0x25ec01781c5052e)) (q (w 0x141ac85b3105e 0xc003870b069a 0x184414840038002 0x177401f8013002a) (w 0x2400580010006 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h56 h58 h59 h62 h63 h64 h78 h80 h92 h94 h96 h100 h106 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696131 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z959,(R u37 Z1970 37),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z172,(R Z1128 u94 94),Z2219,Z3604⟩,⟨(R u78 Z491 78),Z1352,(R Z2486 u80 80),(R Z3972 u15 15)⟩,⟨(R (R u78 Z719 78) u80 80),Z1757,(R (R Z2800 u120 120) u126 126),Z4092⟩⟩,⟨⟨(R u1 Z37 1),Z1001,(R u36 Z2016 36),Z3325⟩,⟨(R Z296 u69 69),(R u85 Z1167 85),(R u37 Z2291 37),Z3755⟩,⟨(R Z538 u15 15),(R Z1392 u92 92),Z2590,Z3998⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1811,(R u56 Z2875 56),Z4141⟩⟩,⟨⟨Z87,(R Z1040 u92 92),Z2064,Z3447⟩,⟨(R Z400 u80 80),(R Z1231 u120 120),(R u78 Z2359 78),Z3901⟩,⟨Z558,(R u63 Z1566 63),Z2636,Z4025⟩,⟨Z898,(R u101 Z1889 101),(R u121 Z2937 121),Z898⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1069 85),Z2170,Z3501⟩,⟨(R u65 Z443 65),Z1293,Z2426,Z3926⟩,⟨(R Z613 u80 80),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R u37 (R u21 Z2710 21) 37),Z4052⟩,⟨Z929,(R u37 Z1913 37),(R u121 Z3040 121),Z929⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z970,(R u101 Z1985 101),(R u63 Z3231 63)⟩,⟨Z179,(R u21 Z1133 21),Z2255,Z3611⟩,⟨(R u78 Z502 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2511,(R Z3976 u15 15)⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u36 Z1770 36),(R u63 (R u56 Z2811 56) 63),Z4098⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u56 (R u36 Z2023 36) 56),Z3412⟩,⟨Z343,(R u85 Z1171 85),(R u101 Z2317 101),Z3767⟩,⟨Z543,(R u21 Z1458 21),Z2594,Z4002⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4148⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1048 21),(R u57 Z2076 57),Z3471⟩,⟨(R Z404 u80 80),(R u57 Z1245 57),(R u63 Z2385 63),Z3909⟩,⟨Z566,(R u96 Z1582 96),Z2643,Z4029⟩,⟨Z904,(R u101 Z1894 101),(R u121 Z2941 121),Z904⟩⟩,⟨⟨Z146,(R u21 Z1077 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3519⟩,⟨Z455,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2444,Z3932⟩,⟨Z618,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z4058⟩,⟨Z936,(R u101 Z1936 101),Z3084,Z936⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z981,(R u101 Z1995 101),(R u96 Z3309 96)⟩,⟨(R Z190 u100 100),(R u21 Z1143 21),(R (R Z2270 u100 100) u106 106),Z3651⟩,⟨Z516,Z1378,Z2551,Z3983⟩,⟨Z765,(R u36 Z1774 36),(R u63 (R u56 Z2815 56) 63),Z4127⟩⟩,⟨⟨(R u65 Z64 65),Z1025,(R u56 (R u36 Z2030 36) 56),Z3422⟩,⟨(R Z349 u69 69),(R u56 Z1195 56),Z2329,Z3823⟩,⟨Z547,(R u85 Z1488 85),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4007⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z4157⟩⟩,⟨⟨(R u65 Z115 65),(R u21 (R Z1059 u5 5) 21),(R Z2112 u106 106),Z3488⟩,⟨(R u1 Z411 1),(R u121 Z1265 121),(R u63 Z2399 63),Z3913⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1591,Z2675,Z4037⟩,⟨Z921,(R u101 Z1901 101),(R u121 Z2945 121),Z921⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1083 21),Z2200,Z3525⟩,⟨(R u42 Z469 42),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3937⟩,⟨(R u78 Z647 78),(R u101 (R u65 Z1703 65) 101),(R u62 (R u56 Z2764 56) 62),Z4083⟩,⟨Z944,(R u101 Z1940 101),(R Z3100 u92 92),Z944⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z988,(R u101 Z1999 101),Z3319⟩,⟨Z289,(R u85 Z1157 85),Z2276,Z3666⟩,⟨Z528,(R Z1388 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3990⟩,⟨(R Z773 u80 80),Z1791,(R (R Z2856 u120 120) u127 127),Z4134⟩⟩,⟨⟨(R u65 Z68 65),Z1034,(R (R Z2058 u100 100) u120 120),Z3428⟩,⟨Z371,(R u96 Z1216 96),(R u42 Z2340 42),Z3895⟩,⟨Z554,(R u62 Z1507 62),Z2629,Z4018⟩,⟨Z894,(R u37 Z1879 37),(R u121 Z2933 121),Z894⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1064 85),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3495⟩,⟨(R Z429 u137 137),(R u121 Z1277 121),Z2413,Z3921⟩,⟨Z595,(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R (R Z2696 u100 100) u120 120),Z4043⟩,⟨Z925,(R u37 Z1907 37),(R u121 Z3027 121),Z925⟩⟩,⟨⟨Z158,(R u85 Z1106 85),Z2211,Z3560⟩,⟨(R u42 Z479 42),(R Z1338 u92 92),Z2478,(R Z3964 u15 15)⟩,⟨(R Z670 u69 69),(R u42 (R u36 Z1726 36) 42),(R u62 (R u56 Z2768 56) 62),Z4087⟩,⟨Z954,(R u37 Z1959 37),(R Z3104 u92 92),Z954⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z962,(R u37 Z1972 37),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z173,Z1129,Z2220,Z3608⟩,⟨(R u78 Z496 78),Z1353,(R Z2487 u80 80),(R Z3973 u15 15)⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z1760 u100 100) u106 106),(R (R Z2801 u120 120) u126 126),Z4093⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1011 u28 28) u52 52) u148 148),(R u56 (R u36 Z2017 36) 56),Z3326⟩,⟨Z331,(R u85 Z1168 85),(R (R Z2299 u61 61) u173 173),Z3756⟩,⟨Z539,Z1393,Z2591,Z3999⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z1813 u100 100),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4142⟩⟩,⟨⟨Z88,(R Z1041 u92 92),(R u57 (R u42 Z2067 42) 57),Z3449⟩,⟨(R Z401 u80 80),Z1235,(R u78 Z2370 78),Z3902⟩,⟨Z560,(R u63 Z1571 63),Z2639,Z4026⟩,⟨Z899,(R u101 Z1890 101),(R u121 Z2938 121),Z899⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1073 85),Z2183,Z3505⟩,⟨(R u65 Z447 65),Z1294,(R Z2429 u127 127),Z3927⟩,⟨(R (R Z614 u80 80) u92 92),Z1659,(R u37 (R u21 Z2716 21) 37),Z4055⟩,⟨Z930,(R u101 Z1932 101),(R u121 Z3041 121),Z930⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z971,(R u101 Z1986 101),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z181,(R u21 Z1140 21),Z2256,Z3612⟩,⟨(R Z509 u106 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2516 121),(R Z3978 u15 15)⟩,⟨Z761,(R u36 Z1771 36),(R u56 Z2812 56),Z4124⟩⟩,⟨⟨(R u1 Z45 1),Z1016,(R u56 Z2025 56),Z3415⟩,⟨Z344,Z1180,(R u101 Z2320 101),Z3769⟩,⟨Z544,(R u21 Z1461 21),Z2606,Z4003⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u57 Z2926 57),Z4149⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1050 21),(R u57 Z2080 57),Z3472⟩,⟨(R Z405 u80 80),(R u57 Z1248 57),(R u63 Z2388 63),Z3910⟩,⟨Z567,(R u96 Z1584 96),Z2644,Z4031⟩,⟨Z906,(R u101 Z1895 101),(R u121 Z2942 121),Z906⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1078 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3521⟩,⟨Z459,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2450,Z3933⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z4059⟩,⟨Z941,(R u101 Z1937 101),Z3090,Z941⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z982,(R u101 Z1996 101),(R (R (R Z3311 u120 120) u126 126) u127 127)⟩,⟨(R u78 Z284 78),(R u21 Z1144 21),(R (R Z2271 u100 100) u106 106),Z3661⟩,⟨Z520,Z1381,Z2560,Z3984⟩,⟨Z766,(R u36 Z1775 36),(R u63 Z2823 63),Z4128⟩⟩,⟨⟨(R u65 Z65 65),Z1027,(R u56 Z2031 56),Z3424⟩,⟨(R Z352 u69 69),(R u56 Z1201 56),(R u42 Z2330 42),Z3854⟩,⟨Z548,(R u85 Z1490 85),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4008⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u121 Z2930 121),(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1060 85),(R u42 Z2124 42),Z3489⟩,⟨(R u1 Z414 1),(R u121 Z1268 121),(R Z2404 u15 15),Z3915⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1596,Z2677,Z4040⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),(R u121 Z2974 121),Z922⟩⟩,⟨⟨Z155,(R u21 Z1085 21),Z2201,Z3545⟩,⟨Z473,(R (R Z1335 u92 92) u94 94),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3961 u15 15)⟩,⟨(R u78 Z648 78),(R u101 (R u65 Z1704 65) 101),(R u56 Z2765 56),Z4084⟩,⟨Z945,(R u101 Z1941 101),(R Z3101 u92 92),Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z989,(R u101 Z2000 101),Z3321⟩,⟨(R u78 Z290 78),(R u85 Z1158 85),(R u37 Z2278 37),Z3668⟩,⟨Z532,(R Z1389 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3991⟩,⟨(R Z774 u80 80),Z1808,(R u56 Z2862 56),Z4135⟩⟩,⟨⟨(R u65 Z69 65),(R Z1036 u92 92),(R (R Z2060 u100 100) u120 120),Z3430⟩,⟨Z382,(R u96 Z1219 96),(R u62 (R u42 Z2341 42) 62),(R Z3897 u15 15)⟩,⟨Z555,(R u62 Z1518 62),Z2630,Z4020⟩,⟨Z895,(R u37 Z1880 37),(R u121 Z2934 121),Z895⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1065 85),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3496⟩,⟨(R u65 Z434 65),(R u121 Z1280 121),Z2415,Z3922⟩,⟨Z600,(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R Z2698 u100 100) u120 120),Z4044⟩,⟨Z926,(R u37 Z1908 37),(R u121 Z3028 121),Z926⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1108 85),Z2214,Z3598⟩,⟨(R Z480 u14 14),(R Z1339 u94 94),(R Z2483 u80 80),(R Z3965 u15 15)⟩,⟨(R u78 Z702 78),(R u42 (R u36 Z1727 36) 42),(R u62 Z2770 62),Z4088⟩,⟨Z955,(R u37 Z1960 37),(R u121 Z3150 121),Z955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z967,(R u37 Z1974 37),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z175,(R u21 Z1130 21),Z2221,Z3609⟩,⟨(R u78 Z497 78),Z1355,Z2488,(R Z3974 u15 15)⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R (R Z1762 u100 100) u106 106),(R (R Z2803 u120 120) u126 126),Z4094⟩⟩,⟨⟨(R u1 Z39 1),(R (R (R Z1013 u28 28) u52 52) u148 148),(R u56 Z2019 56),Z3327⟩,⟨Z334,(R u85 Z1169 85),(R u101 Z2311 101),Z3757⟩,⟨Z541,(R u21 Z1449 21),Z2592,Z4000⟩,⟨Z830,(R Z1814 u100 100),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4143⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1044 21),(R u57 (R u42 Z2070 42) 57),Z3469⟩,⟨Z402,(R u57 Z1239 57),(R (R Z2376 u106 106) u126 126),Z3905⟩,⟨Z562,(R (R Z1574 u15 15) u32 32),Z2641,Z4027⟩,⟨Z901,(R u101 Z1891 101),(R u121 Z2939 121),Z901⟩⟩,⟨⟨Z139,(R u85 (R Z1075 u69 69) 85),Z2188,Z3506⟩,⟨(R u65 Z449 65),Z1296,Z2435,Z3930⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z4056⟩,⟨Z932,(R u101 Z1933 101),Z3052,Z932⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z972,(R u101 Z1987 101),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨Z184,(R u21 Z1141 21),Z2259,Z3613⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2541,Z3981⟩,⟨Z762,(R u36 Z1772 36),(R u56 Z2813 56),Z4125⟩⟩,⟨⟨(R u65 Z62 65),Z1021,(R u56 (R u36 Z2028 36) 56),Z3417⟩,⟨Z346,Z1182,(R u101 Z2322 101),Z3773⟩,⟨Z545,(R u85 Z1484 85),Z2610,Z4004⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R u57 Z2927 57),Z4151⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1052 21),(R u121 Z2102 121),Z3473⟩,⟨Z406,(R u57 Z1251 57),(R u63 Z2390 63),Z3911⟩,⟨Z570,(R u96 Z1585 96),Z2645,Z4034⟩,⟨Z908,(R u101 Z1896 101),(R u121 Z2943 121),Z908⟩⟩,⟨⟨Z149,(R u21 Z1080 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3522⟩,⟨Z462,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3934⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z4060⟩,⟨Z942,(R u101 Z1938 101),Z3095,Z942⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z983,(R u101 Z1997 101),Z3317⟩,⟨(R u78 Z287 78),(R Z1154 u151 151),(R (R Z2273 u100 100) u106 106),Z3663⟩,⟨Z521,Z1384,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3985⟩,⟨(R Z771 u80 80),Z1782,(R u63 Z2824 63),Z4130⟩⟩,⟨⟨(R u65 Z66 65),Z1028,Z2046,Z3425⟩,⟨Z353,(R Z1203 u32 32),(R u62 Z2332 62),Z3866⟩,⟨Z550,(R u85 Z1493 85),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4012⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u121 Z2931 121),(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1061 85),(R u42 Z2126 42),Z3491⟩,⟨(R u1 Z420 1),(R u121 Z1271 121),Z2409,(R Z3919 u15 15)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1605 u127 127),Z2682,Z4041⟩,⟨Z923,Z1905,(R u121 Z2976 121),Z923⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1103 85),Z2205,Z3546⟩,⟨(R u42 Z474 42),(R (R Z1336 u92 92) u94 94),Z2467,(R Z3962 u15 15)⟩,⟨(R u78 Z650 78),Z1712,(R u56 Z2766 56),Z4085⟩,⟨Z946,Z1957,(R Z3102 u92 92),Z946⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z990,Z2009,Z3322⟩,⟨(R u78 Z291 78),(R u85 Z1159 85),(R u37 Z2281 37),Z3670⟩,⟨(R Z533 u15 15),(R Z1390 u92 92),Z2588,Z3992⟩,⟨(R Z775 u80 80),Z1809,(R u56 Z2863 56),Z4136⟩⟩,⟨⟨(R u65 Z70 65),(R Z1037 u92 92),(R (R Z2062 u100 100) u120 120),Z3443⟩,⟨Z385,(R u96 Z1222 96),(R u62 Z2343 62),Z3899⟩,⟨Z556,(R (R Z1521 u14 14) u32 32),Z2632,Z4021⟩,⟨Z896,(R u37 Z1885 37),(R u121 Z2935 121),Z896⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1066 85),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3498⟩,⟨(R u65 Z437 65),Z1282,Z2417,Z3923⟩,⟨Z606,(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R Z2699 u100 100) u120 120),Z4045⟩,⟨Z927,(R u37 Z1910 37),(R u121 Z3029 121),Z927⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1109 85),Z2217,Z3601⟩,⟨(R u78 Z486 78),(R (R Z1340 u92 92) u94 94),(R Z2484 u80 80),(R Z3968 u15 15)⟩,⟨(R u78 Z704 78),(R u42 Z1729 42),(R u62 Z2771 62),Z4089⟩,⟨Z956,(R u37 Z1961 37),(R (R Z3155 u126 126) u127 127),Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z969,(R Z1983 u167 167),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z178,(R u21 Z1131 21),Z2222,Z3610⟩,⟨Z499,Z1358,(R u57 Z2490 57),(R Z3975 u15 15)⟩,⟨(R (R u78 Z722 78) u94 94),Z1765,Z2806,Z4097⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2022 36),Z3328⟩,⟨Z335,(R u85 Z1170 85),(R u101 Z2313 101),Z3765⟩,⟨Z542,(R u21 Z1452 21),Z2593,Z4001⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1815 u100 100),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4145⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1046 21),(R u57 (R u42 Z2074 42) 57),Z3470⟩,⟨(R Z403 u80 80),(R u57 Z1242 57),Z2382,Z3908⟩,⟨Z565,(R u96 Z1580 96),Z2642,Z4028⟩,⟨Z903,(R u101 Z1892 101),(R u121 Z2940 121),Z903⟩⟩,⟨⟨Z141,Z1076,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u65 Z450 65),Z1305,Z2439,Z3931⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z4057⟩,⟨Z934,(R u101 Z1934 101),Z3083,Z934⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z980,(R u101 Z1988 101),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨(R Z189 u100 100),(R u21 Z1142 21),Z2268,Z3645⟩,⟨Z515,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2547,Z3982⟩,⟨Z764,(R u36 Z1773 36),(R u63 (R u56 Z2814 56) 63),Z4126⟩⟩,⟨⟨(R u65 Z63 65),Z1022,(R u36 Z2029 36),Z3420⟩,⟨(R Z348 u69 69),(R u56 Z1189 56),Z2325,Z3774⟩,⟨Z546,(R u85 Z1487 85),Z2613,Z4006⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),(R u57 Z2928 57),Z4156⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1057 21),(R u121 Z2106 121),Z3475⟩,⟨(R u1 Z408 1),Z1256,(R u63 Z2394 63),Z3912⟩,⟨Z576,(R u96 Z1587 96),Z2646,Z4036⟩,⟨Z920,(R u101 Z1898 101),(R u121 Z2944 121),Z920⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1081 21),Z2198,Z3524⟩,⟨(R u42 Z463 42),(R (R Z1313 u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3935⟩,⟨(R u78 Z645 78),(R u101 (R u65 Z1698 65) 101),Z2753,Z4062⟩,⟨Z943,(R u101 Z1939 101),Z3099,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z985,(R u101 Z1998 101),Z3318⟩,⟨(R u78 Z288 78),(R u85 Z1156 85),(R (R Z2275 u100 100) u106 106),Z3665⟩,⟨Z522,Z1387,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3986⟩,⟨(R Z772 u80 80),Z1785,Z2851,Z4133⟩⟩,⟨⟨(R u65 Z67 65),Z1031,Z2052,Z3427⟩,⟨Z370,(R u96 Z1213 96),(R u62 (R u42 Z2335 42) 62),Z3868⟩,⟨Z551,(R Z1496 u94 94),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4017⟩,⟨Z883,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u121 Z2932 121),Z883⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1062 85),(R u42 Z2135 42),Z3493⟩,⟨(R u1 Z421 1),(R u121 Z1274 121),Z2412,Z3920⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1641 96),Z2688,Z4042⟩,⟨Z924,(R u37 Z1906 37),(R u121 Z2981 121),Z924⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1105 85),Z2206,Z3559⟩,⟨(R u42 Z475 42),(R (R Z1337 u92 92) u94 94),Z2473,(R Z3963 u15 15)⟩,⟨Z656,(R u42 (R u36 Z1723 36) 42),(R u62 (R u56 Z2767 56) 62),Z4086⟩,⟨Z953,Z1958,(R Z3103 u92 92),Z953⟩⟩⟩,⟨⟨⟨Z35,Z992,Z2011,Z3323⟩,⟨(R u78 Z293 78),(R u85 Z1166 85),(R u37 Z2287 37),Z3752⟩,⟨(R Z534 u15 15),(R Z1391 u92 92),Z2589,Z3997⟩,⟨Z795,Z1810,(R u56 Z2869 56),Z4138⟩⟩,⟨⟨(R u65 Z71 65),(R Z1039 u92 92),(R (R Z2063 u100 100) u120 120),Z3446⟩,⟨Z398,(R u96 Z1225 96),(R u62 (R u42 Z2346 42) 62),Z3900⟩,⟨Z557,Z1553,Z2633,Z4024⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z897⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1068 85),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3500⟩,⟨(R u65 Z441 65),Z1288,Z2421,Z3924⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2700,Z4047⟩,⟨Z928,(R u37 Z1911 37),(R u121 Z3039 121),Z928⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1112 85),Z2218,Z3603⟩,⟨Z488,Z1341,(R Z2485 u80 80),(R Z3971 u15 15)⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u42 Z1732 42),Z2798,Z4090⟩,⟨Z957,(R u37 Z1969 37),(R u62 Z3178 62),Z957⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
