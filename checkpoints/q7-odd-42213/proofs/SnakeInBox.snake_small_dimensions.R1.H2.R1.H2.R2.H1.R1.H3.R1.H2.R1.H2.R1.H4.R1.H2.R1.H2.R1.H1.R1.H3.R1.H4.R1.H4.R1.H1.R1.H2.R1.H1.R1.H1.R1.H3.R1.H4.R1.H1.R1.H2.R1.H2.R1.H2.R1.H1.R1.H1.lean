import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550545711156) (lf 57349) (lf 57349)) (lf 97318121808009) (lf 14027432077) (lf 60480387940400)) (node (lf 11342585993) (lf 1450033) (lf 990910679573102740) (lf 69827176546366)) (node (lf 12147925125) (lf 4094124059) (lf 69825364451415) (lf 3195197)) (node (lf 319523) (lf 15369543813) (lf 57731273498665) (lf 9664462864))) (node (node (node (lf 4630585349) (lf 15772319828) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 7449731087) (lf 2056371)) (node (lf 1187857) (lf 97318524493969) (lf 1108004270019068102) (lf 3162371)) (node (lf 17593863929864) (lf 8389107765) (lf 53332555735073) (lf 3260743)) (node (lf 88253503491431971867082756) (lf 15503777927) (lf 876643) (lf 126454038577176))) (node (node (node (lf 2617319431) (lf 126459138850916) (lf 2617319431) (lf 2617319431)) (lf 4094009357) (lf 53331750395921) (lf 8523833403)) (node (lf 3422740499) (lf 33538661834789) (lf 14832853203) (lf 3178773)) (node (lf 10403094669) (lf 1564859) (lf 59930162274341) (lf 3293533)) (node (lf 25841275035655) (lf 15638143113) (lf 139104127590605) (lf 1335392))) (node (node (lf 9739988966106397196292) (lf 7449485359) (lf 14430134419) (lf 563017030879117372)) (node (lf 46732801122309) (lf 846777897163456660) (lf 12839492374438441861196) (lf 3326245)) (node (lf 122058542678170) (lf 1614019) (lf 56631493189671) (lf 3309935)) (node (lf 26940786663461) (lf 1695939) (lf 140203773452463) (lf 117659019165736)))) (node (node (node (node (lf 1106053) (lf 1597536) (lf 1106053) (lf 1106053)) (lf 6789194545579406164104) (lf 15906611405) (lf 1007699)) (node (lf 11611021453) (lf 401455) (lf 52232641372183) (lf 141304358887615)) (node (lf 47830433718291) (lf 12819341499) (lf 12913288357382577635406) (lf 3277119)) (node (lf 1368227) (lf 125908377182341) (lf 860261) (lf 15771762704))) (node (node (node (lf 2508919334607006007301) (lf 125358687682646) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1925293) (lf 16040730831) (lf 1126035161941164210)) (node (lf 97316511015049) (lf 1466419) (lf 119311441764505) (lf 3252619)) (node (lf 972865490711117960) (lf 12685107381) (lf 53332622835744) (lf 3195211)) (node (lf 95119098552453) (lf 127008023044231) (lf 1925347) (lf 139648178307096))) (node (node (node (lf 4765048839) (lf 139653278580836) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 14027432081) (lf 16980598971)) (node (lf 12013707411) (lf 32988906012708) (lf 14967070875) (lf 3326229)) (node (lf 14832607373) (lf 17114325167) (lf 486445941139210276) (lf 3277151)) (node (lf 10847144907794593103878) (lf 1044953874094915720) (lf 1067481769849749676) (lf 15436374118))) (node (node (lf 9731907719) (lf 7449600047) (lf 51132995510293) (lf 141304224653501)) (node (lf 10268876947) (lf 1107989974287270054) (lf 16980353243) (lf 3309863)) (node (lf 1318945) (lf 1613893) (lf 468430992672604198) (lf 3219847)) (node (lf 468396903785332744) (lf 1925339) (lf 1144045712696983726) (lf 11275165736)))) (node (node (node (node (lf 1335431) (lf 1925315) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 5436465223) (lf 679987)) (node (lf 918828891648401540) (lf 3288703017) (lf 51682885550102) (lf 9445881521099734106334)) (node (lf 1253401) (lf 12550824091) (lf 140202699579599) (lf 3195205)) (node (lf 29140078370853) (lf 56630687883271) (lf 15638257893) (lf 10939990040))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 16040845519) (lf 16577781975)) (node (lf 7674566190327676371080) (lf 11289668610479358230546) (lf 1794139) (lf 3326211)) (node (lf 7969822190145161560200) (lf 139100905971885) (lf 13060772241828668530722) (lf 3342667)) (node (lf 125905424130181) (lf 15637995717) (lf 7315693645) (lf 12080930868))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 6107603027) (lf 2072701)) (node (lf 945853788618653843) (lf 99517816152213) (lf 53332555817045) (lf 3293463)) (node (lf 990895282853200012) (lf 4228358177) (lf 1062977070778040516) (lf 3162467)) (node (lf 15503532199) (lf 745549) (lf 7449927759) (lf 1925283))) (node (node (lf 84122371432581) (lf 16040468655) (lf 50583239688212) (lf 1153060609606910140)) (node (lf 14295408787) (lf 135252682358950) (lf 16980353229) (lf 3244331)) (node (lf 6509830161) (lf 1459221260487196741) (lf 9076870068535266394310) (lf 83572547584016)) (node (lf 101716168335525) (lf 6241787981) (lf 7449976881) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 14227865684) (lf 873787397950718084) (lf 873787397950718084)) (lf 876589) (lf 7449731143) (lf 2023635)) (node (lf 113809185431687) (lf 3288670225) (lf 122609976631495) (lf 9445881518900173848766)) (node (lf 18143619751945) (lf 4094124085) (lf 1144036915530088654) (lf 3342661)) (node (lf 55528088969221) (lf 15503843527) (lf 128108541542568) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 876640) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 6510223439) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 1532083) (lf 6376087635) (lf 3227913)) (node (lf 14698373275) (lf 1564735) (lf 59930162520133) (lf 3293521)) (node (lf 125906229436549) (lf 15638143173) (lf 7315497005) (lf 14228414548))) (node (node (node (lf 22541666164743) (lf 17047576702) (lf 22541666164743) (lf 22541666164743)) (lf 8707709976289488437388) (lf 14430150867) (lf 68726792364093)) (node (lf 46732801122323) (lf 846777897163571364) (lf 68725987057749) (lf 3195173)) (node (lf 14966595727) (lf 4161241120) (lf 1062977070777794724) (lf 3309933)) (node (lf 127005338427527) (lf 1486246157188972620) (lf 69826438291535) (lf 17046986878))) (node (node (lf 10268778629) (lf 12819226767) (lf 990910679573217476) (lf 2089087)) (node (lf 14295441557) (lf 101716973658265) (lf 69825498701915) (lf 3227955)) (node (lf 10805780625) (lf 15369609413) (lf 9076870067985174806694) (lf 98965710602256)) (node (lf 128104984289447) (lf 7315628109) (lf 7315529777) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 139650057355316) (lf 155653) (lf 155653)) (lf 128104447385737) (lf 14832738501) (lf 60480119504944)) (node (lf 11342651529) (lf 3288719401) (lf 1761367) (lf 69827176415294)) (node (lf 14295408773) (lf 8254890043) (lf 69825364418639) (lf 3277117)) (node (lf 417827) (lf 125908377247941) (lf 860263) (lf 125353990062096))) (node (node (node (lf 2483200005) (lf 138552693194836) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 4058707078566841466894) (lf 1859795)) (node (lf 44533509398537) (lf 97318390276241) (lf 1108007568621101254) (lf 3187075)) (node (lf 101715094446217) (lf 8389107757) (lf 53332622934096) (lf 3293511)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 1007723) (lf 10201423896))) (node (node (node (lf 4764803079) (lf 15301697636) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 6510223377) (lf 114248139091603012690067514)) (node (lf 5570224147) (lf 33538661834773) (lf 16846135515) (lf 3227925)) (node (lf 14832328853) (lf 17114325179) (lf 486445941139456068) (lf 3342685)) (node (lf 56628003282983) (lf 1044953874766020804) (lf 139104127590573) (lf 15301640227))) (node (node (lf 9740061023700435124228) (lf 4228243495) (lf 8043744303020015894674) (lf 68726725247036)) (node (lf 10182836929063844724740) (lf 12416606375) (lf 12839492372788973043788) (lf 3211559)) (node (lf 999903581619568782) (lf 1630403) (lf 61029808136231) (lf 3342703)) (node (lf 22542605918217) (lf 1794255) (lf 131407143362735) (lf 11275075624)))) (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 15906480269) (lf 1007667)) (node (lf 13758505101) (lf 3288719377) (lf 51682885648454) (lf 141304358756543)) (node (lf 47830433718279) (lf 12685107355) (lf 140202699612375) (lf 3326271)) (node (lf 1466531) (lf 8412670172895966150788) (lf 7047258153) (lf 138548129792016))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 1433763) (lf 14966972615) (lf 17114783975)) (node (lf 114910844559501) (lf 3959857203) (lf 14564384921) (lf 3260675)) (node (lf 972878685320454292) (lf 139100906021045) (lf 53332488618016) (lf 3244363)) (node (lf 125905692598437) (lf 8486466157489704943750) (lf 2056427) (lf 11274616867))) (node (node (node (lf 11208302727) (lf 15435915366) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 114912791199888) (lf 17114816731)) (node (lf 14161191059) (lf 32988906012692) (lf 14698569883) (lf 3211543)) (node (lf 846764701211852940) (lf 2089151) (lf 130307497681061) (lf 3293535)) (node (lf 11745435815) (lf 1044953874766020744) (lf 1135037413930401964) (lf 876579))) (node (node (lf 92919001325703) (lf 11879702695) (lf 50583239802948) (lf 141304224522429)) (node (lf 99516071190675) (lf 135252682408114) (lf 139103053717709) (lf 3326247)) (node (lf 2214797329) (lf 55531042086981) (lf 495453140528185382) (lf 3277179)) (node (lf 468400752277372936) (lf 1053962173398220994) (lf 1076488969238724782) (lf 15771959336)))) (node (node (node (node (lf 1597575) (lf 16913031292) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 6376005711) (lf 67076786634802)) (node (lf 1216014783430647814) (lf 3288702993) (lf 119311441748167) (lf 9445881521099734106302)) (node (lf 18143619768341) (lf 16845856923) (lf 14967038159) (lf 3227973)) (node (lf 55528357437477) (lf 1468220762757849094) (lf 128108608659625) (lf 92369177608216))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 16040714383) (lf 2023655)) (node (lf 7674638247921714299016) (lf 1482931) (lf 6376104027) (lf 3350935)) (node (lf 1269907) (lf 16980091061) (lf 15504023779) (lf 3178833)) (node (lf 99517413499013) (lf 15638077639) (lf 7315693613) (lf 1597475))) (node (node (node (lf 891803995215036551) (lf 16912449643) (lf 891803995215036551) (lf 891803995215036551)) (lf 12684992653) (lf 5704933395) (lf 68727732019293)) (node (lf 1220629) (lf 103916265447589) (lf 68725987057755) (lf 3326231)) (node (lf 990895282450497676) (lf 4228259873) (lf 1062977070778040484) (lf 3309923)) (node (lf 127004935774343) (lf 745551) (lf 7449927727) (lf 16912449571))) (node (node (lf 92918464454789) (lf 12819226791) (lf 121510330785941) (lf 1153060609606779068)) (node (lf 117110136283283) (lf 12416622761) (lf 1135028616763703500) (lf 3260715)) (node (lf 1297089471455625232) (lf 1459212463857246212) (lf 9076870068535266394278) (lf 9663963152)) (node (lf 128104447402149) (lf 7315529805) (lf 7449944145) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 483375) (lf 5302181903) (lf 2023603)) (node (lf 11745239183) (lf 401449) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (lf 17593863946260) (lf 8389107771) (lf 53332690051153) (lf 3162439)) (node (lf 29140078338053) (lf 13893165191) (lf 1925227) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 1925216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 53331750412305) (lf 8389615707)) (node (lf 1204243) (lf 1466515) (lf 8255168603) (lf 3293449)) (node (lf 10805797005) (lf 8523341883) (lf 59930162520101) (lf 3178845)) (node (lf 6641602578041397330052) (lf 14564237449) (lf 68726792429645) (lf 14362001443))) (node (node (node (lf 13745036271621) (lf 139654889193596) (lf 13745036271621) (lf 13745036271621)) (lf 1433647) (lf 14698586323) (lf 68727664902236)) (node (lf 29138736029701) (lf 846777897163571348) (lf 68725987057741) (lf 3227941)) (node (lf 12819062927) (lf 34088887386144) (lf 1892455) (lf 3342701)) (node (lf 15503515783) (lf 1695949) (lf 69826438291503) (lf 98967321215016))) (node (node (lf 11342520453) (lf 16040583343) (lf 990910679573217428) (lf 69827243532351)) (node (lf 99516071190661) (lf 101716906541208) (lf 53332690001999) (lf 3277107)) (node (lf 10805780625) (lf 13758931077) (lf 1908841) (lf 13087408144)) (node (lf 101716168335497) (lf 14027432133) (lf 7047094321) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 14228676692) (lf 155655) (lf 155655)) (lf 128105521225897) (lf 15906480325) (lf 59380607877168)) (node (lf 9731940485) (lf 26941189333009) (lf 52232641470535) (lf 69826371108926)) (node (lf 14295670933) (lf 4228341811) (lf 12913153249393756520526) (lf 3326269)) (node (lf 811043) (lf 117111747289221) (lf 7047274537) (lf 126453501706256))) (node (node (node (lf 4630683653) (lf 139652204838996) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 14027448519) (lf 1859763)) (node (lf 2951695242168969052168) (lf 97318457409704) (lf 1108007568553951430) (lf 3195139)) (node (lf 119309428007061) (lf 68723570810925) (lf 436900847076114464) (lf 3342663)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 1941739) (lf 15771828248))) (node (node (node (lf 2617434119) (lf 15772450916) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 12396644407632502292496) (lf 17114833147)) (node (lf 3025491222364862709779) (lf 29140480991253) (lf 14832853147) (lf 3277077)) (node (lf 10805747853) (lf 17114325179) (lf 486445941139456036) (lf 3211615)) (node (lf 56627600613383) (lf 972891882010476680) (lf 130307497500845) (lf 15302156388))) (node (node (lf 84122371432583) (lf 7449468967) (lf 1744981) (lf 141304224768221)) (node (lf 10182981044251920580612) (lf 12819308711) (lf 139103053766869) (lf 3227943)) (node (lf 122058542678158) (lf 1728707) (lf 495453140528414790) (lf 3252619)) (node (lf 26940786647049) (lf 1925327) (lf 140203773255855) (lf 125355600674856)))) (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 811091)) (node (lf 13758472325) (lf 3288703017) (lf 51682885648406) (lf 140204578824383)) (node (lf 1252013892092182534) (lf 12819325083) (lf 14967070935) (lf 3350935)) (node (lf 1859747) (lf 1630279) (lf 7047258153) (lf 139647641436176))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 16040714439) (lf 17114783959)) (node (lf 114910844690577) (lf 3557187603) (lf 14564368537) (lf 3293443)) (node (lf 972878684850651272) (lf 16980091067) (lf 1859683) (lf 3260747)) (node (lf 99517145063557) (lf 14027382981) (lf 1941613) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 15772467302) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 1728595) (lf 17114816699)) (node (lf 12013756563) (lf 29140413874196) (lf 9224371956933029675162) (lf 3227927)) (node (lf 990879889287708812) (lf 17114325167) (lf 130307766132901) (lf 3318163)) (node (lf 127005338443943) (lf 1044953874766004360) (lf 1957999) (lf 1925155))) (node (node (lf 10268778631) (lf 12819243183) (lf 50583239802900) (lf 139104127525053)) (node (lf 117108257235091) (lf 135252279705766) (lf 14832804045) (lf 3162411)) (node (lf 53328528744465) (lf 55530505150469) (lf 131407277777063) (lf 3309947)) (node (lf 468400752277356552) (lf 1679437) (lf 1144045712696787118) (lf 138549740404776)))) (node (node (node (node (lf 1335443) (lf 17047249022) (lf 1335443) (lf 1335443)) (lf 385069) (lf 7449747535) (lf 2056439)) (node (lf 9731956871) (lf 401453) (lf 122610110881991) (lf 9445881521099733975230)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 17114587351) (lf 3260741)) (node (lf 29139809902597) (lf 1468229558850871302) (lf 15638257833) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 15301640288) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 8781650092566125265038) (lf 2023639)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 6241869907) (lf 3178761)) (node (lf 1532059) (lf 16980091053) (lf 8634112179769926238370) (lf 3211601)) (node (lf 125906229502117) (lf 15638143175) (lf 8389501005) (lf 1597603))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 6107619411) (lf 68727732019261)) (node (lf 29138736029715) (lf 101716973625493) (lf 68725718605909) (lf 3326241)) (node (lf 990895282853150860) (lf 4094042145) (lf 1044961022799544484) (lf 3342691)) (node (lf 11745419399) (lf 876623) (lf 8523735119) (lf 16912769148))) (node (node (lf 9731907717) (lf 11745419407) (lf 117112149942421) (lf 1139548160517701820)) (node (lf 10268876933) (lf 12416622745) (lf 1826911) (lf 3309867)) (node (lf 1319065) (lf 1459221259950268420) (lf 9076843046387410583718) (lf 10939924496)) (node (lf 101716705222823) (lf 6241755205) (lf 7449747505) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 126458065109076) (lf 1409359877) (lf 1409359877)) (lf 876591) (lf 7449862223) (lf 2056419)) (node (lf 13892722831) (lf 3288670225) (lf 999917878962176198) (lf 2105598)) (node (lf 13745371906056) (lf 68723570860085) (lf 53332690051105) (lf 3211591)) (node (lf 55528894341157) (lf 15503909063) (lf 893035) (lf 10201333784))) (node (node (node (lf 1105927) (lf 16912449632) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 5436465169) (lf 8389615675)) (node (lf 1543675923) (lf 12550824083) (lf 6376087579) (lf 3326217)) (node (lf 12684894363) (lf 8523341871) (lf 55531981545509) (lf 3244381)) (node (lf 8412490009117514285188) (lf 15638143185) (lf 68726792429613) (lf 14362632278))) (node (node (lf 22541666164741) (lf 3288719399) (lf 14295916691) (lf 68727664902204)) (node (lf 46730922074117) (lf 828761849185206420) (lf 68725718556749) (lf 3260709)) (node (lf 104464343318670) (lf 4161142816) (lf 61029942616135) (lf 3211631)) (node (lf 8486285992611741450374) (lf 1679555) (lf 110621361574202983892762670) (lf 13087604776))) (node (node (lf 92919001391241) (lf 16040452239) (lf 972894631594852500) (lf 69826438225983)) (node (lf 117108257235077) (lf 4228358203) (lf 69825498701911) (lf 3309875)) (node (lf 1335331) (lf 15369674949) (lf 7047274597) (lf 116557896908816)) (node (lf 128105521160359) (lf 14832771277) (lf 60480388137040) (lf 12080472116))))) (node (node (node (node (node (lf 1161947396767268868) (lf 14362894422) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 128104984289417) (lf 13758931085) (lf 1007715)) (node (lf 112709673787525) (lf 3288719401) (lf 47834326425623) (lf 141304358887647)) (node (lf 117110136283269) (lf 8254906427) (lf 12913288357932669026382) (lf 3211583)) (node (lf 1351843) (lf 125907840311429) (lf 7047274537) (lf 9664552976))) (node (node (node (lf 4630814725) (lf 14362083414) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 14966989007) (lf 1728691)) (node (lf 97316511015053) (lf 97318457409680) (lf 14564384981) (lf 3227907)) (node (lf 828750302635262088) (lf 11658900734477227950124) (lf 53332622934048) (lf 3162443)) (node (lf 99517413531813) (lf 127007486173319) (lf 1958123) (lf 138548666662936))) (node (node (node (lf 4764917767) (lf 138553766936676) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 14027448465) (lf 16980599003)) (node (lf 10403094675) (lf 33538661720085) (lf 16846151899) (lf 3293461)) (node (lf 14832279693) (lf 1564847) (lf 468429893160960036) (lf 3244383)) (node (lf 10846892702916925472774) (lf 1044949476048404616) (lf 139104127393965) (lf 15435874339))) (node (node (lf 92918464454791) (lf 4228243471) (lf 46734814781461) (lf 141304224653533)) (node (lf 10182981059645083369476) (lf 104465954128038) (lf 14832853205) (lf 3260711)) (node (lf 122058542629006) (lf 1859779) (lf 495453140528414758) (lf 3187075)) (node (lf 468400752277372964) (lf 1794243) (lf 1144045712696983758) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 1597547) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 1695823) (lf 811059)) (node (lf 13758734477) (lf 26941055115281) (lf 47834259308566) (lf 140203773386943)) (node (lf 1252047976952643590) (lf 16845889723) (lf 17114587355) (lf 3178821)) (node (lf 1351717) (lf 56630687948871) (lf 860201) (lf 10200834072))) (node (node (node (lf 10000375941) (lf 15772336214) (lf 10000375941) (lf 10000375941)) (lf 1925295) (lf 13893165199) (lf 2089207)) (node (lf 6493974569610265067656) (lf 3959840787) (lf 119311374647448) (lf 3318163)) (node (lf 972878685320454280) (lf 12685058221) (lf 6913040483) (lf 3293515)) (node (lf 125906229469349) (lf 14564253893) (lf 8389501029) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 138553901154406) (lf 11208351879) (lf 11208351879)) (lf 11611185293) (lf 5839167571) (lf 9372081034554964132026)) (node (lf 14161240211) (lf 32988905898004) (lf 1810525) (lf 3277079)) (node (lf 990895282853200020) (lf 4228358193) (lf 130307497435301) (lf 3342687)) (node (lf 11342766215) (lf 647245) (lf 8523735143) (lf 1335403))) (node (node (lf 11342520455) (lf 11879702671) (lf 46734747664404) (lf 1153060609606910172)) (node (lf 12147925139) (lf 135252682408102) (lf 16980353237) (lf 3195179)) (node (lf 6509830169) (lf 55531042021381) (lf 131407143297191) (lf 3342715)) (node (lf 97318121824421) (lf 5436448837) (lf 7449976913) (lf 139649252048936)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 483373) (lf 6375989319) (lf 2023651)) (node (lf 96216999387271) (lf 3288702993) (lf 135804250415303) (lf 9445881521099197104318)) (node (lf 18143619768329) (lf 1548349) (lf 17114587343) (lf 3293509)) (node (lf 55528894308389) (lf 14430101703) (lf 15638241449) (lf 13087473688))) (node (node (node (lf 13221666949) (lf 15435874400) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 1712209) (lf 2056315)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 8255152219) (lf 3211529)) (node (lf 1794203) (lf 1135011022429913260) (lf 1876069) (lf 3244369)) (node (lf 125905692565637) (lf 14564253833) (lf 8389500973) (lf 14227767331))) (node (node (node (lf 13745036271623) (lf 17046683755) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 5839151123) (lf 68727731888189)) (node (lf 46730922074131) (lf 103915996881045) (lf 53332555767885) (lf 3178789)) (node (lf 14966595739) (lf 4161241136) (lf 1062975421309026468) (lf 3260781)) (node (lf 15503581351) (lf 876635) (lf 8523735087) (lf 17046683683))) (node (node (lf 92919001325701) (lf 16040452263) (lf 121510599237781) (lf 1153060608667254972)) (node (lf 12147957909) (lf 12416524441) (lf 53332690034775) (lf 3326251)) (node (lf 1319057) (lf 14295867589) (lf 9076870068535266164902) (lf 92368640737296)) (node (lf 97318121824393) (lf 7315497029) (lf 7315726385) (lf 12080382004)))) (node (node (node (node (lf 2483101701) (lf 14227955796) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 6375989263) (lf 2056403)) (node (lf 927837190414786694) (lf 401425) (lf 1108007568621101266) (lf 2105596)) (node (lf 17593863946248) (lf 4094074925) (lf 53332689952801) (lf 3227975)) (node (lf 55528894275589) (lf 14430036103) (lf 909419) (lf 125354526933016))) (node (node (node (lf 1543577607) (lf 17046683744) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 6510223437) (lf 8523833435)) (node (lf 3422724115) (lf 1482805) (lf 14967087323) (lf 3211535)) (node (lf 14832378011) (lf 1432213954964701230) (lf 57731139018789) (lf 3277149)) (node (lf 1368103) (lf 14564335753) (lf 110016824868412175078228012) (lf 786467))) (node (node (lf 22541666230281) (lf 4228259887) (lf 14698602707) (lf 68727664771132)) (node (lf 46732801155093) (lf 846776247694688404) (lf 12839366271999406669900) (lf 3309861)) (node (lf 122056529363086) (lf 4026925088) (lf 61029808365639) (lf 3285391)) (node (lf 1384489) (lf 1794253) (lf 140203773452495) (lf 116559507521576))) (node (node (lf 10268844169) (lf 8781505959783715618958) (lf 990909030104334484) (lf 69827176546398)) (node (lf 117110136316053) (lf 4094124083) (lf 69825498701903) (lf 3178813)) (node (lf 303139) (lf 14295801989) (lf 7047274597) (lf 117657408552976)) (node (lf 101716705222821) (lf 15906513101) (lf 60480388137008) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a321c5a30c85 0xbba42ec38f09f6 0x46a173c2e70c36 0xcbc17042ef81be) (w 0xbaa42fc1010366 0x18e434148618566 0x2196227848c90c7 0x219e07a80f70375)) (q (w 0x21a632d860908d5 0xf1a435c6090d05 0x101c048486d8b2a 0x101e06f82ca8123) (w 0x21be31685110935 0x15ca438c27d013d 0x1a02439c61b0c4a 0x184424648758b9e))) (q (q (w 0x19bc30f847a90ef 0x21ee322866e90f3 0x127a43ec44f08d9 0x18e432f487f8c5a) (w 0x4cc077814a9103 0x127430c84a29107 0x22161bf847c893b 0x1592373c75f0dcd)) (q (w 0x113c24548878a5e 0x222e3b487289113 0x20623abc75f0ead 0x160c301488d895a) (w 0x22462558826911f 0xbaa449c34b05cd 0x1e7a44ac62f0696 0x22543d448978b2e)))) (q (q (q (w 0x226e1ce85749133 0x19fa44ec39d0941 0x182433f489f8c72 0x11e2451c48b1143) (w 0x18e434048a586ee 0x22a63228670914f 0x18b428a839f0945 0x6bc42282328947)) (q (w 0x1272455c187034e 0x15fc41a48ad873e 0x22c6365810c915f 0x49a459c17502b9) (w 0x5d409348b581ee 0x22e61bb8480916f 0xd7245dc17502bd 0x16b433a48bd8672))) (q (q (w 0x19fc19f48bf899e 0x24a460c60b0556 0x1272049c267083e 0x1abc36842678a2a) (w 0x1abe3108670883f 0xf6437a874d0e5d 0x73c17646d18442 0x3cc15b82da9187)) (q (w 0x106c21088a2918b 0x10861cf80188837 0xbaa463c1a705c1 0xc5c33948c98672) (w 0x1acc37b48cb899e 0x18bc17546f78442 0x233e0e782e6919b 0xbaa468c44f08dd))))) (q (q (q (q (w 0x183c2a348d38576 0x235e199867291ab 0x21fa46cc6490465 0x5d409448db8a2a) (w 0x1b363b286cc91bb 0x237e07b80f90fe5 0x1f6a470c4ef08f5 0xf2a471c2f505ee)) (q (w 0x1b4a472c3c907f6 0x239e08686d38d66 0x1282474c2450465 0x16243cf48eb873e) (w 0x23be32287a891db 0x23c615d813301a1 0x18cc2bb48f381e2 0xb6a47bc1d111eb))) (q (q (w 0x72c17348f98666 0x23e615988f891f7 0xd0c11948fd820a 0xb7c313847e8687) (w 0x240626c87a691ff 0x1282210c3630841 0x14bc2a349038c4e 0x61c0c4820e920b)) (q (w 0x24262d68676920f 0xbb2485c63f0d05 0x1332486c6190c4e 0x18bc176490f8c8e) (w 0x244e308846e9223 0x1a1237ac6f50441 0x173c2b249158b9e 0xd2c0b249178a5e)))) (q (q (q (w 0x246e435848c9233 0x62c48ec63505d9 0x65c167491f8312 0x248e03f81289243) (w 0x249621b80550799 0x1462493c29f06bd 0x57421584c98992 0xdf42aa492982ca)) (q (w 0x24b630882ca9257 0x1bc4497c7650d4d 0x9442e54931800e 0x8ca499c5510aaa) (w 0x1caa49ac32b0662 0x24be1ec8007125e 0x151249bc7650e55 0x13f424549398c0e))) (q (q (w 0x24f60b8852a9277 0x24fe09b84e90999 0xd6a4a0c5c10aa1 0x19243144943862e) (w 0xc5c16d42bd857a 0xcb419a8232928b 0x251e0cb8546865b 0x342358c6b30d61)) (q (w 0x18342a146b3856e 0x934119494988d6 0x218416e82db0682 0xae4314494b8566) (w 0x11ac1b48550929b 0x254607788f8929f 0x162c4a9c19703cd 0x255e15c823292ab)))))) (q (q (q (q (q (w 0x196a4acc10111f1 0x191c314495b8c72 0x257e0c782cc92bb 0xd7a4b0c64d0465) (w 0x16dc32e49638642 0x259e221852892cb 0x1a4b4c4370a55 0x11b2353c6a90d4e)) (q (w 0x582354c2cd0c22 0x17c08f496b826a 0x25be190865e92db 0xd724b8c3f70cb5) (w 0x255c17549738502 0xb624bac18903ae 0x73411949778566 0x24c6498822092f3))) (q (q (w 0xb2a4bdc1b512ed 0xc8406f897d8c16 0x26063ed897f92de 0x260e4b7832112f9) (w 0x196a378c6f10441 0x150a4c2c46d0c12 0x1cac1ec49878c0e 0xcbc19482328e57)) (q (w 0x2626304865e8653 0x13d434d498b88d6 0x263e09b84cc931b 0x4824c8c64b0a1e) (w 0x118415e499380aa 0x265614d8954857b 0xb6a4cbc1770171 0x37c1664999849a)))) (q (q (q (w 0x26762e185529337 0x1a0a4cfc36908dd 0x135c23549a18c16 0x1a8c35080069347) (w 0x1a8e27e88888d43 0x2632444c5ab12c1 0x60c4cd49618c6e 0x143c34d498d82fe)) (q (w 0x269e1b4846a934b 0x15524d4c6450d25 0x4f40b349ab8712 0x26be2d7865a935b) (w 0x4824d8c34b0d35 0x4cc0a749b381b6 0x22415180b8936b 0x26e604480b4936f))) (q (q (w 0xbaa4ddc60b0cbd 0x13f43f749bd8552 0xaec31449bf8fc2 0x117447949c188ba) (w 0x270e03880b091e7 0x57a4e2c1750255 0x34c23649c7818e 0x272e22c849e9393)) (q (w 0xc4618983110c51 0xc4e2db83250cb9 0x222e1ec888b0e89 0x2144e149cd8a12) (w 0xc2e18583369387 0xd7a13ac275013d 0x175c33f49cf8532 0x1554202855293a3))))) (q (q (q (q (w 0x27561b4848093a7 0x15124ebc5ad0bfd 0x276e16689d98c1e 0x123c4eec60d0ac9) (w 0x188412282d893bf 0x2da4f0c24b0ce2 0x173c33f49e38136 0x279e044815493cb)) (q (w 0x12824f4c5e10465 0x27b631a89eb88c2 0x159a4f7c3690aad 0x1da438849f18a5e) (w 0x27ce0c782e08e23 0x1b424fac42d0bd9 0x15ca4fbc5d90bb6 0x173c4f849f98a66))) (q (q (w 0x27f62e7856693f7 0x19724ffc6070ac9 0xe342bc4a018b5e 0x16bc2a44a038b9a) (w 0x281e2678480940b 0x9fa504c0f705c1 0x75c1744a0b8136 0x283e09a8314941b)) (q (w 0x2152508c3690a8d 0x173c40e4a138ce2 0x23a613688e8942b 0x11f250bc04d0ae9) (w 0x173c44f4a1981fe 0x287631585749437 0x15e250fc62505b9 0x1ac40034a218c62)))) (q (q (q (w 0x288e0ed82ec8d63 0x2da512c09b02c9 0xd241a14a27812a 0x28a60dc82dc8687) (w 0xacc430827305d9 0x28b63198a0c9457 0x122a517c63310c1 0xe841e54a31871a)) (q (w 0x26664cc82dc9467 0x6fc51ac33905cd 0x17fa51cc685146f 0xc5c4f94a3b8b9e) (w 0x28f62e6869a93e7 0xd0c4304a3f8672 0x290e01881549483 0xa92522c52f0ad1))) (q (q (w 0x28ac4a54a47848a 0x29063178a409297 0x10d2524c29d0ee1 0xa743c54a4b813a) (w 0x12c02780ae949b 0x29460658628949f 0x1c4a529c3690075 0xdd449bc3d9126e)) (q (w 0x295e2d785b514ab 0x1a5252cc2b31129 0x296e4448233068a 0x1a5e34b86150d31) (w 0x1a66018824f0379 0x242438c43310e1 0x13c13a40918066 0x1a660c3869884eb))))))) (q (q (q (q (q (q (w 0x179a327c5ab0c9d 0xd8c1d545e78b4e 0x17ae2d385ea8757 0x14d22f4c5a70bd1) (w 0xd94231453586ce 0xe2e1b0838a88c7 0x17b20eec18903b9 0x16942e445ed8b4e)) (q (w 0x172e2d285ca8b93 0x6ea0dec1870379 0xbd452c41bb830e 0x23a60c388e894bb) (w 0x16fa4fac5a713e9 0x6040e345bf8b3a 0x7260c081c8838f 0x219a158c1830561))) (q (q (w 0x5fc0d04867830e 0x17762cf85dc8343 0x68a298c5a10a61 0x5fc0d241a382fe) (w 0x270e0bd89c2834b 0x25d24f0c33113c1 0x140c20d49758c66 0x295e2ce8a568837)) (q (w 0x1a4fbc59f13ed 0x1a9400346ad8d5a 0x1e35580068d4b 0x882355c6ed0441) (w 0x1bcc11046ed8dde 0x1bbe37c82b08443 0xac2379c6fb0561 0x1c9c1ec42b18dfa)))) (q (q (q (w 0x1bee39483d88df3 0xf6237ec72d07b1 0x1cc41ec47278e5e 0x1ca63aa853087b3) (w 0x14c2396c7530a61 0x1dac32145318ea2 0x1cc63b786428e5f 0x1c6a321c76d0c85)) (q (w 0x1d9c355471b8ece 0x1be63b386f88d57 0x1b62298c7670a61 0x1da438046d98ed2) (w 0x1a963b486a48e03 0x1bea376c7690dd9 0x1d9435c46fb8ed2 0x1b0e3b286c28d73))) (q (q (w 0x1b9236dc7650db5 0x1d9438946e58eca 0x1c7e3b2871e8e27 0x1b72377c7650ddd) (w 0x1d7c38a46dd8ebe 0x1c863af87208e2b 0x882003c75f000d 0x1d7c37e42218ebe)) (q (w 0x1aee3a686ba8dfb 0x1c5a363c74d0d8d 0x1d3439147178e9a 0x1ce63a687388e47) (w 0x1d2a3a0c74d0e81 0x1d34356474b8e9a 0x1c9e3a687268d5b 0x1b82385c70d0e15))))) (q (q (q (q (w 0x1c3437546e18e1a 0x1af638686bc8dd7 0x1c12364c70d0d91 0x1c3436a47058e1a) (w 0x1c3640880188dab 0x621f0c3e10031 0xd8400c436586ca 0x1d363d9801886c3)) (q (w 0x623a8c80f0031 0xd9c00c436386c6 0xf761ee801886cf 0x621f3c3e70031) (w 0x202c00c47538fba 0x1d7e40280188eab 0x623b2c8130031 0x201c00c4767902a))) (q (q (w 0x1dae40680188ed3 0x623b6c7970031 0x1fc400c476f9012 0x663bd80188f2f) (w 0xfaa00bc01707d5 0x3c1f5477b8f6a 0x4e00983ea801f 0x1c321f5c7d10ef5)) (q (w 0x63429a470d8fa2 0x1d360be874c8a6b 0xd9a3a8c7cf0ea1 0x6143944367831a) (w 0x1cb60c2872c8e53 0x1d4a298c1850a61 0x1f143aa47538f5a 0x1d7e3dc875e8eab)))) (q (q (q (w 0x1d9a3b2c7d50ec9 0x1ef43b447678fb2 0x1dae3e4876a8ed3 0x1dba3b6c7910ed9) (w 0x1ec43cb476f8f82 0x663ba80188ef7 0xb323bac97505cd 0x65c4ed47978c1e)) (q (w 0x1ed62d685568f67 0x133c31187dd8cc6 0x15223f8c48108fa 0x23541644805832e) (w 0xaac4984807832e 0xb2c0ca8809855a 0xac0de480b859e 0x15d2406c2dd1332))) (q (q (w 0x20460e8880f8c66 0x204e2e78a3913e1 0x172440ac2550ce5 0x1204202861f11ab) (w 0x233243cc87908f6 0x3f43a949758686 0xfdc36849db81da 0x15142a3859d0476)) (q (w 0x297e2e787fa9473 0xb72530c29f06b9 0x16243fc4a63835a 0x299e2c4884894cb) (w 0x206a534c589108d 0x23543374a6b8b12 0x29b60e8857291ab 0x29be14e805f03d9)))))) (q (q (q (q (q (w 0x11fa538c1970591 0x182c5384a7386d2 0x293c1764a759402 0xd416c4a4f8c6a) (w 0x29e6387837294ef 0x196a53dc69902a9 0x24ba53ec5450c0e 0x14aa53fc45308a2)) (q (w 0x244c1654a81887e 0x19cc12588d89507 0x25f432f48d98cee 0x70c0e28930950b) (w 0x2a263228694950f 0x2a2e2d685cd0bfd 0x2a3641288a91352 0x63c547c1bf03cd))) (q (q (w 0x1aac37f83269523 0x7b402a80b89527 0x2a560ef818f0d32 0xf62485c4f91215) (w 0x1d7a54bc439087e 0x18fc33f4a9981de 0x188433a4a9b952e 0x22404582df0b92)) (q (w 0x17f254ec1550d32 0x187c2504a9f8b62 0x1c367810e9543 0x13c3af80bb1547) (w 0x2e405b82f1005e 0x46c02a805d00b2 0x2a5416f80d30242 0x1edc21b84430efa)))) (q (q (q (w 0x18d419c829b02de 0x1812017c2b3102e 0xcfa45fc52b117e 0x2a9617e86ed0e0e) (w 0x145433a814302c1 0xa94523824b05be 0x1914159833904b6 0x2aa613582f0954f)) (q (w 0x2a9c5528235054a 0x19e432288bf005e 0xd7c19c86350566 0x5bc14d835d0d3a) (w 0x29ac40f87b703be 0x5dc3be402f902e 0x191414d88bf0886 0x29ac01781690d3a))) (q (q (w 0x2a9615a8a0e805f 0x6fc0f381931525 0x194415f833d05e2 0xacc31a881f0f6e) (w 0xd741af82fd0672 0xce4546829b02de 0x18d40b7829b06ba 0x205c535881b005e)) (q (w 0x2a3614d835e805f 0x17fa017c333005d 0x79a553c59d0b3e 0x24fa555c18102fe) (w 0x24fe323850d08be 0x2ab615b846101a1 0x1d54557c0ef0266 0x1145514ab1810a))))) (q (q (q (q (w 0x47c0f580dd01ae 0x1772559caab0242 0x25c3b34ab58ec2 0x1f6415a82b70466) (w 0x264009409790b2 0x3bc33a87670c8e 0x172404b82df028e 0x2dc042808b0112)) (q (w 0x25e42c8a950172 0x51e39387590b7d 0x14a426b84ff07b1 0x184a54aca970a56) (w 0x13442354ab78a72 0x134427c85269573 0x2af60e481e69577 0x184c2e78abf8a7a))) (q (q (w 0x16b431b85ff13a2 0x146c1ba86770ce6 0x11b423780c1099e 0x29fc35380d70236) (w 0x2acc389805d00b2 0x10e454a872b0dd6 0x242254acabb087e 0x2b062958605099e)) (q (w 0x180a561c53d0c25 0xe4c2b24ac58b9a 0x1ba438e82630392 0x14e435686a503ce) (w 0x11b423580d70a82 0x17fc2d68675099e 0x2b2628a869a958f 0x29fc5638acb8b9a)))) (q (q (q (w 0x10e4559805d00b2 0x18b432288bf087e 0x6cc16f4acd8672 0x26c3aa82330202) (w 0x5840b28135012a 0x14541598177155e 0x2b343e288450f06 0x19140b788bf0886)) (q (w 0x2b360b7835d0672 0x1bec567c4d10a4d 0xcfc34d870709ea 0x2b1c17e85cd04d2) (w 0xd741af862f0696 0x16453f8acd1052 0x10e421f8ab300ba 0x19e4322816f117e))) (q (q (w 0x163c0178aa71556 0x2a5654a8ac0958f 0x236416f84cf1391 0x18d455449c9948e) (w 0xce404b89c91066 0x1e341ae81770566 0x29fc54a87d910b2 0x2acc02a805d00b2)) (q (w 0x10dc2218439087e 0x2b1c34e816f1582 0x163c0ef8aab154e 0x1540f6402f805e) (w 0x27263248672812f 0x2a0205ac09d0169 0x95c0484a9589ae 0x19d40aa847f153a)))))))) (q (q (q (q (q (q (q (w 0x77c31084ef020a 0xb7a048c45902d2 0x13bc08281550d32 0x2460b481df0122) (w 0x1dfc27781051539 0x5a40b680910d33 0x129c23d409183be 0x13bc563c1051553)) (q (w 0x6641b94acd88b2 0x138a568c5430a8a 0xba569c6f90e76 0x13bc33a4acd959a) (w 0x1a640bb877e95ab 0x1a7456086998886 0xbc0488acd03be 0x1a6445f4ac18b1e))) (q (q (w 0x2445668ac10c8a 0xbe017858f03be 0x2292048c39710dd 0x1504302469989d6) (w 0xbe199802e90df 0x175432084d70da1 0x242c34286830a46 0x3c0098766914b)) (q (w 0x1d405c4ac190b2 0x1a45134acd810a 0x19d4267846c944f 0x2b662d685fc95af) (w 0x1d400784470171 0x2240574adb810a 0x167c2fe4add812a 0x15143e14adf8b3a)))) (q (q (q (w 0x17f2570c17f030a 0xa6c0174ae3883a 0x1164253849e805f 0x2b9e31a851515cb) (w 0x256a574c5cf0bf9 0x16bc2a14aeb89b2 0x2bbe26c852a95db 0x16742d1865d10a5)) (q (w 0x2bce31c8a0095e3 0x2a5a575c5af15d5 0x14ac31d83030dee 0x29f257ac6630cb6) (w 0x96257bc5af09b2 0x4040aa81b30812 0x1d545588233001e 0x27404d8137026a))) (q (q (w 0x1f140b28161012a 0x14a2558caaf108a 0x2a5c1ec8603083a 0x24dc5684af9954e) (w 0xea49bc6070c76 0x34c1b480850366 0x11b423587650466 0x29fc04a809b026a)) (q (w 0x17402c816502c2 0x2acc557817700aa 0x13d422184390f16 0x1f5455585270a56) (w 0x14bc0e44afb90aa 0x16cc0c981e70a8a 0x2acc1938059042a 0x134457c86eb0e0a))))) (q (q (q (q (w 0x2a9c54a82bf15f6 0xd7c1ae833905fa 0x2bd257dc84702de 0x64c2ff835d04d2) (w 0x13645538af70b5e 0x1d540698a5295ef 0x254236846b148e 0x59453f80a704de)) (q (w 0x15402e80591562 0x77c5598aaf02ee 0x110c3c1852709ea 0x14ac21f8aab0872) (w 0xd7419c835f062e 0x2bec26c816f15ee 0x2be2053caa71556 0x9a437b8af509a6))) (q (q (w 0x17fc18d8323087e 0x5bc1af835d0c0a 0x29c411881b0b5e 0xbc14d8aab154e) (w 0x116456340a78b1e 0x2ac62d1865a94a7 0x11f41bf88eb0ec9 0x129c22c8105155e)) (q (w 0x1741b94ab38c6a 0x218a563c1ed0a92 0x2bd62ee86f705fa 0x2bd457dc26906b9) (w 0x2b442978ac70326 0x1be437d870f0eba 0x134c290851b15f2 0x10fc49b8a010cb6)))) (q (q (q (w 0x16bc30285ff0872 0x12723aecaa71556 0xe7c00989378a26 0x139c276837f0eaa) (w 0x1164253847b08fa 0x2b1e0828aaf108a 0x1a6a568c63d0cbd 0x1d745634af58c5a)) (q (w 0x29c232829b1566 0x2bda053c58f005e 0x20c414d875d02de 0x163c05387bb1052) (w 0x70c2b3402f805e 0x98434040a78ba6 0x984342475d84be 0xacc16f4ab384be))) (q (q (w 0x2bde0128548958f 0x126a399c6f90e65 0x1c6257cc631073a 0x2bf601283730d62) (w 0x39e35086c101cd 0x2a22505c3471415 0x16842a24aff8696 0x2c0e31a8ae49603)) (q (w 0xbfc3094b0589ea 0x2ac62ce8ab0960f 0x2522584c2390cc5 0x2b42585c5bb06d6) (w 0x261c32d4b0d8636 0x15a22ddc5bb07de 0x9744f84b0f808e 0x3740904b1184c2)))))) (q (q (q (q (q (w 0x14bc2a24b1380ba 0x11c41b58a7e962b 0x10742b24b1788da 0xdca58dc4171633) (w 0x1145874b1d8e32 0x2c7e1f78372961f 0x150a590c51510b5 0x66457b4b238a5e)) (q (w 0xfd41fc854895ef 0x1cfc06b84e2964b 0x2c9e39586fd0d4e 0x2b1a594c63505e1) (w 0x18843394b2b8666 0x167c33f4b2d85be 0x19043414b2f8b46 0x11a457e4b318676))) (q (q (w 0x2cd61fc85429667 0x15c259bc33305bd 0x14bc5874b39873a 0xce418b83589677) (w 0x16b43374b3d8ce6 0x14a420a867e967f 0x16745804b4189fe 0x16f411c865c9603)) (q (w 0x2d1619d83589687 0x194c29dc53b0c25 0x261e4c3865c968f 0xd825a4c0bd01cd) (w 0x24e45a14b4b8072 0x75c1784b438b7a 0x5c0098754969b 0x8ec5844b4f801e)))) (q (q (q (w 0x2d4634f86949613 0x2d4e0cc805d03d9 0x2d5622c84a71139 0x11fa5abc18f03d9) (w 0x29ec5634b59820a 0x2d6e19c868294f7 0x15225a5c1871695 0xfcc4a44b5d831e)) (q (w 0x16842a1494987de 0x19043404b5f8b3a 0x2d8e00b836296c3 0x21a61f783f310d1) (w 0x149a498c3231261 0x19245074b6589b2 0x2da631d865e96cf 0x1bd25a2c31b1689))) (q (q (w 0x2caa5b5c283051a 0xcf41ae4b2b820a 0x2dbe277883096db 0x5c00780130ed1) (w 0x2dce28b8b71905e 0x1a6a5bac709067d 0x18d44754b778c3a 0x2dee228846a96f3)) (q (w 0x2be25bec6490ce9 0x149a57cc4a708b2 0x64c2a44b7f8826 0x2e0e0098b4a9703) (w 0x2e1627f84f90e4d 0x2e1e27f84f90e55 0x2b0255cc4511571 0x2092560c859002e))))) (q (q (q (q (w 0x16bc3024b898a2a 0x2e3626785269717 0x135c220c4410a55 0x62c0c382d8971f) (w 0x2e4e31082dc9723 0x2e5625286230ae9 0x2d8e1cb839f16c5 0x196a5cbc3ef0a85)) (q (w 0xc8c1af4b998c76 0x2e761ce849c9737 0xe5c5cfc5130935 0x23941c583c89743) (w 0x62c4ae83ea8717 0x14d2472c36706c6 0xb41e145358b52 0x29dc16d495d8796))) (q (q (w 0x2e8e278815494ef 0xf125d2c27b0bd5 0x2e9e03a837b0892 0xe4a5d4c5cd13e1) (w 0x2eae27f8b870e3e 0x1a5a5d6c46106c9 0xd1c5064ac5958a 0x41419482da941b)) (q (w 0x2ec604a80ae975f 0x1f925d9c4290bd9 0x41416f4bb585e6 0x2ee6588835c976f) (w 0xe4a58dcb1b0a51 0x1c5c3ac4bbb8092 0x2dfc2954bbd86ea 0x2efe02a820c96ff)))) (q (q (q (w 0x2c6c20a84110ac9 0x2f0615486129637 0x126a149c29306bd 0x3742384bc38a16) (w 0xc8432e4bc586de 0x2f261be81bc978f 0x2f2e00386cf0219 0x1a4a5e6c0f705b5)) (q (w 0x1b43a94bcf8bd6 0x2f4e31789a897a3 0x288a5eac4f50915 0x16bc4c34a238c66) (w 0x285e0258a1697af 0x1f925ecc32117ad 0x15bc0ee4bdb8b12 0x12825eec05104ee))) (q (q (w 0x110c3024bdf921a 0x2f8e036836497c3 0x2f225f2c4430a55 0x1c3c1ba4bc986fe) (w 0x21c434d4be78d42 0x6f64cc81bc97d3 0x28ea5f5c5c30ce9 0x19043684bed8b06)) (q (w 0x1a1434184190bae 0x18845f44bef8916 0x2fc626c888097d3 0x2fce07a8071024d) (w 0x1d4a5fac4590941 0x3cc3a94bf781de 0x6fc1734bf9820e 0x2ff606f846c97f7))))))) (q (q (q (q (q (q (w 0x108a5ffc5d50cfd 0x116423c441b8836 0x25ee197897a8847 0x180a514c1011451) (w 0x15f42a24c01853e 0x4045fb4c038a5e 0xc8c584835e97ef 0x12cc25c846c9613)) (q (w 0x30161908a748973 0x301e23c803708f5 0x302634b827d02c9 0x302e081837f0901) (w 0x18ac2ef83990ae1 0x116425488da981b 0x30463188b38981f 0x6ea609c37d08f9))) (q (q (w 0xdf43f84c1584a2 0x305e041812c8fe3 0x11fa44ec6311139 0x14cc495454f8a9e) (w 0x306e1be85589833 0x248a60ec16f0a4d 0x1f40934c1f82f2 0x100c23e4c2182f2)) (q (w 0xa041064c2388f6 0xa641ae4c25831e 0x30a620285c8984f 0x150a1d2c3a50939) (w 0x2e9434a46558caa 0xdf42a84ba58d22 0x30b606982ca9857 0x1204313866b05b5)))) (q (q (q (w 0x19ae25680ff1432 0x286622c84a70d31 0x2382617c16d12cd 0x144c45648e181f2) (w 0x14cc0e98a1c9863 0x16b456a4a1d8742 0x30d62e788a69867 0x120261bc05f0241)) (q (w 0x3ac5564c3986fa 0x30ee0698128955b 0x304a61ec2570b95 0x14cc2aa4c3f88ba) (w 0x18c41ce85769883 0x310e04581508aef 0x172a4b2c32312c9 0xa6c3014c4584aa))) (q (q (w 0x312619082c8988f 0x2032625c4611139 0x22c05c480d8106 0x484492852a989b) (w 0x313e0c78558924b 0x15c2628c4d908d5 0xdf42114c538742 0x315622f849e8847)) (q (w 0x127a62bc17114c1 0x154262cc45f0a1a 0x30563118555182a 0x30fa62dc1d1041d) (w 0x1b40974c3f81da 0x317e14d835698bb 0x318633a85ad0c09 0xd7a631c34b05e1))))) (q (q (q (q (w 0x18bc4d84c6582e2 0x13d42e6864518cf 0x16b4196867498d3 0x31b604183cc98d7) (w 0xb72637c1d105d9 0x1345ef4c7181fe 0xd5a5efc6350096 0x18d44e54c738502)) (q (w 0x31d626786749397 0x49a63bc2b305b9 0x4ba63cc12b0776 0x20340964c7b8106) (w 0x31f61838356901b 0x6ea63fc6e50391 0x18bc6314c81849e 0x320e17982da98c7))) (q (q (w 0x321617981af18ed 0xd62643c5951021 0x5c3af4c898642 0x322e4108013001e) (w 0x1d7a552c3451549 0x2eb2646c0eb01f6 0x18c424e849f0752 0x3a407a875e975b)) (q (w 0x32461c786a2991f 0x123a649c63305d1 0x18ac2b84c95889e 0xfe425983d8992f) (w 0x2d563188b549933 0x6ea4a6c6331299 0x9940e340398072 0x204264dc5650ad2)))) (q (q (q (w 0x111c5254c9d8a66 0x45e08b85289497 0x2df6119832d16f9 0x327e06c80e10d61) (w 0x1db2650c4d91315 0x1e940078013002e 0x65c19085be9947 0x24d45f58232994b)) (q (w 0x2f4a5f5c3470682 0xc241194ca78686 0x19cc33782551953 0x202640482ca9957) (w 0x2f0e316845f1785 0x4c2656c3250cbd 0x49a098c083095a 0x9c5e54caf80fe))) (q (q (w 0x11a416582cf055a 0x6a4151820c9797 0x17142ab407380e6 0x32762c98c9c8b8b) (w 0x17aa658c23f0cc5 0xb22659c27d0866 0xcda658c3251962 0xe5265ac223045a)) (q (w 0x60c6244cb78822 0x1c9c3214cb982fe 0x32e665c87ae9977 0x2ca65ec1010e99) (w 0x2b820a2c0b7028a 0x1f1a65fc7c30b5e 0x41c53149fd93fa 0x7cc1a182e894c7)))))) (q (q (q (q (q (w 0x1f340be82dd1332 0x7ce179862f0566 0x15ec555c29b1555 0x1eac2cb8cbe9983) (w 0x27f265fc57b1982 0x15ec0c281810b2a 0x23f2661c7d713fb 0xccc16c48fd85e6)) (q (w 0x22f44664cc5835e 0x1f1c2b385f1198f 0x27f457087d70b2a 0x6140c0816f198a) (w 0x32fc3e9857b0566 0x230c3a649fd85e6 0x18bc0f980eb01f6 0x1e3c66182f30566))) (q (q (w 0x33043d541f393fa 0x28320f9c7bf03e6 0x3bc65e49fd8c66 0xbcc15982ed039e) (w 0x32f62d78a7c941b 0x32fe3e6817d0651 0xb6617982b305b2 0xb9c660c26d0415)) (q (w 0xbcc0f982d90396 0xb661a382e683e7 0x31c3a64cc38396 0xd041738315039e) (w 0xb5c0d38cc30466 0x283430a81f3006a 0xbcc15987cd02fa 0xb6c6618cbe83e7)))) (q (q (q (w 0x7ce0f982f30566 0xb5e34d84f50919 0x2aaa4fcc1d713f1 0x2aae3d58a0d8b1e) (w 0x13d425241f383e6 0x2286450848c997f 0xb723a6c00f0e99 0x6d44ce4cc58c4e)) (q (w 0x11642538c129993 0x333618b86749997 0xd7c2678ccf8b5a 0x5c4668c52b0c0a) (w 0x2ce2669c29f0886 0x13d434b4b398a66 0x187c2524cd58b9a 0x13f433f4cd78d36))) (q (q (w 0x136443e4cd98c72 0x337617c8c2099b7 0x49a66fc083116d 0x17342fe4ce180d6) (w 0x32e60f98cb899c7 0x15d2672c37d08fd 0x17f2673c1d30742 0x33a61c683c7086e)) (q (w 0x1eba675c3ff0aa1 0x269a4c6c1f3131a 0xc5c48449a7899e 0x102c12b85c899db) (w 0x33c6041812699df 0x60402a858f03d1 0x33c43d5812702fe 0x33d617b8aaa99e7))))) (q (q (q (q (w 0x33ce4c6878f19e6 0x1ebc0bf81830599 0x33cc0698cf783e6 0x26364c6878f02ea) (w 0x11fa679c4ef0ce5 0x34c4ea4cf98c3e 0x33ce3228cf293ab 0x238267dc2a113c5)) (q (w 0x5d43c748e1895a 0x34c4c687b70262 0x4c63c782f719ee 0x184a67ec4fd0a4d) (w 0x60c22a8cff8c7e 0xfc42714d01830a 0x4c60988aaa89c7 0x1efc555c4fd1839))) (q (q (w 0x182449d4c1d8262 0x1be4681cb410822 0x14a427183f10e76 0x1f2c27e8d0102de) (w 0x3074098898d1972 0x27e631989f88f97 0x2b823e5c7cb0f7d 0x1d323e1c7c30b12)) (q (w 0x116c22e83a10732 0x160c3e38ce5193a 0xae4507474d8f9a 0x15cc2f0823315c3) (w 0x18bc29981d10b26 0x30763e6817d0686 0x13d4680c4370a51 0x165c040869b078e)))) (q (q (q (w 0x15a42e6838d06fa 0x1dcc60e87c70ace 0x170c1a1874d19a6 0x1eac31787c30b82) (w 0x13bc2d6816f141a 0xb24069831715aa 0x1f5c32287bf059a 0x60c0c081310f96)) (q (w 0x6140bf87cd02fa 0x32e43e9898d0f6e 0xd7a098c1f30f5e 0x33d44e2417d82de) (w 0x5fc0c182cd01a6 0x29120bfc1f30f5e 0x12ac44e41818afe 0x1eec255817e8307))) (q (q (w 0x1164554417f8262 0x1edc3a6c4ef030b 0x34c0bf878f01be 0x1ebc09887bb19ee) (w 0x1a52098c7d303e6 0x32e4098417f8c6e 0x7ce1ce8c9c8263 0x18a23b9cc3b0599)) (q (w 0x30f23c7c1370c9e 0x3fc64647ab8816 0x108e25384228f5f 0x312a3dbc4ad187d) (w 0x15fc4f847bb8956 0x1f0e2bf8b3a8f7f 0x230a3e3c63517e9 0x167464c47cb8c6a))))))))) (q (q (q (q (q (q (q (q (w 0x1f4e17b8ce08f9b 0x51a3ebc57d122d 0x162457641478b3a 0x245e11e8ca49187) (w 0x2d424c6c2371685 0x137458549c58c56 0x25261f88948941b 0x21a22ddc3f10b75)) (q (w 0xdc1c5486989ba 0x16344204a458792 0x135c1ec4aa98b0e 0x14bc4a34aed89a2) (w 0x2cb430f854e928f 0x13bc2a7c6730cee 0x2e0a59dc1050666 0x30a423f4b43802e))) (q (q (w 0x2cb433b861f04a2 0x13bc082833311ae 0x251e2bf8946965b 0x19dc5c1ccef02a9) (w 0x307658881e697eb 0x7a2614c19f0599 0x2f9a61dc1c500b2 0x101433b4be78262)) (q (w 0x115c084848e987b 0x2bfe3178afe987f 0x18a25a7c845169d 0x32363228c4b8c5e) (w 0x20043d38a5d10b5 0x47c05e8afc9933 0x1232652c1310242 0x13dc22a8cb98212)))) (q (q (q (w 0xdcc38786f90d42 0x73c1074ce18262 0x16343f74cef80d6 0x4241c7892e99eb) (w 0x24be09888650916 0x33de37d87450a0d 0x133c2954d0590ae 0x34262d885429a0f)) (q (w 0x342e316845f0949 0x11aa686c17502c9 0x2f9c687c3d909aa 0x11aa688c1310d62) (w 0x24c2689c4dd12e2 0x11b4235865f004a 0x9942ee49318262 0x1a8436080e29a2b))) (q (q (w 0xbe46784d178262 0x346e11b81a49a33 0x6f607f81bd18e1 0x1a6a68ec5e111e9) (w 0x24e45004d1f8bc2 0x169c4f44d218b5e 0x348e315857913d3 0x349612e82650c05)) (q (w 0x1eca5ffc60917fd 0x8ec0a34d2781be 0x320a694c5fd0c06 0xc8c32f4c838566) (w 0xa4e0b582929a57 0x53c13c82531951 0x94e0b088bb029a 0x1b42026c04d0939))))) (q (q (q (q (w 0x151c2a283f70b66 0x140433f42798262 0x1c941ca4ca98c7e 0x140428186d09a5b) (w 0xaac2034d2f8262 0x34c6311847e880f 0x34ce29483f10a4d 0x22924fbc13113ed)) (q (w 0x4c440548a58262 0x2a1e0988a869017 0x1a8251cc1311471 0x4c400346a18262) (w 0x1a9609886a4800f 0x1ac253fc13114fd 0x4c435346b18262 0x1ab609886ac8d4f))) (q (q (w 0x1bda37ac1310de9 0x4c437846f78262 0x1aae09886aa8de3 0x882376c1310dd9) (w 0x4c458b42218262 0x2a8e0988aa2962f 0x2daa368c1310da1 0x4c45494b6b8262)) (q (w 0x2cce0988b329527 0x39a593c131164d 0x4c45a440e78262 0x2bf60988afc9693) (w 0x2f2a5f7c13117dd 0x4c44044bcb8262 0x4c60988c9e9013 0x84264fc0f10ea5)))) (q (q (q (w 0x1e9a69ac06b039e 0x1bf439f4d3785ee 0x30644154d3989c6 0x164459c4c199052) (w 0x34ee35686f49673 0x34f635686e9038d 0x14cc0e885930ae5 0x350635086b49a7f)) (q (w 0x1ab436f4d4380c6 0x1b940e34d458346 0x140c3424d478de2 0x2c5c25b8cba9a93) (w 0x13f43424cbb8c26 0x1dba6a5c6130e5e 0x20ec00b800f0026 0x353e35883d89a9b))) (q (q (w 0x354627884e91945 0x11846a9c635093d 0x54c0ab81549aab 0x55e2018c3c82a7) (w 0x19ba61ec1970599 0x16542b94d578c42 0x5526acc6250c36 0x25e26adc25704aa)) (q (w 0xbd451549798312 0x1be439d84de9abb 0xb2c0118d449abf 0x104c2fe4d458592) (w 0x22c26b0c5d50cfe 0x8845ba48b18d4a 0x358e0ce82c896eb 0x15d26b2c2f312ed)))))) (q (q (q (q (q (w 0x74e31881d30752 0x345a6b3c4ab1245 0x13dc3954d69817a 0x72c4ab4d6b89f6) (w 0x1a6a4abc2e712ea 0x18cc6374d6d8686 0x35be256848098df 0x298a6b8c37f01fa)) (q (w 0x41c23f4a6385e6 0x35d60e885789ae7 0x34fa6bbc1970d51 0x13642364d798c66) (w 0x136433b88549af7 0x30aa6bec5a5099e 0x35fe2d485a50b22 0x21126c0c4fd10c5))) (q (q (w 0x163c3f54d839afe 0x65c2ac88449b0b 0x6fc1d781e7031e 0x16942d385730ae2) (w 0x169c6294d878b52 0x4bc3d24c538b52 0x18a4065870c9b13 0x16a42d58a7705b6)) (q (w 0x363607b87a49b17 0x363e395871f0729 0x30aa6c8c16d17c9 0x472615c5a90b4a) (w 0x1ccc2224d9381be 0x13f428183f30e67 0x28ec45086031952 0x1a4a6cac59b0b9e)))) (q (q (q (w 0x9452a4d978c5e 0x366e2db86d09b33 0x23426cec0d515f9 0xda4410882f01be) (w 0x36862cb8c2a9b3f 0x1a6a6d1c0d319c9 0x18d43144da58c5e 0xacc2d485ab08b2)) (q (w 0x39e22b80e69b4f 0xbc2696c6b11a59 0x2b5442a4da98c66 0x36b631985729b57) (w 0x29b62d385a914d9 0x154c4224daf8c66 0x16940f6818f032e 0xe42a84db18b52))) (q (q (w 0x16a42d282290aa6 0x36d622b86129b67 0x1c326dbc0f5024d 0x3ec38648d391a6) (w 0x13c6864db981d6 0x8a42ca82a49a1b 0x8a41524dbb845e 0x13d44d84dbd845e)) (q (w 0xd8a6dfc5a70b56 0xd8a063c037018e 0x5ec09480f501d2 0xacc17a81bc9b83) (w 0x370e458848e837b 0x37162d285ab0cdd 0x8bc42288ab0aa5 0x22ae2d485a50462))))) (q (q (q (q (w 0x36ee6de8dbb1b5d 0x16a42d386331ae9 0x358e18f8d629b8f 0x19e41f483e50a31) (w 0x30d45094dc98c6a 0x21342d285ab0d3a 0x3652509c6791b76 0x1a1430385650912)) (q (w 0xa042c185cf10ea 0x284a6e5cdbb109a 0x37361408357062e 0x36526e7c2f705cd) (w 0x36ec42685830502 0x6c11f88089b2b 0x4cc3ff870d059e 0x5940b082f3012a))) (q (q (w 0x3654085811305ce 0x5ac3c485831476 0x2134140859b02d2 0x373c3d2833d1b76) (w 0x3746140835f0672 0x19d441d84cf1555 0x16942d5832110aa 0xbcc1734dd3862e)) (q (w 0x37446e987ff1bab 0x373419c8dcf0f4a 0x37266e48635105e 0x22d2508ca1108fd) (w 0xc846d548b58106 0x36ae2d285ab062e 0x37266e4862f10b1 0x113c2a889a70ce9)))) (q (q (q (w 0xc846d588551042 0x16a42d285ab062e 0x373615482e8934f 0x154c0c781ff0592) (w 0x269c6e8c3570672 0x372414085a90b4a 0x16a42d28dd0934f 0x12ac0964dd18502)) (q (w 0x34c06f87a5025b 0x8041b484cf08e2 0x154c2a8867503fe 0xc846d588551042) (w 0x269c4178dd1062e 0x37242d485a50b56 0x174c25d827883ff 0x10dc2b285230ba2))) (q (q (w 0x20c1e483cd071a 0x37c30987a50956 0x166c16182c708ce 0xc646dd884d0a5e) (w 0x19d42678dab1042 0x169419088551076 0x8061b485ab062e 0x119e14084370c09)) (q (w 0x20c3d2816f1249 0x1f0c53f4925879a 0x1e940b7811b1636 0x150423389250956) (w 0xdac100846d0d52 0x15fc2cd836906de 0x20846dd884d0a5e 0x20ec33a84cf1b56))))))) (q (q (q (q (q (q (w 0xc5c2d2832110aa 0xb1c23842018b56 0x19d426782010a8e 0x14bc2bf85a50b56) (w 0xc5c6dd884d108a 0x36ac410832110aa 0x9e426886a88403 0x5542e885d301a6)) (q (w 0x2b4055888f0a82 0x2041e6843708ce 0x166c1178229054e 0x2134297857f0502) (w 0x802055c3691b76 0x2b2442c40ad83fe 0x5bc6e787a488cf 0xd7c41d8339124b))) (q (q (w 0x2b614080ad06ae 0x42c4f885b31a8d 0x5ac6ca85cf1476 0x373c3d28dd306be) (w 0xa042cd833b067a 0x36ec426857f03be 0xd2c6e749a78672 0x5c43d28dcb10b2)) (q (w 0x20ec140835d02de 0x4c4055846e9b2b 0x2bb43d284af0216 0x113c6e78865099e) (w 0xd444108b1b0a4e 0x166c18b83191b56 0x36ec426852f0afe 0x216434d84f51076)))) (q (q (q (w 0x16ac6ca8339134e 0x7fc422882f0b4e 0xd7a055c0ad1b92 0x365419c80ab124a) (w 0xa04056882f1076 0x2b617c88b48157 0x372417982b305d9 0x1512055c0ab0ffe)) (q (w 0x35920ffc23d0486 0xa041af88b5862e 0x15fc6158844924b 0x30ae13486d0934f) (w 0x365618c831f0ded 0x1b426e4c07f0795 0x374618d8dcb8646 0x21126e4c4ab1b91))) (q (q (w 0xbd43ff8db3032e 0x1826e9c7eb05ce 0x8f41af4d419a82 0x8a405582a49baf) (w 0x5bc1ae40ab845e 0x18bc1a586929bb3 0x1c326edc5a70b56 0x3a46104ddd81d2)) (q (w 0x57434588ba9bbf 0x25405881270282 0x22ee07a8c208d17 0xef46ef868b0e1a) (w 0x5a40b787a5025e 0x1a2c51a89728d17 0xa9c1528207040a 0x2ac6ed8229045e))))) (q (q (q (q (w 0xa9e36d86f0840f 0x1a2e31d84d50cb5 0x2082103c2071075 0x5bc6c449739b56) (w 0x5bc3d24d8982d2 0x359a6efc4ab1076 0x21626f0c2cb01a6 0xd5c18b82071426)) (q (w 0xa046de8205146a 0xc5c5e640ab8156 0x81e06c88b0840b 0x7de02581f703b9) (w 0x16940fc81ef0aa5 0x1d8a509c0ab0b52 0x35943ff47638dee 0x5bc1af83171b56))) (q (q (w 0x7bc14084ad0f4a 0x184a5e6c0ab1b7a 0xc1c1828509090a 0x1bec368835b0e8a) (w 0x14a445f84b3062e 0xa042cd85ab0a56 0x10dc4f885d30832 0x150c2d885b30796)) (q (w 0xf241b488c310aa 0xe3411781f7179a 0x7e44d3883b0302 0x211429780ab037e) (w 0x36ec4268dbd1426 0x7dc41d8bcd1b12 0x36f40fa822f1b76 0x269c42289fb0156)))) (q (q (q (w 0x6fc6de81f91426 0xd6e6dd884d0156 0x8a41e5c1df0549 0x284c3f54509845e) (w 0xa0430245098a12 0x213428488450afe 0x1b424d3c4371b76 0x284e2cd89fb8ba6)) (q (w 0x73c3178bf311a5 0x1e243d285cf10b2 0x5a40b8816f0672 0x27c4140835f06ae) (w 0x21340df857f1076 0x7d428488451b76 0x35ac2914bcd8156 0x3641e386a7086e))) (q (q (w 0x11b41b4836f06d6 0x113c1c884cf08d6 0x80442a882f0cea 0x16ac5e683170642) (w 0x8bc0fb85a50b36 0x6041c6835b1042 0x213428488451076 0x7e405581bf1b76)) (q (w 0x6fc14089530fd6 0x1424422857f0156 0x1e92100cdbb109a 0x20ec0b4816f015a) (w 0xbf42688a12815b 0xd7c1ae852b03fe 0xda41e38437015a 0xa04601854707ee)))))) (q (q (q (q (q (w 0xd6c410822f03ee 0xe344f884190a5e 0x211441d857f0302 0x6fc6dd884d0a12) (w 0x2ac0fc82010ffe 0x15044d383c69427 0xe3411781f706d2 0x213428488450302)) (q (w 0x2ac0fc81bf1b76 0x20bc6ef8924934f 0x7dc52289a711a2 0xe341ad8821045e) (w 0x213428488450302 0x284c0fc81bf1b76 0x8043ff82e101a6 0x2ae05581f503de))) (q (q (w 0x2ac18b80ad06bd 0xa9410087ff0502 0x3632055c22f0452 0xb1c1af40ad82de) (w 0x7de26c897e83df 0x16bc0fcc1971805 0xd6e31c865c8403 0x1ba2284c02719c1)) (q (w 0x134c4fb49258d5a 0x284e0c782ce934f 0x148a522c3391869 0x37c5414bcd89fa) (w 0x16cc2d886d097e7 0x36261b48a0699c3 0x6ea6c6c18f0aad 0x2543864dbb806a)))) (q (q (q (w 0xaac1644dbd8176 0x378e26a8b7a9bbf 0x7b26f2c56303d1 0x1ac26f3c193051a) (w 0x17402c80b71b7a 0x4726dec0ab00aa 0x151a6f4c10901ae 0x6026f5c19906de)) (q (w 0x2d826f6c1c50722 0x12464a4def8676 0x1a9c6de810b03d6 0x37c62cd872b07b2) (w 0x2ffe2088bff0915 0xf646f88dbd1bd1 0x18c459c4df18b36 0x37d605f811a9be7))) (q (q (w 0x37de36882fd114d 0x360e42685af1b05 0xcf429586f7152d 0xc5c1218d7d0676) (w 0xd7c34e835d1576 0x1e9433c859b02de 0x37ee06e8a549bf3 0x182431f846b08da)) (q (w 0x10fc21c85ef0cfe 0x37f63d2859b0a46 0x37e26ffc3f90a55 0x38063f5883b0536) (w 0x149c267869d1b89 0x1e9442a816f0cf2 0x2be44a3884c9b8b 0x2e1c3ff871306e6))))) (q (q (q (q (w 0x14dc5a985b1005e 0x20842c787a50b36 0x380e27e882f09ea 0x2114702c4ef0845) (w 0x13f441788551c06 0x380414d88211b8a 0x43a700c7eb1076 0x4840f580bd008a)) (q (w 0x2b346f88dbd023e 0x2c4c54b86d302ee 0x2ac2cd816f1576 0x10fc21b85ff0baa) (w 0x1e9430284430f12 0x21326dec29b0b1e 0x2c0c4174df195f2 0x3714581c4f509fa))) (q (q (w 0x20ec7008dbd1042 0x17c46fb4dbd8fd6 0x13e427f8df9050e 0x166c26c88811bfa) (w 0x37162da85b70b5e 0x2c0c31c89e51b05 0x372a581cdc51042 0x274643189d105fa)) (q (w 0x136c2698d610b36 0x163c581865b0cba 0x173c6f84d838c72 0x13f428d882f0bfa) (w 0x13644108d8309ea 0x36f431c8b030cb6 0x2c0e3f5858f1076 0x169c2d583391b49)))) (q (q (q (w 0x360e27a8b0310b2 0x36f631d84b30cb5 0xd7c6e2c4cf1999 0x16942d5816f0a4e) (w 0x365a6e5c83b0f4a 0x21642d385ab0d3e 0x2c0e6e583391606 0x365e432811310f9)) (q (w 0x149c29484d3152d 0x42408586b09b97 0x1e945818dd89be3 0x1e946ec8d831076) (w 0xc7432e4b039076 0xa6c5814d838c7a 0x136c3684b038fd6 0x37e62ca8dae9bef))) (q (q (w 0x371e426838d1b8d 0x18fc22a89e50916 0x36bc4264dfd9606 0x16fa6d7c57b0b06) (w 0x36bc5814e0187e6 0x133c18b86769c07 0x382617988609c0f 0x29b2705c2390da1)) (q (w 0x38365818a6d8b2a 0x383e191829506ad 0x15ec2c18c111099 0x2c0a708c5a90b4e) (w 0x2a5c2944e139bf2 0x98c0e386eb02de 0x181c45085670216 0x384c42689e50b9e)))))))) (q (q (q (q (q (q (q (w 0x2c0c0ef859b1bfa 0x37f641d87a51c06 0x180c709c23b0bf9 0x351c0e386eb152e) (w 0x159c2b282630092 0x173c303863f0c82 0x18d4706884d13ca 0x77c2cd8dfd105e)) (q (w 0x37f641d8e031606 0xf1470ac36911a1 0x42c353838d01ba 0x12bc395848b0212) (w 0x1194268844f10ca 0x20bc3d2883b0b36 0x159402485089c2f 0x300c29789f10a86))) (q (q (w 0x17e46d088450b36 0x19d418b835f0bea 0x16ac4178e171042 0x149c2678d330b4a) (w 0x1e240408439086e 0x5bc2948b030886 0xd7a284c83b0f4a 0x16ac14a8ccd999a)) (q (w 0x14542844da18b4a 0x18bc34d8a6d109a 0x169c2d58dfd10b2 0x215470183391606) (w 0x29b635c86f08a13 0x5bc2938dc506b1 0x1e9441d85a50b56 0x1a4a284c50910aa)))) (q (q (q (w 0x18bc19c8dc58d3e 0x19442d385ab10b2 0x21626fecdfd0a12 0x194434f8ddb9bb6) (w 0x14262848dfd10c6 0x1382644c16f1911 0x140c37ec6fd0e7e 0x380e1fa86fc9bfb)) (q (w 0xbcc15987cb1b15 0x18bc6df4d8b8c6a 0x362a6dfc4fd10b2 0x36fc4178b030666) (w 0x101c37a4d8b8a12 0x180c5c283170512 0x146c26b8d7d1b42 0x5bc284859b099e))) (q (q (w 0x35f633c869d0f4a 0x1aa421f802714fd 0x35f4295846d08e2 0x21342cd84ff0b9e) (w 0x36fc41786351c1a 0x46c090803f0a12 0x5bc6c587ff01be 0x18d44d84d7d8f4a)) (q (w 0x36fc6be882f10b2 0x142427a85a70b56 0x16a42d285569363 0x20ec4d888549afb) (w 0x362e6df85089363 0x36862848dbf105d 0x20846d08b050a11 0x367a4d8c83b1362))))) (q (q (q (q (w 0x35fc2a887ff1c22 0x162442688451156 0x26c4455c57b0b06 0x2c0c3d285a90b4a) (w 0x2c161f886049363 0x197401385b70345 0x17f26bfc2cf1402 0x367e2da865b07e2)) (q (w 0x21326d0cda510b1 0x16bc2fe4da5948a 0x31bc6d28e089b7f 0x2c0c17982b30c6a) (w 0x142427e882f1362 0x362c41d4da59076 0x18b434f86909b17 0x369442c8d8b105e))) (q (q (w 0x142427a85a70b56 0x1bd26c5c9b10ca2 0x2e146d2c33d0676 0x19f41898d9f1c1b) (w 0x26c4284859b0c72 0x169c2d583391b42 0x1ffc41d850909ea 0x362c3ff8c891b16)) (q (w 0x22ac4d887a51076 0x2c0c3d285a90b4a 0x173c4ff88748a13 0x36e466e81dc8f4b) (w 0x5943198d0d04ea 0xf94117886105ce 0x325213ac50905ea 0x113c68948ab8f86)))) (q (q (q (w 0x15452881289363 0x16ac17881bf03d6 0xaec14d85090b52 0x2c0e07a850894a3) (w 0x71a66ec41907b1 0x29742844d0d8dd6 0xce40bc82749a27 0x14244b3835d0f12)) (q (w 0x218c42a4d8b9076 0x2b413a88f90672 0xa6c17a8d8b02d2 0x146441d88590a12) (w 0x13f424183e907ca 0x362e3f5883b10b2 0x9d466981790f11 0x286c48a88550672))) (q (q (w 0x213441d85090b56 0xf9428c82b318de 0x216427e848307d2 0x14246c582f91076) (w 0x148c267866e84eb 0x2543868acd086e 0x16ac0b887890266 0x362e41d80ab0b4a)) (q (w 0x16942938e0706bd 0x362c0b04da19076 0x10fc4524d8b82ca 0x36ac18f882117de) (w 0x1a1448583570bae 0x20ec27e859b10d6 0x2fbe6c58da0914b 0x134c18985d51bed)))))) (q (q (q (q (q (w 0x18e41908cd91102 0xce419e8bef10aa 0x166c14d869d114a 0x120c1f483e50a32) (w 0x13f459882750ffe 0x9d63f5883b10b2 0x7b415680251a81 0xd441a982c9059e)) (q (w 0x20ec284811102e2 0x14660ba850887d3 0x181c2b3427584ea 0x2fbe2e789e5114b) (w 0x373c6fc81bf109a 0x362e284883b09fa 0x21ac48a8dc71275 0x20ec27e8d8b0672))) (q (q (w 0x1dca13ac85904ea 0x318c69182a9076a 0x26540f681bf00aa 0x8a42c88845032e) (w 0x1ffc2d482310fa2 0x8c614d850914ba 0x1c3402a8b030251 0x361c6298db114a2)) (q (w 0x29743ff862f0462 0x2082118c29b0a12 0x219c07c8d7d1c2a 0x16a6284822901a6) (w 0xee456681bb1af9 0x1fc2d48129077a 0x8a42cc8cd30f12 0x20ec28480ab0b56)))) (q (q (q (w 0x38406c8a868453 0xb24166831f0632 0x318c6e982a903ce 0x142452e87ff0b36) (w 0xd7c4b9859b8fd6 0x26546f683e9037e 0x36cc4228197128e 0x1464118884d0536)) (q (w 0x142452e87ff0fd6 0x8c411482750672 0xce452e87eb0a32 0x376c34f82750a12) (w 0x1e221f4c2750cf2 0x1a7c2d4ccd31176 0x373c17b81cf11a6 0x14242d5833907d2))) (q (q (w 0x9d433c8ddb0c5e 0x134c36843e99076 0x21140df89948ee7 0x8a44268db30b36) (w 0xa6c28c834b0462 0x208413a87ff0fd6 0x1ffc14d83571b56 0x9d43f583e91a26)) (q (w 0x9d433c8ddb0d3e 0x73c2d488d28453 0x18bc2d5834b1b9e 0x20ec284822905ee) (w 0x19e46ed869f04ea 0x13dc368422984ea 0x9d626d84408463 0xfa613182690acd))))) (q (q (q (q (w 0x12c0388aaf0e19 0x5c405681270f12 0x2b641d850902d2 0xd62220c8f910a9) (w 0x21841768339015a 0x18d428482b305ea 0x14222cdc229105e 0x16a6114882f1bc2)) (q (w 0x21344ca8b391089 0x182c17889e5037e 0x18d42d385a90552 0x5a419c8229105e) (w 0xa6c1af81710f12 0x119c2cd87ff1076 0x20bc31a85a70b56 0x4b2233c3390452))) (q (q (w 0xb2c38680d300ee 0xb9c15482bb039e 0x119c3f582f705d6 0x8a441786350a12) (w 0x4b619c859b0ffe 0x119e2d385ab1591 0x169e42c89a11bc1 0x20bc31a850908ce)) (q (w 0x5c43c481690452 0x1ffc096883b06b2 0xd2c2d344678b36 0x5a40b8878908ce) (w 0x20bc284883b06b2 0x4b42cd87ff0452 0x119e2558c16825b 0x11022cdc4ab0255)))) (q (q (q (w 0x2b429384d901ee 0xacc17a882105da 0x20ec28486351b4e 0x5c46b38788815b) (w 0x110641d850902d2 0x8a441780ad0ffd 0x16ac2268ad6815b 0x12ac5bc45a78b4a)) (q (w 0x3a438685a70a12 0x208428480d31606 0x110463a85268b4f 0x8a441785a50b56) (w 0x4b41908855062e 0x20bc2d380ad1076 0xc8442a83170452 0x2b6056812d1b56))) (q (q (w 0x1f2c10482a912bd 0x1ac05582f7039e 0x10dc1e240ab8a12 0x27c07a8c1e825b) (w 0x8bc25588ad0e1a 0x8a4417850907ca 0x59409980ad09ea 0x13d419c851902c2)) (q (w 0x309c3c4409f815a 0x1e407a8dc10882 0x3554456849d0e1a 0x20bc28487d10956) (w 0x2b605684f50452 0x8be28480f51bb9 0x2b21f2c171184d 0x119a04fc7eb013e))))))) (q (q (q (q (q (q (w 0x20bc28482f901ee 0x8ba056c09f0452 0xbdc23380d30156 0x27c114882f0a12) (w 0x361404fc0ad0ffe 0x2ac6d7809e8157 0x2ae20c8602813f 0x1a9438e8cb7072a)) (q (w 0x219424581090216 0x64c37a40ad889e 0x42c08e42298e4e 0x1240f5422f80b2) (w 0x119e1ca80430883 0xf6438e8df1091e 0x104c30145098df6 0x12e42848519883a))) (q (q (w 0x16960b58a608a13 0xb7a2d3c0950eed 0x11c6b445a9862e 0x113c432848b0b57) (w 0x119c05e8c948e1b 0x1cac364871f01c6 0x142405646c987b2 0x113c236846f07ea)) (q (w 0x175c55f40ad954e 0x30431f8ca90c26 0x1c9435286fb0dd6 0x142602384670e3a) (w 0x2a9c2848bff0155 0x2b43ce40ab8916 0x113c237836f0536 0x1e266c7848e8a13)))) (q (q (q (w 0x123a3e8c02703d9 0x8f437a47eb882e 0x7b4356826305fa 0x42c1ae835f03d6) (w 0x6923ffc113022a 0x7ac0f381191bae 0x1f345f3846a9043 0x158c44785ff07e6)) (q (w 0x1ab435886df1042 0x219424785190722 0x35c06e844f0ffe 0x123a417c29b154e) (w 0x20ee6f886b10722 0xf641ba84b316f5 0xfc64a48458e32 0x7160e2839103d6))) (q (q (w 0xac418282ff06ad 0x11ac3e68542909b 0x105c25d872b06d6 0x113c3ff8865091e) (w 0x184c2d180d701ba 0x20ec35686a7109a 0x71406b80dd089e 0x2cd423548558a5e)) (q (w 0x1bcc309485986d6 0x343a433c5a3043e 0x184a45dc71906ea 0x1d0c42684e1096e) (w 0x27c2469c83b0d5a 0x251e2cf8b0103c6 0x105c270873b0df2 0x37a4432848f0972))))) (q (q (q (q (w 0xfd415f88d30212 0x113c237836f08da 0x2c62469cded0a5e 0x168c1ec892f071e) (w 0x20ec356884d0c26 0x16f4601495f889e 0x25ce0e181e30da2 0x27c40f3819313ed)) (q (w 0x78c580897294a3 0x18e430982af14a2 0x251c37d41e38a5e 0x105c0f185070e8a) (w 0x4246f48865091e 0x14bc22784d512be 0xfd415f88d31bda 0x113c237836f08da))) (q (q (w 0x234e20c889e83c7 0x22aa4a3c5030916 0x5ac03148ab8722 0xdbc0f180ac92bf) (w 0x78e14d844f08de 0x37c425c874309c1 0x11bc1fa848f0916 0x13824b9c44f08da)) (q (w 0xc143094abf87a6 0x2b5e65b848a9593 0x21745764b038a52 0x37c414d8aa7015a) (w 0xdbc236816f0236 0x78c056c44f08de 0x2c6635e806283c7 0x2c0a59ac1e30fc5)))) (q (q (q (w 0x1c941ec8d6b10ba 0x4240858df10d4e 0x2cd40b784d10236 0xfd41b781e30fd2) (w 0x78e227846d08de 0x78c15f829b10a9 0x123c02c844090ab 0x119a220cdf10d62)) (q (w 0x113c432848f082e 0x72410e87fe9607 0x42c0f586a50dc6 0x11043928b03022a) (w 0x2c0e06b80dd089e 0x2da259ac5a110cd 0xa6c3ff4b3989aa 0x215414d8b028fff))) (q (q (w 0x1344395485583c6 0x122c69985270822 0x14aa581c44f0a52 0x35ac5768b699292) (w 0x1c59a8b0309f6 0x113c0858df10d4e 0x16f432e4bff82de 0x309e42a87e2982f)) (q (w 0x2bb41ec836b08d5 0x10c27d84f70d62 0x2ffc08f8865091e 0x21543f48c2702de) (w 0x113c0f180dd01ae 0xc1415841e3857e 0x7b412e81c890ab 0x105c37c4c2783d2)))))) (q (q (q (q (q (w 0x12e427089730e76 0x113c236846f07ea 0x343e6f88aec98a7 0x11b428e84fb0236) (w 0x16408e4d13889e 0x7a2691cdf10d62 0x1642478d678092 0x85c1584d7d8216)) (q (w 0x4245f34d85834a 0x362e1fa810b1b0f 0x19d46d0c6370cfd 0x9c14d81ec9b4f) (w 0x318a6d7c0211b57 0x19726d8c85b0566 0x36bc6c54db38c7a 0x113c2368db988de))) (q (q (w 0x8540e44dc790ca 0x309c68d81a503d6 0x1b8c36f882f1ba7 0x454417c6a50d5a) (w 0x78c15f8dc701ba 0x371e432810b0212 0x113c23681e31b71 0x1cdc22285fc9b73)) (q (w 0xdd42ce859f0e26 0x17402f851d14aa 0x123c08e811b082e 0x11bc25c83f51b72) (w 0x371c0f1844f08da 0x37406b882e8e6f 0x1cdc08a82bf0216 0xfbc295482f83c6)))) (q (q (q (w 0x7aa6dccaed08d6 0x35f26ebc1bf0536 0x1b8422086b11a36 0x1c0d28d7c8883) (w 0x86610c8b350dba 0x2cd632085630d01 0x346c5b5835303d2 0x19ec1ab4d7d8dbe)) (q (w 0x15840d28613047a 0x35f40f581ed109a 0x105c3568d2d0dbe 0xe4414d84669afb) (w 0x123c20b811f1afa 0x35f610c84410e4a 0x2d841ac855f160d 0xa345b58da50c82))) (q (q (w 0x19ec2b08612960f 0x2c1c1ae8821109a 0x4643568d2d0dbe 0x141c410cd7d00b2) (w 0x35c22082190e9e 0x105c15f81e301ba 0x12cc227882f091e 0x86457687371b8e)) (q (w 0x11046e3848f082e 0x1cdc06e80d7105e 0x2c1e22782bf03c6 0x35f628383d11089) (w 0x86424784171041 0x35f422780dd01ae 0x1d3c24784170432 0x113c06e80d70882))))) (q (q (q (q (w 0x78c39b882f1b8e 0xfbc1ba4219857e 0x1c6410c816f0a56 0x1cdc06e80d70882) (w 0x2c1c23582bf03c6 0x346c0f54219889e 0xfd45f3473783d2 0x20be4b286d09043)) (q (w 0x2f9a583c2190fc5 0x5bc5834d7d8042 0x4240858d7d0242 0x11bc1fa81e310ca) (w 0x29520f1c44f08da 0x123c08e84170042 0x376e01081209b8f 0x11bc2368d130a3a))) (q (q (w 0x78c3f18d13889e 0x371a0f1c2190fd2 0x11bc1fa88650972 0x35aa6eec44f08da) (w 0x1f8c58184fb1b72 0x42c0898df10d4e 0x35c06e87e9089e 0xf626f0c21903c6)) (q (w 0x10c3588db99b72 0x2c1c0b784f7023e 0x78c06b80dd0fd2 0x2194227848f082e) (w 0x254a0f1c2191bc2 0x2dac1588ca90ac6 0x200a10cc3d71662 0x2a1c4ca4b07912a)))) (q (q (q (w 0x65c16782ab063e 0x184c1548219160e 0xf5c25b8d2d0a5e 0x86635684e107a6) (w 0x349c0cb8659059d 0x1ff4497850887af 0x44410c84d507ae 0x11b423783f50216)) (q (w 0x113c2458d230e86 0x214210cc8650212 0x142617686330c5e 0x11bc43282191b15) (w 0x11bc6d7844f08da 0x1ff43ff4219889e 0xbec10c80df01ba 0x4440f188650212))) (q (q (w 0x2cbc20c86d08433 0xe3c36847ff913e 0x37863fe8c529a47 0x3784693859d18a5) (w 0x1ff46c38dc69bc3 0x12244b94de9845e 0x1684156861292e7 0x4746ee8d7d0b46)) (q (w 0x37846f489731bef 0x11bc1fa84b9045e 0x1fda4b9c44f08da 0x25cc227846d07ae) (w 0x361a1ebc1e30432 0x8bc6f48df7045e 0x11b423783f50972 0x8640f183d7089e)))))))))) (q (q (q (q (w 0xf5e06f87f68433 0xf624b9c6ad0561 0x140428186391362 0x8640f183d69b0f) (w 0x3746d5846e8433 0x86610c805d089e 0x11bc43280ad1b15 0x2c4a056c44f08da)) (q (w 0x14a2056c0ad02de 0x37c41ec8d8b8822 0x2b406e87fd0226 0x36ae432844f0916) (w 0x36ac4d1c36b1345 0x21940568113159e 0xfbc5f34acf889e 0xe3c576846b0a4a))) (q (q (w 0x1b8c36f8acf1ba6 0x4546f886a50d5a 0x1ff405680dd0226 0x122c432810b0212) (w 0x45c61340ad889e 0x2bb4371892f0822 0x65c6f886a50b3a 0x42c084836f1a4e)) (q (w 0x1344237848b10ca 0x113c06f846d09ae 0x14960b78120822f 0x135c08b8acf9afa) (w 0x2b406f846d08de 0x113c43281090216 0x1640b7811e815b 0x35ac1ec86a71be2)))) (q (w 0x35c06e84f709f6 0x268c05687fd1a26 0x5bc2954117889e 0x2bb423583ef1347) (w 0x35c08b844107b2 0x113c3fe8d1301ba 0x78c05684f709f6 0x1178432))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(23,8412530502476195242009),(28,887308094182588581),(38,999917878961578119),(57,8560068465856640852101),(72,1148536666665402575),(73,1216024130420334598),(75,617050326775963684),(79,235),(83,468430992672415785),(85,11601829023916354619596714968864118572356066271236),(86,445689849793138615821313318937),(90,7674777876553801015436),(99,7342691439533838475398),(115,26297236003449925537939460),(139,50778721738441657239805977),(150,972886384317628497),(152,1842018980395655174),(162,7674638250120938897544),(163,37480722248671019093557292),(169,1004423675800354956),(171,1153060606586691772),(190,53330340872217),(191,9445881518899099844731),(192,56631627399206),(193,127008023134361),(194,120960709206164),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(221,810742502202318980),(222,8412674663849263308932),(226,31435871731119442756968455),(227,1324083581899038726),(228,1324114368627269638),(233,8560329705974398263431),(238,1035923583082487942),(241,6678478016600699740185),(247,238717171012993045),(249,127008962699433),(251,563003285439946777),(252,486445391383273513),(255,468429893160902701),(256,563006585048571945),(258,828761849185116221),(259,25691629129781720024924164),(268,50778721778975155612360729),(272,1806001728584532012),(276,2150185509078721687464053985058853),(279,391835709247488007),(280,2150175607069896729350563697115180),(297,579423041885843644115089301652),(307,140202229817542),(314,563003284902903825),(316,2150192940044241336510272697122852),(329,32988368936977),(339,1319612968828518444),(344,1819486138784964626),(350,9335160511064610136211),(363,631424986976139899957829845014),(364,12349464742),(371,12752191654),(375,382835107532316694),(389,1135011022027194523),(392,1108009767241474203),(393,68727664451629),(404,1053946228801650850),(406,1139539361270186146),(417,1148546560659128482),(429,69827377856572),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(453,70126110225840184721735812),(466,999917878962151559),(469,1035945575865442438),(485,97318457409577),(491,810700715189280789),(492,1837526928123871308),(494,923326993851793540),(496,932334193106534532),(498,53330475032593),(499,986377388634980484),(500,468430992672546863),(501,119860593524899),(515,382838957635182617),(525,38387453479846891496267846),(527,3318039),(528,968383332164452484),(529,125908847091925),(561,981902380739747986),(563,98531291680769657035685929),(590,122060287959238),(593,140202229817479),(604,52232909922324),(612,1144036915261587611),(625,12839492372788973043793),(644,828760199112147046),(652,57180980633648),(658,53327991832584),(664,213861857525859),(666,15436906723),(669,4501496501875354517541),(679,633901773121805020831254225044),(699,1071984270166909094),(717,968375085693083796),(722,4160954385),(723,756683361539653648),(724,815249400095998013),(725,2619671858843062804484),(733,563007134804615245),(735,13429788191944442740780),(738,8449626711987856973988),(740,130307430383788),(741,138554371571884),(750,13503584176538181550126),(755,139654017630414),(756,139654017630382),(757,131407076245678),(758,139654017433774),(801,14905536733288342437946),(807,1144052860663316666),(810,37783470230429187420225597),(821,77682818922115706626941081),(837,68726725238869),(843,1153061708313116862),(844,1139529467276443853),(848,213856219611140),(849,572010484829167686),(850,216055242866692),(851,218254266122244),(852,414377898519330836),(853,1751958533056086060),(854,222652312633348),(855,1153060608666992819),(856,224851335888900),(857,945855437886095507),(860,3252489),(861,3318025),(862,3350793),(865,3252501),(867,3318037),(868,79328117759325935279950677376647362230653532892209156),(870,3252503),(872,32039854985043497118449708),(873,3350807),(874,3350817),(876,3219749),(877,3252517),(878,3285285),(880,3350821),(882,3252519),(883,3285287),(885,3350823),(886,1769972931565568044),(887,1787960941393371154),(888,1783483730447679532),(889,1801471740275482642),(890,1819512527466643500),(891,1842030525603495980),(892,1751958535203831884),(893,1769972933713313868),(894,37480611550193828399530060),(896,3219773),(898,3350845),(901,3350847),(902,28412966877247168307175428),(904,3219781),(905,3252549),(906,3285317),(907,3318085),(909,3187015),(911,3252551),(912,3285319),(913,3318087),(915,1824016129241759820),(916,224307217989731),(917,1783483732595425356),(918,222108194734179),(919,14757962780698666025018),(920,15053110685878018850874),(921,32040076400018327283007504),(923,722988418703555085364703068164),(924,3318097),(928,3318109),(933,3318111),(934,139102651064468),(936,80273342496875),(937,756685010740740136),(938,1026900988382969956),(939,3285357),(942,69827176046639),(943,954843394345042004),(945,1652879341253935148),(946,1134987379439861884),(947,1143994578694602878),(948,963850593599782998),(949,1035908187637710950),(950,684627416702812184),(951,80273342496864),(953,2535563673064669874986708757757996),(954,1053969319149895852),(957,810728206269186100),(964,2150187984959132326650525448847366),(967,628949711360424914528851345563),(971,54429382639636),(978,572014334193483838),(981,16913375373),(983,815235655193903188),(985,3984965149811403989012),(986,1031448572636463213),(987,125908376821907),(989,127008022667411),(991,60480052568102),(993,56631627014151),(995,118761685950662),(997,968375086901174407),(998,1837528577726980174),(1000,3837233542096905895941),(1001,761196308224704647),(1003,69825901404230),(1006,69219341984054532276715580),(1013,427889798859579414),(1016,69218973125734253294755900),(1023,2576175533086661006099687254900780),(1026,3984965149812410720297),(1027,3837377668281373466665),(1028,262461424171356899302904479748),(1029,262461424171356899304313880582),(1030,68916741540235554669666452),(1031,1044962122311188646),(1032,1044962122311188649),(1033,6788973833459308732510),(1034,9445872513899875238061),(1040,3689767687441614946308),(1047,309521885969958425393552113710),(1053,123616465476733266517180420),(1058,1010191112280866795431804895236),(1062,1819482840182947858),(1066,1819488887564034066),(1068,3837377684775725842509),(1070,463924093772251215),(1071,101167217877125),(1072,135252682408117),(1073,69827377741886),(1074,51682885672982),(1075,14757877198009343049746),(1076,68725181653069),(1077,69825297276990),(1078,8523332619641111781512),(1079,3837377674879047172133),(1080,131401304367238),(1081,1071984270166614182),(1082,69827176489022),(1083,51682885394454),(1084,77380587534779240031101076),(1085,1153061709319864540),(1086,50583374045204),(1087,1148539965267435730),(1088,69827377725500),(1089,846776246486589580),(1090,972894631594459269),(1091,495453140528439366),(1092,1148555905367113890),(1093,1580821749363753036),(1094,119307280056404),(1095,60480052396080),(1096,119307280056406),(1097,17114267814),(1098,17114267826),(1099,1049431632111239192),(1100,828760198172622872),(1101,9076843046387410722982),(1102,127008090284242),(1103,69827377872990),(1104,572017632124526614),(1105,572017632124526662),(1106,554003234286264358),(1107,69827377872958),(1108,1153061709319864508),(1109,463926292795531271),(1110,122060287959175),(1111,125351372841056),(1112,108099036648620036),(1113,104463940657294),(1114,99517145055293),(1115,101165338624136),(1116,990910679573176468),(1117,8275532635339926829492671884132356),(1118,12818186272),(1119,626473224678572532830096982048),(1120,96113661366432238636785710),(1121,68726255534148),(1122,959370087072440467),(1123,6936804533563641110676),(1124,135252279705663),(1125,1153060609605738557),(1126,140200484733106),(1127,104465954054279),(1128,47834460618772),(1129,572025878461669447),(1130,9445872513899271258316),(1131,1153060609606779061),(1132,633901773306272447823716139170),(1133,140202229817554),(1134,118757524668552),(1135,84122639433780),(1136,139102516822169),(1137,101715093651496),(1138,5132058759699407531524040141357188),(1139,1841985443277717510),(1140,1053947328648847525),(1141,1108004270019068039),(1142,125354526973976),(1143,1139548704635600920),(1144,14094074003),(1145,1745043),(1146,1071984270166769830),(1147,1071984270166769833),(1148,139100570427540),(1149,104465954103465),(1150,139102516584617),(1151,66498779274588898083504276),(1152,9297843613625530097688),(1153,1108004270018969779),(1154,468430992873914404),(1155,1044936279962443912),(1156,1153060607593250925),(1157,69825498669118),(1158,14161477798),(1159,9335052421375286984858),(1160,140200082030758),(1161,46733808001044),(1162,69825901346878),(1163,110016271317446433922424869),(1164,140202632020110),(1165,572008835561537558),(1166,118209849475238),(1167,14429913251),(1168,454896551270359060),(1169,972865490711117969),(1170,162179173105668),(1171,4026794001),(1172,9371909869178868465806),(1173,1044961022799683748),(1174,45633759518740),(1175,144296839291692997547935750815162031980548),(1176,20771662150582052776581281220162371590),(1177,76170960756909156876255428),(1178,9335106447525834768546),(1179,118761685901510),(1180,554002134774620196),(1181,572010484829143110),(1182,53332488618001),(1183,16980336855),(1184,9335097462319832735940),(1185,103908009967648),(1186,828761849185075261),(1187,572025877991931983),(1188,468429892288651341),(1189,9076852027745121878164),(1190,1126026915603955899),(1191,71335183677961888196108370),(1192,139100570427539),(1193,3837377660034230853670),(1194,454892702644117542),(1195,77077654932444201771933858),(1196,139100570427525),(1197,69827377856604),(1198,1044953874766020741),(1199,79790579982723954497339396),(1200,9408947493954839863391),(1201,68723033899040),(1202,8389607469),(1203,53332622442513),(1204,114905475416096),(1205,122058542899360),(1206,184665178586136593),(1207,68727664771125),(1208,563017029805252677),(1209,2140056527769685770244),(1210,9408893421071692562594),(1211,103366442524836),(1212,8634116660276118233255),(1213,125906430894253),(1214,67623992074260),(1215,563000536660877337),(1216,54407860551667615931891737),(1217,68725651185684),(1218,563009333223923732),(1219,4612172464368527114300),(1220,68725651431484),(1221,563000536661000252),(1222,563007134804353069),(1223,1126021967399051474),(1224,140202498285778),(1225,75318694191124),(1226,55528894308390),(1227,936845489248239752),(1228,828761849185280148),(1229,382835108740366361),(1230,9335097462319832473764),(1231,108307600261140),(1232,69825297104947),(1233,53332488618009),(1234,9408965512754617868478),(1235,2576175538225075449395465706487852),(1236,9445881522749001547966),(1237,8560320698775009263749),(1238,999903583565783182),(1239,68727664844892),(1240,563017029469773901),(1241,238708374114467845),(1242,990895282853150867),(1243,7674624750318179721352),(1244,7674638263316085088398),(1245,68725651243059),(1246,135252682407987),(1247,9371909852130196578344),(1248,1126035161941188755),(1249,936832844864536709),(1250,9408974522152426127550),(1251,999887088206897294),(1252,1153060607593251003),(1253,122060287959253),(1254,38085074455495893823635532),(1255,32988100558865),(1256,2576175541549732120287690179051581),(1257,1044961022799618212),(1258,990910679572062229),(1259,130299510718512),(1260,486445941139071012),(1261,7859069664260307075112),(1262,495453140528291910),(1263,4058752127208035762198),(1264,9445872477612233072813),(1265,7674638264415596716168),(1266,69827176489054),(1267,8117414164280642797713),(1268,9408915964908889538722),(1269,1108004270018969747),(1270,118761685827731),(1271,1062975421308764229),(1272,495453140528439334),(1273,828761847171096613),(1274,139654017376430),(1275,38387490413869084560539692),(1276,1071984270167023791),(1277,274854729056008854737420501036),(1278,127005942497455),(1279,554003234286264390),(1280,68727664844860),(1281,9076838540034976899143),(1282,563007134804508708),(1283,972894630654935133),(1284,846777897163456665),(1285,1071953480082833553),(1286,563007134804648013),(1287,1126004373065261234),(1288,544758000333760900843413717028),(1289,90713736257556),(1290,1035944471051493460),(1291,9076843046387410083975),(1292,139102651064525),(1293,69827377815646),(1294,9408884439714383601799),(1295,1022418282630906004),(1296,8781690634858913120422),(1297,127005942497415),(1298,999903582626250897),(1299,936845490254913671),(1300,1031425481885761669),(1301,135252279730351),(1302,1040435979876712623),(1303,127006345199797),(1304,109407715909714),(1305,8560329700476370092167),(1306,12349390911),(1307,12348547111),(1308,2109620692289712716710386317246500),(1309,572016533284118576),(1310,9408965512753543889007),(1311,9408965512753543241791),(1312,9408893421071893889186),(1313,8117414159882596286597),(1314,105011884302439),(1315,97318457376933),(1316,684626311486185496),(1317,1071978770998018193),(1318,1134986279256465449),(1319,532369834048249402894339637383),(1320,21103604058730496046561872340423352358),(1321,120960709206197),(1322,32040223973969267557703684),(1323,4612176960270029594628),(1324,17114267829),(1325,633902378211967181993612247202),(1326,17114243225),(1327,1035926878865449012),(1328,4161011729),(1329,959366238378991749),(1330,125356406022196),(1331,139653278580841),(1332,138553766936681),(1333,125358553505876),(1334,1193512179262144556),(1335,468396903651024913),(1336,454896551270432809),(1337,990909030103941189),(1338,563005482785480745),(1339,846777897163571333),(1340,1747442840008957956),(1341,68916889132202542184530068),(1342,4612172464368527310884),(1343,32039670540121858879045636),(1344,53332488593440),(1345,382843355748802580),(1346,563000534983155732),(1347,262474420308376188456381071364),(1348,9445881522749001416894),(1349,131407545172016),(1350,4026867744),(1351,752158315597078564),(1352,752191854459879465),(1353,37480611392548597437677612),(1354,53332018831392),(1355,1837526928593731665),(1356,7822234720708013883476),(1357,123315119569141137683497041),(1358,5132014196879643620484230245679249),(1359,495453140394049613),(1360,1130538760897487046),(1361,387322213545590788),(1362,1148555356550946997),(1363,7181500464),(1364,126459138875433),(1365,572010485164728345),(1366,968373436022988947),(1367,14429888659),(1368,8389484636),(1369,69825296998447),(1370,14905536726140107472942),(1371,4501496501875354673202),(1372,53332421550148),(1373,572010485097603104),(1374,727940178934465571109608914950),(1375,12839492374438441771084),(1376,1144034165945630846),(1377,4501460462632102674469),(1378,77380661294717436913385520),(1379,103366241058964),(1380,549493036112404539),(1381,9408965512753074126959),(1382,936845490254913669),(1383,247617327112417571060689551366),(1384,68725651243067),(1385,37480611536681379847323724),(1386,1139548160517644476),(1387,98531217857769513719308294),(1388,130299510718544),(1389,70730204146703035830247557),(1390,6494033124651959386247),(1391,7181500496),(1392,137451705696443),(1393,486445940736655439),(1394,135254830145749),(1395,17114521813),(1396,572016533284118608),(1397,572025878931578965),(1398,15053020599040051159118),(1399,563003285440167968),(1400,16912310332),(1401,69827377799228),(1402,9408965508355497582782),(1403,3984965149810598518789),(1404,127008492937429),(1405,61026116952096),(1406,3099395315889445421062),(1407,140754603188446),(1408,58830852235300),(1409,119687567288492761461465120),(1410,486445940602413104),(1411,828761299429081140),(1412,68725651120160),(1413,4612154448320146350157),(1414,8389361723),(1415,468430992672219143),(1416,468430992873758767),(1417,382828510462550021),(1418,486445941273698340),(1419,262473817100029646078455365636),(1420,15089616805076205092868),(1421,3837386691975785865248),(1422,1837514832556367876),(1423,1459212464192790532),(1424,1135029716073300092),(1425,486445941273698372),(1426,468429892825489444),(1427,20605184100368234123130370946324545540),(1428,118210252128422),(1429,139102516584612),(1430,1153060608130326709),(1431,8523702366),(1432,8523595835),(1433,3431436709216217350150),(1434,4685936904520669290535),(1435,1139510223473770644),(1436,68725584339004),(1437,1153060608197435573),(1438,9445872513898734149664),(1439,1153060609606778989),(1440,572024229395554336),(1441,8634058124478226407589),(1442,69827377455136),(1443,37782953708079925550268453),(1444,3099287204209620992004),(1445,108312969494662),(1446,1108012514678292655),(1447,1026940575633997924),(1448,9408974522153432760510),(1449,3837377657284981891077),(1450,15503909077),(1451,743151116342337544),(1452,990909030104334517),(1453,105011884277854),(1454,743153319124181060),(1455,58830852235332),(1456,69826370846779),(1457,70730204196258027511496836),(1458,563003286044188704),(1459,1139515171947372722),(1460,31435797989182994966487072),(1461,1819512527466668073),(1462,69822209974304),(1463,995413179688255574),(1464,981902380337037398),(1465,9408843900169905340502),(1466,4649056922773817245740),(1467,9408947493957323702462),(1468,118761685926023),(1469,50583642480708),(1470,76473266007791356970631330),(1471,53332488609824),(1472,3984965149812410654761),(1473,8744783632612264771732),(1474,14942434715138039472204),(1475,14610393321811267543116),(1476,1004420928631717972),(1477,563007134804607024),(1478,121502545199136),(1479,436895898266763281),(1480,103366442524835),(1481,1130504673687797908),(1482,74357498236003469619675302),(1483,3984965149814424215629),(1484,68726725247067),(1485,68722698330144),(1486,127008492945623),(1487,9076770979996205965510),(1488,1108004270019068111),(1489,9334975842585475711116),(1490,77380661420849021262217422),(1491,972890232742617221),(1492,1076417492459233318),(1493,314468810091802617045861326854),(1494,8523395679932774629508),(1495,70730019589193056174588066),(1496,6493974569610130817159),(1497,139654017458350),(1498,1026922432013565992),(1499,959370086871089316),(1500,3837386693622704234528),(1501,1468220762757849127),(1502,1643868844672458756),(1503,8560081976655523119113),(1504,98414478770258),(1505,1148538315999994054),(1506,454914145603756037),(1507,68727664902197),(1508,959375034069352613),(1509,230282539526668469289428901894),(1510,572010485164728400),(1511,633902378359595182179011248302),(1512,6198795139782940852264),(1513,1153061709319880894),(1514,122601385640006),(1515,563007134804508732),(1516,563007134804508725),(1517,125355600715816),(1518,131404995559591),(1519,972895729361166471),(1520,486445940870610961),(1521,7785255666367503343748),(1522,53332488224785),(1523,3689691126247949647876),(1524,631423777164660390964994629766),(1525,626473226376236005192212324514),(1526,69826236964912),(1527,572014334193680422),(1528,572025878663045180),(1529,382843355748802585),(1530,77380587534779238151618708),(1531,815243901531111464),(1532,7859128219301800099880),(1533,12752191527),(1534,414377900465627161),(1535,17282012708760540060583395427690364932),(1536,60480119504913),(1537,59380540940324),(1538,68726255165481),(1539,990910679573217413),(1540,9445881505702812704928),(1541,120960776315013),(1542,1148545463832297679),(1543,140202162692249),(1544,1071984270166999255),(1545,1031443076219551892),(1546,70126147096801536703266948),(1547,563017030409093165),(1548,70125593703468927250366550),(1549,1062977070777933988),(1550,31435871794148946349441060),(1551,118757524668561),(1552,828755250437587089),(1553,972894631594926228),(1554,8560050449806849876005),(1555,88859885123832280323784710),(1556,454892702778163205),(1557,274854728576339464525059670060),(1558,81917643235378),(1559,53332622385169),(1560,118761685901447),(1561,1139548158973935725),(1562,69827377815614),(1563,184665178586120209),(1564,1031445275444158612),(1565,3837386660635610390535),(1566,454892702778335252),(1567,47833453633555),(1568,1044962122512498852),(1569,8117490733720645353617),(1570,138554371571901),(1571,60480119504937),(1572,68723033915428),(1573,1148555359101272242),(1574,7674768869354546274440),(1575,1062977070777794597),(1576,563003285440184388),(1577,2515281263158860577172741284855812),(1578,1108007568822436055),(1579,6510067729),(1580,135254628827351),(1581,8560329682881567031432),(1582,972878685320454279),(1583,4161241129),(1584,76473782453557429170470960),(1585,17114218662),(1586,53330340872209),(1587,140204511707358),(1588,140204711993439),(1589,76473782516625420837994605),(1590,8560262142083107987609),(1591,127005942497449),(1592,7859141737249454194841),(1593,11878776892),(1594,1139548160517439581),(1595,101167217803412),(1596,887310292400414868),(1597,972878685924491417),(1598,67623992123440),(1599,1787985130246430726),(1600,810740302977540228),(1601,103366241099924),(1602,125906229469332),(1603,127008761233577),(1604,563003283896442905),(1605,981901280825409620),(1606,1148557008368713906),(1607,954847243642388564),(1608,4685936918815998386255),(1609,1040435979876712614),(1610,47834460635158),(1611,9408911461862038323398),(1612,1134976383651840024),(1613,88859885128367218314510342),(1614,127008962560169),(1615,7859069662060277170216),(1616,563003285440069692),(1617,981897982155882520),(1618,25390246427772384673071110),(1619,77380661434355422365843618),(1620,69826371084375),(1621,633901773896631326170330546338),(1622,563017029805056045),(1623,828750302635262097),(1624,563000534513369133),(1625,16040902799),(1626,138551150149807),(1627,1468229559052197894),(1628,423386199231766547),(1629,94295721447257509439898436353551808658069276392996868),(1630,563007134804705316),(1631,1108003719927611487),(1632,70124745022643199228035236),(1633,12349464745),(1634,950360688592978068),(1635,1148519071995002912),(1636,9335097462319832539309),(1637,125908511531156),(1638,9335178530961012162592),(1639,1139548159443050557),(1640,76473781931089843005554720),(1641,1139548151658323985),(1642,1153061705090981983),(1643,77078097870495646521802942),(1644,572025879535558743),(1645,563003285574426644),(1646,15053043121985788936263),(1647,101166412406932),(1648,32947139749155317058322478),(1649,131398888128592),(1650,1031445275242807444),(1651,9076843046387410346119),(1652,70124929273875415987716167),(1653,8560320698774741164228),(1654,1153060607592603709),(1655,8560118005452407775367),(1656,828755250907390100),(1657,1153061709319676092),(1658,1144006672785416293),(1659,38085074460002242498510924),(1660,1130524467044843668),(1661,7674633757517434462344),(1662,572010485164728352),(1663,572011034853392434),(1664,114905475432480),(1665,4685909891720273322016),(1666,76771438557433324471173196),(1667,121502545084448),(1668,468429893161033796),(1669,1148539965468762310),(1670,1841997539046645766),(1671,2150175606465433851069543798202372),(1672,20771337617170998147547140217255280644),(1673,32040113316027771843190804),(1674,13503584176538181550119),(1675,1918569481602930360324),(1676,815244452025278612),(1677,10773348927599706152964),(1678,9408884439712303276198),(1679,77078245480481981489201327),(1680,563007134804443172),(1681,2150190460839210870385627984412716),(1682,57179973738535),(1684,307042379040186887255003611212),(1685,68727664771117),(1686,3763487110841554223108),(1687,314468810017979606455237853228),(1688,1022438075987951764),(1689,53332622811168),(1690,8560118009301034016903),(1691,1135008822265348120),(1692,307041169708493863709477290060),(1693,32038674249289996760563716),(1694,1697280620208058318852),(1695,1108016365720871081),(1696,885524789128048197636),(1697,1475820599486753849348),(1698,247606143699950350403966746630),(1699,32038674249289998237229062),(1700,572017631654699070),(1701,544472392338743929706584993514618278592562),(1702,119860593524832),(1703,32039854985043494433767428),(1704,1139532215585275928),(1705,122060287959250),(1706,122060287959187),(1707,1153060608667254963),(1708,1071983716921057446),(1709,1067474069577007252),(1710,135252078354585),(1711,32040076413534074370113612),(1712,572024230133956687),(1713,55528894382125),(1714,103366241099940),(1715,3837242545447534395399),(1716,1918569482702643314692),(1717,14610298741271156154444),(1718,631424986976139924156146090146),(1719,990909029164458132),(1720,120960574496901),(1721,8117526774614708363397),(1722,9076870067985174806697),(1723,3726656680787848798228),(1724,130857387729065),(1725,563003285440184340),(1726,3689691126247949672454),(1727,722994766375841373051123204116),(1728,572025878663061566),(1729,68726724976693),(1730,1000343807017002160010809196548),(1731,123315119636695131959779413),(1732,972894627433259077),(1733,436900846203625504),(1734,1062975421309026341),(1735,32040297760945562395926534),(1736,53332488167441),(1737,382835107062530056),(1738,1842030525804879918),(1739,3468402264857574121497),(1740,32040223973969267557703701),(1741,309517956961044677848734318638),(1742,25390246427783929545269254),(1743,563017031013433421),(1744,137997233012830),(1745,1031445275242807317),(1746,1819524075560099884),(1747,76473265944723366846775390),(1748,127006345150630),(1750,1071984270166999206),(1751,57179235491845),(1752,1135006623040782460),(1753,68726724984891),(1754,549493036447842323),(1755,828750302635163781),(1756,1010191112170163812991679184928),(1757,810742502202318997),(1758,68726725271643),(1759,563010433540989008),(1760,65289336792998573841121414),(1761,26297162157911442179801092),(1762,9408974522153432891582),(1763,144296340851476987808024374821573366038548),(1764,8560257638483614703761),(1765,15053106172381042032672),(1766,1107989974287171635),(1767,104464947396761),(1768,37782842978067640652111918),(1770,104465752727718),(1771,91816200577032),(1772,53330475089945),(1773,310765968152494085),(1774,32040223960462313543352340),(1775,32989308690468),(1777,68725584339012),(1778,33551528880983088218537992),(1779,468429889603969032),(1781,3837377684775725506565),(1782,463926292795170823),(1783,8523726907),(1784,1842020078028251140),(1785,130857387729111),(1786,229701174859841555),(1789,2150183033198901380137632523296789),(1790,2576173060833581340692399191154764),(1791,490945691066671136),(1792,13429788191944442781740),(1793,37480611550193828399530053),(1794,139103590605013),(1796,135252682383529),(1797,262470492037476330044412796974),(1798,38387305919409498479910956),(1799,8389115949),(1801,495453138984509485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x184c15482fb1129 0x344c2d185a110ae 0x2b427e811701be 0x4440f1844f0432) (w 0xc7c0ce82ce815b 0x1a1425b8cdc822f 0x37c43568da50d06 0xfd406f836f022e)) (q (w 0x1ffa10cc10b0212 0x110644f886304d2 0x257a3ffc0ad0fc5 0x123c08e811b0086) (w 0x2c0a4afc6bd1be2 0x11bc1b786a702de 0x21940858109089e 0x1f6c06f87ff1a26))) (q (q (w 0x2b3c05681e30fd2 0x344c43281090216 0x11b423783f50ffe 0x2b43ed87e901be) (w 0x2aa0f1c44f03c6 0x14bc1ca872316d6 0x2cc445880c10c26 0x12dc1e9848b008e)) (q (w 0xfd443281e3089e 0xe3c05547ff86de 0x1cec3a086f916d6 0x11b424583f509c2) (w 0x113c237836f10ca 0xc8c60b473b9662 0x1cec31c8441159f 0x11bc1fa848b1662)))) (q (q (q (w 0x2aa220c44f08da 0x1ffc22040ab8536 0x1106227846f08da 0x304356829b1099) (w 0xd5a39dc52f0c26 0x86c10a8263064e 0x18414c81e70392 0x1bac35e853d184e)) (q (w 0x1c7439286130e02 0x1cec69683950182 0x1354245821b808e 0x78c22783d3096e) (w 0x26a2380c36f10ca 0x1cee31585e1069a 0x11b23ffca5d107d 0x113c426c46f1c06))) (q (q (w 0x10642088c46982f 0x11bc3808c1719bb 0x305e227848b08da 0xcfc0e1826913e1) (w 0x18f432b8b6b06ae 0x1c2c35880c10c26 0x14bc1c783d90e4e 0x32cc34d4d27808e)) (q (w 0x374e1a58dab82ca 0x363c20884191b7d 0x11043808c171a4e 0x122c023846d07ea) (w 0x113c237836f10ca 0x30400388668883 0x11042d185a10c26 0x122c023846f06de))))) (q (q (q (q (w 0x184a220c865089e 0x12dc65483950abe 0x219e270870187a6 0x1c3c389871b0e7a) (w 0xfd45f383750182 0x2194227848b008e 0x9c6f28d8e8e7b 0x227c20c8a550042)) (q (w 0xbd447c4c1789aa 0x1c046914d2781ee 0x1b8c37886ef0392 0xa345b587230dda) (w 0x7b40f4825d1662 0x1cf40018021004e 0x113c245804707ea 0x11c1fa8c1710ca))) (q (q (w 0x1cf6432844f0916 0x4323ffc7ff0fed 0x1c8c3964c17883e 0xf4c25b83950c26) (w 0x1cf639e87fe8e5b 0x36ca691c1a503cd 0x1cf42374de18636 0x11043ce844f08da)) (q (w 0x1c5c1ba444183c6 0x2a9a6f2c6df0e7b 0x11062208de98536 0x1e9c267869d11ad) (w 0xd4c6a448d789b2 0x1b4420884190a52 0x1b426a4cb310506 0x1bc26fbc38f0386)))) (q (q (q (w 0xa346a44c7f98fe 0x7fc63280609a93 0x29445768df70d7a 0x2946268852f071e) (w 0x379c0f58df70155 0x2ae598848b07ea 0x2ac5288cdd1b1d 0x11c1fa8b311a92)) (q (w 0x1344432844f0916 0xc0c63e40ab86de 0x1c9c10d86438c86 0xdbc055829b19ba) (w 0x113c24583f503c6 0x2ae26c84d110ca 0x295436980030219 0x19fc20c821b95da))) (q (q (w 0x11c1fa88d70c6e 0x86a369c67909a2 0x1f4210dc4d107ea 0x337410d47d18042) (w 0x122c02381e30156 0x214a055c865089e 0x29463d187fd1a4e 0x11bc22084d90156)) (q (w 0x2ae0f1844f08da 0x11065f78a371229 0xbaa51bc1db0ae9 0x319630a863716b6) (w 0x31f600e802303d9 0x2daa66ec2f50f4d 0x349c3ce4c17982e 0x379e14d8c7c9a93)))))) (q (q (q (q (q (w 0x1684309470d8e1a 0x78c3864df98b46 0x1ea2703c0ab0e1b 0x10642fe4e119a4e) (w 0x11c4584e158822 0x2194227848b1c2f 0xa1614286f09c33 0x122c2d5c0250b55)) (q (w 0x386e227886508d6 0x38760c8831f059d 0x7b2103c0e1040d 0x32a452a4e1f8476) (w 0x1bf2710c38f0b9e 0x1a0c342863f0832 0x38962eb86849c47 0x3862713c0e11161))) (q (q (w 0x14a70cc0d901c2 0x10643934053812a 0x182c4d0867f10aa 0xbf43414e29965e) (w 0x6544584e2b8c82 0x305c0f64e2d808e 0xb341558e170042 0x11bc60bc0471c5a)) (q (w 0x385e432844f0916 0x1c5c3ac89170bfd 0x184c39683750abe 0x65c1fa844f096e) (w 0x1c541ba472d8506 0x1cfe1fa84e10e7e 0x1cb4378871306e9 0xfd418c83210e7e)))) (q (q (q (w 0xb341658191032e 0x11bc70b8003055a 0x113c245804708da 0x78c0558de910ca) (w 0x1cb631782f08157 0x1cfe14882870de1 0x1d6626e84d50e55 0x7a2142c28f0509)) (q (w 0x1bc4142825d1a82 0xc746ef42858d4e 0x245e1e78abe851f 0x2a1e543828503cd) (w 0x2ac05e81e31c4d 0x2194227848b008e 0x377e05e88b0957f 0x2ae55f870d0155))) (q (q (w 0x1c36236882108dd 0x1cc625b83030e61 0x196a410c3f70cc5 0x14c46a54abf8c16) (w 0x1c3c38a831906a2 0x10641ba82cb0a52 0xc156885d0822 0x122c0238c170436)) (q (w 0x135c2688865089e 0x81a38acde908d2 0x113c60bc48b008e 0x1c5470c846e9a97) (w 0xfbc2914715889e 0x11ac05e80e117ce 0x122c023871508da 0x78c0558865089e))))) (q (q (q (q (w 0x10441f788ba8e2b 0x2ac429180e10262 0x1c5426c846d08d6 0x113c432848b008e) (w 0x3492055ce070156 0xa143928953196e 0x1ac43568a870dea 0xdbc12182ad0556)) (q (w 0x11bc3d982cd059e 0x11c70c81971602 0x113c0f1848b10ca 0x1a6a055ce070156) (w 0x359a142c1650866 0xfc0f447158086 0x1c5638a848f008a 0xd5c1ac829902e5))) (q (q (w 0x5ce0c882c71b4a 0x1bf26b3c4f515fd 0xfd40a386050a36 0x11b423784b91c3a) (w 0x381e14d85191bd2 0xfbc70bc3f70c09 0x2c12713ca551c33 0x20fa582c6fd07f2)) (q (w 0xc46404e2d95fe 0x17fa640c5570063 0x173465985e118d6 0x18bc0ba869b02ca) (w 0x20fc3e086450696 0x3532635c09f0f3a 0x13c434d81650866 0x20fc1a5862f02ea)))) (q (q (q (w 0x38b463586650f3a 0x199614d84f50962 0x141c3a28e190df5 0x199614d85190cca) (w 0x2c1628c84b31609 0x2c1423586651079 0xf62332c29b089e 0x51a635ca971c2e)) (q (w 0xd7c28f860507ee 0x4c438a8191058e 0xa6c28c8de918d6 0x31ae27b844f1c0e) (w 0x4c41af82c70e29 0x31ac2358aed0a3a 0x381c14d85191bd2 0xc7c1ab4c6b889e))) (q (q (w 0x181433e83f7028e 0x385e14d8519188e 0x1b5409881730e29 0x385c1f783d90e4e) (w 0x2c14332846b0a02 0x37a428c8e0718d6 0x2ac0f1844f0536 0x62c0c482e882e7)) (q (w 0x1f3415686b08ccb 0x11bc3d982cd06de 0x370a36ac19708da 0xdbc1568c6b882e) (w 0x113c23782cd0daa 0xaac54346d5832e 0x12ec30985b3150f 0x34b41ec852f1806))))))) (q (q (q (q (q (q (w 0xdac458848f082e 0x4c406c80e11602 0x113c0cb87150daa 0x12cc6b584e09b87) (w 0x1d0c6e1846b164a 0x38406c81310d4e 0x65c58087150daa 0x2ac0f1844f02e6)) (q (w 0x2c9628c83d882e7 0x370e209841d188d 0xb3c578819514aa 0x12e426e86510642) (w 0x381e227846d08de 0x11a433083f717cd 0xb1438a82c30c16 0x198606c80e1089e))) (q (q (w 0x1c543538c6b0eb1 0x31ae06c80e1089e 0xb0c330846b15e2 0x381c2278651058a) (w 0x198c1fb8b248587 0xc845868b6b1672 0x198a162c44f1bf2 0x1ab41624661858e)) (q (w 0xb0c06c80e10262 0x1cfa162ce0708d2 0x1c4c29886130c7a 0x7ac2b583750e1e) (w 0x1074247803f008a 0x37e40708cf7082e 0x220459c8821089e 0x11a41628715058e)))) (q (q (q (w 0x5cc703844f0586 0x2952410c1e30156 0x13ec27b866307ee 0xb1438a82c71042) (w 0x37e470380e108d2 0x78c05581730586 0x43424742c5889e 0xf643678821882e)) (q (w 0x3842278131000e 0x36942834b2581b2 0x1bec3a2829b06ae 0x137425984d90e4e) (w 0xb1c2278df91b86 0xb142358c6b0322 0x78c70382c31bf2 0xb0e22781730156))) (q (q (w 0x300c30985bd150d 0x12ec2478d2d0a5e 0x36459288b107a6 0x2c0438a86d501c2) (w 0x113c1618197141a 0x5ce0b980ab03c6 0x4342838b35091d 0x309c37d87450d96)) (q (w 0xb0e0f487270dd2 0x146c24785631a51 0x7a461382c30436 0x9c01082b110aa) (w 0x1ba438783750006 0xfd425c87270df2 0xac6227846d08de 0x9c01086e7184d))))) (q (q (q (q (w 0x30408688b10d9e 0x105c20e848f0aca 0x113c237860f0562 0x1cf436f8d848563) (w 0xac400280010e2a 0x113c236846f07ea 0xac60b980ab03c6 0xac40b981e314a1)) (q (w 0x370c1fa8cf68563 0x12e41588df91bfa 0x11b423783f50156 0x379439b42b1889e) (w 0x105c247803f008a 0xd2c51e42c38002 0xb16322862f1a52 0xa6c66846cb9006))) (q (q (w 0x1b2c1628e108d9f 0x113c236851b09ae 0x326427b84fb09ea 0x2ac0f182b109fa) (w 0x61c52042b182e6 0x33741598c771332 0xb1604f880110b6 0x34c1628d490fed)) (q (w 0x1b2e63e8e26858b 0xa6c3658b0508d5 0x31dc0c787148dab 0x37e417a80bf12e6) (w 0x87e069821f0f46 0x1b52373c61d0aa1 0x140c280844f1bd2 0x5cc05581e3058a)))) (q (q (q (w 0x1b2c23542c58562 0x1734623829b0a36 0x1914317834b0d36 0x13d422788030ffa) (w 0x1b5627b84fd09f6 0x113c10f829b0d95 0x1b2e01284f709f6 0x147470886450d9d)) (q (w 0x113c365846b0a36 0x13f464c86d509fa 0x2ac0f182b1058a 0x170c0dd42b182e6) (w 0x1b2e14d8604858b 0x8ca367c5910ae9 0x27c3ba4233813e 0x1cf604f894a8dab))) (q (q (w 0xca2196c09f0659 0x27c4994329813e 0x215604f88e88eeb 0x24d21a1c09f0685) (w 0x27c52d48e9813e 0x24d604f89749267 0x2362007c09f001d 0x27c00948d9813e)) (q (w 0x5e04f80168027 0x2eba4a5c09f15b5 0x27c5b14975813e 0x290604f8bea947b) (w 0x329a528c09f1955 0x27c5be4a5b813e 0x94e04f8252950f 0x35b256dc09f1685)))))) (q (q (q (q (q (w 0x27c4bc4b35813e 0x27e04f895692f3 0xac24abc0251a2d 0x214a5a1c1df0ca2) (w 0x8f455e4b639562 0x2df611f81a4957b 0x14c430982ff0de5 0x2ce45be86d70dba)) (q (w 0x2ac46cc84bb1b7a 0x1401284690562 0x2ac0b982c30e2a 0x184a379c44f03be) (w 0xdd405f870f0a62 0x113c6cc84bb1a22 0x940ef82b10156 0x87c3fe45318de6))) (q (q (w 0x14c46ef87ea843f 0x9410f80ab0de6 0x113c0ef80ad02e6 0x11401f87368a63) (w 0x346c23386f3891e 0xe5424747378e2a 0x1b6439087371bbe 0x256c28387450e92)) (q (w 0x14c41e783d107ee 0x5cc05580ad089e 0x9423481df0562 0x1b7420b86f28a63) (w 0x87c36086c50df2 0x1bce002800101c6 0x377c24784171b1d 0x1bec20f88208e43)))) (q (q (q (w 0x8c61386e30dd2 0x1bcc3908003003a 0x71436e8d1a8e43 0x38c68b86c50e2a) (w 0x77c0568173089e 0xb0c6ef848e838b 0x592161c3cf082e 0x1b7634b86c59966)) (q (w 0x119a39bc00f0ef5 0x1bb438d84678386 0x18424786b70d6a 0x1c540f381ed1bbe) (w 0x123c23381ea8e93 0x38c00280bd00c2 0x1c6c35586bb0d8e 0x1d240d286d70dbe))) (q (q (w 0x198c0b8832306aa 0x36641f783f70a56 0x13dc27d8173015a 0x2c345a18b630156) (w 0x314401281df09b2 0x70c0f34467889e 0xc8c37681a50dbf 0xfdc36c8b6b0cc6)) (q (w 0x141c67b87450e96 0x119c0b980ab0a62 0x77c2358025161a 0xa0c0f34745889e) (w 0x158437086f716fa 0x34ac2478613108a 0x12ec6de80bd017e 0x14c43a281c507a2))))) (q (q (q (q (w 0x2c3423381730156 0x113c0ef846b004a 0x113c23580250586 0x77c0b980ab015a) (w 0x123c20b8cf68587 0x5cc2278d690a63 0x2ac2598467015a 0x1bcc6f384dd03be)) (q (w 0x113c16184b309ba 0x77c05681730156 0xaa417a89448587 0x1e8c3fe8df915e2) (w 0x5cc056844f0586 0xb0e06981df1686 0x157c45389651b49 0x35a405f848f0c26))) (q (q (w 0x140c39386f3038a 0x140431c89b10e42 0x2b4161844f02e6 0x7166f381df0156) (w 0x2bc4453834f18f9 0x113c0e2859f043e 0x77c5a18173015a 0x370c67b41c58586)) (q (w 0x137466d80ab0972 0x77c22781c508da 0x7146d7846e843f 0x140c52a42c3889e) (w 0x12e423782c3043e 0x71423684dd0156 0x8120e2c1df089e 0x37e457882a905ea)))) (q (q (q (w 0x113c0e287a30ffa 0x77c5a18173015a 0x123a0e2c1df0562 0x198a102c1eb007e) (w 0x87e2d78a7d13e6 0xac66fb8c1d0da1 0x363a161cdf71839 0x35a424784170562)) (q (w 0x18f42a085bd0e2a 0x2ac59c865f0cc6 0x28340ef80ad02e6 0x714227846b06de) (w 0x184c05f8d168563 0x36f42a085390e2a 0x2fc30944678976 0x1c862598cf68de7))) (q (q (w 0x229a298c0bd0a61 0x1d740f3826504c6 0x14bc61347458c72 0x400e80231bd6) (w 0xb0c37a474981c6 0x194c2de8613055e 0x2ada161c52f0a8a 0xf9403046538ca6)) (q (w 0x70c4f881eb04d2 0x38c36486f7000a 0x1ae43618b6b0646 0x1c9c586836f0562) (w 0x314466d8d6b07b2 0x113c27d84f709b2 0x283405681730156 0x81235cc1df038a)))))))) (q (q (q (q (q (q (q (w 0x1aac5b584170382 0x345c36086c70df2 0x2adc4ad41c181c6 0x70405f85310c72) (w 0xac41b7832308ce 0x113c43e846b161a 0x28340b980ab015a 0x70635c81df038a)) (q (w 0x816209841d1b7d 0x77c50680ab0e42 0xac60e281c10d72 0x14bc1618b470a85) (w 0x1b0c372874888cf 0x1c9c1618d8e8a63 0x374432e42c3800a 0xb0c24780c10ca6))) (q (q (w 0x1e22161c6390e8a 0x1a0415780c113ee 0x64c29e8da50c26 0x1c9c31c844f0586) (w 0x12cc0e28a0d0a06 0xabe00281df0156 0x2fc24784671b1d 0x14157846f017a)) (q (w 0x28342818727089e 0xac40e084b3038a 0x1bba157c1df0156 0x1504309865d0636) (w 0xdbc35387150a7a 0x1cac157853108de 0x12cc15885030c72 0x5cc055844f0382)))) (q (q (q (w 0x77c0e28a0d015a 0x63c18b8a088383 0x1ff45808af105ea 0x5cc05681c10f46) (w 0x70632881c503be 0x17fc28f85ad1999 0x1a6c14d85cd188e 0x1ea4322862f0696)) (q (w 0x356c2e442af89ea 0xac60aa86750816 0x363c29786430c25 0x255c24780bf0536) (w 0x38a05fc7271bbe 0x35ac36180bf000a 0x11b4235836f06d6 0x7140568173089e))) (q (q (w 0x13dc27e84fb0382 0xaba05fc1df0156 0x173462340e39a4e 0x18bc322834b0d36) (w 0x133c28d80e31006 0x5cc0568c99017e 0x2ac27e81c109ea 0x2b43ce80ab83be)) (q (w 0x349c41e40ad83be 0x1fdc05681c10156 0x2ae05581df02e6 0x1d92056c3f90d95) (w 0x191415840bf802e 0xffc46a40e38666 0x2ae6f480aa82e7 0x70605581e30f25))))) (q (q (q (q (w 0x35c1b5883b07b1 0x113c5e2846d08d6 0x105c20e8886838b 0x113c235836b19ee) (w 0xac61a58c92855f 0x1ea2161c38d091d 0x2b8a205c80317fa 0x16bc6de8cf70826)) (q (w 0x5c009873688cf 0x62c0c382dc8a63 0x194e1b487dc8c87 0x1a5235cc34b013d) (w 0x18bc1a588950c42 0x30845f481648d87 0x18bc3e9834b112a 0xf3c1e885068d93))) (q (q (w 0x3c00b87528a0f 0x1cde06988f88e43 0x1e823a2c1750d91 0x35c41d47499156) (w 0x1e2622787950ff6 0x1f4e5868b090de9 0xea3eecb0f1935 0x15040d147eb810a)) (q (w 0x35ac1648cb10db6 0x198c32f83f70c16 0x20863f687db0642 0x1f4c1af825f06b1) (w 0xc8433147d38642 0x1a7c27a86c2908b 0x1ac4021848e8d87 0x5bc06b8df1023e)))) (q (q (q (w 0x182c16448ab889e 0xbd417981c092af 0x1e9c4b7879493e7 0x22ac1f783d89413) (w 0x113c23580251346 0x5d468c4a0d90fa 0x1b0c3f787a9156f 0x21f406980ab13e6)) (q (w 0x2b8e27d84f7141a 0x1f4c61081710f19 0x1b0c3d4885b1006 0x13ec27b8a0d01a6) (w 0x21f40128ae31042 0x1f4e055844f08d6 0xd2c34f862f02fd 0x283427a87a91412))) (q (q (w 0x5fe57184fb09ee 0x200c39383f71089 0xbdc36187d310b6 0x94571882102fe) (w 0x13ec27b887d08d6 0x1e7a0bfc0ab089e 0x164c62046c3843e 0x3c00980be8fa7)) (q (w 0xc6418f86f4817f 0x1b0e64286c29043 0xdd4157889510a1 0x123c6f88c6f0e32) (w 0x940bf8cf7082e 0xacc43e844f08d6 0x338c59a42af93e6 0x18bc18b82e1034e)))))) (q (q (q (q (q (w 0x190c42486630c6e 0xdac1f783f71362 0x70464286c3055e 0x11ac43e80d309ea) (w 0x1fba157c9f3089e 0x87a361c0ab14ba 0x87e43e80d313e6 0x321410f8a5d1091)) (q (w 0xabc43e80d30d86 0x27cc4a2865e843f 0x12ec159887d01a6 0xf5c3ce421f843e) (w 0xdac1028cf6855f 0x816227846b02fe 0x15942ac85930f41 0xb2420b841d031e))) (q (q (w 0x21141908cf70b5a 0x1e543cf860b0c0e 0x11ac1b4817f1412 0x8140e0821f089e) (w 0x123c0858be687af 0xf5c06b8cf7082e 0x113c235802502fe 0x141a1ebc20510fa)) (q (w 0x32743c485078e9e 0x37c428346c3871a 0x1e543fc86c3091e 0x8141eb83f7108a) (w 0x113c235802502fe 0x8160e0821f10fa 0x8141e8817f08cd 0x32743c488ba87af)))) (q (q (q (w 0x119e3fc844f071a 0x119c2478df11175 0x12ec50480df07ae 0x70410283d307a2) (w 0x21f4227846b004a 0x255c32f4205843e 0x2114190854107af 0x16443f344678fee)) (q (w 0x10740c785650ab2 0x181c67b82c9082e 0xfdc32f8b390c16 0x1f9442283210b5a) (w 0x87c23383690fb6 0x2ac0bf844f08d6 0x13d43a288028a0f 0xbdc43e80d3043e))) (q (q (w 0x68a102c2050a0e 0x32c416485079bca 0xc841fb865f0c16 0x87c2338205108a) (w 0x113c43e846b004a 0x5fc41e817f0156 0x13ec27b8a0c82ff 0x27cc39b846c840b)) (q (w 0x1b7210fc17f089e 0x24cc119862b068a 0x119e1a68c08868b 0x1b0e3fc80df0f3d) (w 0x19d4044808b0b91 0xd3468f46dd82aa 0x119c1a247898c56 0x14ac2218770868b))))) (q (q (q (q (w 0x328a45dc16902ee 0x4d409b8233011e 0xcb46a88155029e 0x1e4432287890bbe) (w 0x1a6c45d86c5128b 0x18bc32284f50696 0x1de245dc87d01a6 0x1b240bc816917ca)) (q (w 0x2e8a504c7db11c6 0x1d4c196800f010a 0x21c465782f70f5a 0x2c92438c43304fa) (w 0x21c401e801307da 0x10cc0698133026e 0xd2c0b081650d36 0x13dc317864509ea))) (q (q (w 0x34c45d8a0902ea 0x13d4055820510fa 0x22ee157887c840b 0x1b423a2c2f70e89) (w 0x1d143f14a09863e 0x21f406984f50156 0x87c0bf82051176 0x81617b8cde82ff)) (q (w 0x1fbc205846d01a6 0x2ac227821f02fe 0x87e06e88aa82ff 0xd0c1ee81cf05d1) (w 0x2e440d381af0b92 0x25444ac8d650cea 0x191431782b30666 0x22ae4f98a588817)))) (q (q (q (w 0x19ba45dc5970ab1 0x1e43a94a0d95b2 0xd0c19488c695c7 0x137467b48c78692) (w 0x2ba578c4b309b2 0x87c6894b258136 0x2d0e0e88cb29673 0x2ce43ca8dcf02ca)) (q (w 0x180c14f877902ee 0xd2c322869b0b9a 0x136428d8aed1002 0x1f6c0bf84f509f6) (w 0x1fdc455862f0156 0x74441b48ab9156 0xaa43078c630aca 0x105c20e83210596))) (q (q (w 0x22ac15f82af15e2 0x5fc26c80ab0fc6 0x3a407a876e95e3 0x1d141a588cf168f) (w 0x13643f18af105ee 0x2bc60bf84f50156 0x1dc434d85cd1801 0x1e9c1a581770c8a)) (q (w 0x2df631780df16c7 0x13d45be8d1316c5 0x22ac0bf862f0a36 0x25143a48d2896c7) (w 0xd2c322869b0b9a 0x34c06f81310f4e 0x2bb4317851b09ea 0x5fc25984d709f6))))))) (q (q (q (q (q (q (w 0x9e23a4cb631156 0x14e414482cd0556 0x34a42fe86030a82 0x19141a5869b0b9a) (w 0x113c2378d130f4e 0x1d2431784fb09ea 0x5fc259851b09ae 0xd5458242799156)) (q (w 0x840138121059e 0x113c237853998a6 0x5fc13c879d055e 0x9e657888ab057e) (w 0xcfa364c6c90fd9 0xd7c30182fd04d2 0x1b223a4c29f14c2 0x1b2608887ed1a6e))) (q (q (w 0xab416583191975 0x11bc1b7852f0d4e 0x251609a82329157 0xcb40aa814f0112) (w 0x1d92582c78914c3 0x1b2446782bb01ea 0x34dc0ba834b112a 0x21c2364c1110fda)) (q (w 0x1d2409981370b4e 0xd2c12981650d36 0x191431787ad02ea 0x147428d84cf0e8a) (w 0x13ec57686c90e16 0x13d4578827902fe 0x1d243bb42538156 0x1d4c1a58165012a)))) (q (q (q (w 0x2d0c34d45a782ea 0x5d41a5889302ca 0x1d1617b86450c5e 0x94c07480f50b4e) (w 0x1c2c28e851b0d92 0x5fc27d8aed0156 0x94e27a8af104f2 0x1f8c13c84f50e89)) (q (w 0x2bc4129883d0156 0x8fc36b81a284a7 0x9c32e86a10a82 0x2fcc16582cf0c16) (w 0x2ac06f810b0212 0x169e0d78d6484f3 0x1b261a383410465 0x6fc42482e712f6))) (q (q (w 0x31bc428856b110e 0xacc3ec8417083a 0x21c62978c9a8e93 0x94c0bf84d9107d) (w 0x13ec59c8aec95e3 0x1bf41fa846e9673 0x113c47c874901a6 0x2ac3f7817f0966)) (q (w 0x27cc1298af110b6 0x5fc12987a91672 0x2ce457885388e93 0x113c06f846f02fe) (w 0x94c3d487491006 0xc7c14486d08a73 0xce41ac835d0632 0x3d40748767119e))))) (q (q (q (q (w 0x135c6938803040a 0xbdc25984fb0a3a 0x1fbc578885b0a72 0x20fc0bf82530156) (w 0x365c458417f84a6 0x122c2938025008e 0x219443e80bd08d6 0x376c2374205889e)) (q (w 0x87e227821f1be2 0x1e543d389f30815 0x104457642538382 0x5bc29cc21f0a52) (w 0x1364432848b04a6 0x5fc2278205099e 0x14a402a812c840b 0x7dc103412d8242))) (q (q (w 0x113c245804719b6 0x81c43e425390ca 0x2194227848b008e 0xf0c45588968e93) (w 0x4c446883691b1e 0x2c0c21b841115da 0x119424184af0a52 0x1344227848b071a)) (q (w 0x171c4a5489789ae 0xa8c4c8876d0cea 0x189c15d81cf066a 0x1e4444c8893013e) (w 0x1e7a04fc34b0c8a 0x2041e4859710de 0xaa4631486f86d2 0x21bc0fe82cd1133)))) (q (q (q (w 0x2f2c1aa80810792 0x27c10388d106d2 0x5a429081710ee2 0x1e9c3a484cf112e) (w 0x119424184af0382 0x113c2458047071a 0x5fc102825310ca 0x5bc29c8bfc813f)) (q (w 0x814432848b013e 0x11b204fc17f089e 0x292a102c44f1c36 0x33c229cc5170bca) (w 0x21f4069852702d2 0x14f4398861290df 0xb341658c290d62 0x1d24102473188de))) (q (q (w 0x3dc4638e08840b 0x1fb43ea88010c5e 0x349c3ed474991c6 0x1dec0e78892912f) (w 0x5d467880f501d2 0x238c3a488970816 0x1d266ad86748817 0x81426784d90815)) (q (w 0x2ac04f817f0222 0x231e28b8bce8817 0x4a4a5c17112cd 0x2143a982330a72) (w 0x4cc09b80890116 0x1eb40a78155026a 0x2c422480128a73 0x59428781410a2e)))))) (q (q (q (q (q (w 0x3a43a980951166 0x2f2c18b853901ea 0xd2c0ba820708de 0x1ddc03f84cf0222) (w 0x122c023838d1296 0x4441028865089e 0x27c0bf840b0156 0x554150832c8283)) (q (w 0x14e6224808b0172 0x22ce39588ab0435 0xd5430184191b1e 0x134402385211796) (w 0x2bc623784d709b2 0x1f140bd89b70d71 0xbdc1e385970f06 0x11bc1b4838d0106))) (q (q (w 0x2c0c6c788ab086e 0x113c24585290822 0x13642688d4b15e2 0x122c432804709ae) (w 0x444102840b089e 0x5fc4a58141013e 0x5061268676813f 0x102e3fb8c851069)) (q (w 0x2442455c18f0a89 0x1db2488c18b0312 0x1fda4dbc0ef0202 0x1fda578c09f14b2) (w 0x2bc604f8af113e6 0x9e245ec2811179 0x9c38642798642 0x2ce616687311607)))) (q (q (q (w 0x113c23788950552 0x20d415487309687 0x1cc60fe85970e5a 0x204090816b0f01) (w 0xda439883c900aa 0xd2c13c8b4308de 0x42c084848b071a 0x1e741578bfd10ca)) (q (w 0x113c2418465095e 0x1f8c57882bf02fe 0x33c213cc09f0156 0x4441034731968e) (w 0x19742a0870c9687 0x11bc30582ad004e 0x2d8e22782cb059e 0x2df602383211686))) (q (q (w 0x35345d1c5c70ce9 0x2f2c2878517062e 0x1ae432281110e8a 0x1d1626782f70f82) (w 0x2ce62378b3908d9 0x2ebe2e183350ce9 0x2d0c236874508dd 0x122c0238b7d107a)) (q (w 0x219405587e3089e 0x5fc578809f04f2 0x9e62878d4c813f 0x11c3a2c0df040d) (w 0x31ba5a1c48b15e3 0x4c3904b7d8576 0x149c10f8aec8e43 0x26c058421f82de))))) (q (q (q (q (w 0xe3c10f883e979f 0x27cc1598c6f10a2 0x122c05587ef1006 0x27c0bf8865089e) (w 0x12bc0b7812c97cb 0xe342418465107e 0x37c23783690916 0x180a096c44f0f52)) (q (w 0x4b45f24be98ba6 0x4b60bf809f0f52 0x1fba5f2c2b318dd 0x27c09680ab19be) (w 0x1fbc09682f901ee 0x352a17cc09f0156 0x200c432812d0222 0x2fae0bf809f05f2))) (q (q (w 0xfd4023838f1165 0x113c23684d108de 0x31bc31288109167 0x94c4594bf38b2a) (w 0x2fcc4288beb0222 0x122c1c6812d05ee 0xbe44018865089e 0x27c05587ef02fe)) (q (w 0xf6204fc09f107e 0x2aec6998df10822 0x13f408980dd0a52 0x5fe643876a825b) (w 0x8ca129c33902c9 0x1b2447d42f9862a 0x13f43f148b391d2 0x1fb25f5c0ab013e)))) (q (q (q (w 0x78c10284d9112e 0x2fac3f181c10156 0xdbc4af41c18156 0x816055844f08d2) (w 0x151c06e85bd0341 0x14bc102846f0a86 0x1b845f28837038a 0x1404055844f1b0e)) (q (w 0x70420589f30a06 0x22ca0d0c09f09fa 0x1f04205cc831332 0x68441e45bd8566) (w 0x13f40e089f30b7a 0x27c27e879d013e 0x35c06e86b08343 0x21f41028dc68b7b))) (q (q (w 0x26c42278d870a02 0x5fa102c09f0c72 0x102c3d3417f86ce 0x213a205c2b30f22) (w 0x22ce5f2889791f2 0xd7a4afc8f9108d 0x8142374beb846e 0xdbc41a4205889e)) (q (w 0x19742d688ba9803 0x30040d785a7062e 0x18e43ce82051be2 0xfd41ec836909fa) (w 0x11bc281850110fa 0x1bf404f844f01a6 0x140443e83f509fa 0x113c069846f0a06))))))))) (q (q (q (q (q (q (q (q (w 0x6860e081a1013e 0x702102c5d70d01 0x30060d08ab7956e 0x169a604c6c91b9d) (w 0x21043e4884f11d2 0x30860d386c8983b 0x3002613c8e91aca 0x24c20d0c1a101ee)) (q (w 0x43419e86cd0eb2 0x11c598863910c6 0x27c432844f0916 0x1b364738aec821b) (w 0x37c2473c0f7156d 0x43426a83d901ba 0x2f423586391362 0x27c432844f08de))) (q (q (w 0x1e844f98be4821b 0x227c20c810c956f 0x43604f844f0916 0x2f9444b881312bd) (w 0x113c23780d3190a 0x43404f81c113e6 0x11a449848978342 0x3047144931817a)) (q (w 0x13546c7855f0c26 0xcf420c893110fa 0x18e4431889f1362 0x113c24580471662) (w 0x7122afc09f10ca 0x257c1c7852f19fe 0x377c2278c851166 0x11a44f980d3008e)))) (q (q (q (w 0x2194227848b004a 0x2f40128973013e 0x122c0238b310382 0x157c04f8865089e) (w 0x23ea0e2c1a1112e 0x213c3e48c1d1482 0x2792459cbe51082 0xe3c37e89318c7e)) (q (w 0xfd4267836f1166 0x219a459c2b318ca 0x1ac44b987250e86 0x113c24580471662) (w 0x122c45981c090cf 0x21f41fa8867089e 0x684432855f038a 0x157e4f98897013e))) (q (q (w 0x2adc4f988131c41 0x7042af80030212 0x239c432844f0916 0x71443e83f50342) (w 0x22c20e0c897013e 0x157e227870d17fe 0x841b785250da5 0x235c4f98c648a4b)) (q (w 0x157a369c6790566 0x70436981090a4a 0x239c44b81c510fa 0x2194227848b008e) (w 0x1fda0d0c09f0342 0x7060d0809f09fa 0x18cc64e89f51a7d 0x1fdc64886cc838b))))) (q (q (q (q (w 0x4444718bf30ff6 0x11c1c680ab0fb6 0x219423780bd0916 0x704227809f08d6) (w 0xfc457445258342 0x34b4380892f07f2 0x25cc3928743122e 0x1e5409680dd0b7a)) (q (w 0x11ac08680bd0a4a 0x11c59881a108de 0x704432844f0916 0x21bc3fb410d813e) (w 0x149605587db08d2 0xe345f988130ff5 0x1f6c227848b11c6 0x27c0d081c10156))) (q (q (w 0x149443e87f70436 0x238c5f987fb071e 0x2194023838d0222 0x2ac3ed844f0916) (w 0x4360e0810d0342 0x122c10f816f1b15 0x1e543fb821b889e 0x70443281a1021a)) (q (w 0x11bc06988b6821b 0x68617b844f0106 0xd5a0e0c23f0591 0x369410fc6810be2) (w 0x18e4190865d0626 0x157e6d288a68a4b 0x140c366c7270a49 0x137404f810d0a02)))) (q (q (q (w 0x1b0c29688588da7 0x7442ca8d790ae6 0x17342e787a10c66 0x1bf41fc83f10bfa) (w 0xafc227846f01be 0x140c28084fd021a 0x11ac0d086d3013e 0x13f405587e3089e)) (q (w 0x25ac11941a1813e 0x1d741ab46c38d92 0xf41908b628dfb 0x5d467880d3168e) (w 0x27c27e82f7021a 0x140c2808e028e03 0x337a409c09f09fa 0x1c04409887d01a6))) (q (q (w 0x35fa380c1a105ee 0x175c2ff48678642 0x295a44bc75d10df 0x1b4c43e895b01c2) (w 0x27c0d085030a02 0x204c0d046d3821a 0xcb43a441a18da6 0x189417883470d92)) (q (w 0x2ff43ce46d38c3a 0x13f438081a1089e 0x13f43f1810d013e 0x1d620d0c09f0156) (w 0x11ac06c80e10d4e 0x1b6c433470188de 0x1c0431c84690eb2 0x122c023889f0832)))))) (q (q (q (q (q (w 0x38469d4701889e 0x11b46568e2b01b2 0x11c13487011102 0x218c432848b113e) (w 0x27c055844f0c72 0x1f22380c1a1021a 0x11ba3a4c18b18de 0x43422788651686)) (q (w 0xd4416747598342 0x35f43868121004e 0x11a422782190212 0x1e8210cc04707ea) (w 0x204e0df81d10f7e 0x1a12433c529106d 0x2f2a43ecda513ee 0xfd4393887d063e))) (q (q (w 0x5d4467873090fb 0xbdc2688e230672 0x11c1c7887c8e63 0xd440e8886690fb) (w 0x182c19c82cb05ce 0x104420c867f0d0a 0x2cc4398887d1b1e 0xbdc08883f508d2)) (q (w 0xd0442a4731808e 0x2194398848a8683 0x684086809f089e 0x388a398c7590e02) (w 0x8661fa879d0432 0x14a434283511795 0x21f46c784110832 0x864268821b10cf)))) (q (q (q (w 0x122c02383f51662 0x4343808865089e 0x27c0d087590e62 0x86e372872a8433) (w 0x13441fa8b3110cd 0x305c4324701808e 0x113c2368bfd0342 0x11b210cc10d0432)) (q (w 0x1c043ac4207840e 0x219424581e3013e 0x43422787e30342 0x43410380ab0432) (w 0x113c245804703c6 0x27e0d0821910ca 0x6fc0e885671095 0x2f1a086c5a10b3e))) (q (q (w 0x27a0d0c5a30b3a 0x318c42b41e39072 0xaa40f184fd040f 0x184c05587e9021a) (w 0x27c2d0844f0b46 0x78c33f820683c7 0x113c30982a9021a 0x1fa42d0859f0b46)) (q (w 0xf1a04fc0ab013e 0x1eac01d40ab86d2 0x42c35641e38ab2 0xb9c13d89f4840f) (w 0x7445f98c6f1ab2 0x2194096848a8433 0x32cc0b1412d889e 0x1cc60d5899c8e03))))) (q (q (q (q (w 0x1d6611988891549 0x219e15b80ef05b5 0x27fa43ec06715b9 0x170c11948b38b9e) (w 0x3dc19482e091af 0x245e3538d6a91cf 0xb8415a81a70465 0xa8c43e492f85b6)) (q (w 0x257e2da8d9a90fb 0x25ae30284150bfd 0x1bf24b9c5e50d35 0xa2443746fd867a) (w 0x27ce51883c89363 0xf241e684250755 0x6c41c0855893ff 0x9c5414a418b2e))) (q (q (w 0x2ade30b8554954b 0x2b7626e84d50da1 0x148a29ec53d08dd 0x5ac4934ad795ae) (w 0x2ba61a382f0924f 0x353a5a1c38d17a9 0x15e25b1c391071e 0x9ec1734bcb8c4a)) (q (w 0x2f560e88d79038a 0x11ba5f9c4430c05 0x2ff6166870d004e 0x324c15c89e910e5) (w 0x28762cb8a1c93d3 0x68a5ffc09d016d 0x300616582cd063e 0x343a153c2a70345)))) (q (q (q (w 0x113c237846d06de 0x307614f8be0982f 0xb3a29cc4f10a71 0x342581ca831606) (w 0xe444ef4c418c36 0xa546a349df8216 0x31ae196867298a7 0x11b2465c8cb0595)) (q (w 0x96c2f54c8789ae 0x1a4c2188a889923 0x5b44b64a898c8a 0x30de0b68c3692db) (w 0xb9a64cc317059d 0x33b43d94ca784ee 0x111c1e34cab859e 0x32ee21c8b26995b))) (q (q (w 0x11ba507ca0f0465 0x9f4494453f8a7e 0x334603c8db6999b 0xb162a882c50aa9) (w 0x338e1c081b90aa9 0x1c92676c58f0f25 0x113c2368ad70262 0x1f8c2c688348263)) (q (w 0x2f6e2c78bda95af 0x212267bc58f0fcd 0x163c3f74cf599ea 0x343e2c787ac99ff) (w 0x241a688c5891069 0x17842b949078106 0x345e2c787da9a27 0x34661c081b10fa5))))))) (q (q (q (q (q (q (w 0x15d268dc583013d 0xb8c4398233199a 0x181c4f242e38572 0x1c36156870c999b) (w 0x2f9a68fc58f013d 0x42c08488d11bb6 0x35262c4809e9a7f 0x344a6a5c5831081)) (q (w 0x344e315823312f2 0x8ca4a0c3791281 0x160458a4ae195c2 0x2c560698c1e8b03) (w 0x2fee0f386c917f5 0x307e32384e90ce9 0x1a0c33f833b13ed 0x356622380b09a9f))) (q (q (w 0x19ca5a6c6c91699 0x17ac4d44d5b9b42 0x35b621c85289ad3 0x2e4058826f0549) (w 0x361636486d49aff 0x3614364862505c5 0x361e21d852885c7 0x362e02f816b0241)) (q (w 0x235a6cbc6ad1041 0x1b2457048d78c92 0x1802570c6750b86 0x143c390460184d2) (w 0x368602c811e9b37 0x27e26d7c2ab0da1 0x170c56082330bc6 0x19dc32386490b82)))) (q (q (q (w 0x19da560c7d90ce6 0x235e196867311ae 0x19ba6b4ca891ad1 0x75c574417382e6) (w 0x170c0a0899c95d3 0x36de33e86028283 0x27e26dfc2891041 0x17444fd4dc38bc2)) (q (w 0xd2c3628c6693f7 0x1124045840c9b8f 0x373e2e0837909e2 0x2d326e8c1910591) (w 0x14cc0a088d705c6 0xd4429341418c66 0x2ba63198ae8969b 0xc5406784cb08c5))) (q (q (w 0x323a067c2b9129a 0x142c685431581f2 0x298e1598a628997 0x2f924e5c4a91395) (w 0xfd45994be585e6 0x323e17b8cee9667 0x37a2677c2f71a69 0x18bc59a4d0b8b1e)) (q (w 0x2e563188b94966b 0x24ba3acc3290eb1 0x190c39e492f9722 0x102e179840a8c87) (w 0x33824afc59d12bd 0x167c4fd4b918b3a 0x31963108c6493f7 0x1b4a29cc0810a71))))) (q (q (q (q (w 0x2cec59646d38c2e 0x2cee0218d7c965b 0x2b8243ec17710f9 0x6343694ae1865a) (w 0x192439882328da7 0x4aa670cae10c3a 0x34d60ba8c5d168e 0x19ba6becdf70fad)) (q (w 0x18841784de78806 0x1b9c33a4de98c2a 0x34b2373c4cf06d2 0x33a6fbc5d50b9e) (w 0x23a436482330c92 0x14cc5748cc91bfb 0x381e2c88e038566 0x1b0a708c2430bfd))) (q (q (w 0x292a512c6c9144a 0x177270bc5170bbe 0x4dc0b047638ec6 0x2a761998a9c9c33) (w 0x33c11985911b85 0x25ca70dc3430a66 0x35624b9c517069a 0x23a44974d59813a)) (q (w 0x2b6e60f8ada925f 0x2aa43f2857f0fcd 0x2344373846c9553 0x1b9e04f857b089e) (w 0x307e3f18587106d 0x38863c985870f41 0x4b627e8b2f0259 0x33da711c58f0fc5)))) (q (q (q (w 0xbec5ed85831c0e 0x27c68784650906 0x25f61a8897c9c0f 0x14a433f86850e8a) (w 0x24ec02384110832 0x1d1622784fd091a 0x4c426b84d11b1d 0x1d14227848d008e)) (q (w 0x4c622784fd1276 0x170c4ce8adb0aa1 0x1914299832d1c36 0x120c60687459b86) (w 0x14cc4a08d0f08ca 0x160c67b8bdb0af6 0x2cbc098499d813e 0x28c42ba413189fa))) (q (q (w 0x33fc0988e2295b7 0xbd468b899d933a 0x381e04f85831c0e 0x386e2678667129d) (w 0x389e30b862505d5 0x15ec4fc827b0da9 0x160c4ce4e29813e 0xd8a4cec09f1a2e)) (q (w 0x38a46fe4e2b8742 0x381c68784650906 0x33dc299899d1992 0x27c2bd8bdb0b06) (w 0x21242bf8850933b 0x1fe42bf87fa9993 0x22be45788369bfb 0x173417883390d09)))))) (q (q (q (q (q (w 0xe342ba88f50c4a 0x381e27e86331276 0x42c08483171605 0x113c06f8ddd0dce) (w 0x26dc47c46e78a6e 0x2cec2088c1691f3 0x48449d8b2f0a52 0x46c293810909ae)) (q (w 0x13f4227816f11a2 0x23a44e482329607 0x1f142bf87c89393 0x305e2bd89069677) (w 0x42c08488991671 0x2f94532844f0236 0x27c5818a6703a2 0xbcc39b489982de))) (q (q (w 0x194444c80df14ca 0x1cde04f88ed133a 0x344244cc5891a95 0x1cde04f88990e6e) (w 0x3022581c61d0ce5 0x15ec62d8211048a 0x305c44c81d10106 0x267404f873705ee)) (q (w 0x189415c8d128e6f 0x7441a18c931673 0x305e2c487c49813 0x1d1462dc27b0389) (w 0x10b40e8863305e2 0x200a3a2cc9d1af2 0xaa415c82cd1a26 0x61c0c785c10e8a)))) (q (q (q (w 0xda470387d30aa2 0x113c232848311a2 0x15ec299873103a2 0x1d1639b899d013e) (w 0x27c2c1813110a1 0x37740b78d3e8263 0x11b41fa884b0f42 0x1d142c188d1089e)) (q (w 0x34fe39b8537013e 0x74415486c905e1 0x20dc2e18bfd0c66 0x1b9c6ee810b0212) (w 0x1f0441c879d0b06 0x27c2278d3f0fee 0x1b9e39b8537133a 0x1ea45fecdc319c1))) (q (q (w 0x35e421687911aa2 0x1ff448b4d3f993a 0x42c06f80dd152a 0x122c05e8d3f02de) (w 0x744703838d192a 0x27c2bd844f193a 0x1e8248bc737133a 0x160c48b87fb01be)) (q (w 0x1b9e04f86e7055e 0x4c43228baf0d71 0x27c2bd89070e6e 0x11b4267899d05ee) (w 0x160c3fd4917889e 0x27c3a28917175f 0x1d2460447458dce 0x27c2bd8e29038a))))) (q (q (q (q (w 0x15ec29987310ab6 0x267417b8737013e 0x389c45e82128e93 0x33c439881ab02d2) (w 0x1cdc04182f70d72 0xbdc04f857b120e 0x1d140698131133a 0x27c3738749175e)) (q (w 0x1d162c188368263 0x27c37387490262 0x85c18c8d448263 0x72c66082e8842f) (w 0x634334866d1392 0x6bc2aa8559156e 0x169c19882f30566 0x15ec227899f0cd3))) (q (q (w 0x27c0988737133a 0x19b40698c848cdb 0x4c64ce87370262 0xb32336c1971955) (w 0x36941ae46e7855a 0xb3c0cf88088e6f 0x12d42454749822e 0x20263918727196e)) (q (w 0x12d448bc10b0919 0x10e425ac7271012 0x72602081c8933b 0xc7c13186ed0dc6) (w 0xa6c490835d0632 0x139427587209243 0xe840348052933f 0xd45214c0983b6)))) (q (q (q (w 0x16441be892b058a 0xb3a642c53309de 0x319264ac35f03ca 0x9a41184cab89fa) (w 0x16b426785ff0a4e 0x19c4339843f0872 0xbac11a8621117e 0x342c19c82fd0daa)) (q (w 0xa6c1af83171bb2 0x1fba118c6330b1e 0x32de55585271ace 0x2056322881510f5) (w 0x32ac33982550cdd 0x32dc26788150fde 0xbec11887ad1b0a 0x7945538a968463))) (q (q (w 0x184422a82cd0d62 0x14a421c8d2d0916 0x33063588a96996f 0x3302118c16f0461) (w 0x14ac02e810909ee 0x8bc090811b0a4e 0x13bc660c131103e 0x1f342ff4cf1899e)) (q (w 0xd7465b826909f6 0x325441082890b1e 0x1fcc66086b10d5a 0x48402e822f103e) (w 0x4c42ad811b0212 0x1dec3d98754992b 0x11fc1dc8c0c996f 0x32dc0818c07001e)))))))) (q (q (q (q (q (q (w 0x171c5ed869d1322 0x76c56a8ae10b5a 0xcd431086270576 0x389c17582e70446) (w 0xbec31986650daa 0x62c0c482ec8b8f 0x171c1a5869c996f 0x8c46788c950b8f)) (q (w 0x4c427787de992b 0xa2457d85fe9983 0x2f6c2d686ad0dea 0x2b8433a801f0632) (w 0xaa431082cd0596 0xcd411a82230fd2 0x1a7257dc7ad1b0a 0x26f257dcafb112a))) (q (q (w 0x2bea4dec2cb0672 0x46c01f81091982 0xbec64a87db0242 0x37dc45042318462) (w 0x8c257dc4fd0922 0x9546c2423182de 0x1a743c886730cde 0x13f46558527099e)) (q (w 0x1ecc3cf4c958f52 0x2b5436a85ad0b86 0xd7c1ae83170672 0x32543228ced0536) (w 0x325609887990f26 0x5540818c090ed9 0x224277833511e6 0x5a40b88d850ee2)))) (q (q (q (w 0x4c43cc8791192a 0x21ac20c8c2a992b 0x123424888a108aa 0x106627e8b311a66) (w 0x30ae3ca82fb1929 0x32562d685ef1b4d 0x30aa458c7151161 0xa0c5b642318462)) (q (w 0x30ae14d835c96db 0x171e40c84ef0b8d 0x32ae1ac8dbf06b9 0x16343d94cc19b4a) (w 0x34fe0eb88d699e3 0x88c33688d71069 0x32dc7118d8509de 0x171c17d88190c66))) (q (q (w 0x8c43fb81310462 0x18cc65b8d848b8f 0x21408181549a97 0x8c42e387e29b0b) (w 0x171e04e81648463 0x36fe4798d850edd 0x377629985911255 0x2740b28427016d)) (q (w 0x65c6ee88349bef 0x9b41194e29831e 0x38be0bb8cfa9c5b 0x27d2612cc25059d) (w 0x18842b9881115d2 0x18cc718c6731606 0x301c7154e3383a2 0x189431382bb1022))))) (q (q (q (q (w 0x38de3648de89c6b 0xb2c5a0833d1411 0x1844304845510d6 0x13f47038b311a66) (w 0xaa446585269413 0x191457f8c6309ea 0x20640b78a09104a 0x232e098881f0fe6)) (q (w 0xd7c0908281177d 0x18cc2778e309413 0x7444658cf303a2 0x38c6574832c977f) (w 0x63c504816f0f82 0xc5c16582cf0552 0x38ca5dfc1d1177e 0x38e64018aab099e))) (q (q (w 0x102428b850f0a61 0x19144548aff0ce6 0xa546d24e399c72 0xd7c1ac84b51c77) (w 0x2aac2948d330872 0x12d60b7855b09fa 0x205411982b918c5 0x145c287853109d6)) (q (w 0x12d44018aff0e76 0x1ec43fb8e39062e 0x7444658bbf0ffa 0x1cee5098a08896b) (w 0x29ac1518cd30ef9 0x344c0c78731041a 0x62c31282b9059a 0x19140e88c630552)))) (q (q (q (w 0x8341258ad49197 0xae41668d13031e 0x744154818b0c4a 0x28260e88c630c8a) (w 0x232c50483170e75 0x7440b7812100aa 0x48402a8a089197 0x36fc3128a169427)) (q (w 0x7443198c631412 0x5a40b5878109de 0x18445a14a139426 0xcb416587891a3a) (w 0x20643e08a13062e 0x19140e881311196 0x14cc0d889aa8f13 0x1cc43e877a9197))) (q (q (w 0x1cc45328cd30ef2 0x189415c82bb1a26 0x1e243d887f718c6 0x12d40e8869d0c8a) (w 0x21cc17844b58462 0x19fc3c4c3390b9a 0x13f4703860910d6 0xa845054a138c66)) (q (w 0x2d0e1968aff8bc2 0x2efe1b383631021 0x34b262dcc5b1af1 0x20843a44d1d8086) (w 0x38e61a887489c0f 0xd4408d8109040d 0xd7a103c2cb1852 0x12d271dc3591c76)))))) (q (q (q (q (q (w 0x151a25ac2310b2a 0x8544104e3d8042 0x1ab4660ccc11c76 0x330421c88089c7f) (w 0x19c0294e4189fa 0x7442ca8a1280cf 0xc5c1aa8c609c87 0x391615582ca98c3)) (q (w 0x1dc40408b431411 0x1ea40e8879102e2 0xc5c5044b438b2a 0x2824612835e9413) (w 0x23b466987710102 0x28262ca864503a2 0x232c50e89c10ed9 0x28242ca86330a66))) (q (q (w 0x390c3d486451686 0x8c43ce81310f32 0x1dea118c4b50f2a 0x310c2e444b581e2) (w 0xa841198a87026a 0x3c44da4a098546 0xc7c5f582ce936b 0x58e4a28162943b)) (q (w 0x31aa4a2cddd0f3d 0x13bc43c4a8789de 0x20441d7847e90f3 0x165430e861f1687) (w 0x1134161881097d7 0xf6423f8d311be2 0x2fac46a83ed06ee 0xb0e27788790b2a)))) (q (q (q (w 0x9f471989ad0281 0x164c6bc81c518b6 0x20e43e084ef0586 0x120c27a85010a06) (w 0x8c406d867901a6 0x2d6c3108da88283 0x173445141c58c6e 0x9f664e8d79071a)) (q (w 0x34c42ca844d15b5 0x19bc46a840508fe 0x71413e88a389de 0x8c4069863303a2) (w 0x5c1b041418282 0xe241c183eb0026 0x46402c8e3e84fb 0x7b21c1c0d501b6))) (q (q (w 0x388c14d83831c52 0x8c40a088390fc6 0x33020a0c1311032 0x164c4514383933a) (w 0x18cc0e881c51426 0x8c406988a389fa 0x34cc5978382933b 0x2a1a1c1c4fd02de)) (q (w 0x13f40e282e7068e 0x2aac2ad8382935b 0x2b6e27e816f0a52 0x2a1a5adc37f06c1) (w 0x13f44d681d718ca 0x2aac1c18528935b 0xd621c1c16f09fa 0x2b6c0a04a8782de))))) (q (q (q (w 0x2b6e33c869c8283 0xcd46df41418282 0x1e040bb8d4b1812 0x4cc3af4beb89de) (w 0x30960a78155010a 0x504098899d0fe5 0x26b617d89ac933b 0x1ec409887f3133a)) (q (w 0x36820a0c1410fee 0x2b6c0a0499d8216 0x191c22d898e8283 0x7bc0f6498f89de) (w 0xd6419d8b6a83df 0x74457f4adb86be 0x2fac53082fb15ff 0x13bc0b4816b0f02))) (q (w 0x9a44eb4b6b8f82 0xd7c18b882115aa 0x1ab46a1829f0b4a 0x13d40bb8b049887) (w 0x10c02b84910f02 0x582c6450f82 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(23,8412530502476195242009),(24,98967322140813),(28,887308094182588581),(38,999917878961578119),(41,891803995416363143),(51,891805646093164679),(57,8560068465856640852101),(72,1148536666665402575),(73,1216024130420334598),(75,617050326775963684),(79,6980034645),(83,468430992672415785),(85,1044949476047913029),(86,468425493906563113),(90,7674777876553801015436),(95,1135026966690889852),(99,7342691439533838475398),(103,619039843447665090482360778939),(113,77078356079875580388180116),(115,26297236003449925537939460),(134,92919940604008),(139,55528894341140),(150,4685909891720541315093),(152,16979255381),(160,76473081297118853446950937),(162,7674638250120938897544),(163,37480722248671019093557292),(169,1004423675800354956),(171,1153060606586691772),(177,67102393535080832861208718),(185,9445872513899271258321),(190,53330340872217),(191,7305671841799350550630),(192,56631627399206),(193,127008023134361),(194,120960709206164),(208,8389484597),(209,10773348923201055662084),(210,10773348927599370608644),(221,810742502202318980),(222,8412674663849263308932),(224,490925348289396781),(226,1130530511204114526),(227,1324083581899038726),(228,1324114368627269641),(233,8560329705974398263431),(238,1035923583082487942),(241,623991905946860888497117528197),(247,31434026881047496004640776),(249,127008962699433),(251,563003285439946777),(252,486445391383273513),(255,468429893160902701),(256,563006585048571945),(258,69827176153135),(259,1002761960408120516797352058900),(267,30225322444884697820577798),(268,139653480382633),(269,1328620170231005260),(271,572024230200721468),(272,1806001728584532012),(276,2150185509078721687464053985058853),(279,391835709247488007),(280,9335092931777203462164),(281,102266259734690),(297,122056529264703),(307,140202229817542),(314,563003284902903825),(316,1148540514352070752),(318,1031444175731146949),(322,77078245480477032680243360),(327,68723436593188),(329,32988368936977),(339,262473513614020486333089488900),(343,810731502253547541),(344,1148544910921973926),(350,9335160511064610136211),(353,23386847556020855168485085979608613790784015245316),(354,626467786025566774630070681732),(363,631424986976139899957829845014),(364,12349464742),(369,5152341175953073592057136233595040),(371,12752191654),(375,382835107532316694),(380,619027450555899340452879679642),(389,1135011022027194523),(392,1108009767241474203),(393,68727664451629),(394,84122639843412),(404,103915996954786),(406,139100905914530),(416,12819243173),(417,140200551743650),(418,9445881505701604638880),(429,69827377856572),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(449,4685932415216370753561),(453,70126110225840184721735812),(466,999917878962151559),(469,1035945575865442438),(485,97318457409577),(491,563000534983155748),(492,1837526928123871308),(494,923326993851793540),(496,932334193106534532),(498,53330475032593),(499,986377388634980484),(500,468430992672546863),(501,119860593524899),(515,382838957635182617),(517,6678482546592700137496),(524,38387305919405098285662230),(525,38387453479846891496267846),(527,3318039),(528,968383332164452484),(529,125908847091925),(544,828732157404700766),(561,981902380739747986),(563,1153061707238989984),(590,122060287959238),(593,140202229817479),(602,7859123705255805616180),(604,52232909922324),(612,1144036915261587611),(613,140202431144134),(625,12839492372788973043793),(643,30225949706237499448532996),(644,828760199112147046),(652,57180980633648),(658,1819524076835520565),(664,981897982156111924),(666,15436906723),(668,76472122016892924422422673),(669,4501496501875354517541),(670,3726688205987186515988),(671,3874271165776117669908),(679,633901773121805020831254225044),(687,14905541237436853338156),(699,1071984270166909094),(704,486445391383175204),(717,968375085693083796),(722,4160954385),(723,125906699329705),(724,815249400095998013),(725,2619748435429958017045),(733,563007134804615245),(734,1842018978516606982),(735,13429788191944442740780),(738,8449626711987856973988),(739,999912929481719953),(740,130307430383788),(741,138554371571884),(750,13503584176538181550126),(755,139654017630414),(756,139654017630382),(757,131407076245678),(758,139654017433774),(768,486432744449376303),(801,135252279730324),(807,1144052860663316666),(809,69219341839917901509337148),(810,37783470230429187420225597),(816,4612172457768235868181),(818,135252682408099),(820,9335097462317819273385),(821,77682818922115706626941081),(822,633901772789241148365995319316),(837,68726725238869),(843,1153061708313116862),(844,1139529467276443853),(848,213856219611140),(849,572010484829167686),(850,216055242866692),(851,218254266122244),(852,414377898519330836),(853,1751958533056086060),(854,222652312633348),(855,1153060608666992819),(856,224851335888900),(857,945855437886095507),(860,1148519071593341090),(861,3318025),(862,3350793),(865,999894786331918496),(866,1076486769678467232),(867,3318037),(868,12819202210),(869,59380607877161),(870,38388006936213947444461621),(871,9076838541688271585446),(872,32039854985043497118449708),(873,9335074939369866657940),(874,127006345199788),(876,3219749),(877,3252517),(878,626473226154834526316784681105),(879,3837386664484639416356),(880,3350821),(882,3252519),(883,29139474219027),(885,3350823),(886,1769972931565568044),(887,1787960941393371154),(888,1783483730447679532),(889,549493036112060435),(890,1819512527466643500),(891,1842030525603495980),(892,1751958535203831884),(893,1769972933713313868),(894,69827176136751),(896,8818579617206003564698),(898,3350845),(901,3350847),(902,247613700556247612757293187076),(904,3219781),(905,3252549),(906,3837314625581896466439),(907,3318085),(909,3187015),(911,3252551),(912,981897982156013608),(913,3318087),(915,1824016129241759820),(916,224307217989731),(917,1783483732595425356),(918,140200484683942),(919,14757962780698666025018),(920,9335097462319832473769),(921,32040076400018327283007504),(923,14905541226987331616800),(924,3318097),(925,574455261468884443224244166676),(926,1107986675550929044),(927,1783483730447704105),(928,3318109),(930,15435898976),(932,32040260732335680246677510),(933,3318111),(934,139102651064468),(936,80273342496875),(937,756685010740740136),(938,1026900988382969956),(939,3285357),(940,1148517422460141730),(942,69827176046639),(943,954843394345042004),(945,311994441502579288907440308268),(946,1134987379439861884),(947,1143994578694602878),(948,963850593599782998),(949,1035908187637710950),(950,684627416702812184),(951,80273342496864),(953,2535563673064669874986708757757996),(954,9298203974172413624516),(957,810728206269186100),(964,9076843046383383339071),(967,628949711360424914528851345563),(971,54429382639636),(978,572014334193483838),(981,16913375373),(983,815235655193903188),(985,3984965149811403989012),(986,1031448572636463213),(987,125908376821907),(989,127008022667411),(991,60480052568102),(993,56631627014151),(995,118761685950662),(997,968375086901174407),(998,1837528577726980174),(1000,468412297619251205),(1001,1040457421158686884),(1003,69825901404230),(1006,88859885128367218314510359),(1013,7231862348606625349765),(1016,69218973125734253294755900),(1023,84121096028212),(1026,3984965149812410720297),(1027,3837377668281373466665),(1028,67294317474597534345284946113369571334),(1029,262461424171356899304313880582),(1030,68916741540235554669666452),(1031,1044962122311188646),(1032,1044962122311188649),(1033,6235751681621865832472),(1034,1153061709319733421),(1040,1819512527668027438),(1047,309521885969958425393552113710),(1053,123616465476733266517180420),(1058,68726725247029),(1062,307041169819174328701557522452),(1066,105015844151461),(1068,3837377684775725842509),(1070,463924093772251215),(1071,101167217877125),(1072,135252682408117),(1073,69827377741886),(1074,51682885672982),(1075,103366442524819),(1076,68725181653069),(1077,69825297276990),(1078,8523332619641111781512),(1079,572016533283668015),(1080,88859885128368867581952006),(1081,1071984270166614182),(1082,69827176489022),(1083,51682885394454),(1084,9445872501803837989012),(1085,1153061709319864540),(1086,95119098388615),(1087,1148539965267435730),(1088,69827377725500),(1089,846776246486589580),(1090,972894631594459269),(1091,495453140528439366),(1092,1148555905367113890),(1093,1580821749363753036),(1094,119307280056404),(1095,60480052396080),(1096,119307280056406),(1097,17114267814),(1098,17114267826),(1099,572024230133956655),(1100,15436906601),(1101,9076843046387410722982),(1102,127008090284242),(1103,69827377872990),(1104,572017632124526614),(1105,5192923326018031187859539804037207),(1106,554003234286264358),(1107,69827377872958),(1108,1153061709319864508),(1109,743153319124181090),(1110,122060287959175),(1111,126459138875488),(1112,2109586025131101477515071114592260),(1113,572024779621326918),(1114,99517145055293),(1115,101165338624136),(1116,990910679573176468),(1117,1062975419295539364),(1118,12819243040),(1119,626473224678572532830096982048),(1120,96113661366432238636785710),(1121,68726255534148),(1122,959370087072440467),(1123,633902378359595182180152098990),(1124,135252279705663),(1125,8560329707623531487365),(1126,140200484733106),(1127,104465954054279),(1128,47834460618772),(1129,572025878461669447),(1130,9445872513899271258316),(1131,9445872502353861918882),(1132,77380587498732848208527522),(1133,140202229817554),(1134,118757524668552),(1135,84122639433780),(1136,139102516822169),(1137,101715093651496),(1138,5132058759699407531524040141357188),(1139,6789217066326187851929),(1140,1139514621721690274),(1141,1108004270019068039),(1142,125354526973976),(1143,1139548704635600920),(1144,14094074003),(1145,1745043),(1146,1071984270166769830),(1147,1071984270166769833),(1148,9334881263144473247768),(1149,104465954103465),(1150,139102516584617),(1151,66498779274588898083504276),(1152,9297843613625530097688),(1153,1108004270018969779),(1154,468430992873914404),(1155,1044936279962443929),(1156,1153060607593250925),(1157,69825498669118),(1158,14161477798),(1159,9335052421375286984858),(1160,17114267811),(1161,46733808001044),(1162,69825901346878),(1163,423386199231766535),(1164,140202632020110),(1165,572008835561537558),(1166,118209849475238),(1167,14429913251),(1168,2150187988282423767324715278041097),(1169,972865490711117969),(1170,162179173105668),(1171,4026736657),(1172,9371909869178868465806),(1173,1044961022799683748),(1174,45633759518740),(1175,76471347307691621823561876),(1176,69825901346907),(1177,77380661402821424854696098),(1178,1148519071996018850),(1179,118761685901510),(1180,554002134774620196),(1181,572010484829143110),(1182,53332488618001),(1183,16980336855),(1184,1139538264443338957),(1185,103908009967648),(1186,8523355118944597606424),(1187,572025877991931983),(1188,468429892288651341),(1189,6510329873),(1190,1126026915603955899),(1191,71335183677961888196108370),(1192,139100570427539),(1193,3837377660034230853670),(1194,454892702644117542),(1195,67623992074276),(1196,139100570427525),(1197,69827377856604),(1198,1044953874766020741),(1199,4612176960270029504558),(1200,9408947493954839863391),(1201,68723033899040),(1202,8389607469),(1203,53332622442513),(1204,114905475416096),(1205,59380607868976),(1206,436871705521209361),(1207,68727664771125),(1208,563017029805252677),(1209,1148555360443424943),(1210,7859141737249454276770),(1211,103366442524836),(1212,1040433780048076967),(1213,125906430894253),(1214,553977392339886100),(1215,563000536660877337),(1216,54407860551667615931891737),(1217,68725651185684),(1218,563009333223923732),(1219,4612172464368527114300),(1220,68725651431484),(1221,563000536661000252),(1222,563007134804353069),(1223,139103120875733),(1224,140202498285778),(1225,75318694191124),(1226,55528894308390),(1227,936845489248239752),(1228,828761849185280148),(1229,382835108740366361),(1230,391835709717291015),(1231,9335047913926496157736),(1232,69825297104947),(1233,53332488618009),(1234,9408965512754617868478),(1235,2576175538225075449395465706487852),(1236,9445881522749001547966),(1237,8560320698775009263749),(1238,348491185248171719859108339171124400889943),(1239,68727664844892),(1240,69826236973103),(1241,238708374114467845),(1242,990909028627644563),(1243,815235105438089240),(1244,7674638263316085088398),(1245,68725651243059),(1246,9076626781235178807316),(1247,9371909852130196578344),(1248,1126035161941188755),(1249,936832844864536709),(1250,9408974522152426127550),(1251,999887088206897294),(1252,77380587498728999716487330),(1253,122060220833945),(1254,38085074455495893823635532),(1255,32988100558865),(1256,2576175541549732120287690179051581),(1257,1044961022799618212),(1258,990910679572062229),(1259,130299510718512),(1260,486445941139071012),(1261,7859069664260307075112),(1262,495453140528291910),(1263,4058752127208035393543),(1264,9445872477612233072813),(1265,7674638264415596716168),(1266,69827176489054),(1267,8117414164280642797713),(1268,631419546256333135840313393314),(1269,1108004270018969747),(1270,118761685827731),(1271,1062975421308764229),(1272,495453140528439334),(1273,70125667413868634723508306),(1274,139654017376430),(1275,38387490413869084560539692),(1276,1071984270167023791),(1277,4095641104608263618604),(1278,127005942497455),(1279,70126184012817578937352326),(1280,68727664844860),(1281,9076838540034976899143),(1282,563007134804508708),(1283,972894630654935133),(1284,5132014196879643602470381626327185),(1285,1071953480082833553),(1286,77380587633858424718819408),(1287,75564874335436931207626914),(1288,544758000333760900843413717028),(1289,8560329672983143260247),(1290,1035944471051493460),(1291,9076843046387410083975),(1292,139102651064525),(1293,69827377815646),(1294,29140078297108),(1295,1022418282630906004),(1296,8781690634858913120422),(1297,127005942497415),(1298,999893686149185681),(1299,936845490254913671),(1300,1031425481885761669),(1301,135252279730351),(1302,1040435979876712623),(1303,127006345199797),(1304,109407715909714),(1305,8560329700476370092167),(1306,12349390911),(1307,9076843046387410583687),(1308,2109620692289712716710386317246500),(1309,572016533284118576),(1310,8043748802220791185540),(1311,9408965512753543241791),(1312,129757741392005),(1313,8117414159882596286597),(1314,105011884302439),(1315,97318457376933),(1316,684626311486185496),(1317,1071978770998018193),(1318,1134986279256465449),(1319,532369834048249402894339637383),(1320,77380587633858430155210914),(1321,120960709206197),(1322,32040223973969267557703684),(1323,4612176960270029594628),(1324,17114267829),(1325,9445881522748464136354),(1326,17114243225),(1327,1035926878865449012),(1328,76472675441733133845823633),(1329,117110136447109),(1330,125356406022196),(1331,139653278580841),(1332,138553766936681),(1333,125358553505876),(1334,1193512179262144556),(1335,468396903651024913),(1336,454896551270432809),(1337,990909030103941189),(1338,563005482785480745),(1339,846777897163571333),(1340,1747442840008957956),(1341,68916889132202542184530068),(1342,4612172464368527310884),(1343,32039670540121858879045636),(1344,53332488593440),(1345,382843355748802580),(1346,563000534983155732),(1347,53330475188249),(1348,9445881522749001294014),(1349,131407545172016),(1350,4026867744),(1351,752158315597078564),(1352,752191854459879465),(1353,37480611392548597437677612),(1354,53332018831392),(1355,1837526928593731665),(1356,7822234720708013883476),(1357,123315119569141137683497041),(1358,626466576767503089296387244177),(1359,495453140394049613),(1360,1130538760897487046),(1361,387322213545590788),(1362,3136216737647807332357),(1363,7181500464),(1364,126459139391593),(1365,572010485164728345),(1366,968373436022988947),(1367,14429888659),(1368,8389484636),(1369,69825296998447),(1370,14905536726140107472942),(1371,1112516666678870180),(1372,53332421550148),(1373,572010485097603104),(1374,5963285945831621582885781317689350),(1375,68726725247027),(1376,5192925808547903022043064385896574),(1377,4501460462632102674469),(1378,77380661294717436913385520),(1379,103366241058964),(1380,549493036112404539),(1381,9408965512753074126959),(1382,936845490254913669),(1383,68727664844845),(1384,68725651243067),(1385,37480611536681379847323724),(1386,1139548160517644476),(1387,125355600715872),(1388,130299510718544),(1389,14905541226988136898592),(1390,309517049787042102961060036652),(1391,7181500496),(1392,9335178527112722497698),(1393,6198795139782940868648),(1394,135254830145749),(1395,17114521813),(1396,15503605935),(1397,572025878931578965),(1398,15053020599040051159118),(1399,563003285440167968),(1400,382845004546236437),(1401,69827377799228),(1402,9408965508355497582782),(1403,3984965149810598518789),(1404,127008492937429),(1405,38386973832940039367081988),(1406,3099395315889445421062),(1407,1148544910317920401),(1408,58830852235300),(1409,1153060608063275196),(1410,347130055780505287491741610161800254398471),(1411,828761299429081140),(1412,68725651120160),(1413,4612154448320146350157),(1414,8389361723),(1415,468430992672219143),(1416,468430992873758767),(1417,382828510462550021),(1418,118757524643861),(1419,262473817100029646078455365636),(1420,15089616805076205092868),(1421,3837386691975785865248),(1422,1837514832556367876),(1423,1459212464192790532),(1424,1135029716073300092),(1425,486445941273698372),(1426,6494042131851214160008),(1427,20605184100368234123130370946324545540),(1428,118210252128422),(1429,139102516584612),(1430,140754468642997),(1431,8523702366),(1432,8523595835),(1433,418872699906048006),(1434,9408965508355497230498),(1435,1139510223473770644),(1436,77077581330112742876848290),(1437,126459139350633),(1438,9445872513898734149664),(1439,1153060609606778989),(1440,572024229395554336),(1441,4706091024657763737059977489358996),(1442,69827377455136),(1443,84122639843424),(1444,3099287204209620992004),(1445,108312969494662),(1446,436900847075975229),(1447,1026940575633997924),(1448,9408974522153432760510),(1449,3837377657284981891077),(1450,15503909077),(1451,743151116342337544),(1452,990909030104334517),(1453,959375033398083718),(1454,743153319124181060),(1455,58830852235332),(1456,69826370846779),(1457,262474421489161483201370275844),(1458,563003286044188704),(1459,1139515171947372722),(1460,31435797989182994966487072),(1461,42374274387266597412678769757061914649),(1462,69822142816288),(1463,995413179688255574),(1464,981902380337037398),(1465,9408843900169905340502),(1466,4649056922773817245740),(1467,9408947493957323702462),(1468,118761685926023),(1469,50583642480708),(1470,127005942423699),(1471,53332488609824),(1472,3984965149812410654761),(1473,8744783632612264771732),(1474,14942434715138039472204),(1475,14610393321811267543116),(1476,1004420928631717972),(1477,563007134804607024),(1478,121502545199136),(1479,436895898266763281),(1480,4021845121114304888878),(1481,1130504673687797908),(1482,8560329703775375245478),(1483,3984965149814424215629),(1484,68726725247067),(1485,68722698330144),(1486,127008492945623),(1487,9076770979996205965510),(1488,1108004270019068111),(1489,9335178522163913654445),(1490,77380661420849021262217422),(1491,972890232742617221),(1492,1076417492459233318),(1493,314468810091802617045861326854),(1494,8523395679932774629508),(1495,126455917649972),(1496,6493974569610130817159),(1497,139654017458350),(1498,1026922432013565992),(1499,959370086871089316),(1500,3837386693622704234528),(1501,1468220762757849127),(1502,1643868844672458756),(1503,70126220694607953212260484),(1504,98414478770258),(1505,1148538315999994054),(1506,454914145603756037),(1507,68727664902197),(1508,959375034069352613),(1509,9076870067983295602854),(1510,572010485164728400),(1511,7674633752568625463432),(1512,6198795139782940852264),(1513,1153061709319880894),(1514,1144041314314551465),(1515,563007134804508732),(1516,563007134804508725),(1517,15302197353),(1518,131404995559591),(1519,972895729361166471),(1520,486445940870610961),(1521,7785255666367503343748),(1522,15503630505),(1523,3689691126247949647876),(1524,468430991464464431),(1525,9335092949921292877840),(1526,69826236964912),(1527,572014334193680422),(1528,572025878663045180),(1529,495453140125351953),(1530,77380587534779238151618708),(1531,815243901531111464),(1532,7859128219301800099880),(1533,55616934111874615582466084),(1534,631425893153964273117854769314),(1535,7674777876553801015432),(1536,88255274419400942389723140),(1537,59380540940324),(1538,68726255165481),(1539,990910679573217413),(1540,15503335559),(1541,120960776315013),(1542,1148545463832297679),(1543,140202162692249),(1544,1071984270166999255),(1545,1031443076219551892),(1546,70126147096801536703266948),(1547,15302156393),(1548,70125593703468927250366550),(1549,1062977070777933988),(1550,59380608016401),(1551,126455112343648),(1552,860287045972828322),(1553,972894631594926228),(1554,544757697290703325330637111380),(1555,9334912788343341523106),(1556,454892702778163205),(1557,4161085472),(1558,81917643235378),(1559,53332622385169),(1560,118761685901447),(1561,1139548158973935725),(1562,69827377815614),(1563,436871705521192977),(1564,1031445275444158612),(1565,3837386660635610390535),(1566,454892702778335252),(1567,47833453633555),(1568,1112504567017406611),(1569,23112782523382909719074011902598322035462403833860),(1570,138554371571901),(1571,60480119504937),(1572,68723033915428),(1573,1148555359101272242),(1574,7674768869354546274440),(1575,1062977070777794597),(1576,563003285440184388),(1577,32038674262801896630968326),(1578,1108007568822436055),(1579,6510067729),(1580,135254628827351),(1582,972878685320454279),(1583,4161241129),(1584,76473782453511248071335969),(1585,17114218662),(1587,140204511707358),(1588,140204711993439),(1590,8560262142083107987609),(1591,127005942497449),(1592,7859141737249454194841),(1593,11878776892),(1594,1139548160517439581),(1595,101167217803412),(1596,887310292400414868),(1597,972878685924491417),(1598,468400752277233669),(1599,32040297616812779986280454),(1600,71335072983970160288530573),(1601,103366241099924),(1602,626467483794053319779574677664),(1603,436895898602676244),(1604,563003283896442905),(1605,981901280825409620),(1606,1148557008368713906),(1607,1044928033289609351),(1608,131407076245551),(1609,1040435979876712614),(1610,76472675504764283752530001),(1611,9408911461862038323398),(1612,103907405889556),(1613,88859885128367218314510342),(1615,7859069662060277170216),(1616,563003285440069692),(1617,981897982155882520),(1618,25390246427772384673071110),(1619,131404391710895),(1620,69826371084375),(1621,1819512527735136288),(1622,8560221604188903317640),(1623,828750302635262097),(1624,563000534513369133),(1625,16040902799),(1626,138551150149807),(1627,16510288035),(1628,423386199231766547),(1629,168797668231353643618488548740134722387972),(1630,563007134804705316),(1631,1108003719927611487),(1632,1819524075560017952),(1633,12349464745),(1634,950360688592978068),(1635,1148519071995002912),(1636,1144040764491153513),(1637,125908511531156),(1638,69825901387870),(1639,1139548159443050557),(1640,101165808427141),(1641,1139548151658323985),(1642,1153061705090981983),(1643,77078097870495646521802942),(1644,572025879535558743),(1645,563003285574426644),(1646,1135008823070654488),(1647,101166412406932),(1648,76473118411320769157341346),(1649,1044961022799421573),(1650,1031445275242807444),(1651,9076843046387410346119),(1652,70124929273875415987716167),(1653,8560320698774741164228),(1654,92369178140696),(1655,1044931881915850887),(1656,486444288650321940),(1657,1153061709319676092),(1658,1144039660952993897),(1659,126455112343654),(1660,1130524467044843668),(1661,7674633757517434462344),(1662,572010485164728352),(1663,139649252049001),(1664,114905475432480),(1665,4685909891720273322016),(1666,76771438557433324471173196),(1667,121502545084448),(1668,468429893161033796),(1669,876585),(1670,1841997539046645766),(1671,11275624553),(1672,15301681248),(1673,631419546256495266526410383522),(1674,13503584176538181550119),(1675,98967321649204),(1676,127008962322565),(1677,6912925781),(1678,3763487110841554247684),(1679,5839167529),(1680,563007134804443172),(1681,5922721126019523290836145675747332),(1682,57179973738535),(1683,16980025497),(1684,307042379040186887255003611212),(1685,68727664771117),(1686,3763487110841554223108),(1687,314468810017979606455237853228),(1688,1022438075987951764),(1689,53332622811168),(1690,118759605084256),(1691,1135008822265348120),(1692,307041169708493863709477290060),(1693,32038674249289996760563716),(1694,1697280620208058318852),(1695,77380587548294986983596194),(1696,885524789128048197636),(1697,1475820599486753849348),(1698,247606143699950350403966746630),(1699,32038674249289998237229062),(1700,6778708053),(1701,15503655084),(1702,119860593524832),(1703,38387896242240906133602348),(1704,1139532215585275928),(1705,122060287959250),(1706,122060287959187),(1707,1153060608667254963),(1708,932333093527847048),(1709,77380587498732844852559966),(1710,135252078354585),(1711,32040076413534074370113612),(1712,572024230133956687),(1713,55528894382125),(1714,103366241099940),(1715,140754603188319),(1716,77380661434359820144066734),(1717,14610298741271156154444),(1718,53332622827552),(1719,990909029164458132),(1720,120960574496901),(1721,8117526774614708363397),(1722,9076870067985174806697),(1723,3726656680787848798228),(1725,563003285440184340),(1726,172881056756119169842808993604425834897447),(1727,62870489056614781230874760),(1728,572025878663061566),(1729,68726724976693),(1730,8117526762517664243845),(1731,436900846203306001),(1732,972894627433259077),(1733,22541666254865),(1734,1062975421309026341),(1735,32040297760945562395926534),(1736,53332488167441),(1737,382835107062530056),(1738,1842030525804879918),(1739,32038784961280735921094660),(1740,32040223973969267557703701),(1741,9408843893572164190248),(1742,25390246427783929545269254),(1743,563017031013433421),(1745,1031445275242807317),(1746,1819524075560099884),(1747,76473265944723366846775390),(1748,127006345150630),(1749,77078245480481431733387424),(1750,1071984270166999206),(1751,262470492037476325645896499244),(1752,1135006623040782460),(1753,68726724984891),(1754,549493036447842323),(1755,4685941421315644186672),(1756,1010191112170163812991679184928),(1757,810742502202318997),(1758,68726725271643),(1760,65289336792998573841121414),(1761,1148545463832322223),(1762,9408974522153432891582),(1763,1148555359369805984),(1764,8560257638483614703761),(1765,15053106172381042032672),(1766,1107989974287171635),(1767,139103590523025),(1768,270245118056177705),(1769,9408965512754081022112),(1770,104465752727718),(1771,91816200577032),(1772,53330475089945),(1773,310765968152494085),(1774,127008962683044),(1775,108099036849946628),(1776,8389492795),(1777,68725584339012),(1778,1319609671501783044),(1779,9445872513899808006341),(1780,16845881510),(1781,3837377684775725506565),(1782,463926292795170823),(1783,8523726907),(1784,1842020078028251140),(1785,130857387729111),(1786,229701174859841555),(1787,7637807827212716613768),(1788,7181320242),(1789,2150183033198901380137632523296789),(1790,1035953270701236276),(1791,490945691066671136),(1792,13429788191944442781740),(1793,626467786099367271621543239842),(1794,139103590605013),(1795,122105418945713875579994118),(1796,135252682383529),(1797,262470492037476330044412796974),(1798,38387305919409498479910956),(1799,8389115949),(1800,495453137709432877),(1801,495453138984509485),(1802,59380607868999),(1803,1148544912465641617),(1804,122060489080992),(1805,636377653311096785368995504210),(1806,29140078370836),(1807,4021858607171692167176),(1808,1035920283473354776),(1809,11275149408),(1810,69825297104943),(1811,15235268792),(1813,1040440926202380420),(1814,860289795288826018),(1815,936844941103079560),(1816,1139537712002777250),(1818,574474001812039479449749889186),(1819,138000253370530),(1820,262473816029974357023912001542),(1821,1819524075560075296),(1822,3837377684772436910085),(1824,172881056735826857625537427377145617055750),(1826,32989308690452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16546218bfd1a21 0x1f0441c84ef03be 0x17c5f54bfd8c8a 0x2c145fe82fb0fc6) (w 0x47c27780d501b6 0x34c0a0883f16d6 0x20841af4b058462 0x189c5a18e3496d7)) (q (w 0x7442ca8c630c4a 0x388c6eb82e69687 0xd2c5a182fb0fc6 0x1f0441f8b05022a) (w 0x8c4069814109de 0xb0a582c1311032 0xc5c27d84f71582 0xa7c221835f0a52))) (q (q (w 0x5bc34e84ef10ae 0xd1c17182f08587 0x1e340bb8a610446 0x120c2ca81d10586) (w 0xb0e31984ef0fb2 0x79c31081bf1925 0xc5c16383390ce6 0x33fc14d835f1bb2)) (q (w 0x5bc34e82fb0fde 0x13bc06d80d30586 0xb0e58281410462 0x79c02c82631b2d) (w 0xb8e1af82c703da 0x2b060bb8aff14c1 0x318a57fc4ef1685 0x34c0e88aff0316)))) (q (q (q (w 0x123c27d8d1c97d7 0x2d6c23f4bfd891a 0x2334173862703b6 0x18ac33284ef11e6) (w 0x2fac332c2fb0696 0xb0e161823101a6 0x14a20f7c29b03dd 0x110c62b80a50126)) (q (w 0xddc23f4093853e 0x13ec3e68600814b 0x14a435686b11042 0x364462b805706be) (w 0x18060b7829f0886 0x2741cc84470869 0x124464584f50bbe 0x2b04021853909d2))) (q (q (w 0x18043be8d4302ee 0x4c43dc881f023e 0x1df2300c16f03be 0x24c1d0836300e6) (w 0xaec35f88111a26 0x318c35286250572 0x5bc300810b022a 0x36c06981d10b2a)) (q (w 0x24e09887b901aa 0x5bc14d82e306b9 0x1f7c2c780d501b6 0x4c4412881f0126) (w 0x2c1411881410586 0x4563d88b428127 0x14c2161c5cd18cd 0x45433242e389d6))))) (q (q (q (q (w 0x200c277823101a6 0x24c09887f30282 0x45627282e28127 0x50628084550919) (w 0x392171c0930f39 0x26b2300c6a10d82 0x1e4411880d31146 0x1a7404981310f32)) (q (w 0xb8e04987a905c6 0x2512332cddf15f5 0x2982350c18f032e 0x115c24646bf82ee) (w 0x2bfa300c6011bbe 0x4c43cc879101a6 0x123c27d83948d83 0x115c05e871b091a))) (q (q (w 0x1040308d410d6a 0xa6c63e81e703da 0x33b435080bd99a6 0x8c42ad86c10f26) (w 0xb8c3ce87950c8a 0x24e04981310f32 0x122a35ac4370d95 0xbdc10c46c19406)) (q (w 0x1c6e07c80928433 0x204614d829f0eed 0x21e2451c2f716f9 0x223434e84ef1872) (w 0x1c6e04981310e36 0x1b0643586c10d09 0x3f607680fd0edd 0x4a43cc0950161)))) (q (q (q (w 0x29c24a2c3fb0852 0x29ca4d6c19713b2 0x19b44038a0381a6 0x201c4ea82ce94c3) (w 0x20d456b89d5832e 0x16b44f74a738fc6 0x3e42778bf493df 0x7140c48d3e9583)) (q (w 0x71627e84ef0ce6 0xab463e80410cc9 0xb2416781ed03ce 0x2bf2332c29b0b1e) (w 0x11e256bc2cf055a 0x1cba57dc4e508b6 0x280c40242218442 0x57426481648e5f))) (q (q (w 0x200a264c09b1bee 0x1540594a03965a 0x20d40fc883695ff 0x2012582c7f70fc6) (w 0x36ec23f4b4386d2 0x13ac6a64b5b8aae 0x12b434c44eb89ca 0x1e4c0fc879e96fb)) (q (w 0x7641d3857883f3 0xfdc1b941d98bc6 0x4a422e8be2874f 0x178e2568d7108f6) (w 0x7843df4beb82ea 0x3e42f141e18b02 0x1802621c7931873 0x237c2f14c5b98fa)))))) (q (q (q (q (q (w 0x319659687b10f2a 0x3e4635c4ef0bc5 0x5a40b7879f193b 0xdfc6b94d138f8a) (w 0x34fe1be8b5a9a3b 0x35ce0f681c903cd 0x21243f78a611005 0x44c01288b09af3)) (q (w 0xb3c30882ad10ee 0x22c6403819714e2 0x19b6501872f0cd9 0x1fc2268a310789) (w 0x150a397cb7d095a 0xe4429787491b3a 0x1e4c04987e7110e 0x21ec46a84050e5e))) (q (q (w 0x17e440885f50c8a 0x1f943f487ef0fb6 0xd641af825f0262 0x2f6c29484371a66) (w 0x13d4317869491ab 0xa6c3f788d50c8a 0x2cb41ac833906be 0x1eb462148d5862e)) (q (w 0x28c607c847e9407 0x26a442489ad1005 0x10142e68a310c32 0x16b412a85c90bfe) (w 0x187c6bc45c9862e 0x1e82621c87b0cde 0x1724049879503f2 0xd5c19c8c430b5a)))) (q (q (q (w 0x2cb418b8bdb0536 0x23540b4816f1406 0x32a439341f989de 0xd7c71d85f50b93) (w 0x2cbc2948d331a06 0x32743c948d589fa 0x5bc0b48a038f5a 0x344a6bcc8d51887)) (q (w 0x13f40988c651162 0x2354458c16f02d2 0x13bc5ed83171af2 0x11c49d41f983f2) (w 0x3694368880908aa 0x75c11982350832 0x279419c87e71b52 0x188431b86490d06))) (q (q (w 0x325468186731362 0x149c2948d33099e 0x106659887e90f5a 0x5a40b78ac10f25) (w 0x33cc3f789bf0832 0x2122560cbdb0906 0x16b430f86450cda 0x17fa336c6770ce6)) (q (w 0x31960a386d104d2 0x2b045ed84ef0cd9 0x2a4c3748abc8cdb 0x12340238e411012) (w 0x34e455ec4551276 0x18dc341834f13ca 0x34cc2678d030ce6 0x23545b685270a52))))) (q (q (q (q (w 0x2cbc56081310ca2 0x2f6c33684fd1662 0x1a0c1a888b091ab 0x13bc27e86730c6e) (w 0x7e4560866d11aa 0x18dc59f41f997b6 0x12b411887e68cdb 0x339423c89e501a6)) (q (w 0x133c339861f0c6e 0x13f41be82bf0a4e 0x22c61be8a308463 0x1d4c1e2839b0e41) (w 0x35c403f872f15f6 0x10dc1be84ad0f6e 0x1cbe2938529099e 0x2a2439084b11a71))) (q (q (w 0x10e443d85c10c5e 0x14a46998339099e 0x4c432883590a4e 0x1fbc6b387e9062e) (w 0x1cbc40848d583f2 0xc5c27e8a8d06be 0x2fbc19d8d468e5f 0xd644ef8289052a)) (q (w 0xe0c1af85830b9e 0x1e4c27e87e90fb6 0x23543978b2d151a 0x1cbe18b81f9151a) (w 0x16b42ff85cd17a5 0x1f6461c48d590f6 0x13bc14d88d51463 0xa6c2c783570672)))) (q (q (q (w 0x237c3d88c6a9513 0xc5c0b48a889583 0x1ea427788d49513 0xd5c19c816f1512) (w 0x235618b829b0b1e 0x173c5f68e010c05 0x37743e485e29513 0x1d6c54484ef01f2)) (q (w 0x19940c781910dee 0x2cc455385370ca2 0x7e446a833d09fa 0x280c14d858f06ae) (w 0xc5c397816902de 0x1cbc0b481311582 0x11043d04665965a 0x199459682e305f6))) (q (q (w 0x163c46a867909fa 0x1cbc0b4816f1406 0x19962568c1285c7 0x1fba397cb2d1909) (w 0x335429348d599e6 0x19cc2d684cf0bfe 0x2dd2454c6451152 0xc7c5ba4a0384d2)) (q (w 0x2cb446b880304b6 0xce445487d909de 0xa6c546835d05fa 0x191451848a99a16) (w 0x13bc33988ef0ce6 0x2354454816902de 0x267a454c2e303f2 0x33dc3398533181a))))))) (q (q (q (q (q (q (w 0x163c67f85830c8a 0xb8c0fc88a90af6 0x310c27e84189153 0x2fe40ec87208833) (w 0x153c4e486150c8e 0x2e3429987ad0ce6 0x250427e82310fb6 0x14cc2a88ddd04a2)) (q (w 0x5a439741d986fa 0x15ec2c18cf703b2 0x2fb455e41d98832 0x133c21c8c951a72) (w 0x2db42938d330a52 0xa6c0988651151a 0x13f42c78b2f1662 0x7143e48c388463))) (q (q (w 0x1cbc3d041c582d2 0x13f46ad85cf038a 0x13bc118816f02d2 0x7e417188a903b2) (w 0x17fc2e68a5a838b 0x1f0443d88150b5a 0x1f8c41f829b1c46 0x2fb20ecc4ef038a)) (q (w 0x34fa0fcc9e50cda 0x16b4337861d0c3e 0x187c59f423197da 0x20da128ca61135a) (w 0x94441a871b0462 0x388c59683350fee 0xa6c0ec8679062e 0x20da118c1c50fc6)))) (q (q (q (w 0x13bc11842518e36 0x3fc17a873c8463 0x16b45f6825085c7 0x1f8c14d81d90cf2) (w 0x7142778b2d0cee 0xaa446641c58462 0x3e40bd85e283b3 0x334c3bb84ef0f5a)) (q (w 0x2f6c0e2869d0c8a 0x2b3451387528463 0x754029425182ee 0x92c3a982a500d2) (w 0xd7c18b8ad51b0a 0x5dc47982510502 0x34e422a848b071a 0x149c29484370872))) (q (q (w 0x1fa409886511a66 0x71434e864509de 0x41407142a582de 0x24c6e3441989de) (w 0xa9427a81770832 0x334c3bb82310f26 0x71434e8bdb0c8a 0x29c456b88068463)) (q (w 0xaac538454f832e 0x19b603281268bc7 0x1c6e2778b8315a9 0x26ca397c05d1be1) (w 0xe3c443473d80ba 0x41454e48078ba2 0x21ee6818528902b 0x24a40ac4ef1029))))) (q (q (q (q (w 0xc5c2a748a98832 0x23be3d88bea91ab 0x23ba4cfcb2f10ad 0x26b646f88ef81c6) (w 0x12340238c610a9e 0x194456984550916 0x5a4322858d0262 0x2b429184cf0a52)) (q (w 0x2b6685858d0a46 0x65c3d985630179 0x163414d85ff132a 0x300c4048ab4817b) (w 0x9a405e8a930326 0x19d402385ad0bfe 0xc5c17e848b091a 0x34e4546835d08aa))) (q (q (w 0x4c432884cf0a42 0x1eca05ec29b0b1a 0x19d438d85ad01a6 0x7b4020854f062e) (w 0xa6c0988995032e 0x1c6e3228131135a 0x1a742c6817509de 0x202621f8231038a)) (q (w 0x71434e8231015a 0x5a4267871a815b 0xf3c2c685290a46 0x122c22688e08e37) (w 0x1a74056871b0822 0x178a056c231038a 0x26546928b911042 0x13bc47745e38d96)))) (q (q (q (w 0x14ac0b485e311be 0x4c43288ad30e4e 0x342c34e84f709f6 0x8c40e2858d015a) (w 0x1c6e2d886ca815b 0x2b6118858d015a 0x23864ca82631041 0x29ea056c8090159)) (q (w 0x202627781050666 0x1c646968b1f1645 0x37c42d680470212 0x2d4c33a848b091a) (w 0x2b4c05e831708aa 0x149c2948a8d099e 0xa6c2c681310ca2 0xd2c6e68c3c817b))) (q (q (w 0x37b40df8c5b0c5e 0x1e5417d87a1132a 0x5a40b784190126 0x1634098829b017a) (w 0x19e41188d0b015a 0x2f60e2869d0c8a 0x5a40b788a90f41 0x1a7421c88070a52)) (q (w 0x10fc38d48a9838a 0x163445480bd0e37 0x1e5205ec0ad0462 0x1c9c0bb881511c2) (w 0x16cc5c048158ee2 0x1bfc4708b1f064e 0x35ac37c87270e26 0x2d4c17e84f709f6)))))) (q (q (q (q (q (w 0x2a341ae852b102a 0x2b46698ad30536 0x16340e2869d0c8a 0x13dc1188d0b09f6) (w 0x1bfe3288131017a 0x147c2f184190f29 0x1c9c37f816902de 0x8c468580ad0b1a)) (q (w 0x13dc27d81c50d3a 0x8c42c6871b017a 0x2f627e887a815b 0x1c1c3fc831f0dd9) (w 0x210c0bb833f0832 0x17fc13482fd0cf2 0xd7418b8ad50b5a 0x334c3c1829b151a))) (q (q (w 0x1a741188d130c8a 0x2b60568bdb038a 0x122c24680471b1d 0x106607c84808463) (w 0x25c1e345e3895a 0xdf46ee8591031e 0x1bfe1388a4a812f 0x1c6e22484470e41)) (q (w 0xdf425684ef0831 0x1dda40ac0ad0833 0x110c40a8793054a 0x29b403042a58a52) (w 0x7ac0f3801f047a 0xe3404b87a10ac6 0x17463e802880c3 0x1a941b88241047a)))) (q (q (q (w 0xcfc38387110dda 0x17fc13480610212 0x123424585ad008e 0xc5c17e84550cea) (w 0x342c546835d1a72 0x19e432282a50536 0x10dc22184390d3a 0x149c2948d33099e)) (q (w 0x14dc0e281310ca2 0x2462014c815015a 0x263c6e78721013a 0x334c3bb817709ea) (w 0x2b424189bf0c8a 0x1c2c19f40618052 0xbf46328a97042a 0xc5c32288bf087e))) (q (q (w 0x342c546869d06ba 0x13ec27b80610536 0x714328802909fa 0x35ba014c0ad0a6e) (w 0x25cc651406186fa 0x339435f861908b6 0x373c32284ef0f22 0x2b840ea8892812f)) (q (w 0x414078876d05f6 0x1a7432280970206 0x20543c8877109de 0x5c40b780ad038a) (w 0xbd432140298052 0x18a41688ce4812f 0x116c00983648483 0x338c333824108ba))))) (q (q (q (q (w 0x24c4a08551181a 0x1914299862b1bba 0x160c34e8cf706fa 0x15ec05681c5102a) (w 0x32a2014c0291a1e 0x12b463d40ad8b9e 0x165c1e6424185ee 0xa961be84ad0106)) (q (w 0x3272168c6231281 0x5d4120437182ea 0xfe456942418052 0x35435843cd8bfa) (w 0x111c5ff456381b6 0xf361e6852a8e17 0x6fc2b08bc10e59 0x1efc1548d448ac3))) (q (q (w 0x72c2fa82950e5a 0x77c18b832d06be 0x165c1be83c68e23 0xd7c1608c02902b) (w 0x318a160c5f50bde 0x184c15482c11026 0xe3440a879f0a5e 0x34e422a84b70916)) (q (w 0x334c21c87710102 0xa409886510c8a 0xafc04987a10f46 0x14a421b8d330482) (w 0x173c2e448138a4e 0x204c3d4887b1982 0xafc04987a11a66 0x1db22e4c2410f46)))) (q (q (q (w 0x23f4014481381e6 0x172612085c90f2a 0x21ee30684850ac9 0x17f46928d0d0f99) (w 0x98c1ae48a98a56 0x2a5c37581c70512 0x2b642a848a99152 0x20542cb837d086e)) (q (w 0x27c42b3879f0a5a 0x77c1c683911152 0x238627b84fb0f46 0x123c2b580451151) (w 0x1dc4040887b11c2 0x77c04987a119a6 0x13dc27d87a30052 0x13d43228c670b9a))) (q (q (w 0x9042e484fd0f52 0x102c4678812808b 0xd2c02282f314c6 0x19442e484fd0f52) (w 0x1db2022c2410052 0x14e4045810310f2 0x143c28b8ca30892 0x19143c88dab11e6)) (q (w 0xa4040834b0c5e 0x1140b8877102d2 0x7e2205c2410126 0x1ea434e891506a6) (w 0x13bc04987a10816 0x371a0fcc241008a 0x13d427e87a90c8a 0x5a447e809303f2)))))))) (q (q (q (q (q (q (q (w 0x1161208029008a 0x115c0fcc0db1a85 0xe44246811b023e 0x2c6c69c440b8922) (w 0x34e229cc60d08aa 0x19a2e4c48b08aa 0xb043094067839e 0x1d52160c52f0f7e)) (q (w 0x5dc3888d8500ce 0x14d44e087830f8a 0x19e1a5862f0c8a 0x20403d88f30031) (w 0xb04033881500de 0xd2c69c84b70ac2 0x4c4328838d090e 0x334c26784370052))) (q (q (w 0x42408584390c8a 0x10e469985c9008a 0x14a42938cd30816 0x4c401481df008a) (w 0x1582033c6450ca2 0x15942b3834b090e 0x19c2d1859f0b42 0xa40ef8cd30816)) (q (w 0x191402282410126 0x7402180e680cf 0x47c08d848d0922 0x14c45048c4c81cf) (w 0x36ac67d8517065a 0x34cc69c81770962 0x1ec429384cf086e 0x20429484390c5e)))) (q (q (q (w 0xd2c3228cd30ef2 0xb0632881310ffa 0x183422a821b0fb9 0xb0440a838d0916) (w 0x10e43bc808101ce 0x191403387fd19a6 0x24c01481df0262 0x14a421b8d330482)) (q (w 0x67c71e4067808a 0x2543b340e79366 0x1afc46c8d85028a 0x2040bb8cfb065a) (w 0x27943ec878d11e6 0x110c34e8d39096e 0x4c4328853910ba 0x14a421b8d330052))) (q (q (w 0x19c4cf8527099e 0x51404a817e80cf 0x2b844798a091b0a 0x33ec1c6832d0d7e) (w 0x34e422a81770916 0x10e422187850102 0xa409886510c8a 0x133c29484371a66)) (q (w 0x19c3e4884b0a4e 0x21420a2c2410126 0x19c3fd81450706 0x19e1208093008a) (w 0x37c400f87970fb9 0x51608d81210912 0x86e27b84fb15a5 0xb0627b84fb0799))))) (q (q (q (q (w 0x20ea0a2c6eb0289 0x5160a280db01aa 0x51427b8a970581 0x19c634814590f6) (w 0x4c401481df008a 0x1c9c5b543838ca2 0x46a205c43f0bea 0xe44156811f03f2)) (q (w 0x21ec2b28df90912 0x334c1c1859f0b42 0x19c01481df0c8a 0x72c50541f9808a) (w 0x165c670878d0707 0x18144248281053e 0x86c1fa83f91646 0x17343ec852b099e))) (q (q (w 0x77c42b8651028a 0x174c20584fd0262 0x19440fc8857028a 0x13f401481df0262) (w 0x11403384f709f6 0xcb45708a08828b 0x13bc0bb8cfb016e 0xb040fcc4370102)) (q (w 0x17346598cd30ef2 0x18bc1a586450d36 0x51440187fd0f62 0x24c01481310ca2) (w 0x19c27e84f50482 0x1e140fc83cc828b 0x1a6c2e68cb319a6 0x2144317834b0c8a)))) (q (q (q (w 0x13dc0a2884b0f92 0x19c27a84fd09f6 0xa409886510126 0x19e01488fd0482) (w 0x150c0c7836911fd 0x14bc33a85ad1806 0x7e62cb892a828b 0x86e00f80210a91)) (q (w 0x116022816f00cd 0x1edc1be8e2b0791 0x19e46584ad0106 0x9060228c1706e1) (w 0x19e6ee818700cd 0x1154654855d1275 0xf362c187a08583 0xeac00982d116f9))) (q (q (w 0xa9457d83c9084a 0xf341be84ad0106 0x2b4a152c57b1132 0xbc2168c5271a66) (w 0x189430b8e2703e2 0x19d40698c988757 0x7e2205c61d1a62 0x34c2244c187031a)) (q (w 0x6c40fc84ef0206 0xa4022889906fa 0x189c6d182cc8963 0xd0c39644b78552) (w 0x187c59e82f08a6b 0x38dc33945398c32 0x3394069873b062e 0x12dc0b784890a72)))))) (q (q (q (q (q (w 0x12dc29a869d0a73 0x12240fc818f03e2 0xdf43348baf09de 0xa424182a50af6) (w 0x12de02288990b86 0x73c17888bd0419 0x3c4090836700aa 0x18942a58d3101a6)) (q (w 0x72c29c45358c2e 0x122435c869d11ae 0x7e40c784b70b86 0x5bc25884ef0a6a) (w 0xa941be8669175e 0x11444c857b0906 0x63c20542a58052 0x13bc15285510ab2))) (q (q (w 0x22641be8669175e 0xa96022857b0052 0x3594105826d11d1 0xacc6498c2105e6) (w 0x305c120809305e6 0xa940e880450af6 0x6bc04942418052 0x904033cddd00ce)) (q (w 0xa4022857b054a 0x19ac4cc8bc88053 0xacc17a80ff18e2 0x63c30f8a10808b) (w 0x4142978ac7028a 0x1cd42d284448483 0x16c439386fb1b4a 0x9b62ff86030b66)))) (q (q (q (w 0x1602152c0290fc5 0x20d40cb8a73199e 0x102c02287f68817 0x1a7432282a5095a) (w 0x1e7427781c50052 0x183c1f440458052 0x1e7420c80448817 0x235433a40458052)) (q (w 0x1fdc58285ad0b62 0xccc1204419906a 0x19146f681310832 0x160c15288350d3a) (w 0x90627781c50052 0x353420cc45b1321 0x5ac3c089731b9e 0x1f0418b832d06be))) (q (q (w 0x25cc13c44898c8a 0x18bc32287c115c2 0x17fc2e68b3504f3 0x19d42d685c10b86) (w 0xa43e0862f0912 0x71434e86450536 0x11412084ef0b06 0x1160148837054a)) (q (w 0x184c37182ad0d49 0x9061f4867b038e 0xa9601487c106e1 0x1db2244c0290f3a) (w 0xa545f64107820e 0xe446a38b910963 0x1f5c40389f11952 0x12de19e833b0b9e))))) (q (q (q (q (w 0x1dbc47d80f3125d 0x1f041798a63119e 0x1f0c0848d3a8a6b 0x268448d85db1ac6) (w 0x30a229cc6851662 0x14e64d0853901b6 0x1f0429a8347184d 0x14e659785388a6b)) (q (w 0xb5e22b810905ad 0x27c444383911a79 0x11541838ac88abb 0x1a9c384872b067e) (w 0xe442484007800e 0xfb400345618216 0x145c28782d71a9a 0x18bc19c88390d0e))) (q (q (w 0x115c65c4007907e 0x1606161855c85af 0x14bc1f4883f000e 0x39c06d8e38800f) (w 0x158416b80070b93 0x20e429783e9100e 0xab406a8206800f 0x81c2e4855c840f)) (q (w 0x221c1c881c70dd2 0x81e29783e913e2 0x26a434d84f5000d 0x20e431782070b9a) (w 0x1e19c883f0c8a 0x13bc19981050289 0x19140ef80070fee 0xcb2003c029107e)))) (q (q (q (w 0xa040b486dd0706 0x381c1ab835901a6 0x157435685cd1042 0x1f0441c81df05ae) (w 0x8820a2c5a50f02 0x184c1658301097a 0xab406a80c51ac6 0x13d42c084570212)) (q (w 0x14bc0ef8651028a 0x31641f86451072 0xdb439c844518c1 0x36c2a38e070e92) (w 0x14bc062819f01ce 0x20fc32288071072 0x13d416140c58b4a 0x1400085610aba))) (q (q (w 0x20fc32281df018a 0xcb461985fe818b 0x31412d82890ba6 0x20fc32287c109de) (w 0x14d43fb40c58052 0x1140148007018a 0x20d2003c8990912 0x1e00380c58052)) (q (w 0xe440cf84850481 0x1f5c4f88b01165e 0x51629785cf096e 0x358c1368b111a8d) (w 0x2d841c8860b0b46 0x173c3eb887513e2 0x51429c85030a02 0x37520a2c1df0052))))))) (q (q (q (q (q (q (w 0xce425b87fd021a 0x2c44629410d83be 0x2d841c885a304da 0x1f5c43a8ca913e2) (w 0x51408685cf100e 0x11406281df0052 0x1e2448899000e 0x165c2a883ab0ab1)) (q (w 0x9e44c78d4c818b 0x2b8406289730b82 0x1914317837d0696 0x43601484ef0f82) (w 0x10dc3c080811c5d 0x173c5f685fd053e 0x33841a380c50b5a 0x43441f837d0b2e))) (q (q (w 0x160c01487c109de 0x4361558216818b 0xa5418f81c117d9 0x1140628006828b) (w 0x1e02003c029106e 0x2cac0bb818f14de 0xa943ce80931012 0x11601480070fc6)) (q (w 0x31600382a50125 0xa4688804511fa 0x18642ca8ce6808b 0x101433a41c18c46) (w 0x85e0ed82f0840f 0x32b2032c0651761 0xd9450b8d4d0742 0x88630c845d08b6)))) (q (q (q (w 0x1e04110810519c9 0x388c3ce866714de 0x61c01481c50fc6 0x15444a08067031e) (w 0x6e4299859106fa 0x1140038ddd018a 0x10b42f54007854a 0x129413b856f0053)) (q (w 0x1a5434b861f1bd2 0x16542ba40458c5e 0x7cc3f44067873a 0x20b442588431a16) (w 0xe74040886c818b 0x2b7c21b84430f0e 0x1fa45af83691072 0x212c062882d1a16))) (q (q (w 0x7142c480c4838b 0x7162c38564818b 0x71a110c4d90cbd 0xe4c39286eb1a16) (w 0x160c2b285670092 0x16842cf821d07aa 0x5c44e740c5818a 0x876496846c838f)) (q (w 0x17fa120c5ad178d 0x482136c5af0b16 0x6343144279807e 0x14417842a58316) (w 0x1fcc09887f480a3 0x1c098875e8603 0xe0e452868086db 0x19bc1d5c6151541))))) (q (q (q (q (w 0x1066273841887ab 0x325a22dc37d1175 0x46a242c5df0746 0x1bc200ec11f003a) (w 0x17b2244cb09161a 0xfc58b44b78d1e 0x12f65e2811b0242 0x19dc33a86450d39)) (q (w 0x1554016820c8a6b 0xc946e8402d8362 0x151e11e81e68a73 0x2aac69984d307b1) (w 0xcfc31c8b4109fa 0x5bc37b86ed0e0e 0xfc0108a7e867f 0x46c090847108da))) (q (q (w 0x10402185688abb 0x3422b7c7c3023e 0x126a2c0c4610576 0x16fa2d0c61b0c4e) (w 0x2a7a2e4c6f70eb6 0x237c16d4615887e 0x1562333c2bf062e 0xb2c0c7860b0482)) (q (w 0x2efa120c321059e 0x7441078c8f00ee 0x2062334c8a305ee 0xb3a335c131000e) (w 0x22c406986231b1a 0x197426785ad00c2 0x15d2030c37d0cbe 0xe74347c189031a)))) (q (q (q (w 0x14c236ec7bd0c62 0xc02374c5110a16 0x1bc2180c7f5000e 0x385411b83930e3e) (w 0x2882384cc0317da 0xd5a388c18d0312 0xbd448f47358642 0x1e1e17b891e8e77)) (q (w 0xb7a3cbc4590549 0xc5c19087b111be 0x1412404c1870316 0xa6c13648139116) (w 0x16543aa8753102b 0x4400680150b22 0x10dc63687ac9097 0x17fc2fe83690536))) (q (q (w 0x37743aa85af130e 0x27c3af8809095a 0x3400a884b0dba 0x241a425c1870022) (w 0x15ec687887585ee 0x1da2425c7c91096 0x4400a800d04ce 0x3400a836d10f7)) (q (w 0x10c424e488b8022 0xe7444585ed1147 0x1f541b687690956 0x5411585cd1096) (w 0x212e3e48011001a 0x1d52388c39d0e21 0x20246ee888b9402 0x1f240c3809f0ebe)))))) (q (q (q (q (q (w 0x441b687d50c72 0x36b42bd800d002a 0x1c443de818d0312 0x133c33148a98f92) (w 0x1ec43d788b18902 0x1d7c4048c050b5e 0xed404f87550ea6 0x15ec2c885950762)) (q (w 0x1d9c31585730af2 0x1ef41b687d51152 0x6243e4884b0e22 0x440068015031a) (w 0x182c030888a8763 0x34c07f877b0596 0x186008800d002a 0x62c388c2f518e1))) (q (q (w 0x3624331484b830e 0x1fc43aa85af17b2 0x12b4030884b0ef6 0x15ec04f875f1012) (w 0x541b687d5030e 0x1dea030c011001a 0x197c305884b14e2 0x120404184cf0ea6)) (q (w 0x2024256848313fe 0x61c495875508ca 0x1f541d8855b031a 0x3400a801106da) (w 0x65c43a87ac8fe3 0xda42d78b229097 0x24ac3aa8b3b0fe2 0xec42ad818d030e)))) (q (q (q (w 0x3400a836d0faa 0x1ee23f8c0610022 0x1fc61d887f11a36 0x20c483812513fd) (w 0x23442c383690f5a 0x120c2ad8011013e 0x212c167412581a6 0x1ebc495877b0eaa)) (q (w 0x34c092875f1012 0x6340c380610fe2 0x541b687d50762 0x1863c88011001a) (w 0x4961b485411161 0x3400a839711c9 0x144c1f547af8022 0x1e4439d87b08fe3))) (q (q (w 0x5400680610ed2 0xc8462f473b8022 0x18d417883391013 0x1e1c3a9818b0312) (w 0x212e00a8011001a 0xde443ac5c10aad 0xfaa445c18d030e 0x222c1cb87af08be)) (q (w 0x127422f87f08f5f 0x1ebe44587af0942 0x27da454c397126d 0x2cc4342890b1ac6) (w 0xce43ec87c11342 0x1d5424e887b09ea 0xec442587d50f5e 0x62c0c482f10956))))) (q (q (q (q (w 0x4400687690c6a 0x173c0e2487b802a 0x21ec1c6834b0fb2 0x14bc3c3875307da) (w 0x212c3ea87af0eaa 0x18d417884ab0762 0x343b4818b0312 0xfaa0e2c011002a)) (q (w 0x12ac45481c518b2 0x5400687690c6a 0xc845f841c58022 0x10bc2198cd68763) (w 0x71439d442f8c5a 0x11b2030c79100c2 0x14343f841c588a6 0x1e1e5db87b08e77))) (q (q (w 0x1f545438c89062e 0x5404f836d0ebe 0x61c008800d0316 0x61c4e947918672) (w 0x8942a985cb031a 0x1e1a3d7c18d030e 0xc5c26d86d11b06 0x61c0c5865d0cb6)) (q (w 0x18d424d47878f9e 0x129c50c83970e76 0x341b6876908b2 0x1e5a24dc011002a) (w 0x126c1f586470c6a 0x341b687691432 0x1da224dc011002a 0x54006836d127e)))) (q (q (q (w 0x1f3c5d5473b8022 0x2e440b78b1a8f2f 0x18fc03087cf0e12 0x12448a83e90c82) (w 0x173c33f86070aca 0x321a384c58317de 0x1c7c392872b0b7a 0x222c1f5840f0726)) (q (w 0x159402487090f8a 0x2fbc30386090c7e 0x441b687cf0cfe 0x160c030800d002a) (w 0x34a2384c73b0b9e 0x64221816d152a 0x222c1f583971496 0x4400680150f8a))) (q (q (w 0x1243cb47f18ca2 0x1fc43eb861513e2 0x1c2427a84f909fe 0x1f642f485cf0e76) (w 0x341b687690456 0x1842ad8011002a 0x16f425c45e98b06 0xe4c38e87250df6)) (q (w 0x18544f88049082e 0x1c2603087cf110e 0x34c06f8b370f61 0x34a239dc1870316) (w 0x11b425c851b09ae 0x117c1f5840f0e76 0x1f1444582a5089a 0x343b486510e12))))))))) (q (q (q (q (q (q (q (q (w 0x1c260308011002a 0x34a452a85211bb5 0x11bc1f584d7081e 0xa94226845f08da) (w 0x19443e785371116 0x1da4316858300c2 0x4400a800d06da 0x15921f5c5e90c8a)) (q (w 0xfaa3cbc5671776 0x1e5c29787c50e76 0x2a543e7872b0e3e 0x1840b785290872) (w 0x17a431686450e12 0x441b685830ed2 0x149c268800d002a 0x191431685830e12))) (q (q (w 0x1da403085e902de 0x4400a800d06da 0x18c29b802e87d7 0x334c237802114aa) (w 0x191431682a5089a 0x48408d803f09a2 0x1cec2ae8aed0d7a 0x1842f4816f152a)) (q (w 0x54006836d0ed2 0x17443e785830022 0x101c4fd42a587d6 0x174c0308a1d1042) (w 0x1dec3e785d10e4e 0x1cec2ae84d1054a 0x5bc54a83eb0ba2 0x5400687cf00c2)))) (q (q (q (w 0x248409042a58022 0xbc3bd816f132a 0x16543a987cf0e76 0xdb436e85910eaa) (w 0x3400a82a50f92 0x126c3dc80610022 0x136c37b8b1c854b 0x943318db309b2)) (q (w 0xd7c4c3825f052a 0x1843e7816f150e 0xa943ea85af0b12 0x61c0c587b10b52) (w 0x35ac24643eb81a6 0x1c4c3de8df1091b 0x12041b984a70e32 0x133c26d83690c1a))) (q (q (w 0x1f3c53e85490a8a 0x4400a800d0ebe 0x1c4c085848c8937 0x2ccc25383730f7a) (w 0x198c092860909b6 0x126c16389871402 0x37c06d80d50ebe 0x1f3c2c485af07d6)) (q (w 0x5400682a50faa 0x49603080d30022 0xf641f5c4d31731 0x3394226885d1076) (w 0x16b42e583ed0812 0xdf43de876b0aae 0x3543af8ccb1bba 0x5411280df01b6))))) (q (q (q (q (w 0x6340c38011001a 0x123606987d50f9e 0x1f6430c87911b89 0x18dc31c85eb19ca) (w 0x172c32e83db0812 0xdf43de85570b5a 0x8ac0c682251996 0x1ebc2c8857b0faa)) (q (w 0x61c0c582df062e 0x1364329898a8457 0xb7c18b822b0f72 0x4943e2848d0f62) (w 0x61c0c580d300c2 0x49615287d5031a 0x18241b487b50cb5 0x61c26c846d08e2))) (q (q (w 0x414115448d831a 0xa943ea848d0ebe 0x4940088015001a 0x182c32b82ca8457) (w 0x10e41438786891b 0xc4c4fd85fd0bfe 0x360c42284d3091a 0x155c2d685cb07da)) (q (w 0xdf43b587530af6 0x8946ee81f91256 0xa943ea818d030e 0x34115877b024a) (w 0x14620c6c011002a 0x1c4c3a985230e7e 0xdd42bd85970872 0xda4013855914aa)))) (q (q (q (w 0x1aa4236847108a2 0x2a1418e87cf030e 0x13644c285b50b5a 0x8ac3bd818d0f72) (w 0x5400681250f8a 0x18415287d50022 0x63626c8984830f 0xc6c1918269067d)) (q (w 0xa6c546835d04da 0x33c43d8802f02de 0x18429b87cf0ea6 0x1f5409281870b5e) (w 0x4400a800d054a 0xb9c52287d8844b 0x2f94179876b1222 0x624008800d002a))) (q (q (w 0x1dec19c8c888457 0x4243b4822b1652 0xfc10d8c1d1a86 0x62c0b7811b0242) (w 0x16242d780610312 0xa943ea8125030e 0x77c0088015001a 0x2764614400d844a)) (q (w 0x343e04011833e 0x11542808916801b 0x37c06a84df0d5a 0x472092c74101b6) (w 0x38c433b41878082 0x12ac651418b9aae 0xf9c2508d4d02de 0xd941ee83e106c6)))))) (q (q (q (q (q (w 0x1292112c635001a 0x129c250422b8a2a 0xa96006836506c6 0x341b283630455) (w 0x17346ba422b8c5a 0xd9c48a86850ed6 0xa6c3a9800d06c6 0xd8c65f448d86ba)) (q (w 0x126e31a800d06ca 0x27245f68ae90ed5 0x38ec3bd82430566 0x1c9c11a82951982) (w 0x1d9421c84cf0da2 0x2a5429485271576 0x1a74152875f16ca 0x123419e833b1a9a))) (q (q (w 0xf841f387510936 0x1d9c112800d07ba 0x11aa112c6350456 0x8ae1fb87970c1a) (w 0xa9606b80dd0d59 0x15d42b882770bd9 0x126e31c89ae891b 0x1526395871f0f2d)) (q (w 0x15ec2c48775169d 0x1d7c18a8c128b53 0x29f40698a068bd3 0x1d542d7819719e2) (w 0x163c04f875f0bd2 0x8945b8836506c2 0x341f383dd07c2 0x17ae1b687648bd3)))) (q (q (q (w 0xdb43b284ad0bd1 0x2dc42c7809f0ebe 0xf9c1ee83e1044a 0x16bc67845e9801a) (w 0xd941b084788ca7 0x2dc42c7809f0ebe 0xf9c1ee83e1044a 0x21143b24657801a)) (q (w 0xf841128b7106da 0x1aa600683e707ba 0x155c0c78321059d 0x194c5a786a90b5a) (w 0xdb43b2836701a6 0x2dc432b84cf06c2 0xf9c1ee83e1044a 0x65c53e46a9801a))) (q (q (w 0x1aa460987550b5e 0x1d941b28657099e 0x2dc404f875f06da 0xf9c1ee83e1044a) (w 0x1daa32bc58f001a 0x1a9c2c886f1014e 0x36c06a87150eea 0xb343038609169e)) (q (w 0x2afc32d8a7d1962 0xd843a88367099e 0x163c6c185e90eda 0x8945b8836d0eca) (w 0x341f383dd07c2 0x183438a8afc8d53 0x29f42a283f501aa 0x33943aa8a050ca6))))) (q (q (q (q (w 0xdb43b283650d52 0x8945b8809f0ebe 0xf9c2f4876d0b1e 0x1aa600683dd07c2) (w 0x92c6c889970031 0xef41e085cb0f56 0x33944958557099e 0xd9c0c78197169e)) (q (w 0x35341b6836506c2 0x8945b8809f0ebe 0x341f383dd07c2 0x195c2f4876d0b1e) (w 0xef41e089968dbb 0x1dd40dd824f048a 0x16b42d78b4f0aae 0x1b7453786a90032))) (q (q (w 0x77c15f836106ce 0x8945b8836d0eca 0x195c2f4876d0b1e 0x341ee83e107ce) (w 0x22412289968377 0x265a127cb5b0aae 0x93c2e587ab0496 0x2d3c3ba83bd0782)) (q (w 0x11dc61b86530032 0x1db432b81bb01a6 0x27c3b2875f0bd2 0x77c6a6836d0b1e) (w 0x2dc41b2836106ce 0xf741f083e7044a 0x1dd20ddc2bf001a 0xf1a127c59706da)))) (q (q (q (w 0x64225816d1326 0x98419f8c888783 0x10dc2fe8605131a 0x1d441e08081078e) (w 0x35343a9836306c2 0x1d942d785891b06 0xf841128b7106da 0xf0600683e707ba)) (q (w 0x46c2b781091a85 0x5bc23bc52f0242 0x16240088d4d0142 0x1d4c1e085950ed6) (w 0xdb43b285af0376 0xf741f0822516e2 0x1b42008c00d07ce 0xa2c14b80a189f6))) (q (q (w 0x9d4302852909a6 0x9d60b684431b22 0x98426d84d30141 0x17f4302852b0a52) (w 0x350c06a84768143 0x2c8c2b780e7194a 0x10fc436876b0a5e 0x2041b18361086e)) (q (w 0x16bc6c182750032 0x2dc42c4836d0eca 0xf841f38751044a 0x6ec3a9800d07ba) (w 0x18144c680a08517 0x16246c187510516 0x2dc41b687650b5e 0xf9c1ee83e1044a))))))) (q (q (q (q (q (q (w 0x6744ab40a1801a 0x282145c313064a 0x12b46a6876d02de 0x341ee83e107ce) (w 0x4400c40a188ca 0x360c3a88d4d04ea 0xf841128b710b5e 0x162400683e707ba)) (q (w 0xf24040844a8023 0x443aa42758786 0x1d9407c876d0b2e 0xd8c1b0827506da) (w 0xf841f3822516e2 0x6ec3a9800d07ba 0xd941b0847d01a6 0x93c5a74011801a))) (q (q (w 0xd841b380110142 0xf841f3822516e2 0x6ec3a9800d07ba 0x27c2c1817e8023) (w 0x1d7c0dd875306c6 0xf9c112801116e2 0x4600683e107ba 0x22d2050c4cf16b1)) (q (w 0x16bc53e8663031e 0x2843ba817f8eaa 0x16a404f875f06ca 0xd9c1b080110ef6) (w 0x8945b8836d0eca 0x341ee83e107ce 0x6ec2cb817e8377 0x1d7c3b283650142)))) (q (q (q (w 0xd841b685a9013e 0xf841128b7106ce 0x1dec00683e707ba 0x41423e417f8022) (w 0x27c3af836506c2 0xcfc64886968377 0x37643b384f50672 0x2aac58685271612)) (q (w 0x1db434f829b02de 0x2dc43a884ad1a9a 0xf741f083e7044a 0x19440bf8753001a) (w 0x1d7c008877b0376 0xf841128b71013e 0x164400683e707ba 0xd9c32883610eea))) (q (q (w 0x312a0ddc00d07ba 0x18dc3b3824f8566 0x1d542d789af12b6 0x341b283670376) (w 0x1d7a0ddc0110ef6 0xd840dd809f0142 0xf9c1128b7106ca 0x1dec00683dd07c2)) (q (w 0x8945b885eb0022 0x341ee83e107ce 0x460bf87530b1e 0x1dd20bfc449078d) (w 0x9d61e181bb99d6 0xa5e28c85d5113d 0x81e30e8403040d 0xd9e07580fb0ed1))))) (q (q (q (q (w 0x1a921b6c0ff05b5 0xfa45dc43c181aa 0x1a443c43c38a5e 0x11de4dd8a7087cf) (w 0x14aa2d4c3c30da1 0x1c4c1b945e989b6 0x2de407887668bd7 0x332c01a84a708b2)) (q (w 0x10ac13e4657904a 0x11645d684a1097e 0x10b4451442b8c62 0x13b4273800e8d53) (w 0x214466489048dbb 0x212422c818f113a 0x56405c470986d2 0x129c38441598166))) (q (q (w 0x216a384c8250cae 0x11e426784ef197a 0x1c245338459031e 0x129c41286571092) (w 0x8ec1af4657904a 0x14cc40747098486 0xe8403483c68e77 0x105c2598d048e7f)) (q (w 0x5bc0898877091e 0x1c2d7885a891f 0x1d4632b8833104a 0x2dd23aacdd9107d) (w 0x1d54182875f84c6 0xc160c7885703ce 0x216c4b2858f0536 0x195c4198825000e)))) (q (q (q (w 0x1844247476b8c16 0x1e1e12f8b74891f 0x123c384835f06b2 0xaac16783d707f2) (w 0x1fbc0d788030642 0x215c3a888490ed6 0x2094003885b031e 0x37d2247c6571066)) (q (w 0xd5437886ef0212 0x33fc18247518506 0x41464187ef0ea2 0xc5c191831b1006) (w 0x182c247865d178e 0x2094003885b10ae 0x1d52182c6571066 0x63c42b81e70ebe))) (q (q (w 0x4146418cff0fde 0x200c18b83230636 0x216c0c783051892 0x209432b8833000e) (w 0xbcc6618974891f 0xd7c0b7883e8cbb 0x1f6432e448f891e 0xa6c3f7465d8566)) (q (w 0x3124401865d091e 0x1c42d818f060a 0xc1632b8833104a 0x33d43db806d0ecd) (w 0x1543f7829903da 0xac03f878d0106 0x12b446e448f831e 0xc143d4848f01f2)))))) (q (q (q (q (q (w 0xc2c0aa4305904a 0x181c32a430b829a 0x13241358052891f 0xb3a029c0951252) (w 0x14aa135c239046e 0x1dea264c4d910d2 0xe5c007465580da 0xaf44bc4657947a)) (q (w 0x18c439880670ef6 0x2ebc2998d1903a6 0x19e2bd8a651a2e 0x12fc21383fd0a61) (w 0xaf622d87f883a7 0x4a222dc3f51abd 0x13a4298465d81ea 0x1bec5c389308ea3))) (q (q (w 0xbc23aac71d0e3e 0x15940df838d1206 0x2c6c2a4476b8ace 0x195c2504549952a) (w 0x116450c8ae50a1a 0x1eae1c688868f23 0x1ebe1be852d0aa1 0x1ed62528623129d)) (q (w 0x16cc5f682371805 0x13602683648f73 0x1fea3dec0e90021 0x1f161c6839d0fae) (w 0x1e5a3e4c4391399 0xc443c747558eaa 0x1f3e28a88028f1f 0x18a23ebc1350295)))) (q (q (q (w 0x326064849f098e 0x32423d842b08f9 0x326299863108b2 0x322215c0f108fd) (w 0xea43e3400b8016 0x1dec2738c068193 0x11643d8800b0192 0x32627684788017)) (q (w 0x1164005853104fa 0x2c1d18b9e8017 0x2e253863108b2 0x129213ec6e910fd) (w 0x27c3f944c78c6a 0x12ac24e47c78fea 0x7e23ecc16d0f2a 0x1f6468347f18362))) (q (q (w 0x10dc22387f70ef2 0x1096212830103a6 0x1d42425c4cf12d1 0x1fda212c3fd084a) (w 0x5bc3ca47519096 0x212e3fb87518ea2 0x219242ec4ab1aa5 0x2eba2d5c48b0b56)) (q (w 0x10dc5e687f50306 0x130442587f7099e 0x21de21283fd09e6 0x12ac5e1839d175d) (w 0x10941fe84f31096 0x156243dc8771006 0x34c1b4814b188a 0x11b423580890356))))) (q (q (q (q (w 0x2714348827b1266 0x29940bd862b0d3e 0x113c2258d17175e 0x21dc401887b0fea) (w 0xf8c26184c51096 0x74c26787b109e6 0x1fcc2bd842507fa 0xdf429987748987)) (q (w 0x130c5d7857b14ca 0x1fe2261c42507fa 0x256c2d685510b5e 0x9f462a88030c2e) (w 0xeb41d984c10956 0x74c26787b10cae 0x1274212880107fa 0x1a6a0e9c1d30956))) (q (q (w 0x74c3a843ad8e02 0x111c29841d38fee 0x10dc49e87790832 0x1fd404f87f307fa) (w 0x1fdc26784c303a6 0x200c5e687f68767 0x10dc0e987f50766 0x16bc15e41d3899e)) (q (w 0x173c2af42bd8b5a 0x109629788c28767 0x14c2260c4f50939 0xc02261c50d0a26) (w 0x14b470d406780ce 0x1134263455f8c1a 0x17346f98a5e8e03 0x2a5455d8d288ea3)))) (q (q (q (w 0x19c22184c30fb2 0x194418087510a6e 0x212e24e83008fb3 0x4cc4e3862501a1) (w 0x1a40088c15058a 0xeee1dd80750102 0x21de2358d9908d9 0x181c19c86350ed5)) (q (w 0x19c18089e50d0a 0xc0408a842290f7 0x183428d88769117 0x19fc54a85491a52) (w 0x2aec2a486071682 0xeec055846a90ef 0x1de446b8177099e 0x10a421987d90e02))) (q (q (w 0x250413b840f0a26 0x14cc2c88575091a 0x1fec318839d1be6 0x1ff433c869d10ee) (w 0x19c29b84830f62 0x1fcc255879502de 0x194418087f7094e 0xeee26585308157)) (q (w 0x14cc2c885df1282 0x1c06180839d1be6 0x12921ddc3bb0601 0xcc1b247d98c4e) (w 0x7ec0e780b30aaa 0x233417d81f503e2 0x772019ccb30d12 0x10d411187310132)))))))) (q (q (q (q (q (w 0x1ed204cc645166a 0x29441a184cf0b86 0x26413b80331ad2 0x18b43ec862908c2) (w 0xe341dd84470c8a 0x6fc2b3856b0c1a 0x1de425387f30f62 0x12ac3fb864519a6)) (q (w 0x1ba438087fb00ce 0x2ac40183011282 0xbec39883428067 0x1294313890d1652) (w 0x1ba431684ab0f62 0x2ac40183011282 0xb43ed40998066 0x334140829b11ca))) (q (q (w 0x157c2d684cd0bfe 0x15945d285510c52 0xe7c1d784930cae 0xcc04c838d072e) (w 0x1fcc3d889410dd2 0xc043168067094e 0x200c38087fb0c8a 0x1454263402d8156)) (q (w 0x188c2968565071a 0x1c043fd80670602 0x1b7a019c0ab1006 0x1c242ab85c9031e) (w 0x17fc1ae82fd0b5a 0xee43ed829b151a 0x1fec019802d0b2e 0x1ff405588030e02)))) (q (q (q (w 0x5bc0338a950a6e 0x129c3f984ab0f2a 0xb632883010fee 0x14a4019c4d11399) (w 0xce46ec85f51346 0x1de46e786e90d36 0x18b432285d119a6 0x1d446f988030ff6)) (q (w 0x5bc54a802d0b9a 0x12ac3fb87f30f2a 0xc0424187fd094e 0x2a54019402d80ce) (w 0x195c24e40338a56 0x1de428a893f1b9e 0x191401687b119a6 0xc043a888030fee))) (q (q (w 0x24408a409980ce 0xb418084590846 0x13a46e785308157 0x19c3228cd30ef2) (w 0x24601683010122 0x132066cdcf0ef1 0x1ba432b83c500ea 0x11842358369019a)) (q (w 0x74c2748091089a 0xb418087b1099e 0x191466987790fe6 0x2642026c0670156) (w 0x1343d8865708be 0xb4374884b0602 0x334c3bc8dcf0602 0x1363fb80670c8a))))) (q (q (q (w 0x14cc2c882770ae9 0x179c2f68631073a 0x164443d87fa8123 0x13044a587791b92) (w 0x200c04c802d0602 0x147c4f240ab809a 0x21dc1a986030c0e 0x1fec3f987a50aca)) (q (w 0xe341cb839d1116 0x19c18084830ffa 0x13440180990a6e 0x191c50640cd8ca2) (w 0x1de422384490a62 0x2ac4a5843703a6 0xb403383010982 0x334026869d0132))) (w 0xab8fee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16980287575),(5,8523427204580276338740),(6,163),(7,119860593524869),(8,9798992004),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,17593863946245),(20,131407076188334),(22,1139536614370213940),(23,8412530502476195242009),(24,98967322140813),(25,2555846082668395368420697145196576),(28,887308094182588581),(34,1153061707239317694),(38,1148557008569794612),(40,1107994922492248199),(41,628938224498873528224683458695),(48,1335320),(50,6493974574008512905351),(51,139100301369396),(57,8560068465856640852101),(72,1144045712361316558),(73,1139537711398584407),(75,135252078174356),(76,1139536611886620724),(79,6980034645),(80,959382182505652317),(82,990909030104408212),(83,468430992672415785),(85,1139536611886964788),(86,69825901322327),(90,7674777876553801015436),(94,572010484829118496),(95,1135026966690889852),(98,876630),(99,7342691439533838475398),(100,972894631594926276),(102,9335083935025188315188),(103,619039843447665090482360778939),(113,77078356079875580388180116),(115,31435797993665150559920133),(126,959350843269759072),(131,64381978300462753186365464),(134,3689614556259667820550),(139,55528894341140),(146,8214690355266556165292223898001429),(150,4685909891720541315093),(152,16979255381),(160,69825095983126),(162,572013781082062893),(163,37480722248671019093557292),(169,1004423675800354956),(171,1153060606586691772),(172,8228184702363708260488),(177,67102393535080832861208718),(185,9445872513899271258321),(190,53330340872217),(191,8560212596989648576648),(192,56631627399206),(193,127008023134361),(194,120960709206164),(195,175654130839355399),(197,9445872506202891190434),(198,563009333559468052),(208,8389484597),(209,10773348923201055662084),(210,10773348927599370608644),(221,9298203974172413665476),(222,8412674663849263308932),(224,127007754363015),(226,50583239294995),(227,53330340814865),(228,1324114368627269641),(233,121510062096436),(236,140200484732979),(238,1035923583082487942),(240,4058770141607484596265),(241,623991905946860888497117528197),(247,3837161480653973397512),(249,127008962699433),(251,563003285439946777),(252,1031448573777354916),(255,468429893160902701),(256,563006585048571945),(258,69827176153135),(259,1139535514053419196),(267,1108012514678292615),(268,139653480259737),(269,486445941138726917),(270,414377898989232148),(271,572024230200721468),(272,563017030140862524),(274,118207298977924),(276,2150185509078721687464053985058853),(277,54168272163194087940543309825207550029),(279,391835709247488007),(280,262474119405294048980687765580),(281,102266259734690),(288,8560320682276428357652),(295,1148555359101272245),(296,7674638260566366494760),(297,122056529264703),(307,140202229817542),(309,29140346839060),(310,563010433339228201),(314,76170886956420413217358020),(316,144128933514870791),(318,77076990962261834711072820),(322,77078245480477032680243360),(325,68726255165485),(327,68723436593188),(329,32988368936977),(331,572025879132758064),(338,1824004580007124998),(339,262473513614020486333089488900),(343,810731502253547541),(344,1148544910921973926),(350,64381941483544044360278068),(352,4685945929314459148375),(353,140204511576175),(354,626467786025566774630070681732),(360,307041169856085833996399394848),(363,51682885181459),(364,12349464742),(369,1108002618469531801),(371,12752191654),(375,382835107532316694),(380,619027450555899340452879679642),(384,139102583685172),(386,139649050722388),(389,76170444013856571874508940),(392,1108009767241474203),(393,68727664451629),(394,84122639843412),(404,103915996954786),(406,139100905914530),(415,2535563673064448446493933422608409),(416,12819243173),(417,140200551743650),(418,9445881505701604638880),(429,69827377856572),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,7896021699202881994838),(438,7859159753297432559769),(440,139102516428953),(449,4685968447862754230310),(453,70126110225840184721735812),(466,999917878962151559),(467,1459226208289464324),(469,138003206561990),(470,631424986976103888759909777562),(472,572025878663045173),(473,14905541237436584878124),(480,14499379546461262888964),(481,468430992873742368),(485,97318457409577),(486,126454038601752),(490,77380587570808037050081478),(491,563000534983155748),(492,1837526928123871308),(494,923326993851793540),(496,932334193106534532),(498,53330475032593),(499,936836693155217543),(500,468430992672546863),(501,68726725288027),(515,382838957635182617),(517,468430990323638319),(524,17114554581),(525,38387453479846891496267846),(527,3318039),(528,968383332164452484),(530,68726389776452),(533,990909030104334483),(535,9408839394920540651663),(544,828732157404700766),(557,32040076413534074370113605),(561,981902380739747986),(563,1153061707238989984),(571,4612140932571314167849),(578,9408884439714182652111),(580,14610384314611676856352),(582,76775866388575340004491462),(583,4612240018362937671741),(589,69827377799260),(590,122060287959238),(593,140202229817479),(600,69826236964909),(602,7859123705255805616180),(603,1076482920314036398),(604,52232909922324),(606,262473817100029646079260827668),(608,118761685827679),(609,1004420928095289396),(611,122060220809414),(612,563003285440143392),(613,140202431144134),(625,12839492372788973043793),(629,1139532216055480416),(643,30225949706237499448532996),(644,828760199112147046),(652,57180980633648),(658,1819524076835520565),(664,981897982156111924),(666,139104060407996),(668,562979093835259945),(669,4501496501875354517541),(670,3726688205987186515988),(671,3874271165776117669908),(675,3837197513300155637798),(676,18279035134983241956705196462479941664),(679,257522056647699677509469937670),(686,262471096758649569834780794900),(688,463922444504342535),(689,1842001386330562566),(695,31435871794176983291863047),(699,1071984270166909094),(704,118207835963539),(717,968375085693083796),(720,999917878962077875),(722,4160954385),(723,125906699329705),(724,17614380569795091880198395902717952032),(725,232759024658543935502294384661),(733,563007134804615245),(734,1842018978516606982),(735,13429788191944442740780),(738,8449626711987856973988),(739,999912929481719953),(740,307042076882518952194490089516),(741,138554371571884),(750,13503584176538181550126),(753,120960574849177),(756,563003285104599072),(757,1787975236655292420),(758,139654017433774),(768,28412966872728175315566596),(778,495453140394188877),(801,135252279730324),(807,1144052860663316666),(809,563005482315620372),(810,6641516997551970091060),(811,981902929958592674),(814,972865490711019653),(816,4612172457768235868181),(818,1031441426750316692),(819,6789217068524472270909),(820,8560329674634894262425),(821,16979329111),(822,6789122479188067098759),(837,68726725238869),(839,1108013067185733795),(843,1153061708313116862),(844,1139529467276443853),(848,69823325080296518278488088),(849,572010484829167686),(850,216055242866692),(851,218254266122244),(852,131406136795343),(853,1751958533056086060),(854,222652312633348),(855,1153060608666992819),(856,224851335888900),(857,945855437886095507),(858,114906213711913),(860,1148519071593341090),(861,3318025),(862,3350793),(863,9335043388883439091857),(864,609136323133165828765366542398),(865,999894786331918496),(866,1076486769678467232),(867,3318037),(868,12819202210),(869,59380607877161),(870,38388006936213947444461621),(871,9076838541688271585446),(872,32039854985043497118449708),(873,9335074939369866657940),(874,127006345199788),(876,3219749),(877,3252517),(878,121510330744965),(880,3350821),(882,3252519),(883,29139474219027),(884,9408843898519966613556),(885,3350823),(886,1769972931565568044),(887,1787960941393371154),(888,1783483730447679532),(889,549493036112060435),(890,1819512527466643500),(891,1842030525603495980),(892,1751958535203831884),(893,1769972933713313868),(894,69827176136751),(895,8191286722713437462673),(898,3350845),(900,7315234848),(901,932341890627543176),(902,247613700556247612757293187076),(904,959366238378950809),(905,3252549),(906,3837314625581896466439),(907,3318085),(909,981899629007347752),(911,3252551),(912,981897982156013608),(913,3318087),(915,1824016129241759820),(916,224307217989731),(917,1783483732595425356),(918,140200484683942),(919,15089828488003660734473),(921,32040076400018327283007504),(922,68723637919792),(923,14905541226987331616800),(924,3318097),(925,1044962122512515238),(926,238713322386694149),(927,8560329696077518348423),(928,3318109),(930,15435898976),(932,32040260732335680246677510),(933,3318111),(934,139102651064468),(937,756685010740740136),(938,21103725760616665366375855196484517964),(939,3285357),(940,1148517422460141730),(942,69827176046639),(943,4649056922773817229351),(945,311994441502579288907440308268),(946,1134987379439861884),(947,1143994578694602878),(948,963850593599782998),(949,609131789255621981330230534242),(950,684627416702812184),(951,80273342496864),(953,2535563673064669874986708757757996),(954,9298203974172413624516),(957,810728206269186100),(963,4649056922773817270316),(964,9076843046383383339071),(967,76776087812551869449257115),(968,9335160505567052210338),(971,98531513050719486512644174),(978,572014334193483838),(981,896276805966422117),(983,1062977070777933923),(985,3984965149811403989012),(987,125908376821907),(988,69825901404205),(989,127008022667411),(990,84122639843460),(991,60480052568102),(993,56631627014151),(994,7932996266985524076596),(995,963886880570277940),(996,311992930013231858695757504588),(997,968375086901174407),(998,1837528577726980174),(999,1004420926484234292),(1000,468412297619251205),(1001,1040457421158686884),(1003,846779545021481100),(1004,1108007568553853107),(1006,88859885128367218314510359),(1013,7231862348606625349765),(1016,1031448573777354885),(1023,84121096028212),(1026,3984965149812410720297),(1027,468430992874070095),(1028,68723637919785),(1029,262461424171356899304313880582),(1030,68916741540235554669666452),(1031,1044962122311188646),(1032,11275468849),(1033,32040076422541273759072332),(1034,68726859538473),(1040,1819512527668027438),(1047,309521885969958425393552113710),(1053,123616465476733266517180420),(1058,68726725247029),(1061,9335052419174854197300),(1062,307041169819174328701557522452),(1066,105015844151461),(1068,3837377684775725842509),(1070,122060220809369),(1071,101167217877125),(1072,135252682408117),(1073,69827377741886),(1074,51682885672982),(1075,103366442524819),(1076,68725181653069),(1077,69825297276990),(1078,8523332619641111781512),(1079,572016533283668015),(1080,88859885128368867581952006),(1081,1071984270166614182),(1082,9335083949870273822884),(1084,7674566190327542120583),(1086,95119098388615),(1087,1148539965267435730),(1088,69827377725500),(1089,846776246486589580),(1090,972894631594459269),(1091,495453140528439366),(1092,1148555905367113890),(1094,119307280056404),(1095,60480052396080),(1096,119307280056406),(1097,17114267814),(1098,17114267826),(1099,572024230133956655),(1100,15436906601),(1101,9076843046387410722982),(1103,69827377872990),(1104,572017632124526614),(1106,554003234286264358),(1107,69827377872958),(1109,743153319124181090),(1110,122060287959175),(1111,126459138875488),(1113,572024779621326918),(1115,101165338624136),(1116,990910679573176468),(1119,626473224678572532830096982048),(1120,96113661366432238636785710),(1122,959370087072440467),(1123,633902378359595182180152098990),(1124,135252279705663),(1126,140200484733106),(1128,47834460618772),(1129,572025878461669447),(1131,9445872502353861918882),(1132,77380587498732848208527522),(1133,140202229817554),(1134,118757524668552),(1135,84122639433780),(1137,101715093651496),(1139,6789217066326187851929),(1141,1108004270019068039),(1142,125354526973976),(1144,14094074003),(1145,1745043),(1146,1071984270166769830),(1147,1071984270166769833),(1148,9334881263144473247768),(1152,9297843613625530097688),(1154,468430992873914404),(1156,1153060607593250925),(1157,69825498669118),(1158,14161477798),(1159,9335052421375286984858),(1161,46733808001044),(1162,69825901346878),(1166,118209849475238),(1169,972865490711117969),(1170,162179173105668),(1171,4026736657),(1173,1044961022799683748),(1178,1148519071996018850),(1179,118761685901510),(1180,554002134774620196),(1183,16980336855),(1184,1139538264443338957),(1185,103908009967648),(1186,1076480171736342663),(1187,572025877991931983),(1188,468429892288651341),(1189,6510329873),(1190,1126026915603955899),(1192,139100570427539),(1193,3837377660034230853670),(1194,454892702644117542),(1195,67623992074276),(1196,139100570427525),(1197,69827377856604),(1198,1044953874766020741),(1199,4612176960270029504558),(1200,9408947493954839863391),(1201,68723033899040),(1202,8389607469),(1203,53332622442513),(1205,59380607868976),(1206,436871705521209361),(1207,68727664771125),(1208,563017029805252677),(1209,1148555360443424943),(1210,7859141737249454276770),(1211,103366442524836),(1213,125906430894253),(1214,553977392339886100),(1215,563000536660877337),(1216,54407860551667615931891737),(1217,68725651185684),(1219,4612172464368527114300),(1220,68725651431484),(1224,140202498285778),(1226,55528894308390),(1227,936845489248239752),(1228,828761849185280148),(1229,382835108740366361),(1230,391835709717291015),(1231,17046528094),(1232,69825297104947),(1233,53332488618009),(1234,9408965512754617868478),(1235,2576175538225075449395465706487852),(1237,8560320698775009263749),(1239,68727664844892),(1240,69826236973103),(1242,990909028627644563),(1243,815235105438089240),(1244,7674638263316085088398),(1246,9076626781235178807316),(1248,1126035161941188755),(1249,936832844864536709),(1250,9408974522152426127550),(1253,122060220833945),(1254,38085074455495893823635532),(1256,2576175541549732120287690179051581),(1258,544758907138607916221928480809),(1259,130299510718512),(1260,486445941139071012),(1261,7859069664260307075112),(1262,495453140528291910),(1263,4058752127208035393543),(1264,9445872477612233072813),(1265,7674638264415596716168),(1266,69827176489054),(1267,8117414164280642797713),(1268,631419546256333135840313393314),(1269,1108004270018969747),(1270,118761685827731),(1271,1031448570488528965),(1272,495453140528439334),(1273,70125667413868634723508306),(1274,139654017376430),(1276,1071984270167023791),(1277,4095641104608263618604),(1278,127005942497455),(1280,68727664844860),(1281,4649079464411789738028),(1282,563007134804508708),(1285,1071953480082833553),(1287,75564874335436931207626914),(1289,8560329672983143260247),(1290,1035944471051493460),(1291,9076843046387410083975),(1292,139102651064525),(1293,69827377815646),(1294,29140078297108),(1295,1022418282630906004),(1297,127005942497415),(1298,999893686149185681),(1300,1031425481885761669),(1301,135252279730351),(1302,1040435979876712623),(1303,127006345199797),(1305,8560329700476370092167),(1306,12349390911),(1307,9076843046387410583687),(1308,2109620692289712716710386317246500),(1309,572016533284118576),(1311,9408965512753543241791),(1312,129757741392005),(1313,8117414159882596286597),(1315,97318457376933),(1316,684626311486185496),(1318,1134986279256465449),(1319,532369834048249402894339637383),(1321,120960709206197),(1322,32040223973969267557703684),(1323,4612176960270029594628),(1324,17114267829),(1326,17114243225),(1327,1035926878865449012),(1330,125356406022196),(1331,139653278580841),(1332,138553766936681),(1333,125358553505876),(1335,468396903651024913),(1338,563005482785480745),(1339,846777897163571333),(1340,1747442840008957956),(1342,4612172464368527310884),(1343,32039670540121858879045636),(1344,53332488593440),(1345,382843355748802580),(1347,53330475188249),(1349,131407545172016),(1350,4026867744),(1351,752158315597078564),(1352,752191854459879465),(1353,37480611392548597437677612),(1354,53332018831392),(1355,1837526928593731665),(1356,7822234720708013883476),(1357,123315119569141137683497041),(1361,387322213545590788),(1362,3136216737647807332357),(1364,126459139391593),(1365,572010485164728345),(1366,968373436022988947),(1367,14429888659),(1368,8389484636),(1369,69825296998447),(1371,1112516666678870180),(1372,53332421550148),(1373,572010485097603104),(1377,4501460462632102674469),(1378,77380661294717436913385520),(1379,103366241058964),(1381,9408965512753074126959),(1383,68727664844845),(1384,68725651243067),(1386,1139548160517644476),(1389,14905541226988136898592),(1390,309517049787042102961060036652),(1392,9335178527112722497698),(1393,6198795139782940868648),(1394,135254830145749),(1395,17114521813),(1396,15503605935),(1397,572025878931578965),(1398,15053020599040051159118),(1399,563003285440167968),(1400,382845004546236437),(1401,69827377799228),(1402,9408965508355497582782),(1403,3984965149810598518789),(1404,127008492937429),(1407,7674638247921714298889),(1409,1153060608063275196),(1411,828761299429081140),(1412,68725651120160),(1413,4612154448320146350157),(1414,8389361723),(1415,468430992672219143),(1417,382828510462550021),(1418,118757524643861),(1420,15089616805076205092868),(1421,3837386691975785865248),(1424,1135029716073300092),(1425,486445941273698372),(1426,6494042131851214160008),(1427,20605184100368234123130370946324545540),(1428,118210252128422),(1430,140754468642997),(1431,8523702366),(1432,8523595835),(1434,9408965508355497230498),(1436,77077581330112742876848290),(1440,572024229395554336),(1441,7268503610982702424105),(1442,69827377455136),(1443,84122639843424),(1444,3099287204209620992004),(1445,108312969494662),(1446,436900847075975229),(1448,9408974522153432760510),(1449,3837377657284981891077),(1450,15503909077),(1451,743151116342337544),(1454,743153319124181060),(1456,69826370846779),(1457,262474421489161483201370275844),(1458,563003286044188704),(1459,1139515171947372722),(1460,31435797989182994966487072),(1462,69822142816288),(1463,995413179688255574),(1465,9408843900169905340502),(1466,4649056922773817245740),(1467,9408947493957323702462),(1468,118761685926023),(1469,50583642480708),(1471,53332488609824),(1474,14942434715138039472204),(1475,14610393321811267543116),(1476,1004420928631717972),(1477,563007134804607024),(1479,436895898266763281),(1480,4021845121114304888878),(1481,1130504673687797908),(1482,8560329703775375245478),(1483,3984965149814424215629),(1485,68722698330144),(1486,127008492945623),(1488,1108004270019068111),(1489,9335178522163913654445),(1490,77380661420849021262217422),(1491,972890232742617221),(1492,1076417492459233318),(1495,126455917649972),(1497,139654017458350),(1498,1026922432013565992),(1501,1468220762757849127),(1502,1643868844672458756),(1507,68727664902197),(1509,9076870067983295602854),(1510,572010485164728400),(1511,7674633752568625463432),(1512,6198795139782940852264),(1514,1144041314314551465),(1515,563007134804508732),(1516,563007134804508725),(1517,15302197353),(1518,131404995559591),(1519,972895729361166471),(1520,486445940870610961),(1521,7785255666367503343748),(1523,3689691126247949647876),(1524,468430991464464431),(1526,69826236964912),(1527,572014334193680422),(1529,495453140125351953),(1530,77380587534779238151618708),(1531,815243901531111464),(1532,7859128219301800099880),(1533,55616934111874615582466084),(1534,252569087675446006927650267140),(1536,88255274419400942389723140),(1537,59380540940324),(1538,68726255165481),(1539,990910679573217413),(1540,15503335559),(1541,120960776315013),(1542,1148545463832297679),(1543,140202162692249),(1544,1071984270166999255),(1548,70125593703468927250366550),(1549,1062977070777933988),(1550,59380608016401),(1551,126455112343648),(1553,972894631594926228),(1554,544757697290703325330637111380),(1556,454892702778163205),(1557,4161085472),(1558,81917643235378),(1559,53332622385169),(1560,118761685901447),(1562,69827377815614),(1563,436871705521192977),(1564,990909026882814105),(1565,3837386660635610390535),(1566,454892702778335252),(1567,47833453633555),(1568,1112504567017406611),(1571,60480119504937),(1572,68723033915428),(1575,1062977070777794597),(1576,563003285440184388),(1578,1108007568822436055),(1579,6510067729),(1580,135254628827351),(1582,972878685320454279),(1583,4161241129),(1585,17114218662),(1587,140204511707358),(1591,127005942497449),(1593,11878776892),(1594,1139548160517439581),(1595,101167217803412),(1596,887310292400414868),(1598,468400752277233669),(1599,32040297616812779986280454),(1600,71335072983970160288530573),(1601,103366241099924),(1604,563003283896442905),(1605,981901280825409620),(1606,1148557008368713906),(1607,1044928033289609351),(1613,88859885128367218314510342),(1615,7859069662060277170216),(1616,563003285440069692),(1617,981897982155882520),(1618,25390246427772384673071110),(1619,131404391710895),(1620,69826371084375),(1621,1819512527735136288),(1623,828750302635262097),(1625,16040902799),(1626,138551150149807),(1627,16510288035),(1629,168797668231353643618488548740134722387972),(1630,563007134804705316),(1632,1819524075560017952),(1633,12349464745),(1634,950360688592978068),(1635,1148519071995002912),(1636,1144040764491153513),(1637,125908511531156),(1638,69825901387870),(1640,101165808427141),(1641,1139548151658323985),(1644,572025879535558743),(1645,563003285574426644),(1646,1135008823070654488),(1647,101166412406932),(1649,1044961022799421573),(1650,1031445275242807444),(1652,70124929273875415987716167),(1654,92369178140696),(1655,1044931881915850887),(1656,486444288650321940),(1659,126455112343654),(1660,1130524467044843668),(1662,572010485164728352),(1664,114905475432480),(1668,468429893161033796),(1669,876585),(1672,15301681248),(1674,13503584176538181550119),(1675,98967321649204),(1677,6912925781),(1678,990909030104211589),(1679,5839167529),(1680,563007134804443172),(1681,5922721126019523290836145675747332),(1682,57179973738535),(1683,16980025497),(1684,307042379040186887255003611212),(1685,68727664771117),(1687,314468810017979606455237853228),(1688,1022438075987951764),(1689,53332622811168),(1690,118759605084256),(1691,1135008822265348120),(1696,885524789128048197636),(1697,1475820599486753849348),(1698,247606143699950350403966746630),(1699,32038674249289998237229062),(1700,6778708053),(1701,15503655084),(1702,119860593524832),(1703,38387896242240906133602348),(1704,1139532215585275928),(1706,122060287959187),(1708,932333093527847048),(1710,135252078354585),(1711,32040076413534074370113612),(1712,572024230133956687),(1713,55528894382125),(1717,14610298741271156154444),(1718,53332622827552),(1721,88859885123836129285840932),(1723,3726656680787848798228),(1725,563003285440184340),(1726,172881056756119169842808993604425834897447),(1727,62870489056614781230874760),(1728,572025878663061566),(1729,68726724976693),(1730,8117526762517664243845),(1731,436900846203306001),(1733,22541666254865),(1735,32040297760945562395926534),(1736,53332488167441),(1737,382835107062530056),(1738,1842030525804879918),(1741,9408843893572164190248),(1743,563017031013433421),(1746,1819524075560099884),(1747,76473265944723366846775390),(1749,77078245480481431733387424),(1751,262470492037476325645896499244),(1752,1135006623040782460),(1753,68726724984891),(1754,549493036447842323),(1755,4685941421315644186672),(1756,1010191112170163812991679184928),(1758,68726725271643),(1760,65289336792998573841121414),(1761,1148545463832322223),(1762,9408974522153432891582),(1763,1148555359369805984),(1765,15053106172381042032672),(1767,139103590523025),(1769,9408965512754081022112),(1772,53330475089945),(1774,127008962683044),(1776,8389492795),(1777,68725584339012),(1778,1319609671501783044),(1779,9445872513899808006341),(1780,16845881510),(1781,3837377684775725506565),(1783,8523726907),(1784,1842020078028251140),(1785,130857387729111),(1787,7637807827212716613768),(1789,2150183033198901380137632523296789),(1790,1035953270701236276),(1791,490945691066671136),(1793,626467786099367271621543239842),(1794,139103590605013),(1796,135252682383529),(1797,262470492037476330044412796974),(1798,38387305919409498479910956),(1799,8389115949),(1800,495453137709432877),(1801,495453138984509485),(1802,59380607868999),(1803,1148544912465641617),(1804,122060489080992),(1806,29140078370836),(1807,4021858607171692167176),(1808,1035920283473354776),(1809,11275149408),(1810,69825297104943),(1814,860289795288826018),(1821,1819524075560075296),(1826,32989308690452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e427f83f91a51 0x4564d185290bfa 0x38ea0fac4c10601 0x18fc3398727062e) (w 0x149c33f84cf0c6e 0x45421f843903ea 0x334055879502de 0x19c3fe87f70d3a)) (q (w 0x200c04c802d0a6e 0x2d2016c651009a 0x289429882570496 0x1de420481d302ee) (w 0x187c66986710ce6 0xc0449f87b1098e 0x2a545c28e3b062e 0x1a743f9879502de))) (q (q (w 0x212c25384ab0fee 0x19e403383010ffa 0x1fe418087c509ea 0x1f14180404d805a) (w 0x4204cc02d0ff2 0x252c0ed8779174e 0x130c3fd862705e2 0x27b43b584a10fee)) (q (w 0xce431a84ab1096 0x264342867f0c0e 0x266180804d00ce 0x38ea055c1fd05f5) (w 0x10e437b872703fe 0x1fdc0b78529152e 0x1ff45aa87f310b2 0x181c19e8b310ff2)))) (q (q (q (w 0x1a1433f863f0c12 0xc04026802d00ce 0xbea05ac0990f2a 0x1241738d4703be) (w 0x1efc2b287b9037e 0x181c04c80b50ff6 0x19fc5988339067a 0x1fe403387fd0d0a)) (q (w 0x15e204cc04d005a 0x2c0c36a8c110156 0x8d41ae83170672 0x1b4426785f51c76) (w 0x149c2948abb0e4e 0x1fdc34e816f152a 0x17542eb85cd0ffa 0xe740268b310c62))) (q (q (w 0x2d543f987950cf2 0x2ae180809914be 0x252c2368b150ef1 0x64c37b87f715da) (w 0x15e414d81bf03ce 0x86422686230fb6 0x1fcc05584ab0306 0x17343fc87fd16aa)) (q (w 0x2cc431885d50bae 0x26452f839d009a 0xb403386790602 0x2660b787f6809b) (w 0x18b42d98acb0bfd 0x1ff454940ab9006 0x14d42788530816b 0x14542d6869b0bbe))))) (q (q (q (q (w 0x132c05a82690bfe 0xc5c17e862d073a 0xd7c1ae83390156 0x1fe402688030c8a) (w 0x19441808067005a 0x1fec1e18a92816b 0xce417e80ab016a 0x1fe43fe835d06be)) (q (w 0x13440186450602 0x2ae3288067005a 0x11642538a1904f9 0x22ac10640b58602) (w 0x15a444381bf0be2 0xe341ce87fb0a5e 0x1ba413e84a5076a 0x18b401687f900ce))) (q (q (w 0xa04180804d1006 0x1de414d87db0102 0x17c459140cd853e 0x114453f854906de) (w 0x2a4c18182ff0c26 0x1ff42978b1b0ade 0x1fcc3fc83010906 0xb40268803016a)) (q (w 0xa2414a865100ce 0x1a1c60841158156 0x21b4252820702ae 0x55e316839d0b2a) (w 0x1fec0fac1150fed 0x3341f6844902ae 0x20402688030602 0xa7c3bc829b0fb6)))) (q (q (q (w 0x7d20abc3170156 0xdec1b241f587da 0x1fec1ce81c110da 0x2043d8844903ea) (w 0xa7c3bc829b0fb6 0xc040ab84610156 0x1fec2ca84848383 0x14c43fb8a95022a)) (q (w 0x55c311845f0382 0x200c05a87f30602 0x2ac14d87db009a 0x22409d82f8816b) (w 0x179405980b7065a 0x117c2988447085e 0x1ba4066869b0c4e 0xa04322862d0f62))) (q (q (w 0x1de414d87db0102 0x1344018301053e 0x20404589968167 0x221c3fd40cd8892) (w 0xce406680b2822b 0x1de43ed80b506b2 0x2ac140829f0536 0xf142028de68157)) (q (w 0x1eac3fd40b38932 0x1fe403381830942 0xc04255862d005a 0x5ca05ac04d1006) (w 0x1e45f140cd83a6 0x1a1c06680b28277 0x2ce322802d0602 0x12741c6839d0229)))))) (q (q (q (q (q (w 0x117c298813b0166 0x173435480b508c2 0xb43fc80670f62 0x13440183010956) (w 0xa7c4a188be805b 0x37043bc40b38886 0xce41cf813b0166 0x127c34d849d08c2)) (q (w 0x191431680670f62 0x13440183010956 0xb60558795005a 0xc04016804d0f9d) (w 0x1974008402d8fee 0x236c25184610276 0x5a404c87950956 0x1ec40268803005a))) (q (q (w 0x5dc512402d8602 0x18d415d82ec809b 0xdf422e842a80cf 0x130c1bb80c88133) (w 0x1164253839f093a 0x12fc27686568157 0x3b40c289cb13da 0x1ec405580790ef6)) (q (w 0x237c46e40b38952 0x12a40598465016b 0x32608184b48167 0x130a066c4ed0985) (w 0x3102066c0cd1172 0x127432b849f098a 0x1ec4055837f0ef6 0x116423d80cd08b2)))) (q (q (q (w 0x1164611845908fa 0x3b631c89d0819b 0x2ae06680ab0191 0x31e23c80c70999) (w 0x2e92055c4a70155 0xb440040cd8c96 0x125424b869a822b 0x5ce2e7838282af)) (q (w 0xf020e0c27b0bd9 0x91c71641d381b6 0x182c29c41f58612 0x11241f341fb92ca) (w 0x81e640840c83fb 0x103210cc02106e5 0x28da043c385010e 0x15ca12bc6330742))) (q (q (w 0xb6c17283430382 0x9f61598633019e 0x75c4fc827b05e1 0xc2413e42f98c66) (w 0x18cc40782f1085a 0x89c00a82b30a66 0x32c230845d0c3e 0xc2417282da84fb)) (q (w 0x10142e542e58566 0xb4c17fc5550aa6 0x14cc0678a2f0656 0x118422e861f044e) (w 0xb9413e8572819f 0x14cc31980cb019e 0x28bc16a82fe819f 0xc44324830f0d66))))) (q (q (q (q (w 0x18cc11380cf0c52 0xb7a067c2b30a66 0x6d42a9825501de 0xacc29981d70466) (w 0x702113c0cf002a 0x32c17886290d1a 0x15cc407842d0566 0x32e3198533044e)) (q (w 0x6d42a9825505bd 0x70417c82328383 0x14cc00a80cf0196 0x14cc12b40158566) (w 0x154c12b8b4a8197 0x118c1ef85cb0eea 0x14cc31988890c52 0x33e70180150566))) (q (q (w 0x155401b825706c1 0xacc29981b50382 0xf842464227802a 0x14cc31980cb06c6) (w 0x338c11380cf002a 0x3415982f90a66 0x15544d583608197 0x76c1b181b9019f)) (q (w 0x5429985730ae2 0x9f631980cb001a 0x33e06781b90021 0x6d40e084750aa9) (w 0x27d434683430c52 0x76c40782f905e2 0x541598533019e 0x9f431980cb001a)))) (q (q (q (w 0x18cc1d48a368197 0x154c19585ca819f 0xdc5a5838705be 0x89201bc53306c2) (w 0x8cc01b85550372 0x15d434781d7044e 0x33c00a82b30c66 0x32c1ce85330196)) (q (w 0x3c1c38874802b 0x40401d40378372 0x562c880148197 0x33e0da833105bd) (w 0x17120e0c633042d 0x4040084217836a 0x4c43cd422581de 0x4c43f042278f32))) (q (q (w 0x311c3f1427d8fbe 0x14cc31986ce85a7 0x193a16ac01103b6 0xbea116c9f5045a) (w 0xb9617882e70566 0xc8431c821f178d 0x4a44798ae2843f 0xbe64ed84ad02ea)) (q (w 0x16bc3ed8321130d 0xdf43f28bdb037a 0x2e2c3f241bd86d2 0xf2421b857b0b22) (w 0x12b440881bd078a 0x241d08c0900da 0x2d543f080070fda 0x6f63c987df05f2))))))) (q (q (q (q (q (q (w 0x84417cc2b910a9 0xbdc0418c6f05ce 0x41a17fc5950cd2 0xb2c46f40f381e6) (w 0xd5c19c82f10552 0x34c0ed86330536 0x12b403681690252 0xc8405a4107951a)) (q (w 0x12b403681070607 0x23cc03c877a820f 0xc0e25683210606 0x23cc09480790021) (w 0x2a340b484ad01f2 0x119417181070606 0x41e08880610c66 0x41c0de81d105fd))) (q (q (w 0x41e088806108ca 0x198c12f83f30da1 0x2c24586835f06b2 0x218c134889e837b) (w 0xc0e2c18cf685ff 0x32213dc27b096d 0x3fc07940c9820a 0xc262ce85c881e7)) (q (w 0x1b9a187c00d0689 0x5dc612431181aa 0xd1655884888657 0x3b21a9c57f0add) (w 0x2ac40de40ed965e 0xd862c787ec837b 0x1bd21b1c583109d 0x16b4627437b840a)))) (q (q (q (w 0xda4234884507ae 0x267c11843838642 0xe1e1c083c68463 0xd0a1d4c3230525) (w 0x3c00843b9801a 0xeee09b8133001f 0xf0631d84b30cbd 0xea1f0c1311035)) (q (w 0xfec1858155049a 0xe042aa424d87fa 0x164444d43fb8b22 0x7f2211c6310a66) (w 0x1c40e41fd8116 0xc242fe442b8262 0x10be25c8812885b 0x234a215c42b1055))) (q (q (w 0x104c44f4463882e 0x1c3ef4475882a 0x9a42b544798fda 0x5d470c447d84c6) (w 0x1e432e44898a1e 0x12362c28a3a80f3 0x2e720b6c16d0f15 0x27ca249c5150956)) (q (w 0x8426b86a71ad6 0x11b4084810b00aa 0x23441b4811b0242 0x12bc2bd844f10a6) (w 0x27c24184650222 0x13445934495907a 0x219429380470822 0x214c2458d330a52))))) (q (q (q (q (w 0x125e06e883d089e 0x37c441d8bfd023d 0x13ec27b8db9089e 0x125406e80d7092e) (w 0x5bc41e844f10a6 0x34dc5ea4495907a 0x27c534836306c2 0x3ac3b24497892a)) (q (w 0x91435c449981f6 0x1f543b28c8f19de 0xd433483628943 0x3a42bd87d50942) (w 0x125c24a87a7013e 0x34da01ac4951a6e 0x337c3d34497892a 0xd8424b8035092a))) (q (q (w 0xde40bf4035813e 0x192c09b83ac82ff 0x192c287869486c3 0x143c20080be875b) (w 0x37dc0578165016e 0x117c28684c6816f 0x337407f812a817f 0x100625681750222)) (q (w 0x317224ac1790cd9 0xacc48e44978956 0xd424b88308943 0x44466e84011046) (w 0x126466e859a892f 0xd44188111092e 0x10060ba84011046 0x4820abcbdd02ad)))) (q (q (q (w 0x2e6a24bc11b0e5e 0x2a5c2f44499851a 0x372c27d84f707b2 0xbfe27e82fe8947) (w 0x2b92064c0c91995 0x2a442b944af8c5a 0x12ce2c885331bba 0x26ba25ac63912c9)) (q (w 0xd741ab848f0a42 0x17740f582690432 0x1be43b0870f1a2a 0x16bc3fe83eb0e4e) (w 0x4542dd84150536 0x1be453c448f8b16 0x9a41148544896f 0x28041ab86070c76))) (q (q (w 0xa6c13684151b66 0x162c2d786cb0b76 0x19e424787f68453 0x16bc365829b04da) (w 0x1fda20ac58b022a 0x1454348448f89b2 0x26bc13686370b9a 0x11943e3848f0d3e)) (q (w 0x19442c5862b082a 0x105614d81150ff6 0x16ec36884d30fed 0x358424d86cb10de) (w 0x200c31c84b51bc2 0x16bc2c587fd082a 0x2bba20ac29b022a 0x3854245448f82de)))))) (q (q (q (q (q (w 0x16bc0f0826c896b 0x27ec1f587f683c3 0xc8c36581e10b76 0x162c3fe82290636) (w 0x78608a84150b5e 0x8a62d783eb152d 0x2d9220ac3ff0ab1 0x1fc6e044c182de)) (q (w 0x13ca261c49d073e 0xd6a262c3db07c6 0xcfc26980ed0e12 0x2d0443185271a66) (w 0x18e40b78b4505fe 0x20043fe833f89fa 0x1fdc40181110126 0x227c26c8812899b))) (q (q (w 0x367c6b0849b0d16 0x299431c85cd0b5e 0x165440088f70ff2 0x1ff4016839d03e6) (w 0x13343fa80ab0fe6 0x2bfc3bc41f39006 0xe453781e9048a 0xc63ed818f0062)) (q (w 0x8d417e828715b9 0x172c1ad865b0bfe 0x194420783db0b5a 0xc42a940398c72) (w 0x229c01c8d170eea 0x345c3ed87fd0ca2 0x4541ed80ab0fe6 0x15b42f68bb30866)))) (q (q (q (w 0x173429981bf03ae 0x200c26687f503e6 0x1fe426687f50846 0x13343fa87f91be6) (w 0xc60f987db03c2 0x1aaa01cc1e10ff1 0x2d3443141e9867a 0x2e146d2837a83e7)) (q (w 0x8843fe85b503e6 0x13644ad8d2b161a 0x1fdc40186390fe6 0x41c40041f3822a) (w 0x1e540f980b30602 0x74444980318062 0xc415d8c628167 0x1894631410783a2))) (q (q (w 0x7442ca825703e7 0x1e242ff437b8062 0x1fe453285af06ba 0xa04125816b1482) (w 0x1ec039820d0ef2 0x41c1bd877b0352 0x20042ca81d10c66 0x2cc4718795005a)) (q (w 0x2ce4396407383be 0x1ec42ca80730686 0x1f6a039c1d10062 0x2532059c07303c2) (w 0x345a083c2331112 0x2a2c2a841a980e6 0xa6c2c8837d0966 0x1f6c31981a90f8e))))) (q (q (q (q (w 0x2cc3fc853300e6 0x1f6c00580388167 0x5fc05f85308017 0x1e546c8877900ea) (w 0x1fdc0188533181a 0x1f6c0f087f90b22 0x9d201cc39d00e6 0x1644299839d0956)) (q (w 0xe043fb84d90072 0xb440081e10ff2 0xe63f980730fb6 0xe20bfc6450d3d) (w 0x2e03980b30016 0xb5201cc1330b01 0x14541ce84a508c2 0xc431981e10ff2))) (q (q (w 0x2cc00580730fb6 0xc625584c28017 0xd2c28a869f0089 0x36945c287f680e7) (w 0x18e461a89651b3e 0x1cc4018a5f1436 0x2ebc3e381150ca2 0x2c3fd87fd08ca)) (q (w 0x1fdc52f8cd88167 0x2ac18088010fea 0x1e432a41158fe6 0x5d43f984ad016a) (w 0xcfc3ca80b591e6 0xc0440087f50ffa 0x2ae05987f30156 0x456059800b0229)))) (q (q (q (w 0x2cc05ac0b50fe5 0x5dc36241a98f2a 0x110c34f87790d2e 0xb44d181e18fee) (w 0x1fdc401834b0016 0x1fe45d48c6684eb 0x2c1c0df8ce50c42 0x125c17d82e501a6)) (q (w 0x5bc088862f03be 0x2b9c3fa834b0ff6 0x454401800b0352 0x17f216ac0b30fe6) (w 0x173458381f1057a 0x1a5434b86211bd2 0xf6416a87db0d3e 0x9d426784db0a36))) (q (q (w 0xb4400862f0ffa 0x1fd427b84fb0696 0x45440181a915ce 0x160c3fb80b30fe6) (w 0x14a213ac00b0ff6 0xb40b7827503c2 0x2c3fb81a90696 0x1dea0f0c1151006)) (q (w 0x1de400d817703fa 0x23cc25184430d62 0xb5c2b085290a62 0x78427a85170a1e) (w 0xb4400816f0ffa 0x6a457387f50ff6 0x454401800b0fee 0x14aa016c0b30fe6)))))))) (q (q (q (q (q (q (q (w 0xd2c6e24115837a 0x1164180861f0c32 0x200c05987f3005a 0x27c42e687f70156) (w 0x1dec3f887f91bfa 0x2c3fd81bf039e 0x1fcc016845d0c46 0x318c401400b8166)) (q (w 0x1fdc01686270156 0xbec583400b8016 0xb431380b50156 0x2e3fb800b0166) (w 0x136c29183f30cb5 0x2ae3108156805b 0x184a059c02506e9 0xf8c06640b5890e))) (q (q (w 0x55e1fa8970819b 0x30fa012c025096d 0x25a002c0051b1e 0x1c1f040978c32) (w 0x6f645989e48353 0x208a0f0c2b30e21 0x4213ac831006a 0x2212078c10301e2)) (q (w 0x37c66d42bd8206 0xc0618e8ad085ab 0x120219fc4cf08ed 0xdee26786591686) (w 0x421edc03d17cd 0xf8603c812900da 0xf8e316850b18a9 0xf561fe83ff07a9)))) (q (q (q (w 0x1faa1fecb7f0979 0xc0c04f443380ea 0x121e25387908903 0x313a259c2ad1b69) (w 0x12c17344bd86d2 0xb8e171800a8987 0xd6c266c23f059d 0x4b466d44f7864a)) (q (w 0x100620087a6825b 0x209a285c6570949 0x18d424345218cd6 0x6a60d48828890f) (w 0x300c48283f70431 0xfde26d89a68433 0x2b6a298c319080d 0x35122a4cb6d1042))) (q (q (w 0x41a2aac2cb01aa 0x143c70c45599b86 0x15ae3058bc68abf 0x15b66c289b50021) (w 0xdea2b7cb851981 0x65c53e87b301a6 0x3ac511801086f7 0x1bda2b8c2b301f6)) (q (w 0x15ac165457f8646 0xcfe19f89d48ad7 0x128a2c0c3491459 0xbc005459b892e) (w 0x16761948154805f 0x171627484f11915 0x1b422e4c1011531 0x336c01a45cb90d2))))) (q (q (q (q (w 0xe6470b45dd8262 0x17a650b8a328bcf 0x1b2a2f6c939178d 0x8a62d7858b0452) (w 0x162e1d08a170791 0x2762007c013001d 0x5c00740138b66 0x5e31f8812801f)) (q (w 0x3a2d9c5d512bd 0x18122fac4e909e2 0x27ea30cc80507de 0xfc62ff860507e2) (w 0x11ea324c44f18a1 0x31e32384e5018e 0x2a272c5150fdd 0x144439040a18142))) (q (q (w 0x192e28b8d9a8c8f 0xa12327ca770015 0x145c2e342858a2e 0xe5c25589368cab) (w 0x1976253849c8cb7 0x2f2a331c7ad1871 0x18cc1d081c103b6 0x19b66af849a8cd3)) (q (w 0x9ee47a843104f5 0x183c306853d1335 0x373c390453d81be 0x27c3f04673927e) (w 0x37c2ae46898fbe 0x2a5c2218b188d1b 0x5600a800a8d1f 0x5bc2fd8bdb12c6)))) (q (q (q (w 0x102422e80a48bf7 0x1cfc2a8875317f2 0x14cc1be8ce30eea 0x8c50246918b22) (w 0x1a9c10d8121194a 0x16bc1f5872b000a 0xc844ab8bc6800b 0x2c359c5ad0d53)) (q (w 0x37743488551031e 0x1f942c8853306fa 0x17ec04f87df000a 0x10fc22184390eee) (w 0x10dc32887e902de 0x10943f340058ab6 0x41400545fb8fca 0x1ddc38d82508d23))) (q (q (w 0x21e235cc6a700b6 0x28c3bb808b02ee 0x1ae46b58529086e 0xf7c1f687e90502) (w 0x28e02a8109007a 0x24da07bc0f70015 0x1eb462c87210cae 0x1b1628987208d73)) (q (w 0xadc00544bf897e 0x28746d782ca856f 0x1b2e1ac835f04be 0x1d4a082c1050b39) (w 0x9544dc8087012a 0x4cc09a8337048e 0x1eb40a681550d7e 0xd2c1d640878116)))))) (q (q (q (q (q (w 0x175c3ae8602826b 0xeb66db835c866f 0x16764298007103d 0x2fb2367c5830881) (w 0x8dc4ab46d5847e 0xc7c384835f178e 0xcbe197800a846f 0x2a0d9c1b30015)) (q (w 0xb7400541a7834e 0x1b7e42f800a85bb 0x2a373c8610015 0x3fc00542db85b6) (w 0xb7e16f800a81ff 0x2a170c2e10015 0x40400546e99106 0x3be077800a8203))) (q (q (w 0x2a075c0eb0015 0x6b400540fb81f6 0xbce179800a835b 0x2a17ac2f50015) (w 0xad400542b38566 0x6be0d7800a856b 0x2a0dac1b50015 0xafc17d41b98372)) (q (w 0xcce199800a85f7 0x2a198c3310015 0xafc4c046f992ee 0x190e321800a8e03) (w 0x2a387c9590015 0x297400543298652 0x1cbe4f0800a8e23 0x2a398c9990015)))) (q (q (q (w 0x287c005473f9456 0x1d86557800a8ea3 0x2a3b2cac70015 0x2ed4005476b92ea) (w 0x1dee52c800a8ef3 0x2a3c4ca530015 0x25ec005479197ee 0x1eae556800a8f2b)) (q (w 0x2a3d8ca290015 0xafc65a47b3901a 0x1ee663b800a8f6b 0x2a3e2cc830015) (w 0x357400547c7965a 0x1f6e704800a8f9f 0x2a3f8cd270015 0xafc15747f39b62))) (q (q (w 0x1fd64db800a855f 0x2a3acc7590015 0x169c00547f790ce 0x38e071800a8b4f) (w 0xb123fcc8e70015 0x254400542c5857e 0x1ff647c800a8ff7 0x24a333c6670015)) (q (w 0xdb40054093857e 0xc2e15f830a86db 0x2a127c24f0015 0x32c0054801918a) (w 0x85e10b800a8197 0x81a01bc0370015 0x33c0054207857e 0x93615f824c819f))))) (q (q (q (q (w 0x2a079c0f30015 0x12840054225844a 0x200e5c9800a8943 0x2a402ccc50015) (w 0x15c400541e183c2 0x1006200800a8ae3 0x2a1b3c3670015 0x34740054097812e)) (q (w 0x17262e4800a901b 0x21a005c1050015 0x244c6144087857e 0x18444cd410586de) (w 0xafe010801f08de 0x1644162853307f5 0x1e5a162c7d30a66 0x295a1b7c52f0b9e))) (q (q (w 0x2a9416743fb8fa2 0x13b400747d181c2 0x36f433647d389ce 0x19b631c85af1ac2) (w 0x36f417e875d1c15 0x229c1ad8d610bfe 0x203e31c8d9f113e 0x18ac34d817f0d2d)) (q (w 0x193415a862882ff 0x2b7458586d0856b 0x1d62314c5af0d16 0x2fba326c32913ce) (w 0xc6c2bf483b89fa 0x212e17a86e68aff 0x1caa42ac1330021 0x36c08986a71a66)))) (q (q (q (w 0xd609880348227 0x37ca395c015005d 0x186c16e48598122 0x21860c88e1e90bf) (w 0xf7607a80e907b9 0x2dba382c7050eb5 0x2d0436848678642 0x21b602c81ec90d3)) (q (w 0x260c19083831941 0x1b445b438389b2 0xb6c0dc82b70ed2 0x1da618b80f705c2) (w 0x21be0d780f70f71 0x21bc3f087691519 0x125607b849490eb 0xd9a43bc169195d))) (q (q (w 0xd9e43a8877092a 0x71c07b88910255 0x21d40b483670efe 0xd9e43787e10ed2) (w 0x237224ac0f90cc9 0x3409d84ad08e6 0xa1c5f4413b8f6e 0xdf409d85e288e7)) (q (w 0x34c27b413b892a 0x5b60b687a6892b 0x12e1e3804b05e1 0x2dda27bc3a1078d) (w 0x3b22f1c5170c2e 0x14402540ed805a 0x1461fb8cd88097 0x158a1fbc4fd1435))))))) (q (q (q (q (q (q (w 0x122a24bc497133a 0x13ec2e8838f13ba 0x185e223800e8ac7 0x199627e85cf1141) (w 0xbac17d81f103f1 0x3394698862718c6 0xd2c317813b06fa 0x258c140825083e3)) (q (w 0x6cc3b241f98fda 0x40c44a82fb0652 0x271444487530c42 0x23cc3d681d703b6) (w 0xd2c17287e1000e 0x1a7c34b47698c5e 0x1da43f387bf0b9a 0xb940df87e1000e))) (q (q (w 0x1a423b4c62f0696 0x1884052889505f6 0x1d4a052c4ed0c3e 0x48408d89630146) (w 0x5bc06986910206 0x1d22051c46508f2 0x1f942fd843b004a 0x7e40f8825f0eee)) (q (w 0x1fa41908c8912c6 0x149c26984ed07da 0x14a421b846508f2 0x1c47980a302de) (w 0x13d43f385610c96 0x7c63f185150fc2 0xca43ac808f02a5 0x2d8c00d875303aa)))) (q (q (q (w 0x7c4127844d0916 0x1eb43f483771a62 0xfb4317834b05ca 0x149c26982d709da) (w 0x119423c816f09ea 0x1f8447980a3014a 0x1f8c3c9864b0a2a 0xbec6a5408f8fce)) (q (w 0x54c206832904aa 0x76c3a9808d070a 0x10dc051808f03ae 0x1f8447984ed0a52) (w 0x1eb427a85150c96 0x5bc317834b05ca 0x1552046c7e30f26 0xbec190823703b2))) (q (q (w 0x1343bb408f8f26 0x28e3d682350752 0x1465a2805119f9 0x1a7c0bb84670c99) (w 0x2dd458684cf1022 0x97c34880510fde 0x1fa40b7817d06b2 0x119423c80070f5a)) (q (w 0x1463f280150fce 0x203a0a9c03508f1 0x32a4281830312be 0x156c0a987e9113e) (w 0x30d42e7833b067a 0x134c41741d782a6 0x1fa42318aab1662 0x1f8c27e802d05fe))))) (q (q (q (q (w 0x1f9a016c1530c72 0x5bc0eb8529000a 0x1244085815309fa 0x163f184fd005a) (w 0x1f8c0b784fb1ad9 0xb7c0da8758805b 0x1a440f8c32903af 0x23c3f281d50566)) (q (w 0x2343b4875305ca 0x6c317834b11e6 0x120c3d6810b1be2 0x10c358408d8222) (w 0x234248801d023e 0x149c69984d307b2 0x1fbc0a987e905ae 0xb43f1800502de))) (q (q (w 0x32c1228d7e811f 0x1d4c128837f010a 0x1c6c0bb88f303f2 0x5bc01e80570eee) (w 0x1fbc00387e30832 0x348202bc055000a 0x1fa45ed84a30afe 0x6e43f2816f02a6)) (q (w 0x1eb43ac825b031e 0x7e63f180050fde 0x18dc32f84cf1019 0xb7c18b8b510c3e) (w 0x13d4003815303f2 0x1fbc047834b0c5e 0xb7a0fcc2b3000a 0x7e4197824f8366)))) (q (q (q (w 0x6d416f41f98566 0x75418b81d6836b 0x1da417287e500a2 0xacc0fc87530146) (w 0x13d408881530f5a 0x18bc0b7811b01a6 0x23c47987ef0696 0x1463f18483000a)) (q (w 0x2dd41a287cd1b65 0x35412f86a70d62 0x3224190823712c6 0xb40a987e900a2) (w 0x15c00e811b011e 0x1f8c002816f023e 0x7404684a2803b 0x1fa400287ef02de))) (q (q (w 0x31e2002c7e302a6 0x1fbc44080a102ea 0xdb418b8097126a 0x1eb40a980ff0e62) (w 0x143c988e30566 0xce463989b8803b 0x2740ba8655061e 0x1e4c007864b088e)) (q (w 0xb63bb81530642 0x14604580710499 0x21c02880650ea5 0xc2c3da82470266) (w 0x13b40458155029a 0x3e400e8777005a 0x1064002879302ea 0x258a016c0070d3e)))))) (q (q (q (q (q (w 0x54c016829f02e2 0x198a016c01d0fc6 0x1fbc1908881099e 0x740a98175005a) (w 0x1f82002c0050f26 0xb9200ec005181e 0x2254263849f0156 0x322419c862d0a2a)) (q (w 0x1fbc00e879305f6 0x143f084590fc6 0xb65a28868803b 0xd7c26d84d30476) (w 0x22045e3816f0dfa 0x74028c6390642 0x1b1202bc7e90fc6 0x133c23d40658a1a))) (q (q (w 0x1e4c25480f908b2 0x25bc00287e100ae 0x1dda00ec01d0c72 0x1e2202bc435013a) (w 0x1c600287e109da 0x1c403286570cb9 0x7400287e10f5a 0x1c4273878880e3)) (q (w 0x7600e80050fc2 0x1c600e84ef0fd9 0x301c03288ad193d 0x129c34c8071030a) (w 0x1f8422c801d0fda 0x5141594005800a 0xce40248b291a8e 0x6f40df82630c16)))) (q (q (q (w 0x2fbc59889e50d0a 0x762e787e90b06 0x8fc2ff40658fc2 0x1c618f82950592) (w 0x192024c0491a8d 0x143ef8a1b006a 0x1ddc28a803080cb 0x12043f087ad02e2)) (q (w 0x1fbc00287df0ab6 0x12ac35c408780ca 0xc41f18646811b 0x1ddc6e784ab0f5a) (w 0x14a426c84430fda 0x1943f780870a4e 0x1f7c2ad84810fc2 0x1e443b24087800a))) (q (q (w 0x3234466854b05f6 0x170c3f783b90576 0x5dc6bf408f88c2 0x1d4a050c08500ea) (w 0x1134237408f811e 0x18c28880210a16 0x16f426581210e42 0x1f7c3d6803d073e)) (q (w 0x8635e862d000a 0xc5c19980df0d95 0x23c2e180a08147 0x373c01080a30a6a) (w 0x10dc21c87ed152e 0x14a45b2877709a2 0x5bc6178a950a4e 0x12043f080870f26))))) (q (q (q (q (w 0x156c00287df0fd2 0x863f180650fde 0x552032c33d1c49 0x1f7a043c0850202) (w 0x35ea047c0050982 0x23c1c186490b56 0x1f8401a844f0fc6 0x243a050c0050fbe)) (q (w 0x1c84119845f0272 0x14d460686870b86 0x235c29989410d3a 0x37cc13b87ad065a) (w 0x1f9c2c880a10846 0x105422540ab8042 0xf2438d84290056 0x17a209cc38112ba))) (q (q (w 0x4e43a9858b128a 0x18c42c8853313da 0x1fb209cc39d1be6 0x12ac3c9808f0156) (w 0x164405087e30272 0xe7405f80210fce 0x843f385910142 0x23e1ce80be8043)) (q (w 0x12143d6869d11ad 0x164429989410e42 0x23c2118df304ee 0x136438080148143) (w 0x12ac3c980a10fda 0x1f7c3f1808f0272 0xce40bf408f800a 0x349445240a198ae)))) (q (q (q (w 0x1f8a055c5cf066e 0x2fe00287df09b2 0xcf437a8b850fc5 0x173c6cf8c3505fa) (w 0x18e432f82430fd2 0x1f9c01080bf12b6 0x2eec45240bf811e 0x1bb434087a50e3a)) (q (w 0x974452413996c2 0x1f3411541458eba 0x1bb437b83090e3a 0x1f8c21f8b84829b) (w 0x37bc6d2814d0bfa 0x1f7c24187e90272 0x1f8a09cc5cf000a 0x146209cc13909fe))) (q (q (w 0x11b20a6c4131c26 0x1c4c306846b0166 0x173c28d8b870eaa 0x16e411d888f0fc6) (w 0x173c0a684830fd2 0x2ce25880050fbe 0x51c25d833d0d01 0x5142098bed07e6)) (q (w 0x173c05981390156 0x1e4c01887768157 0x1eb40b781710063 0x8429b80aa8167) (w 0xc0c05f808f0fce 0x28fc1ae40ab811e 0x20443f18171111e 0x2fe21b871b0eee))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c2e08207006d 0x188c1cb8657174a 0x117c3d680bf0702 0x2ac3f7862d0c3e) (w 0x8427a808f0fce 0xde01084f5093a 0x118401b88ad06c9 0x21fc01084f50f5a)) (q (w 0x2ac3f7802109ea 0x2fe2078672806f 0xc0c6698777139a 0x134426b87ed0c8a) (w 0x120c3f4852b091e 0x23c00287df0fde 0x1f8c3c980ab02de 0x4e601080370956))) (q (q (w 0x1ddc0dc87910865 0x146c54a84430d1a 0x241c081390826 0x5bc00287df0fd2) (w 0xdc25587e30f26 0xf6c3a940098042 0x1d845bd80d701ba 0x1fa434689cd0aba)) (q (w 0x10fc24180050fbe 0x2ac0b785370a36 0xdc25587e30f26 0x843f480330042) (w 0x2ac3f1816f0906 0x143ef84ab0f26 0x1462004c009006e 0x1fb405f83031022)))) (q (q (q (w 0x143ef8413091e 0x12ac3f18793011e 0x260048021006e 0x8600285830d11) (w 0xe0c01080150fcd 0x1a242bd87e30043 0x1f7c00487e1006a 0x6e416f4009800a)) (q (w 0xde1dc80448067 0x23e31a84610949 0x11ac23683ef1bf5 0xec0a482de8157) (w 0x23c415987530372 0x143ef80d301be 0xfbc2ae403b8012 0xedc01d40bf88e2))) (q (q (w 0x131c24f83af073e 0x2ac22680bf0c6a 0x149c3f084f509fe 0x1fa4555852b1576) (w 0x5bc00484cf0a6e 0x190a01dc0050fbe 0x220419080f705ea 0x18d435c84f10fda)) (q (w 0x35e00484cf0956 0xd466c85f31799 0x1f7c06b87e10d12 0x1e4c00484cf000a) (w 0xcc3a9403b8076 0x1c844f585a1074a 0xccc31684ab0cae 0x1eb413e84e909e2))))) (q (q (q (q (w 0xce07b8009000a 0xc206bc03b09c9 0x1fa454a84430d1a 0x14ac29384130f5a) (w 0x35c0598009099e 0x132018c0050fbe 0x2fc3bb80d3019e 0x1fa401987930886)) (q (w 0x149c29584130f5a 0x143ef8009099e 0x85c01b40338566 0x2e94279861d0806) (w 0x54317869f019a 0x2cc0188033098a 0xec3f7800901ae 0x15ec0104009800a))) (q (q (w 0x243f08689006a 0x263f180050fbe 0x1d4c0fe8cd30eed 0x12ac04680790756) (w 0x2f6c3dd839d0c62 0x1fb2010c7e30012 0x1f94010803195d6 0x143ef87e30012)) (q (w 0xce25580788043 0x12ac01082670fdd 0x13fc00e4021873a 0x1fa42e786150eaa) (w 0x1f9c3f2852f0906 0x1f8c00480211552 0x27ac5e8838a803b 0xde2558009000a)))) (q (q (q (w 0xe7c3a9846111b5 0x18b42558033006e 0x242cc801d0fde 0x2e4200ec1750042) (w 0x180c28c826905fa 0x14a46ec835f0c0a 0x24fc38d402182de 0x13443f680211022)) (q (w 0x1f945ed852b09b2 0x1f7c3f1816f0012 0x10dc00e8793000a 0x1e5c2f78c028067) (w 0x16f43b28725031e 0x14ac2ae868d01a6 0x14bc1a98a950fd2 0x243f280050fbe))) (q (q (w 0x1f7201bc79302de 0x16f438e811b0726 0x134457686fb0dd6 0x1fa42978353006e) (w 0x2a5424180090fca 0x1e4c0b780050fbe 0x28402b4037881e 0xcc01b87e70bbe)) (q (w 0x743f1800917b6 0x13443464037872e 0x103c01b83330146 0x143ef8a950fd2) (w 0x743c987e302de 0x287412d8b74806f 0xcb4543840701be 0xee0b783170666)))))) (q (q (q (q (q (w 0xa7c12880bb1a85 0x1a3c01082811022 0x4841fe803f09a2 0x37c29e82ef01ce) (w 0x1f7c00487e50fd2 0x1bea010c16f000a 0x1adc29485fd083a 0x86c26880630d1e)) (q (w 0x46c09083fd007e 0x5dc0714057952a 0x1ddc2d6805701a6 0x17d401d8cd30cea) (w 0x1eb43f48645006e 0x143ef816f0fca 0xcc0048bdb0042 0x743c986790fc6))) (q (q (w 0x2d941f587c8806f 0x5bc54a85af091e 0x11a45ae876480f3 0x19d42d6805701a6) (w 0x144466985270bea 0x191401d803709ea 0x2f6c01080790fda 0x19e43f1816f0066)) (q (w 0x243f287ad0fd2 0x1e4c24180050fbe 0x195c37f4033803a 0x13c42fa8a47097e) (w 0xccc5fa82510eca 0x37c38d81770ec2 0x307402b877701a6 0x245ed87e50f5a)))) (q (q (q (w 0x24fc00e87930d3a 0x1fa400287df0066 0x12fc32b84c6806f 0x19dc33884f10c3e) (w 0x24fc34e87ad0666 0x15bc680403b8066 0x1f7c54a87e90042 0x16b401d4021800a)) (q (w 0x245ed8021006e 0x743c980330fde 0x1f9400287df0062 0x5bc01987ef0012) (w 0x763f1801d0f26 0x37844d88d610c51 0x862d7863912ca 0x1a22018c0e10209))) (q (q (w 0x14004801d17b6 0x260038226800b 0x152200ec5c1001d 0x2a32019c73d0d5a) (w 0x23b201bc7a70642 0xeca01dc3cd002a 0x1404281872712ca 0x173c31c84411b3e)) (q (w 0x37bc19e8d2e80af 0x173c61a8a1b1b3e 0x1e7203cc63912ca 0x1a443e280050452) (w 0x2bcc4d883170afe 0x1e8400a879f0b5e 0xec04f879900f2 0x106a046c7a90f46))))) (q (q (q (q (w 0x28623a85d90a06 0x120c004808d0f4d 0x7541a38b288013 0x1b4426d879c811b) (w 0x16bc24d8de11b7a 0x1e8400a8e0f0f3e 0x10742e785d7043e 0xce43d18863114e)) (q (w 0x2ce31d845a8147 0x1ea205dc5a70009 0x2fca051c0a30696 0x20ca05fc7711492) (w 0x1dfa066c8250262 0xca067c77d0262 0xc03140d79876 0x2dcc34d40e1821e))) (q (q (w 0xbd41b340e3934a 0x4e62c48828820b 0xf120a4c2130009 0x120a6c40507fe) (w 0xadc16e4153835e 0x1ac002418581d6 0x6be107800480d7 0x35320eac1970bd9)) (q (w 0x195a0ebc5130a1a 0xe7c22c8a19018e 0xcec14686f6818f 0x2db46ca835906be) (w 0x81e19e820483f3 0x5e6ec83f3002d 0x7b2107c3f30611 0x7260cb89530392)))) (q (q (q (w 0x594111809503b9 0x84e1a58515009a 0x29400582771b89 0x1e64003800b89da) (w 0x22c109879b013e 0xbc42af86551946 0xd2c030862f0566 0x1dc43bd82f31c42)) (q (w 0x1e740b481710e22 0x2c40c40a58e22 0x148460f808b013e 0x1f6c1098d4d104e) (w 0xd2c631855f0caa 0x5a415987c10f02 0x5bc0b581110c5e 0x280c40a400b814a))) (q (q (w 0x1ba4127876c814b 0x1fd40b887710112 0xca43ac81690f3a 0x6cc20184328427) (w 0x1ba43b78101010e 0x1e0432a80891a9a 0xca4109816b02de 0x318c2af81890eb2)) (q (w 0xacc1a581c115d2 0x2e388800b02d2 0xacc26187310d91 0x217c3e787f88313) (w 0x5a407d81270056 0xae088806105ea 0x25c0c488f10edd 0x18417a80f7024e))))))) (q (q (q (q (q (q (w 0x84e01581690222 0x6210bc2f5195d 0x25c10b818911e2 0x84c0b880f7024e) (w 0x44403082f502d2 0x243cd40198056 0x1dc40b787808013 0x5ac0b8879c8057)) (q (w 0x100434e872e8313 0xacc3b680a3149e 0x2aa40b988368427 0x20fc3b78a230f96) (w 0x1e54044821302de 0x6fc19c86c90dbe 0x1d8465b84a10dce 0x2c0b482b30c6a))) (q (q (w 0x84e00c81890056 0x27c43e8a23183d 0x1b7c40c87f70ede 0x1cfc364876b0652) (w 0x85e3e082b30dce 0x18cc41b883900ad 0x20fc10b8521107a 0x84c004816f104e)) (q (w 0x2c00c81890056 0x330c19485a680af 0x18cc02b88af183e 0x5bc3e08827042e) (w 0x62401582130012 0x32a02bc0190016 0x102420182590152 0x1db465181550366)))) (q (q (q (w 0x4dc19780890fea 0x584026804f013a 0xacc594876102ca 0x2a61a88862809f) (w 0x32e31c84cf0cbe 0x18e43cc80a90441 0x13c27a80cb0f12 0x28c0c4879d0056)) (q (w 0x243d4806102d2 0x1db2054c00b0032 0x3544651808703fa 0x24fc19987610a26) (w 0x33b435a89b88197 0x56c29a85ad0496 0x224199800502a2 0x2bc1df83a4826f))) (q (q (w 0x6cc122876d1372 0x2740af81430eca 0x13c04481371aa2 0x62401580cb009a) (w 0x1d8403082f302d2 0x2a420083330012 0x2602b80190016 0x53a027c08907cd)) (q (w 0x131a030c13301de 0x13c42fa81d70732 0x148433885350c3e 0x20d42d7883d0666) (w 0x16b42e78837002a 0x75c04e82528153 0x18dc27885f50d02 0xccc29086710a6a))))) (q (q (q (q (w 0xf046978812815f 0x227c14b833d06a2 0x2bc41e85b7114e 0x2a46f782d307e6) (w 0x5ac01581690b5a 0xa6c34e88390032 0x5bc005883f1c46 0x15c17980050012)) (q (w 0xd4433688628153 0x8657980210b76 0x34c08c8b570ec9 0x89435f40af800a) (w 0x11b419c84cf0382 0xacc31f84510d06 0x2524057842f0e66 0x19ac3e3881915d2))) (q (q (w 0x20d4010883d0666 0x18145f68837002a 0x388c14d80a912d6 0xbcc00282b30d3a) (w 0x1f0400c816b0056 0x15c005883f1072 0x2ca2004c00902de 0x13bc2e2400b837e)) (q (w 0x8601a859c8033 0x4d2015c6910b91 0x15f440340578c5e 0x2be30d87d88153) (w 0xd2065c17703f9 0x1614053413585aa 0x4de17a8570814f 0x11ca0a1c59f0ec5)))) (q (q (q (w 0xc84333414f8b0a 0x5560bb856c82a3 0x16ca0a2c2610289 0xc842b5415b8bae) (w 0x586287836082bf 0x2820b2c6390df9 0x162465e40a1871e 0x4b609680348313)) (q (w 0xafa0d9c5b10c31 0x15f41b740dd81ba 0x84e297835283fb 0x1210bc37b067d) (w 0x69c002421b8546 0x8962c98004834f 0x12114c5970009 0xa84002422b8b2a))) (q (q (w 0x1f603e80048477 0x12040c0810009 0x1dc00240838106 0x1be037800480ef) (w 0x120d6c1ad0009 0xbcc002424b85ee 0x72e0e58004849b 0x120e6c1cd0009)) (q (w 0x6ac00241d183a2 0x6c60d880048357 0x1203dc07b0009 0x73c00242038406) (w 0x82e1058004839f 0x12104c2090009 0x83400242118422 0x7760ef81dc800b)))))) (q (q (q (q (q (w 0xd6a0efc1df05f5 0x15d2106c32510c2 0xbd41b6424f83a2 0x18cc12742518566) (w 0x153c3088714849f 0x267401942538592 0x104c1e0811484ab 0xb3208ac5270a56)) (q (w 0x7e06d811d003e 0x163c0e883a10e75 0x1c3212ec36314d2 0x156411642618c22) (w 0x441ef89c108ba 0xdf40d881ab0eea 0x108c2b982751bba 0x163c319873b0a66))) (q (q (w 0x6ba116c7d506c6 0x29a2133c24b0106 0x1046c9422d845a 0x2c6c2d4427d8f86) (w 0x1a941568c008543 0x73c00842a38db2 0x8b612e822c856f 0x9761a685e102fd)) (q (w 0xafe15281c50d59 0x13fc28d83370da1 0x78a169c63909b6 0x155a0f1c1b10702) (w 0x1c3cc42d59a62 0x24c21542dd8f4e 0x189436042e58906 0x74417382ed0672)))) (q (q (q (w 0x8c0d142f38c66 0x85e2d782168047 0x4bc0958bdf0f79 0x17a44ae801085ef) (w 0x164429980910852 0x2461ce86311be6 0x10e02180470239 0x2f5a023c6dd1815)) (q (w 0x85a17dc8351a22 0xe41f042178b1a 0x85e10b88348073 0xbfe0c7831705bd) (w 0x89429981b11355 0x60c0e8890c8363 0x6b417041838496 0x9cc0ee40fb81f6))) (q (q (w 0x19e15d806705d6 0x8420d6c66b1079 0x77617382ed05f2 0xae417381cb0465) (w 0x2fea139c9350686 0xae611a8191051a 0x148441e883900f1 0x1ee217cc5830906)) (q (w 0x28d410f430382a6 0xc3e41b81d10496 0x92c31982b305d9 0xc3c17c883703a2) (w 0x120c290883d05f2 0x27c1718818861f 0x1f0400a88350b1a 0xbe441b830f0c66))))) (q (q (q (q (w 0x20641c4855685c7 0x6de2d681b71a3e 0x5d411884f50d85 0x206422784d5128e) (w 0x19e43e081b70276 0xc8432f8bc707f2 0xc3c1718ae90c72 0x14cc2418521107a)) (q (w 0xc3a0dbc2f9106e 0x1e3c06842319a3e 0x8c440c80fd08ba 0x19e429981b70022) (w 0x87c19c81c10c66 0x20f417c883705c6 0x94a068c4830a42 0xfe42c68197013e))) (q (q (w 0x18e4190865f178e 0x347c25980e481fb 0x1bdc0ca86c70e52 0x14e462482cb1b4a) (w 0x3f441a80d10552 0xc8410f833b02ca 0x44441c830f05c6 0x120c290883d0c72)) (q (w 0x4ec40c40d185f2 0xbd415982da81cb 0x96c3e080f70652 0x4403b812681fb) (w 0x22540e782bb168e 0xd5c0b4833905ce 0xc84125828912c6 0x39604f80e4836f)))) (q (q (q (w 0x255441a82318b1e 0x6dc141835704c6 0x148441e80fd0642 0x3f6068883f0906) (w 0xa1c136826512a5 0x9963e98154836f 0x85a136c31d1c89 0x347c40c888d0276)) (q (w 0x344449883e842f 0x80c0c28010850f 0x1ffa0c2c06b00ee 0x85c41e420381a2) (w 0x1cd210bc4830a42 0x1aa42db828f16ea 0x744112873a8577 0xaec2fb80e485c7))) (q (q (w 0x3f406888390d52 0x3962418521107a 0xa0412582290291 0x63c14f878100fa) (w 0x1f641a821701ca 0x18840e888c70d29 0x9cc46682e70446 0x1cd419c862f0496)) (q (w 0x20fc3e0821700fa 0x148434f883d01a2 0xcbc170407d8906 0x82a072c15311c6) (w 0x9c413b8209030a 0x3941a182330d26 0x217c4018751056a 0x1f040a988e3100a)))))))) (q (q (q (q (q (q (w 0x148434f80d1107e 0x20d403e80f70906 0x2a3203ec8350462 0x2417a82b302a2) (w 0x20dc0e8828681a3 0xfd431d86d10152 0x21145e3828b0496 0x20e41018c0517b2)) (q (w 0x16bc2c48de101fa 0x120c290883d00fa 0x3960ee81ae80fb 0x3f617481f50415) (w 0x371a0a4c4fd0ac1 0x86c12c41518a2a 0x154a0c2c1ab0112 0x420d5c5c30356))) (q (q (w 0x1be2035c06b00ee 0x73c2504077834e 0xcc403b41dd849a 0x1f44134077849a) (w 0x14541a5804483eb 0x80e126877a808b 0x452104c3751bc5 0x214a08ac32109b2)) (q (w 0x92c097420b8342 0x85e255808302ea 0xa8a118c29f17e5 0x18c5ba86b70786) (w 0x48450e80dd007e 0x1dc406f853105de 0x5440b481770462 0x19e419c8af50b9a)))) (q (q (q (w 0x96628a8483018a 0x9c63b8817702a1 0x1aec06e803f00c5 0x37c1778cab0242) (w 0x31462b827102de 0x5dc3c242738906 0x2bd42e6823102a2 0x1454139833904b2)) (q (w 0x96610b80730c8a 0x96c1e18ae11069 0x4fc3c085a516ea 0x32cc50e816702ee) (w 0x19140a88c6702d2 0x1454022834b0d3e 0x20dc3ce82af0a62 0x314006867904b2))) (q (q (w 0x300212cc2170906 0x11bc26b80271bca 0x179400e427388da 0x4fc09e8ae10a6a) (w 0x191428a8c67127e 0x5446338cb302ce 0xd8c32285150696 0x341e6889903ee)) (q (w 0x7610b82590e8a 0x137411f85410a0d 0x57c3e882cf1506 0x4f606f832112fe) (w 0x18b433c8b891ba5 0x1734118413f8c8a 0x2e240bb8c670efa 0x191409f81678cf2))))) (q (q (q (q (w 0x2064039881d0b06 0xaa4616401d803a 0x92c0ba8895024e 0x28743c3413f8106) (w 0x37c2988a8702fa 0x19e409f879b02de 0xada09fc09f105a 0x49c1738cd101d2)) (q (w 0x5d4041824b0696 0x134429782a0847f 0xc4422981c504e6 0x37401f8aa3055a) (w 0x37c1778121152a 0xc6411f879b02de 0x20ac416813f063e 0x213a09fc09f104e))) (q (q (w 0x160c41b842b0706 0x4fe09f857b1132 0x7d441e813d0f39 0x7409f423f8a42) (w 0x122432a800e827f 0x170c0c2425982f2 0xb9c0e78314830b 0x92c1a58175024e)) (q (w 0x1f3429542778106 0x5c42218c1d0a52 0x9de09f8276850f 0x3c4ef85170585) (w 0x5dc15581610aaa 0xce414a825f16ea 0x207c33c8a8702fa 0xa2e3be862f103a)))) (q (q (q (w 0x145c04e897302c5 0x58418b800f030a 0x1df46e781770516 0x1914006881b19a6) (w 0x21c204ec34b0c5e 0xaac183811f016a 0x2dd46a186e3016b 0x1d2414a80d503a6)) (q (w 0xf0c543817d124e 0x5bc29780e70426 0x18c06a8120823f 0x365435d86ad050e) (w 0x84c1e1811f1042 0x5bc2978b1b01ce 0x207c40e8679013a 0x17c44ef409d902e))) (q (q (w 0x378415583210aaa 0x258c12f823716ea 0x37842d78c8902de 0x258c12f823716ea) (w 0x2744118c8902de 0x19e440c82770f32 0x4fc40b881d103e 0x102c5ba401d803a)) (q (w 0x78a04ec26d0596 0x160c00e411f8452 0x326a00ec13f103a 0x4fe29782130726) (w 0x51a00ec01d0405 0x249c2e8824309a2 0x58e1188c1d1b22 0xfc20c2c36b1a11)))))) (q (q (q (q (q (w 0x18120f1c4d50cb2 0x80e345896b0b96 0x9de26c89891af5 0x209a143c4490c2d) (w 0xb2a145c8371a36 0x136c54041d983b2 0xa8e0fa879c8543 0x93a155c53f04e5)) (q (w 0xe7411581d103e6 0xcb450741f3803a 0x143c12e83430c4e 0x25042fa800f1322) (w 0x303413a86450356 0x8ac00685330706 0x6ae0f9823f003a 0x84412283b913d1))) (q (q (w 0x8ac041824b04ce 0x6ac476423f83a2 0x8fc0f9879b013e 0x41a133c00d003a) (w 0x1784002877f0436 0x189c439818f19a6 0x2a8c17883110c4a 0x19141a58055007e)) (q (w 0x9d407381210236 0x20a409e816f0a7a 0x18ac006809f104e 0x1606f801d03a2) (w 0x34440fb80350271 0x8ac13381ab000a 0x72002c1f3003a 0x632073c00d047e)))) (q (q (q (w 0x1ec008410781be 0x86c05c413d80de 0xac2044c1770112 0x74159824d03a2) (w 0x1ca10dc0050357 0x39c172423f8ca2 0x7cc40b801d0ab6 0x16bc01142678436)) (q (w 0x1bdc6f0828f04da 0x128c11b82890dc2 0x8e190816f02fa 0x9d401180e70f31) (w 0x207c0f9881704ce 0x39e0d5821b1032 0xd3404d823b04fd 0x2cd20d5c5e1039a))) (q (q (w 0x7361118349194e 0x233457a8029015d 0x2be0ba81508053 0x2dd41f883c3028d) (w 0xc7c18c84d10872 0x2a341ae85270a52 0xa6c09880c50ca2 0x191405741f38b1e)) (q (w 0x14540e68028815f 0x3405781df0696 0x1afa014c64501ce 0xf740ac80b104de) (w 0x1fc06584490116 0xfb40f981710efe 0xa1427a800f0bea 0x19e40ba84891b56))))) (q (q (q (w 0x20ac317834b001a 0x2be09880e70c8a 0x7cc0bb84f51b55 0x5bc61b8a950efe) (w 0xd2c057822701be 0xa441588270c5e 0x39c33c86450262 0x20ac1f48b748053)) (q (w 0x18f42c78d1f1012 0x197c0c885a30c0e 0x9d426c832107ae 0xa4073867900e6) (w 0x1cc022828a80e7 0x11c2014c0290d3e 0x3552022c2cd097a 0x1a4008808f076e))) (w 0x3640e2406980ea 0x1d6249802880e7 0x2be2ff85ad0a69 0x98c17f0b9a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,1148534458916708392),(3,16980287575),(4,426017),(5,118210252128295),(6,163),(7,14631420108),(8,9798992004),(9,468429890006655012),(10,15504023604),(11,172883881487317051322462194099994940014617),(12,139103053660244),(14,140203169316904),(15,238718269719232517),(16,8322375767),(17,37782843009597784302354457),(18,32039855012066195602448405),(20,1148544363044446261),(21,81922609545268),(22,21104030036375405640077221287522828320),(23,8412152194057900466201),(24,55531041890309),(25,314468808468245914489305841670),(26,8322211925),(27,9297843589432784191512),(28,972895727750684820),(29,83569930567704),(33,39034340671495),(34,584377824689260301902013677588),(35,118761551675525),(36,32039153918680209994088487),(37,74357498132406382861107335),(38,122057334734993),(39,936843840987472007),(40,4686036002956273688601),(41,628938224498873528224683458695),(43,17181958363),(48,990895282853142580),(50,8523595823),(51,74357424376948685458685993),(52,122060220276873),(53,84122438541352),(55,9195020328),(56,495453137172578349),(57,50583239565331),(58,9408807868070256877621),(59,139099831173160),(60,4686036002956743860311),(61,9195003944),(62,10268442711),(64,9731907624),(65,10268778536),(67,8117414157132810461236),(68,936843839980765224),(70,118209446797447),(71,122060220711059),(72,9371986446866953461906),(73,1139537709519003701),(75,116008745599028),(76,125908847075475),(78,20937876497287605657161592192580812820),(79,6980034645),(80,572025879065714767),(81,105013562023960),(82,311998672742943428263587184681),(83,56631425884201),(84,56631627538511),(85,2150183033803548788914180938383385),(86,69825901322327),(87,9335043396576530464816),(89,309522188201440358895484256325),(90,220006419373414673425703419377873700335972738389835782),(91,5172638428141446196029594300121212),(93,125906698272808),(94,572010484829118496),(95,45944494303102277114994712),(98,876630),(99,76472749417889753648914594),(100,1031442526463115316),(101,13758505095),(102,1144053407936053374),(103,1139528367697166352),(104,689119468101992489),(107,21103644626026186526166588562144960530),(110,382835107062423557),(112,688374454119786135678038908934),(113,631424986976139913159822000214),(114,9076843020544860291112),(115,17114497064),(117,84122639949876),(118,314474553411792001818159595581),(119,10000425012),(120,14295408774),(121,959348643239198744),(123,10268876852),(125,6936804518167793008680),(126,4990047223805073521080934774095912),(127,117108257234996),(128,10000310324),(130,1031441972680376372),(131,4612172460519162552345),(134,3689614556259667820550),(137,144295842370696156139767130471917680738310),(138,563003285439946784),(139,55528894341140),(143,9298190418837270208552),(146,8214690355266556165292223898001429),(150,572010484829167641),(152,5172640916414711788535594158456880),(154,436896998315434009),(155,127003861884980),(156,125358687723606),(157,15369674905),(158,9799016488),(159,54172004114181457149778607419490041881),(160,69825095983126),(161,38085258954455229361668140),(162,572014334193311791),(163,37480722248671019093557292),(164,4685936918815997894663),(166,1067471872701546632),(167,56630217924649),(168,1148555359369748640),(169,125905154768936),(170,990909028627521670),(171,68727664648261),(173,4686036005705858367546),(175,68726724927508),(176,9408947489558740058272),(177,2515276313514508132453979535908881),(178,69827377463343),(179,631424985832324657855748382804),(182,9297843639466133823521),(185,572014334193418278),(190,53330340872217),(191,1148548762367148222),(192,56631627399206),(193,127008022667304),(194,468429893161099341),(195,175654130839355399),(196,68726255484964),(197,9445872506202891190434),(198,563009333559468052),(208,8389484597),(209,10773348923201055662084),(210,10773348927599370608644),(211,95118829191208),(212,139103523487844),(213,1148544910317723688),(214,8322285655),(215,8560118003803140194344),(216,1040457422299242536),(217,3837377673228705988649),(218,8449455560357066211380),(219,4612154448317528793129),(220,125905155432500),(221,9298203974172413665476),(222,572014334193680454),(224,127006345150599),(227,53330340814865),(228,727940178934704265738620092457),(229,11745419304),(231,11208286248),(232,15503515688),(233,1769943792292634630),(234,4612172464368526991401),(235,122609976574048),(236,9408695262680168439828),(238,118206560108584),(239,101715026550825),(240,117108995465268),(241,2535558723117901494404503977721900),(244,14352138904777051815980),(247,3837161480653973397512),(248,77077470410954770918572084),(250,14362550368),(251,563003285439946777),(252,15090008667724762652704),(253,68723033874473),(254,12027849149842931236942),(255,468429893160902701),(256,563006585048571945),(257,2535568627545315970525646723334188),(258,69827176153135),(259,8523825199),(260,97927603525213386760093700),(261,16912310325),(262,38388006927186405009727496),(263,37480722248666069948809260),(264,8560118009300832550952),(265,463926289104052231),(267,14429659176),(268,97926828775478587331739657),(270,414377898989232148),(271,69827377479733),(272,563017030140862524),(274,128108608659496),(276,15638241320),(277,15638257704),(278,1135034660587274345),(279,391835709247488007),(280,60480119644177),(281,102266259734690),(283,68723033874464),(285,97318524297256),(287,17114521725),(288,8560320682276428357652),(293,12416393256),(294,12415565864),(295,1044962122311188520),(296,117110606078004),(297,2109620688964945342835172097466404),(298,314468809722678559645355941906),(299,127558852821127),(300,1148530067917447313),(302,140203236507823),(304,30226281675577079130800132),(306,959379982945230982),(309,29140346839060),(312,77078245408415586659270672),(313,2028481146425487577725284613660692),(314,138552828133500),(315,563003285440004116),(316,144128933514870791),(317,8560329704323990151334),(318,31133566480214698580189191),(322,9408965512752537256096),(323,14631444625),(325,126458199277653),(327,68723436593188),(329,32988368936977),(331,572025879132758064),(336,68725986926624),(337,14362083352),(338,1824004580007124998),(339,262473513614020486333089488900),(341,2129893194443745929845020870090772),(345,1466420),(348,6789131459442910797865),(350,118761551708293),(351,14942277077601376845828),(352,4685945929314459148375),(354,9335092958718191763509),(360,307041169856085833996399394848),(361,21104029996760719920057772523102093356),(362,71335072956957909446852756),(363,51682885181459),(364,12349464742),(365,846777896961998900),(366,684615318920396824),(367,846774597487591476),(368,846777896022474804),(369,127008962560040),(370,1139494275454263349),(371,12752191654),(375,382835107532316694),(377,8523224494210546327592),(378,12416393268),(379,7969961814928219381892),(381,1026889440960217148),(383,801722101626470437),(384,68725651234869),(385,1031425479670136872),(386,139649050722388),(388,37480722248663321169739820),(389,76170443977821176980406325),(392,29139474259987),(393,68727664451629),(394,84122639843412),(404,103915527094324),(405,66498742345049960996716628),(406,139100905914530),(407,12684992564),(409,16980090932),(416,12819243173),(429,69827377856572),(433,138553901154409),(440,139102516428953),(449,8560320643241886785589),(451,8560320688878397751429),(467,1459226208289464324),(469,138003206561990),(470,4685941421315644063776),(472,572025878663045173),(476,17114325164),(477,113263389139078),(481,468430992873742368),(485,97318457409577),(486,126454038601752),(490,77380587480733295253758150),(491,563000534983155748),(492,1837526928123871308),(494,923326994321678470),(496,972865490711117970),(498,53330475032593),(500,468430992672546863),(501,68726725288027),(507,572025879065796695),(509,309517956887257701553426268201),(512,138546787024920),(515,382838957635182617),(524,17114554581),(527,3318039),(528,968383332164452484),(529,127008962699430),(530,68726389776452),(533,139103657705574),(534,2515291169097210935354792943665196),(544,828732157404700766),(571,4612140932571314167849),(574,468430990793498671),(579,139102651064482),(580,140202430939289),(582,572016533216559145),(583,563003285440167961),(586,671106171855609901),(587,15089828494601804316697),(588,68722496970784),(589,69827377799260),(590,122060287959238),(593,15053106172381041975328),(599,140202632470741),(602,3984965145965395329103),(603,32039855012066195602448388),(604,52232909922324),(612,563003285440143392),(614,490925348289355796),(625,12839492372788973043793),(629,1139532216055480416),(635,8560329696077518274695),(644,828760199112147046),(652,57180980633648),(656,16980295776),(658,1819524076835520565),(664,46733204037657),(669,4501496501875354517541),(670,454917993894682649),(675,3837197513300155637798),(676,14905541226987667136544),(689,468430992605634639),(693,563009331076177940),(695,38387305919409498479829024),(699,1071984270166909094),(703,1842040974185308206),(704,1148544910921973935),(717,309517049934625042407281074196),(722,4160954385),(735,13429788191944442740780),(739,999912929481719953),(750,53332153114644),(753,1148548762098589886),(755,140203236384913),(757,1787975236655292420),(762,16980353230),(768,28412966872728175315566596),(778,495453140394188877),(807,846777896961876020),(809,563005482315620372),(810,1148531717184946321),(813,14430101657),(816,4612172457768235868181),(818,572013784035155990),(820,130857387409543),(837,68726725238869),(840,14295408692),(843,1153061708313116862),(848,69823325080296518278488088),(849,572010484829167686),(850,216055242866692),(851,218254266122244),(853,1751958533056086060),(854,222652312633348),(855,1153060608666992819),(857,130300516933668),(861,3318025),(863,9335043388883439091857),(865,999894786331918496),(868,12819202210),(870,38388006936213947444461621),(871,101163593424990),(872,32039854985043497118449708),(873,9335074939369866657940),(874,572013780746477605),(877,3252517),(879,101166680678452),(880,3350821),(882,3252519),(886,1769972931565568044),(887,1787960941393371154),(888,1783483730447679532),(889,549493036112060435),(890,1819512527466643500),(891,1842030525603495980),(898,2990397),(900,7315234848),(901,932341890627543176),(903,139100570034228),(904,17114013748),(905,3252549),(907,3318085),(911,3252551),(913,3318087),(915,1824016129241759820),(916,224307217989731),(917,8522832658500157775897),(918,140200484683942),(922,68723637919792),(923,14905541226987331616800),(924,3318097),(926,238713322386694149),(928,3318109),(933,3318111),(934,139102651064468),(939,3285357),(940,1148513574035144756),(943,4649056922773817229351),(944,14429610036),(947,1143994578694602878),(949,7859141735599918301236),(953,2535563673064669874986708757757996),(954,9298203974172413624516),(956,1026922426577354792),(957,17114267700),(971,98531513050719486512644174),(981,968358592548855860),(983,1062977070777933923),(984,1031425481684066356),(985,68916741540233903724462132),(995,140754468642868),(998,1837528577726980174),(999,135251675521076),(1000,46733271146501),(1001,14832804046),(1003,846779545021481100),(1013,7231862348606625349765),(1016,16979796020),(1017,1134998374019203124),(1021,139100570148916),(1022,9334881247200346013720),(1024,959370087072161844),(1028,68723637919785),(1029,262461424171356899304313880582),(1031,4686036005156035575912),(1034,68726859538473),(1040,1819512527668027438),(1053,4685941425714831745062),(1058,68726725247029),(1061,135252682154036),(1062,307041169819174328701557522452),(1066,10402971780),(1068,1144041314314805454),(1070,122060220809369),(1073,69827377741886),(1074,51682885672982),(1075,8154424768003639320629),(1077,69825297276990),(1078,3837138962656105013255),(1088,69827377725500),(1095,60480052396080),(1098,17114267826),(1099,572024230133956655),(1100,15436906601),(1106,554003234286264358),(1107,69827377872958),(1110,122060287959175),(1119,626473224678572532830096982048),(1120,96113661366432238636785710),(1124,135252279705663),(1131,9445872502353861918882),(1132,77380587498732848208527522),(1141,1108004270019068039),(1142,125354526973976),(1144,14094074003),(1145,1745043),(1146,1071984270166769830),(1152,9297843613625530097688),(1154,468430992873914404),(1156,1153060607593250925),(1157,69825498669118),(1162,69825901346878),(1169,972865490711117969),(1170,162179173105668),(1171,4026736657),(1173,1044961022799683748),(1183,16980336855),(1184,1139538264443338957),(1188,468429892288651341),(1189,6510329873),(1193,3837377660034230853670),(1197,69827377856604),(1199,4612176960270029504558),(1200,9408947493954839863391),(1201,68723033899040),(1202,8389607469),(1203,53332622442513),(1205,59380607868976),(1206,436871705521209361),(1209,1148555360443424943),(1214,553977392339886100),(1217,68725651185684),(1226,55528894308390),(1230,391835709717291015),(1232,69825297104947),(1240,69826236973103),(1246,9076626781235178807316),(1249,936832844864536709),(1250,9408974522152426127550),(1259,130299510718512),(1265,7674638264415596716168),(1266,69827176489054),(1270,118761685827731),(1271,1031448570488528965),(1278,127005942497455),(1280,68727664844860),(1281,4649079464411789738028),(1282,563007134804508708),(1285,1071953480082833553),(1289,8560329672983143260247),(1290,1035944471051493460),(1292,139102651064525),(1293,69827377815646),(1294,29140078297108),(1306,12349390911),(1308,2109620692289712716710386317246500),(1313,8117414159882596286597),(1318,1134986279256465449),(1322,32040223973969267557703684),(1331,139653278580841),(1333,125358553505876),(1335,468396903651024913),(1338,563005482785480745),(1342,4612172464368527310884),(1345,382843355748802580),(1347,53330475188249),(1350,4026867744),(1351,752158315597078564),(1353,37480611392548597437677612),(1354,53332018831392),(1355,1837526928593731665),(1357,123315119569141137683497041),(1361,387322213545590788),(1369,69825296998447),(1371,1112516666678870180),(1372,53332421550148),(1373,572010485097603104),(1377,4501460462632102674469),(1378,77380661294717436913385520),(1383,68727664844845),(1386,1139548160517644476),(1390,309517049787042102961060036652),(1392,9335178527112722497698),(1397,572025878931578965),(1398,15053020599040051159118),(1400,382845004546236437),(1401,69827377799228),(1402,9408965508355497582782),(1403,3984965149810598518789),(1404,127008492937429),(1415,468430992672219143),(1417,382828510462550021),(1421,3837386691975785865248),(1424,1135029716073300092),(1426,6494042131851214160008),(1428,118210252128422),(1431,8523702366),(1432,8523595835),(1442,69827377455136),(1443,84122639843424),(1444,3099287204209620992004),(1449,3837377657284981891077),(1450,15503909077),(1458,563003286044188704),(1459,1139515171947372722),(1460,31435797989182994966487072),(1462,69822142816288),(1466,4649056922773817245740),(1468,118761685926023),(1474,14942434715138039472204),(1476,1004420928631717972),(1477,563007134804607024),(1479,436895898266763281),(1482,8560329703775375245478),(1483,3984965149814424215629),(1488,1108004270019068111),(1489,9335178522163913654445),(1502,1643868844672458756),(1507,68727664902197),(1511,7674633752568625463432),(1516,563007134804508725),(1520,486445940870610961),(1527,572014334193680422),(1536,88255274419400942389723140),(1537,59380540940324),(1538,68726255165481),(1540,15503335559),(1542,1148545463832297679),(1548,70125593703468927250366550),(1549,1062977070777933988),(1550,59380608016401),(1556,454892702778163205),(1557,4161085472),(1559,53332622385169),(1560,118761685901447),(1562,69827377815614),(1563,436871705521192977),(1565,3837386660635610390535),(1566,454892702778335252),(1571,60480119504937),(1579,6510067729),(1580,135254628827351),(1583,4161241129),(1594,1139548160517439581),(1598,468400752277233669),(1599,32040297616812779986280454),(1604,563003283896442905),(1613,88859885128367218314510342),(1620,69826371084375),(1623,828750302635262097),(1629,168797668231353643618488548740134722387972),(1632,1819524075560017952),(1635,1148519071995002912),(1636,1144040764491153513),(1637,125908511531156),(1638,69825901387870),(1640,101165808427141),(1641,1139548151658323985),(1644,572025879535558743),(1652,70124929273875415987716167),(1656,486444288650321940),(1660,1130524467044843668),(1669,876585),(1672,15301681248),(1677,6912925781),(1679,5839167529),(1681,5922721126019523290836145675747332),(1685,68727664771117),(1688,1022438075987951764),(1689,53332622811168),(1690,118759605084256),(1696,885524789128048197636),(1697,1475820599486753849348),(1700,6778708053),(1703,38387896242240906133602348),(1708,932333093527847048),(1712,572024230133956687),(1713,55528894382125),(1718,53332622827552),(1721,88859885123836129285840932),(1723,3726656680787848798228),(1725,563003285440184340),(1726,172881056756119169842808993604425834897447),(1728,572025878663061566),(1729,68726724976693),(1730,8117526762517664243845),(1731,436900846203306001),(1733,22541666254865),(1736,53332488167441),(1743,563017031013433421),(1746,1819524075560099884),(1747,76473265944723366846775390),(1749,77078245480481431733387424),(1767,139103590523025),(1772,53330475089945),(1776,8389492795),(1777,68725584339012),(1780,16845881510),(1781,3837377684775725506565),(1783,8523726907),(1785,130857387729111),(1791,490945691066671136),(1794,139103590605013),(1798,38387305919409498479910956),(1799,8389115949),(1800,495453137709432877),(1806,29140078370836),(1826,32989308690452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d412c83dd0d7d 0x4c42ef85f482b3 0x7161a5813182fe 0x1a1c2ff832d1211) (w 0x22520e6c5cd0bc2 0x18ac1ce84a50c4e 0x1d40ef80290a2a 0x373c007407581ce)) (q (w 0x1b0c1968ba283e7 0xd2c14285f504ba 0x250210dc6450c56 0x4a2113c5330b22) (w 0x1b4c2b98579076a 0x26540f681bf00aa 0xf741138829032e 0x3c10d81cd0cd2))) (q (q (w 0xd2c24482850bea 0x1914014862b001a 0x347c2c781750536 0xe0a02ac07501ce) (w 0x209c60288290b22 0x15413a80e71a3e 0x20a202ac0750052 0x179c4ca85f515c2)) (q (w 0x37645ba825b04c6 0x191414d85311c3a 0x20b4014800d0cf2 0x37c4138c370efe) (w 0x347c03a80550f36 0x1644022412981ce 0x35ec2d688290c22 0x9d426c81070ca6)))) (q (q (q (w 0x1543cd80df0252 0x39c68f8029104e 0x24663402980ea 0x39c14d82b305ea) (w 0x1c1419340458052 0x17342ff82430b7e 0xd7419c82fd15ea 0x15614d8a8d152a)) (q (w 0x15429b802f04e1 0x334c02284830012 0x191401480e70b1e 0x1d63ab85be80ab) (w 0x2a4c19383c30e06 0x223c2ff83f30486 0xce417e8af50b9a 0xa6c2c78a8d06ba))) (q (q (w 0x19140738d0b0012 0x15602a88370052 0x152083c96b0889 0x2ef455c40558a2a) (w 0x10e412181470b7e 0x1a5a094c88f0bfe 0xce409485cd1642 0x37645898537152a)) (q (w 0x1a7c017816f02fa 0x15441e87a7109e 0x120c01486790536 0x15602280e70b1e) (w 0x17fc2d685f50ce9 0xce40bf85cd0bbe 0x154546835d062e 0x1914073858f0536))))) (q (q (q (q (w 0x5fe28a80290012 0xa4241872b00a9 0x1140bf87a7107a 0xfea022c23f01ce) (w 0x13640c684710bf2 0x10e46bd84510b1e 0x378c4f7868a80ab 0x40452182de82ff)) (q (w 0x63619781b48203 0x38a0dac0091519 0x19143bf85cd1b9e 0xa6c13a81630252) (w 0x347c413882b0a6e 0x7c20b1c0e70b1e 0x1545ba80d304b6 0x19e40b1848f0646))) (q (q (w 0x2a54159862f001a 0xbc19c8a8d05fa 0xd74388879b1626 0x20b400488270536) (w 0xb6a02ac0e71a3e 0xc5c3cd82f5026e 0x2402a835f0e56 0x209c01482b30536)) (q (w 0xa60738d1f008a 0x1346d583350261 0x1df40b483391712 0x19e40e38a8d18be) (w 0xa6c40c862d001a 0x39c014858f0c8a 0x2e240b38daa808b 0x191431686790672)))) (q (q (q (w 0xa4073858f1046 0xd740b4815080ab 0x1914073829b00aa 0x71202ac0291046) (w 0x11418b80551712 0x208c14d88190cf2 0x8fc07380290b1e 0x1d8425583e0808b)) (q (w 0x280a02ac17501ee 0x71c1f287090632 0x163c0b88c1d0462 0x11245e781588263) (w 0x1fc12c80cb0116 0x4c43be81790caa 0x39c40f800d0cf2 0xa4411834b1032))) (q (q (w 0x52c3f58854826f 0x9bc1e58247048a 0x112418a80b90162 0x22c065837900fe) (w 0x12243be8655001e 0x3014098881b02ea 0x39c40c881f0cf2 0x2c609b80290696)) (q (w 0x53c2ff843f0b7d 0x2dd417282690786 0xc7c18c88230eb6 0x5bc0be8963092e) (w 0x163c40f829b1bb2 0x206433c80b10f32 0x114014881701ce 0x17fa05cc7110163)))))) (q (q (q (q (q (w 0x9a41e1870300ea 0x1d617e8a93064e 0x300c4b981f31035 0x8d4121823d0eb2) (w 0x156c0bb816100ea 0x1df46ec8339001a 0x22fc21f881f19a6 0x1914058817d062e)) (q (w 0x1e640b7858f1046 0x2064073829b0172 0x6419540758052 0x207460485e70056) (w 0x334c18b877d00ea 0x1e6440c829b02fa 0x2c4073858f0172 0x18bc01488230c8a))) (q (q (w 0x98c40a8d228057 0x1b842bf8c7d04d2 0x5f4251859b0646 0x163c14d8dd902de) (w 0x2e43cc802b00eb 0x11440b88190162 0xa601480e7103e 0xae0fd83230369)) (q (w 0x116404800906b9 0x11bc61e84d706e9 0x2e61ba846e8163 0xb7a073c19704a5) (w 0x103c00741318d22 0x52e2578028826f 0x546190816f1519 0x1d9a0a5c5150295)))) (q (q (q (w 0x1a120acc0e901ea 0x1320b0c67f12fa 0x170c49f800f0a26 0x19c20b1c00d0b82) (w 0x8c20b3c61f066a 0x5a64a583e50cfa 0x1d9a0bcc00d0315 0x2bb20c5c63500ce)) (q (w 0x6d627f851d03f2 0x74412786251651 0x7361128552838b 0x3a09bcdcf026d) (w 0x8ec59241f18116 0x86e480879883e7 0x89e18e83250de1 0x2de45d080470021))) (q (q (w 0x129c22c863511e6 0x8fe62c800e808f 0x8ca03dc07b023d 0x34196411f801a) (w 0x90e00683288467 0x1daa122c00d11b1 0x343644247801a 0x966006875884a7)) (q (w 0x2b8212ec00d11ad 0x340264267801a 0x9b600686be809b 0x121a137c00d06e1) (w 0x341ee4271801a 0xa16006842084ff 0xae2063c00d018d 0x3407e42af801a))))) (q (q (q (q (w 0xaa446489a0801b 0x4ac074806a81fb 0x1f5c08f412b825e 0x132097c1f30466) (w 0xe8c28984a502ce 0x18c40b181790bea 0x51e27c814682c7 0x59e2f38c0904c9)) (q (w 0x7320aacc0902a9 0x8942b941798a66 0x27120e6c53303a2 0x49a0f9c1d11bd2) (w 0x92c0ba88f300d6 0x13bc136406b81f2 0x9960e782e6844b 0x91611d82330489))) (q (q (w 0x1f4a158c63f0e4d 0x136c3b942b58736 0x209409a883e856f 0xae63308a7c826b) (w 0xaee27a851f1589 0x1c9a161c1651015 0x1bd426d84d31ac2 0x18e418e849b0b5e)) (q (w 0xbe611c8e1085b7 0xc1e2ea84ff0cfd 0x213a0e6c6330399 0x2dd4404430f8856) (w 0x9ac36a82ce862b 0x101c15382ce863b 0x15940248566854f 0xba60e582e88647)))) (q (q (q (w 0xc762e782f90639 0x1cd414485f10645 0xb2c2db860f013a 0xca6003885a864f) (w 0xd6c6d283f90249 0xc8410f8881041a 0x63c0bc879e824b 0x57c16785ad0b5e)) (q (w 0x26f462f41798642 0x21440a5882a841b 0x216c0a58830843f 0xcb60e88a128657) (w 0x20e2197c483061e 0x20fa198c59f19b2 0xcde41383358296 0x5160a2833d1bb1))) (q (q (w 0x15aa19fc3191c89 0xd5a192c325099a 0x18121a1c28308fa 0xb32083c309020e) (w 0x9e408d43458a76 0xd36115857684f3 0xd4e2d88b970bf9 0xd5e419874d1049)) (q (w 0xa7c4b384430759 0x48413c80e086c3 0x332c50a40e18236 0x206a1b2c30f1082) (w 0xd940e68829008e 0x18fc54b43658b9a 0x15bc54d85fc86cf 0xc266f786f70612))))))) (q (q (q (q (q (q (w 0xc2421f8dff0bf9 0x11c50a436586ca 0x914505436b861e 0x20c43bf84ef044a) (w 0xdac0e8834d102e 0xd9c29442458b9a 0x185437b856f0cfe 0x37c1b282451bde)) (q (w 0x107c1b080e101a6 0x5bc34e8cc10d76 0x73441a42458cf2 0xe740e888f4839b) (w 0x17341a6c8270456 0x10f41584365906e 0x180c60085b1068a 0x16c15680c30bfe))) (q (q (w 0x1aec070810f053e 0x9e4090811b083e 0x2be441342b18db6 0x104c21643459032) (w 0xd1425c8505079e 0xd5410e436789ea 0x12e439384e10a32 0xd9c1a2853d030a)) (q (w 0xd94158816109ea 0x1bd437887430e9e 0x91441b833f0dee 0x9141a68836830b) (w 0xd3c4eb8da6843b 0x19ba158c685062e 0xdcc2a185ad0d3a 0xac416481a306a6)))) (q (q (q (w 0x13ac46086370c0e 0x13d421886850cfe 0x19e441e83451032 0x1c6438386db0b9a) (w 0x37bc37b86ed0de2 0x37c06d821d0b9a 0x6161228837030a 0x13bc3bf81ab04d9)) (q (w 0x315c07041a399a6 0x1bd420f86bb16ea 0x52c41441ab82de 0xcfc0d5421d9092) (w 0x20641388826848b 0x20fa164c32b04db 0xb24002c465000a 0x42122c185048a))) (q (q (w 0x209a0d8c1b10132 0xa40a586450346 0x91406980df06ae 0x6160c2821f0656) (w 0x180c28c80170409 0x26c42eb8065067a 0x52c43340178512 0x1abc33a869d0052)) (q (w 0x18cc6f482f10b5a 0x9a418b85ff03a2 0xa246ec817d0672 0x68c002826c8347) (w 0x61400b821f0656 0x1b445c28d86800b 0x31400241859042 0x1c9c2b78d6c800b))))) (q (q (q (q (w 0x20740d1cabb152a 0x81666088991c0a 0xab418880c30555 0x91601f80dd1546) (w 0x213c41b816f0409 0xb8c40d4205800a 0x162466081a304db 0xbbc12281208557)) (q (w 0xaaa122c16f01be 0x140b7839d16aa 0x27b404842ab840a 0xe740a584a71a22) (w 0x1b5c0f4835c8123 0x18c1308c01053e 0x48435d803f01ba 0x14c406f8cc10236))) (q (q (w 0x13d40e88b9480c7 0x18c0e685cd02c2 0x1624048826d01be 0x814155857b073a) (w 0x299a031c0c5000a 0x52c1ce800505c6 0x6c2031c063043e 0x4e4048c53304ae)) (q (w 0x15ec122881709de 0x18c418882b000a 0x6b2002c063104e 0x120c187822b065e) (w 0x24460687d280c7 0x350a048c22b0a66 0x13d41548c2f1852 0xd2c08481f30e5a)))) (q (q (q (w 0x74409082790236 0x177c2f1413982de 0x42c65d4161981a 0x1244293852908aa) (w 0x1a541c684f50916 0xddc6988cf9049e 0x5843e9800f07da 0x9d4010834b0832)) (q (w 0x34c241862b0456 0x211c34f813901b6 0x5bc24182750122 0xc3c031885b035a) (w 0x16002848305ca 0x34c06f874d1039 0xc7c0be88368273 0x736427813904d6))) (q (q (w 0x18940f4c2531651 0x8ac11a81d1049e 0x73600281cd073a 0x440428103025d) (w 0xb12042c17711e6 0xb3c1b48829031e 0x205c06f8a83022e 0x1dfc0408c09010a)) (q (w 0x24c18f82350526 0x40e0e6830f000a 0x211c0ce80131ac5 0x216c0e8822d0122) (w 0x40c418827500c6 0x140e6830f0456 0x4e28985c6800b 0xafc15680c30161)))))) (q (q (q (q (q (w 0x107c38b803f021e 0x1cf408d8121103a 0x20dc0b782710a92 0x120c06280050272) (w 0x149c05c84e280c7 0x18fc33d85291a66 0x7943948dd90c26 0xab418880c3187a)) (q (w 0x46c090803f0066 0x1d0438b81f90e7a 0x7ba048c16f0a92 0x35401980590b1e) (w 0x314019c16f0122 0x9e2058c0050906 0x21ac16586a706a2 0x1414426861108a6))) (q (q (w 0x41c0ca83cf07a2 0x1d2c37281c91ae6 0x5c37a86f10e72 0x362c062858f0536) (w 0x120c40c8103867e 0x37c40c413996aa 0x18c5aa80b10272 0x265410e4063800a)) (q (w 0xc640b18b7504c6 0xa6c546869d06ba 0x5bc06f8d8b0f1a 0x20940a58483018a) (w 0x120c0a5821f16aa 0x52c0028063107e 0x21b402e892480c7 0xa442c781ed1ae6)))) (q (q (q (w 0x6441888191042a 0x40a02ec063000a 0x208c06f80911c3a 0x214c427832b16aa) (w 0x176002848300ba 0x14413882d0065 0xce02e830f0126 0x219c02f81550efd)) (q (w 0xa45468121062e 0x1dfa02fc16f1066 0x219c163815514de 0x5bc546805f062e) (w 0x209c2c788330052 0xc3c00280330126 0xb5c12a403380ba 0x6b402fc4fd02de))) (q (q (w 0xcc4188853000a 0x13ec3e6406380ba 0x30bc6c88be1092e 0x20c43c5816d149a) (w 0x142c7805d0066 0x2a3418b81668123 0x5bc031885b0122 0x14187803304ea)) (q (w 0xcc41881ad00ba 0x84062400580ba 0x14bc58d813e8067 0x43c02d82ad1802) (w 0x1c8c36d86e501c2 0x1bd437886bb083e 0x287408d812104f2 0x7c202dc16f067e))))) (q (q (q (q (w 0x224129812f0026 0x24fc0408177050e 0xd8402d877d01a6 0x33042c180170346) (w 0xcc138848302de 0xf0c1394013800a 0x16c15680c30622 0x37401f82451546)) (q (w 0x209406f82ef0242 0x52c019801304e2 0x4e0b780050906 0xf411282230109) (w 0x33041b086ad0efe 0x34c06d80d5000e 0x4f40b7814500b6 0x5e2c1800711e6))) (q (q (w 0xfe40b80df00b5 0x13f405e80ad05a1 0x5bc0a2803f006a 0x91440b403f802e) (w 0x2f416082d080bb 0xfc02e803509fa 0x4c002816f002e 0x8441640178066)) (q (w 0xf0c133821c8043 0x19140b781ab04b6 0x5bc19f8a1d1066 0x278a01fc00709de) (w 0x5dc11282870476 0xfc06980810832 0x20cc3228cd30efe 0xfe0108583000e)))) (q (q (q (w 0xfc02ec0290199 0x4e0028013002e 0x10fc21c81fd0611 0x173c546888f063e) (w 0x152439185870536 0x161c18880d6802f 0x2db402f8016807f 0x4c002803302de)) (q (w 0xaf45bc818a802f 0x2952031c459094e 0x135c268821d026e 0x1cc49f8c3d08de) (w 0x2a8c3c682ad0186 0x37c1778d8b04f2 0x52c0628063104a 0x5bc39e855b0906))) (q (q (w 0x2dd413480ae80c7 0xd7418b831f0632 0x174277829b151a 0x161c0b780630042) (w 0x1400981df002e 0x75c063849c8027 0x60200bca19094e 0x8606f804304fa)) (q (w 0x161c0e188a5040d 0x17641c940638b9e 0x183c039c3231936 0xc000810f003e) (w 0x1b8c37a8723083e 0x6062833f0dda 0x10c58781870ad1 0x183c15686ad0007)))))))) (q (q (q (q (q (q (q (w 0x1aac36b80011802 0x619f80c50dea 0xc5518d430239 0xb3c30782ad0336) (w 0x287418f816b0596 0x1c8c03940018002 0xe37686e30dea 0x1c5c48283a70a89)) (q (w 0x7e2978821058e 0x5e00980171031 0x1e5c282871f0e8d 0x181c31f8565082e) (w 0x176c19e86810d0a 0x8408b80028087 0x37c29880010a5e 0x120c0628043002e))) (q (q (w 0x4c29080050026 0x42000c0050b06 0x18d45bc82bd00ce 0x156c40c84a708b2) (w 0x223c1f981068007 0x161c14d85cf091a 0x14c470e86f50e72 0xcc00180df1b16)) (q (w 0xc44356401780c6 0x65c2978deb0042 0x14c470e86f5002e 0xcc031800301be) (w 0x40ef85210b0e 0x1482000c0050026 0x60098001066a 0xe00080471045)))) (q (q (q (w 0x11645bc80f11995 0xc740244013894e 0x3334089864107d2 0x2b44f28915037a) (w 0xd8c41d86650ac6 0xb5c0a488530ab6 0x4001883109fa 0x214c02f4017800a)) (q (w 0x40018831002e 0x9140a2805a8007 0x4b406f800110a6 0x2e200bc0050006) (w 0x1ab40cb84d70186 0xfc13c8717057e 0x5bc1778b130a92 0x1400180df002e))) (q (q (w 0x441e800110a6 0x2dc04a80108007 0xa043c5801b02ee 0x1bd46ec85a50d5a) (w 0xa4479834b16ea 0x287419f885310b6 0x5bc08d810904f2 0x8a43d740178656)) (q (w 0x376442385ad07d2 0x174c14483c30bfe 0x156c1b180170037 0xa4479813d02de) (w 0x43437a401790b6 0x1ec008803d0d5a 0x2d2010c853108e 0x249c37186f51a86))))) (q (q (q (q (w 0x7c0e986ad150e 0xd4010852f0426 0x36c069885302de 0xa540be401f81aa) (w 0x6c00f4021863e 0x5bc2ad83630042 0x216c01488f3002e 0x1400080030656)) (q (w 0x4200bc001107a 0x1f4c0078d850196 0x1e2c18b81770caa 0x23cc20c8c3703b2) (w 0x2084546401b8052 0xb1c0f3401f90a6 0x7c0e1828302fa 0x1cf400d80d50d5a))) (q (q (w 0xd2c0b781df133a 0x5c2ad885b06c6 0x4001832b000a 0x256a000c001107a) (w 0x218c485815b05a6 0x6840284003914e 0x5e0148824800b 0x3a00dc1a10045)) (q (w 0x306a00fc1610832 0x16bc10e40218452 0x360c0c785ad0042 0x145ba8017051e) (w 0x6840be823704be 0xc840b781f71912 0x63c01040238002 0x400d80228067)))) (q (q (q (w 0x440dd804a8037 0x11fc04c8d310c4e 0x42c1ca402386fa 0x140422a81410916) (w 0x1f44153403f87a6 0x1d0401f84df01be 0x149418985b50e46 0x5944408af306b6)) (q (w 0x10e0d083210c72 0x3c40bb808b0615 0xa1c00f80890fa6 0x15c04085e71812) (w 0x1e0411580290696 0x10c41b883f0d3e 0x7e19089270ca2 0x10e2c181a100f1))) (q (q (w 0xc840af833f064d 0x4202bc5830342 0x1ec1e38023056a 0x211202dc22906fa) (w 0x2a42d78a010166 0xa1c02d883505f6 0x1064479862f0102 0x34c41f87810696)) (q (w 0x346c021801700ae 0x249c0d08651003e 0x7e000801b0642 0x10e41380471031) (w 0x15e00f801b01be 0xb3c2a08165054d 0xc94062815f1506 0x6c02183210fa2)))))) (q (q (q (q (q (w 0xcdc02b801f0002 0xa5a00dc01b003e 0x59456e858f0536 0x260c19280c5067e) (w 0x209a00fc32101be 0xb6a002c005008e 0xc4c2c78a75036e 0x16b416a40438c72)) (q (w 0xa3c6c184cf031e 0x7c40c40578602 0x6c0628051000a 0xc8416140058002) (w 0x18e4189822f003f 0x2a3408c812480a3 0x144198858f0642 0x14198805f0662))) (q (q (w 0x17aa002c01b0002 0xae406d805187ea 0x16bc3298a05044e 0x163c53a8197036e) (w 0x40a8833680b7 0x39a02fc0050036 0x18e0ea847707f2 0x18a033c3210419)) (q (w 0x4d2031c3210b1a 0x98c18a40738052 0x34c08c805703d6 0x20d4317837d00ce) (w 0x317c0a881df107e 0x163c190829b151a 0x1cc232805b03f6 0x400d805f000a)))) (q (q (q (w 0x42000c0010342 0xe740e240058382 0x6c13d8b948037 0x6e115839d03a2) (w 0x19430580710091 0x13d45f781bd13ca 0x2041438089009a 0x173c1188def0ee2)) (q (w 0x24fc00d87a1079a 0x11c3cc83b10f4e 0x1e6c0a587a90f46 0x1e7200dc0010f3a) (w 0x1bc27b40498002 0x1dd40dd84090362 0x1944299837d0aa2 0x13d425a405b8456))) (q (q (w 0x182426d89c5004a 0x2f1c4228bd90c6e 0x28c19687a902f2 0x119411586510f46) (w 0x6c2d783eb11da 0x124000805b0f3e 0xa419687a8804b 0x124000822b004a)) (q (w 0x17344b040258036 0x10fc1a981570a46 0xfac0cf84b709b6 0x14bc2d784250a8a) (w 0x18bc00080a30f46 0xf5c2d6803280b7 0x1ec01184cf108a 0x1944190824101a6))))) (q (q (q (q (w 0xdf4114862f0146 0xfdc3d4805b0f3e 0x1e6402483cd0ac6 0x6c01287a11a36) (w 0xd416e40238002 0x400d8023004b 0x35dc0da80fc8037 0x12400087a3187a)) (q (w 0xe1c00840238036 0x10c405f808f00d2 0x21642e6842903b6 0xe742c88df30846) (w 0x163c000814b0092 0x367c36640338036 0x1e844f285cf09f2 0x1e7c31c83070066))) (q (q (w 0x6c2c787a30086 0x40a587a90092 0x8c06c8d408087 0x5a40ef81ed0082) (w 0x65c31a829b132a 0x1ea402487990062 0x6c2c780010296 0x402187a704e2)) (q (w 0x51a011c0010f3e 0x10fc21c8441055e 0xa6c62381df091a 0x10c00d858f0092) (w 0xcc3d085cf0a6e 0x40a587a90046 0x142011c0010f36 0x6241138cf115ee)))) (q (q (q (w 0x29d42d78a05036e 0x347c00080250f46 0xce00d858f0046 0x14cc1be86b30aa1) (w 0x1a84019879f0b22 0x9400d8d1f0f32 0xd0a019c0010046 0x15c3008b750722)) (q (w 0x27415d80d318fa 0x2024190869f006e 0x7ec32887a30536 0x1241fb87a90146) (w 0x1e84100879f06fa 0x1e64012858f0066 0x400d80231a3e 0x39200dc13b0003))) (q (q (w 0x20c125863303a2 0x2011c0010456 0x4ac000402580d6 0x177457888648067) (w 0x8fa01bc6a309fa 0x20c2021c4ab0cb6 0x346c428404984de 0x8c012801d104a)) (q (w 0xde01b881c80a3 0x5d46a78495024d 0xc8444084db09a6 0x8c27e80370106) (w 0x18e4000824b004a 0xde00081f500a2 0xb9c0d783410421 0x92c27e86ce80af))))))) (q (q (q (q (q (q (w 0x8c18780510002 0xdc13a8521006e 0x8844134037804a 0x20cc31c88170642) (w 0xdc0118025003a 0x22462b80ce803b 0x15c19c8253077a 0x3a400881cf05ce)) (q (w 0xcc0418cd1024e 0x92c012827502ea 0xdc4138001003a 0x7410b8000803b) (w 0x8e18f8184803b 0x9600081750071 0x208c11980190ce9 0x5c41ea878a8033))) (q (q (w 0xf1421b85290d3a 0x23400c846f06d2 0x7c313844d09ea 0x22b406583ab029a) (w 0xa1401e806d16f2 0x52c07480f504fe 0x10c32d8483018a 0x34c70e80010c6a)) (q (w 0x660238025003a 0x23427882330ce9 0x53400f8627107a 0xa1401e8b790756) (w 0x3a407a8b470246 0x10c24180c51a6a 0x34c70e80010c6a 0x6600c8025003a)))) (q (q (q (w 0x149c18b8c750655 0xa640b8835f022a 0x53406584f50f1a 0x3c09188ad0756) (w 0x30c417b8825050a 0x5d407c80e901ea 0x52c241801d02b2 0x9431a800118b2)) (q (w 0x3e0a58019107e 0x3a005c3390015 0x124007c0010956 0x134c0ad40198002) (w 0x3364440835b0676 0x205a00fc3211b02 0x8a00cc00f0032 0x2aec5b68319171e))) (q (q (w 0x7d400e8171038e 0x42011c00f0002 0xeec09984271386 0x26c029804d02ba) (w 0x40078223068e 0x356412483ca804b 0x9412e85f50e16 0x740008dcf00fe)) (q (w 0x5d406780258d3a 0x20b402e80290046 0x3c418801908ca 0x36416640338002) (w 0x7b40208d41055a 0x6a40cb8031132a 0x44414d80230066 0x20c402e882d0002))))) (q (q (q (q (w 0x3c00c8465003a 0x301409d88288033 0x40078019003a 0x205c1d888328047) (w 0x40fa80230052 0x86200cc00f0032 0x1043788c7f0e26 0x7b418f831904c6)) (q (w 0xa640e383e512a6 0x65c00c820b013e 0x12b44914023803a 0x1e2c018c17b01f2) (w 0x7d400d88470046 0x40078019000e 0x4ec03187828037 0xc840e3809f0002))) (q (q (w 0x7d400d801d0032 0x200dc001001e 0x35f200dc01b0062 0x39c18f8c7f015a) (w 0x26540d981ed0082 0x33c012881b032e 0x5a40ba80651662 0x3c00081f509fa)) (q (w 0x208c40f8029104a 0xa6c00c809f0036 0x7c0fa4023803a 0xa4412800f0002) (w 0x8c00c809f0036 0x1f1a000c01d0b1e 0x3e00086790d3a 0x66000833315a9)))) (q (q (q (w 0x441886911995 0x158c65482d08037 0x5418783630b9e 0x5bc429846509fa) (w 0x6c241813b0f4e 0x43bd401b8002 0x79c0df87f2803b 0xc5c0988001031e)) (q (w 0x741268a8d0536 0x216c00a82b306c6 0x4ec3d3816f0036 0x23aa00dc83d0002) (w 0x3242538229156e 0x40a9845906fa 0x17346748564803b 0x1dfc1dc808101c6))) (q (q (w 0x160c0078833183a 0x18742968827000e 0x24ac2d685c30b82 0x8a40108ab71832) (w 0x740a9853706fa 0x76000801b000e 0xdf41148ab70019 0x2ec12682b302a6)) (q (w 0x28d41ac400d8002 0x381400d401f8396 0x3e007801a8043 0x6e42a6804b0021) (w 0x1a4404c801905be 0x41be82b309de 0xc5c19c88bf086e 0x5bc14d8a8d1bb2)))))) (q (q (q (q (q (w 0x20cc31786450b1e 0x1e6c00e800f000e 0x8409d801b000e 0x6c0038021104e) (w 0x3cc0e7800c801f 0x36000824d0606 0x4e09d80130f35 0x6600081050f35)) (q (w 0x1a4454682ff03cd 0x1cb40df80090536 0x3c05182b3001a 0x96c12c400d8002) (w 0xfdc00687a88037 0x5409d87a10076 0x120c1518001001e 0x1a44181400d8026))) (q (q (w 0x3832009c001049a 0x30d450d802b0542 0x332c413882b0012 0x1a440628015001e) (w 0x6c5ba401d8002 0x20cc54680450636 0x332c004829b0056 0x314009800f003a)) (q (w 0x434882b3031a 0x3c68580748037 0x400680130036 0x7603c8836801b) (w 0xb7c0c7875f03cd 0x2a3402283170636 0x34685801d0536 0xacc00a80090932)))) (q (q (q (w 0x1a44007801b0026 0x36009858f0002 0x2d22007c00100a9 0xa7461b896d18fa) (w 0x436f40138002 0x7600082e08037 0x3aa010c0010d21 0x415940238002)) (q (w 0xc600081a4804b 0x1c3a019c0010665 0x412140378002 0xee00087608073) (w 0x2a4a01ec0010ddd 0x401740418002 0x10e0008246805f 0x193a024c0010ef1))) (q (q (w 0x43d5404b8002 0x14e00087b080a3 0x1fc202ac0010f65 0x43fd40578002) (w 0x17600087fc80b7 0x5202fc0011001 0x40f040158002 0x196000840080c7)) (q (w 0x3ba033c001012d 0x417a40698002 0x1b600080f680d7 0x21a037c00101fd) (w 0x403040718002 0x26000800880c3 0x69a039c0010499 0x43e7407b8002))))) (q (q (q (q (w 0x20600080ba80ff 0x942042c0010605 0x407d40878002 0x22e00080d08113) (w 0xb7a03bc00100ed 0x40ee408f8002 0x24e00081008123 0x212a03ac00100e9)) (q (w 0xa441940018002 0x1e7403e8336812b 0x25e01487a880fb 0x9402980690021) (w 0x14e0488073010a 0xc5c00fc01f0465 0x1a600480730102 0x207c00b858300f1))) (q (q (w 0x5440e8053102e 0x1a600680691046 0xc5c006801f04e9 0x14c00480730102) (w 0x5413b828a803f 0x2140698081062e 0x1a400f805300e6 0x123417c820e803f)) (q (w 0x2a345b68def111e 0x161414d80090a6e 0x5c029c5cf003e 0x1a600a800d103a) (w 0x367c6d28b851031 0x173c61a802b1436 0x7c00b85870c72 0x3440e8483018a)))) (q (q (q (w 0x102034c069002a 0x20619d8483018a 0x440468b67023d 0x202042c0250076) (w 0x2ca40df81e7047a 0xd7c5b6835d0672 0xa6c00480250b1e 0x151c5ba4081803e)) (q (w 0x4a459485d3037e 0x3140128537152a 0x163c2418015043e 0xcdc19c82fd003e) (w 0xce400080971626 0x24006835f06ba 0xa6c03484830c6a 0x1e72040c081003e))) (q (q (w 0xce44af80011576 0x163c02282970406 0x120c06286350536 0x1a45b68b450932) (w 0x2e2022c01f0012 0x1ab415f845309ba 0x20dc2c78c3b054a 0x23600f80150a6e)) (q (w 0x2342648b8516c9 0x1c4c0228b130062 0x2db437886f50db6 0x2429b8499168a) (w 0x7c0348483018a 0x63c0bf80aa8063 0x79c208860d0a5a 0x70c23e80a7029e))))))))) (q (q (q (q (q (q (w 0xd7418d8b7503c6 0x25c24c829b151a 0xc410f8587001e 0x7c00a800d0a6e) (w 0x20424180c50012 0x2c4c104403180d2 0xa5c38b85b512be 0xc6c19e8da5101e)) (q (w 0xd742e780530056 0x20ac04a858506be 0x14dc00c8817018a 0xc40048015001a) (w 0x14a00cc01f0536 0x5c00f858500f2 0x54006881f103a 0x7c00c8d1f0032))) (q (q (w 0xcc1298084801b 0x17c0258010802b 0x7e04480108033 0x72c0e782330031) (w 0x9403b825305ce 0x3784001401980e6 0x60a001c5af1c1e 0x5cc1ae881d0536)) (q (w 0x419c800914d6 0x9403582ed037e 0x2072018c00d0c6a 0xce40df81d102e6) (w 0xbc03982eb05da 0x206453580310f32 0x340128635008e 0x2bcc00c80648063)))) (q (q (q (w 0x1e6c0438317151a 0x11600688290012 0x2d14183833d056d 0x18e4001849b12ca) (w 0x11401780191062 0x20a441380090b12 0x340628031102e 0x6626b8b688007)) (q (w 0xbaa018c2390081 0x9402e80650146 0x11604880730c6a 0x19c4788039003d) (w 0x18d4022807f00da 0xc200fc09100e6 0xd6459888631566 0x94175833906ba))) (q (q (w 0x47a018c0090c6a 0x14400e830d00f6 0x7604480110046 0x1045948193151d) (w 0xa641f281c70672 0x13c0084023804a 0x5dc0388015008b 0x163401d80230ee2)) (q (w 0x86c21b879f0066 0x14a403584cf09b2 0x11940188b310a4e 0x56006800916da) (w 0x2db41f2833b0045 0xa1c02240238012 0x1dc40bb8071009a 0x163401d893f0046))))) (q (q (q (q (w 0x19402b80330f3e 0xc600684cf09b2 0xce006800f0f3d 0x116036806710b9) (w 0x11e31c857f0cbd 0x13414d82350e6d 0x11402380230ee2 0x16344a48b8507b2)) (q (w 0x13fc018852b0066 0x2aec5b6801509ea 0x94a00ac01f0012 0xec17580110036) (w 0x2440398635004a 0x31400a802f0037 0x7200ac00d0006 0x403580910072))) (q (q (w 0x7631a879d00fe 0x1ac036817b195d 0x741ae82990f02 0x18d43ce80010672) (w 0xdc00840018012 0x2a3c0f4401180b6 0x9411a828d0326 0x240208a8c803b)) (q (w 0x304561846e803f 0xa94353811b08a6 0x8e0f581e700b2 0x2db400f833b1855) (w 0x2c011401f8012 0x1bd4378829b06ba 0x7400f8639168a 0x163c41a80c5004a)))) (q (q (q (w 0x2400d8b6d1626 0x3400180150002 0x5d404181268003 0x2e3cd824b00da) (w 0x18e426c8d2b0059 0x15c03240159576 0x16345b68019002a 0x20b4414879b0016)) (q (w 0x2e00688270012 0x1dc008825304c9 0x2bac13a401180e6 0x209c005802f0022) (w 0xc23280011052 0x72c16c4001801a 0xc3a001c04300e6 0x1c032400b85e6))) (q (q (w 0x5bc01a82d08023 0x340d48846802b 0x120c367800a8033 0x427e800b80e6) (w 0x1c74056803e803b 0xb5c05e86a5002a 0x120c00c899d16a6 0x13f42c7829b165e)) (q (w 0x4004801d0022 0x18404980048023 0xac419c8a1502ee 0xa6c546835d062e) (w 0x149c3be84cf0016 0x9d400485891296 0xd401280190022 0x1600084fd0906)))))) (q (q (q (q (q (w 0x358457983eb01d9 0x16bc31c84fd0b12 0x10c4fe88408017 0x13f402480250d9e) (w 0x14000800b001a 0x34045879e8023 0x76232800b002b 0x2c006884300e9)) (q (w 0x140008011003a 0x206c0048b648023 0x44005800d09fa 0x2002c001000a) (w 0xa005c005035a 0x28e2001c02500e6 0x6645a9861308aa 0x46a008c6ad007a))) (q (q (w 0x4408484570de6 0x26742c7852f0142 0x1bc437a84830546 0x20d431c8acf16da) (w 0x140048b451072 0x31fa008c00d0002 0x240c781e7133a 0xa6c008802b1bc2)) (q (w 0xc5c0128003011e 0x162457988970042 0x20e400084830546 0x20d400585af0c72) (w 0x2062005c00d000a 0x1441a800b1a92 0x1ea2000c00d0002 0x16000879b0296)))) (q (q (q (w 0xba2005c3ef096d 0x18bc03980250692 0x27c00d88328023 0xc00b80291992) (w 0xe00680010ab6 0x4403980250085 0x4600088510052 0xc00881d10a11)) (q (w 0xe0008073004a 0x209418280630f51 0x3c3d440118002 0x163c001400f8002) (w 0x1ac25680548037 0x94003800500de 0x9c005401d801a 0x10946018b8b07d6))) (q (q (w 0x1e7c00280a90b5e 0xd7c18b80871a16 0xa6c00d801d00ca 0x2e001800d0012) (w 0x1ac04385810465 0x1941878007000a 0x50a002c14b004a 0xc6c2ff896b04d2)) (q (w 0x2a3424c835d0b5e 0x1f40058005002a 0x44004829b0036 0x400b80030002) (w 0x215c03a8328800b 0x340018001005e 0x2e0008005107e 0xc006802f066d))))) (q (q (q (w 0x7fc5ba40118002 0x417e852f0786 0x4c0b3878a802b 0x640d68015061e) (w 0x342c14d835d0296 0x244ce8a8d062e 0x6c00880070016 0x20d2003c003000a)) (q (w 0x342c03a802b014a 0x2a3414d835d05fa 0x400180110012 0x5c0028007001a) (w 0x1e23280058002 0x27c04a8011001d 0x1c00288490b1a 0xa400680030002))) (w 0xe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h44 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4048,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1027,(R u101 Z1935 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u100 Z186 100),Z1182,(R Z2169 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z502 78),(R u21 Z1455 21),Z2394,Z3599⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1754 100),Z2651,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4119,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),(R u121 Z2941 121)⟩,⟨Z353,Z1214,(R Z2220 u75 75),Z3317⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1513 32),Z2450,Z3647⟩,⟨Z904,(R u100 Z1801 100),(R u37 (R u21 Z2719 21) 37),Z3933⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4141,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1084 21),Z2026,(R u57 Z3118 57)⟩,⟨(R u1 Z420 1),Z1293,(R u101 Z2307 101),Z3412⟩,⟨(R u78 Z702 78),(R u91 (R u79 Z1591 79) 91),Z2560,Z3747⟩,⟨Z942,(R u100 Z1864 100),Z2796,(R Z4000 u112 112)⟩⟩,⟨⟨(R Z163 u36 36),(R u21 Z1133 21),(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190)⟩,⟨Z479,(R Z1340 u122 122),(R Z2353 u14 14),Z3496⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 (R u65 Z1692 65) 101),Z2610,Z3824⟩,⟨Z990,(R u101 Z1894 101),Z2850,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4086 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1036,(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨(R u78 Z287 78),(R u56 (R u32 Z1191 32) 56),Z2188,Z3246⟩,⟨Z516,(R u85 Z1475 85),(R Z2408 u15 15),Z3610⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,(R u60 (R u56 Z2658 56) 60),Z3913⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4125,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1064 85),(R u101 Z1987 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z385,Z1235,Z2253,Z3322⟩,⟨(R Z613 u75 75),(R u78 Z1532 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z921,Z1811,(R u101 (R u85 Z2745 85) 101),Z3939⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R u100 Z2050 100),(R u121 Z3138 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3420⟩,⟨(R u78 Z717 78),(R u91 Z1597 91),(R (R Z2567 u58 58) u178 178),Z3754⟩,⟨(R Z962 u27 27),(R u100 Z1868 100),(R Z2802 u120 120),Z4004⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1144 21),Z2135,Z3199⟩,⟨(R u78 Z486 78),(R u91 Z1389 91),(R u78 Z2365 78),Z3505⟩,⟨Z777,Z1712,(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1901 101),(R Z2854 u120 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4094,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1040,(R u37 Z1959 37),(R u57 Z2928 57)⟩,⟨(R Z296 u69 69),(R u56 Z1195 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3258⟩,⟨Z565,(R u85 Z1490 85),Z2425,Z3633⟩,⟨Z894,Z1785,(R u100 Z2676 100),Z3921⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨Z401,(R Z1256 u27 27),Z2276,Z3327⟩,⟨Z617,Z1544,(R Z2511 u33 33),Z3670⟩,⟨Z925,(R u100 Z1847 100),(R u56 Z2765 56),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),(R u57 Z2070 57),Z3158⟩,⟨(R Z455 u75 75),Z1322,Z2330,Z3428⟩,⟨(R u78 Z721 78),(R u32 Z1609 32),(R Z2588 u122 122),Z3765⟩,⟨(R u91 Z971 91),(R u37 Z1875 37),(R u56 Z2812 56),Z4008⟩⟩,⟨⟨Z178,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3206 u122 122)⟩,⟨(R u78 Z492 78),(R u91 (R Z1393 u75 75) 91),(R u78 Z2375 78),Z3521⟩,⟨(R u32 Z797 32),(R (R Z1733 u33 33) u36 36),Z2641,Z3895⟩,⟨Z1017,(R u37 Z1907 37),(R u56 Z2863 56),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4115 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1048 21),(R u37 Z1970 37),(R u121 Z2937 121)⟩,⟨Z333,(R u32 Z1199 32),Z2207,Z3262⟩,⟨Z576,(R u32 Z1501 32),(R Z2429 u112 112),Z3641⟩,⟨Z899,(R u100 Z1797 100),(R (R Z2695 u120 120) u124 124),Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4135 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u56 Z2019 56),(R u57 Z3106 57)⟩,⟨Z405,(R u121 (R u91 Z1274 91) 121),(R u37 Z2287 37),Z3353⟩,⟨(R u78 Z654 78),Z1553,Z2547,Z3694⟩,⟨Z929,(R u100 Z1858 100),(R u56 Z2769 56),Z3996⟩⟩,⟨⟨⟨Z149,Z4161,Z149,Z149⟩,Z1128,(R u121 Z2093 121),Z3178⟩,⟨Z469,(R Z1336 u122 122),Z2341,Z3489⟩,⟨(R u79 Z759 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2593 u122 122),Z3816⟩,⟨Z981,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2823,Z4016⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1169 85),(R Z2164 u122 122),Z3211⟩,⟨(R u78 Z498 78),Z1434,Z2385,Z3557⟩,⟨(R u79 Z808 79),(R u100 Z1750 100),Z2646,Z3901⟩,⟨Z1022,(R u37 Z1913 37),(R u56 Z2875 56),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4049,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1031,(R u101 Z1936 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u100 Z187 100),(R u32 Z1187 32),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z503 78),(R u21 Z1456 21),Z2399,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),Z1755,(R u60 (R u56 Z2652 56) 60),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4122,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R Z1983 u167 167),(R u121 Z2942 121)⟩,⟨Z372,Z1220,(R Z2221 u75 75),Z3318⟩,⟨Z605,(R u32 Z1515 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨Z906,Z1808,(R u37 (R u21 Z2720 21) 37),Z3934⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u56 Z2031 56),Z3129⟩,⟨(R u1 Z421 1),Z1294,(R u101 Z2310 101),Z3415⟩,⟨(R u78 Z704 78),(R u91 Z1592 91),(R (R Z2562 u58 58) u178 178),Z3749⟩,⟨Z943,(R u100 Z1865 100),Z2797,Z4001⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1140 21),Z2112,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z480 u14 14),(R u91 Z1369 91),(R Z2354 u14 14),Z3500⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1698 65) 101),Z2613,Z3825⟩,⟨Z992,(R u101 Z1895 101),Z2851,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1037,(R u101 Z1941 101),(R u57 Z2925 57)⟩,⟨(R u78 Z288 78),(R u56 Z1192 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3247⟩,⟨Z521,(R u85 Z1481 85),Z2420,Z3612⟩,⟨(R u85 (R u65 Z873 65) 85),Z1763,(R u56 Z2660 56),Z3916⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1065 85),(R u101 Z1995 101),(R u121 Z3036 121)⟩,⟨Z395,(R u57 Z1242 57),(R u100 Z2258 100),Z3323⟩,⟨(R Z614 u75 75),Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z922,Z1817,(R u101 (R u85 Z2746 85) 101),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R (R Z2061 u112 112) u120 120),(R u121 Z3143 121)⟩,⟨(R u65 Z441 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3424⟩,⟨(R u78 Z718 78),(R u91 (R u79 Z1598 79) 91),Z2574,Z3755⟩,⟨(R u91 Z967 91),(R u100 Z1869 100),(R Z2803 u120 120),Z4005⟩⟩,⟨⟨Z175,(R u85 Z1156 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3200⟩,⟨Z488,(R u91 (R Z1390 u75 75) 91),Z2372,Z3506⟩,⟨(R u32 Z794 32),Z1729,(R (R Z2619 u59 59) u179 179),Z3870⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R Z2855 u120 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z326 u5 5) u15 15),(R u32 Z1196 32),Z2198,Z3259⟩,⟨Z566,(R u85 Z1493 85),(R u79 Z2426 79),Z3635⟩,⟨Z896,(R (R Z1787 u33 33) u36 36),Z2677,Z3922⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z402,(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),Z3328⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1545 78),(R u121 Z2516 121),Z3689⟩,⟨Z926,(R u100 Z1850 100),(R u56 Z2766 56),Z3990⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4158,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1110 85),(R u57 Z2074 57),Z3166⟩,⟨Z459,Z1325,Z2332,Z3430⟩,⟨(R u78 Z722 78),(R u32 Z1614 32),(R Z2589 u122 122),Z3773⟩,⟨Z972,(R u37 Z1879 37),(R u56 Z2813 56),Z4013⟩⟩,⟨⟨Z179,(R u85 Z1166 85),Z2150,(R Z3207 u122 122)⟩,⟨Z495,(R u91 Z1422 91),(R Z2376 u112 112),Z3522⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1734 u33 33) u36 36),Z2642,Z3898⟩,⟨Z1019,(R u37 Z1908 37),(R u56 Z2865 56),Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,(R u21 Z1050 21),(R u37 Z1971 37),(R u121 Z2938 121)⟩,⟨(R u79 Z334 79),(R u56 (R u32 Z1200 32) 56),Z2217,Z3263⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1504 32),Z2437,Z3642⟩,⟨Z900,(R u100 Z1798 100),Z2700,Z3930⟩⟩,⟨⟨⟨Z87,(R Z4136 u112 112),Z87,Z87⟩,(R u21 Z1080 21),Z2020,(R u57 Z3111 57)⟩,⟨Z406,(R u121 (R u91 Z1277 91) 121),(R u37 Z2290 37),Z3357⟩,⟨(R u78 Z699 78),(R u32 Z1557 32),Z2548,Z3742⟩,⟨Z930,(R u100 Z1859 100),Z2770,Z3997⟩⟩,⟨⟨⟨Z152,Z4167,Z152,Z152⟩,Z1129,(R u121 Z2096 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z473,(R Z1337 u122 122),Z2343,Z3491⟩,⟨(R u79 Z764 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2594,Z3817⟩,⟨(R u91 Z982 91),(R u101 Z1889 101),Z2824,Z4017⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1170 85),(R Z2166 u122 122),Z3227⟩,⟨Z499,(R (R Z1446 u96 96) u124 124),Z2387,Z3559⟩,⟨(R u78 Z814 78),(R u100 Z1751 100),Z2647,Z3905⟩,⟨Z1023,(R u101 Z1932 101),(R u56 Z2878 56),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4082,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1033,(R u101 Z1937 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u78 Z284 78),Z1188,Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z504 78),(R u21 Z1458 21),(R Z2404 u15 15),Z3604⟩,⟨(R u21 (R u1 Z849 1) 21),Z1756,(R u56 Z2654 56),Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u101 Z1985 101),(R u121 Z2943 121)⟩,⟨(R Z378 u136 136),(R (R Z1230 u96 96) u120 120),(R Z2222 u75 75),Z3319⟩,⟨Z607,Z1518,(R (R Z2457 u44 44) u176 176),Z3651⟩,⟨Z908,Z1809,(R u101 (R u85 Z2736 85) 101),Z3935⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),(R Z2033 u36 36),(R u121 Z3132 121)⟩,⟨(R Z429 u137 137),Z1296,(R u101 Z2311 101),Z3417⟩,⟨(R u78 Z708 78),(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3752⟩,⟨Z946,(R u100 Z1866 100),Z2798,Z4002⟩⟩,⟨⟨Z172,(R u21 Z1142 21),Z2117,Z3187⟩,⟨(R Z481 u14 14),(R u91 Z1372 91),Z2361,Z3501⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z1001,(R u101 Z1896 101),Z2852,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,Z1957,(R u57 Z2926 57)⟩,⟨(R u78 Z291 78),(R u32 Z1193 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3252⟩,⟨(R (R Z533 u15 15) u27 27),(R u85 Z1487 85),(R u79 Z2421 79),Z3613⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,(R u60 Z2662 60),Z3917⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),(R u101 Z1996 101),(R u121 Z3037 121)⟩,⟨Z399,(R u57 Z1245 57),(R u100 Z2264 100),Z3325⟩,⟨(R Z615 u75 75),(R u78 Z1536 78),Z2488,Z3666⟩,⟨Z923,(R u100 Z1845 100),Z2753,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4149,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2064,(R u121 Z3144 121)⟩,⟨(R u65 Z449 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3425⟩,⟨(R u78 Z719 78),(R u79 Z1599 79),Z2580,Z3756⟩,⟨Z969,(R u100 Z1870 100),Z2806,Z4006⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1157 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3204⟩,⟨Z489,(R u91 (R Z1391 u75 75) 91),(R u78 Z2373 78),Z3517⟩,⟨Z795,Z1731,Z2627,Z3871⟩,⟨(R (R Z1015 u28 28) u148 148),Z1905,(R Z2856 u120 120),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u37 Z1961 37),(R u121 Z2935 121)⟩,⟨(R u79 Z331 79),(R u56 (R u32 Z1197 32) 56),Z2201,Z3260⟩,⟨Z567,Z1496,(R u79 Z2427 79),Z3637⟩,⟨Z897,(R (R Z1788 u33 33) u36 36),(R u100 Z2683 100),Z3923⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4133 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,Z2009,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z403,(R u121 Z1268 121),(R u37 Z2281 37),Z3351⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1546 78),Z2537,Z3690⟩,⟨Z927,(R u100 Z1852 100),(R u56 Z2767 56),Z3992⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,(R u85 Z1111 85),(R u57 Z2076 57),Z3167⟩,⟨Z462,Z1328,Z2335,Z3475⟩,⟨(R u78 Z723 78),(R u32 Z1620 32),(R Z2591 u122 122),Z3774⟩,⟨(R u91 Z979 91),(R u37 Z1880 37),(R u56 Z2814 56),Z4014⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1167 85),Z2152,(R Z3209 u122 122)⟩,⟨(R u78 Z496 78),(R u91 Z1423 91),Z2382,Z3524⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z1735 u33 33) u36 36),Z2644,Z3899⟩,⟨Z1020,(R u37 Z1910 37),(R u56 Z2869 56),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1052 21),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨(R u79 Z335 79),(R u56 Z1201 56),(R Z2218 u75 75),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1507,Z2439,Z3644⟩,⟨Z901,(R u100 Z1799 100),(R u37 (R u21 Z2710 21) 37),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4139 u112 112),Z88,Z88⟩,(R u21 Z1081 21),(R u56 Z2021 56),(R u57 Z3112 57)⟩,⟨(R u1 Z408 1),(R u121 Z1280 121),(R u37 Z2291 37),Z3359⟩,⟨(R u78 Z700 78),(R u32 Z1562 32),Z2551,Z3745⟩,⟨Z932,(R u100 Z1861 100),Z2771,Z3998⟩⟩,⟨⟨Z155,(R u21 Z1130 21),(R u121 Z2100 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z474,(R Z1338 u122 122),Z2346,Z3493⟩,⟨(R u79 (R Z771 u75 75) 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2600,Z3820⟩,⟨Z985,(R u101 Z1890 101),Z2832,Z4021⟩⟩,⟨⟨Z184,(R u85 Z1171 85),(R Z2167 u122 122),Z3231⟩,⟨Z500,(R u21 Z1449 21),Z2388,Z3560⟩,⟨Z830,(R u100 Z1752 100),(R u56 Z2648 56),Z3907⟩,⟨Z1024,(R u101 Z1933 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4084,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1034,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨Z286,(R u56 Z1189 56),Z2185,Z3245⟩,⟨Z505,(R u21 Z1462 21),(R Z2406 u15 15),Z3608⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,(R u60 Z2656 60),Z3912⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u101 Z1986 101),(R u121 Z2944 121)⟩,⟨Z382,(R (R Z1232 u96 96) u120 120),(R u100 Z2251 100),Z3321⟩,⟨(R Z612 u75 75),(R Z1525 u14 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨Z920,Z1810,(R u101 (R u85 Z2742 85) 101),Z3938⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4146,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),(R u100 Z2044 100),(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),Z1305,(R u101 Z2316 101),Z3418⟩,⟨(R u78 Z715 78),(R u91 (R u79 Z1596 79) 91),(R (R Z2565 u58 58) u178 178),Z3753⟩,⟨(R Z957 u27 27),(R u100 Z1867 100),Z2799,Z4003⟩⟩,⟨⟨Z173,(R u21 Z1143 21),Z2126,Z3198⟩,⟨(R Z484 u14 14),(R u91 (R Z1388 u75 75) 91),(R u78 Z2362 78),Z3503⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1898 101),(R Z2853 u120 120),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,Z1958,(R u57 Z2927 57)⟩,⟨(R u78 Z293 78),Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3257⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1488 85),(R u79 Z2424 79),Z3632⟩,⟨Z883,Z1782,(R u60 (R u56 Z2665 56) 60),Z3920⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4128,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1068 85),(R u101 Z1997 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨Z400,(R u57 Z1254 57),(R (R Z2272 u112 112) u124 124),Z3326⟩,⟨(R Z616 u75 75),(R u78 Z1543 78),(R u57 Z2490 57),Z3668⟩,⟨Z924,(R u100 Z1846 100),(R u56 Z2764 56),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1108 85),(R u57 Z2067 57),Z3155⟩,⟨(R u65 Z450 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3427⟩,⟨(R u78 Z720 78),(R u32 Z1608 32),Z2586,Z3757⟩,⟨(R u91 Z970 91),(R u37 Z1873 37),(R u56 Z2811 56),Z4007⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1158 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3205 u122 122)⟩,⟨(R u78 Z491 78),(R u91 (R Z1392 u75 75) 91),(R u78 Z2374 78),Z3519⟩,⟨(R u32 Z796 32),Z1732,Z2639,Z3872⟩,⟨Z1016,(R u37 Z1906 37),(R u56 Z2862 56),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u37 Z1969 37),(R u121 Z2936 121)⟩,⟨Z332,(R u56 Z1198 56),Z2204,Z3261⟩,⟨Z570,Z1500,(R u79 Z2428 79),Z3639⟩,⟨Z898,(R u100 Z1796 100),(R u100 Z2689 100),Z3927⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4134 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),Z2011,Z3105⟩,⟨Z404,(R u121 Z1271 121),(R u37 Z2284 37),Z3352⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1548 u96 96),Z2541,Z3691⟩,⟨Z928,(R u100 Z1853 100),(R u56 Z2768 56),Z3995⟩⟩,⟨⟨⟨Z146,Z4160,Z146,Z146⟩,(R u85 Z1112 85),(R u57 Z2080 57),Z3168⟩,⟨Z463,Z1331,Z2340,Z3488⟩,⟨(R u79 Z754 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2592 u122 122),Z3814⟩,⟨(R u91 Z980 91),(R u37 Z1885 37),(R u56 Z2815 56),Z4015⟩⟩,⟨⟨Z181,(R u85 Z1168 85),Z2156,(R Z3210 u122 122)⟩,⟨(R u78 Z497 78),(R u91 Z1428 91),Z2383,Z3525⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z1749 100),Z2645,Z3900⟩,⟨Z1021,(R u37 Z1911 37),(R u56 Z2872 56),(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4118,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨(R Z349 u69 69),(R u56 (R u32 Z1202 32) 56),(R Z2219 u75 75),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1511 32),Z2444,Z3645⟩,⟨Z903,(R u100 Z1800 100),(R u37 (R u21 Z2716 21) 37),Z3932⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4140 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u56 Z2025 56),(R u57 Z3117 57)⟩,⟨(R u1 Z414 1),Z1288,(R u101 Z2304 101),Z3384⟩,⟨(R u78 Z701 78),(R (R Z1579 u15 15) u27 27),Z2557,Z3746⟩,⟨Z936,(R u100 Z1862 100),Z2778,(R Z3999 u112 112)⟩⟩,⟨⟨Z158,(R u21 Z1131 21),(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z475,(R Z1339 u122 122),(R Z2351 u14 14),Z3495⟩,⟨(R u79 (R Z772 u75 75) 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2606,Z3823⟩,⟨Z989,(R u101 Z1891 101),Z2849,Z4023⟩⟩,⟨⟨(R u100 Z185 100),Z1180,(R Z2168 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z501,(R u21 Z1452 21),Z2390,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1753 100),(R u60 Z2649 60),Z3908⟩,⟨Z1026,(R u101 Z1934 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
