import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2687506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16913358972) (lf 57349) (lf 57349)) (lf 4228259887) (lf 981902380672499858) (lf 1007675)) (node (lf 11610988677) (lf 34638307581975) (lf 1826911) (lf 3277083)) (node (lf 118209782145171) (lf 1564849) (lf 56631426072614) (lf 3309935)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 1076488969238724782) (lf 16644333688))) (node (node (lf 1409359877) (lf 16040452239) (lf 135804653084887) (lf 9445872513900345131196)) (node (lf 26940249612297) (lf 2039961) (lf 1008928926708973774) (lf 3326247)) (node (lf 14698143899) (lf 6778626117) (lf 136904835915945) (lf 136349106503696)) (node (lf 127005338427527) (lf 7449862223) (lf 9445818464107210014896) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 132503030833321) (lf 136354476007576) (lf 17249050873)) (node (lf 1812127763) (lf 9224227824150620029082) (lf 1013431976714764496) (lf 3350935)) (node (lf 855771350710796430) (lf 127008023044231) (lf 68726792429613) (lf 16912679036)) (node (lf 368675) (lf 7583965263) (lf 2007219) (lf 138550679928886))) (node (node (lf 7305658333200028598407) (lf 12550856883) (lf 6510321755) (lf 3326211)) (node (lf 99516071190661) (lf 12685058221) (lf 55531914428452) (lf 3342685)) (node (lf 29140078370853) (lf 1794253) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 7315267629) (lf 132505178579089) (lf 16980549813) (lf 125359358771296)))) (node (node (node (lf 286739) (lf 7449468967) (lf 6241689621) (lf 1135045110511911098)) (node (lf 1171471) (lf 34088551759894) (lf 6510338135) (lf 3211553)) (node (lf 14563877015) (lf 2105521) (lf 131407143297191) (lf 3219847)) (node (lf 56628003282983) (lf 15906480325) (lf 62129856716849) (lf 100066832859176))) (node (node (lf 2483200005) (lf 62125695688745) (lf 8191327264458147414166) (lf 9445872510601273245884)) (node (lf 79724190736521) (lf 4228358203) (lf 53332690051105) (lf 3260715)) (node (lf 981886983952621714) (lf 1630279) (lf 1117024664621449384) (lf 1335448)) (node (lf 26940786663461) (lf 14027448519) (lf 9445818463007429755056) (lf 15772057652))) (node (node (lf 4764803079) (lf 11879653521) (lf 6376087635) (lf 141303956250849)) (node (lf 10134659219) (lf 1423171021246464044) (lf 1153045214430691536) (lf 3293511)) (node (lf 999903581552427150) (lf 4765294601) (lf 13429788191944442740780) (lf 12080889908)) (node (lf 1433773) (lf 7583965261) (lf 2023603) (lf 15436636262))) (node (node (lf 2751537159) (lf 29140480991253) (lf 8389402717) (lf 3244303)) (node (lf 47832446984211) (lf 1564735) (lf 9003074085041039229092) (lf 3195235)) (node (lf 55528088969221) (lf 1925327) (lf 62129856897071) (lf 12215148598)) (node (lf 3984766962290204639244) (lf 1080978823360118928) (lf 16577781975) (lf 136354475212896)))) (node (node (node (lf 1597573) (lf 11879702695) (lf 6174572564) (lf 68726792364093)) (node (lf 113810124972175) (lf 1499289) (lf 12913153249393756520526) (lf 3178789)) (node (lf 14563877001) (lf 1728707) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 62129655382064) (lf 125355600674856))) (node (node (lf 10000343173) (lf 62125695672337) (lf 9076798001593970114710) (lf 7449862207)) (node (lf 936828446616682632) (lf 4228341787) (lf 53332622934048) (lf 3211569)) (node (lf 103364428988556) (lf 6912925767) (lf 2056427) (lf 1597592)) (node (lf 26391030841380) (lf 14966972615) (lf 811091) (lf 13087719478))) (node (node (lf 10134560903) (lf 3691421747) (lf 14832853203) (lf 1157563659344281824)) (node (lf 7748434236364146507923) (lf 1548475) (lf 15504023779) (lf 3244363)) (node (lf 319523) (lf 4698177544) (lf 139104396091597) (lf 15033679968)) (node (lf 1433763) (lf 7583965201) (lf 1859795) (lf 16913031292))) (node (node (lf 84122371432583) (lf 29140413874196) (lf 139103322218715) (lf 3162391)) (node (lf 87421443301523) (lf 12819325111) (lf 9003074085041038983332) (lf 3178861)) (node (lf 88255274378863047984037892) (lf 1679437) (lf 7449927727) (lf 15033172003)) (node (lf 12684992677) (lf 712787) (lf 16712114393) (lf 136354743648356)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 51682885648406) (lf 68726725247036)) (node (lf 113811198828687) (lf 2039989) (lf 123710025162911) (lf 3211559)) (node (lf 155037179535378) (lf 6778626117) (lf 136904835916005) (lf 123154966773776)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 132507191877809) (lf 136350717116456))) (node (node (lf 13221601413) (lf 132503030849705) (lf 136904298930329) (lf 7382745150)) (node (lf 936845489248239752) (lf 12685107355) (lf 123710025212121) (lf 3244349)) (node (lf 120958896734348) (lf 56630687883271) (lf 62129722662957) (lf 15436284006)) (node (lf 11879653543) (lf 16040714383) (lf 2023669) (lf 126456051843126))) (node (node (lf 13355835527) (lf 3691405331) (lf 14698569883) (lf 3227907)) (node (lf 1243022085866012676) (lf 16980091061) (lf 55531981545509) (lf 3178833)) (node (lf 1368227) (lf 745551) (lf 139104127393965) (lf 16107421808)) (node (lf 1053944579064430754) (lf 123709085573265) (lf 16980582645) (lf 15772336214))) (node (node (lf 9731940485) (lf 1499191) (lf 15101305037) (lf 3326231)) (node (lf 118208171548823) (lf 12819226783) (lf 56631493189671) (lf 3342701)) (node (lf 125906229502117) (lf 6241755205) (lf 132507192058031) (lf 15436374118)) (node (lf 15906349229) (lf 5839151123) (lf 1024123) (lf 136354877866086))))) (node (node (node (node (node (lf 155653) (lf 136355548954736) (lf 155653) (lf 155653)) (lf 7449485359) (lf 6241804357) (lf 16980599003)) (node (lf 13758472325) (lf 34088551858214) (lf 53332690034775) (lf 3293467)) (node (lf 118208171532423) (lf 2105535) (lf 60480052314150) (lf 3342703)) (node (lf 1368103) (lf 14832771277) (lf 1974385) (lf 16912449571))) (node (node (lf 2483101701) (lf 8781505959783715618958) (lf 119311441649815) (lf 9445872513900345000124)) (node (lf 1771031555610981269512) (lf 16711491737) (lf 1008928926708908190) (lf 3162411)) (node (lf 14698111123) (lf 6778560517) (lf 136905372803301) (lf 138548129792016)) (node (lf 6715398561535624495238) (lf 6375989263) (lf 8892402629997261095088) (lf 123157382692916))) (node (node (lf 1105927) (lf 11879686289) (lf 1794139) (lf 141304224686305)) (node (lf 3422740499) (lf 1548349) (lf 1153045214564942040) (lf 3211591)) (node (lf 999886538786652302) (lf 963883583311200390) (lf 13429788193594314358860) (lf 1294371)) (node (lf 483375) (lf 62128917192783) (lf 2056439) (lf 14362894422))) (node (node (lf 1122313) (lf 12550824083) (lf 68725987057755) (lf 3350935)) (node (lf 12147925125) (lf 139100905971885) (lf 59380406452260) (lf 3211615)) (node (lf 55528357437477) (lf 1925325) (lf 1957999) (lf 12080021539)) (node (lf 4094009381) (lf 132506252353681) (lf 16443547829) (lf 126458870415456)))) (node (node (node (lf 1161947396767268868) (lf 4228243471) (lf 6174687300) (lf 2072701)) (node (lf 1216014783430647814) (lf 9076653868811560468630) (lf 6510338127) (lf 3244321)) (node (lf 10268876937) (lf 140750240579760) (lf 9076870068535266394310) (lf 10201726992)) (node (lf 30239321546759) (lf 13758931085) (lf 62129789829200) (lf 13087604776))) (node (node (lf 4630683653) (lf 62125695688721) (lf 9076798002144061571222) (lf 8255299679)) (node (lf 114908697059469) (lf 4094124083) (lf 53332689952801) (lf 3309867)) (node (lf 14832328853) (lf 5839118407) (lf 1941739) (lf 11275534376)) (node (lf 22542605918217) (lf 14966989007) (lf 1007715) (lf 131953475846196))) (node (node (lf 2617434119) (lf 16174686377) (lf 8255168603) (lf 17249018097)) (node (lf 10403111059) (lf 1423205656064114740) (lf 1859683) (lf 3342663)) (node (lf 19327623184) (lf 5436399625) (lf 139104396091621) (lf 12215107638)) (node (lf 1417379) (lf 62128917192781) (lf 2056419) (lf 1925315))) (node (node (lf 2751537157) (lf 33538661720085) (lf 68725987057741) (lf 3178773)) (node (lf 47832446984199) (lf 4228341815) (lf 8707908163813707907236) (lf 3228003)) (node (lf 55528894341157) (lf 1794243) (lf 7584211023) (lf 1597603)) (node (lf 11879686309) (lf 1080987069898670224) (lf 16577781943) (lf 138553498501216)))) (node (node (node (lf 1204359) (lf 12819243183) (lf 1761367) (lf 68727664902236)) (node (lf 113811198713999) (lf 2039991) (lf 123710025195735) (lf 3227941)) (node (lf 972861642219094152) (lf 1859779) (lf 9076870068535266164902) (lf 100065222246416)) (node (lf 56628003266567) (lf 1695823) (lf 132507192107217) (lf 126455112319016))) (node (node (lf 13221568645) (lf 62125695639569) (lf 136904298930391) (lf 8188182622)) (node (lf 7674638247921714299016) (lf 8254906427) (lf 436900847076114464) (lf 3260721)) (node (lf 120956615032972) (lf 5839052807) (lf 1941613) (lf 14362542166)) (node (lf 22542538801160) (lf 16040714439) (lf 811059) (lf 117659958689846))) (node (node (lf 11208302727) (lf 3959857203) (lf 14832853147) (lf 3162371)) (node (lf 1220629) (lf 139100906021045) (lf 1876069) (lf 3260747)) (node (lf 417827) (lf 5369282568) (lf 139104396091565) (lf 15302115428)) (node (lf 1532079) (lf 62128917192721) (lf 1859763) (lf 123159664394326))) (node (node (lf 84122371432581) (lf 32988905898004) (lf 15101305051) (lf 3211543)) (node (lf 118207768879251) (lf 12819325087) (lf 1892455) (lf 3195245)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 7449731119) (lf 15033720928)) (node (lf 11611185293) (lf 745555) (lf 16712016089) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 11745419407) (lf 47834259308566) (lf 141304224719069)) (node (lf 927837190414786694) (lf 16711590041) (lf 123710025097375) (lf 3227943)) (node (lf 155037179789339) (lf 827461) (lf 128108608659625) (lf 125353990062096)) (node (lf 88859811120685952352403462) (lf 6375989319) (lf 132507057856721) (lf 138549740404776))) (node (node (lf 11074183301) (lf 11879702673) (lf 136354476007638) (lf 67077592039486)) (node (lf 1543675923) (lf 12819325083) (lf 123709890961617) (lf 3309885)) (node (lf 87421577519247) (lf 12027736550504854511622) (lf 68727060930637) (lf 1925272)) (node (lf 15637749925) (lf 8781650092566125265038) (lf 2056437) (lf 15772074038))) (node (node (lf 11208417415) (lf 12282405043) (lf 16846119067) (lf 3252619)) (node (lf 10268876947) (lf 1548461) (lf 59930162274341) (lf 3211601)) (node (lf 1466531) (lf 181425459019852) (lf 9298240007368016167084) (lf 16644292728)) (node (lf 1417261) (lf 132505178595473) (lf 16712114405) (lf 131955757547606))) (node (node (lf 95117487743109) (lf 34638307680295) (lf 16980386013) (lf 3162395)) (node (lf 118207768879239) (lf 105015911309471) (lf 61029808136231) (lf 3211631)) (node (lf 125905692565637) (lf 7315497029) (lf 132507191861423) (lf 1925283)) (node (lf 15906218125) (lf 14698602707) (lf 8389615707) (lf 138553901154406))))) (node (node (node (node (node (lf 155655) (lf 138554572243056) (lf 155655) (lf 155655)) (lf 4228243495) (lf 6241804309) (lf 16980598971)) (node (lf 13758734477) (lf 34088551858198) (lf 6510338139) (lf 3326235)) (node (lf 118209782210711) (lf 1548465) (lf 128108608413863) (lf 3252619)) (node (lf 30239724216359) (lf 15906513101) (lf 62129856946257) (lf 16912769148))) (node (node (lf 4630585349) (lf 1450033) (lf 118211661586583) (lf 9445872513899808129212)) (node (lf 2951623176328392572936) (lf 1116992775226982552) (lf 1843297) (lf 3195179)) (node (lf 14698373275) (lf 112163408068740) (lf 132506789388457) (lf 1294488)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 9445818464107209818288) (lf 125356405981236))) (node (node (lf 1543577607) (lf 16174686381) (lf 6376104027) (lf 17249050865)) (node (lf 5570224147) (lf 68723570860085) (lf 1153045214564942032) (lf 3227975)) (node (lf 999903581552459926) (lf 1035941177349128326) (lf 13429734148748914294828) (lf 1335454)) (node (lf 483363) (lf 53331750412305) (lf 2023651) (lf 15033983072))) (node (node (lf 22541129293831) (lf 6863008549520194945170) (lf 8389369947) (lf 3178761)) (node (lf 810731505810817156) (lf 16980091061) (lf 130307766132901) (lf 3318163)) (node (lf 29139809902597) (lf 1695939) (lf 7584211047) (lf 12080930868)) (node (lf 7315234853) (lf 1080987069898670284) (lf 16712130791) (lf 15772418144)))) (node (node (node (lf 1106053) (lf 7449600047) (lf 6174687252) (lf 68727732019293)) (node (lf 87420906365063) (lf 1499317) (lf 6376087639) (lf 3293473)) (node (lf 119307280490633) (lf 1614019) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 56628540153895) (lf 15906611405) (lf 62129789829168) (lf 117659019165736))) (node (node (lf 4630814725) (lf 26941055115281) (lf 9076770979996205891734) (lf 8255299647)) (node (lf 114908697059465) (lf 8254890043) (lf 53332555735073) (lf 3326251)) (node (lf 14832328845) (lf 6912860231) (lf 1958123) (lf 12080840756)) (node (lf 26940786663433) (lf 16040730831) (lf 1007699) (lf 136351522422836))) (node (node (lf 4764917767) (lf 16174686353) (lf 4501428942933745877018) (lf 17249018081)) (node (lf 12013756563) (lf 1423205656064114732) (lf 6913040483) (lf 3162443)) (node (lf 19328139297) (lf 5436383241) (lf 132507057823949) (lf 1597598)) (node (lf 1532077) (lf 7584096337) (lf 2056403) (lf 16107724912))) (node (node (lf 2751602697) (lf 32988906012708) (lf 8389369933) (lf 3227925)) (node (lf 1252030384766599174) (lf 4228309039) (lf 9003056068993060733092) (lf 3309923)) (node (lf 55528894275589) (lf 1925339) (lf 7584210991) (lf 14362001443)) (node (lf 12685025453) (lf 1080987069898653840) (lf 16577650871) (lf 15772450916)))) (node (node (node (lf 1335431) (lf 11879702671) (lf 52232641372183) (lf 68727664902204)) (node (lf 96217938911367) (lf 1482921) (lf 123710025195679) (lf 3309861)) (node (lf 1269787) (lf 1613893) (lf 9076870067985174806694) (lf 13087408144)) (node (lf 56628540137479) (lf 5436465223) (lf 132507192107185) (lf 15771959336))) (node (node (lf 10000375941) (lf 11215841098488869093392) (lf 123709622509721) (lf 8188182590)) (node (lf 936845489248256140) (lf 4501284810151336230938) (lf 53332622835744) (lf 3326257)) (node (lf 120958896783508) (lf 6912794631) (lf 68727060930661) (lf 15033630816)) (node (lf 26391030841352) (lf 13893165199) (lf 679987) (lf 123157516910646))) (node (node (lf 13355786375) (lf 3557187603) (lf 14967070931) (lf 3187075)) (node (lf 3556941843) (lf 16980091067) (lf 59930162520133) (lf 3293515)) (node (lf 811043) (lf 5369266184) (lf 139104127590605) (lf 15436333158)) (node (lf 1925295) (lf 101553901350691461298487312) (lf 1728691) (lf 125358687682646))) (node (node (lf 756688309476966532) (lf 12685058213) (lf 16980353243) (lf 3227927)) (node (lf 87421443301511) (lf 12819292335) (lf 61029808365639) (lf 3244397)) (node (lf 125905424130181) (lf 6241787981) (lf 13503521126143398363182) (lf 15301640227)) (node (lf 15906218149) (lf 679955) (lf 9445854497302812360920) (lf 15772467302)))) (node (node (node (lf 873787397950718084) (lf 16040452263) (lf 51682885550102) (lf 141304224653533)) (node (lf 927837191354310790) (lf 1384601) (lf 122610245099679) (lf 3260711)) (node (lf 10671579283) (lf 565253) (lf 136905372803303) (lf 15771762704)) (node (lf 127005338443943) (lf 7449731143) (lf 132507057856689) (lf 100067638165556))) (node (node (lf 13221666949) (lf 16174686383) (lf 123159866687640) (lf 141304224751857)) (node (lf 3422724115) (lf 12550824091) (lf 141302345474257) (lf 3326269)) (node (lf 122606218076303) (lf 127008023109831) (lf 68727060930605) (lf 16107372656)) (node (lf 15637815465) (lf 1712209) (lf 2007267) (lf 131953610063926))) (node (node (lf 13355901063) (lf 12550840499) (lf 9224371956933029675162) (lf 3260675)) (node (lf 12147925139) (lf 16980091053) (lf 59380406698052) (lf 3178845)) (node (lf 1859747) (lf 1695949) (lf 8855504637150434525356) (lf 16912728188)) (node (lf 3288703013) (lf 132506252353741) (lf 16712114357) (lf 136353804124246))) (node (node (lf 11611021453) (lf 34638307680279) (lf 16980353229) (lf 3195163)) (node (lf 118209782161559) (lf 105015642808479) (lf 60480052543558) (lf 3244399)) (node (lf 125906229436549) (lf 7315628109) (lf 131407143362735) (lf 16107044899)) (node (lf 1433647) (lf 14430134419) (lf 8389615675) (lf 16108052592))))) (node (node (node (node (node (lf 286727) (lf 138555109113976) (lf 286727) (lf 286727)) (lf 3154436111) (lf 5570600981) (lf 16846119099)) (node (lf 918828891648401540) (lf 30239925518358) (lf 53332690001999) (lf 3178785)) (node (lf 10268893333) (lf 2105533) (lf 127008828350631) (lf 3187075)) (node (lf 25841275035655) (lf 14832738501) (lf 62129856946225) (lf 98967321215016))) (node (node (lf 1409392645) (lf 26941189333009) (lf 9076798002144061571270) (lf 9335178535360133824700)) (node (lf 2951695242168969052172) (lf 1531963) (lf 53332690051153) (lf 3244331)) (node (lf 120409073901723) (lf 125357547602052) (lf 1117024664621465768) (lf 1245219)) (node (lf 1384489) (lf 4058707078566841466894) (lf 9445818464106941382832) (lf 126455917625396))) (node (node (lf 2617319431) (lf 132503030833297) (lf 8255152219) (lf 17249050849)) (node (lf 3025491222364862709779) (lf 68723570810925) (lf 1153045214564909264) (lf 3260743)) (node (lf 999903581552459918) (lf 5436399685) (lf 13429788193594314162220) (lf 11275583528)) (node (lf 1342104577880981538) (lf 6510223437) (lf 2023635) (lf 15302418532))) (node (node (lf 1140924423) (lf 1482805) (lf 6510321741) (lf 3211529)) (node (lf 1237015) (lf 16980091053) (lf 9003074085041039229124) (lf 3162467)) (node (lf 55528894308389) (lf 1794255) (lf 62129856897103) (lf 12214255651)) (node (lf 7315365933) (lf 1008921229322190992) (lf 16712130775) (lf 131956428636256)))) (node (node (node (lf 1335429) (lf 4058562945784431820814) (lf 5503483924) (lf 68727731888189)) (node (lf 96217938927759) (lf 1499305) (lf 6376054863) (lf 3326241)) (node (lf 14563877013) (lf 1630403) (lf 8781695141208057757862) (lf 92368640737296)) (node (lf 56627600613383) (lf 15906480269) (lf 62129789599792) (lf 123156577386536))) (node (node (lf 9463472261) (lf 62125695672361) (lf 9076798002144061472918) (lf 8255168575)) (node (lf 792713258540826760) (lf 4228341811) (lf 53332622934096) (lf 3178801)) (node (lf 14832607387) (lf 5302181895) (lf 1925347) (lf 12215058486)) (node (lf 26940786647049) (lf 14027448463) (lf 1007667) (lf 138550545711156))) (node (node (lf 4765048839) (lf 1466419) (lf 14967087323) (lf 17248952545)) (node (lf 14161240211) (lf 12685107381) (lf 1594330349893869602) (lf 3195211)) (node (lf 303139) (lf 5369282628) (lf 132507057823917) (lf 14362591318)) (node (lf 1925293) (lf 6510223377) (lf 2056371) (lf 16644595832))) (node (node (lf 9740061023700435124228) (lf 32988906012692) (lf 12839492374438441861196) (lf 3326229)) (node (lf 1252047976952643590) (lf 1432179320012849198) (lf 9003074083391570215076) (lf 3342691)) (node (lf 88253503491431971867082756) (lf 1053962173398220994) (lf 7449927759) (lf 14362632278)) (node (lf 15906250925) (lf 1728595) (lf 2039929) (lf 131956697071716)))) (node (node (node (lf 1597575) (lf 16040468655) (lf 51682885648454) (lf 68727664771132)) (node (lf 113810124955783) (lf 1482905) (lf 123710025162959) (lf 3326245)) (node (lf 155035032051730) (lf 630853) (lf 132506789404901) (lf 117657408552976)) (node (lf 88858040197222780681601030) (lf 6376005711) (lf 141303419363537) (lf 131952670539816))) (node (node (lf 11074117765) (lf 11216124826914795126800) (lf 136903762043033) (lf 8188051518)) (node (lf 936845489248256136) (lf 12819341499) (lf 53332488618016) (lf 3178813)) (node (lf 120958896783500) (lf 56630687948871) (lf 62129722662989) (lf 15302066276)) (node (lf 26391030824968) (lf 14966972559) (lf 67076786634802) (lf 125356540198966))) (node (node (lf 11208351879) (lf 3959873587) (lf 14967070875) (lf 3195139)) (node (lf 3556941829) (lf 1548469) (lf 59930162520101) (lf 3342667)) (node (lf 1351843) (lf 647245) (lf 139104127590573) (lf 1925278)) (node (lf 1532067) (lf 132506252353743) (lf 9224480056518695862450) (lf 126458199326806))) (node (node (lf 1155085) (lf 9002857884217955877012) (lf 139103322218701) (lf 3277079)) (node (lf 100615985504407) (lf 12819292319) (lf 61029808365607) (lf 3309933)) (node (lf 99517413499013) (lf 7315529805) (lf 132507192058063) (lf 15302156388)) (node (lf 12684992653) (lf 6107619411) (lf 2056315) (lf 131956831289446)))) (node (node (node (lf 1089541) (lf 12819226767) (lf 122610110881991) (lf 9445872513900345131228)) (node (lf 1187857) (lf 2039977) (lf 122609976598687) (lf 3309863)) (node (lf 12550660251) (lf 6778560517) (lf 132506789404841) (lf 131951059927056)) (node (lf 127005875364007) (lf 5302181903) (lf 141303419314385) (lf 13087703092))) (node (node (lf 13221798021) (lf 132503030849681) (lf 136354006220952) (lf 141304224751841)) (node (lf 5570207763) (lf 16845856923) (lf 9445746397716005191888) (lf 3211583)) (node (lf 122608365592731) (lf 118211393151111) (lf 68726792429645) (lf 16644243576)) (node (lf 385069) (lf 6510223439) (lf 2007251) (lf 136351656640566))) (node (node (lf 13356032135) (lf 12148170899) (lf 1810525) (lf 3293443)) (node (lf 10268876933) (lf 2072765) (lf 59380406698020) (lf 3277149)) (node (lf 1351717) (lf 1679555) (lf 9298240007368015970476) (lf 11274616867)) (node (lf 4094042157) (lf 123709085556881) (lf 16980549861) (lf 138552827412566))) (node (node (lf 13758505101) (lf 30239992635415) (lf 1135030266232520908) (lf 3244315)) (node (lf 118208171532435) (lf 1564861) (lf 60480052543526) (lf 3285391)) (node (lf 6641602578041397330052) (lf 6241755149) (lf 1080995317913600174) (lf 16107462768)) (node (lf 3288719399) (lf 14698569875) (lf 1007707) (lf 16644923512))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105a404c331082d 0x18da405c337090e 0xfc420c480d8bf2 0x184c2d6840a901f) (w 0x14d418d84e29023 0x20562d686369027 0x189631485bb0c49 0x13ae27585bd09e1)) (q (w 0x71c17681850505 0x196c34886a702e2 0x2c32986590caa 0x18a6110809a89e3) (w 0x174e2e485d30a19 0x4a240bc5650c69 0xae609981390572 0xdba40cc5af0509))) (q (q (w 0xa1240dc49b092a 0xfc4206481d84a2 0x47406e8130903f 0x3c407a801c9043) (w 0x10a42e3842e9047 0x10be37f869c8853 0x171e320864d0fd5 0x1a7617982f903b1)) (q (w 0x1e62412c7090d9d 0x1382413c2a1053a 0x152c27348298b62 0xa4414e87889057) (w 0x1cbc147872a905b 0x1cfa418c82d105f 0x20ce413872b053e 0x9c241ac5f90c65)))) (q (q (q (w 0x126421548378042 0x20ee2d686329073 0xa54395483d882e 0x17e431a483f852e) (w 0x19f6384867c9083 0x3ba421c67301d9 0x94413848458ce6 0x21260118021108f)) (q (w 0x81e10582070505 0x1e1a425c54b0c49 0x163a426c297053a 0x1b9436a484f8aca) (w 0x21460e3835b0d56 0xe7e1cf83a51079 0x17841d2c2d90c45 0x71c33186ac907b))) (q (q (w 0x214e2d984e08d5b 0x19d242ac60503b1 0x159431c46758e0a 0x19e6331867890af) (w 0x1f3e3c087cf0039 0x216623e85510c49 0x1d0242dc5350e6d 0x14cc312485d88d2)) (q (w 0x218624c842890bf 0x18da431c5ff0c6d 0x180c22e48658b5e 0x21a62da840e90cf) (w 0xdba355c6ab038d 0x13241d8844f070e 0x170430f486b898e 0xffc091845c90db))))) (q (q (q (q (w 0x1d143a6801c8247 0x3e407d80f307ff 0x1f0c411874e8e9b 0x992411c74d0ede) (w 0xa7c14c81a303a6 0x17e430a486f82b2 0x115e22b84a090e3 0x12860a481410762)) (q (w 0x105a439c6070bad 0x52439248758912 0xd6c41286fa90ef 0xc541a748798aea) (w 0x21f6036870a90f7 0x1a9c43fc7050cb1 0x7d42af48818016 0x762441c4e709da))) (q (q (w 0x1b42169c2d305c6 0xb8e1ad800b10fe 0x9b243fc64b0e79 0xc6c205488584a2) (w 0xca41f88874910f 0x48423a845c9113 0x22362aa84e89117 0xa0a447c5b30505)) (q (w 0xb9c0ec489184a2 0x59c27042e785aa 0x198633186609127 0x102c331c5b109b9) (w 0x181c13085d6912b 0x116c304489787f6 0x32c212886f0bae 0x1c9402f81470292)))) (q (q (q (w 0x74c10d8219033e 0x1ccc39d85070bca 0x1c920e9c8890c82 0xa4c0d1442585ee) (w 0x17c0ac81d30a0f 0x41439241d3853e 0x59c409887e90df 0x17742ed872d0e6e)) (q (w 0x1d0414f872b03a6 0x59c0d841d38c82 0x204e0b388128bbb 0x12ba43fc5f90c25) (w 0x192c39e8899879a 0x1d020e9c1d30902 0x74e0e984690c82 0x1cb244dc6030bad))) (q (q (w 0x59c271489d8532 0x86c10c8876913f 0x56413c829f0346 0x17d420f842300be) (w 0x14142f288890e66 0xa4c397487783a6 0x141a43bc8771113 0x1cf42d082110496)) (q (w 0x56430985330a6a 0x74c284850500be 0x176c39b84690bf2 0x74e43b85d90e82) (w 0x12da283c3f1082d 0x6e40d14509879a 0xf341a941b98422 0x228618d841090ef)))))) (q (q (q (q (q (w 0x196632d86590015 0x103232dc5db09cd 0xc2a451c2710b6a 0x1582452c2190422) (w 0x15862d085a7070a 0x21ca453c11f0289 0xc6c3d2487387f6 0x22ae18d87b69153)) (q (w 0x18d2456c37b0c25 0x47c09b48af85d2 0x220644081c69163 0x71a459c3cd069d) (w 0x16b430946a78d4e 0x16ac26e48b5881a 0x1b46368835a916f 0xb3e17082cf03b1))) (q (q (w 0x102c45cc5ad0c2d 0x22f618d834e9177 0x20f445fc5cf04ed 0x33606682649183) (w 0x4e2132c13d015d 0x155c27448c380f2 0x231e233840a918b 0x194e32a86530015)) (q (w 0xb0232ac12106dd 0x5640dc426184c2 0xd0e18783428373 0x6ca464c251050d) (w 0x5243a348cb82ce 0x233e29a8612919b 0x234613785af0c2d 0x1e3233dc7070cf5)))) (q (q (q (w 0xa840e948d38912 0x2dc03f83e483a7 0x1cc05848d5815e 0x2366090813491af) (w 0x175a46dc0e7050d 0x185215fc2bf057a 0x1b8a46ec53d058e 0x235a412c35b104a)) (q (w 0x86c04d48d780f2 0x238608e814291bf 0xb4616882db03b1 0x1952471c56d0c65) (w 0x206c0a48145076a 0xe242744655861e 0x16cc26f481b89da 0x159431948e584e2))) (q (q (w 0x1464268851091cf 0x125c21348e98bca 0xfec249842691d7 0x23be2b2850291db) (w 0x4e2478c3b30afd 0x15c442848f383e6 0x16c428048f58ade 0x23e6268850c91ef)) (q (w 0x13f247dc5650b19 0xd1c20548fd8b56 0xfc4454840e868f 0xf5c24b84c691ff) (w 0x240e23c84c89203 0x11cc261490587ba 0x14d430a49078926 0x242e19485149213))))) (q (q (q (q (w 0x1b4486c3d106a9 0x24462fc8616921f 0x188a489c8f70835 0x47c160491588f6) (w 0x245e08f81348583 0x144248cc54b0c41 0x159441a491b80aa 0x247e28a8526923b)) (q (w 0x1452490c31506a9 0xe1426449238bd2 0x1986330800a924b 0x134428b85e90a21) (w 0x24a60368354924f 0x522495c3310a05 0xf44427492d811e 0x24be26684fe909f))) (q (q (w 0x24c629985f70c4d 0x24ce38582330e79 0x142a49ac3d10e15 0x158c28a493789a2) (w 0x24ee2e584ee9273 0xc6c3f9493d8c3e 0xdc0f98180927f 0xee61dc862883e7)) (q (w 0x7ca314c05711bd 0x14c430441f382ae 0x160629685808c13 0x10021a2c30f0689) (w 0xc3419244018622 0xc9e1868326864b 0x6920d1c1590345 0x14b42bf41a582b2)))) (q (q (q (w 0x1576295855c8aff 0x156a2afc52b0abd 0x55c0c0455b8a56 0x5fe0ab817e8303) (w 0x23c2066c2bd0199 0x5440cb42bd8a5a 0x66e0a8819a832f 0x5ba0ccc1510331)) (q (w 0x53c0b8416f829e 0x5ce0a7817282e3 0x2312446c5df1119 0x177c49e48c58bbe) (w 0x21ae186886a91bf 0x13c21cfc48f073d 0x197c00544f1829e 0x195e32b800a8cbf))) (q (q (w 0x71a005c65d0015 0x1a940e3465d8d46 0x71e35481c68d47 0xd6a352c6cd06b5) (w 0x1b4c1ad46a98d9e 0x1b3e36a835a8d9b 0x133a1adc6d706b5 0x1bbc26746d38dd6)) (q (w 0x1b5e37484ce8dab 0x133a374c6ed099d 0x1c1c33844cf8dce 0x1976383865c8ce3) (w 0x133a352c7070d49 0x1c2437944cf8e0e 0x195e38486568dcf 0x1aa2351c7090d45))))))) (q (q (q (q (q (q (w 0x1c2436b46a98e12 0x19b6382866c8daf 0x1a6a349c7050d25 0x1c14362469b8e0a) (w 0x1b4e38286d28d8b 0x1b1a359c6ff0d65 0x1bfc00546c78dfe 0x71e37f81c68017)) (q (w 0x1a0a366c6ff0d99 0x1b9434646838dca 0x1b2637286c88d1b 0x1b3a32fc6e50cbd) (w 0x1b0434b46cf8dca 0x1a1636086848d2f 0x19ba350c6c10d41 0x1b0435e466f8d82))) (q (q (w 0x1a3e360868e8d7b 0x7235ac6c10d69 0xd9400e46c18f96 0xc46188801c86cb) (w 0x72186c30d0039 0xc4c00e430f861e 0xd7e1af801c8627 0x721b5c36b0039)) (q (w 0x1f1c00e46e58f16 0x1bb63e8801c8dd7 0x72377c7cd0039 0x1ec400e46f38f86) (w 0x1c163e4801c8dff 0x72383c7310039 0x1e7c00e47098f8a 0x7638a801c8e63)))) (q (q (q (w 0xdba00dc01b06dd 0x441b747158ed6 0x5e00b836e8023 0x1b021b7c77b0e29) (w 0x56c06646c18ef6 0xc4e0ae8312819b 0x1ba236ac1550da9 0x55426746e982aa)) (q (w 0x1b5e0aa86d6899f 0x1b92369c1550da5 0x1ddc37546e58ec2 0x1bb63c286ec8dd7) (w 0x1bca377c77f0ddd 0x1da437f46f38ede 0x1c163bc87048dff 0x1c22383c7290e0d))) (q (q (w 0x1d9439847098ee6 0x76386801c8e2b 0x13ba386c16711c9 0x214c13647318a66) (w 0x22023c5c1670ed7 0x1f3a3cfc25504a6 0x1ffc00880170036 0x1f0e128826e8f63)) (q (w 0x10741fc83330cb1 0x15943d3441d8832 0xf442c847c58f56 0x1f260b3826c8f8f) (w 0x4e23e5c5630c69 0xfcc17147cd83e6 0xf341aa42e387ea 0x21a6434826e8fa3))))) (q (q (q (q (w 0x189431181ef10a9 0x90c11d81d890ab 0x15940c684fe91cb 0x121443148f1899a) (w 0xf0c1e5835a927b 0x25062ff844c8787 0x10b2060c0c10231 0x97416049438b9a)) (q (w 0x251e14081b4928b 0x6c24a4c6e90b6d 0x222a4a5c151029e 0x222e301849d07f6) (w 0x97c1fe80ff01a1 0xd6a12fc0dd023a 0x2394390494d88c2 0x15223ffc7810ffe))) (q (q (w 0xa124a7c6cf0dee 0x34c207495184b2 0x2556230840a92a7 0x255e23084850961) (w 0x217a4acc19b0361 0x2340a4495b88be 0x257e0c6850092bb 0x258624f849d0f61)) (q (w 0x162c498c9310c65 0x25962d7828292c7 0x25724b3c18b050d 0x1f4057495d8206) (w 0xf2e1e584b692d3 0x24224b5c5650b15 0x1adc164496d8bf2 0x184c156865d12df)))) (q (q (q (w 0xba418549718c32 0x25d612b85b692e7 0x185a4bbc49f0851 0x14d443f49798bfa) (w 0x804101863492f7 0x804101863892fb 0x260618d889492ff 0x260e35286f10a8d)) (q (w 0x8040ff896512f9 0x8dc32e86ae92cb 0x261e01584e2930b 0x6ca36cc6a50db1) (w 0x22524c4c151029e 0x14024c5c53f0642 0x133426f498d809a 0xe6c1d084fc931f))) (q (q (w 0x2636025898c9323 0x261a4c9c4cd09b9 0x19143de498782d2 0xdf427149958f82) (w 0x173c311499786f2 0x178416c88c09333 0x26762d586329337 0x13724cfc6010c6d)) (q (w 0x119c1ad49a186fa 0x178446049a388c2 0x2696266898c9183 0x18ca4d3c54109c5) (w 0x26a624584b50732 0x26ae30684d70b6d 0xc324d6c8b70c29 0x184427149af807e)))))) (q (q (q (q (q (w 0x26ce26685b69363 0x1baa4dac0290365 0x26de008801b002e 0x26ba4dcc2e90c6d) (w 0x41414549af82ae 0x26f624084289377 0x22524dfc15f09c5 0x26f24e0c37306ee)) (q (w 0x270e07389bd8652 0x18d24e2c48b0c6d 0x4b405a49c78c02 0x5c24f83db0286) (w 0xeea4e4c103011a 0x2441ed8577067a 0xddc40849cb893e 0x1bdc2a2437386e6))) (q (q (w 0x273e0f389cd8d9e 0x1b424e8c7030ae9 0x14324e9c33b0d8a 0x1bca4eac579033e) (w 0x1f6400d8011002e 0x27661f9840a93af 0xc2a4edc4cd09c1 0x93418549dd847a)) (q (w 0x24e04980b693bf 0x1444285821d03b1 0x188c2a985cb0c0a 0x181431049e18c4a) (w 0xb4c2a9862093c7 0x20a420542d383b2 0x279600b86fe9053 0x279e24584850d9d)))) (q (q (q (w 0x27a624584850da1 0xd424aac3f312a9 0x11a425849eb8652 0x91411e81d893db) (w 0x27be361833a848b 0x22524f8c3290861 0x27d623489f38a6a 0xdba4fbc1210261)) (q (w 0xc4c187815b1136 0x142c10e81a293f3 0x6a42c649fb8a22 0xc42497c4df125e) (w 0x1fc09c49fd87fa 0x8fc04780b493ff 0x13342b2892e9403 0xd3c1cd84b4925f))) (q (q (w 0x281634b816e9407 0x1372501c3bf1405 0xa1a503c3190a7e 0xe5427e4a09832a) (w 0x32c0944a0b8732 0x50c10f809a941b 0x152c30f4a0f828a 0x10d407c88389423)) (q (w 0x14e029891a9073 0x10aa48dc53309b9 0xf3425a4a1381fa 0xf4e1e98590942b) (w 0x13f250bc481095d 0x202250cc567065a 0x5e42744a1b91ee 0x74c28641798a9e))))) (q (q (q (q (w 0x13442744a1d8a16 0x1464268865a943f 0x14642688a1c9443 0x15ac3194a1d8bca) (w 0xcac1cf83a69447 0xc6c270439f8ad6 0x198e331840e874f 0x112622284490819)) (q (w 0x28960a881530505 0x1312513c64d0985 0x522514c64307c6 0x17a421640998132) (w 0x7d60fa817e9457 0x1882516c2df0c49 0xbc0894a2f85ba 0x131a017c0df0272))) (q (q (w 0xec42164a3187b2 0x17942fa4a338856 0x28de12885b6946b 0x28e62f2851d0be9) (w 0x10aa51ac5191469 0x130a51dc42700ba 0xcfc2144a3d88f2 0x29060818430947f)) (q (w 0x179c21986490be9 0x29162a584e89487 0x13a2523c05b0859 0x177c508427584ea) (w 0x249649286249423 0x2102524c6470985 0x16641854a4b8aca 0x278e2a589e28b33)))) (q (q (q (w 0x219a51fc0fb147d 0x191c1d248678926 0x24662ef8918874b 0x1172526c4790981) (w 0x19d40774a4f88e6 0x294e03f80b894a3 0xeb42d04a5587c2 0x15ec2d04a578b52)) (q (w 0x29661fd842a8af7 0x212a415c5df1055 0x17b41454a5b8c86 0x10ac1a089fc94bb) (w 0x4ca4fec5e90852 0xd0a52fc47900fe 0x2986286850f0bd2 0x298e1be844506b5))) (q (q (w 0x299617582ed10a1 0x7c4533c03f02fd 0x187c2e584e90cb6 0x29a631e854b1096) (w 0x29ae16f86450c49 0x29b606a80d70cc1 0x1c1a45dc4691175 0x1cec00880170036)) (q (w 0x11c41fd886694df 0x29c615b81d890cf 0x1854014866114c5 0x29ce136861704de) (w 0x27423cfc79f04dd 0xbb417583990d5a 0x185a53ac6370c66 0xb7c3104a77858e)))))))) (q (q (q (q (q (q (q (w 0x29ee2de85cb14f3 0x1a4c075896702e1 0x259e35586a70cbe 0xb1c13681e50c31) (w 0xa1c027841a8c33 0x53c1d34a7d81d6 0x8cc4a54a7f82aa 0x3de07b87429503)) (q (w 0x10623a1c19f11f1 0x544143483b9076 0x89418548f982a6 0x1c9a4a5c94b1507) (w 0xdec1a74a85852e 0x54c1f885b686f7 0x12243194a8782aa 0x18c0d94a898bf2))) (q (q (w 0x2a1e2fc8a869517 0x2a3628783a914c1 0xd0a547c3f30b6d 0x2a4e2868a918766) (w 0x1d9a54ac2910ecd 0x29fc3ba4a97850e 0x217a3bac6431422 0x3b441d485f8586)) (q (w 0x19c4352856b091e 0x111c1bc846f0dba 0x1c206840f108e 0x1df4252814f0012) (w 0x16dc2fb847b0eea 0x2a143b1815502a6 0x20ee543878307e2 0x2a661c781fb0ab9)))) (q (q (q (w 0x188c31281390bbe 0x53c0a9826d0586 0x34c3238a850ec6 0x1e0c23d87751076) (w 0x54c2db85f7150e 0x44a3bac3f102aa 0x1c9c209883b8876 0x53c0a880f71516)) (q (w 0x12d207bc7270eea 0x1df41e18a810296 0x12242ff894b0c8a 0xb3435d86bd0d1a) (w 0x3dc3b38a2505d2 0x1e0c0e281c10ebe 0xb0c0aa85b7150e 0x1d8c3b8814f04da))) (q (q (w 0x54c3ba83f1150a 0xf2e23383ca81ef 0x3de393829d01ed 0x1d8c0a7815304e1) (w 0x3dc0698775950a 0x1df624484ae81ef 0x3dc4a5c2a10e4d 0x2a061d584c881ef)) (q (w 0x1d0a543c5ff0b6d 0xdd42c847438bd6 0x3f454b4a9b86fa 0xb0c4ad4a9781ce) (w 0x54c0a88a9692b7 0x160254bc0f70eda 0x16062d085a9075a 0x11f454ec03f0649))))) (q (q (q (q (w 0x177c31284e909ce 0xba41618a82953f 0x24642e58a9e9507 0x249623b8924953f) (w 0x289242cc2df10b1 0x1d7c3b381b11506 0x544136829d0522 0x54c5428763029e)) (q (w 0x18242eb47678e4e 0x33615f80cd0242 0x2400380ef11f1 0x19c454a800981ee) (w 0x7140e082cd0d6e 0x54c136860b0e4e 0x7165428763029e 0xd3c31884ff0675))) (q (q (w 0x15141ab8373095e 0x19cc33b86e70d8e 0x1c0a88a250012 0x184c53f80f70382) (w 0x5542db840708d2 0x2a543ba81530bf2 0x1c9c4a586510b06 0x7143b887830ece)) (q (w 0x3dc3b68727086a 0x2614e8726800f 0x1c3938a970225 0x9c4069898900c6) (w 0x1d8c0a980090ebe 0x2162003c14f150a 0x177c4f140098c8a 0x53e2f083a481ef)))) (q (q (q (w 0x29a20a8c46d1315 0x178416941538bb6 0x706247839e82ab 0x7161f6835d07d5) (w 0xafe28785c50a25 0x54a169c3751381 0xf040e041538a46 0xdce0b388468383)) (q (w 0xb8c536894d0815 0xd441e383bf00d2 0xe7e00380d7069e 0x227a1d2c4cd1125) (w 0xfae3c5888712b6 0x18941f6ca990271 0x2ec4c688808a1f 0x9c413682010552))) (q (q (w 0x94444882870362 0x9b2289c007031a 0x94428981b103be 0x6cc1288837031a) (w 0x16da289c4cd031a 0x9f433086098daa 0x2034199833101d2 0x106600384170832)) (q (w 0x102c1f8831b063a 0x5b4138467187e2 0x1b9e1f888868d8f 0x2a7a393c18d050d) (w 0x18923afc63d0a96 0xe1c54e43898712 0x103c53689a28ec7 0x130a3b3c007110e)))))) (q (q (q (q (q (w 0xaac141476d887e 0x223c27f47718552 0x26da3bac2030402 0x12c28147838fda) (w 0x1ba419985650836 0x7041ad86cf0cc2 0x143a41bc0070b62 0x103242cc2df08f6)) (q (w 0x11c0cb48818b62 0x23e6198841a911f 0x16c418c853709b9 0x252e12c82868633) (w 0x22b4205494d81d2 0x19ac06c495b88da 0x5ca4c4c0070ca6 0xf3c38f498b83ba))) (q (q (w 0x7942a349b7879a 0x27062d884e109ba 0x5c008801b0039 0x2a0426149e38e3a) (w 0x3a40758988944b 0x104418e82e294d3 0x1c308853b081a 0x2a0623d862694ff)) (q (w 0x2a0e1ee84790989 0x2a160ff82090b1d 0x253a511c5ad1445 0x2a562c5858f03c2) (w 0x4d410f81f714e1 0x7de0a281430266 0xa14141804b01dd 0x14402a842894e3)))) (q (q (q (w 0x17fc246863280ab 0x206640c8634952f 0x1c246848f10a1 0xf7c1ec80109533) (w 0x12d41ba84b0953f 0x23d600388f49543 0x2a329c0070ca5 0x1c32b400b800e)) (q (w 0xb8e00382e28caf 0x1962330c0070cc1 0x1c32f4659800e 0x1aae00386aa8cbf) (w 0x1a9a356c0070d59 0x1c32e46a7800e 0x1a8e00386a28cbb 0x10720e3c007038d))) (q (q (w 0x1c4b8441d800e 0x2146003885092e3 0x29d24c2c0071309 0x1c5324a75800e) (w 0x1e7e003879e94cb 0x29b2539c00714e5 0x1c4b34a6d800e 0x36c06f87ce800f)) (q (w 0x197c34f819892cf 0x2a9632f86aa9547 0xccc2ba86590df9 0x1bf64048875073a) (w 0x2a9e3ea81670f19 0x65e353869b032d 0x1c22554c3cd0b1d 0x1f9400d8011002e))))) (q (q (q (q (w 0x2ab6330835a9557 0x2abe23e847514dd 0x11a4208826b1171 0xa1c2d984fe9173) (w 0x64417688909563 0x17b4080842a9567 0xe1c1c4410187fa 0x20cc1b9872e8713)) (q (w 0x21b255ac73f0526 0x24d439e486d8b9e 0x2ade21a84c8926b 0x7ee0fd81f90271) (w 0x15607d80550225 0x2ae64fe83450851 0x1cc472807b015d 0x7e40f7830a80f7))) (q (q (w 0x2104104889083df 0x11b42328a6510a2 0x162a0fcc2c7058a 0x2aee2b58633072e) (w 0xc6c207826b09c5 0x64c2b88502957b 0x1b4453686d30666 0x105a0c9c85106b6)) (q (w 0x1b5255fc48f0656 0x2b06198833314da 0x9b2421c6571085 0x2ec4c44ac382d6) (w 0x2b1e1df82e2958b 0x120e24384830da1 0x1302101c2030ae9 0x2ab21c6c38d070a)))) (q (q (q (w 0x60c4854ac9862e 0x14c42ef86209217 0x2a742744acb8a56 0x59c0db4a9d89ce) (w 0x143402f850a959b 0x2b46297852d159f 0xa0a520c3411481 0x12243384ad3831a)) (q (w 0x9445694ad58bf2 0x2b5e2b28aa895a7 0x6343dd829114dd 0x278c3ca806d036a) (w 0x8941b1836d06d2 0x22e42054ad9849a 0x2b5c55548b988d2 0x2a640c4892a95b7))) (q (q (w 0x24ae2b285f90c66 0x24ac4eb843514dd 0x131422f86170552 0x14f41de8481098e) (w 0x23ec2c786330a76 0xd8c2b285f91496 0x1e543fe836d06d2 0xc14565880115b6)) (q (w 0xdb41b48363044a 0xc243f68ad90ffa 0x2b6629e88509257 0xda41b182a114dd) (w 0x6344644adb86da 0x2b7e07c875695bb 0x1eec3d4818d0bb9 0x89439d8291052e))))))) (q (q (q (q (q (q (w 0x1aaa495c7951256 0x8944274ae1858a 0xdb41b4824913c6 0x24ac12587fd06c6) (w 0x24ae18d87828493 0xd8c1b4836d14dd 0x2b96175800695c7 0xc92573c4990ead)) (q (w 0x1b4566403d807a 0xda41b185170f06 0x16e42744ae986da 0x57c0b3850d0fda) (w 0x2bae0da81b70306 0x278c295822500da 0x1fd41258795049a 0xda41b6852f0492))) (q (q (w 0x2baa576c52d06c6 0x2bae297852b0a5a 0x299e2748a6709cd 0x2bbe297852b039e) (w 0x68a578c29d15c5 0x13a42dc8ad10522 0x6c42ee815f0fda 0x1e5429581d50306)) (q (w 0xd3444f4ad18a5e 0x188440085350b22 0x59c13682c30612 0x2bbc3dd878304a2) (w 0x2b4428685b90bd6 0x1ff4578879515d6 0x14b4298822515da 0x14ac1b6836906c6)))) (q (q (q (w 0x2b8c12487f50a5e 0x134c2944ad184ce 0xfe42db4aeb8b06 0x1ab435586d50cbe) (w 0x1ac13682c7058a 0xbac54c4aed8356 0xfe405d8419050a 0xbac40644198bf2)) (q (w 0xdf420c800714e6 0x94413589110c2a 0x1b4c2db44198bf2 0x13c435383f914e7) (w 0x59420c826f058a 0x17e457681b702c2 0x1fb456588010382 0x1e540c2818b15d6))) (q (q (w 0xbb457243f984a2 0xa0c4a6816102ca 0x1e541fc81b10bba 0x31453943f984a2) (w 0xbb417584f10d4e 0xa0c0b0816500d2 0x9440d881b5050e 0x10d457384c6818b)) (q (w 0xd4c43b83bd0fca 0x1b4c05f85b68833 0xb1435586a70cbe 0x1ac423826d058e) (w 0x6140c584190356 0x2b2c40085f9018a 0x1454194852909a6 0x160c1fc89d70bd2))))) (q (q (q (q (w 0xda41b1852d044a 0x1e543fa852f06da 0x2ba44f140bf84a2 0x1eec05f87fd049a) (w 0xc2418282910542 0xdb41b48363044a 0x2b4457182490fea 0x18bc2db40bf8f2a)) (q (w 0x10661488ae287f3 0x2b2c40085f90189 0x59c3f68309060a 0x60c20c87bb0362) (w 0x9241128795017e 0x52205fcad1037a 0x2b8a062c05d00b2 0x2fc3d441bd852e))) (q (q (w 0x3143ab40bf837a 0x29ce421841a8493 0x1042432c8650505 0xa40b74acb84d6) (w 0x78c0f384de95a3 0x2b8e33086ca89bf 0x2112572c31b0749 0xcc450d48458cae)) (q (w 0xce407589129437 0x2ba606d86c09227 0x184a575c6930d4d 0x210a576c5fb08ca) (w 0x17c5234aef81aa 0x2bce2b48850948f 0x9ca57ac167131d 0x122444c4af782be)))) (q (q (q (w 0x14e429b885095f3 0x2bf602c834495f7 0x244257fc31b081d 0xb0c1374b0188d2) (w 0x2c1618381389607 0xc5c18e82e30819 0x118c47a8632960f 0x18ca584c5f9094e)) (q (w 0x2762585c48b0ade 0x105a4ecc31b08ca 0xfde19883f7091a 0xf52586c65d0de1) (w 0xc8c27046d98db2 0x123c1ad4b0f82d2 0x2c4e12c85b69623 0x163a58ac46d0c25))) (q (q (w 0x189a58bc3970ad6 0x2c6e22f8b1985be 0x2c76353818b0cb1 0x2c7e2fd84450c25) (w 0x21442fe82c50c29 0x2c8e0ef88509643 0x2c962c781e10b15 0x11ba593c46710a1)) (q (w 0x12da366c6cd0dbe 0x177c27746df88ce 0x46a594c52f0a56 0xdd42c54b2b8562) (w 0xd3a596c53b0c26 0x205a597c3970736 0x8c32c481791fa 0x25340d881b501d6)))))) (q (q (q (q (q (w 0x15d410182090512 0x23f636886a90df6 0x1cea598c3f112b5 0xc743304b3395be) (w 0x191c23d8a2c966b 0x2b4a59bc52b145b 0x197c27886e905d6 0xfc406a85b714fa)) (q (w 0x17e40b3802904a2 0x2cee14e87949673 0x185413681e51672 0x9442fc873b0f86) (w 0x6f43d48b371002 0x64a59cc4190f76 0x207c4438671091a 0x2cc42db8abf03f2))) (q (q (w 0xb1c12885f907e2 0x64e0de87a9058a 0x18c3558965036d 0x35406b81130cbe) (w 0x19c639d80d304d6 0x2cdc40081931671 0x2ae20c9c4190f76 0x193c08983e900e6)) (q (w 0x34c26184c100aa 0x1dec30b87c308be 0x1cec21a836906c6 0x44c0c58a8a9673) (w 0x1cec069826b0ce2 0x2b4c17482488ce3 0x36c4fe86c10fea 0x10a439d877b01be)))) (q (q (q (w 0x16fc21542499666 0xd1401985e909de 0x57c0b387ed1572 0x14bc29583690ef6) (w 0x19c442340338852 0x92402a81130066 0x1ea4599873b086a 0xb1c1628b3b037a)) (q (w 0x1f645738b331672 0x17e420c87bb0326 0x6f43d48b371002 0x140a019c7e50e76) (w 0x77413641938306 0x19c622f8af88493 0x239c3bdc5ab09fd 0x1adc16647e58aca))) (q (q (w 0xa044074a8b8cba 0x2a2c0b0822f0362 0xb0c18586510c16 0xcc24484a5017e) (w 0xba40de87a915b6 0x2ae62c182ed05d6 0x1c35380e90839 0x9b4014816702c2)) (q (w 0x94401984890f86 0xd4a003c2ed05d6 0x12d4195814b00da 0xcc2448a750aea) (w 0x10740c68a1a883b 0x1aac356868d0e06 0x20042fc8a89058e 0x2ae418587fd0c8a))))) (q (q (q (q (w 0xbac17680070586 0xcc24480bf05d2 0x2be2003c1bd0f52 0xcc29585311636) (w 0x1fb44cb84ae883b 0x1bf428b83c702ca 0x16e420e87fd11fa 0xca41ce82bf0a2a)) (q (w 0x61443a87f501d2 0x2b4c14288010306 0x224440a8639127a 0x1eec1288007101a) (w 0x1224297852d0832 0x1e540de87a90066 0x10762dc8514800f 0x1e39d829d000d))) (q (q (w 0x13fa298c0eb0cb1 0x19da37ec205041a 0x1a8a47eca710016 0x52c34482eb05da) (w 0x12bc20483549437 0xcc50d83cf00da 0xbac5844a758f2a 0x16943fa86451002)) (q (w 0x14ac29685a30a2e 0x14ae1de8033017e 0x2a8429583cd0ff9 0xcc53a84b1096a) (w 0x9b40b381610fda 0x6f43d482510f86 0xa743ca84190f76 0x145c3f6452b8e76)))) (q (q (q (w 0xd4443b831b0ffa 0x17a428a850d0652 0x14b40c1818d0fea 0x1c3ec80330a5e) (w 0x145c43b87fc94eb 0x145428687ed0652 0x1fd40b381ab0bd2 0x2244569826d0306)) (q (w 0xcc297852d04a2 0x1eea544c0070fb2 0x14ac39d8a890522 0x2bc40de87a90f2a) (w 0x1adc176865c8a57 0xc5c5634a89859a 0x11a445c84af081a 0xd8c1928b291002))) (q (q (w 0x1b04021816502be 0x59c3f680df01b6 0xcc12880d304e2 0x22e639d81bd0f52) (w 0x8bc550c1e70b21 0x19143fe83cd1512 0xba418582a91002 0xcc29582c3017e)) (q (w 0x29941f9844c8ffb 0xf1c1df81150bf2 0xb1c23f84af026a 0xd8c3fe860b08d2) (w 0x14ac16184a506da 0x6f43d480331172 0x10241a684ae8a57 0x14544238329073e))))))))) (q (q (q (q (q (q (q (q (w 0x29d43fa81ab0bd2 0x14ac4488ad30306 0x1c3ec852f0a5a 0x1ea401984190f76) (w 0x1cec14e8795037a 0x1cec06f8ae8869b 0xf94322847e873f 0x1e403980b90272)) (q (w 0x7541cf86c10136 0x2fc1b6836906c6 0x75639d8033094a 0x11fc4658b290fd9) (w 0x43c036813914ea 0xc9404384290e3a 0x34062808d02fe 0x5140a4811d03aa))) (q (q (w 0xd8c0e7830b0eae 0x1f6425280bf06da 0x1eec3ca8481000e 0x1ea4019834d0832) (w 0x23f205fc73b037a 0x1ac0d5827101aa 0xba4448818b14ea 0x2002062c251000e)) (q (w 0x2fc16182df1602 0x1ea40198795018a 0x2bc420c87bb037a 0x1cec00387d915be) (w 0xce06b8658800f 0x105c05fc04d1589 0x6da062c3f1101e 0x102a0b4c02102d2)))) (q (q (q (w 0x20d20dec3211342 0x2bfa0e7c39b073a 0x16ac31a41d587e2 0x1c0c1ad8203037a) (w 0x16cc0de86a8869b 0x18042ba82b50df6 0x1a143568119138e 0x17ec30b434d869a)) (q (w 0x19844ec835a86c7 0xdb62a0861486d3 0x66a1cfc3210815 0x10660d981b703fe) (w 0x2102295c39b0d49 0x13c0d9452d85d2 0x191c23d876c809f 0x299426f836c8a5f))) (q (q (w 0x17dc319436d891a 0xcc420c44df8c4e 0x1c761f888088d83 0x5cc0da81bf0335) (w 0x10620dfc4191316 0x6fa39dc35b0d42 0x195c32f86990d2a 0x1e5618b835a8eaf)) (q (w 0x1ea60d9898b0369 0xc2a3ddc11f0281 0x1fb632387d985be 0x1fd641a839d10a1) (w 0xd6a3fec48d1621 0x123424785f91662 0x1a6427e84189003 0x7fc42886a30742))))) (q (q (q (q (w 0xa2a45cc1b3036e 0xc2c2e18855114a 0x1c2ef86470c46 0x203410687f49197) (w 0x95c35547f5906a 0x1a4434d81be9317 0x14524d0c6a50da2 0x18cc39c8563114a)) (q (w 0x155c39e81d911ce 0x17dc30286251096 0x53c32385c30b96 0xfc420b832905b2) (w 0x1ea253ac0070e52 0x6fa13fc5b704fe 0x133c36a86910d42 0x16dc22389a0837f))) (q (q (w 0x6fe3ab80c3037e 0x1b5434a844704fd 0xc741958aac84ff 0x8bc2a4858a888f) (w 0xc7419581be899f 0xd24026837907e2 0x203c1f884170e3a 0x198432f827e837f)) (q (w 0xd241f8831d088e 0xde402680e90662 0x203c1f88417037e 0x7541f8840d081e) (w 0xcdc0c48850837f 0x230429989be83ab 0x133c2c7427f8c4a 0x844da44cf873a)))) (q (q (q (w 0x8401481b68e3b 0x268614b872e8eaf 0x29d4323827f0e6d 0x9fe14b82d90e6a) (w 0xe7427d82810e75 0x11b42328835101a 0xa5c0d9804d0e82 0x314010802904fe)) (q (w 0x6fc204845f01a6 0xfc420b8267101e 0xe541ce858a84ff 0x1cee14689a0872b) (w 0x218a4d0c2270d4d 0xc5c3d484470502 0x13432f86950636 0x26d640783f1082e))) (q (q (w 0x102c20b802b017d 0x99c0df83f1101e 0x35c57740bf84fe 0x5840ef827284ff) (w 0xe742ff835a937f 0x210a53ac6390c6e 0x203c1f88417009a 0x111c17588629513)) (q (w 0x211c0b3816109e2 0x105c026825101d2 0x10342078379101e 0x239c20c4ab987e2) (w 0x105c0268aee958f 0x2b6e06b880f07e2 0xc5c2238ac1150d 0x2b0606a83f10636)))))) (q (q (q (q (q (w 0x1cb456fc2910f39 0x105c1a489b495cf 0x203c05d802b07e2 0x26d605f81bf15ce) (w 0x1a7408e80150e29 0xb7c18581fb026a 0x7c3ab8225145a 0x26d4205845f018a)) (q (w 0x1e8c06986470e92 0x1c05f83f1037e 0x9cc0f38546803f 0x26624dac1670e1a) (w 0x1cdc4ccc8cb0bbe 0x1c940b382c305ee 0x39c12a827104de 0x2b1a574c7290c8e))) (q (q (w 0x296c351873d0d32 0x94c16181df03fe 0x6dc0d987370b5e 0xc8c012827104e6) (w 0x1cbc5748a8902ca 0x103c4078417009a 0x2b1e1f8840d08be 0x2ae642381651571)) (q (w 0x26e44654ac7958e 0x177c31185cf0bee 0x221a465c7290c8e 0x1cdc0b384e30812) (w 0x11ec16f872f1196 0xa92465ca2d0a66 0x17bc56388cb04f2 0x232e40783f101ce)))) (q (q (q (w 0x1ef2563c2910f6d 0x2b1c52d8ae98522 0x1b4c15486a695df 0x17dc2db88e30c6e) (w 0xcc456385df0c46 0x59c0b082c315de 0x2a2412a827104de 0x103422f8647082e)) (q (w 0x239c0cd48e387e2 0x7fc3518aef0d32 0x16bc12982c303be 0x9c413981b70366) (w 0x238c0b28323004a 0x103c4078417009a 0x2ae41f8840d08be 0xb7c23d8aee91c7))) (q (q (w 0x1b061a486c095df 0xfaa578cadb11c5 0x94456043eb8636 0x267e175899e9603) (w 0x2c26128816109e1 0x157438d869d13bd 0x188c2ef87770ea6 0x16dc03683710bee)) (q (w 0x63443186d508de 0x77c0db81b10502 0xb0c166862503b6 0x117c4cf8b0904da) (w 0x9441f58b010816 0x196437086b915e2 0x238c06b80d514da 0x13405f86471196))))) (q (q (q (q (w 0x182c40783f1082e 0x1ed2431c007003e 0x232e55c87350522 0x59c58448e395b6) (w 0x6dc031883a95b7 0x2b6c13682cd03be 0x1ae44718251133e 0x34c06b80d50cb2)) (q (w 0x7c43187351196 0x39c20985ef0c16 0x203c1f88417009a 0x19841b486d4803f) (w 0x9f42db84f50e3a 0x256c1ce8adf0502 0x2ec2fc880d106a 0x2fc0df872d0f5e))) (q (q (w 0x203c1f88417009a 0xb143fa40bf803e 0xa443e0427d88ca 0x9bc13e83698e82) (w 0x103c1bc841704aa 0xb3213ec3f1081a 0x1adc20c84fb106a 0x26fc353865d0d36)) (q (w 0x6cc0db825303fe 0x594012827104e6 0x103c4078417009a 0x58413e44f587e2) (w 0x13d4544825504e2 0xfc420b804d04fe 0xbb4353427d901e 0x18235bc80d058e)))) (q (q (q (w 0x1e43768061811a 0x117c09a8139023a 0xd24036840b0e46 0x6dc0d880630306) (w 0x1adc3ae82cd03be 0x267c56d826d0586 0x34c06b86590d72 0x9f412880e91572)) (q (w 0xca4026801f017e 0xfc440780e7082e 0x10bc4058418803f 0x2fe33986770d52) (w 0x1a9c0ea869b0831 0x2fc07641d58366 0xa4205895508ce 0x13406280210056))) (q (q (w 0x203c05d83f1082e 0x8bc3808202817f 0xe7430086ad0d9e 0x119c31c863714ea) (w 0x25544bf8281031a 0xa43ab81b30816 0x2fc06280210056 0xfc420b880f037e)) (q (w 0xaa431b40bf803e 0x1af416640c58c02 0x3140dfc4691346 0x2a2412a826f0656) (w 0x103420b816502c2 0x13d4544427d87e2 0x9fc13e827104aa 0x203c1f88417009a))))))) (q (q (q (q (q (q (w 0xb340ef81b084fb 0x119c57c427f8502 0x29d40c2839d0aea 0x9fc56988910c72) (w 0x267c56d826d0d6e 0x29b432c87030d72 0x9440748ab901ae 0x105c02680bf04fa)) (q (w 0x7e00f880f07e2 0xf8c1ee80170135 0x1c262814907ae 0x1b7419586a4817f) (w 0x1ba213ec37908de 0xcac198827f8d9e 0x9f430783498b6e 0x1194368442f86f2))) (q (q (w 0x8b44d044f588da 0x1ade23d87e0845b 0x70c15689b30335 0x35c0b288468337) (w 0x22e105808a855b 0x82e14182b30b6d 0x1cda35cc5af0c25 0x2bdc46f47f5958e)) (q (w 0x202e2a5884b0586 0x20ee18b8333088d 0x6ca027c049009d 0x13c20d804b008a) (w 0xd6c4cb839e809f 0x191440587f490c7 0x232e574873c9017 0x117c18a83691016)))) (q (q (q (w 0x212a405c40d081e 0x238e3fa88df85be 0x13ba4d0c54b14d5 0x29b4027815f14f6) (w 0x1adc2ef854b06b6 0xc5c18a83f111c6 0x1914471845f0816 0x2bbc3f346b787e2)) (q (w 0x202c1b486b70e7a 0xfc4244848d091e 0x26d432c86f48d6f 0x9c44cb832304aa) (w 0x202e0b3840d081e 0x29b4246848f10c5 0x1adc0b3804f1016 0x1b3235bc01f07e2))) (q (q (w 0x202e58b84451536 0x103420783790d99 0x218e246848f07e2 0x2a62471c01f0912) (w 0x6d42db82290c02 0x1a4025816104d2 0x20ec536841b009e 0x12341f8883706b6)) (q (w 0xc5c06a80d7091e 0x14be2978734906f 0x48408e807913c9 0x131409a813907b2) (w 0x1d2c16f87130c8e 0xdc411982910f6a 0x102c22f86cd1016 0x238c069852f106e))))) (q (q (q (q (w 0x12041f884130bde 0x7c247848d0912 0x14be1b480070d6e 0xc8c53182550cc1) (w 0x1034207870d04e2 0xe6c53946b782ce 0x1adc19182551017 0x59c1f8840f04e2)) (q (w 0x1114241846e8d6f 0x1b8418d840b132e 0x35c06a8a6d0cb2 0x14bc0b3804f0d6e) (w 0x194a297c01f07e2 0x9f436e841b01d2 0x31a13ec37908de 0x122413e46dd81d2))) (q (q (w 0xab4206840f0892 0x9f61f8825114fa 0x63456986310a05 0x12342478794906f) (w 0x18bc304479594da 0x18261438285031a 0xdd43048415069d 0x1e54205844508de)) (q (w 0x7c13e8a6d0dc2 0x14bc1f8825114fa 0x11ba13ec01f0912 0x1ff2237c997088a) (w 0xfc4237840b0642 0xc8653686e102ce 0x121c24189a3073d 0x35453686590642)))) (q (q (q (w 0x29f413e8167108e 0xfc42978251055a 0x111c539427d803e 0x140a190c3f104aa) (w 0x2144369818911ea 0x6ac1a941898da2 0x6221cfc6d50a06 0x183c21785b7091e)) (q (w 0x9c41378161058a 0x103423684690642 0xc861f8840f0892 0x6d4114822707a9) (w 0x1a436d818706a6 0x61e35488510666 0x13c0b08253091e 0xf560228352844f))) (q (q (w 0x61c223c41b072e 0x89c13782c5085e 0x11a4190804f02c2 0x103c224840d08da) (w 0x75445c418787e2 0x16cc12982c703fe 0x9c413981b3036e 0x61c0008165004a)) (q (w 0x1034207844908da 0x1b0420d418787e2 0x13c32b86991086 0x35406b83f104d2) (w 0x196440584f483ab 0x35406b83f1009e 0x9a40ea840b03ff 0x20020eac18707e2)))))) (q (q (q (q (q (w 0x9a60c3822794da 0x9a4027826b1221 0x9f40c383f10812 0x3b420d4269803e) (w 0x2c1ad86770736 0x35406b83f114da 0xccc03483508017 0x63c19c88ee81db)) (q (w 0x16dc30a86d30a8a 0x13d436786f70bf2 0x123c236844507e2 0x7fc0b0826b0016) (w 0x9a4205844508da 0x9f400f818703aa 0x7fc443400b87e2 0x2c0b3804f0d6e))) (q (q (w 0x2e13e801f07e2 0xe5c1d08661073d 0x16dc20d818901d2 0x584162860f085e) (w 0x1124137846908da 0xab4206840f108e 0x61e1f8825114fa 0x61a0c4c18d0a05)) (q (w 0x29f413e801f044e 0x61e00583f104a2 0x6142ee82011121 0xb14163865f0d56) (w 0x59c423826d01aa 0x9441568a7d030e 0x2e1f8827d0016 0x25220c3c489003d)))) (q (q (q (w 0x111a0eac62b0aca 0x12c20d41ff8736 0x1a5419980690f52 0x7fe00081ff0d9e) (w 0x2c100c73b15cd 0x9a628b84e6844f 0xfe413ec0e912a1 0x1ba459a832184b2)) (q (w 0x940d9433987e2 0x964a68661005a 0x96012818d0671 0x5fa19cc02106a9) (w 0x1344134439f8aae 0x76600381d884d3 0x1a721fcc00710d5 0x1c2b0442f800e))) (q (q (w 0xb9e00382e6888f 0x220a167c007059d 0x1c168446f800e 0x120e003865485a3) (w 0x2152008c0070021 0x1c4724487800e 0x5e00380168a5f 0x278200dc0070035)) (q (w 0x1c0aa4561800e 0x177600389c882ab 0x2a7a122c0070489 0x1c0fb460f800e) (w 0x1e003807a83ef 0xc8437483170d9d 0x123c24683f11076 0xce61ba833880f7))))) (q (q (q (q (w 0x195630586cd14d2 0x106a33bc375069d 0x123400588630caa 0x89c205801f091e) (w 0x19561f881a70c16 0x3b436683391311 0x102c247848d01db 0x2c305886307e2)) (q (w 0x7a219cc1a7003e 0xb2c1aa81ad0356 0xdf41ba86bd0d5a 0x18240c282eb06fe) (w 0x2f44a6827d0d9a 0x123400588630672 0x182c113840b091e 0x7c32a841507e2))) (q (q (w 0x29a420d41e9834e 0xfc40f4802b00f6 0x182c005822710c6 0x262203dc1a7003e) (w 0x6344a689130e3a 0x2c00f886300f6 0x1ee0d3860b044e 0x3620f4c2570415)) (q (w 0x1ea105c94d0e3a 0x1ee0d3801f0912 0x5ca0c3c1a7030d 0x69c113417383ca) (w 0x3ac199841a844f 0xce633088008597 0x1b4433086d30641 0x123424781ff06b6)))) (q (q (q (w 0x69c00f800b07e2 0x182618b802b044e 0x2a6431a822f0405 0x262412b827b0eae) (w 0x61438083210b6e 0x82c36786d30316 0x17e423684f50cde 0x111400583f11002)) (q (w 0x1eba101c1a7003e 0x80c105c741052e 0x102c03d81a70016 0x123c1f882270c12) (w 0x25d2101c1a7003e 0x1c7419c427b8bfa 0x89c0c6894d1226 0x80e10181a7003e))) (q (q (w 0x82a190c2970e81 0x1ec0d3800b0406 0x80e008871480f7 0x200436781ff0049) (w 0x123c246800b07e2 0x80423681a7003e 0x2c1f8881f081e 0x122443181a700f6)) (q (w 0x960d3801f00f6 0x2f42db407b8dce 0x21fc33784d501b2 0x102c19185f91002) (w 0x69c005801f07e2 0x1e8a0ffc81f004a 0x2562304c735052e 0x8144204655846e)))))))) (q (q (q (q (q (q (q (w 0x17e44be81b10412 0x26ac20c806d0caa 0x17e44d689090a82 0x6d41a585908cab) (w 0x6bc2c483548697 0x66c31a85750696 0x58c16481c30552 0x133432a861109c6)) (q (w 0x2ec05e841b0b6e 0x1b3c38085f9000a 0x2c3c26684188337 0x36400080210052) (w 0x19bc35e86b50336 0xfc424788010d42 0x94236801f088a 0x7fc20481a70016))) (q (q (w 0xb2632e896e8337 0x941f8819b15fd 0x29940b189a68337 0x9f420d839b0636) (w 0x66c0a883f101d2 0x69c00f8445004a 0xfc402783388697 0x7fc1a581a7003e)) (q (w 0x7a20cc0250646 0x7fc1a581a70672 0xdb219cc0250646 0x106c2d782890736) (w 0xce40758a7d0316 0x5441f8841909b2 0x69c00f80250336 0xfc4532834c8673)))) (q (q (q (w 0xd36012819b02a2 0x1a34052c14d0149 0x8da1b6c6ab130a 0x19ec3598687014a) (w 0xdb415a80c10d02 0xe5c1d1841b0502 0x1c740c2834d0736 0x2624010802702d2)) (q (w 0x14d430885b3099a 0x1384027860d0a82 0x1114234800b09c6 0x7fc1a581a7003e) (w 0x66c1f88339081e 0x14ac3354027804a 0xa453480d90836 0xd2c19c840f004e))) (q (q (w 0x7c1f881ff088a 0x66c0a881a70016 0xb7c2874027804a 0x2960138320809f) (w 0x69c0c3800b0c11 0x191c14b876c8183 0x17bc20980a50182 0x7c03d845f0902)) (q (w 0x6ac4cb40a5834e 0x23fc076894d0d9a 0x13141de88a906aa 0x2943d187af0c8e) (w 0x9c26984810016 0x89c03d844508be 0x7c2478187004a 0x6c37f400b834e))))) (q (q (q (q (w 0x2c395401f8022 0x9e1288a7c804b 0x5c101407b94da 0x1b92060c01b014b) (w 0x1ea076c0110036 0x13e40cc407b87e2 0x36c06f870882d3 0x8e412081d8830f)) (q (w 0x9f459586dc8337 0x9c4207802d0cb2 0xfc4013825100f6 0x47c0ec41ff8d0a) (w 0x4e409a807d0407 0x5a42db422785ce 0xbf417d81d882d3 0x8e61bc840e846f))) (q (q (w 0x7da120c1f10c49 0x38c383427d823a 0x17ec22642fb81ba 0x3b600b80ec8643) (w 0x76200fc017003d 0x15a42c7433985e2 0xd3610281988697 0xdb6005883f0e59)) (q (w 0xa1c31782ed02d1 0x3c413e4169850a 0xce617a833884fb 0xdb6005884d06d9) (w 0xd421d1c2090331 0x106618e840f0042 0x66226cc31d1591 0x15b431a44f98d42)))) (q (q (q (w 0x9f600c827c8a57 0xfc42fc84650691 0x162636a8a868693 0x1312304c00b1059) (w 0x92306c64307ae 0x229c0ec4025905a 0x9541a44655846e 0x163212ac31b1076)) (q (w 0xa3c39743498ada 0x9600580250c12 0x35406b865909e9 0x952304c40f0816) (w 0x17e4598860908ca 0x2b0a12ac3f1157e 0x298c2db86d5157a 0x81431782eb0d46))) (q (q (w 0xa1c14286990d42 0xfc420a833102d2 0xd6a0b4c48f04a2 0x3a433084d90cee) (w 0x2c0b4841b0832 0xdb401283f1004e 0x138a0b4c48f091a 0x1a9c36a853902d6)) (q (w 0xbb417585b70aea 0x1b3453a85ff152e 0x18e220ac70304a2 0x9221d1c8910746) (w 0x22c35380a703be 0x1bc1d182ed05d6 0x10541ba837f06aa 0x1a2c3328699029a)))))) (q (q (q (q (q (w 0x196432986570cd2 0x2c20780d700f6 0x9541988abf04a2 0x3a41f880270a0e) (w 0x2e012836d101e 0xc6c26c86610b11 0x2afc198800b063a 0x141c1f8802704a2)) (q (w 0x941b6880f01d2 0x11840ff86d08017 0x2afc00589a308ce 0x5a4012836d07e2) (w 0x123424784d88017 0x103406a80270816 0xdb401283f10016 0x1ec560850680f7))) (q (q (w 0x944005840b081a 0x941b683f1004e 0x96122830a8017 0xb22013ca930a21) (w 0x22e106807b83ce 0x203a053c4cb0a21 0x18fc48a41698912 0x3c407a87ce83ff)) (q (w 0x9562bc850c8493 0xf5c1b6c4730f61 0xdd626384c31506 0x18321bfc49b0f61) (w 0x2c3ad43a38936 0x106627c89a2882b 0x13a220dc6431421 0x76227cc54b0a4a)))) (q (q (q (w 0x155c0ec45078432 0x18262348ad48b13 0x199637580f10ea5 0x13fa1a4c97d0691) (w 0x2b622b4c5690322 0x3c438a46698a76 0x11cc23c801a81e3 0x19ee09087b08cdf)) (q (w 0x11ba020c0810081 0x11e41b64685864a 0x11cc33780a486db 0x16e42e284ec814b) (w 0x1a760c182868d1b 0x1a86236846510a1 0x1ace00581a71065 0xa2a35acb0d0a89))) (q (q (w 0xf7426442fd85fa 0x126c3d8836d0d6f 0x29ba1bac375092a 0x65455246c188f2) (w 0x1b6e57581708d9b 0x1ec236ec67b0289 0x4e2370c47108ee 0x66c2bd46e78586)) (q (w 0x295a16ac2d505ce 0x152c16a80f70336 0x78c545419b8a4a 0x28722bdc2a905ab) (w 0x268c57c46e9857a 0x13e43bf47018382 0x59456d44f982ae 0x1c0e41b841682cb))))) (q (q (q (q (w 0x103c230883b082d 0xfc424480e9081a 0x1d9a39dc489101e 0x1cf418d81c10596) (w 0x17d428c851d0e6e 0xfc420984a5087a 0x17cc286443d8bca 0x29bc4528a250afa)) (q (w 0x180c302838f03b2 0x7fc0fd81390b96 0x10f439a8a2d08f6 0x1ca42ec80d305be) (w 0x10f615087390bca 0x7642be88a50a19 0x1554301860514de 0x176451681ff0aae))) (q (q (w 0x134428c85e50e52 0xfc439c8aff0e6e 0x13120ffc2511606 0x1cd22f9c3b10752) (w 0xa8421e873b03fe 0x7fc198870283ff 0x7fe2f783f11066 0x70443a83330ecd)) (q (w 0x24a2199c31b07e2 0xa84444443d879e 0x21da0ffc1ff0beb 0xa8444e476d80da) (w 0x27ea0ffc1ff0f2b 0x19040ff47fd9522 0x2006069885883ff 0x9ce139885f0e19)))) (q (q (q (w 0x10ba0f9c1f3117d 0x7c40bf470d8aa6 0x132c2bb850a9017 0x158423a84e10f62) (w 0x44c03183510652 0x12940b4843b01ce 0x34c18d81670826 0x1e6457f82df0012)) (q (w 0xa5c3d683f10d66 0x183240fc00b0f02 0x158430187b10762 0x207c3f4847b0c46) (w 0x1cfc3c082df0012 0xb0412243b18016 0x27ac4fd481f8616 0x39c089806300a6))) (q (q (w 0x104c25281690876 0x2bfc069831b0522 0x19ea029c3f10d66 0x11ec09a875b0746) (w 0xb7c00480530fd2 0xec42de8aff01a6 0x14e005873f07e2 0x18c1a8832b0ecd)) (q (w 0x203c07380eb0226 0x104c25284890876 0xfc457f80d30636 0xc2c217875a8657) (w 0x1e04516859d0aa6 0xcac3f443a385be 0xa5c3d680530746 0x2c39f82910f7e))))))) (q (q (q (q (q (q (w 0xccc3d6405383fe 0xe8e0058803052e 0xe8c3f4880115fd 0x134c005873f07e2) (w 0x7fc00587f900a6 0x25604a81d880a7 0x191c40183330fd1 0xa5c3d680530c8a)) (q (w 0x14e0ff800b0e7e 0x152c28b80091539 0x1c02199c4d10bbe 0x5a60b480eb14da) (w 0x1fe439d83331006 0xa443df82970f5a 0x2c02987f10e7e 0x5a439d43a383fe))) (q (q (w 0x126c084814882d3 0x1ec41858215144a 0x180c302842f03b2 0x28b431185550aae) (w 0x177c3c082df08f6 0x1fa43ad83b18c8e 0x1cfc02987f10746 0x1efa029c1ff0016)) (q (w 0xa5c3d682910656 0xcae0ff800b0e7e 0xcac3f482df1229 0x2c02985c30b72) (w 0x19c4401432b83fe 0x16e416f89190c46 0xcac3f880530b86 0x1fa2029c1ff0016)))) (q (q (q (w 0xcac3f880530762 0x7fc005873f0eb6 0x200c0b487e880a7 0x1efc02986450c8e) (w 0x1cfc14b82910f5a 0x13b2029c1ff0016 0x5a62ef84e7073e 0x2912195c2e70615)) (q (w 0x1c0c3df439f8bbe 0xe8e19883f10522 0x14c1d186b30f31 0x1eb2029c1ff0e7e) (w 0x7fc39f8053052e 0xbcc4a240538016 0x16842bc82e683ff 0xec607b82448747))) (q (q (w 0x7622cec4750c45 0x2143d845a18aa6 0x21609a81390242 0x7ae53381eb09d1) (w 0x19c62b18183057d 0x287a33dc5230ebd 0x18142c446b38a2e 0x187c2e58a668b13)) (q (w 0x188c2c486248c3f 0x67c17e458985ce 0x5a61928168833f 0x90446242fd801a) (w 0x1a443b42418aae 0x1cee23d85888e03 0x9b23afc56715e5 0x37c461476782c2))))) (q (q (q (q (w 0x67e2f5819e905b 0x33e06784590801 0x28d2200c0710f9d 0x57427c44598bb6) (w 0x17ae2f589d489f3 0x1cea2c4c5df0b11 0x3c003473b8bbe 0x1dd60c88774800f)) (q (w 0x13e2289c1670a25 0x36c13e44f98bbe 0x20de272862484fb 0x20ee1e4806b1559) (w 0x188c31286050b41 0x173c14545a185ce 0x12541bf48438b86 0x8dc496865486ff))) (q (q (w 0xd3c41d8350846f 0x20ee09081448cab 0x230242ac0730225 0x1f36172847b0f9a) (w 0xfb409c81f31501 0x190c172847b0bc2 0xdfc26241f38f9a 0x1f361c083248c87)) (q (w 0xffa22ec12708b9 0x16f431148598036 0x3d4078485f8b96 0x9ce0b3827281e3) (w 0x169a431c2930f69 0x9343ec486b8af2 0xc2c11d848690eb 0xb7c4ee85a0890f)))) (q (q (q (w 0x4ec30780b09107 0x2440a4413b8242 0x2da45cc49b113b 0x22fe04881490756) (w 0x4ea109c21303b1 0xc7c429413b80f2 0x9ba429c16d0d8e 0x80c0a3425384a6)) (q (w 0x80e1d683ab0446 0x174a120c2410c3d 0x1f822e9c86d0b36 0x224230fc1b702ce) (w 0x2c2436c2ed030a 0x197c0ea48c1811a 0x231635689d09187 0x1f22359c5df0d65))) (q (q (w 0x115c0a448e384a2 0x115e04788bf0282 0x1f62472c2970ec9 0x34c02748ef85d2) (w 0x172c13a48ff84e6 0x152c508884b02a6 0x2cc38741538a46 0xcc447b87028167)) (q (w 0xbac3554275831a 0x23de03887148e07 0x172c16e82d914cd 0xb662a58a111096) (w 0x157211fc23f03b1 0xf3449041ef83de 0x239c2d688089213 0x244e11289729013)))))) (q (q (q (q (q (w 0x2ac248ac18d0fc9 0x1f42490c565031a 0x15d218fc06b063e 0x149a2bac633041a) (w 0x57c27784eb09a2 0x16440db83150a66 0x24b6119806d1252 0x251635286870295)) (q (w 0x139a298c0e90a61 0xf944a4c3850702 0x25461ee8a6e929b 0x1aba130c2f104c1) (w 0xc6c4fa42f18cba 0x2566229847e8d5f 0x4e409883830976 0x59c1d3496f8172))) (q (q (w 0x25d62a58a2c92e7 0x131249bc577126d 0x16fc21349a78c9e 0x26ce0c28b1c9357) (w 0x10ac216849f0689 0x142c02f81a2936b 0xc7420749bf8a1a 0x274623884c29393)) (q (w 0x2ba4eac5df0ab9 0x198c3d2409d813a 0x5742eb49dd9152 0xb7431249e182b6) (w 0x14bc19542dd8aa6 0x174c52e432b811e 0xcac1f486290772 0x5242188059068a)))) (q (q (q (w 0xd9c09382f7020a 0x49e1fd85ed06c2 0x9142a983390615 0xbd4006809c8657) (w 0x1f429780e50062 0xfa41f681ef0aba 0x49431185df0656 0x49c09182df145a)) (q (w 0x180c41e836106ce 0x13144e8843510ce 0x27624984710c8e 0x143c09c8a29010d) (w 0x278407285df05be 0x2740e58019001e 0x180c238883d06c2 0x274421a83fb0bda))) (q (q (w 0x1e8204ec6470926 0x14c3ee412380a6 0x7be0298732824f 0x28b204ec09d0522) (w 0x125c30642f58a66 0xee618d89928657 0x247a1d9c3b30b49 0x1cb22aec3290ac6)) (q (w 0x191c395873704e6 0x9ce147847b051a 0x143c1c7832b14dd 0x28b413980d30272) (w 0x274323847b05be 0x414506427383de 0xce40728999026a 0x2741b7801b0022))))) (q (q (q (q (w 0x155c2aa828d03de 0xb7c3118605145a 0x21a147c5df0c8e 0x283409b8135006a) (w 0xf641d48431020a 0x18141478497098a 0x188c2aa85570b9a 0x27432382df145a)) (q (w 0x9cc2ef81ef0bda 0x12641ff403588f6 0x9ce02989d6813b 0x109a01ac2910069) (w 0x177c276868d0ba2 0x152c4958928851f 0x24941f480ed13c6 0x191c51282df0c4a))) (q (q (w 0xb7c492432b877a 0x124c1958ab68673 0xcae32384350986 0xf7c307801710b1) (w 0x289424984990656 0x191c21a8ab70986 0x125c518432b88f6 0x143e24989d087d3)) (q (w 0x26aa195c29d0655 0x170c4a145d38b72 0x122c2b586388c1f 0x134428c850a8c53) (w 0xa843d6468d8bca 0x1d9e163876690b3 0x109a231c46306b5 0x109a2e4c5c90baa)))) (w 0x48fc30f0622 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6862968002277859770501),(4,16980517069),(5,991319),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(15,981897982156128310),(18,9445818437715709345954),(19,74357498236005668575559814),(23,8117540273316076634245),(25,1787958190533656582),(26,16980385975),(30,13691822229),(32,7231902889799566033029),(39,9445872508401713119380),(41,2072663),(42,8191327264454321799303),(48,59847953106111429574983815),(61,490925898380771374),(66,614084758006532751171282698360),(69,4095668111361614233652),(73,7674777876554807648392),(74,6862963503626974257287),(76,8191286718315256602774),(78,8302039254093500825732),(82,8302030241950336450612),(83,9076843046385531273315),(89,515036255277526834930159779856),(95,42540184482971909164453014456585412758),(96,981897982156111924),(98,6308732987),(102,5111776360372363224599643454431387),(103,14363025563),(118,981897982156013608),(120,6641544022998964535348),(123,9445872508951535780027),(128,999917878961954963),(145,139102583685172),(147,139104865665144),(157,68007944116079295816859781),(167,1139548159779504309),(168,8389435469),(169,633901773859782885566607753384),(170,633901773896662832675353378978),(178,17531453764973553806098438),(180,626467786025566779028117192836),(183,10773132750418941878276),(184,10773348923201055662084),(185,10773389486384832880644),(188,73753367372096930460377261),(191,810742502202318980),(192,1026915284316102788),(195,1008890439170834528),(196,495452588557656105),(201,91816603738182),(203,17531416839961858464342022),(204,10847144907794660253702),(205,77380587593330982384902306),(207,8523220018653901873302),(209,819750800968704134),(210,1035923583082487942),(220,100067437764742),(222,55531914543181),(223,3579087227950046068780),(224,7584014415),(226,131956429430928),(227,220455974060076),(231,8389255239),(233,1121523314164293729),(234,122105677245192745599516722),(236,102266259734690),(244,441397847418920998),(245,604186074354943536044875063464),(247,16980295832),(249,9335079445719279796372),(250,1067452079008948356),(251,67103500285674912543326356),(252,4612104896077780934709),(253,130306893258900),(255,1126003273486475423),(256,442420),(257,4239536171769933726358021562687630),(259,30239925592079),(261,16912449588),(265,860289795288826018),(275,76472675441733133778714769),(278,1783457341564592145),(283,67102135271651103913197713),(284,51132794249236),(287,8892168410377017901201),(288,42540427918933106160482620631105831080),(290,132503634845858),(292,9150301217023463555192),(297,32989308690452),(298,74357830281905344559308966),(303,118209647992979),(304,1126003273486491802),(306,67404108413587084887031944),(308,9003096605238333579460),(313,1139530566855147724),(314,463918594066391081),(317,563003834994483255),(318,999920074226868371),(319,3763586205431351590988),(327,5132024103121295533908185363021988),(342,30240126869509),(348,8117549264022321381516),(350,131957435981998),(351,1071984270166769830),(352,9224227824150620029087),(356,274751466596843564),(357,47834259185671),(359,103915996954786),(360,12685000866),(361,6778658893),(362,558479892791279653),(364,633901773675301929082827800744),(366,1153060609002799277),(369,373841655125557252),(371,139100905914530),(376,167679415926828),(378,16980385901),(381,99516004081798),(382,626467786025566779028117192839),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(396,62129185644621),(399,508962289739964421),(400,4612109407376003186714),(402,13691822212),(403,15302434948),(405,139103322169497),(409,139104396042469),(412,1153060607929024717),(417,117661570228358),(418,126457663250566),(419,50583038468167),(420,67077793480751),(421,508963388110798895),(422,10847144917140509089798),(429,224306412503116),(431,923326993851793540),(433,68725651497020),(434,932334193106534532),(436,16912449590),(437,986377388634980484),(438,1117016417478754424),(439,119860593524899),(441,454893802491289620),(442,77380403125888046870028408),(445,59928753053766),(447,9150598493085333971064),(452,1153060606586691772),(454,1067476821644869837),(458,62129655373895),(463,9335137996365948010660),(465,5192923329041194570895913798467746),(466,463926291520200745),(467,6778798116),(472,77380587593330981109899426),(473,77380144848943670346965168),(476,7248601189),(481,1837530776884428881),(485,62128917159968),(489,508966138030718993),(490,43985162919943),(500,9445746394417134690449),(501,9445872431975855726633),(502,8855504633851362640020),(507,6912958551),(508,9445746394416664862917),(511,86871217586308),(512,74959046177398833338679416),(522,16644292695),(524,252569087896788934609271578630),(525,9335178533710396661980),(526,9039976579837755703462),(530,12819292312),(532,999917878962077846),(535,105014904504479),(542,53330877685777),(547,633901471333153050184327233708),(548,6376087572),(555,4543789646985258791548028705710216),(556,1153058409308528856),(558,75566055071195379099197599),(561,15053106167432971141196),(567,623995533130310267332200071364),(577,8301953676907440758934),(579,633901773675207330398156898449),(592,67707742001203571594543246),(615,7383104139014794921884396546482217),(620,405366852047486982),(623,76473561164703736517214302),(629,1062977070777794724),(632,2028384578034299038793861311807492),(634,217711691669582),(636,1139536611148849264),(643,860289794953240738),(644,62128917282848),(647,9445872500154771898583),(649,463926290647785513),(661,67077793103919),(662,12818817134),(663,102266460979345),(664,1787976884513071108),(685,1135039063399366828),(686,5030646720749089049756153724919879),(687,1135039063399170220),(688,348491185552484634634799332257669102141602),(692,508963389318815791),(698,110621214004751794283593791),(701,558480992504234021),(703,131957436039342),(704,77380144848956866029813934),(708,9445872502353861918882),(716,9445818464655153545404),(718,9445872513900344991932),(720,77380587606848379209236642),(739,141303955292256),(740,999917878962077875),(745,1103503968993730758),(750,4888607949871806898032869779841159),(757,8892375605650314944687),(761,1153045214430617799),(762,2039862),(772,68725987008567),(774,9335137992517187502287),(775,1130522268155822230),(780,563000534513369133),(783,68917036291753589344641032),(786,1153060608667254972),(788,62128917176382),(801,633900261816956547207403921528),(809,213856219611140),(810,279801652587444636142385905670),(811,216055242866692),(812,218254266122244),(813,9187541525778134745284),(814,213858904293420),(815,222652312633348),(816,224851335888900),(817,59380406452244),(818,8412404431376664789092),(820,37783101318059662709833774),(822,3252501),(823,123709890871443),(824,1044962120431427623),(826,3252503),(827,51132458647620),(828,3350807),(829,1139547611097505980),(830,3219739),(833,3318043),(834,623995533130310267332200071300),(838,1121527164602982598),(839,3350817),(841,3252517),(843,3350821),(845,3252519),(846,91812912316438),(848,4612104896077579534380),(849,216057927548972),(850,213861052039244),(851,217707194990636),(852,216060075294796),(853,222105241501740),(854,224854020571180),(855,68727060865121),(857,9335137998565105508516),(858,33853944789819433645621292),(859,9445818456959310561485),(860,68726725247027),(862,3350845),(864,1013431426824650904),(866,3252551),(867,454892702778163205),(868,3318087),(870,255033179546521786635035754500),(871,222657145061452),(872,217709342736460),(873,218259904036963),(874,224307217989731),(875,216060880781411),(876,33853465129440271045066768),(877,30225285519868054475153412),(878,614085362469514625425756831864),(879,53331683287072),(880,9335169517714511872120),(882,756685010740740136),(883,120956212314173),(884,75264487748623468070289505),(885,1026900988382969956),(886,1134987379439861884),(887,1080944183911415920),(889,963850593599782998),(894,56631426015279),(895,819735405523927094),(896,508960088904769543),(897,1819488887765319724),(898,1035908187637710950),(899,83572682702980),(900,1008886589873487968),(902,9335137999112176418975),(906,810728206269186100),(910,22542538678277),(915,463901001544704022),(920,9003042556542897651821),(925,9445872502354197463202),(929,8781695141208258961583),(934,118207768879236),(939,26391030702085),(943,34156250045217882449068076),(945,14832672933),(947,562979093835259945),(949,454900949786730532),(950,508960088904769553),(952,33539064520742),(954,56628540219439),(957,67627347927078),(958,53332488675408),(961,1026940575633997924),(965,454900949786730537),(970,2039860),(975,18135842856281024290144260),(980,88255274414892394825711620),(984,1117012568181407864),(989,855786744209129614),(993,32989040254996),(994,1080990366486618164),(995,62129655119889),(996,454896551270432809),(997,16040017982),(998,14027366532),(999,1116972980930379896),(1000,62128917086216),(1004,140754468454576),(1010,62129319952422),(1014,139103321964720),(1018,15301640246),(1022,4990064567963310287404147288637574),(1023,1116994974048518160),(1024,9445872508401713160213),(1028,62129319952471),(1029,851279296895164548),(1030,8389378110),(1031,6308945942),(1032,68726725247044),(1033,563012082606710825),(1034,6308913214),(1035,508967237945180222),(1036,60477300727830),(1037,9003056068993060806820),(1038,34088551882774),(1039,633900866870027045895014727839),(1040,846776246419480716),(1041,84122774044758),(1042,192970331111500),(1043,10268639272),(1044,55531511775268),(1045,9335137996365948010692),(1046,990895282383364229),(1047,10200989736),(1048,442408),(1049,983080),(1050,8389509214),(1051,77380587557302186238509221),(1052,9076811512392851906713),(1053,999919526551478422),(1054,1153060609606779061),(1055,1482792),(1056,8389509182),(1057,1130507972356915350),(1058,387322213545590788),(1059,30240126828564),(1060,30240126607365),(1061,9445872508951536042172),(1062,10268082216),(1063,62129319575569),(1064,3320765255823988736044),(1065,55528894136325),(1066,7969682573058819367045),(1067,62129319952446),(1068,98966315139124),(1069,1026904286313717869),(1070,138548666441821),(1071,1153060608063275196),(1072,8302007728899599098006),(1073,136904230830134),(1074,51681207705638),(1075,1139534415481462938),(1076,37387422310420),(1077,77380144830941916288123055),(1078,30240126918697),(1079,118209782153367),(1080,8389492796),(1081,74357940935341591244529842),(1082,1153060609002553489),(1083,62128917102600),(1084,33854018585810625662386222),(1085,13221101638),(1086,83572547723273),(1087,8389492828),(1088,6644531220),(1089,77380587606848379209367714),(1090,32989040255012),(1091,6778749010),(1092,16711352374),(1093,139102919516319),(1094,9335097462319832735908),(1095,10846928735012546469897),(1096,34088551882790),(1097,454917442998018089),(1098,59380406648900),(1099,74357940935341591244529847),(1100,62128917299292),(1101,76473634987712128990462130),(1102,8191286718314182787217),(1103,486444289657053225),(1104,6778748948),(1105,50581091942420),(1106,140750106255527),(1107,999903583431549078),(1108,125356405727284),(1109,125356539945014),(1110,563017029805252677),(1111,12818792558),(1112,990895284665180300),(1113,62128917102660),(1114,68726725246996),(1115,67627213692996),(1116,8301967182756440096913),(1117,68725986852924),(1118,6778650694),(1119,62568921720526025079791752),(1120,7674561686727914750087),(1121,2292187138128010853389459626442756),(1122,33854018585804027250196524),(1123,53331817504836),(1124,30240126844950),(1125,16107044918),(1126,8191210145025285537832),(1127,563017031214735452),(1128,563000534983155732),(1129,963862685744357416),(1130,72543814246061062355009672),(1131,936832844864536709),(1132,990912327162519700),(1133,83016819294246),(1134,563017031214342189),(1135,1153060609002873052),(1136,999886538518192270),(1137,454896551404675113),(1138,10939998260),(1139,67077793439838),(1140,1121523316177813670),(1141,74357239914028594649227462),(1142,9076811514592278274246),(1143,140754468339775),(1144,508963389520142377),(1145,990895283725705364),(1146,4095641104608263618604),(1147,54407307243950137368674356),(1148,56630687973398),(1149,62129655570480),(1150,25994192765705135744663556),(1151,633901773527669423092334501929),(1152,9445818456959042117839),(1153,1153045214162190541),(1154,1153054010859258061),(1155,1153045214363582679),(1156,108309479432200),(1157,9076870067985173766183),(1158,62126970511368),(1159,62126970707985),(1160,8389361724),(1161,140750105337905),(1162,508963389050380329),(1163,990895284665180308),(1164,9445872513900143747260),(1165,130298906689604),(1166,68727060881502),(1167,609133602681357510002217107588),(1168,508963386433019926),(1169,8781690634858913120422),(1170,9445872500154570481852),(1171,8892371100950437871782),(1174,5030641768988784073043443722821649),(1175,508966138433806377),(1176,76473561092628545058742366),(1177,1080947483116707881),(1178,131951597060177),(1179,74357830281905344760897734),(1180,9076838540037124833391),(1181,9261364533069014925476),(1182,6510305342),(1183,138553766936645),(1184,423388948615282714),(1186,405366852517371920),(1187,2324537477657939599368),(1188,9003056068993060839629),(1189,30239120080915),(1190,604187283280763150677002821838),(1191,37480722248671019093557292),(1192,8892344073304957108376),(1193,9999892548),(1194,6510305348),(1195,6510305312),(1196,1135030266232406171),(1197,68727664689229),(1198,8191322747111201710215),(1199,463924642386993193),(1200,9150589481488032718968),(1201,626471412470813042770552012880),(1202,3691388975),(1203,1116976830227726456),(1204,792728651904958600),(1205,62129655570512),(1206,68727060865084),(1207,623987370962314238804687421576),(1208,4612172457768168833068),(1209,55531914305577),(1210,139104396026081),(1211,7969961827575153287318),(1212,68725651243067),(1213,68727060865116),(1214,8187682863),(1215,6308634671),(1216,7248584796),(1217,37480832969667857997201452),(1218,4132331908230449299472),(1219,486444287844851717),(1220,234198726703366148),(1221,1819484489450373164),(1222,56631425687559),(1223,59380540940324),(1224,56631426277455),(1226,1157525168114761782),(1227,55531578957860),(1229,9445872497403442266260),(1230,7382786142),(1231,6308716599),(1232,139104396026076),(1233,224306882388046),(1234,56631627014151),(1235,1085491220154384592),(1236,67076719501344),(1238,563009333827764284),(1239,108312969494662),(1240,4612140933121606918180),(1241,17531453724441157293981700),(1242,609136020532996765649718132870),(1243,131951059804241),(1244,12818792542),(1245,74356870862035935812698271),(1246,972895727079120967),(1247,609138438975003871658447847592),(1248,110016824881920224040419396),(1249,972895723387936791),(1250,67076719501374),(1251,7382483003),(1252,5503090693),(1253,8892371093253319286929),(1254,33853944789827131569438764),(1255,33853944789827131569438781),(1257,30830929201458765682499590),(1258,9335156015163040694444),(1259,981902380337037398),(1260,8389435483),(1261,56631627382820),(1262,1026919678335156244),(1263,1153054008510218385),(1267,222657614962764),(1268,217709812637772),(1270,68725987065888),(1271,14462706768234515324934),(1272,9076798001593969721415),(1273,563012082607030340),(1275,986391683158671500),(1276,42041825443638678169279933591151755396),(1277,609136625549358428175966994566),(1278,69823657410009289765077124),(1279,990904630581035153),(1280,8892267488468435869836),(1281,53331616104480),(1282,15089670863666976956420),(1283,68726255534157),(1284,463901001544548359),(1285,56631426162767),(1287,67102983763327300746215558),(1288,9445872513900143747292),(1289,74357129233564152391721113),(1290,62128917299232),(1291,122602056810576),(1292,62129319985231),(1293,283757016047165456),(1294,1121527164602982497),(1295,9003074085041173471396),(1296,1121526065091354820),(1297,62128715882575),(1298,1153045214430691535),(1299,1121520017173348568),(1301,8523368657784919343254),(1302,16980476129),(1303,9445872513900345131181),(1305,9076770979996205965462),(1307,549493036112338997),(1308,9445854496203099398360),(1309,9076798002144061571207),(1310,1153045214564909261),(1311,8191327264457945718919),(1312,74357461301979076927676551),(1313,9187577559523157352663),(1315,9076770979996205637767),(1316,1139534415682830552),(1317,68727060881470),(1318,1013431976446263501),(1319,9224385468831423414426),(1320,1787976332609732614),(1321,936861434247258248),(1322,1085480221950484616),(1324,9076798003793396162710),(1325,9335137994716412084412),(1326,7932955736241568268438),(1327,1013422626436186257),(1328,71939646596776409689276550),(1330,3320765255824324354092),(1331,604186074354943536044875022504),(1333,139104396083420),(1334,224853684822022),(1335,119860593524888),(1336,10256777048639016419346),(1339,563017029805056045),(1340,1153060609606975724),(1343,37783101318053064498905094),(1345,1153054010859307213),(1346,62127776063527),(1349,558479892791279660),(1350,71939646596776409890603142),(1351,67076786708530),(1354,307043285955912527111399260236),(1358,9003074085041039229132),(1360,508950742452011053),(1361,30829305680793252013326340),(1363,8412679160296561352741),(1364,62129789739056),(1365,1008926177124515936),(1366,3320765255821304053764),(1367,139103053660312),(1368,495452587550883862),(1369,56628540252207),(1370,684613120836411412),(1371,9445746396616157954201),(1373,67077793480783),(1378,234199826416320516),(1381,414368553207504933),(1382,454892702644117512),(1383,9076870068535266394247),(1384,10773132750418941878293),(1385,463904850171043881),(1387,62129319977008),(1390,463901001746030614),(1392,14905532195049400811564),(1393,179771359150084),(1394,56631627259945),(1398,8389492827),(1402,486445391383273513),(1405,34156176249234388490338350),(1406,126457663250575),(1407,6778667028),(1410,141302009331852),(1411,414374051302244358),(1413,67077122302031),(1414,200664764760108),(1417,549493036112338963),(1418,68727664902221),(1419,62128782958640),(1420,1139548161054703836),(1423,68726725271643),(1424,309517654139239919536151314476),(1425,27203708975711765798461486),(1426,62129789599789),(1427,29319882625419318772744236),(1430,563017031214809165),(1431,6375989316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687506,get4 s2687506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b2494c0530f65 0x1be42a4492b87a2 0x281c42845498d5a 0x264e2d88afe9287) (w 0x574288499992e6 0x7d432d49ab82b2 0x7d629185db09da 0x58c4c781e10361)) (q (w 0x263e2b2870489db 0x248e0ae81591245 0x7440ac86e911d1 0x1ace2a586b28dd3) (w 0x9a474c3df1499 0x9e0ae8159002a 0x124233bc3790ced 0xcb41a74825904a))) (q (q (w 0xfec1b749d19416 0x177c2a584ee93c3 0x23f24f1c15d02ae 0x23f612880d501ae) (w 0xca4f2c3f514e1 0xcd432c403381aa 0x10441a780d501ae 0x268c25789e7062e)) (q (w 0x27ae35386ab0d5a 0x10f44fac29d0ec1 0xcd42814a078e52 0xfd42064a0b832a) (w 0x281c26c8a0d81aa 0x12bc31884851416 0x78c1384a29879e 0xb7c09c80d30f86)))) (q (q (q (w 0x28a422f84690f0a 0x7404383cf13d6 0x52404882eb05da 0x3c00c81cb093e) (w 0x21e1748251002a 0x21c1b7849d1075 0x1bf4428408785d2 0x10324f5c5b107e6)) (q (w 0xaa40f189eb037e 0x6fe12887c304e2 0x281c16f89ff0039 0x117c23484090f0a) (w 0x34c00a800f0032 0x1fc514801c93d7 0x6416f847d0272 0x522503c015001e))) (q (q (w 0x7404d83cf142e 0x74400a800f0032 0x120450d84b08137 0x1aa41f9832083a3) (w 0x285e258814b0d12 0x65419a83d5050d 0x52c25586890cae 0x93408880b887ab)) (q (w 0x12dc1de83cd0dde 0x10a408a8a1707aa 0x27c03f81d1028a 0x281c3c286190136) (w 0x944279834513d6 0x354069835d05d2 0x21c1b881bf01ae 0x3c37987291046))))) (q (q (q (q (w 0x21e3a280150032 0x52421483b50689 0x26e00a84350932 0xba404d80870ee5) (w 0x64379874509e6 0x1ca40078823002a 0x21c56989f4810f 0xa7439440878e52)) (q (w 0x26c13a86e48137 0x21c00a800f0032 0x4561d48344810f 0x1bfa0e8c2f707fd) (w 0x3c00c80870522 0x1ca44728729002a 0x13fc1cd899c810f 0x21c2b7818d0312))) (q (q (w 0xa7437282910dfe 0x5400c800f0e52 0x5740ab881a810f 0xf56274855f04eb) (w 0x145419e89e113f1 0x1de437985e90c33 0x642b185650912 0x5740ac8015001e)) (q (w 0x6430c481b8bb2 0x5740ac8015001e 0x297408283fe8c33 0x54007815b0032) (w 0x2c3b7415b82b2 0x5400c800f0f9e 0x1bfc0e8815b0526 0x56e00a800f0032)))) (q (q (q (w 0x5740ab81cb07a9 0x74600587ce8397 0x7441eac2a10e51 0x239600a800f0032) (w 0x13ba4cec2eb0cb9 0x21ee2aa832910f6 0x1de42f486191246 0xb7c4b185650ac6)) (q (w 0x117c23487850bbe 0xf340ae8157095e 0x6400788e50de6 0x248c3bc49e1802a) (w 0x27ae4b185650ac6 0x29b427d81bf1121 0xe7428a835b0e0a 0x5400780190ac6))) (q (q (w 0x6fe194815d02b2 0x16ac35888930469 0x267c31989650d46 0x162c55485390142) (w 0x16e42f08715037e 0xca402482df13d6 0x119c23087d10f0a 0x1bcc18d86af117a)) (q (w 0x12bc22f8a1511ca 0x3c00c89e10dd6 0x6fe1e6815b002a 0xe2211ac2f10469) (w 0x271a178c64105be 0xbb457d438985d6 0x1ac631a858b05d6 0xfd418c80211559)))))) (q (q (q (q (q (w 0x2cbc4aa88871142 0xd5445e8049037e 0x3c00c86eb0636 0xcea4f0c3cd002a) (w 0x119c36886c5010e 0x2cbc1aa804913c2 0x1f3c0058955117a 0x64375831b07aa)) (q (w 0x6fc1e68015001e 0x7560ea8a9493c3 0x186628a887b0c31 0x158c2b287790bd2) (w 0x177c379848b152a 0x119c234878500a6 0x540078019088a 0xf340ae815902ae))) (q (q (w 0x21ee4f084d3037e 0x5740ac81570c31 0x2a542b1898f0bbe 0x1bcc4f084d3079a) (w 0x1e1400a8019001e 0x195c04389ee8c33 0x104402483f50042 0x186418b834f0816)) (q (w 0x122c1e6887b0016 0x1c1230cc1bf090a 0x18642f4898f810e 0x64007800b0de6) (w 0xbb43344619802a 0x1214245887f05d6 0x642f487051496 0xd3a4f5c015001e)))) (q (q (q (w 0xca41fa806909b2 0x146c28a827b0dca 0x1b4c2b186690a1a 0x292c31a852b0ef2) (w 0x14f429d86d114ca 0x3c00c887f0bf2 0x134c0ae8159002a 0xc5c29d881093df)) (q (w 0x10c441184409023 0x27e624581be93eb 0x27ac4fc848513dd 0x1f3c00586f30c32) (w 0xf3400a800f0032 0x21ec4f081bf02b6 0x1ba44c743d587aa 0x74400a800f0032))) (q (q (w 0x5400780190b06 0x27d42e941d193c2 0x21fc29984ef0b7e 0x5740ab846913d6) (w 0x1bcc4f08481094a 0xca41aa831503a2 0x3c1ea815b06a6 0x6fc1e680150032)) (q (w 0x158c491898e82b7 0xe6c0ad8485152a 0xd541a983170652 0x278426981bf079a) (w 0x3c0e886f307aa 0xc920adc0150032 0x746007815b05e2 0x14cc178c3cd0b15))))) (q (q (q (q (w 0x6fc27785551036 0x5742ed815703a2 0x25aa0dfc9e102b6 0x3c00c87050a66) (w 0x242427741d1802a 0x6fc0e5851903a2 0x27841ea815b0bb6 0xf340ae81570b06)) (q (w 0x6fe14986fe82b7 0x1ca20e5c53310fd 0x17cc1a141d1852e 0x29343e684ee87ab) (w 0x16fc19e836f071a 0x208c41c842914b2 0x10d40ae81570e8a 0x6400786f30bd2))) (q (q (w 0x54379809d002a 0x7e204ec019001e 0x14d44b688cf1576 0xa4437f809d0dd6) (w 0xcac3bc87850bf2 0x56c3b98729010e 0x239437981d10e2a 0x27600a8019001e)) (q (w 0x17b408282f70515 0x576082823682b7 0x15940c185150e09 0x1bfc40c82890ac6) (w 0xc4c21880e7020a 0x74604e8311061e 0x7e621a80f910c1 0x74452585e90e09)))) (q (q (q (w 0x120450a428b87fe 0x174e2368810871b 0xc4418788230861 0x286442845f38826) (w 0x8142d582b303c2 0x1f942c788e70b16 0x235400e42b38aca 0x1b9409a8233027a)) (q (w 0x89414e8111021e 0x7604e83650b06 0x1b9429485df1255 0x52c14e86ed0b06) (w 0x15ac285835b0d1e 0x1c1400e858f0ac6 0x118437682df0566 0x12bc22f846908ce))) (q (q (w 0x2aac25183cd142a 0xc3c1898435086e 0x2741af836b06ca 0x1184159401d8902) (w 0xf3425783cd08ce 0x1c141ff81f91556 0xc44187842d0bd2 0x2741af836b06ca)) (q (w 0x108400e42b38e9a 0x268a00ec4810566 0x239c25785ab1432 0x6ec29342b3879a) (w 0x1ac43c184e709de 0xacc31784850916 0x162c29981e10d5a 0xbac17685651552))))))) (q (q (q (q (q (q (w 0x2aac37f8705079a 0x10dc2dc85ed0bd2 0x742148431086a 0xc3418985830e9a) (w 0xdac1b28311061e 0x1b9200ec09d06be 0x7438341bb852a 0x142c10e857e803b)) (q (w 0x120414542b38a22 0xa2e00e86ed101a 0xffc38285e903a1 0x18dc31a84810aca) (w 0x6340dd4421803a 0x1bfc2f482830e0a 0x12041ff828d03a2 0x6ee21085af003a))) (q (q (w 0x60c12d88650dfd 0x158c2f485150bae 0x6ec42b86390e0a 0xc3c18984210bee) (w 0xa2c2f0801d0622 0x78c59341bb813a 0x23f442387c3081a 0x17fc2d689c70826)) (q (w 0x1c5444881950ad2 0x16ac27e839b0376 0x215c2f686ff0c6a 0x742f487050aca) (w 0x2aac1958706832b 0x159442086ed032a 0xdac1b285e90e0a 0x65600e809d06be)))) (q (q (q (w 0x215c31c89390e09 0x60c07384310902 0x1bfc1288891050a 0x6ec38a8a6f0522) (w 0xd94187836b0626 0x7404e831106be 0x1484159401d832a 0x14d45108782832b)) (q (w 0xa6c53741bb8a66 0x2741b5836506be 0x3a426c865483a3 0x12344eb40eb81d6) (w 0xd7c1b2836b003a 0x123c4eb425b813a 0xd7c1b2836b003a 0x96c075428b813a))) (q (q (w 0x744eb828b0662 0x2741b5836506be 0xd9400e89d71012 0x3ae04e836b06be) (w 0x29bc07582a30dc9 0x2741b5835f06ca 0x13bc0f888f281d7 0x3ac0df41f183f6)) (q (w 0x138c13589ac81d7 0x227a0dfc31b15fe 0x654372425b8636 0xc3c189858304b6) (w 0x6ec2f281d10e2a 0x14c37680eb0e0a 0xd941af801d13ae 0x65604e836b061a))))) (q (q (q (q (w 0x1e0c2ed851908dd 0x160c0758705032a 0x275c029830d0626 0xdac1af8365003a) (w 0x23e438240eb813a 0x160c2ed846f0a32 0x14c1f8830d0626 0xd7c1b2801d13ae)) (q (w 0x3ae075809d06d6 0x3ac3758535037d 0x275c02983f10dda 0xdac1af8365003a) (w 0x3ae0e88715013a 0xd9400e800b13ad 0x1f3c04e836b06be 0x124c51d401d81d6))) (q (q (w 0xe5402489d281d7 0x11841e688bd0fa2 0x24da0cac31b08ce 0xebc05741bb867a) (w 0x127452c41d18172 0x17a419e88ea84b7 0x32406581308517 0xa8e54685a68197)) (q (w 0x44a198c2c51365 0xe5603181ab11b6 0x10861eb8649097d 0x128422b821100c1) (w 0xe0c0604061811a 0x2162216c44f0756 0xf5c05244578bde 0x3e43a4448d87ba)))) (q (q (q (w 0x128e24c87488943 0x3cc38a44bf8f42 0x11d4060452181f6 0x12d41e589e88ad3) (w 0x40c07f891e8797 0x1a419d461993fa 0x1ba61e688bd0fa2 0x27a23a2c2a10e59)) (q (w 0x2bfa3a6c7a90d26 0x216439647739382 0x2a0c05284c29023 0x14d449748199202) (w 0x1d1400587ac9037 0x2166426872c9047 0x2092430c3b515f9 0xa4439648658736))) (q (q (w 0x22f6168830a90f7 0xb22472c2571365 0x299a475c2eb05da 0x23ce2c581c90a66) (w 0xb4416d8579088d 0x23e60f388ea888f 0x1642484c2c313bd 0x17c1ea491f845e)) (q (w 0x1464268868d0a1a 0x17c0dc43d58bca 0x33202fc50b0a1a 0xb9c1d840cd819e) (w 0x98c06840cf847a 0x6e62f481ba81a3 0x6ee08285ed0861 0x10d4173c00b0f41)))))) (q (q (q (q (q (w 0x1c5407888e08763 0x10b4056807300e2 0x2f40ea40ad8e92 0x19b42cf80d90f56) (w 0x22a44f489e709ce 0x221c18a8317063a 0xfbc2e8840b081a 0x117c1de80f90862)) (q (w 0x12141d48393085a 0x186c30e872d0e92 0x117c1de84af0c16 0x141c28a40bd8f46) (w 0x162c45487c50aae 0x14cc3b287ab0816 0xfbc2e886210e1a 0x4bc15d85cd0b7e))) (q (q (w 0x3e40a181490862 0x10b422f83bd0eca 0x1d241d783a9075a 0x1ac43d240f18e5a) (w 0x155c2d787ab0f8a 0x10bc14186210aa6 0x5240c6812f05d2 0xa7407c87870286)) (q (w 0xe4c1de87650e5a 0x170c2dc842d075e 0x17b43ce85e90f4e 0x1c47b41d58246) (w 0x474096842f015e 0x3e40a181490576 0xebc091842d0eca 0x1f142c782250e5a)))) (q (q (q (w 0x75432287ab038a 0x48c25283bd0bd2 0x1c05e80f0800f 0x117c1de84af090a) (w 0x1e8a003c123094a 0x1e3a4800708f6 0x15a205ec5ed1425 0x512003c383000e)) (q (w 0xd9c23f40f1820a 0x29215dc3e503ab 0x107449540a58706 0x60c26d87a509a2) (w 0x6d40db890d0b22 0x17bc3c3823300da 0x8c44a1441d8f56 0x16ac2fd85fd0456))) (q (q (w 0x8ae29a88cf0b22 0x146c28585e905cd 0xef411587a509a2 0x1c441d483ad0726) (w 0xf64388841d07b2 0xef405283ad0752 0x1c3d787ab08be 0x123400383830576)) (q (w 0x2964250872c814b 0x37c1b5422b8bd2 0xd04055813101b6 0x1d2407c84310286) (w 0x17a43b289110586 0x1144115844108a6 0x17bc22f842d0f5e 0xe0c23f836707ce))))) (q (q (q (q (w 0x1e82115c0a5000e 0x117c1de822b0efa 0x50a052c0a50f46 0x8ae08a805d011a) (w 0x1aa406983170821 0x2ac24582d112de 0x50c0a28429043e 0x52c07c822b0d12)) (q (w 0x10b422f87650e92 0x1c056809f014a 0x30422984430e5a 0x12bc126838307b6) (w 0x27e22f83bd096e 0x129404f81d507cd 0x206204fc0070706 0x1e8c25e842d0976))) (q (q (w 0x244c2c7409f813e 0x24443e28a4b0586 0x1eac22f83bd097a 0x1ebc05287a7013e) (w 0x27c1c182bb000e 0x1e40882e7000e 0x2c3204fc565102d 0x2964c185470ae6)) (q (w 0x294314856d15f5 0x29626e84e103ca 0x33a055c98d1411 0x7e43a440ad8c8a) (w 0x33e45b86368183 0x6e20eac317118d 0x117c53541b98a2e 0x260c24583bf095e)))) (q (q (q (w 0x87e299860b0b06 0xcec0b780ef0e4d 0x1b2c34a86730f3a 0x198432f86570376) (w 0x120402483290e92 0x12bc1aa834f0052 0x16d41f783f50822 0xd5c0de846705a6)) (q (w 0xe9c26e81e5043e 0x6f64aa81230826 0x129c10fc5750c6d 0x364002833b069e) (w 0x1aa433586c50df6 0xd3a002c6a50da2 0x122c1df8633073a 0x8419d83508457))) (q (q (w 0x1b4400286c50002 0x7544438aff0456 0x6f42d585b1099a 0x48c20988a912aa) (w 0x2302002c7a50b06 0x12419d41bd80e2 0x12ba118c34f06aa 0x20d215dc48b077e)) (q (w 0x244415486130116 0x130a045c5f9101a 0x28aa1abc4c7000e 0xb7c09c43a78682) (w 0x52403e842e87cf 0x78c271441d815e 0x110e37e8634885b 0x8ec29782d11161)))))))) (q (q (q (q (q (q (q (w 0xe41c5832488a3 0xc6c29a86628073 0xadc0f6821288a7 0x14bc17987ba83db) (w 0xca40c989ba8427 0x41421584290baa 0x103c2da82708327 0x5e62f18178856f)) (q (w 0x1dfa179c01d0ddd 0xfec44d448d813a 0x12f607182f28943 0x12f2283c5630a59) (w 0xec43d640dd81ba 0x12f617387ac8763 0xe2e1c7838b1441 0xc861f984650641))) (q (q (w 0x1aca296c2a900f5 0x15a62a582690ec6 0xd36142834d050d 0x19dc43f837706f5) (w 0x15ce106883486f7 0x13e22bac11f028d 0x278c246409d813a 0x3ae1fd80ea89f3)) (q (w 0x66a1d8c4570761 0x19142d0409d813a 0x54e2ed81528337 0x3c222bc5e90c31) (w 0x191416c40f185ee 0x167e18d882885b3 0x9022fdc6451105 0x12042f942418bbe)))) (q (q (q (w 0x15864d585608be7 0x2722101c3af0405 0x69c49543af81ae 0xb4409282608c33) (w 0x8444df42618c0e 0xbca2d1c5a30a1a 0x48408e861b8022 0x9fe13f85b68c3b)) (q (w 0xb1c43881e51109 0x19ae23486168cc7 0x231233bc3c70dbd 0x23d410685850732) (w 0x1a364068835095e 0xa1234ac48113f9 0x2462358c2ab0552 0x177c322854b1276))) (q (q (w 0x1b7e2918a428d67 0x1f5a377c4491049 0xe5c41a46fd80a6 0x117c37343978732) (w 0x1b9e15087408733 0x201a386c121149d 0x1a1238ac6e70016 0xacc4fd835d001a)) (q (w 0x16411142b389a2 0x16628b81a1057e 0x88e03980710dd9 0x250215fcb070821) (w 0xdf4171476387e6 0xdf618d841115fe 0x1b66232846d0db1 0xd6c532867914e1))))) (q (q (q (q (w 0x19e62da83f307ea 0x8aa3bec03b09dd 0x1dfe57f837d0b5a 0x2254069845f009d) (w 0xc6c2c184d313ba 0x1ebc17a87af0c8e 0x1dfe18d877e809f 0x1e9c27085e9014d)) (q (w 0x29e0c1818d0356 0x13842d98ac5050d 0x1d7c37447bb8636 0x1b4417186c503d2) (w 0x6bc26b8aa9073a 0x14dc29c877f0f76 0x1a418f89550826 0xf341a78329014e))) (q (q (w 0xc6c02787a30fa2 0x14a4091887b0f3a 0x1d142c184d30f5e 0xee40ca40a7834e) (w 0x13c3d180a7112a 0x1ebc18d81230826 0x130422f887e809f 0xec425184c0814f)) (q (w 0x1e8422f84690f46 0x25ec027872d1046 0x14d42c883bd009e 0x148434a4195809e) (w 0x1a84161882d018a 0x2aec4b8896d08be 0x14d43b283b10bf2 0x8bc114804f0f4e)))) (q (q (q (w 0x1cb40ca82330e22 0x6be40885ef097a 0x6bc3d1846912e1 0x8bc114804f0a6a) (w 0x206c0274195832a 0x91c11f404f832a 0x6be2ed86de832b 0x1be41ad854515d9)) (q (w 0x21fc296861683d3 0x37c42a423f8bf2 0x12bc1bb8612863f 0x1914012437788d6) (w 0x64c1488440804b 0x191446f80048327 0x2ac438e8ac48947 0x1e9c505818d057e))) (q (q (w 0xaec2d285690ac6 0x1c2ef854b015a 0x1914251800508be 0x21ec3c3879d0eca) (w 0x273433c8886800b 0x1ac4c48410800f 0xdec1fa83550092 0x1c0ea83c7062e)) (q (w 0x79c47589c5127a 0x17e423486170c26 0x104c2c1887b0f3a 0x1e1c00287a30f5e) (w 0x163a284bd0f46 0x1d32003c5b513c9 0xc5c18e818b00d2 0x21ec3ce8411057e)))))) (q (q (q (q (q (w 0x62c03487a88947 0x21ec3ce86930cb2 0x14b618b843c8a43 0x1a5634586d10296) (w 0xfd43e8806b01b1 0x6da36fc1d5062e 0x8cc1e9831d02e6 0x1a1c0a5843d00da)) (q (w 0x19b434986df0d4a 0x13c242848b0d2a 0x96434e851482e7 0x258c56289890ac6) (w 0xb7c03580690652 0x1ebc3e8834f0bbe 0x11a420485e909a2 0x245425787a708be))) (q (q (w 0x13c3d2879d02e6 0xb8a0b9c3cd10f6 0x12a403580691446 0x10443e8840f08ce) (w 0x247c0bf873087a7 0x15b42b5885103b6 0x177c16f8963105a 0x11a423084d10f5e)) (q (w 0x267c25787a708be 0x13c3d2879d122a 0x76e1e6887b0f0e 0x128e24584a90945) (w 0x1c443d785df0c31 0x128c25781db08d2 0x5cc1e98315062e 0x13c3d284bd054a)))) (q (q (q (w 0xf343a2887b0f0e 0x5ce00287ab0f46 0x418e833b0ca9 0x1c13f82590a42) (w 0x2a542b286310c56 0x122c23486750d8a 0x255c33b84b70796 0x1e741e68173142a)) (q (w 0x143d5800b009e 0x1eb443d87870f46 0x14f448f40058e8a 0x5ce0c684ec809f) (w 0x1600281a710b1 0x120edc4850cd1 0x2c25f433b8762 0x1eb4327833b06ae))) (q (q (w 0xd5e39680050e8a 0x162c2c781e10469 0x1cb40608004846b 0x3063a287ad05ce) (w 0xb9e1768465047d 0x44a1d8c7450979 0x1cb41e5c33b01f2 0x1614069835300c6)) (q (w 0x12944128aed0892 0xd5c3d5856b000a 0xca41bd8413101a 0x161405343d38182) (w 0xf4c3a440a7877a 0x1a8404543b18762 0x1eac2b5856d0a7a 0x10d4396408b86ae))))) (q (q (q (q (w 0x21440ef8591014e 0x1264045887115da 0x1eac2b5856d097a 0xdec3a4800506ae) (w 0xbac06083290e8a 0x21ec3ce83b10c62 0x1e7417388408117 0x1df2053c08b10f6)) (q (w 0x20e41e584570b7e 0x12043a487650676 0xc5455d85330bd2 0xca41cb835300c6) (w 0x209459788a909a2 0x14252800b014e 0x17e459684bd106a 0x22c1ab87ab0f5a))) (q (q (w 0x22e39680c10e8a 0x14091832b0e59 0x2162002c08b0f5e 0x1f1406083290312) (w 0x1e741ab80050f4e 0x22e167800590f6 0x5e2053c3791159 0xad2060c4d10a2e)) (q (w 0x48e300825705d6 0x1baa07ac0f50cc9 0x47c08e81d900c2 0x1f407a87770282) (w 0x5e63bb842e80c3 0xad624a849b0f05 0xb3e24f849d0f05 0x14402d8203016d)))) (q (q (q (w 0x1c437540518dd6 0xad40a08061023a 0x1cdc07a807f059e 0x36c068405b80f2) (w 0x1e0c0ec86eb08aa 0x244047808d027a 0x3d403f807d0eee 0x16a030c0790e6e)) (q (w 0x1f43bb8061085e 0x14bc028878280b7 0x15d40a48121023a 0x16c03c807f028e) (w 0x1463bb807d085e 0x1bac30382630581 0x2343c181d905a2 0x10bc0288091011e))) (q (q (w 0x1e403f807d0eee 0x214429589cc80a3 0x16e40686350742 0x4c2030c0db0e6d) (w 0x1ddc047806105a2 0x1e0a068c11d00a2 0x113c05a83830756 0x1ddc098813303da)) (q (w 0x144068814300c2 0xbe41684061823a 0x1ddc03080cb01a3 0xe0c3c1406180a2) (w 0x3241d58133089e 0x8ec0a38141016a 0x1443bb82d1011e 0x1d2064c061023a))))))) (q (q (q (q (q (q (w 0xe5c25741ed853e 0x194445a8583139a 0xb1c20683f303da 0x120418580b911a2) (w 0x1fcc3f0878306e2 0xb1c34688b483db 0x2992101c3f311a2 0x103211dc8151446)) (q (w 0x7b429782a70406 0xe0c23e87e10fe6 0x2443c1866f06e2 0x1406980db0902) (w 0x5140a0845f089e 0x32c09b88210262 0x4c08e80610192 0x2262030c0510eee))) (q (q (w 0x32e24080c988d2 0xe4407281fb0ab5 0x1f8423c83df037a 0x1bac02883270196) (w 0x160c305826700c2 0x6f41d583e48197 0x160c06582b50e6e 0x32e03086eb00a2)) (q (w 0x91c08f81790281 0x3d403880af032a 0x1bac04680510eee 0x32c3f7873700c2) (w 0x3d607283e68197 0x1ddc038845111a9 0x11f424f808d00a2 0x3d424c82cf0b06)))) (q (q (q (w 0x1f54167847d00a2 0x99c06587f300a6 0xe42030c0610dd6 0x1843f783e10aa2) (w 0x1f54167847d064e 0x14406587f300a6 0x90c217857480a3 0x96447240618a5e)) (q (w 0x3d616b80048197 0x207a0bcc7150fbd 0x16020cac5c10b76 0xc0421782f90a9e) (w 0x7b61828446837b 0x19ea0fdc59503d5 0x23d4462420385be 0x98e24a870c848f))) (q (q (w 0x15c40c88775041d 0x25e20c8c2ed040e 0x8143664207858a 0x816128881d050e) (w 0x83e0a283b70281 0x1322153c28d0009 0xdbc15ac4c7089e 0x29c1f989cc8583)) (q (w 0x79c0b3840d0822 0x17e445a86171146 0x5560aa8004859f 0x8f412282d1122d) (w 0xb9e3e585a4847b 0x15fa182c00b0fa9 0x17c2d3433b8c96 0x13a40be8a6680bf))))) (q (q (q (q (w 0xd74237855f064a 0x142c0e481a10686 0x68626889bf0a1a 0x15fa02ec05d0291) (w 0xd741c0833b0b52 0x299c01f81c9064a 0x7ae2ed865b03d6 0x143a19dc55f14cd)) (q (w 0x1a121a1c63f0866 0xa8439743578022 0x40e08183a686df 0x13221bcc069036d) (w 0x4c215ac2b50d82 0x7d4342438192b2 0xe2c09841f5864a 0x27ec1ae82fc8707))) (q (q (w 0xbf626882bd0afe 0x2c821c8c64b1471 0xa8439943b191ba 0x11cc23c8356876f) (w 0xa0c02588fc86af 0x287a1e5c251050a 0x14cc29a87370bb6 0x114c20281be87a7)) (q (w 0xbca0dfc53513e6 0x254415a43e581f6 0x241c409873d1202 0xa6422c80050e6e) (w 0xa8439587350c9a 0x10cc39a43e7853e 0x1cd21f3c3e7086e 0x204c00244378542)))) (q (q (q (w 0x111e2f782991066 0x15dc00b83dd0569 0x65417c89bf0ffa 0x16fc0f6872504c6) (w 0x14741c885bb0b7a 0x179415087290e7a 0x193430585f504f2 0xf9c22384d3053e)) (q (w 0x15dc02f4447886e 0x11cc23c84bb14de 0x17c40f680cd026a 0x34c4b984cb0e4a) (w 0x147414c80051332 0x193430582790bca 0x1ca414f872b09a6 0x1e520f6c4390bea))) (q (q (w 0x7b4395873d1026 0x10dc1f384470872 0x33415c41ed853e 0xd841c583570266) (w 0x34072868506ba 0x68414c87fd0026 0x1cdc2ed84d10a32 0x17d413c85e50872)) (q (w 0xafa099c29f0c16 0x1b543698a6d09ea 0xa8439b41a1946e 0x17c25d83d48573) (w 0x13442fa82790bca 0x7d202fc4590a32 0x3416880e50706 0x17c3fe85790026)))))) (q (q (q (q (q (w 0x182c13c8725019a 0x13442ed829f0c9a 0x179428c80270542 0x116409982990bea) (w 0x10dc32681ed0572 0x200455a402787ce 0x1422c83910e6e 0x17bc0f782990866)) (q (w 0x171c15087350bb2 0xa22013c0270dce 0x27f202fc2850196 0xb1c19840cb87ca) (w 0x32c07989fc819b 0x39607c89768197 0xa8439e86af004d 0xa6447f80048267))) (q (q (w 0x1904269829f0e56 0x4ce15081330e82 0x1cac0f6c1670b3d 0xa7c099879508be) (w 0x15f417e41338542 0x14642fa82790bca 0xa7c14c8aaf03eb 0xa840998737143a)) (q (w 0x7ac1e942b9804e 0xa7c1e6858b0a66 0x28742b1851909a2 0x9c39e81330e6e) (w 0xa6415082b90e82 0xacc47982bc83d7 0xae639e856309a2 0x1554301801102d1)))) (q (q (q (w 0xb7c12081f50c46 0x9e42f282b90c82 0x176c150829f0bea 0x9c50e851909a2) (w 0x1cdc39e83cd0532 0x7ac01382a10266 0xb44457830a8267 0x15e43a085f902d3)) (q (w 0x28740fd81530ac6 0xa7c39485db09a2 0x4cc28e864b0532 0x167a0a9c0270542) (w 0x9520f5c16708d2 0x15842d0885f03a6 0x14742f285d905be 0x7ac3a041d38c96))) (q (q (w 0x1cac0a9873703a6 0xa7c14c80050e52 0x54e01382a10266 0x74e06a80d70199) (w 0x7ec2b1857902d1 0x1cdc2ed84d1143a 0x1cac3a081eb0bf2 0x192c013829f0e52)) (q (w 0x4cc28e8299000a 0x7b439b40278542 0x117c01385d90ad2 0x4cc14c800502a6) (w 0x9e150829f0e56 0x11cc099c0170c35 0x4ca0a9c4790cde 0xfbc14541338036))))) (q (q (q (q (w 0x7ae1d0882482d3 0x1ae20fac60304e5 0x17e142805f0a7a 0x4ca0fdc48b095d) (w 0x1f52120c47508fa 0x23b2145c7530932 0x124c07642998bce 0xfec24e845c853f)) (q (w 0x18944ea86228573 0xbf62b282f0857b 0x3b2198c5ef1065 0xb5c0ff4357920a) (w 0x12bc2428a9483ff 0x294a16bc3cd0576 0x2c3c64361849a 0xe2e41f80048707))) (q (q (w 0x1d1a1c8c39703f5 0x1014257426384c6 0x9bc20384dd0b0a 0xd4146878f000a) (w 0x25b4157879b0b6e 0x1e2430080c50c6e 0x12bc2308afb14ca 0x18cc2b6856b0b0a)) (q (w 0x31629c85370c6e 0x18042ff862d0149 0x47404186e4814b 0x197c02187470c3a) (w 0x25fc42886ab0726 0x4e409a80a50b1e 0x136c0b680d301aa 0x14dc2c1826d04de)))) (q (q (q (w 0x18042ff85af0a72 0x117c3cd80c505be 0x25fc2c740a5895e 0x14e40528a8b0ada) (w 0x2961e680c50c02 0x1e6c0528a2d0f1d 0x21fa052c5350a66 0x11a41bd866b139e)) (q (w 0x31624584850bf2 0x129c35486fb043d 0x125c210416d877e 0x23a4046861c843f) (w 0x9b645c81450292 0x163a146c5bb1275 0xb72157c56d12fa 0xa5c00242dd8c8a))) (q (q (w 0x29c1e48354852f 0xb861708004814f 0x120bbc1770009 0x9dc002429b8536) (w 0x38e071800484ef 0x12070c0e10009 0x178c00243d38bc2 0xa5614a800487ab)) (q (w 0x1212ec25d0009 0x99c152417d82fa 0x5fe133817e854b 0x12172c2e50009) (w 0x97c00243e5907a 0xf9e4cd800484bf 0x120a7c14f0009 0x7cc00242fb85f6))))))))) (q (q (q (q (q (q (q (q (w 0x1086133880a83e7 0xcea06ec0dd0009 0x304002426784ce 0x160ff80048183) (w 0x188a0dbc233036d 0x10fc4928a2503ea 0x191c1e982df052e 0x275c24a874e83eb)) (q (w 0x11ec3238a250986 0x138c14e8aa683ff 0x17bc0fa83050636 0x11ec32386250a66) (w 0xf64297809283eb 0x7643c686190e2e 0x181414e811104e6 0x155c3ed86230c06))) (q (q (w 0x10fc0fa884b0bbe 0x18943b785ef03fe 0x10fa049c47b0c8e 0x24c492855503ea) (w 0x11ec32385ef0c4a 0xd241d8409385be 0x17e429a8abb15da 0x16e224805a83eb)) (q (w 0x1cca0ffc15103e9 0x7ac406433b853a 0x1cca1a4c5f90c6a 0x242438b43b1852e) (w 0x1a403684090f3e 0x193c1a9834f00d6 0x28da21bc33b0f1a 0x184436a87c3080a)))) (q (q (q (w 0x7d42b58abb0312 0xe5c0e784370fb6 0xec433186a10d5a 0x1ecc17482ed05d6) (w 0x11b42fc833b0f1a 0x11b41a4809302f2 0x24c0bc84a508ca 0x22440e982ce83eb)) (q (w 0x18d440683a10762 0x185c19d878d0f66 0x24c0bc85f903ea 0x4c403b80a2886f) (w 0x514044810700da 0x93438b82250aea 0x193c1858245023e 0x43c09a40778ede))) (q (q (w 0x275c1ee84791206 0x53403b849b092a 0x1e3425282a5023e 0x193c18582450e9e) (w 0x197434388eb0ede 0x10dc17482ed05d6 0xcec3d985ef0fb6 0x185c43f81e70586)) (q (w 0x24c0bc85f903ea 0x185c47c887e80ef 0x24c0bc85f903ea 0x11414340898f66) (w 0x11612881d30066 0x211c1fa806902c9 0x17e430b8045081a 0xe5c0e78352808b))))) (q (q (q (q (w 0x9ac20686790147 0x211c0e981b2820f 0x1a9c0448045020e 0x79c3d982ed05d6) (w 0xcec3c685f90c2e 0x7d443f80770a76 0x16a022c09302f2 0x17e444882c503a6)) (q (w 0x230a02dc80d03ce 0x15ac3ab80bb05c6 0xaac3b8818b14fe 0x15ac02d807b0d62) (w 0x18d4406852b0b0e 0x1dc4bd853b008a 0x17e40fa861710fe 0x1e343d9809302f2))) (q (q (w 0x157427540458676 0x163c1a985bd0306 0x6d418a815f0a66 0x6dc3e383d10c32) (w 0x17bc119806d121a 0xd4a02dc1a70b06 0x1cca03bc1b51216 0x592022c0450522)) (q (w 0x25f4591407b85d6 0x2aec2c68b1f0552 0x2cb441a884110e2 0x16cc4af40898bf2) (w 0xf413b40938506 0x246435983870b9e 0xf5416f86451096 0x41e0298714807b)))) (q (q (q (w 0x25a2049c18d0125 0x5360e687210ffe 0x59618d89b10b3d 0x6de06f80db06bd) (w 0x12bc0e9c2af03b5 0x2444162887f0576 0x1f720edc5f9079a 0x83444841f5876e)) (q (w 0x8a42c782098412 0xaae114834a841b 0x198211bc2370e1d 0x5dc13b433b8092) (w 0x15cc49e417785c2 0x1bdc4e6865d13ce 0x18442a282bb0de2 0xd2e104863485c3))) (q (q (w 0x1caa1dbc3310f31 0x14cc58c44378656 0x17dc21b878f05fa 0x1e6c2ef878d11ce) (w 0xa7a17ec91d020e 0x2adc261890107ba 0x1cac14fc64f086a 0x1e6417e87970706)) (q (w 0x26843cd44398662 0x111e4d08796887f 0xddc15481e705c1 0x2034335846910fe) (w 0x1e3c21f82a98bf2 0x134c17e87970872 0x2144350836285fb 0xdde21b879a86c7)))))) (q (q (q (q (q (w 0x10e6438853d06c5 0x10fe03c80e30271 0x1e64005829f0f19 0x1cac17e8793004e) (w 0xaa4223879a853f 0x160c269829f0f1e 0x130c183802e853f 0xc1e24c80f90196)) (q (w 0x3243c784350e8e 0x1e5c1c1872b0ec2 0x1e4c0138799053e 0x15ac13f444f85fa) (w 0x115631384df0bee 0x21440ef81dd1109 0x162c2c8856b0412 0x118416f84550a66))) (q (q (w 0x1e3c1e681d5095e 0x1e641c1832b133e 0x7761288793004e 0x8ec42381e310d1) (w 0x12bc2338403080a 0x7743c783f3079a 0xe0c39584d30656 0x9c3cc829f0f2e)) (q (w 0x1e6c2ef82fd0f26 0xa5c39541dd889e 0x1e220eec1dd053f 0x77639581dd0522) (w 0x7542da88db0291 0x86c3c4877110a2 0x79c0fe874305f2 0x11a443f85f90cd6)))) (q (q (q (w 0xa4439542fd8306 0x143417e89be8807 0x3b217ec40309a2 0x10440dc80d311b2) (w 0x19a41b883170f2e 0x21041c482ed14ca 0x100c3c482fd0ac6 0x1d1c33582c303ce)) (q (w 0x17e4242848b10fe 0x774240879b08d2 0xdc454e42fd8bd2 0xf342c58a950a66) (w 0xb64242848b0f2e 0x177c30581dd09a6 0x784554854285b3 0xdc4352894f0de2))) (q (q (w 0x139c274803f064a 0xb62227c4d30a66 0xb6626882fd0ac6 0x26bc22b827d0881) (w 0x1d8427384e9007e 0x134456785df0902 0xbf416c81dd0e8e 0x115601385e9094a)) (q (w 0x18c43a182830f11 0xae4178824f03b2 0x3b43cb84a10c06 0x14cc2ab85550a96) (w 0xcf40c1874708aa 0x177c16c850b0a1a 0x13440ee876105fa 0x2bb40f542b98bd2))))) (q (q (q (q (w 0x10dc3cd837b0112 0x14cc3c7841303ba 0xf042c541eb8f2e 0xca415c81ea85b3) (w 0x7ae2f484d10a16 0x13443a1889703b1 0x173c13142fd8bd2 0x116c0a3874684c7)) (q (w 0x86410d82630bae 0x3b41fd82fd0346 0x1d840f5854f0a9a 0xae43c781dd0902) (w 0x1434285833d159e 0x2ca0f5c5e909a2 0xd3c1a883d100c6 0x168c108821b0f2e))) (q (q (w 0xca42868acf0346 0x10d439540b38a16 0x1f3405981010423 0xc5401c803f135e) (w 0x12040f584e709d2 0x2b3c15c878f03ba 0x2f2059c5e909a2 0x774240872b086a)) (q (w 0x2cc2df82b90f1e 0x232407388cc817b 0x1e240d182190436 0x60c05983d5017a) (w 0x7742408acf0a1a 0x1caa059c5e909a2 0x17a43a380bd9072 0x4062df82b90f1e)))) (q (q (q (w 0x165c2bf81c904cd 0x130426183ad1292 0x1204305872b086a 0xae43c784d103ba) (w 0x1e3c1bb81010166 0x10dc3c741eb8572 0xaca131c2b90433 0x99e2f481b9067a)) (q (w 0x139c27480ff135d 0xd0411085330292 0x1e5c159857f0112 0x1d1c17485e909a2) (w 0x99c3cd85631082 0x22c2cc84c48113 0xba404485790c9e 0x77424087611082))) (q (q (w 0x2cc2b182b90f1e 0x1e6c0f582a70202 0x9e4418408984c6 0x2ce07c872a8117) (w 0x11a41a440ff8e8e 0xb2429e8aed10fe 0x17e429585d30826 0x1e2412b843904ae)) (q (w 0x77442083a10116 0x1e5c2e985f90a56 0x1aa2080c0890a2e 0x66434c86d7151e) (w 0x7ae14182850096 0xe840f582510201 0x174c2fc88410a56 0x1e5c27981dd09a6))))))) (q (q (q (q (q (q (w 0x22c3c480890a2e 0x9dc32388368203 0x112424280d30f1e 0x7ae16f85df03ba) (w 0x18944fe86470881 0x9dc272817d109a 0x88616f85df004e 0x103c26c804301b9)) (q (w 0xe840f5822101a6 0x16bc2da82590c6a 0x7742408761049e 0x22c3c480890a2e) (w 0x376080879b01fe 0x122c5428419057d 0x34c10c81eb879a 0x77424087610442))) (q (q (w 0x3fc28b879709e6 0xa1402581010f36 0x22c3c480dd0506 0xa5c22040dd8112) (w 0x173c2ea814f0856 0x9c0ee848101ba 0x4043cd80ff0bd2 0x22441e581ea81bb)) (q (w 0x2074448804b0432 0x774080879b01ba 0x145c3cb84f30826 0x37604587890112) (w 0x2f207fc32b0549 0x1a9c3698a3707de 0x1e2407f879b0cc6 0x17a43178747053e)))) (q (q (q (w 0xbac17681dd004e 0x134c045878901ba 0xfd458940bd89e6 0x406361823081ff) (w 0x78454a86a3062e 0x122c1788aa90cd2 0x2f43c783cd090a 0x37431882ed05d6)) (q (w 0x145c3cb808b0f12 0x77426984f30112 0xcd403740898826 0x1f441a780210142) (w 0xc5c33b86670822 0x78454a86a308ce 0x122c1788aa90cd2 0x1e4c2b283cd090a))) (q (q (w 0x162c0f086a280df 0x12441e486e30b1e 0x10d426040bd904a 0x159420980bc81bb) (w 0xef406e872a817b 0xe2a06ec1dd0902 0x1afc1778a0b0066 0x162c0f086a30d4e)) (q (w 0x112c31a80dd0b1e 0x1e3c2b280bd0892 0x1e4c26981dd00de 0xcc063406f8112) (w 0x1a0414083d50236 0x1a9c0cb865909ce 0x11c31a8533038e 0x16c4265858b03c2))))) (q (q (q (q (w 0xc5418e85b30b56 0xf0458b850306a6 0xd641cd8b2f1322 0x160c0ee852700de) (w 0x11e04487930aca 0x10cc14c80eb0689 0xcc4023406f8bce 0x1e4c2b289c6808f)) (q (w 0x31e2018788817b 0x1dea05ec0bd05d6 0xf34075c2af150a 0x3aa08dc7930aca) (w 0x1e4c06e80eb8aca 0x2f4023811b0f1e 0x17dc20d40478112 0x2f642086350f36))) (q (q (w 0x193c082883b017d 0xba417687890e8e 0x1e5c0ee8481017a 0x1e4c2b881fd008e) (w 0x17b40c940bd8112 0x15c417482ed0f12 0x1e6c2ef819a817f 0x12043b080bf1082)) (q (w 0x15c40fe80470f2e 0x1e4c05e81dd0e8e 0xd3a05ec3310112 0x1e2205fc317078e) (w 0x11c22340dd8796 0x1cac21a84c28237 0x26220a7c1dd0902 0xfd4010865f15c2)))) (q (q (q (w 0xc5c1e3895b06aa 0xcd40f382bf139a 0x11a433580c510fe 0x64e2fc84850916) (w 0x64c3c7864f029d 0x1e5c05e811b0f36 0x1e4c0ee84d3008e 0x13446440478112)) (q (w 0xedc02383828113 0x9c1b3806e808f 0x2f602182be80df 0x2acc3c981690341) (w 0x134c15f80330d4e 0x17e41c9804708be 0x2244025881c8237 0x7e407c84828097))) (q (q (w 0x46c02582e90e8e 0xa443c4829f058a 0x21fc0f3872b086a 0x17e400586170f1a) (w 0x1e6c07683310f32 0x117c23d847908e6 0xbdc06e411b808e 0x11fc208883b05d2)) (q (w 0x234c1b8831701f2 0xaa417084810912 0x76c0f382c50e8e 0x117c269891110fe) (w 0x46c3c7860b008e 0xe1c1c040dd8e56 0x3741c5414f8072 0xca4059843081bb)))))) (q (q (q (q (q (w 0x113c05f85c50ba2 0x149c2b2858b05ae 0x177c083878d0f26 0x1d1c24284810f36) (w 0x117c26980dd095e 0x1e3c2c183cd008e 0x35c57140b38236 0x1f4411883f50092)) (q (w 0xc5c0ea80bf0822 0x22440634169879a 0x158c31885150306 0xcf42f4816905ae) (w 0xcc405984f309a2 0x117c26983cd095e 0x41c3c6811b0f1e 0x11d423e80ed0726))) (q (q (w 0x2ce06e879b008e 0xd4c0bd8067046d 0x10c19a87890622 0xc5401983cb09de) (w 0xfbc1fe840b081a 0x152c2ef87610862 0x2cc3cb81b90f26 0x11f407681070f1a)) (q (w 0x120406e879b08ea 0x11c22f84af0e8e 0xca063c11b0f1e 0x57c38788a300ce) (w 0x18c09684ef0162 0xd3c1a98143062a 0x31c19483a9076a 0x2cc3cb854b0bbe)))) (q (q (q (w 0x1e6c23a847d01da 0x12bc3a3848101ba 0x46c3c7804708be 0x223c0038a368163) (w 0x10c419483530a02 0x1e4c05885d10996 0x1e3405987970372 0x11d423e80ed020e)) (q (w 0x1a7c24080dd0f36 0x12bc4f4867513ce 0x46c3c7804708be 0x2c601982be800f) (w 0x1e242f68105000d 0xe4c4f480b10096 0x1e6c23a847d01da 0x1d1c06e81070f1a))) (q (q (w 0x1e3c023845f095e 0x22443c440078236 0xfbc19484fb0376 0x1d1c00381d5017e) (w 0x12bc24086310c56 0x15c408d878f08be 0x2cc3cb81b90f26 0x11c23a847d01da)) (q (w 0x374083878d0f36 0x3e447086e4800f 0x1cac02180c791ae 0x27a43a380b10122) (w 0xf1c1de83930902 0x1caa021c3cf0e1e 0x2441dd833f018e 0xf3c3878747093e))))) (q (q (q (q (w 0x1e342b18007077a 0x11d423e80ed020e 0x1e3c06e879b008e 0xd1c27e40078236) (w 0x10c31985ab0b5a 0xcd401989e88087 0x16b427e81d5081a 0x47c01240c78b56)) (q (w 0x1cac07c820f025e 0x11d423e80ed0ec2 0x31c31a82e90e8e 0x117c0038043095e) (w 0x6e43c9811b0f1e 0x11f407680b30f2e 0x1e343cd804708ea 0x1cac42680dd020e))) (q (q (w 0x163028004800f 0xd3a021c6a90201 0xf343e889a30676 0x1e6c395832b0f1e) (w 0xa414f81bf01aa 0x16ac2d88abb15fe 0xc6c26e898109c6 0xdf2023c0070f22)) (q (w 0x29424589e90066 0x1e4429b84d70046 0x8ac3684023800e 0xadc27080330b56) (w 0x1244aa85370046 0xc6c1e6834f0fa2 0x1e3c14f80070f22 0x14cc29a879b145a)))) (q (q (q (w 0x8e0038791008e 0x2812023c0d710a5 0x10441ad802904d6 0x14fc2a0859f12aa) (w 0x11a443f89110576 0x1c3c8831b0f36 0xd540248652814b 0x5bc16980bf0d22)) (q (w 0x2ce01483f51306 0xaec2cf888703ce 0x138a063c955112a 0x268c4c1869715a2) (w 0x246c31340dd88ce 0x10b2076c5f70b56 0x1bc43b9410183ce 0x3b411586a501ba))) (q (q (w 0x2554305845f08ce 0x3761e981010586 0x182c06e80c70821 0x376565859e818f) (w 0x13844c185ab0455 0x260c26e411b89c6 0x103c2d685b10456 0x374233811b04d6)) (q (w 0x25543058101018e 0x16ac0b68230818f 0x1aa41dc84dd0d86 0x1bd2096c4671306) (w 0x137419785470066 0x8ac1df85ab069e 0x812097c467025a 0x8c407787890246)))))))) (q (q (q (q (q (q (w 0x1b2c33981bb0232 0x29b432b87470cfe 0xca402484810066 0xb4c05f8355095e) (w 0xaec443898307de 0x1dac0b5812f112a 0x104c023886901aa 0x11e003879112aa)) (q (w 0xaec20880b3110d 0x8aa059c955112a 0x2cc22f812d01da 0x2ce1e989550c16) (w 0x3b6115816d0085 0x13744c085ab08ce 0x2ca08cc9550772 0x16ac07640b383ca))) (q (q (w 0x13844ed859f132e 0x11c17281190166 0xc6c2098955018e 0x182c01180070f22) (w 0x24041ab4007814a 0x73c1cb834e808f 0x193c4838046814b 0x1c3c780230f2e)) (q (w 0x1e003878f0422 0x1c19883830f31 0x8e0298044800f 0x1a023c05303ea) (w 0xcac02340b3853a 0x9e42f782a5008f 0x3b617a83b8818f 0x14cc39e83bd12d5)))) (q (q (q (w 0x11ec516809d098a 0x125c32380ed0e6e 0x27602380c703de 0x146c285857d0e75) (w 0x3b6394873709a2 0xfb426e80d31325 0xb7c30685330233 0x134c18d847b145a)) (q (w 0x1ce42f4833d01da 0x125c32380c7013a 0x6d204ec04703de 0x1ce40c681af1266) (w 0x10cc1f4887d004e 0x2b9439b40c78c8e 0x1ce441980c701db 0x2740f7873f004e))) (q (q (w 0xcac1508126818f 0x13e204ec09d018e 0x7d2063c00f064a 0x10bc3f6412380a6) (w 0x27437082dd0f02 0x4b412582a4825b 0x48c19582790eb6 0x5ae04e8a6e825b)) (q (w 0x25440b584770991 0xcac09684330686 0x48e04e86470246 0x16e445282550e71) (w 0x188c2cd81d90772 0x269c092853310be 0x284439b8a2d05be 0x124c433860305ba))))) (q (q (q (q (w 0x191c3948a6f08e2 0x48c0048023013a 0x4941958022824b 0xc6c08c41238246) (w 0x14cc2aa81198e6e 0x48c32384770c4a 0x155c08c412585be 0x180c31282bd0a66)) (q (w 0xb7c092813308e2 0x276091809d0c8e 0x27208cc28b0989 0x27614b8047808e) (w 0x1864091c31b0e6d 0x1cf4385893506aa 0xa52092c87d07a6 0x16c44a9412d808e))) (q (q (w 0xc6c0c084dd07ce 0xb742a887830022 0x14cc1f2860314b6 0x5ae16f86470c4a) (w 0x103c2d884dd0e6d 0x5b418d811882db 0x15541c2853300a6 0x180c04e816b0266)) (q (w 0x191c23d862507ca 0x14e096804705be 0x155402980d303e5 0xb7c312816b0266) (w 0x11c23d83e50c06 0x492029c12d0c8e 0x2743ca84c507b2 0x1c323804708f6)))) (q (q (q (w 0x18340298497025a 0x14e23d8053092e 0x14c0118795024d 0x4242184023808e) (w 0xbb41a54047884e 0x276304810680a7 0x4dc057808d0251 0x24b42dc805a815f)) (q (w 0x1e2a08cc1a70bde 0x8419d412582ca 0x2622093c355069e 0xd541a780210092) (w 0xbb433187028043 0x4a60a781388093 0x1de2096c00b0f65 0xe4433c4087810e))) (q (q (w 0x3cc07d87ce829f 0x3ee18d843c81e7 0x2ada0b5c4811069 0x1e2a0b6c47907ba) (w 0xc6c4cc840501ba 0x5be00380dd87d6 0x2aaa0c0c999000d 0x28ba0cbc49f093a)) (q (w 0xe84462419b8aa6 0x71e29d896a837f 0x1c404682130839 0x1da416f882d0dfe) (w 0x189a0edc0f904fa 0x42c05741dd851a 0x4dc06d81b7023e 0x1fc16f84510272)))))) (q (w 0x222c3b4849f003e 0x7a06dc92903b6 0x1d2a00fc47d08ea 0xafa085c01f01b6) (w 0x20aa0dbc3cb0096 0x1db8a4a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139100771573812),(3,1376296),(4,16980517069),(5,991319),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496881),(15,1139532215585521718),(16,360325357074817042),(17,16980385847),(18,9335137973273452036258),(19,2040039),(23,8117540273316076634245),(25,218256615055366),(26,16980385975),(28,1613965),(30,1139543212245155892),(32,7231902889799566033029),(33,30830929201459865328386116),(34,123709420413014),(35,9076798001593970114713),(36,1819522973162725429),(37,34088551882759),(39,563012081197359145),(40,68916999682042801622384693),(41,67073900716079),(42,8191327264454321799303),(44,596759038545247553771170816135),(45,9076829475107804356625),(46,8191250689517163757703),(47,309519165370229344977742381060),(48,8191151594932198842510),(55,136904298946775),(59,609138438938087785239549386760),(61,19042611039491840274481158),(66,614084758006532751171282698360),(67,1884323),(68,319785813670150151),(69,1499176),(73,463909248687333417),(74,6862963503626974257287),(76,8191286718315256602774),(77,1384611),(78,6510272567),(79,62129319755838),(81,8389255176),(82,8389255236),(83,563017031214538760),(85,463924641380319239),(86,1139543212245262498),(87,36558191914900458884833697492532002951),(88,1787979634835890182),(89,1253416),(94,74223209529364),(95,6510190662),(96,1085494519158644788),(98,4612190476567745126470),(99,139103590514851),(100,68727060832350),(101,594281042514392541241344729220),(102,309503447969474753250602401796),(103,486444291402006590),(104,105016045355167),(109,76472675477760281127559222),(110,1153060599606190121),(112,84122639835188),(113,10000310324),(114,7969961827575153287321),(117,62129319837743),(118,1026904284836831273),(120,999917327058460826),(121,9150553418602596302968),(122,1548340),(123,9445872508951535780027),(125,55531847098385),(127,67076786413587),(128,55529901105197),(129,8523368657784919023751),(131,1015895),(133,9334980342886098411574),(138,126457864577158),(140,72543998330661192144855057),(141,2515296119950563076736475346599972),(145,15302066245),(146,4612140919376704774180),(147,1842016232623218706),(148,9298167927780658020492),(150,117659958976566),(151,168798665233490025147340642497354705240085),(153,131956026753228),(157,68007944116079295816859781),(166,9150364261369926058000),(167,309514329667058988247612317740),(168,8389435469),(169,131956496638158),(170,633901773896662832674883518516),(173,968374537145335967),(174,67103315912816914985115793),(178,68726255231012),(180,279805280065978843920763297845),(181,14966300782),(182,9445818456958974927001),(183,1153060604102877237),(184,10773348923201055662084),(185,463926290647719977),(187,9002812843821622140980),(188,16913186940),(190,125905155432500),(191,774711505958502453),(192,92365755162644),(195,1008890439170834528),(196,495452588557656105),(200,56628540227631),(201,37783064397555416360017966),(202,77380292445404361280209055),(203,8265145765949974241376),(204,10847144907794660253702),(205,9445872513900345172141),(207,8523220018653901873302),(208,2535603288657342554106321751678982),(209,819750800968704134),(210,1035923583082487942),(215,1121528813736173783),(219,3394588262015626043445),(220,1085494519158989007),(221,8191322758108935544991),(222,633898146455071686178555314335),(223,33854018585813373099032620),(224,7584014415),(226,131956429430928),(227,563012082741149773),(229,15905824860),(231,8389255239),(232,932341889620869256),(233,2535603291982220667003220691370042),(234,6510231629),(236,102266259734690),(237,9335137994716478996649),(238,626471413061293559543624073380),(244,123315045791168742289932332),(246,55531511652393),(248,73752924623212613851259028),(250,14362280022),(251,67103500285674912543326356),(252,1013428126947205273),(253,53332488618063),(255,68727060865077),(256,442420),(257,139104932995301),(258,255033179546553311831286497284),(259,68725651234869),(260,61026586763311),(261,16912449588),(262,4169324478868675223593),(263,932349587141902486),(271,75264524615085071064031439),(273,9297848144166682435708),(275,76472675441733133778714769),(277,67076719501380),(278,1783457341564592145),(280,12027736550504988786756),(282,34156213048129349400985616),(284,51132794249236),(285,34155622797368732877774892),(286,8892321532763677384852),(287,563000535184474158),(288,139104328851662),(290,132503634845858),(291,277332119812184743360990658604),(292,9150301217023463555192),(297,32989308690452),(301,9076784491345179041942),(302,12550823988),(303,118208171499572),(304,986391135013683362),(306,67404108413587084887031944),(308,9003096605238333579460),(310,594279229125663105553485971601),(313,1139530566855147724),(314,1099005867796832419),(315,9002857882567748780084),(317,563003834994483255),(318,999920074226868371),(319,302088200883787143912926838834),(327,5132024103121295533908185363021988),(331,1253428),(333,16711360564),(337,5192893617573409778599405383106694),(338,1116992774421545013),(339,1499188),(340,563011532784148574),(341,508963388110790697),(342,30240126869509),(346,9445746394416664920216),(349,6510313551),(351,50582769532934),(352,77379554463061319026835619),(357,47834259185671),(359,37783064348003722877804564),(360,12685000866),(362,558479892791279653),(364,62129789829199),(366,139104395952301),(369,373841655125557252),(371,77380144848943668265959486),(376,62129789829217),(377,131951194325124),(381,83572884029492),(386,125358687854692),(387,4868350301184745641045394868920473),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(396,62129185644621),(399,972861642219069573),(400,68725785714714),(402,13691822212),(403,15302434948),(405,139103322169497),(408,2039848),(409,139104396042469),(412,1153060607929024717),(417,1139547610023682263),(418,126457663250566),(420,4612118413475410706494),(422,88859811125191751070040070),(429,224306412503116),(431,923326993851793540),(432,1085481873164083336),(433,37781809897339221321302060),(434,932334193106534532),(436,16912449590),(437,986377388634980484),(438,1117016417478754424),(439,16711598134),(441,454893802491289620),(442,77380403125888046870028408),(444,26391030824967),(445,8389238854),(447,9150598493085333971064),(452,7382458423),(453,426024),(454,122603130593312),(458,534836343844368509610429292553),(460,81373256458301),(463,9335137996365948010660),(465,5192923329041194570895913798467746),(466,463926291520200745),(467,8523368657784918950023),(471,5503361029),(472,14362001460),(473,77380144848943670346965168),(481,1837530776884428881),(485,387343656505745429),(489,16980549684),(490,16443547700),(507,6912958551),(508,9445746394416664862917),(511,86871217586308),(512,74959046177398833338679416),(522,16644292695),(528,851272699623800885),(530,12819292312),(532,999917878962077846),(535,105014904504479),(542,53330877685777),(543,990895281846394932),(545,549499634591744047),(548,6376087572),(552,8117364618637360636044),(553,68727060865044),(555,69823657410009289765150852),(561,15053106167432971141196),(579,633901773675207330398156898449),(582,1966243),(615,7383104139014794921884396546482217),(620,405366852047486982),(629,1062977070777794724),(632,2028384578034299038793861311807492),(634,217711691669582),(636,139103590449315),(643,16040583293),(644,62128917282848),(649,463926290647785513),(662,53331481665553),(663,102266460979345),(664,1787976884513071108),(676,37480722248663321169739820),(692,9335151512112766689501),(701,558480992504234021),(708,9445872502353861918882),(718,9445872513900344991932),(719,6778748964),(740,999917878962077875),(745,8389533773),(750,4888607949871806898032869779841159),(757,8892375605650314944687),(761,609131485068645592466734481503),(762,2039862),(765,9335151512112028172450),(775,1130522268155822230),(780,74962403908204791326908433),(783,68917036291753589344641032),(786,1153060608667254972),(788,62128917176382),(801,633900261816956547207403921528),(811,216055242866692),(812,218254266122244),(814,213858904293420),(815,222652312633348),(816,224851335888900),(817,68723168157741),(820,37783101318059662709833774),(821,68727664812092),(822,3252501),(824,1044962120431427623),(826,3252503),(827,6510190624),(830,3219739),(833,3318043),(839,3350817),(845,3252519),(848,4612104896077579534380),(849,216057927548972),(851,217707194990636),(852,216060075294796),(853,222105241501740),(854,224854020571180),(858,33853944789819433645621292),(859,9445818456959310561485),(862,3350845),(866,3252551),(867,454892702778163205),(868,3318087),(871,222657145061452),(873,218259904036963),(874,224307217989731),(876,37783064366026369603846160),(877,30225285519868054475153412),(878,614085362469514625425756831864),(883,16913473660),(885,1026900988382969956),(886,1134987379439861884),(887,3542202751401069215764),(889,963850593599782998),(894,139103657705574),(895,819735405523927094),(896,508960088904769543),(898,1035908187637710950),(899,83572682702980),(900,1008886589873487968),(910,22542538678277),(915,463901001544704022),(945,51683221266458),(947,562979093835259945),(950,508960088904769553),(952,33539064520742),(965,454900949786730537),(970,2039860),(984,1117012568181407864),(993,32989040254996),(995,62129655119889),(996,454896551270432809),(998,14027366532),(999,1116972980930379896),(1000,62128917086216),(1004,140754468454576),(1010,62129319952422),(1018,15301640246),(1028,62129319952471),(1030,8389378110),(1031,6308945942),(1033,563012082606710825),(1042,3542202753600629358668),(1043,10268639272),(1047,10200989736),(1048,442408),(1050,8389509214),(1053,999919526551478422),(1056,8389509182),(1057,1130507972356915350),(1058,387322213545590788),(1059,30240126828564),(1060,30240126607365),(1061,9445872508951536042172),(1063,62129319575569),(1064,3320765255823988736044),(1066,7969682573058819367045),(1067,62129319952446),(1069,1026904286313717869),(1070,138548666441821),(1072,15436669071),(1073,136904230830134),(1074,3542202753600629342279),(1077,77380144830941916288123055),(1078,30240126918697),(1079,118209782153367),(1081,74357940935341591244529842),(1082,1153060609002553489),(1083,62128917102600),(1084,33854018585810625662386222),(1086,83572547723273),(1087,8389492828),(1088,6644531220),(1090,32989040255012),(1091,6778749010),(1092,16711352374),(1093,139102919516319),(1094,9335097462319832735908),(1096,34088551882790),(1097,454917442998018089),(1100,62128917299292),(1102,8191286718314182787217),(1103,486444289657053225),(1104,6778748948),(1106,140750106255527),(1107,999903583431549078),(1109,125356539945014),(1113,62128917102660),(1116,8301967182756440096913),(1117,68725986852924),(1118,1153025970024071330),(1119,62568921720526025079791752),(1124,30240126844950),(1125,16107044918),(1127,563017031214735452),(1128,563000534983155732),(1134,563017031214342189),(1137,454896551404675113),(1143,140754468339775),(1144,508963389520142377),(1149,62129655570480),(1150,3173119234095066554374),(1152,9445818456959042117839),(1155,1153045214363582679),(1159,62126970707985),(1160,8389361724),(1162,508963389050380329),(1164,9445872513900143747260),(1166,68727060881502),(1168,508963386433019926),(1171,8892371100950437871782),(1176,76473561092628545058742366),(1182,6510305342),(1183,138553766936645),(1186,405366852517371920),(1187,2324537477657939599368),(1189,30239120080915),(1190,604187283280763150677002821838),(1191,37480722248671019093557292),(1194,6510305348),(1195,6510305312),(1197,68727664689229),(1198,8191322747111201710215),(1200,9150589481488032718968),(1202,3691388975),(1203,1116976830227726456),(1205,62129655570512),(1206,68727060865084),(1207,623987370962314238804687421576),(1210,139104396026081),(1213,68727060865116),(1218,4132331908230449299472),(1219,486444287844851717),(1220,234198726703366148),(1221,1819484489450373164),(1226,1157525168114761782),(1227,55531578957860),(1228,55528894308372),(1230,1751934893354762284),(1231,6308716599),(1232,139104396026076),(1233,224306882388046),(1234,56631627014151),(1236,67076719501344),(1241,17531453724441157293981700),(1242,609136020532996765649718132870),(1243,131951059804241),(1244,12818792542),(1246,972895727079120967),(1249,972895723387936791),(1251,7382483003),(1253,8892371093253319286929),(1254,33853944789827131569438764),(1256,56631426146372),(1260,8389435483),(1263,1153054008510218385),(1267,222657614962764),(1268,217709812637772),(1270,68725987065888),(1272,9076798001593969721415),(1275,986391683158671500),(1278,69823657410009289765077124),(1279,990904630581035153),(1280,8892267488468435869836),(1281,53331616104480),(1285,60480052191239),(1286,6174449683),(1287,67102983763327300746215558),(1288,9445872513900143747292),(1290,62128917299232),(1292,62129319985231),(1299,1121520017173348568),(1305,9076770979996205965462),(1307,549493036112338997),(1310,1153045214564909261),(1311,8191327264457945718919),(1312,74357461301979076927676551),(1315,9076770979996205637767),(1316,1139534415682830552),(1317,68727060881470),(1320,1787976332609732614),(1322,1085480221950484616),(1326,7932955736241568268438),(1327,1013422626436186257),(1328,71939646596776409689276550),(1330,3320765255824324354092),(1333,139104396083420),(1334,224853684822022),(1335,119860593524888),(1336,10256777048639016419346),(1339,563017029805056045),(1340,1153060609606975724),(1345,1153054010859307213),(1349,558479892791279660),(1354,307043285955912527111399260236),(1360,508950742452011053),(1361,30829305680793252013326340),(1364,62129789739056),(1365,1008926177124515936),(1367,139103053660312),(1369,56628540252207),(1373,67077793480783),(1378,234199826416320516),(1382,454892702644117512),(1383,9076870068535266394247),(1385,463904850171043881),(1387,62129319977008),(1390,463901001746030614),(1394,56631627259945),(1398,8389492827),(1402,486445391383273513),(1405,34156176249234388490338350),(1410,141302009331852),(1413,67077122302031),(1418,68727664902221),(1423,68726725271643),(1426,62129789599789),(1430,563017031214809165),(1431,6375989316)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c4aa8101025d 0x59c0c0831b0b3e 0xc920c0c007003a 0x1f341fc41e184ea) (w 0x21c21a864f124e 0xc340ac82f30e52 0xd401186fe83cb 0x7960f2832683d7)) (q (w 0xbcc29185db03c1 0x794379800b0f02 0x29aa0f0c327061a 0x1e142a580c7070e) (w 0x31e186832705e6 0xb0c06980390251 0x11a4094c8bb0822 0x1c2418a80c70c16))) (q (q (w 0x26c0b740c783c2 0x31c27c86eb052e 0x1bb438382f30c8a 0x942f989b88137) (w 0x19140cd85c30bee 0x1bb41b5827305e6 0x73404d836506be 0x152c277842102fe)) (q (w 0xc4c17981db0bbe 0xdac53786ed018e 0x5be04d836506be 0x5bc37581070301) (w 0xdac14e8a6e82df 0x5bc04d836506be 0x26c0f587088137 0x12640cb409b8dda)))) (q (q (q (w 0x6060eb826082df 0x15a20cbc3e106c1 0x15e402c419b8bbe 0x32e24680ca80b3) (w 0x1b620e6c0d70d8d 0x92c00341d788d2 0x786292800683b7 0x1a0f2c51b000d)) (q (w 0x67400341eb8a3e 0x1e0ba8006833b 0x6920bac1a70345 0x69c0bf41a3834e) (w 0x6960d3852882ff 0x1d20f7c1a70a4d 0x69c1524075834e 0x4e00980ae834f))) (q (q (w 0x462057c5830c31 0x26c14b41198b06 0xaa40b7409b8e0e 0x21b40c941f38902) (w 0x740fc8aab0552 0xdac1af830f0136 0x1bfc0d381fd86ca 0x84414b87068423)) (q (w 0x1c141ff84d303c2 0x78617985230a2e 0x7840f9c1f30375 0xd7c188830f003a) (w 0x7861ff809b09a6 0xd7c04d801d03e5 0xa5a00ec311061e 0x1c1c00e86ff03fa))))) (q (q (q (q (w 0x6ea00ec3ff09a6 0x158c10e817502d6 0xc4c2f485110a16 0x784188830f0136) (w 0x5ac00e870482d7 0x2cc383401d87fe 0x72e0e584ea82d7 0x5aa0cac42f0329)) (q (w 0x15c4221401d803a 0x21c28b81ca82d7 0x2c379801d02ae 0x26c06382f308d2) (w 0x164c16041cb8dd6 0x193c2758a610a9a 0x56404385170372 0x1bcc00e843502ae))) (q (q (w 0x1bac0e587090016 0x7618980c705e6 0x26c043c31b0249 0x7600e829702ce) (w 0x167c45d826b1141 0x2ca04dc31b08d2 0xa843e7401d803a 0x5da00ec707003a)) (q (w 0x31e2e785bb01c6 0x38e30182df0b39 0x1ce2092c08f028d 0x1e2a0a3c0270542) (w 0x59c18d859f0732 0x1b41198acc82af 0x5de219821e82b3 0x5fa0e5c56705b1)))) (q (q (q (w 0xc403a4037806e 0x78601a872e80eb 0x6220f9c2c30269 0x11942b2891510ca) (w 0x127c44e41fd88da 0x10a443081488423 0x215c4de809e8427 0x47c04a801c813f)) (q (w 0x2560a28149023a 0x866150800b0fd1 0xae016802b108d 0x212a016c2c504a5) (w 0x87616f819b8336 0x66a10fc3a90765 0x2b428b854b0746 0x8861e98a788337))) (q (q (w 0x720bfc03f02fd 0x46008801b002e 0x28dc05589d105c5 0x94418d84cd039a) (w 0x5e39c872f0e6e 0x2404483816d0021 0x67402c82a28037 0x22f426881eb0af2)) (q (w 0x16fc4f8405983b6 0x5b603e81d08157 0x49a0cec2190fa5 0x2a820e6c0d50812) (w 0xba41e541d183be 0x42e085871283bf 0x4a623483150251 0x28640e586111101)))))) (q (q (q (q (q (w 0x86604880108397 0x1f420f0c1e10e81 0x4211bc02b1092 0xb1c36d424b8ab2) (w 0x93e3e18847005a 0x2112129c3350e01 0x8de56e8253046e 0x89a0d1c21b0345)) (q (w 0xd4a10dc241030e 0x9561e08069065e 0x98616285fd0cd5 0x283432c82070d4d) (w 0x55c069899884c7 0x2624562894a82af 0x9ce03481b284cf 0x216a12ec25d10e5))) (q (q (w 0x9d611987c700b6 0x68a140c0f910a9 0x2440a9405780ae 0xa2e14b872e8347) (w 0x96612c80bb050d 0x185c30a846d0d69 0xa3603484d8850f 0x184a14ac2510ecd)) (q (w 0x1cda14cc61703ce 0x1f44b7429d852e 0x4f609e8130853f 0x6400780150039) (w 0x218402e8344801f 0x21fc53b89cc802b 0x1c9444587408033 0x1cf41e684b708d2)))) (q (q (q (w 0x180400b405d8166 0x2a5457d84d30116 0x1ce42b280eb05e2 0x1c1474017879a) (w 0xc5418d873703ca 0x13cc19e84570462 0x1d044f486c5002e 0x111423484670e4a)) (q (w 0x110450a84b70902 0x104c2f783cd0166 0x1e0078393094a 0x1c075c0b30e79) (w 0x2232003c05d0022 0x1cdc01d81e509a2 0x8c4041831b0272 0x5c16f84f308ae))) (q (q (w 0x2cc22087250e82 0x129420985ef08d2 0x117c242848b0902 0x27a436283cd096e) (w 0x3c0038371142a 0x5e27b80fe800f 0x662003c00701d5 0xe24538804b002e)) (q (w 0x29940e186010ee2 0x211c3e181e3059a 0x12dc0e6846904a2 0x5e33b895706b6) (w 0x1243a086450fb1 0x5c25381b705d2 0x1aec0ed808b0e5e 0x27a44f386750d36))))) (q (q (q (q (w 0x1c209848b0166 0xb543e140178cee 0xc6c067403b908e 0x277c299873705d2) (w 0x191416f8a6b1096 0x75c059870b0e82 0x12c41e783bf08be 0x1c2c18017096a)) (q (w 0x295410c80b6800f 0x1763228874802f 0x122c2fc809b0031 0x36c3894019890a) (w 0x78c16640838f82 0x1af40e687c3108e 0x28420487d0816f 0xbb42c782350076))) (q (q (w 0x11a425686290ad6 0x18e2067c4a9133e 0xec06dc2ed0412 0x28418b87d081d7) (w 0x2c942c7823514ca 0x9fa050c2eb05da 0x282c18b831b080e 0x49e1288a6d024e)) (q (w 0x64c18b86c90461 0xaec00c809b0092 0x24008419985da 0x4d439e87250242) (w 0x268c0698393019e 0x267c06d80b70076 0x11a43a082df1062 0x33e22f84ad0952)))) (q (q (q (w 0xb0c16f89110e81 0x6dc31880a081b7 0xaec1e684af090a 0xc2c32287408143) (w 0x12ac0db82e90332 0x1d8a0ccc73d0576 0x1a2433e86a9022e 0x267c1e783c70296)) (q (w 0x1cf40ed8199095e 0xaec06d88310142 0x104c05980cf141a 0xac32b4007800e) (w 0x29c41e586730822 0xae50682510096 0x12a4234899f01d5 0x1f044ca819a8143))) (q (q (w 0x127c0ae40cf801e 0x102c0e6840e81b7 0xcb403582e306b6 0x25541a7835506e2) (w 0x139c01f8315064a 0x1184226403f89d2 0x18044e382b1090a 0xc742a4894f05c6)) (q (w 0x13fc0d68355062e 0x14cc01f84cb1432 0xaac55482f1164a 0xf3426982530aca) (w 0x3ae1488738807f 0x177c003803f0f72 0x222c06d81328333 0x26d206dc5550aae))))))) (q (q (q (q (q (q (w 0x232a0adc15b148e 0x17bc00381ef0332 0x36e00780da8333 0x1104392810502b5) (w 0xfc2df85c10522 0x1f043fd88050bda 0x1c0f784a50332 0x74c064403f8bde)) (q (w 0x232c0adc5f9079a 0x11a4130887f0576 0xe9201fc03f0333 0x66e3dc87b71156) (w 0x3ac57282910e6d 0xfe003803f0336 0x2512075c93105e1 0xba425b8169127a))) (q (q (w 0xe4c24f889d08be 0x1d2c085808301f2 0x13cc209872f0e26 0x20e30583cd007e) (w 0x12bc0b484851289 0xf3427982bb096e 0x46414880828217 0x2e20d6c007079a)) (q (w 0x2534113807f00ea 0x28cc0cf85050022 0x173c3078843074e 0x121c31383090b9a) (w 0x177c26885e901b6 0x3c17b888b05be 0x129422f87250e16 0x42c1e6811910de)))) (q (q (q (w 0x17bc04181ad0882 0x46401f8413094a 0xda203ac007079a 0x1d646580750332) (w 0x7342d5822b1345 0x59c4cc88930b3e 0x36e3db88ab0107 0x2aa419486710369)) (q (w 0x42e119876d00da 0x1144028803104c9 0x1fc0ab8139026e 0x146007849f0022) (w 0x16fc19e824b0c4d 0x10ac214815d0b9a 0x222c16f85e900a2 0x14622f8725001e))) (q (q (w 0x10a405883290e01 0x5a4257848113d2 0xf3427980510576 0x1104385886f0826) (w 0xf3406d84a50522 0x17bc03a81a50216 0x20a01fc007007e 0xfc0cc87f3127e)) (q (w 0xfe03a8007079a 0x25543c581e70235 0xc6c2cf899709c6 0xfc3f7809b02ce) (w 0x11a01fc075000e 0xba410f82e70756 0x7c2e185cd0bee 0x177c42586210616))))) (q (q (q (q (w 0x265416f80ad0a96 0x7e00785830f82 0x64c0ea85b102d5 0x17e423482a90032) (w 0x1ee40cd8ae5003e 0x3743fa40198b06 0x160c3e080cf132a 0x3e40558268803f)) (q (w 0x1edc2998481018a 0x21fc15481290e96 0x7c30584690136 0x1c25280190bd2) (w 0x17bc0d3803f0b06 0xdc0ee4019800e 0x4e42e5803903e2 0xd4a00fc5df0c4e))) (q (q (w 0x6ca01bc34f051a 0x6201cc069031e 0x4043c540478522 0x11a418d8999025e) (w 0x268439b405188c2 0x117c23480510e82 0x109402e40758b06 0x20e1e787410e16)) (q (w 0x10a419480c5006e 0x160c240848510de 0xde0f682bb141a 0xdc1548083095d) (w 0x11c220807503da 0x1c25285ef0032 0x6601f85830826 0x2aa42c8839d129d)))) (q (q (q (w 0x1dc40d581a910ee 0x1f0c423803b03a2 0x9fa01bc3cd041a 0x26a4569804b05c6) (w 0xec050860105d6 0x118423482ad04a2 0x268a01fc86d08ce 0x22cc05b86f9099e)) (q (w 0x11e2338469079a 0x27fc099849f0291 0x23c39e807581f2 0x1c7c16f888b044e) (w 0x10f402388050eb2 0xf2c20482e905d6 0x117c209803f01a6 0x2992023c00f08d2))) (q (q (w 0xf2c2d585390456 0xdcc0288893113e 0x1c20980470636 0x11e23384610032) (w 0x584330818b04e5 0x119c2308a651346 0x1a4019868a8107 0xefc50183550296)) (q (w 0xf2c204843d0106 0xab4028803f01aa 0x1c20980470b06 0xc5c01b403f8032) (w 0x12bc0f684110892 0x8dc0b44047879a 0x11c1e58631152a 0x121415d81ed141a)))))) (q (q (q (q (q (w 0x56a023c3cd095e 0xaec023887f040e 0xafc0c58770808f 0xd6a028c7c30076) (w 0x1214318862f024e 0x1d2041c2bb095e 0x3c4458227011e 0x1d4108824080eb)) (q (w 0x14b4041407581f2 0xba403a89b70e3e 0x14406983cb0e7a 0xaec506880505be) (w 0x104c023886d0eb2 0x98c06680888137 0x244433182a9018a 0x104c023809b0143))) (q (q (w 0x21b40f68a0d055a 0x9407b871a808f 0x3c16f864500ba 0xf3c18b808280bb) (w 0x88c00b4083887a 0x5a04dc121023a 0x127416881310152 0x26c0a08145011e)) (q (w 0x5e007824d01f2 0x12bc00884811075 0x5c1de83db07c2 0x1d743a0872301f2) (w 0xf2c174808300ba 0x2834209805101a6 0x28443682bb03da 0x21b40f68a0d055a)))) (q (q (q (w 0x1c01f80470b06 0xb7c03a40178032 0x4408f820e8033 0xb7c4458009004a) (w 0x8a4554403f801e 0x15ec13840478ada 0x3f4437405184de 0xe7c0bf84e680bb)) (q (w 0x148c2a58a110b96 0x42041c63d0bb2 0x1ce204dc3d907be 0x10bc2fd40a195ca) (w 0x1d4a054c00f05ba 0x176401380a90142 0x117c19882dd0106 0x20c42e87348107))) (q (q (w 0x2b4c17680508107 0x108c1dd40a184a2 0x85c0e2849f0292 0xc2c2438011042a) (w 0x162431282f90aaa 0x2ae00782df01c6 0x2b4c532822f11f5 0x4439783930662)) (q (w 0x9c39c85550526 0x189429985d901c6 0x1ce205bc64105be 0xcc439b802715ea) (w 0xb7c3128533016e 0x117c39e846108ce 0x2de39a80830c82 0x1f8c20981fd10c5))))) (q (q (q (q (w 0x1b9c3f38331004e 0x20e04180b710ba 0xc2a05bc21f0861 0x9e40d340c585f2) (w 0x20e041873e819b 0xb7416f81950151 0x33e322875b001e 0x1efa06dc5e91481)) (q (w 0x2c1201ac023006a 0xce400840318062 0x10cc1a18a49092e 0x24743aa40e38c9a) (w 0x289c24084990eb2 0x10cc01380e30dce 0x38e041845f0e7e 0x5dc03786b70021))) (q (q (w 0x38c324843308be 0x209c037c0830e7e 0x6448787208107 0x1bc02880d30812) (w 0x2b4c17682e904a2 0xa443df88071006 0x42071c08300de 0x155c0ec89610132)) (q (w 0x4d400f811f0aaa 0xb7c22f8303021e 0x3c037888b01f2 0x2662ef845f0156) (w 0x189c4b385cd0205 0x115c4b08555003e 0x38c3fc8099005e 0x20c16f845f01f2)))) (q (q (q (w 0x3c40385df00de 0xbe411340998eb6 0x9c439080d300ea 0x200c22f825102b2) (w 0x3c037816705be 0x3de14887be81c7 0x201c3ad806f01c6 0x33c04180990fe2)) (q (w 0x1fa4234845f100e 0x10d4327801a8133 0x33e3e487f08037 0x28fc21480150eb5) (w 0x2474569848105d2 0x1efc19588070ff2 0x3cc4b384350522 0x26400d880301be))) (q (q (w 0x1d6a00ac08300de 0x26400a834103f2 0x45200ac06f12ce 0x12640fc84c100aa) (w 0x5421a845f0eb6 0xc1a00ac06f0132 0x156007801b086a 0x117c04c80150eb6)) (q (w 0x5603782a100de 0x1be16282c70d4d 0x184c1f983171399 0x2972041c40d0822) (w 0x21840dd85d500ae 0xc601880b880af 0x10ba04cc00f03b1 0x3c16840b9801e)))))))) (q (q (q (q (q (q (q (w 0x3ce007852e81c7 0x55207ec00f0621 0x3c1224101801e 0x42e00789fc8207) (w 0x57208ac00f03ed 0x3c22b4119801e 0x2b600780ac8237 0x6f2012c00f0049)) (q (w 0x3c11e4127801e 0x1860078060825f 0x252068c00f01a1 0x3c02c4095801e) (w 0x4ce00788bc80b3 0x462007c00f0435 0x15c0a441198932 0x4d6413873e80af))) (q (q (w 0x14209bc23315ad 0x944305801901a6 0x1c8456982e910da 0x1cfc14887bf026e) (w 0x52c25940199006 0x1a8c355868913ce 0x6440381c70ece 0x2b4c436813705d6)) (q (w 0x5414887bf04a2 0x200c3f483cd0e7e 0x663ad81350ff2 0x2f606980bd12cd) (w 0x1ec42e185cd016d 0x2b42a5891912c2 0x191416f80091116 0x12bc29689e6816f)))) (q (q (q (w 0x258436e4141879e 0x93452a88bf02ab 0xbac35581410e42 0x1d9c5598ad305d2) (w 0x2b943f880b7100e 0x44414887bf04a2 0x1fe439f80f9002a 0x27b20acc75b026a)) (q (w 0x5040a582130902 0xbac35186ab0d12 0x1d9c5598ad305d2 0x5407c80b7100e) (w 0x1fe41288ae50fe2 0x56414887bf026a 0x1fa400c875b0e7e 0x3e424c82128033))) (q (q (w 0x1efc56982e90eb6 0x1cfc00c84350522 0x2f200cc7f9026a 0xcf43d840bd83f6) (w 0xfbc27784310aaa 0x1034240815f062a 0x5425782710822 0x6426882510bd2)) (q (w 0x104c1e683cb0bbe 0x5640f687f082b3 0x18c45544159802a 0x1c8411983cd095e) (w 0xf3400a80bd00ea 0x56417482df0e7e 0x214203ac8031116 0x122c24282070ba6))))) (q (q (q (q (w 0x9443b3886d0192 0x200c00a8075100e 0x3e439f87e901ee 0x1d609a873f0eb6) (w 0x1fc44e580fb0e41 0x2444580b70f62 0x2de39f80f90032 0x13ac0af83cb04e1)) (q (w 0x94409486130a66 0x55205ec5170bf2 0x279c25740f781f2 0xbac35580f706e2) (w 0x6e405e82e905da 0x104c1e780fb0fe2 0x1cfc03a87e90032 0x201c09a82510ece))) (q (q (w 0x259c4fb40bd802a 0x34405c80db00fa 0x25843d880f707f6 0x36c0888a5481b7) (w 0x1efa07bc9cb049a 0x3dc3908291017a 0x1fa400c873f016e 0x4f207bc075026a)) (q (w 0x280405a896701c6 0x29541f0807f00e2 0x93418f80db0216 0x1c8205ac0f91396) (w 0x1efc05b80b5017a 0x1fa400c80f70522 0x1d6c39f8075026a 0x15419e836c80eb)))) (q (q (q (w 0x1d400c875b03f2 0x1d619880198e7e 0x1ce430580a11111 0x24403040a1804e) (w 0x1cdc055830b0482 0x1c9438582e90902 0x4dc56984af15ca 0x190444482df079a)) (q (w 0x10cc2ec80270e72 0xb1415588508157 0x2c2c0e383cd11a2 0x25ac29e84850bf2) (w 0x2d639c83cd123a 0x27a405a82530065 0x1d0405ac91d038e 0x9c1e687390156))) (q (q (w 0x15e08280568157 0x140a055c0ab0e79 0x2ac39a40b7831e 0x6400a80750866) (w 0x2f60738adc8157 0x195c112816106f1 0xbac344830b0d46 0x21b4569814b05d2)) (q (w 0xb7c3978509026e 0x35406b82930c82 0x1cf401387390142 0xf3405a87388143) (w 0x1d439e80a10e82 0x28600c8027002a 0x1c9424c80bd0425 0xa4c3978ad305d2)))))) (q (q (q (q (q (w 0x2d601387390e6a 0x126405ec2e90425 0x28405580b481b7 0x64150801900ea) (w 0x279c1e181c68143 0x3b40a340ab890a 0x642918075016b 0x50438540e78142)) (q (w 0xb0c16286ab13be 0x1d9c55981270c2e 0x80c3a085f90e4a 0x94432580270e72) (w 0x540738889016a 0x5600c80a100ea 0x5439a81af0169 0xa8403a80a10032))) (q (q (w 0xf5c32140158032 0x21ac099401986ba 0x21e441a40758c9e 0x1c403980fc8143) (w 0xa4404e87be80e3 0x27600a87dd0e7e 0x25205ac1d11515 0x1cc20040958172)) (q (w 0x3b6090811481cf 0xfc42fc81c10341 0x201c24088091026 0xb2c40180f7806a) (w 0x2743f487bf07e2 0x3ee09a80150fba 0x8cc0e0884f0341 0x9b4082c72101fb)))) (q (q (q (w 0xfc416588130bf2 0x201c3ad80fb021e 0x1efc4018135006a 0x1fa439f80150fba) (w 0x25c0a1410b813a 0xc0c26181530256 0x259c08780fb0216 0x2743f4875b0e7e)) (q (w 0x264047810481f7 0x17e40a28149023e 0x1f741f882cb0eb6 0x201c3df8813002a) (w 0x200c04e87e9006a 0xb2c07b4105826a 0x2743f487bf07e2 0x3de09a80150fba))) (q (q (w 0x4e418a845f0815 0x1f3c0bd80810082 0x514082811d05b6 0x543ee83f10eb6) (w 0xd440388130fe2 0x2743f480f7026a 0x17e407e40419006 0x2061f882cb1026)) (q (w 0xc04040829f0e41 0x44c02082ff0172 0xd4403875b0e7e 0x200c09a809d0fd2) (w 0x3ec00a87dd0f7e 0x50c0d1827c8083 0x39c08e8a5f06fe 0x1fa439f80810e42))))) (q (q (q (q (w 0x200c09a875b013a 0x39e00a87dd0f7e 0x532042c1530109 0xb6c04280970102) (w 0x10407b800d012a 0x201c3ad80fb01ce 0x4d404e87e9006a 0x543ee87bf1006)) (q (w 0x34409280e28083 0x4ec52f813106fe 0x1c8406f807300f2 0x1f743ad82490102) (w 0x1cfc3df8015026a 0x2743f48035100e 0x1ec201ac0411006 0x18ea020c37f01da))) (q (q (w 0xf742a685a50ac6 0x33c039c09d0fd2 0x2a0c24085f905d6 0x543ee81070c9e) (w 0x94404e87e9026a 0x4d44a3807280f3 0x1cc56687f080e7 0x1b42fc8079045a)) (q (w 0x2a0c240880f0a62 0xfc41d781070c9e 0x1fa409a80150fba 0x4fc1854073813a) (w 0x2a0c03982c303e6 0x193c00c812f0082 0x229a039c09d0fd2 0x1fc203cc1030602)))) (q (q (q (w 0x15dc2d38517110e 0x20600a87dd07e2 0xfc420583f709b1 0x1fe439380e9010b) (w 0x12ec1c980790102 0xb2c22f836d0972 0x1fa409a864f07e2 0x543ee8251013a)) (q (w 0x1040cb872080f3 0x43c03c801900e6 0x2743f4864f0222 0x193c1ba81090e7e) (w 0x1fa401a873f082a 0x543ee87bf013a 0xcc400cc73f0522 0x123c19b8416806b))) (q (q (w 0x10427a80848083 0x2b740748531020e 0xb2c1d78019028e 0xd400a81f507e2) (w 0x1cca00ac0190bea 0x5439a800b002e 0xd6055891c8033 0x33200bc0170029)) (q (w 0x5c39a40418bde 0x1e600b873280e7 0x2da040c6fd0ff5 0x2c00a4085866a) (w 0x20340df8840812b 0x7840118740812f 0x4077834c813b 0x9440ff824f0006))))))) (q (q (q (q (q (q (w 0x1f0c037869b0cea 0x2742fc80530e7a 0x604a88310032 0x5c4348899d0795) (w 0x8ea001c8850052 0xfcc2038851165e 0x1bc3698a370ba6 0x23740008003058a)) (q (w 0x17e439e883100a6 0x2740ff8019013a 0x54005873d0032 0xe04e80188003) (w 0xcc37781cb0f85 0x6441c48a0b0d4e 0x2cb400c84a504a2 0x15942fc88dd123a))) (q (q (w 0xc41780298e7a 0x2992000c0950002 0x13c453883f304aa 0x19d436980ff0b6e) (w 0x1f0c423802d00de 0x21b412885f911ba 0x1be15681ff0ba6 0x9540d9826b06c5)) (q (w 0xbac32f89b300d2 0x1bc06a83cb0092 0x237443685d3055a 0x1cf400080030bf2) (w 0x7401881328157 0x1f404681530136 0x48408e81c90486 0x3c408c81491172)))) (q (q (q (w 0x1094392805d0932 0x9d438580ab0e5e 0x6439985e90006 0x1ce400080150e7a) (w 0x1c9200cc0150016 0x109448e848100ae 0x1cf439980290e5e 0xc00c84f30002)) (q (w 0x5c3f54001812a 0x169c28380748007 0x126402b40198c9e 0xc2c17480968053) (w 0x193c01685f900a6 0x160c0038735013a 0x1cbc3e182c303b6 0x5400087330116))) (q (q (w 0x1f0c0f188468063 0xc6045872f0062 0x48a02bc09d00e5 0x19c174835500b2) (w 0x166000864f0096 0x2a8c32f80491121 0xef41f1870b00b2 0x1cd406a80d70032)) (q (w 0x15c2fc8053000e 0x1cbc0ed803103d6 0x439c87330116 0x1cca003c095002a) (w 0x1a84058401980ae 0xba4420804b0ade 0x1f0c35382c30616 0x43278ab3005a))))) (q (q (q (q (w 0xc62b781e8805b 0xcd450589a506f6 0x35406b8033040a 0x42c186a70d5a) (w 0xbac1e540339566 0x1e439a802d0066 0x1c00c800103b6 0x198c4184007905e)) (q (w 0x5400580070032 0x6600a8041000f 0x2a0c493841f0569 0x6d4008818307ba) (w 0x934081887d0302 0x10942f58133044a 0x134428b80190e5e 0x1ce400387370372))) (q (q (w 0x5c39a80010c9e 0x40b380868003 0x1c92000c057000e 0x6439784250052) (w 0x13cc00380170e6a 0x5400587330002 0x1e23584628003 0xc840a583c5048d)) (q (w 0x279c25884af106a 0x6632e86870d56 0x245456e89c30311 0xb605980008053) (w 0xb2019c32b0f81 0x1d42014c5650052 0x1d741958041802e 0x36c56940538002)))) (q (q (q (w 0xb400b87fb0fd6 0xfa02bc00101f2 0x3e401fcad305d2 0x16601680570002) (w 0x16402ec0170fc5 0x15e00080570656 0xe00084350005 0xc00b803f0fc5)) (q (w 0x14c07c8057086a 0x1d4201fc02d0002 0x15e00080170036 0x4443f83710d69) (w 0x1ab424f849d000e 0x2c2c17482eb0426 0x21b414a8ad30a26 0x407c85f9005a))) (q (q (w 0x20d41b88030800f 0x84c356848102de 0x2b4c28982e905d6 0x3e4016886d052a) (w 0x6c3f140318002 0x160c00080170062 0x73c2b7818880b3 0x9ac01c4067805a)) (q (w 0x19c35082cf0162 0x2b4c17586a7050e 0x10d400b87e315ca 0x21b42fc805700b2) (w 0xfc14a85830002 0xa43ac403f805a 0xcac00b87e680af 0x1660008029100a)))))) (q (q (q (q (q (w 0x1643fd832b00b9 0x1d5202cc03f0002 0xc202bc03f00ae 0x84a003c029000e) (w 0x1f8c24c806f03be 0x3e400387f7002e 0x104c000805900ae 0x102003c03f005a)) (q (w 0xa60008007086a 0x2274047808d001d 0x120405781490e32 0x1f9c3f087e50bbe) (w 0x2b4c28982e9002e 0x5401685ef031a 0xc00080f9086a 0x421a805c801f))) (q (q (w 0x159404280b08063 0x1a9c00b87e70d42 0x3c175829500ce 0x10d4014803115a6) (w 0xfc000886d000e 0x6c3da4007805a 0x1d2a007c001002e 0x5c3da4029800e)) (q (w 0x400380330063 0x126405e8a4a8067 0x5c00787b50f7a 0x3e400387b90066) (w 0xc2014c0010052 0x40038029086a 0xa619e80e4800f 0xc63f5801b1009)))) (q (q (q (w 0xcac3f383330fc1 0xc601880008067 0x1f9c01fc64501b9 0xb4000832b0066) (w 0x5c0188017000e 0xce0a980548063 0xc3f580418052 0x40298017000e)) (q (w 0x187a001c0310b06 0xe3c38c801f0466 0x44c09c89ff00c6 0x12044cf803b01a6) (w 0xb7c120802f0236 0xc42c1802d10da 0x4400b80030656 0x14c07c825b0052))) (q (q (w 0xbe00385e90002 0x4340c380f30025 0x1c6400f860500fe 0x177c02d85550c4e) (w 0x41958015005a 0x160c120801105be 0x243c03f87188027 0x4c3f0831b02ae)) (q (w 0x4195802d0022 0x2e4030816c8027 0x7e44e809100e2 0x2bc487831b0fc1) (w 0x16fc1fe801f0e32 0x4c19e849f0862 0x5401685ef1116 0x14c07c80070bd2))))) (q (q (q (q (w 0xc000832b0062 0x1d62001c02f002e 0x400b87510036 0x28dc1f98a648027) (w 0x1a9c32f86d304aa 0x6e06a82eb0092 0x7fc2e9806f0796 0xa5400384f30826)) (q (w 0xb443682ad0026 0x1bba009c0030bf2 0x203442083cb0742 0x1b40cb8718803f) (w 0x59c0b2402f80c6 0xbc05181e906c6 0xdc400f82eb0d5a 0x21b43f382950826))) (q (q (w 0xa4008402f805a 0x407c85e904b6 0x283c03e89f68063 0x290405c80d1030e) (w 0x441fd81211076 0x460b780f90bd2 0x1f840b3816511c5 0x1f9c01780110372)) (q (w 0x400380170026 0xca008c02d0006 0xa40188a3d0c9e 0x1c00884350932) (w 0x7a008c0010026 0xab42e9806f0036 0x104c43685f903fe 0xc14a801109e6)))) (q (q (q (w 0xe0168007002e 0xc3a5400f801e 0x10d400780408023 0xc00880170f6a) (w 0x41488001000e 0x2044778ad28007 0xb432280ad043a 0xc12003c00302f2)) (q (w 0xb43ed8007007e 0xc0bc8015025a 0x62003c0150016 0x23240268117017e) (w 0x1aac4d982630d06 0x984156886d141a 0x674003829508d2 0xb4001812d0002))) (q (q (w 0xc00a8045002a 0xda003c0150016 0x24f401588fd08ce 0x1c096802d0096) (w 0xc00a8001033a 0x26cc0448876801f 0x22140b0807b072a 0x14405a80d301aa)) (q (w 0xf3421d800f05d6 0xab40ce800704a2 0xb42f7812d10da 0x3e0018001002a) (w 0xf2c17583cd0169 0x1c00788e306e6 0x4b44368001033a 0x3e00a802d0006))))))))) (q (q (q (q (q (q (w 0x1b5429d814f146d 0x1aac356887f006a 0x17e4234826103fe 0xb4436800f052a) (w 0x40ce8007025a 0x5400580150006 0x2c00a8003008a 0xa440004003802a)) (q (w 0xe14b80018006 0xe2a003c00104b9 0x4153400f8002 0x4e00087948023) (w 0xcd40618a510d4d 0x24c14482830ae2 0x262a00ac18d1082 0x5e1448285030a))) (q (q (w 0x8200cc0010401 0xc5c1e3895b07ea 0xa642428083139a 0x217415482bb10fe) (w 0x134c10585f9052e 0x1ac133401b8002 0x63401c81b3057e 0x17dc22f8b0b0002)) (q (w 0x57c110884b0e72 0xb7c01e8645043a 0x160c00d854b0006 0x6e000828b001e) (w 0x211200fc0010761 0xafc010c71d04b2 0xaec129818d1242 0x122c2538a948053)))) (q (q (q (w 0x9fa015c565122a 0x12140a7866904ae 0x21fc02780290576 0x21742fc85d30192) (w 0x11c1e684d30416 0xe3408d402d8002 0x268c34787250296 0x3aa017c739003e)) (q (w 0x10fc017848b0ad6 0x117c23084670056 0x182c38583d509a6 0x1722015c00105be) (w 0x10fc13b8241067a 0x5f4000800d05f6 0x1ce424087250236 0xb7c01580291132))) (q (q (w 0x1104057870b005a 0x6c001873d001e 0x7c14584a507aa 0xa5c39f400d8002) (w 0x6c005800c8037 0x4002400d8002 0x43ca800c800b 0x6e00080f4801b)) (q (w 0x362014c00101c1 0x41e9402b8002 0xbe00083d4805b 0x402018c00104bd) (w 0x456240338002 0xde000823e806b 0x30201cc0010415 0x414d403b8002))))) (q (q (q (q (w 0xfe000843e807b 0xa72020c001018d 0x414540478002 0x12600187348003) (w 0x12e01c800d12ea 0x3402580230fcd 0x119414c404b8072 0x95c4ad8349002a)) (q (w 0x17e40c682830b6a 0x21f411281b4802b 0x193c00d89df0616 0x12c209801505d2) (w 0x340018735031a 0x4c39f4015801e 0xc00a87330016 0x12e001873c802b))) (q (q (w 0x340244015802a 0x13e0118038809b 0x143456788a502e9 0x1c5418a6e80a3) (w 0x15e441a80990902 0x17a400d80510ac6 0x1ccc0dc800f0c9e 0xec28b873f0016)) (q (w 0xc39c802709a2 0x13400a802f009e 0x8e420640078096 0x119441280a0802b) (w 0x1c000403b88da 0x4b41b787be800f 0x16c400a88248097 0x62427f84490736)))) (q (q (q (w 0x13200ac565122a 0xc39f404f809e 0x20342b586ee80a3 0x282c01040539082) (w 0x6342b28921002a 0x104c00680030e72 0x1da00ac00f000e 0x158c58f85850b0e)) (q (w 0x29c420880d0692 0xd402f40218bf2 0x84222806900d6 0x174c40680530692) (w 0x117c01f801c8043 0x257401b801b0062 0x126401082e905da 0x104c00187250e16))) (q (q (w 0x5426880af0bd2 0x3c006802f0bde 0x6e003804f009a 0x6c00a802700a1) (w 0x13402287dc802b 0x2c0284015802a 0x5600980150037 0x2ba010c0290501)) (q (w 0x2cc3974027805e 0x2f404f4029802a 0x84065402f89e6 0x9c389802f0f72) (w 0x3e424c8583086a 0x1cbc00380290e96 0xf400680150f6a 0x5402580150e5e)))))) (q (q (q (q (w 0x5441a440078022 0x19432c400d93b2 0x6cc4b28985045a 0x3fc13d89b30362) (w 0x102c19184db09aa 0x21fc4678299029e 0xe442e85f902a2 0x5600380470006)) (q (w 0x177405c80410039 0x2a401280c50066 0xb7c01686450012 0x14079888b0062) (w 0x2618c81d4800b 0x122c2b58aaf01d5 0xf3400480430726 0x1c2c002873d11e2))) (q (q (w 0x1c9418d843d12aa 0xb7c01680470006 0x1600c8007002a 0x2635081730075) (w 0x7c00780050091 0x11a002c0130036 0x2414c4007800e 0x29417682eb14ca)) (q (w 0x54418d800d13b2 0x17e400384a5001e 0x640018005013a 0x2629f8b148007) (w 0x4c028800b0005 0xe401180048007 0x5a002c0110002 0x58c0158a650176)))) (q (w 0x19b42298165130e 0x2457684f50d9e 0x17e429a8abb0002 0x3c003897b12da) (w 0x88003000a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h33 h36 h42 h44 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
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
  have good : Claims4 f s2687506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4159,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),(R Z2112 u106 106),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z290 78),Z1358,Z2382,Z3446⟩,⟨Z554,(R u96 (R u92 Z1637 92) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3824⟩,⟨Z932,(R u101 Z1932 101),(R Z2858 u127 127),Z4012⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1171 85),Z2202,Z3206⟩,⟨Z370,(R u96 (R u92 Z1439 92) 96),(R Z2429 u127 127),Z3506⟩,⟨(R u78 Z648 78),(R u42 Z1729 42),Z2682,Z3915⟩,⟨Z981,(R u37 Z1972 37),Z2907,Z4040⟩⟩,⟨⟨Z87,Z1221,(R (R Z2275 u100 100) u106 106),(R u96 Z3303 96)⟩,⟨(R u1 Z417 1),Z1496,(R Z2483 u80 80),Z3613⟩,⟨(R Z771 u80 80),Z1811,Z2771,(R Z3938 u12 12)⟩,⟨(R u21 Z1045 21),(R u36 Z2017 36),(R u121 Z2934 121),Z4063⟩⟩,⟨⟨Z139,(R u121 Z1274 121),(R u42 Z2330 42),Z3327⟩,⟨Z499,(R u78 Z1543 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3749⟩,⟨Z894,(R u101 Z1891 101),Z2804,Z3982⟩,⟨(R u21 Z1080 21),Z2053,(R u121 Z2979 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1142 21),(R u42 Z2135 42),(R Z3155 u127 127)⟩,⟨Z300,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u63 Z2388 63),Z3470⟩,⟨(R u92 Z601 92),(R u96 (R u92 Z1650 92) 96),Z2639,Z3868⟩,⟨Z943,(R u101 Z1937 101),Z2869,Z4018⟩⟩,⟨⟨(R u1 Z43 1),Z1189,Z2218,Z3210⟩,⟨Z380,(R u21 Z1449 21),Z2439,Z3522⟩,⟨(R Z670 u69 69),Z1765,(R Z2699 u100 100),(R Z3921 u12 12)⟩,⟨Z990,(R u101 Z1985 101),Z2911,Z4045⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1225 96),(R u37 Z2287 37),Z3307⟩,⟨(R u65 Z434 65),(R (R Z1521 u14 14) u32 32),(R Z2487 u80 80),Z3649⟩,⟨(R Z775 u80 80),(R u36 Z1822 36),(R Z2778 u53 53),(R Z3964 u15 15)⟩,⟨(R u85 Z1060 85),(R u36 Z2023 36),(R u121 Z2938 121),Z4090⟩⟩,⟨⟨(R u36 Z151 36),Z1296,(R u42 Z2341 42),Z3385⟩,⟨Z528,Z1553,Z2589,Z3767⟩,⟨Z899,(R u101 Z1896 101),Z2813,Z3986⟩,⟨(R Z1102 u150 150),(R Z2060 u100 100),(R u121 Z3039 121),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1156 85),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3178⟩,⟨Z335,(R u96 (R u92 Z1426 92) 96),(R Z2404 u15 15),Z3488⟩,⟨(R u92 Z611 92),(R u101 (R u65 Z1703 65) 101),Z2644,Z3901⟩,⟨Z954,Z1957,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4026⟩⟩,⟨⟨(R u65 Z63 65),Z1198,Z2222,(R u63 Z3231 63)⟩,⟨(R Z401 u80 80),(R u21 Z1461 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3546⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1773 36),(R u101 (R u85 Z2746 85) 101),(R Z3927 u12 12)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R u57 Z2926 57),Z4052⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R u101 Z2307 101),(R Z3311 u127 127)⟩,⟨Z455,(R u96 (R u78 Z1529 78) 96),(R u121 Z2516 121),Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2793,(R Z3972 u15 15)⟩,⟨(R u85 Z1065 85),(R u36 Z2030 36),(R u121 Z2942 121),Z4100⟩⟩,⟨⟨Z172,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2358,Z3422⟩,⟨Z539,(R u96 Z1580 96),Z2593,Z3810⟩,⟨Z906,Z1905,(R u63 Z2824 63),Z3999⟩,⟨(R u85 Z1107 85),(R u57 (R u42 Z2067 42) 57),(R u92 Z3094 92),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z346,(R u96 (R u92 Z1433 92) 96),Z2415,Z3500⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1724 36),Z2675,Z3909⟩,⟨Z959,(R u37 Z1961 37),Z2895,Z4031⟩⟩,⟨⟨(R u65 Z68 65),Z1215,Z2268,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z405 u80 80),(R u85 Z1481 85),Z2462,Z3601⟩,⟨(R (R u78 Z723 78) u80 80),Z1785,Z2766,(R Z3933 u12 12)⟩,⟨(R u92 Z1020 92),(R u101 Z2000 101),(R u121 Z2930 121),Z4058⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1251 57),(R u101 Z2320 101),Z3321⟩,⟨(R (R Z480 u12 12) u14 14),(R u96 Z1539 96),Z2551,Z3689⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1879 37),Z2799,(R Z3977 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2046,(R u121 Z2973 121),Z4128⟩⟩,⟨⟨(R u78 Z284 78),Z1341,(R u78 Z2370 78),Z3430⟩,⟨Z545,(R u96 Z1587 96),Z2610,Z3817⟩,⟨Z927,(R u37 Z1910 37),Z2839,Z4004⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R u63 (R u57 Z3106 57) 63),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4162,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1133 21),(R u42 Z2122 42),(R u121 Z3137 121)⟩,⟨(R u78 Z291 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3447⟩,⟨Z556,(R u96 (R u92 Z1639 92) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825⟩,⟨Z936,(R u101 Z1933 101),Z2859,Z4013⟩⟩,⟨⟨(R u1 Z38 1),Z1180,Z2205,Z3207⟩,⟨(R Z374 u136 136),(R u92 Z1440 92),(R Z2432 u127 127),Z3517⟩,⟨(R u78 Z651 78),(R u42 Z1732 42),Z2684,Z3916⟩,⟨Z983,(R u37 Z1973 37),Z2908,Z4041⟩⟩,⟨⟨Z88,(R u96 Z1222 96),Z2276,Z3304⟩,⟨(R u1 Z420 1),Z1500,(R Z2484 u80 80),Z3644⟩,⟨(R Z772 u80 80),(R Z1813 u100 100),(R Z2774 u53 53),(R Z3961 u15 15)⟩,⟨(R u21 Z1050 21),Z2019,(R u121 Z2935 121),Z4084⟩⟩,⟨⟨Z141,(R u121 Z1280 121),Z2332,Z3328⟩,⟨(R u78 Z502 78),Z1544,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3752⟩,⟨Z896,(R u101 Z1892 101),Z2806,Z3983⟩,⟨(R u21 Z1081 21),Z2057,(R u121 Z2981 121),Z4134⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 Z1143 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3158⟩,⟨(R (R Z326 u5 5) u15 15),Z1393,(R u63 Z2390 63),Z3471⟩,⟨(R u92 Z605 92),(R u96 (R Z1656 u80 80) 96),Z2641,(R Z3895 u12 12)⟩,⟨Z944,(R u101 Z1938 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4021⟩⟩,⟨⟨(R u1 Z44 1),Z1192,Z2219,(R u63 Z3225 63)⟩,⟨Z383,(R u21 Z1452 21),Z2444,Z3524⟩,⟨(R u78 Z704 78),(R u36 Z1770 36),(R u101 (R u85 Z2736 85) 101),(R Z3922 u12 12)⟩,⟨Z992,(R u101 Z1986 101),(R u57 Z2923 57),Z4046⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1226 96),(R u37 Z2290 37),(R u96 Z3308 96)⟩,⟨(R u65 Z443 65),(R (R Z1523 u14 14) u32 32),Z2488,Z3651⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u36 Z1825 36),Z2790,(R Z3965 u15 15)⟩,⟨(R u85 Z1061 85),Z2025,(R u121 Z2939 121),Z4094⟩⟩,⟨⟨(R u36 Z157 36),Z1305,Z2343,Z3412⟩,⟨Z532,(R u63 Z1566 63),Z2590,Z3769⟩,⟨Z901,(R u101 Z1898 101),(R u63 Z2814 63),Z3992⟩,⟨(R u85 Z1103 85),(R Z2062 u100 100),(R u121 Z3040 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1157 85),Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z336,(R u96 (R u92 Z1427 92) 96),Z2409,Z3491⟩,⟨(R Z613 u80 80),(R u101 (R u65 Z1704 65) 101),Z2645,Z3902⟩,⟨Z955,Z1958,Z2888,Z4027⟩⟩,⟨⟨(R u65 Z65 65),Z1201,Z2255,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z402,(R u21 Z1462 21),(R (R Z2459 u64 64) u176 176),Z3548⟩,⟨(R (R u78 Z719 78) u80 80),(R u36 Z1774 36),Z2753,(R Z3930 u12 12)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u57 Z2927 57),Z4055⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),(R u101 Z2311 101),Z3317⟩,⟨Z459,Z1533,Z2541,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2794,(R Z3973 u15 15)⟩,⟨(R u85 Z1066 85),Z2031,(R u121 Z2943 121),Z4124⟩⟩,⟨⟨Z178,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3424⟩,⟨Z542,(R u96 Z1582 96),Z2594,Z3811⟩,⟨Z908,(R u37 Z1906 37),(R u63 Z2826 63),Z4000⟩,⟨(R u85 Z1108 85),(R u57 (R u42 Z2070 42) 57),(R u92 Z3098 92),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3196⟩,⟨(R Z349 u69 69),(R u92 Z1436 92),Z2417,Z3501⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u42 (R u36 Z1726 36) 42),Z2677,Z3910⟩,⟨Z962,(R u37 Z1969 37),Z2897,Z4032⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1216 96),(R (R Z2270 u100 100) u106 106),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),Z2472,Z3603⟩,⟨Z761,(R Z1791 u33 33),Z2767,(R Z3935 u12 12)⟩,⟨(R u92 Z1030 92),Z2009,(R u121 Z2931 121),Z4060⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),(R u101 Z2322 101),Z3322⟩,⟨(R u78 Z486 78),(R u96 (R u78 Z1540 78) 96),Z2560,Z3690⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2801,(R Z3978 u15 15)⟩,⟨Z1076,Z2047,(R u121 Z2974 121),Z4129⟩⟩,⟨⟨Z285,Z1352,(R u78 Z2371 78),Z3441⟩,⟨Z547,Z1591,Z2613,Z3820⟩,⟨Z928,(R u37 Z1911 37),Z2842,Z4008⟩,⟨(R u85 Z1112 85),(R u121 Z2102 121),(R u57 Z3111 57),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4163,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1140 21),(R u42 Z2124 42),(R u121 Z3138 121)⟩,⟨(R u78 Z293 78),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z3449⟩,⟨Z557,(R u96 (R u92 Z1643 92) 96),Z2630,Z3854⟩,⟨Z941,(R u101 Z1934 101),Z2862,Z4014⟩⟩,⟨⟨(R u1 Z39 1),Z1182,Z2211,Z3208⟩,⟨(R Z375 u136 136),(R u92 Z1444 92),Z2435,Z3519⟩,⟨(R u78 Z654 78),(R (R Z1760 u100 100) u106 106),Z2686,(R (R Z3919 u12 12) u15 15)⟩,⟨Z985,(R u37 Z1974 37),Z2909,Z4042⟩⟩,⟨⟨(R u1 Z90 1),(R u96 Z1223 96),(R u37 Z2278 37),(R u96 Z3305 96)⟩,⟨(R u1 Z421 1),Z1507,(R Z2485 u80 80),Z3645⟩,⟨(R Z773 u80 80),(R Z1814 u100 100),(R Z2776 u53 53),(R Z3962 u15 15)⟩,⟨(R u21 Z1053 21),Z2020,(R u121 Z2936 121),Z4086⟩⟩,⟨⟨Z147,Z1282,(R u42 Z2335 42),Z3351⟩,⟨(R Z509 u106 106),(R u78 Z1545 78),Z2580,Z3756⟩,⟨Z897,(R u101 Z1894 101),(R u63 Z2811 63),Z3984⟩,⟨(R u21 Z1083 21),(R Z2058 u100 100),(R u121 Z3027 121),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3166⟩,⟨Z331,(R u96 (R u92 Z1421 92) 96),(R u63 Z2394 63),Z3473⟩,⟨Z606,(R u101 (R u65 Z1692 65) 101),Z2642,Z3899⟩,⟨Z945,(R u101 Z1939 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4024⟩⟩,⟨⟨(R u1 Z45 1),Z1194,Z2220,(R u63 Z3226 63)⟩,⟨Z386,(R u21 Z1456 21),Z2450,Z3525⟩,⟨(R u78 Z706 78),(R u36 Z1771 36),(R u101 (R u85 Z2742 85) 101),(R Z3923 u12 12)⟩,⟨Z995,(R u101 Z1987 101),(R u57 Z2924 57),Z4047⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1228 96),(R Z2299 u173 173),(R u96 Z3309 96)⟩,⟨(R u65 Z449 65),(R (R Z1524 u14 14) u32 32),(R u57 Z2490 57),Z3661⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u36 Z1831 36),Z2791,(R Z3968 u15 15)⟩,⟨(R u85 Z1062 85),(R u36 Z2028 36),(R u121 Z2940 121),Z4096⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u42 Z2346 42),Z3415⟩,⟨(R (R Z533 u12 12) u15 15),(R u63 Z1571 63),Z2591,Z3773⟩,⟨Z903,(R u101 Z1901 101),(R u63 Z2815 63),Z3997⟩,⟨(R u85 Z1104 85),(R Z2063 u100 100),(R u121 Z3041 121),Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1158 85),Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z343,(R u96 (R u92 Z1431 92) 96),Z2412,Z3495⟩,⟨Z618,Z1712,Z2646,Z3905⟩,⟨Z956,(R u37 Z1959 37),Z2889,Z4029⟩⟩,⟨⟨(R u65 Z66 65),(R Z1203 u32 32),Z2256,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z403 u80 80),(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3551⟩,⟨(R (R u78 Z720 78) u80 80),(R u36 Z1775 36),Z2764,(R Z3931 u12 12)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R u57 Z2928 57),Z4056⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),(R u101 Z2313 101),Z3318⟩,⟨(R u42 Z469 42),(R u78 Z1536 78),Z2547,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2796,(R Z3974 u15 15)⟩,⟨(R u85 Z1068 85),Z2035,(R u121 Z2944 121),Z4125⟩⟩,⟨⟨(R Z191 u100 100),(R u92 Z1325 92),(R u78 Z2365 78),Z3425⟩,⟨Z543,(R u96 Z1584 96),Z2606,Z3813⟩,⟨Z925,(R u37 Z1907 37),(R Z2829 u53 53),Z4001⟩,⟨(R u85 Z1109 85),(R u57 (R u42 Z2074 42) 57),Z3099,Z4149⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨(R Z352 u69 69),(R u96 (R u92 Z1437 92) 96),Z2421,Z3503⟩,⟨(R u78 Z645 78),(R u42 (R u36 Z1727 36) 42),Z2678,Z3913⟩,⟨Z969,(R u37 Z1970 37),Z2898,Z4034⟩⟩,⟨⟨(R u65 Z70 65),(R u96 Z1217 96),(R (R Z2271 u100 100) u106 106),Z3301⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),Z2475,Z3604⟩,⟨Z765,Z1808,Z2768,(R Z3936 u12 12)⟩,⟨(R u92 Z1033 92),Z2011,(R u121 Z2932 121),Z4061⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),Z2325,Z3323⟩,⟨(R u78 Z491 78),(R u96 Z1541 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1889 101),Z2802,(R Z3979 u15 15)⟩,⟨(R u21 Z1077 21),Z2051,(R u121 Z2976 121),Z4130⟩⟩,⟨⟨(R u78 Z287 78),Z1353,(R u78 Z2375 78),Z3443⟩,⟨Z548,Z1596,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3821⟩,⟨Z929,(R u37 Z1913 37),Z2851,Z4009⟩,⟨Z1129,(R u121 Z2106 121),(R u57 Z3112 57),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4165,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1141 21),(R u42 Z2126 42),(R u121 Z3150 121)⟩,⟨(R Z296 u69 69),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,Z3469⟩,⟨(R u92 Z594 92),(R u96 (R u92 Z1645 92) 96),Z2636,Z3866⟩,⟨Z942,(R u101 Z1936 101),Z2863,Z4017⟩⟩,⟨⟨(R u1 Z40 1),Z1188,Z2217,Z3209⟩,⟨(R Z377 u136 136),Z1447,Z2437,Z3521⟩,⟨Z660,(R (R Z1762 u100 100) u106 106),(R Z2698 u100 100),(R Z3920 u12 12)⟩,⟨Z989,(R Z1983 u167 167),Z2910,Z4043⟩⟩,⟨⟨(R u1 Z91 1),Z1224,(R u37 Z2284 37),(R u96 Z3306 96)⟩,⟨(R Z429 u137 137),Z1518,(R Z2486 u80 80),Z3647⟩,⟨(R Z774 u80 80),(R u36 Z1819 36),(R Z2777 u53 53),(R Z3963 u15 15)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2022 36),(R u121 Z2937 121),Z4088⟩⟩,⟨⟨(R u36 Z148 36),Z1288,(R u42 Z2340 42),Z3352⟩,⟨Z512,(R u78 Z1546 78),Z2588,Z3765⟩,⟨Z898,(R u101 Z1895 101),Z2812,Z3985⟩,⟨(R u21 Z1085 21),(R Z2059 u100 100),(R u121 Z3028 121),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1154 u151 151),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3168⟩,⟨Z334,(R u96 (R u92 Z1425 92) 96),(R u63 Z2399 63),Z3475⟩,⟨(R u92 Z607 92),(R u101 (R u65 Z1698 65) 101),Z2643,Z3900⟩,⟨Z946,(R u101 Z1941 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4025⟩⟩,⟨⟨(R u65 Z62 65),Z1195,Z2221,(R u63 Z3227 63)⟩,⟨(R Z400 u80 80),(R u21 Z1458 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u78 Z707 78),(R u36 Z1772 36),(R u101 (R u85 Z2745 85) 101),(R Z3924 u12 12)⟩,⟨Z1001,(R u101 Z1988 101),(R u57 Z2925 57),Z4048⟩⟩,⟨⟨(R u1 Z104 1),Z1235,(R u101 Z2304 101),(R u96 Z3310 96)⟩,⟨(R u65 Z450 65),(R u96 Z1527 96),(R (R Z2511 u33 33) u53 53),Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2792,(R Z3971 u15 15)⟩,⟨(R u85 Z1064 85),(R u36 Z2029 36),(R u121 Z2941 121),Z4098⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3420⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1574 u15 15) u32 32),Z2592,Z3774⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R u63 Z2823 63),Z3998⟩,⟨(R u85 Z1106 85),Z2064,Z3052,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z344,(R u96 (R u92 Z1432 92) 96),Z2413,Z3496⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u42 (R u36 Z1723 36) 42),Z2674,Z3908⟩,⟨Z957,(R u37 Z1960 37),Z2893,Z4030⟩⟩,⟨⟨(R u65 Z67 65),(R Z1206 u32 32),Z2259,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z404 u80 80),(R u85 Z1475 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3598⟩,⟨(R (R u78 Z721 78) u80 80),Z1782,Z2765,(R Z3932 u12 12)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1999 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4057⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1248 57),(R u101 Z2317 101),Z3319⟩,⟨(R u42 Z479 42),(R u96 (R u78 Z1538 78) 96),Z2548,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1873 37),Z2797,(R Z3976 u15 15)⟩,⟨(R u85 Z1069 85),Z2045,(R u121 Z2945 121),Z4126⟩⟩,⟨⟨Z247,Z1339,Z2369,Z3427⟩,⟨Z544,(R u96 Z1585 96),Z2607,Z3816⟩,⟨Z926,(R u37 Z1908 37),Z2838,Z4002⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),Z3105,Z4150⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1169 85),Z2201,Z3205⟩,⟨Z353,(R u96 (R u92 Z1438 92) 96),Z2426,Z3505⟩,⟨(R u78 Z647 78),(R u36 Z1728 36),Z2680,Z3914⟩,⟨Z980,(R u37 Z1971 37),Z2902,Z4037⟩⟩,⟨⟨(R u65 Z71 65),Z1218,(R (R Z2273 u100 100) u106 106),Z3302⟩,⟨(R u1 Z415 1),(R u85 Z1493 85),Z2482,Z3608⟩,⟨Z766,Z1809,Z2770,(R Z3937 u12 12)⟩,⟨(R u21 Z1044 21),(R u36 Z2016 36),(R u121 Z2933 121),Z4062⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2329,Z3325⟩,⟨(R u78 Z496 78),(R u96 (R u78 Z1542 78) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3746⟩,⟨Z883,(R u101 Z1890 101),Z2803,Z3981⟩,⟨(R u21 Z1078 21),Z2052,(R u121 Z2977 121),Z4131⟩⟩,⟨⟨(R u78 Z288 78),Z1355,(R Z2376 u106 106),Z3445⟩,⟨Z551,(R u96 (R u92 Z1633 92) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3823⟩,⟨Z930,(R u37 Z1914 37),(R Z2856 u127 127),Z4010⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),(R u63 (R u57 Z3117 57) 63),Z4157⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
