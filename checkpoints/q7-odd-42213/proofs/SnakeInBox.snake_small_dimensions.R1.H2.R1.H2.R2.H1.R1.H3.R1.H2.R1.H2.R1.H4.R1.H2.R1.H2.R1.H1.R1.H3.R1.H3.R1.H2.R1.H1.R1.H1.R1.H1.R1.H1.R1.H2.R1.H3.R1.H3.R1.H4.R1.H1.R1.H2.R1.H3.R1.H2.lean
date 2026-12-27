import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2516497 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715618958) (lf 14698569883) (lf 3326235)) (node (lf 13758472325) (lf 16845873339) (lf 9445746397716005191888) (lf 10939924496)) (node (lf 10403094669) (lf 56630687883271) (lf 16980484269) (lf 14362894422)) (node (lf 57727649128485) (lf 16040845519) (lf 9372081034554964132026) (lf 57727649128485))) (node (node (lf 873787397950718084) (lf 1466419) (lf 139103322218701) (lf 3195179)) (node (lf 44533509529617) (lf 16980091067) (lf 61029808136231) (lf 12080021539)) (node (lf 14899724442) (lf 630851) (lf 17248936173) (lf 15033172052)) (node (lf 8560118009301034107016) (lf 15101206733) (lf 69827243663423) (lf 8560118009301034107016))) (node (node (lf 7231862348606289805445) (lf 29140413874196) (lf 123710025195735) (lf 3195211)) (node (lf 945853788618653843) (lf 17114325167) (lf 8121032807) (lf 16643981347)) (node (lf 29139809902597) (lf 6241787981) (lf 1007667) (lf 15772418144)) (node (lf 4094042157) (lf 51132995510293) (lf 141304359002337) (lf 4094042157))) (node (node (lf 1140924423) (lf 12416622761) (lf 9371954918371161194702) (lf 3228003)) (node (lf 14563844233) (lf 1728707) (lf 909419) (lf 138549740404776)) (node (lf 56627600613383) (lf 5436465223) (lf 140754200363192) (lf 139654620758136)) (node (lf 3288719399) (lf 136904298930391) (lf 3293443) (lf 3288719399)))) (node (node (node (lf 548871) (lf 3288703017) (lf 68725987057755) (lf 3326241)) (node (lf 9731956871) (lf 16845856923) (lf 1153045214564909264) (lf 13087408144)) (node (lf 103364428988556) (lf 127008023044231) (lf 69826438291503) (lf 15436636262)) (node (lf 468400752277356552) (lf 1712209) (lf 68726792364093) (lf 468400752277356552))) (node (node (lf 2483200005) (lf 1482931) (lf 1135030266232520908) (lf 3326251)) (node (lf 936828446616682632) (lf 16980091053) (lf 495453140528185382) (lf 1335363)) (node (lf 158336117121040) (lf 1695949) (lf 17248936145) (lf 16643981396)) (node (lf 10994736881380318609442) (lf 1008921229322190992) (lf 69827176546366) (lf 10994736881380318609442))) (node (node (lf 4764803079) (lf 846777897163571364) (lf 140202833862871) (lf 3342667)) (node (lf 1243022085866012676) (lf 4094042145) (lf 1908967) (lf 17046683683)) (node (lf 95119098552453) (lf 7315628109) (lf 67076786634802) (lf 15435915366)) (node (lf 7315365933) (lf 50583239688212) (lf 17249050873) (lf 7315365933))) (node (node (lf 9740061023700435124228) (lf 16711622825) (lf 53332689952801) (lf 3244397)) (node (lf 14496727176) (lf 5704818693) (lf 1958123) (lf 12080283700)) (node (lf 11745435815) (lf 7449731143) (lf 8523849851) (lf 11745435815)) (node (lf 7449468967) (lf 136354476007638) (lf 3293449) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 97318524493969) (lf 68725987057741) (lf 3309861)) (node (lf 11745222791) (lf 8389107771) (lf 1892579) (lf 126453501706256)) (node (lf 990895282450497676) (lf 5436399685) (lf 17114718439) (lf 1925315)) (node (lf 128104984289447) (lf 6510223437) (lf 68726725247036) (lf 128104984289447))) (node (node (lf 10000343173) (lf 1466515) (lf 53332690001999) (lf 3277119)) (node (lf 1204243) (lf 8523341871) (lf 127008828350631) (lf 14362632278)) (node (lf 417827) (lf 1695939) (lf 1153052362330144976) (lf 126458199326806)) (node (lf 1925293) (lf 5704933395) (lf 141304358887615) (lf 1925293))) (node (node (lf 9597689991) (lf 846777897163456660) (lf 17114603743) (lf 3178845)) (node (lf 12147925139) (lf 4026925088) (lf 15638257833) (lf 13087604776)) (node (lf 99517413499013) (lf 14027432077) (lf 1859795) (lf 139653412798566)) (node (lf 15906250925) (lf 51682885648406) (lf 1157564759124410592) (lf 15906250925))) (node (node (lf 9731907717) (lf 16711622825) (lf 53332622835744) (lf 3285391)) (node (lf 118759605043336) (lf 1630279) (lf 1639370194860736556) (lf 12080472116)) (node (lf 11745419399) (lf 4058707078566841466894) (lf 8523833403) (lf 11745419399)) (node (lf 12819243183) (lf 6376087635) (lf 3211543) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 11879686313) (lf 12839492372788973043788) (lf 3260711)) (node (lf 1187857) (lf 8389107757) (lf 129757540286628) (lf 138548129792016)) (node (lf 14966841499) (lf 57179973926980) (lf 17114718383) (lf 16913031292)) (node (lf 8560118009301034123428) (lf 12396644407632502292496) (lf 1153060609606779068) (lf 8560118009301034123428))) (node (node (lf 13221601413) (lf 29140480991253) (lf 69825364418639) (lf 3293509)) (node (lf 3025491222364862709779) (lf 17114325179) (lf 1044962122311188646) (lf 15436374118)) (node (lf 1466531) (lf 1925339) (lf 1153052362061512880) (lf 138552827412566)) (node (lf 1925307) (lf 14430134419) (lf 1153061708313116862) (lf 1925307))) (node (node (lf 13355835527) (lf 12752191666) (lf 140202699579599) (lf 3244383)) (node (lf 12147925125) (lf 680003) (lf 16712016041) (lf 126455112319016)) (node (lf 6641602578041397330052) (lf 14832738445) (lf 2039929) (lf 16913358972)) (node (lf 12684992653) (lf 122060287959250) (lf 3219847) (lf 12684992653))) (node (node (lf 9731940485) (lf 4228341811) (lf 141302345490649) (lf 3187075)) (node (lf 1269907) (lf 6912925767) (lf 16980484301) (lf 139650057355316)) (node (lf 1384489) (lf 14027448463) (lf 16980598971) (lf 1384489)) (node (lf 16040452263) (lf 14832853203) (lf 3326231) (lf 16040452263))))) (node (node (node (node (lf 155653) (lf 1450033) (lf 9224371956933029675162) (lf 3178785)) (node (lf 112711552835717) (lf 12819325083) (lf 1013431976714764496) (lf 92368640737296)) (node (lf 14832328853) (lf 98531217821735768159698950) (lf 15906480301) (lf 15033172035)) (node (lf 468400752277372964) (lf 14966972559) (lf 2072701) (lf 468400752277372964))) (node (node (lf 1089541) (lf 3959857203) (lf 15101305037) (lf 3244331)) (node (lf 2951695242168969052168) (lf 12685058221) (lf 495453140528414790) (lf 12080930868)) (node (lf 122058542629006) (lf 647235) (lf 16040960209) (lf 15435874388)) (node (lf 385069) (lf 123709085556881) (lf 69827243532351) (lf 385069))) (node (node (lf 1105927) (lf 32988905898004) (lf 140202833862875) (lf 3244363)) (node (lf 1220629) (lf 4228358193) (lf 66527500754985) (lf 16644333688)) (node (lf 10773096719422698307588) (lf 7315529805) (lf 811091) (lf 136354475212896)) (node (lf 7315267629) (lf 50583239802948) (lf 17249067257) (lf 7315267629))) (node (node (lf 2751537159) (lf 1515701) (lf 1843297) (lf 3342691)) (node (lf 14564139157) (lf 1859779) (lf 876643) (lf 139649252048936)) (node (lf 56628003266567) (lf 6376005711) (lf 136904768684216) (lf 139654889193596)) (node (lf 4228259887) (lf 15101272279) (lf 3318163) (lf 4228259887)))) (node (node (node (lf 548883) (lf 3288702993) (lf 68725718605909) (lf 3178789)) (node (lf 96216999387271) (lf 9224227824150620029082) (lf 1153045214430691536) (lf 9664364560)) (node (lf 120956615032972) (lf 963883583311200390) (lf 69826438094895) (lf 876611)) (node (lf 97318121824421) (lf 6510223439) (lf 68727664902236) (lf 97318121824421))) (node (node (lf 4630683653) (lf 12550840499) (lf 1826911) (lf 3178801)) (node (lf 936845489248256140) (lf 1135011022429913260) (lf 495452590436827174) (lf 688163)) (node (lf 1335331) (lf 1679555) (lf 17248936113) (lf 16912449620)) (node (lf 1433773) (lf 1728595) (lf 69827176415294) (lf 1433773))) (node (node (lf 2617434119) (lf 846777897163571348) (lf 15101321431) (lf 3178833)) (node (lf 1243039678052057092) (lf 4161241136) (lf 16712016103) (lf 17046986878)) (node (lf 11611218085) (lf 14027432133) (lf 2056419) (lf 15772467302)) (node (lf 11879686309) (lf 1761367) (lf 141304224751841) (lf 11879686309))) (node (node (lf 9731907719) (lf 2039993) (lf 53332555735073) (lf 3309933)) (node (lf 14497022100) (lf 11953868503918561476612) (lf 1925347) (lf 117659824472116)) (node (lf 11342766215) (lf 5302181903) (lf 8389615707) (lf 11342766215)) (node (lf 4228243471) (lf 1794139) (lf 3178773) (lf 4228243471)))) (node (node (node (lf 1335429) (lf 11879702697) (lf 68725718556749) (lf 3326245)) (node (lf 13892706439) (lf 68723570860085) (lf 129757943185604) (lf 9664552976)) (node (lf 120958896734348) (lf 7047012421) (lf 16040911055) (lf 16643981379)) (node (lf 128104447402121) (lf 5436448785) (lf 141304224768237) (lf 128104447402121))) (node (node (lf 11074084997) (lf 1482805) (lf 69825498701911) (lf 3309887)) (node (lf 1543675923) (lf 1432213954964701230) (lf 131407143297191) (lf 15033172003)) (node (lf 811043) (lf 1794255) (lf 1153052362330144944) (lf 14362173526)) (node (lf 1532079) (lf 6107619411) (lf 1153061709118554334) (lf 1532079))) (node (node (lf 11208302727) (lf 12819308711) (lf 140202699612375) (lf 3195229)) (node (lf 1220741) (lf 1597507) (lf 136904835915945) (lf 11274977320)) (node (lf 12148121765) (lf 14832738501) (lf 1859763) (lf 16643981419)) (node (lf 12684992677) (lf 47834259308566) (lf 3162371) (lf 12684992677))) (node (node (lf 11342520453) (lf 4228358203) (lf 53332488618016) (lf 3309935)) (node (lf 155035032051730) (lf 5839118407) (lf 2072813) (lf 15772057652)) (node (lf 15503581351) (lf 14027448519) (lf 114248139091603012690067514) (lf 15503581351)) (node (lf 16040468655) (lf 8255168603) (lf 3227927) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 11879686289) (lf 139103322218715) (lf 3309863)) (node (lf 26940249612297) (lf 68723570810925) (lf 129757942939812) (lf 139647641436176)) (node (lf 14966841487) (lf 57179302821896) (lf 16040714415) (lf 17046683715)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 1139548160517701820) (lf 8560081976655523119240))) (node (node (lf 11074183301) (lf 33538661720085) (lf 12913153249393756520526) (lf 3211591)) (node (lf 10403094675) (lf 1564847) (lf 1071984270166769830) (lf 1925155)) (node (lf 1859747) (lf 1053962173398220994) (lf 1153051262549885104) (lf 139652339056726)) (node (lf 1053944579064430754) (lf 981902380672499858) (lf 1148555359906676926) (lf 1053944579064430754))) (node (node (lf 13356032135) (lf 12349489318) (lf 14967038159) (lf 3318163)) (node (lf 152833659912198) (lf 811075) (lf 16712016041) (lf 11275165736)) (node (lf 1368103) (lf 15906480269) (lf 141303956185305) (lf 17046683755)) (node (lf 15906349229) (lf 118761685926086) (lf 3227907) (lf 15906349229))) (node (node (lf 11611021453) (lf 4501284810151336230938) (lf 123709890961617) (lf 3219847)) (node (lf 1532059) (lf 5839052807) (lf 16980484269) (lf 688195)) (node (lf 22542605918217) (lf 14966972615) (lf 17114816731) (lf 22542605918217)) (node (lf 12819226767) (lf 16846135515) (lf 3244315) (lf 12819226767))))) (node (node (node (node (lf 548869) (lf 3288719401) (lf 1810525) (lf 3211553)) (node (lf 13758734477) (lf 16845889723) (lf 1153045214564942040) (lf 98965710602256)) (node (lf 12684845197) (lf 127008023109831) (lf 1957999) (lf 15033983072)) (node (lf 468396903785332744) (lf 16040714383) (lf 68727732019293) (lf 468396903785332744))) (node (node (lf 1409359877) (lf 3557187603) (lf 16980386013) (lf 3260715)) (node (lf 114908697059469) (lf 139100905971885) (lf 495453140528414758) (lf 548899)) (node (lf 14899724430) (lf 745539) (lf 17248936169) (lf 876628)) (node (lf 483373) (lf 14027432081) (lf 69826438225983) (lf 483373))) (node (node (lf 1543577607) (lf 103916265447589) (lf 15101321435) (lf 3260747)) (node (lf 46732801122323) (lf 4228358177) (lf 7047274537) (lf 16912449571)) (node (lf 10773132750418740527108) (lf 6241755205) (lf 811059) (lf 138553498501216)) (node (lf 4094009381) (lf 50583239802900) (lf 141304358969569) (lf 4094009381))) (node (node (lf 2751537157) (lf 16711622837) (lf 53332690051153) (lf 3178861)) (node (lf 14564139145) (lf 1613893) (lf 1007723) (lf 12080144436)) (node (lf 10846892702916925472774) (lf 7449747535) (lf 1153058409375531192) (lf 10846892702916925472774)) (node (lf 7449485359) (lf 16711885015) (lf 3326211) (lf 7449485359)))) (node (node (node (lf 9518817198302440767492) (lf 3288670225) (lf 53332555767885) (lf 3227941)) (node (lf 11745239183) (lf 1548349) (lf 1859683) (lf 117657408552976)) (node (lf 120958896783508) (lf 1035941177349128326) (lf 13503516619794991923246) (lf 1925187)) (node (lf 101716705222823) (lf 5436465169) (lf 68727664902204) (lf 101716705222823))) (node (node (lf 4630814725) (lf 12148170899) (lf 53332690034775) (lf 3277107)) (node (lf 936845489248256136) (lf 1564735) (lf 131407277777063) (lf 1335380)) (node (lf 303139) (lf 1794253) (lf 17248886993) (lf 17046683732)) (node (lf 1417379) (lf 5839167571) (lf 69826371108926) (lf 1417379))) (node (node (lf 4764917767) (lf 828761849185206420) (lf 140202833862863) (lf 3211601)) (node (lf 1220755) (lf 4161241120) (lf 15638257833) (lf 98967321215016)) (node (lf 12148088997) (lf 14832771277) (lf 2056403) (lf 136354877866086)) (node (lf 12685025453) (lf 52232641372183) (lf 17249050849) (lf 12685025453))) (node (node (lf 92918464454791) (lf 12416622761) (lf 53332622934096) (lf 3342701)) (node (lf 118759605043336) (lf 13758931077) (lf 2056427) (lf 123157382692916)) (node (lf 15503532199) (lf 7449862223) (lf 8389615675) (lf 15503532199)) (node (lf 7449600047) (lf 6376104027) (lf 3277077) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 12839366271999406669900) (lf 3211559)) (node (lf 13892968591) (lf 4094074925) (lf 129757943185572) (lf 15771762704)) (node (lf 12819062927) (lf 4765294601) (lf 16040911023) (lf 16644595832)) (node (lf 128105521225897) (lf 53331750395921) (lf 1153060609606910172) (lf 128105521225897))) (node (node (lf 13221568645) (lf 33538661834789) (lf 69825498701903) (lf 3350935)) (node (lf 3422724115) (lf 1564859) (lf 1071984270166999238) (lf 15033720928)) (node (lf 1351843) (lf 1925327) (lf 1071986469257216176) (lf 15772336214)) (node (lf 1925295) (lf 5839151123) (lf 1153061709118554302) (lf 1925295))) (node (node (lf 13355786375) (lf 12819259559) (lf 14967070935) (lf 3277149)) (node (lf 1482901) (lf 565315) (lf 2040041) (lf 117659019165736)) (node (lf 11611185285) (lf 15906480325) (lf 1728691) (lf 16644923512)) (node (lf 11611185293) (lf 51682885550102) (lf 3187075) (lf 11611185293))) (node (node (lf 11342585993) (lf 4094124083) (lf 123710025212121) (lf 3342703)) (node (lf 155037179535378) (lf 6912860231) (lf 1941709) (lf 136351522422836)) (node (lf 15503515783) (lf 14966989007) (lf 17114833147) (lf 15503515783)) (node (lf 12819226791) (lf 4501428942933745877018) (lf 3277079) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 15101305051) (lf 3326247)) (node (lf 44532435656713) (lf 12685107381) (lf 1892455) (lf 11274616867)) (node (lf 12751945870) (lf 57179973926920) (lf 140203773452463) (lf 17047249022)) (node (lf 8560118005452542083208) (lf 123709085573265) (lf 1153060608667254972) (lf 8560118005452542083208))) (node (node (lf 13221666949) (lf 32988906012708) (lf 12913288357932669026382) (lf 3227975)) (node (lf 14161191059) (lf 17114325167) (lf 1071983720075411622) (lf 1335403)) (node (lf 1351717) (lf 1679437) (lf 1007715) (lf 126458870415456)) (node (lf 1417261) (lf 51132995625029) (lf 141304359002361) (lf 1417261))) (node (node (lf 891803995215036551) (lf 12752191654) (lf 17114587351) (lf 3342687)) (node (lf 152837887811590) (lf 1614019) (lf 1925227) (lf 15771959336)) (node (lf 25841275035655) (lf 8707854109071898083468) (lf 136904835801273) (lf 17047576702)) (node (lf 15906218125) (lf 122060287959238) (lf 3252619) (lf 15906218125))) (node (node (lf 13758505101) (lf 12819341499) (lf 141302345474265) (lf 3309947)) (node (lf 1794203) (lf 6912794631) (lf 15906480301) (lf 1597524)) (node (lf 26940786663433) (lf 16040714439) (lf 17114816699) (lf 26940786663433)) (node (lf 16040583343) (lf 14832853147) (lf 3277083) (lf 16040583343))))) (node (node (node (node (lf 155655) (lf 3288719377) (lf 53332555817045) (lf 3293473)) (node (lf 918828891648401540) (lf 12550824091) (lf 1153045214564942032) (lf 9664225296)) (node (lf 14832328845) (lf 118211393151111) (lf 69826438291535) (lf 15435874371)) (node (lf 468400752277372936) (lf 8781650092566125265038) (lf 68727731888189) (lf 468400752277372936))) (node (node (lf 4630585349) (lf 11289668610479358230546) (lf 16980353229) (lf 3309867)) (node (lf 792713258540826760) (lf 16980091061) (lf 468430992672604198) (lf 1597475)) (node (lf 6509830161) (lf 12175328519692063703106) (lf 16040927441) (lf 1925204)) (node (lf 876603) (lf 15101206673) (lf 69827176546398) (lf 876603))) (node (node (lf 2617319431) (lf 101716973625493) (lf 123710025162959) (lf 3293515)) (node (lf 46732801122309) (lf 4228259873) (lf 8121032745) (lf 16912769148)) (node (lf 99517413531813) (lf 7315497029) (lf 679987) (lf 139653010145376)) (node (lf 7315234853) (lf 46734747664404) (lf 17249067233) (lf 7315234853))) (node (node (lf 2751602697) (lf 1515689) (lf 53332690051105) (lf 3195245)) (node (lf 12349243528) (lf 5704884293) (lf 1941739) (lf 13087703092)) (node (lf 10847144907794593103878) (lf 6375989319) (lf 2056315) (lf 10847144907794593103878)) (node (lf 4228243495) (lf 16711950553) (lf 3350935) (lf 4228243495)))) (node (node (node (lf 1106053) (lf 11215841098488869093392) (lf 68725987057749) (lf 3260709)) (node (lf 13892722831) (lf 4094124085) (lf 13060772241828601151522) (lf 123154966773776)) (node (lf 120958896783500) (lf 1035945575395639430) (lf 13503584176538449985582) (lf 1597547)) (node (lf 97318121824393) (lf 53331750412305) (lf 68727664771132) (lf 97318121824393))) (node (node (lf 9463472261) (lf 1532083) (lf 69825498701915) (lf 3309875)) (node (lf 936845489248239752) (lf 8523341883) (lf 128108608413863) (lf 14362001443)) (node (lf 319523) (lf 1925325) (lf 17248886961) (lf 123159664394326)) (node (lf 1532077) (lf 6107603027) (lf 141304358985919) (lf 1532077))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 15101321423) (lf 3293521)) (node (lf 12147925139) (lf 4161142816) (lf 16712016103) (lf 11274838056)) (node (lf 11342749829) (lf 15906513101) (lf 2056371) (lf 138553901154406)) (node (lf 11879686285) (lf 51682885648454) (lf 17249018081) (lf 11879686285))) (node (node (lf 11342520455) (lf 16711622837) (lf 53332622934048) (lf 3211631)) (node (lf 14497022088) (lf 112163408068740) (lf 1941613) (lf 126455917625396)) (node (lf 127004935774343) (lf 7449731087) (lf 8523833435) (lf 127004935774343)) (node (lf 11879702695) (lf 8255152219) (lf 3162391) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 12839492374438441861196) (lf 3227943)) (node (lf 927837190414786694) (lf 8389107765) (lf 127558517031076) (lf 136349106503696)) (node (lf 14966546575) (lf 5436383241) (lf 17114718415) (lf 16912449603)) (node (lf 6789194545579406164104) (lf 6510223377) (lf 1153060609606910140) (lf 6789194545579406164104))) (node (node (lf 11074117765) (lf 33538661834773) (lf 69825364451415) (lf 3227973)) (node (lf 3422740499) (lf 17114325179) (lf 1071984270166999206) (lf 15435874339)) (node (lf 1368227) (lf 1794243) (lf 1153052362329948336) (lf 136353804124246)) (node (lf 1532067) (lf 14698602707) (lf 1153061709118423230) (lf 1532067))) (node (node (lf 11208351879) (lf 104465954128038) (lf 17114587355) (lf 3211615)) (node (lf 12147925125) (lf 581699) (lf 1908905) (lf 123156577386536)) (node (lf 12148056197) (lf 13758931085) (lf 137454121795762) (lf 16912449643)) (node (lf 15906218149) (lf 999917878962176198) (lf 3195139) (lf 15906218149))) (node (node (lf 756683911430455428) (lf 8254890043) (lf 123710025179345) (lf 3252619)) (node (lf 155037179789339) (lf 5302181895) (lf 1941677) (lf 138550545711156)) (node (lf 8486285992611741450374) (lf 16040730831) (lf 16980599003) (lf 8486285992611741450374)) (node (lf 11745419407) (lf 14967087323) (lf 3293463) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 797232803100295312) (lf 16980353243) (lf 3162411)) (node (lf 44533509398537) (lf 139100906021045) (lf 61029942616135) (lf 11275624488)) (node (lf 14899429518) (lf 57179973910536) (lf 9372022478413690945710) (lf 14362001492)) (node (lf 8560118009301034123400) (lf 14027448465) (lf 2089087) (lf 8560118009301034123400))) (node (node (lf 13221798021) (lf 32988906012692) (lf 12913288357382577635406) (lf 3162443)) (node (lf 14161240211) (lf 2089151) (lf 1908841) (lf 1925283)) (node (lf 29140078370853) (lf 5436448837) (lf 1007699) (lf 15033262176)) (node (lf 3288703013) (lf 51132995624981) (lf 17249067261) (lf 3288703013))) (node (node (lf 1122313) (lf 12752142502) (lf 17114587343) (lf 3162467)) (node (lf 12416360585) (lf 1630403) (lf 893035) (lf 136350717116456)) (node (lf 56628003282983) (lf 1695823) (lf 140754200363224) (lf 138555109113976)) (node (lf 1433647) (lf 122060220809414) (lf 3260675) (lf 1433647))) (node (node (lf 11610988677) (lf 12685107355) (lf 141302345474257) (lf 9663963152)) (node (lf 14698373275) (lf 56630687948871) (lf 16980484301) (lf 14362001475)) (node (lf 26940786647049) (lf 13893165199) (lf 16846119099) (lf 26940786647049)) (node (lf 16040452239) (lf 14967070875) (lf 3293467) (lf 16040452239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf3a2b9c4e50ae5 0xa8c128476585f2 0x9620a8c0d902a2 0x15a42d547678452) (w 0x1dae1d683d08ed3 0x1db60e981d50211 0x1dbe2c5853f0785 0xf5a3b8c53f0b55)) (q (w 0xbe41ea43d788b2 0xd5c1a981108ee7 0x7fe0ff80968223 0x16ca3bac553096d) (w 0x13cc2ca47778a9a 0xcea3bdc5770ef3 0xf423bec44f088a 0x15d42ca477f8a8e))) (q (q (w 0x1e0e1d683c48f03 0x1e1606780d70041 0x1e0230cc6710c31 0x13cc37b47878b7a) (w 0x1e2e279872a8f13 0x19023c0c4f30f01 0x15d42cc478d8cf6 0x1e461d683ce8f1f)) (q (w 0x9b6136826f0dbd 0x9623c9c2bf04b9 0x13cc2494795857e 0x1e6622583d88f2f) (w 0x1e6e1e7853f0b4d 0x9b436682710de9 0x1e76114879484db 0x36a3c7c5c10f1d)))) (q (q (q (w 0x13cc2ce479f8be2 0x178e2f185f68f43 0xc9c313865b0c8d 0x5ac12d45f78352) (w 0xdac1b7879a8f47 0x9460a3825086d7 0xdbe0d485e70c51 0x962314c16b04b9)) (q (w 0x19dc2f9479b8462 0x98c13386cc8f4b 0x17cc33b86588f4f 0x17e62f385f88be7) (w 0x72c0dd465981b6 0x1b0c38a80208f53 0x1eae13386da8e2b 0x1eb621384f90b39))) (q (q (w 0x92a3d7c3ad078d 0x5a412e47b1854e 0xade15b81ba8f67 0x14c23dac56f0b55) (w 0x155412d47b789e6 0x1eee2a383c68f73 0x14ea313c6270351 0x96a3dec4fb0432)) (q (w 0x1ec23dfc1370272 0x15a42c747b18452 0xd2c1a784928f83 0x1f0e14b87c0869f) (w 0x1cb2078c0d301e1 0xffc23047c58b86 0x49408e837b07ff 0x1f262bf85568f8f))))) (q (q (q (q (w 0x1f2e193878d0cdd 0x10cc1e747cd8a1a 0x1f4609384708f9f 0x176a3e9c5750b65) (w 0x3431187d58cee 0x1f6617284928faf 0xa7e14f82a50375 0xc9c00687d50c85)) (q (w 0x1f6e277858c8fab 0x342eb85d90f3d 0x1f762a785ba8bb3 0x9323efc2970b19) (w 0xeb43e747e18452 0x3f420f84028fc7 0x1f9627f84948807 0xa8615082a90375))) (q (q (w 0x3022f2c5e70bc9 0x13bc2c545e7845a 0xad40e981ba8fcf 0x8a43b3824d0496) (w 0x1fae11785568fd3 0xf0a3f6c3b70afe 0x8bc0dd47d98fb2 0x1fc62b4858a8fdf)) (q (w 0x1f023f9c26b0ac1 0x4f412047f5881e 0x1fe616f830a8fef 0x1fee29c81d10a61) (w 0x6ea3fec37b0615 0xa5c168457d8afa 0x17742ed800c8fff 0x9042a383c48bb7)))) (q (q (q (w 0x200607d81208bbb 0x19d23e4c3b70f91 0xd1c2c5480386de 0x175433284f0900b) (w 0x962403c3270c7e 0x202609b81730fde 0x1a12124c2290491 0xa142ab480b872e)) (q (w 0x4dc0dd8809045e 0xab42d4480d82e6 0x1f5e3eb81a8901f 0x1f82408c1530491) (w 0xe5c239481384ca 0x205e2a0823e902b 0xc9a311c6230351 0xa740dd46438c86))) (q (q (w 0x14fc2c7429d8546 0x1d8a40dc3c31033 0x125240ec5c30b92 0x1eec120481f89e6) (w 0x208e0e9824a9043 0x166a412c0790225 0x9943b348278a02 0x20ae28084949053)) (q (w 0x1582416c2e5078d 0x17242af482f8b92 0x20ce2a085aa9063 0x3241ac40d0785) (w 0x15f22e9c5d50ba6 0x103c237457d89da 0x20de07e833a8bab 0x200a41cc5750b69)))))) (q (q (q (q (q (w 0x16ac0f6850d055e 0x164c3f548038b4e 0xafc2dd483b8376 0x1f6a41fc42b107b) (w 0x1ec05547db852e 0x8fc2a0858e9083 0x62e0c584949087 0x11c2422c21b0155)) (q (w 0x16bc2c04847872e 0x13b44068259035e 0x11ba2d7c54f0a9a 0x3e4060480d8866) (w 0x212e13585629093 0x16f41d687cf0df1 0xbc437486f70dd6 0x12bc135856307ca))) (q (q (w 0x6ec13e8766909b 0x5cc409824b03a6 0xcd442687850452 0x9ac2b183e50616) (w 0x12bc02d82df026e 0x158a3c2c4af0fe6 0x9ac257884d87ca 0xbc43f1881c909f)) (q (w 0x1c405448518e72 0x2146427885090a7 0x125441583bb1075 0x20ee177803f0022) (w 0x4442ac3bb0aad 0x14040dd8159045e 0x20ec24984970b26 0x8cc09b88510b27)))) (q (q (q (w 0xc2c199832902e6 0x12c4427805b05be 0x20ee257878502da 0xccc41d85930e55) (w 0x4dc427830b0652 0x5cc119805b05be 0x12bc258878502da 0x164e13584af0ac2)) (q (w 0x164c19a884d0615 0x12bc02d82df04d6 0x1e1607c811c8b27 0x1f1c07c825510a9) (w 0xdfc2d782df023e 0xf94185833306f6 0x16c16f826b0ac6 0x160c23184b1095e))) (q (q (w 0xa1c2ab430b8b26 0x17c07342898512 0xc9c3c686568963 0x214a21fc43f0b27) (w 0x9fc15545af80f2 0x1e360fb809684ff 0x1e5241dc20d05a1 0x9ac25982bf0fba)) (q (w 0x16c16f87fd0616 0xc2c1f2884a8617 0x9bc2b1430b895e 0x1f760ab824c84df) (w 0xc2c3fec4af0fe5 0x213613285608617 0x20da427c13d0485 0x1df4092812106fe))))) (q (q (q (q (w 0x173c3a3477d85be 0x125241bc7fd0616 0x212a428c49706aa 0xdcc241485387ce) (w 0x1ff42e1883690ab 0x20de13582588ffb 0x12e242bc08d0159 0x1ec08948598922)) (q (w 0x21761dc83da90b7 0x126242fc4cb0ac1 0x16c12d486185ca 0x21960ea811290c7) (w 0x219e28385090bed 0x12da434c543094d 0x7d40bb486b8922 0x21b62aa87b904b2))) (q (q (w 0x169a437c3110785 0x111c24448718ad2 0xab43b448738736 0x3bc01880ea90eb) (w 0x21de26585628063 0x21e62e784cf0ac9 0xa2a100c08d0401 0x3ec086487b81f6)) (q (w 0x21fe277849890fb 0x1d62440c4f30b2d 0x7c43d448838b2e 0x221602a84b88f53) (w 0xc7a443c0910249 0x1794006488985ca 0x222e22483dc8bcb 0xc7a0e8c1d10931)))) (q (q (q (w 0x5d412d488d80ce 0x224617c83d2911f 0xada449c08d0249 0x7d412d42b7857a) (w 0x6ec0fac2290ece 0x208c12648958af2 0x225e22483d89047 0x56c44cc2ad04b9)) (q (w 0x227614085569137 0xaec12e81f70249 0x228615b8766913f 0x1fa2451c3a7015d) (w 0x15c05347e983ea 0x13542b048a580a6 0x22a624884b4914f 0x15f2455c5690b51))) (q (q (w 0x22b62dc85b70a32 0x1654457c54b0931 0x6ec15c85b69163 0xe140ff48b38afa) (w 0x1e3602b878c83ff 0x147a2c0c4ed0b01 0xb7c186451f89d2 0xeee17083ba861b)) (q (w 0x5da177c2dd05dd 0xb7c1874177826e 0x56609a8158861f 0x1ea245ac2630f39) (w 0x137c27847a9826a 0x596097816489e3 0x89a0b3c12f02cd 0xb5417542278262))))))) (q (q (q (q (q (q (w 0xc0e16b830285d7 0x1432287c4e10a1d 0x138c247450d89c2 0x50e0968142891f) (w 0xdaa0a2c12d0289 0x1384433436b8872 0x17862f0800c90cf 0x322ebc5d70019)) (q (w 0x187c0d4400d8bbe 0x187e31081a88bbf 0x89a0d4c6250351 0x18bc11346218c5a) (w 0x189631f8326844f 0xc9a316c641064d 0x191c193462f8c8a 0xc9e32483268c7f))) (q (q (w 0x123a320c661091d 0x197c24746458cc6 0x15ce33e8572891f 0x177a2f7c6790bdd) (w 0x19e431245df8cf2 0x123e33c848e8c4b 0x199a323c67b0ca5 0x19ec2eb46498cf6)) (q (w 0x187e33d861e8baf 0x1832316c67b0c59 0x19dc30b460d8cee 0x18de33b86368c2f) (w 0x190231ec6770c79 0x19c430746418cee 0x36338800c8c1f 0x18ba0d4c6710351)))) (q (q (q (w 0x196c2f4462f8ce2 0x17fe32d85fe8bd3 0x18e2303c65b0c0d 0x196c32746398cb6) (w 0x178632d85e08c9f 0x184a31fc65b0c7d 0x18d430046138c6a 0x187631a861c8c03)) (q (w 0x82304c6350c11 0xcc401046358e22 0xb8617080208663 0x8216ec2dd0041) (w 0x1c3c01046538d4e 0xb4e16980208cb7 0x8216fc2df0041 0xcac01042e385c6))) (q (q (w 0xcde19b80208657 0x8232fc6d10041 0x1c6401046618dfa 0x199e38e80208cc7) (w 0x82338c7010041 0x1c1401046778e12 0x19ee37380208cf3 0xcea010c6890041)) (q (w 0x5419d401f803e 0x6e00d833a802b 0x194a19dc6bf0c69 0x1af432d46358256) (w 0xb4e35482d28ca7 0x1912171c13b05c5 0x4cc24746458266 0x19060998640891f))))) (q (q (q (q (w 0x198232dc69f0cbd 0x1b1c331465f8d5a 0x198e36586668cc3 0x19da333c6b10ce1) (w 0x1ad433c46718d72 0x19e6351867a8cef 0x972010c6810041 0x88c3eb467b9012)) (q (w 0x8fc0a0867d844a 0x7c38a46818486 0x1a263aa80150036 0x14c2353c16d0971) (w 0x962368c4f50742 0xbe437746e7856e 0x1c0628885328dfb 0x1206226839b0901))) (q (q (w 0x1444382c16d096d 0x1c3e26b84910e13 0x1c461d883af0fa9 0x1f5a38cc7bb047d) (w 0x16da38ec15f02c2 0x10bc3da47bb8aea 0x1f562a683da8f6b 0x60a115c22b10f5)) (q (w 0x100a3ebc12f025a 0x100e2bb8455076e 0x3e411683b90181 0x101c193422d81a2) (w 0x22de06183c69013 0x11ba45cc4070785 0x1eea45dc407085e 0x15e42cc48bd88ba)))) (q (q (q (w 0x230621585aa917f 0x1d7400a801b0cc5 0x231620283c49187 0x137c272858d0ead) (w 0x2326272858a918f 0x16a2465c56d0b1d 0xf0a466c1e303ca 0x16b2467c2d905aa)) (q (w 0x192a468c1e303ca 0xaec100464b8c4a 0x234e2df87d28403 0x1eea46ac2bf0f75) (w 0x137c46448d78b7e 0x4bc09681849193 0x7060e0859091b3 0x129a46dc2911195))) (q (q (w 0xdb425148dd809a 0x237602588dc91bf 0x14e2470c45d0ec5 0x13842d345398a22) (w 0x15c42d548e389ca 0x16fc45e48e5855e 0x11c41b285a6917b 0xabc16648e7886a)) (q (w 0x23ae01f82dc91d3 0x16ea0e0c1c30381 0xab42d548ed8a22 0x23ae09a88ea91df) (w 0x2aa478c5710b51 0xe1a479c08f073e 0x23c1cf8513060a 0x56c12f48f588b6)))))) (q (q (q (q (q (w 0xcfc1a1876e91ef 0x1dbe0e48806867f 0x12da47cc56b0b1d 0xa4447448fb8a22) (w 0x814104862691d3 0x23fe15882ce91fb 0x240628a8173096d 0x7c00a801b0ccd)) (q (w 0x18c415949038e6a 0x241e47285f6920b 0x1a22484c5790b35 0xeac1e1490b8aee) (w 0x243e1568770921b 0x61a488c2e50635 0xb04456491382ba 0x10d4217863e922b))) (q (q (w 0x10d42178642922f 0x22e61d788b89233 0x230e3ae801f1185 0x11ca48dc37d0b75) (w 0x16cc3ae4395872a 0xf7a48ec4e909da 0xc241ed491f85e2 0x248e1dc82e09243)) (q (w 0x2aa492c07d0225 0x16d2493c215011a 0x29a494c5190582 0xd9c238492b8112) (w 0x237a496c38b0632 0x233c37d48df85ea 0x24c622e85ba925f 0xd861b283610945)))) (q (q (q (w 0x24ce16b82d50631 0x1c2249ac16904ad 0x1ff425b470989a2 0x13c23fec59f096a) (w 0x24e62ef89378cca 0x165249dc4f30b35 0x3e432d493d8b9a 0x250602a830c927f)) (q (w 0x250e1ec83db088e 0x22123ccc3e30f31 0x13d424d488580a6 0x251e3dc83da928b) (w 0xf6c1ec837b0619 0x1c432d49498772 0x253603580ee9297 0x16ea4a7c4c10db1))) (q (q (w 0x1d920ffc54f03fe 0x9740ad886990d2 0x13043b48951855a 0x34c32d495385f2) (w 0xc2c25b4955819a 0xaec41b430b896a 0x2566248849492af 0x229a4adc2f90fc5)) (q (w 0xeb43b2495d8b86 0x34c03880e692bf 0x132c248849292c3 0x229e2e488a692c7) (w 0xc721b5c36b06e1 0x7bc0bb437185f2 0x259e151881092cb 0x25a614c81c105a1))))) (q (q (q (q (w 0xfc61f683f10789 0x155a4b5c2ad1155 0x15a42a4496d8922 0x3c603980f092df) (w 0x121a4b8c40f119d 0x25d62e68973874e 0x16ca04ac0950249 0xb5c3e749778a22)) (q (w 0xe9400a497985b2 0x1e405380af011e 0x1c34106868700e2 0x111c42a497b8406) (w 0xb6416b83d290ab 0x145c22685b892fb 0x7c00a82d292ff 0xc6a4c1c39b1303))) (q (q (w 0xde4092498580be 0xc6a4c3c48906f3 0x262616a82d7098e 0x5624c5c6cf00be) (w 0xe844c1498d83ae 0x263e22780949307 0x264628b845f0b71 0x15224c9c60d0285)) (q (w 0xbc07449958ace 0xf6a017c0d30226 0x39a4cbc3d906f6 0x55c020499980ea) (w 0x267610682ce9337 0x1bfa4c1c70d1305 0x108c242499f8896 0x268e18383dc9343)))) (q (q (q (w 0x157a4d2c7ad05dd 0x1c5a4d3c3e10b9e 0xbbc24b49a992e2 0x26b612284949357) (w 0xb5416c88b701d1 0x26be4c486ce916f 0x26c627984050b29 0xe841cd801b1305)) (q (w 0x13cc2ca848b0aee 0x26024c1c70d0b9a 0x268a4c0c70d0036 0xb5c18d49b3888e) (w 0xf3c4cf49b585aa 0x267e16c82d70856 0x26de16d82d912dd 0xf624dcc4230905))) (q (q (w 0xa5c11e49bb876e 0xe9403e80ae937b 0x270628d8532937f 0x270e037807305a5) (w 0xf624e2c40f0785 0x97a4e3c3b708aa 0x13cc4d449c9855a 0x97411787a89353)) (q (w 0x99c0ce819f04b6 0x131c38386cf02da 0x1bea4e5c70d0982 0x99c4d749cd916e) (w 0x273e118825a935f 0x1c1c367816d1386 0x26d44e1c4c1098e 0x212c38989cd00be)))))))) (q (q (q (q (q (q (q (w 0x1c4c4e6805f135e 0x263424949af9096 0x99c4c5498d892e 0x262e4e6826b0e26) (w 0x3ba4e6c0c30fed 0x12fc4da89d180be 0x17c45b49af935e 0xafc12f48b79312)) (q (w 0x262e4c589ae9313 0xc8c21e85f301b5 0xf3c192800b0012 0xb6416b832387a6) (w 0x1c0c1f186ff0b3e 0x1e5c38b45f39316 0x132424886fb12e2 0x25e437f45f38be6))) (q (q (w 0x262c1f383e50e06 0x1bea4bcc5f30e36 0x30c07349a99352 0x26d402f83c713a7) (w 0x272a4eac2d505b2 0x1bec4ea89c39386 0x9fa4bcc9790e26 0x105c089810b0b06)) (q (w 0x24bc2f884050c8e 0xb5c3e783d301b6 0xc84005800905b2 0x26a43814647864a) (w 0xdc32386ff07c6 0x38c131826702b2 0x125c24981d712f2 0x17cc38d84911316)))) (q (q (q (w 0x17343d045f38992 0x11ac38b87030c8f 0xb2c167828d052e 0x88412f4979880a) (w 0xab42d085491353 0x1b922d0c2db05b2 0x25e6073897904c6 0x59403485e90c35)) (q (w 0x24002817d013e 0x56c0f485a112f2 0x129c25189330186 0x26d402f892f078e) (w 0xb6c16a82d905ae 0xc8c37f40058982 0xb5c23183e300d3 0x16fc2ca409f85b2))) (q (q (w 0x1c5c191c57509e6 0x27c38145a192e2 0x1c6c49784050b42 0x124a002c6fb000a) (w 0x154c2db85bb0a42 0x10ac15f87950a9e 0xb5c3e783cf0e36 0x144c5409f85b2)) (q (w 0x27a2d0c5f30e0e 0xf9438186ff09aa 0x1684389826b07ce 0x5b412d409f9316) (w 0x14c02a89468b43 0x17ce25f89c28bd3 0x1c5a46bc2bf11ad 0xf9c3818971114e))))) (q (q (q (q (w 0x20ba497c6fb135e 0x13544254947899e 0x1bea4d7c3e512f3 0x24bc38985f313aa) (w 0x1bfc06d897c8be7 0x2c004898307c6 0xb6416a83c3080a 0x105c32885ef0df6)) (q (w 0xf0c19283210e2e 0x1bec16c82d50e06 0xedc1a589808017 0x112444b88550906) (w 0x1a404f83e31116 0xf0c20282d70e36 0x1c0c37d82d905aa 0xc9630b816680d3))) (q (q (w 0xab400589a9136d 0x60c4bd82d28bdf 0x3e42f7815b00ae 0x267c090812501fa) (w 0x8e413386cf055a 0x1c0c1e3800b136e 0x17cc13186e505aa 0x24e22f7c2d90df6)) (q (w 0x17bc16582050412 0x26dc2b482230b1a 0x1b3c190870b0d4a 0x1b94005829704ce) (w 0x2e03485f304c6 0xfc034c1d502b1 0x132414684950226 0x13cc38382d10922)))) (q (q (q (w 0x262c499800508d6 0xf1c0618267013e 0x98c16a83c3080a 0x1c4c37d89710e2e) (w 0x2c16c85f304d6 0xe40ac849485b3 0x2bc24884c900f6 0x24cc00283890e0e)) (q (w 0x13cc101809f01ca 0x83434389710e2e 0x1c4c13386cf05b2 0x98c37d800b04d6) (w 0x9ac38988b70be6 0x1bec2f982670d9e 0x99c38986cf098e 0x186a002c5f304d6))) (q (q (w 0x1252005c3990c9e 0x5343f0409f89ee 0x132425a42d984c2 0x5400f865e8643) (w 0x8aa2f7c7270036 0x15f414e822b8572 0x17ce10d82150376 0xf741ec83091245)) (q (w 0x334069865e8c9f 0x108c03e810a8d0f 0x1bee1d683d28d4b 0x74c37fc03f02b1) (w 0x152c24a870b8926 0x172427987a10b2a 0x129c0f481648e2f 0x1244353488b8946)))))) (q (q (q (q (q (w 0x6ec1508908912f 0x31406385e4916f 0x248e207881a9213 0x6ea497c2b71071) (w 0x16540ed893384fa 0x19f411f45998b32 0x25ee14d858e8cfb 0x17624bec3e901d5)) (q (w 0x8fc1218225005a 0xf8c1ee45d98782 0x225e26688969303 0x16341a481c71271) (w 0x71c2c849398b1e 0xaaa4c1c29b047a 0x129a0d9c1ab0366 0x4c44de498b85f2))) (q (q (w 0xeb42a4499f825a 0x26d61f286af0d56 0x3aa4cfc99f0d41 0x15a44da89b784d6) (w 0x1b124dac1330262 0x26d606189b50b92 0x270e33f80750d39 0x1b264da85c30d91)) (q (w 0x262a4dac2e50935 0x1fa24e5c133025e 0x98c35d812b01aa 0x275620287c08257) (w 0x25ba4ebc4491301 0x5cc43549d9875a 0x1ede2e687b690d7 0x1ada4edc3a70159)))) (q (q (q (w 0x7c31a49dd9396 0x15824efc0150036 0x54c41549e189b2 0x20e6288883893c7) (w 0xbba4f2c3470631 0x15341ef49e786aa 0x132c4ee49e98b76 0x17142b049dd897e)) (q (w 0x15a421985a68b8b 0x27b6207878293d7 0x11b24f7c4f10b19 0xdf43fc49f18622) (w 0x39a4fac4b713e7 0x8c431a49f780de 0x27dc073825b00e6 0xf2c18789f982da))) (q (q (w 0x225c35b430f93ee 0x272e26089ca93f7 0x267a4fec4c70309 0x27d4353499f8256) (w 0x1cc0a481a093ff 0x280e0a781a09403 0x95a3fec5110ff9 0x9a42b14a05845e)) (q (w 0x281e2e687788ac7 0x159c4cf86c5084a 0xeb409981310a92 0x272c18789fa9413) (w 0x17c4fe430f8d82 0x39c096812f1397 0x1b0418789fb8d3a 0xf0c202893a861f))))) (q (q (q (q (w 0x3a24fec2e51277 0x272c1e58a0b87d2 0x1b04504812d025e 0xc3e18782670d3a) (w 0x1a8409681310481 0xc3c06189cb8256 0x278613489e0861f 0xc3c4ee87f3061d)) (q (w 0x4c4364824093bb 0x1b2609586a1025a 0x21ea187c30f13ba 0xc3c355487b845e) (w 0x27762e1885e861f 0xc32267c4cf0ff9 0x157a3fec37b02da 0x28261f2855f89aa))) (q (q (w 0x1b26364830f0d5e 0x277a362c99f0d89 0x73410f46bb8d76 0x277e01f82ee933f) (w 0x167424a8493084e 0x14ea506c8810a96 0x1222507c4f90742 0x99c0734a11874e)) (q (w 0xefc4ca859a9427 0x4ce0998131080a 0x100c047807d0d75 0x11cc1c480ad015e) (w 0x19c10182c90cfe 0x39434e88d90306 0x4cc09786b304ce 0x4c4096823d051a)))) (q (q (q (w 0x4ac35089cb09e6 0xc3c35786ab07c6 0x19fc4cc89fa825f 0x1b243608473072e) (w 0x39c3eb89c2877f 0x4bc1df82c9024e 0xa3409980c30d66 0x13cc098812d047a)) (q (w 0xf8c09586a11396 0x4be18786af0d56 0x1adc34e826713f1 0x30c09784c1098e) (w 0x1b1436486c11396 0xf643fe825a825f 0x18d41dc885d0462 0x99c07685e900e6))) (q (q (w 0x30c097830f0d5e 0x4bc07440ed9396 0x90406188d900be 0x1a8409880ed0d3a) (w 0x1a74263812d0256 0x3b636486c101da 0x1912095c2db0c81 0xb6c247412d85b6)) (q (w 0x4c62df8838825f 0x27da099c5c70901 0x5c4a442db84ce 0xefe26a8716861f) (w 0x1d9219fc413067d 0x20241e144818866 0xe2c03187111212 0x31c18c831b0722))))))) (q (q (q (q (q (q (w 0x1034193448f81da 0xe443884635880e 0x10ac31a83c308da 0xbd417e83df1212) (w 0x3b4063848f05e2 0x1916263894e8c83 0x25ca33fc5c10fa5 0x9a42b0469d8b8e)) (q (w 0x17242798a0c8d43 0x1abe1a989de8d57 0x1672359c2f90945 0xf12152c4fb054a) (w 0x11c0b246b78a86 0x1bdc45a876282cb 0x1bc0b5819c8d77 0x18b432b843c8d83))) (q (q (w 0x1b2638d875b0d8b 0xf0a38bc3b707bd 0x3223e9c413100a 0x1f5e07685d30bd6) (w 0x3aa3fec1bf0289 0x7c0104805819e 0x202634a801b002a 0x121a41cc4250b35)) (q (w 0x163a42ec3a10846 0x76449948d98532 0x47c085810d03f6 0x1541ee41d98242) (w 0xe8c1ce801483f7 0xe8e2e088d4873b 0xf76238834108dd 0x219a2e0c0ed1005)))) (q (q (q (w 0x3b4340480381da 0x1c76076871c8d03 0x322e9c0ed0ba5 0x3b42eb400d81da) (w 0x1c4607687108baf 0x176a2f2c0ed0bc9 0x3b42f045db81da 0x189e07686268bc3)) (q (w 0x188a1b7c0ed06dd 0x3b42ef462381da 0x187e076861e8bbf 0x241a0d4c0ed0351) (w 0x3b42fb486781da 0x23f607688fc8bef 0x19f22ecc0ed0bb1 0x3b449c467d81da))) (q (q (w 0x3b60768908920f 0x67a2b1c4d90ac5 0x1c7a484c06f02d6 0x17244f0493387ca) (w 0x33406987149273 0x25ce3178654929f 0x129a4cac5e10c4d 0x133425b49c385fa)) (q (w 0x1a624e5c49102da 0x147c29a49f9872e 0x96c0b481ba8a3f 0x14d24fdc54f0af2) (w 0x16b2506c1d70396 0x1bc0774a158866 0x19da078c0f10e2a 0x1d0400f80150036))))) (q (q (q (q (w 0x28662f28326942f 0xa5c15789070479 0xf62483c53d0a8a 0xcc0cc4a1b8772) (w 0x153c2ca4a1d833e 0x7740ed81128b2b 0x288613181f4943f 0x1052511c1fb01d1)) (q (w 0x12a220ac6250ca2 0x4ac17d81630a12 0x17dc193864301da 0x10e417983ce82c7) (w 0x1e7e2eb879e944b 0x922482c1a91209 0x2cc3eb424984c2 0x10c42168642944f))) (q (q (w 0x28ae0f2850c9453 0x9643f7c1690fdd 0x1b9a516c26904ba 0x1f723f7c25d0fde) (w 0x523eec0d704c6 0xb9c50c491d923a 0x28c61778498945f 0x165a519c16d0979)) (q (w 0x125251ac4e709da 0x139c197849313be 0x16743ac4a3789d6 0x16762738405081e) (w 0x1fe251cc4330ed1 0x132425b4a3b80aa 0x12dc02d84b4947b 0x290627584e9147f)))) (q (q (q (w 0x13a40ba88630979 0x2f419d44bd89d6 0x291609586429487 0x72414988030b51) (w 0x1d643e085690b16 0x1c341e182e7146a 0x292626a8754948f 0x62418f813d10c1)) (q (w 0x44a430c4eb09ce 0xa4c3134a4b8852 0x13a42768930949b 0x294601e82ee949f) (w 0x294e24a86ff0925 0x295627584e70362 0x152252bc0c50e4d 0x34c0734a598256))) (q (q (w 0x1e6e3cd833a94b7 0x297606780d70675 0x49252fc0590249 0x3540734a6180ae) (w 0x173c1d3853094c7 0x139c274830b0e82 0x112c3fc4a6589d6 0xa5c2c784050906)) (q (w 0x87c1d383350de6 0x299e2b481b50362 0x13ac27683ab0aad 0xcd41e587f894d3) (w 0x1d641318a6694d7 0x14c42e3875d0b9a 0x6c410f84e7074e 0x299e27481b51482)))))) (q (q (q (q (q (w 0x299c26389d1030d 0x80c27584b702b6 0x29943aa84e90dba 0x27460da81b1043e) (w 0x299e27484eb0969 0x290453583e30e69 0x26d24e8ca6713a2 0x98c1264a6b89ce)) (q (w 0x31406186f30452 0xc9c38885e5078e 0xc641c888b90716 0x19409e872714d6) (w 0x131c0c3818300c6 0x80c178870d09ba 0x1d544e887410dba 0x56c0d8821f14ca))) (q (q (w 0x13a427584b7036a 0x13a4276883e93a3 0xf405d82de907f 0x13244e88a668177) (w 0x13ac274870493a3 0xa5c41c87588e0b 0x1ee41ec4a658de6 0x274427489ca94cf)) (q (w 0x13ac2748a3293a3 0x49c10e86949467 0x99c12e4a6d8e82 0x1bc402833a94df) (w 0x29c614b82ca900b 0xafc5374a73855a 0x29de114825a94eb 0x29e6147829506dd)))) (q (q (q (w 0x1cd253dc7710ec9 0x1d2c1f2872712b6 0x50411e4a7d93a2 0x21a617c886894ff) (w 0xafc27484ed0b69 0x2a0e066833a9503 0x2a02542c0cd1331 0x162a543ca370a5e)) (q (w 0x16ea544c56b0816 0x135451b4a8b88a2 0x2a3e3dc83de951b 0x96a548c4d70db9) (w 0x1bcc549c22904c6 0x13b44408759052e 0xb2c1468a370a5e 0xa5c4414a958406))) (q (q (w 0x220e27384ed051a 0x25061ed894101d1 0x126417286410e4d 0x220c11e823f027a) (w 0x8a437987990e82 0xab412f82210aaa 0x137436e852f152a 0x12fc38684eb09ce)) (q (w 0x19064e8874b146e 0x13b41148a6514d9 0xb2c12d828d09ce 0x19040ca8899059e) (w 0x1c9a0caca370406 0x22ac21b88030fa6 0x15a43b482990522 0xb2c1468a350eb2))))) (q (q (q (q (w 0x1c34534825f055a 0x14bc4e8874b0406 0x1d7451b81950e6a 0x3143cf4641950e) (w 0x1694059877294cb 0x5ec03184a90bb6 0x126417282f90636 0x4fc15782b10c46)) (q (w 0x8fc165813d0282 0x8a43798883047a 0x139c26e86dd0a5e 0x12fc101870d09d6) (w 0x1d744e8874b146e 0x8840ca8735150e 0x65651b84d70c82 0xf7a297c05b07b5))) (q (q (w 0x6440c5464188ba 0x62e0ca84eb09ce 0x28c2441c05b0619 0x5dc0c1800f027a) (w 0xcbc0da81910dba 0x56c10184eb09ce 0x27443a584c1032a 0x28c609e823c8323)) (q (w 0x29240c8c191146d 0x1d0453e894c9493 0x87c2e185cf0eba 0x62c0d8826b02ee) (w 0x1d544e88195036a 0x292413585610322 0x16320c5c1910eaa 0x10cc23641918ad2)))) (q (q (q (w 0x87e018864e832b 0xc324a6c28d0595 0x4f424c49d180b2 0x254e21989529493) (w 0x8f2536c0890675 0x1c143a54a7d8446 0x2a1e2ef86648e0b 0xd240e184f1119a)) (q (w 0x13743e0858d05a2 0x129a54ac8e90ad2 0x178447e4a978e3a 0x2a6e47e82d09533) (w 0x11ca325c64b0731 0x2a761c8831f068a 0x23c251bc4d7146d 0xa9c41c4a9f855e))) (q (q (w 0x2a2a41cc4e709da 0x1d7427484ed057e 0x15ac1f6858a9517 0x15b4149858c9543) (w 0x1d2c1788a329547 0x2a9613087669467 0x972553c0250bb5 0x2a043ae4aa982da)) (q (w 0x18bc32a84169503 0x9ea555c4390cab 0x17f42b8822301ea 0x1c3426e862f0bee) (w 0x9ee1a2865481eb 0x17f6219883f0eb9 0x1262317c40d08e5 0xb6241fc4eb09ce))))))))) (q (q (q (q (q (q (q (q (w 0xd9c18c4aad8186 0xabc3134aaf86c6 0x1e340924ab18562 0x20e641c87589567) (w 0x1d9a55ac2630ecd 0x28aa55bc263055a 0x1c9c0c387d30f96 0x29740ad80e700be)) (q (w 0x127425e8a6904b6 0x8a4131870d09ba 0x5dc0298a62897b 0x12f412d8a63836a) (w 0x12f611482630dba 0x96c0b58a5d05b1 0x16a41148263097a 0x1da421b84390ad2))) (q (q (w 0x298a25ec839156e 0x87c0778031100a 0x1cd41f1825b0896 0x1afc1318229097a) (w 0x12f61d687d2843f 0x3bc01881fb0675 0xc7417c874a83f7 0xe9c34a80670992)) (q (w 0x173429985370712 0x1afe0c584e709d2 0x14ca402c2ef107d 0x13a42e686bf1522) (w 0x1d043ac818b09ce 0x112c52f89808d7f 0x19c4304839855a 0x250a52ec6dd041a)))) (q (q (q (w 0xc407585e91486 0x99c26883e301de 0xe241d3869514ba 0x13a42e685330a6e) (w 0x1afc39a818b09ce 0x44a35fc7410eb2 0x4fc5584943810e 0x83403382cb0312)) (q (w 0x276c03c8a6c9487 0x18fc07c8a430d2a 0x102c512810d0226 0x3940718727075a) (w 0x10140c5870d09ba 0x15a42c687c10692 0x276e10f86f3052e 0xb2c15688f7030d))) (q (q (w 0x1da41638a9494bb 0x1a541d384830856 0x3a402f8a5d041a 0x101419d8231019a) (w 0x87c37982970f82 0x4fc3404a5d8dba 0x298e38684dd0486 0x30c074806b1285)) (q (w 0x6c416582b114c6 0x250e0218405065e 0x30c531c06b01d1 0x233410686810d2a) (w 0x297402189430412 0x1f042b4870d09ba 0x276c10f86f3052e 0x276c01782670dba))))) (q (q (q (q (w 0x1f0420282670dba 0x250e10f86f3052e 0x290c09488e91535 0x2894193863f0c12) (w 0x137439383ad0816 0x16343e083490e1a 0x1bcc35f82970ad2 0x276e36e8741043e)) (q (w 0x29bc3a5815b1315 0xab415889071552 0x26c1b8490789ba 0x79428681290142) (w 0x241c2d482cd0596 0xc9c31f86090ce6 0x1c9c1d6840b144a 0x1f041a4870d09ba))) (q (q (w 0xa5c4a185690b1a 0x6e42c182ab0de6 0x1d0435f821f0362 0x834165409b93b6) (w 0x20e434a86dd0143 0x7ec19d83a704ce 0xbc2258a1b0906 0xaac04d873507c6)) (q (w 0x10140d881b90b06 0x87c37982970f82 0xc9a04dc6bf0e82 0x26c54541fb86d2) (w 0x131c3aa409b8e82 0x1d5210fc09b151a 0x1c1404d8a8d0982 0x26c25f821f0dba)))) (q (q (q (w 0xbc4190874a8137 0x87e3b887cf0eca 0x13ac2748ab5055a 0xc8604d875d0866) (w 0x29521b8c2ad14f5 0x1e405786bf8a5a 0x3e4044833b00e2 0x26c0c581270d2a)) (q (w 0x1c9c45d85f68e0b 0x1c3426e82950e83 0x1d942e048398136 0x8242fb856f0766) (w 0xf741c5883905a2 0x494090870508e2 0x1c3426e82ad0562 0xce419a846308c2))) (q (q (w 0x26c21988e50796 0x1d7419086f30dba 0x13ac274821e8e0b 0x11b210fc09b0866) (w 0x1c1429b83891362 0x139c27484ed043e 0x26c3ae84330316 0x1f042ce8726843f)) (q (w 0x1d6415585d1052e 0x118c0dc81b1043e 0xc84379809b0eba 0x14f425241b9951a) (w 0x56c434874a843f 0xc861338a6f1552 0x1dc43e787651465 0x26c2198321055a)))))) (q (q (q (q (q (w 0xc720dcc75d0372 0x29fc3cf432180ce 0x21a40b08547076a 0x17f438687650ee6) (w 0x29043fc45d18136 0x17443a584c9096a 0x1b742df8759052e 0x1bcc2cf8a8109d6)) (q (w 0xf2c19a84e9116a 0x56c53a45d18372 0x1744384874b10d2 0x26c0dc85fd09d6) (w 0x13ae0398a5a8373 0x3ba2e8c4110729 0x264c31145fd87d2 0x1c4116833a8e0b))) (q (q (w 0x354073869500a6 0x1d62384c09b024e 0x1c2416647738f62 0x98c3b3825b055a) (w 0x20e60dc87350452 0x8f40c1822111ed 0x137452b871c920f 0x176a38ec74b0e1a)) (q (w 0x250e386806314ae 0x11c41c586350e4d 0x250c0c382c708de 0x188c1b7870d0e3a) (w 0x20e4379809b11ca 0x270a38ec4dd0562 0x1a042a2898b82c2 0x13243a5871d047e)))) (q (q (q (w 0x13740a0813f14aa 0x1b7441c86f30e1a 0x1d0238ec75d0562 0xb1c10488e707ba) (w 0x1c7411e89070a82 0x13743ae88e50562 0x1bcc04d82ad0e1a 0x13b449886dd1072)) (q (w 0xab40dc873509d2 0x1cc26b81a08e3b 0x5ac11e833b027a 0x96412e82210462) (w 0x1bcc0c5871d04ce 0x295238ec2ad1072 0xe4444447418992 0x1ed42838867107e))) (q (q (w 0x26c38684dd0b5a 0x4f40bf87410e96 0x1d063ae8833047a 0x8240dc8735149e) (w 0x1bcc38e82cb040a 0x1d0241fc6dd1072 0x824102883f057e 0x1c7441c86f30596)) (q (w 0x8843d147418dba 0x30c069823f0676 0x49c34a8999150a 0x20fe133809b059a) (w 0x20e4379871d0e82 0x1d06207858e8e3b 0x11bc20780d50ee5 0x98c393825b0e12))))) (q (q (q (q (w 0x1cd4379809b0452 0x1ed440147738372 0x13243ae874b0b5a 0x11b416283910b7e) (w 0x28d42cd840508de 0x1c3427384ed14aa 0xa54119809b051a 0x1c7414b8759051e)) (q (w 0x8843fb471d8ee6 0x5ac3d181970eb3 0xcec037818b04ce 0x1e8e06180d3019a) (w 0xee43fbc2311091 0x2422444c33b1073 0x99c0c5888909ae 0x222403980e69113))) (q (q (w 0x6e439a87a304ce 0x92a38ec71d0ee6 0x1c24166828d01aa 0x98c3b3825b055a) (w 0x1c260dc87350452 0x250c38c47738de6 0x10431182e510c2 0xb1c483813d027e)) (q (w 0xe2423982c510c3 0x1e408980af080a 0x25c011807101a6 0x137419a81b50676) (w 0x3e415882af0316 0x16ec3ae81250242 0x13a4276842b055a 0xf7a444c09b0e3a)))) (q (q (q (w 0x298452f825f0aaa 0x1c740dc87350856 0xb4410485f69263 0x1c3426e8467081a) (w 0x11ca4a1c09b0e3a 0x2bc1c4894310c2 0x1c40698079051a 0xcec04b88890046)) (q (w 0x48409280f91262 0x10bc21a82af0562 0x13b415685bb0eba 0x137419a81b509d2) (w 0x26c38e842b0316 0x6d60698a828047 0x1c405786bf0b2d 0x62c27384ed00f2))) (q (q (w 0x1cd40da88390676 0x49c4ce44e78372 0x1e42738a4a89d3 0xcbc0da88390676) (w 0x1cd404d84630672 0x167452344e78372 0xb9c53587110a5a 0xc7418c874b00ca)) (q (w 0x94c02e82f10612 0x1d74073842f086a 0x29c15f83890202 0x24c40ac811f015a) (w 0x1ac00780430112 0x1c3426e81b109ce 0x8cc38e842b0316 0x13a434a81b90e6a))))))) (q (q (q (q (q (q (w 0x26c36e87730046 0xb9c06280f480cb 0x10d41d583c3078a 0xc3448e83df085e) (w 0x1e403880af0a5a 0xcbc0da88390676 0x10ac0c58339066a 0x6e439a809b0e3a)) (q (w 0x3c0ac880481eb 0x81452a84c901ea 0xb3416584670412 0x13a434a8065051a) (w 0x1c7419781b10046 0x1dcc119809b0dba 0x101423940238e4e 0x1a540898127072e))) (q (q (w 0x39c0398075010e 0x19604d832f0362 0x20fc15682db0f35 0x39c0328073051a) (w 0x1bcc01182670f46 0x131c36e40238e12 0x28dc54687550046 0x19606385da8047)) (q (w 0xf3c043c04d144d 0x26e00283ad0ed6 0xf4a07ac4510745 0x11437d418b86ce) (w 0x6c60b08301030e 0x10e41e7836910e1 0xafc2e385b8836b 0x6e63b1851108a2)))) (q (q (q (w 0x2ac421c8a2b11e1 0x102c47c43018c46 0x9e613c8226865f 0x6140c481e102cd) (w 0xce60278184866b 0x89a19dc651082d 0x169a1d1c145034a 0x27ba26ec59b0ace)) (q (w 0x17dc33284e78ada 0x1632276c40b0c4a 0x68c0b345978ada 0xcd43fe8145030e) (w 0x1894276833a8b3b 0x139e14884e68677 0x12862b884a10b51 0x16722b9c5730a91))) (q (q (w 0x175c2f086150c22 0x6143fe81868d2b 0x137c27287de8d7f 0x1bb407a86f88dbb) (w 0xda42fb46f38dee 0x1c2616b887111c6 0xc9a386c5e1044d 0x10dc21c8569097a)) (q (w 0x16b41f781fa8e23 0x7ee2f08ab10b56 0x21c43b481ed0e11 0x182c30b859c8e13) (w 0x167238ec6250c86 0xbe438e47278c3a 0x1ec238ec2f3062a 0x1c9a39ac0d504c6))))) (q (q (q (q (w 0x1c9e097812d0c16 0x2dc18a82f90a92 0xf3c02680050f3e 0x1d2c1f7871c8e97) (w 0xf3c0268345000a 0x1c7617483ad0ed6 0xcea3a5c5e301b5 0xcee20585f70522)) (q (w 0x187a3aac2910b2d 0x1854273c64909ce 0x82419d82ff066a 0xb40c4818503c2) (w 0x2862324c345004e 0xf1a3aec2e905e6 0x1dce1d683c50e3a 0x1e6e14682630495))) (q (q (w 0x1d5c2c687a381aa 0x238c3ad85c70f02 0x88426f83c5080a 0x13941d684e30a92) (w 0x1dce3b9873f0de2 0x188a0fdc5e503f5 0x9dc2a44325864a 0x1bc439a875684ef)) (q (w 0x1dcc207871d0f63 0x1c761d683c5078e 0x12e23b9c0231129 0x23bc12c480582ea) (w 0xa40c4483f8ace 0x1d2c47e4861804a 0x13405988610e97 0x1447188e50f3e)))) (q (q (q (w 0xf3c026871d0166 0x1522444c76b075a 0x1e7a44ac4e509c6 0xeb41e788ef809a) (w 0x21a478c0050ed6 0x1dac1e183cf0056 0x21e38e8005075a 0x23e609f82950485)) (q (w 0x90c0c482c31065 0x2476013802d0482 0x14498c0c714c9 0xd1448e81fa9287) (w 0xc9a0fdc3c711f2 0x16b42d583690ade 0x26760e18188923b 0x1344d8c0050f3d))) (q (q (w 0xb0c1b7891c9387 0xda432a49db840a 0x27be2d585ad0ade 0xc5417c8167030d) (w 0x27bc15886230c2e 0x1a5230bc8e513b6 0xbe419a46958056 0x31c3cf49db862a)) (q (w 0x140424c4a19809a 0x31406388f09467 0x282e02f8a0a946b 0x1dac1e7804d0c2d) (w 0xeb41e283c7068a 0x1c2230bc23f11c6 0x8fc30b840b0526 0x50409f88f1044a)))))) (q (q (q (q (q (w 0xf1c1a283cf000a 0x7ea30bc3ad078a 0x185c0fdc241044a 0xf3c026800511c6) (w 0x24c41d683c50ed6 0xeb41e7804d000a 0x17230bc8890ed6 0x9cc2d547098112)) (q (w 0x7a42d645718ae2 0xc5446881871562 0x101c471863f0bee 0x8fc1798571081a) (w 0x50409f88f1044a 0xf141e383cf000a 0x141e281fb075a 0xeb41e7804d11c6))) (q (q (w 0x13400289310ed6 0x22243b583ad079e 0x144445441fb8c2e 0x5043cf46178992) (w 0x622444c04d000a 0x88c4e180270e96 0xf1c02688890482 0x1d2e3b583ad079e)) (q (w 0xb94444c4f30931 0xeb41f78549091a 0xbe40dc874e87df 0xa5c09e83ef0e8a) (w 0x194417986248373 0x6e41f7c345082e 0x29120dcc005052e 0x15ca20bc2f305f2)))) (q (q (q (w 0x15ce17984170c7e 0x89412081b9047d 0xf3c1e283c70e96 0xa5c3ab41b9875a) (w 0x1d6c2e38781118e 0xf1420281b90e7e 0x6e60fd83ad0e3a 0x1946209840b0c85)) (q (w 0x1a523a5c29314f9 0xb4234ac2f9062a 0x2cc50c48f1846e 0xf3c4e1c0051263) (w 0x28de51a81b89433 0xcd410683410015 0x940148861063e 0xbe434a83c30136))) (q (q (w 0x2e00283ad05e6 0x2a4d8c0b31361 0xf3c02681b90166 0x2e51b876b075a) (w 0x16420bdc17b063d 0x22542b941b9868e 0x101c2ec8235051e 0xc44173818908da)) (q (w 0xf3c0268005062a 0xc8c3ab4235875a 0x28de07686350eb6 0x8d41e183c7080a) (w 0xbcc3b5804d000a 0x176211ac3ad079e 0x1418884710592 0x28dc1e34311809a))))) (q (q (q (q (w 0x141d684050622 0xf0a188c2f3009a 0xeb418889f193e2 0x15cc13b823e8623) (w 0xeb420b875d044a 0x18d407683c704ef 0xbcc1d68407081a 0xf3c18882348ae7)) (q (w 0x27c211ac3ad0ed6 0xeb41e78235081e 0x1bda11ac00b03f6 0x2a4c188c6f90646) (w 0x94014818502b6 0x103c20281fb0136 0x2e11a871d0016 0x2e0058235010d))) (q (q (w 0xc82043c4050645 0x1a7424386990712 0xf3404387450b8e 0x9da04dc4050856) (w 0x8d63ab81fb85f6 0x1404d83d3010e 0xf1c1e2834507e2 0x15c0bb4087875a)) (q (w 0x153c28c851104be 0x1a6204dc5b70b72 0xc7213bc0890642 0x9dc33080d31416) (w 0xafc090812501f2 0x10ac1e583cd0646 0x9de2328463080a 0x9dc1e983230469)))) (q (q (q (w 0xfc40028559010e 0xf1c1e28345080a 0x213c4584087875a 0x13cc32385cd051a) (w 0x9042a58a48846b 0x36c14682250b36 0xb9420280050bb2 0x1c76022831c84ef)) (q (w 0xf4a13bc3cd04ee 0x28a43d2827703f6 0x13cc11a874708ca 0xb94043875b0ec6) (w 0xf1c1f88405068a 0x21e00283ad078a 0x1d720fdc4250e7d 0x235a13bc2e705f6))) (q (q (w 0xe142dd43cd8856 0x26c092475d824a 0x26e21585c7057e 0xc74330807113f1) (w 0xfa4074805f00a2 0x1d143ab83cb04ee 0xbec24747a58186 0x123e1e1863501da)) (q (w 0x48409280f90f4a 0x1d14218842d057e 0x15641e687570136 0x3142158005075a) (w 0x230a04dc00b010e 0x121c49e839b0aee 0x1e9621285cd10ba 0x126c25484c90ea1)))))))) (q (q (q (q (q (q (q (w 0x614102813d0a1e 0x19cc0258045030e 0x28a431f83d30bb6 0x1d6c1d682e704ee) (w 0x14172842d0862 0x1e943a38431091e 0x26c3ad876309e6 0xeb404380c7018a)) (q (w 0x21e005842b000a 0x61204dc0490671 0x26c1e9804b008a 0x1cfc11a87568137) (w 0x101417283450caa 0xe6219cc3c5078e 0x26c18e823b1486 0x3b4326827700c6))) (q (q (w 0xeb4193863f0c5a 0x8340944399818a 0x8ec55882cb059a 0x834483448f827e) (w 0x8dc4ba82ad0d26 0x22540fd85a90472 0x7ee27284e10e7e 0x141ccc2e70731)) (q (w 0x1de42bb88088a1f 0x17344ba84870736 0x1014005842b111a 0xc7a326c3ad0786) (w 0xf2c2ac864d1416 0xf0c32a833d0682 0x30c21581fb0a1e 0x10cc21b84390672)))) (q (q (q (w 0xeb400280870016 0xe663ab839883f7 0x60c10282090601 0x132425c848f02b6) (w 0x1d3c30186750922 0x174c2f285db0bc2 0xc6403182f105f2 0x1d5c2198005063e)) (q (w 0xe641e186550682 0x31c06281fb0eae 0x10cc00283ad0672 0x21c0058439086e) (w 0x1a601b8068810f 0x18c18e41fb8932 0x23e42e989368603 0x8fc11282430282))) (q (q (w 0x18c47e89128673 0x177a1ccc63f0bee 0x13c40c38665040a 0xd9c1e980450096) (w 0x88c2c683390732 0x23e411f88c70a82 0x12a219cc583052e 0x195c0af843d1006)) (q (w 0x190c31685f70256 0xfc420983388733 0xce61d68005078a 0x18543cf89db07a5) (w 0xeb411c809b0bae 0x123e00280c5018e 0x176c328879f0315 0x31406383ad0136))))) (q (q (q (q (w 0xf0c463850f800a 0x160c11c8237091e 0x13c2247c339075a 0x180e2c885d7868e) (w 0x193633682971306 0x1e9624885111479 0x123c00280ed0c99 0xf4a326c3390782)) (q (w 0x20261b383630e3a 0x2254002884f8d8a 0x1f0419781b9075a 0xf04326809b0476) (w 0x21c19c83ad091e 0xd1c40341b98016 0x6e4218842d0b22 0x193404d813f0476))) (q (q (w 0x225419c80050782 0xeb40058087091e 0xd9c06d83d28373 0x3419385f50c9b) (w 0x31c00283ad01da 0x814276400d818a 0x2ac421e44ed8826 0x18b432b84ed0596)) (q (w 0x104c1f6840f0c7e 0x4a415982cc89db 0x189c0d486070c62 0x13c409586689163) (w 0x165c334c5490257 0x83410288b10ada 0x11402581870952 0xd9c1b6843907a6)))) (q (q (q (w 0xeb444a800509da 0x16322cbc413081e 0x32095c5490256 0x143c09f823b0b2e) (w 0x6e41e183ed0826 0x2c19c848f112a 0x1672043c3ad010e 0x6e61e98891062a)) (q (w 0xf4a19cc5e5016e 0x17c406d843d0942 0x186c19a862d0cae 0x123e0c280050c7e) (w 0x123c250c4670599 0x9c113827904ea 0x186c19c8003005a 0x1431f83270c22))) (q (q (w 0xf141e3834507e2 0x186419a4227875a 0x1e7c2fa802d004e 0xf4c25180b701b6) (w 0x14113836706da 0x89e1d683c70a8a 0xc0213cc6110745 0x9e431f836706c6)) (q (w 0x89c00380010136 0xf141e383f1068a 0x21c0058005075a 0x89c04387b0844f) (w 0x1b2c1318772844f 0x9e63c082a50ef2 0x9e42df85cd0e8d 0x9e620286f30d76)))))) (q (q (q (q (q (w 0x9e2180c5cd0dd9 0x225404380051556 0xd1400583f1044e 0x89e1d683c5078e) (w 0x18c35f804b07a5 0x18fc30882fb0097 0xc4213cc0011012 0xeb41e284050e6a)) (q (w 0x2c11384330d76 0x4d44504227810e 0x98c11487e11046 0xe8e01186f70ec6) (w 0x2cc308861b0371 0x1e7c34a83d28373 0x123e0158005075a 0x30c1d187350de5))) (q (q (w 0x18fc0dc848e8747 0xeb401582e704f2 0x223434241b9800a 0x101424389750712) (w 0xeb418081b90786 0x10dc37686f10856 0x26a180c3a30872 0x2d438687e1027a)) (q (w 0x140d3889504c6 0x1cd418041a78186 0x1f8409a87e88603 0x30c18086f704c6) (w 0x89c043800b0046 0x10ac46b86f8844f 0x10cc35d87350866 0x89e043800b044e)))) (q (q (q (w 0x1d22180c4c90925 0x5621d1c75b0f4a 0x1244180450f8a02 0x165e37787890603) (w 0x19ea0ddc0230375 0x8c3f4459d8046 0xa8601182a08beb 0x1df214ec0230539)) (q (w 0x8c3d446198046 0xade01182b68caf 0x22ca14fc023053d 0x8c373467b8046) (w 0x5601180148d2b 0x7a00dc0230035 0x8c2cc401f8046 0x1aee011892e8b33))) (q (q (w 0x22da2f9c0230be5 0x8c1ce46bf8046 0x76601181d8873b 0x1fba373c0231459) (w 0x8c4fd46f38046 0x1c3600287d68047 0x1dce0bc8583044d 0x5123bec8c90ead)) (q (w 0x9d43104781838e 0x182c307812f0a92 0xfcc550832f0f02 0xf0411388c90372) (w 0x202404d80070056 0xeb40bc800b010e 0x152418a8726825f 0x123c05980b507a6))))) (q (q (q (q (w 0xac0bc8087075a 0x21c00581b907e6 0x1bc213ac12f02f2 0x26c40c541a7834e) (w 0x69c005812f04ea 0xeb40bc80870056 0x1b2c3d286b8825f 0xd9c025418b826e)) (q (w 0x17ac2f686250c1e 0x1c00080c9034e 0x25bc3624007800a 0xf4c05a8367082e) (w 0x12e00289b10fae 0x186c31685e30c99 0x9401483350c2a 0x1c002804b0006))) (q (q (w 0x6c430787fc8053 0x3243eb85ed0136 0x5e40028087075a 0x26e00a86788097) (w 0x10b421880870371 0x103c3b9877d0016 0x2d61d689c502f2 0x4bc02580b31121)) (q (w 0x12e1d683c30056 0x289c1e983670d89 0x2d40028087075a 0x104c0bc800b07da) (w 0x36c27385f08193 0xcec1b383d301b7 0xc43082050412 0xfb420980070192)))) (q (q (q (w 0x21c00583ad0096 0x12e05a8179000a 0x225446382210f35 0x21c1d6804b0de2) (w 0x12e06181790ee6 0x161c064ca590c45 0x289c448412f8522 0x15a425e8029000e)) (q (w 0xeb40438437016a 0x5e400580050096 0x814104833a800f 0x6e41e1800710c2) (w 0x2d40028087075a 0x12f40058439086e 0x1e0bc804b0ad2 0x231c45582c310c1))) (q (q (w 0xeb400384e1034e 0x12c0bc8773010e 0xa609482ce800f 0x5140c1806703ce) (w 0x4b410286130c12 0x152414c8727025e 0x5f4014404b8b0e 0x18c4159831d00ce)) (q (w 0x57c31381a90c0e 0x1e7c05b804b0952 0xd9c1b1836d07a6 0xa4400282790d8a) (w 0x83445840298532 0x19c094404b840a 0x5143088607016b 0xc92097c183030e))))))) (q (q (q (q (q (q (w 0xb2c168812f03ce 0x12e095856d0096 0x19c0be812905a1 0x13c43368609063a) (w 0x128c254853d0b1a 0xc84094404b8096 0xb4415986330c0e 0x6940d182090596)) (q (w 0xf4c3cf80b70096 0x1b141b3836306da 0x21c014800504f2 0x104c4f6800b07e2) (w 0x5e41d68007078a 0x81410480da8053 0x9c324818907a6 0x9e44f68003005a))) (q (q (w 0xfc41e28413078e 0x140058087000e 0xe62001c3ad02f2 0x622025c2910532) (w 0x8240e382d1016a 0x105c02584ed0b1a 0x187430483390a92 0x10e42b487110c26)) (q (w 0x21c13c80030052 0x2c1f883c7000a 0x1c1e2841313da 0x1e8a001c179075a) (w 0x1bc444a88c70442 0x1dcc04383ad0006 0xe0bc822702f2 0x5cc10a85150401)))) (q (q (q (w 0x2e00f8660800f 0x5400f801b0ce1 0x12e00d809a8053 0x52c04f4087803e) (w 0x13dc24d409b89ae 0x1bca05ac4d70296 0x153c2db40db857e 0x682095c2bf0f2a)) (q (w 0x492097c2ef00e6 0xafc3ca899903fe 0x7c32d414585b6 0x24a433d417d802a) (w 0x236c4b486268347 0x1504518849a834f 0x6a62c8858f09de 0x1020d8c8dd1115))) (q (q (w 0x260c4c941b980f2 0xd1c2a08a29047a 0x1b3414b85910b1e 0x78c16641ff8dc2) (w 0x69e14b81a705a2 0x7fc061842b0289 0xf0c46787830056 0x1642113c003075a)) (q (w 0x22d41134275852e 0x9e611987a6844f 0x89c13c826703fd 0xf0c01588cf0006) (w 0x8f2113c783075a 0xb6437142798a82 0x1e0c0618003044e 0x2664093869a8567))))) (q (q (q (q (w 0x89c3b186f9034e 0xac15981ff0186 0xeb41e188cf0f06 0xd1c13a41a78006) (w 0x69c3b186f90c7e 0xacc0ff8267044e 0x1e0c1e188cf0056 0xc1d68431085a)) (q (w 0x5400d800a834f 0xa3c14a86268017 0x1f840a9869483ff 0x30c001869f0dc6) (w 0xb6413182290f06 0x13c2113c7830186 0x9e42c742b38cda 0xcbc427800c8587))) (q (q (w 0xc9613a8297068e 0xf0c11388cf0d9a 0xc0d38783075a 0x10ac0a286f8866b) (w 0x99c3c180c3044e 0xf0c4678325066a 0x69e0d383ad0f06 0x30c113c2670289)) (q (w 0x69c3708763078a 0x69e2158003075a 0xc9626b84f30935 0x93609c81350499) (w 0x69a19ac4d70925 0x118c4be4339879a 0x3e4331439984ce 0xb6c07381d900e6)))) (q (q (q (w 0x30c1cc8747084a 0x1b8c3658267078a 0xeb41e581a70672 0x69e21580030ab2) (w 0xa9c19cc14d0491 0x6ec1608886879b 0x6c00a865a882f 0xadc14e8250885b)) (q (w 0x2340534251857a 0x69c1f686c48863 0xbc444b86fc891f 0x52c0e8819689cf) (w 0x97412d82b70aa6 0x19e4172816b00de 0x30c06680d3078e 0x5140e8c2670d46))) (q (q (w 0x1b3421583ad04ce 0x1662276c8b50006 0x19da15ec5b7057a 0x1cf22c3c0cd01a6) (w 0x8640dd4591912e 0x18a42c345998426 0x1b5c1338227057e 0x69c2158003081e)) (q (w 0x99c0a286e08bdb 0x3ec0dd41458dc2 0xa84089810d00f6 0x8c406986608be3) (w 0xafc3ca81450c52 0x235c0a2c6e104ce 0x17b621580030bda 0xd1432e80ed078d)))))) (q (q (q (q (w 0x1241f686c5087a 0x10f6557831f0632 0x1762303c3c1155d 0x1430383c70e3a) (w 0xd9c1e9836306ce 0xfb41d686078d8a 0x104c2f6800508c6 0x13b62768297034e)) (q (w 0xc27680f50289 0x1b820a2c5ed0856 0x6ea276c00301ea 0x259c2f6c2bb056a) (w 0x1d44254815b04ba 0x1b2c1b3836d0b42 0x1be4131848f0452 0x104c38d80030dc6))) (q (q (w 0x123e0a281a7081e 0x181a305c8970ea1 0xfb41d6848f052e 0x69c20784130e36) (w 0x1bc2fe448f828a 0xe6406980cd0cc6 0x99c2ac83cb08c6 0xe660a280030dc6)) (q (w 0x51424787350ec5 0xd041a2843c8bfb 0xeb438d83ed0d92 0x5142fe86f90732) (w 0xf0411a4607834e 0x1c6c202843d05ca 0x181c1b183990e8e 0x123c3b185fd0df2)))) (q (q (q (w 0x5161d681a7028a 0x233c1e7802b11dd 0x1dac3c180b30786 0x103c2b9402b875a) (w 0x3541288aa48167 0x1e9c37086c70dee 0x94639a86cc834f 0x1a8c06d82a9104d)) (q (w 0x9221ccc575079a 0xe641284147828e 0x101420787a7034e 0x69e00181450056) (w 0xf3c3b5804d0165 0x51401581a7075a 0x30c4be402b800a 0x69e07c81d88167))) (w 0x92600187a70f39 0x1cc2d082310cf1 0x74416d80e70dfa 0x74636683ad0f4e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,544992735355641897),(2,67),(3,15503581329),(5,1135026966690889852),(6,2150170653798582344836374688079878),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(17,9335183005970116976802),(20,1035947774888738918),(21,631387505663451305596884279381),(23,120960776110213),(24,14497022085),(37,8043708269822869651508),(50,119989023840511190087385094),(52,98967322140813),(67,981897982156111924),(74,122059683774639),(77,15168020649),(79,127558516842660),(80,34088887328785),(89,1117015867252998165),(90,13154754729),(93,7342691439533838475398),(100,302089409883357692843901960236),(109,1148519071593341090),(118,15089819494550180372486),(120,9150557939245861978232),(122,17114833121),(136,923346238124015764),(149,140754602934456),(150,27381252195),(151,70125224696540859104305316),(152,140204712976574),(153,1148541614803321039),(161,1315075283132653572),(162,38085627907365398196707413),(163,103366241132713),(168,101167217877125),(172,810742502202318980),(177,95042366073925465681582329655153980661583866176569365),(178,1324083581899038729),(179,1324114368627269638),(187,1035923583082487942),(189,3837283092687923503141),(190,8043708269822064246824),(197,10939777126),(200,69827377856572),(202,572010485164728400),(209,9445881521098122952866),(211,999920074428154003),(212,8560172024453847810101),(216,88859885128367218314510359),(217,138551150149807),(218,572025877991931983),(220,7231862348606625349765),(221,102266259734690),(224,68725651152941),(232,77075662220159046916669480),(236,999920074428203156),(250,12349513903),(253,8707881124070914588813),(255,1819512527668027438),(256,1071953480082833553),(271,554003234286264358),(275,140202632093844),(277,1148555356550946997),(278,14429888659),(282,9335065932172624306196),(292,77075699266780028100845620),(294,101167217795220),(310,101712879058984),(311,136904768684213),(314,68726725247029),(315,262470492369558261266127536146),(316,67623992074276),(317,307041169819187842248950194242),(319,1135011022027194523),(324,124258908332187),(334,103915996954786),(335,1139514621721690274),(336,139100905914530),(338,1153060607593193645),(345,224307687555116),(347,140200551743650),(350,77380661434362018630697122),(353,563000534983155748),(361,80273342496835),(364,12148088980),(365,11342610567),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(373,1459212463857246212),(375,13691822212),(384,15839584452),(385,12027736550504854511622),(389,9187550532977523703905),(390,126457663250566),(391,126458334470291),(392,990890882524741684),(400,468418346409598993),(401,17114833116),(402,139101375635620),(403,15053020595190753755202),(405,923326993851793540),(407,68725584339004),(408,932334193106534532),(410,129757540286633),(411,986377388634980484),(412,12617949353),(413,20771337607269895795583791721890562092),(415,68725181653069),(423,127558517137613),(432,468430992672694351),(437,38387453479846891496267846),(439,1842030525603495980),(440,860257354729111639),(444,122059818131646),(458,436899746557460497),(462,1013429776952729733),(465,91267921698918),(477,119861130453138),(479,1139547609687818408),(491,9408812373322977894598),(494,53332622811168),(503,2515281263158786803708347927797826),(504,52232909922324),(511,9371954918370892693659),(513,16980336855),(522,262472305979671137239970709570),(523,9408839378975273009287),(534,8043708269822064345128),(536,792729751416569992),(543,311992929939422362203222278210),(576,572013784035156050),(592,436901396898889788),(600,12349243401),(606,563017029469773901),(615,140204444541154),(622,76473265944723366846775390),(627,810740847498289204),(628,53330475032593),(629,12349415557),(630,631417428311561784737267376213),(632,200118431744044),(646,1648378493358686254),(647,9335119953376042066052),(655,628944875140655635248625090734),(663,972895731106242695),(668,9445881511203122577584),(687,17181909208),(689,16711876777),(696,69825297096763),(702,1148555905367113890),(704,1144052860663316666),(707,123155302629472),(712,1008915179524374624),(713,12950091770787864870978),(714,1153060608667254963),(715,882804491333451828),(716,102266461036706),(718,127006345199788),(720,127005942497449),(727,114358941237381),(736,38387896255756103330676780),(738,1148554809748234424),(744,563003284902903825),(745,1751936540138848260),(746,563003286044188704),(747,200118431686700),(748,230282539526695494737429979142),(749,1787965337157812228),(750,414377898519330836),(751,1751958533056086060),(752,1823994134176776196),(753,3318039),(754,1842008532686258180),(755,945855437886095507),(756,972895729361166471),(758,12819202210),(759,119860593524820),(760,9335043388883439091857),(761,1148517422661386385),(762,101167217787028),(763,262470492037476332793191841836),(764,3350807),(767,3318043),(768,3350811),(769,13429792686196140769324),(772,3350817),(773,1144023168345686118),(774,3252517),(777,3350821),(779,17114652870),(780,123708749963454),(783,1769972931565568044),(785,1783483730447679532),(786,14352044320389790793794),(787,1819512527466643500),(788,104465954054279),(790,14499618272979467206722),(791,436895898468458528),(794,123314344747336099095494722),(795,3252549),(796,3318085),(798,3252551),(799,14942340130748496445506),(800,140202162667718),(801,14610298737421724516418),(802,126455112474729),(803,139103322210492),(805,262472305868950137102397882384),(807,8523395679932774629508),(808,119688268305299409180672066),(809,80273342496875),(810,307041169819187842248950251586),(811,105015844151461),(812,224851671531526),(813,756685010740740136),(815,80273342496852),(816,1134987379439861884),(817,1143994578694602878),(819,963850593599782998),(820,36876259347866505580003372),(824,1035908187637710950),(827,1008886589873487968),(828,810728206269186100),(829,9445881505701738938530),(830,2150098844208105591415719610859524),(831,1148557009174143198),(832,2150098844208105591415721020260358),(835,10000318548),(836,1117012568181407864),(842,1148519071996018850),(846,1148541614937571473),(848,140754200363177),(850,1013422626436186257),(851,1044962122311188649),(853,139104932921532),(855,14832672933),(857,495453140528414807),(859,54432000286740),(861,9445881522748464136354),(863,9335115471767049961634),(864,1044936279962452103),(872,1153052362061652173),(878,8389484597),(883,1121500772364001442),(893,47834460635158),(894,1035926876180766772),(895,887308094182588581),(896,9445881513402213130416),(898,32038674249289998237212676),(900,891803995416363143),(901,71335183664430754255143077),(902,234198726703366148),(903,17114652841),(904,1010197460063806521014512951362),(906,1116972980930379896),(907,122060489285830),(908,382843355748802580),(922,2072757),(928,563017030140862524),(933,68723436593188),(938,8389492795),(940,98417364082708),(942,1148555358832812222),(946,56631157776466),(947,12752191669),(948,69827377741886),(949,51682885672982),(950,95118830026900),(951,32947139699609123953328189),(952,69825297276990),(954,1071984270166614182),(955,1153061708313116883),(956,140754468946140),(957,140754468700379),(958,16912310364),(959,51682885394454),(961,50583374045204),(962,12751888526),(963,1148557009912430812),(964,130304208502836),(965,15905816660),(966,113260906021007),(967,1148557008301686972),(968,51682885673030),(969,17114267814),(970,17114267826),(971,139103792021700),(972,15101255890),(975,297250220998180868),(976,140754468700348),(978,17114652838),(979,12415565864),(981,12416016424),(982,140754468577468),(983,47834460618772),(985,104465954103465),(986,69825498669118),(987,1139541563179540688),(988,14161477798),(989,1153061709319749822),(990,9445872504002324045993),(991,1507491),(992,69827377725500),(993,69827377725493),(994,141303955308628),(995,9371954913422083604622),(996,1017933926738911410),(997,13540387581146570522690),(998,274854729019115366590001463342),(999,572010484829143110),(1000,53332622835729),(1001,563017029335531597),(1002,138003206561990),(1004,8707908162155446968402),(1005,130300517498933),(1006,12148162693),(1007,68727664902197),(1009,572010484829167686),(1010,1139538264241840292),(1011,130300517498972),(1013,137454121795771),(1014,124259512541371),(1016,69827377856604),(1017,17181909224),(1018,572025878663045180),(1019,14094074003),(1020,117661570228358),(1021,1153052362061512877),(1023,68723033899040),(1024,14899724475),(1025,314470321470415540720478142508),(1026,1044962122311188615),(1027,32947139699609123953328172),(1029,810727104274112564),(1030,572010485164728352),(1031,105011884277870),(1032,103366442524845),(1033,136901345706132),(1034,53332488224785),(1035,67623992074260),(1036,68725651431484),(1037,563000536661000252),(1038,141303955308668),(1039,139103792021668),(1040,382843355278901268),(1041,828761849185280148),(1042,990895282047819909),(1043,1139548159443697837),(1044,16711663797),(1045,1139538264241578148),(1046,108307600261140),(1047,139104932921528),(1048,139104932921560),(1049,69825297104947),(1050,436895898602676292),(1051,16711663794),(1052,14429618323),(1053,32988100558865),(1054,140204511707358),(1055,1130504673486168158),(1056,936845491127328910),(1057,563000534983155732),(1058,936843839980814476),(1059,53332622442513),(1060,115460667506835),(1061,16712007896),(1062,140754200363189),(1064,127558517104804),(1065,16712007905),(1066,8302025743849005637831),(1067,936845491261546632),(1068,127558852591782),(1069,990895283725566097),(1070,140752589668557),(1071,140754200355000),(1073,109413756452999),(1074,990895283725705364),(1075,2576128491365168170659189658861612),(1076,468430992404308006),(1077,130857454854319),(1078,8486452634594114289798),(1079,414377900465856583),(1080,69827377872990),(1081,1153045214162247887),(1082,105011884302430),(1083,136904701575352),(1084,1121523315909525688),(1085,137451705696443),(1086,120958897053844),(1087,124257968619629),(1088,140754468946108),(1089,126457663250599),(1090,1044962122310688903),(1092,139103389122724),(1094,468418346275381265),(1095,127005942497415),(1097,122058542801041),(1098,7181320242),(1099,15503769769),(1100,12349390911),(1101,12348547111),(1102,1017928977191755954),(1103,14899675311),(1105,1013406682913538184),(1106,792725353370058887),(1107,16980582584),(1108,130857454854342),(1109,69827377872958),(1110,9445881505702812680354),(1111,138004548583588),(1114,2089141),(1116,53332421550148),(1117,572010485097603104),(1118,140204712845502),(1119,1153060607593251003),(1120,122604070322238),(1121,1144034165945630846),(1122,121501739794452),(1123,16912310332),(1125,68725651243067),(1126,69827176046639),(1128,69825296998447),(1129,140204713033950),(1130,140754603188446),(1131,17114833118),(1132,68727664771117),(1133,8389361723),(1134,468430992672219143),(1135,468430992672809039),(1136,1135029716073300092),(1137,8523702366),(1138,8523595835),(1139,572024229395554336),(1140,69827377455136),(1141,108312969494662),(1142,1148555359436914878),(1144,238718821018632213),(1145,113811265822860),(1146,127008023109777),(1147,12752142375),(1148,29140078370836),(1149,1148545463832297638),(1150,1819512527466668073),(1151,69822209974304),(1152,127558852821167),(1153,981902380337037398),(1154,4649056922773817245740),(1156,1044936280432255111),(1157,9335183041156771053688),(1158,116004651442244),(1159,105011884048467),(1160,108308875231240),(1162,9445881505701806047394),(1163,122408425186410819356295234),(1164,119688342092277903713206338),(1165,9408965499558397796542),(1166,1010197459362776192571587182654),(1167,122060220809287),(1168,1040450275608510599),(1169,563003285440069692),(1170,990904630581035153),(1171,114360954527884),(1173,792713258406576263),(1174,468427692862636064),(1176,3136266284391607754773),(1177,136903760986196),(1178,855785096216961193),(1180,16980582569),(1181,9335178504563673677892),(1182,1139548160517742812),(1183,756689958543065128),(1184,8486475169637500305556),(1185,382835106928304134),(1186,127557107744932),(1187,139104932913336),(1188,1035946675980624006),(1189,6198763614035793461288),(1190,12684083248),(1191,136349442162808),(1192,55614425088962718127931455),(1193,55615273738284145050394711),(1194,92368977051688),(1195,16711565487),(1196,129757943226532),(1197,572013784035156053),(1198,17114800312),(1199,56631157776469),(1200,12349218949),(1201,136905037242564),(1202,1035925232349929606),(1203,12349513901),(1205,105011884302446),(1206,137454457340082),(1208,68725986992195),(1209,12876304794493026664514),(1211,1153061709118496990),(1212,2040024),(1213,563017029805056045),(1214,1117015867252998292),(1215,1153061707440578750),(1216,123709958054086),(1217,563000534513369133),(1218,75323526398020),(1219,9445746397715736682686),(1220,17114218662),(1221,468430992672366599),(1222,8560307171481238175876),(1223,123708951216303),(1224,140754602811582),(1226,262463237744553761983627837444),(1227,118761685926095),(1228,101166412365969),(1229,7231938909799955103877),(1230,4021858607171692167176),(1231,851277648030400656),(1232,1153045214564909261),(1233,999917878962151559),(1234,1153060606049747076),(1235,136904768757975),(1236,12752044083),(1237,1044959372055445636),(1238,8707908162161957347509),(1239,2040023),(1240,12645793054724),(1241,1013428677844263047),(1242,129757942677573),(1243,16711876756),(1244,1013431976446263501),(1245,122060489294039),(1246,68723033915428),(1247,112711754195080),(1248,9445795942808591663279),(1249,382845004546236437),(1251,14698610903),(1252,11946737727),(1253,15973802153),(1254,90719708946482),(1255,12349390995),(1256,126457663250575),(1257,12349145109),(1258,121504558719036),(1259,140202833797318),(1260,4686035998557556351026),(1262,140204444541112),(1263,13691822245),(1264,17181909161),(1265,1139538264241643693),(1266,490949539357368390),(1267,15906414724),(1268,9408911456363406213310),(1269,572025879535558743),(1270,563003285574426644),(1271,21104009714348698306058638328865505342),(1273,131406002446470),(1274,70126220951341722831732870),(1275,101166412365959),(1276,1134986279256858705),(1278,9335178509518388240466),(1279,70126220951341720818466950),(1280,8560118009301302583429),(1281,8560118009301033877637),(1282,104466155503782),(1283,139104999973084),(1284,17181909207),(1286,1071984268623061157),(1287,9445872504003465158832),(1288,1153045214564909201),(1289,11342610568),(1290,572017632325853246),(1291,1008926177124515936),(1292,28412966877263662927765525),(1293,122060287959187),(1294,8560118009301034123397),(1295,130306893258900),(1296,1482927),(1297,999917878961668231),(1298,69824827506767),(1300,119687567288493311217205314),(1301,1648378493358686257),(1303,2150158272886700103058918511525892),(1305,1139534963693428900),(1306,423386199433322517),(1308,572025878663061566),(1309,117661570228361),(1311,1071984270166999175),(1314,32040297801484556246286402),(1318,122106119944511073196294188),(1320,13691822229),(1321,8707908162161353261224),(1324,1787996129121157170),(1329,118757189099655),(1331,999917878961963174),(1335,12752068774),(1336,68723637919792),(1337,105011749494832),(1339,12349513894),(1340,1842030525804879918),(1341,572013783833829438),(1346,101166412357777),(1347,1643872141999194156),(1348,68726725238869),(1351,999917328065298598),(1355,144297005627753958997277645950011090026500),(1356,262463237744567271133242507268),(1358,468427692728123400),(1359,8523726907),(1361,68726724976693),(1363,14647012043646870560774),(1366,12148088853),(1367,57180980633668),(1368,1819524075560099884),(1369,999912379725963408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2516497,get4 s2516497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2516497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc03780f90cf1 0x94635180e703b2 0xeb41e7824903a1 0x16420e8c1450006) (w 0xeb41e782f105f2 0xac00186d7028a 0xf1c11282768057 0x250c19783ad047e)) (q (w 0x51451a4249852e 0xa343c7439983a2 0x10f644b874e879b 0x922247c2310b41) (w 0x5f2124c04d000a 0x924276417d8036 0x5143b583ad079e 0x1762276c1d10056))) (q (q (w 0x10f42028005079a 0xf1402682f105f2 0x92427683ad078e 0xac0a2876b079e) (w 0xae0e883ad0732 0x1b8c17882f90c15 0xac1d683cf0006 0x21f40dd402b828a)) (q (w 0x154c35341458542 0x5b412b41d18b42 0xe6626b819e8493 0x354001869f0be9) (w 0x10f61748a2e879b 0xf3600187a70799 0x13b614e85ed1269 0xcea1e6c2d90799)))) (q (q (q (w 0x13c43f8433b8a12 0x18fc33583c111b2 0x69a2b9c569097a 0x12c418f4591803a) (w 0xf4c022831a8963 0xaec3d945fd85f6 0x182e2f68a6e8c0f 0x3541e6460f82d2)) (q (w 0x1b343d38250879b 0x30c1e6842b0006 0xeb41e18405078e 0x1e2424683348c3b) (w 0x16841e986ef11ba 0x2c4118843d04ee 0x39c16d80730cf2 0x1b941d680c30ae6))) (q (q (w 0x1e9c1728439086e 0xf3400186cd0056 0x2d42f640b18c3a 0x34c06686790c52) (w 0x1e0c20286a304a2 0xc36687a70162 0x187417283cd0856 0xf3427386cc8163)) (q (w 0xc05883ad079e 0x341a084b08163 0xeb42fe83c70186 0x99c01584370162) (w 0x8f2128c3ad0786 0x28ac1654335838e 0xe6c24343cd8b52 0x10b4273c5cd0963))))) (q (q (q (q (w 0x34388833d0dc2 0x76407e85fd01da 0xf0c0618405034e 0x1b3c34f86d7078e) (w 0x2c400183ad04a2 0xac21b84330856 0x16340e38142801b 0x6ea128c2970486)) (q (w 0x942216c5ed1002 0x2c401580030ad2 0x10cc32a82e90782 0x10dc1a283270c26) (w 0x3416a802b0872 0x16a419d83cc84a3 0x182c15681bd052e 0xb2a19dc62902d6))) (q (q (w 0x1f0c0154573919a 0x173433045fd8162 0x48230ec1a7090e 0x198405a80f90bda) (w 0xb6c172861d084a 0x4d419286c68c3b 0xe2403982e50c3a 0x274c13b805f063a)) (q (w 0x2c43c180c3018a 0x17f4215826705aa 0xac21b800d04a2 0x161c19d878284a3) (w 0x18b4337897d0186 0x15641e58569097a 0xb5421c84370162 0x94435a8267001a)))) (q (q (q (w 0x9ea192c02b0866 0x10cc16a8439086e 0x2cc3c1427b8056 0x99c128832504f6) (w 0x2ce00685590796 0x90c0e3802d0285 0xf04128c2970b1a 0xa4c0b18548864b)) (q (w 0x1f041e2897b046e 0x12f43888613064a 0x10dc05883ad0ad2 0xac00682d50872) (w 0x173424341638006 0x11418e8389064b 0x109421e827707a6 0x1b8413d83c5018a))) (q (q (w 0xb5405986d702c6 0x10cc21b8439001a 0xac00183ad0856 0x176c328400d8162) (w 0xf1c1e180c5018e 0x19443068250808b 0xda402285690782 0x141e7804d10e2)) (q (w 0x31c4ca4045875a 0xf144bd8571018a 0x1340f680450f82 0x143b583cf10e2) (w 0xc1d685690ed2 0x11600680b10056 0xf3a059c4d103a1 0x143b583c71262)))))) (q (q (q (q (q (w 0x58e00680b1075a 0x1e7c14a82250191 0xfbc158856f0bb2 0xd1416a83ad13de) (w 0xbe417488e5009a 0x1dac1d683cf0056 0x902064c0b1001a 0x184c14a82250286)) (q (w 0x32431a85d90f3e 0xf0416a80b10006 0x2894174876b009a 0x341d683cf0056) (w 0x195a015c163008a 0x18a43608909056a 0x3260668660808b 0xf140068a190ed5))) (q (q (w 0x36058802b075a 0x90411f81c50285 0x2c61a083188057 0x16a43a482ad0491) (w 0x138c27084e50d66 0x3436d822904c6 0x58e00686f10006 0x56c0b684a50e91)) (q (w 0x95a0e2c4e309c2 0xc36d81c5057e 0x98c11481630eb6 0x26a20b1c00d0de2) (w 0xeb42728549038a 0x3400186db09c6 0x3d43ad85a9055a 0x1f7c3ab84e10e7e)))) (q (q (q (w 0x3426f84e502c6 0x58e4c4875a81eb 0x71411080f50866 0x13942a480030db6) (w 0x3d600684e3075a 0x71407a85a702c5 0x13941d685490442 0x3436d84e309c2)) (q (w 0x204c36140038006 0x13b2006c1350d46 0x3d6114824b1046 0x58e26c85cf0d41) (w 0x3d400181c58dea 0x92600180c3001a 0x1bb2128c9f50971 0x30c006824901ea))) (q (q (w 0x1712124c4330006 0x1bd437c825789b2 0x1be213bc00305b2 0xc00680f5044e) (w 0x3606182490856 0x3d60018aad0389 0x7420e2c6fd0fc5 0x1f8c17881c509a6)) (q (w 0x26643e88684838b 0x3d40e286ec83a3 0x3d60018aad0dea 0x7420e2c0c304ed) (w 0x1bb406189991016 0x3407a8aad038a 0x17b414e8146801b 0x5ac53b40f58576))))) (q (q (q (q (w 0xb6406880d90e2a 0x4dc07a40d98006 0x364114882904b6 0x3d651d819e81b3) (w 0x7f41be81bb0432 0x97426987750d4e 0x51e12d822f0aa6 0x1bf43f181630dd9)) (q (w 0x1bd4351814702c7 0x7161e5800301b2 0x3640e287930df1 0xc0b186f4838b) (w 0x58e0e280d902da 0x16f437b840f0789 0x136412b86a10dda 0x1be400186f5075a))) (q (q (w 0x3606c800d02c6 0x1bd206cc14b1055 0xc006826904c2 0x58e28a84b6801b) (w 0x8aa0e2c41d0d11 0x20520e8c1bb0afa 0x113c3444227824e 0x92622784e68457)) (q (w 0x1c5212bc7c10ec1 0x9864fb80e700e6 0x9de27984d70929 0x125213dc5cf0ac9) (w 0x279a19dc49713ce 0xf624b8495007a 0xd0620e8423003d 0x103c1e9c3ad0785)))) (q (q (q (w 0x1296093868487df 0x712269c9150cf5 0xd0402541c58846 0x287438a404b883a) (w 0x168410c82311212 0xd060b686c30c16 0x1dd41be859901e9 0x5b42d080b3045e)) (q (w 0x3d615885728167 0xdf614b88170fbd 0x9820a3c16d028d 0x17b2130c6c3034e) (w 0x1c5431486c10296 0x1b0c13080cd01a6 0x3aa23cc47d08f2 0x135c23c80f1019a))) (q (q (w 0x273c38a44798006 0x39c16d80730326 0x11e6133847888fb 0x13b610982190859) (w 0x1b9a016c02d0e31 0x173c23c45158bda 0x15c6113869688f3 0xf2c1f480e900ea)) (q (w 0x210c06180030e86 0x1d0c14b840f0ae7 0x11e400680030ebe 0x176620787c28b8b) (w 0x19da2fec86305bd 0x10ac16d81a709d6 0x13b448441a78d6a 0x1ad421581a70b0e))))))) (q (q (q (q (q (q (w 0xbe43e08405079e 0x13641348297075a 0xf2c3a381470e7a 0x19da0d3c6b504d2) (w 0x13b63ca84eb0462 0x182e18d8047094d 0x36c0a586c109d9 0x9a400681a70d6a)) (q (w 0x36e23c85c509b2 0x145405a82e51245 0x9a414b895d0d96 0x3406d85d90b8a) (w 0x1d14240876281b7 0x51c3a741a78b86 0x11e41d683cb034e 0x171413480db0d8e))) (q (q (w 0x104c20585f681b7 0x69e54384f0828f 0x5ac15a85990731 0x39c06687150c52) (w 0xe6613384eb0d86 0x11e642e82ef0169 0x11d423b8a1f0a75 0x11f40c785ed08f2)) (q (w 0x3ac06087b904b2 0x1c5411880cd01f2 0x13ac361839900de 0x36c00182670e86) (w 0xe661d082ee831f 0x1a2215cc2b91001 0x76424380fd0736 0x14da23bc85d0d86)))) (q (q (q (w 0x15ca23cc51709ee 0x103c231800d052e 0x36001875f031e 0x122a0c7c2bb04bd) (w 0x36c4f0447d8742 0x4dc0cc400d801a 0x1d943a740db826a 0x13b609388468903)) (q (w 0xd042b9c7650e99 0x10cc1a0c3ad09ae 0x171600185cd0e86 0x1d843ca823101e1) (w 0xf2c2e683e90b8a 0x1c52078c00d0006 0x25f427580cd008a 0x3c22e2c3cb008b))) (q (q (w 0x8440dd40f184ce 0x99c1304211842e 0x1a22130c4250856 0x274a30ec41b0842) (w 0x30c130462184ce 0x281c1d0890a84c3 0x18c600184870492 0x14c42f683850249)) (q (w 0x135c279839b0f7a 0xeb446286308a63 0x1d0c00182610856 0x36001800d01e2) (w 0x3413380030681 0x10cc46a8760801b 0xf2c26b804481e3 0xc006846304ce))))) (q (q (q (q (w 0x1163c6825e801b 0x154c11781630375 0x3c2130c5ed04be 0x49c23740f18856) (w 0x9de09a82768683 0x2232318c0590ff1 0xe043dd4633872e 0x1d921c0c5750b6a)) (q (w 0x154442446498856 0x10844ef464d8aa6 0x10f616a843c8cab 0x19762f6829f1021) (w 0x6ea337c1d302b1 0x143c24b40918122 0x4ec40f450f8926 0x20b2350c4bf026a))) (q (q (w 0x152c3ec46b38186 0x13cc3d08881080a 0x1b164da83c28d83 0x8a364c44f130d) (w 0x230a011c54b01b2 0x215a379c5110a26 0x7bc2994711842a 0x1c6e43d81ba8a67)) (q (w 0xa8415485190d75 0x7e60fc85328d77 0x294c24a81cb0a75 0x294c0e584948a67) (w 0x15dc20f859a8397 0x169c15788028e3b 0x24040dd47278b56 0x1e062a585790ee7)))) (q (q (q (w 0x1fca355c4d50d55 0x4923c1c5c909aa 0xfc4d2478f8bda 0x294c249849503a6) (w 0x1e6e27984c90922 0x1d0c1d680f10ec9 0x3c63c1879b0e9a 0x109c29a850509b9)) (q (w 0xaa401f82ef0696 0x294c24984950396 0x10cc27984c90922 0x16fc3b084330ae6) (w 0x1e0c1d6874301e2 0x173421287a081e3 0xf1c17282348ae7 0x10ac23b4235875a))) (q (q (w 0x8d406182f9079e 0x152c52984c90e9a 0xeb421282a90ef2 0x3c42b985cd09e6) (w 0x2562078c7830dea 0x77408442358992 0x11de2f6859c83bb 0x3ba1c7c38f08e1)) (q (w 0x17b438d479b84d6 0x5f238dc59b0a02 0x88c2fb479d88ae 0x1e8e0b9818e8f3f) (w 0x1fe2287c2ef0a1d 0x1ea625b84b502ea 0x17b40dd822f106d 0x147628e886a8f63)))))) (q (q (q (q (q (w 0x20923dcc13f0479 0xb1423747bb81a6 0x1f462a7883e8f7b 0x2fe05f84010775) (w 0xa2e11787eb0516 0x1c52200c063030d 0x114c38b47d780d6 0x1f6611487dc8e2f)) (q (w 0x283a314c2670c51 0x99c48447dd8b9a 0x9de09d82768fc3 0x7422cbc5830b2d) (w 0x16fc35d41d1853a 0x93612685f48d77 0x2472059c4d10165 0x238c2e042d785ae))) (q (q (w 0x164606685908b83 0x1c6a16bc8e305ad 0x4dc32e45f58542 0x9940fa825b1052) (w 0x6ea0fac0f10452 0x17d42a5857901b2 0x7d649c81f48cbb 0x8aa38dc54f04bd)) (q (w 0x12fc2e2422b888a 0x3c413381f5001a 0x8ac29886888b8b 0x281c2e6841b0842) (w 0x1b0c13385c50046 0x7d4078800d097e 0x224c216400d8e6a 0x3f409040238bda)))) (q (q (q (w 0x7d603880e881e3 0x205a298c22f0421 0x131c37145c5858a 0x1fbe00680030fd3) (w 0x1f3c26e83690b81 0x166c2b383ad0866 0x72c38087ee8fe7 0x13cc0068003097e)) (q (w 0x1e0449d47018922 0x124c17289e3053e 0x1e06248890109e6 0x1c063f785bf0e01) (w 0x1b0414f81f902c5 0x1fa20b1c4f30922 0xeb438081630b7e 0x3400186a1097e))) (q (q (w 0x7e600680030c8a 0x74c3f984c70dad 0x101411a849d037a 0x124424982e50786) (w 0xeb400184bf09e6 0x1e020fcc00d03f2 0x3400184bf0d42 0x12440fc8a53075a)) (q (w 0x13cc0068003097e 0x1c062a9825883f3 0x3400181f90c89 0x1244385823483f3) (w 0x13cc25f86450e17 0x1e040b186448f03 0xeb40fc85cd0d82 0x3400186a1097e))))) (q (q (q (q (w 0x21ac0fe859c82c7 0x97c15685ac83f3 0x12e425d85530a0a 0x12ee21987cf05e2) (w 0x1972059c2670165 0xb941e184050c1e 0x12fc1d680d90926 0x58c13b84f30006)) (q (w 0x99c380400d801a 0x2d415089fc81b3 0x152c06c85ed0576 0x58c13b83ad001a) (w 0x366260873c801b 0x6ea0b1c4c10ddd 0x1b2a13bc29f117e 0xa7e09b813b11f6))) (q (q (w 0x191a0b3c04702cd 0x167626484f30e16 0x183e23b82a1104d 0x11da32ec20511fd) (w 0x23c09244778f7e 0x4941ba80ac8d43 0x7c40dd46c1811e 0x1bbe0b689fe83e3)) (q (w 0xab4282877504bd 0x12ec29f87710b4e 0xb7c35344bb8866 0x89405c46a785c6) (w 0x1fbe117825e8f03 0xb423f9c223047d 0x1ff614a8243037e 0x12ea400c20d0311)))) (q (q (q (w 0x34390480982da 0x12ee25d87209017 0x188a35dc6bb0f59 0x32a408c23d027e) (w 0x32e00285d30bd6 0x32c4d883b507a1 0xf46133848e876b 0x124a247c0890151)) (q (w 0x13242ce82350caa 0xf2c059878b0922 0x3439086ad0b06 0x17ae30481288b3b) (w 0x1c2a304c17704b9 0x1c2e27986558992 0x1b0408e83ff0249 0xe5c19043ff811a))) (q (q (w 0x1b0622189768643 0x1e841df854b1359 0x13542798779114e 0x9de15282769027) (w 0x2002152c21d033d 0x7bc12f480180ce 0x205610a81ba83df 0x10620b3c1670305)) (q (w 0x1ac073441992e6 0x207e471875a902f 0x14362d381ed0a19 0xf523b8c53f0ee2) (w 0x1d9417c85430362 0xf5610a83fe8363 0x1d221ffc2630499 0xbaa2a1c75b0262)))))))) (q (q (q (q (q (q (q (w 0x9e18e8319004e 0x1d42411c2f10951 0xac416548258982 0x83c2ef862a904f) (w 0x1e00385f0841f 0x18ae3be840f0e49 0x1d6c15f85430eae 0xe8c12989668a87)) (q (w 0x1d5c15b87df0de2 0x14442e3867f0b72 0x1d2427286bd09be 0x150c39f875b0892) (w 0x16c42b043a38e66 0x21da2a1c77504ba 0x56c25545b184d6 0x138c27082f114ce))) (q (q (w 0x1f7c37844ab8892 0x1dd622e88d68cff 0x98c37887df0eae 0x1d6a414c4e509be) (w 0x12ac4eb47758eea 0x18ac39f44ab87c6 0x20a43ba87570956 0xe8e399875b0746)) (q (w 0x139426f82630cfd 0x1bc44b587668957 0x1d5c25584e10dba 0x183c21380148957) (w 0x1af40b983050806 0x97402d86530a9e 0x492307c2590462 0xf7c307888306fe)))) (q (q (q (w 0x155412e84ab0856 0x203c2cf881f04b2 0x492307c4e109ca 0x28442aa86c9008a) (w 0x1161f187990b9a 0x8342a488f10789 0xf7c34983ab024e 0x109c00a830511ea)) (q (w 0x1fc0698113080a 0xa8421681770ca6 0x139435e81f700ae 0x7de201872509c6) (w 0xa34271c1271075 0x20400381130d26 0x194c1868015084e 0xf7c071805906fe))) (q (q (w 0x7dc12f855507b2 0x100c090812501f2 0x10ac15680450e7e 0x99c37888e30b52) (w 0x12ac30782630f56 0x11627084e50d7a 0xe8a0fbc5131151 0x32a1d1c733008a)) (q (w 0x32e00285db0ca2 0x120a255c5cf0e89 0x25a1bcc44f06f2 0x48408e838300a2) (w 0x138620d848480a3 0x1baa272c41b0ef5 0x197a307c6e9001a 0x87c2d4462b801a))))) (q (q (q (q (w 0x12540ea8a528cff 0x240c00685ee8d27 0x138622084e08d93 0x1b7630b805b0f49) (w 0xf623abc29b0f71 0x1dd62a685671182 0x3023bdc409064d 0x5d434347ab8462)) (q (w 0x125a3dcc26b04b6 0x12ec499480f8996 0x5d4265887707ce 0xf225dc26b0d0e) (w 0x150c0ba865f0076 0x9ac3dc82310aa6 0x16d22a1c4bb0e5a 0x1e4c2a78255095a))) (q (q (w 0x1cb42d885430ab6 0x12b613587b90976 0x12ee13589dd0e59 0x21e20fcc1ab03f1) (w 0x12b4075454387ce 0x21d412c44ad84d6 0x1cac25689330866 0x12ec2a18721128e)) (q (w 0x14144f5455b84d6 0x12ec2ad85530616 0x1c844a3872b0996 0x12b413589330a86) (w 0x10cc095872c895b 0x9ac21987c50856 0x21a444d8a7a8977 0x1314135895d0e5a)))) (q (q (q (w 0x150e25d84ad0e46 0x8c410c8a010cbd 0x1ab431482590dce 0x197a2adc4db04d6) (w 0x9542cc87e1143a 0x9563568231045e 0x1d40d081d5015d 0x7561c483970d16)) (q (w 0x136c0ea84bb08e1 0x75613585430da6 0x12ee0938a850d15 0x197a28ac6ad0a29) (w 0x75225dc4bb09d6 0x5ac28a84bb0432 0x136c2ad825504b6 0x7562a186d304d6))) (q (q (w 0x9561f385cf0abd 0x75612a81d50e41 0xc407785e90cbd 0x1c7c256826b061e) (w 0x1d92018c1d51266 0x126a0eac3b3086e 0x8fc09e85410fb6 0x147a1d9c2970486)) (q (w 0x12e2256c3290696 0x263225dc1370276 0x9ac3df451589aa 0x13cc11a451f8d86) (w 0x156e13187be8a87 0x150a2dac2670f7d 0x27222f4c6c7026a 0xa7a361c1370272)))))) (q (q (q (q (q (w 0x4ec25b85051156 0x1ae42f486c3026e 0x4dc00c8250853f 0xd1405842518276) (w 0xd161a484148163 0x1ae221dc5930875 0x22aa14fc29f0992 0x112c4c045939392)) (q (w 0x1304001865e8d73 0xa7c009801d0032 0xbd418c451f8a3e 0x4c32f436186c2) (w 0x1a8a361c019003a 0x4d4444455b8ab6 0x141c21d46e78276 0x1da42ec84130816))) (q (q (w 0x1b1c14b87c11156 0xbbc4c486cb0dce 0x97c15686bd0d52 0x1b0c14f8139026e) (w 0x37c08446a98026 0xe9405580af022a 0x80c106802100fa 0x160c14b82ab0596)) (q (w 0x4c00e81b7035a 0x6de15682330032 0x8405581150215 0x1c64101820d0186) (w 0x64009801d0596 0x38c0894115855a 0x454146859b0faa 0xb941a5835706a6)))) (q (q (q (w 0x6dc36386e709fe 0x196c3548329061a 0x4e412f87bf0b6a 0x199c14f849d026e) (w 0x1b0c00c8013003a 0xdfc1c289e8822b 0x3140324139824a 0x147c08a855a80cb)) (q (w 0x3141d883c4822b 0xa7e1b9830c836f 0x2142155c3e70abd 0xb2a09dc13b026a) (w 0xb7c1ef43859392 0x1ec084451f85c2 0x16d644f81768ab7 0x287c24c81d310c9))) (q (q (w 0x8fc06381428d53 0x1af61478223047a 0x1b0e038806b0ccd 0x124a365c30503ed) (w 0xb4238cc4d509ea 0x9723dcc1c90386 0x9fc08947bf8bda 0x11044dd427f8216)) (q (w 0x12fc17283b28f8b 0x203a1d9c0030f5e 0xf9413747d58922 0x14e62e38538901f) (w 0x20a6207833f08e5 0xfdc1ba834d010d 0xe841cd804a86eb 0x20ae2aa879887ef))))) (q (q (q (q (w 0x21a416c2ad04b2 0xe944934837883e 0x1bda41fc07d1077 0x270404348479272) (w 0x109c342841f042a 0x135414682a109c6 0x1b3435186ab077e 0x17243c486f7108e)) (q (w 0xe8404343bf8dee 0x183c37b46ab8736 0x211c1f0855e908f 0x1bdc1df86ed0b96) (w 0x21740258484877f 0xdfc4e8404b90e6 0x211e05f82888b97 0xc02424c50510e1))) (q (q (w 0xe7c252484f89ea 0x1296202838908e6 0x20dc25284250dd9 0x1c3c36644a5869a) (w 0x1a9a387c163098e 0x1b343d384eb07a2 0xf7c0b18309098e 0x1c3c37c81950dd6)) (q (w 0xdd420283890d46 0x10a41fc86ed097e 0x1fe21e8c4a5069a 0xf42387c6170dba) (w 0x65437c43d187ee 0x3340698336906f 0x47c18480a50212 0x1a8c3e0828d07be)))) (q (q (q (w 0xdd437b83f907fa 0x10a419983a9080a 0x2961fb84a5069a 0x29437c85111079) (w 0xd341fb842907f6 0x1ba2052c375094a 0x294428c6eb0006 0x22408f40a587a2)) (q (w 0xff41fc83df053e 0xd341ba839f010e 0xccc21440a5814a 0x118c05283a910af) (w 0x12a052c4a5069a 0x294376847f08f6 0x1ddc1eb404b86ea 0xf440258850814b))) (q (q (w 0xea61fb86ec8097 0x2961bb83730149 0x1bd21bbc5270b65 0x1b121e8c04b0abe) (w 0x1bac3b68523075a 0x1ba41f280e30cf6 0x7f41fe84050d46 0xfec1bb85b70b66)) (q (w 0xf441ba804b0dea 0x1bd41ba83770ac2 0x26ea1bbc3fb0096 0x65437543d187ca) (w 0xe241bb86f907a2 0x1bd41d48375080a 0xea423184290096 0x1bd41df8583069a))))))) (q (q (q (q (q (q (w 0x170c41b41958096 0x1bd41d484050712 0x215a0cac1950096 0xf440434377869a) (w 0x118c0ca86eb06ee 0x1bd41df85830752 0x12e1a683750096 0x21a013c637004d)) (q (w 0xf7a0cac45508b6 0x2041ae43758756 0x6ec15a87ee8103 0xdde35182150436) (w 0xea628b845911a5 0x1b2a1e8c2e71069 0x14342d543d78992 0x169c1b4831887ef))) (q (q (w 0x123a1fdc4350716 0x124181442980d6 0x11b2181c319063e 0x121223dc4350716) (w 0xaf223fc4890096 0xa0c0f842bd8aea 0xe41ab82ee8507 0x123e13886e08073)) (q (w 0x7c613e81cd03e1 0xa920fdc1fb06b9 0x246a152c07504e2 0x97a1bdc7f906f6) (w 0x7f60b9886b03fa 0x5c24889f30971 0x94c12540178772 0xcea13ec22904fa)))) (q (q (q (w 0x12441458767048a 0x9161dc854d0022 0x91413e8017096d 0xf200bc491017a) (w 0xa142f38767048e 0x124400b85570512 0x34412740178452 0x6ec0a9849503b6)) (q (w 0x74114849102e6 0x91c04f40bd802e 0x8a40fe825b0376 0x124405e8017003a) (w 0x12540ed824e813f 0x7f40dd40bd82a6 0x7400b809f017a 0x227200bc2290922))) (q (q (w 0xccc12781bb0776 0x12543fc803d09ee 0xa04fc00f02ae 0x27c16f41fd898e) (w 0x12d4435813702ea 0x5c1148491096e 0x54c01e80bc813f 0x218a01ec2290922)) (q (w 0x12440ba84b904c6 0x7f438a40bd8452 0xb742498521109a 0x1a9c32f86670cb6) (w 0x27c00b8491017a 0x164c2f440bd8fb2 0x141405e81370316 0x27e114849d013e))))) (q (q (q (q (w 0x5205ec3091009 0x4de16e82ed0a26 0x169c122c42b0a3d 0xb842ab86f30ace) (w 0x4dc24b81570656 0x141401e81bb0f92 0x12e425a84bb02e6 0x27c05e80170452)) (q (w 0x1f243b941378922 0x55c24b82ed002a 0x5c114803d05be 0x4dc1828491017a) (w 0x4ec4d54017813e 0x124400b8013026a 0x3436a40138992 0x54c51940178da6))) (q (q (w 0x1bd400186ea807b 0x3439b409f8dd2 0xd440fd41378e52 0x4ee1ac835b06ae) (w 0x17dc19385eb0f71 0xfb43e64153800a 0x16ac2d481e506da 0xd242c188c70596)) (q (w 0xa5c3e085690fbe 0x7ee117865682af 0x91e194832d08c1 0x13cc18086af0a85) (w 0xf341a487ca849f 0xfb42b487c10b1a 0x1da41b685690b1e 0x13040c5427d9156)))) (q (q (q (w 0xa1618286b88317 0x1632144c7c50739 0xa2e14c82cb0386 0x2c43f8834313c9) (w 0x7b60f688708163 0x3ec09143338ed2 0x7de26481f68677 0xa92052c4590149)) (q (w 0x117c09c42a589b6 0xd461aa84ac8273 0x1d3a1abc9971281 0x4bc05a43598982) (w 0xf040d4412f8296 0x121a0d4c29705ca 0x185a1adc41d088a 0x7c00d801505be))) (q (q (w 0x15ec360439d9186 0x1acc24d43cd8b8e 0x6420a6c14d05b2 0xce40a6828d09de) (w 0xb6615b8a04829b 0x1fec1cd83a10739 0x167c25f8511079a 0x16da0d6c1ad0b8e)) (q (w 0x110c0cd81a104a6 0xbbc00a80350af6 0x52c29d839b0742 0x191410c84f7016a) (w 0x66e2e384bf035a 0x66c2cf818b056d 0x11440cd88ad0006 0x171c001859f0316)))))) (q (q (q (q (q (w 0x225452285488317 0x12fc1e586ee8337 0x641e580b2835b 0x2ce26386e08033) (w 0x94e26380130d99 0x94c00683b30165 0x231c19343398006 0xfdc2a48437046e)) (q (w 0x140768675025a 0x12f40da82530672 0x10c24e83ad0ad2 0xc00680190166) (w 0x62c00180190fd2 0x1fc44bd84f08033 0x31407680cb0cda 0x10f2096c569018e))) (q (q (w 0x102c37d819b016e 0xeb43d783c50626 0xa05bc003097a 0x66e2488019035a) (w 0x10b40de84f10fbd 0x94c31289010cca 0x12f40cd869f0db6 0x12fc2b481b5086e)) (q (w 0x10ac00184c70922 0x1b8a0cdc3ad079e 0xbec0cd81ad8dde 0xc25f83cb098e) (w 0x2424880190316 0x66e37786da8013 0x15a43d782d5016d 0x94a05bc3ad036a)))) (q (q (q (w 0x12fc0d642378dde 0xf2c0c584910032 0x8da0d6c003098e 0xf2c0cd80b7025a) (w 0x14248849d097e 0xeb40da8003098e 0x640d68569097a 0x1bbc05940098012)) (q (w 0xc25f84910796 0x2600680090032 0x1cc02880f90ce1 0x188430382db0132) (w 0xab415882af02a6 0x55c3ef80c3065e 0x118c13383b3052e 0x1d240da8569097a))) (q (q (w 0x19140a681630e0e 0x341ac83ad097e 0xc260818b104a 0xb841ed40098012) (w 0xfb42c7401985be 0xe4431740518ad6 0x21427e835c8133 0x44c0e98040816f)) (q (w 0x4b61a6834b04fe 0xc020a6c4d5134d 0x34391415385da 0x139c014418b8e62) (w 0x62c20184250742 0x112c2e68425090e 0xd8c43840298316 0x26c0dd419b86ca))))) (q (q (q (q (w 0x6b638087b30137 0x26e2a9822f0135 0x6b612c822f0359 0x122211bc45701e1) (w 0x12ac15540a5814a 0x243af42ab88c6 0x12fc40442d58556 0xb543a2875f0006)) (q (w 0x1d7c3b180030166 0x18a4064897c85b7 0x127c50a82ad09d6 0xb543a283cb0fc6) (w 0xc26186e104ce 0x1d8c16d874f0ebe 0x1b1c15f81ac8193 0xc05982670192))) (q (q (w 0x35412640b38ebe 0x32605983bf04ca 0x6b62bd84570b6d 0x29a132c95d0ec5) (w 0x15c10d807b00a6 0x96c4ab85ed02ee 0x9ac2a984910e02 0x23ac442835085b7)) (q (w 0x125444f8591015e 0xd4c123834b0396 0x145401c82ef06aa 0x72e135896105b6) (w 0xb543a284ed0d31 0xf2c36381ca848f 0x2cc06482470466 0xb543a284330b3e)))) (q (q (q (w 0x1354059826b04ca 0x217c3a740c98166 0x123c06680e68397 0x91e05980c902f2) (w 0x5e4247821d1405 0x2cc06484db00ea 0xb6c0b5866085b7 0x32403a82a5048e)) (q (w 0x27e423842478166 0x10cc12382d50e8a 0x2cc16a8745103a 0x10cc3b281ca848f) (w 0x91c16a8745075a 0x2cc0648179091e 0x3240bc848f04ca 0x5b406441cb8166))) (q (q (w 0x1d141d684330902 0x1a64152826505aa 0x3240bc848f024e 0x72c16a87450166) (w 0xedc22a83de8167 0x72e1f684188193 0xbe4219895114f5 0x35c06785fc848f)) (q (w 0xec421e40cf8452 0x35e1e483c5075e 0x99620584130c95 0x21a152c4330665) (w 0x205216ac7c51346 0xa3408442db8436 0xc4e194885685f7 0x1702199c26b12b9))))))))) (q (q (q (q (q (q (q (q (w 0x1bf417c8477037a 0x10cc3f1826b05e6 0x95437683bf0ad2 0x25e41f286eb0dd2) (w 0xbcc19986f885e7 0x8c271868485e7 0xc9c2788a888673 0x1ee40c843558cda)) (q (w 0xd7603d884486b3 0xd163e083450321 0x17da1cec0090dd1 0x55411a43b3953e) (w 0xee427a867914a6 0xf5c06483df010e 0x32624884c9017a 0x54e27a81530c9d))) (q (q (w 0xa1404386a30896 0x8d637683e30f8a 0x1bac179839d0de9 0x177a11ac6ed046a) (w 0x10ac33287690562 0x21c19e815309e2 0x1be437886a307ae 0xa163de876882a7)) (q (w 0x236c04f89c702a5 0x1ba420787f111b2 0x8d437c856905e6 0xbcc37a817904a6) (w 0x15543d185f482a7 0x1c2c2cd439d8a9a 0x2ec08943b789fe 0x12bc1508493021e)))) (q (q (q (w 0xedc2a7871b0f46 0x265c04384ff0276 0x12441ce892107b6 0x183c4e381790d46) (w 0xaec3ba85f48177 0x1be435180bb055a 0x1bda05dc6f70c1e 0x54c05d8153049e)) (q (w 0x6f43e683b28177 0x150c17286ff125a 0x197404c88bb0b2e 0x5e424e86e50de2) (w 0x33433c413b8dd2 0x1324003803f017a 0x1a8c2cb8543049e 0x1a14248860f093a))) (q (q (w 0x5e4129813b024e 0xbcc37a82350df2 0x32417880b0800f 0xa14215842f100e) (w 0x1bc41f4825308f6 0x1d0423181790dca 0x1ba420787f111b2 0x1be42b482f30dea)) (q (w 0x1c37b80bb046a 0x13440fc809a800f 0x1b343d385a10d46 0x283424a4007800e) (w 0xdec1b9857d09ee 0x132430b870f02e6 0x1a8c24887a50dba 0x2ee0038511000e))))) (q (q (q (q (w 0x4b41a98a0d0081 0x15f404380830226 0x12bc18280e501c6 0xf641ef825902e6) (w 0x153c2a686a30e36 0x103c2c7828d0af6 0x1ba42dc85c70dda 0x14442dd85670176)) (q (w 0x117400381310dee 0x19e2041c0bb000e 0x9640ba80e31072 0x193c2dd854f0e36) (w 0x1c351851108ba 0x1c15f80bb0106 0x20e1338176800f 0x21e202840f0621))) (q (q (w 0x15543ca80831311 0x145c28c830d07be 0xc344f4408388ba 0x1a1404480830272) (w 0xafc0438125044e 0x20e00386f908ba 0x11742e383e308fd 0x21c04186ec810f)) (q (w 0xd4409740838df2 0x17b42cc84d7016a 0x181c2cf86a3056a 0x962043c00704ce) (w 0x181c35180870136 0xa3419c408784ce 0x1e242fa859b0356 0x1a8c202840f0dee)))) (q (q (q (w 0x5540448678816b 0x13dc02584991082 0x30c011821b0d52 0xf0c1e2868505ca) (w 0x15441dc80b5044e 0x12e351854d0756 0xc340358059014d 0x8c03d821b11e6)) (q (w 0x164190868480b3 0x1b3402583df05e2 0x1c35186ed010e 0x12e179809f0106) (w 0x1fc4019803510fd 0xb5433c80d301d2 0x10143cc85511372 0x173437b83e30906))) (q (q (w 0x1f1423f8a1b0d56 0x27c041804b07c6 0x34c0fa404b85e6 0x1644a4867880b3) (w 0x8744b283768107 0x1d43044087800e 0x2ac057811b01ca 0x249c2148083010e)) (q (w 0x13b434283a500fa 0x10ac22581950dda 0xbcc003809f0096 0x1c17986f502c6) (w 0xd0c2c540078dd2 0x20f2025c41108da 0x1c2c3d040838afa 0x16e40f88536810f)))))) (q (q (q (q (q (w 0x240c22685170736 0x13cc440841b0842 0x27e2ba86b1140e 0x1a055c44d0961) (w 0x2cc39540b58026 0xa4c46540bb8e72 0x46e22989ba8193 0x4b60bb89650861)) (q (w 0x4be09083830239 0x1cb2098c44909a5 0x1c8a09dc73b0012 0x58e39881538012) (w 0x6440bac1c70485 0x202c39741958536 0x7d62b487de8357 0x1db424a81db03b9))) (q (q (w 0x776127881283b7 0x2ea0fcc03f0731 0x168211ac84b07ca 0x132c11a409b8136) (w 0x14ac06d809a846b 0x132c480826913c2 0x8844de409b8922 0x36e09e8013000e)) (q (w 0xfc17783530225 0x124c24a86550d26 0xc2c135885f0a42 0x210c06184910996) (w 0x4c0038297081e 0x132c185809b0062 0x206a11ac2350922 0x24e40ee42538352)))) (q (q (q (w 0x8d611a81dd8b92 0x1d12134c2ed0029 0x7d43a342858556 0xdfc0fb41f5800e) (w 0x11d420e833b002a 0x6ec0fa85ed04fe 0x13dc09a80690076 0x1f5428a871909de)) (q (w 0x2404267801312c6 0x77414284910996 0x12540fc85328077 0x774009827e826b) (w 0x13dc27a8a510072 0x132c00985cf026a 0xfe44b641f58922 0xa0408441f98afe))) (q (q (w 0x7d40fc83bb0fd6 0xbbc1178011108e 0x13dc27a81bb14a2 0x173c01c8251026a) (w 0x132c480801307c2 0x36c2ab40118922 0xcb40888581017e 0x6bc1e382ef0186)) (q (w 0x12545298655007e 0x1cbc1d687df09de 0x1d1c39085690996 0xb940088491099e) (w 0x1c0ee82850076 0x8d42d889af0026 0x4404d89ca8023 0x4e14c836e8023))))) (q (q (q (q (w 0xee22582890905 0x26e20f84270bdd 0x2fe00689ed0165 0x3a402c806b05c1) (w 0xa5c129884281b7 0x72c2384111881e 0x6be2de82bc826b 0x72e04682c10245)) (q (w 0x72c0e8829d0ab5 0x742068c0d101f2 0x7760e5810900f6 0x7d614d83350b19) (w 0x1f9a0fcc3dd1005 0x8d62d985370ace 0x1d72128c45f0f39 0x117c350425388be))) (q (q (w 0xa16270817c8503 0xa7a144c3d70c89 0x1ec42080a700aa 0xc36a42ab8b96) (w 0x1dbc3f842bd8da6 0x15a420780b10e82 0x2ac2160c435085e 0x103c36942d586b2)) (q (w 0xa5c13c87de85e7 0x5f4210847c8617 0x170c504430d90e6 0xa5c3fa86d28623) (w 0xc4637083110dc6 0xc4400384d5101d 0x6a42ae87928623 0x103c14b88431246)))) (q (q (q (w 0x1b6417c87e30dc6 0x6cc0bb83218022 0x1f432d80f90212 0x4411981270d06) (w 0xc4436a86e10da6 0xcb613588168367 0x26dc09386830366 0x1c409683208367)) (q (w 0x444db81b3001e 0x1b8436983110daa 0x3e093868300fa 0x234054834b1335) (w 0x1a7c038815103a2 0x1924068412d80fa 0x1f8c371812d0cb6 0x4436c869f05f2))) (q (q (w 0x9b4068c817075a 0x49c341800f000e 0x1b4c18886d50ab2 0x9ac2da8792801f) (w 0xa5c42180650086 0x4b620780110d9e 0x1a0a0a8c40f044d 0x1564136815101a2)) (q (w 0x1b3c514812d000e 0x1b8c19e842b0db6 0x1b6417c846f0fc6 0x3c370840f0022) (w 0x3e18886d50da6 0x1a068c0bf0da9 0xa5c421415181aa 0x35606a80070367))))))) (q (q (q (q (q (q (w 0x1b4c00780c301a1 0x103c06a400f8622 0x34636980c30dc2 0x8fa06ac45b02f9) (w 0xb440f187fd0f3e 0x102423741e3859a 0x9444ad86e284db 0x3c36980110db2)) (q (w 0x7d2128c3110daa 0x8c34141f58a8e 0x1b8219ac20b0643 0xcb432d42f385e6) (w 0x266a196c1270d06 0x73413f83d305ca 0x1c403c87bb014e 0x1b4c1898591065a))) (q (q (w 0x1b541288463011e 0x1a0c17980d10622 0x7c405341cd824e 0x1a7c3d841238246) (w 0x10417283ee865b 0x48c046832d03a6 0x1a7c03880790212 0x42636a80fd0d06)) (q (w 0x2241fc87ab0cb5 0x1b4c084811f03b2 0x3f409386830d3e 0x3c37081cd02fa) (w 0x426128831101a2 0x1c0d182a303b9 0x1a0c514812d0b86 0x1b6c36782270132)))) (q (q (q (w 0x1f8c371846f0d3e 0x15ec00886d905f2 0x1b6417c87e30dc6 0x1b5436980fd0022) (w 0x170c4c840fd82fa 0x3f440686e3057e 0x9441798109001e 0xc4436a86e101a2)) (q (w 0x34615f81ac801f 0xb443ef81bf04f1 0xa8207ec2950f72 0x17bc3d6807d124e) (w 0xe9c2e6824906b6 0x1a084c4250d5a 0x98c00341238496 0x68e1148006825b))) (q (q (w 0x1a0acc23302b1 0x93400341cd854e 0x76614e800683a7 0x1a114c8b5000d) (w 0x17cc003422d845a 0x93651080068497 0x1a128c735000d 0x8cc2ce41d183a2)) (q (w 0x9de13b800684c7 0x9fa13cc2330a29 0x8cc337427f8466 0x1a61198068853b) (w 0x21a01ec03d000d 0x29dc00340878466 0x33e06780068547 0x1a137c26f000d))))) (q (q (q (q (w 0x8cc28742a787fe 0x1e0ee80068467 0x10ea08dc3e30235 0x15a42d4876906da) (w 0x31c016824283bb 0x6e606981b8805b 0x7460ec885b03a1 0x762009c2910025)) (q (w 0x62003c0070396 0x70c0c841cb822a 0x70e09f829b0306 0x97a059c00d0165) (w 0x112405242f39056 0x3bc06686c2814b 0x4fc4ce432d81d6 0x21cc30e848a8673))) (q (q (w 0x34c066832a8677 0xd2e1a484f08687 0xd4614b858f0fbe 0x1cda1acc15103a5) (w 0x103c13a435b84aa 0xdee2b1873686ef 0x5ac12d8531032d 0x1ac450980cd0cce)) (q (w 0x1f821c1c96100ea 0x96c117821109b2 0x284c066866702d6 0x1d43588383029e) (w 0x1ce2108c73704e2 0x1cbc499840f1272 0x11cc39b837b06b6 0x8443468397024e)))) (q (q (q (w 0x1cda108c35b0e5e 0x1fdc333437b8f06 0x44358881710da 0x1cdc13589610422) (w 0x1cbc207871e8707 0xe0a1ccc73906b6 0x138c34681b30186 0xdec39c82970732)) (q (w 0x84436a835b0e5e 0xd6613583588423 0xa9a108c7370422 0xd2c551435b82a2) (w 0x2d436c434b834a 0xb5616a82cc86f7 0x17921c1c5c712fd 0x10bc13640498092))) (q (q (w 0x245c0f687b484db 0x199433588070bbe 0x7b62c484f108f6 0x7b206ac45501a9) (w 0x172440943998392 0xece14787f2873b 0xe7400788530dad 0xde444143b789aa)) (q (w 0x1da415686b905e6 0x1b4c00486d507c6 0x1ef42d542f38dbe 0xbcc36b8741081e) (w 0x7e2179c6d30ad2 0xa5416284dd1176 0x261438841f9851a 0x19435f868305fa)))))) (q (q (q (q (q (w 0x6f410584bf0782 0x200c29a81e30c86 0x1a7c36d850506ca 0x80c1c486d30d9e) (w 0x8f40df87048417 0xb4410585a70a82 0x22ec237847107ba 0x82e36988e50db6)) (q (w 0xa84011883f01a9 0x1b54370869f0552 0x14ba06ac6d30166 0xd962f8817701c6) (w 0x2340b8893f0239 0x15343e8871b06ca 0x1a0c06a859b0f76 0x7e4016820b024e))) (q (q (w 0x1a7c15682b104a2 0x2cc36a88e50dc2 0x7e636786d3093a 0x35609380d50d05) (w 0x82e2cd828d059a 0x1b840fc85ab0ace 0x24f42a6879883f3 0x1b5427981f90dae)) (q (w 0xedc17980b30dc2 0x1b5a0fcc49d0da6 0xe620a6c14d0622 0x103c3f8804b04e6) (w 0x9ce2b487690e82 0xbce214894b015d 0x1e403d84170cb5 0x164415c82db05e6)))) (q (q (q (w 0xaf2188c69f08ba 0x49c34183110c8a 0x103c236846f0712 0x1b8c24e83230dc2) (w 0x5f21b2c6d303f2 0x1e1c22c845309fe 0x1b7c00781af002e 0x7e4371869f06ca)) (q (w 0x11241d08486835f 0x46c099817c86cb 0x1b8c2e3836507c6 0x6bc36b81f90267) (w 0x2412a86de835f 0x257c36a41f98da6 0x9da0d7c6d3035e 0x1f743db808703e6))) (q (q (w 0x1244264834f0b9a 0x2422586d4810f 0x1b440be41f38da6 0x132428883cd0b8e) (w 0x1b4c00486d507ae 0x25a13bc0110dbe 0x2f432781250076 0x1da40f982ad1202)) (q (w 0xf5c26484910d3e 0x1b4c00486d507c6 0x6bc36c80110dbe 0x173404382848077) (w 0xf5c1f1803b0dc2 0x1b4c34f80090daa 0x6bc36c80110dbe 0x249c4aa85f08077))))) (q (q (q (q (w 0xfc177834f0852 0x13b418086830072 0x9cc37084f30a86 0x1a7c36d803b0dae) (w 0x132436984910d9e 0xd0201dc1af0db2 0xc42043c6d3081e 0x1e4423686d50712)) (q (w 0x21c34186d3081e 0x9dc37082f10dae 0xec37183230c2e 0x2d201dc1af0db2) (w 0x21e37086d30222 0xfc2c880bd0cb5 0x124427984930a86 0xfe01d842b010e))) (q (q (w 0x124443587ed0375 0x1a7c27b84f502fa 0x21e24884b5060a 0x125447583e31435) (w 0xec21580870926 0x124451f803f0dae 0x120c2948484810f 0x1b5c01d842b07c6)) (q (w 0xfe2648087007e 0x13cc2cd81e11299 0x16a43708567043e 0x1b6428482b11156) (w 0xe740a64087807e 0x6fc11e81cc812f 0xf4414685f70596 0x15042b3853f0b36)))) (q (q (q (w 0x1b4c36786db0b52 0x17dc0de8334829b 0x1a7c36d82c70132 0xb420d7c6d30d9e) (w 0x35614681af01aa 0x1c6c1ef815b1045 0xab406a859b0a9a 0x1b7c2608a9f029a)) (q (w 0xc6206ac5830db2 0x200c0a6c2e70722 0x172c09285ed037a 0x153426083df05e2) (w 0x10bc36986cf0d3e 0x6be21586d90dbe 0x1af43d380cf03a5 0x245c30881af034a))) (q (q (w 0x15341ef82f1029a 0x10ac367869f0db6 0x1b4c36c86df0982 0x10ac06a85a50416) (w 0xec21a842f0b06 0x25c36f84c1010e 0x33e279803f0db2 0x15dc2e683e30619)) (q (w 0x33e06786d7140e 0x942f08a4d0e19 0xe443e9831f0762 0x72406b880705ce) (w 0x1d0416087f105fa 0x13042178435081e 0xbf455340d58ad2 0xcfc05883b1063e)))))))) (q (q (q (q (q (q (q (w 0x175c27883c90786 0xc720d7c4c10fe2 0xd9c1b184a902ca 0x104c1f681471006) (w 0x188c3368615035e 0xa4414c80130c3e 0x68c47b41478982 0xa2c15685a50952)) (q (w 0x2a7a0d7c569032a 0x72640381a706da 0xd9c55783c1035d 0x1f0420981c90876) (w 0x3540a3819100a2 0x130404380cf0dc2 0x1b3c36d80970dbe 0x1b641e5803b0da6))) (q (q (w 0x78410f4087807e 0xf444034097919a 0x20641618051038e 0x1b3c36d829704ea) (w 0x14636986e1081e 0x30c0d381df03a1 0xfcc1f88a8911b2 0x1b3c34f86db087e)) (q (w 0x1b8420788db0dc6 0x9438640cf8da6 0xc7c1e483b105fa 0xb9c1e88391029a) (w 0x14406780d5881e 0x1b7c26082270d06 0xec370800f081e 0x21c01f86d90796)))) (q (q (q (w 0x21c37183230da6 0x21c19186e280a3 0x39c14b87a6819f 0x1adc02f858f0186) (w 0x1304251831d0a7a 0x1b84007840f0dbe 0xdb41b3838b019e 0x1b6401d86d300a2)) (q (w 0x21c099403b807e 0x191201dc03b0dae 0x4441bd82bd093a 0xaf400484bf0dae) (w 0x1b4c01d86d50166 0x3c12a86d6807f 0xec00b803f0dbe 0x1f0414b82a6802f))) (q (q (w 0x268c4aa8017080a 0x1094370844707c6 0x5c211841d02fa 0x5f42e380a48077) (w 0xf8c00b8423083a 0x7e436a803b0dc6 0xfe1dc83de8077 0x9d40a186130565)) (q (w 0x1d0429f82c307a2 0x1460d980c7052e 0x1d0402885411305 0x5c20286d3052e) (w 0x2d4028c03b0dae 0x236406a81ec810f 0x236c2b487c10fe2 0x1c08382f2814b))))) (q (q (q (q (w 0xe24125822d08ba 0x1a0c0a8869f08da 0xbca067c405044e 0x5f41a6822d0496) (w 0xaf434f83fd020e 0x1c2c1800f0dbe 0x89c34181510d3e 0xaf4067842b080a)) (q (w 0x1b8c2c1800f0dbe 0x21c36c8645014a 0xc4c20286cf0db6 0x1b7c3698051002e) (w 0xec36b8583001e 0x109c1d4817c800f 0x1b543708017083e 0x3e36980070166))) (q (q (w 0xc740aa80610641 0x126402182fd05c2 0xf0c1e282e500ca 0x1a7c1ef83ab0772) (w 0xf5c36c84f30d9e 0x5f405986d50512 0x1c370841f084e 0x5c202846d0856)) (q (w 0xec36b86d30dbe 0x1774030806480a3 0x1264054813d0d06 0x47c172805f020e) (w 0xdcc1bf8319063a 0x13cc367805105e2 0x107c213817d0512 0x1c05986d50dc2)))) (q (q (q (w 0x5c202846d0856 0xec36b86d30dbe 0xc740b284a680a3 0x154424683df05e2) (w 0xa241eb86d900a2 0x109c0be80b30daa 0x10ac00386e1083e 0x1b6c48c89170c36)) (q (w 0x1b7c00b840508da 0x3c37186cf0da6 0x35a028c03b0dae 0xeac48f406180ca) (w 0x10ac02883d1029a 0x1b7c144840508da 0x1b8c284803b0dae 0x5f41eb86d9001e))) (q (q (w 0x1b8400b841f084e 0x1b4c00380b30daa 0x196c07c811e80a3 0x23c02180878b5e) (w 0x1b6c215891900c2 0xe241af86d30d9e 0x2961cb86830722 0x23c1c38307010d)) (q (w 0xe241cb868308b6 0x2cc36a850500a2 0x5c20f842702fa 0xec36b80070dc2) (w 0x21bc25140518da6 0x2942d3853d0a7e 0xdd41e840878da6 0xbc417e80611232)))))) (q (q (q (q (q (w 0x5f41af86cf0db6 0x11b4215841f084e 0x182052c6d3080a 0xc742548919008e) (w 0x21c23680a5029a 0x1b6c36f828900a2 0xec36b84050d9e 0x5f41eb86d906be)) (q (w 0x1b8400b841f084e 0x1b4c00380b30daa 0x20c2007c00f0dc6 0x1b5400784d507ca) (w 0x1c37086d30166 0x1c12886e0801f 0x131c2004007801e 0x5e2208688801f))) (q (q (w 0x9a01dc1090d15 0xdaa013c6430c96 0x1460cd85070872 0x1fca043c171031d) (w 0x29614888db0782 0x14e2067c4050469 0x9402440d58992 0x1cea012c31f0632)) (q (w 0x2512024c72d001a 0x1a32083c01504d2 0x267a006c68b001a 0x14dc26b82db03de) (w 0x92448183a10da2 0x16ac2d382ad0a0a 0x16542b385770af2 0x1cec27986b10ef2)))) (q (q (q (w 0xc9421585cd013e 0x15dc12489030742 0x15cc2e684250ef2 0x4c46688fe813f) (w 0x9b431f832705aa 0x4e2b481270ba2 0x11ba084c1a1000d 0x1ca2099c099087e)) (q (w 0x209400141478062 0x1bc003414d8ec2 0xf94008830e80df 0x5f626c800682cb) (w 0x285a0c7c19d000d 0xdba0cdc45b08aa 0xb3416882af0412 0x6220cec65d14f2))) (q (q (w 0xc390416782ce 0x1a5c004868a8343 0x22bc2cd41af8d1a 0x2bc07d82da838f) (w 0x73604486868393 0x22c0dd84fb0e39 0x22e07f82db014e 0x2a4143805704bd)) (q (w 0xe9410d82db0506 0x1ac045801b137e 0x8ca045c115021e 0xb8c0a887a10a5a) (w 0x72a053c0cd0f76 0x44c06687bb01c2 0xcdc36480a70392 0x43c3dd808b0686))))) (q (q (q (q (w 0x22e0898115019a 0x1e5a053c11707bd 0x45416e40ff89ae 0x72633086e7021f) (w 0x1a0e8c0ff04f1 0x43c17184c701fe 0x1db4053835c83a7 0x177423680c30712)) (q (w 0x840458405048a 0xa7403481591002 0x13cc24c8007027a 0xb7c08782e301fe) (w 0x74c32f86c905c2 0xcc419583370cc2 0xf8c00c40218392 0xcdc36480210cee))) (q (q (w 0x724198832b0cc2 0x640e886888033 0x198419b810f05c6 0x660e483310656) (w 0x722010c0b30e49 0x116c4d1401d803a 0x22e225819a80d3 0x6e2053c5c70155)) (q (w 0x175405940ab80e2 0x4c62e3813081ff 0x201a0cdc4df034d 0x79404b41a789be) (w 0x6e62078264812f 0x14207ac56901e9 0x9c4003405185fe 0x74610b80068393)))) (q (q (q (w 0x1a0e9c219000d 0x135c00341498292 0x796266800683c3 0x1a0f6c21d000d) (w 0x63400341ef8426 0x1d603a8006831b 0x1a039c073000d 0x99c003406d80da)) (q (w 0x64e0c9800683e7 0x1a0b4c169000d 0x5b4003416f82de 0x52e0a5800682db) (w 0x1a0a7c14f000d 0x664003416b82d6 0x65e0cb80068333 0x5da003c19f000d))) (q (q (w 0x5e40ac417782f2 0x1de0bc807682b3 0x155c2bc824d0375 0x43c171803d0346) (w 0x198400e82e10032 0x10ac139808a8033 0x194c1ef845d0cc6 0xcac17082df05a6)) (q (w 0x64200ec65f0032 0x12e201ec29b0672 0x75c0ac417982da 0x720cfc493092e) (w 0x131c0018667022a 0x5e433841d78cbe 0x199c00184bf0982 0xb7c32f82e3003a))))))) (q (w 0x9ea0bcc1d7022a 0x75e0e4817d07ce 0x170c33185d904dd 0x197c0e4817d0aca) (w 0x5e438a81d70cee 0x198032 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,67),(3,8560118009300832550952),(4,123703179010133),(5,1135026966690889852),(6,139102583390224),(7,544961945942671367),(8,2040039),(9,38388006936217795735076881),(10,119860593524869),(11,74961702855361106359713912),(12,972857792854523944),(13,119860593524871),(14,968362990125498500),(15,119860593524883),(16,8322375767),(17,122057334734993),(18,123616502338688522714783762),(19,17614380552460606562838202940190638096),(20,139103657795686),(21,10773137257317103992836),(22,46733271146501),(23,120960776110213),(24,2039892),(28,1613965),(29,139103321096208),(30,38388006927186405009727496),(31,122060220711059),(34,14429446251),(36,139654957023358),(37,563017030140936269),(40,572025879065714767),(44,14496702597),(48,982956431121395484359301439494),(50,14647097636781151133702),(52,118761685901447),(54,79723788034088),(55,9195020328),(57,9195003944),(58,9731907624),(59,648593671881523241),(64,8707854109071898083461),(65,9408911456360654536866),(67,11946811527),(69,122609976574048),(72,837764099563708551),(74,122059683774639),(75,572014334193311791),(76,53332018831392),(77,139103053660244),(79,139103322161238),(80,34088887328785),(82,562996687296487477),(83,140202833838287),(85,107763146563717),(88,572025879132741702),(89,8322211925),(90,1892404),(91,990906280989720749),(93,16913186940),(94,1044962122311327879),(95,53332153114644),(100,68725651234869),(101,309517049787010546424902369284),(103,633902377916765233071256895613),(104,17181958363),(106,1148544913673683120),(107,3911124121526621863942),(108,1035951067718557792),(109,7969943788434276630673),(118,15089819494550180372486),(120,14899962046),(122,69827377463343),(126,68723033874464),(127,436900846740611104),(131,1044954974143152261),(132,8560118009300698333224),(135,108311694327940),(136,1044903839536947253),(138,163),(141,140202833830103),(145,846777896961998900),(149,140754602934456),(150,1515572),(151,13893091482),(152,1148541614467416226),(153,20937491109218588311316098979652452384),(154,20605184110272661353157096541172285472),(155,139104865665144),(156,140202162643134),(157,1144038014772559993),(161,1315075283132653572),(162,9335043388884110295188),(163,983124),(164,95118829854760),(165,11611185192),(166,9372063008604333727829),(167,11074052136),(168,1220660),(169,1035951617474347095),(171,4686036000755170132021),(172,774709854475821097),(177,1035951623715627110),(178,16711868563),(179,88859885123836129285840932),(180,11745419304),(181,11208286248),(182,15503515688),(183,127004801294376),(186,490925348289355796),(187,1035923583015108649),(188,80273342496889),(189,3837283092687923503141),(190,16712015912),(197,139103657705574),(198,101716705206312),(199,8560118003803140194344),(200,69827377856572),(201,128104312938536),(202,572025875709927444),(203,6789194543930004275240),(204,8560118009300832780328),(205,490934144717930540),(206,15090008667724762652704),(207,8560307171478016008233),(208,1008872843964579927),(209,1466420),(211,4021795574921199894572),(212,8559852246888528388117),(213,139103255052384),(214,140754602909886),(215,1117016417008484368),(216,10847153946333620658216),(217,68725651185684),(218,572025877991931983),(219,50583239565331),(220,309517049787042104611669819408),(221,102266259734690),(224,68725651152941),(225,38388006927186405009727526),(226,1117016417478754424),(227,9335115471768526487716),(228,16711622696),(229,972895726811005060),(230,81923348226132),(232,97318390079528),(233,11879686184),(234,69825901322327),(235,16711950376),(236,103915527094324),(237,1044959369974988948),(238,2576175536713659888931101622157374),(240,1908776),(241,2150158270771006118242927549612052),(242,15638257704),(246,11879456808),(247,11879702568),(248,105016045478050),(249,1515560),(250,563017029201076269),(251,15503843526),(253,105015374389413),(254,66526292647977),(255,1819512527668027438),(256,1071953480082833553),(263,32038674262801896899411984),(264,14362280022),(271,554003234286264358),(275,6510313489),(276,2089012),(277,1117016417612955768),(283,17114554558),(291,6788973833459308699735),(292,139103322210511),(295,16980435165),(297,140204511453374),(298,2040033),(299,9372062950879570657340),(304,1044962118687047842),(305,1139537705760907317),(311,136904768684084),(318,38388006936220543708807228),(319,9298149899635568771125),(320,140201625632913),(335,126457864577158),(336,139100905914530),(337,12349390900),(338,572025878663061551),(339,1212468),(341,1035937327514755217),(347,140200551743650),(348,17114579131),(353,563000534983155748),(363,15053115172981817532478),(364,9408681751888803446946),(365,102266460979345),(368,950348591616016516),(369,124804368744580),(373,1459212463857246212),(375,13691822212),(381,84672328597565),(384,15839584452),(385,98531291680774055686422596),(389,68726724927524),(401,17114833116),(402,1139534415682830544),(403,15053020595190753755202),(406,972895179605418070),(407,68725584339004),(409,2089209),(413,633901773822803815281433641080),(417,112710814703750),(418,2576175536713659888930002244747324),(421,1639378990081204277),(424,1639378992027312172),(426,1010196854899825853960200667180),(427,1035946675981140116),(428,2039860),(429,52),(430,114360820310158),(432,468430992672677956),(439,1842030525603495980),(440,860257354729111639),(443,563009333559468085),(444,1013430876934627518),(446,68726724927508),(448,1153061709319626942),(449,140202833731774),(450,97867675435056),(455,436900846203306001),(458,436899746557460497),(465,876630),(473,3959857172),(474,3468379745205874638852),(490,76775054650748760080130184),(491,15503909071),(504,52232909922324),(507,13503588686185123004494),(509,4686022491057880162372),(513,16980336855),(522,262472305979671137239970709570),(524,307041169708493863709275947074),(532,114358941220999),(534,122057469034658),(542,32039855016569794759639046),(543,311992929939422362203222278210),(572,9445881498007372169389),(573,69825498677327),(583,1135044007711178792),(592,436901396898889788),(625,53330340814865),(626,140754468741339),(627,1139534415682830543),(628,53330475032593),(630,6510329873),(654,140203303690415),(663,972895731106242695),(668,9408884439714115485872),(696,1116971880478941276),(702,1148555905367113890),(707,123155302629472),(712,14899970195),(736,4686022489958167199788),(738,553977392339886100),(741,15436669071),(745,1751936540138848260),(747,200118431686700),(748,572025878663045173),(749,1787965337157812228),(750,414377898519330836),(751,1751958533056086060),(752,1823994134176776196),(753,3318039),(758,12819202210),(760,9335043388883439091857),(762,1139548159443583138),(763,262470492037476332793191841836),(764,3350807),(767,3318043),(768,3350811),(769,13429792686196140769324),(773,3837386691973973835783),(774,3252517),(779,17114652870),(780,123708749963454),(783,1769972931565568044),(785,1783483730447679532),(787,1819512527466643500),(789,1139490979067232343),(790,14499618272979467206722),(792,117661570228367),(793,468427692124217361),(794,123314344747336099095494722),(796,3318085),(798,3252551),(799,14942340130748496445506),(800,140202162667718),(801,14610298737421724516418),(803,139103322210492),(804,122602459422802),(806,15234924691),(808,119688268305299409180672066),(812,224851671531526),(814,69822142816288),(815,80273342496852),(817,1143994578694602878),(819,963850593599782998),(820,36876259347866505580003372),(824,1035908187637710950),(827,1008886589873487968),(830,2150098844208105591415719610859524),(831,4685968447862754230310),(832,2150098844208105591415721020260358),(835,10000318548),(836,1117012568181407864),(842,1148519071996018850),(846,1148541614937571473),(850,1013422626436186257),(852,1017934475219542164),(860,15101255878),(861,1153061709319610530),(865,963850594338021462),(868,1139530566855147724),(878,17114652807),(900,891803995416363143),(903,140203236442318),(904,114360954527880),(906,1116972980930379896),(907,140202431144134),(909,16845881510),(910,139104060399804),(915,314473646016437503046470615084),(928,563017030140862524),(933,68723436593188),(938,8389492795),(939,562979093835259945),(940,98417364082708),(948,69827377741886),(949,51682885672982),(952,13503588675189469765710),(954,1130522268155240510),(956,140754468946140),(957,1010196854899879905402200621122),(958,16912310364),(959,51682885394454),(960,3025504733163744821267),(962,12751888526),(965,15905816660),(966,113260906021007),(967,122057334734990),(969,17114267814),(970,17114267826),(972,15101255890),(973,16711876744),(976,140754468700348),(978,17114652838),(980,8781695141208057888974),(984,136900876009634),(986,69825498669118),(991,101166613840034),(992,69827377725500),(993,69827377725493),(994,123709756735703),(995,9371954913422083604622),(999,572010484829143110),(1000,138001058357342),(1003,9150242665829321703544),(1005,130300517498933),(1007,68727664902197),(1009,572010484829167686),(1010,1139538264241840292),(1016,69827377856604),(1017,32989308690452),(1019,14094074003),(1022,29140078297108),(1023,68723033899040),(1024,57177356402705),(1025,314470321470415540720478142508),(1032,980480549862111492157183737897),(1036,68725651431484),(1037,563000536661000252),(1039,17046528094),(1040,382843355278901268),(1043,69823015288879),(1044,563003285440143392),(1046,123709488037951),(1047,139104932921528),(1049,69825297104947),(1052,14429618323),(1053,112711687086220),(1054,140204511707358),(1057,563000534983155732),(1060,131400163369054),(1063,15503827140),(1066,8302025743849005637831),(1068,127558852591782),(1070,140752589668557),(1075,2576128491365168170659189658861612),(1076,468430992404308006),(1080,69827377872990),(1095,127005942497415),(1100,12349390911),(1105,1013406682913538184),(1106,792725353370058887),(1107,16980582584),(1111,138004548583588),(1116,53332421550148),(1117,572010485097603104),(1118,140204712845502),(1126,69827176046639),(1128,69825296998447),(1131,17114833118),(1132,68727664771117),(1133,8389361723),(1135,468430992672809039),(1136,1135029716073300092),(1138,8523595835),(1139,572024229395554336),(1140,69827377455136),(1142,1148555359436914878),(1147,12752142375),(1148,29140078370836),(1150,1819512527466668073),(1152,127558852821167),(1154,4649056922773817245740),(1158,116004651442244),(1159,105011884048467),(1160,108308875231240),(1163,122408425186410819356295234),(1164,119688342092277903713206338),(1168,1040450275608510599),(1169,563003285440069692),(1170,990904630581035153),(1171,114360954527884),(1173,792713258406576263),(1174,468427692862636064),(1177,136903760986196),(1191,136349442162808),(1193,55615273738284145050394711),(1195,16711565487),(1198,17114800312),(1199,56631157776469),(1200,12349218949),(1208,68725986992195),(1220,17114218662),(1221,468430992672366599),(1223,123708951216303),(1227,118761685926095),(1232,1153045214564909261),(1239,2040023),(1241,1013428677844263047),(1247,112711754195080),(1249,382845004546236437),(1251,14698610903),(1252,11946737727),(1254,90719708946482),(1255,12349390995),(1257,12349145109),(1258,121504558719036),(1260,4686035998557556351026),(1293,122060287959187),(1297,999917878961668231),(1308,572025878663061566),(1324,1787996129121157170),(1329,118757189099655),(1336,68723637919792),(1337,105011749494832),(1340,1842030525804879918),(1351,999917328065298598),(1355,144297005627753958997277645950011090026500),(1356,262463237744567271133242507268),(1358,468427692728123400),(1361,68726724976693),(1368,1819524075560099884),(1369,999912379725963408)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2516497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xbe43f1895d0cc5 0x197c00c83e50cce 0x19c40e481d70cee 0x660bc87150022) (w 0xbe43f183330cc5 0xf9c33386770cbe 0x1c54008867107ca 0xb8c0cf41d782f2)) (q (w 0x1c54137810f0032 0x1c5426a81d702f2 0x2334107401982f2 0x5e64e78018821f) (w 0x7e60f981d780e6 0x65a105c1f304b5 0x4e4559420f8296 0x62109c989057e))) (q (q (w 0x1c6c476421782d6 0xe9429a4219857e 0x2c109821b09fa 0xf7c25984af060a) (w 0x15342a7857b0afa 0xafc10c817311da 0x7bc0dd400b8d8e 0x64c0bc41ef83a6)) (q (w 0x5e60f9807300de 0x1aea00bc447002d 0x5ac12e41938b7e 0xde01b81588427) (w 0x56639c81910e75 0x161a0fcc16d03f1 0x72407580ef00de 0x96c0fd80068433)))) (q (q (q (w 0x5a40dd41fb84ba 0x1a5415b822f04ba 0x5f40e98108843b 0x1e4c1188216845b) (w 0x74c0cc42178f2a 0x193424a419982fa 0x5f411680e109ee 0x7240cc816b0cee)) (q (w 0x5a43d841998432 0x1efc0cc86b502d3 0x6660e486b50332 0x1ad412e814b0bd9) (w 0x3ec04880188433 0x246090812501f2 0x66410c814b02d1 0x53c0ccc1c90d6a))) (q (q (w 0x8b40b4818e829f 0x1cc0e486b502fa 0x1d120a7c14f0332 0x135445384950fb6) (w 0xd64135848d0a7a 0x1d144ec872082d3 0x1d1c1358169114e 0xd6411e813d0666)) (q (w 0x6660d5874482d3 0xf2c1ac8169052e 0x96c029817682d3 0x9ac008895701ce) (w 0x5a40a780c30442 0x88c0a08a9682d3 0x8fc1218545044a 0x131439f870311f2))))) (q (q (q (q (w 0x53c008873d05f2 0x6641ac829702d2 0x23640d340118796 0x75405884150fe2) (w 0x144001856905f2 0x6ac3a2873f0e06 0x13041e580110e86 0x55a0a7c0110e86)) (q (w 0x5b40f987031132 0x7cc15141698e7a 0x5a40a7873d02da 0xf2c0d58745029e) (w 0x5a603781d6829f 0x53c0ccc1fd0e41 0x66a0a7c0110e86 0x68c09141d78eae))) (q (q (w 0x1ad40a881d9025a 0x52c10e412383be 0x1a3c03a81e10212 0x7cc35a8203040e) (w 0x6403980e6825b 0x1e540b582310b0e 0x4b416582ad04ba 0x1d0a096c29703e6)) (q (w 0x48c09680110332 0x1d1c1e581ab0e8a 0xa4c3f94123829e 0x440d08742825b) (w 0x3660b680d88297 0x12fc06c8169000d 0x443a181f30296 0x1ad40c6821c800f)))) (q (q (q (w 0x1d1a06cc14f0e8e 0x7bc06c814f05b2 0x7cc00381d30d6a 0x4fc11c8668800f) (w 0x5cc0de808281b3 0x161406c874b0336 0xb2a041c73d0d6a 0x1d5409f8181120a)) (q (w 0xf3c21580830616 0x185c40d82f10826 0x1cf40d485110f4a 0xc1d684bf0986) (w 0x1d1c39f82970e42 0x1d140038123029e 0x443a183cb0356 0x4406182a68023))) (q (q (w 0x4b41a4819a8023 0xa5c47c837d1086 0x48c003801106b6 0x1e1e581ab0e8a) (w 0x63a008c06d1255 0x784084408383f6 0x6c00f801881b3 0xe6c2444015802a)) (q (w 0x55417688ae803f 0xe6c23c41238a06 0x1bc03980188297 0x1cba0a8c231029f) (w 0xf040124169800e 0x52406c4025818a 0x84c118814f0032 0x7cc10e81d304b2)))))) (q (q (q (q (q (w 0x5206cc2bf022a 0x20e209cc139046e 0x1d3a070c14f01c2 0x27c05d40298052) (w 0x5ce2118014813f 0x46c00f89a10029 0x7e22485c707c6 0x520bac17506f9)) (q (w 0x6062e38383035a 0x29a0c6c08f0029 0x541cd8517019e 0x11242e3885d0236) (w 0x4b40cd837c814f 0x8dc1408014819f 0x4b611d83c48237 0x20a0c7c4570029))) (q (q (w 0x2f40b681f303f2 0x1c220ccc1e50922 0x1b6184816f00da 0x3a0b7c0110d0d) (w 0x19433e416182c2 0x8f41e0817a8343 0xa4c2b6874082f7 0x146402b81768347)) (q (w 0x15342aa85bb1312 0x6b42e58640835b 0x2384092800b035b 0x52005c59f117a) (w 0x16fc0c9825301a2 0x45400580bb0aea 0x34606c82ad0017 0x174a005c00b01b1)))) (q (q (q (w 0x241433281e7001e 0x2941bb813f0bae 0x1440c83c30586 0x103c42180c7018a) (w 0x76600183a3052e 0x167c0ec84bf0221 0x62068c0d101b2 0x132428e857d0246)) (q (w 0x6b2091c8ed0dba 0x3e409181ad88ba 0x45409281210272 0x5a422e80d9055a) (w 0x66a068c35b01a2 0x180c4914123868e 0x104c0cd4139881e 0x6020efc58f0b1a))) (q (q (w 0xab4228818190ba 0xd6a068c0d10b8e 0x344165800b052e 0x79e03889be81a3) (w 0x10f2068c2bf01a1 0x48c49141f980c6 0x48e14b81a306ee 0x68e22e81ad0249)) (q (w 0x69c0bf82f50635 0x236c052874b0692 0xcbc00282090eaa 0x14f44c540a5852e) (w 0x29431181df0342 0xb40028209040a 0x104c06740a5852e 0x48c052873c8343))))) (q (q (q (q (w 0x2a091c209040a 0xe8c091800b857e 0x48e06c80d10006 0x20a4239838b06a9) (w 0xdbc33281390592 0x25c420788db0bbe 0x131c09182288273 0x81409c412381b2)) (q (w 0x7042c1877d0273 0x70409c41ad881e 0x6b40054139881e 0x2a620d6c0d901a2) (w 0xc6c0bf80630e96 0x210a0bfc0c50352 0xa5c016817f0342 0x132430b80b505e2))) (q (q (w 0x824102873f0e06 0x6b4091800b01a2 0x2e06c84c701b2 0x1124191869d0d31) (w 0xb420e8172805b 0x8342e382030296 0x2c09880d101b2 0x2c004809f022a)) (q (w 0x34410180a6805b 0xd6a053c00b005a 0xb40048733014a 0x29c0b180d101b2) (w 0xe9c10180d50016 0x8342ac80a7035e 0xb600580d101b2 0x12fc261853902c5)))) (q (q (q (w 0x29c0d783a7005a 0x80c06c8559041a 0x62005c00b01a2 0x22407c80af00e2) (w 0x48404283a505b6 0x46c15c81250046 0xa5c271868b005b 0x1c8446b872b022a)) (q (w 0x8a415f800b01b2 0xe040c9818e814b 0x2c39585bf022a 0xb6c0f340a7857e) (w 0x2624118822f0032 0x1f4493842902ee 0x117c3458015074a 0x45414b84e308ae))) (q (q (w 0x36439080a5014e 0x1c3a005c2290016 0x294005845d08be 0x171c15f81808017) (w 0x2c228800b014b 0x29e1af85f68017 0x2a8a057c13508e5 0x2a3a05ac1a5034e)) (q (w 0x198a068c30702d6 0x29e206ac0cd01a6 0x2ac416682cf012e 0x123446f41218ffa) (w 0x78442784930ea2 0x24b400a82e509f2 0x1d8c21f840306be 0xf2c23983ed081e))))))) (q (q (q (q (q (q (w 0x48e04c800b0eb6 0x4cc04783eb0029 0x1d40f689bf015a 0xe5c1c584650d36) (w 0x1d6c1e581230712 0x100c00a41238016 0x7b44df80ad011e 0x6e434d876300ea)) (q (w 0x11bc1c483970716 0x1d6c396812308e2 0x43a091c0050016 0xb3c103802b0a82) (w 0x2ac414781ff05d2 0x4843fe81e30606 0x26445d8327004a 0x34c00e402b88e6))) (q (q (w 0x183431e802a8243 0x141e58919122e 0xae02284350132 0x4c63fe81430bb9) (w 0x53a099c1f301cd 0x30c09ac1331072 0x184000860d0262 0x119421a80991232)) (q (w 0x48c02280050056 0x2ac446882ce8003 0x182a015c63f10ce 0x15042a283f705fa) (w 0x3b41e081bf047a 0xac14a87fd05a2 0x18fc339832708de 0x26445d84710716)))) (q (q (q (w 0x2c000881f0057 0x43a000c123000a 0x1ffc07e88e90026 0x34434340138ad2) (w 0xcf400a81f30266 0x10142c8814f0832 0x10d42158725000a 0x1163958403085e)) (q (w 0x3464df818d0159 0xe24345807503da 0x100c0228473044e 0x1c9400280130e56) (w 0x1c442f84045886a 0x1c9400981cd0e56 0x4540f68075015a 0xe5c1c584050d16))) (q (q (w 0x114238846f0712 0x600281230002 0x1742f681d10555 0x1b4044821302d6) (w 0x1d40f9813301aa 0xe7c00a4013822a 0x1160f689bf01a2 0x2c09380130d35)) (q (w 0x4cc066801c8027 0x4540f9807512c2 0x64069813280bb 0x84c12c8231029e) (w 0x174348406d83e6 0x65a02ec16d02d6 0x273c0a78133139a 0x7bc0de880300ba))))) (q (q (q (q (w 0xad42f688330b5a 0x23940f9806d055a 0x142338407081a 0x7202ec115024e) (w 0x33406980d70086 0x11ec09a81150186 0x4c1e583a300ba 0x33409040138002)) (q (w 0x3e40a7401d822a 0x5bc099405d821a 0x17b403a807b03a2 0x1b408a81270d16) (w 0x16b2000c0130002 0x72009c5a70b8a 0x7cc041813302d6 0x53c00e88388113))) (q (q (w 0x425f808900de 0x4f406188208003 0xbbc21387e5124a 0x20ca00ec19f05ca) (w 0x23e2044c2211392 0x7ac2fb40ad804a 0xa5418e83f106ce 0x264051823b051e)) (q (w 0x2004033839709da 0x49c10684e309d2 0x41441d80148133 0x234011811d08b6) (w 0x100c15082a90576 0x116c3c740a3822a 0x4541cf808f06ba 0x4e40ec8a70820b)))) (q (q (q (w 0x249421480d4821b 0x54213807d074a 0x35608284030146 0x1a6c06a810d0ec5) (w 0x2c1e583a30132 0xf7a06ac001000a 0x10ac15d817700b6 0x153c3e8825904b6)) (q (w 0x67431a405b8a9a 0x18d2086c43508ce 0x101c2838803015a 0x5ec10f40ad881a) (w 0x169c00982c50a82 0x239423580ad0b5a 0xc9a056c10d0056 0x10bc1c88469033a))) (q (q (w 0x1aa401b81c6821f 0x166c089854b0072 0xc640fc831c806f 0xf7c21e890c8243) (w 0x43c09082f105fa 0x11ec0db842b085e 0x23f40b080608247 0x17ea098c63f0c86)) (q (w 0xb1c079816100c2 0xebc2b787b507ea 0x239423683910262 0x6dc23d81230056) (w 0x10a41a140ad815a 0x3ce03e83a5124a 0x28c2018015084e 0x4543a78691020a)))))) (q (q (q (q (q (w 0xa841a181128247 0xc0448080bd0072 0x45427c84910992 0x100c12783d7002a) (w 0x2b409186990073 0x1406a85d90132 0x26600083cb0746 0x3c21e80dd0171)) (q (w 0xc0c2fb81e90a82 0x23e400983f70ee2 0x19cc47e863b01ee 0x18b430085f9004a) (w 0x103420386350c7e 0x434015846b11ca 0x3dc3c040b98746 0x178c2ff85db01ba))) (q (q (w 0x188c17483bd00c6 0x142c18c831d0c4e 0xe8c47c801306d2 0xb1403288108027) (w 0xb5c17b85410562 0xf04012831907f6 0x239423580b90026 0x101c206810d0056)) (q (w 0x4f405540138746 0x10c02782e1030a 0xf0c172843d062a 0xbc41ef803f0756) (w 0x10ac217810f0242 0x4fc433403f822a 0x3c031815d0312 0x18fc32188fd00c2)))) (q (q (q (w 0x4fc0c4404f91ca 0x22e42e082c7062e 0xe44027856f0f6a 0x11ec01f802b08da) (w 0x2b404c8013036e 0xf2c1d18001000a 0x3cc00a401381aa 0x45420181050146)) (q (w 0xac21380148057 0x4ba015c403020a 0xac345403f81f6 0x1cac0e382e50c66) (w 0xa3414b813d0f16 0x4c000823f0482 0x239c54e80ae809f 0x1a2c0938067072e))) (q (q (w 0x2c39685830056 0xd4439540618e4a 0xac41b7866d00c2 0x1c94002800b0e5a) (w 0x18e00088f90026 0xb3414b80610e55 0x88c031883308ce 0x1cb4202804f0a82)) (q (w 0x2c00080050026 0x168c276868a809f 0x2c39680610056 0x1860098001000a) (w 0x41405189250029 0x100c03084e90d16 0x18606180130002 0x97c0ad81c30335))))) (q (q (q (q (w 0xab415781d70442 0x1da2031c5690fbe 0x104407a80630942 0x13c030872b052e) (w 0x2c009872d0002 0xbac1fd404f880a 0x19ac0a081a70c72 0x694551834b0e96)) (q (w 0x18620484110ad2 0x18e0b2814f0f35 0x1e403d82b70121 0x53c0774079822a) (w 0x724417409982ca 0x153c2cd40a382fa 0x253c02e81328157 0x13ec055820b02d6))) (q (q (w 0x1b415d85ed0542 0x17620280a3022a 0x1ca2051c1150be9 0x2b602e875f081e) (w 0x26624783e50131 0x2b41e5893300c5 0x1740568099081e 0x18e207814680bb)) (q (w 0xac34b810d09d9 0xc8c3b087130ea6 0x1d7c202805d0e52 0x5202ec9af00c6) (w 0x1734225885d09ce 0x18e2e687790aee 0x5204cc8f906a1 0x21543e280ad8742)))) (q (q (q (w 0xf8c22586b90906 0x12141d08016815f 0x2ba00bc5cd0676 0x1744d78743080a) (w 0x172c14f80a880bb 0x2be3e1875e8153 0xa8205cc1150375 0x4542f640bd822a)) (q (w 0x37608a842c81ab 0x512079c11504c1 0x45401140f7822a 0x3ee08a81f08047) (w 0x36a082c11505b5 0x45404840db822a 0x43608a81ee8123 0xb2087c1150439))) (q (q (w 0x1094031402d822a 0xf7c2e5811e80c7 0x53a08ac3b901f2 0x3ae07780eb019a) (w 0x3be1ab83b901b5 0x174113802b0d2d 0x2be3b0805d015e 0x1e438b80110151)) (q (w 0x117415c810d008a 0x117408a814f0ae2 0x68a008c0af00ba 0x1d0c00880af057e) (w 0x1e61f189b28023 0x1f0a00bc425002d 0x1d7c00f876100ba 0x4400bc3e3002e)))))))) (q (q (q (q (q (q (q (w 0x1d0a00fc0390023 0x13243af87290222 0xafc01640118022 0x5c00f8010805b) (w 0x57c04b81868023 0x464d78010802f 0x263a00fc1370ebd 0x1144052405d8576)) (q (w 0x1f1c1bf8630812f 0x2a62078256814b 0x20a057c4c510d1 0x7940b6825b02a2) (w 0x243c1e7408383e6 0x1f5a052c2f1014a 0x2a4059407180e2 0x2a600887370e52))) (q (q (w 0x7a086c2bb07a9 0x7e00880a9052e 0x20f40e985250211 0x9642a7810f0256) (w 0x1ca2054c1f3057e 0x2a4084c42b12be 0x5b403981490e9a 0x7cc3c98217021e)) (q (w 0x1ce0088737003e 0x112054c08d0f09 0x10ac016404580ea 0x1cc271869701fe) (w 0x7c39480b3052e 0x5da016c0110e6e 0x42c4c48353109e 0x3a403880f90462)))) (q (q (q (w 0x10a4493894f07d2 0x46c022807d074a 0x49c34b82bf046e 0x4400f8463005a) (w 0x20405b8090803f 0x3540e9820e805b 0x39c4a7816b04ba 0x76c06a404583e6)) (q (w 0x3042a8817904b2 0x1bc0f980f9129e 0x116022814f0462 0x223c328822114b1) (w 0x30c4a780e30366 0x2cc1d687530e26 0x1be3a680110e6e 0x55407289110081))) (q (q (w 0x5dc00c825d00fe 0xbe40928093129e 0x113c06e859100ce 0x131400f874300ba) (w 0x4439b80450e9a 0x10415682ca8083 0x1cdc0598297041a 0x10602287290022)) (q (w 0xe8427a89110059 0x131417c80f10d12 0x1d0c0088737008a 0x29cc059402d803e) (w 0x44084873680bb 0xb4020837880e7 0x1d0c106805d00ce 0x1cc0088737003e))))) (q (q (q (q (w 0x27543a680450e52 0x1cdc39480b3052e 0x228a016c7610022 0x8c038807b0436) (w 0xeb432480418b22 0x1d3400887370e52 0x7c3a1802d0d2e 0x23c1ae802280bb)) (q (w 0x8e21181c50456 0xb434b83a700ba 0x44a016c01f0e86 0x14d430c81cf01f6) (w 0x13240fb84f700de 0x1d8409b875f0ad2 0xd7c1948011093a 0x144c00f87430736))) (q (q (w 0x1ca41cd8483005a 0x1324248890101ba 0x17600f8743005a 0x494318878d10b1) (w 0x132402e82cb055a 0x1a5c106802d052e 0x11400881370ebe 0x124442487a8808b)) (q (w 0xb4215844f0992 0x1d0c00881370ebe 0x112016c761003e 0x1d7c14b802d13aa) (w 0xb63b08011026e 0x1a9413f811706b9 0x8ac03e8429129e 0xe9c00881370082)))) (q (q (q (w 0x8c00f8743005a 0x7c3a1802d074e 0x7e00f8743012e 0xd12011c2af0335) (w 0x3d4340402d83aa 0x1160ad82008083 0x442018c031003d 0x844059801f09aa)) (q (w 0x262018c0310022 0x9540b4405d8ad2 0x4600f80110062 0x1d4200fc18b0e9d) (w 0x4c39d40318016 0x44005872d0e8e 0xa6014873c80df 0x1c600880130e55))) (q (q (w 0x8e3e083490045 0x8a039c29b02e9 0x7d43e7402381ea 0x144016407b8ad2) (w 0xa5c00884c10006 0x131c03080c8805b 0x8c0c840618022 0x184313402384fa)) (q (w 0x442638003054a 0x19c00b85f680c3 0x131c0588027016a 0x2c431f80610022) (w 0x131c00181d500a2 0x9a00bc2f90022 0x5c01e807b00ce 0xc0ea80510162)))))) (q (q (q (q (q (w 0x5e17c8011098e 0x7fc2fb8917071d 0x14606a825e804f 0x1cca030c28d0155) (w 0x2c02440218042 0x57c158867e8093 0x1dea033c4c30a12 0xa5c020407b8822)) (q (w 0x1ce03980ce8083 0xa203ec09f02d1 0x140f9882d02ae 0x3aa014c0110062) (w 0x20c398403183e6 0x1cf2014c0830052 0xa601481690332 0xa40418153000d))) (q (q (w 0x270c3b540078022 0xa63f18433017e 0x3642ac814d0e59 0x1c8a03fc0110106) (w 0x4404189530052 0xb2014c07f03e6 0x5a40048725000a 0x1fc0088029000e)) (q (w 0x7cc2608246800f 0x1c041801f00fe 0x109419240098022 0x18fc30d81b10856) (w 0x341c48393071a 0x1402f8075063a 0x240d581d50042 0x20c00f82f90982)))) (q (q (q (w 0x1c05d801100fe 0x217412486c88043 0x972014c5cd084a 0xa40b5842b06e2) (w 0x139401080e70d0e 0x7c03f81f30b9a 0x240d580b30106 0x53a003c0070176)) (q (w 0x15a42c784050b22 0x1c14b80d90e76 0x3d44e980728013 0x7cc2158009052e) (w 0x1c7c14b858f0826 0x1c06c873b0ad2 0x6e404e831a8013 0x3b41e0802505fa))) (q (q (w 0x141c07e8195064e 0x130400488710e4e 0x142c784130816 0x1c7c14b87310e66) (w 0x20c06c873b0ad2 0x3aa004c0070022 0x7cc2ac846307d2 0x1c004807d0022)) (q (w 0x1c0008010800f 0x82c3ac81968003 0x4cc4e9858702d6 0x1c01883e303e6) (w 0x1e07080068013 0x35400381d30011 0x6000806d0062 0x72a003c295004d))))) (q (q (q (q (w 0x1a2c02c8a631072 0x44009804f044e 0x7e01580708013 0x1a2c47c80430082) (w 0x2411380c30d0e 0xe8c0028013009e 0x2600880010796 0x8606b835f0035)) (q (w 0x1c742cd8405084e 0x19c34084f3051a 0x10c02087450eea 0x44000800511f2) (w 0x46417d82ca804b 0x14412f89c9010a 0x1a3c1ed820d0aaa 0x288c02a8053002a))) (q (q (w 0x271c000806914c6 0x13dc028402781d2 0xcc0c3849902b6 0x1a3c03b820d006a) (w 0xd5c07785550aa2 0xb6074805f0002 0x72c01984c9020d 0x3a44e389970fee)) (q (w 0xcc26484968063 0x15441dc81cb006a 0x3a4013802d0062 0x81441340278012) (w 0x1844e4402d8002 0x1cf40448025047e 0xf64490852f0856 0x1043a2842709fe)))) (q (q (q (w 0xe8c00288f90086 0x1a400a80010796 0x21c0514025938e 0x109c012854d0aaa) (w 0x1a402080150e8a 0x142c387210086 0x23e44e383cb0746 0x2401380010186)) (q (w 0x241e5806e8013 0x1a2c14b801e8013 0x44009804f044e 0x943e0801e804b) (w 0x1bc02782270d16 0x4e00880130796 0x5406a809501ed 0xdc27f85010116))) (q (q (w 0x29a00fc4030002 0xf1400a82e7075e 0x7c20284270792 0xa3414b87450806) (w 0x1c841e583a3000a 0x1a3c0158744802b 0x54168820d00ba 0xe8c32e819d0cda)) (q (w 0x23e41d983cb00de 0xe439e401f8002 0x543a28067004b 0x560088001052e) (w 0xb2c00782ad11ed 0x8843028129041a 0xb411f86810c3e 0xecc47c801f002a))))))) (q (q (q (q (q (w 0xf2c03783a3000a 0x1a3a007c0110002 0x1d1440080158056 0x4c00082970476) (w 0x1d142b481de803f 0x834104868f0056 0xb416682d1055e 0xabc0ef40278002)) (q (w 0x6443e0834903ba 0xb40028569065e 0x8340b080248057 0x187c03286050252) (w 0x4400080050c46 0x9639083cb0746 0xabc165820d0029 0xe8c0158745004a))) (q (q (w 0x1c840138001005a 0x14200ac3cb00de 0x8f40c1822102b6 0x540de813f0412) (w 0x4c000800f003e 0x109c20f8020801f 0x28a00ac043080a 0x96412e854f02e2)) (q (w 0x28c01c805a803f 0x1d1400a801f0576 0x161c47c80430082 0x1c8400780c301c6) (w 0xe8c004806f0026 0x261e58001000a 0x1a64395812d1001 0xa5c0178405084a)))) (q (q (q (w 0x120a007c001051a 0x1ae41f18855015a 0xab405040138896 0x108c3e086190d32) (w 0x1f140008013080a 0x3c03186b907c6 0x286c1d5801901b6 0x1ae4225879900aa)) (q (w 0x5600483e301d2 0x61c007815b0709 0x6406d869b041a 0x15450d85550756) (w 0x5435c844b0f32 0x2c00080e900be 0x3e00483e30022 0x1f1400d84230025))) (q (q (w 0x334069801900f2 0x131c00483e3001e 0x1ea004c0110002 0x1f3c0da804d0cb2) (w 0x75c2a382250efe 0x1f040c8804b055e 0xa942b48a390866 0x3e14b8001000a)) (q (w 0x138c34686c30219 0x5a4000828d017a 0x2438f40138012 0x1c2068394802b) (w 0x138c45d865d051e 0x5a40008005024e 0x14b406840078012 0x152c2bc801d020a))))) (q (q (q (q (w 0xdc3d0859b01be 0x6627980010e3a 0x2f400980d50151 0x1b0c07440138552) (w 0x35409780f90206 0x1b24047839f06ba 0x4c38e8019084e 0x341f4832d00b2)) (q (w 0x2c3998559000e 0x13cc00880090092 0x1e0048739002a 0x1e0038009013d) (w 0x2c38f85d90e75 0x5a400380090022 0xd840b340138012 0x11c2f080cb0c36))) (q (q (w 0x31406383c10a8a 0x4fc104803d0386 0x5640ef807303ae 0x77415785690b06) (w 0x1f04205841301ea 0x4002871f052e 0x4ec2318733000e 0x24008800b0026)) (q (w 0x35401f80b8800f 0x4e047839f06ba 0x229415681010239 0x16ac082870900ae) (w 0x15e43e8868701be 0x42cd80370ace 0x1c001800b0e5a 0x18aa00ac4f30022)))) (q (q (q (w 0x43408e806b01f2 0xaa405e80d5011a 0x4400580070012 0x2bc10a80448033) (w 0x26c39180130a36 0x16400c8015049e 0xfa405284ed001a 0x5a400084330ab2)) (q (w 0x1cac004800b0e5a 0x3600880070006 0x50414683b50d01 0x191c2158161027e) (w 0x1094014820d1002 0x139439280050076 0x4231826302c6 0x173400380030012))) (q (q (w 0x98c0b180670022 0x2c39680010012 0x4400380030e56 0x5a2006c00d08c6) (w 0x2c3968009001e 0x4400380030e4a 0x56c079400f801a 0x8c26481bd0386)) (q (w 0x24002801702c6 0x1cb400682970e4a 0xc00780010016 0x442638011000e) (w 0x35b0002 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h32 h36 h44 h58 h59 h64 h75 h76 h78 h79 h91 h96 h100 h106 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1180,(R u101 Z2320 101),Z3449⟩,⟨(R u78 Z291 78),(R u85 Z1482 85),Z2482,Z3899⟩,⟨(R u78 Z702 78),Z1785,(R u114 Z2797 114),Z4084⟩,⟨Z1002,(R u101 Z1998 101),Z3155,Z1002⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1235,Z2369,Z3519⟩,⟨Z373,(R u78 Z1536 78),Z2613,Z3983⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u37 Z1874 37),(R u120 Z2887 120),(R Z4115 u106 106)⟩,⟨Z1041,(R u120 Z2051 120),Z3226,Z1041⟩⟩,⟨⟨Z87,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2409,Z3663⟩,⟨(R Z455 u75 75),(R u79 Z1599 79),(R u36 Z2655 36),Z4011⟩,⟨Z897,(R u37 Z1907 37),(R u57 Z2925 57),Z4136⟩,⟨(R u21 Z1078 21),Z2135,Z3293,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u91 Z1422 91),Z2429,Z3769⟩,⟨(R u76 Z606 76),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z4032⟩,⟨Z946,(R u37 Z1959 37),(R (R Z3100 u122 122) u123 123),Z4166⟩,⟨(R u21 Z1130 21),Z2255,Z3325,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u32 Z1193 32),Z2332,Z3475⟩,⟨(R u79 Z331 79),(R u85 Z1493 85),(R Z2486 u80 80),Z3905⟩,⟨(R (R u78 Z718 78) u80 80),Z1811,Z2824,Z4090⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,Z3178,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1265 91) 121),(R Z2376 u106 106),Z3525⟩,⟨(R Z401 u80 80),(R u78 Z1546 78),(R (R Z2619 u59 59) u179 179),Z3991⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1889 101),(R u120 Z2893 120),(R Z4121 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2059 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1336 u122 122),Z2414,Z3670⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 Z1620 32),(R u120 (R u114 Z2674 114) 120),Z4015⟩,⟨Z921,(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩,⟨(R u21 Z1085 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z3301 120),(R u21 Z1085 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u91 Z1429 91),Z2444,Z3813⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),(R Z4039 u106 106)⟩,⟨(R u91 Z967 91),(R u37 Z1970 37),(R u57 Z3106 57),(R u91 Z967 91)⟩,⟨(R u21 Z1142 21),(R (R Z2270 u100 100) u106 106),Z3357,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1214,Z2343,Z3495⟩,⟨(R u79 Z343 79),(R u32 Z1504 32),(R u121 (R u114 Z2516 114) 121),Z3911⟩,⟨(R u78 Z722 78),(R u36 Z1819 36),(R u120 Z2837 120),Z4094⟩,⟨Z1022,(R u36 Z2022 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1022⟩⟩,⟨⟨(R u65 Z63 65),(R u121 (R u91 Z1277 91) 121),Z2387,Z3610⟩,⟨Z406,(R u32 Z1562 32),Z2636,Z3998⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R u120 Z2906 120),Z4126⟩,⟨(R u85 Z1064 85),(R u57 Z2074 57),Z3246,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1340 u122 122),(R u79 Z2418 79),Z3742⟩,⟨(R u78 Z491 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2680 120),Z4021⟩,⟨Z926,(R u101 Z1935 101),(R u121 Z2942 121),Z4153⟩,⟨(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3313 u96 96),(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z178 76),(R u76 Z1440 76),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R u76 Z617 76) u80 80),Z1765,(R (R Z2776 u50 50) u56 56),Z4044⟩,⟨(R u91 Z979 91),(R Z1983 u167 167),(R u57 Z3118 57),(R u91 Z979 91)⟩,⟨(R u85 Z1157 85),(R u37 Z2287 37),Z3424,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1221 120),(R Z2354 u14 14),Z3503⟩,⟨Z353,(R u32 Z1515 32),(R (R u114 Z2592 114) u122 122),Z3916⟩,⟨(R u79 Z766 79),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2841 120),Z4100⟩,⟨Z1037,(R Z2035 u56 56),(R Z3207 u122 122),Z1037⟩⟩,⟨⟨(R u65 Z68 65),Z1296,Z2399,Z3639⟩,⟨(R Z429 u137 137),(R u79 Z1595 79),(R Z2644 u123 123),Z4004⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1901 101),(R u120 Z2910 120),Z4131⟩,⟨(R u85 Z1073 85),(R u121 Z2106 121),(R Z3262 u123 123),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2425,Z3753⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1677 1) 37),(R u114 Z2688 114),Z4027⟩,⟨Z930,(R u101 Z1940 101),Z3052,Z4159⟩,⟨(R u85 Z1110 85),(R (R Z2219 u75 75) u123 123),Z3320,(R u85 Z1110 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1458 21),Z2467,Z3866⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1773 36),(R u120 Z2793 120),Z4049⟩,⟨Z989,(R u101 Z1988 101),(R u121 Z3138 121),Z989⟩,⟨(R u85 Z1168 85),(R u101 Z2307 101),Z3430,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2325,Z3469⟩,⟨Z292,(R u85 Z1487 85),(R Z2483 u80 80),Z3900⟩,⟨(R u78 Z704 78),Z1791,(R u114 Z2798 114),Z4085⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1999 101),Z3158,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z35,(R u57 Z1242 57),(R u78 Z2370 78),Z3521⟩,⟨(R Z378 u136 136),(R u78 Z1543 78),(R (R Z2615 u59 59) u179 179),Z3984⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1878 37),(R u120 Z2888 120),(R Z4117 u106 106)⟩,⟨(R u21 Z1044 21),Z2052,Z3227,(R u21 Z1044 21)⟩⟩,⟨⟨Z88,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2411,Z3665⟩,⟨Z459,(R u32 Z1608 32),Z2656,Z4012⟩,⟨(R Z906 u50 50),(R u37 Z1908 37),(R u57 Z2926 57),Z4138⟩,⟨(R u21 Z1080 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u120 Z3295 120),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z151 36),(R u91 (R u76 Z1423 76) 91),Z2435,Z3774⟩,⟨(R u76 Z607 76),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z4033⟩,⟨Z955,(R u37 Z1960 37),(R (R Z3102 u122 122) u123 123),Z4167⟩,⟨(R u21 Z1131 21),(R u76 Z2256 76),Z3326,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u32 Z1196 32),Z2335,Z3488⟩,⟨Z332,Z1496,(R Z2487 u80 80),(R Z3907 u106 106)⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1813 u100 100),Z2826,Z4091⟩,⟨Z1016,(R u36 Z2016 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1016⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2382,Z3545⟩,⟨(R Z403 u80 80),(R Z1548 u96 96),(R (R Z2620 u59 59) u179 179),(R Z3995 u106 106)⟩,⟨Z830,(R u101 Z1890 101),(R u120 Z2894 120),(R Z4122 u106 106)⟩,⟨(R u85 Z1060 85),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1337 u122 122),(R u79 Z2415 79),Z3689⟩,⟨(R (R Z481 u12 12) u14 14),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u114 Z2675 114),Z4016⟩,⟨(R u114 Z922 114),(R u101 Z1932 101),(R u121 Z2939 121),Z4149⟩,⟨(R u85 Z1103 85),Z2170,Z3302,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z172 76),(R u91 (R u76 Z1430 76) 91),Z2450,Z3816⟩,⟨(R (R u76 (R Z614 u75 75) 76) u80 80),(R Z1737 u50 50),(R u101 (R u85 Z2745 85) 101),Z4040⟩,⟨(R u91 Z970 91),(R u37 Z1971 37),(R u57 Z3111 57),(R u91 Z970 91)⟩,⟨(R u21 Z1143 21),Z2276,Z3412,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u120 Z1215 120),Z2346,Z3496⟩,⟨(R u79 Z344 79),Z1507,(R (R u114 Z2588 114) u122 122),Z3912⟩,⟨(R (R u78 Z723 78) u80 80),(R u36 Z1821 36),(R u120 Z2838 120),Z4097⟩,⟨Z1025,(R u36 Z2024 36),Z3186,Z1025⟩⟩,⟨⟨(R u65 Z64 65),Z1288,Z2388,Z3611⟩,⟨(R u1 Z408 1),(R (R Z1579 u15 15) u27 27),Z2639,Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R u120 Z2907 120),Z4127⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),(R Z3258 u123 123),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1372 91),Z2420,Z3743⟩,⟨(R u78 (R u76 Z496 76) 78),Z1659,Z2682,(R Z4023 u106 106)⟩,⟨(R u114 Z927 114),(R u101 Z1936 101),(R u121 Z2943 121),Z4156⟩,⟨(R u85 Z1107 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1449 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1770 36),(R u120 (R u114 Z2790 114) 120),Z4045⟩,⟨(R u91 Z980 91),(R u101 Z1985 101),Z3129,(R u91 Z980 91)⟩,⟨(R u85 Z1159 85),(R u37 Z2290 37),Z3425,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1224 120),Z2358,Z3505⟩,⟨Z370,Z1518,(R (R u114 Z2593 114) u122 122),Z3917⟩,⟨(R u79 Z770 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2842 120),Z4101⟩,⟨Z1038,(R u120 Z2045 120),(R Z3209 u122 122),Z1038⟩⟩,⟨⟨(R u65 Z69 65),Z1305,(R Z2404 u15 15),Z3644⟩,⟨(R u65 Z437 65),(R u91 (R u79 Z1596 79) 91),(R Z2645 u123 123),Z4006⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2911 120),Z4132⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2112 u106 106),(R Z3263 u123 123),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u79 Z2426 79),Z3756⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R u37 (R u1 Z1678 1) 37),(R u120 Z2691 120),Z4028⟩,⟨Z936,(R u101 Z1941 101),Z3095,Z4160⟩,⟨(R u85 Z1111 85),(R (R Z2220 u75 75) u123 123),Z3321,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1470 u157 157),Z2472,Z3868⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1774 36),(R u120 Z2794 120),(R Z4081 u106 106)⟩,⟨Z992,(R u101 Z1995 101),(R u121 Z3143 121),Z992⟩,⟨(R u85 Z1169 85),(R u101 Z2310 101),Z3445,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1187 32),Z2329,Z3470⟩,⟨(R u78 Z293 78),(R u85 Z1488 85),(R Z2484 u80 80),Z3901⟩,⟨(R u78 Z705 78),Z1808,Z2806,Z4086⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),Z3166,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z37 1),(R u57 Z1245 57),(R u78 Z2371 78),Z3522⟩,⟨Z383,Z1544,(R (R Z2616 u59 59) u179 179),Z3989⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u37 Z1882 37),(R u120 Z2890 120),(R Z4118 u106 106)⟩,⟨(R u21 Z1046 21),(R u120 Z2053 120),Z3231,(R u21 Z1046 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1325,(R u79 Z2412 79),Z3666⟩,⟨Z469,(R u32 Z1609 32),(R u36 Z2657 36),Z4013⟩,⟨(R Z908 u50 50),(R u37 Z1910 37),(R u57 Z2927 57),Z4139⟩,⟨(R u21 Z1081 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3296,(R u21 Z1081 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u91 Z1424 91),Z2437,Z3810⟩,⟨(R u76 Z611 76),Z1712,(R u37 (R u21 Z2720 21) 37),Z4036⟩,⟨(R Z957 u27 27),(R u37 Z1961 37),(R Z3103 u123 123),(R Z957 u27 27)⟩,⟨(R u21 Z1133 21),(R u76 Z2259 76),Z3327,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1199 32),Z2340,Z3491⟩,⟨(R u79 Z334 79),Z1500,Z2488,Z3908⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1814 u100 100),(R Z2829 u56 56),Z4092⟩,⟨Z1020,(R u36 Z2018 36),(R (R (R Z3180 u58 58) u64 64) u190 190),Z1020⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2383,Z3559⟩,⟨(R Z404 u80 80),Z1553,Z2627,(R Z3996 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u120 Z2902 120),(R Z4123 u106 106)⟩,⟨(R u85 Z1061 85),(R u57 Z2067 57),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u122 122),Z2416,Z3690⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u114 Z2677 114),Z4017⟩,⟨(R u114 Z924 114),(R u101 Z1933 101),(R u121 Z2940 121),Z4151⟩,⟨(R u85 Z1104 85),Z2188,(R u120 Z3304 120),(R u85 Z1104 85)⟩⟩,⟨⟨Z173,(R u76 Z1434 76),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3817⟩,⟨(R u76 (R Z615 u75 75) 76),(R u114 Z1757 114),(R u101 (R u85 Z2746 85) 101),Z4041⟩,⟨(R u91 Z971 91),(R u37 Z1972 37),(R u57 Z3112 57),(R u91 Z971 91)⟩,⟨(R u21 Z1144 21),(R u37 Z2278 37),Z3417,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1218 120),(R Z2351 u14 14),Z3500⟩,⟨(R u79 Z346 79),(R u32 Z1511 32),(R (R u114 Z2589 114) u122 122),Z3913⟩,⟨(R u79 Z764 79),(R u36 Z1822 36),(R u120 Z2839 120),Z4098⟩,⟨Z1033,Z2026,(R Z3205 u122 122),Z1033⟩⟩,⟨⟨(R u65 Z65 65),Z1293,Z2390,Z3613⟩,⟨(R u1 Z414 1),(R u91 (R u79 Z1591 79) 91),(R Z2641 u123 123),Z4000⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),(R u120 Z2908 120),Z4128⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),(R Z3259 u123 123),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u91 Z1378 91),(R u79 Z2421 79),Z3746⟩,⟨(R u78 (R u76 Z497 76) 78),(R u37 (R u1 Z1666 1) 37),(R u120 (R u114 Z2684 114) 120),Z4024⟩,⟨(R u114 Z928 114),(R u101 Z1937 101),(R u121 Z2944 121),Z4157⟩,⟨(R u85 Z1108 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u21 Z1452 21),Z2462,Z3825⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1771 36),(R u120 (R u114 Z2791 114) 120),Z4047⟩,⟨(R u91 Z982 91),(R u101 Z1986 101),(R u121 Z3132 121),(R u91 Z982 91)⟩,⟨(R u85 Z1166 85),(R Z2299 u173 173),Z3427,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1227 120),(R u78 Z2359 78),Z3506⟩,⟨Z371,(R u78 Z1532 78),Z2594,Z3981⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2850,Z4102⟩,⟨Z1039,Z2046,(R Z3210 u122 122),Z1039⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3645⟩,⟨(R u65 Z441 65),(R u91 Z1597 91),(R Z2646 u123 123),Z4007⟩,⟨Z883,Z1905,(R u57 Z2923 57),Z4134⟩,⟨Z1076,Z2122,Z3291,Z1076⟩⟩,⟨⟨(R Z139 u75 75),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u79 Z2427 79),Z3757⟩,⟨(R (R (R Z537 u12 12) u15 15) u27 27),(R u101 (R u65 Z1692 65) 101),Z2700,Z4029⟩,⟨Z942,Z1957,Z3098,Z4161⟩,⟨(R u85 Z1112 85),(R (R Z2221 u75 75) u123 123),Z3322,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1475 85),Z2473,Z3871⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1775 36),(R u120 Z2795 120),(R Z4082 u106 106)⟩,⟨Z995,(R u101 Z1996 101),(R u121 Z3144 121),Z995⟩,⟨(R u85 Z1170 85),(R u101 Z2311 101),Z3446,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1190 32),Z2330,Z3473⟩,⟨(R Z296 u69 69),(R u85 Z1490 85),(R Z2485 u80 80),Z3904⟩,⟨(R u78 Z706 78),Z1809,Z2823,Z4089⟩,⟨(R (R Z1014 u28 28) u148 148),Z2009,Z3168,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1256 u27 27),(R u78 Z2375 78),Z3524⟩,⟨(R Z400 u80 80),(R u78 Z1545 78),(R (R Z2618 u59 59) u179 179),Z3990⟩,⟨(R u32 Z797 32),(R u37 (R Z1888 u5 5) 37),(R u120 Z2891 120),(R Z4119 u106 106)⟩,⟨(R u21 Z1057 21),(R u120 Z2057 120),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1057 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1328,Z2413,Z3668⟩,⟨Z479,(R u32 Z1614 32),(R u36 Z2667 36),Z4014⟩,⟨Z920,(R u37 Z1911 37),(R u57 Z2928 57),Z4140⟩,⟨(R u21 Z1083 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z3298 120),(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u91 (R u76 Z1428 76) 91),Z2439,Z3811⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R u36 Z1723 36),(R u101 (R u85 Z2736 85) 101),Z4037⟩,⟨(R Z962 u27 27),(R u37 Z1969 37),Z3105,(R Z962 u27 27)⟩,⟨(R u21 Z1140 21),(R u76 Z2268 76),Z3328,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1205 u56 56),Z2341,Z3493⟩,⟨(R u79 Z335 79),(R u32 Z1501 32),(R Z2511 u50 50),Z3909⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1815 u100 100),(R Z2830 u56 56),Z4093⟩,⟨Z1021,Z2020,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1021⟩⟩,⟨⟨(R u65 Z62 65),(R u121 (R u91 Z1274 91) 121),Z2385,Z3560⟩,⟨(R Z405 u80 80),(R u32 Z1557 32),Z2630,Z3997⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R u120 Z2903 120),Z4124⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),Z3241,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),(R u79 Z2417 79),Z3694⟩,⟨(R u76 Z488 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u120 Z2678 120),Z4020⟩,⟨(R u114 Z925 114),(R u101 Z1934 101),(R u121 Z2941 121),Z4152⟩,⟨(R u85 Z1105 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3307 120),(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u76 Z1436 76),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R (R Z1760 u100 100) u106 106),Z2753,Z4043⟩,⟨Z972,(R u37 Z1974 37),(R u57 Z3117 57),Z972⟩,⟨(R u85 Z1156 85),(R u37 Z2284 37),Z3422,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,(R Z2353 u14 14),Z3501⟩,⟨(R Z349 u69 69),(R u32 Z1513 32),(R (R u114 Z2591 114) u122 122),Z3915⟩,⟨(R u79 Z765 79),(R u36 Z1831 36),(R u120 Z2840 120),Z4099⟩,⟨Z1036,(R u36 Z2029 36),(R Z3206 u122 122),Z1036⟩⟩,⟨⟨(R u65 Z67 65),Z1294,Z2394,Z3635⟩,⟨(R u1 Z420 1),(R u91 Z1592 91),(R Z2642 u123 123),Z4003⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),(R u120 Z2909 120),Z4130⟩,⟨(R u85 Z1069 85),(R u121 Z2102 121),(R Z3260 u123 123),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1389 91) u123 123),(R u79 Z2424 79),Z3752⟩,⟨(R u76 Z499 76),(R u37 (R u1 Z1672 1) 37),(R u120 (R u114 Z2686 114) 120),Z4025⟩,⟨(R u114 Z929 114),(R u101 Z1938 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4158⟩,⟨(R u85 Z1109 85),(R Z2217 u123 123),Z3319,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1456 21),Z2466,Z3854⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1772 36),(R u120 (R u114 Z2792 114) 120),Z4048⟩,⟨Z985,(R u101 Z1987 101),(R u121 Z3137 121),Z985⟩,⟨(R u85 Z1167 85),(R u101 Z2304 101),Z3428,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1229 u96 96),(R u78 Z2365 78),Z3517⟩,⟨Z372,Z1533,Z2600,Z3982⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2858,(R Z4114 u106 106)⟩,⟨Z1040,(R u120 Z2047 120),Z3211,Z1040⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3661⟩,⟨(R u65 Z450 65),(R u91 (R u79 Z1598 79) 91),Z2647,Z4008⟩,⟨Z894,(R u37 Z1906 37),(R u57 Z2924 57),Z4135⟩,⟨(R u21 Z1077 21),Z2124,(R u120 Z3292 120),(R u21 Z1077 21)⟩⟩,⟨⟨Z141,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u79 Z2428 79),Z3765⟩,⟨(R u76 Z605 76),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z4031⟩,⟨Z943,Z1958,(R (R Z3099 u122 122) u123 123),Z4165⟩,⟨Z1129,(R (R Z2222 u75 75) u123 123),Z3323,Z1129⟩⟩,⟨⟨(R u78 Z290 78),(R u85 Z1481 85),Z2475,Z3898⟩,⟨(R u78 Z654 78),Z1782,(R u114 Z2796 114),Z4083⟩,⟨Z1001,(R u101 Z1997 101),(R u121 Z3150 121),Z1001⟩,⟨(R u85 Z1171 85),(R u101 Z2317 101),Z3447,(R u85 Z1171 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
