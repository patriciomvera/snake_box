import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 688163) (lf 57349) (lf 57349)) (lf 4094009381) (lf 12396644407632502292496) (lf 1711436586065690684)) (node (node (lf 13892706439) (lf 14362001492) (lf 13892706439) (lf 13892706439)) (lf 103366442524850) (lf 68725987057693) (lf 3522841)) (node (lf 10478164998020038606860) (lf 103915996946589) (lf 1859683) (lf 3227975)) (node (lf 30239724216359) (lf 1035945575395639430) (lf 13503516619794991923246) (lf 3211631))) (node (node (node (lf 565253) (lf 16912769148) (lf 565253) (lf 565253)) (lf 4228243495) (lf 14430134419) (lf 1720444884832075838)) (node (node (lf 7674638256168252850316) (lf 139652339056726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015642841255) (lf 9298167940976811278492) (lf 3457321)) (node (lf 14966595727) (lf 11732696719070832541742) (lf 129757741613220) (lf 3178833)) (node (lf 127005875314855) (lf 1794253) (lf 17248936145) (lf 3416479))) (node (node (node (lf 11208351879) (lf 100067638165556) (lf 11208351879) (lf 11208351879)) (lf 3288703017) (lf 999917878962176150) (lf 141304224751841)) (node (node (lf 434181) (lf 16644882534) (lf 434181) (lf 434181)) (lf 8254890043) (lf 15101321435) (lf 3375413)) (node (lf 1335331) (lf 1614019) (lf 130857387475110) (lf 3391835)) (node (lf 1333091880732508196) (lf 14027432133) (lf 679987) (lf 9664364560))) (node (node (node (lf 92918464454791) (lf 125356540198966) (lf 92918464454791) (lf 92918464454791)) (lf 92484965266054652776169490) (lf 14832853147) (lf 3514795)) (node (lf 12282159239) (lf 4094124061) (lf 1585320401457348688) (lf 3178813)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 13429788191944845393964) (lf 3375461)) (node (lf 483375) (lf 14966989007) (lf 8523849851) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 15033172003) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 15101206733) (lf 141304224768189)) (node (node (lf 44533509398537) (lf 876628) (lf 44533509398537) (lf 44533509398537)) (lf 1499191) (lf 105181121531399715726917660) (lf 3326235)) (node (lf 121506572230797) (lf 1135011022429913260) (lf 1876069) (lf 3408201)) (node (lf 56628540153895) (lf 5436383241) (lf 16040911023) (lf 3342703))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 1531274456545771588) (lf 1153061709118554334)) (node (node (lf 221203) (lf 15772418144) (lf 221203) (lf 221203)) (lf 828762948696850582) (lf 53332690034775) (lf 3195179)) (node (lf 12819030159) (lf 12819292335) (lf 61029808136231) (lf 3391829)) (node (lf 127005338427527) (lf 1925327) (lf 17248690353) (lf 3539325))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 136904298930391) (lf 3187075)) (node (node (lf 1237015) (lf 2031851) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 140202833862863) (lf 3506485)) (node (lf 811043) (lf 1613893) (lf 909419) (lf 3211615)) (node (lf 97318121824421) (lf 15906480325) (lf 2056371) (lf 9664552976))) (node (node (node (lf 86321394720901) (lf 16644489270) (lf 86321394720901) (lf 86321394720901)) (lf 12550856883) (lf 16846119067) (lf 3244303)) (node (lf 188425) (lf 4094074925) (lf 193520556802128) (lf 3277119)) (node (lf 125905692598437) (lf 5839052807) (lf 16980484301) (lf 3506533)) (node (lf 1433773) (lf 16040714439) (lf 8523833403) (lf 10469859356)))) (node (node (node (node (lf 1597575) (lf 15435874339) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 1008921229322190992) (lf 1153060609606910172)) (node (node (lf 114908697059469) (lf 17046683732) (lf 114908697059469) (lf 114908697059469)) (lf 1396149973036711974) (lf 139103053766813) (lf 3309861)) (node (lf 990895282853224602) (lf 1564735) (lf 1603340847750594596) (lf 3539273)) (node (lf 56628540137479) (lf 180325276237832) (lf 140203773452495) (lf 3424627))) (node (node (node (lf 2617319431) (lf 123156577386536) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 1540282755446358086) (lf 1148555359906676926)) (node (node (lf 14161240211) (lf 126459138850916) (lf 14161240211) (lf 14161240211)) (lf 136901614297269) (lf 69825498701903) (lf 3326251)) (node (lf 999903581619568782) (lf 1144019321196298414) (lf 13208364209366475784230) (lf 3539285)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 1153052362329948336) (lf 3441023))) (node (node (node (lf 73735) (lf 15772057652) (lf 73735) (lf 73735)) (lf 11879653521) (lf 1794139) (lf 3252619)) (node (node (lf 5838659591) (lf 17047576702) (lf 5838659591) (lf 5838659591)) (lf 12819325107) (lf 14967070935) (lf 3424567)) (node (lf 1859747) (lf 5704818693) (lf 1958123) (lf 3342687)) (node (lf 101716705222821) (lf 1695823) (lf 137454121795762) (lf 139647641436176))) (node (node (node (lf 95118293049477) (lf 14362894422) (lf 95118293049477) (lf 95118293049477)) (lf 1482805) (lf 68725987057755) (lf 3227927)) (node (lf 10537361555) (lf 8389107757) (lf 141302345474257) (lf 3440961)) (node (lf 99517413499013) (lf 56630687883271) (lf 139104127590573) (lf 3424615)) (node (lf 1925295) (lf 8781650092566125265038) (lf 17114816731) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 1925283) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 5704933395) (lf 1153060608667254972)) (node (node (lf 114910844559501) (lf 14362173526) (lf 114910844559501) (lf 114910844559501)) (lf 11437260579116744491030) (lf 139103053652125) (lf 3326247)) (node (lf 10805797015) (lf 8523341879) (lf 129757741859012) (lf 3260747)) (node (lf 100617059377319) (lf 876623) (lf 9372022478413690945710) (lf 3187075))) (node (node (node (lf 9597689991) (lf 15771959336) (lf 9597689991) (lf 9597689991)) (lf 8781505959783715618958) (lf 119311441748167) (lf 17249067257)) (node (node (lf 696339) (lf 138553766936676) (lf 696339) (lf 696339)) (lf 136351858475176) (lf 12913288357932669026382) (lf 3309873)) (node (lf 15100813469) (lf 21475344444) (lf 131407143297191) (lf 3473751)) (node (lf 22542605918217) (lf 6241755205) (lf 1007699) (lf 85771570872336))) (node (node (node (lf 2751602697) (lf 13087719478) (lf 2751602697) (lf 2751602697)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 10256777044238822162438) (lf 16845856923) (lf 17114587351) (lf 3359035)) (node (lf 55528357437477) (lf 11953940565911115702276) (lf 68726792429645) (lf 3473761)) (node (lf 828759099802173576) (lf 6375989319) (lf 140754200232120) (lf 98966515908636))) (node (node (node (lf 9731956871) (lf 1597547) (lf 9731956871) (lf 9731956871)) (lf 103916265447603) (lf 68725987057749) (lf 3408153)) (node (lf 12550627475) (lf 95509714816837451367415836) (lf 9445746397716005191840) (lf 3547567)) (node (lf 8412526040113757855906) (lf 127007486173319) (lf 1957999) (lf 3178861)) (node (lf 3288703013) (lf 6510223437) (lf 2072701) (lf 12214255651))))) (node (node (node (node (node (lf 1161947396767268868) (lf 1335380) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 3020201997) (lf 15101206735) (lf 1711436586065559612)) (node (node (lf 13892968591) (lf 15033172052) (lf 13892968591) (lf 13892968591)) (lf 101167217918116) (lf 68725718556749) (lf 3162395)) (node (lf 103914654638235) (lf 139100905971885) (lf 6913040483) (lf 3293511)) (node (lf 25841275035655) (lf 5436399685) (lf 13503584176538449985582) (lf 3244399))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 3154436111) (lf 14698569875) (lf 1720444884831944766)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105015642742935) (lf 1135028616763637916) (lf 3506473)) (node (lf 10403111055) (lf 12819325111) (lf 1892455) (lf 3211601)) (node (lf 127004935774343) (lf 1925325) (lf 17248936113) (lf 3441021))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 13355835527) (lf 13355835527)) (lf 3288702993) (lf 972895731106496662) (lf 17249050849)) (node (node (lf 696325) (lf 138553901154406) (lf 696325) (lf 696325)) (lf 4228341811) (lf 123710025162959) (lf 3391797)) (node (lf 303139) (lf 1630403) (lf 1071983720075411622) (lf 3178845)) (node (lf 1333088032240467976) (lf 14832771277) (lf 1666398938913718322) (lf 123154966773776))) (node (node (node (lf 92918464454789) (lf 126456051843126) (lf 92918464454789) (lf 92918464454789)) (lf 12282405043) (lf 14967070931) (lf 3547567)) (node (lf 14429642887) (lf 8389107771) (lf 193520556818524) (lf 3244349)) (node (lf 88255274378863047984037892) (lf 5839118407) (lf 16980484325) (lf 3391845)) (node (lf 876591) (lf 16040730831) (lf 8389615707) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 15033720928) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 123709085556881) (lf 139105067180221)) (node (node (lf 10035244958226898321416) (lf 1925204) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 34638307680295) (lf 105181121517887267174711324) (lf 3522845)) (node (lf 121508719730829) (lf 1135011022429913244) (lf 55531981545509) (lf 3424585)) (node (lf 56627600613383) (lf 180325276237892) (lf 17114718415) (lf 3482023))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 1761367) (lf 1153061709118554302)) (node (node (lf 1812127763) (lf 16644833376) (lf 1812127763) (lf 1812127763)) (lf 855785096552431766) (lf 69825498701915) (lf 3244331)) (node (lf 855771900466610318) (lf 140200551833775) (lf 1612349146651181126) (lf 3424597)) (node (lf 127005875298439) (lf 1794243) (lf 140753462198480) (lf 3359103))) (node (node (node (lf 7305658333200028598407) (lf 125356405981236) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 15034163414) (lf 3195139)) (node (node (lf 3691175955) (lf 16912449643) (lf 3691175955) (lf 3691175955)) (lf 12819341499) (lf 15101321423) (lf 3522869)) (node (lf 1351843) (lf 5704884293) (lf 876643) (lf 3277151)) (node (lf 101716168335525) (lf 13758931085) (lf 1859795) (lf 15771762704))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 9224371956933029675162) (lf 3522833)) (node (lf 18790662152) (lf 4094074909) (lf 123710025212121) (lf 3350935)) (node (lf 99517145063557) (lf 6912794631) (lf 16980484269) (lf 3539301)) (node (lf 1532077) (lf 13893165199) (lf 17114833147) (lf 16644276252)))) (node (node (node (node (lf 1335443) (lf 15436374118) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 1728595) (lf 1153060609606910140)) (node (node (lf 114908697059465) (lf 123159664394326) (lf 114908697059465) (lf 114908697059465)) (lf 1396149973036711958) (lf 139103322218701) (lf 3326245)) (node (lf 8117414157133615939724) (lf 4228341815) (lf 1603336999258325028) (lf 3162443)) (node (lf 88858040197222780681601030) (lf 180325276221448) (lf 140203773452463) (lf 3506547))) (node (node (node (lf 2617434119) (lf 125355600674856) (lf 2617434119) (lf 2617434119)) (lf 11745419407) (lf 1540282755446358038) (lf 141304359002361)) (node (node (lf 945853788618670227) (lf 15301697636) (lf 945853788618670227) (lf 945853788618670227)) (lf 136901614297257) (lf 69825364451415) (lf 3178801)) (node (lf 999903581619536014) (lf 4228358193) (lf 131407143526599) (lf 3359063)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 140753461969072) (lf 3473791))) (node (node (node (lf 2751537159) (lf 16644472884) (lf 2751537159) (lf 2751537159)) (lf 797232803100295312) (lf 6376104027) (lf 3260675)) (node (node (lf 5838921751) (lf 16913465468) (lf 5838921751) (lf 5838921751)) (lf 12819325083) (lf 17114587355) (lf 3473719)) (node (lf 1351717) (lf 6778560517) (lf 1925347) (lf 3375457)) (node (lf 101716168319113) (lf 5436465223) (lf 141303956054201) (lf 10469269532))) (node (node (node (lf 112711552966797) (lf 15033983072) (lf 112711552966797) (lf 112711552966797)) (lf 3557187621) (lf 53332555816989) (lf 3277079)) (node (lf 12550643867) (lf 8389107741) (lf 123709622460577) (lf 3473729)) (node (lf 125906229502117) (lf 12027736550504854511622) (lf 130307497500845) (lf 3457383)) (node (lf 1925307) (lf 1712209) (lf 17114816699) (lf 11275624488)))) (node (node (node (node (lf 73733) (lf 2031651) (lf 73733) (lf 73733)) (lf 3288719399) (lf 6107619411) (lf 2089087)) (node (node (lf 6493974569610265067656) (lf 15772336214) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957927) (lf 1135030266232520908) (lf 3375401)) (node (lf 14966595739) (lf 8523341871) (lf 129757741858980) (lf 3293515)) (node (lf 96218610196615) (lf 1486246157188972620) (lf 17248936173) (lf 3219847))) (node (node (node (lf 10134560903) (lf 16644374568) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 122610110881991) (lf 141304358969569)) (node (node (lf 237573) (lf 139653278580836) (lf 237573) (lf 237573)) (lf 1531963) (lf 12913288357382577635406) (lf 3326257)) (node (lf 15100813457) (lf 175926021685296) (lf 130857387704518) (lf 3490135)) (node (lf 26940786663433) (lf 7315497029) (lf 1007667) (lf 92368640737296))) (node (node (node (lf 139273) (lf 12214501430) (lf 139273) (lf 139273)) (lf 3557187603) (lf 14967087323) (lf 3350935)) (node (lf 12282159251) (lf 9224227824150620029082) (lf 17114587343) (lf 3391803)) (node (lf 55528894308389) (lf 125907840311429) (lf 68726792429613) (lf 3490145)) (node (lf 828759099802157192) (lf 7449731143) (lf 16711876792) (lf 100066027552796))) (node (node (node (lf 11745239183) (lf 2031811) (lf 11745239183) (lf 11745239183)) (lf 101716973740197) (lf 53332555767837) (lf 3424537)) (node (lf 14698111123) (lf 103916399665309) (lf 9445746397716005126304) (lf 3293509)) (node (lf 8412490009117514285188) (lf 127008023044231) (lf 69826438291535) (lf 3244397)) (node (lf 4094042157) (lf 5436448785) (lf 68727732019293) (lf 12215148598))))) (node (node (node (node (node (lf 1106053) (lf 14362001443) (lf 1106053) (lf 1106053)) (lf 7315234853) (lf 123709085573265) (lf 14020088513050138345532)) (node (node (lf 927837190414786694) (lf 15301640276) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366241173668) (lf 68725718556701) (lf 3244315)) (node (lf 121506840682651) (lf 139100905971869) (lf 15504023779) (lf 3342663)) (node (lf 56628003282983) (lf 4765294601) (lf 17114718439) (lf 3285391))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 981902380672499858) (lf 1720444884026638398)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855785096552530086) (lf 1135030266232406172) (lf 3522857)) (node (lf 12819062935) (lf 140200551866551) (lf 61029808365639) (lf 3342673)) (node (lf 100617059360903) (lf 1695939) (lf 17248919761) (lf 3473789))) (node (node (node (lf 11208417415) (lf 12080283700) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 999917878962077846) (lf 17249018081)) (node (node (lf 696373) (lf 139653412798566) (lf 696373) (lf 696373)) (lf 4228341787) (lf 140202833862871) (lf 3424565)) (node (lf 319523) (lf 1728707) (lf 1925227) (lf 3277149)) (node (lf 1333091880732508168) (lf 15906513101) (lf 2056419) (lf 125353990062096))) (node (node (node (lf 92368171745412) (lf 12214689846) (lf 92368171745412) (lf 92368171745412)) (lf 12550840499) (lf 16846151899) (lf 3383707)) (node (lf 14429905047) (lf 68723570860085) (lf 1585320401457348688) (lf 3277117)) (node (lf 88255274414894044026257412) (lf 6912860231) (lf 15906676941) (lf 3424613)) (node (lf 876603) (lf 14027448463) (lf 8389615675) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 15301640227) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 14027432081) (lf 141304224522429)) (node (node (lf 10035389090457605750792) (lf 2031700) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 30239992635415) (lf 139103322218715) (lf 3178789)) (node (lf 846764701413228684) (lf 1135011022429847708) (lf 59930162274341) (lf 3457353)) (node (lf 30239724199943) (lf 1477224662940811272) (lf 17114718383) (lf 3359091))) (node (node (node (lf 13221798021) (lf 11274977320) (lf 13221798021) (lf 13221798021)) (lf 11879702671) (lf 52232641470535) (lf 1153061709118423230)) (node (node (lf 12013723795) (lf 138553498501216) (lf 12013723795) (lf 12013723795)) (lf 855784546461073558) (lf 53332690001999) (lf 3260715)) (node (lf 999887088542466190) (lf 17114325175) (lf 1612349146651181094) (lf 3473749)) (node (lf 6715398561535624495238) (lf 1053962173398220994) (lf 140753462198448) (lf 3383707))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 11879686313) (lf 16644776150) (lf 3219847)) (node (node (lf 5838659603) (lf 16913358972) (lf 5838659603) (lf 5838659603)) (lf 12685107355) (lf 17114603743) (lf 3359031)) (node (lf 1368227) (lf 6778626117) (lf 1007723) (lf 3293535)) (node (lf 101716705222823) (lf 15906611405) (lf 1859763) (lf 16644177936))) (node (node (node (lf 112710479126669) (lf 139650191573046) (lf 112710479126669) (lf 112710479126669)) (lf 12550824083) (lf 1810525) (lf 3277077)) (node (lf 1270046982634954770) (lf 8389107765) (lf 123709890961617) (lf 3375425)) (node (lf 125906229469349) (lf 56630687948871) (lf 15906480301) (lf 3359079)) (node (lf 1925293) (lf 16040845519) (lf 16980599003) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 1925155) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 5839167571) (lf 1153060609606779068)) (node (node (lf 114909770817679) (lf 125358687682646) (lf 114909770817679) (lf 114909770817679)) (lf 1396146124410372118) (lf 123709890863261) (lf 3211559)) (node (lf 990895282651873420) (lf 8523341883) (lf 13134568224772871192612) (lf 3195211)) (node (lf 88859811084653856798556166) (lf 745549) (lf 131407143362735) (lf 3252619))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 1540278906820018198) (lf 17249067261)) (node (node (lf 237587) (lf 15772450916) (lf 237587) (lf 237587)) (lf 136901614280873) (lf 69825364418639) (lf 3211569)) (node (lf 999903581216882830) (lf 175926021685296) (lf 131407143526567) (lf 3408215)) (node (lf 1384489) (lf 7315529805) (lf 140753327751344) (lf 3506559))) (node (node (node (lf 2751537157) (lf 138550545711156) (lf 2751537157) (lf 2751537157)) (lf 1466419) (lf 6376087635) (lf 3293443)) (node (node (lf 47832446984211) (lf 17047683198) (lf 47832446984211) (lf 47832446984211)) (lf 16845889723) (lf 140202699579599) (lf 3506487)) (node (lf 29140078370853) (lf 55531042086981) (lf 2056427) (lf 3408225)) (node (lf 828759099802173604) (lf 6376005711) (lf 17181909208) (lf 10940022812))) (node (node (node (lf 1171471) (lf 15302418532) (lf 1171471) (lf 1171471)) (lf 4094074917) (lf 68725718605909) (lf 3293463)) (node (lf 14698127515) (lf 68723570810925) (lf 9445746397716005191888) (lf 3506497)) (node (lf 125906229436549) (lf 127008023109831) (lf 139104127393965) (lf 3506535)) (node (lf 1053944579064430754) (lf 6510223439) (lf 16846119099) (lf 12080021539)))) (node (node (node (node (lf 2483101701) (lf 2031779) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 5839151123) (lf 69826438225983)) (node (node (lf 7674566190327676371080) (lf 16644751446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105015777091751) (lf 1008927827197264028) (lf 3408169)) (node (lf 10805764239) (lf 69823216705591) (lf 125909249589412) (lf 3342667)) (node (lf 127005338443943) (lf 1695949) (lf 16040960209) (lf 3375485))) (node (node (node (lf 11208302727) (lf 138549740404776) (lf 11208302727) (lf 11208302727)) (lf 3288719401) (lf 119311441649815) (lf 17249067233)) (node (node (lf 434205) (lf 15435915366) (lf 434205) (lf 434205)) (lf 4228358203) (lf 123710025195735) (lf 3227955)) (node (lf 123705863938193) (lf 21475344432) (lf 130857387704486) (lf 3539287)) (node (lf 26940786647049) (lf 7315628109) (lf 811091) (lf 98965710602256))) (node (node (node (lf 2751602697) (lf 117659958689846) (lf 2751602697) (lf 2751602697)) (lf 3959873587) (lf 14832853203) (lf 3416479)) (node (lf 14429642899) (lf 1548349) (lf 1843297) (lf 3440955)) (node (lf 55528088969221) (lf 112163408068740) (lf 68726792233005) (lf 3514795)) (node (lf 385069) (lf 7449862223) (lf 140754200232120) (lf 13087506460))) (node (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (lf 103916265447589) (lf 68725987057741) (lf 3473689)) (node (lf 1286173) (lf 139100906021045) (lf 9445746397715736690848) (lf 3342661)) (node (lf 8412526040113556504708) (lf 963883583311200390) (lf 69826438291503) (lf 3309933)) (node (lf 3288702989) (lf 53331750395921) (lf 68726792364093) (lf 1597475))))) (node (node (node (node (node (lf 1204357) (lf 14362632278) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 14027448465) (lf 1711436585126035516)) (node (node (lf 1187857) (lf 15435874388) (lf 1187857) (lf 1187857)) (lf 103366442524836) (lf 105180088500219139439820828) (lf 3293467)) (node (lf 103914386186381) (lf 139100905906333) (lf 8634112179769926238370) (lf 3375433)) (node (lf 30239321546759) (lf 5436399625) (lf 16040911055) (lf 3309935))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 6241820741) (lf 141304358985967)) (node (node (lf 188435) (lf 15033262176) (lf 188435) (lf 188435)) (lf 855785096552530070) (lf 1826911) (lf 3162411)) (node (lf 12819062927) (lf 17114325179) (lf 61029808365607) (lf 3375445)) (node (lf 127005875364007) (lf 1794255) (lf 17248919729) (lf 3506557))) (node (node (node (lf 13355901063) (lf 117659824472116) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 999917328870719638) (lf 3162371)) (node (node (lf 10182981059645553131524) (lf 2031723) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 8254906427) (lf 15101321431) (lf 3473717)) (node (lf 417827) (lf 1859779) (lf 893035) (lf 3342685)) (node (lf 1333091880732491784) (lf 14832738501) (lf 2056403) (lf 126453501706256))) (node (node (node (lf 9887797121271134789636) (lf 15772074038) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12148170899) (lf 14698569883) (lf 3244301)) (node (lf 118209782145159) (lf 68723570860061) (lf 193520556818512) (lf 3309885)) (node (lf 99517413531813) (lf 6912925767) (lf 15906676909) (lf 3457381)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 8523833435) (lf 126454307012636)))) (node (node (node (node (lf 1335431) (lf 15302156388) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 15101206673) (lf 139104127525053)) (node (node (lf 10035389090457605734408) (lf 16912449620) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 34638307581975) (lf 123709890977949) (lf 3227941)) (node (lf 990879889489084556) (lf 1135011022027194524) (lf 1603340847750594628) (lf 3490121)) (node (lf 56628540203047) (lf 180324605132808) (lf 16040714415) (lf 3391859))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 52232641372183) (lf 1153061708313116862)) (node (node (lf 14161207443) (lf 139653010145376) (lf 14161207443) (lf 14161207443)) (lf 101717107974313) (lf 69825498701911) (lf 3309867)) (node (lf 999903581619568790) (lf 17114325167) (lf 1612345298024710182) (lf 3490133)) (node (lf 8486322024707362447522) (lf 1679437) (lf 130857723101360) (lf 3408255))) (node (node (node (lf 2751537159) (lf 12080472116) (lf 2751537159) (lf 2751537159)) (lf 11879686289) (lf 16644833497) (lf 3227907)) (node (node (lf 3691175943) (lf 17046683755) (lf 3691175943) (lf 3691175943)) (lf 16845873339) (lf 140202699612375) (lf 3408183)) (node (lf 1466531) (lf 6778691653) (lf 1941739) (lf 3318163)) (node (lf 97318121824393) (lf 15906480269) (lf 1728691) (lf 138548129792016))) (node (node (node (lf 112711552868493) (lf 1597524) (lf 112711552868493) (lf 112711552868493)) (lf 6863008549520194945170) (lf 53332555817045) (lf 3293461)) (node (lf 1270064574820999186) (lf 4094009373) (lf 123709890961569) (lf 3408193)) (node (lf 125905424130181) (lf 47834057990151) (lf 139104127590605) (lf 3408231)) (node (lf 1532079) (lf 16040714383) (lf 16980598971) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 1335403) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 6107603027) (lf 1139548160517701820)) (node (node (lf 114908697043081) (lf 126458199326806) (lf 114908697043081) (lf 114908697043081)) (lf 1396149973036613654) (lf 139103322218653) (lf 3309863)) (node (lf 990895282853224588) (lf 4228309039) (lf 1603340847750348836) (lf 3244363)) (node (lf 88859811120685952352403462) (lf 745551) (lf 140203773255855) (lf 3449251))) (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1540282755446259734) (lf 141304359002337)) (node (node (lf 434195) (lf 16644866148) (lf 434195) (lf 434195)) (lf 101717040857256) (lf 12913153249393756520526) (lf 3244337)) (node (lf 10805813393) (lf 175926021685296) (lf 127008828350631) (lf 3424599)) (node (lf 26940786663461) (lf 5436448781) (lf 1007715) (lf 3539327))) (node (node (node (lf 73733) (lf 139650057355316) (lf 73733) (lf 73733)) (lf 3691421747) (lf 8255168603) (lf 3318163)) (node (node (lf 47832446984199) (lf 139654889193596) (lf 47832446984199) (lf 47832446984199)) (lf 12550824091) (lf 14967038159) (lf 3522871)) (node (lf 24741763391493) (lf 55531042021381) (lf 1941613) (lf 3440993)) (node (lf 792726454291169416) (lf 7449747535) (lf 17181909176) (lf 92369446043676))) (node (node (node (lf 1216014783430647814) (lf 15436636262) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1387141674136125476) (lf 53332555767885) (lf 3375385)) (node (lf 120407060603027) (lf 68723570810909) (lf 8302034753247350751392) (lf 3522881)) (node (lf 6641602578041397330052) (lf 118211393151111) (lf 9298226494919463764140) (lf 3539303)) (node (lf 1417261) (lf 5436465169) (lf 9372081034554964132026) (lf 12080930868)))) (node (node (node (node (lf 303109) (lf 16912449571) (lf 303109) (lf 303109)) (lf 7449485359) (lf 14698602707) (lf 1720444884832075870)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107859607) (lf 1135030266232520860) (lf 3424553)) (node (lf 12819112087) (lf 69823216672815) (lf 1062975421309026468) (lf 3391821)) (node (lf 100616656707719) (lf 1679555) (lf 16040960177) (lf 3391869))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (lf 3288719377) (lf 999917878962176198) (lf 17249050873)) (node (node (lf 696349) (lf 15772467302) (lf 696349) (lf 696349)) (lf 4094124083) (lf 140202833862875) (lf 3309875)) (node (lf 123156108116112) (lf 21475328048) (lf 127008761233574) (lf 3359067)) (node (lf 10920688686960707141640) (lf 100344827939109294114897932) (lf 811059) (lf 100065222246416))) (node (node (node (lf 335881) (lf 123157516910646) (lf 335881) (lf 335881)) (lf 3691405331) (lf 16846135515) (lf 3449251)) (node (lf 118209782145171) (lf 4094124085) (lf 53332690051153) (lf 3522875)) (node (lf 55528894341157) (lf 125357547602052) (lf 13429720636300764741676) (lf 3539297)) (node (lf 483373) (lf 14027448519) (lf 2056315) (lf 10469670940))) (node (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (lf 846777897163571364) (lf 53332555702301) (lf 3490073)) (node (lf 6241624093) (lf 139100906021021) (lf 9445746396616225063072) (lf 3211591)) (node (lf 1368103) (lf 1035941177349128326) (lf 69826438094895) (lf 3342701)) (node (lf 7315267629) (lf 6510223377) (lf 1711436586065690716) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5a46cc3670861 0x237633d88db8f2e 0x237e0b88301050d 0xa1a470c263054d) (w 0x178431148e382d6 0x239e20a843291cb 0x23a62ff85b90851 0xfc2475c5b90c45)) (q (w 0x8bc2658133008e 0x1e843b1422f8456 0x1994399843691db 0x1cca477c0eb0cee) (w 0x23ce38388f18f5a 0x19dc47ac7ad0d99 0x23e63d0879e91ef 0x23f62ff88fb8eaa))) (q (q (w 0x156423e88ff89c6 0xf2c1e381149203 0x13c02a80029207 0x241e2e6853c920b) (w 0x19da484c5c70c51 0x3ac219890b91e2 0x16ec149490d80b6 0x1ec436a890f8c46)) (q (w 0x1cdc39d865f0cc2 0x132c26083ac9223 0x24562e084329227 0x1eaa48bc5eb0c21) (w 0x246e3ce89198f5a 0x74e14281d30501 0x215c48bc633122d 0x212a48ec85310aa)))) (q (q (q (w 0x221248fc8550ac6 0x14aa490c88f0ac6 0x1eb439349238a06 0x1e8437749258e66) (w 0x24a63cd8714924f 0x1d4a495c5eb0c29 0x24be3d5892d8f5a 0x1e342e1493189ce)) (q (w 0xcbc0fa478d8cca 0x24d631985d49267 0x1ce2362c7970d89 0xaaa49bc7730f16) (w 0x16f42894939865a 0x24f619682a69277 0x1d5449fc7a10e51 0x24b649687329283))) (q (q (w 0x1bd44a1c75d0eb5 0x251e49386c2928b 0x1e5c3954949866a 0x25362dc861e9297) (w 0x1d524a7c6610f69 0x17ac30949518f42 0x5b445a81f492a7 0x188a4aac14b02ce)) (q (w 0x1eb437649578632 0x256e31b892a92b3 0xa444aec8f50dd9 0x59c0fa495f867a) (w 0x258e366829092c3 0x19d24b2c5630c31 0x1d3c38d46578cae 0x19d60f3839b0d5e))))) (q (q (q (q (w 0x259e2a8858d03e9 0xa1a4b4c2670501 0xb7430a496b82ce 0x79c32d86b092db) (w 0x25be47584308d63 0x18524b8c75509d1 0x1e543384973860a 0x139c4a2833c8ce3)) (q (w 0x25de10481f492eb 0x5a4bcc7a10d85 0x186243dc81d10f6 0x1cb24bdc4990ad2) (w 0xa024bec7670f16 0xc940fa497f860a 0x25664ac87aa864b 0x17244b94981867a))) (q (q (w 0x1cbe3ae872e9307 0x18624c2c2b50bad 0x131c22249878aae 0x262e3d6876c9313) (w 0x179c311498d8ec2 0x26462b185aa931f 0x79a4c9c4910759 0x125c4b946af8d5e)) (q (w 0x265e07a812c932b 0x3de21180f708d5 0x1fea4ccc8eb0865 0x266e0a6814f0552) (w 0xce24bfc26312fd 0x1b3414a499d92ba 0x1b143d1499f8cca 0x26863cb87a28d8b)))) (q (q (q (w 0x2282362c6c50c05 0xce418c89a38c72 0x180c2f089a2934b 0x269e11d833e9347) (w 0x1e724d4c51b1109 0xc64301829111ea 0xc6414849ab8bc2 0xc644ce8290935b)) (q (w 0x249e493879e935f 0x1e5c37849b18672 0x17d42e849b38d3e 0x12043628276936b) (w 0xa7409a42f785ee 0xe6c49487808d8b 0x1cec4b749b78b02 0x1b5432f86610f62))) (q (q (w 0xc6425782910da2 0x1cde3cb873692df 0x26ee21889b98f62 0x25bc2dd85c112ae) (w 0x1e5c385496f895e 0xe444dfc757137b 0x18a24e1c4e71383 0x1e5c36849c58bd6)) (q (w 0xa444e4c7b1138f 0x1e5432749cb8c46 0x273e00186ab139b 0x1a7a4e8c30303e9) (w 0xbf44e849d38f2e 0xc4e6871693a3 0xb542fb49cd8736 0x275613585d1054e)))))) (q (q (q (q (q (w 0x2cc4ebc2d90bed 0x180a4ecc2670ba2 0x277627489db91f6 0xa0a4efc79d0c01) (w 0x95c13b496192c2 0x278e131828293c3 0x1c224f2c4af0861 0x10a24f3c7290f42)) (q (w 0x19944b149e99282 0x257a4f5c70712c7 0x1244235495f8632 0xc6419e49ed81ea) (w 0x27c616e828093df 0xa424f9c5bf0521 0x4dc09949f584ae 0xbfc18381f493ef))) (q (q (w 0x264e24c899293f3 0x188a4fdc15b0a25 0xb4c19849fd925e 0x19624ffc133025a) (w 0x99c05946598cb6 0x146c2d381da8cb7 0x9fa500c2b502da 0x7d413285d1059e)) (q (w 0xa42501c1db049a 0x143a502c4290b82 0x1ca43b184290b7a 0x28263848a078cba) (w 0xa04191820f03e9 0x282e13188e10506 0x1882506c2690ba1 0x1b4432f87b10b02)))) (q (q (q (w 0x1b464e582910962 0x283e3da894309c1 0x1b54508c75d0e75 0x28564b480169427) (w 0x56c0e04a1791c6 0x286e13481f49433 0x1ccc332875309c5 0x105450fc431143b)) (q (w 0x2a40764a2188f2 0x288e18c89f48153 0x7d2512c5ed0ba1 0x17b42f783ad0aea) (w 0x264c4fc86190c2a 0x28a622585d4944f 0x254627489510d85 0xce247dc8fb09d1))) (q (q (w 0x28b62718a2b928a 0x112a517c4150861 0x1374518c5d50876 0x28d64d886029467) (w 0xeb24a3c9470671 0x16cc2d683df0ada 0x10ac2254a378686 0x7d40e68a369473)) (q (w 0x17cc11885d7035a 0x18a431785550be2 0x14e4024814d1466 0x276e4ed84e29467) (w 0x137414e8a310c5d 0x16cc10685aa9463 0x28cc51885d6841b 0x10ec3144a318a72))))) (q (q (q (q (w 0x28ee21d85d49467 0x8342bb4a3d8c5e 0xf9c1be4a3f8b56 0x8a40e681ac9483) (w 0x2906520862e9487 0x1802522c5f303e9 0xbb419f8a47924e 0x6b415888471493)) (q (w 0x16ac11d81cd0aae 0x26ba525c14d0b66 0x292a526c25705da 0x8a42d94a4b8bc2) (w 0x22841be83df1496 0x292e29c80490686 0xa52527c05f1385 0x95c21b8a519426))) (q (q (w 0x29562578a5381a6 0xdf452bc3df0b65 0x8a452dc34314b3 0x2976024814d035a) (w 0x297e079820d03e9 0xbb44d3c9a70b65 0x138c2408a5f0fb2 0x174252fc6ed0ea6)) (q (w 0x1ccc218841313ae 0xf9c09a8a5f0cca 0xdf41d383a907be 0xfac2fc83610686) (w 0xa7c14d82b106fa 0x12bc52e81a7053a 0x14dc024814d0686 0x215a4ebc5391496)))) (q (q (q (w 0x3cc15887ef017a 0x83411481f5035a 0x292e468814d0b66 0x1a8c52ec75d0e1d) (w 0x1b12530c39114bf 0x292c11481ad053e 0xfac1ef83e70b66 0x5341a189d706fa)) (q (w 0x296a362c5390092 0x14e402486c5039a 0x216c52688448d8b 0x275e0bf81a1056a) (w 0x17441798255135d 0x4d409b84690fbe 0xf141d684110266 0x8c411485b30b5a))) (q (q (w 0x13740d6885b0466 0x292e445817f029a 0x10442348137025d 0x16cc2d683c5075a) (w 0x26a2531c88b09ba 0x1b0c13b815302b6 0xcfc2ab86ef0cba 0x452361c2ed1492)) (q (w 0x117c0fa806b042a 0xf141d685f508d2 0x9142d985ad0f82 0x2f43ef86c30476) (w 0x198c3404a659116 0x299e05e87de8d03 0x9cc0df4a6394c6 0xcfc378865f0d3e))))))) (q (q (q (q (q (q (w 0xbb45328a630476 0xa6c15885d1108a 0xd0c52581a7053a 0x14e4024817f029a) (w 0x20b402f85e10a6e 0x10ec21e889113ae 0x175436283750872 0x275e26884408d8b)) (q (w 0xe42362ca310d89 0x3240754a4b80be 0x298653081c294c7 0x16b2362c6c50bad) (w 0xd3c2144a658aae 0x29ae05f87d894d3 0x1d54536c3f309d1 0x17fc3cf865d0b66))) (q (q (w 0x73442b8a650bc2 0x11e429c85d7056a 0x29c64a587a294df 0xa537c0c514dd) (w 0x1b12539c6510c9e 0xfcc2d54a75818a 0x17dc23480b294ef 0x9ec0ba85d1002e)) (q (w 0xadc13dc1f103de 0x175c2fc814d035a 0x29ee4f3838e94f3 0x16b42d983c50aed) (w 0x6b40f482290aef 0x212c45a8a7d8562 0x29f44134a7f829a 0x29f62fc814d1072)))) (q (q (q (w 0x16f411d8a650a1d 0x1d8c3518429038a 0x1c3c32e86610e52 0x29f402f838f0e12) (w 0x17e40bf8a7f069e 0x7ac2fb4a6588f2 0x174442881770742 0xb414d82b106ba)) (q (w 0x155c28d851914f2 0x17e40a685e10bfe 0x29fe1a488e894fb 0x9ec28d851d0aae) (w 0x29f442b82b1035a 0x17e40a687290f3e 0xfcc2d94a7d88f2 0x8a428e8349071a))) (q (q (w 0xd841a181ad14f2 0x4ba53cc049029a 0x7d409b8a8181e6 0xfcc1ff820d0f7a) (w 0xa7442887d909d2 0x17c53c81a70562 0x1c2405f8479029a 0x10f453e865d0eaa)) (q (w 0x175422584390876 0x29d41b08a6509ba 0x14dc51886c514de 0x2a0e1a180490a72) (w 0x29e418c80e9052d 0x209c41f82b11052 0x197436787091506 0x112c21c843d14fa))))) (q (q (q (q (w 0x5fc26e83430baa 0x29bc53a8a650a6e 0x12429c8a310d8a 0x2882362c5d706c2) (w 0x16ec14a4a21895e 0x1640754a318bfe 0x1b343958a0494cb 0x1e743d186650cbe)) (q (w 0x29be1e0835c940b 0x155c28d85af02ea 0xd245028a758bfe 0x29f6064829694f3) (w 0x107c332827b0d9a 0x15942ff83ad0f3a 0x29e428c851d0aae 0x178430d85f90632))) (q (q (w 0x19e45314a7983e2 0x1e7c20f865d04f6 0x155c2b285ff075a 0x186c2fc85190a3a) (w 0x110213dc1f10bc2 0x10a406484a70826 0x1d5439580eb09c6 0x1e8c32e865f0cf2)) (q (w 0xd2453a8a838f3e 0x29e4414805f04f6 0x5fc0a681ad056e 0x29ba13dc4790bc2) (w 0x146c2d78a6f805a 0x29e620f89b494eb 0x159c2b281f5075a 0x29d428c4a858a9e)))) (q (q (q (w 0x69c14d8a85150f 0x5da13dc14d04f6 0x14641588209005a 0x8a42d381ad0a36) (w 0x9ee2e9814d04f6 0x209c544c05f071d 0x1c243d1860305da 0x1ca4395865d0cbe)) (q (w 0xd3c4254a8b8852 0x129c3ab84e2951b 0x104c38584410cbe 0xa7c02f8a8b071e) (w 0xd8415b8827151a 0x29b2547c479018a 0x155c32f85af0eae 0x2a0c1c785ff0e16))) (q (q (w 0x29b623c836100be 0xb8c541c6b10f11 0xc644d786d105e2 0x17843f888371052) (w 0x2a462f08a6d0da3 0x2a4e1f985570b5d 0x1e8c54ac4e90bfe 0x1cac32e865f0eaa)) (q (w 0x2a42395c4790e52 0x1cac23c84290b82 0x1e7454a4a918bc2 0x2a6623c8a978ea6) (w 0xc3c0879b0c95 0x33c25885490b02 0xa5c4ab8621028e 0xd3c4304a9b8522)))))) (q (q (q (q (q (w 0x2a7418c8a9a953b 0x2a6433286cd0f56 0x8a454880b90186 0x2a3c15881ad0432) (w 0x534291834304f6 0x14dc29c804902fe 0x1b142e983750bc2 0xd2428e8a8c84f7)) (q (w 0x1b3414885c10852 0x1cac54c83190cca 0xad40e581cd1082 0x5fc062827b0342) (w 0x11e42f085370a72 0x2a3e1dd85fe84f7 0x1c5c32e839b0f3e 0x12ac19e86510dde))) (q (q (w 0x78c10f857f0c9e 0x2a6c00186210c46 0x2a6433280c30f56 0x32c06784790bc2) (w 0x78e1488147052e 0x1e7c54689f10c05 0x1bbc0e4865d0a42 0x8a42d3833d035a)) (q (w 0xa4412a81e30476 0x3141a4817f029a 0x78e14485e108f2 0x1bb454c823b0679) (w 0x1de41a7855e9523 0x12c41cd87130c92 0xbc42a383bb0956 0x1d6c30185ff09c6)))) (q (q (q (w 0x1bd432e86610f3e 0x11e42f0833d0dde 0x1e7c3ad8a94953f 0x1bbc37a865d0cc2) (w 0x98c1404a9588f2 0x2a8e5468a9d1543 0x2852552c3490a32 0x70c4134a1582ea)) (q (w 0x285442081a10712 0x13a4551851d02a6 0x1e7c32e869d0eaa 0xb7455285570bfe) (w 0x2a7c11d8a950672 0x2a4433286cd03c6 0xd240bf814d0a46 0x78e2f08479018a))) (q (q (w 0x5340d38a1b054d 0xe240e18828942b 0x13a450a884102da 0x1e7c32e869d0eaa) (w 0x155c21e81530bfe 0x159c2ed851d0a9e 0x11e429b817f0a32 0x10f42ed43898692)) (q (w 0xe245468a9d11c2 0x3140f183110632 0x14dc29c80490686 0xa8454241e38bc2) (w 0x159c0a681a7142a 0x31442042a18a9e 0x2a140fa82650713 0x29d254ac8670ace))))) (q (q (q (q (w 0x2a5428c851b0392 0x1efa53ac14d033a 0x1c241c683ff13ee 0x155c2ff879f0cba) (w 0x17c05f87db150e 0x20a411982310452 0xd841a18a75035a 0x14dc29c8049029a)) (q (w 0x27de23c83750bc2 0x2a1c11481c90359 0x28142ff85570a36 0x5341a189f70632) (w 0x14dc29c804902fe 0x27524fbc4790bc2 0x5c1ae83a10746 0x275628c851b005a))) (q (q (w 0x10e44fb8a758542 0xd0c2ed843b087a 0xdd429b8049029a 0x27de0f1861b0bf2) (w 0x1d5c32f870b0715 0x16bc1f98a9589d2 0xb540fa4a9f88f2 0x98c2e888e10aaa)) (q (w 0x9fa0bcc20902f2 0x236c34f4aa384c6 0x236e1ff81c509d2 0x31441387bd00be) (w 0x11e4127820b1546 0xb542e84aa58476 0x5340fa8a1504d2 0x98c4284a15834e)))) (q (q (q (w 0x28542aa85d1018a 0x10e454f8179154a 0x5fc0a68361087a 0x69c0d085370a72) (w 0x1a9633186a482f3 0xe3c11d8711038a 0xd84413805f14da 0x2a7e33186d6942b)) (q (w 0x21041c7831913d5 0x209c2e0817900be 0x5fc1b08a8b142a 0x3144fb81e30a72) (w 0xcf24f5c5e108f2 0x1cac32e823b0dde 0xa442e084290e52 0xc6454886650d9a))) (q (q (w 0x5fc4f581a11082 0x11e406281e30a72 0x73c50149eb8bc2 0xe320e7c14d0392) (w 0x285a501c4e9137e 0x19743cf860305ba 0x16bc1f984e90eaa 0x11e40a68867039e)) (q (w 0x10a40e4872a839f 0xa4412a85c104fe 0x199430186cd05ba 0x73c18c8a91140a) (w 0x11e42f0817f033a 0x1c2c02f838c839f 0x13a436887570cbe 0x16bc21483f30b82)))))))) (q (q (q (q (q (q (q (w 0x6b410c82290e56 0x176c21c8179039e 0x148c1b0834313d6 0x14e4024817f029a) (w 0x78c23c85e10a6e 0x6740fa417993ee 0x1b462878860839f 0x10f436881a71415)) (q (w 0x212a368c14d0bb6 0x1d944d686d10a1e 0x197c2de85c10d9a 0x2a643d184290cca) (w 0x155c2d385ff0e56 0x27dc06281790a9e 0x14e40bf827b03c6 0x5e623c85e10d8a))) (q (q (w 0x176c21e843913a9 0x198c36541e38686 0x1b2e4e781e684f7 0x2a8a368c5570bfd) (w 0xf241ae470b82e6 0x280428d851d004e 0xac40f1472b82da 0x17442fb81ef035a)) (q (w 0xd7421082670742 0x146428d802d002e 0x78e024814d0686 0x13a24e7c2b113c5) (w 0x18e40f149d5937e 0xb40b6835d0746 0x78e1a185190a36 0x11a407580c90165)))) (q (q (q (w 0x20fc02f8565075a 0x1e7c32e86790c72 0x99c2e885df0bfe 0xd0c0ba80170842) (w 0x155c2a78049029a 0x1f441ff8a0288d3 0x169441f809f00be 0x6b411982290c72)) (q (w 0xd74013802b139e 0x11a428e83490792 0xd841a181e30e56 0x78e2fc8049029a) (w 0x215a234c0c5104d 0x78c06289eb8c72 0x11e41ba853702f2 0x1aac0f341e38d8a))) (q (q (w 0x280e2db850e93ef 0x7d2502c7170735 0x285c50ac30105f6 0x249c3034a8b856a) (w 0x2a6631c88d09523 0x2a6450a86390fdd 0x17241678960954b 0x2a9450b49618aaa)) (q (w 0x5341a1819d056a 0x16e43014aa58092 0x1974394879f0852 0x17c1c78709154f) (w 0x18e445d883f069e 0x2aa623c836105ba 0x29b2555c34f1529 0x273c2e981ad0452))))) (q (q (q (q (w 0x16f42898153050e 0x1ca43b184290b72 0x17c1c787090cba 0x18e445d883f069e) (w 0x5341b08aa51552 0x2fc23c85390092 0x78c062817913d6 0x31442a41798d8a)) (q (w 0x18e431f88d683c7 0x17ac51985d48ec7 0x6b44c281e313d7 0x175c51e829d0462) (w 0x2832519c049029a 0x7340fa81ad0bde 0x5342d9820d0452 0x10e455583f314db))) (q (q (w 0x234445d85d50bae 0xd843b18a3311ae 0x17241424a338092 0x215c552c30512e6) (w 0x1a8c0e180c502a6 0x17c1c7870f0cc2 0xd3c513819d107e 0x235c46888bb0fde)) (q (w 0x5fc0a683610686 0x11aa554c47b08da 0x2aae2f884d301ea 0x7342bb8a37083e) (w 0xa7446687ed035a 0x175c51e89eb0462 0x14e4024814d1552 0x2aa623d846d06ea)))) (q (q (q (w 0x2aa250bc2b5142d 0x14dc29c8a330ec6 0x7d42b9851a9467 0x17c42f981cb075a) (w 0x8c414e8629035a 0x17542eb8a3d0876 0x1d8c024814d0686 0x14dc29c88cd11ae)) (q (w 0x158c28d457386ea 0x158c53785189553 0x10e44688aa914da 0x1d8c2ea85d713d6) (w 0x1241a18a330ae6 0x1c222b9c5370a72 0x23b434e4a3391da 0x2ab6012806494df))) (q (q (w 0x2102557c20f0501 0x199436680c5135a 0x11ac23684e90ea6 0x17bc2e8825505ae) (w 0x15a41f981f5075a 0x16b42d9854f0ad6 0x175c21d8439039a 0x5341a1863f0baa)) (q (w 0x174c2204ab182fe 0x139c23684a70c2a 0x2ace2e785c909d2 0x15cc0d0819d1561) (w 0x14e429b837502f2 0x2ac431f89849563 0x1c363c5870c9563 0x3145354ab58cfa)))))) (q (q (q (q (q (w 0x2ae60358216956f 0x1eac4d685bb12ad 0x2af63328abb8d9a 0x2a8a55fc4e70ea6) (w 0x1bc419e4ac18562 0x2b1607982da9587 0x2b1e02f805b0f75 0x2b26328864f1209)) (q (w 0x146a565c2b111c1 0x198c3af4acd8ae2 0x26b416e86d71566 0x1744331c255135e) (w 0x186236bc3ad0bda 0x29b41e18a370416 0xeb40fa85750092 0x15542bac5ed0bde))) (q (q (w 0xd0c2e9829b0ba2 0x18fc2eb4ab3829a 0x14e42208ab3159f 0x2ace0d383750a6e) (w 0x10e4568c63f0ba9 0x10ec21e8ab295a7 0x1f6a559cad315a2 0x264c3318ad5817e)) (q (w 0x174415b82790c2a 0xfcc2b483ad0bda 0x10f42e98a6d0b5a 0xdd429c817f0686) (w 0x5340d6822903e2 0x2ac45598acf0092 0x9e629b81790ae6 0x198e4d685bb0c45)))) (q (q (q (w 0xa5c4c9c8f701d5 0x2b4c13c8ad094db 0x108407d89d884f3 0x2a6c09a8019002e) (w 0x53410c82330462 0x26b412f85bb0c36 0xc640bf82970192 0x276649f867881f7)) (q (w 0x1ca4558c4770851 0x1bbc38b865d0736 0x87c327833d0ca2 0xd3c0618a9b0006) (w 0x3ec0d6872b1172 0x97c42a80cf0c42 0x12ac25885bb0b82 0x26b44fa8297094e))) (q (q (w 0x148c36687ab1576 0x2334465817f029a 0x1c5e4358319103e 0x191e32486470005) (w 0x20f4324c05f0385 0x54c06288550e56 0xd241a788b90a3a 0x2a2450b883c8e53)) (q (w 0x1240a683610686 0x5fc1a1872903c6 0x1bb4383833905ba 0xd0c38b86650d36) (w 0x21ac18c85370092 0x10f409647178ae6 0x3d408980910baa 0x11b423d87ed026e))))) (q (q (q (q (w 0x13a420883ad094e 0x16cc1f983c5157e 0xce411d82dd0b5a 0xd0c3768753067a) (w 0x24618c88cd09ba 0x21544c280fb0359 0x1eac55d89f5094e 0x1c5c04886650d9a)) (q (w 0x148c1a1886b0632 0x14e4024817f029a 0x15cc46683750a6e 0x1c5e15881e28123) (w 0x2152394c14d14e9 0x70c0628153139e 0x2a2438786610d46 0x10e439488b9069e))) (q (q (w 0x17c38b85db087a 0xd0c04881a1107a 0x14dc024817f06c2 0x9e42b9861b06ea) (w 0x19dc075409182f2 0x9e6399866502f3 0x1d8a2b9c0d3086a 0x1c3e43585d70632)) (q (w 0x1c3c15a805f1079 0x1cec33086d5052e 0xd8443580d3086a 0xa02387c41502fe) (w 0x98c1588717942a 0x1cae05785d08e53 0xac450bc44b0bb5 0x15ca53ac09109ba)))) (q (q (q (w 0xd8453a886b0e1e 0x15ce048889f082a 0x19f4350c78b0d41 0x15ce2b981e28e1f) (w 0x95c528ca510869 0x32421b4a7581a6 0x151c10386749537 0x97418b85ff0c06)) (q (w 0x12a41d881470b76 0x13a414a8297095a 0x1e7436a842909c6 0x199433087270ea6) (w 0x34c21a87330e76 0x2b2a330c41508f2 0x2912559c0c90622 0x2fc3f74a458aaa))) (q (q (w 0x21b40d3872915a7 0x198431c88d110ae 0x28840bf814d06c2 0x1ca2330c0c506c2) (w 0x6b2394c14d034e 0x268a56bc14d1516 0x2a4c51849a38f3e 0x197c366875709d2)) (q (w 0x3ac33b867b0cca 0x193c4828003019e 0xb8c0f386ab0ca2 0x11e43cf89a305e2) (w 0x3aa4d1c899100a 0x24140018a31819e 0x1aac482c6510c9e 0x269417882e303ce))))))) (q (q (q (q (q (q (w 0x268c32e86790dde 0x864114819d105e 0x1f84394885d15ae 0x211c05c80c3017e) (w 0x201444c889b018a 0x1240bf83430cc2 0x15cc36280910a72 0x198607a83ac8ae7)) (q (w 0x15ca33dc7970cf5 0x17ac31545738c7e 0x26960a68a429347 0x137404885731451) (w 0xdf61a1837c8123 0x16b42b483f30dad 0x10e4448885b0b66 0xd0c52b837d087a))) (q (q (w 0x14dc29c804902fe 0x268c2ea85d70122 0x7c41188229034e 0xc5454145738a72) (w 0x187c31182270b02 0x290e26e844a8daf 0xbac3ef4a578856 0x95c5138891135e)) (q (w 0x27ac445885b108a 0xad40e68a5b06ea 0x5fc0a683430342 0x175c04885390092) (w 0x15d42e842eb8ae6 0x222c22583750872 0x14dc29c84dd0686 0x1240a681ad0536)))) (q (q (q (w 0x1754048857305d6 0x56c53042eb8bae 0x10dc55988ea8ae7 0x12bc39987ab13ca) (w 0x3fe07f84e28aeb 0x15d63a987ad0ae9 0x3aa175c63f05d5 0x15d427149eb80be)) (q (w 0x22444b784af10b6 0x28d22bac4810c72 0x176c21e8acb0622 0x223c44885e10562) (w 0x296e18c8a34944f 0x22442f08a2710b6 0xd842ba88810c72 0xbcc24086c502fe))) (q (q (w 0x15d61758091111e 0x2242513c5e114b5 0x6745454a5b8c72 0x12c42c04a61829a) (w 0x19943d58abb0c42 0x1aa43268781152e 0x289c17882e303ce 0x18e444885e10632)) (q (w 0x200429c817f0a46 0x24444786c51112 0x129c07d464d85d6 0x5fc36687ab1576) (w 0x1b433040fb9116 0x1f0409b81170222 0xce419e82dd048a 0xdd407d86650dda))))) (q (q (q (q (w 0x22444b783191102 0x5fc29183610c72 0xbac44786c50a6e 0x864114864d08da) (w 0x2984416814d035a 0x15d43ef872910b6 0x2441a180491116 0x15d60a989a881f7)) (q (w 0x23ba326ca5514b5 0xbb4300466180b2 0x193c06080028d9b 0x9040f386ab0ca2) (w 0x239418a831b0d86 0x22442f088891002 0x8ec549464f8c72 0xcfc27386010ca3))) (q (q (w 0x1aae37687530f3a 0x170420e80d10c9d 0x1ccc3d58431086e 0x178425786ab0cca) (w 0x20b431c889105da 0xd84326885b0342 0x211429b853902fe 0x24444786c501f6)) (q (w 0x15cc442464d85d6 0xd0c2d78a8707e6 0x56c0e1457386c2 0xa8414d8a848c9f) (w 0x3ac064864f110a 0x1e7c32e86790d3a 0x5fc0a685570c02 0x22442f082ed00be)))) (q (q (q (w 0x6fa150c1a70c72 0x197c34f864f0aea 0x15cc11d833f0de2 0xbb4526885b0542) (w 0xd0c02f86391122 0x211429b853902fe 0xbac44786c501f6 0x244326888106ea)) (q (w 0x18e452688908543 0x15ce4ce89f48a6f 0x20b40d0853710b5 0x223c42286c50542) (w 0x3ec175809102fe 0x3ee2dd86028123 0x15ca150c7990d05 0x24b427342eb85da))) (q (q (w 0x2ad40754537886e 0x15d612780a08ae7 0x41609a81050265 0x193641784af107d) (w 0x1fb232ec3270c61 0x1eb434d465f88f6 0x1a0e4a382768ccb 0xb5e16c82d70ba1)) (q (w 0x1d741ff875b09d1 0x91419f82d98dea 0xe6c49487488d3f 0xc22361c4bb0d57) (w 0x17cc32e42cd859a 0x21611980848613 0x10d232ec245067d 0xa6614c86c59426)))))) (q (q (q (q (q (w 0xc3a394c20f0619 0x255a185c30b03d6 0x1d6e257830f8bc2 0x8c43cfca3d1481) (w 0x1241a1814d035a 0x251e20a8a749253 0x15542f88a371489 0x18a24d4c14d12df)) (q (w 0x6744d48a13899a 0x12429c89a51252 0x224c5298848947b 0x18a42538a3d10be) (w 0x26941b0817f1352 0x24a40ce89850092 0x18a24d4c5390122 0x26a40a684d912de))) (q (q (w 0x1244d28929033a 0xa743cf49298a72 0x14e402483431252 0x251c448479f8bae) (w 0xd842ea84491142 0x8a42248a589253 0x215c4c281ad0baa 0x21b41a1814d1252)) (q (w 0x1e7c0bf8049115e 0x175a29cc5390122 0x31444849298562 0x24a44b7c857128f) (w 0x22ba29cc79f0a72 0x1e7e29c80910c8a 0x26a628e83c90a35 0xd3c0e28a5f071d)))) (q (q (q (w 0x29c42144a3d80be 0x1e7a520c34f0c0e 0xcfa29cc5390c72 0x1eb43b0479f85e6) (w 0x294e2df8510949b 0xf162d983c50b59 0x71252ac3750895 0x10fc4234a5980be)) (q (w 0x10d42de852a94b7 0x29d622485d894c3 0x1eaa541c07b0145 0x1e5c3d847ab949a) (w 0x253e4a788e4950b 0x14fa543c6450bad 0x279c1c94a8b8a0a 0x26864d0876493cf))) (q (q (w 0x12f421f4a938c02 0x19943994a97883e 0x2ad6266862c9567 0x2aee02380490551) (w 0x19d256bca33071d 0x14ba56cc57b0afa 0x23cc1c74adb8b7a 0x2b7e282853c95bb)) (q (w 0x16fc3ae87750a5d 0x2b8621a82990e76 0x1da23b2c7970ec9 0x25f42874ae38eba) (w 0x2b9e2ab861295cb 0x244a542ca850ee1 0x1dca489c84310a2 0x131c27e47738f16))))) (q (q (q (q (w 0x100c26184fc95d3 0x2bb624a84fe95d7 0x150a332c6650ed9 0x18123b6c57906c2) (w 0xaa24d0c5171342 0x1d9a577c17f0192 0xb2c39447678f16 0x8e2394c2830502)) (q (w 0x1724140478b80f6 0x10a4236861515e3 0x1724573851695e7 0x2b9e143828102a6) (w 0x44257ac1a70549 0x1140d64af781e6 0x184a151c2310546 0x105444b4af98ac6))) (q (q (w 0x29343994afb910e 0xd9c1a784350a26 0x8ac4bb47338a06 0x293601f853e92ef) (w 0x9fa57ec5c50c55 0x17341414aff8b9a 0x196632c80029603 0x2b82581c1ab0551)) (q (w 0x2c1e20a8b0586ce 0x4ca584c76f0a59 0xcac1924b0b80f6 0x2c360f7830c864b) (w 0xa92587c1750505 0xcac3158b11846a 0x8c41544b138bd6 0x189258ac26311c2)))) (q (q (q (w 0x140c2964b1792b2 0x2abe55782829633 0x174258dc4c50881 0x1be437b4b1d859e) (w 0x2c7e3db833b0def 0x292590c32511c1 0x140c2974b23881e 0x2c545054b2586ce)) (q (w 0x2c9e2f086029417 0x2742594c07d07e1 0x1cea589c2631626 0x2b8c33f473b929e) (w 0xf4020809a929f 0x2cae02282a495c7 0x14ea3b8c7970ee1 0x23cc1c84b2d8a0a))) (q (q (w 0x2cc62f08620965f 0x2cce43582f30fb5 0x18bc316858d1489 0xa4c188862c966b) (w 0x2cd259bc5bb0bbe 0x24ce2c283091266 0x29140fa83270c59 0x2cee1a788b89673)) (q (w 0x2cf6014821102f5 0xa8a042c0410109 0x52c59e42a3829a 0x6be0a681ae967b) (w 0x17da137c14f04dd 0x15442cc45f78aaa 0xdfe1a1837e8b33 0x1092283c3470a0d))))))))) (q (q (q (q (q (q (q (q (w 0xd041ae4425868a 0xd7e1a0835e86bb 0x6ca0d6c14d0359 0x5340d841b3829a) (w 0xe061a183808363 0x5da0bdc14b02f5 0x52c0be41778296 0x25de0a5897682fb)) (q (w 0x157a2b0c5470ac1 0x5140c9455f8a8e 0x65e0a281968327 0x9820cac1450329) (w 0x50c0b04261828e 0x160e2a4858282c3 0x58a2c0c5490b01 0x50c0b241638286))) (q (q (w 0x2cfe1588aa082cb 0x2b6251bc1ed146d 0x8b41174ad98a92 0x8be32a8002845b) (w 0xa325c64b0005 0x1a9c0f340038ca6 0x195635481e68ca7 0x9820f3c6ad03cd)) (q (w 0x1afc13046a78d7a 0x1aa636c82c884c3 0xb22356c6db0591 0x1b7c16446bd8dba) (w 0x1afe389839a8593 0xe6a36cc7150735 0x1c6c1cd46db8e32 0xe6e38e839a8dbb)))) (q (q (q (w 0x11621dfc71f077d 0x1d0422c46df8e7e 0x1c4e3c785c288b3 0x170a38ac7910b85) (w 0x1eb435445c38f26 0x1b7e3d686de8d53 0xefa356c7a10d59 0x1e8422c43bf8f42)) (q (w 0x1c4e3d0871288b3 0x19fa38ac7970e29 0x1be4345467f8eba 0x19ae37c866a8d17) (w 0x194a164c6f90591 0x1e6435f46538f32 0x192e3cd864a8d7f 0x1b6232ac79b0ca9))) (q (q (w 0x1e5434746d98f36 0x1be63ca87008d1f 0xa353c7950d4d 0x1e140f340038f0a) (w 0x1b6e3c286da83cf 0x1a1a337c74f0cdd 0x1d3c37d46878e9e 0x1c063a787028df7)) (q (w 0x8ba381c74f0e99 0x1d3c36e422f8e9e 0x1a4e37586928dbb 0x1a62344c6eb0d11) (w 0x1bac35d46998dd6 0xe961d280168d77 0x5a1a2c345002d 0x1ff400b43418682))))) (q (q (q (q (w 0x1c6643c80168dd7 0x5a1a1c343002d 0xe7c00b4347868e 0xeae1d58016873f) (w 0x5a38dc82b002d 0x21bc00b471d90ea 0x1cfe43e80168e3f 0x5a3a0c87f002d)) (q (w 0x216400b474d90e2 0x1d7643b80168e9f 0x5a3c2c873002d 0x1f7400b478f9086) (w 0x5600a83ac802f 0xeb23c8c7ff0759 0x441d6400b8016 0xeb640c87908023))) (q (q (w 0x1baa283c1510a0d 0x205c38c46eb8282 0xd1e0a883468e33 0x1c7238dc7f30e35) (w 0x200c38f471d901e 0x1cfe410873e8e3f 0x1d323a0c8250e81 0x1fec3a7474d900e)) (q (w 0x1d76409875c8e9f 0x1e3a3c2c80b0f09 0x1f5400b478f8fee 0x4400a887a802f) (w 0x9da3c8c8c90016 0x68429f479394a6 0x1e5e54f82928f2b 0x1ca415247998f6e)))) (q (q (q (w 0x159420485aa8f37 0x2abc18682808f43 0x17ce2e485f3061b 0x151c0ff83bb0ce9) (w 0x21323d6c5110a26 0xda453947dd86ce 0x1ff62198437083a 0x1f623ffc34f1175)) (q (w 0x239a40cc2ed05e6 0x1d9c288482b9222 0x17a44ab48438d8e 0x21be16e833e90b3) (w 0x2732438cb3d022d 0xe4a439c419082e 0x54c289487593aa 0x10a42de828710ef))) (q (q (w 0x21f649f88ed10f3 0x1b2a43fc4a7088d 0x18b24eac1850316 0x9941404a538bd6) (w 0x2d0e0658a729683 0x3ba4c7c4ab131d 0x6ec14b40ab8156 0x2d1e0c48b18968b)) (q (w 0x19ce001867301b1 0x7125a4c2651589 0x27325a5c0eb051e 0x97436549cd8196) (w 0x2d360e1829102ba 0x2d3e0a281430381 0x17b4268841f13d9 0x108406e80b293db)))))) (q (q (q (q (q (w 0x2d4e078826716a3 0x2d2e35286811695 0x2e45aac0330ce5 0x1a0407581c50186) (w 0x19625abc6a5169e 0x30c05c8b59819e 0x13c32c4b5b81d6 0x2e45ad8b5d80aa)) (q (w 0x2d8649784e296bf 0x2d8e23784ab131e 0x196412e80cb0525 0x5640c381810d62) (w 0x2d960e381c502ba 0x32c5b3c25f0525 0x2da45ae8b6496d3 0x2d96237842896bb))) (q (q (w 0x11bc5b5c4ab09c5 0x2dbe26c8a5296db 0x714146850b0e25 0x1e425b8c0eb038e) (w 0x268c52983ed099e 0x2dd62e0829296e7 0x2d2a5bbc1530509 0x17bc30a4b7980be)) (q (w 0xbe40f386e496f7 0x274c5bb81c68dcb 0xe001866c96fb 0x2da400f80c7019e) (w 0x2a7c5a580eb038e 0x2daa336c6a50d02 0x2ec5aa4b6b88e6 0x1a0407581c5016a)))) (q (q (q (w 0x2b244fb4b558d4a 0xcf418983171696 0x2d3c37b833f05de 0xe6a564c0b50d4a) (w 0x1a945ae4b7f96ba 0xf3430a4b81953e 0x17ac4a98b731707 0x2e1605a822e96e7)) (q (w 0xa425c3c0690149 0xd3c1c94b898b76 0x443a04b8b80be 0x20325c6c8d10016) (w 0x2e3e0a181490a22 0x3aa5a1c0cf1685 0x2ec5ac4b45968a 0x19da5acc0b501d6))) (q (q (w 0x24644874b919232 0x1d7c3a98a9f121f 0x2e5623c84e89727 0x151c2a686011195) (w 0x2e660b88216972f 0x1b0a5cdc54d0bfd 0x180a5cec6030bc6 0xb9e1738b9f8bca)) (q (w 0x2e8610e821f0c41 0xa1c14282630571 0x3ac01981c29747 0x2e963528681009e) (w 0x15825d3c32d14a5 0x29a25d4c6bf0ef2 0x151c5d44bab882e 0x2e825d6c1ff1753))))) (q (q (q (q (w 0x2e2610e821b1712 0x1c825d7c0210a2d 0x7fc2b047218d7e 0x1e2e194878a9763) (w 0xa525d9c6351389 0x1a0454f80eb0376 0x2ed62a585108377 0xb0e16186a713ed)) (q (w 0xa5a353c6bb0735 0x70a35dc21d0436 0x151c5cd4bb782ba 0x2ee628187129737) (w 0x2eee0a281430385 0x281a5dec1fb0c0d 0x2e7a5dfc55906aa 0x280c2ff4b9f85c6))) (q (q (w 0x31a501c5590762 0x54c5d140038006 0x2f0e01a852e9783 0x2f1610f821b1631) (w 0x2f1e1ec83dd0a55 0x57407580a70cb1 0xcc5e141bd837a 0x2f2626c862c9787)) (q (w 0xa4a35bca730d6d 0xed45d84bcb8b7e 0x2f3e26c88d6979b 0x143a5e8c5850b65) (w 0x5745d74bd38a06 0xee41de8516975f 0x2e405a848a97ab 0x281436d8a730e8a)))) (q (q (q (w 0x844e681ba97af 0x144428b85bf0a96 0x2e945ea8bad171e 0xa142e486148377) (w 0x2e3e1de8bac939b 0x151c5d886b10efd 0x15342a4861e975b 0xc542f4862297ab)) (q (w 0x2f6e2df850e97b3 0x18ba5eec3bd0a1d 0x140c5e14bdf8b0a 0x2f8e16e833897c3) (w 0x187a5f2c5570c21 0x2f9e25884e707ae 0xce25dac5471769 0x13644364be9862a))) (q (q (w 0x2fb61fa839097d7 0xd025f7c0a70005 0x17f428b4bf1805a 0x2fd61ff839297e7) (w 0x28c25bbcb771749 0x7c0e14a31809e 0x2fde05f87e4974b 0x2c00a80110e39)) (q (w 0x2fee2af85fe97f3 0x18c25dec1ff1779 0x1540e34bfd8b0a 0xcc5f7405582ba) (w 0x2fbe5a781c501d6 0x15025ffc70106e5 0x16dc5f34c018b0a 0x2f065e081c69807))))))) (q (q (q (q (q (q (w 0x2fc2438c8711745 0x3941564bf18296 0x6d43528bc0980b 0x301e0a985169783) (w 0x30261d883b5140d 0x160203bc0770115 0x19c406c4c0b8f06 0x2e7c5a5822113ee)) (q (w 0x2e6c5a786f7067a 0x29c35281c50066 0x143a338c68101d6 0x18825a7c5470a96) (w 0x162c4e24c0d8bd2 0x30462b58952981f 0x2d040fa4c138606 0x4b408480a0982b))) (q (q (w 0x1e400884d7080e 0x101c050410981c6 0xdd41f84c1780fa 0x135c03e84070b0e) (w 0x24ae31a892a9833 0x306e1d883b511d1 0x307636e877d0abd 0x1c7260fc7890b01)) (q (w 0x17bc5624c218016 0x237646e80ea9847 0x2fa2612c58d13a1 0x9043574be985c6) (w 0xc6c33a4c27847a 0x14f2614c33d05e2 0x304a615c589034e 0x443a64c2d8c6a)))) (q (q (q (w 0x30be44d80150016 0xe4a618c1370f99 0x2fa24dfc4e7137e 0x24643114c338dee) (w 0x11e44464c358dda 0x8405380c6986f 0x17c5c5887501d6 0x1d7c340827101fa)) (q (w 0x309c3378757137a 0x13a43aa88f9173e 0xce261cc81b118e 0x1fac1798c3b8642) (w 0x2e7c0f386e91872 0x1d7c3aa86f711f2 0x8f4463881b09d2 0x2b8c5564c3d8482))) (q (q (w 0x85a571cb3d014a 0x7d43c8806b0ada 0x3cc03d807d15c6 0x4dc09782ad0266) (w 0x1b0c22880e5065a 0x231c40e81b507f2 0x2354131889d1192 0x9143e6823b094e)) (q (w 0x309a571c3d507e6 0x40416284bb0e06 0x1ea437b868b0672 0xe542ac83b70c0e) (w 0x19ca080c2f307aa 0x3ac05380bb16ee 0x180c02f87a90d02 0xbcc08086c30bc6))))) (q (q (q (q (w 0x30f41ea8ae30fd6 0x98c45b88c71036 0x2e2c5f7410190d2 0xcfc02a82f300be) (w 0x1bdc34086a5137a 0x9c4274875f0eae 0xc863748320858b 0x2e621dbc67301d5)) (q (w 0x7d4034856d049e 0x1f4079887b0f22 0x4cc097807900f6 0x394196813708a2) (w 0x231c40e86c316a6 0x129c46a889d1192 0x1a2e43482c507aa 0xbcc19f8b7d0de1))) (q (q (w 0xffc3e6868b0fd6 0x404162805f07f2 0x4064348263116e 0x1c52162cc3d0589) (w 0x19cc01a838f0a16 0x29c0e182c302ba 0xab419c80eb02fe 0x1bdc34086a5137a)) (q (w 0x1ea43d180e5065a 0x1b0c22a85e30c06 0x8f4120805f07f2 0x2274463881b04e2) (w 0xb7446a886904c6 0x2e72285c2c507aa 0xcfc1fc86ef11f2 0xb7416283d50a16)))) (q (q (q (w 0x40645b88c70202 0x1ba43af86f71875 0x23e45cf823d03ce 0x206c46384e30eaa) (w 0x105c06342c58482 0x3b406c84590002 0x3ac36e85e3014e 0x30e4501805f07ea)) (q (w 0x1a1c16282f30fd6 0x9c4613866f0cae 0x1d7c34088c71036 0x1d5447c8b9f11da) (w 0x31e45b810109c6 0xbc406cc05f0ce1 0x1bdc47c80c7067e 0x404271875f0eaa))) (q (q (w 0x1bdc5f48674818f 0x13a443a875f069a 0x2fa2080c4ab0962 0x402162cb9f124e) (w 0x90433a805f07f2 0xb14463881b047a 0x712080c4ab0962 0x2fba285c33d1366)) (q (w 0xd3c34086a516aa 0x13a443a875f06a6 0xb74593465780be 0x1bc447c8b7d0cdf) (w 0x30a419f46718dde 0x17c32b83f90ce2 0x9c425884ab0202 0x21a413188c71036)))))) (q (q (q (q (q (w 0xccc4724101858a 0xbc447c891901b2 0x276c3af87550ea6 0x31c2f0810109c6) (w 0x8ba063c8b7186e 0x2e7c06ccc270176 0x1a0447c8a31016a 0x1fac05ac75f0eaa)) (q (w 0x231c40d84e91872 0x27dc5db8a728203 0x3ac18980cb051e 0x1a0435283391462) (w 0x195e30187a90dee 0x30c05c86791209 0x27dc446834f10fa 0x195c16e82e30d17))) (q (q (w 0xf541fc86c30bc6 0x8f4120805f0202 0xa2415c88c71036 0x22dc0638c37036a) (w 0x23e45018b9c8dd3 0xf5419f86ef11da 0x1a945648bee8e07 0x1d7c1a9834f0d02)) (q (w 0x1c5602f84e910ea 0x2b260c083170a15 0xb7417182f10d16 0x1ba402f87150e06) (w 0x231c40d8271186e 0x31c14482b9116e 0x32c077468b836a 0x1bc4354867b01d6)))) (q (q (q (w 0xc4c12e83390dda 0x1162374c2e30bca 0x3b40ae80211276 0x1b7406585e314e6) (w 0x1a1c02f83f501d6 0x309c05a89f71406 0x206c11e82410202 0x1a0451888ed118e)) (q (w 0x1d5447c8b9f0ebe 0xcf205acc3709c6 0x1d7c37b80b516f2 0x22dc3458c3709c6) (w 0x309c5c040b5818e 0xe4c34487110dd2 0x12c426f86dd0736 0x11c423e84810632))) (q (q (w 0x2fa4613410180be 0xfd437b866d0dba 0x1a2e4ab89bf0f6e 0x2da45188baf14e5) (w 0x1e8c54f86810eca 0x19d42ac85ff0f52 0x1ba611e824113ee 0x17fc5ae85590735)) (q (w 0x1bc447a88f913a6 0x1ba419e86ed0dde 0xc642f084b10956 0x2d844ab46e9858a) (w 0x178461b87038dd2 0x231c40d80c7016a 0x1bdc19c40b5916e 0xc1409b8870818f))))) (q (q (q (q (w 0x223423d88718fd6 0x11b40da82450f9a 0x1bdc4378bc095c7 0x1c445c5888c90df) (w 0x22dc26f8ae310de 0x27042744ae380be 0xd8453d84289383 0xd3c22084450826)) (q (w 0x1aba53dc88d089e 0xcfc18a831b05de 0x2b8c53d4b55867a 0x234c26e84a701ca) (w 0x21a402f88b7016a 0x30945b94a7b913a 0x18d460983251346 0x2b8e46988c9103a))) (q (q (w 0xb845b9cc350671 0x1d0c18a85e90916 0x2f5a5bcc6bf0cea 0x188a5cccb770186) (w 0xc542f48b990f6e 0x26fc18283f50cea 0x11ec237834f0fd6 0x8f4120888d08ee)) (q (w 0x22dc46988c71036 0x2b8c46a826300be 0x7140198bd6973b 0x19ec4e980eb00aa) (w 0x1d0c2458b550de2 0x2d5602f86bf0dba 0xbe40ac82070a2d 0x1bc419e833f062a)))) (q (q (q (w 0x1afc18286e116fa 0x11ec237834f0fd6 0x139c1d983f5111a 0x2e74437875f0ed6) (w 0x22dc46988c704e2 0x2b8c46a826300be 0xd4c01a86728dc3 0x3ac05388751382)) (q (w 0x17c271875f0d02 0x2e765ec867496fb 0x22325d7c4170851 0xfd41fc8b9d1756) (w 0x246411e824116fa 0x1d543a9886f127e 0x235437084e30ebe 0x206c4348a7b15c6))) (q (q (w 0x22dc05a889d118e 0x274460a46e180be 0x16c41e1861094f7 0x135411587910ad2) (w 0x16344e2862b099e 0x17ac31a8c1314f6 0x29ee46988c9103a 0xb8433d86f10671)) (q (w 0xe6c33a8ae396b2 0x9043e6887108fe 0x206c0da8245047a 0x21c6236805f118e) (w 0x2e2c1c983b916a9 0x137c438886f0e22 0x22dc46988c71036 0x12ac258831900be)))))))) (q (q (q (q (q (q (q (w 0x28145b4890490e3 0xd4c1a68a9f0d02 0x17c27488750ebe 0x21f433c8b5e920b) (w 0x1fac182888d069e 0x8f4120867515c6 0xe6c02f88b71036 0x274c5ae4ae3918e)) (q (w 0xcf437686f111ea 0x24141fc839b15c6 0x206c25884ab10e2 0xae445b88d3118e) (w 0x21c618c81b50512 0x2b8e4df834f1119 0x2de43db868116bd 0x90411e8b9d0736))) (q (q (w 0x2d64237888c96b3 0x29ec46a88c71036 0x23d44e98b7e96bb 0x1bb4378898f16f3) (w 0x2d74437833d0f6e 0x206c57183b307ea 0xc6402f88b7118e 0xae453d88d510e2)) (q (w 0x1b92571c1b50512 0x9044ab85e901b2 0xce45b48a31047a 0x2a7c340886f1232) (w 0x138c3af87530dee 0x235418c887115c6 0x1b8414482b914f6 0x206c0da827100be)))) (q (q (q (w 0x2d605a889d118e 0xcf206cc9190c49 0x17bc30b46e1962e 0x21c61178c2690df) (w 0x1bb4487c8f5121d 0x1a040754a7b867a 0x2c5e33281c495c7 0x2d7633e870d0725)) (q (w 0xd845bec353071d 0x32c067844714e6 0x29bc0e14b7f8192 0x140c0c485131757) (w 0x1be45188372976f 0x2814340898b168e 0xd343af87530c3a 0x270443a84e9120a))) (q (q (w 0x241625584b100be 0x187a5e0c1890385 0x47404f4bd78af2 0xd84222411d814a) (w 0x8d40fa4bd98192 0x17142f7853f0a76 0x2fbe30c86150ad6 0x1e4260ac6811461)) (q (w 0x26c45934c2592f6 0x30a62f786129363 0x2ce25b0cb6111c9 0x304c52989c5046e) (w 0x30d647b8b689827 0x28141cd8a7316be 0xcf45b4887096bf 0x1edc37b8a9f17d2))))) (q (q (q (q (w 0x1bba438c31911ca 0xa0416e8339154e 0x16242a04c3988f2 0x30f62ed843d1877) (w 0x30fe158888b1415 0x282a620c70f0385 0x18fc4944c43919a 0xd3c61c8c43188b)) (q (w 0x2b2c18882630562 0x282a61cc0e5187e 0x3944cd8c39116a 0x156c4d0499b8562) (w 0x2db24d0c15905e2 0x268433a841713d2 0xc6c43a83f507f2 0x11e44f4c5e1062a))) (q (q (w 0x18fc31c886b10da 0x1d3a61cc8650ff2 0x4dc05280a10072 0x1efc59e81710412) (w 0x21d41f983ff050a 0x21ac18085c908f2 0x219c6098b350c5a 0x2fc3ed8b530ff6)) (q (w 0x3b436f87528073 0x1a1c255841716da 0xfd41fc86af0cea 0x178443a89a10172) (w 0x2e6236fc0bf08f2 0x2e2c43a871108ee 0x310e49d8428987f 0x5645ab87310ed6)))) (q (q (q (w 0x137c1fc86750482 0x30fc2368982988f 0x12c42558c4710ea 0x145a4c1c3050dbe) (w 0x19d43b5855702b2 0x11b42378b990c32 0x1a045bb83b6988f 0x138c05c80c30ebe)) (q (w 0x281c3aa43b7988e 0x184c236855709c6 0xfe41db85c912e6 0xc144c189bf07ea) (w 0xc5418d86df10d6 0xc4461c803910da 0x21943fc80b5036a 0x260e05f87db10c2))) (q (q (w 0x1ac08681270141 0xffc3df8137049e 0x285459c887507e6 0xe4435832f08f2) (w 0x1fec43386391826 0x10fa01cc0bf0fb6 0x21e42e783610ba6 0x1cc43b58671071e)) (q (w 0x28545ab833d0e22 0xb1436f8219047a 0x1fe431f886b08f2 0x1f6c43287fb10ce) (w 0x60c0e24671817e 0x1bc421489d310e6 0x8f45ab833d0e62 0x30c36f83f507f2)))))) (q (q (q (q (q (w 0x60e23c82c510ea 0x1b7e4df84b1187d 0x2e640ef87b71739 0x1b7c26f83f5076e) (w 0x17bc2b581f50432 0x11dc4b986190b92 0xede182846d08de 0xdac0c5823b1479)) (q (w 0x306403e88630142 0x1a408b84990016 0x27b4433802f0e9e 0x276421446df826e) (w 0x1b7c339887301d6 0xffc1fa83f90f7e 0x21d405c80c307e6 0x60c4358305076e))) (q (q (w 0x260c01c886d0ce2 0x2a7405f87db16a6 0x219c3fd886510b6 0x6d44cd88610ff2) (w 0x276a01cc0b500be 0x60c43546718bc2 0x21943fc863f1872 0x11e44f481829307)) (q (w 0x1b7c3398ae28307 0x138c05c80c30ebe 0x60c43583b7060a 0xfcc1ff87bf1306) (w 0x1f6c5f58b53137e 0x219442d8a9d017e 0x21843fc88670ff6 0x2d401c84a71336)))) (q (q (q (w 0x171429e403980be 0x60e31c85850c52 0x1a0452e8b7f01d5 0x27dc5a387770eea) (w 0x16142e381f7110e 0x18bc3168b350af2 0x200c1888313062e 0x14ea1dbc8891002)) (q (w 0x24436fc6290b8a 0x260e31c81830b0a 0xa444cdca9f0eed 0x17442bc82551632) (w 0x28c400149e98c52 0x1a8c47a867f16d2 0x2cd2571c8010d36 0xc0450a8b57865e))) (q (q (w 0x2dfe0a9828516ef 0x9c407e8ae30386 0x28d25ccc88b1006 0x2e6251ac48105e6) (w 0x2eda5ccc7df06a6 0x28d43ef8b9916fe 0x223c4f485c90bbe 0xedc401888b1826)) (q (w 0x8f45a649e98312 0x1a9419e8b691462 0x7dc37b8a9f0d02 0x163458c8b390eee) (w 0x6244f489090af2 0xedc4c188870a0e 0x222c40088030c72 0xce21dbc8851112))))) (q (q (q (q (w 0x12ac36e4909948e 0x30543db49e98962 0x27a4523c62310e2 0x143448482e3184e) (w 0xd3457181c50386 0x28d4444880106a6 0x1ba2571c3190bc2 0x2ffc1c741018202)) (q (w 0x19b44de8c271462 0x1ec41fa825d0d02 0x188c55f89cb0f6e 0x22244008ae30202) (w 0x2dfe18c85e1146a 0x196431089c916d1 0x12ac3c3839b0b02 0xd3443889e90962))) (q (q (w 0x2e662f0831906a6 0xce428b85fd09c5 0x57437b88ed1286 0x21c43db87af0f6a) (w 0x61c5cc81010c46 0x22244008b7f0302 0x291a5bfc5e10632 0x2b8c5db810102ba)) (q (w 0x20042f08b7f0312 0x70a523c3191112 0x1a945c08a31037a 0x8f456441bd8d02) (w 0x12c42558a049593 0x1a946138b7095c7 0x1ebc2e0825d0d02 0x179c4c789cb0f6e)))) (q (q (q (w 0x2b8c55f83f5140a 0xd4c1a68b43045e 0xc6453680cf0196 0x16043db862096e3) (w 0x27a41cd8787037a 0x2d325bfc4ab0962 0x19b454f86a50482 0x24141c9847f0e22)) (q (w 0x33c0658ac907f2 0x2e665b8831914da 0x1c441c78bb706e5 0x1be45a181bd02ba) (w 0x12ac5cc8ae30736 0xc6453680cf0962 0x5645a641bd96e2 0x2a7c35288ed0a26))) (q (q (w 0x272c3db87af0b7e 0x7ec33a4b4d8c46 0x17a42f389af12be 0xfd41fc8b4d0b76) (w 0x33c5b881bd157e 0x2b2418c8a6d0196 0x29cc61a80ea837b 0x3fc0014b999686)) (q (w 0x2a7c4a1833916d2 0x3fe3db87b50dee 0x28141ed83f51385 0x2b8c07f898f0c4a) (w 0xc641a9834d1732 0x24646068c2681ff 0x2a2438887071702 0x1e1c37c858106e6))))))) (q (q (q (q (w 0xc644f48ae30736 0x6ea5c0c4ab0962 0x1c2433688ed036e 0x24141c9847f0e22) (w 0x12c42558b8107f2 0x61c07f81891592 0x2dac37241bb837a 0x1ed415d89430cea)) (q (w 0x15e42c4862503ea 0x8ec2da85b30ad6 0x11fe19c833d03f6 0x263c2718b5916a9) (w 0x1bb437a89191286 0xfcc1fa83f908fe 0x221c07f81bb137e 0x2b240de8189030e))) (q (q (w 0xc64523888f0c7e 0x222c44483b71122 0x9c440188851002 0xede01c805f016a) (w 0x26ba336c4790dd1 0x21c2374c5e90dca 0x2682336c66d0186 0x1964357839b0bc6)) (q (w 0xfe405c80c3045e 0xd3c23c887507ea 0x2dae5a180ea90e3 0x5643bb89f70d02) (w 0x15e45db8b1902ba 0x260c529862f1186 0xffc236871497d7 0xdd43e88bef048a)))) (q (q (q (w 0x1c5646888251832 0x5644fb80b914e5 0x1c544628bb702ba 0x2d4c4f6897b171a) (w 0x2fac46b87ef060a 0x2fc13888710ec6 0xc4c18c8311069e 0x105c5b24beb862e)) (q (w 0xfd41fc86dd16cb 0x1c340e28b8b184e 0x19e433e893f0d42 0x28c45f54bff869e) (w 0x2e5a5f5c31317fe 0x294c5a587a50666 0x233c3b587670c72 0x1e9618c8311169e))) (q (q (w 0x208c5db89831021 0xc643d28beb0286 0x179432b4b4b869e 0x2b2423c887105c6) (w 0x22fc4098c128caf 0x2f345c54beb9186 0x1b4c476870d0a1e 0x27dc12e82910d9e)) (w 0x2edc0ae8b990ef6 0x29b4067834f0a06 0xef7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389360826428660163592196),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(28,68916704633190422705258537),(42,1333121018260430853),(59,5517483923390293037753372413853702),(66,113260906021007),(72,1121523314164293729),(84,155035032059931),(85,1270064574820999191),(90,9150611980787290652713),(99,29058646076),(108,1860056472475123774),(123,9224371956933029240979),(125,1711436584052031539),(127,172881056715544445301138462926843452391430),(128,21104029996759813225693047804976767010),(130,8191349768708831756430),(132,38884401829038040719894438609274675335),(142,7674638251220450508936),(176,10773132750418941878276),(177,10773348923201055662084),(178,10773348927599370608644),(187,810742502202318980),(188,27649032200),(189,1026915284316102788),(190,1026919682631049348),(193,1148554809681100966),(201,10846928735012546469894),(202,10847144907794660253702),(203,10847144912193109417990),(214,819750800968704134),(215,1035927981531660455),(216,1035923583082487942),(217,1035927981531652230),(221,170621457187497095917282782814770279903157673661841416),(222,1416241616613740100863219917261781371296432136),(231,70730683680981960566825122),(233,846776247694729353),(241,138550545711189),(243,14794766160564486242338),(262,140753461969069),(278,68009752131199995640807559),(279,1823976541990731780),(304,14905230450026009223186),(311,837769598330101906),(316,23018520584),(317,3547445),(332,215426352397781691466688806934),(336,3186971),(337,105014636109975),(353,2150091414754444278743078294274066),(354,69827377725499),(356,130870721258093759498174490),(358,1135011022027194523),(363,124258908332187),(364,176478126571537),(371,1711436584052023325),(373,562984041973194790),(379,37783433305389451108974621),(388,140203706269883),(389,138551150149788),(390,9297996783847522844828),(391,1720444885033271351),(400,14757962747159199006766),(402,9408893424920318804130),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(430,13691822212),(431,15302434948),(446,117661570228358),(447,126457663250566),(448,126458200121478),(452,100067638419510),(461,1837526928123871308),(463,923326993851793540),(466,932334193106534532),(469,986377388634980484),(470,119860593524899),(475,564567761230037173832944091177),(479,126034501605920164077404172),(482,140753461944496),(530,119861130453138),(556,126035018123768025208995866),(564,98967321485352),(575,1078503191683982650095993837702626911050816102225532605911687246495778),(643,128658297356515),(645,279249567927812104),(667,3579091736498750930966),(668,1121523314164293758),(687,1639370194458083372),(688,1639378441399271468),(697,22078996488),(698,7674624745369370738828),(699,77380550686334786272100524),(704,1648378493358686254),(705,1648386740299874350),(716,1144045712428351662),(737,1927607717301207090),(761,9408974522699027488924),(763,1144052860663316666),(803,1751918947952803844),(804,162730472685604),(805,1769933346462285828),(806,9371909852130196578344),(807,10920927384338228887560),(808,130849199235121),(809,14352044302795457003554),(810,14499618255385133416482),(811,170158797780176937895146362591339517902854),(812,1841990940500213764),(813,945855437886111891),(814,175925887311889),(815,9297861642867715055701),(816,3468379737510635552785),(817,115463853326531619990200358),(818,2941225),(821,3547409),(822,21104029996759813225648004660937900038),(823,1711471770773463132),(824,4686035998008270356540),(825,25993897523209520810082308),(826,262470492037476328394340007970),(829,3449113),(831,3514649),(832,3547417),(833,279256165802983460),(835,3318043),(836,3350811),(837,6378301702224222404785281596216991437353065662519128514330632),(839,3252517),(841,3350821),(844,3350823),(847,436899745416683537),(848,3481897),(850,3547433),(851,1373656166504710220),(852,124826092160020613624643610),(853,1580821749363753036),(854,126035017979635242799349786),(855,14905446625006743552034),(856,15089914065743839068194),(859,1373616579253682180),(861,1396146124343336982),(862,126941712344346214680379418),(863,1751958535203831884),(865,38085074455495893823635532),(866,1400667318371532822),(869,262460819450183662259436306436),(870,1711436586065690677),(872,1711498158918287452),(875,7748194942241065255946334895439906),(876,1769972933713313868),(877,1806001730732277836),(878,1824016129241759820),(879,9445881514501657575622),(880,572017632124321840),(882,2515281252579394438835855339831324),(884,1416266120599717861765586769007846636904529948),(885,80273342496803),(891,3547457),(892,3252551),(893,3318085),(896,3318087),(897,21104030036375405787682707871287812130),(901,8449455563656272453805),(902,3481929),(903,2433305),(905,1878068121400131634),(906,191585146768087459626979947446126364425640638455119913),(907,70728949664524332602507421),(908,80273342496875),(909,756685010740740136),(910,1026900988382969956),(911,80273342496852),(912,1517771354580566092),(916,9298019301845659697308),(917,1126024163603177619),(919,3514709),(921,31133566489239492906745878),(923,3449175),(925,1544804499565822014),(927,1134987379439861884),(928,1143994578694602878),(934,963850593599782998),(935,819735405523927094),(941,14093884498192760496183),(942,1035908187637710950),(945,141303955308668),(946,3449189),(947,3481957),(950,1040455769877504071),(952,3449191),(953,3481959),(957,92797499547837547627616893798209729259694016531021832),(962,1008886589873487968),(965,8781474434586324025489),(966,1860053722890649650),(967,810728206269186100),(968,136354073264332),(969,107605761626495690752827428),(970,1040455772025577641),(971,1950092727203282966),(972,1724912745834758166),(973,76169115861799012679336092),(975,175930249445405),(976,1153052361860325581),(978,5050869669029200867678553502982152),(981,3137893),(982,59152694578462176571761407109714182178),(1006,1035926876180766772),(1022,119998505593084558933409796),(1023,1144039658134085701),(1036,98966516506685),(1045,38386863152510234679238678),(1057,1391671665264181284),(1068,1720444882952609847),(1079,1139540462862303419),(1080,170158797780176937895257052062981029953542),(1081,262468981064678267939020914692),(1082,436899746759081992),(1083,1603372183831986244),(1084,7221379674953011468425913254453316),(1085,136349240836228),(1086,1032498819066746063026261762116),(1087,968389381894357087),(1132,1540287703718486098),(1133,29319845542759644696551432),(1134,23689609224),(1135,828761848849604741),(1136,855785096552554646),(1137,846777897163497605),(1138,1720444885033271358),(1139,1540282755446382614),(1140,114860497212369227316109380),(1141,1720444882952806462),(1142,3416421),(1143,423386198426435592),(1144,3383639),(1145,2810185),(1146,3383607),(1147,2547993),(1148,3416445),(1149,209463475404880),(1150,1589839396126687324),(1151,4612235516962065334364),(1152,4612235513113774637133),(1153,923346238124040346),(1154,172881056715544448626533156721447343038498),(1155,130857387319462),(1156,563017030878871612),(1157,2810137),(1158,423386199231741969),(1159,15237582613717973393430),(1160,12655038443398636167190),(1161,1013432525396541492),(1162,1540282755446104086),(1163,1148557009912430812),(1164,3383679),(1165,3137917),(1166,8707854093673433104436),(1167,1067452076055625780),(1168,130300450209876),(1169,1612349146651205702),(1170,2810197),(1171,3121473),(1172,140754199961781),(1173,140204712886460),(1174,2892119),(1175,3137889),(1176,210562987049040),(1177,77380661348783180349800610),(1178,140204713124056),(1179,2941271),(1180,1148519072331514006),(1181,1603336998251692068),(1182,1148519072331612310),(1183,3416405),(1184,2892117),(1185,3514721),(1186,2892097),(1187,17046683701),(1188,169878707732528),(1189,3449173),(1190,1720444884026638419),(1191,2924825),(1192,169881056804944),(1193,1153061709319864508),(1194,6863004042621361627236),(1195,1720444884831944759),(1196,3137857),(1197,1148557008301686972),(1198,2629943),(1199,571987392601653286),(1200,75867068878839691840135330),(1201,1860020734655873062),(1202,1153060608197492924),(1203,1148549309102653602),(1204,103366442524819),(1205,846777897163530409),(1206,1153060609606778941),(1207,17047126142),(1208,228704928890960),(1209,9445872513898734067869),(1210,436900846270660656),(1211,1053947328648847525),(1212,3416373),(1213,1153060606586618013),(1214,2924885),(1215,1139511873076895901),(1216,25703202864),(1217,1148554809681100897),(1218,140754199945385),(1219,1153060607593250925),(1220,1013428677844189334),(1221,3383655),(1222,2941285),(1223,1720444883154198590),(1224,1153060608801546448),(1225,20871036936),(1226,9445872513899069612189),(1227,8191340745016902598798),(1228,115465033918152339079282710),(1229,2941239),(1230,20871364668),(1231,1860016886029533206),(1232,37783433323425291303231529),(1233,1153061709319880894),(1234,833265998501306502),(1235,1441292634220527676),(1236,125909249663140),(1237,38388006873147058443141158),(1238,1396185707164614694),(1239,571990141716283430),(1240,572025878327312444),(1241,2629929),(1242,1017933926403367090),(1243,33551602663466231273193518),(1244,3137879),(1245,1724930340168548422),(1246,3449161),(1247,436900846270709768),(1248,436899746759098376),(1249,436900846270726152),(1250,1153061709319880926),(1251,3449143),(1252,3137847),(1253,38387896201690914952200230),(1254,9445872497403912167588),(1255,136901480063140),(1256,9335106447525834768546),(1257,3449129),(1258,2150190451166217735834674810470404),(1259,986407080080064662),(1260,2793753),(1261,4612235510914550038588),(1262,4612235510914415722556),(1263,1855551774141546556),(1264,1387141674270367780),(1265,101167352160420),(1266,12618144956902162448454),(1267,187472101801992),(1268,14942434715138039472204),(1269,18790817814),(1270,139102919516317),(1271,175930383720496),(1272,101167217918013),(1273,1396170314471628838),(1274,1396149973036736550),(1275,14610298719827390726178),(1276,9335106447525364908189),(1277,13134536697924198768681),(1278,1589840495638200382),(1279,76774980719648480066453646),(1280,77682671420237203461447816),(1281,114861087508175737731031117),(1282,1783483732595425356),(1283,15385071001765033975876),(1284,12138444044792152891460),(1285,8633904989444968300694),(1286,1126024165750956215),(1287,1724931989905834064),(1288,3514711),(1289,1153061709118554337),(1290,8633927506343123763357),(1291,136904231796920),(1292,10920927384338698674214),(1293,8633900483645847994530),(1294,188572754493532),(1295,3579091739247999860806),(1296,4686035998007800537158),(1297,1396185707164639270),(1298,1139534965237235890),(1299,572025878327296055),(1300,140754200297686),(1301,23689936956),(1302,436900847075967036),(1303,1540282755446382662),(1304,153935319212039),(1305,2924873),(1306,563017030140674077),(1307,9445804942310728138925),(1308,15034163287),(1309,1153058408771543239),(1310,3726625147343784452134),(1311,77380550686334786272362700),(1312,37782916814591228576940092),(1313,14564376673),(1314,1148555905367113890),(1315,21104029984379203501141714062272700424),(1316,563017030878797872),(1317,180325276237865),(1318,1040455769877717127),(1319,436900846270726185),(1320,26297162157928486757777430),(1321,1153061709319749822),(1322,1040454673789214919),(1323,14563418199),(1324,162730942472230),(1325,67103352927916547201744948),(1326,3514697),(1327,2695465),(1328,108211478923908318168137750),(1329,18791718920),(1330,153934379532305),(1331,10469670965),(1332,1531279404817883218),(1333,98966516178996),(1334,279253416017051656),(1335,2924841),(1336,3121493),(1337,1787947744971767812),(1338,1153058408905760952),(1339,140753462198353),(1340,1017933926738911410),(1341,4685896367175750778902),(1342,1396198901773951014),(1343,114860497536637747409420373),(1344,8191210155471317213334),(1345,7674638264415596716168),(1346,3137895),(1347,16711950520),(1348,180324605132841),(1349,127008962560166),(1350,1026919676791791668),(1351,14020088513049064480837),(1352,1445724207111176252),(1353,1607853794636169276),(1354,436899746759098436),(1355,1013430327178879174),(1356,141303956201598),(1357,1540314091997552710),(1358,1026920776303419446),(1359,3547447),(1360,103366442541237),(1361,846777897297813668),(1362,9445872497403442266269),(1363,15385147558010427047996),(1364,139103590695076),(1365,1148538865957093533),(1366,92370050818182),(1367,101167217918125),(1368,12544222866021097775172),(1369,2810153),(1370,1153061709118447806),(1371,12080873557),(1372,71333560125763489279221905),(1373,896317493198864519),(1374,1860056471401062438),(1375,4685909895568496713766),(1376,1121499673590669476),(1377,28186230832),(1378,9224227824150620029085),(1379,11275468809),(1380,30239724216328),(1381,1121500773102297238),(1382,1139536614974136484),(1383,16980582584),(1384,16980582616),(1385,139648446742613),(1386,100066027806774),(1387,196267523735560),(1388,314470321470415540719941156898),(1389,1612345297018077222),(1390,188570942341128),(1391,130857387729062),(1392,255041945254946268964603609110),(1393,14610393321811267543116),(1394,1535786853340037188),(1395,881490688558545371189553700932),(1396,9445746394417134698656),(1397,9445746394417134690464),(1398,77379554463061318959366301),(1399,828762948695810071),(1400,138001327259829),(1401,6896653167013176954001666823831620),(1402,8523251547150365376687),(1403,990895284665188509),(1404,1153060609606852796),(1405,126458199326803),(1406,1153061708313157822),(1407,1022420481855627428),(1408,124806919266468),(1409,8523224525002509566087),(1410,31133049957874784706805782),(1411,31133049971385583588917270),(1412,1873557925038669862),(1413,8191210148874247389329),(1414,1135011021691650204),(1415,1031425481885761669),(1416,8818399452329718202543),(1417,5192928284428055190603983178080418),(1418,828762948898250902),(1419,1616818657256849416),(1420,1612349146651205670),(1421,9408852906269715611798),(1422,1017928977191755954),(1423,210560637960240),(1424,631420148985217473379543826582),(1425,8301827554674377588872),(1426,1612345298226176038),(1427,1711437685778513980),(1428,8781650092566125265041),(1429,7010591510958326341767),(1430,130857387729094),(1431,188571613446152),(1432,1720444885033402430),(1433,1135007172124975158),(1434,9445881505702812680354),(1435,93701196901639459355156502),(1436,77380661348778229326250146),(1437,1135032458745126981),(1438,125355601207437),(1439,136901815623861),(1440,103366643876021),(1441,1787959290917740548),(1442,93702081476068455144038422),(1443,13208364209366676987945),(1444,9224227824150620053661),(1445,2776744983685562127427834961235389448762736648),(1446,778599035681720440473150252212424207732225616800391430150),(1447,195720251220036),(1448,118209446625427),(1449,118209647976595),(1450,1416266117775007052769551316233106560228073506),(1451,9445881505701806047394),(1452,1416266117774865075902325533170191300894728226),(1453,15090697706923012407304),(1454,154486752968712),(1455,144294679113628446740439723402514577539076),(1456,4686035998008270356542),(1457,572010485097603134),(1458,1531277205727518788),(1459,1396149973036482579),(1460,170428463505427),(1461,14647975832659899252740),(1462,1585336894333083733),(1463,1153061709319692478),(1464,21103644618596733492083748471658790920),(1465,572024229194088508),(1466,1396161518378606614),(1467,633902377769191262887582384285),(1468,4694869028375169252007798254967506970477928482),(1469,1153060607593251003),(1470,1477236207812411397),(1471,778599035681731600378474912166507510980060536696444567560),(1472,95042366051627443905223832085231892003519576653709318),(1473,9445872513899875115196),(1474,1823976542728929284),(1475,62870636594536924620849285),(1476,14094708658021262041135),(1477,1477236208819634217),(1478,9371927887426608054398),(1479,4575283473772683313201),(1480,3137817),(1481,13023973324872827199510),(1482,1585335794821406800),(1483,208924121587772),(1484,119988175240733757313957892),(1485,208915598762076),(1486,63473212927221098099327446316703121442),(1487,208915598639163),(1488,1720444884831576111),(1489,1116996073828974756),(1490,1333088032240238597),(1491,1153061709319749815),(1492,4575283472122610548780),(1493,1607807609510068232),(1494,307042075775525141743355133986),(1495,1531274456948449348),(1496,1639378441399271473),(1497,140204713033950),(1498,195720251220004),(1499,31133566403654604560826376),(1500,15385134053259932745778),(1501,162730472661000),(1502,1711436584051941421),(1503,15385147562958699274317),(1504,10920936392636995239944),(1505,1612345298024325127),(1506,1612345298225864751),(1507,1612345298024915023),(1508,1153061709118365886),(1509,1396170314471628822),(1511,1135029716073300092),(1512,1153061707843240112),(1513,1603340847884836932),(1514,210015244607582),(1515,1720506457818873950),(1516,999917878961037335),(1517,1603340847750348851),(1518,13134536697925876686916),(1519,1153061707843354814),(1520,1612345298225651719),(1521,21476384830),(1522,1153060609606778989),(1523,14094897809210108289103),(1524,175930384293947),(1525,77380661330763831286136934),(1526,1477234009393643528),(1527,633901773306322005013212659874),(1528,108312969494662),(1529,107599010086635118155767844),(1530,1477234008655011848),(1531,125354795368533),(1532,8634103167071704154212),(1533,940944446718709452741915803692),(1534,1148555359436914878),(1535,46691283537456364635791355539643187208),(1536,140203236311206),(1537,14094897809208564785231),(1538,968378385771675814),(1539,1603372184301772868),(1540,15385039471619370262605),(1541,1783486482179801134),(1542,1720444884026376251),(1543,1153061709319749839),(1544,1153061709319471277),(1545,77380661434353222537355426),(1547,932341890627543180),(1548,127008023109777),(1549,114860497212360430753292365),(1550,32947139744651717431099436),(1551,1837529677708247086),(1552,579424855200984272336336240740),(1553,9334908288592877338781),(1554,77380587624850132395589789),(1555,14905446625006944854050),(1556,1153060608666992827),(1557,127008761110703),(1558,140204712566957),(1559,981902380337037398),(1560,136350247657488),(1561,238052791263291),(1563,136347831246941),(1565,127006881996966),(1566,75264155635147806638129303),(1568,1265534037829910536),(1569,107606942186586264648056868),(1570,139104932520117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e325e6c98317d5 0xc145a9871512f6 0x235c3f788c513da 0x195c3bd8763179a) (w 0x9c4564850b0482 0x1c5653680cf017e 0x9744b1c9630d35 0x5643bd89f7038a)) (q (w 0xd3c5db815d1732 0xcd23bdca6d019e 0x8f417c81c51366 0x2e64371877b03c2) (w 0xd3c5db815d02b2 0x2412371ca6d019e 0x2d345bf847707f2 0x29b406780cb069e))) (q (q (w 0x1dec2dd86e88ef7 0x2b2428586e30482 0x2fc13887150cda 0x19b65a58a6d019e) (w 0xe3c3828b1906e5 0x1a044c58a5d16b6 0x2d3c3b587610ed2 0xd3c33683990a92)) (q (w 0xe665a58a6d019e 0x5245dd8a6f0a25 0x5640e3466d8286 0x1bfc3808655184e) (w 0x2e2c1c783f506e6 0x3ac33e86a10e1a 0xd3c3368313051e 0xa3e0c381810312)))) (q (q (q (w 0x19b443881df0cad 0x18e45e646e9869e 0x26fc1fa8b588e03 0xd3c33684771702) (w 0x30c5af47158dd2 0x2d8c43a83f507f2 0x1bc41fa8b788ef7 0x2e0419e89bf0dda)) (q (w 0x2d8c3bd84770e2a 0x2e3238ac34f0cda 0xdd42f68871802a 0x23444128bef12e6) (w 0x21c2482c30512f6 0x1c34544487191a2 0x10a41b98b4b8e5a 0x30c32588730dfe))) (q (q (w 0x21d41fa83f90172 0x1fbc462890508da 0x1c0438a876311ae 0x6040c480bf0dd2) (w 0x19b41cc828f030e 0x188446746ff869e 0x22f43b081831232 0x15342a48b4f0f4a)) (q (w 0xe640bf81890dfe 0x3aa0c1c34f0cda 0x2d0c0b283999882 0x7dc4fb80c30d1e) (w 0xc4c45d8639166a 0x22cc40783110632 0x258c0e146ff901a 0x1a344fb816504ba))))) (q (q (q (q (w 0x203445986471686 0x90406180cf0196 0x2b2437f8a6d0a16 0x4461046ff84e2) (w 0x3643a94701916a 0xfd44e184e707b6 0xd2c5cc8b5f15c6 0x1c0206ccb6306a2)) (q (w 0x2fbc2f68b5306ea 0x18fc182897312f6 0x1f9423684791172 0x203c06c80bf0ef6) (w 0x2d440688b3116a 0x260c45d80d98632 0x1bfc0c481871162 0x21d20c1c0b50306))) (q (q (w 0x60c1db46ff88da 0x22420c1c03900be 0x1c0618c83b789b2 0x198e47a89190cc5) (w 0xedc40088890379 0x136445d477b84e2 0x1dee3bd88848f4b 0x221c31c8a3b1801)) (q (w 0x15e431247ef9122 0x10ec37685411232 0xfd41fc85d508fe 0x223c4df863f07e6) (w 0x22244438a4701fe 0x1fbc13888031116 0x5140bf8181030e 0x2d43bd81890e02)))) (q (q (q (w 0xe402f8885094e 0x23b45a747018306 0x2a2461387090ef7 0x8bc3828373147a) (w 0x28c405c80c316b6 0x2ffa3f7c34f0cda 0x19b43f786790ef6 0x2824544477b869e)) (q (w 0xe6c1b98bb108de 0x1fbe1a787050efe 0x195c3f780c30cb1 0x29b428580cb019e) (w 0x1dec0ef81e50626 0x233a0efc34f0cda 0x2dac4fb465789b2 0x1dee1a7866d17fe))) (q (q (w 0x29b437180cf0dd1 0x56432b877b0626 0xfe40ef8bb702ba 0x26fc564866d07ea) (w 0x129c138834f017e 0xcf44a284e283bf 0x2d6c5af87ef08de 0x26fc1fc83f50dd2)) (q (w 0x6240a280c3069e 0x1dee14781870302 0x6dc2378b8f0a2d 0x1bc43ab833d09c6) (w 0x1dec33c867b11da 0xa3c4df83f50dd2 0x6042538657069e 0x77e3d281df030e)))))) (q (q (q (q (q (w 0x33c3368b4f16bd 0x20345af428f94da 0x11dc1fa828f1166 0x1d8406184e3084e) (w 0x29b433180cf0ea6 0x129c18c8b63157e 0x2d3c3d58bd4851f 0x129c18c834f0e2a)) (q (w 0x195e0c381810312 0x61c32b80d91161 0x3660ef828f0312 0x77e31f830512f5) (w 0xe40c180d90e01 0x2c5c297403980be 0x24f206cc5030312 0x18cc4a9418381ca))) (q (q (w 0x195e1318182851f 0x714331c70f01d5 0x1c540c486e28cdb 0x1b8e18c80bf0dd2) (w 0x1b8c067818714d9 0x1ba623c84e28dc7 0x138a380c3fd09d1 0xffc4df470f8902)) (q (w 0x53c0a5827e8e2b 0x1e9623c886a8ef7 0x1eae43e82dd154d 0x432381c5e10e05) (w 0xa4a3f7c285167a 0xcfa406c6ed11ea 0x249c19f49059522 0x243e18c890e924f)))) (q (q (q (w 0x14fc29d82350359 0x258e33d8ac2928b 0xcf2283c5530a0d 0xc6453d4a098dda) (w 0x28f647a82969477 0x1882523c1890a15 0x2e0c1474a7b9232 0x2a464a184e2851f)) (q (w 0x187a55fc4210689 0x187a561c4e3125e 0xc9c3154b178bc2 0x93c1258a4503ea) (w 0x2d662c58a3e969b 0x1752521c0391485 0x2d45218b5b8c72 0x92c03d80a09487))) (q (q (w 0x1634197862a96bf 0xac45898b3e96d7 0x2bd61948af49627 0x1ea4565868114c5) (w 0x120451a8b270622 0x3102531c5e105e6 0x54c15280eb02fe 0x282c4e783290192)) (q (w 0xac453187e10e2e 0x201c44d80b504c6 0xe452188a100be 0x17c080868a94c7) (w 0x11e42f08319146a 0x406381847108fa 0x4045b8818701fd 0x298c42e870308f2))))) (q (q (q (q (w 0x17c44c880504e2 0xe452188a1112a 0x138c1208b548203 0x24644a1898f173a) (w 0xfe423f86ed0dea 0x3fc4df83f307ea 0x6f40c48187112e 0x2014403889b0376)) (q (w 0x17c564889f1132 0xc643718319112a 0x18fc494885d1592 0x2d41388101113e) (w 0x225402f8899100a 0xe601c8a431142 0x16ca05ac6331625 0x99c14240ff969a))) (q (q (w 0x6ee38283728203 0x139a0dec05b17e9 0x11fe1fa838b07b2 0xcf21c3c38701d5) (w 0x1564287468b978a 0xb7414246e3869a 0x93412481f48e07 0xe2a521c5af0612)) (q (w 0x2f1c2734a6386e6 0x2c4e1b0838c9593 0x14aa521c5851485 0x63c1484b4d8b06) (w 0x64414a4b55862e 0x1abc4fb822f1686 0xf5c1e9852a96e3 0x160a564cac916f3)))) (q (q (q (w 0x8c0504b7f8f02 0x90c19f4b818146 0x2e3e0cc82a4971b 0x10fa5ccc0bf1119) (w 0x8140b04bcd899e 0x14e629c853c97d7 0xdfa5fac61b0a76 0xe8424f4bff87d2)) (q (w 0xffc273449f894a 0x300618c8338894b 0x184260ac6410bb1 0x158c3084c218c86) (w 0x18162ac8604986b 0x10ca526c03d1499 0x24b42194c398b72 0x244154492d89c6))) (q (q (w 0x11041f3837e987f 0x24b2620c4210886 0x181a623c9db0b72 0x2abc0bd48fb91f6) (w 0x1ac052417b8506 0x2b6e56d88d89893 0x312e2b381730a35 0x313629d80910a79)) (q (w 0x2882627c5050a35 0x175a628c83f06ce 0x141428c4c538c72 0x2c4611b8b1098ab) (w 0x315e06d80e10e35 0x2b2a62cc1ab1515 0x6c2595c2631656 0x27f42714c5b808a))))))) (q (q (q (q (q (q (w 0x31762828c4c93fb 0x1ff406680d10cb1 0x14aa62fca050736 0x1a3c5024c61926e) (w 0x14ba632c16118c7 0x2c445224c67926e 0x31a6192862f0c5a 0x2982635ca7b0f39)) (q (w 0x1ec2530c8f11316 0x1882636c393137a 0xc043854a85950a 0x31be07082a88e17) (w 0x24b2638c5030a21 0x31ce23884a90836 0xbc45decbbd067d 0x5140a3829098eb))) (q (q (w 0x31e6069843498ef 0x289a63dc5050ba1 0x31fe1798c7d890a 0x320625783191221) (w 0x13da641c58d0c5d 0x103c27d4c858276 0x18a2644c643190f 0x13243174c8b8b0a)) (q (w 0x21d2647c58b191b 0x84c0bb4c9187fe 0x162c26d862e9927 0x325e3cb873c992b) (w 0x2ad25b5c5eb16d5 0x326632085eb065e 0x110a64dc6411329 0x294a64ec44107ce)))) (q (q (q (w 0x203419c4c9f8c66 0xc3a651c2ed1943 0x2a22652ca110f6a 0x1882653c77514ba) (w 0x11b427b4ca98632 0x274c52c4cab87e6 0x1752656c33d0de2 0x4ec27e4caf8c76)) (q (w 0x10fc02384409963 0x38c1bb84449967 0x32de32285d4996b 0xd7428e4cb98892) (w 0x32f64798c789977 0xc641494cbf871e 0x146a661c2571983 0x34c14a4cc584fa))) (q (q (w 0x332602d80ea998f 0x332e3bb8a9f1359 0x28a666c377088d 0x171c659422d845a) (w 0x30a62b18c28999f 0x1472668c22b0b61 0x1c4c3674cd38a0a 0x44e036811299ab)) (q (w 0x335e24a813909ed 0x32c266cc0d31985 0x107c6594cdb899a 0x337e498862499bb) (w 0x3386206806d0149 0x16b2671c30512c9 0x2daa672c5b507c6 0x18d46094b6b8c6a))))) (q (q (q (q (w 0x339e034810c9827 0x16ca674c58f0b59 0x107c4eb4ceb8b16 0x33b620f844093af) (w 0x324e28e8c930a31 0x2f92677c32d0559 0x1c4a5f2c50f08da 0x1241bf427384e6)) (q (w 0x33ce0d082a899e3 0x33d6188823b066d 0x33de3ca85cd0551 0x303a67cc5791345) (w 0x129c27d4c0f8992 0x5da67dc431081e 0xabc1404cfd8422 0xabc0b689e299ff))) (q (q (w 0x340e18282849a03 0x2d62682c2ed0671 0x2d6631e839d0806 0x4400580150e3d) (w 0xc9c5a44d079116 0x7d45228a151693 0x2afa684c24f0496 0x2afe222844106f6)) (q (w 0x27e42c482490b59 0x9240ec4d0b8c32 0x6e41c74d0d833a 0xe6a0dccb2506ce) (w 0x23fa687c3bd08a6 0x5da47fc4790bc2 0x14641078d11805a 0x18442e2851b1a27)))) (q (q (q (w 0x345631f856312ca 0x14ac29782250325 0x11e42f08ac28327 0x7d44fc886e9a2f) (w 0xcbc3198bc890df 0x11e45534bc98bd6 0x346e19289a29a33 0x23d406989150525)) (q (w 0xb2c0fa4d1d91e2 0x347e30a8611042a 0x26625e6c41f1799 0x144a690c319095e) (w 0x5045054d23869e 0x11e44964d25902a 0x29d63228a749a4f 0x10543994d299012))) (q (q (w 0x2c9449b84368e67 0x3246924d2b86ce 0x2eea692c2b101d6 0xbcc4ed4d2d8d42) (w 0x198c5dd4d2f8902 0x17c1cc466380be 0x198e06486628733 0x76433d804d1a49)) (q (w 0xb2c19c89770de2 0x98c40a82a50622 0x1caa4bbc2dd0562 0x68437589610a0e) (w 0x5ac4bb80450332 0x50433187f11a02 0x98c15889cf0502 0x50450a87288cc7)))))) (q (q (q (q (q (w 0x98c58a8c45102a 0xa043318acb0562 0x198e40d82b104c6 0x664375c3290555) (w 0x25860d38ade8e57 0x206a4a6c94d0865 0x5d41ae49778c82 0x1f4c05f880095bf)) (q (w 0x26b441185eb1936 0x5140e1869b11ea 0xad43f88143028e 0x198c3fc89770bae) (w 0xad43f8805f1036 0x1f4e40d89770bae 0x14b4411831119f1 0x23d44c589ad18ee))) (q (q (w 0x204402f81c30d36 0x5240a18147028a 0x198c3fc89850fe2 0x17c69686d292ef) (w 0x34960b98acc99f3 0x208c26c85931672 0x141462e8cf9135a 0x51c0a288050072)) (q (w 0x26143f888150282 0x198c3fc87d31012 0x19fc4f5414192ee 0x50406982950daa) (w 0x198c3fc8147028a 0x19220a0c9850fe2 0xae2324c6d30d42 0x50440d47d3836a)))) (q (q (q (w 0x174429984468283 0x50431f881a902b 0x25de47a8a088283 0x257619e895d18ed) (w 0x18e441186491359 0x50c0a381450baa 0x198c3fc82b50fe2 0x15e4253862e8287)) (q (w 0x14b437483111046 0x262c4a18c77135a 0x2eec34d86a311ea 0x50c2e9880100be) (w 0x1fe40a48147028a 0x207c15a87f10cc6 0x50e65c88090282 0x52618c89c90c41))) (q (q (w 0x51c0a285e1135a 0x50440f86630ff2 0x19242c288228c93 0x50c4088c5d0af2) (w 0x1fc465c88090072 0xd720a1c42b056a 0x171c22348118792 0x50c6294a098c62)) (q (w 0x13a432885fe9777 0x1784400847912ba 0x207c32485790632 0x250c36788f90282) (w 0x2eec41189ad0daa 0x5140a386630ff2 0x21fa0a0c1431a52 0x514663414386c2))))) (q (q (q (q (w 0x18ec2eb4649828e 0x34c67c82948ca3 0x51454382b50fe2 0x201433187f9028e) (w 0x12bc30f41458282 0x18e44c241478bc2 0x348402f88230fe2 0x19fc50887b701d6)) (q (w 0x34c32486d5153e 0x50440281451012 0x18020a0c6630ff2 0x50440d41458abe) (w 0x19262b2835c8283 0x30ea331c3ff09d1 0x32422347f1833a 0x20161f4837c8ff3))) (q (q (w 0x16145fa48098a7a 0x207e15985da9037 0x5060a080c50fe9 0x18523fac44b103d) (w 0x5044004823892e 0xf4c2dc89e48283 0xfcc273480197ce 0x16d41f1859890ff)) (q (w 0x103c57443e38b5a 0x2ba6016835c92bb 0x2eee2b484090b69 0x2caa61dc5570b55) (w 0x151c6874b2b8562 0x17ce2f585f298ef 0x31025dfc483177d 0x17ac1474c41801a)))) (q (q (q (w 0x2d661d48b58851f 0xa3a084c1370211 0xecc604428f8c66 0x280e1d98a029813) (w 0xe6a60dc4831835 0x27ea237c46f08ee 0x2ec5c249fb8a06 0x125c6714b858282)) (q (w 0x29c5e186ca998f 0x70413b821d057a 0x1a9413d89f5052a 0x5040c48257153e) (w 0x7040fd82768d97 0x95c352827b0d96 0x144a365c01b0312 0x1524365876b070a))) (q (q (w 0x62429781c3168e 0x279c21443858a06 0x279e20a834f0d97 0x2d1e0c5804f0385) (w 0x175a671c63d190d 0x93c2da4cf98566 0x2cf409c81169a1f 0x17b424889729a53)) (q (w 0x1d9c0dc85129a5b 0x1c9c396898b0e1a 0x34c6281841514d2 0x1762699c3c90c31) (w 0xf1c5744d358562 0x107406684349a6f 0x13e269dc3671a73 0xcb43164d3d889a)))))))) (q (q (q (q (q (q (q (w 0x242e48588e69a7f 0x1ade0a086b7048d 0xafe15e82bf0521 0x8744f9c9f30a59) (w 0xd9c2954d41843e 0x2fe26a2c5031a87 0xc0c30c4bf9916a 0x3342194d478ad6)) (q (w 0x1b643a484b89a93 0x10d23a4c8cf0973 0x107c2234d4b86ce 0x120c54784289a9b) (w 0x5926a7c8f9127e 0x189c2e84d5183f2 0x1ee424087ce8c4f 0x35562c986309aa7))) (q (q (w 0x13ea6abc6331389 0x33fa6acc409092a 0xbc43014cff84c6 0x95c40683369ab7) (w 0x37455f480d8632 0x35760098007098e 0x357e2f384b30c3d 0x50425984b50ce9)) (q (w 0x2e9e31b8ba69ac3 0x358e27383b309c5 0x2b6236bc1410dad 0x5044ea4ad98282) (w 0x1eb60a087ac93ab 0x192a323c1410c8d 0x504439464b8282 0x19660a0865890e7)))) (q (q (q (w 0x8ba539c14114e5 0x504357422f8282 0x1ac60a086b08d5f 0x194a4fbc14113ed) (w 0x50432a46538282 0x79e0a081e68cab 0x19ca3fec1410ff9 0x5045ce46738282)) (q (w 0x19d60a08674973b 0x309a161c1410585 0x5043724c278282 0xe0a080028dcb) (w 0x2d0a5d6c1411759 0x5045b84b438282 0x5060a08c5e96e3 0x143a62fc3f50ce9))) (q (q (w 0x223a6b2c675069a 0x18fc67c4d678c7e 0x8bc34b81949ad3 0x35b636d87449ad7) (w 0x1e0a6b7c22f0d5d 0xf6c1b4858114e6 0x14f23c1c8d913ca 0x14c26b8c5050342)) (q (w 0x16642d74d738b7e 0x31e06387b69aeb 0x27ec28883bb0ac1 0x1a422b0c15b0a06) (w 0x30520b1c163045e 0x443c24c158892 0x35de45480150016 0x309a6bcc6590735))))) (q (q (q (q (w 0x35ee19c833f0626 0x35f61fa83630715 0x46e08a811b022d 0x752699c3c71a65) (w 0x1842012c1d9004a 0x3145334d7f8b92 0x73e0a681ce9b03 0x121a56bcad70a1d)) (q (w 0x58a3a1c6bf0e86 0xc820b1c277003e 0xdec29f41e783ce 0x12a450243218346) (w 0x87c2c04d83895a 0xa9c0cc8a1a9b0b 0x35e250dc2b30556 0x34c1494d878696))) (q (q (w 0x2ba428d4d8984ae 0x154c2a783a30a32 0x362e01f837c8747 0x363629e80490a75) (w 0x27d26c7c5530aa2 0x2b643104d918312 0x36562df8d429b27 0x316e1528c5b054d)) (q (w 0x2a6a6cbc34f1a61 0x146254dc2ad06c2 0x7b4688c51b1a22 0x16aa6ccc5530a9e) (w 0x366e4548645081e 0x154c2a78551189a 0x367e20985d09b3b 0x7b41298d9d1191)))) (q (q (q (w 0x10c4ff4d9d83e2 0x34c51d4da1808e 0x320421b4a3b895e 0x131c6584da3895e) (w 0x22d44aa851a9963 0x154c2a781f303e2 0x22a462688c883e7 0x31e24aac5530aa2)) (q (w 0x11241be4da596ea 0x14ec0e685db1b4f 0x1544464853d1b1e 0x25546ce85530752) (w 0x2556062888a8753 0x80610082070a21 0x26144aac95510a1 0x1ba44454d8f8c66))) (q (q (w 0x1bd44a184a7119a 0x214418882ed066e 0x15544c2862b0c52 0x363c466823b0aa2) (w 0x284a6c7c8c90c72 0x15546c788a90c76 0x33e26c7c8c90aa2 0x36a64648d9d8c8a)) (q (w 0xd3c1c5864514ed 0x1c346c4885103e6 0x31e439e8739153e 0xd9c6d488670632) (w 0x1124445889b082a 0x2344464854f0aa2 0x7ce1d488bf1b1e 0x1f2e0de82510f95)))))) (q (q (q (q (q (w 0xcf437889bd069e 0x22d244dc3190476 0x22a444d8a778746 0x26f43e5489b9116) (w 0x39415547cb8de2 0xd3c3e5833d0622 0x8ec22583a3116a 0x226c43382b31116)) (q (w 0x22a44648d8f11a2 0xba435841f383e6 0x23ac46c47cb85be 0x22a244dc8f11232) (w 0x3144284d8f8c8a 0x222c2ed82b51b53 0xe20f9c8c903e6 0x175432288a91476))) (q (q (w 0x20e4144823b056e 0x27526d5c3a30bb6 0x70412dc25904b6 0x25e44e9827700aa) (w 0x292437786f10ab6 0x1784176815b067e 0x18fc6cc88cd116a 0xea445f823b0a8a)) (q (w 0xac42ea88511072 0x7cc2ed8dab10ce 0x2dc5398ae280ab 0x304273834d1786) (w 0x19fc4a1851301d6 0x1a6c35188ed1316 0x140c0ad81c70d3a 0x21446cc805f116a)))) (q (q (q (w 0x22fc11d85450562 0x32b22a2c8390752 0x151443381890632 0x16ac1f9840f1152) (w 0x8ec2a785510ba6 0x94c41c83a9117e 0x36a22a2c1f103da 0xe8e1d1888b0072)) (q (w 0x15441c84dd1472 0x153c2a88d9b03e6 0x7c40f681f304a6 0x2146178867480ab) (w 0x15446448b585c6 0x103c31e85aa80ab 0x2b6a6ccc54f0aa2 0xfcc4ba4adb86ce))) (q (q (w 0x18a42d58311094e 0x22a446486390c56 0x94c02a88d11b32 0x15442aa81ed03e6) (w 0x15611d854f03e2 0x7b62f184750bfd 0x26220f9c32d1569 0x17c0e349758192)) (q (w 0x23c44c58ada9313 0x7c44e781b295b7 0x15446481c90752 0x2c1e0698b069b33) (w 0x5fc11d895f1531 0x9546cc819f10ce 0x7240e68283130a 0xcfa0e4c8c900aa))))) (q (q (q (q (w 0x7246d4427584ea 0x2b6c34d41c99116 0xe8c02f84af038a 0x1914454817f0476) (w 0x15445f863911a2 0x72441c88c90752 0x151431588d08747 0x15542eb85d5053a)) (q (w 0x7c40e481af0aa2 0xe8c46483a900aa 0x153c2a885ad00ab 0x7264ce8d88835f) (w 0x320448a87990c49 0x7c625780d30632 0x6ba1d1c63f035d 0x8bc34b43a98c72))) (q (q (w 0x2d8c6c945458326 0xc6455088668aab 0x2c9c63a82dd0aaa 0x1bdc47c8bbf1232) (w 0x13a43af87550ea6 0x22fc16285af07e6 0x153c2a88c4d08f2 0x23442f080550aa6)) (q (w 0xea444583a3119a 0x255453b81af1b1e 0x245429489ca80ab 0x7c42578c811b46) (w 0xe4162c0d30632 0xac415a88671072 0xe8c46685e100aa 0x154c2a88c4d117e)))) (q (q (q (w 0x14244aa83a911a2 0x1560d78d8f14ee 0x1dc446c85bd1a85 0x12bc0a387b10e6e) (w 0xe8e20a8428835f 0xea62878a330715 0xc3c48889150f31 0x29a22a7c31901a6)) (q (w 0x154e2ff855194e2 0x9da2aac7711a85 0xc64523479982b6 0xcfc4d981c69073) (w 0x222e021837e90cf 0x22a62898beb0a1d 0x9da45fc0b71af1 0x97414848cd84b2))) (q (q (w 0x12c42bd861e91a3 0x257e2ad8c6492ab 0x26761a78475175d 0xd9c20d84b30861) (w 0x29c63298778948f 0x29de0ac8241038d 0x144a390c7210801 0x13a21abc15d06ae)) (q (w 0x2a661fc83930772 0x2a861a9801f0a25 0xfe41a68bdd09d1 0x14432586b495b7) (w 0x23225d7c24700ae 0xc54606405580aa 0x2fae24185fe9193 0x29ca632c05f0725))))))) (q (q (q (q (q (q (w 0x31e20c3c9f7030e 0x114c2ff4d4386ce 0x34432c4d8f8bc6 0x11c1be4d93819a) (w 0x366e23b84e89b33 0x1a5228bc1610a2d 0xc5435746558caa 0x2140994da38636)) (q (w 0x36ae20a8d4e9b53 0x36b631082251ac1 0x317a6d7c5b70a59 0xfe42744c5f88e2) (w 0x1c026d9c47d1b63 0xc5c19e470188fa 0x36de06b8a729b6b 0x36e619b81b713e9))) (q (q (w 0x36ee11082270a59 0x24ea6dec02706b9 0x4b249dca69069e 0x13345d34dbf8086) (w 0x19641b88434974f 0x190c4ca4dc19b26 0xd545ee84289b87 0x190c24b8aa497bb)) (q (w 0x10c41ed8b16954b 0x1d142444dc5896a 0x133467144898db6 0x371e31e862e8e8b) (w 0x18026e4c04f01d5 0xd542144dcb8ab6 0x71c10d81969b9b 0x190c6634dcf8386)))) (q (q (q (w 0x1de42f28144998f 0x37462f28600828b 0x35460e18d510389 0x374e420893d10ad) (w 0x21544248ba710ad 0x8bc1304ba79082 0x375609c8d3c84c3 0x12d42f08dab0735)) (q (w 0x356c2af4dd78966 0x376e1b1839a9bb3 0x268a6e5c2f11b95 0x34f24d1c593065e) (w 0xa343c64ddd8c7a 0x377e1718dd0851b 0x37861a883631af1 0x301a6f1c1ab0a7d))) (q (q (w 0x301e30c89cd0aae 0x1e325d2c01b1749 0x373a6f2c54d0a96 0x179c1cd46958d2a) (w 0x17a415e86229b9f 0x379e2c28b2c857b 0x37a65cb82ed1195 0x37ae24184751409)) (q (w 0x37b645184970fc9 0x1e32172c2e51199 0x3782148c291058e 0x33f2163c34b06d2) (w 0x161429e40298052 0xe3a466c5050f1b 0x146267ec36900a6 0x3545b34de18b8a))))) (q (q (q (q (w 0x215c466884c96cf 0xf541c54def9096 0x7d602a81f49be3 0x15da505c0551415) (w 0x1544fc457780aa 0x285602a8a1493f3 0x24ca51fc055147d 0x154192493380aa)) (q (w 0x274602a89d0864b 0x2c8259cc0551671 0x1540054b2180aa 0x4602a80108017) (w 0x304a00ac0550029 0x1545f74c1380aa 0x42602a810897df 0x1c5a5bbc05516ed))) (q (q (w 0x154521471780aa 0x3fe02a80fe9487 0x31a205ac0550169 0x15468f4c6980aa) (w 0x346e02a8d1a9a3f 0x3422685c0551a15 0x1544374d0980aa 0x286e02a8a1a90df)) (q (w 0xa4202ac055039d 0x8140b241cf84ba 0xa46005878e840b 0x1aba6f9c0e10555) (w 0x24fc5344df5862e 0x2d3e1a78b4e9bef 0x37e600580150e9d 0x2c00a80110eb9)))) (q (q (q (w 0x37f62e286289bf7 0x37c26ffc3610869 0x24946a543d987b2 0xa4600882909be3) (w 0x159c28d4e01802a 0x52c1414e0382d2 0x159c2904e05829e 0x2f1c25c4e0782d2)) (q (w 0x1c6a25cc5b708ae 0x320a5e3c00b002a 0xcbc0fa4c83865e 0x9944b386309c13) (w 0x2f0c0c949678b92 0x2f0e2dd82768327 0x382e16f82e90d5d 0x2122706c2f30fad))) (q (q (w 0x2f0c3014e0f818a 0x38462c689d09787 0x35e06b83690869 0x13ea709c5030a25) (w 0x3144254e158272 0x35561978d549c2f 0x334a5d3c5f9174d 0x28544b54e1982da)) (q (w 0x2ada4b5c32b064a 0x9340fa4e1b8272 0xc8c0fa4e1d8492 0x443c74e1f8652) (w 0x2f165e2833a9c43 0x11626eac4cd1ba9 0x136c6bb44598bc6 0x57c13b4e2389a6)))))) (q (q (q (q (q (w 0x445e34e2585d2 0x37e60088df8978f 0x652713c26319e5 0xf4c1cd4e298442) (w 0x139c5b68d631b26 0xa92715c4af0186 0x67c6f94e2d8342 0x361e1a88d869be7)) (q (w 0x38be06d80e10f09 0x38c605c80c30cb1 0x364a719c0d11b0d 0x38d623a839b0186) (w 0x23b449f850317b9 0x38e620184fa9c6f 0x2a040fa4e3b8c86 0x29cc6f54a819c3e))) (q (q (w 0x38fe56e84309c7b 0x204e0a78cf31025 0x378271fc3671c7d 0x33fa6f0cc350ac6) (w 0x98c3cd4cff942a 0x1fdc4e7881c8f37 0x387c5c74e418296 0x98c1408aaf142a)) (q (w 0x38406d887a971f 0x352c49b8b249c87 0x391e6ce88529c8b 0x14fa724ce41171e) (w 0x2fc3f548099012 0x1c74722875c9c97 0x38406d817f0342 0x282c3cd816b0192)))) (q (q (q (w 0x2adc6808e4b139e 0x10542fc8e411c92 0x392605f87e28f37 0x39043cd8849171e) (w 0x35a442a479b895e 0x39045c788531c9b 0x36c05f80169c9f 0x5ac6f98e4b1596)) (q (w 0x98c55782831c3e 0x1e6c7278e41156e 0x214c32888568f37 0x33fa328ce41171e) (w 0x23544b582a50332 0x352a4b5ca8704c6 0x21343ee8923126e 0x33fe2158a16926f))) (q (q (w 0x2e3c328c65110a6 0x18e46344df39c82 0x98c7258aaf15a6 0x1e6c6f98ab7094e) (w 0x39045c7479b9c82 0x5a6f9ce4b171f 0x121400bcb2b01b6 0x5ac2fc8b270e52)) (q (w 0x98c14082dd139e 0x144a727ce411416 0x16dc6b488b91676 0xc4405f80169ca3) (w 0x34047278e510c46 0x23e44e7816b02a6 0x23b450887b5171e 0x282c06488e70e6a))))) (q (q (q (q (w 0xca415240179c82 0x1e6c00b8df2971f 0x24b26f9ce47002f 0x1f745104e478192) (w 0x393c0d08cf69c9f 0x11e451083611c8e 0x38ac2184cf7882a 0x1054508894311ce)) (q (w 0x212467b8e4c9c57 0x5c429879b1be6 0x25ac69388ae802f 0xa94064832b11ae) (w 0xa0450a8199162a 0x25ae131841512fe 0x141c2e880af0689 0xc9459582a50342))) (q (q (w 0x5ac56985f31642 0x25ac72589cf155e 0x19442f9c2631a02 0x2adc720879b002e) (w 0x39043cd80170be6 0x17ce038810c802f 0x208a328c2490049 0x362c0ec479b8c82)) (q (w 0x8dc1f481f5049a 0x173415589070f2a 0x19d2411c2a904d2 0x5a4566496b83ee) (w 0xacc1578852959b 0x1f3200bc017162b 0x15445934b2180b6 0x38c267bc2f3090a)))) (q (q (q (w 0x375c5088d0181ae 0x349e20a86cf0daa 0x239a6c5c25d1ac1 0x14f2652c4af194a) (w 0x123c3c84df38b12 0x13e46ac84031c8f 0x37fc2a04e4d89fa 0x23043b0858911e2)) (q (w 0x7540a987330a26 0x2854124834f082a 0x16fc0bf8281103a 0x349c149829704aa) (w 0x21a418c80d30a9e 0x33dc3f54dff802e 0x393267bc4151bfe 0x13342268dff8c7a))) (q (q (w 0x2354727c42b0272 0x7d45228b489ca3 0x394667b8e509693 0x132425f84950f21) (w 0x18f42078dff09fe 0xe1c27444ff827a 0xe1e3aa80d318f2 0xd3c3d586790e6a)) (q (w 0x22ac23c8869082a 0x319e6338c789ca7 0x394600b8e511ca5 0x23041b384b9145d) (w 0x180c31e85df1916 0x156439a876f0f4e 0x29a452087ab0e5e 0x133426e8415069e))))))))) (q (q (q (q (q (q (q (q (w 0x1fac179848511aa 0x230225cce5119ee 0x19d45218317178a 0xb9c25384a907e6) (w 0x1e9c6be870f09d2 0x1bbc38487550ede 0x1cbc2ab855b0ab2 0xd3c5348a410f56)) (q (w 0xbcc242881d082a 0x23543f584b91156 0x5c4348e5119ee 0x17b42658c2485cf) (w 0x17b626587908973 0x370c32184b91a79 0x12e609c88d3060a 0x12e2387c4cb1c75))) (q (q (w 0x10ac4558e4b092e 0x134c3c844b991a6 0x12bc64088e68f57 0x11ec4b987ea9487) (w 0x129c6414bc588da 0x392c49683051692 0x105431a8c2d178a 0x23545e2c5eb103a)) (q (w 0x21a425c80d31486 0xc1472544b991a6 0x10546f88a68984b 0x5c17384b899ef) (w 0x23542668dc685cf 0x8c44608b050632 0x7540bf8055046a 0x285417d83010492)))) (q (q (q (w 0x392c0b68287103a 0x22ac45b8869082a 0x259a11ac86901a6 0xa0c50a8301065e) (w 0x392c49684a7050e 0x207420a8ca511aa 0x8d4069847902da 0xb9c45b801710d2)) (q (w 0x392c1828286846b 0x12e646988b702da 0x4ca652c57103e9 0xf1c1ae4dc78456) (w 0xb9c11a84b89be3 0xb9e2a88602846b 0x2d2225cc59317e9 0x23c46a14551942a))) (q (q (w 0x10541b3838b0e0e 0x2046408851a9693 0x29cc6c14d438a3a 0x2b9c4be8af29ca3) (w 0x2b9e4a08a6892fb 0x2612579cbdb0525 0x285c11a8bdb8c8a 0xe6a11ac2350856)) (q (w 0x16fc3cb4e539c62 0xc143f347978e62 0x2bc24bec0bf12fa 0x2fc3f28c9b060a) (w 0xdc40c88ae095e3 0x395e4cd8b189cab 0x7d272cc31b11c9 0xa04143826502ce))))) (q (q (q (q (w 0x31e272eca151cb7 0x34c5214e5f86c2 0x153c69382969cc3 0x352a731c0d30632) (w 0x399642687dd15ba 0x399e24784950029 0x39a611a8a8710a5 0x24fc34088f1070d)) (q (w 0x375a1c3c7310e4e 0x395402b87350cb2 0x10544268e651a96 0x153c6938b6701a6) (w 0x2a7c5b44b678632 0x352c72a873d1b0e 0x285a72ac0d3082a 0x8d4429842b1cd2))) (q (q (w 0x2b965728428846b 0x2d225f2cbe50851 0x11341a78cf71956 0x392c09c80d30856) (w 0xc64069882b094e 0x8d415a801710d2 0xdf40238dbe9693 0x10243c8854101ea)) (q (w 0x32ae09c84030b42 0xbc42ac89191b59 0x29a41738ae50e4e 0x97465584f708da) (w 0x349c0bf82930b7e 0x190c46985e11cc6 0x2fc3f581391c9a 0x1054215844d069e)))) (q (q (q (w 0x34c18c882b094e 0xbc42fe85169957 0x28f60c68a3c8a2f 0x21a45a48cab1181) (w 0x22dc11a82b5002e 0x2d2611a82b51156 0x392c46a8e4f1155 0x2d2611a8b49056a)) (q (w 0x1054534892501ad 0x10a43cb8512924b 0x360c4928a728f2f 0x1b3c5e58ae49957) (w 0x30c05c8caa9797 0x34c20a8479125a 0x16dc3d385fe9957 0xd542148ae50e5e))) (q (q (w 0x32ac43443558ab2 0x2d2423c8355002e 0x105411a82b5116e 0x35c028827886ab) (w 0x24ae236892a84f3 0x23541aa8bc511a5 0x21a40698b491486 0xd5600b8235056a)) (q (w 0x2b961b18cbd07b1 0x10242908dbd03ad 0x34f427b85a50b52 0x24343e64b49889a) (w 0x13fe215844d09fe 0x398a486c3631c79 0x37745a488d502fe 0x40443d4b498856)))))) (q (q (q (q (q (w 0x2845c080610216 0x406128807d0146 0x19dc6eb88f11a01 0x1f3402d80eb0cf2) (w 0x1e4420a80d30202 0x2354278848f092a 0x4e46ff8e4d1692 0x10ac2268e4b02da)) (q (w 0x258c0754101894e 0xad408088aa89e3 0x2352080c2b510d2 0x1054080854f09fe) (w 0x22ac4348e4b01a6 0x9e46c34101856a 0x24b425683870852 0x9e605c80d3082a))) (q (q (w 0x34c080847918e6 0x392a080c2b510d2 0x22ac469816d154a 0x235449588d2870f) (w 0x9e227fc0d31486 0x34c20a892d0952 0xe1c61284ff04f3 0x21a41aa810111a6)) (q (w 0x40611a8017056a 0xd5606b836915b9 0x38c41cd8363197d 0xce21c3c41506aa) (w 0x347437687610a2e 0x8bc1cd869115ca 0x10541c380511c62 0x30c05c84750906)))) (q (q (q (w 0x5c42081b5084e 0x13fe080884b0202 0x1e5c0ca81dd02c1 0x1d9c3488697052e) (w 0x1cc4396822f153e 0xd3c67b8a69124a 0x34c05c80c3082a 0x5c4208195836a)) (q (w 0x40442584ff0202 0x145e5ae80ea89ff 0x16c3de813d1911 0x12241d987978a2e) (w 0x1054253845315ca 0x215400b884101a6 0x2fc55b846d1092 0x2bca492c4270202))) (q (q (w 0x24743b08a9f0aae 0x239c4158d1d0e7a 0x2104213892501a6 0x40427f884b002e) (w 0x5c420819508da 0x24da0cac1011096 0x18bc2bc84150b0a 0xc6442b863b099a)) (q (w 0x34c42581950622 0x212442980171082 0x7ec12341958202 0x2a7c19e83390d76) (w 0x31e468e873d0dda 0xe6c35c836315ca 0x16c0288e31045e 0x2e40618427070e))))) (q (q (q (q (w 0x11d424180d3082a 0x2a2c4788e5e870f 0x16c213851689ff 0x13ec1f987450f7a) (w 0x215c31d84cd0272 0x12143ec83870632 0x11b4429884901a6 0x2adc0698796870f)) (q (w 0x2b9424483b30e8b 0x212420a84a708a6 0x21041c3885508da 0x6d408080bf002e) (w 0x32644fc4427884e 0x109c415885712b6 0x212406987f7156e 0x214c1c3885508da))) (q (q (w 0x4040da80171082 0x355c11b8d1e884f 0x17ac55a4797993e 0xc4418c8857123b) (w 0xe1c42a8641084e 0x21240da80171082 0x13fa1c3c10110a6 0x398c5b3872702fe)) (q (w 0x38c2213c4150852 0x14740e58809005e 0x39541cd884d0a0a 0x65421383490696) (w 0x20ac25984b5070e 0x40400b884101a6 0x2cba213c42b046a 0xb1c6c38c7900a2)))) (q (q (q (w 0x4e427d83f30e8a 0x105455b80b9092e 0x20ac25384b3096a 0x190400b884101a6) (w 0x214c424842710aa 0x2a2c3ee44278202 0xa5c63c817f06c2 0x1cc43938a9f11e2)) (q (w 0x352c6f744ff81a6 0x29b433b817f11e2 0x103c3de805b01d6 0x13ec3a2c50901a6) (w 0x352a415c8570c76 0x21343ee857918c2 0x171428085050c52 0x162c7338e20924b))) (q (q (w 0x14740e8816f0b66 0x1d14415848f092a 0x13fc31d84290692 0x215c20a8139099a) (w 0x105455b84cd124a 0x214c42b863b01a6 0x5c4208235084e 0xe1c0ca81011092)) (q (w 0xd247038b3483a3 0x35c6ad8d6e846b 0x1c9c39788f10f4e 0x109c11a8428884f) (w 0x1fdc20a80b90186 0x133418b8313070e 0x17ac42a81950bbe 0x2124188863b156a))))))) (q (q (q (q (q (q (w 0x21040e8831910ae 0x6560808853002e 0x21520e8c4b91671 0x290c42b8479126a) (w 0x5c42080d3032a 0x112c13c810110a6 0x2104215819509ba 0x2ce200bc101002e)) (q (w 0x1254723410196ae 0x8d626d87aa832b 0xa4213cc45b0939 0x37ca148c48f1cce) (w 0x17bc1c3c1f500aa 0x365414944278b8a 0x1cf439c8a9f0ee6 0x124c70044b99a96))) (q (q (w 0x26e451744ff891a 0x1d1625a8363061e 0x15023d5c0c5002d 0x684411482b8af2) (w 0x24ae0d08808924b 0x286a2aac5550f61 0x2a1458c49379c3e 0x10be217852e92b7)) (q (w 0x258e06d80e10e7d 0x26e624184750ce9 0xd7250dca710abd 0xca41564a2f8812) (w 0x24ae070892a94e3 0x752542cc5310d9 0x35e2552c14b029a 0x20aa56ec37106da)))) (q (q (q (w 0x325c473482b86c2 0x2bce1898df495cb 0x33a258cc57112a5 0xbfe17f89f91c3a) (w 0xbfc6148e1d19c9 0x37cc0fa42ff8ac6 0x387c15685cd04d2 0x24961598924965f)) (q (w 0x2d263f889f917dd 0x2d5e49f88ed17c9 0xd725aecbd71899 0xf7c27d4b67800a) (w 0x2b9c27043e787ce 0x73e47a81ce95cf 0x17ac31583ed14a5 0x212c5468d30978b))) (q (q (w 0x2f96402894497af 0x30961b0817f1515 0xe6a630c5791899 0x2c6459c4c898966) (w 0x294e529832f13a2 0x45258ccac503e9 0x161c2d94c978232 0x32ae2c385aa993f)) (q (w 0x1e4203fc07f03e9 0x11429f4cbd88b6 0x1a843b9838499cb 0x2c621c2c15b0da6) (w 0x301a58cc2ad034e 0x24fc4768a6908da 0x9442da4c07869e 0x15a42da4d0187e6))))) (q (q (q (q (w 0x34c624886149a4f 0x34f62c2858710e1 0x7d258cce1f1631 0x30ac30c8d958ad6) (w 0x18546d6c5c50bde 0x2a0e1258a829b7f 0x150459780e106f9 0x27e409c81a70e1e)) (q (w 0x3d40398790965f 0x16b2039c111022e 0x375e2c48df30452 0xc641c2c3851b21) (w 0x37762c785aa9b23 0xc942c58cbd0c59 0x18542b585691a36 0x18d42f5881d12a6))) (q (q (w 0x146c10485b4997b 0x82428d4def9a22 0x5fc4154df59a22 0x187c18a8ad89057) (w 0x10ac5144dff8c46 0x388626e8e1d8c7e 0x7d2193c3271c11 0x17142f78e099856)) (q (w 0xc1c2c48b2e9c7b 0x36b43cd4b2f93f2 0x1fdc31f8ab7092e 0x11b44c38ad68f37) (w 0x21343ee8bd70a06 0x212c546863f0f36 0x32ac27f479b80be 0x2ada27fc60f09da)))) (q (q (q (w 0x10ac2ea84ff165e 0x31da27fc7f70c7e 0x261e06884b51c62 0x2f5c2818e3f15ae) (w 0x13fc42687dd1cca 0xa2402f8ba70f36 0x212c4248a8d082a 0x13fc15b8a8689ff)) (q (w 0x13fe71080c51092 0x146428d8d3315d1 0x158c31f8af90b8a 0x28a424b8ab68f37) (w 0x2e9e68a863f0856 0x13fa5ebce1f0265 0x214a27fc469174e 0x2d7227fc4ff018a))) (q (q (w 0x9da5aec5c50bbe 0x210e16e85571086 0x32925d3c22f1c15 0x134c5e34c778bde) (w 0x185463b8618994b 0x177c4b64c7793f2 0x32ae0d38a7092db 0x2b9439a85bf16ad)) (q (w 0x2b961a7841511ce 0x10925abc49718ed 0xb6c058c0b108ce 0x3532233c269141a) (w 0xabc7134c77899e 0x303e31b8c0e855f 0x304a5ddc6431775 0x7fc5d64c1389b2)))))) (q (q (q (q (q (w 0x35367028e5c975b 0x282a3bdc77b1cb5 0x63c6a04dad9c0a 0x1b5e5ea86d69a83) (w 0x31ba4b3c14f12cd 0x2aec62c4c6f8356 0x2a462538a909c43 0x1222713c4cd14a5)) (q (w 0x213c00b448988a6 0x18642f78d949c7f 0x14822f7c9f90c2a 0x233c3d54d9586ba) (w 0x39362e482ac9c8f 0x185a2f6c4c10bd9 0x119c0fa4e4f8b8a 0x34944e88e3d1c3e))) (q (q (w 0x230413185051956 0x10ac21988d90192 0x2a0272ac81d082a 0x2742585ce1f1616) (w 0x102469985ab0b12 0x313c28c817506ba 0x34ce2b186430a0a 0x346a72dc99b0a5d)) (q (w 0x18d440e8cbd1c22 0x2e0c4a94c2d985a 0x267e4cf86769707 0x10ca65ec58f03e9) (w 0x38dc5088add0966 0x2b8414b86cf0daa 0x16fc5284ae18312 0x13c2633c0d318ce)))) (q (q (q (w 0x112c56844f180b2 0x384623689e69a37 0x8f412082bd0dc9 0x6fa15ec33d0672) (w 0x29946184e37984e 0x1cf42368681022e 0x27da532c433125a 0x3a40688a7314ee)) (q (w 0x231c45b8b3d14ca 0xfd42374a659076 0x3ac27384e31b26 0x1cf447886810ea6) (w 0x21a4532805f1caa 0xaf418c83150636 0x1a8c3da83051746 0x2e471588530dea))) (q (q (w 0x392c06180c5017e 0x20ec46384150bf2 0x387445588d5095e 0x10ac2258b5a857b) (w 0x1f5605f87d494cb 0x2d0259eca650579 0x84c14342fd85fa 0x38144e881f512a6)) (q (w 0x294e3198a5292a7 0xbf45e2832f12a5 0x25ec69682b90f22 0x392c1828635185a) (w 0xaf659e82bd09fe 0x254e282859117e9 0x25f6458834f12f9 0x5fc4be8e4515e1))))) (q (q (q (q (w 0x7d470f8af5054a 0x282c17e8aaf0192 0x105415882631c82 0x13fc13882bd0c82) (w 0xc1469489cc85fb 0x2bc6320897d892e 0x13fc57882fd15a9 0x155c5e542fd857a)) (q (w 0x18543098c0708da 0x92c3dc4b3d869e 0x145c1f983fb0b66 0x281459e89d10b12) (w 0x105457284b50966 0x1fa406983190c82 0x9744fb4ae5869e 0xa5c1498a770302))) (q (q (w 0x375a5a0c6cf0d3a 0x2d0460389d10c16 0xd545398ae50b8a 0x17c3f487e5069e) (w 0x30c05f80b901a6 0x1f5418c8641082a 0x2fc3eb435595e2 0xd5657883550c17)) (q (w 0x1fa43f28ae10fcd 0x30c05f80b901a6 0xc643058355082a 0xaf457882fd15a6) (w 0x311456a42fd89fe 0x272414b4355998e 0x2b960c48b0495c3 0x34c5728d330fcd)))) (q (q (q (w 0xc643ea8415017e 0xd546638ad30c16 0xbf617e84ff057a 0x326418889d11679) (w 0x1f942f58641156a 0x1f5420a80bf01a6 0x2d456a85eb1936 0x2d62f58c9b0faa)) (q (w 0x17ac64d87d51c4d 0x13fc17e8641016a 0x190c4be40b5857a 0x392c27f82bd05fb) (w 0x371c4ff4355816a 0x20c721813289ff 0xae409c8e1f0bda 0x5d42b782810f22))) (q (q (w 0x34b44e686190b92 0x214c0f4830512e6 0x392c062849716ae 0xd5405a881d057a) (w 0x1bb2041c2bd0c86 0x20a05ac33d1a3a 0x1f9a15cc0c51c7e 0x19042eb42bd817e)) (q (w 0x20c15c82b51c3a 0x231c3d580828573 0xf041ae40838572 0xd562e682a68573) (w 0x25ce2828d13189d 0x15e415683110c49 0x32429f85410b9a 0x24644f2843306c2)))))))) (q (q (q (q (q (q (q (w 0x7d24bec4af11e2 0x2092572c9d116f6 0x1e360a681510f1a 0x2c62578c5c50c29) (w 0x2eb2582c6130ad6 0x2cbc6df4b1985be 0x2cbe44187df092e 0xce259ecbe70dad)) (q (w 0xc40cb4b419b46 0x2dee2c485b296af 0x2e8e0a7814d0551 0x341a5d6c069022d) (w 0x208a5e2c48d0926 0x68429182b31026 0x94109817c9027 0x8ac0fa417d83aa))) (q (q (w 0x24642bc894c9047 0xd843a9854111e2 0x2f2e257853709ce 0x15e42a089071535) (w 0x16e4475861f0622 0x246447884af12fa 0x25f624b87de920f 0x2a6e1a383430f29)) (q (w 0x17bc128840f16f5 0xbbc3574b7b8c86 0x173415242e185c2 0xd842bc83110a86) (w 0x10cc21b894d11d6 0x1e4a177c8f11232 0x9d40e3479382b6 0x2fd60d385ee84eb)))) (q (q (q (w 0x2fd2603c1a1120d 0x20c4464bf5829a 0x1ff41ed8c0a985b 0xaaa605c437129a) (w 0xda44774c31808e 0xc6c3c14c4580a2 0x50420d8d5f131e 0x1a523c1c4af07ea)) (q (w 0x3446e446958c96 0x31160688c449933 0x2534219822711d5 0x34c690494d9816) (w 0x326e33f80ea9817 0x19fc35086f504e9 0x139a13ac0eb0cfa 0x29744a18a990f06))) (q (q (w 0x2cba689c4af17aa 0x2cbe04188030856 0xa6c14f89f91609 0x24644838b5d034e) (w 0x12bc616863f159e 0x162416e89a6920f 0xfcc23685ef1b7e 0x1bb43a984e709c6)) (q (w 0x18fc59784af120e 0x20c42d88030fbe 0x2662483c0bd185a 0xc646618c811392) (w 0x24644a64999895e 0x19fc664494d91e2 0x330c5bd86d50f82 0x25f44018289056e))))) (q (q (q (q (w 0x341a4d3c7df1106 0x26644d34b059a62 0x2f46168083159e 0x5e2483c90701a6) (w 0xc54613494d929a 0x21124d3c33f0672 0x241e4838b2f8106 0x355a5aec0f70029)) (q (w 0x2c125bdc59109b6 0x268c5bd89f9051e 0x1f7c31985eb1006 0x2f448380831122) (w 0x241e597828f985a 0x268e01580270139 0x2c16259841b0865 0x23ac312876d0861))) (q (q (w 0x23ae3588c1e8edb 0x355a4a4c9490f31 0x17044f24b7b8b16 0x9ec4788799183f) (w 0x34aa690c76b0ec2 0xa94153817f0192 0x34ae2e28af89a53 0x9546bf88430c29)) (q (w 0x193a421c2ad1c9a 0x3aa698cb250cca 0x15cc1c84d338cf2 0xa542de8e5a8ae7) (w 0x294663385c114a2 0x2c92633c4bf1915 0xd4c2894d578312 0x2bbc5924d5f82ba)))) (q (q (q (w 0xd9c478898b086e 0x35fe12e8d6e95df 0xd9c528c0d314a1 0x17146624dbf8312) (w 0x30d456789651a2a 0xeb41a24cc58ac6 0x23c41b08da4875b 0x5fc33b854111ea)) (q (w 0x371e0698a6d01d6 0x1e5a572cd4715c9 0x30842b48d07097e 0x200c2f58c0f178a) (w 0x308612881d88f2f 0x360a6a3c20d0649 0x8f419e4dc987f2 0x2b22702c3171baf))) (q (q (w 0x2e141704e1d8a06 0x2e1618d8dd685c3 0x7d26ebc3671511 0x35b42454e278496) (w 0x23c440084e69adb 0x1cdc4f248019232 0x27965f383d30f62 0x89e30f82270b01)) (q (w 0x14bc3c481850b05 0x107421686590a56 0x35606a8db69c7f 0x22f26dbc03114e5) (w 0x2dfa720c5491a8a 0x351459286d9044a 0x17142a142259c82 0x30405b86588a87)))))) (q (q (q (q (q (w 0x16f4216852a96ff 0x14ae060822e885b 0x188243fc87f0b65 0x3841564e418afa) (w 0x2df602b8b7c9c8b 0x15126a4c41d1a91 0x39122a2c3671a76 0x34c4cc4e458356)) (q (w 0x23c44c585449333 0x14402b87531cab 0x396e1b389c309ce 0x1ace12386530d65) (w 0xce419e8b1918e1 0x56c44d86ed0ec2 0x270c1fc8d31030a 0x158258cc05f06ce))) (q (q (w 0x3ac120867911da 0x11cc50f427584ea 0x2ec6c9839b0836 0x24646af87828177) (w 0xac46d6447391e2 0x10b44cd82928ac3 0x320461c442d8b82 0xb1625780d3058a)) (q (w 0x246419c896d12ad 0xc643af87530dee 0x2d5c17486548f07 0x71c50c833f062a) (w 0x2e14352815b067a 0x179c5ce46558dee 0x96434145e78dae 0x9661208c271b46)))) (q (q (q (w 0x1bdc48c8b850bcd 0x1d7c3a9834d06c6 0x12bc27389bf1386 0x20fc18c88288bcf) (w 0x25b62248cae92af 0x22224cdc0e51635 0x2c6e4278a19818a 0x18825abc6cd109d)) (q (w 0x161c5964c3992b2 0x39761bf8446995f 0x231c40b82b11415 0x2ed240bc89901ca) (w 0x15240ad8923131a 0x219440b8b1a931b 0x6060c08186902f 0x10c20c3c3bb0abd))) (q (q (w 0xeee5bc83d50b7a 0x161c21e8abb06f9 0x282e29e853f0552 0xc7e18f818f12b5) (w 0x14f429d80490359 0x2c6e05f87e092b7 0x211a198c2370661 0x1f025dac8450106)) (q (w 0x86c0e34e5f80b6 0x398e0ad805f0c9e 0x3442732c34f17a5 0x712733c51b0422) (w 0x20c6834e6993aa 0x172c21f4e6b985e 0x237602f88dc9cdb 0x14ea1c0c43d0701))))) (q (q (q (q (w 0xd02737c59106ea 0x3aa738c0e701be 0xdc4528401b8036 0xbc44334e738322) (w 0xb8c6b048678482 0x2242734e7585e2 0x347433b875301d6 0x36dc0754e7781a6)) (q (w 0x1a045b482970036 0xe6c380875f153e 0x27dc3588e77095a 0xcf417882e3047e) (w 0x36de0698c730672 0x3ac38080311af1 0x2da414b84ad0036 0x23d468e867b1286))) (q (q (w 0x36dc37686f10dea 0x27da380c0d318e6 0x75a6bccc75173e 0x36de0b7851d004e) (w 0x39de6f380491199 0x214273cc4710735 0x214647c8aa7173e 0x10fa018c0311add)) (q (w 0xd1421f4e7b8b9e 0x4ec4ae4e7d8686 0x39fe23c871e92bb 0x2174740c08310b5) (w 0x246468988909d07 0x1b043648c9511e2 0x126424887991a0e 0x324156884304aa)))) (q (q (q (w 0x8bc3bf8e0b04ea 0x1f7c05b80c10cb2 0x359c0bf818b030a 0x56c02f8d31017a) (w 0x221428185f91112 0x318458b4275910e 0x318651a87de9087 0x29dc3cc8d5f04b5)) (q (w 0x140c34d86c10ec2 0xf740608e3e9a27 0x262c53084371a96 0x34c40c58d1311e2) (w 0xbb467c882d00be 0xd9c281861b1112 0x221431d8797111e 0x352c22a82248f2f))) (q (q (w 0x23b4478898b0dc6 0x15cc33c867707aa 0x140c29188ef01d6 0x320c62d445586ce) (w 0xac467c832d099a 0x18ec3cb884504c6 0x17c69847978a46 0x211415382b3105a)) (q (w 0x393456585c902fe 0x1e5c064832d156a 0x2f7a3cbc63b110a 0x221c31d832d099a) (w 0x11ca3cbca650f2e 0xfe42818d131a42 0x17c47780cd1386 0x223a239c4af06ce))))))) (q (q (q (q (q (q (w 0x211423982ed04ea 0x17c47780c91596 0x148c25788851112 0x34c43cb889106ce) (w 0x3244428acb108a 0xd9c02f84af11de 0x1e5c448881f105a 0x9d621584dd0896)) (q (w 0x840018d051631 0x1bb43838dd70176 0x34413a83111136 0x23bc1fa83f9019a) (w 0x207c416805f1386 0x137422584af1112 0x22441b388850856 0x96432a40218f2e))) (q (q (w 0xfd436b86dd0f6e 0x17c0ad88670bce 0x11c448082891112 0x12bc2f082ed13b6) (w 0x221c1388907111e 0x9d615885da8177 0x207c41680bb108a 0x10ac26e844b1122)) (q (w 0x863cb88850042 0x2f442282b1150d 0xa940d387168177 0x11ce40182630562) (w 0x13ec2bc84a7162d 0x19743e0840f0b56 0x2c9c2ab846d0272 0x23e448c86f30f26)))) (q (q (q (w 0x1a6c350897911da 0x1e4a2f3c2ed0d3a 0x1ea43d1827b0eca 0x103c2da85570d9a) (w 0x71c11d82450f82 0xbb42f0815b0bce 0x2114483888f0c8a 0x25a4637871e8bcf)) (q (w 0x2bd470f8a1511be 0x179c13182b108e6 0x224440180bb0fbe 0x84441805f0f2e) (w 0x291c1cd40bb910a 0x35141a686590af6 0x262c4fd8d5f1a76 0x1a7434d88ed11e2))) (q (q (w 0x34ec5d344738a06 0x9ec47887990bcf 0xd4c3b5876104b6 0xd9c2818ad718e2) (w 0x34c40c2818b02b6 0x357c2f3465580be 0x262c4768a111a26 0x15e46a2876f0eea)) (q (w 0x103c32a85570b62 0x71c11d82450f82 0x614322847314ee 0x22240ad8d310316) (w 0x36b2239c50300be 0x195607585e78192 0x1bd46a2861d0671 0x19dc33f898b15de))))) (q (q (q (q (w 0xac459f82dd0caa 0x221c239884504c6 0x2244442805f0176 0x2ee01088830f2e) (w 0x20b40108d9d1105 0x93470f40218176 0x29745be40bb804a 0x35d2239c1930eea)) (q (w 0x20ba3bac39d0782 0x319441347938072 0x14fa3cbc845151a 0x380244dc14d02a2) (w 0x313a483c4d5099e 0x102c66b49fb8ac6 0x53400788088817 0xef43a1480982a2))) (q (q (w 0x1aae35584b68e87 0xe2e5bc83650715 0x29862f5863515f1 0xfbe1f583ef1411) (w 0x4ca504c37f18ed 0x162c72e43ef87de 0x2996316862f0b8e 0x26a255ac3df06fd)) (q (w 0x30320a8c1510296 0x340c3fb49a9863a 0x52c0a780c50faa 0x1f561888d04829f) (w 0x39924bbc9770525 0x33ba577c7a30eca 0xf9c1be4af981ca 0x2c660728b0a87cf)))) (q (q (q (w 0x2bca5bcc449087d 0x95c6514ba785e2 0x3036062871e97bf 0x2da414980511afd) (w 0x19ec4e380eb0036 0x2e4061822e938f 0x31be035810c98b7 0x32ca634c4cd18d1)) (q (w 0x2bcc19e4ca3897a 0x172c6264cb3984e 0x192e05b864a99af 0x1a2e2818dbb0d15) (w 0x1e625e1c8f91785 0x3ee4bc88f901f6 0x235a5e1c9791785 0x344e0418d0388f2))) (q (q (w 0x18262e486090501 0x310e49f88ed1885 0x297463c8b7d0a89 0x1d843b488f11316) (w 0x176a2a2c3670a06 0x14472a4d21856a 0x274c4c44d4580ae 0x177c51a4d758de2)) (q (w 0x12b41b188ee9aff 0x36ee1ba8cae9b3b 0xf8a71fcdbf1189 0xf8e0f482090426) (w 0x1a0a72ac5650a31 0xfd429b4e5d85da 0x267c0754e85895a 0x14c24cfc0510322)))))) (q (q (q (q (w 0x25dc2de8773043e 0x2d5418b82990da6 0x2f0214cc0d3031e 0xcc075453180be) (w 0x33944a2497780a2 0x27c09080a49783 0x29610e81e6813f 0x43e08782cd022d)) (q (w 0x33b2090c3b106b1 0x191427a42cd897a 0x14e459644bd8806 0x18f45e845398a0a) (w 0x11242e3899a97a3 0x17fa0f9c63b03e6 0xbc532499b9bb2 0xadc144832d0ce6))) (q (q (w 0x10ac62986391306 0x33960da84d90192 0x17845c28a1b0bfd 0x2e7c4278ce510ae) (w 0x21ca672c47918ea 0x2e2c1c783f5006a 0x2e4672834f14d2 0x214c225805f13d6)) (q (w 0x30c37b8681137a 0x1374427875f0eae 0x339647c893f08f2 0x3a1e5c289e90d5d) (w 0x12861ce83a70941 0x3802338c4af0ce1 0xf8622d83e10786 0x211222dc8dd09cd)))) (q (q (q (w 0x23d453e48dd802e 0x29f61b0869b088a 0x175a744c32d1081 0x8dc0fa4e8b856e) (w 0x21545e48bb49d1b 0x241c5bd8e009793 0x347c53584990922 0x18cc2f587f71792)) (q (w 0x2dee42a8bb5108a 0x1da25e4c4911c01 0x2dec5b74e8f9286 0x2dbe42a8633176a) (w 0x2102597cb2f10a9 0x215c42a83191ad2 0x101c7004b7b96de 0x2d7a748c5b3078a))) (q (q (w 0x38040368e93881a 0x27fa74ac1370b1e 0x3a542cc84d700fa 0x3a5e12881371d22) (w 0x380417f8a8d10e9 0xbfe3fb846d0932 0x361c4258557140d 0xb74067879b0c32)) (q (w 0x12c419c8b6901d6 0x1e0c37b8a9f0d02 0x213c274875f0eaa 0x2dbc42b884516c6) (w 0xffc02d88550c7e 0xf07 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3099287206958198734852),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(13,18790662149),(16,1121521663822454868),(18,828759099802173573),(20,98967322140813),(24,262460819450183665008215400452),(28,1026920227353051177),(42,1040433780048076967),(57,74961518311344329976971421),(59,5517483923390293037753372413853702),(63,837764099563708551),(65,16979255381),(66,113260906021007),(72,1121523314164293729),(79,8228184702363708260488),(82,38085074311363111414013996),(84,155035032059931),(85,1270064574820999191),(88,14363025563),(90,423386197889835056),(93,57732997112669319889961093),(99,25703202876),(106,1787976884513071108),(107,1540278906819895303),(108,31133566412661804285370376),(123,9224371956933029240979),(125,126035128835757662777286697),(127,9445881514500113580177),(128,1153061707238965410),(130,8191349768708831756430),(132,547235391754325861582085693575),(135,76170444013856571874582668),(137,66498484090639526938230929),(141,1004423675800428684),(142,7674638251220450508936),(144,11953940565911451246596),(160,846783026873813153361980653572),(161,968389378672681031),(162,960756323050454903268911308844),(163,14093884498193632993367),(164,1400689311288770615),(167,16979877973),(168,15369609379),(176,10773132750418941878276),(177,6247229764068414440926157362839558),(178,10773348927599370608644),(187,810742502202318980),(188,27649032200),(189,8412544059460740776068),(190,71637267356225689452093606),(192,262460819782225059435908317188),(193,1148536114828992690),(195,1639370194458026028),(201,886453927976544622506294968343),(202,1117016417478754461),(203,10847144912193109417990),(214,819750800968704134),(215,4686036005155699957847),(216,1035923583082487942),(217,1035927981531652230),(220,886464203846024866999950450725),(221,15053002578593220976646),(222,180326417072145),(228,391847256468676661),(231,15237452002731508555814),(232,633902378322634137839231926434),(233,846776247694729353),(239,1139547608681193629),(241,138550545711189),(243,38085074311363111413989420),(246,1711436585126027349),(248,572017632325853239),(249,1148554809278390455),(250,102266259734690),(256,1603336999258267693),(258,10773389486384832880644),(262,140753461969069),(274,7261672128610333088752618955194444),(275,945896811412547758550583722047),(278,4564057206446336809721012212007047),(279,222652312633348),(282,140204377366732),(300,1000293939048340015339203272740),(301,262474420123940274566078980100),(304,17531416866987303042596868),(311,837769598330101906),(313,15385134050509878370341),(314,136903694672053),(316,1008928926910218396),(317,3547445),(326,124826092322162294569361431),(327,1139537711398051893),(328,68010231742057156204273716),(332,3800421130838347235375),(336,3186971),(337,105014636109975),(343,1040432131384615062),(348,14027366532),(350,126454307012693),(351,1396149423549374502),(353,262462330902642123870004674578),(354,572013784035156023),(355,32039855025580842439712786),(356,130870721258093759498174490),(358,1013430327178879126),(363,124258908332187),(364,176478126571537),(368,477415098693165062),(370,1387177408666705956),(371,37783433323425292444385340),(373,562984041973194790),(375,8377207150223629689048501349703702),(379,37783433305389451108974621),(382,9335079445719279796381),(383,2854839787891589146402990978451953852803874824),(388,140203706269883),(389,138551150149788),(390,9297996783847522844828),(391,1720444885033271351),(399,38387896273771052065546287),(400,1040455773166313607),(402,1148522920622260386),(403,140200551743650),(408,1144045709810942134),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(426,1022421581367271574),(427,13134536697925339521029),(430,13691822212),(431,15302434948),(446,117661570228358),(447,126457663250566),(448,1035947224662728838),(450,3800484176835083935785),(451,8523413677835724071074),(452,100067638419510),(453,13209345994085242626116),(460,22542538801174),(461,1837526928123871308),(463,923326993851793540),(465,1531274456680013892),(466,932334193106534532),(468,3984951637365066612804),(469,986377388634980484),(470,65894242622850078675615876),(475,122609975935060),(477,108211478892374324280942662),(479,126034501605920164077404172),(482,140753461944496),(492,180326282944580),(496,1004424226965717044),(497,1153061158020030629),(499,77379554481079015601078406),(503,77077212323189069018562710),(517,8302034751047588880529),(530,119861130453138),(531,9335183031808640229538),(534,272377941987911969985345806358),(535,108202661326193491427246103),(554,38085775467805539186163720),(556,126035128804232467466305562),(557,436900846270488598),(563,75566202618110426616389815),(564,98967321485352),(567,15053020599040051159118),(569,5963283469650676715366618245554181),(575,1585447395251576900),(580,307041169819196851097472434204),(591,138553499295900),(592,1135030266232430748),(594,193520556818449),(604,33249260460539738191224854),(606,9187491980684071469263),(632,279249567927681041),(639,76774980719650129333895310),(643,15436906723),(645,279249567927812104),(651,43985028694024),(661,222654661541894),(664,1333122118241820708),(667,3579091736498750930966),(668,1121527164602982526),(673,1130534363857469606),(674,107900429884796234633641990),(679,572025878461734967),(680,9408654724793481052317),(681,37783433354955438108090450),(682,1724939137335443543),(687,1639370194458083372),(688,136901480063126),(697,43985162911752),(698,7674624745369370738828),(699,9445868003702573760684),(704,1648378493358686254),(705,1648386740299874350),(716,1144045712428351662),(737,1927607717301207090),(755,101167352160279),(758,136354543165644),(759,9445872497402972487837),(761,6936754982421794078853),(763,1144052860663316666),(770,114852565098902885036040252),(772,1157564209300963509),(773,92369446412328),(787,9482775003198496850098),(803,213856219611140),(804,130307497435268),(805,216057591676932),(806,9371909852130196578344),(807,10920927384338228887560),(808,828758550046359685),(809,1751958533056086060),(810,1261109063015899144),(811,1148536114828992693),(812,224851335888900),(813,945855437886111891),(814,175925887311889),(815,9297861642867715055701),(816,3468379737510635552785),(817,193520556802065),(818,2941225),(821,3547409),(822,216195324652470280),(823,1711471770773463132),(824,4686035998008136097852),(825,3173083187703512612868),(826,32039854985043497118449708),(829,3449113),(831,3514649),(832,3547417),(833,279256165802983460),(835,3318043),(836,3350811),(837,1612464595372122159),(839,3252517),(841,3350821),(842,6003845798770920023015486570676228),(844,3350823),(847,436899745416683537),(848,3481897),(850,3547433),(851,1373656166504710220),(852,124826092160020613624643610),(853,32040076422541273759072332),(854,126035017979635242799349786),(855,1819512527466643500),(856,1842030525603495980),(857,32038674262801896899411984),(859,121332028120386467543837097988),(861,1396146124343336982),(862,126941712344346214680379418),(863,1751958535203831884),(865,38085074455495893823635532),(866,1400667318371532822),(869,3394583760616229994504),(870,1711436586065690677),(872,1711498158918287452),(875,115457101795687044351639596),(876,1769972933713313868),(877,1806001730732277836),(878,1824016129241759820),(879,9445881514501657575622),(880,572017632124321840),(881,1603350193599430733),(882,307041168527758110209454997532),(884,1585335794821480533),(885,828762948495523990),(891,3547457),(892,3252551),(893,3318085),(895,995348849332092936),(896,37782843009597784906457105),(897,99517749035069),(901,8449437548707872874653),(902,3481929),(903,1139534415548506272),(905,1878068121400131634),(906,436900845464985608),(907,6789217068525882196125),(908,80273342496875),(909,756685010740740136),(910,1026900988382969956),(911,80273342496852),(912,32040076400018327283007504),(916,9298019301845659697308),(917,828762948495548566),(919,3514709),(921,3800484190580992409622),(923,3449175),(925,1544804499565822014),(927,1134987379439861884),(928,1143994578694602878),(929,269902968640626434002379194396),(930,4686035992510108131383),(932,76771438557433324471173196),(934,963850593599782998),(935,819735405523927094),(941,14093884498192760496183),(942,1035908187637710950),(945,141303955308668),(946,3449189),(947,3481957),(950,7748727289405614060789395989651518),(952,3449191),(953,3481959),(954,76775497444672370961154222),(957,846777897163538601),(961,41376683944614204333851931168532234257),(962,1008886589873487968),(965,8781474434586324025489),(966,15503483006),(967,810728206269186100),(968,136354073264332),(969,8412679167448890220630),(970,1040455772025577641),(971,12102091032035827777588),(972,11363649245956354228265),(973,139104932896956),(975,175930249445405),(976,1153052361860325581),(978,9297978721614351212598),(981,92915846799445),(982,7220787912409933663545093641322532),(997,1842030525804879918),(1001,136351858475049),(1002,175934679261237),(1006,1035926876180766772),(1015,564557484106178380711456907418),(1016,127006881996969),(1018,1121519466880360617),(1020,999917328870719511),(1022,14648255077280829849604),(1023,1144039658134085701),(1024,124834577955048839111696463),(1026,131406002446470),(1028,15503900835),(1030,4685743240939995267094),(1032,1031448572703572100),(1033,9187518997881305768086),(1034,619042261483807790925434208406),(1035,7181353014),(1036,98966516506685),(1037,140204444541154),(1039,136903694672041),(1041,860289795288826018),(1045,127001042673703),(1052,4685936895723636596744),(1057,945861454169715186086032711774),(1064,69288544843960293277062473295256387630),(1068,1720444882952609847),(1075,562974695184695304),(1079,76473265944715673285705885),(1080,1144034165945630846),(1081,32039670540121858879045636),(1082,436899746759081992),(1083,1603372183831986244),(1084,7221379674953011468425913254453316),(1085,136349240836228),(1086,1032498819066746063026261762116),(1087,12987660880249826844766),(1093,126457663250575),(1101,15503769763),(1108,881501563282706316697627066372),(1114,37782842978067640652111918),(1119,32039854985043496782577668),(1124,210015244632123),(1126,140203236565158),(1128,1396149973305188390),(1132,1540287703718486098),(1133,29319845542759644696551432),(1134,810740848773488692),(1135,828761848849604741),(1136,855785096552554646),(1137,846777897163497605),(1138,1720444885033271358),(1139,1540282755446382614),(1140,114860497212369227316109380),(1141,33551602663459632861003820),(1142,3416421),(1143,423386198426435592),(1144,3383639),(1145,2810185),(1146,3383607),(1147,2547993),(1148,3416445),(1149,4612172460519632535612),(1150,1589839396126687324),(1151,4686036004055785652309),(1152,4612235513113774637133),(1153,923346238124040346),(1154,563009333223718960),(1155,9408843898519966613556),(1156,563017030878871612),(1157,1265563178176782358),(1158,2535563671855522725965640996274180),(1159,1860056471401062422),(1160,12655038443398636167190),(1161,1013432525396541492),(1162,1540282755446104086),(1163,1148557009912430812),(1164,3383679),(1165,3137917),(1166,1153061709319774398),(1167,1067452076055625780),(1168,130300450209876),(1169,1612349146651205702),(1170,75264155630643656852258966),(1171,25568968752),(1172,140754199961781),(1173,8523413693229625057431),(1174,3579091739247999860758),(1175,3137889),(1176,210562987049040),(1177,9445881510652762488994),(1178,140204713124056),(1179,9187302802008508219542),(1180,1148519072331514006),(1181,13135613059886018633764),(1182,1148519072331612310),(1183,3416405),(1184,2892117),(1185,3514721),(1186,8523413684433464918150),(1187,17046683701),(1188,30527664611779644701933609),(1189,3449173),(1190,38387158331941708250546180),(1191,2924825),(1192,169881056804944),(1193,1148554809681158351),(1194,14093884496543895789647),(1195,1144014372185038888),(1196,3137857),(1197,8781690634856698331304),(1198,1153045214162247825),(1199,170159296342097310289177305547835472912388),(1200,1071983720276615343),(1201,1135007721545826428),(1202,1153060608197492924),(1203,9408839381174900383916),(1204,103366442524819),(1205,52289952813443190748561454),(1206,140204444491991),(1207,17047126142),(1208,228704928890960),(1209,8707903660211597377704),(1210,1013428677844189207),(1211,18790801415),(1212,3416373),(1213,1153060606586618013),(1214,1139534415614607388),(1215,1139511873076895901),(1216,25703202864),(1217,1148554809681100897),(1218,140754199945385),(1219,38387416590865642709229591),(1220,162730942472228),(1221,3383655),(1222,3948067158065498464297),(1223,1720444883154198590),(1224,1153060608801546448),(1225,20871036936),(1226,9445872513899069612189),(1227,8191340745016902598798),(1228,572010484828921909),(1229,114861382656092462492909644),(1230,1531292599561445461),(1231,463901001544548359),(1232,37783433323425291303231529),(1233,7674732831760427630725),(1234,833265998501306502),(1235,14906410433264178659369),(1236,1720444884026351671),(1237,38388006873147058443141158),(1238,1396185707164614694),(1239,571990141716283430),(1240,572025878327312444),(1241,2629929),(1242,1017933926403367090),(1243,33551602663466231273193518),(1244,309517049787042102961060036652),(1245,1724930340168548422),(1246,3449161),(1247,436900846270709768),(1248,436899746759098376),(1249,436900846270726152),(1250,1153061709319880926),(1251,127243353503436763616870422),(1252,3137847),(1253,38387896201690914952200230),(1254,9445872497403912167588),(1255,136901480063140),(1256,1139514621721690274),(1257,3449129),(1258,262474420308376188456381071364),(1259,120411020517526),(1260,2793753),(1261,4612235510914550038588),(1262,4612235510914415722556),(1263,1855551774141546556),(1264,1387141674270367780),(1265,101167352160420),(1266,871548175553122928988525305935),(1267,3726656681889508229128),(1268,14942434715138039472204),(1269,18790817814),(1270,139102919516317),(1271,175930383720496),(1272,101167217918013),(1273,108210298332287599078989862),(1274,1396149973036736550),(1275,1783483730447679532),(1276,1139514621251829917),(1277,139103724937380),(1278,4686022487209388245054),(1279,76774980719648480066453646),(1280,77682671420237203461447816),(1281,14021128846212858519629),(1282,1783483732595425356),(1283,15385071001765033975876),(1284,77077507489113046001041542),(1285,69823804988448438048145574),(1286,1126024165750956215),(1287,1724931989905834064),(1288,3514711),(1289,1153061709118554337),(1290,851279847053607069),(1291,136904231796920),(1292,876597),(1293,32947139744644019507281964),(1294,188572754493532),(1295,3579091739247999860806),(1296,4686035998007800537158),(1297,1396185707164639270),(1298,1139534965237235890),(1299,572025878327296055),(1300,140754200297686),(1301,23689936956),(1302,436900847075967036),(1303,123709085491332),(1304,153935319212039),(1305,2924873),(1306,563017030140674077),(1307,9445804942310728138925),(1308,15034163287),(1309,572010484828921904),(1310,15237289858300710666247),(1311,9445868003702574022860),(1312,37782916814591228576940092),(1313,4685909891720541560854),(1314,1148555905367113890),(1315,1540300898462031959),(1316,563017030878797872),(1317,180325276237865),(1318,127008760733831),(1319,436900846270726185),(1320,463918595073040422),(1321,77078356174456123116920994),(1322,1040454673789214919),(1323,14563418199),(1324,162730942472230),(1325,67103352927916547201744948),(1326,3514697),(1327,2695465),(1328,140204712960188),(1329,812187196989031197201966596102),(1330,633902377621617324592161013894),(1331,10469670965),(1332,1531279404817883218),(1333,98966516178996),(1334,279253416017051656),(1335,2924841),(1336,824256600089084054),(1337,218254266122244),(1338,136904298913976),(1339,1333121018059104264),(1340,1017933926738911410),(1341,1860056473280561214),(1342,735403486688466248008510922790),(1343,114860497536637747409420373),(1344,549700692219197857197966205078),(1345,936844940499099784),(1346,1121497474499854390),(1347,16711950520),(1348,180324605132841),(1349,127008962560166),(1350,1026919676791791668),(1351,14020088513049064480837),(1352,235860210229340),(1353,1607853794636169276),(1354,436899746759098436),(1355,1013430327178879174),(1356,1585447395251560456),(1357,69822218352273219801628804),(1358,1026920776303419446),(1359,3547447),(1360,195719848542213),(1361,846777897297813668),(1362,101166882300067),(1363,15385147558010427047996),(1364,139103590695076),(1365,1148538865957093533),(1366,92370050818182),(1367,101167217918125),(1368,12544222866021097775172),(1369,2810153),(1370,126457864577158),(1371,12080873557),(1372,71333560125763489279221905),(1373,896317493198864519),(1374,1860056471401062438),(1375,69823657410009289765077124),(1376,1121499673590669476),(1377,4686022494356415168604),(1378,9224227824150620029085),(1379,11275468809),(1380,13209454080476299665487),(1381,1121500773102297238),(1382,1139536614974136489),(1383,16980582584),(1384,16980582616),(1385,139648446742613),(1386,100066027806774),(1387,3984951637364395507720),(1388,38387490413869084560539692),(1389,13135667103081949831245),(1390,262474421489161483201370275844),(1391,1031436478075805861),(1392,1724912745834659862),(1393,14610393321811267543116),(1394,9445872497403442348194),(1395,30528956037008634526974032),(1396,13691822245),(1397,9445746394417134690464),(1398,77379554463061318959366301),(1399,1715930838569099349),(1400,1153060608063275196),(1401,1819512527802261548),(1402,1040432681274720431),(1403,990895284665188509),(1404,1148536114761842854),(1405,126458199326803),(1406,1153061708313157822),(1407,1022420481855627428),(1408,124806919266468),(1409,8523224525002509566087),(1410,1540300897656692758),(1411,3800421139085154246694),(1412,1873557925038669862),(1413,549700692145365843807141281937),(1414,1135011021691650204),(1415,1031425481885761669),(1416,1076461478293684399),(1417,1477290084553752584),(1418,101717107875892),(1419,1720444885033402462),(1420,549710363957796167558135783569),(1421,117658213859413),(1422,1017928977191755954),(1423,210560637960240),(1424,16644177929),(1425,8301827554674377588872),(1426,1612345298226176038),(1427,1711437685778513980),(1428,8781650092566125265041),(1429,1121500773102297223),(1430,130857387729094),(1431,98964368711732),(1432,1720444885033402430),(1433,1135007172124975158),(1434,9445881505702812680354),(1435,93701196901639459355156502),(1436,9445881505701738938530),(1437,1135032458745126981),(1438,945892580172179107348673708076),(1439,136901815623861),(1440,14906410433264178659372),(1441,218256749289476),(1442,93702081476068455144038422),(1443,1333122117302255623),(1444,633901773195591988878479999133),(1445,187471430713385),(1446,906280312266797301755026128942),(1447,195720251220053),(1448,118209446625427),(1449,118209647976595),(1450,1396172513025081391),(1451,14020336212679850819691),(1452,1148556458747240655),(1453,17114800344),(1454,75566055071188231870718099),(1455,936844940499099788),(1456,4686035998008270356542),(1457,572010485097603134),(1458,1531277205727518788),(1459,13691822215),(1460,170428463505427),(1461,17114833071),(1462,1585336894333083733),(1463,1148554806257745972),(1464,51509735027116656698627264127892078596),(1465,572024229194088508),(1466,1396161518378606614),(1467,77380661294716892325626013),(1468,9187491980683735875782),(1469,9187289289557337956404),(1470,180326685523973),(1471,27447959558),(1472,7674638256168252850309),(1473,9445881522749269713084),(1474,175930383654953),(1475,62870636594536924620849285),(1476,14094708658021262041135),(1477,1477236208819634217),(1478,175925887344657),(1479,828762948696924326),(1480,3137817),(1481,13023973324872827199510),(1482,1585335794821406800),(1483,208924121587772),(1484,2031645),(1485,208915598762076),(1486,7748194937404919201578057411706924),(1487,208915598639163),(1488,1720444884831576111),(1489,101167352012950),(1490,162730472685573),(1491,14905532219789083648055),(1492,4575283472122610548780),(1493,1607807609510068232),(1494,8117414157133615865989),(1495,14811038588914363713847305),(1496,1639378441399271473),(1497,140204713033950),(1498,139102583685172),(1499,31133566403654604560826376),(1500,15385134053259932745778),(1501,139103322087600),(1502,14020966716625669029933),(1503,1878069770868924493),(1504,8523413684433464918167),(1505,15385147558008749203492),(1506,1139534415615606868),(1507,981897982156013608),(1508,76472712479359560427216948),(1509,69821590973787791239544854),(1510,1148538315999994054),(1511,1135029716073300092),(1512,1148544913673683120),(1513,1603340847884836932),(1514,210015244607582),(1515,67102135271651103980306574),(1516,999917878961037335),(1517,136904298635433),(1518,107606942186589563183054925),(1519,562984041973194774),(1520,1612345298225651719),(1521,21476384830),(1522,72241841135667322746634374),(1523,14094897809210108289103),(1524,175930384293947),(1525,14020088513050138288205),(1526,1477234009393643528),(1527,77380587548290037705048226),(1528,108312969494662),(1529,107599010086635118155767844),(1530,77380587548290036698243229),(1531,125354795368533),(1532,1026940575633997924),(1533,940944446718709452741915803692),(1534,1148555359436914878),(1535,131407076188294),(1536,175930383761463),(1537,14094897809208564785231),(1538,968378385771675814),(1539,124830114095224165166227543),(1540,1878056575655616589),(1541,14094852773212156780599),(1542,80273342496821),(1543,140204712927439),(1544,1153061709319471277),(1545,1148557007630278818),(1546,1139547610023649464),(1547,932341890627543180),(1548,127008023109777),(1549,14021056788617746849869),(1550,32947139744651717431099436),(1551,12618144956902162350131),(1552,828755251309977736),(1553,9334908288592877338781),(1554,127008961519655),(1555,1819512527466668073),(1556,1153060608197230779),(1557,127008761110703),(1558,16980574295),(1559,981902380337037398),(1560,7342659926432953974919),(1561,238052791263291),(1562,1153060609606852828),(1563,136347831246941),(1564,1445725307562475582),(1565,140753461969005),(1566,75264155635147806638129303),(1567,616563962372835026019701407841),(1568,1035946675980648595),(1569,15385039471619370156068),(1570,6308945927),(1571,37782510954696409709248534),(1572,62870636653085369849487496),(1573,125909249466541),(1574,1121527164602957921),(1575,129757876101284),(1576,628924319453546936595252944936),(1577,17114800312),(1578,129757876101316),(1579,824251100920053800),(1580,1040457421293019271),(1581,27179786246),(1582,1121527164602982497),(1583,2535563673064669888497507639869484),(1584,5755947168027520958526),(1585,1319612970976264268),(1586,180325276221481),(1587,9445881521098727366875),(1588,633902377436978729476234248354),(1589,1715941285204705342),(1590,210561845985288),(1591,6936754982421794078865),(1592,1603340847884836900),(1593,563003285842878486),(1594,1711543788650594349),(1595,1148538315932745878),(1596,1540278906820018231),(1597,1126026915805282482),(1598,4686035991408918585373),(1599,572025877857493021),(1600,12655038445049581330454),(1601,140754602934447),(1602,8302034753247350751377),(1603,9445746397716004733073),(1604,123315119551120691188842572),(1605,1153061709118496990),(1606,9445881514501254799550),(1607,1153061707440578750),(1608,436899745953357832),(1609,8449626707038980866180),(1610,140754602811582),(1611,8117414157683371729036),(1612,153937466695687),(1613,28789882888),(1614,972895731106570390),(1615,1153048512160194736),(1616,279256165937201174),(1617,8302021240249378291847),(1618,9408843893572164190248),(1619,197367035363369),(1620,1720444884832075831),(1621,1040432131183337622),(1622,34088082022438),(1623,127008962633926),(1624,9445746394417134698641),(1625,122113314174698170788184105),(1626,999917878962151559),(1627,16711950552),(1628,16711950551),(1629,1031448573173334148),(1630,1076474122878681250),(1631,3210102802482377187336),(1632,1396185707164614678),(1633,1396185707164639254),(1634,9445872513349582553256),(1635,1139536614907093149),(1636,18790662161),(1637,1616862088905768998),(1638,8191322758109539254407),(1639,1130525566757953671),(1640,9445804952206936891567),(1641,127008962543780),(1642,1400686560898859058),(1643,1121527164602835041),(1644,1396185709312139317),(1645,9445881507353825247377),(1646,999919528296767623),(1647,4685968444013859700798),(1648,7563957791726800871560),(1649,9408852909568585629841),(1650,69293169508199212238631208341486338089),(1651,6936696433977169420421),(1652,1153051260871901359),(1653,1153061706299728048),(1654,999919528296767638),(1655,1148518522240155798),(1656,126457663250599),(1657,8523224525002509721750),(1658,175934679687228),(1659,3800484193329906098198),(1660,140754199961769),(1661,6937217977759180041061692382789702),(1662,1477228511097069575),(1663,136904231551063),(1664,1153051258321510481),(1665,9372080965826292457557),(1666,175930249560117),(1667,119860593524820),(1668,9408654726442077364369),(1669,633901773380108981306104496285),(1670,1040432680737775752),(1671,1153051260938985617),(1672,8707894651362471149736),(1673,9371513496330056687701),(1674,9335174023513095176360),(1675,4686036005155297280085),(1676,15385147560759206117436),(1677,139104932856022),(1678,1860038328989499447),(1679,77380587633858430155210914),(1680,136903694655657),(1681,1603336999258464292),(1682,1139536614974202029),(1683,1153060606788083888),(1684,470472832268456805746699124823),(1685,1153060608197550268),(1686,1153060607526084765),(1687,563017030140936221),(1688,31133566489221897969254408),(1689,27917467656),(1690,1153058408301519029),(1691,14832672933),(1692,188022327394323),(1693,188023401275411),(1694,1076487319165960318),(1695,1153061709118423223),(1696,13209264929289064030255),(1697,125909249327236),(1698,124825391345890242318368777),(1699,77380661366784932395278498),(1700,188022797295635),(1701,1540287703248683030),(1702,828761848916811933),(1703,15385147574503101579341),(1704,732948758531360015135107252228),(1705,9297861653862831333392),(1706,1148555359436914863),(1707,13208332683068834242601),(1708,9445746397714998100125),(1709,1711436586065559597),(1710,1040455223477985427),(1711,1603336999258103813),(1712,314468810017979606455237853228),(1713,193520556818509),(1714,59152836575139768046038293449271525420),(1715,141303955292244),(1716,139104932520105),(1717,30829305680793252013326340),(1718,307041169708493863709275947036),(1719,32038674249289996760563716),(1720,1071983720276615337),(1721,13208364209364596580390),(1722,176474837819428),(1723,1008926177124515936),(1724,119697677108564914904727598),(1725,14906410421716219519017),(1726,1477234009930588228),(1727,1130472232456798237),(1728,1278005),(1729,14610298741271156154444),(1730,1648378493358686257),(1731,32039855016569794759639046),(1732,1396163717401862197),(1733,2576128491667288936079659561762860),(1734,130857387704455),(1735,1711436585126060123),(1736,4685936921012873895977),(1737,224855966539780),(1738,1062975419832369284),(1739,3800484193329906098217),(1740,117661570228375),(1741,1585320400853270605),(1742,436896997912526856),(1743,137454121533523),(1744,76774980796214072717869191),(1745,1819524075560099884),(1746,103374594950228149008785430),(1747,9187491977934352736390),(1748,67102983902946036691419280),(1749,15385147574503235821645),(1750,101167352160406),(1751,1612356293946564646),(1752,193520556802125),(1753,193522435891277),(1754,175925551824943),(1755,8449626696043126374533),(1756,792375319181330021054232731685),(1757,127008962699471),(1758,13691822217),(1759,56630687752233),(1760,123625283092460846325055492),(1761,1139548159779184797),(1762,115465033918169381509677135),(1763,8781690558432586162184),(1764,14610298741271156154449),(1765,1711436586065633325),(1766,12544240884268099321933),(1767,15053115188926749458508),(1768,1711436585125773371),(1769,55617229331862682975256628),(1770,77380661411830276464230557),(1771,1477237308465381417),(1772,940944446718709457690255130700),(1773,15053020595191357734983),(1774,1153051260939264175),(1775,208915598770235),(1776,1153060608197492932),(1777,1040455772025577607),(1778,227056332455986),(1779,140203236565190),(1780,208924121587765),(1781,14610384314611744284750),(1782,9335079443514820132892),(1783,77379960349987631531458728),(1784,14832672900),(1785,127008761045158),(1786,8707894651362471190696),(1787,1878056576125411410),(1788,981897982156128310),(1789,1035947774888738918),(1790,1153061708313157854),(1791,945824577910272770929064509484),(1792,981897982156111924),(1793,125909249401001),(1794,175925551816745),(1795,125907236135081),(1796,8523413677836462293154),(1797,1819512527668027438),(1798,756690507694317608),(1799,123157382692949),(1800,8153915791976446951432),(1801,1603338098971279396),(1802,9445746397716005126301),(1803,125356405981269),(1804,1040457421158785193),(1805,123707139039317),(1806,13209454080476500992079),(1807,105015642783906),(1808,8523427187535832825991),(1809,1148541065248735328),(1810,1387164214124494893),(1811,837766849014022289),(1812,10847144917140509089798),(1813,129661980104098594337513557),(1814,8523251547150365376681),(1815,1008906931979452512),(1816,27448221702),(1817,262470492369558265114417881106),(1818,309517049787051114009947897879),(1819,1000345016164209719624771862536),(1820,9445746397716005118112),(1821,9335065933273747808416),(1822,9335183031809378451618),(1823,9371981886633818906665),(1824,14093884496543895502895),(1825,136351724003460),(1826,1040435979809603719),(1827,1144007222541082709),(1828,123155772080213),(1829,16644276309),(1830,1130507972356915350),(1831,1139540463332327612),(1832,262472608284899501991146864644),(1833,3911115114327367581702),(1834,125909249663172),(1835,1400679964164792358),(1836,1720444885033271343),(1837,255045270354460631542750691368),(1838,562984041838952484),(1839,9664364553),(1840,572010484829167671),(1841,1333121018596024361),(1842,1603340847884836949),(1843,8707894651362471116941),(1844,49183586034493053662764160392179548164),(1845,1139530566855147724),(1846,1022439175701061830),(1847,1148544913740849359),(1848,7932987261437885997188),(1849,56630687752199),(1850,314474552821487180410968842286),(1851,140203236565127),(1852,123315045764145496264917068),(1853,999917878962077875),(1854,67103352950414751847989380),(1855,5387052824449413554269),(1856,139100435439670),(1857,139102583701558),(1858,436896997912920086),(1859,6490685541978626338274667506532393),(1860,1148522920419967028),(1861,1153058406019793064),(1862,1076465326785659042),(1863,2924897),(1864,77380034087399039553380404),(1865,923334141616988300),(1866,72241361313134381284597812),(1867,2854841150516438412074607796732059461375631412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c40678e3108dd 0xffc02d89bf0a2e 0xd246f08a8c937f 0xbfc3c189bf1bc3) (w 0x3a5c3de805b07fe 0x2114291884f13da 0x21045bd8b6f10ae 0x211c42a863f1ad2)) (q (w 0x3a547484e97965e 0x3a544df87bc9d2b 0x11b42f78de10492 0x210431f89ed0fee) (w 0x211c42288551ad2 0x213c5b78857165e 0xffc17f8782937f 0x210431f89ed00b6))) (q (q (w 0x211c42288551ad2 0xbfe4df8b7b165e 0x3a4474a8c170b31 0x1ef4128813700d2) (w 0x374071878f05fe 0x18fc29189ed1d2e 0x2dbc597884710aa 0x1e0e2068d2685ff)) (q (w 0xbfe42282ff156d 0x39f24dfc0e519e5 0x2dee55f80e301ba 0x1e0e60c87831c01) (w 0x11b46f08b131691 0x1fdc02d83ff09d2 0x1e0a5a4c75f0e22 0x35ac15f478384a2)))) (q (q (q (w 0x8fc37280c3019e 0xce45b480eb0486 0x1bdc54f8681067a 0x1e0c3de805b1692) (w 0x215442780fd13da 0xc64535884d036a 0x18fc6b48841108a 0x2dbc42b885505fe)) (q (w 0x210211fcb2f108e 0x2adc422424381ca 0x143c53781c485ff 0x155c280823b02fe) (w 0x16ac62685b30a82 0x17bc24c8bc88a1f 0x1e0e3fb85870b12 0x15041f986ff17e9))) (q (q (w 0x184a287c63f0a1e 0x155c18886f717c6 0x2a2456b82ad0e22 0x143c1b0843d0122) (w 0x2114745884b151a 0x2b4411f882700be 0x313428085cd0b8a 0x211c17f863f0f06)) (q (w 0x1e0c62e8855165e 0x143e42a82ff0c7e 0x1bfe54f877113e5 0x247a3c1c0e5056d) (w 0x33a4700491f8a12 0x12643de84910496 0xb744fc846d0d3e 0x209c3fb879b1a2a))))) (q (q (q (q (w 0x247c42a82ff047e 0x2ea2125c8550c7e 0x2d947328e1d15b6 0x23b44c5875914ee) (w 0x1c1c38686a5127e 0x247e28187110e12 0x394c5b6894116c9 0x2a241fa83f906d6)) (q (w 0x213c546891f0f2e 0x2114413805f1096 0x213411f8b6f10ae 0x14ba11fc24b0a1e) (w 0x3802125c503194e 0x2b42287c4030812 0x8fc42488550892 0x13e211fc855176a))) (q (q (w 0xa4427c452f898e 0x131c09c8aeb1ab2 0x8fc24288448523 0x32c43de48558fb2) (w 0x209c16682450a1e 0x1bdc15980e50f3e 0x2c9c51387a91082 0xa443ec881910aa)) (q (w 0xa4611f896d10ae 0x16d42d982151d19 0xdac1c742cd8596 0x247e53d872690ab) (w 0x5f4503817f1611 0x16cc2da85790aae 0x2bf4626417d8a06 0x2c605882d69283)))) (q (q (q (w 0x2a224f9c25d0301 0x1ec2535c361151a 0x1bfe31087b70dfe 0x296a537c93f1339) (w 0xf9a52dc4a7095e 0x1414596853d0092 0x14f402489a494f7 0x3cc08640498a76)) (q (w 0x2c2658f88e4934b 0xdfa58fc56518a9 0x1e3a597cbcd19ba 0x3942234b4981ba) (w 0x15c0288a7296df 0x379c73b837c80af 0x11c03c812c9753 0x123c17f4bc9956a))) (q (q (w 0xa4614885d885ff 0x3a2217fc2ff1091 0xbfc28745d981a6 0x175442942ff9092) (w 0x2e435d86b6979b 0x32407289eb1082 0x31de1b0836b18ee 0x329e5aa821b1ae5)) (q (w 0x329c4e380cf0d6d 0x209c67c884116d2 0x31dc5258853109e 0x10444c18087109a) (w 0x15e40618a57108e 0xf0c26e83a70c52 0x1d4c4c58681153e 0x31d419e8757137a)))))) (q (q (q (q (q (w 0xc44422875511f2 0x1bdc1f0845f0c5a 0xfcc23684e90ebe 0x214c11f82ff179a) (w 0x32a467c8840810f 0x178412885ad0af2 0x2dba22fc23f10ae 0x175c1a582b71626)) (q (w 0x117c413805f19ca 0x24644de85ff0aae 0x1d543a9875711f2 0xfcc2748411108a) (w 0x13741e183e108da 0x215c2f0845d074e 0x214c17f823f010e 0x188410f803088bf))) (q (q (w 0xcf45b4829701d6 0x1bdc54f86811232 0x21145ca875f0ea6 0x289c00c82f105c6) (w 0x37442083ab0632 0x337467680c901ca 0xfcc3fb884f08be 0x215c2f083e108da)) (q (w 0xbfc429823f010e 0x12bc47388448063 0x4d404a841088bf 0xc4422f80c9025e) (w 0x1d4c478891911ca 0xc442384af09ca 0xf0c1f0846d07e6 0x11841d382ff09ba)))) (q (q (q (w 0x214c11f808710ae 0x13742fc83c30936 0xc6429823f05fe 0x1282043ca5705fd) (w 0x4ba082c3e5020a 0x10442308135012a 0x239418881051c02 0x32431c8857095e)) (q (w 0x17e41e183e113d6 0x1d7c340803109ba 0x11b427487531232 0x214c11f82ff07e6) (w 0x25440f8826812b 0x21e4208853010e 0x215c2578a0f0eb5 0xbfc23683f30c72))) (q (q (w 0x21c0188853047e 0xf0c1d3849a810f 0x4dc6738b7a812b 0x174c66e843f06fe) (w 0x87c19e41058fee 0x210418c8ca9138e 0x178442780c901ca 0x24643af86f70eae)) (q (w 0xf9611f84e90ea6 0x317404881d90f2d 0x4dc0968bc90126 0x1d5c4de85a10b52) (w 0x127c59382dd020a 0xf9422384610822 0x13a43aa88f91ab6 0xc431c88570bc2))))) (q (q (q (q (w 0x380422e83f308da 0x17e417f84dd012a 0x214c1e183e1047e 0x353a018c087108e) (w 0x32a41498ad90b82 0x1852043c5e10632 0x3802049c6170b36 0x215a04ac4d109ae)) (q (w 0x13545d9410589b2 0x7c0b242ff8b16 0x117e1a58ab087c3 0x2c62113c2270c45) (w 0xfd42704461826e 0x18c5c3449f8962 0x138628283208943 0x139627e803109f1))) (q (q (w 0x16a606188730851 0x185613580df0551 0x2d42311c0e31691 0x4dc40c46b781f2) (w 0x1e5e0358c168eb7 0x257a507c0790141 0x144c5448b7d08fe 0x23b4386875f17a6)) (q (w 0x140c33c867d0d02 0x347c11b89c492bf 0x12824e2c5eb0c5a 0x333252bc251026e) (w 0x2d6c42b4ab181c6 0x2d2616988229633 0xd72566c5051599 0x192a015c02b0796)))) (q (q (q (w 0xf4c1dd464b8182 0x200625788008777 0x82e165820b1045 0x892411c16b139d) (w 0x16f40c942258a46 0x262c47884370862 0x26d621189b48327 0x98c140829f0cb5)) (q (w 0x258411b82ac96a3 0x201429f4237834e 0x2016210800d0a0a 0x98c165829d0501) (w 0x238413e8d42970f 0x171c003850508ce 0x14f2057c0af0842 0x14140578b87100a))) (q (q (w 0xfa406f837c815f 0x3429f853d055a 0x98c05785d105aa 0xb5c1678b510a0a) (w 0x98c28280af0ba2 0xfa617987de815f 0x5cc28d82150509 0x7d406d8236842b)) (q (w 0x141400980af042a 0x109458e40af84c6 0x159c1d3828503ea 0x140ba851b06fa) (w 0x24c6f88518900b 0x8dc4e885631c7a 0x6ac29f853d008e 0x24e2828d2504c6))))))) (q (q (q (q (q (q (w 0x24c38f80830e99 0x52c4fd4093815e 0x22ac2578d16963b 0x2d4646a889d111a) (w 0x14fa58ecb1d1041 0x69c4b0859506fa 0x140ba828513a2 0x234c13185050126)) (q (w 0xd0a049cb51163a 0x25840a681ab100a 0x98c282853d0a76 0x20162c2814d815e) (w 0x85613185050429 0x14642cd859d09e9 0x118c22e83a106ba 0x24c16a85d1084a))) (q (q (w 0x11c15882ad089a 0x14140d5853f1576 0x5342bc80af04c6 0x166c494887a8743) (w 0xe841a0851912c3 0x7d40a680af0a0a 0x13d21d0c215100a 0x1744005846308ba)) (q (w 0xb3c2c3859b0b3a 0xd6c1428093089a 0x2c3c28e851b0562 0x7d440283a102ea) (w 0x5342bc82630a0a 0x366429f4093842a 0x24c0d38595046e 0x24e0a682630a0a)))) (q (q (q (w 0x146c2cd89291039 0x14140a680930296 0x5361bd8de28127 0xd041ad85870015) (w 0x14640ba8960846f 0x7d453c82370a3a 0x14ec44d81a7042a 0x53405782630a7e)) (q (w 0x382211bc5050126 0x14741ad800b14f2 0x98c10a834302ea 0xdd4282814d015e) (w 0x32ea049c093046e 0x24c004814b02a2 0x107c51240938a0a 0x5cc1818284815f))) (q (q (w 0x8de4c08620842b 0x20ba1d0c0e71605 0x2272231c82d0106 0x31522cac88d0106) (w 0x11621e5c3cf0796 0x1e7a1e7c41708ea 0xed433a4459848a 0xcfc19c8607043a)) (q (w 0x27ea2e8cc75173e 0x1e7e2b18c551a6e 0x338a402c36b1c61 0x8644fb481d827a) (w 0x317c27349619686 0xa524c0cd6309c6 0x29ca14ac2931c52 0x27ee6f580b90186))))) (q (q (q (q (w 0xbc419b81ff0c01 0x34c362829683ff 0x3cc09846c5882a 0x2aee2668e22944b) (w 0x1ada1c0c0470701 0x18d460846b784da 0x2c7620f8ca29607 0xb321f7c4db07dd)) (q (w 0x152447542cd8416 0x2c2e09b8b0a91d7 0x3a121e4c3c90ee9 0xd3c621477586c6) (w 0x13c612284f096a3 0x267a44dc89b17dd 0x17c6a2499f819e 0x2ece5cd8d78970f))) (q (q (w 0x45a2e8cb9b0ba1 0x83e014810f041e 0x379a5abc54716ad 0x54008800b0686) (w 0x8a44ad487190e2 0x319a5e4c5af0a7a 0x38525e6c63d0be2 0x5125f7c48f0982)) (q (w 0x152435f8ad91cea 0xc9459a41458afa 0x2e361788b8c8d7f 0x364c1308de50735) (w 0x1b3406880cd01a6 0xe6c2a3854d03ca 0x8a429e41e59b26 0xfc2114c5c5148a)))) (q (q (q (w 0x5b440842618806 0x89a408c5051c32 0x373c3c4839b0966 0x2c360f48b0c844f) (w 0x30462f184530c05 0x2fea621c0831109 0x1bdc23c85e103fe 0x2fee3d788f90f6e)) (q (w 0x317e07580cf1c61 0x12c4571839b00ae 0x31de1fc8d9a98cf 0x317e62f80511c61) (w 0x1054651c0d31259 0xde46574ca788f2 0x32c62828e550022 0x32a265dc3190dfd))) (q (q (w 0x2f22063c319018e 0x14140ba816d0572 0xcf25e4cc55189e 0x316c6138d7b174e) (w 0x2e9e34086f71932 0x16ec14581ff0301 0x221a145c25f04ba 0x14ba666c8970106)) (q (w 0x1904297c4970272 0x38ec6fd4cdd8892 0x2132671c4970812 0x13ec6718d2d018a) (w 0x131c24b88870c86 0xa5a671cccd0272 0xa2e18c82930516 0x17341348e0303e9)))))) (q (q (q (q (q (w 0x339e6db8d4299cb 0x4861c88121071d 0x223a674c0bf0fd9 0xf0c27e4cf3817e) (w 0x15c42a44f989f2 0x10641c58a0510e6 0x10b425c44fd882e 0x1eac447442d8632)) (q (w 0x232c41e8cb9113e 0x17c68e81788973 0x133446b831901a6 0x12220bcc4b9094e) (w 0x232c45c8a69017e 0x361c1c74489882a 0x326e0698c9a90ab 0x5fc29e85791951))) (q (q (w 0x1ed414982970b76 0xc642828c9b0daa 0x23b46914c9b81a6 0x60453b81590d3a) (w 0xa4c14b85bf04ba 0x239c1d984889a2b 0x1c345088a691716 0x1b3c36986d5127e)) (q (w 0x30c05c83631a2a 0x326c45c8b3b197e 0x36fc02f84151186 0x232c18c888f01a6) (w 0x12221d9c4b909ba 0x2e2c47383631812 0x1054069805f197e 0x1b3c49f834f0a12)))) (q (q (q (w 0x1b5450886d30e1a 0x2912244c4b909ba 0x18b431781f70b26 0xda4117831115e6) (w 0x30c05c88c31a2a 0x34c6df805f197e 0x2084465834f0912 0x235c31d81790972)) (q (w 0x2ea20bcc4150766 0x12e46df88c312a6 0x22e41d988d70856 0x131c5bc417982f2) (w 0x16602c866c8767 0x223c0bc8cb9113d 0x12260ba82b682f3 0x3243998af51185))) (q (q (w 0x1fb40a98a151b5a 0x208405f89cf0502 0x8fc13182b1113e 0x21ac44784491172) (w 0x1e2c3e7459382f2 0x2c4411d824502fe 0x54c50a81c70386 0x2fc4e782810fda)) (q (w 0x179c6a588f10d36 0x98c2c980931186 0x21ac410823f0562 0x105425c805f02f2) (w 0x5e64478449113e 0x83429e829f1615 0x132c3228a870b0e 0x3140bc41c3880a))))) (q (q (q (q (w 0x11aa0bcccb7111e 0x258a235c0f5091e 0x1bdc6dc44b980c6 0x6845054593953e) (w 0x1cce0bc88d28bcf 0xa043c5caf51429 0x22b4730876292a7 0x10ac51488d30e66)) (q (w 0x2e2a4b1c8d30e66 0x9142854a0b8e1a 0x8fc1588cfe9453 0x1ccc469896310d6) (w 0x18e42c289408e67 0x17c4269862c9283 0x1ccc13881e292c7 0x344027866c83c7))) (q (q (w 0x2dbc5e047338316 0x291620f84d1088e 0x196c07c8b530619 0xaa207cc2670842) (w 0x2334461426784c6 0x21ca186c17f0312 0x120c390435786ae 0x2eac709465b88ea)) (q (w 0x2bd4152889702fe 0x2abc0a98a151c3e 0xac413189cf0502 0x60452c4af5900e) (w 0x10043654b3b984e 0xe5c1ca8475082e 0xd3c12280eb0156 0x38c439280bf0d02)))) (q (q (q (w 0x30c05c8a730d0a 0x974164833700be 0x22645798b3b0bca 0x142406288470072) (w 0x17c3528a770dee 0xb2662d80c30172 0x2eae42e8af51139 0x211c02f834f0592)) (q (w 0xb2605f87e1018a 0xb241718b3b1755 0x211c1a7889918b6 0x17c3528a77018a) (w 0x2fc3f080c30172 0x2bd4518885c8593 0x2fc3f082c9113a 0x314423805f069e))) (q (q (w 0xbf43f042c98d02 0x6d4164889f017e 0x31442380391126 0xbf444942c98a12) (w 0x2fc42387e10072 0x227c28481b5018a 0x16f4371835685fb 0x29cc6f58a6886af)) (q (w 0x2a241e9803506ae 0x1c44398876b1716 0x226405c80c30592 0x394a01ac2fd069e) (w 0xd5e281836b0dc6 0x29a20ddce310375 0x2bd637184830b7a 0x1c8c20082450cd9)))))))) (q (q (q (q (q (q (q (w 0x6ec01b8af50db2 0x2a244ce83d306ae 0x1c44398876b1716 0xbf401a82c90072) (w 0x226402f80c5108e 0x34fa01ac34f0a12 0x17fc31c88410bbe 0xed44298ba710ae)) (q (w 0x2e545cf84a7095e 0x1cbc3aa87a70dd2 0x117c4278731127e 0x211c5da81e3082a) (w 0xf840df4037908a 0xcf4110805f14d2 0x316c34886af184e 0x1a043528c751932))) (q (q (w 0x2e7c20a884f0dee 0x211c5da884503c6 0x37044c1884c8377 0x12a442988570736) (w 0x1ba425384af095a 0x213c0dd873d0ebe 0x78c06180b9006e 0x21144238415176a)) (q (w 0x326472886e88377 0x1ea43d386811286 0x213c05c80c30376 0x21144238bb503c6) (w 0x12a472941bb806e 0x326437484ad037f 0x1cc449f86810eaa 0x2ed40f180370376)))) (q (q (q (w 0xde423884f108a 0x1ea437b8be91631 0x24120ddc853173e 0x88612082f10ab6) (w 0xda164c4af1cb1 0x2a3456b403788f2 0x7cc423884506ce 0x211217ec5030a12)) (q (w 0x351c31543e188f2 0x16145e685c50a1e 0x1c8e32287f71036 0x92c05c80c313a9) (w 0x1f7417e89058ab6 0x7cc4238723109a 0x1424546805f109e 0xadc62942fd908a))) (q (q (w 0xbf642981b505fa 0x213c546890515ad 0x2416281805f0a12 0x275629187dd108a) (w 0x61449f89b90b51 0x15642ad87090316 0x17c56b8a890496 0x11241484af58a06)) (q (w 0x19144ea88470523 0x191414849d590a6 0xe6c53787ae8523 0xda44278e31044e) (w 0x15642418552844f 0x10d406181e494df 0x24fc47c88f1133a 0x89c54487090e0e))))) (q (q (q (q (w 0x10545378509151a 0x23cc21841e58bc2 0x7941b184b51512 0x2a341488847082a) (w 0xbf442b89d5108a 0x2fb20f2c50910a6 0x1764317422786c6 0x23ce2f08ca885fb)) (q (w 0x153c2578a871091 0x210411f8c5310ae 0x153a4eac1b5056e 0x9746504bab895e) (w 0x23c46d24bb585c6 0x1edc6544bed91ea 0x237642788dc9813 0x2c2448489871361))) (q (q (w 0xb8c2f0824509e2 0x15e44644987862a 0x1bb42ab89190b56 0xb8c2f083391212) (w 0x93c71348c9862a 0x15e46358dd09613 0x2c242da85b30aae 0xc544c387bd081e)) (q (w 0x19143fb82bb05c6 0x8fc2f088dd104e 0x2fbc0e18e008577 0x14143fb8565156e) (w 0x37bc2078645108a 0x141446e8645081e 0x94c64f8e008387 0x2fbc6f785670aca)))) (q (q (q (w 0x399c08b42538a0a 0xc453d859d12e6 0x70c55b813904a6 0x79442585051856) (w 0x1c8c42b88450576 0x209c322842b047e 0x1d44cb41c391ba 0x32455b8e1b1226)) (q (w 0x9143358573011a 0x143c52587bd0e22 0x17c1f9840f0812 0x80c03b40758fba) (w 0x71c0e28165030a 0x352a03bc6a50cd6 0x12cc42b858b05fa 0x1cf46eb88d91b0e))) (q (q (w 0x1a4433480770e22 0x30c05c8c5b14e6 0x1ccc20a805f109e 0x38042368d9707a2) (w 0x244c09c8bef09f6 0x2e340618e6880ef 0x33415d86f70d4a 0x236433088570e7a)) (q (w 0x1dc6ac84a7099a 0x1f74322884f0272 0x91403a8415109a 0x2374413805f156e) (w 0x93c3cb4077847e 0x2fbc5858d591c02 0x212a046c13b0fee 0x2d7c48285990f42)))))) (q (q (q (q (q (w 0x132c42b806d0576 0x191411f84cd1226 0x1dc3de813b00ea 0x209c55b87dd109a) (w 0x2ab429041c791ba 0x268c130809d0b3e 0x1f442580691702 0x36c7008d970f1e)) (q (w 0x3564236838101c2 0x71c27284fb011a 0x1ef409d8ab717de 0x1914422807500ee) (w 0x70c42688dd104e 0x1d646e882713aa 0x2bb203bc48f0021 0xa44423408d8272))) (q (q (w 0x316c357407580ea 0x70e25389fc813b 0x1d4c54f8919010d 0x1ef2043c75f0eaa) (w 0xf941f983ff14ae 0x28d44d887d905e2 0x11e44fe84a70882 0x215c2f08319108a)) (q (w 0x212420f823f16b6 0x11e40e141c780ea 0xc64311884519da 0x1d4424823f0bc2) (w 0x1ef20e1c1c71632 0x8ec128833d05b2 0x43a0e3c0751092 0x172c0118c9d192e)))) (q (q (q (w 0x8e0b78ce703ae 0x6cc54f8961052d 0x17fc01187a902fe 0xa242fc85570ace) (w 0x3272011c019000a 0x172c08b81150232 0x8c290851b0056 0x17e44278e010936)) (q (w 0x28d43ec816f0386 0x26c417882dd0376 0x211423c81c70bc2 0xc6403a8849047e) (w 0x15941ad85208047 0xc7a011c16f0046 0x12c4178867515b2 0x2d8c4fe89b10376))) (q (q (w 0x11e418c85e1109e 0x211403a8849047e 0xfe45df8970822b 0x2134011884b022a) (w 0x212411f884508f2 0x335c52d402380ea 0x1d442483750b0e 0x1cc43408c5e822b)) (q (w 0x11e42098a690233 0x79603a8849047e 0x19dc7188a3d10a1 0x11040648c5f0cf2) (w 0x11e44258a8d03ca 0xe6c03a8849047e 0xd6c62a41e5909e 0x2c1d781e50aca))))) (q (q (q (q (w 0x27f425384b1022a 0x211423c81c316c6 0x212411f85e10632 0x8e58c802300ea) (w 0x1d442483e1047d 0x8c40f8840822b 0x441d78e528047 0x12c41a28377005e)) (q (w 0x2afc2208c41088a 0xc6431189fd16c6 0x21145ad88570bc2 0x45411f884f0fee) (w 0x207c42081c30046 0x412011c0751092 0x138c3a98919061e 0x8fc01184a7020b))) (q (q (w 0x210403a8849022a 0x4144244023903e 0x129c08a823f00ea 0x213462a8a8c820b) (w 0xd2407683cf1bfe 0xebc20984290172 0x1a1c07280950886 0x24fc48c8b850d5e)) (q (w 0x1d7c3aa87530dee 0x138c2ab820705c6 0x213c69788ff13b6 0x209c08a80751092) (w 0x41442084a70046 0x8fc42b88450bc2 0x142453540ed89b2 0x1de404a83af0abe)))) (q (q (q (w 0x26f41718b850ca6 0x1d5c4ed82070dee 0x213c37488ff0ebe 0x209c08a80751092) (w 0x178407684a70046 0x8fc26c8857108a 0x1a1c05483ce812b 0xb8c1788da315b2)) (q (w 0x34bc4fe8d170eaa 0x2a62f084e313b6 0x104c1b08b4b14d1 0x19b2076c441088a) (w 0x4165368aa70666 0x146410783cd0935 0x70e2e5841f0a3a 0x21040c081050cf1))) (q (q (w 0x30c05c81bb01d6 0x88407680c901ca 0x17c08a884b151a 0x8fc4278095108a) (w 0x2c62076c023104e 0x31dc5cf8c751d0e 0x1bdc3aa87a70dd2 0x454398893f0e5e)) (q (w 0x1d4424884f108a 0x4160118827047e 0x4dc3de83ff1381 0x10a455b83490386) (w 0x11142098361020a 0x3b42ed87830882 0x209c04a805f108a 0x21242fc81150046))))))) (q (q (q (q (q (q (w 0x2c62011c23f00ea 0x212411f88411756 0x207c011884700ea 0x23ac1618bb8812b) (w 0xc6c066875507b6 0x24b42718a1f05c6 0x2b0c110867113fa 0x2e72076c4af0bc2)) (q (w 0x24645c28dcb1b8a 0x1d4c37b88f911e2 0x4162f0875f0eaa 0x2e7433a8c330f6d) (w 0x12bc4f284e68377 0x9044938dca8387 0x25645c241e585e2 0x368c0dd88e50407))) (q (q (w 0x11c408281c30dba 0x2754144884f01da 0x17840f284af1202 0x3b611f80751092) (w 0x81e5c289590591 0x1bb437a89431001 0x55e0ab8866841f 0x25441380371089)) (q (w 0x8c03a8849047e 0xde23c83a28047 0x38da04ac3f30419 0x81c5f4801f032e) (w 0x600086991756 0x4413892b1249 0x1b74502814100ae 0x352427383f50736)))) (q (q (q (w 0x1bdc35287371286 0x1ec43da847108fa 0x15e40a38ac30f6e 0x2eac2578841189a) (w 0x211c40d88570bc2 0x212411f884f0fee 0x210a000c52300ea 0x212437487531232)) (q (w 0x50611f884500ea 0x353c129c75518ed 0x934012878e8523 0xacc0d089370c2a) (w 0xe6a15dc7f701ca 0x1a045df82d998be 0x210465487b70f5e 0xbf611f85e1109e))) (q (q (w 0x1edc17186f71d0d 0x27a46d186211362 0x17c110887507f2 0xbf40a682bb104e) (w 0x213c1a78c4d0af2 0x12c411f85e1108a 0x212408a81410956 0x356c6d1437780ea)) (q (w 0x17843d78bfb11f2 0x1a7c3de43818efa 0x2adc0fb82f108c2 0x27a41c086211b46) (w 0x211408a884f0fee 0x2124253823f0bc2 0x2c4a1d1c82700ea 0x38043ab8a45137a))))) (q (q (q (q (w 0xebc1fc834b18ee 0xf3e42280751092 0xe8c1c08ca91081 0x209c02f83cf13d2) (w 0x8fc2f08845109e 0x31742bc81150282 0x212c6dd80751092 0x31dc63343cf86ee)) (q (w 0x2a7c340894316d2 0xc6465487b70f6a 0x8fc2f0884f1082 0xf6e03a88490956) (w 0xf6c0a682bb079d 0x1d44248c5d0af2 0xddc42588450282 0x640d800110ae))) (q (q (w 0x9441a9887703a9 0x28143de87370ffa 0x24043b083ff0f62 0x301c5e588e518e6) (w 0xc443ba85e1095e 0x18e471680c910ae 0x33e415981a1124a 0x1d4424884f0fee)) (q (w 0x270a0a0c847047e 0x6ec15dc3f506c6 0x794480841b0377 0x178425780ed040e) (w 0x1d4424823f109e 0x25422d40ed80be 0x250425385d9064a 0x215c31c89830b0a)))) (q (q (q (w 0x1fdc0a0882701da 0x211c42580751092 0x8ec3a9887e812b 0x129c18880b51a3a) (w 0x18e44c185851282 0x21045d58857016b 0x212411f8847012a 0x13644c1409580ea)) (q (w 0x2122076c0751092 0x178408a807513fa 0x2e8419e4141847e 0x1bdc5df88511232) (w 0x213c3af87550ea6 0x8fc2f08845022a 0x387c0e38e8a86ef 0x4543fb820d0b66))) (q (q (w 0x2dbc17e41c78622 0x71c1e7c5790a66 0x12ac1bb8b9507e6 0xc440a084a70962) (w 0x21142e580751092 0x141442580ed10ae 0xf3c2d941c7847e 0xfcc1ff87bd1612)) (q (w 0x12ac1bb8ac5172a 0xb7440c84a70962 0x21243fb89b10282 0x4542e585cd00ea) (w 0x212c0768857108a 0xf3e2e2823f0a0a 0x129c1f98c3b11fd 0x14d402f844710ea)))))) (q (q (q (q (q (w 0x39460288270122 0xf3c18c884119f2 0x173403a8849038e 0x215c42281150b96) (w 0xd52048c23f01da 0x71e18c884101ca 0x380440a856d0b5d 0x28408680f50246)) (q (w 0x1d6c58481f500d6 0x19d43de82191832 0x2e5463b83f307fe 0x12c42558377158a) (w 0x206417182f1094e 0x71c4d8814105ba 0x1d4424884f0fee 0x211408a85cb0b9a))) (q (q (w 0x141442580ed10ae 0x27ba091c5c5047e 0x317c10f867f0dea 0x2dba0e3c84105fa) (w 0x19d40e380e5187e 0x12ac1bb8c770736 0xb8c17884a70962 0x48c18889b10282)) (q (w 0x212442780910ba6 0x4542e585cd00ea 0x3b442b8023108a 0x2a3411f85051096) (w 0x14042828095108a 0x33c2000c0010b9a 0x171c2fb8b6f074e 0x29a456c891e8123)))) (q (q (q (w 0x367c23c85e10522 0x26c40fb82e30122 0xaa41888e1f0646 0x186c2fc80e5054e) (w 0x2efc129409188f2 0x214433c8c5e812b 0x244076c1c71082 0x129c25884ab0736)) (q (w 0x2a3422580950152 0x8c42787f708f2 0x141c42580751092 0x2114000884d047e) (w 0x23241b58af48123 0x17c43a83f31c62 0x2a425884ab0736 0xacc0764123812a))) (q (q (w 0x12ac1cd8123104e 0x2a3404a80a90962 0x2442e98115108a 0x2124011823f109e) (w 0x4426884b00ea 0x2e5468087bc8123 0x1c343aa8557037a 0x105c396893f0aa6)) (q (w 0x1d442485e3133a 0x3b601185d3047e 0x48e1fa83651529 0x2a24053836b0ce5) (w 0x1c3414480c313d6 0x1cb441382b70d02 0x8fc4ce80ed0e62 0x1c343ac86e881db))))) (q (q (q (q (w 0xacc4138a890976 0x20144af8c5f1082 0x3b41cd86db0e96 0x211454680950246) (w 0x2124427842b022a 0x2134425823f00ea 0x262c11240ed8002 0x10742a241418e0e)) (q (w 0x2df402880571152 0x28140a08dd7071e 0x21240918503109e 0x15641d441c780ea) (w 0x106c50f425387f2 0x1a4c0e342918952 0x213c09182530736 0x212411f82910a06))) (q (q (w 0x2e1c3a941c780ea 0xfd427180d31382 0x94e28184ad0eea 0xbf639c87730449) (w 0xbf469d805708a9 0x94c1cd8a051b26 0xa440e3834d06a6 0x1d4424823f109e)) (q (w 0x311426f8572838f 0x94e6c9865900ae 0x281412982fd1a75 0x11c4427847d0736) (w 0x8fc03a8849038e 0x94c0a08b7c84a7 0x8fc0e3847d08e2 0x396a0a0c0751092)))) (q (q (q (w 0x1dd41fa80d3149e 0x211c3ee8141095a 0x140c03a884901da 0x3b6000884d1096) (w 0x71e06480d31ba5 0x1f740e387750281 0x442680751092 0x14449f85a88283)) (q (w 0x71e5ca88750eaa 0x29a20bec25102f9 0x24fc4c5870d09fa 0x19e433b867d0186) (w 0x2cea129c50313d6 0x1cc439381cf0d4a 0x30c2d4887318b6 0x94c0c480cb019e))) (q (q (w 0x209c11081831082 0xfcc1ff87bd02fa 0x25431c8123038e 0x211c08a8845151a) (w 0x24442b80ed0282 0x8fc03a8849109e 0x4426884b0a06 0x2a240a184e28123)) (q (w 0x1cb449f870d0eaa 0xdac019824a81db 0x94c06480ed0b52 0x28cc45440ed8246) (w 0x1441b58693071e 0x30c4ce85a90736 0x48c04a8503109e 0x50603a8849047e))))))))) (q (q (q (q (q (q (q (q (w 0x15e40ea817f0a59 0x54c2da85af0ba6 0x1d9c5e985130aae 0x504393872d1316) (w 0x1ef4076882704a2 0x48c0e383f307fe 0x4544228a8d012a 0x1d44248023109e)) (q (w 0x21344258503047e 0x112c04885cf0002 0x8a048c02300ea 0x76a011c0751472) (w 0x381c12683c91b7a 0x394395893702d2 0x31dc56c40ed8566 0xc645b18bb5010e))) (q (q (w 0x5060678c5a810f 0x15f404382e30d5e 0x289c4fe82f107b6 0x178407688410632) (w 0x212442787f710ae 0x244000884d00ea 0x8c4238845022a 0x2aac7004087847e)) (q (w 0x162c01883c1156e 0x9342e585ad0b6a 0x2ce42b38e031c0e 0xc63fb84d91906) (w 0x1aec59b8d5b138d 0x1bdc54f88f9067a 0x3b63af87550eae 0x211c42286390061)))) (q (q (q (w 0xc604380910046 0x320c59c85671a1d 0x21e3fb84d90c72 0x50e42283a307b5) (w 0x5f617182f115b1 0x12ac0a1861d1362 0x1ef404388570152 0x27041f983f907fe)) (q (w 0x213c018882700be 0x442680751092 0x211408a80910a12 0xc611f8023108e) (w 0x1e9c2ff8d5b1839 0x2a42d484ab0e5e 0xd941b583f90706 0x390435740878bc2))) (q (q (w 0xbc448c8c5b1b46 0x2e544ee875305c6 0xdac04381438bc2 0x7b463a855e810f) (w 0x1dfc1cd86f70f4e 0x16a440287310e5e 0xd941b583f90706 0xe6c2af81ec8307)) (q (w 0x90c22341cf8efe 0x241c2e0841316aa 0x1abc0e783af08be 0x2e7c63a8e3118b6) (w 0x1bdc54f893f11f2 0x60c5ca875f0eaa 0x215c1b2836b06c2 0x142408a8845010e))))) (q (q (q (q (w 0x213c11f80751092 0x24401188470062 0x15d2000c001109a 0xf4c1b9402380d6) (w 0x38c41c783930e0a 0xac10b403181d2 0x7fc259814480eb 0x2462bd85e111ca)) (q (w 0x3192000c00110a5 0x26da08ac3f90696 0xf40d9414588e2 0x120c23a89b68307) (w 0x222a110c1e1173e 0x190c4c8423f87d6 0x94e2f082f68487 0x30ba17bc4c91c71))) (q (q (w 0x2a3a17ec48d0926 0xd444043238772 0xd4e2828c4a869b 0x17a412e831d0d59) (w 0xd5623d888e863b 0xdce26084cb17f1 0xdde26b84d117f1 0x320425789151941)) (q (w 0x25e04b83f08707 0xfc2116c4050459 0x22ec2cb82390132 0x25e01f80968133) (w 0x8e60418ca71171 0x24b40648acb116d 0x218470f80c50002 0x129c035880f0472)))) (q (q (q (w 0x20c45c8479082a 0xdcc4518377112a 0x2b1211cc88500da 0x17d407b826d0216) (w 0x1e45fc81f50e3a 0x1ac407807d00f6 0x3de11c806900da 0x8b44518a430131)) (q (w 0x11c0228861112a 0x1c7407080e30076 0x3c40fa80c917f2 0x4c4512813301ea) (w 0x1ac09b880f01ee 0x8e4442806900da 0x38c7308894808f 0xf7c202804b1146))) (q (q (w 0x8c411580970146 0x387c43081f50662 0x12e40783271176 0x18843d78d4f1ca5) (w 0x101425983f10af2 0x22e445185e10a9e 0x225404184151cc2 0x7bc6d089ff01c6)) (q (w 0xc4445983d10096 0xc9c45d8e1f10c2 0x2fba025c02f101e 0x398445188b70c8a) (w 0x3984451840f1176 0x22ec70f8861110a 0x203c0358047064e 0x38c44a806d17f2)))))) (q (q (q (q (q (w 0x12c5fc80f5025a 0x8e4442806d026e 0x20ca025c06b008e 0x25e4598dbf002e) (w 0x10141be854316b9 0xbec10583310146 0xa8c03287ef0216 0x1eac056806900da)) (q (w 0x203c45980971162 0x385c06280690e3a 0x22ec4308e611146 0x3c409680dd112a) (w 0x221409b804b0e3a 0xc9c70f823900d2 0x12e407806b008e 0x1c7421182d10165))) (q (q (w 0x1e40938bf903ea 0x12c094807d00f6 0x1ac0368069008e 0x54c10b4047901e) (w 0x25e06280008097 0x26613d859313c1 0x2c22056cdbf1161 0x203c1b980a1144a)) (q (w 0x2fe403e8139080a 0x3de023848f092a 0x82c08680f31611 0x11c20280a101ee) (w 0x12542478bf900fa 0x27ca023c80f0272 0x78c44740a184be 0x167c6fa40f7913e)))) (q (q (q (w 0x4a62c285388217 0x23aa0f7cb4315c5 0x1304235420b95b2 0x8b62678cec8457) (w 0x1afa11cca9f16e9 0x12043ef425f898a 0x31442d42a388f2 0xad41b9c00105a3)) (q (w 0x216a1bec5db06ef 0x12bc62685791a2e 0x18e4322886d10be 0x21ac2ea850510ba) (w 0x166c626885e8727 0x175428d85050c8a 0xdf42ed84890a0a 0x6a46ae874e8747))) (q (q (w 0x31344ad853d10be 0xe8c1be83930a0a 0x9f408d8b7a8353 0x1fec05f82b70fb6) (w 0x146c015835d078e 0xe8c0d4859b0a32 0x1754282839310b6 0x175431f837d0bb6)) (q (w 0x109c3cf8c348353 0x18fc3fd8e8b159a 0xe4e3cf8cc486fb 0xdf61be863f130a) (w 0x16240fa8a1515ed 0x1fec56a813914f6 0x2a1c15b8c4b0c8a 0x217c42d84490a0a))))) (q (q (q (q (w 0x1242d943a38352 0x37e42478ad48753 0xf1c56f43cd879a 0x161c1e685190a36) (w 0xadc1d184ed0752 0x2a1c32281a910b6 0x28ba1d1c50510be 0x13cc1d443cd805a)) (q (w 0x21743d583a2879f 0x219442f844910b6 0x30445f41a98352 0x1cdc60f82768747) (w 0x51c3db87b104f6 0xf7e079890287b7 0x2c7c05f87db05f6 0x7d41328a791bf2))) (q (q (w 0x216c2c385891896 0x14140d48c4d0ff6 0x12bc56143e186e6 0x31342bc881b10da) (w 0xf8442e85050352 0x1784094886c87c3 0xf861be886b07c2 0x21ac1f0847910b5)) (q (w 0x269a0d4c1a906fa 0x223a1becb851c16 0xf9600083e1818a 0x33942f343f18126) (w 0xacc67c85a3154a 0x3162202c5051856 0x2fc418881ab1862 0x412a826b1cba)))) (q (q (q (w 0x34120d5c1530126 0x36c15383111872 0x17840d58e210682 0x146428d802d1122) (w 0x206c2bc859b0ba6 0x40628505189a 0xb415c41ab8126 0x1014085851b0b6a)) (q (w 0xae62828c4d0126 0x112a20dc9b50029 0x106c1a0800b14f2 0xae42b3856503ea) (w 0x31342c38c2b09ba 0x53422542b98a0a 0x6ac28284dd0572 0x24640a388808573))) (q (q (w 0x178453c86cd0f3a 0x159c448800b03ea 0x31546498e550aae 0x30ac40d85790572) (w 0x141462684050b0e 0xae60498001018a 0x94c04d81370fc1 0x534526804307b6)) (q (w 0x54c44883c10822 0x146c2da8e6717e2 0x2a2c2b383610a32 0x9ac134829b03ea) (w 0x6ac2eb82b904aa 0x30ac40d857909ba 0x101408582ed0b0e 0x40628505189a))))))) (q (q (q (q (q (q (w 0x406288030126 0x3072021c3f10126 0x2e5c30084e707a6 0x11c423e88f91286) (w 0xf6c33887af0f6a 0x26e2f08147095e 0x31ec22084650bed 0x39c45f8826b0842)) (q (w 0x224404d8881029a 0xb40f581f7018a 0x146c688814b02a6 0x207c2ea859b0a32) (w 0x206c1f882ed0086 0x15e404980010a12 0x58a021c505189a 0x24ac409409b816e))) (q (q (w 0x18fc6b483928217 0x10e0d480430357 0x2a129c405103d 0x5e4456429b86b6) (w 0xd6e70788828573 0x289400583eb195d 0x17d423343eb891e 0xfac18584a307e3)) (q (w 0x24c28284ef09d6 0x101609c810e87d7 0xfac2028ab714cd 0x7d41ad84491c3e) (w 0x39542b3814b0052 0x462a8cd31926 0x6ac2828c2b0126 0x146c1e68dee8053)))) (q (q (q (w 0x13cc2ce8a7a879b 0xfae322844909da 0x14fc005829d07e1 0x29ec1f3830b07da) (w 0x24c282810f09f6 0x4e4185410f800a 0x16cc11d8a488617 0x177c2fa829b0b0e)) (q (w 0x2a2a1f3c0930002 0x109414e83a71b4e 0xc2c1f38c7b05b6 0xac54381ab021e) (w 0x1400382690aae 0x2c41f5856506ba 0x19141e6856703ea 0x11244048c2b0126))) (q (q (w 0x117463d410f8a0a 0xb3c086429d8bea 0xa7421284a3141a 0x1c058810f09de) (w 0x15940fa835d04d2 0xac40483cd0ace 0x30ac04984490c8a 0xa41ad81ab0a0a)) (q (w 0x1e0d582b90126 0xd6a014c0c51105 0x6a40038cb70126 0x94c6b840078086) (w 0x42a003c1a9000e 0xaac2e68795087a 0x207c0d082b3054a 0x42e50e84368087))))) (q (q (q (q (w 0xada087c5e11211 0xbc435841a984e2 0x94e06288808357 0xa14ece311bb5) (w 0x6c47385b91a5e 0x35243af8681125a 0xe271875311e2 0x81c48084710375)) (q (w 0x6e25785e10ce2 0x1b1c3b384791275 0x1eb20ddc6c90e5e 0x89c73189890b7e) (w 0x274c172879908e2 0x25e447680fb137a 0x17c0ad86ef0de2 0xb6e01c800081f7))) (q (q (w 0x9c4234430b818a 0xf3638b860a86b7 0xabe4118e2f055d 0xa940bf80c90731) (w 0xabc4188acf0e52 0x273c0a982630562 0x98c4058b3f0f16 0x217c01480010562)) (q (w 0x217c01480010ac2 0x860108880855f 0x19144948001018a 0x161457e4399800e) (w 0x171450943e79036 0x2b521f5c81b0b0a 0x24a404b43ed8272 0xaba202c64507e3)))) (q (q (q (w 0xe661578cb90732 0x280c200437386e6 0x9141fb808e8823 0x29dc0338cfb0f7e) (w 0x1c1c352866b11e2 0x37ac1b18a890e22 0x1054432846d0906 0x199c1f6805f017e)) (q (w 0x65c111808a811f 0x9141fd8a5900ce 0x2a241b1841100be 0x1c343b387a714ee) (w 0x1cb439786a50cd6 0x23c53489e70e62 0x29cc34b87250cce 0x148c64c8c5b1c62))) (q (q (w 0x2e402f80bf082a 0x2432033c8610186 0x1c345348a8919fa 0x19c33c867d127e) (w 0x10540bc80b90186 0x32e4414885d1d06 0x219454e8373130a 0xe6442d800710c2)) (q (w 0x2b9a033c2af0c8a 0x298a045c415095e 0x2b8c029870d0df2 0x2b9c365872d0962) (w 0x17841a78a6f0852 0x9da029c4790116 0x40ad82ed0376 0x21842e084150072)))))) (q (q (q (q (q (w 0xe425786d68117 0x1e9c30182ed0002 0x1c9c39783f51232 0x2684045842900a6) (w 0x11e443285230bc2 0x218442d834f00ce 0x28e41854053800e 0x216c029886d16b6)) (q (w 0x14e003806709ba 0x3412045c1050385 0x8bc1cd8da3041e 0x240406080b70cb2) (w 0x11c42578c450bc2 0x512047c2ed0ce2 0xb2440084e31202 0x24642f084af028e))) (q (q (w 0x4163d389430f3a 0x94409b84a10e9d 0x21cc3df8b53005e 0x198c24f8ad507e6) (w 0x2545ca8a690186 0x41442e885b08f2 0x1e8c3d3894b1286 0x2a14168800110ca)) (q (w 0xc842e68280828b 0x238c4b4874f032f 0x216c23c860305ba 0x2a1416880010bc2) (w 0x21840298829028a 0x112c2918067000e 0x51603384dd0bb6 0x23e04781051b95)))) (q (q (q (w 0x5120ddcd2f0fb5 0x14e029882906ee 0x5160298e8110d5 0x70e2a081cd0789) (w 0xc2c41482b50711 0x21ac567814510b6 0x14e033800700a6 0x2a644f4414599f2)) (q (w 0xdf45c282239302 0x32aa13bc05f10ce 0xabe2e68541087a 0x341a164c3f100a5) (w 0xaba1b9c4910932 0x2fd42f78c2b0b12 0x2a4435142af9006 0x5fc14f864f088e))) (q (q (w 0xdd462685410b96 0xabc23683730b0e 0x20b402f80bd0fbe 0x19c1f082c9110a) (w 0x42eb81450baa 0xabe00380531252 0x112a164c32d1281 0x175403384dd055e)) (q (w 0x341413b81e6855f 0x1bd43af82e51cc6 0x1a044bc86a10e1a 0x219c33c867d0cfe) (w 0x25dc34a437780be 0x2921c4c05f0c9e 0xb94682833f04ee 0x25e452e89430de6))))) (q (q (q (q (w 0xe2434e86a30d42 0x219c05b80c106ee 0x2214416815b00be 0x1c29182ed018a) (w 0x4157814500ce 0x29640b80531252 0xb2602982c900cd 0xe663aa87af1679)) (q (w 0x19d4060836f045d 0x23e41728b570d5e 0x2404238839912f2 0x2dc4ed81e5040e) (w 0x56c25785e105da 0x1704045436f8002 0x25e4172879911d6 0x79448085490732))) (q (q (w 0x81c0ad836f07b6 0x178417689db08e2 0x51a045c4af0002 0x1b744db837d12b2) (w 0x14ac1be4147840e 0x367410780a7040f 0x22cc23e8471028e 0xbb404589db188a)) (q (w 0x17c25785e10002 0x20dc04788328117 0x5140038523011f 0x415780a50bc2) (w 0x22c03380531252 0x24a403380070a46 0x29e05282af00a6 0x79c34e897905c9)))) (q (q (q (w 0x341419f8389043a 0xddc43380fb0182 0x233c0ad80b700be 0x1c291883f1176) (w 0x417680a5028a 0x14c05382af1252 0x1502052c2c900ce 0x254a053c58706ea)) (q (w 0x13743fa40fb84c6 0xd0a0a2c05300ce 0x1e540a685a3004a 0x18540528067189a) (w 0x20ba012c0530566 0x1c44a8145006a 0x19c003830a828b 0x5360728aca828f))) (q (q (w 0x98c4f889b10622 0x14c0a384690562 0x179a0a3c06708f2 0x208c40f83a1068e) (w 0xacc0d0861504c6 0x173401241e780a6 0x79c04b4025937e 0xe220a2c145028e)) (q (w 0x51e0ad86790d3a 0x29744a186f304ed 0xddc1c486a30d42 0x3040a3897905ca) (w 0x4442815b016e 0x205c00385230072 0x5144168067028a 0x10c05d8a9a828f)))))))) (q (q (q (q (q (w 0x201c49280db01c2 0x2ee02981a10566 0x68405d88030049 0x51c0a280530566) (w 0x1c01c83e48177 0x51603380a50c7e 0x20f415981a10049 0x2ec410889f028a)) (q (w 0x96052863f00a6 0x12943e784b91841 0x68460389250ea6 0x10ac40484af0566) (w 0x29431f8053004a 0x644a640bb80ce 0x98c6d6817b0192 0x19c25780070a46))) (q (q (w 0x9405d883d00be 0xf94052863f00a6 0xdf20a2c0a50c7e 0x30411786951366) (w 0xac4000815b016e 0x20f402f8c45028a 0x148c45c88cb0176 0x29431f8053000e)) (q (w 0x2ee0338025095e 0x1f52047c5e1011d 0x19c60380430dda 0x23c05d802500a6) (w 0x2ec00385230116 0x10e033802504e2 0x14c158880901f5 0x1ff42de8aa08117)))) (q (q (q (w 0x1b5c3d887370866 0x3243ba8c73140a 0x372c1cc88ed1b5a 0x1f943f48901020a) (w 0x34bc2f084af0a46 0x10c00082b10116 0x10ac25780bb0bc2 0x14c0338007004a)) (q (w 0x34144ac88e4800f 0x14c13a896e804b 0x10e0528639000e 0x2b4a033cdad0001) (w 0x314000826312a6 0x10c2e9878d00a6 0x22440528639000e 0x1e0528639000e))) (q (q (w 0x394a021ce471141 0x37244f3405386d2 0x19146f588af0006 0x2e41b1836914e6) (w 0x22ec3ff8cbf0186 0x20c0f18415119e 0x2b7a045c05f01a6 0x146428d80b11206)) (q (w 0x16242cd81f5142a 0x2b4c047c5051896 0x17540458539104a 0x2284021883f04e2) (w 0x34f429c408b800e 0x2961a487ff163e 0x1f442078bef1512 0x1c342258cc90c8a))))) (q (q (w 0x1cf43408ad30e72 0x22840698415086a 0x22c0038043107e 0x120c23a87488177) (w 0x26241028d8e81f7 0x316c61382c70d22 0x10a45cf80c30172 0x23e435080fb14d2)) (w 0x233c33c867d127e 0xd8c04181e3082a 0xfb86d2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,309514329740872988337627119622),(3,16711999542),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,761166616981053492),(13,21104029996759813225657014609173094408),(16,1121521665903616084),(17,7674624745370176069774),(18,572025878461530165),(20,15033172021),(21,1613965),(24,99135680731546930836070406),(26,963825851366547497),(27,12544348973408069525572),(28,1026920227353051177),(33,1144031964438708309),(35,8412728729034286047332),(36,8781690634856899723441),(37,8707709976289488240677),(41,32039855025580842909532231),(42,1040433780048076967),(43,26642366473),(44,216195324652470289),(51,101167351906356),(57,74961518311344329976971421),(58,8707750515283405938852),(59,8302030241950336262279),(63,837764099563708551),(65,16979255381),(66,113260906021007),(67,2576175536713918188390178217435207),(69,628948804112612847548097347669),(70,9445746394416664912029),(71,636373422033834639419711439005),(72,520014601475679303397539857311318202220606),(73,127008962437301),(74,563005485268770893),(75,1474645),(76,15975159623998408925225),(77,762601289559132622183368818694),(78,3911092581483676008454),(79,8228184702363708260488),(80,32038563591343554183880708),(82,76775977064529029096972357),(83,127008023109798),(84,2576175536713918174877730067882060),(85,1270064574820999191),(86,8486529149602854527017),(87,1139534965237276850),(88,124259176767643),(90,9408961000899189858359),(93,628948804112603822203209424966),(99,572024230267813943),(106,1787976884513071108),(107,1540278906819895303),(108,31133566412661804285370376),(118,58657378242284467750205019718534225942),(123,16913186940),(124,9298127388236716359827),(125,46694285395974405184893719875351380009),(127,9445881514500113580177),(128,1153061707238965410),(132,547235391754325861582085693575),(133,3579091739247999762454),(135,572025879401054268),(137,66498484090639526938230929),(138,1477234009796354089),(140,224873012699191),(141,1004423675800428684),(142,7674638251220450508936),(144,99143871148965503038455812),(145,463924094107770948),(148,1148554809681158270),(160,222656809328663),(161,2576175536713918174876630086451206),(164,1400689311288770615),(166,1121514517467422901),(167,16979877973),(168,15369609379),(171,562974695184465925),(176,10773132750418941878276),(177,6247229764068414440926157362839558),(178,10773348927599370608644),(187,810742502202318980),(188,138555177050236),(190,38388006958739093212201021),(192,262460819782225059435908317188),(193,1035927981531652233),(195,1639370194458026028),(201,1022627332297918447693611843624),(202,1117016417478754461),(203,69823399029474427109974151),(212,101717040758837),(213,15089999660526044921902),(214,819750800968704134),(215,4686036005155699957847),(216,1035923583082487942),(217,1035927981531652230),(220,886464203846024866999950450725),(221,55011880739633654970171446),(222,180326417072145),(223,262472608284899506942976294918),(225,77380034145959580081266857),(227,2535563673064633013025959095926852),(228,391847256468676661),(231,8276163990502581445086887209959468),(232,633902378322634137839231926434),(233,846776247694729353),(239,1139547608681193629),(241,138546787311701),(242,563017030408970281),(246,1711436585126027349),(247,314468810091802611546893508612),(248,572017632325853239),(249,1148554809278390455),(250,102266259734690),(255,14020966716627682312237),(256,1603336999258267693),(257,210564999929897),(259,96718751519575756513624070),(261,314470320990746151607964385324),(262,140753461969069),(266,1139536611954278573),(272,940872212884406588089863618619),(273,551315927096679671659644026776480551108616),(274,886403153092134329877170602060),(275,1477234009930588168),(276,77078282337941328869294242),(277,1126023616599310493),(278,1148538315999994006),(279,222652312633348),(282,140204377366732),(283,572024230267830320),(284,1950104272545177622),(287,15436669071),(289,1139541562978214096),(293,3800484181234002763814),(297,14362001461),(300,1000293939048340015339203272740),(301,262474420123940274566078980100),(303,77380661308241984993198242),(304,8781663611061588770958),(307,828762948898177174),(311,837769598330101906),(313,15385134050509878370341),(314,136903694672053),(316,1008928926910218396),(317,3547445),(325,63144820938417884861338463624692416516),(326,124826092322162294569361431),(327,1139537711398051893),(328,436899747497435206),(330,767611684168060962188527058950),(332,3800421130838347235375),(333,1031444175261311109),(334,32039855025580842775273478),(336,3186971),(337,85770296369245),(348,138555176222816),(349,436900846740561928),(350,126454307012693),(351,1396149423549374502),(353,262462330902642123870004674578),(354,572013784035156023),(355,32039855025580842439712786),(358,1153035866635477154),(360,12214255669),(363,124258908332187),(364,84628718488138369597014071),(365,1026874047126208553),(368,477415098693165062),(371,37783433323425292444385340),(373,562984041973194790),(375,8377207150223629689048501349703702),(379,9445881507354093674656),(382,9335065932723589333078),(383,140204712845519),(388,140203706269883),(390,77078319190838247581622311),(391,1720444885033271351),(398,15385156547615750807578),(399,38387896273771052065546287),(400,1040455773166313607),(401,1711436586065436741),(402,1148522920622260386),(403,140200551743650),(408,1144045709810942134),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(422,117654522871849),(425,127008962420909),(426,1134975282328608797),(427,7220847335950150719973849628786759),(429,92364681420840),(430,13691822212),(431,15302434948),(441,1139532215585316948),(443,5699666615676201633167319077560356),(446,14906410433264178602025),(447,126457663250566),(448,67133782264491002992924332249137717324),(449,38386973832962032418611222),(450,3800484176835083935785),(451,8523413677835724071074),(453,13209345994085242626116),(457,9445872513349716844712),(461,1837526928123871308),(463,923326993851793540),(465,3911115110478942478342),(466,932334193106534532),(468,77380034145971125624447158),(469,986377388634980484),(470,65894242622850078675615876),(473,1121520016703504582),(475,122609975935060),(477,13209409044479287631951),(479,126034501605920164077404172),(484,9371981930071911170222),(485,127008962617485),(486,455616644918182112078645076008),(487,5192886187817332494036725455569057),(492,180326282944580),(495,923346238124286109),(496,16912449589),(497,1153061158020030629),(499,1153061709051388094),(500,85770296262717),(501,1153061709051388129),(503,9408807865323961450646),(514,136904298651733),(517,8302034751047588880529),(525,8338856175002692501651),(534,38387453520383686658678806),(535,108202661326193491427246103),(556,1441220602986995729),(559,1531277205324841037),(560,67103315912816914985099409),(561,139102583586856),(564,98967321485352),(567,15053020599040051159118),(569,5963283469650676715366618245554181),(575,1585447395251576900),(591,1585336894333091919),(594,193520556818449),(606,9187491980684071469263),(624,1040457422433755271),(632,34087612104721),(636,9445746397715736666272),(639,76774980719650129333895310),(643,15436906723),(645,279249567927812104),(651,43985028694024),(663,9445872500154570563741),(664,1333122118241820708),(667,3579091736498750930966),(668,1121527164602982526),(679,572025878461734967),(680,9408654724793481052317),(681,37783433354955438108090450),(682,1724939137335443543),(687,1639370194458083372),(688,136901480063126),(697,43985162911752),(699,9445868003702573760684),(704,1648378493358686254),(705,1648386740299874350),(714,16980574422),(724,841831266642862133021472489478),(737,1927607717301207090),(744,940931148534558578333876600892),(758,136354543165644),(759,9445872497402972487837),(761,6936754982421794078853),(770,114852565098902885036040252),(772,1157564209300963509),(773,92369446412328),(787,9482775003198496850098),(803,213856219611140),(804,130307497435268),(805,26374217734),(806,9371909852130196578344),(808,828758550046359685),(810,1261109063015899144),(811,1148536114828992693),(812,224851335888900),(813,309517049897758600050170773520),(814,175925887311889),(815,9297861642867715055701),(817,193520556802065),(818,2941225),(822,216195324652470280),(823,1711471770773463132),(824,4686035998008136097852),(825,3173083187703512612868),(826,32039854985043497118449708),(829,3449113),(831,3514649),(832,3547417),(833,279256165802983460),(836,3350811),(837,1612464595372122159),(839,3252517),(841,3350821),(844,3350823),(847,436899745416683537),(848,3481897),(850,3547433),(851,1373656166504710220),(852,124826092160020613624643610),(853,32040076422541273759072332),(855,1819512527466643500),(856,1842030525603495980),(857,32038674262801896899411984),(859,14429937811),(861,1396146124343336982),(862,126941712344346214680379418),(863,9445881505702342918306),(865,38085074455495893823635532),(866,3210116313280856645670),(870,1711436586065690677),(872,1711498158918287452),(876,1769972933713313868),(878,1824016129241759820),(879,9445881514501657575622),(880,572017632124321840),(881,1603350193599430733),(882,307041168527758110209454997532),(884,1585335794821480533),(885,828762948495523990),(891,3547457),(893,3318085),(895,38387896273771049448300582),(896,37782843009597784906457105),(897,99517749035069),(901,8449437548707872874653),(902,3481929),(903,1139534415548506272),(905,1878068121400131634),(906,436900845464985608),(907,6789217068525882196125),(908,80273342496875),(909,756685010740740136),(910,1026900988382969956),(911,80273342496852),(912,32040076400018327283007504),(916,9298019301845659697308),(919,3514709),(923,3449175),(925,1544804499565822014),(927,1134987379439861884),(928,1143994578694602878),(929,269902968640626434002379194396),(930,4686035992510108131383),(934,963850593599782998),(935,819735405523927094),(942,1035908187637710950),(945,141303955308668),(946,3449189),(947,3481957),(950,7748727289405614060789395989651518),(952,3449191),(953,3481959),(954,53332153065494),(957,846777897163538601),(962,1008886589873487968),(968,136354073264332),(969,8412679167448890220630),(972,11363649245956354228265),(973,139104932896956),(978,9297978721614351212598),(997,1842030525804879918),(1001,136351858475049),(1016,127006881996969),(1020,999917328870719511),(1023,1144039658134085701),(1028,15503900835),(1030,4685743240939995267094),(1032,1040457420152053892),(1035,7181353014),(1037,140204444541154),(1038,9408852909568585605265),(1045,127001042673703),(1052,4685936895723636596744),(1066,6652892820490043638813919140708358),(1068,1720444882952609847),(1075,562974695184695304),(1079,76473265944715673285705885),(1080,69823915673428575969886334),(1081,32039670540121858879045636),(1082,436899746759081992),(1084,7221379674953011468425913254453316),(1085,136349240836228),(1086,1032498819066746063026261762116),(1101,9445872503453373743292),(1108,881501563282706316697627066372),(1114,37782842978067640652111918),(1126,140203236565158),(1128,1396149973305188390),(1132,1540287703718486098),(1133,29319845542759644696551432),(1135,828761848849604741),(1136,855785096552554646),(1137,846777897163497605),(1138,1720444885033271358),(1139,1540282755446382614),(1140,114860497212369227316109380),(1141,4095636594410358423596),(1142,3416421),(1143,423386198426435592),(1144,3383639),(1145,1720444885033402423),(1146,3383607),(1147,2547993),(1148,3416445),(1149,4612172460519632535612),(1150,1589839396126687324),(1151,4686036004055785652309),(1152,4612235513113774637133),(1153,923346238124040346),(1156,563017030878871612),(1157,1265563178176782358),(1159,1860056471401062422),(1160,12655038443398636167190),(1163,1148557009912430812),(1164,3383679),(1165,3137917),(1166,1153061709319774398),(1168,130300450209876),(1169,1612349146651205702),(1171,25568968752),(1172,140754199961781),(1174,3579091739247999860758),(1175,3137889),(1176,210562987049040),(1177,9445881510652762488994),(1178,140204713124056),(1180,1148519072331514006),(1182,1148519072331612310),(1183,3416405),(1184,1148554809680838753),(1185,3514721),(1186,8523413684433464918150),(1187,17046683701),(1188,30527664611779644701933609),(1191,2924825),(1192,169881056804944),(1194,14093884496543895789647),(1195,1144014372185038888),(1197,8781690634856698331304),(1198,1153045214162247825),(1201,140754602909886),(1202,1153060608197492924),(1203,9408839381174900383916),(1204,103366442524819),(1205,52289952813443190748561454),(1206,140204444491991),(1210,1013428677844189207),(1211,18790801415),(1213,1153060606586618013),(1214,1139534415614607388),(1215,1139511873076895901),(1216,871547570499917315161912098860),(1217,1148554809681100897),(1218,140754199945385),(1221,3383655),(1222,3948067158065498464297),(1223,1720444883154198590),(1225,20871036936),(1226,9445872513899069612189),(1228,572010484828921909),(1229,114861382656092462492909644),(1230,1531292599561445461),(1231,56628540227591),(1232,37783433323425291303231529),(1234,846779545021554828),(1236,1720444884026351671),(1237,38388006873147058443141158),(1238,1396185707164614694),(1239,571990141716283430),(1240,572025878327312444),(1243,33551602663466231273193518),(1244,309517049787042102961060036652),(1245,1724930340168548422),(1246,3449161),(1248,436899746759098376),(1249,436900846270726152),(1250,9445881522747390787746),(1252,3137847),(1253,38387896201690914952200230),(1254,9445872497403912167588),(1255,136901480063140),(1256,1139514621721690274),(1259,120411020517526),(1260,2793753),(1261,4612235510914550038588),(1262,4612235510914415722556),(1263,1855551774141546556),(1264,1387141674270367780),(1265,101167352160420),(1268,14942434715138039472204),(1269,18790817814),(1270,139102919516317),(1271,175930383720496),(1274,1396149973036736550),(1275,1783483730447679532),(1276,1139514621251829917),(1277,4612163451120884760582),(1278,4686022487209388245054),(1280,77682671420237203461447816),(1282,1783483732595425356),(1283,15385071001765033975876),(1284,77077507489113046001041542),(1285,1914085372674572329),(1287,7674638256168252833927),(1288,3514711),(1290,851279847053607069),(1291,136904231796920),(1292,876597),(1293,32947139744644019507281964),(1295,3579091739247999860806),(1296,4686035998007800537158),(1297,1396185707164639270),(1299,572025878327296055),(1300,279245719435616264),(1301,23689936956),(1302,436900847075967036),(1304,153935319212039),(1306,563017030140674077),(1307,9445804942310728138925),(1308,15034163287),(1309,572010484828921904),(1311,9445868003702574022860),(1312,37782916814591228576940092),(1315,1540300898462031959),(1316,563017030878797872),(1318,127008760733831),(1320,463918595073040422),(1321,77078356174456123116920994),(1322,1040454673789214919),(1324,162730942472230),(1326,3514697),(1327,2695465),(1328,140204712960188),(1330,633902377621617324592161013894),(1331,10469670965),(1332,1531279404817883218),(1334,279253416017051656),(1335,4612235513112969232461),(1336,824256600089084054),(1337,218254266122244),(1338,136904298913976),(1339,1333121018059104264),(1340,1017933926738911410),(1341,633897239723808981262551138464),(1342,735403486688466248008510922790),(1343,114860497536637747409420373),(1344,549700692219197857197966205078),(1345,936844940499099784),(1346,1121497474499854390),(1347,16711950520),(1348,180324605132841),(1349,127008962560166),(1353,1607853794636169276),(1355,1013430327178879174),(1356,1585447395251560456),(1358,1026920776303419446),(1359,3547447),(1361,846777897297813668),(1363,15385147558010427047996),(1364,139103590695076),(1367,101167217918125),(1368,999917328870793351),(1369,2810153),(1370,126457864577158),(1371,12080873557),(1372,71333560125763489279221905),(1373,140202699489376),(1374,1860056471401062438),(1375,69823657410009289765077124),(1376,1121499673590669476),(1377,4686022494356415168604),(1378,9224227824150620029085),(1379,11275468809),(1380,13209454080476299665487),(1381,1121500773102297238),(1383,16980582584),(1384,16980582616),(1385,139648446742613),(1386,100066027806774),(1387,3984951637364395507720),(1388,38387490413869084560539692),(1389,13135667103081949831245),(1390,262474421489161483201370275844),(1392,1724912745834659862),(1393,14610393321811267543116),(1394,9445872497403442348194),(1396,13691822245),(1397,9445746394417134690464),(1399,1715930838569099349),(1400,1153060608063275196),(1401,1819512527802261548),(1404,1148536114761842854),(1405,126458199326803),(1407,1022420481855627428),(1408,124806919266468),(1409,140204712624301),(1410,1540300897656692758),(1411,3800421139085154246694),(1412,102266460979345),(1414,138551150108828),(1415,1031425481885761669),(1416,1076461478293684399),(1418,101717107875892),(1419,1720444885033402462),(1421,117658213859413),(1422,1013430327178879111),(1423,127008962617540),(1424,16644177929),(1425,8301827554674377588872),(1426,1612345298226176038),(1427,1711437685778513980),(1428,8781650092566125265041),(1429,1121500773102297223),(1430,130857387729094),(1431,77077507502626044578029774),(1432,1720444885033402430),(1433,1135007172124975158),(1434,9445881505702812680354),(1436,9445881505701738938530),(1439,136901815623861),(1440,14906410433264178659372),(1441,218256749289476),(1442,93702081476068455144038422),(1443,1333122117302255623),(1444,860284847150874779),(1446,906280312266797301755026128942),(1447,195720251220053),(1448,1878056576125411364),(1449,118209647976595),(1450,1396172513025081391),(1452,1148556458747240655),(1453,17114800344),(1455,936844940499099788),(1456,4686035998008270356542),(1457,572010485097603134),(1458,1531277205727518788),(1459,13691822215),(1460,170428463505427),(1461,17114833071),(1462,1585336894333083733),(1463,999917328870719671),(1464,51509735027116656698627264127892078596),(1465,572024229194088508),(1467,77380661294716892325626013),(1468,9187491980683735875782),(1469,8523395679932774629508),(1471,27447959558),(1472,7674638256168252850309),(1473,9445881522749269713084),(1474,175930383654953),(1476,14094708658021262041135),(1477,1477236208819634217),(1478,175930249420817),(1479,828762948696924326),(1480,3137817),(1481,13023973324872827199510),(1482,1585335794821406800),(1483,208924121587772),(1484,2031645),(1485,208915598762076),(1487,208915598639163),(1488,1720444884831576111),(1489,101167352012950),(1490,162730472685573),(1491,1072093856864103878751494266921),(1492,1148544913942167758),(1493,572025878663061559),(1494,8117414157133615865989),(1495,14811038588914363713847305),(1496,1639378441399271473),(1497,14611532850166615474222),(1498,562984042241646614),(1499,31133566403654604560826376),(1501,139103322087600),(1502,14020966716625669029933),(1503,1878069770868924493),(1504,8523413684433464918167),(1505,15385147558008749203492),(1506,1139534415615606868),(1507,981897982156013608),(1508,8781713155606768435381),(1510,140203236532443),(1511,1135029716073300092),(1512,1148544913673683120),(1513,1603340847884836932),(1514,210015244607582),(1515,67102135271651103980306574),(1516,999917878961037335),(1517,136904298635433),(1518,107606942186589563183054925),(1519,562984041973194774),(1520,1612345298225651719),(1521,21476384830),(1522,72241841135667322746634374),(1523,14094897809210108289103),(1524,175930384293947),(1525,14020088513050138288205),(1526,15237402456538739040278),(1527,1153045214363517085),(1529,107599010086635118155767844),(1531,125354795368533),(1534,1148555359436914878),(1535,131407076188294),(1536,175930383761463),(1537,14094897809208564785231),(1538,968378385771675814),(1540,1945624866200600631),(1541,14094852773212156780599),(1542,80273342496821),(1543,140204712927439),(1544,1711436584253612092),(1545,1148557007630278818),(1546,1139547610023649464),(1547,932341890627543180),(1548,127008023109777),(1549,14021056788617746849869),(1550,32947139744651717431099436),(1553,9334908288592877338781),(1554,127008961519655),(1555,1819512527466668073),(1556,1153060608197230779),(1558,16980574295),(1562,1153060609606852828),(1563,136347831246941),(1566,75264155635147806638129303),(1569,139103522553943),(1570,6308945927),(1571,37782510954696409709248534),(1572,62870636653085369849487496),(1573,125909249466541),(1574,1121527164602957921),(1575,129757876101284),(1576,628924319453546936595252944936),(1577,17114800312),(1578,129757876101316),(1579,824251100920053800),(1581,27179786246),(1582,1121527164602982497),(1583,224868919058487),(1584,5755947168027520958526),(1585,1319612970976264268),(1587,46525555980964327598690106152449400850),(1588,633902377436978729476234248354),(1590,210561845985288),(1591,6936754982421794078865),(1592,1603340847884836900),(1593,563003285842878486),(1594,1711543788650594349),(1595,193520556744781),(1596,1540278906820018231),(1597,1126026915805282482),(1598,4686035991408918585373),(1599,572025877857493021),(1601,140754602934447),(1602,8302034753247350751377),(1603,9445746397716004733073),(1604,123315119551120691188842572),(1605,1153061709118496990),(1606,9445881514501254799550),(1607,1153061707440578750),(1608,436899745953357832),(1610,140754602811582),(1612,153937466695687),(1616,279256165937201174),(1617,3579091739247999860791),(1618,9408843893572164190248),(1620,1720444884832075831),(1621,1040432131183337622),(1622,34088082022438),(1624,1040457422635303047),(1625,122113314174698170788184105),(1626,999917878962151559),(1627,16711950552),(1628,16711950551),(1629,4686022494356817502246),(1630,1076474122878681250),(1631,3210102802482377187336),(1632,1396185707164614678),(1633,1396185707164639254),(1634,9445872513349582553256),(1635,1139536614907093149),(1636,18790662161),(1637,1616862088905768998),(1638,139103657705574),(1639,1130525566757953671),(1640,9445804952206936891567),(1641,127008962543780),(1642,1400686560898859058),(1644,1396185709312139317),(1645,9445881507353825247377),(1646,1139547610023649437),(1647,4685968444013859700798),(1648,7563957791726800871560),(1649,1139537164662710374),(1652,138548935098453),(1653,1153061706299728048),(1654,999919528296767638),(1655,1148518522240155798),(1656,126457663250599),(1657,16912449565),(1658,175934679687228),(1659,3800484193329906098198),(1662,1477228511097069575),(1665,9372080965826292457557),(1666,175930249560117),(1667,119860593524820),(1668,9408654726442077364369),(1669,633901773380108981306104496285),(1670,1040432680737775752),(1671,1153051260938985617),(1673,9371513496330056687701),(1675,4686036005155297280085),(1676,15385147560759206117436),(1677,139104932856022),(1680,136903694655657),(1681,1603336999258464292),(1684,470472832268456805746699124823),(1685,1153060608197550268),(1686,1153060607526084765),(1687,563017030140936221),(1688,31133566489221897969254408),(1689,27917467656),(1690,1153058408301519029),(1692,188022327394323),(1696,13209264929289064030255),(1700,188022797295635),(1701,1540287703248683030),(1702,828761848916811933),(1703,15385147574503101579341),(1704,732948758531360015135107252228),(1705,9297861653862831333392),(1706,1148555359436914863),(1707,13208332683068834242601),(1708,9445746397714998100125),(1709,1711436586065559597),(1711,1603336999258103813),(1712,314468810017979606455237853228),(1713,193520556818509),(1714,59152836575139768046038293449271525420),(1715,141303955292244),(1718,307041169708493863709275947036),(1719,32038674249289996760563716),(1722,176474837819428),(1723,1008926177124515936),(1726,1477234009930588228),(1727,1130472232456798237),(1728,1278005),(1729,14610298741271156154444),(1730,1648378493358686257),(1731,32039855016569794759639046),(1732,1396163717401862197),(1733,2576128491667288936079659561762860),(1734,130857387704455),(1736,4685936921012873895977),(1737,224855966539780),(1738,1062975419832369284),(1739,3800484193329906098217),(1742,436896997912526856),(1745,1819524075560099884),(1748,67102983902946036691419280),(1749,15385147574503235821645),(1751,1612356293946564646),(1752,193520556802125),(1753,193522435891277),(1754,175925551824943),(1757,127008962699471),(1758,13691822217),(1759,56630687752233),(1760,123625283092460846325055492),(1761,1139548159779184797),(1762,115465033918169381509677135),(1763,8781690558432586162184),(1765,1711436586065633325),(1766,12544240884268099321933),(1770,77380661411830276464230557),(1771,1477237308465381417),(1772,940944446718709457690255130700),(1774,1153051260939264175),(1775,208915598770235),(1780,208924121587765),(1781,14610384314611744284750),(1782,9335079443514820132892),(1785,127008761045158),(1787,1878056576125411410),(1789,1035947774888738918),(1790,1153061708313157854),(1791,945824577910272770929064509484),(1793,125909249401001),(1794,175925551816745),(1797,1819512527668027438),(1798,756690507694317608),(1800,8153915791976446951432),(1801,1603338098971279396),(1804,1040457421158785193),(1807,105015642783906),(1810,1387164214124494893),(1813,129661980104098594337513557),(1815,1008906931979452512),(1816,27448221702),(1817,262470492369558265114417881106),(1818,309517049787051114009947897879),(1821,9335065933273747808416),(1823,9371981886633818906665),(1825,136351724003460),(1826,1040435979809603719),(1828,123155772080213),(1829,16644276309),(1830,1130507972356915350),(1831,1139540463332327612),(1833,3911115114327367581702),(1834,125909249663172),(1835,1400679964164792358),(1836,1720444885033271343),(1837,255045270354460631542750691368),(1838,562984041838952484),(1839,9664364553),(1840,572010484829167671),(1842,1603340847884836949),(1845,1139530566855147724),(1846,1022439175701061830),(1847,1148544913740849359),(1849,56630687752199),(1850,314474552821487180410968842286),(1851,140203236565127),(1852,123315045764145496264917068),(1853,999917878962077875),(1855,5387052824449413554269),(1857,139102583701558),(1859,6490685541978626338274667506532393),(1863,2924897),(1865,923334141616988300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x228420a80a50851 0x9c407d80ea814b 0x20fc02f800701a6 0x112c26e88a10086) (w 0xb1a021c08b0176 0x37ac21480a508a2 0x24fc06180b914e6 0xda402188e70e6a)) (q (w 0x233c06980bb06c6 0x228404181e3082a 0xe4a021c097000e 0x6746f9408b8c7e) (w 0x10a052caf1012f 0xf7c58f40bb9972 0x7d41328a7910e2 0x312c6dd8589142a))) (q (q (w 0xe429c8505104a 0x31400080430856 0x1d0205dc0bb115e 0x3ee4718969032e) (w 0x30f41bd80f90e81 0xbec02a87f10ca2 0x209407d8301142a 0x415a8acf0086)) (q (w 0x10e05d883f018a 0x204470c80271401 0x2b4a02ac505130a 0x166c28d40438086) (w 0x10e02188908177 0x19fc47c86f51779 0x2ed207cc2f10cf2 0x179435440fb8626)))) (q (q (q (w 0x7c06a40ef81de 0xbb412b8e5d1942 0x41626c8b7a81ab 0xa241d484ed14f5) (w 0x17542eb8505000e 0xa4c0508296828b 0x51e2c88c8c8143 0x77411e89490abd)) (q (w 0xf7436e89b70efa 0xc3c3108453077a 0x8046b2417b8c02 0x2c9c5cb817a832f) (w 0x178404c87a90f6e 0x15da04cc2ed04ae 0x126024895b03d2 0x2620bdc8790001))) (q (q (w 0x206c02180998632 0x7762fc80070a46 0xc640f3c9410085 0x17e404c42018622) (w 0x21f416e8d188133 0xd3c416420588f2 0x87631989c4841f 0x4c603d832f0261)) (q (w 0x4c42a88a1518dd 0x1ac2a8423d81e2 0x2bca086c131021a 0x2fb4376427798b6) (w 0xa2e061828a855f 0x1cf4376879d153e 0xc640698c7917da 0xbcc06342c7882a))))) (q (q (q (q (w 0xb2600583ac818f 0x18a2172ce0d1079 0x31c3f0430b89b6 0xdec2a040c78bc2) (w 0xdbe06984f0865f 0x1f121bdc2f30fc1 0x224a1b7c89506de 0xe441943898f26)) (q (w 0x276407543999146 0x29cc6f583a194d2 0x2e465f836306d2 0xd3444a43a98186) (w 0x3ac5188030869b 0xc602f86790e12 0x334a1d6cbc10889 0x337a14dc1750536))) (q (q (w 0x317c633839b07ea 0x90474343c596c6 0x1bd44d48625067a 0xc6433b867f1232) (w 0x27ac06583c487b7 0x394a1edc31907b6 0x1d1453783690966 0x20c420a82c70a9e)) (q (w 0x2eac4518883114e 0x407b83890bc2 0xeb673683ac87cb 0x32a41f6c3dd0d55) (w 0x24fc5df8919133a 0xd8454487090e0e 0x10ac14484a7075a 0xb621d6c34f0bc2)))) (q (q (q (w 0x26745448b8b07a6 0x1a0449f8bbf137a 0xc3c3db87af0f62 0x229c418834f075a) (w 0xeb600382b91106 0x23d437a86bb0679 0x6433b867f1686 0x19d41cd8b7b18be)) (q (w 0xb8c25384b115c6 0x2d8c51389fd05e2 0x255c23c85e1012a 0x1fcc41b882d107a) (w 0x10ac1cc83ad0072 0x34845688cb707ca 0x175431c80430512 0x2dea00cc0070002))) (q (q (w 0x166c627814b02ea 0xeb625385d518ba 0x32408e84f10f85 0x16942d3802b004e) (w 0xa6c28d8cd319da 0x36ec2828b7b02ea 0xc64418880b094e 0x1c6908cb7075a)) (q (w 0x4762ea86390086 0x9f405f811b0fc5 0xf2c58f83c7189e 0xa6c6bb8b7b0aca) (w 0x23e414580c913ae 0x1edc3d786f7153e 0x220c4538831061e 0x2b4465b880b0572)))))) (q (q (q (q (q (w 0x10c0038d210bb6 0x4746dd85d50c72 0x354c526809e8517 0x27e35b811b0682) (w 0x27c55f80c91689 0x2a7c340894309c6 0x1b843db87b5048a 0xf1c01583190c4a)) (q (w 0x345c41e409f86ba 0x9f40fa809f105a 0x3154627814b02ea 0x168c2c485a10b36) (w 0x4741458c5d0af2 0x10c69085db15a2 0x141400385d50c72 0x23c063409f86a6))) (q (q (w 0x1c5d58c5d0af2 0x20242ea86390086 0x400c809f01ee 0x23c596411b95a2) (w 0xb1c05f83610fc6 0x224c44188a71062 0x27c40480f70236 0x175431c80430032)) (q (w 0x1c6908cb715a2 0x309463c40198002 0x1ec454f8737052e 0x34c18c8ca90f6e) (w 0x8e43db408f800e 0x34c18c8ca9011e 0x125403b408f800e 0x31a03bc1390222)))) (q (q (q (w 0x7d40588077011e 0x15e42c3858917ca 0xd4c40480070512 0x206c02185e1056a) (w 0x141400c844b150e 0xf3c0a240778002 0x191428280070512 0x146c3248cd2811f)) (q (w 0x2f9403b800504fa 0xad41c982b9011e 0x1c1448a870c8a 0x6422585050002) (w 0xbcc07a87e280ef 0x155c2b289091aee 0x8c411981351792 0x10f421d85e10632))) (q (q (w 0x14e429e895b14aa 0x14140038289165a 0x64224800100aa 0x1f8c50a83de811f) (w 0x29e46bb8b1f017e 0x36ec2c481f504ca 0x141415c808f06a6 0x112400088831016)) (q (w 0x1dc02a808b0032 0x281c01840558002 0x11b42e286130aae 0x29542c3889b0a76) (w 0xc140ef8d2d1aee 0xad441880bf0fc6 0x42918acf0c7e 0x228c441834f0856))))) (q (q (q (q (w 0x1c00c844900aa 0x161426c8dfc8063 0x29b203bc6391036 0x5fc2e5808f8ff2) (w 0x35ba04fc5410a76 0x2e145b48a310186 0x1bdc54f868117d2 0x15e404f40b18632)) (q (w 0xc3c6548361094e 0x2c438887b71512 0x10c2f0831903ca 0x229c418805f00ee) (w 0x6422488a3069e 0x1aaa03bc2b9000e 0x87c4f786ef177e 0x32a41ee822111d6))) (q (q (w 0x1edc4ce8dcb061e 0x31e2f087310f52 0xc840ec85cd03a5 0x25a447187850346) (w 0xcf419c823b05ba 0x10ac29180c70dee 0x314c0218319114e 0x40038077056a)) (q (w 0xae400c84491146 0x6422488830062 0x112c00c403180aa 0xea2063c03100ef) (w 0x1054069811180be 0x161c5e3411b869e 0x13ec6ac848f147e 0x44a08ec13d081e)))) (q (q (q (w 0x83451f82cd1692 0x10c2c283e717a2 0x47425384eb0a9e 0x17e4003840f027a) (w 0x35c14e41138c8a 0x2efc478899d18f2 0x105433c8677127e 0x10544fd8a6881af)) (q (w 0x22a208ec36906c6 0x1a5c08d82950b7e 0x148c0618c5b0d22 0x2a7c1b4834f01a6) (w 0x47439687670e62 0x44c3dd411b800e 0x2a1c40482b50fae 0x10d439c870d1512))) (q (q (w 0x406b8cc90236 0x2fc20a80d30032 0x1c0a06bc007069e 0x14545cb825502a6) (w 0x105447688f90e26 0x152c2a68547069e 0x129c40e80428227 0x33244738ca90f92)) (q (w 0x44c33c87350f5e 0x15243f4855308da 0x2fc06b85470a9a 0x1c06985f90002) (w 0x2f6c41740d7882a 0x35e00080d7006a 0x20c01a8985105d 0x406b82b90c82))))))) (q (q (q (q (q (q (w 0x44e5ed800081af 0x321a08dc64507d5 0x4e41b784a7008e 0x46c02183190a9e) (w 0x1c05f87e50c8a 0x44c419808303c6 0x15406380d7112a 0xf9c02140478062)) (q (w 0x31e00383110632 0x1c44080d31a65 0x15e460440d780be 0x206c0248a9f0086) (w 0x16fc2db85010526 0x12606380070512 0x2a7c02187b711e5 0x16ac05085790b0a))) (q (q (w 0x31c00385570ab6 0x5644c980a08227 0x1246af81130a22 0x22140da88890bf2) (w 0x13c43e0840f00be 0x1c0698645018e 0x16245e28ae48093 0x12415c8dc70b0e)) (q (w 0x45438645018e 0x17c00388811006 0x12606b88ed1106 0x220c0248bdb1059) (w 0x402a8031008e 0x137451c80188063 0xb5c48140478062 0x36ec0088cb1142a)))) (q (q (q (w 0xd4c0fa826514f2 0x112c62e85890002 0x141401884dd0032 0x1242e38ac48093) (w 0xd4c0fa8265142a 0xc462e85890002 0xd0c16b80b28093 0x1244a28439087a)) (q (w 0x7d41328a790536 0xd4c28280070512 0x642258dbb0002 0xc462e858909ba) (w 0x5441ae8cd28093 0x12602480090296 0x1bd402acba113dd 0x317c33b867f1232))) (q (q (w 0xb8c25886750736 0x2d8c4d889fd05e2 0xc6423c85e1012a 0x20cc41b883d105a) (w 0xc400080490072 0x26b2024c047000e 0x24fc47a84290b82 0x1b92050c6790cee)) (q (w 0xce40fe8b89057e 0x2a7c1df891913de 0x1d7c3aa87530dee 0x317c1cd8c7707f2) (w 0x171430985570142 0x226c29d817f08da 0xf4452a8587014e 0x2f1c41b8b63041e))))) (q (q (q (q (w 0xe418c8833105a 0x18fc18281df1a5a 0x112c02485f90116 0xc426e80190002) (w 0x79c003804701fa 0x2d4c1a340478062 0x3434328803f0896 0x640ce87f1012e)) (q (w 0x11c00082b509ba 0x68c197403f8062 0x3532024cc4d068e 0x11c00082b5007e) (w 0x5b405d8c5c807f 0x44c280310a0a 0x112c5a98048808f 0x646268b0102d6))) (q (q (w 0x415a803109ba 0x1242c48d4c8093 0xe22024c001056a 0x640008a3909b2) (w 0x186c094804909ba 0x3952059c0311306 0x107c22540d79206 0x46e00882c88227)) (q (w 0x44c06b811d8836 0x137400c850518f6 0xb2c00082650062 0x35e01f82d305aa) (w 0x20dc41680950789 0x2da406b80390732 0x32a43db8a9f0d02 0x42bc85870662)))) (q (q (q (w 0x1c144831109ba 0x1784018803f0092 0x16a206bc0b30086 0x19e4050893f031a) (w 0x12c433a839b18be 0x289c4fe82e305e2 0x20b45b18479012a 0xe41cc8837041e)) (q (w 0x42f080d718ba 0x124003831109ba 0xc40598043007e 0xebc08e8c7a8143) (w 0xf6c13282d514f2 0x317444785790662 0x227c01c8dbb0a0a 0xfc000883d1196))) (q (q (w 0x10c00382890092 0x28605080310166 0x306426b8ac7013d 0xe45e38a550b0e) (w 0x77c1c98d2d0896 0x6400080a10c7e 0x1c188803109ba 0x6451c803f0092)) (q (w 0x1da00cc03109ba 0xf6a01fc03109ba 0xbcc1f483f90fd2 0x1bdc4a1833909d2) (w 0xa8c65487b70f6a 0x1fb2024c3190bc2 0x10a024c04919e6 0x6400380490252)))))) (q (q (q (q (q (w 0x22c0188c5d0af2 0x401f842b0072 0x6430540398062 0x1aba01cc039105a) (w 0x27f44f4877b0432 0x25416e82e305e2 0x1fa418c8a270bc2 0x28d201fc0bf0fda)) (q (w 0x22e4024c3190bc2 0x11e432f40778fca 0x1f7a01fc077007e 0x10c01f8d670092) (w 0x1c0238c53159e 0x261415a80310032 0x94a00cc0390002 0xc600c8271051e))) (q (q (w 0x18fc2f780a5056d 0x9c40038289159e 0x30643e040398032 0xe423683730cc6) (w 0x26bc05e82dd0fbe 0x1124441880304ae 0xc451186d51286 0x341a01cc019000e)) (q (w 0xdcc685856913da 0xa2415b80bd0fbe 0x644018271000e 0x5fc053863f159e) (w 0x6406280310072 0xfe06280188073 0x11e02183b71305 0xfc22488830072)))) (q (q (q (w 0x106a018cad10062 0x35da01cc38704da 0x189c021404989a2 0x17840a48cc280ef) (w 0x27e062882c8117 0x2ea050c47d0c09 0xfc44740a582de 0x9b403b40318062)) (q (w 0x5a434181f50632 0x10842cd851b02a6 0x1c00c82570e3e 0x141404b880309c2) (w 0x14142ea80a500ef 0x31c0878042812f 0x146c2ab80a51036 0x141400c82ed02de))) (q (q (w 0x159401c40a598ba 0x200c2828dbb1c06 0x10a01cc4e10e3e 0x2a2c18c843b03a2) (w 0x54c0b481cb0d06 0x1dc2eb80390a36 0x95c4018097014a 0x64176803f000e)) (q (w 0xe662e85050062 0x141401c81dd1059 0xe601f80310032 0x11a03bc201000d) (w 0x25dc14b40478bc2 0xe6c50286591686 0x180c286847108fe 0x222402389090142))))) (q (q (q (q (w 0xbb405b8e5d0182 0x1bb447a800704ae 0x19ec4de86ef11f2 0x341437a89430de2) (w 0xe444280770032 0x6201cc031007e 0xe601c8cb90052 0xe601c82530031)) (q (w 0x1a01fc05701d5 0x286400c4047816a 0x1b341de8b2680ef 0x12d410f88f9136e) (w 0x153c04586cf0966 0x34c176880d19b2 0x1c00c85230bc2 0xe4018804300ee))) (q (q (w 0x10e01c80470063 0x314c02181c31575 0x284421b83610b0a 0xf9c1888d890daa) (w 0x171464584a70032 0x1c06986391036 0x314c15b80310072 0x1c00c82710512)) (q (w 0xad400040078062 0xc62f08a488033 0x288a01cc31917bd 0x2abc63440439cae) (w 0x31400082b104c6 0x6c2023c7f30c76 0x9ac15382a90652 0x2e0203bcc570e36)))) (q (q (q (w 0x304c000408b9612 0x2865758bc6812f 0x2f1a052ca9f13e9 0x3292053c4cf09aa) (w 0xa0400040b389b6 0x63c0c8809c816b 0x31e60885d08177 0x12f206bc3670325)) (q (w 0x305c5e3410f8986 0x34245f78d5900d6 0x4f42668c830aa2 0x2fc3dd87d7081e) (w 0x439e86811992 0x1fcc04f80d318f2 0x1054003883506ce 0x18aa089c82f105a))) (q (q (w 0x27da08ec58d19a2 0x318c454412996aa 0x24fc476899d0186 0xb740258d22828b) (w 0x15b439682e70ece 0x178c20b806f049e 0x1b0c6418b3916ca 0x5143aa86e9094e)) (q (w 0x48c0e383ff0f76 0x1fcc41b820f0a06 0x186c2158007106a 0xebc416809f08f2) (w 0x343c59c406f8c72 0x1eec1f984a71906 0x1d543318b950dd2 0x14820a2c4790fe6)))))))) (q (q (q (q (q (q (q (w 0x7dc0b9855f14fe 0x40626c81008293 0x1fcc62f877f0292 0x23e449f883308f2) (w 0x36d43584149828a 0xf542da81cf0476 0x1d7c5ca86e907e6 0x19fc34080f90dea)) (q (w 0x51447c8b9f0292 0x314c2b282b11052 0x27c000806f1066 0xebc41b882d08f2) (w 0xd5c491406f8c72 0x1ec41c088ed0ee2 0xb8c56c86210f5e 0x11e42f089b105e2))) (q (q (w 0xc440a68956828b 0x12ac25889e9028a 0x441684790152 0x20dc037883f013e) (w 0xebc0038835107a 0x34c2b0882880df 0x11c414841498192 0x1cf4340803e829b)) (q (w 0x2e456e8d83086a 0x524639892d0186 0x20d41d7883708d2 0x20f423c8415000e) (w 0xfe037882f105a 0x20a2037cacb0001 0x20fc5aa86391252 0x14402b81431766)))) (q (q (q (w 0x11a40038835106e 0x29c41f405188f2 0x3241b08087088e 0x104c02880eb071a) (w 0x26f405c845f0b82 0x2a7c340893f11f2 0x1d7c3aa87570dee 0x2541a58c7707f2)) (q (w 0x11e40038835106e 0x1afa028c83d007e 0x18e41588263155e 0x29e0728560810f) (w 0xcf45a18d411765 0x1bdc23c80c301da 0x262c3aa88f9153e 0x2f1a076c75f0ea6))) (q (q (w 0x2f1a0a1cc9512c6 0x1eec07f84510b16 0x198c1f983f50d86 0xc440768b950dd2) (w 0x186c26c86390286 0x10ac00388350fe6 0x3b6416883708f2 0x2a425889e90289)) (q (w 0x11e441f895716c6 0x3b441b8007106a 0x20f423480a71052 0x146416803f00a2) (w 0x29e1d384cf165d 0x276a054c671107d 0x3142076c5e308e2 0x20b400388350166))))) (q (q (q (q (w 0x144417803f107a 0x42c1b880028167 0x20f423c882c8007 0x39845ad883e81ff) (w 0x18c2085c82f105a 0xca4588864d0be2 0x98c0a483cd125a 0x1fcc20a84690562)) (q (w 0x42c414882d105e 0x42e26e8bc70896 0xc440a2c6391929 0xbb4338883f0392) (w 0x20bc059803f0216 0x64e41e80ff00a2 0x64c414832d0289 0x42c1768671107e))) (q (q (w 0x20f405980ff007e 0x305a0c9c051105e 0x1eec1048211026e 0x20a42e48701050a) (w 0x18a45bb8311064e 0x162c31c8145010e 0xa0d1c7f3106e 0x40a481a30c9a)) (q (w 0x20d401f810b0326 0x14441780b3000e 0x35fa001c0ff107a 0x18e40a286290622) (w 0x20bc623864d0b16 0xd9c15783388217 0x21c31688290622 0x20d43f985f10c72)))) (q (q (q (w 0x42c5e380a9000e 0x21e000882f0292 0x179406a88f50251 0x20a40fb86ed0b76) (w 0xcb41938339146a 0x20dc31c81430622 0x2a400388350fe6 0xb943eb882f010e)) (q (w 0x14405980ff0006 0x2001c83d007e 0x2d7c4fc403f967e 0x2fbc683897b00da) (w 0x200c20786430e1e 0x21e07e897d0276 0x2054c3010001 0x59c00040b382e2))) (q (q (w 0x3fe138826e81ab 0x2085c27f0001 0x237c00041298506 0x52647080008287) (w 0x20b3c2b10001 0xa1c0004171850a 0x5ae0b580008327 0x20d1c2630001)) (q (w 0xbec00041c384ca 0x5b60b68000838f 0x20b9c1730001 0x9c40bb417582ea) (w 0x72613e800082ef 0x20e5c3050001 0x25fc00041d18606 0x766551800083a7)))))) (q (q (q (q (q (w 0x20eecac10001 0x273c00041e7942a 0x806494800083fb 0x2104c7290001) (w 0x2c3c000421193a2 0x8e657f80008443 0x2131cb010001 0x21f4000426596a6)) (q (w 0x77e0ef800084db 0x2137cb770001 0x1c5c000427d939a 0xa064ca800084ff) (w 0x2141cb2b0001 0x1c2c00042858cae 0xa2e4f18000850f 0x2147cd090001))) (q (q (w 0x34b40004295998e 0xa766e180008537 0x2ada157c9670001 0x1544000427184e2) (w 0xad64b480008563 0x215bca530001 0x34d400042c98caa 0xb3630480008597)) (q (w 0x2169cc4b0001 0x24c0004215842a 0x99e13380008127 0x213ac2750001) (w 0x81400042d586a6 0x8f611e8000840b 0x221a000c10d0001 0xb5e446810d800e)))) (q (q (q (w 0x178431083ed11c9 0x38406d874c85cb 0x16d41e0852085f7 0xb740b843018aca) (w 0x70c0e381708607 0x98e131851c860b 0x79a0d5c2e30355 0x2072000c0010262)) (q (w 0x34ba098c4bf091e 0x91441c43218b72 0xcc609c8d58865f 0xd4e2f884cf0c51) (w 0x255423e84711839 0xd5e2f086030c02 0x2d420f1c08303c5 0xd8e1a788ed17e6))) (q (q (w 0xdac5a38a5f0241 0xdbe02f86fb045e 0xdbc1be82591ae9 0xd5a12cc0c1016e) (w 0x1bb4377891911f2 0x1b341de855e86af 0x88a1b7c2ed0c06 0x1e8c3d389bd1286)) (q (w 0x2fa4358877f06de 0x5541ab8b8506fa 0xbb42f0805f04b2 0x2f843328b468447) (w 0x27ac06080b70ce6 0x88e111815b06ee 0x1bfc2dd8ccb1b5d 0x32ea1abc31904b3))))) (q (q (q (q (w 0x5cc290436f8312 0x377410843718ace 0x18f464743778c1a 0x2a405981708703) (w 0xe260b98170870f 0x20c21c6c63f1989 0x2362028ccb900a2 0xe34028882f082a)) (q (w 0xe4e41687371076 0x20c4322835b0401 0x239441d89570006 0x20b4417846303c6) (w 0x14441d43998c36 0xe4e1c987b10732 0xe4e1c9838d1075 0x1354267856f178d))) (q (q (w 0xc10e8463122e 0xe4c41f87f31076 0xea6305882c8733 0xe644188cb91075) (w 0x11c0898828875b 0xeb441d81138c76 0xe4c41f83991062 0x107c1154393905a)) (q (w 0x1c41d422b8be2 0x27821c9c393106a 0x2c741bf41f983f2 0x1421ccc449152e) (w 0x72c3054051871a 0x146028883a875b 0x20b21dfc0031075 0x20ec00188310226)))) (q (q (q (w 0x242089c05108c6 0x1bb43ce8d4f0f6a 0x352c5f687351422 0xc6420a8367085a) (w 0x20b406981e30bc2 0x20ec2848007106a 0x1444178113107e 0x101441440918726)) (q (w 0xc418882d0122 0x14602884631076 0x24600383a70731 0x44e26184491969) (w 0x361c2f18dd903d9 0x24fc47c84290696 0x2e462d87350efa 0xe4e1b3841518f2))) (q (q (w 0x59c14182871c3d 0x44c41783931052 0x14243f98837005e 0x12542478bc707a2) (w 0x11b424b883d06b6 0x1c41a882d00a2 0x59c11080768227 0x44c003835b0346)) (q (w 0x39cc1c94077905a 0x20dc41780771052 0x123c5e383d10a12 0x20ec0038835092a) (w 0x11b41d48497107a 0x20ec65c882d00a2 0x20c42fc83be80a3 0xeb43cd405180a2))))))) (q (q (q (q (q (q (w 0x14441e809f1076 0xbb40634051905a 0x27e4581407787aa 0xc063cb6b0202) (w 0xe41d87f30c72 0xfc63b82d91051 0xe2c5b2809f0396 0x1a044c5872f1286)) (q (w 0x144c3b587610ed2 0xefc416820f106e 0x20d402888330a06 0xe6a04fc83b000e) (w 0x1a044a18c5f18ee 0x5c2089c76b0ed2 0x39942ab86130b92 0x20a44ab8b630226))) (q (q (w 0xa6c5e381dd07a2 0x20b441b81df0396 0x14441983bf0c7e 0x20fc41d8007106a) (w 0xe06281530006 0x384a04fc82d013e 0x27c38488ed0006 0x20b441d8007106a)) (q (w 0xe0288833041e 0x131c09c83310141 0x20c422480910c8a 0x37aa001c83b0006) (w 0xe3c1c580b900ae 0x24fc38687730852 0x10540f187350e72 0x370204fc3670a06)))) (q (q (q (w 0x29bc1cd869908e6 0x20fc2f084b3096a 0x352c69c8829008e 0xd9c04f8c790862) (w 0x10540f18837041e 0x20ec00388350a06 0x20cc001882f105a 0xefc418404780a2)) (q (w 0xea40018463008e 0x1e440038dfa8007 0x1465a788b2808f 0x21c3ef82e10671) (w 0x1bb433b8cc90f82 0x20c44480d317da 0xc6448e8890810f 0x39cc0c780870622))) (q (q (w 0x21e041836714a2 0x165404fc019159d 0x21e32080868143 0x303c26682fd1389) (w 0x44e40386411142 0x1c666808704a5 0x3332043c0a10b2a 0x16541a680071b7e)) (q (w 0x21ea050c0870006 0x776001806300c2 0x69607381a514e1 0x191a107c05d1451) (w 0x216a141c0cb019e 0xd543f642878f4a 0x23e447442a38546 0x171430942e1927e))))) (q (q (q (q (w 0xd362b1863f0a36 0x6d414481a9159d 0xbf4201837686ab 0x201c2b1834d071a) (w 0xd360da83550142 0xf8c1218c291979 0xd541a6840306ee 0x2842b1838d05fa)) (q (w 0x6d431f88070c36 0xa089c113000e 0x802043c113010e 0x21c42e863f04a6) (w 0x1a945a38206810f 0x72456741138dee 0x21c68d41c98f36 0xe741d3849c810f))) (q (q (w 0xbf622589348487 0xa1a6c0871139 0x5b400141db83b6 0xde01b81e282db) (w 0x2a0c1478c490561 0x12626b804886ab 0xcfc18a82410d61 0xd6e5c287cb0672)) (q (w 0x225a1c6c48113b9 0xd444a4393800e 0xe561ca84b68733 0x2e0a1cecd4914e5) (w 0x1c246eb43a78bd6 0xd040a8835c8753 0x3044076415186be 0xc0e1818d1881db)))) (q (q (q (w 0x53e39f814f0e3d 0x1e121a0c2db0f09 0x27c00182db0766 0xeac73583450686) (w 0x53c1d2839f0e7e 0x27e606871f03c6 0x53a08dc0150235 0x39417d414f8026)) (q (w 0x126263804885f7 0xbda1afca2103c5 0x1ba40f142f78c7a 0xece6d581e2875b) (w 0x22a12fc63d04bd 0x151c50d408b8012 0xc7e2be831e877f 0x30721e0c549136d))) (q (q (w 0xc641c143c58a8e 0xaee25682ba8707 0x8f21e5c74503c5 0x12bc715423d8026) (w 0xf3e23c865a879b 0xdda000c1370001 0x17ec13943778c1e 0x5c2818cf71cca)) (q (w 0x1dcc38681b90006 0x384c28480510e72 0x10546a5873511da 0xa00bc34f03c6) (w 0x3540014051849a 0x6e6159800281ab 0xa126c2510005 0x73400142498492)))))) (q (q (q (q (q (w 0x18e0318002839b 0xa030c0610005 0x2c54001416b82d6 0x6660cc800284a3) (w 0xa0cdc19b0005 0x684001419d833a 0x5a60b480028343 0xa0b7c16f0005)) (q (w 0x64001419f833e 0x7560ea80028033 0x6b2001c1d70005 0x6d40d841ad836a) (w 0x5de0da81768363 0x6a2032c1b500c9 0x27c43d41a9836a 0x5442b18518813f))) (q (q (w 0x27e04f873f068e 0x30340dac16d0a39 0x17fa0ebc151068e 0x1c7c2f080b10f52) (w 0x804080874f0e82 0x1d3a139c09f0e32 0x129c3d48b6f0162 0xd0c38c88ff0bfe)) (q (w 0x1c7c04f85e1068a 0x219c13986390e82 0x75c0bb8e7f00be 0x35dc2ab821302a6) (w 0x21ec65c85190a3a 0xe7c04f8151068e 0x6b20ebc3a50756 0x52c28e41ad8462)))) (q (q (q (w 0x84e1768a268297 0x23ea118cb8d1681 0x9ce1fc847d0aba 0x30346df82010e9d) (w 0xace003875d0c8a 0x1d3c1cfc0d3002d 0xacc0da82010e3a 0x30341a381510c8a)) (q (w 0x1d02159c0070eba 0x9d4629874f1cc2 0x112c3c28c0d0032 0x1d3a1d2c2b30856) (w 0x112c1d28dbf04ea 0x10ac003875d181a 0xec456e42758566 0x1d7c01b8c79172a))) (q (q (w 0x2e406187310e7a 0x31cc20a80fb174e 0x9d438f42b381a6 0x2e8c1a1427590f6) (w 0x1ba425380e516de 0x1c741a782050eaa 0x1c7c0a88347036a 0x32e43c2809f0032)) (q (w 0x9d43a6887b181a 0xd0c5d183448687 0xe6c62f874f01ca 0x81433c875516da) (w 0x39fc04a834f0246 0x1c743c287410e3e 0x640da8cb918a6 0xd1c0a8809f0e32))))) (q (q (q (q (w 0x1d34003875d181a 0x75a1a1c87b04ea 0x1d341a381510296 0x29d41a0414b84ea) (w 0x1d34606887b02ce 0x5460a5834304ea 0x92c1b0844912e9 0xb6c3c2871f069e)) (q (w 0x1c7460682750e9a 0x5443a781890296 0xd0c43d80070eba 0x9141e78aa683af) (w 0x19b453686790666 0xd940eb80eb0a2e 0x17c38f834f0496 0x1c740a8874f0312))) (q (q (w 0x1c3ae83430296 0x27e04f871910f6 0x2c8a0a5cba10d65 0x4f6034824d027a) (w 0x54602881690005 0x33bc19683ef1b51 0x67c04f41d781ca 0xd062e4838684eb)) (q (w 0xc9c09280a90be5 0x1c45e411f823e 0x9240fa4125918e 0x2c04f434380a2) (w 0x244005c0150022 0x112432284f915d6 0x56224810e8023 0x6c2087c4c71101)))) (q (q (q (w 0x17343b6434580f2 0x32415582a90622 0x246447881a105de 0x75e26c81d685df) (w 0x7d21a3c24d03b5 0x9ac13a43878332 0x27a135c93d1272 0x4cc07880f300fe)) (q (w 0x5b4145407f825e 0x309c57988d081e3 0x387c0a440f38482 0x202c0b580d51c5e) (w 0x9060318346825f 0x9d618d857d1661 0x2a4c2ad815f0a21 0x4720afc2f50ab6))) (q (q (w 0xe9c30882110786 0x53a08ec5eb0ad2 0x76a0a7c009001e 0x66c01e81f501aa) (w 0x66e0ce8df2807b 0xa2e249848d0015 0x14645548bbb15d1 0x30d416785c50686)) (q (w 0x158c2fc814f12ca 0xbd64768e64859f 0xddc1a3cd2b1551 0x53e2fc814f02da) (w 0x16d2016c02d02ed 0x14820bbc56700a2 0x83411443a582da 0x752114c58517a2))))))))) (q (q (q (q (q (q (q (q (w 0x100c005403d807a 0xd1603d8344874f 0x99a0ecc0d503b1 0x39e128819f01ce) (w 0x67e12881d103b1 0x171c6678bff087d 0x18c20e8c62d0c5e 0x171408083270b36)) (q (w 0x13640da83a506e2 0x27b42b4800a83b3 0xe044b1800a84cf 0x1f400543ab8c7a) (w 0x2c2018cea879f 0xf4e31e816d0602 0x5c21edc5671b29 0xa021eec51b0b9a))) (q (q (w 0x3c04f42818bd6 0x2a004c0130012 0x17141148e6f0812 0x2f3431e84c51916) (w 0x4741a9800a801f 0x4a2009c2ff0c6a 0x5b40cd81f50386 0x476004850505aa)) (q (w 0x3552085c1c30215 0xa92114c19b0b8a 0x4720d0c1a1065a 0x2f3446683d3039a) (w 0x1b7c1a18a36823b 0x161426683091266 0x6c20e6c63d179a 0x2a41c441b18466)))) (q (q (q (w 0xe260e18a7886a7 0x2ae2140c6370501 0xf7e0e581730ae2 0xa0c074868d1aa1) (w 0x3d400040e9974a 0x1040d8428389a6 0x34640c386068083 0x6b20c3c47911f2)) (q (w 0x17fa0d6c8cd1cee 0x163410841b1877e 0x2eba009ca610026 0x114223405b80b6) (w 0x5b4001404599e2 0x3e004800e87c7 0x4dc67083cf0145 0x152465488168147))) (q (q (w 0x101c00543cf8a9a 0x93467080a307cb 0xf9e7278aa88147 0x135c0838e930015) (w 0xca403d84610256 0x4dc07289f9060e 0x2f5a083c00913da 0x101c03e802309ae)) (q (w 0x8e004813701ca 0x12ac1fc835b0735 0x7dc13483868257 0x8721adc2a70556) (w 0x1fa10ec00909b2 0x24034806b064e 0xbfc133891680ff 0x28e09b80a284cf))))) (q (q (q (q (w 0x1b843db821b0149 0xc64258857f0c4a 0xfd42bd8cde814b 0x300c564421b8962) (w 0xe1e3af87770f6e 0x2da4712805b1531 0x29744a1833d16aa 0x1da437b8a9f04f6)) (q (w 0x16e12b8bd30ed6 0x1d1c27387cb1455 0x122c25883f5014a 0x1aca052c3191ada) (w 0xcf425282e905be 0x1ed437b89430672 0xb7e255898f0f6e 0x2482174c0c51119))) (q (q (w 0x2c2c785ad00b6 0xebc1dc83bd13da 0x222418c82df014a 0x216c13382d71122) (w 0x17bc0dc82190492 0x17e4236863f159e 0x2417480c501fa 0x3040f7405b9b02)) (q (w 0x29618c8039004a 0x7be02d8c3711a5 0x2d0a133c1b918a5 0x103472f85730182) (w 0xfd41b2856d0b6a 0x258c33a89f70016 0xc4418b8313028a 0xb7e0fb86391112)))) (q (q (q (w 0x2d0c5b8868501dd 0x32c00f818f11ea 0x2f7c72e82eb0dda 0x7e17682571a0a) (w 0x4040fb805105be 0x11c423e8267050e 0x120444886391112 0x16c16b800908f2)) (q (w 0x2602065c47903de 0x7d40fb8dff125e 0xa9c15582690332 0x9418883150636) (w 0x368a012c0090bc2 0x3be004831106b6 0x29cc4de836b0721 0x30405b86f100ae))) (q (q (w 0x27a457180ef1a0a 0x6e4072802509be 0x11c423e80a510b6 0x32c16b84791112) (w 0x1482012c47903de 0x1442b3816900ea 0x7d413482a680eb 0xf82065c0091c3e)) (q (w 0x3932012c05b004a 0x18b453285c7008a 0x1c19680e5028a 0x6a462940458c72) (w 0x11e444883b7008a 0x16c052822280b7 0x223421582d71112 0x16e012847908fa)))))) (q (q (q (q (q (w 0x1462052c6f7040d 0x30d42e28aa9005a 0xb5a0f7c563005b 0x8744484223818a) (w 0x41c3e04269911e 0x155c2558619094a 0xe1c56d8c711ada 0x44c42d875f0ed6)) (q (w 0x3f423680b71b22 0x140c0ad888f1112 0x9a62368d6704d2 0x9a444289210059) (w 0x223c6b385ef03d2 0xba4111800908da 0x96533802500b6 0x112016c63f03dd))) (q (q (w 0x16e0d4804589b2 0x2292012c0c50049 0x102404641ef99c6 0x5432280910016) (w 0x9423688830892 0xe0b78002811b 0x314a046c0c50119 0x43c27a405b80b6)) (q (w 0x1914048800b0812 0x220c224842b002a 0x234012846d04e2 0x38ec0054015911a) (w 0x190c26381390662 0x560628014804b 0xbdc31e83310015 0x216a046c22b0272)))) (q (q (q (w 0x43e16b8885070a 0x32e06581990555 0x5be4618479110d 0x2552111cd031121) (w 0x3aa134c3f51262 0x36c202bc0571686 0x2d0c37a8ae31286 0xc646508339145a)) (q (w 0x138c03b84e884e3 0x1a0447c86f50ebe 0x4aa03bc6790cfe 0x276c3d483f50dee) (w 0xbb42f08b2713ba 0x8c4eb800a8257 0x173c02082ac85bf 0x7d2020c23f16de))) (q (q (w 0x240f341f58012 0x8fe004832483cf 0x2cd2108c0090421 0x2404b42ad8012) (w 0x9be004826e812f 0xa3a13fc00904fd 0x24437428f8012 0xbde0048e1e85d7)) (q (w 0x2a02158c0090561 0x2415b43258012 0xd6e0048460856f 0x2c22193c009064d) (w 0x2408243658012 0x97e004825e820b 0x2080c0090201 0x241bb40018012))))) (q (q (q (q (w 0x31e00480c686ef 0xd0a1aac00906a9 0x2401e43438012 0x76600481d8807b) (w 0x73208fc009023d 0x2414141cd8012 0x2600480128507 0x4ca009c4c706b5)) (q (w 0x172c55840418082 0x2554497849e870b 0x1060728040870f 0x76c29083c91b79) (w 0x7a4028856702d2 0x7540c181da83d3 0xee606288868307 0xee21dec1070f35))) (q (q (w 0x9c444843c9800e 0x95c06280c11112 0x1e6c17683e084e3 0xb421f5c27105ba) (w 0xfb61f58acf0372 0x7a417b80e50195 0x32e003886b0372 0x3941fc89e901dd)) (q (w 0x17840dc89dd13b6 0xbb44a389b110b6 0x205c1f680cb018a 0x32e4014842b07d6) (w 0x36041de87c08197 0x1e6c16e869f018a 0x7a60658acf0352 0x251c095c12b07c1)))) (q (q (q (w 0x10ac1f5881703d2 0x32e65c80290196 0x382c2be818f0085 0x221406080b7045e) (w 0x9c40628257133e 0x1c50c82d10772 0x251c0658acf0372 0x7a610983e08087)) (q (w 0xc6c1fc84ab0ce9 0x27744ed815f062a 0xbb42f089b1070e 0x314442888f0a06) (w 0x251c0f488170792 0x10e065842b0086 0x57e0628cb91105 0x31408740438086))) (q (q (w 0x1862087c2d10632 0x155c083802306e6 0x1dac3318c710f82 0x22140ad81130ebe) (w 0xee40628d81016e 0x32c003810f1432 0xba431f80150086 0x7a440b812a8197)) (q (w 0xba4021842b0196 0x1f9a065c947002a 0x1f7a083c1ef017a 0x112406280bd0a5e) (w 0x1f02087c63f0052 0x112432280c512ba 0x1ea437b865d0052 0x43c15c82ed164e))))))) (q (q (q (q (q (q (w 0xba402180cb128e 0x254404d4029802a 0x1d40bb82dd07e6 0x40412b850903ee) (w 0xb4412b83b9133e 0x18e40038c530372 0x3406e8a088087 0xf0c24e80af01fe)) (q (w 0x7ac028856b0b6a 0x6e417f8101018e 0x137431c8acf043a 0x3042006c0070a0e) (w 0x28b400f86ef11f2 0x2dc1178af31a0a 0x223c06082ed017a 0x7e12b899f1112))) (q (q (w 0x31400f81f70201 0x341dc826705a2 0x16c31c80070086 0x57c17480150052) (w 0x264461400d85d2 0xd14099401590c6 0x17b4642401f853e 0x53425683a28053)) (q (w 0x11f41d1404386ce 0x12bc3388269188a 0x2c8202dc2ed0bc2 0x28a04cc04d0146) (w 0xfe41d1409b83ba 0x291c052873c815f 0x23bc4e180cd015e 0xaec1b384af188a)))) (q (q (q (w 0x137c03b40a580be 0x1de02f89eb0ae6 0x18f419683310755 0x18f42268cda818f) (w 0x1d0c30040cb881e 0x160206ec5e1164e 0x121c58b8dd7072e 0x24644de83591786)) (q (w 0x1bc40f281550aba 0x368c01886ed0dde 0x1bf43a38c2706fa 0x192c5bf822f0f02) (w 0xc5406280c1016e 0xbb46228b730636 0x26ec30f40318bc2 0x43e4758ac281ff))) (q (q (w 0x44e2408321143d 0x159c0d98b670a41 0xf6a095c15102d2 0x15e459841518602) (w 0x31e26680c682ab 0x14da043c087113d 0x34c4cf8775015e 0x9cc4fb40af84ae)) (q (w 0x30405b8a730086 0x34c4cf829901f6 0x2702021c2ed04ae 0x3720adc47d07f2) (w 0x34c01c40dd91f2 0x9ac06d809e8073 0x9a20afc26b01c2 0x3412941698962))))) (q (q (q (q (w 0x6ce0dc85d682ef 0x28443db8c0b1105 0x5dc66c86d5153e 0x30d42e28aa883d3) (w 0x223c17e889083d7 0xba40f4800d03df 0x10c63980ae8427 0x231446788af06ce)) (q (w 0x63c123404381a6 0xcd46648163164a 0x1bb433b86c10ee6 0x2bcc6c48bed0da6) (w 0x95c4cf836701a6 0x12b44b582ac82c7 0xebc56e80af094e 0xc5c0a289630016))) (q (q (w 0x31cc06080b70622 0x220c4488bdf01f6 0x34c10988871112 0xba4003817703d2) (w 0x2f44be40af90b6 0x51600680a1059e 0x1bb436081f90669 0x133415641e997da)) (q (w 0x58c0fb81e90622 0x2dc325822f0d6a 0x34c12b899f0182 0x22441b3888905da) (w 0x51415c88870072 0x2bc26e82e9000e 0xba40d9885b02ee 0x266415c40af818a)))) (q (q (q (w 0xe4431414590d6 0x2bc31f8145000e 0x16a0b1c2e902ee 0x219442f8367029a) (w 0x18fc32281450072 0x58c1748177015e 0x1d8c021886c8073 0x191431c80070072)) (q (w 0xe60bb82e9015e 0x2bc322800d142d 0xe617480390372 0x266443188650149) (w 0x10c08380148087 0xba400381770072 0x546df82d0802b 0x231200ac1770072))) (q (q (w 0x54174800718a6 0x2a12021c0390352 0x5417480431b7e 0x5601c81a902ee) (w 0x2f52016c3070059 0x10e2a4854b0aaa 0x1b7202dc4af014a 0x1bd46eb837d0762)) (q (w 0x3ac33e867f0e1a 0x12cc1b3805f0ae6 0x37437740a5896a 0x3340688207017a) (w 0x16c25984b5014a 0x2f401840a585da 0xee2018c05b014a 0x5dc174800700b6)))))) (q (q (q (q (q (w 0x25f4016405b8072 0x1e6c05e82e90fbe 0x5400680210072 0xb602d888305d2) (w 0x2224016803101ed 0xba4003800d110e 0xb6062803902ee 0x12d42bd836d01fd)) (q (w 0x16e08682e88063 0x1de02f807711dd 0x56c47c8de90735 0x364c37e81210e12) (w 0x53403b80c10576 0x340f7805f0bf2 0xe426e802d05d2 0x360bb805b06ce))) (q (q (w 0x9ec53b825b0f31 0x89c5a640778d4a 0x382c03b87110eee 0x30432c822f0f12) (w 0x263405b81850316 0xb400685031a62 0x16c1b3803900be 0x31c3f3400d82ee)) (q (w 0x22440638a668073 0x344418015005a 0x162c106823e801b 0x31400640158702) (w 0xb6188873a801b 0x16e25484ad0449 0x9203bc1990549 0x10241d3402593da)))) (q (q (q (w 0x2be2638040814b 0x100c0a380150359 0x301200ac63d1752 0x11f473c40b785ee) (w 0x12b41dd84e6817b 0x31606f809e8183 0x32a2060c0c10ce9 0x11d417240cd8a52)) (q (w 0xdd408d40dd8906 0x3fe3d78b3081bf 0x3c2083c00d0711 0x340b840f184a2) (w 0x3c600680f0821b 0x46e00680190bb5 0x340b6864303d5 0x3400c8ace8243))) (q (q (w 0x3400c85d6828b 0x58e18281f4828f 0x22d20bbc5cd05a5 0x9d44c783391b66) (w 0x1a0448c86f50ebe 0x17840b486770cfe 0x2c8412683e2830b 0xf120d4c00d009a)) (q (w 0x36cc4f441ad876a 0x23d455e894301e6 0x29b4074869b0d46 0xc6402f81891072) (w 0x341a941b3801a 0x6cc2a4836e8373 0x5dc0dc41b38bc2 0xfcc43a4177801a))))) (q (q (q (q (w 0xdc412783490b6a 0x368a0f4c00d0ace 0x364c0d58b7302ae 0x23bc2be86dd0736) (w 0x6bc0b4814d02b6 0x17841b3805f095e 0x3417d806682af 0x12bc021815682d3)) (q (w 0x7be00683dc8087 0x17602e824511b5 0x7be2b181cb03dd 0x36120fcc2cd0c2d) (w 0xb044d4818917ce 0x27bc19c8c2701e6 0x81e3c38319079e 0x72c4b2856303f1))) (q (q (w 0x13a425581ac83f3 0xb620d6cbe709c6 0x72c1f3420d96da 0x11b423c88d30ac6) (w 0x84e006816d111a 0x3447c86d107b9 0x52c1fe820a843b 0x27bc5ca8ca91712)) (q (w 0x1bbc36787550f5e 0x2d845b184b1043a 0xc6416e82e305e2 0x342f0816d144e) (w 0x52e10988c7111a 0x82e006813706a9 0x772112c2e10d9d 0x1f341058137047a)))) (q (q (q (w 0x138c1f984a70cc6 0x2354109888d172a 0x18c20eec00d0296 0x8d415883270b1a) (w 0x1d41ee85df0aca 0x1dfc0c382dd043a 0x1a0447c8c7518be 0x7743af87550dee)) (q (w 0x2234109816d0a12 0x1d6006814b11aa 0x5b403a81ef11a5 0x7e44694075801a) (w 0x34446846d08f2 0x61e0d685fe8297 0x2c43af87a90f6e 0x6b62f08a2705e2))) (q (q (w 0x32ca0c9c00d0325 0x28c462d8b9f18ea 0x1d5437b868111f2 0x1fc50741dd8ebe) (w 0xaba01dc1370076 0x2e041108143024e 0x8f401d809f0002 0x1f34147820b026e)) (q (w 0x138c1f984a70cc6 0x6b446a81dd172a 0x52c463888d0a12 0x3443480750fa6) (w 0x246437a82068003 0x27a433b867f11ea 0x138c24f8c77041a 0x216408a8ae28077)))))))) (q (q (q (q (q (q (w 0x28c462d8c2714e6 0x24644de89ef16d2 0x30c37b8a9f0d02 0xec3af87530eae) (w 0x227400488d50632 0x52c00081e311a6 0x1d4463888d0fa6 0x266a000c00d10d2)) (q (w 0x8343be867911f2 0x17842718db313d2 0x47254075893e 0x159c55c4001911a) (w 0xdfc18c808e80ff 0xd7415b80051122 0x90c1e382791102 0x6246df805f0b96))) (q (q (w 0x6455481eb0a42 0x1e6c56781c90396 0xb5c4908d67111e 0x3400384dd0a12) (w 0x19d40bf82be811f 0x8ec5c481fb03aa 0x246437a833d0672 0x317c33b867f11ea)) (q (w 0x45618c847708de 0x42e00681c70215 0x76c04f802704c5 0x9940858343007a) (w 0x33a401ec00d02da 0x78c0438019159e 0x3ca093c00d011e 0x11bc36e8c5f11ee)))) (q (q (q (w 0x1a94074414b88ee 0x32b40a5803b0ebe 0x232c0c4821b14da 0x2d8c02f81e31186) (w 0xea0a5c00d0632 0x2fc37a87e91286 0x72c16e846d0672 0x1e6c31f81c903d6)) (q (w 0x1c28483190296 0x2b4a01dc00d03c6 0x3446b879b0396 0x32b411d82168297) (w 0x18b43f6831104de 0xb4c01585c5017e 0x4040b9856706e2 0x52c004830d179e))) (q (q (w 0x78c043803b0ec6 0x260068127011e 0x21ac3cd81cb15a9 0x34000800910b6) (w 0xee2c5830a8013 0x6b45cd891b079d 0x64a047c4791cc2 0xb0c2e1412785ba)) (q (w 0xf3417885250636 0xd7c5b08d170172 0x10542f084af0ce2 0xf4630414b801a) (w 0x46c2f083190896 0x137400c8c531122 0x1455a41ad801a 0x3240a885b5088e))))) (q (q (q (q (w 0xc446568a6d0476 0xb4c2e285cb0c5a 0x18e408081730ace 0x6cc4408891076e) (w 0x6b46df805f0312 0x34003850905ae 0x49e0938a26800b 0x112c093803d15a5)) (q (w 0x5b400c8c530236 0x34002847909ba 0x14741c2800a8237 0x2e04015806d00ca) (w 0xd9403d8b5f1506 0x5dc09b830503ea 0x38c40e74065801a 0x27c34e802f11f2))) (q (q (w 0x54c0ba853110ce 0x17c284826500ca 0x2e541fa83f318ee 0x11e40ee86e9094e) (w 0x1b0c2288ad3001a 0x198c63b83f50fa2 0x22840ee8b950dd2 0x11e471f88cf118a)) (q (w 0x5c2032c509011e 0xc0c18886ef17c6 0xd242e285cd0c5a 0x13640b9837105a6) (w 0x2d6c31c844b0202 0x1374002811b00ca 0x4004800d000e 0x60c12687be800b)))) (q (q (q (w 0xf44ee8b0d07fe 0x112c2f0819305ba 0x6462985db10da 0x17e4143800702da) (w 0x19600684dd0002 0x27ac07c8da30309 0x30c021867318b6 0x5d40b1407b8172)) (q (w 0x1efc09b806916be 0x27c4e0805d07e6 0x1ec017836b0316 0x217456a826502ee) (w 0x17c2fc82870086 0x216c000800710c6 0x1efa017c00d10ca 0xdc40f483491922))) (q (q (w 0x2d6c31c844b0202 0x19402f802f10da 0x242fc8005050e 0x6006800109ba) (w 0x250c002cc770419 0x2637886f50cf6 0x340b680190325 0x10e0f18086805f)) (q (w 0x2ca02ec00d0151 0x340944065801a 0x23e006814280f7 0x2d2054c00d0291) (w 0x3417c40b3801a 0x3e60068160816b 0x70a08dc00d0345 0x340b24129801a)))))) (q (q (q (q (q (w 0x52600681728287 0x72a0b0c00d02e9 0x340e94163801a 0x1be006806e82cb) (w 0x79a033c00d00cd 0x340fe4171801a 0xfe006803e82e7 0x8220bac00d0401)) (q (w 0x341084183801a 0x6b600682208347 0x9920d9c00d0471 0x340bd41c3801a) (w 0x71e006826c82f7 0x77a04bc00d012d 0x3413741c9801a 0x73e006827c8397))) (q (q (w 0x9fa0e9c00d05b5 0x3414241db801a 0x77e006828e83bb 0xa6a0f3c00d0529) (w 0x346a841e9801a 0x7be006829c83d7 0xad20fcc00d0561 0x3416441fd801a)) (q (w 0x81e00682ca8403 0xb4a104c00d1151 0x3410a420d801a 0x24e00680928423) (w 0x812109c00d05a9 0x340b34205801a 0x856006830482cf 0xdc2110c00d06ed)))) (q (q (q (w 0x3400c4227801a 0x5b6006816c8033 0x9420b5c00d02d5 0x3406a422f801a) (w 0x8d600683d281ab 0x4ba0cfc00d033d 0x340ec412f801a 0x6d600681b483b3)) (q (w 0x53a11cc00d0749 0x34073414f801a 0x47e006811e81cf 0xf7a11ec00d0681) (w 0x34074423f801a 0x90e006828281d3 0xa0208ec00d0239 0x19140a3400d801a))) (q (q (w 0x1b3c47c8b9e828f 0x982127c0f3184e 0x132c2c3808106f2 0x120c23a86aa8103) (w 0x1e6c0b18e4884a3 0x31f43f142539106 0x22bc01782dd007a 0x94c456801918a6)) (q (w 0xcda017c0011106 0x1edc37b8a9f01e6 0x1b741cd81ab05ca 0xc640c4857d0af6) (w 0x87201ec48308ea 0x180c29882dd02a6 0x1b3c36988f90d42 0x1bcc0ff81b081e7))))) (q (q (q (w 0x1a7435088f91a9e 0xa5c2e0825d01d2 0x15f401e80f3135a 0x229c441850906de) (w 0x229401781890856 0x22b42f08319000e 0x3a600088ab04a6 0x40426c8dfd0419)) (q (w 0x85c11d8a5881e7 0x1f8c3bb805d0d4a 0xac28080bf0a5a 0x159c113820d0af2) (w 0x18e408080f30292 0xbc0c480e9115e 0x22ac00388a51106 0x5fc583402b8002))) (q (w 0x22bc1a1831903aa 0x5b400c8c530216 0x36fc00388a51106 0x1c45280bf0fc6) (w 0xac44980011106 0x15c0011156 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15369420897),(1,8449401510561984847912),(2,871594417150231167185959108663),(3,2040039),(4,97020982974503606016393271),(5,14631420108),(6,140204712927389),(7,140203236532439),(8,1121520017173307552),(9,8302003207706040836241),(10,9408879935014976536617),(11,463926292795531286),(12,16711622696),(13,21104029996759813225657014609173094408),(15,4665503911648129457602633107906601),(16,1121521665903616084),(17,968387731620339857),(18,1139534415548571805),(20,74961702841850857367634065),(21,125909115256887),(22,1544839684072382558),(24,4686022490507453284431),(26,963825851366547497),(27,1531277205459083332),(28,9408875429213506420764),(29,140754603163855),(30,172884213834880819176954389057982171635753),(31,16711647415),(32,69521425950588290358050857),(33,136903559970901),(34,140204444410039),(35,119860593524838),(36,122609976574048),(37,8707709976289488240677),(40,11879686184),(41,32039855025580842909532231),(42,14094753694022032089135),(43,1788082987385110532),(44,216195324652470289),(45,886403153092134333725998243916),(46,12684992669),(48,79723788034088),(49,79723788017704),(50,11611185285),(51,12349530262),(55,136901949841558),(57,74961518311344329976971421),(58,7139722655038209498933340190449719),(59,7010591510958326538280),(61,12349489316),(63,69217939941437888223486097),(64,127008694198407),(65,16979255381),(66,113260906021007),(67,136903559970902),(69,7674683292164526555269),(70,9408852909568586080413),(71,101166680875141),(72,136904298946775),(73,15504023735),(74,563005485268770893),(75,17114833111),(76,1117012564891729929),(77,9150566931600166232104),(78,3911092581483676008454),(79,9798992004),(80,1139536065151549495),(81,981871040161447976),(82,15101280465),(83,1148544363515281623),(84,104465954168982),(85,1270064574820999191),(86,8486529149602854527017),(87,69521536631052732615360553),(88,1072094462028075529259763204137),(89,12617973938),(90,11658900734477227884572),(91,968374537145385126),(93,32040334631904715152392231),(94,15053106172381042024526),(96,3992312564936253233959558510673790482174558252),(98,968374535333134468),(99,140202833535133),(101,1148554259522568337),(102,115457101795687592563761191),(106,11611185192),(107,124832438024648248009343016),(108,31133566412661804285370376),(110,7748194943147759593635159793639486),(111,8523377664984241242311),(115,118209782013992),(118,1711436584387829820),(119,1000311169082473475808432742440),(120,15369429032),(123,16913186940),(124,1315075283132653572),(125,68723436609558),(127,1873567272363999294),(128,140754602877100),(130,1148544913069760644),(131,124259512541371),(132,547235391754325861582085693575),(134,12617924772),(135,21103969139626272919885149391475294252),(136,20771337619647482799726182526844477462),(137,4612122919274128392221),(138,250475073803852792156411508997265084047400),(140,224873012699191),(141,1499315),(142,1148544913942257704),(143,1148522918877257861),(144,1139536614907412520),(145,463924094107770948),(146,876646),(147,6789140479291381481527),(148,1532083),(149,569521636601539196848650125352),(151,8264970107969702985768),(152,1148541614735728785),(158,8301741978034516303912),(160,222656809328663),(161,1315106069726666756),(162,16980582440),(163,16711950376),(164,15369347237),(165,2576175536713918174876630220709942),(166,563003285842878534),(167,77380587539283388877365288),(168,9445764386822592692356),(170,1720506457818898494),(171,38388006936221095545200681),(173,563003284903215112),(175,1148519072331235368),(176,15369281669),(177,16980091037),(178,139100570443933),(179,16711622839),(180,101167351758934),(181,11074052136),(182,15369281576),(183,1135033556780458077),(184,12685000861),(185,16711606436),(186,17181909175),(187,15369347229),(188,138555177050236),(189,881516073602662488785765965892),(190,38388006958739093212201021),(192,262460819782225059435908317188),(193,1135012121807306908),(194,84931724863930656199811134),(195,63478344985927296229833877653174321196),(201,12617973924),(202,1117016417478754461),(203,59152836575139768046038293449472950318),(204,100617059360808),(205,127008761045032),(206,127005338427432),(207,139100503253032),(208,9408879910273146044456),(209,16980091054),(210,968374537145409671),(212,1117018612809662473),(213,1842040974185308206),(214,125906430869637),(215,4686036005155699957847),(217,124807187726500),(218,125909249589288),(220,125906028175517),(221,55011880739633654970171446),(222,180326417072145),(223,262472608284899506942976294918),(225,14429692051),(227,126037453499314669202612292),(228,139104932700317),(229,1153061707239104669),(230,140203236532264),(231,1153060607593250980),(232,77380661330763833635692734),(233,125350835830825),(235,9408807852129016610960),(236,1148543813490868264),(237,101167016558749),(238,140202162454711),(239,140199612096657),(241,8322211925),(242,563017030408970281),(243,139103590686877),(244,140754468692125),(245,89471284000404110582022148),(246,1711436585126027349),(247,139104999973021),(248,572017632325853239),(249,1148554809278390455),(250,12483674284),(252,140199410892957),(254,12617973907),(255,14020966716627682312237),(256,153943977418760),(257,210564999929897),(258,126037305659649701846884420),(259,140754200232119),(260,107605171299158485924904964),(261,1148532264726044808),(263,34087612235793),(264,139103590301869),(265,15504023725),(266,12550701213),(269,572013784035090494),(270,126038966150377748726497372),(272,1139532215719944381),(273,1144052852273717341),(274,11474437823180565028932),(276,1148544913472086056),(277,1148541614736203933),(278,1148538315999994006),(279,12416639016),(280,122113314269310600025178129),(282,9408870925616228466728),(283,572024230267830320),(284,129757741613096),(286,138000320405637),(287,9335083922380335325329),(288,828752501121523752),(289,140202430668945),(292,11879702568),(293,3800484181234002763814),(294,11879456808),(295,1000293334585574324312203403302),(296,309517049897767611647807627342),(300,4685968447310246895654),(303,1148541614467506348),(304,8781663611061588770958),(308,4686022490508124471375),(314,1720444885033345071),(315,3911092584233059057670),(323,1135007168165814326),(325,139103322218702),(326,124826092322162294569361431),(328,436899747497435206),(336,3186971),(337,138548934877277),(345,309517050156031032580393852969),(348,138555176222816),(349,53332153065480),(350,126454307012693),(354,572013784035156023),(355,314474552821451150514035548201),(363,835668),(367,65289927277976610376171665),(370,7748194943147759593633510526124094),(371,37783433323425292444385340),(373,9335115471767049961629),(375,1022608294705032899583736995880),(378,1878060425154437205),(379,12819292332),(381,100615448461398),(384,1153047412446986404),(388,140203706269883),(391,1720444885033271351),(398,15385156547615750807578),(399,4686022490508392587311),(401,1711436586065436741),(402,67102135280663800793243798),(407,4685936895723166638088),(408,1153045214564819101),(417,12483698728),(419,1153060608197230756),(422,16980295766),(427,572017632728244262),(429,8191322743263783526545),(430,13691822212),(433,15385147562958229315620),(434,12483698833),(439,4686022494356817502249),(445,963856090553565245),(448,140202833731774),(449,4685909891718863839254),(453,13209345994085242626116),(454,4612235510913610252317),(457,136903559790678),(458,12913153249393488019533),(460,1026938368556703785),(461,1837526928123871308),(462,14648255077280829718532),(463,463926292795531319),(464,3726656680789794799624),(468,1873554075673985065),(470,1585320401457307733),(473,1878068120661958733),(479,4021840609816753848364),(480,4095636601008770613294),(485,572004987136761911),(487,210015244607574),(492,180326282944580),(498,119860794851473),(500,85770296262717),(517,8302034751047588880529),(535,108202661326193491427246103),(556,1441220602986995729),(567,15053020599040051159118),(632,34087612104721),(639,76774980719650129333895310),(645,279249567927812104),(679,572025878461734967),(687,1639370194458083372),(704,1648378493358686254),(705,1648386740299874350),(714,16980574422),(812,224851335888900),(823,1711471770773463132),(824,4686035998008136097852),(825,3173083187703512612868),(826,32039854985043497118449708),(831,3514649),(832,3547417),(836,3350811),(837,1612464595372122159),(839,3252517),(841,3350821),(844,3350823),(848,3481897),(851,1373656166504710220),(853,32040076422541273759072332),(855,1819512527466643500),(861,1396146124343336982),(862,126941712344346214680379418),(865,38085074455495893823635532),(866,3210116313280856645670),(876,1769972933713313868),(878,1824016129241759820),(881,1603350193599430733),(884,1585335794821480533),(885,828762948495523990),(891,3547457),(895,38387896273771049448300582),(902,3481929),(906,436900845464985608),(912,32040076400018327283007504),(923,3449175),(946,3449189),(952,3449191),(953,3481959),(1001,136351858475049),(1023,1144039658134085701),(1035,7181353014),(1045,127001042673703),(1066,6652892820490043638813919140708358),(1081,32039670540121858879045636),(1138,1720444885033271358),(1142,3416421),(1144,3383639),(1146,3383607),(1148,3416445),(1150,1589839396126687324),(1152,4612235513113774637133),(1156,563017030878871612),(1157,1265563178176782358),(1159,1860056471401062422),(1160,12655038443398636167190),(1164,3383679),(1171,25568968752),(1174,3579091739247999860758),(1183,3416405),(1185,3514721),(1191,2924825),(1206,140204444491991),(1216,871547570499917315161912098860),(1221,3383655),(1229,114861382656092462492909644),(1230,1531292599561445461),(1232,37783433323425291303231529),(1234,846779545021554828),(1236,1720444884026351671),(1237,38388006873147058443141158),(1238,1396185707164614694),(1240,572025878327312444),(1244,309517049787042102961060036652),(1246,3449161),(1252,3137847),(1253,38387896201690914952200230),(1261,4612235510914550038588),(1262,4612235510914415722556),(1263,1855551774141546556),(1268,14942434715138039472204),(1269,18790817814),(1270,139102919516317),(1271,175930383720496),(1275,1783483730447679532),(1278,4686022487209388245054),(1285,1914085372674572329),(1299,572025878327296055),(1306,563017030140674077),(1309,572010484828921904),(1312,37782916814591228576940092),(1315,1540300898462031959),(1324,162730942472230),(1332,1531279404817883218),(1334,279253416017051656),(1335,4612235513112969232461),(1338,136904298913976),(1339,1333121018059104264),(1342,735403486688466248008510922790),(1346,1121497474499854390),(1348,180324605132841),(1356,1585447395251560456),(1358,1026920776303419446),(1359,3547447),(1363,15385147558010427047996),(1369,2810153),(1383,16980582584),(1386,100066027806774),(1387,3984951637364395507720),(1388,38387490413869084560539692),(1392,1724912745834659862),(1393,14610393321811267543116),(1399,1715930838569099349),(1404,1148536114761842854),(1405,126458199326803),(1410,1540300897656692758),(1421,117658213859413),(1424,16644177929),(1427,1711437685778513980),(1428,8781650092566125265041),(1432,1720444885033402430),(1433,1135007172124975158),(1441,218256749289476),(1448,1878056576125411364),(1450,1396172513025081391),(1452,1148556458747240655),(1455,936844940499099788),(1456,4686035998008270356542),(1457,572010485097603134),(1460,170428463505427),(1464,51509735027116656698627264127892078596),(1465,572024229194088508),(1468,9187491980683735875782),(1474,175930383654953),(1476,14094708658021262041135),(1479,828762948696924326),(1480,3137817),(1481,13023973324872827199510),(1482,1585335794821406800),(1484,2031645),(1487,208915598639163),(1488,1720444884831576111),(1493,572025878663061559),(1494,8117414157133615865989),(1496,1639378441399271473),(1499,31133566403654604560826376),(1503,1878069770868924493),(1506,1139534415615606868),(1510,140203236532443),(1516,999917878961037335),(1518,107606942186589563183054925),(1521,21476384830),(1524,175930384293947),(1525,14020088513050138288205),(1526,15237402456538739040278),(1527,1153045214363517085),(1531,125354795368533),(1534,1148555359436914878),(1536,175930383761463),(1538,968378385771675814),(1546,1139547610023649464),(1547,932341890627543180),(1549,14021056788617746849869),(1553,9334908288592877338781),(1555,1819512527466668073),(1558,16980574295),(1569,139103522553943),(1575,129757876101284),(1577,17114800312),(1581,27179786246),(1583,224868919058487),(1590,210561845985288),(1593,563003285842878486),(1598,4686035991408918585373),(1599,572025877857493021),(1601,140754602934447),(1604,123315119551120691188842572),(1608,436899745953357832),(1612,153937466695687),(1617,3579091739247999860791),(1621,1040432131183337622),(1628,16711950551),(1632,1396185707164614678),(1636,18790662161),(1642,1400686560898859058),(1646,1139547610023649437),(1648,7563957791726800871560),(1652,138548935098453),(1658,175934679687228),(1662,1477228511097069575),(1673,9371513496330056687701),(1681,1603336999258464292),(1684,470472832268456805746699124823),(1687,563017030140936221),(1701,1540287703248683030),(1703,15385147574503101579341),(1707,13208332683068834242601),(1709,1711436586065559597),(1712,314468810017979606455237853228),(1713,193520556818509),(1715,141303955292244),(1726,1477234009930588228),(1731,32039855016569794759639046),(1733,2576128491667288936079659561762860),(1734,130857387704455),(1739,3800484193329906098217),(1742,436896997912526856),(1745,1819524075560099884),(1753,193522435891277),(1757,127008962699471),(1759,56630687752233),(1760,123625283092460846325055492),(1762,115465033918169381509677135),(1765,1711436586065633325),(1766,12544240884268099321933),(1770,77380661411830276464230557),(1771,1477237308465381417),(1775,208915598770235),(1781,14610384314611744284750),(1782,9335079443514820132892),(1787,1878056576125411410),(1791,945824577910272770929064509484),(1794,175925551816745),(1800,8153915791976446951432),(1801,1603338098971279396),(1816,27448221702),(1817,262470492369558265114417881106),(1818,309517049787051114009947897879),(1823,9371981886633818906665),(1825,136351724003460),(1826,1040435979809603719),(1828,123155772080213),(1829,16644276309),(1836,1720444885033271343),(1837,255045270354460631542750691368),(1842,1603340847884836949),(1850,314474552821487180410968842286),(1853,999917878962077875),(1857,139102583701558),(1863,2924897)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4845e28403029d 0x882017c88f0c86 0x4841a3828b0806 0x32e4469816d0c86) (w 0x23e40ff40e98056 0xb9412387af01e7 0x1ad40d58231066e 0x15ec36c86dd0736)) (q (w 0x42e2f083190afa 0x157c05582a10ef1 0xb8c6ef831d0243 0x2ea0a7c0bb11f2) (w 0x14240a7829304ba 0x1bfc44688c70632 0x1ebc54f88f903fe 0x11d40858b310f6e))) (q (q (w 0x231c2f080010906 0x3a418c888d01fa 0x42e0158cb90856 0x178447c866f0439) (w 0x1e741468cc8829f 0x155c39281ed0802 0x361c11c865910e6 0xe441a483510696)) (q (w 0x14a429381a9071e 0x231c000817f0322 0x2f8c0864191911a 0x15ec0c889ad04aa) (w 0x1c2433c85e11662 0x32e40a786cf16d2 0xc640b680e90056 0x3a4085814f0f5e)))) (q (q (q (w 0x3740a7410b82da 0x42c37686ef1232 0x231c44683190002 0x32e4215816d01d2) (w 0x31fc3f540dd8056 0x32e444680dd0217 0x1af206ec0e90056 0xb8c6ef82930242)) (q (w 0x131404640e984ba 0xc04013812a811b 0x764641805102a2 0x18f4262816d0202) (w 0x32e429180dd11aa 0x41c02340518056 0x66c62781f50aca 0x230428282131b76))) (q (q (w 0xac65c805102da 0x234c0f38e4a80a3 0x41e65c888d01bb 0x142c5368141049d) (w 0x48601e805f0632 0x40c4812b86de 0x223446385e10856 0xac65c8051020e)) (q (w 0x1bdc07980b08283 0xc6417287b70f5e 0x3ce23a84830bc2 0x2234463842b0002) (w 0x36320a7ccb9020e 0x2c404f87b702aa 0xb74178816103fa 0x141418c8a27024e))))) (q (q (q (q (w 0x231c0a088c1029e 0x41c65c87d3111a 0x147a083c02b00a2 0x159c047835d0366) (w 0x4040e583310292 0x235472584c50c7a 0x1443e98107111a 0xb5a028c02b1972)) (q (w 0xd34041802f1b7e 0x3a46b0402f81ee 0x1e7454f83b303fe 0x1cd439b818f0dda) (w 0x352c3628bed0e7a 0x34c2f0831906ce 0x153c25980bf082a 0x9c0ce80028107))) (q (q (w 0x8541ae834303ea 0x84c62781b50aca 0x42c04188c10a0a 0x51c44688c7113a) (w 0x144017850902da 0x161c59440038056 0x103c2058029032a 0xd8446087cd094e)) (q (w 0x34c6df84f10a9e 0x2274226810b058e 0x9e18c888d118e 0x4aa014cdbf1101) (w 0x6242f080011132 0x3fa074cdbf0052 0x9841cd85790766 0x2fbc023807d1c62)))) (q (q (q (w 0x129c259840f0662 0x13c42a787e70f8e 0xf2c05f836106d2 0x225c16b82c701a6) (w 0x1c32280e9024a 0xc642f08003004e 0xe0158051005e 0x8d2013cc8303f1)) (q (w 0x33243e6824d0262 0x1fac6a5873d0d02 0x105408e80bf1182 0x223444e88d501a6) (w 0x6546ea402f828e 0x11e31e83110702 0x23546df80151181 0x5dc0134015913a))) (q (q (w 0x220458d8027899a 0x1f9a074c6451142 0x36fc16b80bf004e 0x1c32280e91c7e) (w 0x144001802f002a 0x18c09e40038056 0x217c65c8868802b 0x7aa015c0030002)) (q (w 0xbe34986590316 0x1dfc1cd84751335 0x30c05c802e80a3 0xecc19183a8805f) (w 0xbc5598dc080c7 0xbe05c80c3082a 0x375a031c06300a1 0x26f421a8a471c66)))))) (q (q (q (q (q (w 0x18c3ce87a311e2 0xd9c02f80b9005e 0x178420a88650062 0x21a40a3800710c6) (w 0xac741885d10d6 0xc42f885b0a12 0x9c56a402b8002 0x217c015886d0c7a)) (q (w 0x6000800310b6 0x3302001c0191829 0xb8c18e86890156 0x9e33a839b04ba) (w 0x1652015c2b911a5 0x2272055c0f70086 0x3c400040e98726 0x22340b38ace81e3))) (q (q (w 0x61207bc88f0002 0x394100806f0622 0x314c65c88911106 0x221c144842b102e) (w 0x59c02f80f70126 0x3de000888d01e2 0x27c0d28c2303e9 0xbaa07fc11b0386)) (q (w 0x103424c806d16be 0x158c16f8137047e 0x9143e6800101ca 0x2da036c0f10476) (w 0x46c285817f0422 0x2de078800100be 0x844086816101fd 0x58c03680b70622)))) (q (q (q (w 0x408d844f1c96 0x3da036c0f711a6 0x2ba036c06d01ba 0x52403f40af8272) (w 0x8ec12287cd06b6 0x2b6203fc0f10002 0x23e44a18b951836 0x8dc37786f5127e)) (q (w 0xbc4171807f067a 0x26c43f584a705ba 0x178451a89fd16c6 0x230407b806d08f2) (w 0x2de45580010126 0x276c4ee83f913d1 0x10ac40b8333184e 0xc5407885e10512))) (q (q (w 0x3dc0368479016e 0x61a06ec0011156 0x1a8c47c89191286 0x3fe2f0869d0d36) (w 0x7040e2801d0285 0x14244fb868f01fe 0x249c6ad401d81e2 0x5fc06e801d05e2)) (q (w 0xc4418d8315180a 0x46c4558479016e 0x3dc144842b102e 0x76000806d0bc2) (w 0x131c009805d00fd 0x3dc00084850fd6 0x9143e6801d00da 0x131c03f401381e2))))) (q (q (q (q (w 0x26c416e82f30fd6 0x4e00e806d0026 0x6ac1df87510729 0x26c46ad8b9f0bfe) (w 0x246447c88e504a2 0x1bb4377857d0af6 0x1424009833d046e 0x3dc144842b102e)) (q (w 0x24c460806d0bc2 0x4e00e84dd0002 0x4c18880af1c95 0x3dc0008093003a) (w 0x136400f401381e2 0x4dc0ee832d15f2 0x24c08d82450f9a 0x4c46a800101e2))) (q (q (w 0x8640d58050803b 0x1b0c0fc845701da 0x138c1ea8c1b0372 0x24fc47c8943172a) (w 0x7419e86ef0dea 0x46c28480bf0fd6 0x4144842b102e 0x22ac23c801311aa)) (q (w 0x7e200ec0f700da 0x146000811b0372 0x4d40b081030219 0x1440d28233013e) (w 0x3940eb813f0386 0x1364000811b15f2 0x7c09b8e4a80a3 0x77457c84d900a2)))) (q (q (q (w 0x24c08d801d0622 0x235407b800101e2 0x6e4725401d8026 0x7412f80010236) (w 0x4c46a800101ee 0x59c07280668027 0x2ca009c0010026 0x4c44e401d85ba)) (q (w 0x40b380668027 0x7c0d682fa803f 0x408d801302ce 0x7600e89da8027) (w 0x2152028c4790295 0x23c44de8c99148e 0x1ea43ce87a30d02 0xd9c05c802f00c6))) (q (q (w 0xc4078850900be 0x23040f185e1082a 0x4c46380010126 0xbc1cd4063911a) (w 0xd9c15d829102b6 0x1424455847900be 0x230444681e301e2 0x4c46380010126)) (q (w 0x4c0638e4a8027 0x4446806311aa 0x36c0d6809e8027 0x59c08d801f01c2) (w 0x28a000c0010026 0x1e4030812d01ea 0x1ea009c13701c6 0x68c059401f82d6))))))) (q (q (q (q (q (q (w 0x67c17b82ab0332 0xb92017c22f0236 0x18649f899d177e 0x138c3aa85b91bed) (w 0x6044e5406393fa 0x2e7c0ae85c10832 0x24fc47c8b510852 0xd3c18c830f0f5e)) (q (w 0x224075406d8bc2 0x1bb433b84e7067a 0x1e618c890f1726 0x1f3203dc34f0e29) (w 0x26403d807f8136 0x445b81c313da 0x26a4732858080f7 0x2d4476891903c2))) (q (q (w 0x2ec40fd86790cee 0x1e1c19e833918be 0x2423786e70efa 0x234c03d84b113d2) (w 0x22dc463847908ee 0x1ee00080fd0632 0x19d462f8b911741 0x178404a8be90736)) (q (w 0x2419c833d03f6 0x324403f40898632 0x234c4f6807f8132 0x18c25881c30112) (w 0xc645b188c700f6 0x445b834f10d2 0x22ac0e98e4b1156 0xbda03dc001111a)))) (q (q (q (w 0x70c153809f011e 0x39c117811b01ca 0x13e0278c5a811f 0x392a049c47916c1) (w 0x1ec45581d3011e 0x1ee44e8001111a 0x36ca04cc0c900cd 0x36ca04dc6e31d1e)) (q (w 0x902051c55911fa 0x2be009809f02d6 0x221445c83190125 0x17f40cb40938002) (w 0xc7c23888ed05c6 0x17845b087af16e6 0xc3c18c85030436 0x24c16b888f1112))) (q (q (w 0x317c4a78d22816b 0x45423780b782a6 0x5bc46585030436 0x24c5b1806308f2) (w 0x138c102875480c7 0x2d418c80628127 0x18e03d8019000e 0x2d6000808f10c1)) (q (w 0x5cc033816b0189 0x24a062c01901ce 0xa1c435885b153a 0x31400c8063016a) (w 0x9a031c00100f6 0x1bb4377855b11ea 0xe6c0d583391212 0x1784049c09b063e))))) (q (q (q (q (w 0x221444483190a06 0x407e82d7111e 0x9d42e08b708137 0x2a7c48c8d4f16d2) (w 0x1d4c061839b03f6 0x2fa419c875f0eaa 0x61403a8c5f13de 0xc6400485e108f2)) (q (w 0x445988b91162 0x140c05b811480eb 0x11dc0b788cb0736 0x1d5400240b788f2) (w 0xce416e81c70cf2 0xd3c46583190012 0x1ebc1e78088800b 0x1d41a78005040a))) (q (q (w 0x2dc00c809b000e 0x12ac258809b00ea 0x1ec003801900c6 0x6f405787be8013) (w 0x2a740e182050e12 0x2405a886b10b6 0x640628063094e 0x2602004c00100f6)) (q (w 0x250c059825516aa 0xb7417182f1153e 0xc3c5b987b70f6a 0x21c2f088990032) (w 0x24a031c31901d2 0x3f403184ab0962 0x140c04385e11132 0x418c889501d2)))) (q (q (q (w 0x178400e406380f6 0x6645c7401d8236 0x46c01f817100eb 0x64004806310ba) (w 0x86c002400980f6 0x359c45c88c30632 0x1600082a3000e 0x1f7c3f480890fc9)) (q (w 0x2d8425584b1146a 0x1400085e10632 0x642eb80090546 0x33a46b3400580f6) (w 0x45fb8884807f 0x1d541a7820480c7 0x22669784e30fbe 0xcec13a81f7048d))) (q (q (w 0x1ae437b891905ee 0x1ea43ce806f01de 0x2c9c07289e907fe 0x1f7c1f480a3071a) (w 0x22440b82d710b6 0x822049c0190bc2 0x2c9c3d187650186 0x2b8c1cd868f0356)) (q (w 0x9d204dc4b10956 0x140c102809b0f5e 0x24c04a82bd069e 0x6400380630112) (w 0xfc2f088170546 0x1ec00c85d7000a 0x7c0b440058012 0x1bdc600885d0236)))))) (q (q (q (q (q (w 0xdec2408b270f52 0x2400280870fc2 0xbd2002c07b0032 0x265b987af0bfa) (w 0x9a01fc91900c1 0x26f43b88dcb0716 0x1ebc3d88a9f11f2 0x11d424182e50f6e)) (q (w 0xc7c18c834f0a06 0x30c02b40618bc2 0x27dc367867916d2 0xb7417182f1038e) (w 0x18418c834f144e 0x31442f831f00af 0x220c2f088a701fa 0x229445188930032))) (q (q (w 0x3924000807b000e 0x1ec00282b91106 0x1603d8019159e 0x22a030c00103a6) (w 0x4dc04f8069134a 0x1a610787c280c7 0x892043ce7b0219 0x9542d689ad0aae)) (q (w 0x22610a810d06ca 0x17844d585c105cd 0x21c2e980888117 0xd84253808b05ba) (w 0x2684125815300da 0x1a402f834f176e 0x178412c8579007a 0xc644518883114e)))) (q (q (q (w 0x22940b3885f0312 0x1403d800700c2 0x58c0e7403d8002 0x111c2e7810c80db) (w 0x1f0c12280590192 0x38c27f810880b3 0x4dc203807d00c6 0x1241b0806d00b2)) (q (w 0x2edc12581530386 0x724005805f069e 0x22b40b1863f03d2 0x59c42f8189007a) (w 0x1ec00388a50c36 0x1403088a31106 0x48412c403d8002 0x62418c8883114e))) (q (q (w 0x1ec0038061114a 0x54c0c94049800a 0x58c02f834f176e 0x1c4528049115a) (w 0x184451888300f6 0xfa024c001000a 0x1bc33c86770622 0x1ec45380e50402)) (q (w 0x4451800500be 0x1640b288ac80b3 0x220c01e804910be 0x3924441403d80c2) (w 0xd5a01ec061007a 0x74c44940498312 0x160008005007a 0x358c58283d70d4d))))) (q (q (q (q (w 0x2e4c48884e7048e 0xe0c03c81fb043e 0x231c51d81f10632 0xf600280d3095e) (w 0x16611781990dd5 0x46c00f8e43005d 0x234c434822f005f 0xbbc4604061807a)) (q (w 0x11e4374814b0ea6 0x231c434822f111a 0x14257803d00c2 0x10c16282d6807b) (w 0x186002842b007a 0x60c08d832903b5 0x21ac461811b1a52 0x6400384af1172))) (q (q (w 0x1400c8acf0002 0x12030c03d00c2 0xa92031c0611756 0x3240cc8437005a) (w 0x46c033836703b6 0xb600088b110c2 0x16bc06b855713bd 0x2f41f985790d32)) (q (w 0x140c1348e5b035e 0x1784257886510c6 0xb7403a80678ce2 0xb40ed80b30492) (w 0x5340be406d895e 0xd0c1b38067035e 0x1b408d812910c6 0x64003802d1202)))) (q (q (q (w 0x44a016c4af0bc2 0x445887e506ce 0x1f9c0c18d2880cf 0x6ec08d80671a5e) (w 0x6400384af005a 0xf400285e10bf2 0x52a016c06300c2 0x219442d8863050e)) (q (w 0x144442403d8bf2 0x14600088b31162 0x105423c80991259 0x78c4464061895e) (w 0x80c72c4063800a 0x6ac05e810e80cf 0x55c00d82bb05c6 0x22dc0f2806700be))) (q (q (w 0x142f084af118e 0x6e031802d0002 0xb5c0108dbf10b5 0x18e000842b0086) (w 0x1dc44a18be90181 0x1ec43da86f70e6e 0x742388dff0f6e 0x59c030888905ae)) (q (w 0x14448081e500ce 0x142578bab007a 0x1403185e1000e 0x22da00dc01b005a) (w 0x33414b401d8002 0x34c47a891917da 0x2392016c319000a 0xaa4188817f085e)))))))) (q (q (q (q (q (q (q (w 0x59c08d80c900de 0x358201ec9191316 0x78c45389b91b9a 0x228c4418005082a) (w 0x3302028c0010036 0x78c2f0841519aa 0x1400d80d31106 0x9d40c78ae080c3)) (q (w 0x7fc030825d00a2 0xc4376879d0e4e 0x140c016854f0632 0x34c4558007114a) (w 0x78c2f088a3082a 0x4002801b1106 0x59c0978172805b 0x6c016885f1156))) (q (q (w 0x140c01e801680a3 0x220c0f1802d10be 0x22ac00388a5000a 0xb6000801b1146) (w 0x2fa45c28c990139 0x79401686ed0cee 0x178445188a700a2 0x6c002888303c6)) (q (w 0x943f240058002 0x2fc00084dd1bda 0x444a8005110a 0x29d200dc0011172) (w 0x6a016c8b702ce 0x6e00088b91886 0x62402481211109 0x1c53a88b10032)))) (q (q (q (w 0x22cc00284dd116e 0x12600088950036 0x2254024802d10c1 0x1772016c001000a) (w 0x20c44240498032 0x22dc00388b11166 0x6e000801b005a 0x191400d817510c1)) (q (w 0x6e00088b7000a 0x432012c4970049 0x2bbc2ff402d80ca 0x18653e80d880a3) (w 0x4e00a8013013d 0x9400acb990fd5 0xe26e802b0006 0x33742e487d30165))) (q (q (w 0x18e144816303de 0x1f04122806114b1 0x440c4805f0276 0x131c44682d70892) (w 0x29b45ec824a80c3 0x17c1a782bd0312 0x18472580070892 0xc640018063098e)) (q (w 0x1426e802b0036 0x81c56a885a8007 0x190c01280150892 0xc00284dd0056) (w 0x1426e802b069a 0xb941fb8c6c8007 0x137423a84831bd6 0x27ba012c319000a))))) (q (q (q (q (w 0x1bbc17186af1712 0x3e41b186cf0f5e 0x1a440128a2705e2 0x2c840618c5b1686) (w 0x22341a788c70f9a 0x131c0094025819e 0xfc33b40138386 0x1f340128cc90cf2)) (q (w 0x1426e888d0026 0x2232009c319118e 0xc00d80130216 0x1dac16e817a8027) (w 0x3cc0588a270e62 0x178400284dd03ca 0x1f4c463888d069e 0x6c00180130512))) (q (q (w 0x1f9c19787b88027 0x1418c8061017e 0x4409c813b00be 0x11243228049098e) (w 0x6c0028013000e 0x17840048dfe8027 0x1c404f400988ea 0xc9403981170102)) (q (w 0x244608cab02e2 0x79400281390236 0x26241846d0bc2 0xf64384803f0e0d) (w 0x1426e80090d56 0x262418475069e 0xf440b88bad0109 0x391433a81a7013e)))) (q (q (q (w 0xc5460281330082 0x120c00483110636 0x46c263846d08ea 0x4e40e1888d01ca) (w 0x142f0808f03ca 0x13c401986728013 0x6540394025841e 0x943e6802306b6)) (q (w 0x4e426389b105ba 0x8e0028869011e 0x27c0b8802d0649 0x30140208e45034e) (w 0x30c05c80230622 0x70c09c808f0012 0x39408d84c7102e 0x392c4348005111a))) (q (q (w 0x121442d4009911a 0x116437788f90c06 0x4ec59987db0f7e 0x12400882070272) (w 0x131c00484490c8a 0x17842fc80050026 0x2faa004c01b0006 0x19140ba40118ab2)) (q (w 0x137400c80568027 0x6c2f0831f1132 0xd4002801310ba 0xc00d80fd1102) (w 0x8e004889d01d2 0x21741bd8c7d1101 0x8c3f080050026 0xe004889d0006)))))) (q (q (q (q (q (w 0x411780a110d1 0xa5c4158b308013 0x8e47a891917da 0x2fb414b85291661) (w 0x91a012c8f51232 0x1b7419b86b90462 0x1d846e58bdd1cea 0x94376879d0e4e)) (q (w 0x34c00d8503063e 0x12d420a85e10632 0x96001854f0966 0x12d459880550781) (w 0x44376854f0966 0x9446080230f3a 0x21a40698319118e 0x234c2f0888d045e))) (q (q (w 0x14001842b0012 0x634718402d8036 0x1ebc54f8297004e 0x441cd802d0f6e) (w 0x2304011879d1b96 0x153c25a84b3004a 0x34c463888d017e 0x234c00d85e10632)) (q (w 0x14001842b0012 0x21a2004c22f10d2 0x137401580a1005e 0x9e000842b000a) (w 0xae5d089c90d75 0x178419b8231048e 0x1ae418c800301a6 0x39d401589ee805b)))) (q (q (q (w 0x446e586dd005a 0x230401186ed0f3a 0x153c25a84b3004a 0x231c00d80d30632) (w 0x223400480270bc2 0x5ac72140118006 0x390a011c1930152 0x8c0b88059003e)) (q (w 0x1740c9401f8236 0x21a400f82f701aa 0x244468e4b0022 0x23946e28c888013) (w 0x196447889190766 0x2e406886ed0dde 0x914278833d0186 0x460f185e1082a))) (q (q (w 0x27dc0618c990739 0x1ec417186810e6e 0x19c4728b730f6e 0x3aa00fc1e30bc2) (w 0x34462d40239216 0x8e0278022804b 0xecc33c8c9918b5 0x368c01280231ac2)) (q (w 0x17840f2831b062a 0x8e00d800303c6 0x29bc27b87211c21 0x12cc226840f00be) (w 0x7c3e684a7096a 0x79409c80230022 0x78c20a85e11c96 0x137400488c7111a))))) (q (q (q (q (w 0xc215801b000a 0x9600281470013 0x9e00080a11d05 0x26b43718d8b061d) (w 0x23b447c87b303fe 0x1dbc3b986f7153e 0x355c0c4831f0eee 0xc16b88890a06)) (q (w 0xae18c801b0bc2 0x14a013c02702f1 0x2bec25982c714de 0xac1e5854f024a) (w 0x94003801b1b7e 0x10ac00480270bc2 0x38d2015c0050006 0x5c6cb8a6f0062))) (q (q (w 0x216c4328863082a 0x1401385e10056 0x1c001842b0036 0x1c1a013c0250012) (w 0x140c00b8dd7007a 0x6c1a7800303c6 0x19f43908a0a8057 0x80400884b50966)) (q (w 0xac0928023003e 0x13740f2805f14de 0x178420a80250036 0x140b3802103c6) (w 0xc01380090856 0x25c44e40038002 0x30b400188d311aa 0xc4c19c400591a6)))) (q (q (q (w 0x70c03f400985c6 0x113c1a78479014e 0x227446a8523111a 0xc00284dd003a) (w 0x155c0284011802a 0x162c01d85ab0bbe 0x234052800b08da 0x131400e822b0662)) (q (w 0x223444e80050c7a 0xc00888ab11aa 0x5c4464005802a 0x74002886901a6) (w 0x46c1958076800b 0x5c40c94011845e 0x2354117815e802f 0x392a00dc003000a))) (q (q (w 0x223400d816b002e 0x1411788d50022 0x8b406f40058006 0x47c2b684450882) (w 0x8f40388bfd042e 0x5ac0b881f90686 0x136408282290612 0x23042c2800f089e)) (q (w 0xc46a889d000a 0x3e00282d71c96 0x25453481190735 0x11e465184ad08f2) (w 0x2ac20a80d318e6 0x21a400782d70856 0x400288c7116e 0x140e688c0801f))))))) (q (q (q (q (q (q (w 0xc00788ab11aa 0x23540d088c0801f 0x14007811b045e 0x51446b40058006) (w 0x2242007c003000a 0x6462980118006 0x314c0074017800a 0x2ea007c0050032)) (q (w 0x178c29680510ab6 0x1a2c3c4839b0b06 0x19e43b7800918be 0x48c04a82050dde) (w 0x231445d85030ffe 0x64003886d119e 0x3c00b8479000a 0x6462980010006))) (q (q (w 0x314c45d4009800a 0x3e00180010032 0x22bc53a839f1141 0x314c0018007118a) (w 0x64542800f0032 0x1400b80090006 0x16c06288a08013 0x8143aa876f09c6)) (q (w 0x2b3c46b8223012a 0x5c3ff80090032 0x22ec0028007118a 0x314a007c0010006) (w 0x1400780178032 0x240098004801f 0x5c001800f115e 0x45fb4005800a)))) (q (q (q (w 0x82c67083e48013 0x12007c13703be 0x29dc54c86751c0a 0x1a8438686f50ebe) (w 0x22c433e867f0d02 0x367407d8c73024a 0x17c0698dbf13d6 0x4e000800503a6)) (q (w 0x40028dbf03a5 0x10ac0e9401785ae 0x5c42d80210033 0x14000888d1106) (w 0x7441888060802f 0xa40038449098a 0x223416b888510b6 0x1400b80110c7a))) (q (q (w 0x7cc010401b8002 0x5c008801b111a 0x74c45540118002 0x235200bc0050002) (w 0x6fc1d6401b8006 0x1c343aa8d7d19fa 0xdc04a872d127e 0xd3c463801703c6)) (q (w 0x1400888ab116e 0x2d6400540178002 0x1314006822b0662 0x400d80170c7a) (w 0x32c3e6400d802a 0x5c02380d309e2 0x6c434800d113a 0x6c00b80c7000a))))) (q (q (q (q (w 0x16c467a862a802b 0x2f342c2863d014a 0x177c2ab88c10dde 0xb9c5208d97154e) (w 0x543f582f3090a 0x3444e80ab082a 0x5c00d88b7069e 0x3600080050022)) (q (w 0x5600080190009 0x11b420980c90741 0x112427a8b79088a 0x17c04880a50c8a) (w 0xd8426380050022 0x81c43681890496 0x22bc22486450ffe 0x1c46288bb002a))) (q (q (w 0x400880050006 0x12c5db4015801a 0x3c005804d0ada 0x4dc0ef806b182e) (w 0x4040e58243000a 0x2c13b80688017 0x92c3f1815906d6 0xd3c0c480bf176e)) (q (w 0x228c45388a510be 0x18e400381d300be 0x400280110856 0x54006804509b2) (w 0x2e006801512da 0x22844578d131b2d 0x2c00388bb118a 0xc0028011001a)))) (q (q (q (w 0xacc458400f8002 0x1c45988a3112a 0x14006800b0086 0xd200ac0010022) (w 0x1400580151b7e 0x4c45240158022 0x2c0218007002a 0x365a009c011001a)) (q (w 0x218442f885d050e 0x10c2fc844b040e 0x3400786390016 0x400280110026) (w 0x218c2258206802b 0x3c31c8013002a 0x3e006800b000e 0x44002800b0731))) (q (q (w 0x1c05640138002 0x140008013001a 0x541cf8010802b 0xd3c08840178026) (w 0x5400584150086 0x3400b80d3024a 0x5600880050026 0x218445d80c70011)) (q (w 0x440008015001e 0x6dc70940018006 0x17f437b88ed067e 0x92c56b87110e12) (w 0xd9c1a7805f1512 0x3400580431b2e 0x1400980010a06 0x2fc01c40018022)))))) (q (w 0x5400088c510c6 0x44007800d000e 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h10 h12 h16 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h116 h120 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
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
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3995 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),(R Z2035 u56 56),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z344 79),(R Z4114 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1337 u74 74) u122 122),Z2345,Z3439⟩,⟨(R Z695 u16 16),Z1543,Z2488,Z3645⟩,⟨Z941,(R Z1815 u100 100),(R Z2829 u56 56),Z3820⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4014,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u21 Z1140 21),(R u121 Z2106 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z403,Z4132,Z403,Z403⟩,Z1378,Z2379,Z3512⟩,⟨(R u79 Z759 79),(R Z1579 u15 15),(R (R Z2593 u116 116) u122 122),Z3689⟩,⟨Z971,(R u101 Z1891 101),(R u120 Z2893 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1193 32),(R Z2219 u123 123),Z3302⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R Z4151 u60 60),(R u12 (R u10 Z473 10) 12),(R u12 (R u10 Z473 10) 12)⟩,(R u21 Z1456 21),(R u79 Z2412 79),Z3563⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),(R (R Z2645 u116 116) u123 123),Z3735⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1932 101),(R u57 Z2928 57),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z173,Z4057,Z173,Z173⟩,Z1256,(R u101 Z2311 101),Z3337⟩,⟨(R u79 Z555 79),(R u32 Z1503 32),(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨Z904,Z1765,(R Z2777 u56 56),Z3775⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),(R u57 Z3106 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R u120 Z2051 120),Z3188⟩,⟨⟨Z372,(R Z4118 u106 106),Z372,Z372⟩,Z1341,Z2353,Z3449⟩,⟨Z706,(R Z1548 u96 96),Z2541,Z3653⟩,⟨Z945,(R u36 Z1831 36),(R u120 Z2839 120),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R Z3258 u123 123)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4136,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R Z1391 u123 123),Z2383,Z3519⟩,⟨(R u79 Z767 79),(R u79 Z1596 79),Z2613,Z3708⟩,⟨Z981,(R u101 Z1896 101),(R u120 Z2905 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1215 120),Z2255,Z3318⟩,⟨⟨Z512,(R Z4157 u60 60),Z512,Z512⟩,Z1470,Z2416,Z3569⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R u37 (R u21 Z2716 21) 37),Z3752⟩,⟨Z1016,(R u101 Z1937 101),(R u121 Z2941 121),Z3912⟩⟩,⟨⟨⟨Z284,(R Z4062 u60 60),Z284,Z284⟩,(R u121 Z1274 121),(R u101 Z2322 101),Z3385⟩,⟨(R u12 (R u10 Z567 10) 12),(R u32 Z1511 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3610⟩,⟨Z922,(R u36 Z1774 36),(R u120 Z2793 120),Z3782⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u57 Z3118 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4003,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R Z2059 u100 100),(R Z3205 u122 122)⟩,⟨⟨Z383,(R Z4123 u106 106),Z383,Z383⟩,(R (R Z1363 u28 28) u59 59),Z2365,Z3495⟩,⟨(R Z720 u74 74),Z1553,(R (R Z2563 u52 52) u58 58),Z3660⟩,⟨Z956,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2849,Z3837⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4025,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R (R Z2191 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨⟨(R u65 Z450 65),Z4141,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1424,Z2390,Z3525⟩,⟨(R u79 Z774 79),(R Z1601 u96 96),(R Z2620 u59 59),Z3715⟩,⟨Z985,(R u37 Z1906 37),(R u120 Z2909 120),Z3883⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4045,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u120 Z1227 120),Z2276,Z3322⟩,⟨⟨(R u12 Z521 12),Z4161,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u85 Z1484 85),(R u79 Z2421 79),Z3575⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1727 36),(R u101 (R u85 Z2742 85) 101),Z3757⟩,⟨Z1026,Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3917⟩⟩,⟨⟨⟨Z290,Z4084,Z290,Z290⟩,Z1288,Z2332,Z3425⟩,⟨(R u79 Z645 79),(R u32 Z1515 32),Z2475,Z3616⟩,⟨Z926,Z1785,Z2797,Z3787⟩,⟨(R u85 Z1068 85),Z2009,(R u121 Z3143 121),Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,Z1129,(R u57 Z2074 57),(R Z3210 u122 122)⟩,⟨⟨Z395,Z4127,Z395,Z395⟩,(R Z1367 u59 59),Z2375,Z3506⟩,⟨(R u79 Z751 79),(R u32 Z1560 32),(R (R Z2588 u116 116) u122 122),Z3666⟩,⟨Z967,(R u37 Z1880 37),Z2858,Z3866⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1180,Z2198,(R u120 Z3295 120)⟩,⟨⟨(R u12 (R u10 Z463 10) 12),Z4146,(R u12 (R u10 Z463 10) 12),(R u12 (R u10 Z463 10) 12)⟩,(R (R Z1445 u76 76) u96 96),(R Z2406 u15 15),Z3550⟩,⟨(R u79 Z807 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2639,Z3721⟩,⟨Z992,(R u37 Z1910 37),(R u57 Z2924 57),Z3896⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4052,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 Z1242 57),Z2299,Z3327⟩,⟨(R Z538 u15 15),(R u85 Z1493 85),(R u79 Z2427 79),Z3589⟩,⟨Z896,(R Z1737 u33 33),Z2770,Z3761⟩,⟨(R Z1040 u116 116),(R u37 Z1969 37),(R (R Z3101 u122 122) u123 123),Z3944⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4093,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1315,Z2341,Z3433⟩,⟨(R u79 Z656 79),Z1525,Z2484,Z3620⟩,⟨Z931,Z1810,Z2806,Z3810⟩,⟨(R u21 Z1077 21),(R u36 Z2022 36),Z3158,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R Z3996 u106 106),(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1082 21),(R u120 Z2045 120),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),(R Z4115 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R Z1338 u74 74) u122 122),Z2346,Z3441⟩,⟨Z700,Z1544,(R u57 Z2490 57),Z3649⟩,⟨Z942,(R u36 Z1819 36),(R Z2830 u56 56),Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1141 21),(R u121 Z2109 121),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,Z1384,(R Z2380 u106 106),Z3514⟩,⟨(R u79 Z761 79),(R u79 Z1591 79),Z2594,Z3690⟩,⟨Z972,(R u101 Z1892 101),(R u120 Z2894 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4037,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1196 32),(R Z2220 u123 123),(R u120 Z3304 120)⟩,⟨⟨(R u12 (R u10 Z474 10) 12),Z4152,(R u12 (R u10 Z474 10) 12),(R u12 (R u10 Z474 10) 12)⟩,(R u21 Z1458 21),Z2413,Z3564⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2646 u123 123),Z3742⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3909⟩⟩,⟨⟨⟨Z179,Z4058,Z179,Z179⟩,(R u121 Z1265 121),(R u101 Z2313 101),Z3339⟩,⟨(R u79 Z556 79),(R u32 Z1504 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3601⟩,⟨Z906,(R u36 Z1770 36),(R u120 Z2790 120),Z3776⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),(R u57 Z3111 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4000,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),Z2052,Z3193⟩,⟨⟨(R Z374 u16 16),(R Z4119 u106 106),(R Z374 u16 16),(R Z374 u16 16)⟩,Z1352,Z2354,Z3458⟩,⟨Z717,(R Z1549 u96 96),Z2551,Z3654⟩,⟨Z946,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2840 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2170,(R Z3259 u123 123)⟩,⟨⟨(R u1 Z417 1),(R Z4138 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1392 u123 123),Z2385,Z3521⟩,⟨(R u79 Z771 79),Z1597,(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨Z982,(R u101 Z1898 101),(R u120 (R Z2906 u116 116) 120),Z3880⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,(R u120 Z1218 120),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3319⟩,⟨⟨(R u12 Z515 12),Z4158,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u85 Z1475 85),(R u79 Z2417 79),Z3570⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1723 36),(R u37 (R u21 Z2719 21) 37),Z3754⟩,⟨Z1017,(R u101 Z1938 101),(R u121 Z2942 121),Z3913⟩⟩,⟨⟨⟨Z287,Z4063,Z287,Z287⟩,(R u121 Z1277 121),Z2325,Z3399⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1512 32),Z2462,Z3613⟩,⟨Z923,(R u36 Z1775 36),(R u120 Z2794 120),Z3783⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u121 Z3132 121),(R Z3958 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4004,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),Z2064,(R Z3206 u122 122)⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,(R (R Z1364 u28 28) u59 59),Z2369,Z3496⟩,⟨Z721,(R u32 Z1554 32),(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨Z957,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2850,Z3840⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4026,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1167 85),(R (R Z2193 u44 44) u59 59),Z3291⟩,⟨⟨(R Z455 u74 74),Z4142,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1429,Z2394,Z3545⟩,⟨(R u79 Z775 79),(R u32 Z1608 32),Z2632,Z3716⟩,⟨Z988,(R u37 Z1907 37),(R u120 (R Z2910 u116 116) 120),Z3884⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4047 u60 60),(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1229 u96 96),(R u37 Z2278 37),Z3323⟩,⟨⟨(R u12 Z522 12),(R Z4165 u60 60),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u85 Z1487 85),(R u79 Z2424 79),Z3577⟩,⟨Z883,(R u36 Z1728 36),(R u101 (R u85 Z2745 85) 101),Z3758⟩,⟨Z1029,(R u37 Z1959 37),Z3097,Z3941⟩⟩,⟨⟨⟨Z293,Z4086,Z293,Z293⟩,(R u10 Z1296 10),Z2333,Z3427⟩,⟨(R u79 Z647 79),(R u32 Z1516 32),Z2479,Z3617⟩,⟨Z927,(R Z1791 u33 33),Z2798,Z3789⟩,⟨(R u85 Z1073 85),Z2011,(R u121 Z3144 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4011 u60 60),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u21 Z1130 21),(R u57 Z2076 57),Z3211⟩,⟨⟨Z400,Z4128,Z400,Z400⟩,Z1369,(R Z2376 u106 106),Z3508⟩,⟨(R u79 Z754 79),(R u32 Z1562 32),(R (R Z2589 u116 116) u122 122),Z3668⟩,⟨Z968,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2887 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4031 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,Z2201,Z3296⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z4147,(R u12 (R u10 Z470 10) 12),(R u12 (R u10 Z470 10) 12)⟩,Z1447,(R Z2408 u15 15),Z3551⟩,⟨(R u79 Z812 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2641 u116 116) u123 123),Z3722⟩,⟨Z995,(R u37 Z1911 37),(R u57 Z2925 57),Z3900⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4054 u106 106),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3328⟩,⟨(R u79 Z550 79),Z1496,(R u79 Z2428 79),Z3591⟩,⟨Z898,Z1757,Z2771,Z3762⟩,⟨(R Z1041 u116 116),(R u37 Z1970 37),(R (R (R Z3102 u116 116) u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨(R u79 Z334 79),(R Z4098 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1316,Z2342,Z3434⟩,⟨(R u79 Z657 79),Z1532,Z2485,Z3639⟩,⟨Z932,Z1811,Z2823,Z3813⟩,⟨(R u21 Z1078 21),(R u36 Z2024 36),Z3166,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3997,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1083 21),Z2046,(R Z3183 u58 58)⟩,⟨⟨(R Z349 u69 69),(R Z4116 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1339 u74 74) u122 122),Z2348,Z3445⟩,⟨Z701,Z1545,(R u121 Z2516 121),Z3651⟩,⟨Z943,(R u36 Z1822 36),(R u120 Z2837 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R Z2112 u106 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,(R Z1389 u123 123),(R Z2381 u106 106),Z3515⟩,⟨(R u79 Z762 79),Z1592,Z2606,Z3696⟩,⟨Z979,(R u101 Z1894 101),(R u120 Z2899 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4039 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),(R Z2221 u123 123),(R u120 Z3307 120)⟩,⟨⟨(R u12 (R u10 Z475 10) 12),Z4153,(R u12 (R u10 Z475 10) 12),(R u12 (R u10 Z475 10) 12)⟩,(R u21 Z1461 21),Z2414,Z3566⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),Z2700,Z3746⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1934 101),(R u121 Z2939 121),Z3910⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4059,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1268 121),(R u101 Z2316 101),Z3341⟩,⟨(R u79 Z557 79),Z1507,(R (R Z2459 u16 16) u64 64),Z3602⟩,⟨Z908,(R u36 Z1771 36),(R u120 Z2791 120),Z3778⟩,⟨(R u21 Z1057 21),(R u101 Z1988 101),(R u57 Z3112 57),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4001,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u120 Z2053 120),Z3200⟩,⟨⟨(R Z378 u16 16),(R (R Z4121 u60 60) u106 106),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1355,Z2358,Z3488⟩,⟨(R Z718 u74 74),(R Z1550 u96 96),Z2560,Z3656⟩,⟨Z953,(R (R u36 Z1840 36) u44 44),(R u120 Z2841 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4023 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1158 85),Z2181,(R Z3260 u123 123)⟩,⟨⟨(R u65 Z446 65),Z4139,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1393 u123 123),Z2387,Z3522⟩,⟨(R u79 Z772 79),(R u79 Z1598 79),(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨Z983,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2907 u116 116) 120),Z3881⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u120 Z1221 120),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3320⟩,⟨⟨(R u12 Z516 12),Z4159,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u85 Z1481 85),(R u79 Z2418 79),Z3572⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1724 36),(R u37 (R u21 Z2720 21) 37),Z3755⟩,⟨Z1020,(R u101 Z1939 101),(R u121 Z2943 121),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z288,Z4064,Z288,Z288⟩,(R u121 Z1280 121),Z2329,Z3417⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1513 32),Z2472,Z3614⟩,⟨Z924,Z1782,(R u120 Z2795 120),Z3784⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),(R u121 Z3137 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R Z3207 u122 122)⟩,⟨⟨Z388,Z4125,Z388,Z388⟩,(R (R Z1365 u28 28) u59 59),Z2370,Z3500⟩,⟨(R Z722 u74 74),(R u32 Z1557 32),(R Z2566 u58 58),Z3663⟩,⟨Z959,(R u37 Z1875 37),Z2851,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R (R Z2194 u44 44) u59 59),(R u120 Z3292 120)⟩,⟨⟨(R u12 (R u10 Z460 10) 12),Z4143,(R u12 (R u10 Z460 10) 12),(R u12 (R u10 Z460 10) 12)⟩,Z1435,Z2399,Z3546⟩,⟨(R u79 Z776 79),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2633,Z3718⟩,⟨Z989,(R u37 Z1908 37),(R u120 (R Z2911 u116 116) 120),Z3885⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4048,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1235,(R u37 Z2287 37),Z3325⟩,⟨⟨Z528,(R Z4166 u60 60),Z528,Z528⟩,(R u85 Z1488 85),Z2425,Z3578⟩,⟨Z894,Z1729,(R u101 (R u85 Z2746 85) 101),Z3759⟩,⟨(R Z1037 u116 116),(R u37 Z1960 37),(R (R (R Z3099 u116 116) u122 122) u123 123),Z3942⟩⟩,⟨⟨⟨Z300,Z4088,Z300,Z300⟩,(R u10 Z1305 10),Z2335,Z3428⟩,⟨(R u79 Z648 79),Z1518,Z2482,Z3618⟩,⟨Z929,Z1808,Z2799,Z3791⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u36 Z2016 36),(R u121 Z3150 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4012 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1131 21),(R u57 Z2080 57),Z3231⟩,⟨⟨Z401,(R Z4130 u60 60),Z401,Z401⟩,Z1372,(R Z2377 u106 106),Z3509⟩,⟨(R u79 Z755 79),Z1566,(R (R Z2591 u116 116) u122 122),Z3670⟩,⟨Z969,(R u101 Z1889 101),(R u120 Z2888 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1187 32),Z2205,(R u120 Z3298 120)⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z4148,(R u12 (R u10 Z471 10) 12),(R u12 (R u10 Z471 10) 12)⟩,(R u21 Z1449 21),Z2409,Z3557⟩,⟨Z818,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2642 u116 116) u123 123),Z3724⟩,⟨Z1001,(R u37 Z1913 37),(R u57 Z2926 57),Z3901⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4055,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u57 Z1248 57),(R u101 Z2307 101),Z3331⟩,⟨(R u79 Z551 79),Z1500,Z2435,Z3593⟩,⟨Z899,(R (R Z1760 u100 100) u106 106),Z2773,Z3763⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R (R Z3104 u116 116) u122 122),Z3948⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4100,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1325,Z2343,Z3436⟩,⟨Z671,Z1533,Z2486,Z3641⟩,⟨Z934,(R Z1813 u100 100),Z2824,Z3816⟩,⟨(R u21 Z1079 21),Z2026,Z3178,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1085 21),(R u120 Z2047 120),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z353,(R Z4117 u106 106),Z353,Z353⟩,(R (R Z1340 u74 74) u122 122),Z2351,Z3447⟩,⟨Z705,Z1546,Z2537,Z3652⟩,⟨Z944,(R u36 Z1825 36),(R u120 Z2838 120),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u10 Z2135 10),Z3239⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4135,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R Z1390 u123 123),Z2382,Z3517⟩,⟨(R u79 Z764 79),(R u79 Z1595 79),Z2607,Z3707⟩,⟨Z980,(R u101 Z1895 101),(R u120 Z2900 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1205 u56 56),(R Z2222 u123 123),Z3317⟩,⟨⟨(R u10 Z484 10),(R Z4156 u60 60),(R u10 Z484 10),(R u10 Z484 10)⟩,(R u21 Z1462 21),(R u79 Z2415 79),Z3568⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3749⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1936 101),(R u121 Z2940 121),Z3911⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4060,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3375⟩,⟨Z558,Z1510,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3603⟩,⟨Z920,(R u36 Z1773 36),(R u120 Z2792 120),Z3780⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u57 Z3117 57),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u120 Z2057 120),Z3204⟩,⟨⟨(R Z379 u16 16),(R Z4122 u106 106),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1358,Z2359,Z3491⟩,⟨(R Z719 u74 74),(R Z1552 u96 96),(R (R Z2562 u52 52) u58 58),Z3658⟩,⟨Z954,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2842 120),Z3835⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u85 Z1159 85),Z2188,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1422,Z2388,Z3524⟩,⟨(R u79 Z773 79),(R u79 Z1599 79),(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨Z984,Z1905,(R u120 (R Z2908 u116 116) 120),Z3882⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4044,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u120 Z1224 120),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3321⟩,⟨⟨(R u12 Z520 12),Z4160,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u85 Z1482 85),Z2420,Z3574⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1726 36),(R u101 (R u85 Z2736 85) 101),Z3756⟩,⟨Z1021,(R u101 Z1941 101),(R u121 Z2944 121),Z3916⟩⟩,⟨⟨⟨Z289,(R Z4082 u106 106),Z289,Z289⟩,Z1282,Z2330,Z3418⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1514 32),Z2474,Z3615⟩,⟨Z925,Z1783,Z2796,Z3786⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u121 Z3138 121),Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4007,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R u57 Z2070 57),(R Z3209 u122 122)⟩,⟨⟨Z392,Z4126,Z392,Z392⟩,(R (R Z1366 u28 28) u59 59),Z2371,Z3505⟩,⟨(R Z723 u74 74),(R u32 Z1558 32),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨Z962,(R u37 Z1879 37),Z2852,Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3293⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R Z4145 u60 60),(R u12 (R u10 Z462 10) 12),(R u12 (R u10 Z462 10) 12)⟩,(R (R Z1441 u76 76) u96 96),(R Z2404 u15 15),Z3547⟩,⟨(R u79 Z805 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2636,Z3719⟩,⟨Z990,(R u37 Z1909 37),(R u57 Z2923 57),Z3886⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4049,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1239 57),(R u37 Z2290 37),Z3326⟩,⟨⟨Z532,Z4167,Z532,Z532⟩,(R u85 Z1490 85),(R u79 Z2426 79),Z3579⟩,⟨Z895,Z1732,Z2753,Z3760⟩,⟨(R Z1038 u116 116),(R u37 Z1961 37),(R (R (R Z3100 u116 116) u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4090,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1310 u28 28) u58 58),Z2340,Z3432⟩,⟨Z651,Z1519,Z2483,Z3619⟩,⟨Z930,Z1809,Z2804,Z3792⟩,⟨Z1076,(R u36 Z2018 36),Z3155,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4013,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u21 Z1133 21),(R u121 Z2102 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z402,Z4131,Z402,Z402⟩,Z1375,(R Z2378 u106 106),Z3510⟩,⟨(R u79 Z756 79),Z1571,(R Z2592 u122 122),Z3672⟩,⟨Z970,(R u101 Z1890 101),(R u120 Z2889 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4033,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1190 32),(R Z2217 u123 123),(R u120 Z3301 120)⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z4149,(R u12 (R u10 Z472 10) 12),(R u12 (R u10 Z472 10) 12)⟩,(R u21 Z1452 21),Z2411,Z3560⟩,⟨(R (R Z829 u76 76) u96 96),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2644 u116 116) u123 123),Z3733⟩,⟨(R Z1010 u28 28),Z1931,(R u57 Z2927 57),Z3902⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4056,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u57 Z1251 57),(R u101 Z2310 101),Z3333⟩,⟨Z554,(R u32 Z1501 32),Z2437,Z3596⟩,⟨Z901,(R (R Z1762 u100 100) u106 106),(R Z2776 u56 56),Z3764⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),Z3105,(R Z3950 u106 106)⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4102,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1336 u122 122),Z2344,Z3437⟩,⟨(R u10 Z690 10),Z1536,Z2487,Z3644⟩,⟨Z936,(R Z1814 u100 100),Z2826,Z3817⟩,⟨(R u21 Z1080 21),(R u36 Z2029 36),(R (R Z3179 u58 58) u64 64),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
