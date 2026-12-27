import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1970121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 57349) (lf 57349)) (node (lf 103914386186389) (lf 15772319828) (lf 103914386186389) (lf 103914386186389)) (lf 12416524441) (lf 123709622509769)) (node (node (lf 110512261111943) (lf 3326271) (lf 110512261111943) (lf 110512261111943)) (lf 55528357437477) (lf 12819292335) (lf 6510338081)) (node (node (lf 14161240211) (lf 85772107743256) (lf 14161240211) (lf 14161240211)) (lf 8560118009301034123400) (lf 127007486173319) (lf 7584161893)) (node (node (lf 100615985488019) (lf 13087604776) (lf 100615985488019) (lf 100615985488019)) (lf 11879702697) (lf 6375989319) (lf 2007219))) (node (node (node (lf 2483200005) (lf 3178773) (lf 2483200005) (lf 2483200005)) (node (lf 88521357615255) (lf 15301697636) (lf 88521357615255) (lf 88521357615255)) (lf 16845856923) (lf 8255168603)) (node (node (lf 9887797121271134789636) (lf 3293515) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 125906229502117) (lf 103366442483872) (lf 15504023779)) (node (node (lf 46731190509573) (lf 10201464856) (lf 46731190509573) (lf 46731190509573)) (lf 7315267629) (lf 119310502125765) (lf 128108407095464)) (node (node (lf 13745371906056) (lf 123157382692916) (lf 13745371906056) (lf 13745371906056)) (lf 12550840499) (lf 62128917192721) (lf 16443547829))) (node (node (node (lf 2617319431) (lf 3195173) (lf 2617319431) (lf 2617319431)) (lf 53328528777241) (lf 16980091067) (lf 68725718556749)) (node (node (lf 113810124972175) (lf 3228003) (lf 113810124972175) (lf 113810124972175)) (lf 88859811084653856798556166) (lf 55531042021381) (lf 130307497435301)) (node (node (lf 117108525670533) (lf 10469900316) (lf 117108525670533) (lf 117108525670533)) (lf 15906218125) (lf 745539) (lf 139104127590605)) (node (node (lf 17044376608787) (lf 15772074038) (lf 17044376608787) (lf 17044376608787)) (lf 134702591025301) (lf 8043744303020015894674) (lf 2056411))) (node (node (node (lf 40133852209159) (lf 3326251) (lf 40133852209159) (lf 40133852209159)) (lf 10805813401) (lf 34638576148511) (lf 139103053717709)) (node (node (lf 7674638256168252850312) (lf 3342721) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26940786663461) (lf 8412670172895966150788) (lf 131407277777063)) (node (node (lf 47830433718279) (lf 11274616867) (lf 47830433718279) (lf 47830433718279)) (lf 11879702671) (lf 5167947789) (lf 1076488969238724782)) (node (node (lf 981886983952629915) (lf 1597552) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015777091751) (lf 9003002018649834291348) (lf 1139548160517701820)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8117414157133615939732) (lf 125358687682646) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094124083) (lf 123709622493337)) (node (node (lf 92919001325701) (lf 3260741) (lf 92919001325701) (lf 92919001325701)) (lf 55528894341157) (lf 12819341473) (lf 123709890961569)) (node (node (lf 29138736029715) (lf 98966247473176) (lf 29138736029715) (lf 29138736029715)) (lf 876589) (lf 8486466154191170060422) (lf 57731139051561)) (node (node (lf 118208171532423) (lf 123156577386536) (lf 118208171532423) (lf 118208171532423)) (lf 97318390276241) (lf 6375989263) (lf 2023603))) (node (node (node (lf 10000343173) (lf 3211543) (lf 10000343173) (lf 10000343173)) (node (lf 7010483411371519295630) (lf 15435956326) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570860085) (lf 14832853203)) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (lf 1026919682631073957) (lf 811075) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 92369446043676) (lf 86321931657363) (lf 86321931657363)) (lf 4094009357) (lf 128107668971721) (lf 1007723)) (node (node (lf 119307817394327) (lf 15772057652) (lf 119307817394327) (lf 119307817394327)) (lf 837769598330101906) (lf 123709085573265) (lf 2023607))) (node (node (node (lf 4765048839) (lf 3326245) (lf 4765048839) (lf 4765048839)) (lf 10625756950164884652056) (lf 12685058221) (lf 105181121517887267174711324)) (node (node (lf 927837191354318991) (lf 3244397) (lf 927837191354318991) (lf 927837191354318991)) (lf 127005338443943) (lf 125907840344261) (lf 9003056068993060733092)) (node (node (lf 7822122132367603810436) (lf 98966650126366) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228259887) (lf 1679555) (lf 1135037413930598572)) (node (node (lf 10404369013426366930962) (lf 13423370312) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9002839869819446395028) (lf 6174711828) (lf 8389615677))) (node (node (node (lf 40134925950981) (lf 3162419) (lf 40134925950981) (lf 40134925950981)) (lf 15100813469) (lf 12819325111) (lf 8265136760400524181660)) (node (node (lf 3422724115) (lf 9663963152) (lf 3422724115) (lf 3422724115)) (lf 468400752277372964) (lf 47833655336967) (lf 9076870068535266394278)) (node (node (lf 47830836371463) (lf 13422362659) (lf 47830836371463) (lf 47830836371463)) (lf 16040452263) (lf 15906513101) (lf 7584194609)) (node (node (lf 33537051025429) (lf 117661166649416) (lf 33537051025429) (lf 33537051025429)) (lf 9076653869361651925142) (lf 6308945942) (lf 137455464202430)))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1204359) (lf 1204359)) (node (lf 52229017165847) (lf 138552827412566) (lf 52229017165847) (lf 52229017165847)) (lf 3959840795) (lf 1008925627905638552)) (node (node (lf 110512261177481) (lf 3211591) (lf 110512261177481) (lf 110512261177481)) (lf 88255274414894044026257412) (lf 12685090977) (lf 1013430876934635680)) (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (lf 1433773) (lf 40136939708425) (lf 7047028777)) (node (node (lf 7895918115861830975622) (lf 11275206696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1466419) (lf 16040714439) (lf 1859795))) (node (node (node (lf 11074117765) (lf 3244315) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 16912449643) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 1126020867820241050)) (node (node (lf 918828892453707908) (lf 3293533) (lf 918828892453707908) (lf 918828892453707908)) (lf 30239724216359) (lf 1859779) (lf 486445941139456036)) (node (node (lf 117108525670547) (lf 13087506460) (lf 117108525670547) (lf 117108525670547)) (lf 12685025453) (lf 8560262138234951729288) (lf 2056427)) (node (node (lf 119309428007049) (lf 13087719478) (lf 119309428007049) (lf 119309428007049)) (lf 33538661720085) (lf 123709085524113) (lf 2056315))) (node (node (node (lf 11208351879) (lf 3260711) (lf 11208351879) (lf 11208351879)) (lf 10805829789) (lf 16980091053) (lf 139103053766869)) (node (node (lf 44533509398537) (lf 3342703) (lf 44533509398537) (lf 44533509398537)) (lf 100617059360903) (lf 125907571875973) (lf 61029808365639)) (node (node (lf 7822230220957885309060) (lf 116558836432926) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3154436111) (lf 1794243) (lf 62129856897103)) (node (node (lf 120407194837147) (lf 14362894422) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680295) (lf 121510599237843) (lf 8389369917))) (node (node (node (lf 40134926082057) (lf 3244349) (lf 40134926082057) (lf 40134926082057)) (lf 15100813457) (lf 12819292319) (lf 53332690001999)) (node (node (lf 10134659219) (lf 9664225296) (lf 10134659219) (lf 10134659219)) (lf 101716705222823) (lf 118211393167559) (lf 62129454243941)) (node (node (lf 84023517546408279781031942) (lf 15301640227) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8781505959783715618958) (lf 13758931085) (lf 1007715)) (node (node (lf 51129505521685) (lf 13422649416) (lf 51129505521685) (lf 51129505521685)) (lf 12416639157) (lf 972895731106496662) (lf 137455464202430)))) (node (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 52228882882575) (lf 15772418144) (lf 52228882882575) (lf 52228882882575)) (lf 12685107355) (lf 1794139)) (node (node (lf 7379454317793297612932) (lf 3162443) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 99517145063557) (lf 104466222612656) (lf 1013430876934635680)) (node (node (lf 29138736029701) (lf 125354526933016) (lf 29138736029701) (lf 29138736029701)) (lf 128655344124076) (lf 468414498119122952) (lf 128108474212521)) (node (node (lf 18143619768341) (lf 13087703092) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 62127843418185) (lf 16980549861))) (node (node (node (lf 13221798021) (lf 3211553) (lf 13221798021) (lf 13221798021)) (lf 18144022437905) (lf 11658900734477227884572) (lf 51133398294557)) (node (node (lf 9961593105864873598982) (lf 3318163) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 56627600613383) (lf 46734143692805) (lf 125909316706469)) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (lf 11611185293) (lf 745549) (lf 68726792429613)) (node (node (lf 7969822186296669536392) (lf 123157516910646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32988905898004) (lf 14295916691) (lf 13946297033705294348346))) (node (node (node (lf 13356032135) (lf 3195179) (lf 13356032135) (lf 13356032135)) (lf 123705863954585) (lf 139100905971869) (lf 123709890928797)) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 819750800968704134) (lf 125908377182341) (lf 495453140528414758)) (node (node (lf 47830433718291) (lf 10604077086) (lf 47830433718291) (lf 47830433718291)) (lf 7449468943) (lf 6241787981) (lf 16040911055)) (node (node (lf 120407194820755) (lf 15435874371) (lf 120407194820755) (lf 120407194820755)) (lf 34088551858214) (lf 8117540287063797563540) (lf 139104127525053))) (node (node (node (lf 84122371432583) (lf 3211583) (lf 84122371432583) (lf 84122371432583)) (lf 417827) (lf 1564831) (lf 12913153249393756454942)) (node (node (lf 10403111059) (lf 123154966773776) (lf 10403111059) (lf 10403111059)) (lf 6789194545579406164104) (lf 118210990497927) (lf 7584161895)) (node (node (lf 118208171548823) (lf 16912449571) (lf 118208171548823) (lf 118208171548823)) (lf 26941055115281) (lf 8707854109071898083468) (lf 2023669)) (node (node (lf 2213753419977885646860) (lf 123159530176596) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 12416639129) (lf 1108003719927611542) (lf 925793))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 155653) (lf 155653)) (node (lf 103914386186381) (lf 14227996756) (lf 103914386186381) (lf 103914386186381)) (lf 833265998702641304) (lf 123709622509721)) (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (lf 29139809902597) (lf 12819292319) (lf 6510321697)) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8560118009301034107016) (lf 127008023044231) (lf 62129454227497)) (node (node (lf 118208171532435) (lf 109962437656616) (lf 118208171532435) (lf 118208171532435)) (lf 97318524493969) (lf 7449731143) (lf 2056439))) (node (node (node (lf 4630683653) (lf 3227925) (lf 4630683653) (lf 4630683653)) (node (lf 105014166282391) (lf 15301738596) (lf 105014166282391) (lf 105014166282391)) (lf 9224227824150620029082) (lf 6376087579)) (node (node (lf 86321394720901) (lf 3342667) (lf 86321394720901) (lf 86321394720901)) (lf 125905692565637) (lf 1597507) (lf 1053968771944571074)) (node (node (lf 46732801187861) (lf 138548666662936) (lf 46732801187861) (lf 46732801187861)) (lf 4094009381) (lf 110514274869385) (lf 893035)) (node (node (lf 17593863946248) (lf 125356405981236) (lf 17593863946248) (lf 17593863946248)) (lf 12148170899) (lf 101553901283135817486237712) (lf 16443416757))) (node (node (node (lf 4764803079) (lf 3227941) (lf 4764803079) (lf 4764803079)) (lf 53328528777233) (lf 103916399665309) (lf 51132995575837)) (node (node (lf 96217938911367) (lf 3309923) (lf 96217938911367) (lf 96217938911367)) (lf 88859811120685952352403462) (lf 97926090784102505085681668) (lf 9003074085041039229124)) (node (node (lf 117110136348821) (lf 138548935098396) (lf 117110136348821) (lf 117110136348821)) (lf 8707709976289488437388) (lf 876635) (lf 139104127590573)) (node (node (lf 50029859676187) (lf 12214730806) (lf 50029859676187) (lf 50029859676187)) (lf 6936804533563976614036) (lf 1744981) (lf 2056379))) (node (node (node (lf 40134925950983) (lf 3178801) (lf 40134925950983) (lf 40134925950983)) (lf 123705863938201) (lf 34638307647519) (lf 121510330736797)) (node (node (lf 7674638256168252833928) (lf 83572547584016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 22542605918217) (lf 1630279) (lf 128108608413863)) (node (node (lf 47832447000599) (lf 12080021539) (lf 47832447000599) (lf 47832447000599)) (lf 16040468655) (lf 7315628109) (lf 7584211053)) (node (node (lf 981886983818403986) (lf 16912449603) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 1761367) (lf 1139544861982818492)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615890572) (lf 126458199326806) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8254890043) (lf 119311307448473)) (node (node (lf 110511187370117) (lf 3293509) (lf 110511187370117) (lf 110511187370117)) (lf 55528894275589) (lf 12819308705) (lf 123709890896033)) (node (node (lf 46730922074131) (lf 100065759117336) (lf 46730922074131) (lf 46730922074131)) (lf 483375) (lf 8486466157489704943750) (lf 7584161865)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 11879686289) (lf 14027448519) (lf 2056419))) (node (node (node (lf 11074084997) (lf 3277079) (lf 11074084997) (lf 11074084997)) (node (lf 720663361889681550) (lf 138553901154406) (lf 720663361889681550) (lf 720663361889681550)) (lf 68723570860061) (lf 14832853147)) (node (node (lf 112710479126669) (lf 3178845) (lf 112710479126669) (lf 112710479126669)) (lf 1026915284316102788) (lf 1614019) (lf 55531981545509)) (node (node (lf 99516071190675) (lf 98966515908636) (lf 99516071190675) (lf 99516071190675)) (lf 7315365933) (lf 8560262142083443769540) (lf 1941739)) (node (node (lf 88520954912905) (lf 12080513076) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 123709085556937) (lf 16577781975))) (node (node (node (lf 10134560903) (lf 3162407) (lf 10134560903) (lf 10134560903)) (lf 10625756950164884652048) (lf 12685058205) (lf 123709890978005)) (node (node (lf 927837191354310790) (lf 3342701) (lf 927837191354310790) (lf 927837191354310790)) (lf 100616656707719) (lf 112713432342661) (lf 9003074083391570215076)) (node (node (lf 7822230220957885309074) (lf 100066161770526) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3288719375) (lf 1794253) (lf 1067481769849749676)) (node (node (lf 10404369013426501148690) (lf 14227767363) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9002857884217955877012) (lf 5704810516) (lf 68727731888189))) (node (node (node (lf 22541666230281) (lf 3277107) (lf 22541666230281) (lf 22541666230281)) (lf 10805780625) (lf 12819325087) (lf 9298167940976811278492)) (node (node (lf 1812127763) (lf 92368640737296) (lf 1812127763) (lf 1812127763)) (lf 468396903785332744) (lf 56630687948871) (lf 9076843046387410583718)) (node (node (lf 47832447049751) (lf 14227767331) (lf 47832447049751) (lf 47832447049751)) (lf 12819226767) (lf 14027432077) (lf 62129722499121)) (node (node (lf 51129237069845) (lf 123158724870216) (lf 51129237069845) (lf 51129237069845)) (lf 9076626847213796245654) (lf 5839044630) (lf 16779231422)))) (node (node (node (node (lf 1597575) (lf 3211529) (lf 1597575) (lf 1597575)) (node (lf 52231030448159) (lf 125359358771296) (lf 52231030448159) (lf 52231030448159)) (lf 8254873627) (lf 977398781112287384)) (node (node (lf 110512261243017) (lf 3227975) (lf 110512261243017) (lf 110512261243017)) (lf 99517413531813) (lf 12685025441) (lf 123709823844512)) (node (node (lf 15944596496389) (lf 116558433779736) (lf 15944596496389) (lf 15944596496389)) (lf 1532077) (lf 44535120453641) (lf 128108608659657)) (node (node (lf 7896026202252887867526) (lf 138549740404776) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3691421747) (lf 13893165199) (lf 1859763))) (node (node (node (lf 13221601413) (lf 3277083) (lf 13221601413) (lf 13221601413)) (node (lf 18144022470681) (lf 16913358972) (lf 18144022470681) (lf 18144022470681)) (lf 68723570745373) (lf 1810525)) (node (node (lf 17043571204103) (lf 3342685) (lf 17043571204103) (lf 17043571204103)) (lf 56628003282983) (lf 1613893) (lf 468429893160960036)) (node (node (lf 117110136283283) (lf 109961632350236) (lf 117110136283283) (lf 117110136283283)) (lf 11879686285) (lf 8560262142083443769480) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 109963377180726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32988906012708) (lf 941365585509941392) (lf 8389615707))) (node (node (node (lf 13355835527) (lf 3309863) (lf 13355835527) (lf 13355835527)) (lf 123705863954589) (lf 16980091037) (lf 139103053766813)) (node (node (lf 2951623176328392572936) (lf 3252619) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 127005875364007) (lf 125908377247941) (lf 56631493189671)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (lf 7449468967) (lf 1053962173398220994) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 15033172035) (lf 102814874558611) (lf 102814874558611)) (lf 34638307680279) (lf 121510330785941) (lf 68726792364093))) (node (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8264866511433774596240) (lf 1564855) (lf 53332690001951)) (node (node (lf 10403094675) (lf 109960827043856) (lf 10403094675) (lf 10403094675)) (lf 128104984289445) (lf 127007486189767) (lf 7047274597)) (node (node (lf 100615582834835) (lf 15435874339) (lf 100615582834835) (lf 100615582834835)) (lf 1450033) (lf 15906611405) (lf 1007667)) (node (node (lf 51131384602653) (lf 13422690376) (lf 51131384602653) (lf 51131384602653)) (lf 101717107974313) (lf 1108004270019068054) (lf 1024113)))) (node (node (node (node (lf 1409359877) (lf 3244301) (lf 1409359877) (lf 1409359877)) (node (lf 52231030431759) (lf 15033303136) (lf 52231030431759) (lf 52231030431759)) (lf 16845873339) (lf 6376104027)) (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (lf 125906229469349) (lf 104466222612640) (lf 1859683)) (node (node (lf 46730922074117) (lf 126454038577176) (lf 46730922074117) (lf 46730922074117)) (lf 1417261) (lf 468418346611163144) (lf 128108541542600)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 62128917192777) (lf 16980549845))) (node (node (node (lf 7231862348606289805445) (lf 3244321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 53328528793625) (lf 11658900734476825231388) (lf 53332555767885)) (node (node (lf 87420906365063) (lf 3342687) (lf 87420906365063) (lf 87420906365063)) (lf 56628540203047) (lf 55530236715013) (lf 130307766132933)) (node (node (lf 117108257235077) (lf 125354795368476) (lf 117108257235077) (lf 117108257235077)) (lf 15906218149) (lf 876621) (lf 110016382146554406048989228)) (node (node (lf 7969822190145161576584) (lf 125356540198966) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995749) (lf 14698602707) (lf 2072827))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10805829777) (lf 139100905906333) (lf 139103322218701)) (node (node (lf 7674566190327676371080) (lf 3277179) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1035923583082487942) (lf 7822338331541218279556) (lf 468430992672604198)) (node (node (lf 30238650343447) (lf 15771877406) (lf 30238650343447) (lf 30238650343447)) (lf 4058562945784431820814) (lf 7315529805) (lf 16040911023)) (node (node (lf 120409073901723) (lf 1925187) (lf 120409073901723) (lf 120409073901723)) (lf 34088551858198) (lf 9003002018649834406036) (lf 1139548161054703836))) (node (node (node (lf 110510650499207) (lf 3244351) (lf 110510650499207) (lf 110510650499207)) (lf 811043) (lf 105015911309471) (lf 1843297)) (node (node (lf 12013723795) (lf 9664552976) (lf 12013723795) (lf 12013723795)) (lf 8560118009301034123428) (lf 127007083520135) (lf 7047274569)) (node (node (lf 100615582834823) (lf 98967321215016) (lf 100615582834823) (lf 100615582834823)) (lf 62125695672361) (lf 1695823) (lf 2056437)) (node (node (lf 3394471143134332141580) (lf 125358553464916) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 12416622761) (lf 123709622509781) (lf 211114554949728))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 6936696433977169445004) (lf 138552693194836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1531963) (lf 119311441666201)) (node (node (lf 92918464454789) (lf 3178821) (lf 92918464454789) (lf 92918464454789)) (lf 55528894308389) (lf 12819226783) (lf 436900847076114464)) (node (node (lf 1220629) (lf 10200834072) (lf 1220629) (lf 1220629)) (lf 385069) (lf 7896134315035445444742) (lf 7047258185)) (node (node (lf 118209782145171) (lf 116559507521576) (lf 118209782145171) (lf 118209782145171)) (lf 11879702673) (lf 5302181903) (lf 2023651))) (node (node (node (lf 4630814725) (lf 3277077) (lf 4630814725) (lf 4630814725)) (node (lf 105014032031895) (lf 138553766936676) (lf 105014032031895) (lf 105014032031895)) (lf 1548349) (lf 8255135771)) (node (node (lf 95117487743109) (lf 3178833) (lf 95117487743109) (lf 95117487743109)) (lf 125906229436549) (lf 565315) (lf 1876069)) (node (node (lf 46732801122309) (lf 86871887822876) (lf 46732801122309) (lf 46732801122309)) (lf 3020201997) (lf 114912455614601) (lf 909419)) (node (node (lf 17593863929864) (lf 126455917625396) (lf 17593863929864) (lf 17593863929864)) (lf 12550856883) (lf 101553901350691461298487312) (lf 2023655))) (node (node (node (lf 2617434119) (lf 3260709) (lf 2617434119) (lf 2617434119)) (lf 53328528744465) (lf 139100906021045) (lf 68725718556701)) (node (node (lf 113810124955783) (lf 3342691) (lf 113810124955783) (lf 113810124955783)) (lf 100617059377319) (lf 97926681079912863791333380) (lf 9003074085041039229092)) (node (node (lf 117110136283269) (lf 10603487262) (lf 117110136283269) (lf 117110136283269)) (lf 1433647) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 10404368998033204142098) (lf 138550679928886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9002857885867424759972) (lf 51132995510293) (lf 2072701))) (node (node (node (lf 22541666164741) (lf 3211569) (lf 22541666164741) (lf 22541666164741)) (lf 10805813393) (lf 1432179320012849198) (lf 139103053717661)) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (lf 26940786663433) (lf 47834058006599) (lf 131407143297191)) (node (node (lf 47830836371475) (lf 12214255651) (lf 47830836371475) (lf 47830836371475)) (lf 12819226791) (lf 14027432133) (lf 7584211025)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 7010591510958326464662) (lf 52232641372183) (lf 16846282943)))) (node (node (node (node (lf 1204357) (lf 3326211) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 15772336214) (lf 1302559) (lf 1302559)) (lf 4228341787) (lf 123709622395033)) (node (node (lf 110512261111941) (lf 3342661) (lf 110512261111941) (lf 110512261111941)) (lf 88253503491431971867082756) (lf 12819243169) (lf 123709622460577)) (node (node (lf 29139004465171) (lf 10201096216) (lf 29139004465171) (lf 29139004465171)) (lf 876603) (lf 1646665) (lf 7584161833)) (node (node (lf 118209782145159) (lf 126455112319016) (lf 118209782145159) (lf 118209782145159)) (lf 11879653521) (lf 16040730831) (lf 2056403))) (node (node (node (lf 13221568645) (lf 3293463) (lf 13221568645) (lf 13221568645)) (node (lf 855771900802187414) (lf 917611) (lf 855771900802187414) (lf 855771900802187414)) (lf 33538661785629) (lf 14698569883)) (node (node (lf 774704907479523460) (lf 3244381) (lf 774704907479523460) (lf 774704907479523460)) (lf 1026919682631049348) (lf 1630403) (lf 59930162274341)) (node (node (lf 117108257235091) (lf 100066027552796) (lf 117108257235091) (lf 117108257235091)) (lf 3984766962290204639244) (lf 7969930299079227113608) (lf 1958123)) (node (node (lf 119307817394325) (lf 138550545711156) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834773) (lf 114912724066449) (lf 16577781943))) (node (node (node (lf 11208302727) (lf 3211559) (lf 11208302727) (lf 11208302727)) (lf 10625756950164884619280) (lf 16980091061) (lf 139103322218715)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 127005875314855) (lf 125908377215173) (lf 9003074085041038983332)) (node (node (lf 7822230218758660702340) (lf 10603749406) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449485359) (lf 1695939) (lf 1135037413930401964)) (node (node (lf 87421711769747) (lf 14228676692) (lf 87421711769747) (lf 87421711769747)) (lf 9002857885867424645268) (lf 50583239688212) (lf 8389501021))) (node (node (node (lf 40133852274697) (lf 3309875) (lf 40133852274697) (lf 40133852274697)) (lf 123705863905425) (lf 1564859) (lf 9298154428528259072156)) (node (node (lf 3422740499) (lf 98965710602256) (lf 3422740499) (lf 3422740499)) (lf 468400752277372936) (lf 56630687883271) (lf 9076870067985174806694)) (node (node (lf 47832446984199) (lf 14362001443) (lf 47832446984199) (lf 47832446984199)) (lf 16040583343) (lf 14832738501) (lf 7583965233)) (node (node (lf 51131384569883) (lf 125357748158536) (lf 51131384569883) (lf 51131384569883)) (lf 9076653869361651826838) (lf 51682885550102) (lf 16779165886)))) (node (node (node (node (lf 1597587) (lf 3227913) (lf 1597587) (lf 1597587)) (node (lf 17044242358287) (lf 126458870415456) (lf 17044242358287) (lf 17044242358287)) (lf 4501284810151336230938) (lf 1008925627905540248)) (node (node (lf 7379382255801213173892) (lf 3260743) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 95119098552453) (lf 12416589985) (lf 123709823778976)) (node (node (lf 29139004497941) (lf 117657945423896) (lf 29139004497941) (lf 29139004497941)) (lf 1532079) (lf 468418346611163204) (lf 128108608659625)) (node (node (lf 7896026205551422750854) (lf 100067638165556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959857203) (lf 16040714383) (lf 1728691))) (node (node (node (lf 11074183301) (lf 3326235) (lf 11074183301) (lf 11074183301)) (node (lf 18144022470673) (lf 16912449648) (lf 18144022470673) (lf 18144022470673)) (lf 11658617006051033448476) (lf 53332555817045)) (node (node (lf 25840603750407) (lf 3211615) (lf 25840603750407) (lf 25840603750407)) (lf 30239321546759) (lf 46734412161093) (lf 486445941139210276)) (node (node (lf 86321931657349) (lf 116558702215196) (lf 86321931657349) (lf 86321931657349)) (lf 15906250925) (lf 8560262142083443753096) (lf 68727060930661)) (node (node (lf 7969714099905612644488) (lf 116560447045686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988906012692) (lf 14430150867) (lf 8389615675))) (node (node (node (lf 11208417415) (lf 3326247) (lf 11208417415) (lf 11208417415)) (lf 88521357598865) (lf 103915996946589) (lf 123709890928845)) (node (node (lf 2951695233922430500872) (lf 3187075) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 127005338427527) (lf 117111747289221) (lf 61029808136231)) (node (node (lf 17044108140563) (lf 123155906297886) (lf 17044108140563) (lf 17044108140563)) (lf 4228243471) (lf 1679437) (lf 13503521126143666798638)) (node (node (lf 120407060603027) (lf 15033983072) (lf 120407060603027) (lf 120407060603027)) (lf 30239992635415) (lf 117112149942421) (lf 563017030879117372))) (node (node (node (lf 79791760533807327459983364) (lf 3309885) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 303139) (lf 12819226783) (lf 52232909938719)) (node (node (lf 12013707411) (lf 116557896908816) (lf 12013707411) (lf 12013707411)) (lf 101716705222793) (lf 113812943986823) (lf 57731273498697)) (node (node (lf 118207768879251) (lf 1925155) (lf 118207768879251) (lf 118207768879251)) (lf 26941189333009) (lf 14832738445) (lf 811059)) (node (node (lf 33537050976269) (lf 138551887888456) (lf 33537050976269) (lf 33537050976269)) (lf 101717107974297) (lf 9076770979996205891734) (lf 1024097)))) (node (node (node (node (lf 4630585349) (lf 3211535) (lf 4630585349) (lf 4630585349)) (node (lf 2287540397372235497486) (lf 138553498501216) (lf 2287540397372235497486) (lf 2287540397372235497486)) (lf 12819325083) (lf 8255152219)) (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (lf 125905424130181) (lf 104466222547104) (lf 6913040483)) (node (node (lf 46732801155093) (lf 10201423896) (lf 46732801155093) (lf 46732801155093)) (lf 3288703013) (lf 468418346611146760) (lf 128108541542568)) (node (node (lf 18143619751945) (lf 116560312827956) (lf 18143619751945) (lf 18143619751945)) (lf 92484965266054652776169490) (lf 53331750363153) (lf 16980549813))) (node (node (node (lf 1105927) (lf 3326241) (lf 1105927) (lf 1105927)) (lf 53328528793617) (lf 12685107381) (lf 68725987057749)) (node (node (lf 96216999387271) (lf 3162467) (lf 96216999387271) (lf 96216999387271)) (lf 56628540137479) (lf 55531042086981) (lf 130307766132901)) (node (node (lf 117110136316053) (lf 126454307012636) (lf 117110136316053) (lf 117110136316053)) (lf 12684992653) (lf 745551) (lf 110016824881924623630434348)) (node (node (lf 7969822190145161560200) (lf 126456051843126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447589) (lf 14430134419) (lf 16980599003))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (lf 123705863954577) (lf 9298010295745849426076) (lf 123709890863261)) (node (node (lf 7674638247921714299016) (lf 3309947) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1035927981531652230) (lf 8412634141899923931268) (lf 495453140528185382)) (node (node (lf 47830836387863) (lf 10604118046) (lf 47830836387863) (lf 47830836387863)) (lf 11879702695) (lf 6241755205) (lf 131407143362735)) (node (node (lf 837756402579759250) (lf 1597547) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239925518358) (lf 9002984002601856041108) (lf 1139548161054703804))) (node (node (node (lf 92919001325703) (lf 3277119) (lf 92919001325703) (lf 92919001325703)) (lf 1351717) (lf 12819325111) (lf 6510338141)) (node (node (lf 14161207443) (lf 9664593936) (lf 14161207443) (lf 14161207443)) (lf 8560081976655523119240) (lf 127008023109831) (lf 7047274537)) (node (node (lf 118207768879239) (lf 100066832859176) (lf 118207768879239) (lf 118207768879239)) (lf 62125695639569) (lf 5436465223) (lf 2007267)) (node (node (lf 88521223397525) (lf 126458065109076) (lf 88521223397525) (lf 88521223397525)) (lf 12416622745) (lf 119311441764553) (lf 3162371))))) (node (node (node (node (node (lf 155655) (lf 3260675) (lf 155655) (lf 155655)) (node (lf 8117288054694580748428) (lf 123159664394326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4228358203) (lf 123709622493385)) (node (node (lf 110510650499205) (lf 3227973) (lf 110510650499205) (lf 110510650499205)) (lf 55528088969221) (lf 12819341489) (lf 123709890961617)) (node (node (lf 15944596496403) (lf 92369177608216) (lf 15944596496403) (lf 15944596496403)) (lf 483373) (lf 8486430125394151096454) (lf 7047258153)) (node (node (lf 100615985488007) (lf 117659019165736) (lf 100615985488007) (lf 100615985488007)) (lf 11879686313) (lf 7449862223) (lf 2023635))) (node (node (node (lf 9463472261) (lf 3293461) (lf 9463472261) (lf 9463472261)) (node (lf 105014032031887) (lf 15435915366) (lf 105014032031887) (lf 105014032031887)) (lf 33539064504349) (lf 549490837760466970)) (node (node (lf 112709673787525) (lf 3211601) (lf 112709673787525) (lf 112709673787525)) (lf 810742502202318980) (lf 581699) (lf 59930162520133)) (node (node (lf 83417800140907063963435012) (lf 10469269532) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7315234853) (lf 128106595147913) (lf 876643)) (node (node (lf 88520954929301) (lf 12080472116) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 123709085573321) (lf 2023639))) (node (node (node (lf 4764917767) (lf 3309861) (lf 4764917767) (lf 4764917767)) (lf 10625473221738958618640) (lf 139100906021021) (lf 105181121531399715726917660)) (node (node (lf 927837190414786694) (lf 3178861) (lf 927837190414786694) (lf 927837190414786694)) (lf 96218610196615) (lf 117111747322053) (lf 8707908163813707907236)) (node (node (lf 6641530511650192507012) (lf 92369580261406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 1695949) (lf 139104127393965)) (node (node (lf 10404369013426501156891) (lf 13422362691) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9002857885867424759956) (lf 6174711876) (lf 8389615709))) (node (node (node (lf 40133852209157) (lf 3244337) (lf 40133852209157) (lf 40133852209157)) (lf 123705863938193) (lf 1432179320012783646) (lf 139103053652125)) (node (node (lf 1543675923) (lf 86871082516496) (lf 1543675923) (lf 1543675923)) (lf 26940786647049) (lf 56630687899719) (lf 9076870068535266394310)) (node (node (lf 47832446984211) (lf 1597475) (lf 47832446984211) (lf 47832446984211)) (lf 11745419407) (lf 14832771277) (lf 7584210993)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 9076653869361651925158) (lf 6308945990) (lf 16779231470)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 52229017165851) (lf 14362214486) (lf 52229017165851) (lf 52229017165851)) (lf 8254906427) (lf 1008925627905638600)) (node (node (lf 110511187435657) (lf 3162439) (lf 110511187435657) (lf 110511187435657)) (lf 88255274378863047984037892) (lf 12685090993) (lf 123709823844560)) (node (node (lf 46731190509587) (lf 13087473688) (lf 46731190509587) (lf 46731190509587)) (lf 10994736881380318609442) (lf 44535120453701) (lf 62129453998121)) (node (node (lf 6715326495144419672198) (lf 11275165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 797232803100295312) (lf 14027448463) (lf 2056371))) (node (node (node (lf 10000375941) (lf 3162395) (lf 10000375941) (lf 10000375941)) (node (lf 855771900802154638) (lf 1925232) (lf 855771900802154638) (lf 855771900802154638)) (lf 68723570810925) (lf 16846119067)) (node (node (lf 918828891648401540) (lf 3277149) (lf 918828891648401540) (lf 918828891648401540)) (lf 1368103) (lf 1728707) (lf 486445941139456068)) (node (node (lf 99516339626131) (lf 10469531676) (lf 99516339626131) (lf 99516339626131)) (lf 11879686309) (lf 8560226109437932765320) (lf 1925347)) (node (node (lf 119307817394313) (lf 12214362166) (lf 119307817394313) (lf 119307817394313)) (lf 29140480991253) (lf 123709085556881) (lf 16577650871))) (node (node (node (lf 13355786375) (lf 3227943) (lf 13355786375) (lf 13355786375)) (lf 10625756950164750401552) (lf 12684992669) (lf 123709890977949)) (node (node (lf 26940249612297) (lf 3285391) (lf 26940249612297) (lf 26940249612297)) (lf 127004935774343) (lf 117111478853765) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 109961766567966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228243495) (lf 1794255) (lf 1957999)) (node (node (lf 102815008792731) (lf 14362001475) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 50583239688212) (lf 8389500989))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 40134926016521) (lf 40134926016521)) (lf 15100813465) (lf 12819292335) (lf 53332690034775)) (node (node (lf 225194276496244755) (lf 100065222246416) (lf 225194276496244755) (lf 225194276496244755)) (lf 468400752277356552) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 15033172003) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16040452239) (lf 15906480325) (lf 4169459615997977296944)) (node (node (lf 33537319477269) (lf 126457259802696) (lf 33537319477269) (lf 33537319477269)) (lf 9076653868811560468630) (lf 1108004270019068102) (lf 16510730430)))) (node (node (node (node (lf 106662426886276) (lf 3326217) (lf 106662426886276) (lf 106662426886276)) (node (lf 52231030431771) (lf 15033262176) (lf 52231030431771) (lf 52231030431771)) (lf 12819341499) (lf 1008925627771322520)) (node (node (lf 7379454313395251101828) (lf 3342663) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125905692598437) (lf 855787295642878112) (lf 123709555343520)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 1925295) (lf 360328107062231048) (lf 128108608430249)) (node (node (lf 1253401) (lf 12080144436) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 1712209) (lf 9224480056518695862450))) (node (node (node (lf 13221666949) (lf 3178785) (lf 13221666949) (lf 13221666949)) (lf 53328528793629) (lf 11658900734477227950108) (lf 68725718605909)) (node (node (lf 9961593105863934074886) (lf 3277151) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 56628540153895) (lf 55531042054213) (lf 130307497681061)) (node (node (lf 99516339658901) (lf 117658213859356) (lf 99516339658901) (lf 99516339658901)) (lf 12684992677) (lf 647245) (lf 62129722662957)) (node (node (lf 7969822190145161576596) (lf 117659958689846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140413874196) (lf 14698586323) (lf 8255135803))) (node (node (node (lf 13355901063) (lf 3162411) (lf 13355901063) (lf 13355901063)) (lf 10805829785) (lf 139100905971885) (lf 139103322218709)) (node (node (lf 2951695242168969052172) (lf 3195259) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 127005875298439) (lf 125907840311429) (lf 495453140528414790)) (node (node (lf 30238247673875) (lf 125354929586206) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 120409073885339) (lf 15301640259) (lf 120409073885339) (lf 120409073885339)) (lf 34638307581975) (lf 9003002018649834406084) (lf 139105067180221))) (node (node (node (lf 79791760605864921497911300) (lf 3326269) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 319523) (lf 1564847) (lf 52232641437727)) (node (node (lf 14161191059) (lf 117657408552976) (lf 14161191059) (lf 14161191059)) (lf 128105521225897) (lf 127008023060679) (lf 57731273498665)) (node (node (lf 100615985504407) (lf 917539) (lf 100615985504407) (lf 100615985504407)) (lf 62125695688745) (lf 15906480269) (lf 8188084274)) (node (node (lf 51129237020685) (lf 117661971955796) (lf 51129237020685) (lf 51129237020685)) (lf 12416639145) (lf 1108004270018969750) (lf 8389533793)))) (node (node (node (node (lf 4630618117) (lf 3244303) (lf 4630618117) (lf 4630618117)) (node (lf 3468267126628559306766) (lf 126459138850916) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 12550824091) (lf 6241869851)) (node (node (lf 9887797121270329483268) (lf 3260747) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517413499013) (lf 104465954111648) (lf 106993846205060452603936802)) (node (node (lf 29139004465157) (lf 15771828248) (lf 29139004465157) (lf 29139004465157)) (lf 4094042157) (lf 114912455614661) (lf 128108541313192)) (node (node (lf 17593863946260) (lf 117659824472116) (lf 17593863946260) (lf 17593863946260)) (lf 12282405043) (lf 62127843385361) (lf 16443547861))) (node (node (node (lf 1543577607) (lf 3178789) (lf 1543577607) (lf 1543577607)) (lf 18143888220177) (lf 12685107357) (lf 53332555767837)) (node (node (lf 96217938927759) (lf 3195235) (lf 96217938927759) (lf 96217938927759)) (lf 88858040197222780681601030) (lf 46734412128261) (lf 128108474179749)) (node (node (lf 99516339626117) (lf 10469859356) (lf 99516339626117) (lf 99516339626117)) (lf 15906349229) (lf 876623) (lf 110016824868412175078228012)) (node (node (lf 1269787) (lf 12214689846) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 14698569875) (lf 16980598971))) (node (node (node (lf 22541666164743) (lf 3309867) (lf 22541666164743) (lf 22541666164743)) (lf 15100813471) (lf 1564735) (lf 139103322218653)) (node (node (lf 7674638256168252850316) (lf 3342715) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1384489) (lf 8412670170696942895236) (lf 131407277777095)) (node (node (lf 30238247673863) (lf 138549069316126) (lf 30238247673863) (lf 30238247673863)) (lf 12819243183) (lf 7315497029) (lf 16040714415)) (node (node (lf 981871590655615122) (lf 917571) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088551759894) (lf 9003002017000365523092) (lf 1139548161054572732))) (node (node (node (lf 110511187370119) (lf 3309887) (lf 110511187370119) (lf 110511187370119)) (lf 29140078370853) (lf 12819325087) (lf 53332690051105)) (node (node (lf 12013756563) (lf 138548129792016) (lf 12013756563) (lf 12013756563)) (lf 8560118005452542083208) (lf 118211393151111) (lf 57731273269289)) (node (node (lf 118209782161559) (lf 11274838056) (lf 118209782161559) (lf 118209782161559)) (lf 11216124826914795126800) (lf 6376005711) (lf 2007251)) (node (node (lf 103914654638235) (lf 14227955796) (lf 103914654638235) (lf 103914654638235)) (lf 101716973658265) (lf 119311441764505) (lf 3187075))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x179a3dcc7290f71 0x19c42f34a3789ce 0x1be44e14a3989d6 0x1e241f64a3b937a) (w 0x1e041e643e587ca 0xe7c1f443c38786 0x4fc14c83c287db 0xcdc19c8204947b)) (q (w 0x11b423b8318947f 0x1f8c3bd87e09483 0x1f8e33985ec8fc3 0x290e1c9811d0769) (w 0x112c522c3fd078d 0x29263d385ee948f 0x1b1e363877d0d99 0x1ba2366c36f018d))) (q (q (w 0x67a525c7890f26 0x1e343f34a4d82c6 0x3cc0ee4a4f8f0e 0x1dfc2ec4a5183fa) (w 0x1e342ed45d98bc2 0xf6a2f0c79b0fb6 0x29560b58a538726 0x295e3cd87bb0fb5)) (q (w 0x5e452cc7a70be5 0x29760b585ea94b7 0x17c62f887870bed 0x133c2ee45f789e2) (w 0x4541da4a5f828a 0x1f8e0ae87e294c3 0x257a428c8cf10a1 0x6ea531ca1d04be)))) (q (q (q (w 0x11d418c4a6584b2 0x95c0dd4a6788d6 0x29ae34e86d694d3 0x176a536c7bb0fbd) (w 0x95c4aa4a6f827a 0x1e745364a7184de 0x97c3494a73889a 0x1eec22b87de94eb)) (q (w 0x27ac30589f894ef 0x183430489e694f3 0x16d452c4a7994f2 0x281a53dc99f133a) (w 0x27a253ec9eb0c0a 0x29f653e86030c1a 0x1faa53fc4f900b5 0x120c1f44a8188f2))) (q (q (w 0x25f2542c7a91507 0x241a543c3f90802 0x2a26543890b07ee 0x72a545c4f70dd5) (w 0x72a312c6250826 0x1ebc1f44a8d8616 0x2a4627b85f4951f 0x2a4e1fe83fb120d)) (q (w 0x255254ac4c70bad 0x1f7254bc94f0c1a 0x1e8c5374a998f76 0x2a6e27c85f094df) (w 0x5ba54ec2611249 0x1e241e348299052 0x2a861c38318953f 0x24e2551c4c70bb1))))) (q (q (q (q (w 0xeda552c9330c1a 0x202c4164aa78726 0xff4200897a9017 0x1e743cd899c905b) (w 0x26ac09e8a029553 0x217c45c88a09557 0xf1a556c30f0a8a 0xf0a557c1330746)) (q (w 0x11343ef4ab18526 0x11e424f4ab38f3a 0x203c4304ab584ae 0x16d42ed4861861e) (w 0x2ae63d483e8956f 0x126255dc479045d 0x11341498abd9482 0x2b063ba86b2957f))) (q (q (w 0x2b0e22c879d0fbd 0x14ca562c7bf0631 0xc62563c5310aca 0x1c0448c4ac9865e) (w 0x1eec5614acb9242 0x2b3e1d38016959b 0xf92568c459078d 0x11f418c4ad3858a)) (q (w 0x2b5613789a088fb 0x1f8256bc26f140d 0x195c3494ad98e66 0x1e1c3ca83ea95b7) (w 0x2b7e3de863095bb 0x29b242fc85f061d 0x1a5a570c79b0cae 0xb3c1804ae384b2)))) (q (q (q (w 0x197c5614ae58e2e 0x13ec56783ea95cf 0x18c2567c2cd0f5a 0xc0a0eac5bf03aa) (w 0x2aea2dfc3870526 0x1ebc1f54abb84be 0xe7c3ce8ad095d3 0x98422984a095a3)) (q (w 0x2bb604781b495d7 0x1f9a577c4cd0d91 0x1bc4714af18f76 0x2bce469880291c7) (w 0x1d3257ac00910b6 0x2bde36186c90676 0x1d3419a833b0605 0x111422b831895f3))) (q (q (w 0x24579889c95f7 0xe4c1d94af38a8a 0x2bfe469889c95fb 0x2c060e886530c61) (w 0xf62581c425078d 0x116c18c4b058726 0x203c4064447888e 0x20361d1810288b7)) (q (w 0xf1c23d83370631 0x11ee1cf83ed0792 0xba2407c3a50f2d 0x2c263818b07850a) (w 0x1e5a585c3a50631 0x48c2e44b0d8f7a 0x126a588c63f161f 0xbc416c4b1388d2)))))) (q (q (q (q (q (w 0x1f0c18c42f186ba 0x127c2278a66962b 0x171a58bc2510942 0x45c4954b19896e) (w 0x2c76128849a9637 0x200e40288030011 0x20161b2835d0931 0x68a58fc7090a31)) (q (w 0x1c458f4b2180d6 0x266c25b89a2963f 0x2c960a9819e9647 0x2c9e4dd84b71365) (w 0xf1226fc03909bd 0xb2418c4b29873e 0x2cb608e8aa69657 0x2ca257acaf5061d))) (q (q (w 0x166c28a4b2f8542 0x216e42d830e8b37 0x1462598c77507b1 0x22742a24b3380e2) (w 0x2cd621e8318913b 0x110e22a84430631 0xf1a59bc1171265 0x4741db4337866e)) (q (w 0x2c6e08e8b1a9673 0xf2a59dc0ff0751 0x1b44754b3d8722 0x1d0c3624b3f80e2) (w 0x2d0e0ad83de9683 0x1ff63ff87fd0011 0x17aa3ffc1cd0459 0x11cc3f44b4582c6)))) (q (q (q (w 0x2c563988b14968f 0x2d2613a82791671 0x125a5a5c15f0345 0x1eec3f44b4d84b6) (w 0x2d460ae894a969f 0x20ba5a9c4d90d91 0x4142ef482f91aa 0x7441044b55876a)) (q (w 0x2d6608285c896af 0x31a5adc5b50be5 0x24c0de4b5d86ce 0x2cd62248b3496bf) (w 0x1ac25b0c5b50bb9 0xbb25b1c3b70eea 0x2cd25b2c70f00e2 0x2d9e24f849b070a))) (q (q (w 0x29025b4c0f10291 0x11343ee849b0e86 0xe2c5204b6b8f76 0xf125b6c49b0942) (w 0xcd43ee878f065e 0x2dc632285c896df 0xe3a5b9c75b0631 0x127c24d83630662)) (q (w 0xcc421f831896eb 0x17ba5bbc49f0936 0x16f42fa4b798b76 0x172a5bdc7af030a) (w 0xcbc1e14b7d896e 0x11cc3f54b7f8942 0x23ca5c1c7af1703 0x2cd25c2c07100d6))))) (q (q (q (q (w 0xc625c3c44d1466 0xf125c4c43f089e 0x2e2e18983a10556 0xfaa5c6c2690941) (w 0x1ba25c7c05700b2 0xd9416d4b918d42 0x1e5456e83e91727 0x2e5602681ba95bb)) (q (w 0xfac1f48b8f1725 0x2e225c7c17f0bea 0x2e4e24f84a108de 0x1a625cbc7630fa9) (w 0x2e6e32d8b998b56 0x2e762868b230b95 0x2e7e0dd8029036d 0x299c5d0c35d093d))) (q (q (w 0x299a5d1c449166a 0x2e9624d84a10716 0x299c1c280bf06e1 0x2e942248b351746) (w 0x2cd41c584a09747 0x9c45b384771482 0x1f7c3c783c6974f 0x172c31981051753)) (q (w 0xcd42504bab8b8e 0x2ebe0e78422975b 0x2ec63d4847307cd 0x2ece138838b01c1) (w 0x24825adc5fb16b5 0x139c4f94bb58fe6 0x139c2f54bb7941e 0x2b261af8ac89773)))) (q (q (q (w 0xf1c1e683a10942 0x2eee061822e879b 0x270a5dec13d0bb9 0x1e2c3f44bbf8fe6) (w 0xf125e0c7a50dda 0x1baa5e1c77d0f26 0x15cc34c4bc58f4a 0x2f26259851c978f)) (q (w 0x2f2e3be87930791 0x2ef63d185b51779 0x127c5e6c3630fd1 0x15a434c4bcf9482) (w 0x116e22d800897a3 0xf9a5e9c3350d95 0x288a5d0c46f1742 0x25725eac70d0e0e))) (q (q (w 0x11f25ebc9c302d6 0xa941e44bd98902 0xda41f34bdb8f42 0xfb41b283ea97bb) (w 0x2f7e18c8365873e 0xfb25f0c69d0db1 0xcdc1e44be38f5a 0x2f961ae83e4866f)) (q (w 0x1b6a5f3cbd907d9 0x2fae2738be98d3a 0x1f825f3c7a917cd 0x1ea41f64bed8676) (w 0x13341554bef88e6 0x2fce1e485dd17e3 0x2fd647f837d1469 0x2fde12f8a67093d))))))) (q (q (q (q (q (q (w 0x2fe6008800b0291 0x2c525fdc6570bb5 0x1fcc4d54bfd86c6 0x1144220831897ff) (w 0x300e0918b709803 0x30166008363169d 0x127a603c78f0fd1 0x17725f2c46f17ca)) (q (w 0x11c41f24c09805a 0x303622f87ea9817 0x303e3b987b107b6 0x13142a28aff110d) (w 0x1c4438689f2910f 0xe7c0bb8a8495ff 0x257c0b589c49823 0x30563c586ca9827))) (q (q (w 0x2c5418c847f0fd5 0x1e3c39587dc982f 0x113424d83c7079a 0x1fb43c187ee879b) (w 0x25045b88a348fdb 0x27d425b8a248fdf 0xc419c82aa9833 0x1b362ca86cc9837)) (q (w 0x142a5aec05116b9 0x1cb43b0450b895a 0x141e25685068ec3 0x1412258c4b10d45) (w 0x12bc2e04505895a 0x138625584e08b83 0x137226dc4ab09b5 0x18042fb44dd8956)))) (q (q (q (w 0x142625685088bef 0x1d32351c72b0e95 0x1cac3a4474b8e56 0x137e25584de8e93) (w 0x2fba20fc41f1675 0xfd4608474d87e2 0x2ef62ff8bbc9677 0x1cfa523c137148d)) (q (w 0x1c8c39e473f8e46 0x1cee391873a8e7b 0xb0a15fc277057d 0x9dc16042c384ee) (w 0xe7613c839c8583 0x13ba262c4a50989 0x9d414644ef894e 0x1d563928754851b))) (q (q (w 0x1d5a261c4a50985 0x1c9c34f47578e4a 0xa3e13a828e8d3f 0x29da148c2750521) (w 0x180454d4a778f3a 0x2b960408ae497df 0x2bba2dfc3fb0b7d 0x1e645a04aef8f3e)) (q (w 0x2d4e3cf8b529683 0x2dba5f5c6f517d5 0x1cac57c445788ae 0x2dbe12d8ba495f3) (w 0x2b3a56ec78715b9 0x96c5d14acf895a 0x11ee1b2847a9747 0x2eaa5b5c79916d5))))) (q (q (q (q (w 0x20240044ba58f3a 0x200640080089013 0xc3a004c8070011 0x2164187480790ae) (w 0xc3e42e830e90af 0xe7242cc86b0739 0x21a41ce485d90da 0x21a644c8544873b)) (q (w 0x1512435c89b0a89 0x22842a2486d913e 0x151645185449133 0x1a7a44dc8c10d3d) (w 0x22fc34f489f918a 0x228e461869e9143 0x1ee234fc8bd0d3d 0x237c3dc48bd91b6))) (q (q (w 0x230646b87b8917f 0x212a3dcc8dd0f71 0x2354447484b91aa 0x201e46a8806911f) (w 0x21a21cec8d50739 0x235434f486991aa 0x210646c88408d3f 0x215a400c8d91001)) (q (w 0x2364435485791b2 0x228646c88a090d7 0x2052460c8d91181 0x234c411481591a6) (w 0x210e46988429047 0x224a427c8d3109d 0x234c44d489391a6 0x211646788449137)))) (q (q (q (w 0x2252444c8cf1111 0x233c0044895919e 0xc3e467830e8013 0x209a436c8cf10d9) (w 0x22e444548279172 0x22c645c88b09117 0x2262404c8b91011 0x220c44048999172)) (q (w 0x212644188489103 0x215241ac8831069 0x220c40b48559106 0x21de4418876902f) (w 0x5a41ec8831079 0x12bc00b454d8a9a 0x12ae2558016895f 0x5a441c967002d))) (q (q (w 0x128c00b48b993ba 0x12b625680168947 0x5a2a4c549002d 0x260400b45518aa2) (w 0x23164e480169187 0x5a467c9cd002d 0x278400b48d393ca 0x235e4e8801691ab)) (q (w 0x5a46cc9b1002d 0x275400b48db921e 0x237e4cc801691bb 0x154a00bc931002d) (w 0x3c2a94015802a 0x4e0098552801f 0x228a2a9c27b113d 0x9ec34f489f84f6)))))) (q (q (q (q (q (w 0x228613d88a08d3f 0x115a44dc27b1135 0x121c60244578f3a 0x228e1fd8abe890f) (w 0x2d8a487c7af171d 0xa1435a4931850a 0xa1456083b292cf 0xe5c1ca8af49303)) (q (w 0xee41da82831333 0xcdc01582aa9363 0x1eb437549c98792 0x1f7a4e8c2cd139b) (w 0x277635189d5867e 0x176c2ec856f0f1a 0x195c2f0c5e10f36 0xa6c1d183c893c3))) (q (q (w 0x2afe5ec8ab893cb 0x26925b1c1230b95 0x22625c7c99b09ce 0xf225d5c6770cea) (w 0x1e741cf8c058532 0x26ac38089a29823 0x26ec38089c2983b 0x1c0438589ec983f)) (q (w 0x28943808a3493db 0x27ec3808a029843 0x1bcc3808a289847 0x27764ee87da984b) (w 0x1fac3f6833117f9 0x1e9c23c849f0936 0x309e23b849e97fb 0x11f2243cc01090e)))) (q (q (q (w 0x128424d83850716 0x30ae237849e9853 0x30b66148c01070a 0x126a617c4b30bbd) (w 0xe441ed4487890e 0xd7c1b580d89863 0x30d601a83c49867 0xd7c18c8b8b0742)) (q (w 0xf34250849b08ae 0xf0c60d820a9717 0x30e608b85ce986f 0x30ee2b9833b0d45) (w 0x1e243ee87df078a 0xcd45624c3d8f06 0x2bd2562c7e10fbe 0x1faa61fc2b30572))) (q (q (w 0x1e745c54c418f76 0x56c6184b8b889a 0xd419d82aa9863 0x1f7c3c783c5078e) (w 0xe1418c4c438fc2 0x55c4014c458716 0x312615b86d8988f 0x2f82075c0eb0389)) (q (w 0xe845d741c5856e 0x312e24e8c450f7e 0xba2626c39915e9 0x2c02627c27704ea) (w 0x40a580c7bd0b76 0x3112628c5bd0306 0x1722629c8ef1382 0x244154c55822e))))) (q (q (q (q (w 0xe6c1ed417182e2 0x2a0a62cc15718af 0x1ebc1cf83f10316 0x316e08285ca9507) (w 0x171a592c2311649 0x1e9c6204c5d8c6a 0x31863198ad898bf 0x318e23984791295)) (q (w 0x5560858155033d 0x1dda632c3f11651 0x9f41e54c678d4e 0x1efc3ef4c69820a) (w 0x31b623c8c5e98d7 0x1b6a637c5710161 0x5142514c71856e 0x13d42964c738266))) (q (q (w 0x31de2b987de98eb 0x2a5263cc4f11491 0x41c4044c7b8cc2 0x1c425b851c98fb) (w 0x320615a83dc98ff 0x320e051808701c5 0x125a642c4790939 0xfc41f44c8787e2)) (q (w 0x321e2388c869913 0x68a0afc15f188d 0x9444734c4780e2 0x56c1ed426584ca) (w 0x32360c48a9a9917 0x21f2647c86f0869 0x21f62038467061e 0x1272648c1050bb5)))) (q (q (q (w 0x17f42ed4c9388be 0xa444048846992b 0x297e3d18a5e992f 0x321264cc4a50b8d) (w 0x231c39e4c9b84a2 0x1c8c190855b10d2 0x327627f80128ab7 0x218e1bf880710c5)) (q (w 0x17ba64fc0230d69 0x1cf2650c7ab09ee 0x116c4464ca38642 0x329625280230986) (w 0x329e1cf83f1078d 0x32a62da85fd0be5 0x2cf2655c4831881 0x32b63bb8b3d84fa))) (q (q (w 0x1c9c3584caf8d62 0x32ce3ba86da9963 0x32d60c6818511a5 0x125c1f88c851295) (w 0xf7a65bcc630896 0xbaa65cc349068e 0x171a65dc27704ea 0x11c36d4cbd897a)) (q (w 0xd341a38be0997f 0x330e22683ca9983 0x3316032811b0349 0xf0a663c69d0d61) (w 0x161c36b4cc9970e 0x113422589429997 0x1e742268ca6999b 0x33463a689c2999f)))))))) (q (q (q (q (q (q (q (w 0x68a65fc045197d 0x11346574cd382b6 0x32be3ba87730f3a 0xf6266ac7f51469) (w 0x11e44ae4cd788be 0x103c2334cd998be 0x337634e86ae99b7 0x87a66accd919a9)) (q (w 0x1c41754cdf8392 0x327e1438c9e99c3 0x338e3ce844d1531 0xfc43ce844d1651) (w 0x15742b186b499cb 0x42c083864899cf 0x22744368803115e 0x32562da8c948c93))) (q (q (w 0x11341e5878f0fbd 0x21844654ce98f3a 0x28c2675c7231946 0x1dd43574ced94e6) (w 0xfc466683c299df 0x33ce2b186ae99e3 0x278a67ac1530345 0x1a7465f4cf794e6)) (q (w 0x33ee2da85de99f3 0x32c267ec0710a35 0xe7c6444cb18e46 0x33fe01c84aa9913) (w 0x2d2a680c69d0eed 0x841754b4b80be 0x34163d78c889a07 0xaaa683c14511a5)))) (q (q (q (w 0x333c672803517da 0x16d40a185de9a13 0x34363ca85f29a17 0x28d2687c5570b8d) (w 0x2a044af4cd999b2 0x1c8c39386ae9a23 0x34560ad83dc9a27 0x1ccc22f8caf07b5)) (q (w 0x11343d38a991882 0x345e2b98a98995f 0x2a6268cc391078d 0x333c01a82ab0676) (w 0x28d43ce844d19ca 0x32ba68dc2df1386 0x67c0828a350f3a 0x1fd468d8cd902b6))) (q (q (w 0x1fe466a4caf8ff2 0xfba657ccaf0476 0x542564cd5855e 0x1fe46578a2299b3) (w 0x4c46b4caf97aa 0x346e5068015001e 0x34761f8846f0931 0x347e65787f9141d)) (q (w 0xe8c099833717e5 0x17d25f9ca5f0f46 0x34863d784f9031a 0x1f52691c1e90c4d) (w 0xc7418f86b10ee2 0x12ec28c4d258642 0x34a634e86b29a4f 0x1e8c2258143194d))))) (q (q (q (q (w 0x34b615b82ea9a57 0x32862fe85b51941 0x176c2ee856d09b9 0x4c00a88c49a5f) (w 0xdb459a48c5801e 0x96c5b78ba316ce 0x2e8e3c783c896df 0x336627884f919b1)) (q (w 0x28bc00a801311a9 0x34ce09984ac9a63 0x14d269ac5b514bd 0x14c269bc5ad0996) (w 0xb62563cac709c2 0xb6637586e706d2 0x12c269bc0871a6d 0xb429544b18e5e))) (q (q (w 0x4cc2ee472f8a66 0x30d661a83c69a73 0x2bc469dc36d0ec1 0x12c2964d3d98be) (w 0x13e40c685f09a7f 0x350e2de84ae9a83 0x254a055c0ab0415 0x45c5b84d4582b6)) (q (w 0x352664c89ca9a8f 0x13726a5c4e30bdd 0x17417e4d4d8ade 0x38401380de9a9f) (w 0x354e16283e69aa3 0x173a146c3270519 0x5ba2e7c4c10236 0x2c26aac0091056)))) (q (q (q (w 0x9e06f80e1004e 0x6f26abc5a70d2d 0x26426acc08b0272 0x11245bf4d5b8fe6) (w 0x1e741e64b7f9482 0x35763d48b4e879b 0x121e23987a9090d 0x2dde2398be516ed)) (q (w 0x14626afc44b1251 0x358e2738d61896e 0x359600a800f1185 0x26426b3c7f51325) (w 0x6f26b4c98b0e02 0x1b7c3b04d6b8106 0x113c5e78b888dbf 0x35b603f84ae979f))) (q (q (w 0x17a26b7c363071d 0x12c0de4d7182d6 0x133c5f84d73836e 0x2f2e5e586c897e3) (w 0x35d63fe88850989 0xf24155c3370555 0x35e6130849a9aef 0x26426bdc44f092d)) (q (w 0xdb45ee4d7d8e16 0x6040c388c297bb 0x36062da85f49aff 0x17626c1c12f1185) (w 0x12dc61c4d8597e2 0x1d6c6038bb09873 0x15416d4c0785a6 0x114c3328a6c9b0f)))))) (q (q (q (q (q (w 0x5640b0845a9b13 0x2e226c5c5450bd2 0x11e424d87ed06c6 0x2c526c6cb1704a2) (w 0x2f643f687eb17ba 0x364653989929b1f 0x175a6c9c7f31325 0x36126cac607099a)) (q (w 0x17ec55b4d858c0e 0x36166c283c89b2f 0x1e0c3df833b17bd 0x2ca659487df0fc2) (w 0x2f7e1f28051045d 0x2cba616c2711859 0x4fc5ed4b2f88aa 0x1a7437886b09b33))) (q (q (w 0x360e09f8d829b37 0xf6c62c82bb1899 0x169c3474c4d87be 0x367e30d85c89b3b) (w 0x368613b827907b1 0x11f624c8d1d08f9 0x128424d841d1591 0x175c01b85da9a3b)) (q (w 0x369631e8c989b47 0xf0c1e383a319fd 0x36a608a819e9b4f 0x112c6d5cda70bbd) (w 0x3cc2514dad8286 0x36c62538b449b5f 0x8ba6d9c7f913bd 0x36ba6dac7ed06de)))) (q (q (q (w 0x1c2c4ef4daf8276 0x271c25284a70a2a 0x1a5434985970c1a 0x29ba6dbc26f0c56) (w 0x36dc4e94a6f8c12 0x1fcc4ef4db79b66 0x2b0c6ddc9e31b73 0x278a6dec62b0c5e)) (q (w 0x36f44978d471566 0x273a6dec62b0c5e 0x37062fd8dbf968a 0x272c63987a30bb6) (w 0x18ac31684a71b7a 0x97c07c818e9b7b 0x18b42fd869314b2 0x24342538dbf0c56))) (q (q (w 0x172a6e1c9af1b6e 0x371e4e58dc5823a 0x36f44cb84a51b86 0x36de4d78db7121a) (w 0x17626dec4a51b89 0x166a6e1c141099e 0x166e25284a70e16 0x36dc6e4cdb313a5)) (q (w 0x372e5a2890c9b6f 0x271c2fe860b139e 0x271a6e6c4a70b36 0x129c52e4dcf899a) (w 0x1d6427986e69ba3 0x1c1c3594dd38f4a 0x16d42ff8a5a9bab 0x98c12c81de94b7))))) (q (q (q (q (w 0x1464388897e9baf 0x1294253805d0112 0x5400784a29bb3 0x173609185cc9bb7) (w 0xf0a6eec3fd0935 0x377e1fe8d1d9a3a 0x37864e586331931 0x78a4f2c7a113c9)) (q (w 0x25fa6f1c4190896 0xa644eb8de59baa 0x378c1e1827d054a 0x36bc25484a50946) (w 0x1fd44e94de387fa 0x278c12b81b70c12 0x291c20c844d03c2 0x378c07c80ff078e))) (q (q (w 0x378e6d787a307fa 0x6dc6f3c6091b91 0x6dc1378dc89bd3 0xa146944deb9bce) (w 0x1b1c37e89d71bdb 0x148c293857313b2 0x31e42fa801509ee 0x149e25289db0f4e)) (q (w 0x278a6f5c0f91bd5 0x277a6f7c9d30fea 0x37644e3459b8b36 0x129c0a985ea9bb3) (w 0x98412b81de9be3 0x37cc6f88de89be7 0x36dc6f08daf1bd6 0x1e6c32c8dee9bd3)))) (q (q (q (w 0xb40bc85dd03be 0x16d42ff81bd173e 0x128c6f98de9139e 0x36dc6f08daf1bd6) (w 0x6d40458dd8805b 0x14626f4c4a31be6 0x37ae25284a70e22 0x276c3318c790029)) (q (w 0x1eac2fa4def8b6a 0xc4c15385269beb 0x342da897f03c2 0x271c52d89971bde) (w 0x149e4bf805d1bd6 0x12a425282851ba9 0x271c0378dea94b7 0x275c3cf85dd099a))) (q (q (w 0x6d413588f114b6 0x16d44bf89970a4e 0x177426c84a301f2 0x16d46f18daf0f3e) (w 0x296c4eb45279bc2 0x37846f189970a4e 0xb4200897f1b6e 0x17746f58dce8a4f)) (q (w 0x37a40da810100ba 0x25340a9879f04ae 0x296c6e885eb13ae 0x378c4cb8daf094e) (w 0x378429389cf1b9f 0x10044bf89af1b6e 0x37344ef402d805a 0x3784016860913a6))))))) (q (q (q (q (q (q (w 0x1a54307402d935e 0x373622987e08a4f 0x166e301859b13a5 0x1bc478826b0a4e) (w 0x1c4428a85190b2e 0x379c25284a70a1a 0x114c3bc87de8a4f 0x25343dd84791882)) (q (w 0x18fc6e889e3125e 0x18144e989cf1b4a 0x352429389c70c1a 0x2532293cde71396) (w 0x18fc6e8892f1b1a 0x183430289d3139e 0x165c34a48f193b6 0x54c0d9805d0a2e))) (q (q (w 0x273c30785eb04de 0x166c4e384a5094e 0x172c08288f1138e 0x100425289cb1a92) (w 0x145e6f3852712fe 0x1004293c257036d 0x17ac4bf894d02a6 0x36bc2538dcf1ba2)) (q (w 0x6f407c8df28b37 0x25fc02e84010372 0x275c3828a5b0a32 0x273c2da85db0f3e) (w 0x36bc25284a70b36 0x6e22cdcde3132e 0x25fc20088f18126 0x275c2518a5b01f2)))) (q (q (q (w 0x166c4e384cd099e 0x36bc2ec8de3132e 0x22c0de459b8a2e 0x35224a6c4a31be6) (w 0x9844e9892f0c7e 0x37624e3c9cb04de 0x6f407c84a3129a 0x1eac548494d836e)) (q (w 0x12a42538c709523 0x1e6422987de98e3 0x2c444f1892f1b5f 0x1ec434989d31b4a) (w 0xe4c52d877713ae 0xff4200899712fe 0x272c28b84a9129a 0x36dc016859b138e))) (q (q (w 0x166c4e58c5b135e 0xb46db89af094a 0x9bc3048692805b 0x25363bc8a6c8b37) (w 0x271e14d83fb0785 0xe8c0f18ae71b91 0x36dc1e5878f0742 0x379252dc44d0f3a)) (q (w 0x12a425284a30532 0xfec6f24da584fa 0x275c6d280ff078e 0x11343ce84a9094a) (w 0x13342ee40ff84fa 0x373e27e82d89b4b 0x31c44e789d90f56 0x277c00a870d168a))))) (q (q (q (q (w 0x129c3a086bd0d6e 0x2a644bf89af13b6 0x3fc4e382a50946 0x24343ce844d14b6) (w 0x3fe6dd8db7005a 0x31cc35bc5cb1395 0x3fe25280ff020a 0x3cc0f1841d0fd5)) (q (w 0x1ada35ec77b0ef2 0x129435e81418282 0x12940a046bd820a 0x19843514141820a) (w 0x36e44f187df0fba 0x52c18984190842 0x1af4079814103c6 0xb46db80f30946))) (q (q (w 0x3704349414181fe 0x1fd44e982690cb2 0x1e6c6c44421894e 0x108621089e30947) (w 0x274c4f084a71b81 0xed235ec9df0ff2 0x45435e89e30862 0xb44868421125e)) (q (w 0x3fc4cb89af0726 0x24342528dc70282 0x3fe07f8997005a 0x1e643dd84510fb9) (w 0x56c22f83da8283 0x5063a181408843 0x1eec3d387eb1482 0x276c4ef87f313c6)))) (q (q (q (w 0x24342538dbf01fe 0x2b9a016c9af005a 0x1e6c5fd40ff8f76 0x27662d486968d7b) (w 0x17aa52dc26f0935 0x9545764bfb894e 0x31c61c98c8a95db 0x31ce2ed856d0bb9)) (q (w 0x1a526c4c4fd1491 0x15c2f94db784d2 0x13fc2f84db98bde 0x196c0ef80130312) (w 0x17e26dfc0110cbe 0x1b40d14dc78312 0x1f9c69d87ea9bab 0x36963cf8da49a77))) (q (q (w 0x17f463dc79b18f5 0x2eec18c4dd98b6a 0x78a5ddc9db14ce 0x125a6f1c7bf0c5e) (w 0xff41e64de594ce 0x97c6f8822e9bcf 0x30040ee84750186 0x195c3cd87df0832)) (q (w 0x378c6d989d313b6 0x172a6f4c02d0022 0x11346ef4def894a 0x37bc0828123132e) (w 0x36c448689db04de 0x26bc6f489cb125e 0x1a4a6efcdb313a6 0x98c32f89af0a2e)))))) (q (q (q (q (q (w 0x372c6d989d31bbe 0x32726e5c9af094e 0x62434a85f90ad2 0x1e343df862f03ca) (w 0x272a0f2c0110f06 0x1f7c4cb879b1b7a 0x114c3f081e515ce 0x24344ed865f04d2)) (q (w 0x18be3cc86a283cb 0x1a543f087df0ad2 0x78c12f83130832 0x265a64ecde303be) (w 0x377e4e5879d1b7a 0x1a4c22885fb0fbe 0x62412f81db1776 0x1f7c3cd8dde9777))) (q (q (w 0x32745dd81dd0832 0x8ba5ddc0111bc6 0x4c0c4841d018a 0x1a2432d81df03c6) (w 0x7945dd862b1b7e 0x316486801113b6 0x273a0f2c62d14b1 0x274c0168dcb018a)) (q (w 0x2f443f040c59b66 0x375c6df8692883b 0x2eee301801113b6 0x2eea5e8c26f0d25) (w 0x314301817d03ca 0x274c0168dcb139e 0xe4c3bb402d9b66 0x7961c983b4818b)))) (q (q (q (w 0x53a5ddc6590d25 0x32760dd81b507fa 0x1a4a016c02d1b75 0x112c1044db38cba) (w 0x265c4978dbb84d2 0x36f43198105022e 0x272c2528d490b96 0xb42538dc11a93)) (q (w 0x378428b4dbf935e 0x26bc6df890d0c12 0x26be26685d88a2f 0x35262e1802d1a91) (w 0x4ac1d185bd0205 0x16e42ed4dbf82ea 0x276c0098dda9b83 0x2a6e0be8a9a9b97))) (q (q (w 0x1d2a6ebc1050369 0x1fcc4f14ddb8682 0x37862dc8da49bbf 0x1b2267bc7f319ed) (w 0x4146f74de38d42 0x9bc6f34de99396 0x277c3f989e31bcf 0x33de32b8cf69bdf)) (q (w 0x377c4ef8d491396 0x37bc4864d4993be 0x33dc6ef4d499a92 0x277c6a481050d6e) (w 0x114c6ef46b7894a 0x277c6f4802d0412 0x33dc32f8dde99ef 0x12945b14cf793be))))) (q (q (q (q (w 0x24bc1348cf696c7 0x1adc4cb89cb16c6 0x16dc3e086308d6f 0x33de2c687ec96c7) (w 0x15a467b8b631b95 0x29b419f8a410d1e 0x278c3cd865714ae 0xb44ed89df0fe6)) (q (w 0x1a5a016c6b70a2e 0xcfc3a5451784de 0x2d8e2de8a908d6f 0x17ba6a4c17d0be1) (w 0xb46e44dcb8a0e 0x98409b8208805b 0x129437986ae9b93 0x17fc55b4ddf8952))) (q (q (w 0x16ec2f94ab7827a 0x37be15782ec9bd3 0x2e0a6f8c5bd14b1 0xb3417f4df38f76) (w 0x278c13784869bef 0x276e01689db0fe6 0x6ea6f0c12d1bc1 0x37ee0bd8df980fe)) (q (w 0x277c3fc89db13a5 0x1d524edc02d07f2 0x11cc1f24dfd86a6 0x195c3cd85d69bff) (w 0x380e32b8a569c03 0xf221f5c2cd07d5 0xf22702c13d0f46 0x6ea703c39f0f42)))) (q (q (q (w 0x1d3c5a74e098126 0x383619c82a69c17 0x383e3d4848307dd 0xf1c497c44b125d) (w 0x276c4868105022e 0x384601683f1073e 0x4c0078015119d 0x140c6a148cf9402)) (q (w 0x28063d585f10be6 0xa6c6a1c3a10789 0x2a861c08aa09c27 0x1b9a70ac7ad07cd) (w 0x186c2a24e178f4a 0x1eb44074e198ac6 0x1b6c1a982be901f 0x1a844e84e1b8dae))) (q (q (w 0x321612f8c849c3b 0x387e088812508b5 0x3c009801511b5 0x4cc40648db923e) (w 0x16ec56f480d8b72 0x16ac0094adf8c9a 0x1c2c5144e218b4e 0x2f646ae4e238df6)) (q (w 0x38960b185e89abb 0x1f6c19f84170631 0x19945014e278fbe 0x38a608a811d1282) (w 0x34c6517800f1a61 0xed2715c2331b51 0x1e9c5bc49999332 0x38be09583cc9c5b))))))))) (q (q (q (q (q (q (q (q (w 0x38c6049860b0379 0x6cc0db808f0c1d 0xe5c0128d54811f 0x17141da83b90726) (w 0x387638a8e1c9aab 0xa3a54ac6551529 0x2024421816d1902 0x1d82719c85f10b6)) (q (w 0x2e8271ac36f0b2a 0x2e245e78e378f1e 0x1ea41fc84730936 0xf7402485ea979f) (w 0x15f42774e3982da 0x354e2378d529c77 0x9ec13b84e70db5 0x9d413b8ce09c7b))) (q (q (w 0x1e8c0a28c0499c3 0x34d62fe8d34980b 0x220a71fc7f512dd 0x12dc3594e418596) (w 0x39163f989769c87 0x4140d3819f1209 0x11f20d3c23102a6 0x1134672829305e6)) (q (w 0xfcc722897912ea 0x391e3fc897688fb 0x23a44bb837d189d 0x11f44b08975185a) (w 0x39144bc86ef07e2 0x220a23ece4712de 0x220a724c17b02e6 0xbfa725c12b0272)))) (q (q (q (w 0x2f62726c2990052 0x220c02582ff0526 0x11f44ba83e31c9a 0x25e21f1c0f107e6) (w 0xa646728e4d9c8a 0xf8c1f380551106 0xfcc1cf874d01e2 0x3e40c843e38f52)) (q (w 0x3e47204e4f8596 0x11a421183ed07ce 0x1dec14c82930632 0x2cd41e383c30ef2) (w 0xf8c1f9839f12ea 0xf8c1628bb087c7 0x297a1f1c39f07e6 0x9bc5d04e418c16))) (q (q (w 0x25e41cf87f512de 0x394648287a9199e 0x38fa5c8c2d31721 0x333c4bc8975174e) (w 0x9d4175806b11d2 0x9dc72883e312c2 0x25cc5c88970974f 0x2f745d386fd0e0e)) (q (w 0x258423e839f0f52 0x36447443e387c6 0x249c0cf823f034e 0xbc09f8029120a) (w 0xd7416888830272 0x41424083e706ce 0xd940788153073e 0xbe1f887a907c6))))) (q (q (q (q (w 0x25840d3c70d12ed 0xbc4ba8b3485a3 0xd9e31985c8805f 0x4f4724896b1652) (w 0x1e741e38c35020a 0x25d41fa8e4512f2 0x2f9a1f1c02f073e 0xcec573865716d2)) (q (w 0x25d454c87bb14da 0x1e7461a83c5078e 0x391c4b7839f005e 0xbe1f883e31c9a) (w 0x327403e8079071d 0x4e422b835f02fa 0x126c725813d026e 0x9bc1e684a11c5e))) (q (q (w 0xf2203cc3fd089a 0x29a44a243e38f2a 0x32ec0a9816b00ba 0x9e413b896107ba) (w 0xbc4b2807912da 0x5ac532894488fb 0x9dc1ee488382a6 0x350c55048e984f2)) (q (w 0x113413784a105e6 0x1bbc23e879d12ea 0x96472581b685e7 0x5ac441894500fa) (w 0x220e017896502a6 0x220c01788e912c9 0x1e603c896d08fa 0x11f632d86a30fb9)))) (q (q (q (w 0x220e57d8e4b1b4d 0x1e4532c70112ed 0xb24167888294d3 0x24c35082ff0d92) (w 0x1c2c37c896912e6 0x29a44b8829b12ee 0x1e4179879d12ea 0x1e61fe807905a2)) (q (w 0x25cc179c7a50fd5 0x36843d88e3d08be 0x220e13d82790eee 0x2594441870b12ed) (w 0x25b43068969005e 0x25c203cc0790c06 0x1b6c4b9488394ca 0x18042f884e309ee))) (q (q (w 0x23a40a9816312da 0x1e4482827b04ee 0x126a13bc02f12ca 0x97c22f896107f6) (w 0x56c4a28da119c2 0x25a4017896511d2 0x113403c890504ee 0x2a8416482fa805f)) (q (w 0xfec14d8e130632 0x1c3437c896112e6 0x1e744ba874312ee 0xb4203cc6ef089a) (w 0x1f743c586c50536 0x1bbc226879d00f2 0xbe0178883005e 0x126a03cc2a11681)))))) (q (q (q (q (q (w 0x17f46d2427784ae 0x391c4b7427b8b6a 0xbea017c02f05a3 0xd8c52548838526) (w 0x25163a787ec91d3 0x17e24b4c56f09b5 0x29024b6c7f10f1a 0x4f4718496f8892)) (q (w 0x1e9416c497184de 0x25de2dc8bf292e7 0x3792017c02f1c99 0x10f47094a4b84ae) (w 0x692532c3fb0f42 0x181454d4a69847e 0x1ba42c885049653 0x1e7c26685de96d3))) (q (q (w 0x2da65b489d0974f 0x258a5f9c5690d85 0x36825a4c02f1692 0xfe424e896508be) (w 0x48c4938aeb04c2 0xecc1db8373084a 0x25e413a81a7189e 0xbc4b182791c8a)) (q (w 0x35e20d3cb49120a 0x2a82627c42508be 0x25d457582611626 0x10046278da112ca) (w 0xedc2128123124e 0x25e413a82790766 0x258401789631c8a 0x69e5a48905034e)))) (q (q (q (w 0x1a8a482c42515b1 0x2d7a493c5770682 0x24c30749618c1a 0x13ba4b2c1b70366) (w 0x1e342ef49759122 0x2c4e200827695b3 0x6d256dc60915b5 0xfe42434b498126)) (q (w 0x3102627c26f16bf 0x1eb45c84c9d97b2 0x29b421283b29723 0x1e6c13a82790cae) (w 0x39144bc81a712d6 0xbe168802f12c6 0x31820d3c3350d45 0x5d45b14275884a))) (q (q (w 0xb461b98aea84f3 0x10724b1c6051521 0x276c486441d8cb6 0x227e254889e921b) (w 0x154a44dc4a91135 0x12a434f45538952 0x228625488a08d3f 0x24322bbc5771bb5)) (q (w 0x1804646496b9b62 0x276e6de890c92f3 0x2ada5b1c60b1bc1 0x181413c4ab78f46) (w 0x30461f98c1084f3 0x2fa2630c7a31a15 0x1bcc5f04be98de6 0x32ee3798cf8991b))))) (q (q (q (q (w 0x3652597c7a1165d 0x112c6e44ce18f3e 0x342e3918e1899f3 0x331a6bcc7a11c25) (w 0x1dac2ad4cc78de6 0x36563008d9c8ab7 0x31fa61ec7791879 0x1e9c69e4c7f8e12)) (q (w 0x310e3ce8c429a7b 0x301a6d0c7a31b55 0x1e8c6d64c078f5a 0x2f3e1308bce9b57) (w 0x363a5bbc26916ed 0xcdc6c24d8f8f52 0x312e1288c4a9b0b 0x52e0a5800d02a1))) (q (q (w 0x32f20a8c6f70389 0x156468741c58c82 0x12062408c069a1f 0x312a603c7a31b09) (w 0xdc5634c4b88a6 0x18ec2a24ac78a62 0x44c63e4d858c6a 0x238c4884c7d805e)) (q (w 0x1bcc6f648e3970a 0x2c6413a8966970b 0x82a6d6c7051302 0x36f63f08db1924e) (w 0x1dec3bc87590fcd 0x39c65f8af49b93 0xedc1d98349080e 0xe4c58283dd05d2)))) (q (q (q (w 0xeca57ac02f056e 0xe4c57a82e9063e 0x6c1db4af5856e 0xf3c016839315ea) (w 0x1bdc17581510e4a 0xeda57ac69d056e 0xbc6ba4cbf8516 0x1ef43298ac29aeb)) (q (w 0x37862b787e09bb7 0x379627381590bd5 0xf62655c7a91955 0x1b62709c4070812) (w 0xd341a48b319662 0xe435f84dc9c33 0x139c36b44dd98e6 0x682718c69d1c5f))) (q (q (w 0x1eec1794e3d82c6 0x1eec3d487969c7f 0x391e32f8dbc9c8b 0x9845128a1308a6) (w 0x257a724c7f30ff2 0x26b449189c51676 0x68c0738ca49677 0x2bca725c02f034a)) (q (w 0x17a42f3815909d6 0x22d433c4af3805e 0x34ca728c86b1c9b 0x14842ed4d33828a) (w 0x17e2290cd330bbe 0x171a729c7a70b76 0x395e2a28e558c6e 0x3966017845b1aea))))))) (q (q (q (q (q (q (w 0x396e0b3839b07b9 0x49a72ec3530ead 0x397e01787fd1042 0x13942f3857f0a35) (w 0x398e18e82909cc3 0x16961bd83790b49 0x46c08e810b192d 0xbb417581a1063a)) (q (w 0x35aa64bc02f00e2 0x4ac0db4d6b8272 0xaac7024e6582ea 0x6f2155c13d0f46) (w 0xbe2702c60904de 0x1fe451a4e6786d2 0x39ae3fc8a2e9cd3 0x27b4511870513e5))) (q (q (w 0x39b63fa8e6893db 0xe0455e4e6f889a 0x4f41e18293062e 0x39ac18c4e7187fa) (w 0x1e8c1e383a11ce2 0x4f473783c30526 0x28645204e6b87fa 0xe841498aa10932)) (q (w 0x4f43d183c70786 0x39ae7358a1907fa 0x2874737c7f31435 0x2af2739c44d1ce3) (w 0xf0c1d082931542 0x28643d18e73078e 0x113473683fd027a 0x1cb45b94abd9cd6)))) (q (q (q (w 0x27ca5b9c7a50dda 0x397a2cec5a10b3a 0x16860b1816702da 0x1a52735c7a70bf1) (w 0xfdc1f24e738cba 0x17ec7004e7588e2 0x39de2d386949c03 0x39e61fb82cd1761)) (q (w 0x17c273dc11d1261 0x17c273ec05500b2 0x2ab273fc04b009e 0x1acc358855f0e6e) (w 0x13dc5bc4e81805e 0x9741154b798f56 0x57433a85e88457 0x3a0e44b84ee84bb))) (q (q (w 0x67c021811b08b6 0x3a1601781550346 0x200408d84bf0b95 0x124277889110d6) (w 0x3a1410983df18b2 0x5742f48675168a 0x1d0c3ed44bf805e 0xbc4d84e8593ba)) (q (w 0x30fe0178c3e9363 0x223fec02f0ff9 0xbc4004009805e 0x116e017845a9003) (w 0x2022401c02f1005 0xbc42f4809805e 0x2186017886090bf 0x201a42dc02f10b5))))) (q (q (q (q (w 0xbc42b4807805e 0xc3e017830e90af 0x2ab20b8c02f02e1 0xbc4314aad805e) (w 0x1926017864890c7 0x33aa652c02f1949 0xbc43e4ceb805e 0x57e017815e90fb)) (q (w 0x362a626c02f1899 0xbc6aa4d8b805e 0x266601789989aab 0x38ca70fc02f1c3d) (w 0x214c160402f805e 0x3a1e404885e9c67 0x1cf205bc0b7043d 0x1a746f686b10abe))) (q (q (w 0xd6466f4e89850a 0x2024401885f1062 0x20463fe881099bf 0x3a2e1478809108d) (w 0x54007801311b9 0x116c2a24a199432 0x2e365c48b8c9d1b 0x2482747c94502a1)) (q (w 0x193448b8e918ff2 0x3a562b988db1d27 0x3a5e1ee87750db1 0x12645498e99856e) (w 0x29941c74e9b889a 0x125419a8c3d0632 0x9c4481816b1d36 0x1be4226891f04be)))) (q (q (q (w 0x31a42e44e9b9242 0x2a4c1b982b705d2 0x245c74d849b093a 0x18cc226879d1d22) (w 0x31a649086f90f12 0x244c32b87f9122d 0x1d3c74a875f18d2 0x242c226879d1532)) (q (w 0x29cc3d389150f52 0x38fc48d8c411242 0x2d641e54c698fda 0x244c578879d0f12) (w 0x18cc74889170cae 0x1e7454c833b14e6 0x247c6348a41089a 0x3a6e3d38af09d2b))) (q (q (w 0x18cc2268b590785 0x2a4a74ec6571226 0x3a4448b8e9d02a2 0x15cc46d87591236) (w 0x1e7454c833b14e6 0x29040a08919089a 0x242c74a874f123e 0x29cc7498c6908e6)) (q (w 0x242c52a8902923f 0x31a622f847308f2 0x16f43d781850be5 0x37862b68de09d27) (w 0xbea74ac285076d 0x249274ec3010056 0x24d274fc239047e 0x3a8e08e8ea1822a)))))) (q (q (q (q (q (w 0x3a96080862d03c5 0x5f473e8e7f14fd 0x311405280d894ff 0xcd424e4e7d8106) (w 0xff46ac4ea7867e 0x13a470f85529d53 0x20044144eab89ce 0x3ab60ae819e9053)) (q (w 0x2272757c0e71cbd 0x2c2a758c6710cde 0x2afe1f28abf058a 0x48408784b51d19) (w 0x13a42728b710b8e 0xfae3d683ea9617 0x133c09d860b0bb1 0x1764014852c9d67))) (q (q (w 0x5142ef4eb5899e 0x58c1ed4eb78f46 0x28ba75dc3931d73 0x224c2774a2f8fe6) (w 0x140c6e34ebd913a 0x1cc43ce87dc9b8f 0x3c40de472b8e56 0xadc5824ebf8376)) (q (w 0x2d0e15b8b429d83 0x68a761c105033d 0x4740d04ec58472 0x3b2639687ec9d8f) (w 0xfa2765c2b705d9 0xaaa6c3c3e71b0e 0x4ec70242ab9c82 0x1caa766c08b1c83)))) (q (q (q (w 0xc5e18b8a33170e 0x3a0a395c9711579 0x1545ca497188b6 0xdc07984ac9467) (w 0x38062da8e00972b 0x195c3cd85b51b45 0x3b3e1cf83e69d07 0x3b465f485e507bd)) (q (w 0x3b4e191832b0d61 0x1cc476ac7a70fcd 0x1e041f34ed78e5a 0x372e6dc8dca9db3) (w 0x1d276dc28305dd 0x5b42f540759022 0x210c42d481189da 0x3b7e22f87ec9dbb))) (q (q (w 0x32ce15b8cb307b1 0x3b8615b8ed11c49 0x17a42e481531bad 0x1de43c483c49baf) (w 0x3b9603882ee9dc7 0x386e70d880910a5 0x9640bc8b9f1401 0x3ba608e8b7c9dcf)) (q (w 0x1cb439887a9168d 0x1cc601a82a68e5b 0xa36359828d0d5d 0x1a425a3c3950765) (w 0x12dc72a4eeb8bf6 0x5c61cb81709cab 0x3bb60ac810b0341 0x3bbe14384c10d65))))) (q (q (q (q (w 0xae615c84ed17d1 0x147264ac79b1929 0xad44014ef180e2 0x58422d4ef390b6) (w 0x1e9c3f44ef582b2 0x3be61fb849e9def 0x184a77dc0431689 0x3bf634a86930b62)) (q (w 0x3be20e3c40d038d 0x10941e14ef988e2 0x3c063d683ee9dff 0xc5a781c65f1b99) (w 0x29544ad4317945e 0x2704764845f08f2 0xc5e18b89a90e5a 0xc5e18b8ed71419))) (q (q (w 0x3352396c7710db1 0x256e1d982e90722 0x26a658282e10765 0xbe2478c60511e1) (w 0x181470449c184fa 0x17c0b081a0941b 0x335602482ec945f 0x17ac704c4ef0086)) (q (w 0x21ac2a288911dea 0x17ac44b8e089d93 0x3b5e02f819b08b6 0x17a42f380471d5d) (w 0xa1c1774f05921a 0x16042f54f078036 0xbb415a88009e13 0x16047048ed71122)))) (q (q (q (w 0x2d1408d810b0bd2 0x171a76bc96b02c6 0x13b42f54f0b9aea 0x171a786cef508b6) (w 0x22342a284c50c36 0x104620886269e1f 0x189e25e8cf30b8d 0x1ca418688590eed)) (q (w 0x2fa42c1875499e7 0x328c66382e117c2 0x3c4666088cb11a2 0x395e44684c51cad) (w 0x2f82789c61d0eed 0x1c946588f1585c6 0x2bcc2758cca9e2f 0x244018cf3113a))) (q (q (w 0x21b4457864695e7 0x367c45986469997 0x12942f585e71dea 0x3c662e485cb0aba) (w 0x257278dc53d0c8d 0x358a78ec9c31956 0x17c66a4d6380e2 0x335677a845b0bd6)) (q (w 0x1922679c72719e5 0x13a46878d130c36 0x46c63f84b71632 0x39542774f1f8b02) (w 0x29b2790c8970a8a 0x116c7904f238cbe 0x3c9e65e85449e4b 0x54472d87251d19)))))))) (q (q (q (q (q (q (q (w 0x32c44354f29856e 0x13bc72d889105c6 0x130477d8f2912e2 0x38f46cf855d096e) (w 0x16044b585c90b96 0x3cae0b185e9168a 0x3c7c6878d131e49 0x16044b88c7f096e)) (q (w 0x37ba687c10b0236 0x321c23883e506e6 0x27144af83f1199a 0x24b46668d089bdf) (w 0x37bc684c6a5159a 0x14ba78fc1a50462 0x23fc60c85b10e3a 0x1740358d09143a))) (q (q (w 0x18e431b84b31e3e 0x17242e586330c6a 0x17a40ae81530d4a 0x34262f386cf09c6) (w 0x171430e8cad0d65 0x104442e4cad820a 0x1d3449644118ee6 0x3cb63fc89c29e3f)) (q (w 0x3c7c5738ccf1372 0x32b420887770f62 0x54c1d5879d089a 0x37ba656c1050bd2) (w 0x37be4af894304a2 0x18dc3d984110eed 0x45c0cd8cad1bde 0x189c4048af31a12)))) (q (q (q (w 0x54c1d5869d1dde 0x17a40ae816102b2 0x54c5668f1e995b 0x11c46444d098c66) (w 0x18cc5394f2f8f5a 0x1a52799c5c91e63 0x38843664f358b62 0x1a543f681d10b62)) (q (w 0xc5c12f8abb045a 0x2714797895e8d9b 0x1b344dc4f2f9456 0x1d3479bc94b1366) (w 0x2dc431e8f1f18c6 0x18cc25b8f331e5e 0x5740a985c90b96 0xb0a79cccad0bd2))) (q (q (w 0x3cee17582ef068e 0x1a12684cd090bd1 0x26e46848b191c76 0x33943c7892d15ce) (w 0x179c3ce844d0796 0x225c0cc8117020a 0x213479d827d1dea 0x66c0ac811b1002)) (q (w 0x17a40b08cad1e72 0x3cbc3a68bbe9a13 0x54c0ae8cad1a12 0xd40a44bbf8bd2) (w 0x26e2656cccf19ca 0x33964d988ef1e6a 0x1f1432381e7195a 0x2ec2656c6330b86))))) (q (q (q (q (w 0x1d340c88d0980aa 0x3bc1c88ce507e2 0x178c125820d041e 0x19fc11880e50c66) (w 0x23fc79a8a1c841f 0x32b41078b7113ea 0x1514434883d1156 0x1604118867f1e2e)) (q (w 0x3bb42f5819f00d6 0x18cc57980e502b2 0xeac0cb85c91b3e 0x3bbc6b182b9177e) (w 0x26e2107c69d0c4e 0x329c656c92d01fe 0x126a6b1c79d089a 0x2ec278bcccd14c6))) (q (q (w 0x2e5c78b4f3987e2 0x3ce41578be10eaa 0x1ac1774b9787e2 0x1274356837318a6) (w 0x26e422582690faa 0x318c5cb892d138a 0x1024202830b1ac6 0x171c3bb839110ba)) (q (w 0x97430d8621119a 0x2004404853d0cde 0x41408b810b15e6 0xae47778627041e) (w 0x83e5df83ab0d3a 0x3c64455858110d1 0x172c2ae8d9f0c8e 0x3bd46c24b978b92)))) (q (q (q (w 0x172433f8671033e 0x116c02f81a09e2f 0x1c2774f199dea 0x3bd478c88910bd6) (w 0x3c7a79ec54510d6 0x26cc4dc8b710d9a 0x54c3a68f2f1296 0x160433b85eb18c6)) (q (w 0x2ec2797c5c90c66 0x4fc09788b905ae 0x2dc449f844b0786 0x289c13e839f07e2) (w 0x22e665889bf1462 0x22e478b8f2f1e79 0x157425b84c11e66 0x22e62e485cb1b3e))) (q (q (w 0xbaa79ec66f1ac5 0x17c2f58f3f8092 0x66c79d4f4182c2 0x343c40085eb109a) (w 0x3d0e085811b1e82 0x1ddc204839d191d 0x171c35686ab0faa 0x1faa1cec61b0c42)) (q (w 0x2b9c4dc867318c6 0x24b41e587890f1e 0x2b9e3ce8ccf089a 0x363a647ccf11389) (w 0xe7c1f883c30892 0x8c46728cf1862e 0x19e427481a30472 0x116c45b85eb05ce)))))) (q (q (q (q (q (w 0x15144368ef519aa 0x3cdc78f4f4584fa 0x2c7c63181530e9a 0x3d142c086770bd6) (w 0x41431985c51a26 0x3cde085811b022e 0xe8c00a8dc90795 0x19743278c8311b2)) (q (w 0x26e44d985b10896 0x33c447789bd125a 0x19e40d182390462 0x22dc1b982e7007a) (w 0x21b47648ef508b6 0xc5c13e8f450a8a 0x23663f98a2c90db 0x73c24e80d318a5))) (q (q (w 0x2064134822d0142 0x1ff44dc894b0896 0x6640cd874d1e3e 0x17ac631815302c2) (w 0x16042bf85890cee 0x3cdc58c88d910da 0x323c1ce81c50236 0xa04082827d15ce)) (q (w 0x22e408b810b1e86 0x2b9c64787f50756 0x41408b8f4304fa 0x83e5df820f1172) (w 0x45c13e892f0785 0xfc42e586b3020a 0xe7601684a50952 0xe6443c825d08cd)))) (q (q (q (w 0xf7440083570a8a 0x3b840a88f0d0c4e 0x160434e82b70572 0x46c0b185e9168a) (w 0x119a254cf2b0216 0x12fc1a4885710f2 0xf7c1cc82ed0502 0x38e402f8f4109d2)) (q (w 0x3cac2548d0f056a 0x58c2f48b450b02 0x8c464983de8953 0x3b5c5a582b506e6) (w 0x54425b844b1a1e 0x12a43928d13127e 0x2d1479585e9022e 0x83e1ce820f02c6))) (q (q (w 0x18dc254cab31325 0x172c31984c115e6 0x5644bf83ab0b92 0x263434e878302c2) (w 0x251c2388c890f5a 0x21b64be815302ba 0x41408b8d5f194d 0x263434e862710da)) (q (w 0x11c464487790f5a 0x17a40a9815d128e 0x2f7a45cc20f12fa 0x8e44a384711afe) (w 0x16042a2881700ee 0x56477685eb033e 0x4fc6c1803d15e6 0xeac2258269186e))))) (q (q (q (q (w 0x367c4be83f10d4a 0x12dc2e4855d0c66 0x172c2608f171312 0x83c4bf88b9131e) (w 0x113462148ef8d3a 0xf44ba85ea925f 0x3cbc6c1886d10d6 0x112c13488ef186e)) (q (w 0x24bc4c98b711252 0x12dc2608f171312 0x172c6cf86330aba 0x263c4bf86a50b92) (w 0x22e4107897d07e2 0x9a468e820490db 0x1a9422583c31836 0x1fdc4c848b9862e))) (q (q (w 0x24a44c988b91312 0x21b40828117199e 0x1fde107897d07e2 0x8fc11c81c701dd) (w 0x116c03b8c590736 0x3bec2a28835102e 0x367c2ae84b70982 0x17242e58a4d1c7a)) (q (w 0x58c2f48b450b02 0x2c545d78318902f 0x2f8415d885f0636 0x12743f683630e9e) (w 0x9a41c8839908f2 0x18844c489470eee 0x1514404866f04ba 0x1a7478684ed0c4e)))) (q (q (q (w 0x2d142c0898f12fe 0x21b618b81630bd2 0x38fa45cc2691c8d 0x19cc4a388ef88f2) (w 0x264a4bac8b91312 0x26344ba8ae79ab6 0x24a408d810b10da 0x263c40b8105022e)) (q (w 0x1a940b185e912fe 0x205c08b89290896 0x83c4bf898f0fee 0xa44183885c841f) (w 0x187479d87770fef 0x13946c5884d108e 0x2004404855300e2 0x5640b18ef51aea))) (q (q (w 0x15742f384a702c2 0x25d615786ea90db 0x58c0048cf310d9 0x179c253816102b2) (w 0xbb418282c290db 0x2bce79d8e630522 0x2d2e22683f10941 0x56443684e71ae9)) (q (w 0x15742f384a702c2 0x2ebe65b8f1e90db 0x27144af83f11815 0x302e42a8f3a977f) (w 0xdcc5df8b71175d 0xbac1778231055e 0x21b400e8025198a 0xeac2e485cb1e66))))))) (q (q (q (q (q (q (w 0x17a40ae816302a6 0x155c3428d6298a7 0x139c79885c71aea 0x2134404884715e6) (w 0x179c1d584a71002 0x1b543b789c29907 0x398c1e182ed07e2 0x1272647c3ab04fa)) (q (w 0xdcc05c80d304ca 0x323c17582ef068e 0x158478f8c630896 0x19042e385570abe) (w 0x13ac6418def1cb2 0x211c6798af309ce 0x2024004881d109a 0x46c0cc819b1002))) (q (q (w 0x129c6298105022e 0x58c0ac816102ba 0xeac2f485e702a6 0x15fc2a24199841e) (w 0x246ba8cf319fa 0x5640b184a51dea 0x3ac20a4c538bca 0xdcc1188bae9907)) (q (w 0x2d2c6724c8f85de 0x323c5b8823f177e 0x8c433f82af06e6 0x9466282eb05de) (w 0x57462984b9003a 0x83c1d5815302c6 0x18cc51781991b3e 0x2d2e2e485cb0aba)))) (q (q (q (w 0x27c450b8f3511f5 0x1ac118867f110e 0x67c2c0807100ca 0x15745a585eb0342) (w 0x172c6cf8633094a 0x2d2e0cc820f0b92 0x2efe128826912a9 0xf0c3b783f11385)) (q (w 0xbbc13e8291064e 0x112c5df8baf06e6 0x15142bf85871e3e 0x1f52647c3ab0c36) (w 0xbbc14883270646 0x37bc5df8baf06e6 0x314c3108f3d1e3e 0xeac7588c8f0b8e))) (q (q (w 0x5740b0816302a6 0x14e429b8678975f 0x37bc66789c2991f 0x2ebc64787f50ff2) (w 0x200c45a884719e6 0x2004404800908b6 0x4140cc820f0756 0x54c085811b022e)) (q (w 0x66c0ae816102c6 0x1e847084baf9696 0x2d2c1078baf13ae 0x116c7318f40975f) (w 0x3d02647c84919aa 0x33cc42280090522 0x186c33c4c938612 0x1dda65bc5eb0b02))))) (q (q (q (q (w 0x211c57947b98f72 0x33564008809109a 0x3822340c6810345 0x21142768f411cc6) (w 0x225c43788730ffa 0x398c1754ce5991e 0x25c442382b71d96 0x22e45124cf19012)) (q (w 0x3d02687c93b1426 0x32da59ece39167a 0x42c5fd8c8f1176 0x19e265bc3ab0236) (w 0x17ac2c084c50a72 0x2fec64788bb111a 0x3526afc5c70756 0x217c1bc82ef064a))) (q (q (w 0x150c31087770732 0x2bcc15880b90cf2 0x20e442688470496 0x20044048c97103a) (w 0x143c27481a30aa6 0x171c6af807109ce 0x17ac2c08117196e 0x42c5fd8c8f1176)) (q (w 0x25c264bc3ab0236 0x1e842258b3d1892 0x1c9c510893f1926 0x2712624c3ab0e4a) (w 0xdec1744c9394e6 0xf2c36c827d0eaa 0x11841c8877510be 0xadc5a183dd08c6)))) (q (q (q (w 0x324c59e84bf1012 0x333468787a1194e 0x17ac62485450c82 0xeac5fd8c8f11a2) (w 0x285a65bc63304ba 0x8c444e86918d22 0x68c40185970ab2 0x1c42748ef10c26)) (q (w 0x18cc2e28cb70a1a 0x4140cb85e30b86 0x2fec085811b022e 0x271265bc25d0bd6) (w 0x324c49689b90cbe 0x333468787a1194e 0x9a4239849a9abf 0x26ec509844b07e2))) (q (q (w 0x398c1764d639276 0x329c4e14d7f85d6 0x1e843f989410896 0xf2a6afcd5f1ac6) (w 0xcb4687827d0f42 0x1fcc1bd8ccd086e 0x1dd442f86d90eaa 0xf7423184610722)) (q (w 0x13b415b8b431012 0x157c2b08d5f097e 0x17ac2628ce51892 0x2fec64788d1111a) (w 0x28c221bc5c70756 0x10d43ea86930cbe 0xc2450b893f10ea 0x8c43918729061a)))))) (q (q (q (q (q (w 0x184c0d185451012 0x143403884b509d2 0x97465b85c7086e 0x65c2f185c3192e) (w 0x17ac2c08117020a 0x46c0858bfb191e 0x333c512425d8756 0x329c79644379376)) (q (w 0x10de66684370f42 0x1fb462583351add 0x11e43ce8a99093a 0x24ec4ab8a2504a2) (w 0x119a624c317199a 0xe6436c8c8f86ae 0xadc1ef83dd0eea 0x2cf4400897110f2))) (q (q (w 0x333421b8c490f42 0x2fec08287f50bd6 0x10dc0388680886f 0x17ac2c0825d0ce6) (w 0x45c08d810b175e 0x66610781991696 0x97600e85111ae9 0x160400e8511110d)) (q (w 0x69221bc5eb0342 0x172478b867f003a 0x73c11446818b96 0x360c1ae80510632) (w 0x11c464383e5165e 0x25f44a383f1194e 0x1e840a9816302ba 0x10da114c3170896)))) (q (q (q (w 0x172c2ae85e91b3e 0x9441144b3d8b92 0x12a2114c15d128e 0x24a41f68b710f06) (w 0x251c11483f108e2 0x54c0b1815d12fa 0x25fc2e48633167a 0x664107898b131e)) (q (w 0x83c114898a87db 0x6641f681171252 0x16044008e4c8453 0x262407f8ae68953) (w 0x6641f681171252 0x1fb46b7849c9697 0x112c0a08c4b175f 0x359c18b825108f2))) (q (q (w 0x17a45a58673128e 0xfb408b89290452 0x66610781991316 0xee2107ca851291) (w 0x8a673d82850fa6 0x26544a48cab1359 0x10e4187887287db 0x21ce3e883b8861f)) (q (w 0xfb25a5c01511bd 0x31262f4815d02c6 0x1f844e28e0f12bd 0xddc5838c4b855e) (w 0xe54212873d10be 0x1c8c399832b0722 0x39ec1428b390772 0x5740b181531892))))) (q (q (q (q (w 0x5644048ef51196 0x17a40b085e7094e 0x17242e5855d0c66 0xbb41a880d49893) (w 0x1ddc1ca885f06ea 0x28412585430c3a 0x32ac5184c878c8e 0x18e46c58959137e)) (q (w 0x227c79d827f190e 0x694273850f09ca 0x3124436825d1aea 0x22cc404815d02c6) (w 0x200442688391dea 0x129c0ac87fd1032 0x15742f481610bce 0x1b32436c5c90b96))) (q (q (w 0x321e4958c4988e2 0x26544a489a11646 0x325e31986a50452 0x8c43098693142d) (w 0x69428684e51b16 0x18dc64b825d1aea 0x18cc2ae886d16e2 0x178c2e185c90b96)) (q (w 0x5640b18153032e 0x129c2f4815d02c2 0x1b344cd486d8bce 0x18cc31b854509ca) (w 0x237a64bc9a7094e 0x193c0e68013001e 0x8b43f685950cba 0x171c5918abb0d9a)))) (q (q (q (w 0x11c435281c5192e 0x325e18b8949132a 0x1ea4540878f1c1d 0xfb464b8d7f055e) (w 0x26544a489a1177e 0x21b408e8b1b0336 0x54c77a8809108e 0x5740b0815902c6)) (q (w 0x66e2f384a70bd2 0x8fc436cf3511d9 0x11c424e84531256 0x25244d0899b135a) (w 0x191a64bc231132a 0x21d440388b10a86 0x7cc18f843910de 0x325c59c83b9072a))) (q (q (w 0x266a458c3730c66 0x26544a489a1190e 0x21cc31985e902a6 0xbbc1a388b116e2) (w 0x157425c802505d6 0x19466285c90b96 0x58c0ae819b0236 0x10da0cdc1990bd2)) (q (w 0x129451789a718a6 0x1c9c1cb8776886f 0x68459e825d0e52 0x1a442a248738bd6) (w 0x6942cb857f0462 0x14340388cfd0c26 0x5642f28ef51aea 0x129451781970bc6)))))))))) (w 0x28bc2e1843710e6 0x157425286331b3e 0x21bc5c90b96 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,515044718053547161499015979150),(22,1491011),(23,1182075622925584638699248678375628351238979588),(58,178283313818643190094904737796),(60,9335097462319832539309),(71,4543789653634645879776375574003857),(85,66498484090639526938181777),(91,44863351597381040143491275976083636230),(98,67076786413621),(117,10404368998033204142103),(127,139103321890973),(160,16980418733),(165,954862087519273109),(168,495452590638030889),(170,382823562593116179),(175,14647012062339038109700),(184,1744450650321683476025132579864580),(204,6678478016600699740185),(205,415979288813396001076315234329),(211,130307430383793),(226,68726255427661),(227,10404369016175280226331),(234,1126020867819806867),(242,32989040254996),(263,55617340021349719260692510),(276,2535558722513438584592790202818580),(277,8301750990182512992398),(302,247610980067397176060280905734),(306,88521222373392),(314,139095536541757),(315,855787295642738841),(316,1040449724912705683),(317,1031442526463664276),(326,722988418740655753939327975428),(327,10773348923201055662084),(328,10773348927599370608644),(341,4624916815565338378304592417194137),(348,463926292795170823),(351,10846928735012546469894),(352,10847144907794660253702),(353,10847144912193109417990),(360,1139511871331835953),(364,609136625549358428175966994566),(376,833265998501306502),(377,16779108542),(391,37480611392548597035008028),(395,235),(411,9002839869819446468756),(434,9076626847213997645974),(435,14831755284),(462,6678189784575146221593),(481,846777897163456660),(486,1139511872942506132),(497,9002961468658854166676),(498,855785096552431766),(501,8523224525002509721750),(502,810716106271916062),(520,1000283964893958972723050209298),(526,9335065929974206136480),(527,100067639189659),(528,860217768753225753),(539,245020586175499571167885634394940871180292),(545,1053946228801650845),(547,1139539361270186141),(555,1139511872942645421),(557,1842008532686258180),(573,4990076947966431863398354706940052),(574,626473226745166385817568379052),(576,127005942538415),(579,1139539360934715552),(593,16980287645),(596,1947346557761475259192859433156612),(597,108311694327940),(598,109411205955716),(599,116008275722372),(600,15436906723),(607,17614339965356967173698035830191546393),(609,11953868503918762827780),(610,11953940561512800755716),(621,954875284611965060),(622,4949484888639168088682494141178004),(623,1026937276696404133),(624,1026937276964839556),(631,12027736546106405347334),(642,963883583378350214),(643,1035941177416278150),(644,1035945575462789254),(645,1035945575865442438),(651,123709555343513),(656,604181237950603220591672991878),(659,7969822189595405762708),(674,15053020595190753755202),(676,112709740839044),(678,113809252466820),(680,120406322233476),(681,224307217989731),(685,37480722203630075017445425),(699,16913375373),(717,123709823819929),(718,109957673000977),(720,215421516141055859897210675204),(722,831924723608170158329017245737),(735,1044934630963486856),(736,981902380739747986),(742,414377899526103069),(743,454914145603756037),(748,990910679573102740),(752,9335079442972849905812),(760,118761685827734),(763,1013428127551529110),(786,1270082716897075218),(787,468429893161099341),(791,1139545411805610156),(804,168797668150216573936684183442075429158916),(832,262472608284899506942170570772),(847,213861857525859),(849,130307430383788),(859,138554371571901),(862,9335065929974743187604),(867,1062977070777794724),(870,68010194826043312657637526),(879,1076488417872240814),(917,7859218300092588302489),(918,554003234286264358),(919,8560262142083443769477),(920,810742502202318997),(925,13429734148748914294828),(926,13429788193594314162220),(927,13429788191944442740780),(932,138554371768492),(933,138554371571884),(934,12282405014),(938,1648379043718479918),(939,1648378493358686254),(944,131407076245678),(988,14905527711793221681202),(1008,139104060407996),(1009,436896997308620825),(1014,1949886),(1015,1134992875521220628),(1019,8194816467083355486296141260275716),(1022,1751936540138848260),(1023,7010483411371720622227),(1024,1769950938648330244),(1025,1787965337157812228),(1026,103366442475687),(1027,1751958533056086060),(1028,1823994134176776196),(1029,3318039),(1030,959366236768223379),(1031,75566866777478066511241399),(1032,56630687752199),(1034,3252489),(1035,2150185508172285532132468093820948),(1041,3252501),(1043,3318037),(1044,163424406791147737239764647940),(1046,101715093651496),(1047,3186971),(1050,3350811),(1054,3350817),(1056,3219749),(1057,3252517),(1058,3285285),(1060,3350821),(1061,3186983),(1063,3252519),(1064,3285287),(1066,3350823),(1067,1769972931565568044),(1068,14757656497436332810258),(1069,1783483730447679532),(1070,14905230450026009223186),(1071,1819512527466643500),(1072,1842030525603495980),(1073,33853833920188962826453008),(1076,14352044320389790793794),(1077,14499618272979467206722),(1078,68010194826037815165747216),(1083,3350845),(1086,3910993503941141299230),(1088,3350847),(1089,70124486754715918436475046),(1091,2150183033198643116711202311913476),(1092,3285317),(1093,3318085),(1095,3187015),(1097,3252551),(1098,3285319),(1100,14942340130748496445506),(1101,218259904036963),(1102,14610298737421724516418),(1103,222108194734179),(1104,216060880781411),(1105,9335106443127452672165),(1116,9335079445719749468308),(1118,1801508028924248122),(1119,1837536825943212090),(1120,1769982831532654650),(1121,756685010740740136),(1122,8634058124478226432072),(1127,981901280825409620),(1129,1134987379439861884),(1130,80273342496880),(1131,963850593599782998),(1132,1024107),(1133,981897982155882520),(1134,1008886589873487968),(1135,810728206269186100),(1137,900803498021822473),(1140,8560329680133324923046),(1143,16980435103),(1144,64987179224159199817810068),(1154,139102985756733),(1158,548888),(1159,4665489063924366747346849066451097),(1167,139100368863256),(1171,15906668685),(1175,9335079442970702160040),(1176,3984965149811403989012),(1186,1556591),(1190,139104798605500),(1197,40877614981342249843050358738004549668),(1200,68009493773195773224362132),(1201,8523364151435908554902),(1202,4543789653634645920312620712378516),(1203,3984965149812410720297),(1204,1067469673342738564),(1205,5839020087),(1206,9076870059187202670742),(1207,128655679791285),(1208,252563344724350999821138575364),(1209,70126220951332925597876358),(1210,9076843046387410583591),(1211,65289853477490068022427795),(1212,1013428127148531847),(1216,3837377668281373466665),(1228,2150098844208105591415719610859524),(1236,18740564061042717273497641),(1239,8449599696438547783828),(1240,2150098844208105591415721020260358),(1248,6789194545579405934629),(1251,1031427680908943508),(1252,604183654732200676539210301577),(1254,8560329705973257527462),(1256,8560329705973257527465),(1258,9335178535360200933549),(1260,1013428677307007121),(1261,5704802357),(1262,9335178535359596953804),(1264,9335079445721628975252),(1266,8449437547607555735699),(1270,15302459497),(1280,1040450275608019076),(1286,64987179224159200287596694),(1292,1008926177124515936),(1303,391835709247488007),(1305,7969822193993922060423),(1307,56631157776457),(1308,56631359103055),(1309,126456051867702),(1310,6936804533563372576901),(1311,6383316631413488566420),(1312,15705039020),(1313,382838957366747161),(1314,9002857884217955786900),(1315,1098977826827378841),(1316,118761685926086),(1317,70729097251986621515161753),(1318,391843406298685460),(1319,1949907),(1320,837758051981418645),(1321,34088551882774),(1322,391847256133115935),(1323,139104060408021),(1324,118761685926038),(1325,1013414382380974233),(1326,47833453879327),(1327,7969952822025367494789),(1328,270245118056046617),(1329,1134995625105686558),(1330,125906632220841),(1331,128655679651999),(1332,130618134431408136),(1333,495453140528439366),(1334,139104597278908),(1335,8302025742199402438809),(1336,88520954478622),(1337,16980345013),(1338,123709823844511),(1339,139102986346669),(1340,977365238222061640),(1341,7969804170244597121076),(1342,977365238222078024),(1343,7969961824273598365831),(1344,16779231391),(1345,118209782390943),(1346,828762948696793238),(1347,101715093667880),(1348,101708449775640),(1349,74357498236005668642955430),(1350,10404369007379187195922),(1351,7932955736791659724950),(1352,8523368657784919367830),(1353,101716972601368),(1354,73752777004220180550230217),(1355,8006598580850152505374),(1356,139104597409980),(1357,972895730502148231),(1358,725166411693146140),(1359,9113790554088039424148),(1360,128655344148649),(1361,8117540287063462060180),(1362,8006589573650897764380),(1363,30240126828564),(1364,139104663273524),(1365,689132664120836148),(1366,262470492037476332793191841836),(1367,9002970478057333629075),(1368,6936804533563641110676),(1369,139104999932085),(1370,101166882218137),(1371,990910129817165977),(1372,855785096552530070),(1373,123705729663118),(1374,1008923426667438233),(1375,70729171038966764644147350),(1376,468429891147554852),(1377,1139548159443640477),(1378,76473561155696537263022254),(1379,574473094970082794893888102536),(1380,1053947328648847525),(1381,125354526973976),(1382,139102986346653),(1383,571989054014914226403918659716),(1384,9334881264245931221140),(1385,7010591510958125162646),(1386,810736453881167924),(1387,963858841211764822),(1388,9261364524271848161428),(1389,1139534415078359193),(1390,69521019982603231002017926),(1391,1139534415481462938),(1392,139103322153148),(1393,1013428677374107801),(1394,8523301086745796616327),(1395,16912810024),(1396,7932928714643804045462),(1397,1139511872606937241),(1398,65289410566464070132859025),(1399,8560320698775009566884),(1400,16980558062),(1401,400220582430492951235215441899464352120836),(1402,3800484172986658922532),(1403,623995532908949338447685451972),(1404,76171071437359852419358856),(1405,1139539361270243502),(1406,32989040255012),(1407,13422633001),(1408,1139531116677685405),(1409,9002839869819446263869),(1410,34088551882790),(1411,3837377660034230853670),(1412,4169419053361002782758),(1413,20771337597365468860754538394114605085),(1414,76473634987712128990462130),(1415,50583239565341),(1416,53332018634781),(1417,855787294636105881),(1418,16845750444),(1419,1053943479686914205),(1420,55531511914569),(1421,810733700538114069),(1422,855787295642738845),(1423,3726571104149598183449),(1424,184665178586136593),(1425,8412616116498780954676),(1426,88520819679252),(1427,8412616117598292582454),(1428,118210990121095),(1429,8634116660276118233255),(1430,382836208453320729),(1431,8449437548707872874653),(1432,4058752127206357917734),(1433,3837251568591855493145),(1434,128655545508014),(1435,7379400237759766667285),(1436,382835108740366361),(1437,9297717489193711812632),(1438,262473514684107295087332081684),(1439,756683907134595081),(1440,9335097462319832473764),(1441,3800308532600386084889),(1442,47833453879321),(1443,32989308690468),(1444,65289410611503914898604180),(1445,579421832443704357600170639412),(1446,7010609525906457485457),(1447,139104731644094),(1448,6715326459403781218327),(1449,8560320698775009263749),(1450,604181237950603217833564741682),(1451,66499000599473590939918484),(1452,9999974485),(1453,1108009217821417622),(1454,113260906021007),(1455,1139539360867418265),(1456,9002984003701568995476),(1457,1031441426146336915),(1458,4169292949822187552793),(1459,8633932011592488321169),(1460,40878466961410820634091620507504132230),(1461,9335106469516268708000),(1462,1053945679247048849),(1463,1053943480022458513),(1464,68725181227028),(1465,8523413684433733386406),(1466,8818399452328711422096),(1467,8634089637579580481686),(1468,1040451924943102153),(1469,972895730301067411),(1470,55531042054164),(1471,8633936515192115691668),(1472,16779231415),(1473,16778977463),(1474,463926291520200745),(1475,103915996954748),(1476,128655545450653),(1477,76473192193773673628631200),(1478,8634089637579110858909),(1479,8486403092793753395252),(1480,8781695141208258961583),(1481,8633904989444632739997),(1482,896324638145159302),(1483,168797668211076184868447184044558125268996),(1484,8302025743848334500000),(1485,9335065929974206242976),(1486,8412525992278625779732),(1487,7969822190145161576581),(1488,9076626847213796319392),(1489,9261364504478491115668),(1490,9334899279194195927108),(1491,8449599694789079015572),(1492,76473561092628550025388180),(1493,122407650373614628820762655),(1494,1067456478129266848),(1495,7010609519308850856080),(1496,101167352135846),(1497,8301971677009279041672),(1498,10201571352),(1499,963880278937100359),(1500,56630687899670),(1501,1013428677709660317),(1502,968391031027835033),(1503,88521222914078),(1504,1071983718196297894),(1505,1022420481855627428),(1506,1044962122311188646),(1507,8744770119615701950624),(1508,887266306565939208),(1509,604184865318294815096062640276),(1510,1126035159524974767),(1511,128655142658201),(1512,123709823844505),(1513,73752924623199418436657316),(1514,15301681193),(1515,819742001116930071),(1516,128655679742124),(1517,8449437547608159715461),(1518,9076874545743393079471),(1519,57430765657760714324099207),(1520,495453140528439334),(1521,8523251547150365401238),(1522,828762948495474838),(1523,8633904989444968382614),(1524,56631627399206),(1525,463926292795432998),(1526,1139531664621674661),(1527,1013428127148458119),(1528,7859218307238809895077),(1529,73753035317191154398240964),(1530,1134986279256465449),(1531,8634089637579110842527),(1532,954848893111279751),(1533,5839020054),(1534,118209849327775),(1535,12080619572),(1536,139103925936302),(1537,68725181423645),(1538,7859141737249454235781),(1539,4564086918821627727067571132104852),(1540,73752444949314401467441285),(1541,1012666387970130053185056866310),(1542,16779231295),(1543,135248185057302),(1544,9334876759545986842757),(1545,9297978755151536250903),(1546,9261364533069014925476),(1547,1108014162871943327),(1548,9298185943824139460677),(1549,125355601207437),(1550,125356406022196),(1551,125356540239926),(1552,138553766936681),(1553,125358553505876),(1554,15435898981),(1555,101166882349216),(1556,8633923004393367797905),(1557,828762948562706592),(1558,9335106467317245468817),(1559,9003002017000365129797),(1560,806178421851021337),(1561,7047444454062500708488),(1562,9002857885867424759941),(1563,4624934140076169162931527503552660),(1564,3726656680789190877209),(1565,130307430523045),(1566,9335165015761937170613),(1567,2150190453584585897409895756611588),(1568,16980558014),(1569,76472970796818191319736488),(1570,128655344148625),(1571,328785314934104086),(1572,68010194826039464366940310),(1573,4787193416905161025758436180418590),(1574,17614360195766137003243353391516139524),(1575,1139539363686178969),(1576,7932901679850289528979),(1578,50583239368729),(1579,34088551628819),(1580,34088551653395),(1581,9999917124),(1582,53332421550148),(1583,16980304062),(1584,8117535783463230546077),(1585,12818235422),(1586,1098981675453816996),(1587,549499084701474866),(1588,860271097550381080),(1589,1139544860908814523),(1590,16980304031),(1591,887303695062114436),(1592,279253417023758361),(1593,9002984002601856114836),(1594,65289669037080275546341511),(1595,9335178535360200810684),(1596,972895731106570441),(1597,9335025395928628043977),(1598,14942159953224739758086),(1599,3726625152843020312601),(1600,247725470047715335),(1601,46857761528237877659098425386554589207),(1602,123707676033183),(1604,1107989974220185750),(1605,279253416822431769),(1606,60480052568102),(1607,1432205708627492894),(1608,9003002018649834405909),(1609,990891985727356982),(1610,9335043411426850447508),(1611,299478394090342136844223004242387306528793),(1612,6174711875),(1613,103365905473693),(1614,1139545961359925420),(1615,3984965149810598518789),(1616,127008023158985),(1617,13429788193594314162225),(1618,25390246441303524251942918),(1619,1098981675453816980),(1620,1108003720128962710),(1621,16980041887),(1622,9334872255941459755036),(1623,8412683671043752402969),(1624,58830852235300),(1625,3837386676580274069545),(1626,9298127387684947132540),(1628,30239858483222),(1629,56631627014151),(1630,55531511914573),(1631,454892702778163205),(1632,468430992873758767),(1633,9335151479123860553876),(1634,382828510462550021),(1635,59380540940324),(1636,6789217066326187737212),(1637,2515281263158786803703400460992540),(1638,103915996545052),(1639,139100503318676),(1640,99515869560886),(1641,247715573772001288),(1642,141574414324461043250913283661286479020036),(1643,105007051849766),(1644,70730204196258027646017668),(1645,1432212305697161246),(1646,486445941273698372),(1647,83069744549394728829604359559300392495053092516052996),(1648,8449622216635707965641),(1649,16980476085),(1651,468429892825489444),(1652,1139531664151838868),(1653,307042983687456031321362907180),(1654,120958426775659),(1655,486445941139210291),(1656,9500875786090858470990399611101419866932400668676),(1657,1801498678444589074),(1658,83015275585544),(1659,14027448510),(1660,990891434361176217),(1661,9003002018100078477460),(1662,3837283095438648746009),(1663,108312969494662),(1664,67077122334770),(1665,3837107435808439205893),(1666,968378385771700374),(1667,76170185763930494244798588),(1668,828762948696727687),(1669,15053034108739421585474),(1670,1108004270018814102),(1671,68915708360406499033088028),(1672,1135044561560633374),(1673,58830852235332),(1674,247725469846462489),(1675,1139544860976062652),(1676,9002857885867424514099),(1677,981902380337037398),(1678,70729097251989369488892052),(1679,8412530502476195242009),(1680,7969961829224622252167),(1681,36875705900513244815269909),(1682,4612154448320146055213),(1683,3837377671030823256069),(1684,468430992873914404),(1685,117110270763165),(1686,3837386668332527419400),(1687,604183655912936430039030988932),(1688,119860593524848),(1689,959376134184804486),(1690,968391031363379333),(1691,8560262140434175893637),(1692,73752444949314404689027219),(1693,137455464136910),(1694,139103657713870),(1695,65289669010057028514799751),(1696,972895730502393991),(1697,9002857887516893552804),(1698,7895918079571503816727),(1699,68725181227033),(1700,972895730300821639),(1701,1108004270019067975),(1702,1067478469435760772),(1703,8560081976655523119113),(1704,7674638256168252850309),(1705,9076626847213796319401),(1706,15453999626671632325746908029262159878),(1707,1013428677307343008),(1708,65289410679069454651039877),(1709,11275313192),(1710,1139541563313414316),(1712,3837377677628094857224),(1714,70730204155725628784558120),(1716,125355600715816),(1717,65288783476248604302254213),(1718,7785431306752970793092),(1720,51682885427231),(1721,7969822190145161560199),(1722,247610980104290664207699984388),(1723,604183654732200676539210301572),(1724,8449455565305607004329),(1725,7010591507109700173981),(1726,92366023761960),(1727,722988418703555085364703068164),(1728,9076770979996407218326),(1730,123314344747336099095494722),(1731,609136019573626447386241253544),(1732,1040450275608510671),(1734,128655209783453),(1735,1053943480156831916),(1736,990891435099127848),(1737,138549740314664),(1738,1013430876867518665),(1739,9003024538847128756372),(1740,8449437547608159789189),(1741,508966138433806372),(1742,1013430876934627529),(1743,52232909922324),(1744,544758000333941088814342766726),(1745,9003002018649834406021),(1746,8449581680390569533588),(1747,73751743860435318383739014),(1748,238708374383042582),(1749,66498779337637093843378310),(1750,76468284715774289694335017),(1751,1139548160047939741),(1752,71637267518359673010102420),(1753,1013428677172789405),(1754,855780147206545558),(1755,123709823778973),(1756,1108004270019068039),(1757,8302025724603659403412),(1758,76472970796818189708927124),(1759,968373436022988947),(1760,9003002018649833898131),(1761,8117540287063193264261),(1762,46733808017433),(1763,9076838533990616129671),(1765,74357424381469331744735432),(1766,139104060407965),(1767,4990047236500344320192460119933062),(1768,47833252552735),(1769,1044962122311262409),(1770,328780366661992465),(1771,534838459649385091711076327509),(1772,1139528917520589001),(1773,139102919237789),(1774,855787295441420441),(1775,59380540940355),(1776,139101979844796),(1777,9003056070092773687460),(1778,463918595274121235),(1779,1139534412930818196),(1780,1108005919353659542),(1781,40136671043592),(1782,3837386693623106936873),(1784,118761685434515),(1785,16980304055),(1786,8523368657784919343254),(1787,70126220762173494038659208),(1788,65289410679057909309161607),(1789,65289410679070554162667655),(1790,1648379043718479911),(1791,101167352037526),(1792,1139534415213011140),(1793,139104060448981),(1794,8301994201055266766984),(1795,8449437548707872800916),(1796,807168341448865030987638505513),(1797,139104731250799),(1798,810740302977540228),(1801,33539064520742),(1802,8523251547150365376678),(1803,1071984270166999238),(1804,3837386668333064380454),(1805,17282053276050488806794382342292029444),(1806,1040457421293019305),(1807,15089819494550180372486),(1808,8634089656273023344775),(1809,15435898953),(1810,51682885427225),(1811,76473782561669116780339374),(1812,9335047858390890127381),(1813,238707824627228694),(1814,120411020517574),(1815,4058752127208774099017),(1816,4058752127208975425609),(1817,14905428604010761609222),(1818,16040902799),(1819,9261373511677880164512),(1820,47832447205383),(1821,12027736547755672788998),(1822,391843405828882440),(1824,8301994201055266668677),(1825,3837377684775725768740),(1826,9335151503865019818162),(1828,8412422446875625267300),(1829,207996898847158476719700115462),(1831,529893651406141811864989008023),(1832,262472306053458110236139733022),(1833,120410953269398),(1834,563005484866117705),(1835,67793163348704680587185952576523223044),(1836,170158797759864815615706548080821821030404),(1837,47832447107091),(1838,1648378493358686247),(1839,163423802254450952530827460612),(1840,468422195304538120),(1841,10773348927599706152964),(1842,65289927187903518518485139),(1843,72240106916522971331068040),(1844,16912449633),(1845,118211594469526),(1846,2064481),(1847,15033409632),(1848,16913268832),(1849,1013424279126278301),(1850,824251651682721942),(1851,1013430876330598560),(1852,127005875388585),(1853,32644834507272614469509145),(1854,579412159819464158475669586053),(1855,118761685328007),(1856,153825244228829027910474014717492913881124),(1857,9335065929974877429893),(1858,9335178535359059951789),(1859,262463237744553761983627837444),(1860,7383104138712711144528213442920489),(1861,247607956756593339174915981316),(1862,262470492037476332790507159556),(1863,855740560827670569),(1864,10201341976),(1865,118761685704851),(1866,454892702778335252),(1867,4058752127205888016406),(1868,4058752127205888040982),(1869,16980492503),(1870,8560118009301034123397),(1871,711654505246302225),(1872,7822122094977765023765),(1873,954848886466486293),(1874,116010960257179),(1875,130304879992992),(1876,7969898762884168753285),(1877,2028486098790218399601680219283477),(1878,391830761847857172),(1879,163423802254450953630540414980),(1880,119687567288493311217205314),(1881,990909029500002437),(1882,66498890031625530464845957),(1883,8117526774614708363397),(1884,391847256133091353),(1885,391847256133115929),(1886,2150187984958800258232302042628102),(1887,7969822190145161552008),(1888,463904850171043881),(1889,81915763957782),(1890,139625333820366856),(1891,382835107062530056),(1894,8301994210403196018821),(1895,9076653869361651949734),(1896,31133566525269388095316006),(1897,468429893160902701),(1898,16779165911),(1900,9076901570639759335590),(1901,3837161484502867968005),(1902,1319612968828518444),(1903,1949759),(1905,1112492474403037348),(1906,3837251556495415607321),(1907,69823768090473733498855577),(1908,454910296507981849),(1909,8302025743299115614368),(1911,3837377684775725506565),(1912,3837283095438514528281),(1913,17613609726801645310645872814238875652),(1914,15089828501747556081668),(1915,137454927143102),(1916,824255500174753951),(1917,391843405828792327),(1918,68010194884602202508427409),(1919,828761848245551165),(1920,8523251546600273920150),(1921,139104060448925),(1922,28412966728615186464415748),(1923,3837377657284981858309),(1924,52232641437718),(1925,2028468767024873448570838644211716),(1926,123616465476724470424158212),(1927,67792777968065419576748815993490915332),(1928,8275530161273384643181894043050025),(1929,53882311630898),(1930,33249297426095923599286281),(1932,1012661248707172562111654150148),(1933,105181121531399714988720156),(1934,139095737548830),(1935,815237304527798300),(1936,555361594152593699966346006912925086269446),(1937,1139544861244358813),(1938,1393940871581444104355520597332455419044478980),(1939,1010191112317746775529590734914),(1940,140213118500505720982149428001397092171780),(1941,257522056758420671598789074964),(1948,100617462104230),(1949,727940178934492589958258294790),(1951,3837242545447534395399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1970121,get4 s1970121 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1970121 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b2348c15d07d9 0x6840cf806b0462 0x18cc4d08b230d22 0x3cac35285c90b96) (w 0x312c5844691886e 0x54c0ae873d06ee 0x202442f819f1196 0x109476981f31e32)) (q (w 0x2e5c1c88397072a 0x1ccc3538b390772 0x1a4473d82850e46 0x15742528633145e) (w 0x10dc79585c90b96 0x5746248948894b 0x1ac436469182a6 0x265413486910342))) (q (q (w 0x8a449589a11646 0x1a9479584a516e2 0x17242e58633086e 0x2172114c19b0332) (w 0x114c45c44379012 0x1a465ff89ac894b 0x2c6c08286a5094a 0x2ba436c11d1342)) (q (w 0x184c2d385b1001e 0x1a4c1a087410f7a 0x1e643ef86950416 0x9a432f8f0308a6) (w 0x4c5a54873862e 0x21cc34848b1801e 0x178c0828b1b1346 0x26840cb886d0b86)))) (q (q (q (w 0x8a60cc8229023a 0x11c45b886cd1255 0x26544a4899b192e 0x33141088e3d1342) (w 0x12e42e486330336 0xbbc1b981a102a6 0x66408d85cb004a 0x3cea436c22900ca)) (q (w 0x215c2c3884d0dae 0xbac1778347155a 0x11c47808a269173 0x1c944df89590dae) (w 0x1dd41ca831f1172 0x21b459c83b90722 0x179417582ef055e 0x8442ae802502a6))) (q (q (w 0x172c6cf8e3d0342 0x46c0328cc50b92 0x66c11480050002 0x66e3fc89aa800b) (w 0x21d41ca8ed30871 0x20243538b390772 0x5642608e7b050a 0x179c25385e902c2)) (q (w 0x172431e85cb1622 0x1a0c0d24229823a 0x172c31d822904ba 0x129c0cd811d0b92) (w 0x17a42f3815902c2 0x126c65584028453 0x21b623c825108a6 0x2c6c43687f51359))))) (q (q (q (q (w 0x265c4d389490d02 0x6640cb82290ce6 0x21b44ac4875800a 0x1a0431e8a31127e) (w 0x2c444ed811d0b92 0x14114867310ea 0x1a4a002c1970332 0x38846b242298c26)) (q (w 0x9a473b86950b56 0x1f044c98b711252 0x1ea423987eb1882 0x205c25b897d1306) (w 0x18cc2e5898f12fe 0x6644bd811d0b92 0x21b618b80051312 0x184c2d5852915ed))) (q (q (w 0x1a4c34a877b0f16 0x11c43d48cab0fd6 0x5744be894704be 0x21b459e898b02c6) (w 0x25fc2f185c31312 0x172c2598633131e 0x144bd811d0b92 0x66618b81970332)) (q (w 0x664294c7f91321 0x3fc4914199800a 0x3fe48489171202 0x21b6710800f1695) (w 0x21d64858cab1205 0x1dda45cc35717c1 0x115461b497f8f8e 0x242448f89229697)))) (q (q (q (w 0x4ac03f88d29893 0x183475481b70376 0xff4137892f1832 0x312c4978a1c9897) (w 0x1a942f4815307fa 0x321e3068bd098a7 0x314c64bc9a11646 0x314e35281991892)) (q (w 0x240c65bc4790d99 0x24043a6890b1ae2 0x33164888909122e 0x339609b844b186d) (w 0x2a943494d5f87fa 0x33926b1c26f1abe 0xff46b1893904c2 0x358e306869299cb))) (q (q (w 0x2dc46628ce5192d 0x17a40a9819918a6 0x12dc35285c90c66 0x1b443bb4c978b96) (w 0x20fc4278af29acb 0x8a26b3c869113a 0x8a623c825f0d9a 0x35c45b889031202)) (q (w 0x1d34539890b1246 0x178c2e18909122e 0x172431985e902a6 0x4dc1fa8ad09adf) (w 0x1ddc1ea8d7e95a3 0x20fc42a8af29b07 0x359a6c5c69f0aa6 0x3b46c587770c3a)))))) (q (q (q (q (q (w 0x18746c14d6799aa 0x154a6c1c553108e 0x302e17586d31816 0xadc6ba802505d5) (w 0x3a326e4c25d09ce 0x2bb26f7c4b909ca 0x20246c14e0f8c1a 0x97425c8def08b6)) (q (w 0x157402381671b92 0x38463a68c929b07 0x38444ca83f91bfd 0x2cec53983ec9c23) (w 0x1ff4723c1651c7f 0xbac0128e63107e 0x3936023890d05da 0xabc7268e4704b9))) (q (q (w 0x18cc0a9890d1c22 0x1282723c0470aba 0x2ad44af4e4d889a 0x39ee1fe826f1c9a) (w 0x39ec764ca731439 0x2684643899a9d97 0x9417783731d96 0x59c6c1825d1aea)) (q (w 0x18cc4868e471ae2 0x17a42f380470aba 0x33e42258d1c990f 0xff478f8261026e) (w 0xfe45bb4cf9862e 0x33e44d089951256 0x25bc24f4b77862e 0xc5c1fe826f0942)))) (q (q (q (w 0x1c4c3508bc492df 0x25bc4f58a1519f3 0x33962f384e319ca 0x24ac4a48cb71335) (w 0xabc65bcce51342 0x9417782eb06e6 0x59c6c18dc91aea 0x54c4868b771ae2)) (q (w 0x179c023855d0c66 0x2dda723c1990bd2 0x2dc4723825d02ce 0x6644868d6f190e) (w 0x172c2ae863302a6 0x17a42f380470b92 0x1efc5644c87992e 0x2acc72683c50936))) (q (q (w 0x24fc5b88a31089a 0xe4413783fd148e 0x269c51087770f42 0x1ca4393891d142e) (w 0x18cc0cc8c97190e 0x2ab2564c3170b92 0x1dda643c4eb0566 0x360c6b34c978816)) (q (w 0x28dc25c84e50a22 0x28a26b3c0470aba 0x33e651189f319f2 0x250c6afc2611abd) (w 0x310e66683fd1886 0xfa61fc847307d1 0x31243fc8c431355 0x18f431981990d4a))))) (q (q (q (q (w 0xe7c5234d6f8c7e 0x23926c1cf1f1926 0x1284069826104d6 0x161417783730d06) (w 0x3af4012801f0afa 0x59c6e4825d1aea 0xff462187a11b06 0x54c0cc890d199a)) (q (w 0x179c023855d0c66 0x18fc31e86350bd2 0x360e3dd8dae81a7 0x34c4d689a31256) (w 0x24346b78d671892 0x18cc2f385e90332 0xbaa069c63f0c7a 0xf5413e8cb104ba))) (q (q (w 0xe4407689bf0796 0x1e74568813708b2 0x269c518893f0eee 0x34c3948727123a) (w 0x11c564863d0c7e 0x17242e585e70aba 0x34e0cc890d0bd2 0x1baa22ccc431891)) (q (w 0x5ec00b4ac985ae 0x18e43218e8c9887 0x6c6814d678242 0x6c01082ee9a07) (w 0x248c1fa89c49adf 0x1ca439387769b5f 0x3b5e30689f49c8f 0x26e2770c4b50a89)))) (q (q (q (w 0x3bb6667890b1bce 0x39321bac37510b5 0x2372780c3fd04de 0x6cc14f860f00fe) (w 0x255412b8a4b036e 0xf1c1d183c31e02 0xc5c3ce844d07fa 0x9fc18f83b89497)) (q (w 0x3c5e19082ee9e03 0x1ad44c0832b0871 0x8c25b8cd49e33 0x24ac1688d6e9e57) (w 0x3cac2e38d671e0a 0x1744cd84e509ce 0xfe40db81b30c1a 0x11c0a9890d132a))) (q (q (w 0x4144d389090bce 0x22c2168c5e901ce 0x18345cd8d570c9a 0x1f143528b2318a6) (w 0x6644d0890915aa 0xcac39e48b1862e 0x3cb614289310772 0x6d41fc860d164d)) (q (w 0x2602593c26f0366 0x9d62e3896704ea 0x1444797c4e71e75 0x3cce06b80749e63) (w 0x243418f832905de 0x3cd625b8dac8653 0x1742888ed70375 0xf941b982af05da))))))) (q (q (q (q (q (q (w 0x298c1fc8471092e 0x3b5e49189c512be 0x27d279bc6390871 0x6cc306805d1e5e) (w 0x271413783f9036e 0x3cea797ca1d1246 0xbac42d8c87109e 0x28e451b8886990f)) (q (w 0xbb41a9876e9e7b 0x217c3fd835386ee 0x18dc3bb873f072a 0x37bc287889f0c3a) (w 0x9fc12e8d7509ce 0x232c404855d050a 0x87a7a0c45b11c2 0xd441a781f303da))) (q (q (w 0x1da4584885f0872 0x35d44988f2d1da6 0x3cc43ba83950fa2 0x21347a083b70772) (w 0x200440488cb10e2 0x2434414845b1006 0x11c2e485cb0aba 0x255a0f9c5e90bce)) (q (w 0x29b2584c9bb1956 0x3d0e5848f418f32 0x1f447a18ed71439 0xedc1da8285084a) (w 0x18cc0a9839702ca 0x321c4378f369daf 0x1f447808347100e 0xee417582ef072a)))) (q (q (q (w 0x7cc141801d076e 0x3b5c023855d121a 0x17a42e485cb0bce 0x1ea41c883e883e7) (w 0x7cc48e89bf1c8e 0xfa20f9c5e902a6 0x13942624ed78f52 0x22ac45788691112)) (q (w 0x227a444c55d0c8e 0x22be27284e71132 0x221c44284eb0d3d 0x1f2c3bb88af098a) (w 0x1ee279bc55d1112 0x1ee627288af1132 0x7ce0cc81f301a5 0x14743ab82e70edd))) (q (q (w 0x22fc2b185590616 0x1f1c30e87fb0c8e 0x13942738eab0eee 0x238446888b30246) (w 0x227a7a1c3af0b8a 0x1f1c72b877709d6 0x392449d47c78c82 0x1ea41f74e499232)) (q (w 0x3d1e229892c9e8b 0x1f7c7a387a90fd5 0x9bc34c4f498f76 0x3d263cc8f489e97) (w 0x6da7a6c3f9036d 0x27d413783f90c1a 0x3d3e50e89c51246 0x1b5617086d50edd))))) (q (q (q (q (w 0x2f626aec3171ab9 0xcfc7a48bd9862e 0x1eec3ef87db1e8e 0x1fec7248f4f0f32) (w 0x4141d78f430f8e 0x49408888090246 0x18cc4868e1f11c2 0xdec1bb885a9e93)) (q (w 0x3d4e2b1873e9ea3 0xb0c72e83050ede 0x3d563fd8f5105d2 0x3d5e32086371139) (w 0xe547accc970765 0x3cec2898f571eaa 0x200c27284e71d56 0x387c47088d11196))) (q (q (w 0x4440928801109a 0x3d565ec8f448a27 0x1f6c1578f47067e 0x1e643dd82e90fbe) (w 0x1fec7248f4f1ea2 0xba41578cf89eb7 0xdd61bc83749ebb 0x13ac79d80751eba)) (q (w 0x3d6c32087f31cae 0x138c0918391072a 0x213470f88e11006 0x18cc08881251002) (w 0x4144868f490a26 0x39247a08f4e9caf 0xecc3e384250ff6 0x4147a485131cae)))) (q (q (q (w 0x49408888090246 0x18cc4868e1f11c2 0x26fc5e7893e8a27 0x3cba72bc317123a) (w 0x1ccc3e984250fc2 0x144c14286b51302 0x41431985c51cae 0x200442681530246)) (q (w 0x24340888125008e 0x1cfc1a9885a8a27 0x1ddc3d987b70ff6 0x143c75584b5113a) (w 0xebc13f84e50a22 0x270c1fc81b29e93 0xbb4118805d1242 0x1b641ab834d19be))) (q (q (w 0x1ed43b8885b187e 0x20a40a987fb0faa 0x157c29c8e571006 0x171c6ba853712e2) (w 0x179c48685e9008e 0x216c3a9876e869b 0x35747a34cdf9ea2 0x3a163dd87df1d0a)) (q (w 0x3d6e4dc865f1259 0x1e6474281411aba 0x1ea45ec8c409d0b 0x1e643ef8f471ebb) (w 0x3d747ad4f5f8f76 0x1a6c36587431ebe 0x1e64742874f0db2 0x1fcc7248f4f0daa)))))) (q (q (q (q (q (w 0x155c2af8971069a 0x3d246ba85370aaa 0x41413e827f0762 0x494088880302a6) (w 0x11c70f88e11196 0x144c2e384b3121a 0x48c72b85e90bce 0x24645e7893a8dab)) (q (w 0x30fa7adc3171376 0x25c472b834d0852 0x11c2e38d750a6e 0x1fec2f3890d0bd2) (w 0x3d74217832c9ebb 0x35d42b0855f05d2 0x11c400884d1e62 0x171c48685e90bce))) (q (q (w 0xdd403a432d8ff6 0xd347ae842905d6 0x21347988e571006 0x11c2e3890d1002) (w 0xcb43fd85e70bd2 0x119412780b6869b 0xc1c18283790392 0x21ec414832d069a)) (q (w 0x200c41d8831103e 0x3cc46ba85390a6e 0x179c0238801109a 0x2de48685c70bd2) (w 0x1d41ca8c0b1eb1 0x1d3c3b7837d1ea2 0x2dc3f98f4f1d0a 0x15542ab855f1eb6)))) (q (q (q (w 0x41436a8f311aea 0x387c470880302a6 0x4940238801109a 0x144c2e3890d0222) (w 0x48c72b85e90bce 0x242c59389b8816f 0x54c239895a849f 0x2482196c7a90bd2)) (q (w 0x8c4239849b07f2 0x28442d835101ae 0x331c71d842f1036 0xcb421287cf0852) (w 0xba402e8075049e 0x494088880305de 0x1a940918e57112e 0x2dc25b84bd050a))) (q (q (w 0x4140a985130b8e 0x11c70f88e10ff6 0x66448685e90bce 0x1d4175434d83e6) (w 0x200c42d8375068e 0x10a45a34379921a 0x1fec1a68d2506f2 0x387c4708111024a)) (q (w 0x48c72b890d008e 0x171c05b84b7050a 0x7cc2f485e70a26 0x3404161434d8332) (w 0xb0a36ac30b0816 0x10e4182832b1b36 0x93c19683ad0daa 0x48c17782e900ba))))) (q (q (q (q (w 0x2004426880310e2 0x44409285e7008e 0x171c14286a5121a 0x7cc08285e902a6) (w 0x1d479d424f8332 0x1da41be8d9b065b 0x12dc1a687f3049e 0x144c2e380b7050a)) (q (w 0x179c0238801109a 0x243409281110bd2 0x87a05bc1f30332 0x7c40f58d670b0a) (w 0xf941fc890883d7 0xabc4e18bd90e9a 0x14dc4b887550db2 0x1dc43d98b0b1aea))) (q (q (w 0x238446887fb0faa 0x93e2e3890d08b6 0xd3627385111e55 0x25c445f8d650edd) (w 0x35d429b85390aae 0x171c12787f3069a 0xc9c42e846503d6 0xc6c18383050646)) (q (w 0x211c67982911cc6 0x200c404800910f6 0x84757882908b6 0x11c0738153121a) (w 0x1fea0f5c5e90bce 0x215442788e11eae 0x139c28e8f3b0eda 0x384407f43ad89ca)))) (q (q (q (w 0xeb45bb8cc488cb 0x3c1472b801b1ade 0x179c0238153121a 0x171431981eb0bd2) (w 0x268456a82d0875b 0x213479782d19dda 0x48432288011892 0x54c082890d075a)) (q (w 0x17a42f3804701ce 0xb4462443ad83d6 0xd3408281531e9e 0x243402383ad0b8e) (w 0x144e2f480e70bce 0x7ec219842b10b5 0xacc11a80d7042a 0x200c17782e900ea))) (q (q (w 0x10ac3ea4215921a 0x10cc12742b38f6a 0x2434401885b0636 0xde2127c2b30fe6) (w 0x854159824f060a 0x157c2b089710a26 0x35d467985370aae 0xd3475788290012)) (q (w 0x7ac1d685c70046 0x11c0738153121a 0x3d3a0f5c5e90bce 0x359c62484e505a2) (w 0x4144868eaf0c8a 0x179c02380e702a6 0x7ac2e28d130bd2 0x1f341578464842b)))))))) (q (q (q (q (q (q (q (w 0x6c0108c9f05d6 0x54c31982150242 0x22c210ac1eb0bd2 0x7cc08281991dda) (w 0x2dc0f582150b8e 0x26aa127c19903e6 0x93c7a787f319a2 0x54c0f582151632)) (q (w 0x7cc08281990bd2 0x14dc78d40b7816e 0xd3c1a8821e83d7 0xd2c1a4821e83e7) (w 0xbb20f9c1f305d2 0xde417442159e66 0x7aa127c90d187e 0x37b44c089710fa6))) (q (q (w 0x49409185c512ce 0x852168ce1f1166 0x8d410f4215921a 0x2f8403a835706b2) (w 0x70c4b88c3f05da 0x2434401885b0a7a 0xd2e3db8776846b 0x139c2a288550585)) (q (w 0x227c789435189ca 0x172c142855d1bde 0xe4c7238aa70b92 0xb8c28e435989ce) (w 0xac442d43ad960a 0x15746ba446585d2 0x3c2a289c5c90b96 0x25c436ac53703d6)))) (q (q (q (w 0x21561428f428f9f 0x187442ec40b117d 0x384c3d2897492b7 0x36b478c87211456) (w 0x1ddc34d8eab0d4a 0x3d5c42a83b312b6 0x138c0cc890d0b8a 0x143443883931c8e)) (q (w 0x1c8609184e709ca 0xac418f840b10b5 0xbac17783b30eee 0x2c642888f49113e) (w 0x139c1ac87210b8e 0x202440183931c8e 0x243422d88e11196 0xa1428947218332))) (q (q (w 0x9bc34a4855954e 0x2c9e6008f4092eb 0x28725a3c3171246 0xc5c5a38975164e) (w 0xbc66f83450b2e 0x114c24d4b27921a 0x248c480840304d2 0x360c49c497592ea)) (q (w 0x1dbc2cb8975143a 0x2c9c20787770da2 0xe4c72383ab079e 0x3b0422f827f050a) (w 0x2a9422989f48da3 0x9bc0da849d0c1a 0x100c58b890292eb 0x1a4a58bc3171202))))) (q (q (q (q (w 0x9bc4ba849f0362 0x95c229849c964f 0x2f864aa8a1d1272 0xdcc58b8c0b964e) (w 0x3b0422f8f530da2 0x1fec0f58e4912e2 0xeac1e786330f8e 0x202440183931c8e)) (q (w 0x116c47088cb1166 0x1c8442a8123020a 0x9fc1428199121a 0x1e643ec86ca8da3) (w 0x27d45768bf48f8f 0x6c460587c71826 0x9bc4ba849d093e 0x1a6c1b98b1717c2))) (q (q (w 0x103c05c8777042a 0x1fec7248cdf0616 0x116c4708e4702a6 0x200c41d8249103e) (w 0xba0d8c45f121a 0x1dc43da86d906ae 0xadc76081b10faa 0x155c2af856112e2)) (q (w 0x171c2598d750a6e 0xa1413f83b10da2 0x5ac0a983cf04fa 0x4141c98e470756) (w 0x5b439088550246 0x6c60cc890d02ce 0x1b467098f5105d1 0x1fec36882b70f9d)))) (q (q (q (w 0x116c47088b31006 0x1ddc127889e8da3 0x1b443e48429085e 0x243440483931c8e) (w 0x257c6de89248da3 0x1f2624e84790f8f 0x1f3e4af865f1249 0x11e44aa47d988f2)) (q (w 0x29c424e87c90fb2 0x1a9c3b78373162e 0x1fec21c840b0eee 0x11923e4c6a5084a) (w 0x1f24214846586f2 0x38ec2c185850652 0xb4457a85c712e2 0x9240d883b30da2))) (q (q (w 0x1c8442a81050246 0x225c470883b10e2 0x664486845b1006 0x5b40b58167079e) (w 0x6c61c98e470756 0xb460928283154d 0x22fc2ac840f0759 0x22cc2e2861d0c8e)) (q (w 0xd2417643ad8246 0x1edc01782b1160a 0x171c28884b50a8a 0x13941c9827f075a) (w 0xc7c28882ee875b 0x102c4ad84390b8e 0x48c1c983ad0766 0x1ecc77085c6875b)))))) (q (q (q (q (q (w 0x3aac3bb83ad1eae 0x139443883931c8e 0x116c45986d4875b 0xd561aa80b88c3b) (w 0xde618f8e1306f1 0x6c2368c34910b5 0x1dbc3fd41b185a2 0x359c2e3850f0dab)) (q (w 0xc1418483270eae 0x238446882911cc6 0x2024272884708b6 0x1c86273816d02ce) (w 0xf542e38e471acd 0x1f6617782e90a22 0x247450b8e7b134d 0x1ddc3db854490ab))) (q (q (w 0x216c2e38399096a 0x1fec1bb88551ace 0x116c470880302d6 0xdcc2738809113e) (w 0x3c1427287210fb2 0x5b42f381b101a6 0x243405b85e902ce 0xdec3fd43778332)) (q (w 0x3c1439087d906ee 0x116c47081b101a6 0x59c0cc890d02da 0x2dc2f384e50bd2) (w 0x1ddc3d98b0a86ef 0x14446bf83d51c8e 0x227c1bb86450b8e 0x211c0d880d31e0a)))) (q (q (q (w 0x66448681671012 0x179c27385e902da 0x344c6b34377816e 0x13941bb84b71632) (w 0x3c140b68167121a 0x179c0d880d30332 0x1b521bbc0b70bd2 0x38ec29b85830e7e)) (q (w 0xa4417482b712e2 0x116c47088cb112e 0x5b40b38809108e 0x26843068b8e86f7) (w 0x31240d98dd707fa 0x35d42ab82150462 0x1b3c15b805d0b8e 0x25c467880b91ace))) (q (q (w 0x4142f3816b02a6 0x59c401881f1e0a 0x1b5648685e902da 0x1b542be85830edd) (w 0x238419383250ff6 0xc140b3816d08b6 0x17a42f3837b0612 0x22fc3bb4309921a)) (q (w 0xf544b8889f0a7a 0xc1c18482e9056e 0x202422d85e706f6 0x17a40b6890d02ce) (w 0xdee1be87fa8613 0x25244d287a51501 0x18cc6248ecb0dab 0x35d43bb85c70f62))))) (q (q (q (q (w 0xadc1ea8537113e 0xdec03a8d7f19e2 0x34c0b5830906e6 0x116c47085e70362) (w 0x24340b38809108e 0x2dc2f4816d0332 0x1d54396430986ee 0xa4419183050faa)) (q (w 0xadc03a837505d2 0x157c4b88cf10566 0x171c6ba85370a76 0x3c1418487f30c8a) (w 0x200c2f381b101a6 0x2024423845b11a2 0x5b40cc890d02ce 0xc161bb80b70bd2))) (q (q (w 0x1d4c42d83990695 0x189c14085450ff6 0x54434e82e90e4a 0x23844018971056e) (w 0x216a184c90d08b6 0xe641e983d506b6 0x248c70788fe8697 0xf4e0a98c1313ea)) (q (w 0x1f6c4a487791501 0x2682313c3d31566 0x1ec431387219d92 0x1aa42e387770c66) (w 0x243403a82ef0d5a 0x189e39981050bd2 0x7c60fb81f101ad 0x6cc1fe88b11359)))) (q (q (q (w 0x4140a981991892 0x17a42f381b101a6 0x7de02e80b70b8e 0x17a42f381b118a5) (w 0x14b446246a9816e 0x1a2c344864d0cb6 0x29c448b468b862e 0x7dc53186a90d16)) (q (w 0x12cc35682ef00ba 0xd2c31381f10b8e 0x16143fd876f0e6e 0x15ec29f857d0b06) (w 0x138c0b583cf0612 0x179c0d880d31e0a 0x5b422d88e11006 0x17a40b38199121a))) (q (q (w 0x7c61828377016e 0x23444b8875502a1 0x103c3bb41f788b6 0x22c21a5c3d90613) (w 0x193432d88db1496 0x6642f185c307a6 0x4140b58153079e 0x17a42f381b101a6)) (q (w 0x292c50e4627816e 0x1aa2345c9171342 0x34c082868b0c4e 0x54c0b585e70362) (w 0x178c0cc80b70bd2 0x23bc4d246278b86 0x9f467486a99292 0x189c2e386b50c66))))))) (q (q (q (q (q (q (w 0x25c42bd868b07a6 0x1fec3b3876902a2 0x170c0f8837306f6 0x5ac0a983cf0bc6) (w 0x179c0d880d3020a 0x24340b6845b11c2 0x2dc2f481670332 0x1f520f8c30506ee)) (q (w 0xba43d986ad1a46 0x179c4b882b71e52 0xac4159885a86f7 0xbbc17682810d5a) (w 0x26ac1fe81b287a7 0x174313c92114e2 0xdec29f83d387a6 0x200c082816b02a6))) (q (q (w 0x24342f4816d02ce 0x3c1432285c7038a 0x25c466081f686f7 0x1cfe64289028e5b) (w 0x29c44d583fd0941 0x1f6439f89168fb3 0xdfc54681fa8e7f 0x319a04fc24d013e)) (q (w 0xdd41cc82b30f6a 0x14fc39f8425013e 0xdcc692872d0a7a 0x19140e285c706f6) (w 0xddc18281f10fe6 0x6c40698f0502d6 0x20ec418881b0bce 0x5b40b3880310ce)))) (q (q (q (w 0x66448680b70bd2 0x7c667689a6813f 0x384c1ec840d03f5 0x1d406783750732) (w 0x15844b88cf1056e 0x200c2e28d750a6e 0x29c434a40cf921a 0x178c2e180ff0d16)) (q (w 0x4140b581530332 0x18cc6b783730242 0x34c04f80230b8e 0x2dc2f485e70362) (w 0x1ed42d28860860b 0x15144358777114e 0xc147ab86371136 0x139428e85970ab2))) (q (q (w 0x171c6b78199121a 0x391c15b82b10046 0x8400d82eb07aa 0x179c0d880d3013e) (w 0x3312182c0b70bd2 0x54c0cc8305196e 0x35bc1b9812102d6 0x6c17582b7055e)) (q (w 0x8c2e386330042 0x179c0d880d3013e 0x1052182c0b70bd2 0x187c43b83778876) (w 0x1cf4675855b1196 0x320a1bdc76b0642 0x3c843e98aad106a 0x139428e837b1caa))))) (q (q (q (q (w 0x2c9a1bdc3210b8e 0x1a2c765894908f2 0x54c2f185c301fe 0x18cc1b981050bd2) (w 0x331467289aa882b 0x1dc41bd84150e6a 0xc147778c9f19ce 0xadc1ea86331c8e)) (q (w 0xdcc15782b107ae 0x35bc09082eb0b8e 0x27c00d80230042 0x5b42f381b101a6) (w 0x2dc2f4815302d6 0x1ee204fc199121a 0x37bc1a883970616 0x1e941f440b7896a))) (q (q (w 0x391c51389bf0722 0x2de48680b7123a 0xe4c0b38e471bdd 0x11c0a9890d016e) (w 0x3d3449040b7896a 0x216c15881b19386 0x8c440187770f6e 0x39c75583af0ff2)) (q (w 0x18d42e48685020a 0xbbc13f80b70a86 0x12e4288850f05da 0x179c0238153121a) (w 0x14343078a370bd2 0x2de2e185e30cf6 0x24fc5108d831461 0x18cc70f8d85060b)))) (q (q (q (w 0x243405b85c70b96 0x13942f480471622 0x325c1da40b78bce 0x22bc6f783970f72) (w 0x1e941f489be86a3 0x391c51383910726 0xd442e5437b923a 0x18d431d8d851c3e)) (q (w 0x54c0d8441589ca 0xdd20d8c231020a 0x5ac3bb82470f6e 0x20e43fc81b10726) (w 0x37bc40088030d0a 0x494755850f096a 0x10542e485c701ce 0x54c48680b706f6))) (q (q (w 0x17a42f380471622 0x19ec286860f146e 0x2de3fa85c30bc6 0x6c66ba825d1db5) (w 0x391c3bb8f3d113d 0x9fc43b84390816 0xed41db888d1116 0xdee0018397098a)) (q (w 0x321c4df84731e89 0xe441ca82af068e 0xb4478083b705d6 0x35d412e81b10506) (w 0x54c48685c506f6 0x17a42f380471622 0x6c631d8635016e 0x72417481f30585)))))) (q (q (q (q (q (w 0x87a0e4c395075e 0x1ddc45f8413081e 0x20c441486830392 0x39c400884d1006) (w 0x1dbc67c41c9921a 0xc1c5828f53055e 0xe4c3bb88bf081e 0x160c2c2889f0392)) (q (w 0x20242718a390afa 0x179c02380e71196 0xdd419641c9921a 0x21344018395075e) (w 0x87a0f9c90d1002 0x22fc209840f0d06 0x227c41481f30eee 0x7ce48680e71012))) (q (q (w 0x22fc4ad840f1351 0x227c0f983930eee 0x361451c85850392 0x49470f8809060a) (w 0x18d40d885cb01ce 0x11c588890d0c66 0x6c605b85e90bce 0xc5c4908b5f1385)) (q (w 0x23fc1fc808e8393 0x19ec2f18c131246 0x83411e81c902a6 0x11c48685c31052) (w 0x1fe409280e7020a 0x114c5d7408f8462 0x28d451181411282 0x3b04123845f019a)))) (q (q (q (w 0x20ec588808f02d6 0x1fe429b89711006 0x35d42ab86850462 0x2dc2f38047024a) (w 0x24342f485c901ce 0x66404f81b10b8e 0xe447aa89c2811f 0x1fd404740b78766)) (q (w 0x9844a1408f813e 0x31241fe84a1174a 0xbbc1b989ab199a 0x1fe4782801b0042) (w 0x23c06985c50332 0x33604f863f0c7a 0x35d411b85570d09 0x39c486834d1052))) (q (q (w 0x26aa0d8c0470046 0xff44d541c99566 0x54c0828c49036e 0x143c30786850462) (w 0x19ec2f185c30a1a 0x3342f485c70bce 0x66404f808f01a6 0x1a14121807483e7)) (q (w 0x35d429b855719e2 0x1fd40f9421f921a 0x3c140d8821f0ff2 0x171c2f38023008e) (w 0x27c0cc85e901ce 0x23e066808f01a6 0x10e2066cf1f1255 0xe5c1ca880310e2))))) (q (q (q (q (w 0xee431e84c10656 0x17242e58931076e 0x6c61428b11121a 0x260419587f90e79) (w 0x232c31d85c512ce 0x11c0d8890d1c3e 0x3cea0f9c5e70bd2 0x2da10fc2ef1e22)) (q (w 0x2c1c18d832b055e 0x38ec0688cc71d12 0x87c03a823d0d0a 0x225c14281531052) (w 0x11c400884d1196 0x199c69840b7921a 0x28d44a08dbd0ca6 0x10942bd86850462))) (q (q (w 0x2bd41d989711c76 0x2c4435280b70726 0x243470f8897020a 0x11c0d881250222) (w 0x2c6414285e70bd2 0x27c0f985c7097a 0x27c3fc808f0332 0xdda05bc09f0fea)) (q (w 0xb0c0b583d701d6 0x232c417884b10ee 0x11c6518ceb118e 0x1a743fc8321068e) (w 0x327c17587750ee2 0x6c0108f071dde 0x18d431d863f1e0a 0x34c047809f0332)))) (q (q (q (w 0x3462f385e9016e 0x8d404e8ed303f5 0x10440e187770f6e 0x15142d1869d1e22) (w 0x8dc342857d1c76 0x24404882919e6 0x11c22d88a9112e 0xff41e1409d921a)) (q (w 0x28d44d5844d01d7 0x70e13e8c490363 0xaa452083fd093d 0xc6c62483170362) (w 0xbac1b9834706fe 0x90c03a81c305de 0x1a9471d86850462 0x219c22d8897020a))) (q (q (w 0x3c1448680471006 0x34458c85c70982 0x2dc06980e70bce 0x17a40cc809f011e) (w 0x252423c87ec8363 0x7ce1fe8cc88387 0xd1413e8c490386 0xadc0fb874f05d2)) (q (w 0x6c451c8f1102a2 0x2c64082809d02d6 0x116c78284bd013e 0x23c06885c70982) (w 0x66448685e7008e 0x2dc06985e901ce 0x27c3fa809f0ff2 0x1d0c3d48c9c811f))))))))) (q (q (q (q (q (q (q (q (w 0x1e643dd87db1386 0x13a41a8409d862e 0x2de04e8a22813f 0x34650b865f127d) (w 0x34e25a84e91bdd 0x15142f581691c3d 0x6c608884b501a6 0x25520e1c6770cea)) (q (w 0x3cfa0fbc9b91956 0x5a42f5821f8086 0x19dc33a85451c3e 0x9d425e8f1d046b) (w 0x8f61428cb1121a 0x28d2123c03f05d5 0x114123423d847a 0x28d210fc21f0bd6))) (q (q (w 0x2de2e48633016e 0x24844e18bcf1281 0x2dc0918247862e 0x24044398918816f) (w 0x3cb440188c884eb 0xedc67384c1072e 0x8f414285c90b96 0x23c05b8285043e)) (q (w 0x383205bc199121a 0x310211ec6cb0062 0xb0e3d482a988e6 0x5a42f543059376) (w 0xe5c443845b013e 0x15141dc83b50506 0xc143cc87de8643 0xfe452d432b8f76)))) (q (q (q (w 0x248c4e28a1d08e6 0x19dc19084250656 0xc862ae8633121a 0xe5c1ca8c3f0db1) (w 0x26f4141827f0eea 0x1e943a783b9076a 0x31043f684250f52 0xa0e4868c630656)) (q (w 0x5dc540878f07d1 0x248c4e2895f0f52 0xa0e31983210506 0x285c5188c4f137d) (w 0xa0a190c317123a 0xc842e485cb1b3e 0xcac32f89b88507 0xcae1618f47125a))) (q (q (w 0x248c4e28bcf1285 0x48c195832d862e 0x23c0cc87f90506 0x18c28d4283816e) (w 0x9fc21683b88657 0x9d613a8916868f 0x1304685839708b5 0x17242e58931076e)) (q (w 0x20a42f54351850a 0x13041cb85810cee 0x24342e583b706a2 0xe541274351850a) (w 0x331c31087770e6e 0x16044b885450d3a 0x12f411a88290bd6 0x4440928cb1096e))))) (q (q (q (q (w 0x87c48683511c3e 0x3ac43234235850a 0x8d42e38ce70c36 0x44470f88031166) (w 0x87c1a88123024a 0x2dc14182851962 0x2de0478199121a 0x22ac2f581670ff9)) (q (w 0x8d62ae86471112 0x227a127c16701dd 0xac43bb85870dba 0xbc45e83590a8a) (w 0x24404851308b6 0xb4421381ed049e 0xed46cf8e391c8e 0x17242e5855d0726))) (q (q (w 0x17aa141caa704fe 0x200c04f835182ce 0x8d43388eb1110e 0x172c6cf855d0506) (w 0x38e472382d10b92 0xadc4b8409f8726 0x17ac1acc3dd0507 0xe4c0b586770386)) (q (w 0xd5c3aa43778222 0x227c15b8ec10dba 0x188478787771d56 0xe4c723853d0a72) (w 0x103c45f437b91a2 0x2c1436e85530eee 0x21743bb43af8726 0xadc17185530766)))) (q (q (q (w 0x161c30e851b075e 0xe4c33c85810afe 0x117c4a243af9176 0x227c15b8ec10dba) (w 0x188478787771d56 0x48c1d7853d0a72 0xddc08888091c3e 0xf5e48683931c8e)) (q (w 0x17ac1ee83ad0505 0x48c1c983af02d6 0x7ac08888031c3e 0x48c1eb85c70c36) (w 0x23c04f8e1f1166 0x2dc1c98e3905a2 0xd62141c199121a 0x23bc51443598bca))) (q (q (w 0xb843b78a3517ae 0x103c3ab83b3160a 0x1ddc45f830b0816 0x23441c983cf0aa6) (w 0xd5c3fc875485c3 0xb8415b8ec10dba 0x155c2af83590bd6 0x3ac46c285c7096a)) (q (w 0x234414186710cde 0x27c0888e1f1006 0xb440478199121a 0x2dc1c98e391c8e) (w 0x21bc19487c8813f 0x24343fe88370492 0x1f3c53887c68507 0xb8623c8c6912aa)))))) (q (q (q (q (q (w 0x1f7c49e865f1429 0x1eec3f587790f4a 0x304c3068ae28653 0xca44918a1d1832) (w 0x2e4141859705c2 0xf3c1d582b11cba 0xe4c1428af50d4a 0x12dc400881d084a)) (q (w 0xde458342e1921a 0xb842f54379850a 0x2384468890d06b2 0xe4c72384b706f2) (w 0x16242c3828285c3 0x12dc1bb82e10afe 0xe4c72383cf0756 0x23840918105050a))) (q (q (w 0xa0e48681111c3e 0xb86673861b0c8d 0xa1417082830b8d 0x243470f88b30246) (w 0x3ac46c28cbc8507 0x387c40182830ce2 0xa1455383b30222 0xb447238e39013e)) (q (w 0x66448680b70726 0x59433c409f811e 0x1514435845b116a 0x1b74171851a816f) (w 0xa0e4468553098a 0x91a170c7a91701 0x27c60182478fe6 0x5bc2f543598332)))) (q (q (q (w 0x13a4031851886f3 0x161c22d8282875b 0x17ac05b81670afe 0x19043e58f370eee) (w 0x2a9c6cf83b50c7a 0xb4460185c90b96 0x2de1c98e391c8e 0x852141c2b70db9)) (q (w 0xbc1588b050692 0x20641c9827f0142 0xeca050c90d0ffa 0x1ddc3da80a10f96) (w 0x145412482830aa6 0x15fc2c485870cee 0x17143208f570b02 0x387c7238c030c7a))) (q (q (w 0x4443fe88371006 0x24341c98e39016e 0x1fcc1bd40a185a2 0x387c16881111012) (w 0x9261c98e39016e 0xdee45d87f50cf1 0x1fcc3f587a51451 0xb8c017835b08be)) (q (w 0x24341d9827f05ce 0xbe2c385890726 0xac4582834905d1 0xbc1d8842f10be) (w 0x154c3bb87b10f6a 0x161c262851b0506 0xdec29b85810afe 0x2842e383770492))))) (q (q (q (q (w 0x44470f8809111a 0x23c0cc890d016e 0x38e472382d1013e 0x2c12017c3590726) (w 0x217c1588b070692 0x444214842f1012 0xbc1428aa70766 0xe4c1688e471c72)) (q (w 0x664486809f06b2 0x2ee42888af2805f 0x116c076809f8bd6 0xfe45d840a1898a) (w 0x2dc6498994816f 0xabc31980b79892 0x284012801d05d6 0x15144238853110a))) (q (q (w 0xe44486889910d2 0x17242e5855d1b3e 0x744288f3a8143 0x5bc414882b004a) (w 0x19dc2f586d701da 0x243405085810b0e 0x1fda050c5cb0eea 0x15fc195416f908e)) (q (w 0x222c44c84c50b02 0x1c000821f02de 0x172c6cf855d0142 0x2872050c90d0b92) (w 0x19c433b81f783ee 0x23c0cc80a08493 0x18fc19040a1805e 0x26fc568893f0b92)))) (q (q (q (w 0x6644d3891d1462 0x3ba050c0a1005e 0xbba077c1c102ca 0x222c4234165864e) (w 0x11428d8d7f098a 0x16042bf85eb007e 0x1142f541c18002 0x211c27480631afe)) (q (w 0x40e08899110e 0x2acc154899485a3 0x2712171c78f0f12 0x2dc17189ad073e) (w 0x9400e82eb055e 0x243433c80ef08b6 0x21ac2a28ccb116a 0x17242ae82d10c66))) (q (q (w 0x28472385cb1b3e 0x664486808f005e 0x28433b8e3e8143 0x23c0cc85c90c66) (w 0x19f42e440a1805e 0x28604780a1016f 0x398c2f584ed1c11 0x359c10f83ad02d2)) (q (w 0x211c448810f0242 0x171444c886b1996 0x5cc0bd88d285c7 0xe7c5ed833717ce) (w 0x28944e28daf0f42 0xb9e18b89ad1246 0x19d433b82d11d19 0x211c429809e8643))))))) (q (q (q (q (q (q (w 0xb44443809f81ce 0x19dc01183211756 0xd342f5432b8cea 0xd36011890d1052) (w 0x3bb41acc2c31329 0xb9e08282e706b7 0xb4444c809f0699 0x221c4868023096a)) (q (w 0x87a04fc023121a 0x3a421b8e0704fa 0x24747238a2107ea 0xc36082890d061a) (w 0xb9a1bbc10f1acd 0xb9e050802f0332 0x19cc4ca8cab1291 0x318c226827686f7))) (q (q (w 0x333c485894b07fa 0x2cec339810506f6 0x66405082e70ce6 0x3ba050c02f011e) (w 0xa0a077c3210736 0x1fb44d28b8f0e9e 0x1eec54084790f4a 0x8d407782779292)) (q (w 0x2f44306899b0972 0x268448489a705a2 0x15743198d9f121a 0x13ba11ac5c90b96) (w 0x224400184b91b92 0xb44665886b01de 0x5ac33b85eb03e2 0x172c2ae86331b3e)))) (q (q (q (w 0x1d6c57840ef8b92 0x28a457d82e78f4a 0xc5c3ce87bb0fbe 0xebe0b38c5686f7) (w 0x116c012801d05d5 0x29cc11a43b19cb6 0x2e1a11ac5c90c66 0x11e455d849b06c2)) (q (w 0x17ac0a98ecb07fa 0x9645188e510b02 0x248c12cca1d12be 0x3bc11a83d7935a) (w 0x172c6cf86330aba 0x25c2077c90d0b92 0x34a11ac02301a6 0x1834495899b021e))) (q (q (w 0x269c3ef8bd108a6 0x1a5c2d3886c87d3 0x43c069899b0c1a 0x196c32f864d1256) (w 0xfa618b89a707d2 0x1f7c32184531255 0xfa42e3863305c6 0x268c56a87990f76)) (q (w 0x24344d08909134e 0xebc23087b887d3 0x19dc190888701d2 0x8c0b585eb0cea) (w 0x9bc5bf849a881f 0x3122208c31707fa 0x1e2462044139bce 0x11341fe8a41078e))))) (q (q (q (q (w 0x1e7448b8a130282 0xfa42098415862e 0x19dc33a816b0bd6 0x3521f4c0ef020a) (w 0x2fd40728cf10166 0x16c4469805d11fe 0x3aa434b8d73037a 0x12d42b089f50c1a)) (q (w 0x414011840f0aae 0x28c40b585eb0cee 0x2ce4d683fd04de 0xb8c3218ccd0821) (w 0x248c50e80b30b8e 0x19d41f48a31135a 0x3bc082890d0cee 0xb8e0218d7e8167))) (q (q (w 0xb8c2f543e9856a 0x2104400816d056a 0x223c15b84ee85c7 0x212444283e90762) (w 0x14e42a18f0f098a 0x1dd466b87ec881f 0xadc14186db0e9e 0x23e412a81b48827)) (q (w 0x95648b89550c1e 0x2ee472d840f0951 0x34c2214c2b709da 0x10ee3d28af10eb2) (w 0x10ee21d8de71235 0x26ac1bd84150cb6 0x3d440b2876e86f7 0xac472e885b06f6)))) (q (q (q (w 0x20fc3bb8d7f0732 0x116c40187fd0aa6 0x103c274850f0a22 0x19e42a186190c42) (w 0x243417188b5119a 0x1e9422689a482cb 0xebc22f8c410652 0x4140118165021e)) (q (w 0x8c48685e50852 0x196c21d89aa82cb 0x7ea1bdc7bb0392 0xba414883250646) (w 0x954126837b1ea2 0xf546bf805d00de 0x35d43bb850d0732 0x14e430c86210c46))) (q (q (w 0x154c41f86790a86 0x200c3fe8839116a 0x5b42d082e308b6 0x17ac209815301ce) (w 0x24342f185c302ca 0x59608280230b8a 0x193432d8de711b5 0x1bc12a827714e6)) (q (w 0x35d42868e6100ba 0x7042f5815301ce 0x5942bd85370b02 0x41448685e30b86) (w 0xc5c52041658046 0x95618b8318849b 0x228a18cc31714cd 0xc5c23d437b862e)))))) (q (q (q (q (q (w 0x10a618b8446882b 0x2bda21dc3170885 0xc5c59a4443862e 0x11ee18b8b88888f) (w 0x2e4a254c31716d5 0xc5c5fb450f862e 0x14fe18b8c008a7b 0x305a2a1c31715f5)) (q (w 0xc5c5b3455b862e 0x3e18b800e8b07 0x30a22c2c3171715 0xc5c5b64587862e) (w 0x183e18b8ac48b47 0x4a30ec3171889 0xc5c00a4013862e 0x187e18b8b7e802b))) (q (q (w 0x121a311c31716dd 0xc5c66c4487862e 0x1a0e18b8d8e8c8f 0x3632345c3171a39) (w 0xc5c61646dd862e 0x1cd618b8bce8e5b 0x2a8239bc3171c4d 0xc5c710473d862e)) (q (w 0x1d5e18b8b8c8e7f 0x2caa3b5c3171cf9 0xc5c55f476f862e 0xdd418e8862862f) (w 0x38241cc88431972 0x34c71c821f07d2 0x8c1718891046a 0xe644218f508f6f)))) (q (q (q (w 0x224471c83e91c12 0x8c171823501a6 0x1eec53986d487d3 0x2cc0b285c70c66) (w 0x14047802f01de 0x1b5616f87c50142 0x6c440835308cd 0x158c2ac88bb0732)) (q (w 0x19e41ef83dd1cbe 0x16042f28d671ca2 0xadc2098e5b1022 0x186c0f881c90daa) (w 0x5943dd85c70c66 0x28407780b3121a 0x14047802f0f8a 0xe643bb416585be))) (q (q (w 0xba413e8cc28393 0x7c63ce839107aa 0x1dda1a5c3990695 0xd2c45f837503e2) (w 0x116c3e28d7f00ea 0x24343fe883f1006 0x1d41bf82ee83e3 0x102c14881fb0486)) (q (w 0x1ddc45f8625060e 0x1f140f882b107aa 0x20fc004883308b6 0x15843fc890d0ffa) (w 0x154c2a285eb096a 0x19cc72f845b046a 0x23c0b2866f0ce2 0xb8c43285c5020a))))) (q (q (q (q (w 0xbc3e280a10046 0x2616f8005121a 0x5b42f583e90f6d 0x14486802f0012) (w 0x19bc33887c50142 0x2616f808f02ca 0x25641fe82570951 0x14004891d1442)) (q (w 0xb7c04781650ce6 0x7c666d87768013 0x224444b88a11102 0x22bc18487b88523) (w 0xac414884ef096a 0x396c1d785eb1c8e 0x24003816701d2 0x14486802f0d52))) (q (q (w 0x19c433987c50142 0xb7c04781650cde 0x1dd41ab83d88013 0xadc14186db0eaa) (w 0xf7c1aa82148523 0x1fe414885e5019e 0x12d42b080750486 0x19c433985450aae)) (q (w 0x397c04781650cde 0xb8c40e83b111a2 0x20443fe883f1afe 0xbc002890d1cb6) (w 0x1f140508023056e 0x3724141429185be 0x2044148853b0e4a 0x243400482b71cb6)))) (q (q (q (w 0xb7c3e280a1000a 0x396c68181268013 0xd4e33e85c68523 0xb7c04781650012) (w 0xb7c0478165016e 0x27d438984428013 0x1e842598555096a 0x7c41d741658d42)) (q (w 0xec422d82b101d2 0xb440f8c8810046 0x19cc2a28eb11136 0x28aa1aac66f0ce2) (w 0x1fd44d68a2502ca 0x59616f8009005e 0xd521bfc7f51461 0x2434017808f02ca))) (q (q (w 0x241bf82df000a 0x5943fa80a082cb 0xb7c047835305be 0x1cec159885882cb) (w 0x209c4658777024e 0x2124422831d0d3e 0x35fc176883f108e 0x13a403185eb008a)) (q (w 0x1dda031c21f000e 0x2214445869f02de 0x1c0118063098a 0x188404f4063843e) (w 0x7043f980630e52 0x284017808f000a 0x362a031c5c505be 0x3a42f587770a22)))))))) (q (q (q (w 0xbc002834d01ce 0x1dda0b7c02305be 0x131407488850d3e 0x27c310816f1cb2) (w 0x14486802f011e 0x18c01182df0142 0x24340738828813f 0x269c18689be82df)) (q (w 0x27c0b78f08861b 0x8c186808f00c6 0x18e16f8005005e 0x17ac022803f1afd) (w 0x87c7318e09013f 0xd4e27785ea869b 0x210444a834d02de 0x12d433c88b5116e))) (q (q (w 0x1403185370a72 0x8c16f802f011e 0x7a40f7821c80c7 0xfc41fe890a83d3) (w 0x26ac22383c3043b 0xacc4038f51068a 0x210c18e8827024e 0x35fc176883f108e)) (w 0x9f42f580430092 0x414003821f02d2 0x6ab 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6198574430962116272153),(4,9334520930639700205609),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(19,515044718053547161499015979150),(22,1491011),(23,6198574430962116370473),(49,141574414324535329628126029527918938669077),(58,178283313818643190094904737796),(60,9335097462319832539309),(71,6198574434810541547561),(78,1139536614570983478),(79,5922721126020814662004895192768516),(80,415985333737669000999305920553),(85,66498484090639526938181777),(89,1382787776390835039044319005392266734141169688),(91,53332689985556),(98,67076786413621),(102,702644008866185244),(103,43611093930717629310663517323592668879317567719588281864289304580),(104,1139532208941039644),(105,2150158273491421285300415744196626),(117,846776246755074196),(119,1382787776390835039044319005392266734141112340),(127,5608368697541545656344),(160,16980418733),(165,954862087519273109),(168,495452590638030889),(170,382823562593116179),(175,14647012062339038109700),(178,257522359469544981963198504981),(183,16321605477540953281576964),(184,1744450650321683476025132579864580),(204,756661917842055193),(205,12080390196),(211,130307430383793),(216,144294679154210597713161860815333819146261),(224,17281992421399176030518632078587011079),(225,17614197988489741427524116663320698901),(226,68726255427661),(227,10404369016175280226331),(228,67076786446391),(234,1126020867819806867),(242,32989040254996),(244,18740600846431277616898062),(245,12839492374438441771036),(248,556719234234492093713533571255423943745542),(249,6678505071188242497660),(251,1008874492694806558),(263,55617340021349719260692510),(266,9500652770468108066127486679072313332726499426308),(270,101716972716056),(271,468422192754098183),(276,557139516494661242399617122454),(277,8301750990182512992398),(282,1182078345683406502083690742530483288358928390),(286,604186074244249544311061151885),(291,68723100844056),(292,8264699843608314503222),(294,1564844),(295,3209981194294503047187),(298,12483674284),(300,2810193373574635862022576069763537254379700254),(302,247610980067397176060280905734),(306,88521222373392),(314,5131979532139363676377792238551064),(315,5131944860145085966637666314559518),(316,1040449724912705683),(317,1031442526463664276),(321,4058752127206894788649),(326,722988418740655753939327975428),(327,10773348923201055662084),(328,45860475440596568873227355220521189397),(340,16980558007),(341,4624916815565338378304592417194137),(345,563009333223710749),(348,463926292795170823),(351,10846928735012546469894),(352,10847144907794660253702),(353,2072759),(360,1182081069604039135981493164435869549675749383),(364,609136625549358428175966994566),(368,2048183),(369,65300434911147076458994229814000500740),(371,16980435119),(376,833265998501306502),(377,16779108542),(386,139103522553910),(388,53880298102834),(390,17780534061836333559947752792612052996),(391,37480611392548597035008028),(395,7010591510957923836054),(396,12819202207),(400,9683608122196288541085926395508425866568123170820),(404,9334908288587172413468),(405,9683608122196288541085926395508434879815363059733),(406,1134975279442395160),(411,9002839869819446468756),(419,238715522013962260),(421,53880029634598),(422,3635418934447088226793430989784934060310716420),(424,47833453879315),(425,98531217826239367853817862),(426,766328595311090400982728585064697022865589511564489187332),(428,139100300951604),(429,9334719086822066389016),(434,9076626847213997645974),(435,14831755284),(442,14610298719827592028177),(443,262471398990104467994314973190),(444,688320958562035432221963337734),(445,1139510223339593893),(462,6678189784575146221593),(470,3837314620635906121735),(471,47832917008403),(481,846777897163456660),(486,1139511872942506132),(489,1334579073877711001348894526189425995316194606040048790584209533280280),(491,2810193364102730222905306367617301948028665880),(497,9002961468658854166676),(498,855785096552431766),(501,8523224525002509721750),(502,810716106271916062),(519,637592982562721881297641930293316191380938061627326275588),(520,1013413282399330452),(521,468430990793433129),(522,609140250592629665003423842452),(526,9335065929974206136480),(527,100067639189659),(528,860217768753225753),(532,139100905914525),(539,163425616602537183589726994436),(541,103915996954781),(545,76171329691790631067287748),(547,12685058222),(555,1139511872942645421),(556,564567155512690237552076226584),(557,1842008532686258180),(562,36173347605004798216156109762231513391728762601476),(573,12685000861),(574,626473226745166385817568379052),(576,127005942538415),(579,139100570443936),(593,16980287645),(594,1139536065151082644),(597,108311694327940),(598,109411205955716),(599,116008275722372),(600,15436906723),(607,17614339965356967173698035830191546393),(609,11953868503918762827780),(621,954875284611965060),(622,4949484888639168088682494141178004),(623,1026937276696404133),(624,1026937276964839556),(631,12027736546106405347334),(642,963883583378350214),(643,1035941177416278150),(644,1035945575462789254),(645,1035945575865442438),(647,828762948562583709),(649,247613700187371261035693522948),(651,123709555343513),(656,604181237950603220591672991878),(659,7969822189595405762708),(660,11275083816),(670,1013411083040686239),(671,16980091054),(673,139100905971886),(674,15053020595190753755202),(676,112709740839044),(678,113809252466820),(680,120406322233476),(681,224307217989731),(685,135251608567967),(699,16913375373),(705,855785096418164881),(706,9335079423179291426976),(707,846777897297641617),(717,123709823819929),(718,109957673000977),(720,215421516141055859897210675204),(721,103366442352785),(722,831924723608170158329017245737),(735,1044934630963486856),(736,981902380739747986),(742,414377899526103069),(743,454914145603756037),(748,990910679573102740),(752,9335079442972849905812),(760,118761685827734),(763,1013428127551529110),(775,9335151500565008490670),(782,12483698833),(783,860288696045535380),(785,101167217762449),(787,371426747058958667736512970776),(791,1139545411805610156),(803,8043748802220925706372),(804,168797668150216573936684183442075429158916),(832,262472608284899506942170570772),(833,101167352135852),(837,6936804533562768580756),(840,16912908340),(849,130307430383788),(852,1139509668616765470),(859,138554371571901),(862,9335065929974743187604),(867,1062977070777794724),(870,68010194826043312657637526),(872,14610298722576975142956),(878,12349333661),(879,1076488417872240814),(912,1008927271132332084),(917,7859218300092588302489),(918,1139534413132390545),(919,8560262142083443769477),(920,810742502202318997),(922,12282208409),(923,9335178535359059845294),(925,13429734148748914294828),(926,12483698857),(927,1013429776953188487),(932,138554371768492),(933,138554371571884),(934,12282405014),(939,1013411083040702621),(944,131407076245678),(949,56221433906189822879449221),(951,1040433780048076967),(987,377482864434051945944952744317540448107123585862851599453834604355602),(1008,139104060407996),(1009,436896997308620825),(1014,1949886),(1015,1134992875521220628),(1022,1751936540138848260),(1023,7010483411371720622227),(1024,1769950938648330244),(1025,1787965337157812228),(1026,103366442475687),(1027,1751958533056086060),(1028,1823994134176776196),(1029,3318039),(1030,959366236768223379),(1031,75566866777478066511241399),(1032,56630687752199),(1034,3252489),(1035,2150185508172285532132468093820948),(1041,3252501),(1046,101715093651496),(1050,3350811),(1054,3350817),(1056,3219749),(1058,3285285),(1063,3252519),(1067,1769972931565568044),(1069,1783483730447679532),(1071,1819512527466643500),(1073,33853833920188962826453008),(1076,14352044320389790793794),(1077,14499618272979467206722),(1081,626466879183574076667534180500),(1082,1139494272232570904),(1083,3350845),(1086,3910993503941141299230),(1088,3350847),(1089,70124486754715918436475046),(1097,3252551),(1098,3285319),(1100,14942340130748496445506),(1101,218259904036963),(1102,14610298737421724516418),(1103,222108194734179),(1104,216060880781411),(1116,3837386693622771343398),(1119,1837536825943212090),(1120,1769982831532654650),(1121,756685010740740136),(1127,981901280825409620),(1129,1134987379439861884),(1130,80273342496880),(1131,963850593599782998),(1132,1024107),(1133,981897982155882520),(1134,1008886589873487968),(1135,810728206269186100),(1137,900803498021822473),(1140,8560329680133324923046),(1144,64987179224159199817810068),(1154,139102985756733),(1158,548888),(1159,4665489063924366747346849066451097),(1167,139100368863256),(1171,15906668685),(1175,9335079442970702160040),(1176,3984965149811403989012),(1186,1556591),(1190,139104798605500),(1197,1837536825943236669),(1200,68009493773195773224362132),(1201,8523364151435908554902),(1202,4543789653634645920312620712378516),(1203,3984965149812410720297),(1204,1067469673342738564),(1205,5839020087),(1206,9076870059187202670742),(1207,123707206271129),(1208,252563344724350999821138575364),(1209,70126220951332925597876358),(1211,65289853477490068022427795),(1212,1013428127148531847),(1215,68726054166578),(1228,2150098844208105591415719610859524),(1239,8449599696438547783828),(1240,2150098844208105591415721020260358),(1248,6789194545579405934629),(1251,1031427680908943508),(1252,604183654732200676539210301577),(1254,8560329705973257527462),(1256,8560329705973257527465),(1258,9335178535360200933549),(1260,1013428677307007121),(1261,5704802357),(1262,9335178535359596953804),(1264,9335079445721628975252),(1266,8449437547607555735699),(1270,15302459497),(1280,1040450275608019076),(1286,64987179224159200287596694),(1292,1008926177124515936),(1303,391835709247488007),(1305,7969822193993922060423),(1309,126456051867702),(1310,6936804533563372576901),(1311,6383316631413488566420),(1313,382838957366747161),(1314,9002857884217955786900),(1315,1098977826827378841),(1316,118761685926086),(1318,391843406298685460),(1319,1949907),(1320,837758051981418645),(1321,34088551882774),(1322,391847256133115935),(1323,139104060408021),(1324,118761685926038),(1326,47833453879327),(1327,7969952822025367494789),(1328,270245118056046617),(1329,1134995625105686558),(1330,125906632220841),(1332,130618134431408136),(1333,495453140528439366),(1334,139104597278908),(1335,8302025742199402438809),(1336,88520954478622),(1337,16980345013),(1338,123709823844511),(1339,139102986346669),(1340,977365238222061640),(1341,7969804170244597121076),(1342,977365238222078024),(1343,7969961824273598365831),(1344,16779231391),(1345,118209782390943),(1346,828762948696793238),(1347,101715093667880),(1348,101708449775640),(1349,74357498236005668642955430),(1351,7932955736791659724950),(1352,8523368657784919367830),(1353,101716972601368),(1354,73752777004220180550230217),(1355,8006598580850152505374),(1356,139104597409980),(1357,972895730502148231),(1358,725166411693146140),(1359,9113790554088039424148),(1361,8117540287063462060180),(1362,8006589573650897764380),(1363,30240126828564),(1364,139104663273524),(1365,689132664120836148),(1366,262470492037476332793191841836),(1367,9002970478057333629075),(1368,6936804533563641110676),(1369,139104999932085),(1370,101166882218137),(1371,990910129817165977),(1372,855785096552530070),(1373,123705729663118),(1374,1008923426667438233),(1376,468429891147554852),(1377,1139548159443640477),(1379,574473094970082794893888102536),(1380,74357498236005667501957255),(1381,125354526973976),(1382,139102986346653),(1383,571989054014914226403918659716),(1385,7010591510958125162646),(1386,810736453881167924),(1387,963858841211764822),(1388,9261364524271848161428),(1389,1139534415078359193),(1390,69521019982603231002017926),(1391,1139534415481462938),(1392,139103322153148),(1394,8523301086745796616327),(1395,16912810024),(1396,7932928714643804045462),(1397,1139511872606937241),(1399,8560320698775009566884),(1400,16980558062),(1404,76171071437359852419358856),(1406,32989040255012),(1407,13422633001),(1408,1139531116677685405),(1409,9002839869819446263869),(1410,34088551882790),(1411,3837377660034230853670),(1412,1139536056761630750),(1414,76473634987712128990462130),(1415,50583239565341),(1416,53332018634781),(1417,855787294636105881),(1418,16845750444),(1420,55531511914569),(1421,810733700538114069),(1422,855787295642738845),(1423,3726571104149598183449),(1424,184665178586136593),(1425,8412616116498780954676),(1426,88520819679252),(1428,118210990121095),(1430,382836208453320729),(1431,8449437548707872874653),(1432,4058752127206357917734),(1433,3837251568591855493145),(1435,7379400237759766667285),(1436,382835108740366361),(1437,9297717489193711812632),(1438,262473514684107295087332081684),(1439,756683907134595081),(1440,9335097462319832473764),(1441,3800308532600386084889),(1442,47833453879321),(1443,8449599673344709328920),(1444,65289410611503914898604180),(1445,4624934138867132626823659052572820),(1446,7010609525906457485457),(1447,139104731644094),(1448,6715326459403781218327),(1449,8560320698775009263749),(1450,604181237950603217833564741682),(1451,66499000599473590939918484),(1452,9999974485),(1453,1108009217821417622),(1454,113260906021007),(1456,9002984003701568995476),(1457,1031441426146336915),(1458,4169292949822187552793),(1460,40878466961410820634091620507504132230),(1464,68725181227028),(1465,8523413684433733386406),(1466,8818399452328711422096),(1467,66496565458083884019646492),(1468,1040451924943102153),(1469,972895730301067411),(1470,55531042054164),(1473,16778977463),(1474,463926291520200745),(1475,103915996954748),(1479,8486403092793753395252),(1480,8781695141208258961583),(1482,896324638145159302),(1483,168797668211076184868447184044558125268996),(1484,8302025743848334500000),(1485,9335065929974206242976),(1486,8412525992278625779732),(1487,7969822190145161576581),(1488,9076626847213796319392),(1489,9261364504478491115668),(1491,8449599694789079015572),(1492,76473561092628550025388180),(1493,122407650373614628820762655),(1494,1067456478129266848),(1496,101167352135846),(1497,8301971677009279041672),(1498,10201571352),(1499,963880278937100359),(1500,56630687899670),(1501,1013428677709660317),(1502,968391031027835033),(1503,88521222914078),(1504,1071983718196297894),(1505,1022420481855627428),(1506,1044962122311188646),(1507,8744770119615701950624),(1508,887266306565939208),(1509,604184865318294815096062640276),(1510,1126035159524974767),(1512,123709823844505),(1513,73752924623199418436657316),(1514,15301681193),(1515,819742001116930071),(1516,12819292332),(1517,8449437547608159715461),(1518,9076874545743393079471),(1519,57430765657760714324099207),(1521,8523251547150365401238),(1522,828762948495474838),(1524,56631627399206),(1525,463926292795432998),(1526,1139531664621674661),(1527,1013428127148458119),(1528,7859218307238809895077),(1529,73753035317191154398240964),(1530,1134986279256465449),(1532,954848893111279751),(1533,5839020054),(1534,118209849327775),(1535,12080619572),(1537,68725181423645),(1538,7859141737249454235781),(1539,4564086918821627727067571132104852),(1540,73752444949314401467441285),(1542,16779231295),(1543,135248185057302),(1544,9334876759545986842757),(1545,9297978755151536250903),(1546,9261364533069014925476),(1548,9298185943824139460677),(1549,125355601207437),(1550,125356406022196),(1551,125356540239926),(1552,138553766936681),(1553,125358553505876),(1554,15435898981),(1555,101166882349216),(1557,828762948562706592),(1559,9003002017000365129797),(1560,806178421851021337),(1561,7047444454062500708488),(1562,9002857885867424759941),(1563,4624934140076169162931527503552660),(1564,3726656680789190877209),(1565,130307430523045),(1566,9335165015761937170613),(1568,16980558014),(1569,55314112320654048037470236),(1571,328785314934104086),(1572,83571205636120),(1573,37887561966779251381303914256390594629),(1574,17614360195766137003243353391516139524),(1576,7932901679850289528979),(1578,50583239368729),(1580,34088551653395),(1581,9999917124),(1582,53332421550148),(1583,16980304062),(1584,8117535783463230546077),(1585,12818235422),(1586,1098981675453816996),(1588,860271097550381080),(1589,1139544860908814523),(1590,16980304031),(1591,887303695062114436),(1592,279253417023758361),(1593,9002984002601856114836),(1594,65289669037080275546341511),(1595,9335178535360200810684),(1596,972895731106570441),(1597,9335025395928628043977),(1598,14942159953224739758086),(1599,3726625152843020312601),(1600,247725470047715335),(1604,1107989974220185750),(1605,279253416822431769),(1606,60480052568102),(1607,1432205708627492894),(1608,9003002018649834405909),(1609,990891985727356982),(1610,9335043411426850447508),(1612,6174711875),(1613,103365905473693),(1616,127008023158985),(1618,25390246441303524251942918),(1619,1098981675453816980),(1620,1108003720128962710),(1621,16980041887),(1622,9334872255941459755036),(1623,8412683671043752402969),(1624,58830852235300),(1625,3837386676580274069545),(1626,9298127387684947132540),(1628,30239858483222),(1629,56631627014151),(1631,454892702778163205),(1635,59380540940324),(1637,2515281263158786803703400460992540),(1638,103915996545052),(1639,139100503318676),(1640,99515869560886),(1641,247715573772001288),(1642,141574414324461043250913283661286479020036),(1646,486445941273698372),(1648,8449622216635707965641),(1649,16980476085),(1655,486445941139210291),(1658,83015275585544),(1659,14027448510),(1660,7305658312306623021128),(1661,9003002018100078477460),(1662,3837283095438648746009),(1663,108312969494662),(1665,468396903785209861),(1666,968378385771700374),(1667,76170185763930494244798588),(1668,828762948696727687),(1670,1108004270018814102),(1671,68915708360406499033088028),(1672,1135044561560633374),(1674,247725469846462489),(1675,1139544860976062652),(1676,9002857885867424514099),(1677,981902380337037398),(1679,8412530502476195242009),(1680,7969961829224622252167),(1683,3837377671030823256069),(1684,468430992873914404),(1685,117110270763165),(1686,3837386668332527419400),(1687,604183655912936430039030988932),(1688,119860593524848),(1689,959376134184804486),(1690,968391031363379333),(1691,8560262140434175893637),(1692,73752444949314404689027219),(1693,137455464136910),(1694,139103657713870),(1695,65289669010057028514799751),(1696,972895730502393991),(1697,9002857887516893552804),(1698,7895918079571503816727),(1699,68725181227033),(1700,972895730300821639),(1701,1108004270019067975),(1702,1067478469435760772),(1703,8560081976655523119113),(1704,7674638256168252850309),(1705,9076626847213796319401),(1706,15453999626671632325746908029262159878),(1707,1013428677307343008),(1708,65289410679069454651039877),(1709,11275313192),(1710,139104194322604),(1711,8412706189046654935193),(1712,3837377677628094857224),(1713,1013430875927609497),(1715,2150165700526935801809428260470790),(1716,125355600715816),(1717,65288783476248604302254213),(1718,7785431306752970793092),(1719,468400752277233669),(1720,51682885427231),(1721,7969822190145161560199),(1722,247610980104290664207699984388),(1723,604183654732200676539210301572),(1724,8449455565305607004329),(1725,7010591507109700173981),(1726,92366023761960),(1727,722988418703555085364703068164),(1728,9076770979996407218326),(1731,609136019573626447386241253544),(1732,1040450275608510671),(1736,990891435099127848),(1737,138549740314664),(1738,1013430876867518665),(1739,9003024538847128756372),(1740,8449437547608159789189),(1741,508966138433806372),(1742,1013430876934627529),(1743,52232909922324),(1744,544758000333941088814342766726),(1745,9003002018649834406021),(1746,8449581680390569533588),(1747,73751743860435318383739014),(1748,238708374383042582),(1749,66498779337637093843378310),(1751,9297992278594801811480),(1752,71637267518359673010102420),(1753,1013428677172789405),(1754,855780147206545558),(1755,123709823778973),(1756,1108004270019068039),(1757,8302025724603659403412),(1758,76472970796818189708927124),(1759,968373436022988947),(1760,9003002018649833898131),(1761,8117540287063193264261),(1762,46733808017433),(1763,9076838533990616129671),(1764,1159778963275878535142117317764359790344159238),(1765,74357424381469331744735432),(1766,139104060407965),(1767,4990047236500344320192460119933062),(1768,47833252552735),(1769,1044962122311262409),(1770,328780366661992465),(1772,1139528917520589001),(1773,139102919237789),(1774,855787295441420441),(1775,59380540940355),(1776,139101979844796),(1777,9003056070092773687460),(1778,463918595274121235),(1780,1108005919353659542),(1781,40136671043592),(1783,144294679154210597108698960016868626284550),(1784,118761685434515),(1785,16980304055),(1786,8523368657784919343254),(1787,70126220762173494038659208),(1788,65289410679057909309161607),(1789,65289410679070554162667655),(1790,1648379043718479911),(1791,101167352037526),(1792,1139534415213011140),(1793,139104060448981),(1794,8301994201055266766984),(1796,807168341448865030987638505513),(1797,139104731250799),(1802,8523251547150365376678),(1803,1071984270166999238),(1804,3837386668333064380454),(1805,17282053276050488806794382342292029444),(1806,1040457421293019305),(1807,15089819494550180372486),(1809,15435898953),(1810,51682885427225),(1812,9335047858390890127381),(1813,238707824627228694),(1814,120411020517574),(1815,4058752127208774099017),(1816,4058752127208975425609),(1817,14905428604010761609222),(1818,16040902799),(1819,9261373511677880164512),(1820,47832447205383),(1822,391843405828882440),(1824,8301994201055266668677),(1825,3837377684775725768740),(1826,9335151503865019818162),(1827,876594),(1829,207996898847158476719700115462),(1830,1139511872942637216),(1831,529893651406141811864989008023),(1832,262472306053458110236139733022),(1833,120410953269398),(1835,58827496194072),(1837,47832447107091),(1839,163423802254450952530827460612),(1840,468422195304538120),(1842,65289927187903518518485139),(1843,72240106916522971331068040),(1844,16912449633),(1845,118211594469526),(1846,2064481),(1847,15033409632),(1848,16913268832),(1849,1013424279126278301),(1850,824251651682721942),(1851,1013430876330598560),(1852,127005875388585),(1853,8301850081469144203294),(1855,118761685328007),(1856,153825244228829027910474014717492913881124),(1857,9335065929974877429893),(1859,262463237744553761983627837444),(1861,247607956756593339174915981316),(1862,262470492037476332790507159556),(1863,855740560827670569),(1864,10201341976),(1865,118761685704851),(1866,454892702778335252),(1867,4058752127205888016406),(1868,4058752127205888040982),(1869,16980492503),(1870,8560118009301034123397),(1871,711654505246302225),(1872,7822122094977765023765),(1873,954848886466486293),(1874,116010960257179),(1875,130304879992992),(1876,7969898762884168753285),(1877,2028486098790218399601680219283477),(1878,391830761847857172),(1879,163423802254450953630540414980),(1880,119687567288493311217205314),(1881,990909029500002437),(1882,66498890031625530464845957),(1883,8117526774614708363397),(1884,391847256133091353),(1885,391847256133115929),(1886,2150187984958800258232302042628102),(1887,7969822190145161552008),(1888,463904850171043881),(1889,81915763957782),(1890,139625333820366856),(1891,382835107062530056),(1894,8301994210403196018821),(1895,9076653869361651949734),(1896,31133566525269388095316006),(1897,468429893160902701),(1898,16779165911),(1899,100617260572822),(1900,9076901570639759335590),(1902,1319612968828518444),(1903,1949759),(1905,1112492474403037348),(1906,3837251556495415607321),(1907,69823768090473733498855577),(1908,454910296507981849),(1909,8302025743299115614368),(1910,9334867734199890526232),(1912,3837283095438514528281),(1913,17613609726801645310645872814238875652),(1914,15089828501747556081668),(1915,137454927143102),(1916,824255500174753951),(1917,391843405828792327),(1918,68010194884602202508427409),(1919,828761848245551165),(1921,139104060448925),(1926,123616465476724470424158212),(1930,33249297426095923599286281),(1931,4021858607171692167176),(1936,555361594152593699966346006912925086269446),(1937,1139544861244358813),(1938,1393940871581444104355520597332455419044478980),(1939,1010191112317746775529590734914),(1940,140213118500505720982149428001397092171780),(1946,9334507411593541099561),(1947,9683563515261041362980145776082603870209303609348),(1948,100617462104230),(1949,727940178934492589958258294790),(1955,1139514621787815964),(1957,1013430876934635673),(1958,7969817686545534206100),(1960,14610330271413866733609),(1963,119688268305299409180672066),(1965,1026875694245969944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1970121 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc03a837501ad 0x8647578cd51006 0x39e48680e70422 0x17ac11a810f048d) (w 0x157c2b0835501ce 0x19d41958557096a 0x8c18680630cee 0x284047890d0b8a)) (q (w 0xb7c002802f02ca 0x21142c0809e80c7 0xc34410882510d2 0x24340038001024e) (w 0x17ac2c08e50813f 0xde2073c90d02de 0x214c435880b0b02 0x6c0108f3b109a))) (q (q (w 0x27c48680e70006 0x5dc3d684148007 0x256451383fd0f42 0x24744d38a21137e) (w 0x25fa001c1050006 0x39e4868e5f01d2 0x39c00d80211e75 0x395c7ab884f1136)) (q (w 0x190404f80030cee 0x18c2e386450c36 0x14486802f0142 0xe0b282df011e) (w 0xb442f584e9081d 0x2434017808f02da 0x189a031c2df000a 0x35fc04fc05d0fe6)))) (q (q (q (w 0xbc002815307aa 0xc9c78b40e785be 0xac442f84330faa 0x39c2f5825d1afe) (w 0x20fc31087770732 0x1ff440485530a8a 0xbc047806308b6 0x39e16f8005121a)) (q (w 0x35d40a9809f1cc1 0x39c2c081c10bd6 0x14486802f021e 0x59408282df011e) (w 0x27e01185c50006 0x101c3ea87f30e75 0x22044648467060e 0x18843bb85531136))) (q (q (w 0x396c1d782b11ca2 0x16040318e5f01d2 0x23c04f85a10bd6 0xb7c002890d005e) (w 0x8c2e2800302ca 0x1f54212841080c7 0x1ca448e89a7142e 0xbc00280630e46)) (q (w 0x17140b2810505be 0x126c3ad8b8680c7 0xff404fc4790fda 0x39e515895f14c6) (w 0xbc03189ad1246 0x59400482df000a 0x22541a681f080c7 0x22dc45d88411142))))) (q (q (q (q (w 0x12d40118679116a 0x23c03185370a72 0xb7c002890d005e 0x111a031c00302ca) (w 0x9bc208849f06c6 0x1e9448d817787fa 0x70650d87ed181e 0x26aa108c44b0935)) (q (w 0x1ddc22f87f30382 0xc8444f80e9075e 0x8c082890d1756 0x23c01781650166) (w 0x18c0b582df000a 0x1e8458140238006 0x28843ea83fd0722 0x1ca448e89a71c8e))) (q (q (w 0x22843bb42198e46 0x13bc22f88910382 0x1edc00380e9075e 0x12d433a8677121a) (w 0x23c05982190046 0x5ac2f581050b8a 0xbc0b2800300c6 0x2ca011c2df000a)) (q (w 0x23c0b280630fe6 0xb7c002802f0006 0x18c01189aa80c7 0x26b2011c2df005e) (w 0x190c32080ff01ce 0x1430d890d1ca2 0x2416f802f011e 0x18e01185c702ca)))) (q (q (q (w 0x26ac490896f1435 0x16846b783730fe6 0x14486802f0c8a 0x17ac01185c702ca) (w 0xb7c04780630b02 0x18c29b83d70006 0x24002890d005e 0x171c30d863302ca)) (q (w 0x18e16f808f0046 0xebc3bb845f0381 0x722073c10501d2 0x169428e41c18f6a) (w 0x26aa0e4c01b1ade 0x72409387f301ce 0xac475e81c110be 0x226c4528291056a))) (q (q (w 0x3d5c5d588691046 0x2cc2f586450c82 0xbc031816b0cee 0x186c0b28005121a) (w 0x23c00180230b8e 0x291c49f400385be 0x18e1c887a10c8a 0x269c7238a211462)) (q (w 0x8c2e38003123a 0x2416f802f000a 0x9f41b982e88007 0x35a011c3c3092e) (w 0x1d451a824306fa 0x155c25a85610172 0x171c2a283451afe 0x116c5c3881d107e)))))) (q (q (q (q (q (w 0xb8c72f87fd1ace 0x396c4088d030046 0xadc1fe825708f2 0x28c44d6892312be) (w 0x19c433787f50142 0x2434017808f0ce6 0x41400482df000a 0x97c48140238006)) (q (w 0x17aa03aca71122e 0x38d411740b982de 0x2e846c340d78fda 0x39e1cf87a908e6) (w 0x87450d826f1386 0x1fcc4d581659242 0x1b3c16f8005005e 0x329a0e4c0230006))) (q (q (w 0x9bc49c42438896 0x90c49c429184c2 0x5dc3f642e99372 0xa44186c61f060f) (w 0x242c12189008657 0x1e8410e82e90656 0x103c33c42e99eb6 0x8c209858109ce)) (q (w 0x171c04782e3116a 0x24346818e5f0c8a 0x204416f802f000a 0x72400182b71cb6) (w 0x86c067821485c7 0x17ac2ab85610426 0x5ac19083df1772 0x24346818e5f011e)))) (q (q (q (w 0x204416f802f000a 0x171c17182b71cb6 0x20446818e5f0c8a 0xbc0e482b71cb6) (w 0xc16f8005121a 0x28840318218819f 0x33c48e89a71c8e 0x41416f802f000a)) (q (w 0x54c5dc89f480c7 0x1740de81b30c1a 0x20443fe883f1afe 0xadc1fe8e5b1a06) (w 0x248c50e80b314c6 0x8c03180a1135a 0xbc04781050006 0x2416f8005121a))) (q (q (w 0x262d586968007 0x4e40958c431259 0x1a0a011cb77026e 0x242c480839f165e) (w 0x3d6c10e82e90046 0x265439a892a8047 0x2dc431980231212 0xb7c01780050b92)) (q (w 0x125a011c0030fea 0x112c23c82ef06e6 0x144c5528a97004a 0x6cc0db805d0a36) (w 0x18e14883fd0b96 0x126c0618449071d 0x11e455d8ab50c46 0x4ac49c8925002e))))) (q (q (q (q (w 0x59c03181370272 0x16042bf85eb02a6 0x243401782d11ca2 0x23c6cf85cb000a) (w 0x17243fa82910c82 0x8c5b883fd05be 0x1b744ac40178006 0x2dc41fe8017127e)) (q (w 0x85c1d740178006 0x3af2031c39b049e 0x23c16880d31b92 0xb7c002890d005e) (w 0x24fc09b832a8167 0x17ac03180b3142e 0xff400b816b0cee 0x23c6cf85cb0fea))) (q (q (w 0x17243208b7105be 0x145da80030046 0x3c46f401785be 0x2ec0e881cd0167) (w 0x23b455d822d0b5e 0x11e42f5806f02a6 0x25242bd85811cc2 0x23c002890d1ca2)) (q (w 0xb7c01789a71342 0x30c03183208187 0x1a4c306899b0972 0x269c56a892b0d2a) (w 0x190400b89a11212 0x172c6cf8b710c66 0xbc3fa80230b92 0xb7c0478005121a)))) (q (q (q (w 0x2dc07740178006 0xbc04780170142 0xe00182df000a 0x382200bc7a1148d) (w 0x5a40f485eb0692 0x224c40180b50572 0x8e44e8e51155a 0x318c03a821d0935)) (q (w 0x10cc21580230cea 0x270a031c90d084a 0x1ab43ea87b105c2 0x243444e8803043e) (w 0x1400185c7038a 0x3c9405c40a185be 0x59435686cf043e 0x28433a86210faa))) (q (q (w 0x484087890d00c6 0x171c4d58b19038a 0x23c00187f50fe6 0x18e16f8005005e) (w 0x8741768373093d 0x11401f8c6300ea 0x160433b85eb02de 0x1fd43f989ab00c6)) (q (w 0x23c01780050242 0x3b4c21a404585be 0x14022824680c7 0x91a022c5c905be) (w 0xb7c00280450c8a 0x306c3458204808b 0x98409b844b0786 0x236402240a18d4a))))))) (q (q (q (q (q (q (w 0x1a9c20387d4808b 0x188444081f108ce 0xadc75e8f210cea 0x1c72d83af0562) (w 0x17240e28005121a 0xc02285c71632 0x2d616f808f0b02 0xf7c14086d105d9)) (q (w 0xad410f80430732 0x49c72f88231c72 0x13042d085eb016a 0x243401785c90b8e) (w 0xc02282df000a 0x2ab42308e50816b 0x24846af8940816f 0x1a9431987f31356))) (q (q (w 0x2d416f8005005e 0x70423240b58006 0x243440186a70e72 0x243440184648173) (w 0x1dc421987d48187 0x2e415986b10186 0x3ac4d540b9843e 0x1fcc21280c39242)) (q (w 0xbc44e86210faa 0x714356827d020a 0x2e44868803011e 0x171c5b8810f0242) (w 0x1405a86451632 0x33e022800305be 0x1dcc1ec834907a5 0xac432287d50fe6)))) (q (q (q (w 0x8547a880c281df 0x3bc21281ef03ea 0x162433b85eb02a6 0xac406785810afe) (w 0xbc4018eb110b6 0x4140e2808f121a 0x1aac0e0828104fa 0x43c09080b90d5a)) (q (w 0xb7c0028b1916e2 0x11405a86450b8e 0x19d443e40c38006 0xbb43fa8cb90046) (w 0x1dcc2c080430faa 0x38e415a85eb07be 0x1ab40e080c302da 0x48405c82810d56))) (q (q (w 0x2dc458c85c7021e 0x243404780b50c8a 0x1140e282df000a 0x41477f40238006) (w 0x24fc3228b710faa 0x32c41fe827d0142 0x1c8c394891d134e 0xb7c01780050046)) (q (w 0x113461e40238006 0x318c59d8c4106b2 0x2cec624835907fa 0xd6c19640458ce6) (w 0x1724082810f008a 0xb7c0478005005e 0x11600180230d4a 0x87413e844d0785))))) (q (q (q (q (w 0x2cec4018359043e 0x28648686731d62 0x2d659d8eed07d9 0x7cc4e284811455) (w 0x26b205cceed1b5e 0x312405c80c386b2 0x200c10f82b904fa 0x2d433b8675113a)) (q (w 0x114050c0a1121a 0xbc04784c1097a 0x8c00182df000a 0x1162e385c9020a) (w 0x1c0b38f2906a5 0x38241a4885e816b 0x17ac1cc83df0502 0x38e415a821f0572))) (q (q (w 0x224c05a880302da 0x19c43378eb11132 0x2e66668ddc816b 0x2e4067c6a91359) (w 0x3af433a80ff00ea 0x17ac15b845f0b02 0x59c72d83af021e 0x3b42003c90d000e)) (q (w 0x54415b834b191e 0x27c51540b98d3a 0xff42c280ef92be 0x2e40678c4900ea) (w 0x227205cc6a505be 0x21ec05c86770cea 0x2e2067c4bd121a 0x2dc42b867510f2)))) (q (q (q (w 0xa042c08e090692 0xae42f5839907be 0x5b471c82b5043e 0x1c06788931006) (w 0x12f448684c1016a 0xc2e48b190b8e 0x23c0178023008a 0xd62003c2df000a)) (q (w 0x19cc31f8b3b08b2 0x183475440458c66 0x5ec0b98c1911a6 0x324c1378c4b125e) (w 0x28205acc49043a 0x172c082810f0242 0x30c22c80b50c86 0x1c02286330e42))) (q (q (w 0xbc00186a50046 0x11616f8005011e 0x2865f2853f0935 0xb7c047867d000d) (w 0x2de1bb85ca816b 0x18344fa8c1909d2 0x5ac33b86930bd6 0xff4321892f04b2)) (q (w 0x186c352890d08b2 0x9bc0018045011e 0x2d439080051892 0xbc01180070c66) (w 0x114c6de40b985be 0x19dc08283771256 0x9dc59183ad173a 0x26b45e8860d1336)))))) (q (q (q (q (q (w 0x2434624826f0172 0x114352808f000a 0x18cc05a87210006 0xb7c0178023000e) (w 0xe7c53b8682800f 0x54469404587ea 0x169c39f800f016b 0x1d6457840b98b56)) (q (w 0x285407fc7a5019f 0x4862b489dc821f 0x9bc4ac8673142d 0x23c1fe858504ae) (w 0x1448e80030d4a 0x28c416f802f134e 0x241a001c023000e 0x1512002c0030332))) (q (q (w 0x326408584bd1e1a 0x1e2e785c90b8e 0x1f9a011c2511281 0xe7c73c402f8f16) (w 0x96c12888e4811f 0x546223849a824f 0x11e41cf87a91742 0x2a24481890b00ea)) (q (w 0xfec23c821082cb 0x2efc108416984a6 0x54c06683fb18c6 0x270a066c1170756) (w 0x298c077408f811e 0x160406685ea81df 0x17242e384bd1ca2 0xc2c15f40cd873a)))) (q (q (q (w 0x13b4404843710a6 0x1ddc34e8a6b0db2 0x318c3f6416f8d3a 0x1724074816f0e9e) (w 0x1a7400187770b9e 0x126c1c08b8681d3 0x3a61d580e882df 0x3ba047c08f1451)) (q (w 0x3a404787f307f6 0x59406685410c42 0x23e73680050006 0x126c066c43d0e79) (w 0x1d423c80e9893e 0x250a077ca931206 0x5964af8a1d02d2 0x313442f83d11171))) (q (q (w 0x21bc03187d50e72 0x1ddc3fe88090732 0xf3c016869d09da 0x117c074406382c6) (w 0x1240d183df0462 0x5940318f251df6 0xf3c01683ab07f6 0x45c5a285cf02c6)) (q (w 0x171c25e85c90216 0x12f42c08e510c42 0xb407785c7168a 0xc736808f079e) (w 0x1dec6324063800a 0x1a0c17082930892 0x2ed4491408f873e 0xfec04789c281d3))))) (q (q (q (q (w 0x6663f98a1c82cb 0x27120e0c3fb011d 0x140b281c10fe6 0x2c6400384be82cb) (w 0x3a40b281c99ba2 0x18e03186750cee 0x17240b2c11d0d21 0x1722031c06301d2)) (q (w 0xe0423d41cd823a 0xfdc239849f0936 0x26840f7c26903d3 0x7c608e8b1b132a) (w 0xc1a0fac30d1311 0x84650d895d08f2 0x287473d847902dd 0x7d410887f312be))) (q (q (w 0x2c4a0b7c19700ea 0x257423c8ab5019a 0x39b45ac816e819b 0x5be031800307fa) (w 0x2502108c3931c71 0x26ac4ae81230dba 0x48c36e8928842b 0x27d210bc94712f6)) (q (w 0x2c643f98a1d12c2 0x5bc0018217042a 0x18c0cb8e6d00ea 0x1004573416f820a) (w 0x5bc2e442178006 0x14520b7c063042e 0x387a10bc5810afe 0x2d640fa42198422)))) (q (q (q (w 0x86e001898904de 0x93210ec26f0619 0x127c25082538892 0x111c126849a84b3) (w 0x96612c8381070e 0xace50d827784de 0xacc3f982771439 0x25f210dc3fd0436)) (q (w 0x24a470f87350422 0x7142e48c030a8a 0x2434001899312f6 0x300c14841c5832e) (w 0x27ca159c67315aa 0x4144b087f31632 0x19cc15985c91cde 0x258458c89f48567))) (q (q (w 0x117215fca1d020a 0x1722168c7c3070e 0xacc50e826f057e 0x19dc33a821b038a) (w 0x1004031816f0ce6 0x19cc031821b038a 0x18e0b786750cee 0x271c08b844b1281)) (q (w 0x5be0828a231242 0x248c4e381171999 0x97c49241c5944a 0x5ba10dcbbf1272) (w 0x4140e280050fe6 0x5be2e4800500c6 0x2ce00a80130165 0x126c25083870499)))))))) (q (q (q (q (q (q (q (w 0x5960b280e8838b 0x2b9a0b7c5c902de 0x9343f542b38006 0x11243c4878f057f) (w 0xa6c3d089c70792 0x662171c4011446 0x1004082821d0ff2 0x171a0ccc10505c6)) (q (w 0x8544b089f30386 0x25041308e6d1436 0x65c48689ab0246 0xa420e1c1050802) (w 0x87656a82158246 0x5bc15981990385 0xa463fc81c380c6 0x250a171c7f31359))) (q (q (w 0x1fcc174c95f0dba 0x6c42e343078802 0x1fcc50e896113ea 0x243418386770cea) (w 0xb8c0918401032e 0x6640e18291043a 0x5bc159810500c6 0x5be3f988d280c7)) (q (w 0x1faa031c0630b91 0x3d1c58e41998f1e 0x6c64968c631296 0x38e43ce844d1a31) (w 0x17ac00382350d52 0xb40d881630b8e 0x45c08287bb05c2 0x1c35441c38216)))) (q (q (q (w 0x1f1462481c307f6 0x387c7934007800a 0x47448581c38422 0x1eec170802d000e) (w 0x19cc338866f0b92 0x32b40f8400780c6 0x7c608b87bb05c2 0xf3458d86dd1291)) (q (w 0x86e08b81050436 0x2c6a0e4c6750391 0x8d608289a1094a 0xfec10d86770391) (w 0x1f1462481f1046a 0x24020e4c6a5000a 0x4740918917094a 0x172435281050392))) (q (q (w 0x125a003c063000e 0x24ea0e4c3190e7a 0x11344e389570dba 0x45c08e819b07f6) (w 0x19cc00281051d22 0x7c603180070b92 0x170c13a81231891 0x2c6a10dc1050f8a)) (q (w 0x170c4d189a110e6 0x343a11ac11d020a 0x45c11a844d138e 0x17243e281050436) (w 0x1403185e303e2 0x20b41e64007800e 0x13b42a28e1f12f6 0x171c4c68a6b097a))))) (q (q (q (q (w 0x31043f687a50e9e 0xc4a3825708f2 0x19c43398197121a 0x1cf20f8c1050cde) (w 0xf0c1e3837b0742 0x1cf210dc79d089a 0x2ad40e282358882 0x10044a4827584ae)) (q (w 0x48c0e181b08523 0x7c4200821b0522 0x1c0cb890d020a 0x19cc03187bb05c2) (w 0x6c62e4866f0ce2 0x70e00780151185 0x1a5c32685a70e7e 0x260c3068bd11736))) (q (q (w 0xc4c4826f1632 0x93439e849e83e3 0x71422884410567 0x86c10ec21d060f) (w 0xbe2185c401020a 0xa4c2df87610dc2 0x1a8c3f38311070e 0x6ac334854f187a)) (q (w 0x4dc0e2857304de 0x1134539821b1532 0x6ae20087bb0f3a 0xc362008ad5060d) (w 0x1722190c26f060d 0x1c0d881f10616 0xc29441b180c6 0x10043fc80cc83e3)))) (q (q (q (w 0xc1c12b8a9c8617 0xa44588832b8802 0x1c33981f10616 0x114c791429180c6) (w 0x5dc4bd81231252 0x9343f685c9020a 0x262c4c487990282 0x93424c41778006)) (q (w 0x6ac53281410e7a 0x8720d5c401089a 0x5dc0d585c90802 0x18c2e181b10522) (w 0x1efc23e4007800e 0x115c39e860f14ca 0x1e742268e4d0702 0x126c234873c80c7))) (q (q (w 0x1cf461541778942 0x6c60bb84410a7e 0x36f210ec1531771 0xa463dd87df0f32) (w 0x393a185c779153d 0xe9421183e70442 0xd263d4831704aa 0xd2e1fa83f30009)) (q (w 0x378a1a6c7191795 0x4c05a43538e2a 0x18345a440b5801e 0xb0636982c086ab) (w 0xd6e48b811d1341 0x1d6439b865b11b5 0x1e945788c410eb6 0x11fc06b43758f76)))))) (q (q (q (q (q (w 0x35e2ad82550f4a 0x26aa1bbc4851b69 0x24221bcc921023a 0xdee58d89010246) (w 0xa4206bc37701ad 0x3bec324437f8852 0x1a1cec11b0346 0x5a44dc43ad8cfa)) (q (w 0x3bc5a2892d1296 0x39442c080050006 0x1c320802d0c36 0xfec134825881df) (w 0xec600289b902d3 0x55408d8efb08b5 0x5560b58a4d0346 0x46c1e9c8171679))) (q (q (w 0xebc1ef80491006 0xc5a281550426 0xec45da815582d6 0xb433b8545113a) (w 0xec6003861b0c82 0xec449681551201 0x3bc33b889d0a8a 0xb4003861b0c82)) (q (w 0x33343458dba81df 0x172c082826907f6 0x2d142c08ccb0aba 0x27144918a1d1286) (w 0x1c30d863301de 0x3942077c005005a 0x58c0cf85810466 0x27144918117168a)))) (q (q (q (w 0x186c07786450c86 0x172a077c02d000e 0x29cc07743b18982 0x3be1d680070c66) (w 0x18cc49c8acd1ce1 0xf54322872087ab 0xf561d680070c66 0x4dc131882d03e9)) (q (w 0x7d632280031252 0xd4e3d0829b06a5 0x7d41ebc3ff04ed 0xf5407783ad000e) (w 0x18cc0018d9083eb 0xf540fa83d7000e 0xeb473740ef81de 0x1c319872103eb))) (q (q (w 0x2cbc5a543d5875a 0x24a409b82630d06 0xd2c1cf8003000a 0xf5432280ef0382) (w 0x121ebc0070c66 0x7040018993008a 0x3bc003863307ae 0x15140aa8e50808b)) (q (w 0x186c31e86411eae 0x3be5a28581000e 0x19fc31d839d0d01 0x2d142c081630c36) (w 0x2934134837a82ab 0x3bc0aa89a10462 0x70600389971212 0x332c148855d18b5))))) (q (q (q (q (w 0xe7631981e708a6 0x7041ce8b1b07a5 0x160407789ad02aa 0xc4848b4502c6) (w 0x1144cb80070c36 0x10fc22782b282ab 0xc4bd81c1838a 0x554322892b04c6)) (q (w 0x114003863d1342 0x98e0aa8003105a 0xc32159c0bf01b1 0x26b4001897b0cf6) (w 0x1141ea815504c6 0x98e1668e3482ab 0x554061804517fd 0x10c03b4045808a))) (q (q (w 0x68411c84b70982 0x5740cf8b3d0bd6 0x186c7ab8e51102a 0x1de2e586410c7a) (w 0x200c1d781c7049d 0x8641db85cb004a 0x55641a82110726 0x71e40b81631679)) (q (w 0x157430d82491995 0xc4e981c70b96 0xe760ae8e2a8493 0xd6c0e3824903ee) (w 0xc1d689d3122e 0x7d402283ab000e 0x7de1958942838f 0xeb450e82c31371)))) (q (q (q (w 0x387c2e5424983ea 0x394433c855d1176 0x55445643af8c36 0x186c1d781eb1166) (w 0x100418341558422 0x287449c826107a7 0x200c33b889c87ab 0x1004183824f14e2)) (q (w 0xed42e5802503da 0xf540918643154e 0x287412482110726 0x65c48683ad1312) (w 0x186c00181f5038e 0x24b20e3c045000e 0x71a0fac94b0452 0xb82114c00503de))) (q (q (w 0x24941fb8a850f1e 0x17ac0a981f50452 0x1431985e30b86 0x186c3208e510b02) (w 0x7d60e3867b000e 0x7d2114c83f051d 0x10e20fac04513b6 0x92c1ca80d5063e)) (q (w 0xedc1dc8877107a 0x9400f88b3034a 0x15fc2c481eb003a 0x2e5c00083af0b96) (w 0x19ec0228007023a 0x21d44914001838e 0x7c4ed8000803f 0x242a000c04503ea))))))) (q (q (q (q (q (q (w 0x2e5a00fc90103de 0x2fec59e80770762 0x1c001811d02ba 0x19dc0e3867b008a) (w 0x140e38001003e 0x1de12f894a8003 0x31043f687a51c69 0x252c4e284791576)) (q (w 0x2aec13187ec81ab 0xb0c4af84831cea 0x17ac0a980d581aa 0x186c4ed8e510b02) (w 0x11400281c70cf6 0x1c00086430c8a 0x242c161892283d7 0x926119819e83eb))) (q (q (w 0x7ac0fa824b82ba 0x1c00081230c8a 0x7044964001808a 0x1cd449441eb92fa) (w 0x24b413081ea84c7 0x7a4131431f950e 0xe561378003063e 0x5dc17082d1093d)) (q (w 0x1f141ca82d188e6 0x98c54380450756 0x41378003063e 0xb0c1964395838e) (w 0x65c001831f072a 0x10c1d743958002 0x85e10b851d0a2a 0xeb6000826f038d)))) (q (q (q (w 0x264c4be8cab128d 0xec618389c4875f 0xf564c982c312f9 0xf541d882c305a1) (w 0x41d58003150e 0xe54322804503ce 0xed2000c3ad000e 0xb4610b85c50fa2)) (q (w 0xf745dc84631c65 0xb440b58a551756 0x1a5430685971306 0x19ec31980030d26) (w 0x9bc32083930422 0xf3c01680ef176a 0x71c00380450002 0xe5620081c085a3))) (q (q (w 0x2a9c3fe842f0451 0x171425b84b91aaa 0xb4728857f042e 0x85e320861b079e) (w 0x85c114c3951265 0x16042f581671ac6 0x186c31980031ca2 0x9bc32082110cf6)) (q (w 0xf3c01680ef176a 0x71c00380450002 0x8641da40ef85a2 0x186c33b85450fa2) (w 0x19041e7802d0726 0x114000800701de 0x2134160877681df 0x44410c8801117e))))) (q (q (q (q (w 0x11842ae85cb024a 0x332c1ee85eb08c6 0x55433b816b14aa 0x1c30d800301de) (w 0xe4c10881c70cf6 0x11400083cf005a 0x1ddc355828e81df 0x116c3fe88bf107e)) (q (w 0x109c0f6842d049e 0x2a9c1da85cb004a 0xb407781230c8a 0x41e782110726) (w 0x1c30d8003008a 0x1e11a8ef88003 0x3342022c1530bd1 0x30c2f487f902a6))) (q (q (w 0xfdc4ca40c38fea 0x406140ef87f6 0xe041c383488187 0xc5a0aac4730932) (w 0x1eec0aa8451008a 0x178c485892308e6 0x7345448923060e 0x71e00280030fea)) (q (w 0x1eec243845302a9 0x7b648589231202 0x5743fc802312b9 0x1cf46bd89428047) (w 0x2ae41d28307062e 0x57401183b118c6 0x178c0f685e902a6 0x71c31f863d000a)))) (q (q (q (w 0x24b2011c0010186 0x124424a895d1936 0x2a240ae87f907ee 0xbd45638dbc83db) (w 0x29b424e879905ee 0x24b44e289b308a6 0x138c0f68c6307ee 0x276c2e585e701a6)) (q (w 0x17a408e815d02b2 0x18f431f80231512 0xc0e386330c6a 0x178c30880050002) (w 0x8e061867b0b86 0x40118e251d21 0x30e0a9874c8047 0x25ec4be81c78bd2))) (q (q (w 0x16443f341ed8006 0x270a10cc50b042f 0x93e73682358586 0x2f6418b42c18ff2) (w 0xcac58889aa85a3 0x17a40b58e6d019a 0x1dda066c4010ff2 0xbd622d86ab12b6)) (q (w 0x401180cd0581 0x32fc17a402383e2 0x3362e583b7076a 0x79c4dc826903d5) (w 0x7ae00f891683cf 0x1da0f8c0010bd1 0x265412c82c182ba 0x83a17ac9b91216)))))) (q (q (q (q (q (w 0x24240ae84730332 0x54c17a87a90186 0x14077802303e2 0x38945da8c4881df) (w 0x2652077c00101de 0x7b40e389b904ee 0x1a420ccc003105a 0x6640f681c7861a)) (q (w 0x11e41bb81508333 0x9bc0a9816b128e 0x20b44c4897b0bd2 0x29c412c41518006) (w 0x2d3a0f6c5e902d6 0x1f7a0f8c7a50eb6 0x7b2107c79d0a86 0x6640a88003105a))) (q (q (w 0x71c000802301de 0x4077819902a2 0xa6c1a640ef8046 0x6662b4852e82a3) (w 0x18e42728def016d 0x3d5c53140b78c86 0x9453684971006 0xed41db84eb084a)) (q (w 0xe1c1c88781142a 0x39d41688a85059a 0xc4c489d307ee 0x120c2e581cd0c66) (w 0x9428941c792aa 0x5640e385e683db 0x26e40a9815d02c2 0x245c1ad8e250bd2)))) (q (q (q (w 0x8c07783ab0002 0x28742288498838f 0x11cc16883871cde 0x11400189890802) (w 0x1ddc3558f3684ef 0x179c01287cb0c6e 0xed460185c90b96 0x287408282f5954e)) (q (w 0x5ac538830712ca 0x17a413b89b90726 0x178c2e18401008a 0x116001898913a6) (w 0x17241db80cd03d9 0x1140e341ed8b96 0x11600080ef0046 0x7e08e8123003d))) (q (q (w 0x1dda0e3c1e71259 0xed41db87cb0d56 0x54c6318ab883cf 0x9479b427782ba) (w 0x129c1da83b703ce 0x71e13b81c683cf 0x24b44a58c630d99 0xfdc4d942f787ee)) (q (w 0x79c1c881c705ee 0x7ac0ae815901a6 0x8c0018c030c6e 0x172c2e48633094e) (w 0x7c00085e902a6 0x71e0778045000a 0x7ac06ac15d01a9 0xb041d841e782a6))))) (q (q (q (q (w 0xe440f641eb9216 0x129c0ac8277016e 0x552023c5c9008e 0x248c3dd830708a2) (w 0x178c0f582d1008e 0x2a2200fc153003e 0x71c0f3801f01aa 0x17a40a980230006)) (q (w 0x3bc02280050002 0x127200fc0010bce 0x11e23d81cf0e7a 0x300c0f680b70b91) (w 0xddc023890106f6 0x1d463485e7045a 0x54c0b581671206 0xe4c108802d0bd2))) (q (q (w 0x400f83cf1c4a 0x1407783ab0046 0x7e0f48932800b 0x3d6c70e87351279) (w 0x13a44018f571632 0x243427184e709ca 0x258400f85e7032e 0xc543831f04c6)) (q (w 0x49408881050002 0x14077812304de 0x1974009401f808a 0x187419980c70416) (w 0x73c0e8849d04aa 0x8b43f6859508f6 0x24a423c8abb06ee 0x9bc1144047928e)))) (q (q (q (w 0x3aac3d98776816f 0x3d5c2e38b1901a6 0x11c1aa80b709ca 0x200c0a9816b0bce) (w 0x7c1c982110bd2 0x65c48680010006 0x9bc0928111020a 0x11400280ef0246)) (q (w 0xc7c243832c803f 0x2de1378197150e 0xe52063c2e706fd 0x5ac02381f704de) (w 0x7c05b85e902a6 0xc082812304de 0x1402280ef0002 0x11e0cb8246803f))) (q (q (w 0x2de2398387093d 0x140778c03008d 0x11c1c982f4808f 0x243407780230002) (w 0x8e00f8005032e 0x25f44c9826f090d 0x1d8c3574047950e 0xb42069c69d191a)) (q (w 0xec42f48153016e 0xc543804704de 0xc8c0668e8a808f 0xed42e485cb004a) (w 0x8442f48167154e 0x7c01180470726 0x11407780010006 0x60028197121a))))))))) (q (q (q (q (q (q (q (q (w 0x23fc2d485af0169 0x7e32f80c6800b 0xfaa011c0130385 0x1e4c4e84045873e) (w 0x3852023c71707d6 0x73c0e440b7859a 0x2ba066c209018f 0x81424b8575071a)) (q (w 0x31e0638319019a 0x5da03bc0771371 0x11345d44007800e 0x108c12a40cd8f3a) (w 0x1e12f800681ab 0x299438c873d0605 0xe1c18c40ef8536 0x110439e853c8223))) (q (q (w 0x1f417c412588a2 0x18346fd4167858e 0x3a7415682fa82ef 0x11e56780468387) (w 0x12920e3c4250769 0x1b6451341c990e6 0x1c9c39282af059a 0x263c04789be839f)) (q (w 0x269c4df834b0006 0x2364000408f8002 0x414526891c83a3 0x96410d81ab0462) (w 0x263c2e181d11462 0x23c00089a70006 0x269c001898f07f6 0xe4c723408f8002)))) (q (q (q (w 0x26fc0e78bb083a3 0x263c170878f03a2 0x23c0e889bf0006 0x7444df83f70002) (w 0xc000898f011e 0xe2bb803a8003 0xf9c17c833117b1 0x24e408b8916811f)) (q (w 0x249408b8902839f 0x28f455880c683a3 0x15a434a40c78896 0x7a63a1825483cf) (w 0x18a0f5cb4104a9 0x13ec56341ed84de 0x196c35141f78e2e 0x35e45e181ea840b))) (q (q (w 0xbfc181835d0a86 0x7ae14d80930e32 0x846044807d11a5 0xf0a114c9690d89) (w 0x3ac2123c1370876 0x33bc1ed42639006 0xb060248970855b 0x1b24362803712d1)) (q (w 0xe84149825485a3 0x1b6217ac3c70786 0x12aa17bc7530576 0x520a8c15113ca) (w 0xb42186c64f0cba 0x1aba18bc9c71786 0xa6c771431f8f9a 0x193432d80b28657))))) (q (q (q (q (w 0x58403081a0865b 0xa7426886c68667 0x134400183498e32 0x16041604003853a) (w 0xb062f585e907ba 0x21f21a5c6ab0b95 0xfdc6ff434d869e 0x70613481c086ab)) (q (w 0x12821aec47b0389 0xd721bbc26108f6 0xe0424f435d84c2 0xd76130835d08ee) (w 0xdfe1c4838304a9 0x29b21c1c7171bed 0xc3a1c4c65f0852 0x1eec0aa43958646))) (q (q (w 0x29b20aac3f70362 0x10a43ef43ad884a 0xb9c32687368763 0xb9e3dd8c4106ea) (w 0x49425081110935 0xd7c307411184be 0x14e0298504824b 0xdd634e82850d61)) (q (w 0x1fac1ebc1410499 0xfae2298a6c87d3 0x2821fac2451641 0x2864a7847104be) (w 0x24c21a3c3471361 0x932205c3b9120a 0x2bac54c849b066a 0x1d82207c45304c2)))) (q (q (q (w 0x97c4a3441586d2 0x126c1188a4c8857 0xed475d842508be 0x1b22219c11d0726) (w 0x1baa21ac4d1054a 0x934620443780aa 0x1c0448c84398282 0x448d87a51242)) (q (w 0x113e5ea8d68887f 0x250222bcaff1305 0xc0222cc9290e1a 0x1e9421c445d8e7a) (w 0x250223ec44f08cb 0x12063fc847f9622 0x120e50d87011425 0xd74183826f0902))) (q (q (w 0xc8450d44818802 0x119424044858802 0x12463ad86e88903 0x28a2240c48108f9) (w 0x1fe451444958e1a 0x1004183826f142a 0x10fc2408495131a 0x1c34490443f8002)) (q (w 0x1c344bd4481920e 0x12544c644a59356 0x307223ec47d092b 0x6ae2e181ab08ca) (w 0x26940f58c25143d 0x11f40d5840113de 0x43e2843f1892 0x388c23289ec8357)))))) (q (q (q (q (q (w 0x6ae00081ab0a1a 0x2f5a0f5c3630ec1 0x1eec33985e905c2 0x100413a895d090a) (w 0x1bf437c89211322 0x2ba0d5c1ab0002 0x9340f840af8c3a 0x1a0f8c53f08a2)) (q (w 0x1194511400787ee 0x1c3438382df092a 0x1da1b1c0010dfa 0xfa221fc16302ba) (w 0x119460f447d8f4a 0x269a232c1551476 0x100c21940c5818a 0x1f144bd83d50586))) (q (q (w 0xf560d58363032e 0x117c319894d0fd5 0x10ce3dd8ebb039a 0x10cc60e847d1349) (w 0x11f60d580010f76 0x11f437c84331355 0x178c23281ab0002 0xf540d58001032e)) (q (w 0x10ce352844e87ab 0x29cc10d863316b1 0x4219846587f6 0xf5c17984948867) (w 0x26444c587bb0df2 0xf54000843308ca 0xb140e142f386c6 0x1be44d541c387ee)))) (q (q (q (w 0x290c0f88363934a 0xf56212844d0002 0xf5416181f11475 0x6ae0d582f30002) (w 0xbce51186f9143d 0xc5a1eac345068d 0x124218bc3fb0536 0x10ce3d282550ede)) (q (w 0x7a20fbc08103ed 0x199c3ed41e98f7e 0x17c0d144658e82 0x1f7c0f487e088fb) (w 0x4843ed41e98852 0x9543a387e08243 0x197c0f444858852 0x12463ad8b9083d3))) (q (q (w 0x170213fc27f0765 0x108c080c1010c5a 0x31ba254c3a5101e 0x18045bc44b58066) (w 0x12fe2fd8e82897b 0x1caa022c3f30089 0x181453f44c187fa 0x86e1fd821a898b)) (q (w 0x119221ac7a10869 0x129c4b844658f32 0x976253825c89cb 0x962077c3fb01dd) (w 0xfec031425987f6 0x7b620081ec80c7 0xa1aec40106b9 0x100413a4003811a))))) (q (q (q (q (w 0x6c61fb81b084eb 0x14820f4c79903d1 0x129c75e44e98f46 0x39e1f880e6894f) (w 0x542063c3fb018d 0x1e8418b41518f42 0x13ae15d8e18862f 0x9da277c6f7160d)) (q (w 0x97c04f4277879e 0xa4632f8290813f 0xb9a1bac6f706e9 0x32c474042e78f4a) (w 0xb064b582c08a23 0x972289c6f51c61 0xfe4243425d8086 0x1486135876a890f))) (q (q (w 0x31a29cc6031dcd 0x1c0406940c784a2 0x14ee0388e3c81a7 0x1a62cc80691d19) (w 0x69e3ee81a70941 0x14f63c1878f07dd 0x15062d585a7001d 0x1c3c28a80690a31)) (q (w 0x151663b8a9880d3 0x24422a9c3870d45 0x45c4944557966e 0xff42c24559920e) (w 0x1bf44c8455b84de 0x1c3450d455d8df2 0x35f422b45619312 0x193404e445795fe)))) (q (q (q (w 0x1c344e1409d9a62 0x31ac12a456392fa 0xbca2c2c79d0a86 0x1c044a042f3984a) (w 0x24c4f945899276 0x1be44f745999242 0xa1420545a193e6 0x16963de89dc8817)) (q (w 0x16fe32886610045 0x295a2e2c1f114d9 0x173e3cd87bb13aa 0x10947a383d50a7d) (w 0x1796169825487ab 0x183e326865b119d 0x1846350871315dd 0xf564df802d07a9))) (q (q (w 0x49624d81250941 0x2da230dc35f04a9 0x24d2310c2cd0f5a 0x217a311c6570cbe) (w 0x2b02213c427085a 0x12ee1458cbf0976 0x574050806d11cd 0x8c40cf81a502a6)) (q (w 0xfdc088872d0362 0x5560f881548143 0x31020d8c6570b89 0x19941d8462598d2) (w 0x1d7437643b18f36 0x18b630389ae8c4f 0x134c00980150955 0x10c272463589b2))))))) (q (q (q (q (q (q (w 0x7260e4893489cb 0x23b20b0c16108f9 0x6c449c447d847e 0x18b44f041b18f36) (w 0x24e449986570c0e 0x17ac33884e48c6f 0x133c30a44e58bd2 0x18f60b18b508c73)) (q (w 0x16a312c7a50c49 0x140628086ed0b2a 0x18fe096813b11b9 0x49205ec0bd01b1) (w 0x4a092c97d07aa 0x32021eac5650b1a 0x47c404416d82da 0x1fb208fc427021a))) (q (q (w 0x14fc24484278ebe 0x1e1c3c482aa8c83 0x19965eb85e88557 0x9d4161895d0ce6) (w 0x329233ac7f91322 0x10941d983b9072e 0xae4399855f1532 0x6ac5c28285198e)) (q (w 0x19442db85d68573 0x1ea433243b38f36 0x19964ae8c410ce6 0xadc1ee815301ad) (w 0x95c24389c30726 0x288c1eb81410cca 0xae6286879b0572 0x270c33bcbd714a5)))) (q (q (q (w 0x3104154845f08f2 0xae433cca290f4a 0x17b215cc6750ff2 0xb0c4ae867317ae) (w 0x17b613a8a2909ce 0x17b42e286330d09 0x9ac33988fd0b3a 0x9d4183895d0462)) (q (w 0x16764f9879b0802 0x288c5f582b70469 0x17b609688d4846b 0x121c4e189450505) (w 0x8d41eb866504ae 0x264422b867909ce 0xae43fc89f30b3a 0xae6216887c846b))) (q (q (w 0xd32243c39d1241 0x29321a6c3dd085a 0x32ac4e1442d822a 0x904243895d085a) (w 0x1fe449084a31282 0xadc1ee4235846a 0x1e541f344878726 0x414205459d8f0e)) (q (w 0x121e0b184868817 0x26ac6678d711385 0x19963fc895d0ce6 0x4f46248ead12b9) (w 0x257411b8665020a 0x1f1425189ab1282 0x264211bc7f9046a 0x1a9461e83fb1d1e))))) (q (q (q (q (w 0x19963d28a29089a 0x58c06b8257123d 0x157415b8e9702a6 0x50412a8a651322) (w 0x1d7c51486651446 0x270c3f687a50e9e 0x19846988cab1882 0x11e44d58a730ca2)) (q (w 0xfec14983c48ccb 0x1fe411a86648ceb 0x51c2ef4235846e 0x540078013095e) (w 0x8de3cd87410c6a 0x1e5c2ef80f50751 0xdd43b484ee81eb 0xdd450a43a9856e))) (q (q (w 0xdd64d089891426 0x2b6a1a3ca2f068d 0xccc4cc44ef84de 0xd1408a83468667) (w 0x1094229853f1276 0x2faa1a3c9d71442 0x4f45224665856e 0x19f61188ec28cf3)) (q (w 0x19fe32886611431 0x3752340c4770fd9 0x4540f24685847e 0xa2425d83328d17) (w 0x1ccc1ba42898772 0x1e6c2e28a5714e6 0x177c3c38b4e8667 0xed453581050e9e)))) (q (q (q (w 0x139c0e189b90726 0x284c24189eb0e36 0x9342e28a1514e6 0x29b429f8381084a) (w 0x1a2c4dc41c38f36 0xdd613a82c3122e 0x1e1c48b860b18f5 0xdd44aa8c41073a)) (q (w 0x93421283330386 0x295c2e78a6d0ade 0x1e6c3e289dd0e42 0x70e25189390f76) (w 0xb0c4dc83a9021d 0xbdc1cc8e868667 0xa1c1ee8e5b1022 0xa1e15b869d198e))) (q (q (w 0x43a0f9c13d03e5 0x7cc48b8163050e 0x1a8c188831b0676 0x26842268a990e66) (w 0x274c3cd87c50666 0x19845098483142e 0x70c33f82c31372 0x1262087c2351436)) (q (w 0xc1c3208a990aa6 0x295448b845f0802 0x128c49c879b073a 0x7ce11a82c31372) (w 0xdd448b82b91d75 0xbdc0f9895504ea 0x120c2518939142e 0x26e408789890cc2)))))) (q (q (q (q (q (w 0x286c0e1867f0586 0x8d45098a150d3a 0x11e452a89548387 0x70c3d28c4108be) (w 0x70e11a82c31372 0x414118843f033d 0x2af410d8259122e 0x43c4c481c31342)) (q (w 0x1a2087c2350586 0x396c0828751185e 0xadc0b681e50506 0x35a034c4e70726) (w 0x54c0b5895500ea 0xadc1c9848707ba 0x70e4a28e9680eb 0x19e448b81f382c6))) (q (q (w 0x1e6c03a89a1089a 0x285415b87890ac2 0x26e44c48c410f4a 0x1d60a083d70586) (w 0x1e6c1d981ad0bbd 0x6bc2ed42838b6e 0x1b040b383030c7e 0x100418382830d76)) (q (w 0x16dc4aa839d122e 0x14fc50c83750702 0x295c5368741084a 0x1e6c3e2867f0e42) (w 0xa0e03a84a31272 0x27aa181c4270a7d 0x108c0ef8b631772 0x5ac18184990e7a)))) (q (q (q (w 0x1eec13a840112aa 0x28543c4854f0946 0x26e41eb8c410f4a 0xd341da41df8586) (w 0xe7408a81631d76 0x285c1c981df122e 0xb0c4dc84a31272 0x11341fd832a83bf)) (q (w 0x9d40ef89a084eb 0xf5c03a82831882 0x28a203ac235021e 0x288c2e28285198e) (w 0x18247a5410f9322 0xa0e1428d9a83bf 0x24a2181c9071232 0xc1e0f28487022a))) (q (q (w 0xcae494839d075d 0xc1c1958283068d 0xa0e21287c50606 0x24f2181c6251235) (w 0xa1458443338362 0x4540f283b90656 0xa0c1818333073a 0x380c39987c5021e)) (q (w 0x128c3cd8a6d084a 0x58c143410f8cae 0x1d3c78a81a28507 0xfb46ae815d0466) (w 0x366c1408283132a 0x26ac62485c5134a 0x265c4bd89a31256 0x173c3e2810f134e))))) (q (q (q (q (w 0x128c2278e030e66 0x1eec09081df14e6 0x8d403a86570f36 0x121c2cd8920821f) (w 0x264404e85c51452 0x380c3a0879b1356 0xc0a04ec65714e6 0x24740fa891100d2)) (q (w 0xb43cd87c5120e 0x28bc09240698586 0x24b41ce811500ee 0xcca03bc7c50656) (w 0x1dc0f28307022a 0x195c536842500d2 0x1a616184a30f36 0xd642e28b8f1689))) (q (q (w 0x1f1404e80691892 0x338422b86190f36 0x380c27782370b6e 0x100c32b8a730946) (w 0x195c53984ef0586 0x1de2738b4480d3 0x1d411a8069021d 0x2763af868080d3)) (q (w 0x1e6c32b8a6d0a7e 0x1a60348075021f 0x32943c38e0b0a25 0x2044082810d0bbe) (w 0x4363cd81ab03ca 0x1aba092c7c503e9 0x246c092869d021a 0x240456585c5049a)))) (q (q (q (w 0x173c3e289191892 0x29b421287330946 0x195c4ee856f0aaa 0x436701879b0f76) (w 0x18dc0d88bb91279 0x58c0f28105022a 0x2e6c33e85e0824b 0x26945dc899b0c0e)) (q (w 0x128c0b181250b8a 0x27745398a6d084a 0x4963cd87bb0cae 0x130c28987250511) (w 0x377c3578f0d111a 0x2c243ba83970516 0x4541ce83b50772 0xb0c4de892d0356))) (q (q (w 0x128c2e2853f068a 0x29b42128e030e66 0x1eec32b89dd0aaa 0x265408681250f36) (w 0x195c53981250586 0x1714179410d821a 0x43632b879b021a 0x54c0b58abb1205)) (q (w 0x139c3f68e350bd6 0x7d448884771236 0x4963e28b4705ce 0x1cf41578d4f0a31) (w 0x12cc35d86c109ce 0x18dc0d8893d07ba 0xed408281150bbe 0x6c60b1879b0726)))))))) (q (q (q (q (q (q (w 0x6c42e28b8f0bd5 0x29cc251879b02c6 0x1d3c3ba8e2e8363 0x4544de87ed076a) (w 0x26cc49685c5049a 0x173c3cd81b106b2 0x6c61618a730946 0x17140face230b41)) (q (w 0x16dc67081250362 0x1104277810d046e 0x29b42518a73084a 0x43632b879b1c06) (w 0x2acc14d878f0789 0x432092c44d07f6 0x43c0348075046a 0x2edc5a2406980ea))) (q (q (w 0x4363038d9c80eb 0x51a087c7610fd9 0x16ac34741b181e2 0x1d3c57842358c0e) (w 0x1fe450142378a26 0x1a44fc81ab00d2 0x4140d042818356 0xa1e6068a54850b)) (q (w 0x3fc3078a73133a 0x27f43d28a8112a2 0x1eec0d580690cca 0xa2e16189b48513) (w 0x279c14089850512 0xa2603481ab13f6 0xe1c53682051531 0x9f417e82ff091e)))) (q (q (q (w 0xabc28d8cc700ba 0x144c5f587650ec6 0x280c38282370ef2 0x139c03481ab13f6) (w 0x4141258950840b 0x86c49a81111226 0x6ac0b483fb03da 0x1b3c38d82048223)) (q (w 0x1a414089e70512 0xa1c4a841ed8356 0x7b44fe87a51502 0xa243dd8111133a) (w 0xa2c03481ab0502 0x17120f6c1ab00d2 0x2542102c0ff0c1e 0x70c0a9816b01ae))) (q (q (w 0xadc5a2891304de 0xa2c4c2871109ce 0x5041eb820513fa 0xa040f6879913ce) (w 0xc820a0c0690356 0x9d4620416b8802 0x7bc75041c387ae 0x26745a289b50142)) (q (w 0x139c0b589130386 0x6ac4f3820513fa 0x50414081ed0f32 0x3a841da40a180d2) (w 0x2f420a0c42508a6 0x183c33d850d14f2 0xe7420581c883db 0x183c4a881ed1226))))) (q (q (q (q (w 0x27f43d280ff1502 0xa0405085e30752 0x280c3dd89850e06 0xa0a0e4c0690356) (w 0x27f439986a30636 0x81454c865b1226 0x2aa42268a730ab6 0x27fc4e581c9133a)) (q (w 0x280c4fd87030502 0xa2c03481ab130a 0x7b20e4c0690356 0x143453c826f1aae) (w 0x7cc48941ed8cf6 0x8144fe82b703da 0x2614050870d07ae 0x1a40d58a030502))) (q (q (w 0x6ac14581c90f32 0x12cc14640a180d2 0x29b43bc8c408393 0x5ac4898ebb08be) (w 0x6ac03482810142 0x7ce15c81e483db 0x7b43118115073a 0xe4c75d82f70282)) (q (w 0x5ac489869d13fe 0x6ac03482810142 0x25441ce893483db 0x8164da800703de) (w 0x2840b5891303da 0x7b60d580690502 0x1a414081110141 0xe7422f83288223)))) (q (q (q (w 0x2a044da89511d76 0x27f43d281f102aa 0x244c088899d03da 0x1eec5018c2302d6) (w 0x284140867b0bc6 0x44603481ab13f6 0x24d408a8e2b03e5 0x5041ee834f1e46)) (q (w 0x27fc1c981631d76 0x244c0e1899d0f32 0xa04050811102d6 0x267410281ab00d2) (w 0x4440b581c31226 0x1a40d582810142 0x37c19e802680d3 0x2861208a4c804f))) (q (q (w 0x175a06fcea70d45 0x3852088c4cd0c16 0x19477a414185ae 0x70e389853482ab) (w 0x14d20f6c13b0bd9 0x133430580930e32 0x204c1a8880083e7 0x145428d801d00e6)) (q (w 0x1ce48684e71022 0x2352063c143018d 0x26ca102c081011a 0x1b0a11bc9c30e16) (w 0x248213ac5690aca 0x2502140c91b0df2 0x12ba141c93d0df2 0x3cc0a34287801e)))))) (q (q (q (q (w 0xa262738b3281e7 0x386a15cc0671a4d 0x68a173c4e71bca 0x2d3217ec15d0466) (w 0x2fb42c242ff871a 0x1eb476743038a86 0x1b2a183c2cd07e6 0x1d82190c2a509b2)) (q (w 0x17e41b486e50b22 0x1fac3f6878d0a7a 0x5fc4b143298f52 0xcce30085ee8657) (w 0xcf63d78b830f1a 0x17ba0a2c14517b5 0x17ba1a3c5b50bf6 0xac4779434d8efe))) (q (q (w 0xd662bf85e686a3 0x4641a8815f07b9 0xc7a0afc3930212 0xc7e25b8b190e12) (w 0xdd63bc87850885 0x3e420c81ff03b9 0x153c2d943978442 0x338409043af8a96)) (q (w 0x16dc32687bd075e 0x193453a41218f36 0xece3268bd0875f 0x26dc1f6c15b033d) (w 0x1ef44a982e10817 0x245455982691636 0x193434982310f7a 0x34f2213c1ab075e)))) (q (q (w 0x153c1d98427097a 0x17c40088506884f 0x10fe20c839703ba 0x372a243cdb90a0d) (w 0x10fe21f87df0ef2 0x1f7c3f083130c5d 0x37a407c839703ba 0x16ca21fc43f0f56)) (w 0x152c2a7842704e2 0x109e32686930d1e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,9298190447976543060101),(2,9298172442926566572048),(3,1139534413065167007),(4,1013428677173125280),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1031423832416821401),(15,9335092956516752531604),(17,981897982156013608),(19,515044718533180521813973803150),(22,1491011),(23,16510730467),(34,1040432131384615062),(35,69822882502625414171771012),(41,963883583378350223),(49,1139534412930949280),(52,2072663),(57,2109625640724954896890133483814928),(58,64684910551471933620674585),(59,463918595274367001),(60,9335097462319832539309),(71,4989940759450500810372508963602568),(78,1695919),(79,8523409173137188970620),(80,3579060193705750372372),(85,66498484090639526938181777),(87,7527109348922510909572),(89,981897982156111924),(90,1135026966690889852),(91,8523251547150365376681),(92,9298172442926567202940),(94,53199193144125146398785671),(97,12282404887),(98,810715010317434935),(99,959366237774930077),(102,1139531664353304724),(103,139104731586767),(104,1139532208941039644),(105,508963389520248870),(106,75564874335436931207626906),(107,94568738709654),(111,1067478469704138912),(115,1035928531757236384),(116,16912678936),(117,846776246755074196),(119,1031434827734524040),(121,6641530513299661299844),(122,340323245631276408314010312469946798882996),(127,16980435151),(128,117661972979867),(134,1013430876733300937),(135,126457663176878),(136,73752924596187168736092313),(143,262463237855265752723526688774),(144,9335065931624010621072),(146,9335151505514958332073),(147,88521356574736),(160,8523251547150365376647),(162,8449568153646822473861),(165,954862087519273109),(168,567037293304356864596162691204),(170,123615875086324775648419849),(175,65965089389670053909351535265074847765),(176,391835709717291015),(178,1135006072345108501),(179,55617081744409742328144007),(180,123707206213789),(181,139103321792665),(182,391843407506776071),(183,1134987379439861873),(184,1744450650321683476025132579864580),(187,68009493773203469805756551),(204,71637415024765417651994760),(205,12080390196),(211,626473226745166374270481662112),(213,16979255381),(216,6641530511650326749316),(224,123707407540381),(225,69823915664422476025725064),(226,103366442426528),(227,103907406004244),(228,723016526376655785801453731844),(230,50583239565337),(231,8264843990133075779605),(232,5829873772402676318229),(234,1126020867819806867),(239,1013430876733309081),(242,32989040254996),(243,1067476821510561952),(244,1139536614907035805),(245,131407076245681),(246,959350843269759088),(247,123707340431517),(248,16980435133),(249,8449568166842304110745),(250,15436677225),(251,571997214891512034342143697031),(258,905316443633033328),(263,1139548159443640494),(264,9297920205609078169724),(266,5940540695259726127125),(267,137455463948487),(268,9224480048821309071494),(269,139100369002644),(270,83020040822857),(271,468422192754098183),(276,4949482416688578056022604863799428),(277,8301750990182512992398),(282,1013430876733284553),(283,109963377451062),(286,604186074244249544311061151885),(289,1098978926540333204),(291,6789217066326187810969),(292,139627533044989972),(293,391830211957825556),(294,1564844),(295,7516987446),(297,12819341493),(298,12483674284),(300,12148088992),(302,3689691127350883926025),(305,2150175607069896720337864199553028),(306,88521222373392),(314,9003056068993060839629),(315,6789226075719297343511),(316,1040449724912705683),(317,1031442526463664276),(319,270245118056177705),(320,126454038601752),(321,126454307037212),(322,81915294171144),(323,8043730788922128744582),(324,31435871731112847029379097),(325,139102448681014),(326,722988418740655753939327975428),(327,10773348923201055662084),(328,9335065914578023194772),(340,16980558007),(341,611611296037914189755713912985),(342,32644834507263269224767510),(345,53199193144132843315757192),(348,3837377671030823395333),(351,16779231404),(352,252566064807373066346919247876),(353,2072759),(360,604184865318429938479321612437),(364,609136625549358428175966994566),(368,2048183),(369,138550545621044),(371,141574580437447696382658252323263646580740),(372,1135008269488865308),(376,833265998501306502),(377,15436906601),(378,73751411801025943365296276),(379,4169432591651031146543),(382,391830211957825544),(383,7010609525905987723409),(385,1139531664151920805),(386,139103522553910),(387,1040435979809628329),(388,53880298102834),(389,1112492474403037332),(390,1013431426018943123),(391,37480611392548597035008028),(395,70126147101307335890870441),(396,12819202207),(399,4612140935871526936617),(400,73753182891143744342892677),(404,118210252169366),(405,8523364151435908800665),(406,9335065932723052249140),(409,9076811512392852250822),(411,9002839869819446468756),(414,1013428127148851383),(419,1108009217821417670),(420,1062975419631083653),(421,454917993894551572),(422,1108020213004820678),(424,2150098843603716459575852614696964),(425,1040457421158785193),(426,100616656699542),(428,47834192273478),(429,8264952076524132671509),(430,11342684313),(433,126455917649972),(434,9076626847213997645974),(435,14831755284),(442,9298271529816292950212),(443,828759100137644185),(444,810731503327289365),(445,810733705034899477),(447,102266461036689),(449,69822882502625414171885704),(452,1139544861244244125),(458,37480611392548597034950684),(459,103914654621847),(462,391842306719981593),(468,4169428086949006450729),(470,139104597278781),(471,1139534415481471135),(472,1139548158973821085),(473,1139534415481471129),(481,846777897163456660),(486,1139511872942506132),(489,139099563622553),(490,1076480171736342663),(491,16980418751),(497,9002961468658854166676),(498,855785096552431766),(500,139105000145125),(501,139104597278877),(502,247715573772001300),(506,436871705521209361),(517,64684246351552653344055316),(519,1139544858492641433),(520,1013413282399330452),(521,468430990793433129),(522,131407076245671),(526,9335065929974206136480),(527,100067639189659),(528,860217768753225753),(531,1139534415481471061),(532,139100905914525),(533,1013402285939949598),(534,3209981195944173215769),(537,8560329705972452130985),(538,8560320698774204096645),(539,74357498236005667501695111),(540,16980558053),(541,103915996954781),(543,189339914509759230855837862983767939589961663431016603),(545,76171329691790631067287748),(547,12685058222),(551,15302197353),(555,13423149161),(556,92369446576156),(557,1842008532686258180),(558,8560127020898335375496),(562,1139548160047816861),(573,12685000861),(574,6641476413471297085465),(575,702623121031209013),(576,92369178140696),(577,125359358812256),(578,9335043405927480148125),(579,609136020532996765652872659143),(584,1044962122512392367),(586,126455112343654),(593,16980287645),(594,98967321649204),(595,262474119257666047147497807878),(596,41543324348218522390642658449754120375),(597,108311694327940),(598,109411205955716),(599,116008275722372),(600,15436906723),(602,108313439338637),(606,1040455223679312073),(607,1139534415213011077),(608,959377233696596121),(609,11953868503918762827780),(610,968384431072067719),(621,954875284611965060),(622,4949484888639168088682494141178004),(623,1026937276696404133),(624,1026937276964839556),(626,252569087675400970931376562180),(628,66498779337646440900370566),(629,468430989786751023),(640,609136323133350497794323972231),(642,963883583378350214),(643,1035941177416278150),(644,1035945575462789254),(645,1035945575865442438),(647,828762948562583709),(648,18777455061154226417482989511427604516),(651,123709555343513),(656,6862968002277859770501),(659,7969822189595405762708),(660,11275083816),(668,8523409190179820527769),(669,3210062261837581459476),(671,16980091054),(672,1013429776953188485),(673,139100905971886),(674,1139548161054449852),(676,112709740839044),(678,113809252466820),(680,120406322233476),(683,7379400274594278998037),(684,6198808653876867432469),(686,11275149415),(689,100066833276982),(699,16913375373),(705,855785096418164881),(706,1139531664151920812),(707,846777897297641617),(708,125354795409436),(716,761183661088899096),(717,123709823819929),(718,950363987329343654),(721,103366442352785),(722,9335151504965202829516),(735,9335047913926496157736),(736,981902380739747986),(738,139104597369052),(742,414377899526103069),(748,990910679573102740),(754,1040433780786299047),(760,118761685827734),(763,1013428127551529110),(775,9335065932723455115348),(776,1040457422299799716),(781,105015844151468),(782,12483698833),(783,860288696045535380),(784,574474002033391393988452622470),(785,1139534415614607388),(787,74357461319989076585472166),(790,8449622216635707891860),(791,1139545411805610156),(794,1031444175731146949),(796,67707852749234655196283013),(798,819741999438700567),(803,8043748802220925706372),(804,168797668150216573936684183442075429158916),(826,9002857884217955950761),(827,55011954468043910849945653),(831,9335061429123894853728),(833,101167352135852),(834,328778717394550801),(837,270246217769000985),(840,16912908340),(849,130307430383788),(859,138554371571901),(862,9335065929974743187604),(867,1062977070777794724),(878,12349333661),(879,1076488417872240814),(919,8560262142083443769477),(920,810742502202318997),(923,9335178535359059845294),(926,12483698857),(927,1013429776953188487),(932,138554371768492),(933,138554371571884),(934,12282405014),(939,1013411083040702621),(944,131407076245678),(951,1040433780048076967),(1008,139104060407996),(1009,436896997308620825),(1014,1949886),(1015,1134992875521220628),(1022,1751936540138848260),(1023,7010483411371720622227),(1024,1769950938648330244),(1025,1787965337157812228),(1026,103366442475687),(1027,1751958533056086060),(1028,1823994134176776196),(1030,959366236768223379),(1031,75566866777478066511241399),(1069,1783483730447679532),(1073,33853833920188962826453008),(1089,70124486754715918436475046),(1120,1769982831532654650),(1127,981901280825409620),(1129,1134987379439861884),(1130,80273342496880),(1131,963850593599782998),(1134,1008886589873487968),(1135,810728206269186100),(1137,900803498021822473),(1140,8560329680133324923046),(1144,64987179224159199817810068),(1159,4665489063924366747346849066451097),(1167,139100368863256),(1171,15906668685),(1176,3984965149811403989012),(1200,68009493773195773224362132),(1201,8523364151435908554902),(1203,3984965149812410720297),(1206,9076870059187202670742),(1209,70126220951332925597876358),(1211,65289853477490068022427795),(1212,1013428127148531847),(1228,2150098844208105591415719610859524),(1248,6789194545579405934629),(1252,604183654732200676539210301577),(1254,8560329705973257527462),(1260,1013428677307007121),(1262,9335178535359596953804),(1270,15302459497),(1280,1040450275608019076),(1286,64987179224159200287596694),(1292,1008926177124515936),(1305,7969822193993922060423),(1309,126456051867702),(1311,6383316631413488566420),(1313,382838957366747161),(1315,1098977826827378841),(1316,118761685926086),(1318,391843406298685460),(1319,1949907),(1320,837758051981418645),(1321,34088551882774),(1323,139104060408021),(1324,118761685926038),(1326,47833453879327),(1327,7969952822025367494789),(1328,270245118056046617),(1329,1134995625105686558),(1330,125906632220841),(1332,130618134431408136),(1333,495453140528439366),(1334,139104597278908),(1335,8302025742199402438809),(1337,16980345013),(1338,123709823844511),(1341,7969804170244597121076),(1342,977365238222078024),(1344,16779231391),(1345,118209782390943),(1349,74357498236005668642955430),(1351,7932955736791659724950),(1352,8523368657784919367830),(1354,73752777004220180550230217),(1356,139104597409980),(1357,972895730502148231),(1361,8117540287063462060180),(1363,30240126828564),(1364,139104663273524),(1365,689132664120836148),(1367,9002970478057333629075),(1369,139104999932085),(1371,990910129817165977),(1372,855785096552530070),(1373,123705729663118),(1377,1139548159443640477),(1380,74357498236005667501957255),(1381,125354526973976),(1385,7010591510958125162646),(1386,810736453881167924),(1387,963858841211764822),(1388,9261364524271848161428),(1390,69521019982603231002017926),(1391,1139534415481462938),(1392,139103322153148),(1394,8523301086745796616327),(1396,7932928714643804045462),(1399,8560320698775009566884),(1400,16980558062),(1404,76171071437359852419358856),(1406,32989040255012),(1407,13422633001),(1408,1139531116677685405),(1410,34088551882790),(1414,76473634987712128990462130),(1415,50583239565341),(1418,16845750444),(1420,55531511914569),(1423,3726571104149598183449),(1424,184665178586136593),(1426,88520819679252),(1428,118210990121095),(1430,382836208453320729),(1432,4058752127206357917734),(1436,382835108740366361),(1439,756683907134595081),(1441,3800308532600386084889),(1442,47833453879321),(1447,139104731644094),(1449,8560320698775009263749),(1450,604181237950603217833564741682),(1451,66499000599473590939918484),(1453,1108009217821417622),(1454,113260906021007),(1456,9002984003701568995476),(1457,1031441426146336915),(1458,4169292949822187552793),(1464,68725181227028),(1465,8523413684433733386406),(1466,8818399452328711422096),(1469,972895730301067411),(1470,55531042054164),(1473,16778977463),(1475,103915996954748),(1480,8781695141208258961583),(1482,896324638145159302),(1484,8302025743848334500000),(1485,9335065929974206242976),(1487,7969822190145161576581),(1489,9261364504478491115668),(1491,8449599694789079015572),(1494,1067456478129266848),(1496,101167352135846),(1497,8301971677009279041672),(1499,963880278937100359),(1500,56630687899670),(1501,1013428677709660317),(1502,968391031027835033),(1504,1071983718196297894),(1506,1044962122311188646),(1507,8744770119615701950624),(1508,887266306565939208),(1510,1126035159524974767),(1512,123709823844505),(1513,73752924623199418436657316),(1515,819742001116930071),(1516,12819292332),(1517,8449437547608159715461),(1518,9076874545743393079471),(1519,57430765657760714324099207),(1521,8523251547150365401238),(1524,56631627399206),(1527,1013428127148458119),(1528,7859218307238809895077),(1529,73753035317191154398240964),(1530,1134986279256465449),(1532,954848893111279751),(1534,118209849327775),(1535,12080619572),(1537,68725181423645),(1538,7859141737249454235781),(1539,4564086918821627727067571132104852),(1540,73752444949314401467441285),(1544,9334876759545986842757),(1545,9297978755151536250903),(1546,9261364533069014925476),(1548,9298185943824139460677),(1549,125355601207437),(1550,125356406022196),(1552,138553766936681),(1555,101166882349216),(1560,806178421851021337),(1561,7047444454062500708488),(1562,9002857885867424759941),(1563,4624934140076169162931527503552660),(1564,3726656680789190877209),(1565,130307430523045),(1568,16980558014),(1571,328785314934104086),(1576,7932901679850289528979),(1578,50583239368729),(1580,34088551653395),(1582,53332421550148),(1583,16980304062),(1584,8117535783463230546077),(1586,1098981675453816996),(1590,16980304031),(1592,279253417023758361),(1593,9002984002601856114836),(1594,65289669037080275546341511),(1596,972895731106570441),(1598,14942159953224739758086),(1599,3726625152843020312601),(1604,1107989974220185750),(1605,279253416822431769),(1608,9003002018649834405909),(1610,9335043411426850447508),(1613,103365905473693),(1616,127008023158985),(1618,25390246441303524251942918),(1619,1098981675453816980),(1620,1108003720128962710),(1623,8412683671043752402969),(1625,3837386676580274069545),(1626,9298127387684947132540),(1629,56631627014151),(1638,103915996545052),(1641,247715573772001288),(1646,486445941273698372),(1648,8449622216635707965641),(1649,16980476085),(1658,83015275585544),(1659,14027448510),(1660,7305658312306623021128),(1661,9003002018100078477460),(1662,3837283095438648746009),(1663,108312969494662),(1666,968378385771700374),(1667,76170185763930494244798588),(1668,828762948696727687),(1670,1108004270018814102),(1672,1135044561560633374),(1674,247725469846462489),(1675,1139544860976062652),(1677,981902380337037398),(1679,8412530502476195242009),(1680,7969961829224622252167),(1684,468430992873914404),(1685,117110270763165),(1686,3837386668332527419400),(1687,604183655912936430039030988932),(1688,119860593524848),(1689,959376134184804486),(1690,968391031363379333),(1691,8560262140434175893637),(1692,73752444949314404689027219),(1693,137455464136910),(1694,139103657713870),(1695,65289669010057028514799751),(1696,972895730502393991),(1697,9002857887516893552804),(1698,7895918079571503816727),(1699,68725181227033),(1700,972895730300821639),(1701,1108004270019067975),(1702,1067478469435760772),(1704,7674638256168252850309),(1705,9076626847213796319401),(1707,1013428677307343008),(1708,65289410679069454651039877),(1709,11275313192),(1712,3837377677628094857224),(1717,65288783476248604302254213),(1718,7785431306752970793092),(1719,468400752277233669),(1721,7969822190145161560199),(1723,604183654732200676539210301572),(1727,722988418703555085364703068164),(1728,9076770979996407218326),(1732,1040450275608510671),(1737,138549740314664),(1738,1013430876867518665),(1739,9003024538847128756372),(1740,8449437547608159789189),(1742,1013430876934627529),(1744,544758000333941088814342766726),(1745,9003002018649834406021),(1746,8449581680390569533588),(1747,73751743860435318383739014),(1748,238708374383042582),(1749,66498779337637093843378310),(1752,71637267518359673010102420),(1753,1013428677172789405),(1755,123709823778973),(1756,1108004270019068039),(1757,8302025724603659403412),(1758,76472970796818189708927124),(1759,968373436022988947),(1760,9003002018649833898131),(1761,8117540287063193264261),(1762,46733808017433),(1763,9076838533990616129671),(1765,74357424381469331744735432),(1766,139104060407965),(1767,4990047236500344320192460119933062),(1769,1044962122311262409),(1772,1139528917520589001),(1773,139102919237789),(1776,139101979844796),(1778,463918595274121235),(1780,1108005919353659542),(1781,40136671043592),(1784,118761685434515),(1785,16980304055),(1786,8523368657784919343254),(1788,65289410679057909309161607),(1789,65289410679070554162667655),(1790,1648379043718479911),(1792,1139534415213011140),(1793,139104060448981),(1794,8301994201055266766984),(1796,807168341448865030987638505513),(1803,1071984270166999238),(1806,1040457421293019305),(1810,51682885427225),(1812,9335047858390890127381),(1813,238707824627228694),(1814,120411020517574),(1818,16040902799),(1819,9261373511677880164512),(1822,391843405828882440),(1824,8301994201055266668677),(1825,3837377684775725768740),(1826,9335151503865019818162),(1829,207996898847158476719700115462),(1833,120410953269398),(1837,47832447107091),(1842,65289927187903518518485139),(1843,72240106916522971331068040),(1844,16912449633),(1845,118211594469526),(1846,2064481),(1847,15033409632),(1848,16913268832),(1849,1013424279126278301),(1851,1013430876330598560),(1852,127005875388585),(1855,118761685328007),(1865,118761685704851),(1866,454892702778335252),(1867,4058752127205888016406),(1868,4058752127205888040982),(1869,16980492503),(1871,711654505246302225),(1873,954848886466486293),(1874,116010960257179),(1876,7969898762884168753285),(1881,990909029500002437),(1882,66498890031625530464845957),(1883,8117526774614708363397),(1884,391847256133091353),(1885,391847256133115929),(1887,7969822190145161552008),(1888,463904850171043881),(1889,81915763957782),(1890,139625333820366856),(1891,382835107062530056),(1894,8301994210403196018821),(1897,468429893160902701),(1898,16779165911),(1899,100617260572822),(1900,9076901570639759335590),(1902,1319612968828518444),(1903,1949759),(1906,3837251556495415607321),(1908,454910296507981849),(1909,8302025743299115614368),(1912,3837283095438514528281),(1915,137454927143102),(1918,68010194884602202508427409),(1921,139104060448925),(1926,123616465476724470424158212),(1946,9334507411593541099561),(1948,100617462104230),(1957,1013430876934635673),(1958,7969817686545534206100)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1970121 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef42a5854f087d 0x16ec1d7864d0d26 0x99c2d9443f95be 0x1a4c2a5854f087e) (w 0x27da21fc64d0d1e 0x12ee090848f80d2 0x1934347869304da 0x2942136c43f084e)) (q (w 0x1af44cf8631088a 0x19343de80690b6e 0x1ef455487df091e 0x10fc3268693075e) (w 0x5746d444ef884e 0x254448989f7126a 0x368c07986308a27 0x144c3cd85b70d7a))) (q (q (w 0x12ec13384ef0756 0x8c434787bd04da 0x109c1d7864d0d26 0x29644fb40f3887e) (w 0x1a4c318839700d2 0x3cc21385b10242 0x1ef432687df0d1e 0x9b42dd848e84db)) (q (w 0x1a3c07985b10242 0x123a136c4270c9a 0x1de434983971bd2 0x9b43de877f0c62) (w 0x1a3c07985b10242 0x27da1cbc4270c9a 0x7741ce80f91bd2 0x244c1348951126a)))) (q (q (q (w 0x1f8435183130766 0x1e645548631072e 0x48413687790efe 0xebc21380f30b62) (w 0x1ef42a586930d1e 0x180424740f38c9a 0x3cc2a5854f0b66 0x34f2090c64d1b6e)) (q (w 0x362136c201003e 0x53400580290196 0x36f418883350682 0x1f7c3f087990d46) (w 0x99c77e8adf04da 0x7542a5854f0242 0x4863de864d1586 0x4860908b01091d))) (q (q (w 0x23dc1bf80bd0aa1 0x174036898709b2 0x337428e8ef11412 0x12cc00f8a0b0df6) (w 0x1ccc34a85df0b2e 0x10640ff82010406 0x1f7c3ed86310762 0x16dc2fd89e9122a)) (q (w 0x484034879b0c0e 0x3cc32687bd03aa 0x2f61fb8ad2803f 0x6942378071130e) (w 0x77411980f90816 0x9544f4893712a6 0x1f7c20c87db067e 0xe4c0b841218f36))))) (q (q (q (q (w 0x6941da803f00ce 0x54c0d0414d833e 0x2fc4c3822f00e2 0x8fc4db88f7000e) (w 0x11d41da814d0726 0x954090820d04be 0x18c42128419067e 0x4543ef87db13d2)) (q (w 0x267c3cd86070b6e 0x27dc4e78937122a 0x7c079864d0f7a 0x19343de8ab300d2) (w 0x25440ad8da8800f 0x1de45c18a81136a 0x486559899d0fbe 0x26641dc832503f1))) (q (q (w 0x36a40d2803f00ce 0x109429f8345022a 0x279c559899d0242 0x2a0201fc9cb13fe) (w 0x8cc4a881218f4e 0x6fc4898935007e 0x1c3008adf0bf6 0x3cc32687bd003e)) (q (w 0x1824301848e800f 0x692003c0f3000e 0x1ac0d2401f967e 0x7c4798983007f) (w 0x53622887e0803f 0x279a0b8c7791db1 0x17ba0dfc8f500da 0x12dc66e41d589e2)))) (q (q (q (w 0x7e603681a483bb 0x7520ffcc391411 0x1cbc25741d58c02 0x13c40ea8d411d26) (w 0x8063d786010b4e 0x3a7c4728e2b11cd 0x17943764203833e 0x18046ab420d8d42)) (q (w 0x99e0358ec4845f 0x9b668d81ab119d 0x141a192c58d1d35 0x1d821a0c58b0026) (w 0x317c74d84770b1a 0xdfe301826f0d2e 0xe5e25684af0bdd 0x180c0098015001e))) (q (q (w 0xdfc3d5864d0cb6 0x1a4c1bfc37f01fe 0x145a1d7c60304de 0x1de41a643b18c06) (w 0xcce3d38332869b 0x17da1d9c37b033d 0x17c21dcc22f164a 0x1eec0908647031e)) (q (w 0xb0c0098015001e 0x1382090c60101e6 0x16f40c7800b07ae 0x17dc1618c7918be) (w 0x97c3008d9d0cae 0x169c2968121045e 0x486090860109e2 0x102e3ac84fd1c2d)))))) (q (q (q (q (q (w 0x67a20cc4310d15 0x2d1200dc1a30036 0x9c4070442789da 0x12ee2388a8e887f) (w 0x1b6a13fc42f04fd 0x32ec0d180410086 0x1e8c0a18d968087 0x1e243ca85ee885f)) (q (w 0x646078819089db 0x13be1fd844705e9 0x2e62289c069133d 0x16544b645158cba) (w 0x141a28bc7a70b26 0x19545cc451d8b16 0x154e12f86968a7b 0x17cc2f7818f0a3a))) (q (q (w 0x156e2b386928a3b 0x10ba2b0c64b0d25 0x11cc3f6442f8cb2 0x1e9c283851d0b22) (w 0x14760388ec68a0f 0x180c63682c3031d 0x1fe43f98a1911a6 0x15443d385ef0bf2)) (q (w 0x12bc2a4854d095a 0x346c034816e895f 0x15442a4854d095e 0xbfe23c82fe82df) (w 0x14ba197c32f17a5 0x2fcc22145498b5a 0xac297454d8a56 0x1b0c19d8569054e)))) (q (q (q (w 0x4ec2ee452f8886 0xfc4684874c8aff 0x5ec46b4595873e 0x42440045a182e6) (w 0x19c03082e68213 0xf1c47482f480c3 0xb9e26e85dc80cf 0x128217ac38508f5)) (q (w 0x19541a044dd86e6 0xd0634986970c96 0x34b22d6c5910be1 0x10dc16c45cf80e2) (w 0x178603881a4886f 0x2da2f2c7a31a71 0xfdc166845d074a 0x17962dc85e4874b))) (q (q (w 0x3b92253c581094d 0xce425a45818e22 0x15fe267857e896b 0xd2429a85ab15f1) (w 0x4cc2ed434989a2 0x142a2f6c7a30b72 0x70e005808b0386 0x3a2f9ca3f054d)) (q (w 0x1fa2312c64709e2 0x5d446f463796ea 0xbc376463f82fa 0x88e1118696805f) (w 0xe5a2fac6250be9 0xe5e50081890306 0x11f2320c1b11a5d 0x197c196892b13b2))))) (q (q (q (q (w 0x11f611886930462 0x3372323c5670b65 0x7ac24c46658de2 0xe641a841eb8fd2) (w 0x19e667b869686a3 0x9861308c2706ed 0x19b233ec15314f5 0xbd42c346818ace)) (q (w 0x16417842f58a1e 0x26aa178c6e70dd2 0xd8a287c99b0e16 0x26822c3c50f1942) (w 0xd42ef468b8ff2 0x62c3d785f88d3f 0xc9619285128d47 0xcb40cdc19b1341))) (q (q (w 0x2ca192c691064a 0x2922196c5a7097a 0x16342c586a7949e 0x10e63d384388d53) (w 0xe1412d80bf004d 0x2fe3d383e8804f 0x2ca12dc08b1ad9 0x197c1348d9d1736)) (q (w 0xe16289860101e6 0x154c1bd83ed1291 0x11f46ec85ab133a 0x242416189950c02) (w 0xe161c28513075e 0x2cc02e8cf50bed 0x3cc23e83850242 0x144c30083af1212)))) (q (q (q (w 0x17ba090c9ab0d16 0x1a4a0d4c5f90352 0x37d2192c697064a 0x4ec60443858a06) (w 0x26b425f819a87d3 0x17fc52c863f17fe 0x1954059447d8b6a 0x175c5ca86308c7f)) (q (w 0x1aae3bd86308d17 0x24244cd806d0a35 0x1aee476859709c6 0x2cc360c7c11a75) (w 0x9c435d85ab065a 0xd1c192868f0b16 0x161c3d3847d0bf6 0x1e7c26c8cfa8167))) (q (q (w 0x1cdc1b68af0865b 0x18fa23ec7bb0fd6 0x15c426d45878c96 0x46408445718066) (w 0x4662be83588213 0xd6620b83310c35 0x17bc2f885bd031d 0x187421f457d8f4e)) (q (w 0x8f611e8578887f 0x17be48a8115126d 0x1a14476461b933e 0x130a31fc1151336) (w 0x4508401d803a 0x130e3038601140a 0x1aee3d684fb1591 0xfba366cbd90951))))))) (q (q (q (q (q (q (w 0x1eb41698b9106da 0xfbc20b86cc8da3 0x1e841cf86a10f5a 0x16f42dc878d0626) (w 0xf841e346cd81fa 0x1d2a1f0c39f082e 0xef436486c50ade 0x1a842548be3088a)) (q (w 0x16e43c683130f42 0x1b321dec0fd0b7a 0x1e8407b83bd07c2 0xef458a8796877b) (w 0x1e843d686a1073e 0x5218ac313062a 0xb443cb8dd30f82 0xcfc1e5813301ee))) (q (q (w 0xa8436486c50ade 0x1a843d682d304aa 0xef618a87a1073e 0x3dc1f787e50f2d) (w 0x1ba43d0839f01e2 0x3de3d686a1077a 0xa84362833f0795 0x124412a433f8f42)) (q (w 0x1a8418a80f7067e 0x111412a40f7873e 0x135c19f83cb0e96 0x10d436486c505a2) (w 0x2e4416b84ad054a 0x1a843d686e90dce 0xc5607b87a1073e 0x2f64080854301a9)))) (q (q (q (w 0x1e472287bb0eb6 0xc543d0839f0d42 0x33fc35d84da80f3 0x1d2c22186c5054a) (w 0x2c543cb85c10a96 0x1e841cf86a10f5a 0x12aa03cc07901ee 0x1b2401b82d10d76)) (q (w 0xe7c35082a1067e 0x1e406ac0f70f42 0x12b421a850480f3 0x1d7436889cd00ae) (w 0xe7c350807905a6 0x12aa03cc31501ee 0xa9418ac6c916a6 0x1ba437382d7095a))) (q (q (w 0x1e407b87a10d42 0x5bc46a43bd8f5a 0x1e8418a82a507c3 0xcfc2ea86c8862b) (w 0x1f945ec87970542 0xb5c4e6805707de 0x1e841cf86a1062a 0xef43d6807901ee)) (q (w 0x1a8407b831480f3 0x1eb42818ac8862b 0x1b14222874a877b 0xdc67f84d70796) (w 0x105e3d086a10956 0x1b2415284af11a9 0xb4c06a8255082e 0x1e841cf87ad0dd6))))) (q (q (q (q (w 0x1e41de831501ee 0x1f5c3a542d38d42 0xf2c00785bb0f2e 0x1b2436282d109ae) (w 0x1eb406a84ad054a 0xc5407b87a1073e 0x13f427b86a1077a 0x3ce203cc07905a6)) (q (w 0x1e603c86e3073e 0x27d206ac5bb1619 0x15cc35b40f78fe6 0x8365ee820c85a3) (w 0x329c19b843d088e 0x1e841cf87ad07e2 0x1f0c5b942d380f2 0x111c1508c64862b))) (q (q (w 0x2f741dec7a117b2 0x1bb41cf83f10282 0x1e435087ad05ae 0x2f8c1b283bc8283) (w 0x83216bc3f10f5a 0x30d421e84470892 0x50416b80f107c2 0xe7c3d683f105a6)) (q (w 0xf8203cc0790f42 0x2452097c12f027e 0x39c20a0c9130356 0x300c4a0420d9cda) (w 0x280c1bd87ee85a7 0xd9613889d885af 0x53220bc11514d1 0x1f0c219414d8e8e)))) (q (q (q (w 0x37f453544338f16 0x1e9c5ad444597d2 0x12a61fb8d528923 0x12a42398e79021d) (w 0x157424a410f8f5e 0x12a632b860e892b 0x1682257c6570cfd 0x1e8c55744db82fe)) (q (w 0x2f623780bc8a0b 0x19d2189c3130a41 0x195411a45218892 0x4463cf8110846b) (w 0x2a52190c7a10641 0x1f0417045a18c0e 0x12ee0c584ba8b83 0x12121dec46f0779))) (q (q (w 0x1e74092446f8cce 0x12163828d60824b 0xa221cbc7ab072d 0x1e2c18a42898dfe) (w 0x173e37f85ce862b 0x1821a4c08d0691 0x141c284406180e2 0x10e37980428a0f)) (q (w 0x38c06d83610195 0x28ac3798a2481b7 0x11243b7828086c3 0x1cf4441428194ca) (w 0xb34183846917b2 0x170c0e0814e860f 0x30746018588829f 0x53c1a481351842)))))) (q (q (q (q (q (w 0x24c2008ebf037a 0x183400086ef0356 0x1adc5d6414f84de 0x14d436385ab0e96) (w 0x1bbc0d58037006a 0x183413781bd0002 0x28cc02b8bc4806f 0x6ec75f803707c2)) (q (w 0x1a84137860d0dde 0x40a78495089e 0x1bbc0b98972806f 0x424a844f0d42) (w 0x264c3868a348693 0x4a4601845888d3 0x11620dbc469036e 0x14946018699061a))) (q (q (w 0xf840db834909e6 0x183401b808b00fe 0x11a4252849504de 0xde00081ab029e) (w 0x15dc34c851f0d8d 0x6ac07c85f3040e 0xf84186844f0dde 0x424a84f309f6)) (q (w 0x6d42928698836f 0xf84094830d036e 0x9bc30684f309f6 0x11a46018459092a) (w 0x53c00084a50356 0x1bbc00889728253 0x125422781b78d42 0x193c5e842078002)))) (q (q (q (w 0xf8403f85330e7e 0x18343778129040e 0xdc1fc8c0308b2 0x425281ab08d2) (w 0x1dec5404129829e 0x6542d5844306ea 0x4d426881b50a6a 0x4a4006800b0116)) (q (w 0xdc1fc8c0308b2 0x125425286a108d2 0x6ac2f1814f089e 0x9bc30680010dde) (w 0x1b0c5e38442806f 0xf8475f85230a4a 0x183437781ab09f6 0x113c3d084950d42))) (q (q (w 0x1e40db41298002 0x4d6000844f092a 0x4d41f08a331789 0x113c24a86a10252) (w 0x4a630680010dde 0x3afc17981f707c1 0x4a4049896101de 0x9bc01b83fd1d52)) (q (w 0xde00085c30c1a 0xdc2e181c10291 0xc2c3be86ea8127 0x117421e809300ce) (w 0xbcc27d82cf15ca 0x1bbc1f0808101de 0x1622033c3fb0002 0x2b2c61081691a8e))))) (q (q (q (q (w 0x40d581510103 0x19c00883fb006e 0x40d580808127 0xb2471e8a3a8103) (w 0x17417d80bd0502 0x14841e2873d04aa 0x1e8414d8a6501de 0x24c08280f10102)) (q (w 0x437780670746 0x202033c3fb006e 0xdc033808d01de 0x170c0e0814a80cf) (w 0x3a2040c067006e 0x3144df40938356 0x26aa05ec7290e4e 0x1fcc3e889c303ca))) (q (q (w 0xd3c2038edc818b 0xf6c01283dd051e 0x290c1c98b2d0646 0x3144d689c502c6) (w 0x6ac05e85cb0b92 0x1a940628c20804b 0xfdc04980250b92 0x6ac00081050102)) (q (w 0x20603382df006e 0x248c61086a50049 0x17240d58001018a 0x9603382df006e) (w 0x24e491811d1359 0xdc0d581650049 0x7bc1bd402580ce 0x1be46018a2a817b)))) (q (q (q (w 0xd8c0f782d70506 0x3160d580010b86 0x1aec25680fb1761 0x1a8470e8047059a) (w 0x9437780c507ee 0x11e000803700ce 0x30845b881ef0b11 0x19c01280bd008e)) (q (w 0x11e00081ab006e 0xe0c1d2829517b1 0x11c046800305e6 0x1bbc0d5802507ee) (w 0x1722001c0810002 0x9608e8a430fa2 0x40d58d5b08d1 0x108c0808796808f))) (q (q (w 0xbc43ad8255162a 0x178c22f849d0f4a 0x1a8419f82690b86 0xe441e386ef092a) (w 0x4146a384590896 0x158c01284a50f42 0x422781ab08d2 0x9540e98dba80cf)) (q (w 0x13ec256875b061a 0x1e946e98cf90dd2 0x19c1ef82af0a1a 0x1c346a3845902c6) (w 0xe4419f8435008e 0x129437784950d42 0x113c3528563004a 0x6ac23480370902)))))))) (q (q (q (q (q (q (q (w 0x41400180010aba 0x58c08d810b0582 0xdc240855d0ac6 0x11e000850d0006) (w 0x82c12683bf0935 0x1b2436182a10aee 0x172c2e484b30c66 0x1164134844b008e)) (q (w 0x125435086ef1a8e 0x158c01284a50f42 0x6ac23480370902 0x11e0008003089e) (w 0x16ac3f782691ce5 0x1fcc6e985c11a62 0x1a840d584690dde 0x11c03c84a5023a))) (q (q (w 0xc2408495089e 0x2da001c0370002 0x184a01bcbd907ee 0x1c2c51a404784de) (w 0x1dec15f406793ea 0x20636386c3052e 0x2043a28433057d 0x7d437787a50d42)) (q (w 0x4001845713da 0x1a54023868e8103 0x170c040856d0aca 0x2572023c5e30006) (w 0xf7a040c94f0e16 0x297427186eb055e 0x1e944f686a10dde 0x2f5c22f800103ea)))) (q (q (q (w 0x1f0454087eb0102 0x19c3f981f50f4a 0xf3c00081ab0006 0x138c52e8080811b) (w 0x1d643f68e1708f2 0x1a84377808d1a62 0x1fcc02381f513da 0xc00081ab00ce)) (q (w 0x188402b8354808f 0x11c11b8e1d059a 0x1a8422b86ef0bc6 0xc00081f513da) (w 0x19e00783e0808f 0x1e841a9829b0451 0x15041cb40818d42 0x23625e86010aa6))) (q (q (w 0x2f61f88bd907cd 0x31600680110131 0x1b2207dc43114c1 0x2372080c71309a2) (w 0xf6a085c17502fa 0x2a2a094c409080e 0x4d63d586a10e26 0x36e20a4c13901d5)) (q (w 0x4c46e0414b8f4e 0x2d1425385e8829f 0x46c0d0415182c6 0x156c34b416580ca) (w 0x26447608a2882d3 0x17c0a841959386 0x1a44c9415180e2 0x74e243834c836f))))) (q (q (q (q (w 0x7de13e81330791 0x3162103c6591b85 0x201c3fe83990612 0x84193828d107e) (w 0x8634e8d2919ba 0x8a62db864b19c1 0x8de2718b451421 0x34ec0cf87791921)) (q (w 0x1b3c34987c10462 0x2e42d3864b0b6e 0x11c502860702c6 0x1c7416f80208503) (w 0x17429685330966 0x1b3c0cf81a31b52 0xa0c11886968507 0x278c51886591286))) (q (q (w 0x11c502860702c6 0x28d417b8281084e 0x1b3c1b08a250d3a 0x11c50286070d1e) (w 0x3b7c1ef42818502 0x58c15b8e970e9e 0x14ac37787191326 0xa0426682290172)) (q (w 0x11c5028607046e 0x1cf417d42379422 0xa061fd829b14ca 0x2440d1824511fd) (w 0x424553409180ba 0x9044a180c7135a 0x21e44f188010036 0x1dda084c95f08ce)))) (q (q (q (w 0x21e42f588c10da6 0xaec0b183d108ce 0x28942888a348507 0x27d44d6809101de) (w 0x19c427386d314a6 0x278c2f48b450cde 0xf7c1cc82bb02c6 0xa0a147c16307b6)) (q (w 0x58c2f4866f0ce6 0x157c5dc8ca48507 0x289434e86b11a52 0x68c02e82f90536) (w 0x250c12080a1020e 0x2bf44d683fb018e 0x1184203873d12be 0x28141578283080a))) (q (q (w 0x264c21381630002 0x19cc1cc81088507 0xd5c71283dd1cb6 0x450282831d2e) (w 0xa0e4c9842702c6 0xa3a160c16307bd 0x257a141c9930506 0xf6c23083fb013e)) (q (w 0x39b450e82371456 0x26b44c989f50732 0x39b450e428f8bc6 0x234a184c04705e3) (w 0x1522191c1390256 0x38dc1c743278992 0x127c24d83310c6e 0x1f043f5433188e6)))))) (q (q (q (q (q (w 0x2bf408f8aa6867f 0x17e43518436823f 0x1cc21a4c5bb0f56 0x98a1a9cba709d2) (w 0x17ac2f3821f02b2 0x18b47598a1d1246 0x16e44698019006a 0xcec2b9855506a6)) (q (w 0x1334361844304fa 0xc24502879f0c22 0x138c27b84fb1422 0x11a44c989e31462) (w 0x133429740358d42 0x2d20acc6a10c22 0x1a8429784c90816 0x28141848a110b76))) (q (q (w 0x87e01a877f02b2 0x24c03582450349 0x181450e88ff1246 0xcd42d685f701ba) (w 0x13402a805107aa 0x15dc469874b016a 0x1b2436281010992 0x28442de85bb043e)) (q (w 0x1bac0ac8a050612 0x264c3c3877f0dce 0xbc206ec0350d42 0x28445bd81018986) (w 0x404548421f8612 0x12f405c872e848b 0x234c7368a1d0c02 0xd423482d9043e)))) (q (q (q (w 0x28141848a110f56 0x17e2131c6a115de 0x4d43d5826300aa 0x2bbc50283091422) (w 0x98e06e80350d42 0x91618482451421 0x14c20acc79f02b1 0x32d467f802b0202)) (q (w 0x1eac02a8437043e 0xc241228a11026a 0x3741318159140a 0x15601a86a108d2) (w 0x374c72983270169 0x1a840ad826711fe 0x13240cc86c281bb 0x46c31d86488203))) (q (q (w 0x15ec62e85cb0b8e 0xd244bc8a1d016a 0x278c51880dd12be 0x13401e86a11326) (w 0x12cc2628923026a 0x13402881010886 0x4d43d5843705b2 0xd435083091422)) (q (w 0x15403c89c50f42 0x153430382f080a3 0x1e840288a05099a 0xd6350803500aa) (w 0x1460be817511a5 0x1562db864b14dd 0x4f42ec85650d1d 0x19e206ec6550c12))))) (q (q (q (q (w 0x182409e826f0c3e 0x287402a80dd016a 0xac1f1405587fa 0x2d63d1813d07d2) (w 0x287202ace6900a9 0x37651a87f904de 0x2842080c77b1745 0x15450283091daa)) (q (w 0x4d63bf83e28237 0x6f45c384931ccd 0xf0c080811b0422 0x5d452c411b87fe) (w 0x28141848a110236 0x46e1ff813500aa 0x46c09ac60305e1 0x15450283091422))) (q (q (w 0x28743018a588237 0x14446985bd1cda 0xc24508811b0532 0x6e208dc055140a) (w 0x46c0be807d026a 0x15450283091422 0x4d40dd407d87fe 0x4ac028821101ba)) (q (w 0x28441ff807d0272 0x1f602a8a050612 0x46e0be86051bf1 0x234a09ac39f15d1) (w 0xff4754811b1cca 0x28141848a110c0a 0x33dc323415980aa 0x2f441d88d6b0c3e)))) (q (q (q (w 0x5f4028832307fa 0xc2450882f10c06 0x14602a8a0502b2 0x2f441d88a470d01) (w 0x29643bf87950c06 0xbc430180511bd2 0x28141848a110f4e 0x12243f5405180aa)) (q (w 0x14606e805080ab 0x3760cf81550349 0x392c06e888d0039 0x100a00ec161194a) (w 0x37624e85a308e6 0x74a0aac4d50bb1 0x1c4467e41598efe 0x666289869082c3))) (q (q (w 0x74e12a8b15101d 0x8464d582c305c5 0x7060e082f50661 0x1b0c365829d0e3d) (w 0x1e3c278810e843f 0x144a087cb83067a 0x138c73542459d36 0x24ac0ea863e84c7)) (q (w 0x9a41388587033e 0x2cc2da867d0462 0x178c3d385fb064a 0x2522059c5c30336) (w 0x15942ec429d82b6 0xb8e0368ec485b3 0x267217ac54f0d81 0x252405982330766))))))) (q (q (q (q (q (q (w 0x6641d78c6d1212 0x24ac5ff89ad0336 0x1ccc25b82ac8167 0x10a43f089a31552) (w 0x2cc32f81e90712 0x266c287845f06da 0x26b40908c5f048a 0x66c108899517fe)) (q (w 0xa7448440b38332 0x7a6192819a8243 0x25245ff8c6d1359 0x7a4301890902b6) (w 0x6640598211132a 0x97c09041998336 0x19ec108899515aa 0x2ce05981990336))) (q (q (w 0x4864a081171241 0x30cc070856b0161 0x111c224835906d6 0x28443f98a0e8163) (w 0x66e2cd86570333 0x7a60798d5704d9 0x181c34942119736 0x315449b42458cae)) (q (w 0x27dc73b86330cbe 0x1de41d6429d848a 0x193436782f5076a 0x56c11c819e855b) (w 0x282c3d28a8112a6 0x2cc1c9811d055a 0x193477e8a7311ee 0x183448a829d1a36)))) (q (q (q (w 0xb0c4db87bb03d2 0x1a520f4c24513ee 0x281c0f4865b0b56 0x9b432d869283d3) (w 0x8e62e1861301e6 0x186c059842503c9 0x1e6c2518a7314da 0x26dc11c89f70952)) (q (w 0xf5c0ff42398586 0x18cc32f8cf7126e 0x27dc30986930d2e 0x8e404e853f15c2) (w 0x28220ffc9e9122a 0x2ca11cc3d71632 0x8e424d83fd161e 0x24dc68d809d0a7e))) (q (q (w 0x18cc326865f0cb6 0x79609181e48473 0xfac5368937084a 0x2cc1d48a090f32) (w 0xb0c4db823914e6 0x27a40ff816b130e 0x281c3f98a1103d2 0x27da0b5ca0f0ff2)) (q (w 0x281c0ff816b0336 0x1fe43f98a1103d2 0x12dc4b3416b941e 0x2cc0cdc7331412) (w 0x310453987e107ae 0x2b844fb87a50c9a 0x66a0ffca0b03e2 0x17143f080b30f32))))) (q (q (q (q (w 0x7fc136865b14e6 0x2b844fb80ff130e 0x9b20cdca0b03e2 0xf4c30980f3083a) (w 0x7c407f8ae10336 0x27a4385816b1416 0x1fcc5038a1103d2 0x2f420b5ca0f0ff2)) (q (w 0x111c059419b8c96 0x27dc08b819e83d3 0x281c0b5823115c2 0x186c0cf41ff8ff2) (w 0x56c1348231089a 0x97c4a98ad7122a 0x281c16189b702d6 0x56c0ff8a0f0ff2))) (q (q (w 0x245449b8953136e 0x2b5c134825f0586 0x5ac50787f9140e 0x2ca0ccc19902d7) (w 0xda43f641ff889a 0xe4422f83c5170e 0x58c15783dd07be 0x27d403b8a2a8473)) (q (w 0x8e414087190e2a 0xa6c1fd807d1246 0x341a11cc0690f46 0x1e8c22384ef0a0a) (w 0x111c6a1426d87f6 0x9f417c83810e7a 0x308450e82830122 0x178c0b18239046e)))) (q (q (q (w 0x1f449187a305be 0x2ec2048c3fb00d2 0x2444e28239873e 0x2460348a2b07f6) (w 0x271211cc3fb0471 0x27d42738239168a 0x1f44918a2b0122 0x8fc526407d80d2)) (q (w 0x13bc17f810511fe 0x248c1fd87a3088e 0x1a4063894300a2 0xb3c164826c8123) (w 0x92c048895e818f 0x41402889230123 0x1e8c27781431286 0x148401b423980d2))) (q (q (w 0x2444a14037873e 0x271427781050286 0x14449187a3006e 0x1c5c029403780d2) (w 0xdc421983150b26 0x1e9423b875b0fe2 0x31c01b83110702 0xf8201bc0690bc6)) (q (w 0x3014339810903ee 0x396c11b8391143a 0x27d414783dd07be 0x2d1421384e71c4a) (w 0xb7c3d183ab0bc6 0x58c1578a2b07f6 0xd1403480511246 0x8e401b807d058e)))))) (q (q (q (q (q (w 0xb14165826c80a7 0xdc03e8053138a 0x1654469403780d2 0x14141cf87a3186a) (w 0x14e4e283f1088e 0xe7c02983110d05 0x341a029c9c507e2 0x9042f0407d8266)) (q (w 0x17ec2fe8a1d13ea 0x250c08280511246 0x14ec4fa40918286 0x28440508a1d0c0e) (w 0x41402889230122 0xc62048c1431286 0x257c05d85b11766 0x8cc02e89f511fe))) (q (q (w 0x293471e853b047e 0x257a063c0a1143a 0x8cc4fa8a1d12f2 0x6840cf80710482) (w 0x25e42e789f48213 0x9f41508d1f143a 0x11d418c8447078a 0x4ce50880511246)) (q (w 0x4cc4af815b0491 0x28ac0288923018e 0x31c50885b5070a 0x50c03e89430122) (w 0x14449187a3020a 0x30cc01880b08267 0x99c0d188ff00ba 0x56c2448b870896)))) (q (q (q (w 0x1444918ccd0466 0xf2419b831912be 0x14c4c987a3078e 0x54c0848a108063) (w 0x1f40998943018e 0x14c01881050286 0xc602889231326 0x2872048c0911b71)) (q (w 0xa84058cd1f16b6 0x11d418c84470786 0x31e2f180511246 0x244645895f0312) (w 0x24622f80511246 0x248c0488eb91421 0x2842048c45f00a2 0x54c0b1895f018e))) (q (q (w 0x14449183db1916 0x1e54048807d08be 0x264c01887890722 0xb441e1403180a6) (w 0x2c41528321065a 0xf6c0a981631422 0x1462048c0511246 0x17ec2ee84b31a96)) (q (w 0x347c4fa8a1d00e2 0x248c3d185e31a6a 0x2c63ca878900a2 0x2c7c5c384e30c4d) (w 0x297c2598da713ea 0x14449187a30bba 0x1a1447f40c780fa 0x181c34489f50b06))))) (q (q (q (q (w 0x19640078943018e 0x31e02889230c96 0xbf447f802712bd 0x3bc403886850b2e) (w 0x12cc6668b8713ea 0x177c6d08dab0c0e 0x248c3d180c71b46 0x177a013c07d00a2)) (q (w 0x1e8c013865509aa 0xeec24c402780fa 0x29c30a80870076 0x1443d18c7309aa) (w 0x29e1d0861d0f2a 0x72a063c61d0931 0x7ec2068e090fc6 0x1434043803b0136))) (q (q (w 0xee12085dd0c2a 0xec62384cf13e9 0x54441888970a6e 0x1864401845b05ca) (w 0x90433581070346 0x333422583bb0142 0x1e8c31980c7084a 0x641d089e31462)) (q (w 0xf7415b816d0122 0x28741fa88ff0722 0x58c3c487930f2a 0xee02889231422) (w 0xec6d186390bbd 0x28741fa88ff014e 0xabc15b8a2b004e 0x2c4508816307ba)))) (q (q (q (w 0x234c1c887a3144a 0x1e243c987950746 0x9e028892300fa 0xc841e182d11d6d) (w 0x234c01382a509b2 0x1f43c987950746 0x28746578614804f 0x127a01dc0511246)) (q (w 0x16041b9803b0d12 0xee028892313ea 0x14b42b380b90cd5 0x257c118822c8123) (w 0x27d403882fd0346 0x58c5a284e30122 0x17447528a110326 0x248c1e785b50c52))) (q (q (w 0x1ac42af801c8123 0x1a74272401d8d66 0x90408381a3003a 0x284450e81630142) (w 0xec28685fd0c0e 0xe451280910bba 0x3400c81450056 0x14449189e30b86)) (q (w 0xf1c225843d199a 0x1f401383c904fa 0xe641ee40198f46 0x19cc15b82c108ce) (w 0x1940b185e909ca 0xd63898034803b 0x7663e887f0039 0x28ac21381a3033e))))))))) (q (q (q (q (q (q (q (q (w 0x28441208163006a 0x25dc303827b143a 0x248c4c989e30a1a 0x287201dc0e500a2) (w 0x28d417385fb0ff2 0x1eac35082af0dd2 0xf1c5c3875b05d6 0x1c43d183c904fa)) (q (w 0x246028892313ea 0x8c411f858311fd 0x333402889230137 0x24450881630346) (w 0x27d403885cf1456 0x234c6bb85b90076 0x333402889230032 0x2e1c1a283c904fa))) (q (q (w 0x11a40188027078e 0x1e8c03e899300a6 0x257c30e82b28033 0x8c411f823311fe) (w 0x1eac6e786348123 0x2034508895f03b2 0x68c0a9816302b6 0x12d42e78a2b0122)) (q (w 0x27d406286bf0d72 0x234c2dc803b0bbe 0x14449183cf028a 0x9f4225843d199a) (w 0xf1c5c383450792 0x14c2348031004e 0x643d1807d1326 0x68c0b18a108077)))) (q (q (q (w 0x306c01c809119f6 0x248c01d89c91aee 0x10f466683c900a2 0xc401383c7170e) (w 0x1f44c9805308d2 0x7201dc0190f46 0x58c0cf801d820e 0x287467d82411422)) (q (w 0x17c4fa8c0717e2 0x248c4f1803b00e2 0x333419b83c900a2 0x9c1e38b87068a) (w 0x264c02984690062 0x6600c87a300fa 0x1ac47f82710b05 0xee2da814a804f))) (q (q (w 0x17e17880190bf6 0x7203ec163188d 0x3a5c0d1819f06ae 0x58c4f182b70582) (w 0x7650e824100fa 0x67c032810709c9 0x90403e801d0346 0x58c2348993143a)) (q (w 0x248a00ec0511246 0x10fa013c051004e 0x2ec2d8807b0742 0x4144af88ff1aee) (w 0x68c71e82fd047e 0x8dc5158035004e 0x248c0b180311326 0x17c508801d00a2))))) (q (q (q (q (w 0x14c00c800b007a 0x26c0d1401d8f46 0x144491807102c6 0xc44c9801d13ea) (w 0x76029805f1422 0x125c2698339015d 0x9a42ef820b186e 0xe843ca83c30cb2)) (q (w 0xbc43d18143078e 0x2c00e8ccd1286 0x158200cc0310032 0xe2c24e401d8bf6) (w 0x1e9419f40278892 0xd620d82548063 0xd42029c65502a9 0x90c090405f8736))) (q (q (w 0xc245024065820a 0x355c698407b9422 0x24632e864f00fb 0x3cc117841d1a61) (w 0xee469e409b8c02 0x29e11d819e8143 0x25740ad80a11436 0x2860348a0f18da)) (q (w 0x4747148c951405 0x283c05080af820a 0x8d431240a180d2 0x1e9c50d833305ea) (w 0x2e673680b18b6a 0x9a4048c0910d25 0x286c16980bb8c02 0x28d405c8a031cda)))) (q (q (q (w 0x16c447e40b98142 0x67c118823f0d2e 0x2eea063c163022a 0x41e4a080e584d2) (w 0xc5018607018e 0x283c7368a1b018f 0x2864f980a10172 0x29a05cc45f1881)) (q (w 0x31b4057895d02b6 0x27cc7368069141e 0x25740a98e2a814f 0x23430085f11282) (w 0x283a057c4f70176 0x29c50d80af018e 0x280a050c0a113e6 0x18043038a0f0006))) (q (q (w 0x4a41a78394814f 0x32a2057c3dd07b6 0x16b435340bb8f4e 0x37a2063cd310c4a) (w 0x270408f41098f4e 0xaf42008599070e 0x2c140ca89410576 0x11b423b846f05ba)) (q (w 0x277c516845f049a 0x181408480c7079e 0x28a427c80a11242 0x1a450789f309ee) (w 0xbcc535411f9cda 0x11fa094ca291446 0x2d3c3a7812908ca 0x1e9c27184f7023e)))))) (q (q (q (q (q (w 0x31c05d8a030f76 0x28449086050212 0x27cc7368069141e 0x28449086050be2) (w 0x39b40348a0f13e6 0x10940f289408177 0x159c2b487e11b9a 0x37642658a030a5a)) (q (w 0x652063c069141e 0x117c3ac866906ba 0x1a9c3bf85b513ba 0x34c463c84391882) (w 0x19ec1e78e2d018e 0x1a450787a70c0a 0x34ea045c08b0f76 0xf8404584f709e2))) (q (q (w 0x1eec05d817d02ea 0x39b40348a0f0f4e 0x22e050892113e6 0x1e9c2d582f51a61) (w 0x13dc2788a1b0762 0x14f40cd807c8177 0x2ec50780031406 0x2ee50d860d04de)) (q (w 0x283a063c60d0335 0x31c50180031c5a 0x1f2063c9210c1a 0xc50783b10b56) (w 0x2ec063860d04de 0x1f208fca1b1242 0x280c03eca1b0a7a 0x183405d80c7023e)))) (q (q (q (w 0x24840458a1b04de 0x2a8a045c9f30142 0x46c1f040a18caa 0xf8205dcd591cca) (w 0x2aac26089771ae6 0x2ec50780031406 0xff4137860d1ab2 0x16dc03e40038166)) (q (w 0x11c501867b14be 0x17b4325807c818f 0x280c06383e1023f 0x22c33d80b3008e) (w 0x19ec08f40c793e6 0x4a61178d30823f 0x31440a9824912b9 0x18ac4a081210206))) (q (q (w 0x16f41d189210c9e 0x1a4c08f8a030252 0x26e226809a8207 0x2408180f114b1) (w 0xbd433641038b7a 0x1e9c53a8169011a 0x33fc015852c811b 0xd3427685a70796)) (q (w 0x47e1f086251a62 0x145408f864f16ad 0x26c046844b025e 0x23608183e11a6a) (w 0x242fb8109001d 0x40c1f0808d031e 0x2cc1e780c7141e 0x264f9808b0006))))) (q (q (q (q (w 0x2364a0812116e1 0x244046803b1405 0xc059809b146a 0x19ec2b0807c8077) (w 0x283c0238a0300fb 0x27cc04580090076 0x174c24583368013 0x34c408682bf0fd6)) (q (w 0x1e343ca85b7046a 0x264201dc7a30f0e 0x2363d184ef1642 0x283c04681050495) (w 0x192c698809d18f2 0x257413489410462 0x168413888fd04be 0x92c507408d8f46))) (q (q (w 0x176c1f081050296 0x9a44a0808d0bda 0x1e8c52f825f12ba 0x25740ad80b30076) (w 0xee001892104be 0x280c046c121033d 0x97c4ae815b0076 0x2484004823104d2)) (q (w 0x29c4f9808b0006 0x39b450d400393e6 0x2650780690006 0xc50d8c6d1cd9) (w 0x181405d403b8012 0x369c5b0409187fa 0x1e74736409b8f46 0x264405f8d1e814f)))) (q (q (q (w 0x178c73682590f76 0x2cc4f980911242 0x240018a1b0116 0x93458a84228123) (w 0x5d447840bb84aa 0xda477b40c78256 0x40417c84470912 0xf8409c829901d6)) (q (w 0x40e1fd80c71652 0x67c082821b1cd9 0x286c081892102b6 0x40e059823112ba) (w 0x40c02e8cd30b31 0x24001808b13e6 0x244118803b12ba 0xe8405383c48207))) (q (q (w 0x43659483e08213 0x2ea063c3fb018e 0x9cc05384ef03fa 0xe840848299018e) (w 0xe0439e8387071a 0x27cc1fd81030926 0xc50d808b0166 0xee048803b0012)) (q (w 0x347c048c4391cd9 0x432053c9910bc6 0x2ee05981390256 0xf0a048c0911435) (w 0x29cc05d80c79876 0x39b43ce844d1532 0x2ee05983fd1436 0x113454c80c714e5))))))) (q (q (q (q (q (q (w 0x248404880ba818f 0x286c004803b014e 0x27cc04580b30006 0xf847618bda8007) (w 0x34140a9818d030a 0x261de839f07e2 0x93a01dc5950165 0x243a045ca1b0006)) (q (w 0xf841d382790b7a 0x181408d8a0d173e 0xc1c179409182fe 0x29e1f886ef089e) (w 0x182c6fd81ed1e99 0x280c05380008177 0xe7c1028c0501de 0x181c138807c814f))) (q (q (w 0x2b72077c0471406 0x54c52f847117c6 0xbf40d180b312ba 0x40e11f800b082e) (w 0x40c084c3f10165 0x3bc47e806b082e 0x181c16f82071282 0x1f2035c0471406)) (q (w 0x181c1ce895d04be 0x41c05980471406 0x3be0238a030c0e 0x11c412f818717bd) (w 0x35dc082824b12ba 0xe7c1f882df0d4a 0x280c69589410f46 0x14b2081c3e1008e)))) (q (q (q (w 0x14b2083c059009a 0x41c1f2804b00ae 0xef411484cd0e7e 0x25dc1f081031446) (w 0x280c30382df07e2 0x270c03580ef008e 0x3be0c2849080d7 0xa427b871d0a69)) (q (w 0x16ac32a80531d6a 0x2c2081c4cf0c02 0x19ec0818d31097a 0x168469840b185be) (w 0xf8405882290f3e 0x16d40ea8d2101de 0x2502058c7af0c02 0x246cc895d0466))) (q (q (w 0x261f8839f1506 0x3be30082691b65 0x65c161800905ae 0x41e312833c8207) (w 0x23f42d880a301b5 0x99c118805d1282 0xde40cf8ec71c56 0x62c004895d0166)) (q (w 0x41c2a78de902a6 0x1ebc30081970206 0x14d2004c00b1406 0x9c404380db0066) (w 0x257413388fd0b62 0x2c30081530316 0xfc409a40338402 0x3bc20b8940810f))))) (q (q (q (q (w 0x2fa415780870166 0x14d447e84e300ba 0x16ac2658d370a56 0x8040198de91a62) (w 0x180416f8a290e3a 0x2c40048a230f5e 0x2427b833c8013 0x6340c283e08013)) (q (w 0x21e3008df08067 0xcc0438bef07c1 0x270c0358a0f0012 0xf841d38ab88013) (w 0x11cc1fb83e50596 0x11ec162817080d7 0x9a432c8209029e 0x211c0e4408787ee))) (q (q (w 0x10c00d8c7d0bca 0xe74119824b0166 0xbcc34e80871282 0x2dc6d28a291446) (w 0xe9c07e80f101f2 0x280c30383f713be 0x43c5078473008e 0x6e4c8806b02a6)) (q (w 0x31f434e88470519 0xe741258a290226 0x1cfc29986ef0e2e 0x1774511864b0966) (w 0x26444ef8da50bb6 0xf40238a030c0e 0xf432c8940807b 0x11c50186070bb6)))) (q (q (q (w 0x7bc1258940807b 0x5c42ce803d020a 0xf8410282cb00ae 0x283c23983f70036) (w 0x6e4c8806b021e 0x25740c3818107c1 0x6e4c8806b0036 0x11c501860700f9)) (q (w 0x97c0c58a0f007b 0xf612f803c8087 0x18043d78d0d0975 0xfdc021803d141e) (w 0x81c1ce8940807b 0x29c50180b30c0e 0x25740878a0f008e 0xfdc00d800d007a))) (q (q (w 0x264e180091322 0x2ec766817307c1 0x24450780471406 0x6e13783f902ee) (w 0x22c00d80091241 0xe4f980031386 0x13c46ca83470cd9 0xf92004c5470a9e)) (q (w 0x189200dc04d0096 0x18040c28b7b1bd2 0x181c050403d8f5e 0x13612f86948087) (w 0x3b5a035c507068d 0x6203ec3a702e6 0x66508807b006e 0x5aa01bc29f0291)))))) (q (q (q (q (q (w 0x1a4503408780d2 0x28626b800e8123 0x28e3ac84fd0d4d 0x2892053c2690381) (w 0x10ec10540b19dd2 0x2ee0be83e0816f 0xb41ed805f07bd 0x1d643f640db879e)) (q (w 0x1d642c5802e81df 0x2ee05d8a00805f 0x280204dc09b0165 0x160a05dc0bb02ea) (w 0x36a07ec5a304a6 0x58c6a240db82ca 0x169c39f82868207 0x4c03341078b56))) (q (q (w 0x1974186864f00cf 0x19e00a8066821b 0x19a087c013050d 0x19a089c6530cce) (w 0x171408fc6510cc2 0x68a097c0a30253 0x16ac0334133837e 0x5162ba8342826b)) (q (w 0x1b413281271249 0x8c40cf81a502b6 0x216c0af853a824f 0xf7415883cf005a) (w 0xe4c13f839302c6 0x1aa411185ac8293 0x5620a7cd3d1d36 0x5463bd834d042e)))) (q (q (q (w 0x1f7a0aac7a705e9 0x2ca0acc7e10c5e 0x152c2d2415f8896 0x436354810c82cb) (w 0x5a615084490789 0x2bc20b5c65102c9 0x5b63d38a490b22 0x16d40b685bf08f9)) (q (w 0x1a43cd89870f4e 0x5ce0bc852682e3 0x94423c81830ffd 0x31b4034898682eb) (w 0x5e661a80b282ef 0x364a0bfc2c31b25 0x262413486950cbe 0x128c6c941818a52))) (q (q (w 0x1e5c350898a8307 0xe4408283c116fa 0x322c054820b01ba 0x93430e847b0eae) (w 0x1f9c0eb875b08be 0x1f0431882f50fd6 0x16bc2d480230b76 0x241c0ad82e311d6)) (q (w 0x1a1c30086031306 0x11c4c387a704d2 0x1a4a06ec5291312 0x11c4c380dd021a) (w 0x9a40c08183130a 0x5fc4be85291312 0x251c0bb8d9281bb 0x6da06ec0dd021b))))) (q (q (q (q (w 0x364a0bbc9870fe6 0x14a44c486950cae 0x1a542ac83668303 0x261402389870762) (w 0x37429489890302 0x8c3268d928303 0x60434385670d52 0x14a44c48047130e)) (q (w 0xfb40bf897c8047 0x5fe06e89290466 0x180c4838559021a 0x11c4c380230d26) (w 0x8e06e85291312 0x14a44c485fb02ed 0x364a086c023130a 0x2614086817182e2))) (q (q (w 0x15640bf40238046 0x9bc483842b01ba 0x37629489890046 0x43606e81711309) (w 0x261c4c1815d05c5 0x261408685fb0c0e 0x9c448388eb01ba 0x2624011826f0856)) (q (w 0x1dec56c40238a52 0x4360ad82e281bb 0x2ce2011c0231321 0x5c608e87750696) (w 0x2660708d510131 0x2ca0bbc42f0165 0xe8c0594137826e 0x2de0a180b682ff)))) (q (q (q (w 0x14a0a1c77b1829 0x2ca029c6090276 0x1c5418b413b87fa 0x60e35483b08303) (w 0x2ca0c2c4550165 0xa4c0594187853e 0x62e1e280b28313 0x2ca0c9c3c90165)) (q (w 0x10f40594195878e 0x6de22480b28337 0x2ca09ec13d0165 0xf0c05941bf8796) (w 0x51e1d581468383 0x2ca09fc13f0165 0x4e4059412b8256 0x7263ce80b28273))) (q (q (w 0x2ca0e5c7a30165 0xfec05941d78f42 0x7be14c80b283db 0x2ca0fbc3f30165) (w 0xe8405941fb873e 0x80614d80b283fb 0x2ca102c2a10165 0xeac2014207854a)) (q (w 0x82e1d582a68413 0x2ca10bc3ab083d 0x2ef4059421b8e9a 0x8b619b80b28447) (w 0x2ca117c5430165 0xf3405942359822 0x8e664480b2846f 0x2ca120cd050165)))))))) (q (q (q (q (q (q (w 0x329c059424398c2 0x93e4bb80b28497 0x2ca128ca5f0165 0x3334059425394e6) (w 0x9b668f80b284cb 0x2ca139c61f0165 0x2acc05942799b4e 0x9fe6df80b284f7)) (q (w 0x2ca140cab70165 0x376c059428389d2 0xa3673280b2850f 0x2ca147cd330165) (w 0x247c05942938982 0xa6e20880b28533 0x2ca14ec3ab06b5 0x5c05940e781ce))) (q (q (w 0xa7e1d5837a802f 0x2ca061c0c30165 0x27c0594045808a 0xa861d58378813f) (w 0x2ca12cc2590165 0x334059406380c6 0xa9618580b2819b 0x2ca123c2470165)) (q (w 0xeac07a4125824a 0xa9e2c280b281eb 0x2ca156c5210165 0xc0c05942ab8556) (w 0x83e10780b28567 0x2ca0d8c3ab0361 0x17b405940eb81d6 0xaf61d586408577)))) (q (q (q (w 0x2ca049c3ab0125 0xeac11e40818102 0x1e603c80b2847b 0x2ca05ec0bd0165) (w 0x404059405180a2 0x2d605a80b28203 0x2ca00cc0190165 0x9c059406580ca)) (q (w 0xde01b80b2804f 0x2ca15fcce30165 0x3f405940c7818e 0x5a60b480b281fb) (w 0x2ca05bc0b70165 0x1b420b40b38302 0x606239867880db 0x39fc296843909c1))) (q (q (w 0x151c0a7857d0016 0x180469e85910b4e 0x4d20a7cc5f1d36 0x2f743b041358b4e) (w 0x78631581e08583 0x1a5c09a84bd02a9 0x16d42fe8c788593 0x16843bd8b828597)) (q (w 0x1dec6d142d18b6a 0xc0b78b8305a7 0x18042da8d210a1a 0x5bc168803c82df) (w 0x13e469f8d80807b 0x63c12f8eea82df 0xf407883e11d66 0x16843bc816f0086))))) (q (q (q (q (w 0x18042d584c70b6a 0x1aac00740438922 0x2d6c0d882211b46 0x10c2da860103aa) (w 0x17c4345801482df 0x368c0d881470bee 0x16d430087790f06 0x5bc34941478086)) (q (w 0x63c6f485f482df 0x16d43d386011b72 0x37a201ec043007a 0x3c42fb8015028e) (w 0x10c30080110576 0x1de46d183e08023 0xf44bc85b50c02 0x25e414140f18022))) (q (q (w 0x3c40b783470b6a 0x463008011007a 0x180401ecdb907c1 0x3c60968eb30b6a) (w 0x175c255817d17dd 0x3acc09680f10ef2 0xf2078c5b50c02 0x446e181310f4e)) (q (w 0x462da860101e2 0x36e42ec84cf0955 0x16d400885db0ef2 0x3e4318403d8c02) (w 0x75401e80151bd2 0x442ed87790ef6 0x462da86010086 0x195432582cb0029)))) (q (q (q (w 0xb2c03340158022 0x3c2568332807b 0x195400a82cb0026 0x3e2da80110c96) (w 0x463d387c10fcd 0x9b2009c1ab0611 0x1e240c9401580f2 0x4ec07e40438ef2)) (q (w 0xec42b38bd080f3 0x3e626d821a81e3 0x93412a8bcd0931 0x4c613e8e42825b) (w 0x1e1c3c685b50431 0x14d4389852d09ea 0x13345b1825b0c16 0x4f409d81b8828f))) (q (q (w 0x16d40a3850b00ae 0x133429685350e26 0x5be5b1825b0c16 0x6e40da848b0fd9) (w 0xc443b0860b0ba6 0x70c2b986cb0416 0x1c4c2da850b00ae 0x182c266852d0a6a)) (q (w 0x43c3cf816f04b6 0x1e445b185b7028e 0x3d2c50e405783e6 0xc3058e6d0fe6) (w 0x15c11e87410a1a 0x7cc0a3810f02de 0x16dc3c884cd0f3e 0x1fd4737405796c6)))))) (q (q (q (q (q (w 0x16dc083820c821f 0x21a02bc05716c6 0x19a02bc0570b6a 0x8a432a873f18ea) (w 0xf8403f8111099a 0x182c02b857f16c6 0x182c54d407f8f3e 0x664034820c820f)) (q (w 0x2d8c1f0807f020e 0x15c3cf860b0afe 0x18f408189b680af 0x6140c381be80ff) (w 0x3cc09a868e8207 0x1c44d941078c02 0x44611981a507da 0x7e00f823f11e5))) (q (q (w 0x53c32d875900cd 0x51e00781071d36 0xfb41da8233015d 0x2be1c9815b154e) (w 0x51e30080f3028d 0x6620b7c197079e 0x5bc04341858356 0x1834137821082df)) (q (w 0x2b5c12241879226 0x6140c38069122a 0xebc0a341878cf6 0x51e1e7816f030e) (w 0x1fc0b7c231033d 0x17c20c3c25f079e 0x61c25f818f8362 0x9a42cd868f0b16)))) (q (q (q (w 0x61e08286570d26 0x1fc0b780690bdd 0x97c0c385db0b6a 0x1e6c1e7869304d2) (w 0x21a03fc6570b36 0x63a03fc07f0bf6 0x39434785db0b16 0x245425f85b50bf6)) (q (w 0x1e6c2cd807f00d2 0x1004011407f8cae 0x17403781bb02df 0x63e1d78086830f) (w 0x1ccc5be8f03053d 0x248448c84b70cca 0x244407f84391236 0x63c0a08913028e))) (q (q (w 0xa7c5be414180fe 0x6c663680868357 0x2542067c7ab019d 0xa420d8c07f0362) (w 0x414751826908a6 0x5043e281b1015e 0x6120d8c07f13fe 0x255a0dac1b10872)) (q (w 0x6d4636811d16fa 0x6d60d881850282 0x8cc2d480d10d29 0x4341f688fb0462) (w 0x6c408e81b5015e 0x3460a087c50cf6 0x1f140578c6d129d 0x279c08e818513e2))))) (w 0x50403f814701a2 0xff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,917576),(2,9298172442926566572048),(3,139103322202196),(4,76171403447234030657413276),(7,123709488275657),(8,15973703895),(9,8322211925),(10,69822218027972258880102425),(11,1031422181740060724),(12,1135024766190583860),(13,855785096552194183),(14,1013430327111753888),(15,60452489735298155850965012),(16,9683608126280673479743481142049248843134893465606),(17,1376296),(18,562996686356914201),(19,855779047694802996),(22,1491011),(23,1108012515953598630),(24,15503941822),(25,118209782145156),(26,138001394286764),(27,846771847970201652),(29,12282028084),(30,981902930562613449),(31,184665178586120209),(33,1112490274037334068),(34,1040432130579152948),(35,15100207189),(38,123709823778975),(40,138548733771828),(41,1013427027905290373),(42,137455463800993),(43,125908377215129),(47,262463237633895815541051154436),(48,2109625644049759155253443901464585),(49,1139534412125569076),(50,73751227189432079069118485),(51,14631420108),(52,2072663),(53,334876068919159280285525790960332462768262),(54,328791911802544145),(57,2109625640724954896890133483814928),(58,64684910551471933620674585),(59,463918595274367001),(60,87971199066164),(61,138552828133500),(62,12282175635),(63,1139534414674845749),(64,574474002144062851230515363892),(67,2072790),(69,15033303112),(70,47153715279618835174596630),(71,4989940759450500810372508963602568),(72,139103255052384),(73,9297843628468399939605),(76,4219236426774196490002951008534662),(77,534855084593248318369779728436),(78,1695919),(79,8523409173135712288820),(80,1031444175261311109),(81,127008090284239),(83,1108009215740797085),(85,66498484090639526938181777),(87,37480611365524249484926996),(88,76170738909512337499529241),(89,69823915646403678597095476),(90,65289853400911828973822004),(91,66498779175494311507755060),(92,16980557887),(93,1040450275608043652),(94,9076622340864987152436),(95,139105000005847),(97,12281348119),(98,900812294652584073),(99,9335151504962786328628),(102,1139531664353034292),(103,139103724822735),(105,508963389520248870),(106,76473634987712128990503090),(107,94568738709654),(109,262468980289811416460074098710),(110,1130524467044843668),(111,1067478469704138912),(114,123709555384477),(115,1035928530884755508),(116,16912678936),(117,846766900167999540),(119,15503843518),(120,1013428677844246681),(121,139103322202328),(122,340323245631276408314010312469946798882869),(123,138551887798344),(124,824242853307400244),(125,562979093835128857),(126,101165808361524),(127,16980435151),(128,1130504672546816052),(129,73751042816591677388529716),(131,1139534415548571849),(132,12416639028),(133,8265109703064537825376),(134,328793011448389649),(135,1835133),(136,60453005780238918110879764),(137,139103053660317),(140,5839134799),(141,7933005276386017091719),(143,139103053717710),(144,702645112270397461),(146,1139536614571450420),(147,5940180384745722683412),(148,1139544861647216846),(149,84122639949876),(150,9224480025729685717164),(151,9335151506614201802965),(152,6087893974217313132617),(153,64080447785769358057480214),(154,123709689569481),(155,86321931657268),(156,84122639835188),(157,12416393268),(158,117108257234996),(159,86321663090740),(161,1130533264211607716),(162,71334777741484990446018724),(163,139103322054711),(164,2535563670041617366103649683841049),(165,118761685926023),(166,139102986543277),(167,626467181415033483927408263320),(168,9076901592632139636936),(170,15436832983),(172,9335178522163846545580),(175,12684861492),(176,360328107062009881),(178,1139544861445947611),(179,55617081744409742328144007),(180,9003042533451945582644),(181,1139544861445939413),(182,1139529467410661583),(183,12416393256),(184,454917993894682649),(185,7969961814928152273044),(186,118208171581587),(187,1013428127953821748),(188,9002857885867223064628),(191,12013690932),(192,1013428677307195552),(193,1013428677844263065),(194,16980295765),(195,65287897906426773749506057),(196,95119098552372),(197,9002857885867223318580),(199,16980385945),(200,7895918115861831000198),(201,9002839868169239298100),(202,9002857885867223187508),(204,1753174),(205,12685107252),(211,626473226745166374270481662112),(212,9076766473646993842329),(213,5756068753671782473781),(219,12684992564),(223,9002857882567748780084),(224,846777896022474804),(226,103366442426528),(227,103907406004244),(228,16980549684),(229,16443416628),(230,50583239565337),(231,8264843990133075779605),(232,5829873772402676318229),(233,73752998410183410258919596),(235,16443547700),(238,3984965150914137202761),(239,1013430876733309081),(240,995397782834741403),(242,382838957366747165),(243,1067476821510561952),(244,12685000756),(245,75566940559939765263630520),(246,12416524340),(247,92919806599220),(248,16980435133),(250,15436677225),(251,101717107875892),(252,328780366661976081),(253,12282388532),(254,12550823988),(255,16980090932),(256,125905424130100),(257,47758325907476334858387476),(258,125905692565556),(259,125905155432500),(260,833265997897203765),(261,774711505958502453),(263,1139548159443583028),(266,5940540695259726127125),(267,100067571884085),(270,83020040822857),(271,604186074281156559751379189893),(273,968391031027605556),(277,8301750990182512992398),(278,9002839868169843277876),(279,139100905914420),(282,9334876752947507666996),(283,1139511871533121588),(284,1107989974219931700),(288,968378385771446324),(289,8117535783463230349364),(291,6789185535630768283700),(292,139627533044989972),(293,1098981675453546548),(294,1564844),(295,65289853477490067149840436),(296,7969952822025367101492),(297,16980344884),(298,12483674284),(300,11342708788),(302,3689691127350883926025),(304,101166882201753),(305,118211594076231),(306,103912170749980),(307,184664628830322705),(310,8412152194057900466201),(313,860288694636150836),(314,9003056068993060839629),(315,6789226075719297343511),(316,73751743860435316169031732),(317,139104999931956),(319,968358592548855860),(320,990910129816936500),(322,81915294171144),(323,139102919041076),(324,3800421132488487018521),(325,139102448681014),(326,65289927187891973176582196),(327,959376132037197876),(329,959377232891158580),(332,139098421887000),(333,1013413280520241204),(334,8264825944947502260245),(336,684608721716158485),(338,1112492474402766900),(339,1139531663682142260),(340,16980558007),(341,611611296037914189754841374772),(342,1098976177224491060),(345,1139531663682084916),(348,3837377671030823395333),(349,990910679572701236),(350,332153477494243710764112688966967449649205),(351,16980475956),(352,74357756485908103752507570),(353,2072759),(356,1013428677844213920),(361,9261256435681768128645),(364,8117540287063730528404),(368,2048183),(369,328779816906178577),(372,1135008269488865308),(378,16510664923),(379,4169432591651031146543),(382,391830211957825544),(386,139103522553910),(391,37480611392548597035008028),(393,779206857906569349),(399,4612140935871526936617),(404,118210252169366),(405,8523364151435908800665),(407,9003042556542897758381),(414,1013428127148851383),(415,16510574782),(416,69521536635568977767620768),(419,1108009217821417670),(434,123709555335313),(442,9298271529816292950212),(443,828759100137644185),(447,1139534415615680665),(458,37480611392548597034950684),(462,391842306719981593),(468,4169428086949006450729),(471,139103322169497),(472,123709488234649),(496,9798992004),(500,73752444949314401802985605),(502,247715573772001300),(519,1139544858492641433),(521,468430990793433129),(522,131407076245671),(524,562980193548083225),(528,860217768753225753),(534,3209981195944173215769),(540,16980418775),(545,76171329691790631067287748),(546,110620845033842073299173446),(562,1139548160047816861),(574,139104731693276),(577,125359358812256),(578,454910296508121096),(583,139102583947348),(584,123709488275606),(593,16980287645),(596,1139534415615606868),(597,108311694327940),(599,1139532216055480416),(600,15436906723),(607,1139534415213011077),(622,103366442352689),(623,1026937276696404133),(629,468430989786751023),(640,609136323133350497794323972231),(651,968387732090044559),(654,3136275284443231625238),(668,8523409190179820527769),(669,3210062261837581459476),(674,1139548161054449852),(680,120406322233476),(683,7379400274594278998037),(696,116561655931021),(704,328789163828871193),(717,123709823819929),(736,1794231),(738,139104597369052),(742,414377899526103069),(743,3800358072196287201305),(782,12483698833),(785,1139534415614607388),(794,1031444175731146949),(827,55011954468043910849945653),(847,73752592523266994365309061),(852,118761685917903),(859,138554371571901),(862,9335065929974743187604),(878,12349333661),(879,1076488417872240814),(926,12483698857),(932,138554371768492),(939,1013411083040702621),(944,131407076245678),(1008,139104060407996),(1014,1949886),(1026,103366442475687),(1028,1823994134176776196),(1073,33853833920188962826453008),(1127,981901280825409620),(1134,1008886589873487968),(1137,900803498021822473),(1171,15906668685),(1176,3984965149811403989012),(1201,8523364151435908554902),(1262,9335178535359596953804),(1270,15302459497),(1292,1008926177124515936),(1313,382838957366747161),(1321,34088551882774),(1323,139104060408021),(1329,1134995625105686558),(1332,130618134431408136),(1333,495453140528439366),(1334,139104597278908),(1342,977365238222078024),(1344,16779231391),(1363,30240126828564),(1365,689132664120836148),(1373,123705729663118),(1391,1139534415481462938),(1400,16980558062),(1407,13422633001),(1410,34088551882790),(1418,16845750444),(1420,55531511914569),(1424,184665178586136593),(1430,382836208453320729),(1432,4058752127206357917734),(1441,3800308532600386084889),(1450,604181237950603217833564741682),(1454,113260906021007),(1458,4169292949822187552793),(1464,68725181227028),(1470,55531042054164),(1473,16778977463),(1496,101167352135846),(1499,963880278937100359),(1500,56630687899670),(1504,1071983718196297894),(1508,887266306565939208),(1512,123709823844505),(1518,9076874545743393079471),(1530,1134986279256465449),(1532,954848893111279751),(1534,118209849327775),(1545,9297978755151536250903),(1548,9298185943824139460677),(1560,806178421851021337),(1568,16980558014),(1571,328785314934104086),(1578,50583239368729),(1583,16980304062),(1590,16980304031),(1592,279253417023758361),(1593,9002984002601856114836),(1599,3726625152843020312601),(1605,279253416822431769),(1610,9335043411426850447508),(1613,103365905473693),(1625,3837386676580274069545),(1672,1135044561560633374),(1674,247725469846462489),(1675,1139544860976062652),(1684,468430992873914404),(1686,3837386668332527419400),(1687,604183655912936430039030988932),(1693,137455464136910),(1694,139103657713870),(1699,68725181227033),(1700,972895730300821639),(1702,1067478469435760772),(1719,468400752277233669),(1721,7969822190145161560199),(1727,722988418703555085364703068164),(1728,9076770979996407218326),(1732,1040450275608510671),(1748,238708374383042582),(1752,71637267518359673010102420),(1755,123709823778973),(1756,1108004270019068039),(1758,76472970796818189708927124),(1762,46733808017433),(1763,9076838533990616129671),(1765,74357424381469331744735432),(1772,1139528917520589001),(1776,139101979844796),(1778,463918595274121235),(1780,1108005919353659542),(1781,40136671043592),(1785,16980304055),(1792,1139534415213011140),(1793,139104060448981),(1794,8301994201055266766984),(1813,238707824627228694),(1814,120411020517574),(1818,16040902799),(1824,8301994201055266668677),(1833,120410953269398),(1846,2064481),(1847,15033409632),(1855,118761685328007),(1866,454892702778335252),(1867,4058752127205888016406),(1868,4058752127205888040982),(1869,16980492503),(1873,954848886466486293),(1885,391847256133115929),(1887,7969822190145161552008),(1888,463904850171043881),(1897,468429893160902701),(1908,454910296507981849),(1912,3837283095438514528281),(1926,123616465476724470424158212),(1946,9334507411593541099561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1970121 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3463cc865b0b89 0x35656f821701a9 0x1eac06a80d100cd 0x27b40fa87990d42) (w 0x21c03f8147079e 0x3561268c5e81a3 0x1aba003c007119d 0x253c4ab84b702e2)) (q (w 0x19c0e38de08283 0x17ec35e80f3020a 0x1fc1c98e010b6a 0x2142a841b1810e) (w 0x89c2fc80d9009e 0x16ec49380df044a 0x2160ec81db0c3a 0x109422981e51201))) (q (q (w 0x36c40828b7c81b3 0x37e48c81ab04d2 0x244432d87e10e82 0x51c0d8891301b2) (w 0x5643a180de8357 0x19c32687bd0fc2 0x244448980d90356 0x3660a381b100fe)) (q (w 0x36206fc14d01a9 0x21410441ab9b8a 0x97c34a84a10b66 0x1de451080af12ae) (w 0x5643ef8743066a 0x193456f87bd0fc2 0x1fc3e283cf00ce 0x3645218425023a)))) (q (q (q (w 0x196c06f4159828e 0x79c3f0415982b2 0x2142d941b58cb6 0x5943f086950ef2) (w 0x6d4033864d15be 0x27c4057408584be 0x4743578141096e 0x6aa057c1710d4a)) (q (w 0x8c04280af0d5a 0x10940ac86a51d2a 0x1f1408e8b2d1486 0x3440a3807f0726) (w 0x37c003408581b2 0x6c403f80850952 0x123a003c18f010e 0x61409d8237027a))) (q (q (w 0x1fe00383af04de 0x29b44a882330c45 0x8c03881a318da 0x7fc48989e70392) (w 0x8c41388132810b 0x1fc489808500c6 0x2160a38007010e 0x2140ad8c6d12a1)) (q (w 0x21603f8913010e 0x17ec15d8db90955 0x1e340438e01097e 0x21432b827b0f06) (w 0x7e44734085800e 0x94a057c3ed129e 0x56c0e840d1800e 0x238c14c81a3034a))))) (q (q (q (q (w 0x8c35486970462 0x1c042807f028e 0x3cc03383650cbe 0x36663680d10cb6) (w 0x45c0ad82e311c9 0xa6405781d10aae 0x31b406c80630462 0x197c32d806706ca)) (q (w 0x21400380f301a2 0x1ad2068c14700fe 0x2bc4888919096e 0x9f440283010dde) (w 0x62c39e82a7012a 0x1efc39982ad02f2 0x4940828bf90f1e 0x1a24066827b0fc2))) (q (q (w 0x8c4134827104be 0x7240ff806303da 0x1fc04280070b86 0x8aa031c0d1028e) (w 0x264062804b03c6 0x11ac060861d01c2 0x246462a893a8097 0x7c49940999632)) (q (w 0x12c04c89110aae 0x1a1c344864d0c66 0x18c03f865f01a2 0x24ca00fc147010a) (w 0x24442ab894f0222 0x8c1e7801f0132 0x18c03f865f0c66 0x10e462f8147010a)))) (q (q (q (w 0x94c32d864d00ce 0x1e0428185000e 0x7e02080490909 0x2502020c6f503b9) (w 0x153c33440498b9a 0x13e46c0404b8a8e 0x94400784ab0216 0xa4c02b82ab049e)) (q (w 0x16d42ff82230276 0x404021805480af 0xfa401c8279037a 0x72c09d8d2f0016) (w 0x88c2da85ff027a 0x9fa01cc19900ae 0x12ac0af819b03c2 0x88c14081cb04f2))) (q (q (w 0x4f409d85ff02e6 0x5f473f81b880ab 0x15e2ff813d0276 0x15c02a84d90071) (w 0x31a01cc1990446 0x39bc02840558392 0x15410380ea80c7 0x4e409d806303fe)) (q (w 0x10c13987ea80ff 0x180c0de802b0202 0x4ec09c807f04de 0xa341f0402b8332) (w 0x10e301813b04de 0x1fe0e481ff0329 0x2374095817f00c6 0x66401580430276)))))) (q (q (q (q (q (w 0x10e3d3833e8057 0x2160ff8d1704a5 0x4ec0f587bb00c5 0x18e0ff80628133) (w 0x32ca042c1c90109 0x62417c40c18df6 0x93424680c10046 0x2854031809908be)) (q (w 0x140c027805913d6 0x352427184f909fe 0x4ec07c87a71372 0x13e0cc802b0016) (w 0x12240e081890499 0x1bc69640598276 0x23e402c80998046 0x12240e0827d04d6))) (q (q (w 0x1e4428040598276 0x16c1b581a90192 0xbaa062c50302fa 0xabc167802300de) (w 0x16450a80c5018f 0xa9413588f904ae 0x4ec24481c104fa 0x8c0598a1280b3)) (q (w 0x1bec3888705142a 0x31607c89b88167 0x2c24480b300b2 0x664302802b0072) (w 0x13c0d781ad14fa 0x3363f9805080b3 0x9f437d84b71a51 0x262068c13b0382)))) (q (q (q (w 0x9f40688a130402 0x26637d813b0382 0xadc176837d1435 0xc02037c6fb00de) (w 0x59c10082c70e36 0x7a4249806f0046 0x23e409d8a150132 0x5f412089b904d6)) (q (w 0x16c1b78bc080df 0x65204cc1e905aa 0x322068c77d0f26 0x16c28086ed06de) (w 0x70413e80d1018e 0x23e412b813b0132 0x1c2c50d405b84d6 0x1bc3d5850300b6))) (q (q (w 0x29f40d681af00b2 0x27e40be804f0c0a 0x13e0cc802b0072 0x16609d80630935) (w 0x97202dc13b0389 0x2df42e582eb0c86 0x62c082827d0b92 0xc7c5094063832a)) (q (w 0x18c0e481d700a2 0x91c0988a1280c7 0x1dd40318939002e 0xf7c1ec80ed0722) (w 0x16c01182b70182 0x117c09d811b13d6 0xbbc1b98376802f 0x91c0d9827d00ba))))) (q (q (q (q (w 0x16e0be813b026e 0x6cc02e84dd05dd 0x14202ec17d0276 0x17245b886330566) (w 0x24e413e805d020a 0x1e542fc405b80b6 0x1eac0be81d70316 0x2df4509405d8a06)) (q (w 0x16c075810500ba 0x27ac0598017142a 0x27e402c813b0236 0x5c0e28022802f) (w 0x80401140178276 0x5c1af84a080b7 0x2c062813b00b2 0x66401c802b009e))) (q (q (w 0x5c0db824c802f 0x6ea00bc04f00b2 0x5c13786031cfe 0x66409d802b02fa) (w 0xda015c7f5002f 0x15c04d4037836e 0xe609d813d0bfe 0x69c01b81ad0175)) (q (w 0x317c05f824d00aa 0x103c025806705ea 0x1e9c12987bb010a 0x1440e481ff0072) (w 0x19ec0cc813b0056 0x1fd40284017802e 0x1dec3c781948057 0x1fcc0158a1a806f)))) (q (q (q (w 0x4ec03f80510536 0xdc152812c8057 0xae01581fd0276 0x15401cc10f00a1) (w 0xa6c09d802b040a 0x1a4028402b81d6 0xc0ff80cc809f 0x1e202ac02b0a1a)) (q (w 0x1fcc501405784de 0xac0ff805100b3 0x2d46b9809680a3 0x9bc09d8e050c12) (w 0x5c023805080bb 0x96402a805700ba 0x7fc01c405184de 0x39a015c0510056))) (q (q (w 0x1fcc027403984b2 0x2044f6404f802e 0x1434388802303ea 0x1bbc015813d0272) (w 0x5c3f9801280a3 0x14400b80470116 0x2aaa000c0170002 0x60158001009e)) (q (w 0xc4c071858f0195 0x20c13583110716 0x5e1578b048027 0x24e44fc81131929) (w 0x245c0828115053a 0xedc3ba8ed28057 0x60a027c395061e 0xb1404740518c06))))))) (q (q (q (q (q (q (w 0x8d40bc8029045e 0x7bc0fb81fb0392 0x154019804480ab 0x1ebc2f180150046) (w 0x1163dd8544802b 0x202ac0010531 0x1e6c0b54057842a 0x18e0eb816880bb)) (q (w 0x3c2037c6010591 0x7ec05e40798c06 0x2e005801280ff 0x542009c2a100c9) (w 0x93402140658ef2 0x20637984448087 0xda041c79b025d 0x1e3c3bd822d006a))) (q (q (w 0xde1c38022806b 0x8a045c2950045 0xe04011408f8312 0x2661c68022812f) (w 0x8a059c3f70045 0x22401140b583da 0x2f60f780228113 0x8a05fc2c50045)) (q (w 0xa5c01140c1859a 0x31e17d8022818b 0x8a064c2f90045 0xb7c16d40238602) (w 0x33616f820a8197 0x822068c2df0e3d 0xe6443140d985be 0x33206fc10d1a2a)))) (q (q (q (w 0x33636486c30676 0x982070c79f0d91 0x1e9c03540e382de 0x1ae2fd800f0b6a) (w 0x139c0408f0d11a1 0xcbc06b40819bca 0xadc51586a11936 0x75c40488471afe)) (q (w 0x278c60c8c7f0972 0x9944a180710a1a 0x56c4af815702a6 0x28d43868ef10966) (w 0x1eac068837481af 0x198c50e826d0bf2 0x28142da824302ee 0x58425984e301ae))) (q (q (w 0x143451a870d1de2 0x35e50881531286 0x4140ce8bc901b9 0x39e05a801881bb) (w 0x2842075c2310345 0x1b2c60c40ed8bd2 0x45c53440f18966 0x1dec09f810281f3)) (q (w 0x2d424c41018f1e 0x3040598bb08207 0x19ec53186948183 0x250c13280aa8217) (w 0x23fc1188233020a 0x56c13381a30342 0x2260448e408157 0x3afc0dd817b07c1))))) (q (q (q (q (w 0x43c00d83e0821f 0x43e32580668037 0xf66ec805d0079 0x120a005c0a50015) (w 0x39bc50e80910872 0x18cc0e785c880bb 0x26e4529827b050e 0xb840a98a7d08be)) (q (w 0x1a47298e2d18be 0x294a052c0910f76 0x17e422f89b902a6 0x1e9c3dd8c5f05c2) (w 0x2e41ed41118122 0x46e1c980910f4e 0x54c0ad8963122d 0x21463689550236))) (q (q (w 0x29450c80450efe 0x244067850d09ee 0x18cc0e6411b83e2 0xac49887330fc2) (w 0x26e419580c1122e 0x1143bf87810236 0x27e40528a19010a 0x17428684f7007a)) (q (w 0x10e450981f1019e 0x286c3f98a1d0122 0x24e40898dbc8057 0xf6082812300ae) (w 0x20a02bca1316fa 0x33c02b89f90bfe 0x294a02bc43903e2 0x15c48b815b0172)))) (q (q (q (w 0x24463689550f4e 0x92202bc2c31372 0x44c4fc8939039e 0x15413d815b095e) (w 0xb0c4dc80570002 0x1eec067802b13d6 0x28740488c6d12aa 0x62a015ca1b0fe6)) (q (w 0x56c74c80b51862 0x2bc44dc833b0e9e 0x3104161845f049a 0x15415f81c903fe) (w 0x24463689550f4e 0x245c0b7840e80ab 0x16d4536804b18e2 0x16441d481110efe))) (q (q (w 0x2bc450989b908a2 0x10e4161845f049a 0x31b44aa87a71882 0xac50a809100aa) (w 0x17450d87f3143a 0x1d1c01b81448097 0x9f40f5824d029a 0xf41d48aa702de)) (q (w 0x1e6c3cc89f91426 0x1543d387bb008a 0x12c50c805d142a 0x2874048802b02aa) (w 0x176a01eca1b0fe6 0x16d43cd84af0bfe 0x24e4082812313f2 0xf42128453076a)))))) (q (q (q (q (q (w 0x285404880550726 0x286c3f98a1d0056 0x26e201ec04b00ba 0x2443d3803d0552) (w 0xf650d87f3143a 0x290a022cdf30121 0x27e4509811d009e 0x118c49c84a308ca)) (q (w 0x56c6388e2b08c2 0xf448b80451372 0x55402a804b1432 0x31b44aa802b142a) (w 0x1fcc50e80910f76 0xae02e8a171436 0x6dc0f480bf00fd 0x116047824c807b))) (q (q (w 0x62a025c4e70825 0x702027c1b7011e 0x11605a8103008a 0x10e402acee91445) (w 0x1fe473680870006 0x2d40c540578056 0x9341368795011e 0x1e9c620843902da)) (q (w 0x270a02ec1ff0392 0x554090801507da 0x94c02e80670226 0x185c11d8057010a) (w 0x1a4001850d1242 0x39b40438c6d12ba 0x562e1802b0ff2 0x128436f81af0045)))) (q (q (q (w 0x5bc01b8e531bd2 0xabc5298f3502a6 0x1d6c22f89c3160a 0x7c462f82c30086) (w 0x43d381550022 0x18cc02440119446 0xc440a6803706ee 0x3cd406a816f0002)) (q (w 0x4403384b70002 0x21c00184391446 0xac3fc80151cda 0x6a43bf89dc8023) (w 0x5bc07184a10cd2 0x3b0422880370b22 0x117c1268af11386 0x310421c82c31452))) (q (q (w 0x442a3854f019e 0x1eec2e180150002 0x1fe473680870f4e 0x110407a40118056) (w 0x277452b87df0ade 0x563cd87bb04a6 0x117c2ff8c8b1241 0x5408f8c4102da)) (q (w 0x1e9c3dd87970722 0x16d43cd8c6d12ba 0x33c09440159386 0xb0c00a40238f36) (w 0x280c21c80230962 0x1fe473680870022 0xadc59840118056 0x196c3268066802b))))) (q (q (q (q (w 0xae00383048047 0x4423980071215 0x67c6db8ea28093 0x8c42fc81530092) (w 0x1a54107877f0c06 0x1e9c3dd847d0d1e 0x66462f8e9b06da 0x66202bc01100d2)) (q (w 0x26ca02ec0690872 0x171c25b80070586 0x15c319805d0056 0x3a6c69e858d0b22) (w 0x15e00880690332 0x26ca02ec0070515 0x12400382c31dd2 0x83c3cc802b075e))) (q (q (w 0x15c067802308fa 0xdb43d387bb00ba 0x1a40cc8c5f1d36 0xdfc08340078022) (w 0xac161814e8057 0x1c083802301fe 0x1e00880690332 0x137c05e80ad0af1)) (q (w 0x16d40b68d3c8047 0x1a40cc80070bf6 0x3534701402b8022 0x16d40158d890c6a) (w 0x380425f800f01e6 0x1a40cc80070bf6 0x1e9c6e540078022 0x1261188c468057)))) (q (q (q (w 0xae428d81190101 0x1a7437d84e700c2 0x1762fd80a280af 0x127411883ed14c5) (w 0x24c1c983b5084a 0x19ec5028923138a 0x1272030c0070022 0xed42128431024e)) (q (w 0x270c49082a10726 0x18603087f31406 0x9c40148bf90129 0x127c0c980c902be) (w 0x18405a805b0206 0x1f943b0809706d2 0xa63c7877b0022 0xd0c244856d0d29))) (q (q (w 0x31436585710aca 0x4412680370e8a 0x1c07b800280d3 0x55403c806680ff) (w 0x1ec02380588103 0x11e00380110332 0x1fc03480290fd9 0x1dec0aa80670102)) (q (w 0x11c3d38d3b0f16 0x9c401140298022 0x127c06386890d1a 0x18408180b502be) (w 0xc4404b83690e92 0x19c03f87e50ec2 0x1e34015808102aa 0x1c02387a71a76)))))))) (q (q (q (q (q (q (q (w 0x8e014871b0022 0x16650280b11245 0x1fcc50180551241 0x166003805580b2) (w 0x93402c80b5009d 0x1fc01480230fda 0x34ec3c7877b0102 0x8e00880470f4e)) (q (w 0x2cc5d884150fd9 0x34ec3c7802308e6 0x257a011c0470f4e 0x3a640a9815b1576) (w 0x1c5158923138a 0x54c13140298022 0x28a44e18e990826 0x1d3c71a80290fe6))) (q (q (w 0x27145a1895e809f 0x2572030ca2b1246 0x28a44e189211686 0x117c23c80610fe6) (w 0x1c023804f0fda 0x248c049819e809f 0x2344904061940a 0x8c403087f31406)) (q (w 0x87c2b986951b6e 0xcc0a982750142 0x1d845ee81090652 0x13c23987ed0f1e) (w 0x1e2c3c6802301a2 0x19c3d38d3b0ef6 0x1c023808102aa 0x42402a81f50022)))) (q (q (q (w 0x11cc3f6876117ba 0x1e343c78023009e 0x4403f80811a76 0x1c02381f50f4e) (w 0x9c40ad82028047 0x13434a8db70216 0x4404985c90c66 0x1faa027c0071246)) (q (w 0xe443c78d110842 0x16c0f481d70316 0x248c4e2804f016a 0x13e3d38007140a) (w 0x18cc3228db71281 0x7a40e081050b92 0x248401280b500b6 0x13c3f98a031386))) (q (q (w 0x27402380510b1a 0x2d4031404f8022 0x16e638895e80ab 0x2572030c923138a) (w 0x270c490806398e2 0x1e3c02a80610fe6 0x1f9c22f824d08f2 0x1443d3804f0fda)) (q (w 0x13e0238011000e 0xbdc00f802116f9 0x306434e805901a6 0x281449189c5144a) (w 0xb451a8a311456 0x11c0088051009e 0x1c03f81f50046 0x171c3e68040803f))))) (q (q (q (q (w 0x280c5148a23096e 0x1fc027801f0fe6 0x3c46e2401f8046 0x67a010ca051246) (w 0x1fcc50189210026 0x7a435b82310042 0xdc0458499093e 0x1e2c58a81530066)) (q (w 0xb8405983290ef6 0x2742a3801f08e6 0x44003802300a2 0x54c28b4013808e) (w 0x5474b802908be 0x1c415b82ed0ece 0x28d45158923138a 0x44023800700a2))) (q (q (w 0x37c64d895c802b 0x351c18e81e91282 0xdcc27585cf004a 0x248415b807105da) (w 0x28b45018a291386 0x11c02880150fe6 0x248a00ac011013a 0x248200fca050a3a)) (q (w 0x7c3f98a030a3a 0x6340658bb10212 0xb84194878f02a6 0x274009801508e6) (w 0x1fc0fa802300a2 0x4e0088007008e 0x19c2d9800b0085 0xec403c85390176)))) (q (q (q (w 0x560b780510c06 0x8c412f8271015d 0xdc12a401f8022 0x1fb424e87c30eb6) (w 0x11e402d40218fd6 0x109400f802108be 0x248c3d380931486 0x11c0098015140a)) (q (w 0x3f2011c011000e 0x43447f802584e2 0x8c05a809f12be 0x5403f8923138a) (w 0x4400380470026 0x117c23c80628047 0x7c1da84250042 0x2484501811d0f4e))) (q (q (w 0x440238013002a 0x8c3f989c30726 0x7a401b8498802b 0x1fb43e1875b04aa) (w 0x2502014c0b50fd6 0x1143ab810516e2 0x93423b8037036e 0x1fcc00880b50052)) (q (w 0x8c3f98a03002a 0x5602380130f4e 0x8e170878f0181 0x2a00ac013002a) (w 0x16cc018804308f2 0xec403c80bb00ce 0x3a2005c0510c06 0x56c28e4037800e)))))) (q (q (q (q (q (w 0x7c5fe895f0083 0x1fc50289c50126 0x2c00a80d9006e 0x4400380470026) (w 0x2ff4020895c8087 0x280c4e1811d003e 0x1fc06c80430fe6 0x4c0058037002a)) (q (w 0x9a020c011008e 0xa140df402784e2 0xad413e8a6301ae 0x160407c810d0b3e) (w 0x9c5fa88ff16ca 0x1f0c3ad825503d2 0x1fac3f6877b0f1e 0x28d403880110cf6))) (q (q (w 0x56c06d4043800e 0x11e418d895f008b 0x2714021845f049a 0x1e9c2f18a31140a) (w 0xf82021c007008e 0x25740ba81011b8e 0x23f407c810d1282 0x1f0c3ad8255004e)) (q (w 0x443f587ed0f1a 0x1144ae40278f4e 0x117c12684790636 0x28b450189c3004e) (w 0x1c402080430fe6 0x11c009800b006e 0x5600a807f0022 0x1d1415184d70285)))) (q (q (q (w 0x4240f48178804f 0x1d6c0e9802700b2 0x1e343c780670066 0x3bc3f6877b0f16) (w 0x11cc17085c10652 0x11c009800b002a 0x202009c07f0022 0x8740c3401580a2)) (q (w 0x1a5c2cb80730a36 0x139c1378609032e 0x66451589c5004f 0x1060088007002a) (w 0x1fcc51480271385 0x4400a81990082 0x9e0fa801300fe 0xaf404a80c50191))) (q (q (w 0x122c246800d049a 0xd9403582dd0fda 0x52c2c88341013a 0xd1c03280e50056) (w 0x1e9c2da85fb0922 0x3601380130022 0x10651580771389 0x1fcc51480771385)) (q (w 0xdc00681990082 0x3603f8007004e 0xa3c04e80350fcd 0xd1c015814b0b22) (w 0x9e3d385b50bf6 0x1fcc51480751385 0xdc013819901ce 0x440068001016a))))) (q (q (q (q (w 0xda006c013000e 0x540a983410092 0x1e9c2fd8491068e 0x44006801300fe) (w 0x28ac02589c4802b 0x270c5db8412804f 0x66401387f31452 0x7d403f8007002a)) (q (w 0x1644015400d801a 0x16d42fd83470fda 0x22403e801a802b 0x2cc239860904de) (w 0x23fc04c849e804f 0x250c1ce806d14c6 0xae00380110cf6 0x3ec1c882771771))) (q (q (w 0xac3f98a291282 0x4405980a708e6 0x97c0c8402b8f52 0xe411c803b0496) (w 0xdc01581cb007a 0x11cc3d48011004e 0x14c03340278332 0x9bc03e81810036)) (q (w 0x1704239860907f2 0x1a6c13e80e08037 0x29ac36b8581144a 0x58425987650eda) (w 0x28d451584e70512 0x195434f402b800e 0x1e3422186c9019a 0x257201ac79f0f16)))) (q (q (q (w 0xd454085eb02ba 0xa2402b84b31446 0xac3f98a29176e 0x3440cc83cf1bd6) (w 0x9c00d803700e2 0x1c3d48473002a 0x4c0fa800d0022 0x30c075402b80fe)) (q (w 0xdc038802b0072 0x11cc00a80270036 0x1fc008800d0f52 0x74002400d8026) (w 0x36a400f823f0d2e 0x3944e28943022a 0x4c24881530bf6 0x1c006800b006e))) (q (q (w 0x10644a040058022 0x39400287f31386 0x2c01b80130bf6 0x26a002c011001a) (w 0xa4147824d036e 0xd1c0a58005016a 0x4c00885b50bf6 0xb62005c00d0f4a)) (q (w 0x19541da81df020a 0xc424d8067084a 0x56137860901de 0x117c23c8c1314a5) (w 0x5200ec007138a 0x10945aa401582de 0x843bd878d0aca 0x19543d287eb0d2a))))))) (q (q (q (q (q (w 0x860b180ec803f 0x8c4134842d1285 0x19c00a8037003e 0xe4c00e80ef0062) (w 0x4c0038011138a 0x560058199001a 0x19c013c6550b35 0xae00880ef0062)) (q (w 0x10644a08269003d 0xc403383930fe6 0xac01b801101de 0x1fcc4e1800d0026) (w 0x11e433b401f802a 0x1fcc4e1801f08be 0x560058199002a 0x7e00687a50051))) (q (q (w 0x7c23c810d12b9 0x1fcc4e1802511fa 0x405a8019006e 0x1c008800b002a) (w 0x9c008400b80fe 0x45410982e8802b 0x840b18ebb0346 0xdc06c80710a76)) (q (w 0x3bc0188067002a 0x66400389c5003a 0x250436e895c8033 0x3aec0a4841908c2) (w 0x270c516803701b2 0x117c00b401d8fe6 0x192c03380ef005e 0x9bc00a8bd10d2e)))) (q (q (q (w 0x1fcc4e1801d0c12 0x1fc00281990032 0x4400687a50026 0x31cc08740058016) (w 0x1740a5828f0bb6 0x1e942da85fb068e 0x165c06e40158396 0x257c540804d002f)) (q (w 0x2bfc3d286550156 0x58c03881a30a76 0x4c00680150332 0x440058007138a) (w 0x14000803700fe 0x3bc01880668033 0x2a432c80b6803b 0x99c17e88ff1286))) (q (q (w 0x93423c847712be 0x68c1188019003a 0xdc03889c502c6 0x664005807f0002) (w 0x4c0068005002a 0x1faa00cc011000e 0x5e1188695002e 0x7e3d2801d0caa)) (q (w 0xac413388631add 0xc6c4ae839900be 0x93423c83db07be 0x68c29d801f08be) (w 0x1fcc51689c302c6 0x1c400a81990032 0x2bfc0028001006e 0x1fc008802d0016))))) (q (q (q (q (w 0xca002c00d0026 0x17ec2488b8305a6 0x5c0d0400b8b6a 0x2d7200ac0110346) (w 0x5e0268abb0b5e 0x54c0ae83ef12be 0x1c170878f002a 0x1c4008865508e6)) (q (w 0xfbc00b895c8033 0x543c7815302ba 0x6c01b847305c2 0x4432a800b0332) (w 0x2bfc03880190fe6 0xdc07787a50046 0x2c0cc807f0036 0x34239801d0caa))) (q (q (w 0x160088013000a 0x1a5c349864b0269 0x1bc023800b8c0e 0xb02006c0050022) (w 0x2e0c3f684f70f1e 0x1e9c239833d0166 0x4c1f689c48027 0x24751895f0027)) (q (w 0x11c01b87f30f4e 0x1428680070006 0x9bc12f82690462 0x250a00ac011001a) (w 0xdc3f9895f073a 0x9a428680070006 0x664006826f04be 0x5e0088005001e)))) (q (q (q (w 0xfc47f4015802a 0xc01b87f31d46 0x8c4002850d000e 0x34138826f04d2) (w 0x3600b8011002a 0x250c00481170025 0x2814531823104d2 0xdc3f987a700de)) (q (w 0x4433d8003008e 0x3400080050a1a 0x45c01f4009800e 0x9a4138894311fe) (w 0x1fcc0378a050462 0x14340018047006e 0x1c0068001000a 0xa004c0110012))) (q (q (w 0x2400780e70fe6 0x143400680070022 0x5745904013800a 0xdc3f98a6311fe) (w 0x1434003867b0006 0x3c0cc800d0002 0x8c400980050012 0x44005801104e2)) (w 0x9000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h41 h44 h58 h59 h60 h64 h81 h96 h111 h120 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1970121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z703,Z4119,Z703,Z703⟩,(R u96 Z1437 96),Z2254⟩,⟨⟨Z177,Z3612,Z177,Z177⟩,Z896,(R u127 Z1597 127),(R u64 Z2445 64)⟩,⟨⟨(R u65 Z450 65),Z3918,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1040,Z1810,(R u60 Z2658 60)⟩,⟨⟨Z550,Z4021,Z550,Z550⟩,(R u96 Z1213 96),(R u37 Z1969 37),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z751,Z4142,Z751,Z751⟩,(R u85 Z1493 85),(R u37 Z2290 37)⟩,⟨⟨(R Z272 u5 5),Z3668,(R Z272 u5 5),(R Z272 u5 5)⟩,Z927,(R (R u96 Z1658 96) u128 128),(R u121 Z2516 121)⟩,⟨⟨Z477,(R Z3936 u120 120),Z477,Z477⟩,(R u21 Z1080 21),Z1846,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4041,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u121 Z1268 121),Z2031,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,(R u1 Z91 1),(R u1 Z91 1)⟩,Z790,(R u96 Z1530 96),Z2346⟩,⟨⟨Z335,Z3769,Z335,Z335⟩,Z959,Z1732,Z2586⟩,⟨⟨Z503,(R Z3957 u120 120),Z503,Z503⟩,(R u85 Z1112 85),(R u37 Z1882 37),Z2796⟩,⟨⟨Z619,Z4060,Z619,Z619⟩,Z1330,Z2112,(R u127 (R u121 Z3143 121) 127)⟩⟩,⟨⟨⟨Z150,Z3525,Z150,Z150⟩,(R u96 Z815 96),Z1565,Z2372⟩,⟨⟨Z404,Z3892,Z404,Z404⟩,Z990,Z1763,Z2627⟩,⟨⟨Z521,Z3981,Z521,Z521⟩,(R u85 Z1158 85),(R u37 Z1912 37),(R Z2855 u120 120)⟩,⟨⟨(R Z668 u69 69),(R Z4096 u120 120),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1372,Z2169,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3325,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z720,Z4125,Z720,Z720⟩,(R u21 Z1452 21),Z2262⟩,⟨⟨Z181,Z3637,Z181,Z181⟩,Z901,(R u96 Z1635 96),Z2474⟩,⟨⟨Z462,Z3923,Z462,Z462⟩,(R u21 Z1048 21),Z1815,Z2663⟩,⟨⟨Z556,Z4025,Z556,Z556⟩,Z1220,(R u37 Z1973 37),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3424,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z771,(R Z4150 u120 120),Z771,Z771⟩,Z1507,(R u101 Z2307 101)⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,(R Z931 u81 81),(R u37 (R u1 Z1678 1) 37),Z2548⟩,⟨⟨Z486,Z3943,Z486,Z486⟩,(R u21 Z1084 21),Z1861,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z598,Z4045,Z598,Z598⟩,(R Z1282 u81 81),Z2046,(R u127 (R u121 Z3038 121) 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z800 u32 32),(R u96 Z1537 96),Z2354⟩,⟨⟨(R Z350 u69 69),Z3813,(R Z350 u69 69),(R Z350 u69 69)⟩,Z969,Z1750,Z2591⟩,⟨⟨Z507,Z3964,Z507,Z507⟩,(R u21 Z1131 21),(R u101 Z1890 101),(R Z2801 u120 120)⟩,⟨⟨(R Z643 u5 5),Z4080,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1338,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u64 Z3162 64)⟩⟩,⟨⟨⟨Z157,Z3553,Z157,Z157⟩,(R u96 Z819 96),(R u96 Z1580 96),Z2377⟩,⟨⟨(R u1 Z414 1),Z3898,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1011 u28 28) u148 148),Z1774,Z2642⟩,⟨⟨Z530,Z3993,Z530,Z530⟩,(R u85 Z1168 85),(R u101 Z1934 101),(R u64 Z2874 64)⟩,⟨⟨Z677,Z4104,Z677,Z677⟩,Z1390,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R (R u127 Z3259 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z731,Z4131,Z731,Z731⟩,(R u21 Z1464 21),(R Z2272 u124 124)⟩,⟨⟨Z186,Z3644,Z186,Z186⟩,Z908,(R u96 Z1644 96),(R Z2483 u111 111)⟩,⟨⟨Z469,Z3928,Z469,Z469⟩,(R u85 Z1060 85),Z1822,(R u60 Z2667 60)⟩,⟨⟨Z560,(R Z4030 u120 120),Z560,Z560⟩,Z1235,(R u101 Z1996 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3445,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z777,Z4158,Z777,Z777⟩,Z1519,(R Z2325 u111 111)⟩,⟨⟨(R Z298 u69 69),Z3747,(R Z298 u69 69),(R Z298 u69 69)⟩,Z941,(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z492,Z3948,Z492,Z492⟩,(R u85 Z1104 85),Z1868,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z611,Z4052,Z611,Z611⟩,Z1305,Z2055,Z3105⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3503,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z806 96),(R u96 Z1541 96),Z2361⟩,⟨⟨Z372,Z3825,Z372,Z372⟩,Z979,Z1754,Z2606⟩,⟨⟨Z511,Z3970,Z511,Z511⟩,(R u21 Z1141 21),(R u101 Z1898 101),Z2812⟩,⟨⟨Z648,Z4084,Z648,Z648⟩,Z1352,Z2144,(R u64 Z3174 64)⟩⟩,⟨⟨⟨Z161,Z3601,Z161,Z161⟩,(R u96 Z823 96),(R u96 Z1585 96),Z2387⟩,⟨⟨(R u65 Z434 65),Z3904,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1020,Z1796,Z2648⟩,⟨⟨Z538,Z4001,Z538,Z538⟩,Z1180,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z684,Z4108,Z684,Z684⟩,(R u96 Z1421 96),(R Z2218 u111 111),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨Z742,Z4136,Z742,Z742⟩,(R u85 Z1481 85),Z2276⟩,⟨⟨Z191,Z3661,Z191,Z191⟩,Z923,(R (R u96 Z1654 96) u128 128),(R Z2487 u128 128)⟩,⟨⟨Z473,Z3932,Z473,Z473⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z1842 u44 44) u164 164),Z2689⟩,⟨⟨Z566,Z4037,Z566,Z566⟩,(R u57 Z1248 57),Z2023,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3470,(R u65 Z71 65),(R u65 Z71 65)⟩,Z782,(R Z1524 u32 32),Z2336⟩,⟨⟨(R Z326 u5 5),Z3756,(R Z326 u5 5),(R Z326 u5 5)⟩,Z946,Z1727,Z2577⟩,⟨⟨Z499,Z3952,Z499,Z499⟩,(R u85 Z1108 85),(R u37 Z1875 37),Z2771⟩,⟨⟨Z615,Z4056,Z615,Z615⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R Z3129 u63 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R u65 Z130 65),(R u65 Z130 65)⟩,Z810,Z1545,Z2368⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,(R Z983 u81 81),Z1758,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z516,Z3975,Z516,Z516⟩,(R u21 Z1145 21),(R u37 Z1907 37),(R u127 Z2849 127)⟩,⟨⟨Z657,Z4089,Z657,Z657⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2165,Z3204⟩⟩,⟨⟨⟨Z172,Z3608,Z172,Z172⟩,(R u21 (R u1 Z847 1) 21),(R u127 (R u96 Z1589 96) 127),(R Z2406 u63 63)⟩,⟨⟨(R u65 Z443 65),Z3909,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1036,Z1800,(R u60 Z2652 60)⟩,⟨⟨Z545,Z4013,Z545,Z545⟩,Z1194,Z1957,(R u121 Z2930 121)⟩,⟨⟨(R Z692 u142 142),Z4115,(R Z692 u142 142),(R Z692 u142 142)⟩,(R u96 Z1426 96),(R Z2222 u111 111),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z705,(R Z4120 u120 120),Z705,Z705⟩,(R Z1444 u124 124),Z2256⟩,⟨⟨Z178,Z3613,Z178,Z178⟩,Z897,(R u127 Z1598 127),(R u64 Z2451 64)⟩,⟨⟨Z455,Z3919,Z455,Z455⟩,Z1041,Z1811,Z2660⟩,⟨⟨Z551,Z4022,Z551,Z551⟩,Z1214,(R u37 Z1970 37),(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z756,(R Z4144 u120 120),Z756,Z756⟩,Z1496,(R u37 Z2291 37)⟩,⟨⟨Z284,Z3670,Z284,Z284⟩,Z928,Z1659,(R Z2537 u81 81)⟩,⟨⟨Z478,Z3938,Z478,Z478⟩,(R u21 Z1081 21),Z1848,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4042,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,(R u121 Z1271 121),Z2034,(R u121 Z2982 121)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R u1 Z92 1),(R u1 Z92 1)⟩,Z792,Z1532,Z2347⟩,⟨⟨Z343,Z3773,Z343,Z343⟩,Z962,Z1734,Z2588⟩,⟨⟨Z504,Z3959,Z504,Z504⟩,Z1128,(R u37 Z1885 37),Z2797⟩,⟨⟨Z622,(R Z4061 u120 120),Z622,Z622⟩,Z1335,Z2117,(R u127 (R u121 Z3144 121) 127)⟩⟩,⟨⟨⟨Z151,Z3545,Z151,Z151⟩,Z816,Z1570,Z2373⟩,⟨⟨Z405,Z3895,Z405,Z405⟩,Z992,Z1765,Z2630⟩,⟨⟨Z522,Z3983,Z522,Z522⟩,(R u85 Z1159 85),(R u37 Z1913 37),(R u64 Z2861 64)⟩,⟨⟨(R Z669 u69 69),Z4099,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1384,Z2170,(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z723,Z4126,Z723,Z723⟩,(R u21 Z1456 21),Z2264⟩,⟨⟨Z182,Z3639,Z182,Z182⟩,Z903,(R u96 Z1638 96),Z2476⟩,⟨⟨Z463,Z3924,Z463,Z463⟩,(R u21 Z1050 21),Z1817,(R u60 Z2664 60)⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,(R u96 Z1222 96),(R u101 Z1985 101),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3427,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z772 u111 111),Z4152,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1510,(R u101 Z2311 101)⟩,⟨⟨Z288,Z3742,Z288,Z288⟩,(R Z932 u81 81),(R u101 (R u65 Z1692 65) 101),Z2551⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,(R u21 Z1085 21),Z1865,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z602,(R Z4046 u120 120),Z602,Z602⟩,Z1288,Z2048,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3498,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z801 u32 32),(R u96 Z1538 96),Z2356⟩,⟨⟨(R Z352 u69 69),Z3817,(R Z352 u69 69),(R Z352 u69 69)⟩,Z970,Z1751,Z2592⟩,⟨⟨Z508,Z3965,Z508,Z508⟩,(R u21 Z1132 21),(R u101 Z1891 101),(R Z2802 u120 120)⟩,⟨⟨(R Z644 u5 5),Z4081,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1339,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3168⟩⟩,⟨⟨⟨Z158,Z3559,Z158,Z158⟩,(R u96 Z820 96),(R u96 Z1582 96),Z2379⟩,⟨⟨(R u1 Z417 1),Z3900,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1013 u28 28) u148 148),Z1782,Z2644⟩,⟨⟨Z531,Z3995,Z531,Z531⟩,(R u85 Z1169 85),(R u101 Z1935 101),Z2875⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,Z1391,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3352,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z734,Z4133,Z734,Z734⟩,(R u21 Z1467 21),(R Z2273 u124 124)⟩,⟨⟨Z187,Z3645,Z187,Z187⟩,Z920,(R u96 Z1646 96),(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z470,Z3929,Z470,Z470⟩,(R u85 Z1062 85),Z1825,Z2676⟩,⟨⟨Z562,Z4032,Z562,Z562⟩,(R u57 Z1239 57),(R u101 Z1997 101),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z778,Z4159,Z778,Z778⟩,Z1520,Z2329⟩,⟨⟨Z305,Z3749,Z305,Z305⟩,Z943,Z1712,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z495,Z3949,Z495,Z495⟩,(R u85 Z1105 85),Z1869,Z2753⟩,⟨⟨Z612,Z4053,Z612,Z612⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2060 u120 120),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R u65 Z127 65),(R u65 Z127 65)⟩,Z807,(R u96 Z1542 96),Z2365⟩,⟨⟨(R Z375 u136 136),Z3854,(R Z375 u136 136),(R Z375 u136 136)⟩,Z980,Z1755,Z2610⟩,⟨⟨Z512,Z3971,Z512,Z512⟩,(R u21 Z1142 21),(R u101 (R Z1904 u69 69) 101),Z2813⟩,⟨⟨Z650,Z4085,Z650,Z650⟩,Z1353,Z2150,Z3178⟩⟩,⟨⟨⟨Z162,Z3602,Z162,Z162⟩,Z825,(R u127 (R u96 Z1586 96) 127),Z2389⟩,⟨⟨(R u65 Z437 65),Z3906,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1028,Z1797,(R u60 Z2649 60)⟩,⟨⟨Z541,Z4003,Z541,Z541⟩,Z1182,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z687,(R Z4110 u120 120),Z687,Z687⟩,Z1422,(R Z2219 u111 111),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3375,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z744,(R Z4137 u120 120),Z744,Z744⟩,(R u85 Z1482 85),(R u37 Z2278 37)⟩,⟨⟨Z247,Z3663,Z247,Z247⟩,Z924,(R (R u96 Z1655 96) u128 128),Z2488⟩,⟨⟨Z474,Z3933,Z474,Z474⟩,Z1076,(R (R Z1843 u44 44) u164 164),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z567,Z4038,Z567,Z567⟩,(R u57 Z1251 57),Z2028,(R u121 Z2978 121)⟩⟩,⟨⟨⟨Z87,Z3471,Z87,Z87⟩,Z784,(R Z1526 u32 32),Z2340⟩,⟨⟨Z331,Z3757,Z331,Z331⟩,Z954,Z1728,Z2579⟩,⟨⟨Z500,Z3953,Z500,Z500⟩,(R u85 Z1109 85),(R u37 Z1876 37),Z2776⟩,⟨⟨Z616,Z4057,Z616,Z616⟩,Z1319,(R u121 Z2102 121),(R u127 (R u121 Z3132 121) 127)⟩⟩,⟨⟨⟨Z139,Z3521,Z139,Z139⟩,(R u96 Z811 96),Z1546,Z2369⟩,⟨⟨Z401,Z3870,Z401,Z401⟩,(R Z985 u81 81),Z1760,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z518,Z3976,Z518,Z518⟩,(R Z1154 u151 151),(R u37 Z1908 37),(R u127 Z2850 127)⟩,⟨⟨Z660,Z4092,Z660,Z660⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2166,(R Z3205 u128 128)⟩⟩,⟨⟨⟨Z174,Z3609,Z174,Z174⟩,(R u21 (R u1 Z849 1) 21),Z1591,Z2435⟩,⟨⟨(R u65 Z446 65),Z3912,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1037,Z1801,(R u60 Z2655 60)⟩,⟨⟨Z546,Z4017,Z546,Z546⟩,Z1195,Z1958,(R u121 Z2931 121)⟩,⟨⟨(R Z695 u142 142),Z4116,(R Z695 u142 142),(R Z695 u142 142)⟩,(R u96 Z1431 96),Z2250,(R u64 (R (R Z3288 u32 32) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3322,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z718,Z4122,Z718,Z718⟩,Z1447,Z2258⟩,⟨⟨Z179,Z3632,Z179,Z179⟩,Z898,(R u127 Z1599 127),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z459,Z3920,Z459,Z459⟩,(R u21 Z1044 21),Z1813,(R u60 Z2661 60)⟩,⟨⟨Z554,Z4023,Z554,Z554⟩,(R u96 Z1216 96),(R u37 Z1971 37),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3417,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z762,Z4146,Z762,Z762⟩,Z1500,(R u37 Z2296 37)⟩,⟨⟨Z285,Z3689,Z285,Z285⟩,Z929,(R u37 (R u1 Z1666 1) 37),Z2541⟩,⟨⟨Z479,Z3940,Z479,Z479⟩,(R u21 Z1082 21),Z1851,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4043,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u121 Z1274 121),Z2035,(R u127 (R u121 Z3036 121) 127)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R u1 Z102 1),(R u1 Z102 1)⟩,Z795,Z1533,Z2348⟩,⟨⟨Z344,Z3774,Z344,Z344⟩,Z967,Z1735,Z2589⟩,⟨⟨Z505,Z3961,Z505,Z505⟩,Z1129,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨(R Z640 u5 5),Z4063,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1336,Z2135,Z3158⟩⟩,⟨⟨⟨Z155,Z3546,Z155,Z155⟩,(R u96 Z817 96),(R (R Z1575 u32 32) u63 63),Z2374⟩,⟨⟨Z406,Z3896,Z406,Z406⟩,Z995,Z1770,Z2639⟩,⟨⟨Z525,Z3985,Z525,Z525⟩,(R u85 Z1166 85),(R u101 Z1932 101),(R u64 Z2867 64)⟩,⟨⟨(R Z670 u69 69),Z4100,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1388,Z2188,(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3327,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,Z4128,Z724,Z724⟩,(R u21 Z1461 21),Z2267⟩,⟨⟨Z183,Z3641,Z183,Z183⟩,Z904,(R u96 Z1640 96),Z2479⟩,⟨⟨Z465,Z3926,Z465,Z465⟩,(R u21 Z1057 21),Z1818,(R u60 Z2665 60)⟩,⟨⟨Z558,Z4027,Z558,Z558⟩,(R u96 Z1225 96),(R u101 Z1987 101),(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3428,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z773 u111 111),(R Z4154 u120 120),(R Z773 u111 111),(R Z773 u111 111)⟩,Z1517,(R u101 Z2320 101)⟩,⟨⟨(R Z294 u69 69),Z3745,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z934 u81 81),(R u101 (R u65 Z1698 65) 101),Z2560⟩,⟨⟨Z489,Z3945,Z489,Z489⟩,(R Z1102 u150 150),Z1866,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z604,Z4048,Z604,Z604⟩,Z1294,Z2050,(R u121 Z3040 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3500,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z802 u32 32),(R u96 Z1539 96),Z2358⟩,⟨⟨Z353,Z3820,Z353,Z353⟩,Z971,Z1752,Z2593⟩,⟨⟨Z509,Z3967,Z509,Z509⟩,(R u21 Z1133 21),(R u101 Z1894 101),(R Z2803 u120 120)⟩,⟨⟨Z645,Z4082,Z645,Z645⟩,Z1340,(R (R (R Z2142 u41 41) u58 58) u170 170),(R u64 Z3172 64)⟩⟩,⟨⟨⟨Z159,Z3560,Z159,Z159⟩,Z821,(R u127 (R u96 Z1583 96) 127),Z2380⟩,⟨⟨(R u1 Z420 1),Z3901,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1014 u28 28) u148 148),Z1785,Z2646⟩,⟨⟨Z532,Z3997,Z532,Z532⟩,(R u85 Z1170 85),(R u101 Z1936 101),(R u64 Z2879 64)⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,Z1392,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3353,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z735,Z4134,Z735,Z735⟩,(R Z1470 u157 157),(R Z2274 u124 124)⟩,⟨⟨Z189,Z3647,Z189,Z189⟩,Z921,(R u96 Z1649 96),(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z471,Z3930,Z471,Z471⟩,(R u85 Z1066 85),(R (R Z1839 u44 44) u164 164),Z2677⟩,⟨⟨Z564,Z4034,Z564,Z564⟩,(R u57 Z1242 57),(R u101 Z2000 101),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3449,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z779,(R Z4163 u120 120),Z779,Z779⟩,(R Z1521 u32 32),Z2330⟩,⟨⟨Z317,Z3752,Z317,Z317⟩,Z944,Z1723,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z496,Z3950,Z496,Z496⟩,(R u85 Z1106 85),Z1870,Z2764⟩,⟨⟨Z613,Z4054,Z613,Z613⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R u65 Z128 65),(R u65 Z128 65)⟩,Z808,Z1543,Z2366⟩,⟨⟨(R Z376 u136 136),Z3866,(R Z376 u136 136),(R Z376 u136 136)⟩,Z981,Z1756,Z2613⟩,⟨⟨Z513,Z3972,Z513,Z513⟩,(R u21 Z1143 21),Z1905,(R Z2830 u63 63)⟩,⟨⟨Z651,Z4086,Z651,Z651⟩,Z1355,Z2152,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨Z163,Z3603,Z163,Z163⟩,(R u21 (R u1 Z836 1) 21),(R u96 Z1587 96),Z2395⟩,⟨⟨(R u65 Z440 65),Z3907,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1032,Z1798,Z2650⟩,⟨⟨Z542,Z4006,Z542,Z542⟩,Z1188,(R u101 Z1940 101),(R u57 Z2927 57)⟩,⟨⟨Z688,Z4112,Z688,Z688⟩,Z1423,Z2220,(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3384,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z745 u143 143),Z4139,(R Z745 u143 143),(R Z745 u143 143)⟩,(R u85 Z1487 85),(R u37 Z2284 37)⟩,⟨⟨Z261,Z3665,Z261,Z261⟩,Z925,(R (R u96 Z1656 96) u128 128),(R u57 Z2490 57)⟩,⟨⟨Z475,Z3934,Z475,Z475⟩,(R u21 Z1077 21),(R (R Z1844 u44 44) u164 164),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z576,Z4039,Z576,Z576⟩,Z1256,Z2029,(R u121 Z2979 121)⟩⟩,⟨⟨⟨Z88,Z3475,Z88,Z88⟩,Z786,(R u96 Z1527 96),Z2341⟩,⟨⟨Z332,Z3765,Z332,Z332⟩,Z956,Z1729,Z2580⟩,⟨⟨Z501,Z3954,Z501,Z501⟩,(R u85 Z1110 85),(R u37 Z1879 37),Z2777⟩,⟨⟨Z617,Z4058,Z617,Z617⟩,Z1325,(R u121 Z2106 121),(R u121 Z3137 121)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,Z812,Z1551,Z2370⟩,⟨⟨Z402,Z3871,Z402,Z402⟩,(R Z988 u81 81),Z1761,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z519,(R Z3977 u120 120),Z519,Z519⟩,(R u85 Z1156 85),(R u37 Z1910 37),Z2851⟩,⟨⟨(R Z665 u69 69),Z4093,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2167,(R Z3206 u128 128)⟩⟩,⟨⟨⟨Z175,Z3610,Z175,Z175⟩,Z883,(R u127 Z1592 127),(R u64 Z2438 64)⟩,⟨⟨(R u65 Z447 65),(R Z3914 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1038,Z1808,(R u60 Z2656 60)⟩,⟨⟨Z547,Z4018,Z547,Z547⟩,Z1201,(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨⟨Z698,Z4117,Z698,Z698⟩,(R u96 Z1432 96),Z2251,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3323,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z719,Z4124,Z719,Z719⟩,(R u21 Z1449 21),Z2260⟩,⟨⟨Z180,Z3635,Z180,Z180⟩,Z899,(R u96 Z1634 96),Z2472⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,(R u21 Z1046 21),Z1814,(R u60 Z2662 60)⟩,⟨⟨Z555,Z4024,Z555,Z555⟩,(R u96 Z1219 96),(R u37 Z1972 37),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3418,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z764,Z4148,Z764,Z764⟩,Z1506,(R (R Z2299 u41 41) u173 173)⟩,⟨⟨Z286,Z3690,Z286,Z286⟩,(R Z930 u81 81),(R u37 (R u1 Z1672 1) 37),Z2547⟩,⟨⟨Z480,Z3941,Z480,Z480⟩,(R u21 Z1083 21),Z1854,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z592,Z4044,Z592,Z592⟩,(R u121 Z1277 121),Z2042,(R u127 (R u121 Z3037 121) 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z798 u32 32),Z1536,Z2353⟩,⟨⟨(R Z349 u69 69),Z3810,(R Z349 u69 69),(R Z349 u69 69)⟩,Z968,Z1749,Z2590⟩,⟨⟨Z506,Z3963,Z506,Z506⟩,(R u21 Z1130 21),(R u101 Z1889 101),Z2799⟩,⟨⟨(R Z642 u5 5),Z4079,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1337,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u64 Z3161 64)⟩⟩,⟨⟨⟨Z156,Z3547,Z156,Z156⟩,Z818,(R (R Z1577 u32 32) u63 63),Z2375⟩,⟨⟨(R u1 Z408 1),Z3897,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1001,Z1773,Z2641⟩,⟨⟨Z528,Z3990,Z528,Z528⟩,(R u85 Z1167 85),(R u101 Z1933 101),(R u64 Z2868 64)⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,Z1389,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z728,(R Z4129 u120 120),Z728,Z728⟩,(R u21 Z1462 21),(R Z2270 u124 124)⟩,⟨⟨Z185,Z3642,Z185,Z185⟩,Z906,(R u96 Z1643 96),(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z466,Z3927,Z466,Z466⟩,(R u21 (R Z1059 u5 5) 21),Z1819,Z2666⟩,⟨⟨Z559,Z4028,Z559,Z559⟩,(R Z1231 u120 120),(R u101 Z1988 101),(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z775 u111 111),(R Z4155 u120 120),(R Z775 u111 111),(R Z775 u111 111)⟩,Z1518,(R u101 Z2322 101)⟩,⟨⟨(R Z296 u69 69),Z3746,(R Z296 u69 69),(R Z296 u69 69)⟩,Z936,(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z491,Z3947,Z491,Z491⟩,(R u85 Z1103 85),Z1867,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z609,Z4051,Z609,Z609⟩,Z1296,Z2052,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3501,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z803 u32 32),(R u96 Z1540 96),Z2359⟩,⟨⟨Z370,Z3823,Z370,Z370⟩,Z972,Z1753,Z2594⟩,⟨⟨Z510,Z3969,Z510,Z510⟩,(R u21 Z1140 21),(R u101 Z1895 101),Z2806⟩,⟨⟨Z647,Z4083,Z647,Z647⟩,Z1341,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u64 Z3173 64)⟩⟩,⟨⟨⟨Z160,Z3598,Z160,Z160⟩,(R u96 Z822 96),(R u96 Z1584 96),Z2383⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z3902,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,(R (R Z1015 u28 28) u148 148),Z1788,Z2647⟩,⟨⟨Z533,Z3999,Z533,Z533⟩,(R u85 Z1171 85),(R u101 Z1937 101),(R Z2882 u184 184)⟩,⟨⟨Z683,Z4107,Z683,Z683⟩,Z1393,(R Z2217 u111 111),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3359,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z740,Z4135,Z740,Z740⟩,(R u85 Z1475 85),(R Z2275 u124 124)⟩,⟨⟨Z190,Z3651,Z190,Z190⟩,Z922,(R u96 Z1653 96),(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z472,Z3931,Z472,Z472⟩,(R u85 Z1068 85),(R (R Z1840 u44 44) u164 164),Z2683⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,(R u57 Z1245 57),Z2011,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3469,(R u65 Z70 65),(R u65 Z70 65)⟩,Z781,(R Z1523 u32 32),Z2335⟩,⟨⟨(R Z323 u5 5),Z3754,(R Z323 u5 5),(R Z323 u5 5)⟩,Z945,Z1726,Z2574⟩,⟨⟨Z497,Z3951,Z497,Z497⟩,(R u85 Z1107 85),(R u37 Z1873 37),Z2766⟩,⟨⟨Z614,Z4055,Z614,Z614⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z809 96),Z1544,Z2367⟩,⟨⟨(R Z377 u136 136),Z3867,(R Z377 u136 136),(R Z377 u136 136)⟩,Z982,Z1757,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z515,Z3973,Z515,Z515⟩,(R u21 Z1144 21),(R u37 Z1906 37),(R Z2832 u63 63)⟩,⟨⟨Z654,Z4087,Z654,Z654⟩,Z1358,Z2164,Z3193⟩⟩,⟨⟨⟨Z164,Z3604,Z164,Z164⟩,(R u21 (R u1 Z842 1) 21),(R u127 (R u96 Z1588 96) 127),Z2400⟩,⟨⟨(R u65 Z441 65),Z3908,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1033,Z1799,Z2651⟩,⟨⟨Z544,(R Z4009 u120 120),Z544,Z544⟩,Z1189,(R u101 Z1941 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z689,Z4114,Z689,Z689⟩,(R u96 Z1425 96),(R Z2221 u111 111),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3385,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z748 u143 143),Z4141,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u85 Z1490 85),(R u37 Z2285 37)⟩,⟨⟨(R Z270 u5 5),Z3666,(R Z270 u5 5),(R Z270 u5 5)⟩,Z926,(R (R u96 Z1657 96) u128 128),Z2511⟩,⟨⟨Z476,Z3935,Z476,Z476⟩,(R u21 Z1078 21),Z1845,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4040,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,(R u121 Z1265 121),Z2030,(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,(R u1 Z90 1),(R u1 Z90 1)⟩,Z788,(R u96 Z1529 96),Z2342⟩,⟨⟨Z334,Z3767,Z334,Z334⟩,Z957,Z1730,Z2583⟩,⟨⟨Z502,Z3955,Z502,Z502⟩,(R u85 Z1111 85),(R u37 Z1880 37),Z2778⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,Z1328,(R u121 Z2109 121),(R u121 Z3138 121)⟩⟩,⟨⟨⟨Z149,Z3524,Z149,Z149⟩,(R u96 Z813 96),Z1553,Z2371⟩,⟨⟨Z403,Z3872,Z403,Z403⟩,Z989,Z1762,Z2626⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,(R u85 Z1157 85),(R u37 Z1911 37),(R u127 Z2852 127)⟩,⟨⟨(R Z666 u69 69),(R Z4095 u120 120),(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2168,(R Z3207 u128 128)⟩⟩,⟨⟨⟨Z176,Z3611,Z176,Z176⟩,Z894,(R u127 Z1595 127),Z2439⟩,⟨⟨(R u65 Z449 65),Z3916,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1039,Z1809,Z2657⟩,⟨⟨Z548,Z4020,Z548,Z548⟩,(R Z1206 u32 32),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨⟨Z700,Z4118,Z700,Z700⟩,Z1434,Z2253,Z3318⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
