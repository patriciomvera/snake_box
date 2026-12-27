import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064508) (lf 57349) (lf 57349)) (lf 11879686285) (lf 5839151123) (lf 141303419363565)) (node (lf 11745222791) (lf 522446697188851732) (lf 6510321755) (lf 8523800663)) (node (lf 14563860617) (lf 1564735) (lf 8302034753247350751392) (lf 141304359002337)) (node (lf 810742502202318980) (lf 5436448837) (lf 860201) (lf 3293515))) (node (node (node (lf 10000343173) (lf 131956428636256) (lf 10000343173) (lf 10000343173)) (lf 4228243471) (lf 121510599237781) (lf 958515)) (node (lf 3025491222364862709779) (lf 531454995955236886) (lf 139103053766869) (lf 8523833403)) (node (lf 12550627475) (lf 5167947781) (lf 4280131071041755430948) (lf 3211529)) (node (lf 127005338443943) (lf 15906480269) (lf 68726792429613) (lf 3244399))) (node (node (lf 4765048839) (lf 26941055115281) (lf 531472590289027094) (lf 2056439)) (node (lf 10182981059645083369476) (lf 12416622761) (lf 12913288357382577635406) (lf 4612235521360850026556)) (node (lf 855771900466610318) (lf 5302181895) (lf 4353927054535982596166) (lf 3260709)) (node (lf 468400752277372964) (lf 16040714439) (lf 69826572574823) (lf 100066832859176))) (node (node (lf 9731907719) (lf 3557187603) (lf 8255152219) (lf 8389566549)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 17114587343) (lf 69826438225983)) (node (lf 55528088969221) (lf 7047012421) (lf 7047274597) (lf 3309875)) (node (lf 163831125229612) (lf 62128917192721) (lf 140203773452495) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 14295916691) (lf 141303419347121)) (node (lf 2951695233922430500872) (lf 9002857885867424759972) (lf 53332555767885) (lf 7986667575)) (node (lf 12416360585) (lf 1432213954964701230) (lf 9445746396616225063072) (lf 141304291786976)) (node (lf 25841275035655) (lf 7315497029) (lf 132506789388457) (lf 3277139))) (node (node (node (lf 11074117765) (lf 131956697071716) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 9003002018649834406036) (lf 1007715)) (node (lf 12013723795) (lf 135802102669479) (lf 139103053717709) (lf 16980599003)) (node (lf 4093911067) (lf 55531042086981) (lf 130307497435301) (lf 3211543)) (node (lf 127005875364007) (lf 7449747535) (lf 139104396091621) (lf 3252619))) (node (node (lf 11208351879) (lf 11216124826914795126800) (lf 8191327264458147414166) (lf 2056419)) (node (lf 12147925125) (lf 4094124083) (lf 123710025162959) (lf 139104127525053)) (node (lf 1318945) (lf 56630687948871) (lf 131407277777095) (lf 3227943)) (node (lf 97318121824421) (lf 16040714383) (lf 69826572574767) (lf 126455112319016))) (node (node (lf 11342520453) (lf 12282405043) (lf 8255135771) (lf 7852433461)) (node (lf 12282159239) (lf 8389107771) (lf 53332689952801) (lf 572024230268092478)) (node (lf 10773132750418941878276) (lf 57179973926980) (lf 62129454243881) (lf 3309887)) (node (lf 12483674284) (lf 132505178595473) (lf 1080995317645164718) (lf 123157516910646)))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 981902380739747986) (lf 9445818464107210014896)) (node (lf 7674638256168252850312) (lf 9002857885867424645268) (lf 6510321741) (lf 16577781975)) (node (lf 828750302433935496) (lf 12819292335) (lf 15504023779) (lf 3195139)) (node (lf 56627600613383) (lf 14832771277) (lf 1941613) (lf 3228003))) (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 1761367) (lf 811059)) (node (lf 1220629) (lf 9076653869361651925158) (lf 53332690034775) (lf 16846119099)) (node (lf 6241394709) (lf 117111747289221) (lf 9003056068993060733092) (lf 3326231)) (node (lf 1035923583082487942) (lf 7449862223) (lf 139104396091565) (lf 3309947))) (node (node (lf 13356032135) (lf 97318390276241) (lf 9076798001593970114710) (lf 1859763)) (node (lf 954862087049461892) (lf 8254906427) (lf 15101321423) (lf 9445872513899808129212)) (node (lf 1843361) (lf 118211393151111) (lf 9076870068535266394278) (lf 3162411)) (node (lf 8560118009301034123428) (lf 7583965263) (lf 13503584177088541343790) (lf 100067638165556))) (node (node (lf 112709673787525) (lf 12282388627) (lf 14832853147) (lf 16443547861)) (node (lf 118209782145171) (lf 8389107757) (lf 53332622934048) (lf 141304358756543)) (node (lf 95119098552453) (lf 57179973910536) (lf 7584161893) (lf 3227973)) (node (lf 3288702989) (lf 132506252353681) (lf 62129856946257) (lf 138550679928886)))) (node (node (node (node (lf 4630683653) (lf 138552827412566) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 522468140014780436) (lf 9445818463007429755056)) (node (lf 3422724115) (lf 34638307581975) (lf 8389369941) (lf 8523849851)) (node (lf 972878685320429704) (lf 1144019321196298414) (lf 59930162520101) (lf 3293443)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 68727060930637) (lf 3244397))) (node (node (node (lf 2617319431) (lf 139654889193596) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 52232641372183) (lf 2056437)) (node (lf 3556941829) (lf 9076653868811560468630) (lf 69825498701903) (lf 563017031416119388)) (node (lf 270233571573268492) (lf 125358017388676) (lf 61029942616135) (lf 3244321)) (node (lf 26940786663461) (lf 14966989007) (lf 130307497500845) (lf 123154966773776))) (node (node (lf 1140924421) (lf 1080961229026328744) (lf 15101272277) (lf 958565)) (node (lf 1252030384766599174) (lf 12685107355) (lf 17114587355) (lf 69827243663455)) (node (lf 29140078370853) (lf 117661570228358) (lf 9076870067985174806694) (lf 3309867)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 132507192058031) (lf 125356405981236))) (node (node (lf 9731956871) (lf 33538661720085) (lf 9224371956933029675162) (lf 974951)) (node (lf 118209782145159) (lf 103916332548268) (lf 141302345490593) (lf 9445881521099197104318)) (node (lf 125905424130181) (lf 1794253) (lf 7047258153) (lf 3162443)) (node (lf 7315234853) (lf 5839167571) (lf 508967238281003056) (lf 1835104))))) (node (node (node (node (node (lf 155655) (lf 2080894) (lf 155655) (lf 155655)) (lf 15906250925) (lf 12470404365078758055954) (lf 132507192107185)) (node (lf 13892706439) (lf 522450545680875540) (lf 68725718605909) (lf 8523800631)) (node (lf 14564139159) (lf 69823216705591) (lf 9445746397716005191840) (lf 141304358904033)) (node (lf 1026915284316102788) (lf 6241787981) (lf 132506789404901) (lf 3342667))) (node (node (node (lf 11074084997) (lf 138553498501216) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 121510330671253) (lf 1007735)) (node (lf 10134659219) (lf 531458844581478422) (lf 123709890928845) (lf 8255135803)) (node (lf 14698373275) (lf 6778691653) (lf 4280113054993776934948) (lf 3178765)) (node (lf 100616656707719) (lf 1695823) (lf 13429734148748914294828) (lf 3285391))) (node (node (lf 10134560903) (lf 62125695672361) (lf 531476438915268630) (lf 2023651)) (node (lf 12147925139) (lf 101717040857256) (lf 123710025195735) (lf 563013732344234044)) (node (lf 999887088542466190) (lf 6912925767) (lf 4353927054535982596134) (lf 3309861)) (node (lf 468396903785332744) (lf 13893165199) (lf 62129856897103) (lf 1376296))) (node (node (lf 92918464454791) (lf 3959873587) (lf 6376087635) (lf 8389566517)) (node (lf 1237127) (lf 1548349) (lf 1843297) (lf 572024230805094494)) (node (lf 29140078338053) (lf 4765294601) (lf 57731273498665) (lf 3309885)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 140203773452463) (lf 1490998)))) (node (node (node (node (lf 1204359) (lf 131955623329876) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 14698602707) (lf 141303419314385)) (node (lf 6493974569610265067656) (lf 9002857885867424759956) (lf 68725987057749) (lf 17114783975)) (node (lf 14563942537) (lf 12819325111) (lf 1859683) (lf 141304157569248)) (node (lf 56628003282983) (lf 5167947789) (lf 128108541542568) (lf 3211615))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 9002984002601856041108) (lf 1007699)) (node (lf 12013756563) (lf 100617327796375) (lf 1008927827197329612) (lf 16980598971)) (node (lf 6241345557) (lf 55531042021381) (lf 9003074085041039229124) (lf 3227927)) (node (lf 127005338427527) (lf 6375989319) (lf 132507057823949) (lf 3187075))) (node (node (lf 13355835527) (lf 97318524493969) (lf 9076798002144061571222) (lf 2056403)) (node (lf 14295408773) (lf 8254890043) (lf 140202833862871) (lf 9445872513900345131228)) (node (lf 6509830161) (lf 56630687883271) (lf 128108608413863) (lf 3260711)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 69826438291535) (lf 131952670539816))) (node (node (lf 11342585993) (lf 12550840499) (lf 4501428942933745877018) (lf 16980549861)) (node (lf 14429642887) (lf 4094074925) (lf 53332555735073) (lf 572022031244836926)) (node (lf 10773348923201055662084) (lf 43985163288584) (lf 860263) (lf 3326271)) (node (lf 1417261) (lf 132506252353741) (lf 1144046262788145326) (lf 125356540198966)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 1744981) (lf 8892402629997261095088)) (node (lf 7674638256168252833928) (lf 1499191) (lf 8389402717) (lf 16577781943)) (node (lf 972865490509791368) (lf 140200551833775) (lf 15436906723) (lf 3227907)) (node (lf 56628540203047) (lf 15906513101) (lf 68727060930661) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 139653412798566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226767) (lf 52232641470535) (lf 679987)) (node (lf 3556941843) (lf 9076653869361651925142) (lf 69825498701915) (lf 2072701)) (node (lf 6241394701) (lf 125907840311429) (lf 9003074083391570215076) (lf 3244315)) (node (lf 1035927981128999046) (lf 7449731087) (lf 132507057627309) (lf 3342715))) (node (node (lf 7305658333200028598407) (lf 132503030833321) (lf 123709622509781) (lf 1728691)) (node (lf 1237015) (lf 8254873627) (lf 17114603743) (lf 9335178535360133824700)) (node (lf 15100813457) (lf 127007486173319) (lf 8781695141208057757862) (lf 3195179)) (node (lf 8560081976655523119240) (lf 62128917192783) (lf 13503584176538181550126) (lf 1474612))) (node (node (lf 112711552868493) (lf 12550824083) (lf 16846151899) (lf 16443547829)) (node (lf 12282159239) (lf 11658900734477227950124) (lf 53332622835744) (lf 9445881521099734106334)) (node (lf 125905692598437) (lf 745551) (lf 62129454227497) (lf 3293509)) (node (lf 7315267629) (lf 1080987069898670284) (lf 62129856946225) (lf 139650191573046)))) (node (node (node (node (lf 4630814725) (lf 139652339056726) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 522464291522641940) (lf 1007733)) (node (lf 5570207763) (lf 279253416822489110) (lf 8389369933) (lf 8389615707)) (node (lf 972878685320413320) (lf 1613893) (lf 55531981545509) (lf 3318163)) (node (lf 10847144912193109417990) (lf 13758931085) (lf 68727060930605) (lf 3309933))) (node (node (lf 4764803079) (lf 1450033) (lf 531476438915366982) (lf 2007267)) (node (lf 5704425477) (lf 101717107974313) (lf 69825364451415) (lf 563017031416119356)) (node (lf 414364153214615564) (lf 1630279) (lf 61029808365639) (lf 3178789)) (node (lf 22542605918217) (lf 16040730831) (lf 1080994217999302828) (lf 131951059927056))) (node (node (lf 2751537157) (lf 1466419) (lf 123159866687700) (lf 958549)) (node (lf 1252047976952643590) (lf 16845873339) (lf 140202699579599) (lf 69827243663423)) (node (lf 55528357437477) (lf 126457663250566) (lf 1908841) (lf 3326251)) (node (lf 385069) (lf 7584096337) (lf 140203907735759) (lf 126455917625396))) (node (node (lf 96216999387271) (lf 270245118056103956) (lf 1810525) (lf 974935)) (node (lf 10805764233) (lf 138551150198964) (lf 141302345474209) (lf 9445881518900173848766)) (node (lf 99517413499013) (lf 1794255) (lf 925801) (lf 3195211)) (node (lf 7315365933) (lf 6107603027) (lf 4169459615997977296944) (lf 1867876))))) (node (node (node (node (node (lf 141838207991812) (lf 117661971955796) (lf 141838207991812) (lf 141838207991812)) (lf 12684992677) (lf 14430150867) (lf 132507192074417)) (node (lf 927837190414786694) (lf 103916265447589) (lf 6241869909) (lf 7986798679)) (node (lf 12416458901) (lf 69823216672815) (lf 9445746397716005126304) (lf 141304224686305)) (node (lf 1368103) (lf 7315529805) (lf 128108608659625) (lf 3178833))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 4058562945784431820814) (lf 9003002018649834406084) (lf 974931)) (node (lf 10403094675) (lf 101717107957927) (lf 139103322218709) (lf 13946306041455445753914)) (node (lf 119859250946194) (lf 5704818693) (lf 4280131071041755185188) (lf 3244303)) (node (lf 127005875314855) (lf 5436465223) (lf 13429788193594314162220) (lf 3309935))) (node (node (lf 11208302727) (lf 62125695639569) (lf 119311441748167) (lf 2023635)) (node (lf 14295408787) (lf 1531963) (lf 140202833862875) (lf 141304224653501)) (node (lf 999903581619568790) (lf 5839052807) (lf 4353900032388126785574) (lf 3326245)) (node (lf 468400752277372936) (lf 16040845519) (lf 62129856897071) (lf 123156577386536))) (node (node (lf 11342520455) (lf 3691405331) (lf 8255168603) (lf 7852564565)) (node (lf 1499287) (lf 4094124085) (lf 53332690051153) (lf 572024230805094462)) (node (lf 55528894341157) (lf 5436399625) (lf 7584161895) (lf 3211583)) (node (lf 1532077) (lf 132506252353743) (lf 131407143362735) (lf 116560447045686)))) (node (node (node (node (lf 9798992004) (lf 138552693194836) (lf 9798992004) (lf 9798992004)) (lf 15906349229) (lf 14430134419) (lf 141303419314353)) (node (lf 7674566190327676371080) (lf 9002839869819446395028) (lf 6510321749) (lf 17114783959)) (node (lf 14564139169) (lf 140200551866551) (lf 6913040483) (lf 3162371)) (node (lf 30239321546759) (lf 7315628109) (lf 131957033582760) (lf 3318163))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 12819226791) (lf 9003002017000365523092) (lf 1007667)) (node (lf 14161240211) (lf 105015642742935) (lf 1135028616763703500) (lf 17114816731)) (node (lf 6241624091) (lf 11953940565911115702276) (lf 9003074085041039229092) (lf 3277079)) (node (lf 127005875298439) (lf 7449731143) (lf 132507057823917) (lf 3219847))) (node (node (lf 11208417415) (lf 132503030849705) (lf 9076770979996205891734) (lf 2056371)) (node (lf 14295670933) (lf 4228341811) (lf 15101321431) (lf 9445872513900345131196)) (node (lf 158336117121040) (lf 12027736550504854511622) (lf 131407143297191) (lf 3309863)) (node (lf 128104447385737) (lf 1712209) (lf 69826438291503) (lf 138549740404776))) (node (node (lf 9887797121270329483268) (lf 12148170899) (lf 14967087323) (lf 16980549845)) (node (lf 14429905047) (lf 68723570810925) (lf 53332622934096) (lf 141304358985919)) (node (lf 10773348927599370608644) (lf 57179302821896) (lf 7047274537) (lf 3350935)) (node (lf 3288703013) (lf 123709085556881) (lf 1144045712428351662) (lf 126456051843126)))) (node (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 51132995510293) (lf 9445818464107209818288)) (node (lf 1204243) (lf 34638307680279) (lf 68725718556749) (lf 16577650871)) (node (lf 972878685320429716) (lf 17114325175) (lf 1876069) (lf 3252619)) (node (lf 56628540137479) (lf 14027432077) (lf 62129722662989) (lf 3342691))) (node (node (node (lf 1105927) (lf 138554572243056) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 52232641470487) (lf 4501537042519412064306)) (node (lf 5704425491) (lf 9076626847213796245654) (lf 53332690001999) (lf 68727732019293)) (node (lf 6241624097) (lf 125908377182341) (lf 9003074085041038983332) (lf 3178785)) (node (lf 1035927981531652230) (lf 4058707078566841466894) (lf 139104127590605) (lf 100065222246416))) (node (node (lf 1122313) (lf 132503030833297) (lf 14564384981) (lf 9224480056518695862450)) (node (lf 47832446984211) (lf 4501284810151336230938) (lf 140202699612375) (lf 9445872510601273245884)) (node (lf 15100813457) (lf 127008023044231) (lf 9076843046387410583718) (lf 3244331)) (node (lf 8560118005452542083208) (lf 6510223437) (lf 140203907735783) (lf 117659824472116))) (node (node (lf 112161729912964) (lf 837769598330101906) (lf 14698569883) (lf 16443416757)) (node (lf 14429642887) (lf 139100906021045) (lf 53332488618016) (lf 9445881521099734106302)) (node (lf 99517145063557) (lf 181425459019852) (lf 860261) (lf 3342661)) (node (lf 4094009381) (lf 1080978823360118928) (lf 62129722499121) (lf 1736788)))) (node (node (node (node (lf 2508919334607006007301) (lf 125359358771296) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3154436111) (lf 522468140014665748) (lf 958563)) (node (lf 1812127763) (lf 531458844581576742) (lf 123709890978005) (lf 8389615675)) (node (lf 1269787) (lf 5704884293) (lf 59930162274341) (lf 3326211)) (node (lf 100617059377319) (lf 15906611405) (lf 62129722466349) (lf 3342701))) (node (node (lf 2617434119) (lf 26941189333009) (lf 423386199232135190) (lf 2007251)) (node (lf 5704687637) (lf 12416639157) (lf 69825364418639) (lf 563017031415988284)) (node (lf 414364152811913228) (lf 5839118407) (lf 61029808365607) (lf 3195173)) (node (lf 26940786663433) (lf 14027448463) (lf 1135039063399170220) (lf 139647641436176))) (node (node (lf 2751602697) (lf 3691421747) (lf 1794139) (lf 958517)) (node (lf 1237139) (lf 12819325083) (lf 14967038159) (lf 69827243532351)) (node (lf 29139809902597) (lf 126458200121478) (lf 62129454243941) (lf 3178801)) (node (lf 483373) (lf 6510223377) (lf 140203907735727) (lf 131953475846196))) (node (node (lf 11745239183) (lf 522450545680990244) (lf 53332555817045) (lf 974903)) (node (lf 12416458903) (lf 138551150198956) (lf 141302345441441) (lf 9408965512754617893054)) (node (lf 125906229502117) (lf 14631420108) (lf 7584161833) (lf 3244363)) (node (lf 11879686309) (lf 5704933395) (lf 508967238012370992) (lf 1884262))))) (node (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 14698586323) (lf 141303419347177)) (node (lf 26940249612297) (lf 6936804533563976614036) (lf 8389369947) (lf 7986798647)) (node (lf 14563942549) (lf 1432179320012849198) (lf 9445746397715736690848) (lf 141304291885296)) (node (lf 30239724216359) (lf 6241755205) (lf 132506789404841) (lf 3227987))) (node (node (node (lf 10000375941) (lf 126459138850916) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 8117540287063797563540) (lf 974899)) (node (lf 12013707411) (lf 105015777091751) (lf 139103322218701) (lf 17114833147)) (node (lf 2214813717) (lf 6778560517) (lf 130307766132933) (lf 3178773)) (node (lf 127004935774343) (lf 6376005711) (lf 13429788191944442740780) (lf 3342703))) (node (node (lf 13355786375) (lf 11215841098488869093392) (lf 9076798002144061571270) (lf 2023603)) (node (lf 117110136283283) (lf 4228358203) (lf 15101321435) (lf 141304224522429)) (node (lf 999903581619536014) (lf 6912794631) (lf 4353927054535982366758) (lf 3211559)) (node (lf 468400752277356552) (lf 14966972559) (lf 69826572574799) (lf 125355600674856))) (node (node (lf 9731907717) (lf 11289668611578937106450) (lf 6376087579) (lf 7852564533)) (node (lf 1761431) (lf 68723570860085) (lf 53332690051105) (lf 572024230804963390)) (node (lf 55528894275589) (lf 5436383241) (lf 7584161895) (lf 3277119)) (node (lf 1532079) (lf 123709085573265) (lf 140203773255855) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 14698569875) (lf 9445818464107210014928)) (node (lf 7674638256168252850316) (lf 9002857884217955877012) (lf 68725987057741) (lf 17114783927)) (node (lf 14564139145) (lf 17114325179) (lf 194620404039779) (lf 3187075)) (node (lf 56628540153895) (lf 14027432133) (lf 131957033566376) (lf 3162467))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 11745419407) (lf 9003002018649834291348) (lf 811091)) (node (lf 7748434236364146507923) (lf 7010591510958326464662) (lf 1826911) (lf 17114816699)) (node (lf 4093911061) (lf 125908377247941) (lf 8707908163813707907236) (lf 3293463)) (node (lf 819750800968704134) (lf 5302181903) (lf 139104396091597) (lf 3277179))) (node (node (lf 13355901063) (lf 132503030849681) (lf 9076798002144061472918) (lf 1859795)) (node (lf 117110136283269) (lf 4228341787) (lf 140202833862863) (lf 9445872513900345000124)) (node (lf 1319057) (lf 127008023109831) (lf 9076870068535266394310) (lf 3326247)) (node (lf 6789194545579406164104) (lf 6510223439) (lf 13503521126143398363182) (lf 139649252048936))) (node (node (lf 95117487743109) (lf 12550856883) (lf 16846135515) (lf 16980549813)) (node (lf 14429642899) (lf 8389107765) (lf 436900847076114464) (lf 141304358887615)) (node (lf 99517413531813) (lf 57179973926920) (lf 7584161893) (lf 3178821)) (node (lf 4094042157) (lf 132505178579089) (lf 1974385) (lf 131953610063926)))) (node (node (node (node (lf 2483200005) (lf 131955757547606) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 522468140014780484) (lf 9445818464106941382832)) (node (lf 1543675923) (lf 30239992635415) (lf 6241820749) (lf 2056315)) (node (lf 972878684649324680) (lf 17114325167) (lf 59930162520133) (lf 3260675)) (node (lf 10846928735012546469894) (lf 14832738501) (lf 62129722662957) (lf 3178861))) (node (node (node (lf 1543577607) (lf 139654083887216) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 47834326425623) (lf 2023669)) (node (lf 46732801122323) (lf 9076653869361651826838) (lf 69825498701911) (lf 68726792364093)) (node (lf 6241624085) (lf 116561924366468) (lf 1892455) (lf 3211553)) (node (lf 1384489) (lf 14027448519) (lf 139104127590573) (lf 1179664))) (node (node (lf 2751537159) (lf 132503030800529) (lf 15101272279) (lf 1024117)) (node (lf 47832446984199) (lf 12819341499) (lf 14967070935) (lf 2089087)) (node (lf 1351717) (lf 126458200178887) (lf 9076870068535266164902) (lf 3260715)) (node (lf 8560118009301034123400) (lf 7583965261) (lf 132507192058063) (lf 123157382692916))) (node (node (lf 1216014783430647814) (lf 1482805) (lf 16846119067) (lf 1040503)) (node (lf 14429905047) (lf 139100905971885) (lf 123710025212065) (lf 9445881521099733975230)) (node (lf 125906229469349) (lf 1695949) (lf 7047258153) (lf 3342663)) (node (lf 3020201997) (lf 1728595) (lf 508967238281003088) (lf 1753174)))) (node (node (node (node (lf 9463472261) (lf 126458870415456) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 121510599237829) (lf 958547)) (node (lf 3422740499) (lf 531458844581576726) (lf 139103322218715) (lf 8523833435)) (node (lf 1270064576834265106) (lf 6778626117) (lf 4280131071041755430980) (lf 3350935)) (node (lf 96218610196615) (lf 14832738445) (lf 68726792429645) (lf 3211631))) (node (node (lf 4764917767) (lf 62125695688745) (lf 531476438915366934) (lf 2007219)) (node (lf 46732801122309) (lf 12416639145) (lf 12913288357932669026382) (lf 563017030879117372)) (node (lf 14966841505) (lf 6912860231) (lf 56631493189671) (lf 3227941)) (node (lf 26940786647049) (lf 14966972615) (lf 1957999) (lf 98967321215016))) (node (node (lf 9740061023700435124228) (lf 3959857203) (lf 6376104027) (lf 8389566565)) (node (lf 12282159251) (lf 12550824091) (lf 17114587351) (lf 69826975227999)) (node (lf 55528894308389) (lf 5436399685) (lf 7047274597) (lf 3277107)) (node (lf 483375) (lf 7583965201) (lf 132507191861423) (lf 138550545711156))) (node (node (lf 13892722831) (lf 522450545680990228) (lf 68725987057755) (lf 8523800679)) (node (lf 12416376969) (lf 138551150149804) (lf 9445746397716005191888) (lf 141304359002353)) (node (lf 125906229436549) (lf 1679437) (lf 7584161833) (lf 3260747)) (node (lf 12685025453) (lf 6107619411) (lf 508966138500743216) (lf 1966192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xada41dc3430875 0xa42157c2af0c8e 0xaca143c2870c7e 0x1a64373429184d2) (w 0x20f61fc843e856f 0x20fe35c862b082d 0x2106312862b0dcd 0x10f622186250879)) (q (w 0x110e36a86390da1 0x1b4634684db088d 0x1b562a286310541 0x14d2421c3430879) (w 0xa72297c52f0c76 0x5ac0f08305030e 0x1c3c38a873b0eaa 0x1a0c002870d0e26))) (q (q (w 0x191c32885508a6b 0x211e2e086e4908b 0x2126322864b0de5 0x10a42d4802f0671) (w 0x19b435486cb084a 0x18cc21f484b880e 0x18f4213484d8c4e 0x97414f4427885e)) (q (w 0x19b435386ca885f 0x21461fc8418909f 0x39c429c68d0895 0x215e34c86bc90ab) (w 0x37442cc0e30019 0x1124322844e90b7 0x9c413781248893 0x8b415381b4889f)))) (q (q (q (w 0x1d2e3d1874a90bb 0x1f0a42fc1510231 0x14342a048618582 0x2196066842890c7) (w 0x1ffc3fd85a9109d 0x219e3fa88011006 0x1b3a434c7ad0ef5 0x544089486b8d4e)) (q (w 0x1a9c17b86ce90db 0xc5c0f4486f8e02 0x21ce0a887f890e3 0xc5415748758232) (w 0x21e6317852290ef 0x21ee34783150565 0x21f63e182bf0fc5 0x47e23482d3023d))) (q (q (w 0xa02169c6990dc5 0x1334225446984ba 0x220631586e290ff 0x196c20e48838876) (w 0x221635386cc883b 0x21aa432c67510c9 0x19dc37248878e02 0x222e39480da9113)) (q (w 0x44234c65d08d1 0x87414e488d8026 0x1644369421d8442 0x188413d422188f6) (w 0x16a4221427b8506 0x1c6e38d872e8507 0x202a397c8610fa5 0x1e02447c7dd019a))))) (q (q (q (q (w 0x7841ba87590f1a 0xebc1d988829123 0xece18082b2875f 0x1d6e0f0871f0eb5) (w 0xaca449c4050851 0x68c15748958d1e 0x22661fc841a912f 0x215244dc6310a45)) (q (w 0x1ea4395485589be 0x1efc15f87d08e57 0xb0415e87c0913b 0x1c7c398489d913a) (w 0x227e0fe81e88e63 0x7a2450c5af0885 0x1434291430d861a 0x13e627c86ce9147))) (q (q (w 0x2262452c5910885 0x133422448998cb6 0x22a634f86e6914f 0x22ae32286530569) (w 0x13fa456c6a908f1 0x18cc20d48af894e 0x1d663ac81e09163 0x22ce0a884d30a0d)) (q (w 0x1b2a45ac5c10dd5 0x17042a048b78c7e 0x1a5415a48b98a1a 0x3a406f800c9177) (w 0x1af245fc7f3117b 0x198c460c49305de 0x1ac635886549187 0x1e7a462c63304fd)))) (q (q (q (w 0x173c463c37510d2 0x232e18d83689193 0x1c4a466c6a70de5 0x143aa88cf8f52) (w 0x14c410485bc91a3 0xbdc0f448d38a56 0x194c363842c91ab 0x235246bc28d050e)) (q (w 0x233c3be48d585ea 0x9f2467c375000a 0x18a429048d984ba 0x1a0425b843a91b7) (w 0x237e2da852c91bb 0xc62470c25d0539 0xc660a3814305ba 0x2ba38ec71f0e39))) (q (q (w 0x18bc28f471f84da 0x7a2472c41711c7 0xa34145830b040a 0x1952473c2690522) (w 0x9bc0f448e984de 0xfe4340843a91d7 0x23be34c86b891db 0x1062478c6a90ca9)) (q (w 0x19a424688f3817a 0x23de19187fa91eb 0x23e61fc86890875 0xdf247dc3db09e9) (w 0x185c30883b70b66 0x185c101860e91fb 0x89c0e581ae91ff 0x240635781e88397)))))) (q (q (q (q (q (w 0x12481c323082d 0x1af2389c7150e26 0x18cc20c47158cc2 0xe2435c49058502) (w 0x242647582b2920f 0x2c420e490b8352 0x243e1348288921b 0xdba488c1a103d1)) (q (w 0x782489c3db0afe 0x18b413f48d191a2 0x1d563aa81e0922b 0x1ae248bc6310539) (w 0x147a48cc4190c56 0x1df41ba491b8c52 0x247631586bc8efb 0x15c41b4491f882e))) (q (q (w 0x16e429649218646 0x19a445882808b73 0x248e102828a9163 0x14b2055c0ab04e9) (w 0xc6c20d42758b6e 0x249e31686e6924b 0x12494c489082d 0x1062386c70f0e1a)) (q (w 0x1234278470f891a 0x23b625b88ec9257 0x1bf2496c0d30879 0x105a497c6ad09b2) (w 0x1a9c37a49318636 0xa8c313829a9267 0x2c423d84288537 0x110431982a08547)))) (q (q (q (w 0x24de19a8530926b 0x197c49cc5930d71 0x24f618a86fc9277 0x9fc49fc62d0d79) (w 0x250e19a84269283 0x251620482710ca9 0x1f0a4a3c30f0df9 0x252e3f18949834a)) (q (w 0x19a44a6c48d10a1 0x2546033808c929f 0x2424a7c0bd129d 0x2f413f495380d6) (w 0x255e33182ef12ab 0x112a4acc8f7082d 0xbb435d495b880a 0x21a43c5495d8b36))) (q (q (w 0x251a260c4c106ea 0x8bc04248698d5e 0x257e0698440928f 0xbf24b0c62b0875) (w 0x95c4a94963840a 0xbec0f282fe92a7 0xbfe18d842685f7 0x10aa4b2c3b70a01)) (q (w 0x126438a4967880a 0x18c4290471585de 0x21424b5c28112d3 0x25b633180bd0932) (w 0x11044b7c62f0a81 0x19340fe828892e3 0x2424b9c2030d9a 0x1704371497580fa))))) (q (q (q (q (w 0x25e624c841892ef 0x11324bdc4c9088d 0x25f634a80f1081a 0x106a4bfc31b0a65) (w 0x26063fd88f70cca 0x1af24c1c50d0a85 0x261633086990932 0x261e02780510569)) (q (w 0x13fa4c4c157050d 0xf042f5498b895a 0x172c2e68890931b 0x26463178544931f) (w 0x4624c9c5110aa1 0x8c1464995808a 0x15024cbc0c90236 0xf9428349998c52))) (q (q (w 0x267626685069337 0x15624cfc5930d75 0x14924d0c5bf0676 0x8408a49a38b26) (w 0x11ec21340218232 0xa2c16b8962934b 0xf7c1b84963851a 0xac24d4c05d134f)) (q (w 0xd0c2a249ab8352 0x195c42b49ad8a1a 0x26be4c8844090af 0x215a4d8c5bf0dc5) (w 0xcec2a249b388f6 0x26de33b82b6936b 0x10ea4c4c0b11311 0x26e61a189919322)))) (q (q (q (w 0x12641fc86570831 0x195c32d880c9377 0x26fe2d486cc937b 0x110245ac6771169) (w 0x8a444f49c18686 0x270e0238554913f 0x20f24e2c65b12f1 0x334215483d8cf6)) (q (w 0x27262ac858c938f 0x272e31d86510511 0xa324e6c31b06e1 0x271a4e7c63b0ca2) (w 0x124e8c675080a 0x1741b8471d8e3a 0x27561ef85fe93a7 0x275e2be85771051))) (q (q (w 0x151a4ecc1ad0569 0xc4c18649db8686 0x27760f382fc861b 0x277e339817f0519) (w 0xc4c37a82310561 0xad24f0c68f0d4e 0x278e1348291045a 0x279632086ab03d2)) (q (w 0xa324c2c2e31309 0x132c42949239246 0x279e18082ae90a7 0x5543db49e9830a) (w 0x27b61a187fc93d7 0xc44157822f028d 0x27c6186829093df 0x9624f9c50d0a89))))))) (q (q (q (q (q (q (w 0x278c47349f583fa 0x27c634789f091cf 0xdb24d6c6851359 0x278446a49f78686) (w 0x129421449e184d2 0x19a405e897893f3 0x27ee288854e92f3 0x1ffa4fec0250855)) (q (w 0x24024ffc7b7048a 0x280637d86f70bba 0x280e13480e510f5 0x175443488711401) (w 0x19242994a058d16 0xc3c37b4a078d96 0x1bea504c90103d2 0x60a37cc6f90c82))) (q (q (w 0x251a103c029040e 0xb7c05546fb8092 0xb7e15e8a028157 0x21ba4a3c45513a1) (w 0x19ac46f486f8cde 0x9d6335827491bf 0x271a49bc671126d 0x15844d649c78cea)) (q (w 0x2746342883a935b 0x281a423c67f108d 0xbdc4b94a038cd6 0x235e33788d692e7) (w 0xeba485c6931215 0x1a144e043af897a 0x1c6638c80049383 0x12388c7110009)))) (q (q (q (w 0x1d440f040058e2e 0x1d463a981e08e2f 0x99a0f0c75703c1 0x1d8413347538ebe) (w 0x1d5e3bc837484cf 0xdd23afc77b06e9 0x1e041ba47618efe 0xdd63c183748ef3)) (q (w 0x100a3bdc7870805 0x1e4428744038f12 0x1e063ca850e8eff 0x143a3c1c7930a1d) (w 0x1ebc352450f8f1e 0x1e263d986a48f0f 0x1c5a352c7b10d49 0x1eac3ab47178f56))) (q (q (w 0x143e3d5850e8eaf 0x1c4239ec7ad0e79 0x1eb43a847118f5a 0x1d7e3d6875e8ea3) (w 0x1d2239fc7a90e7d 0x1ea43b847498f52 0x1dee3d4877a8ee3 0x1d023bfc7a90efd)) (q (w 0x1e8c00247418f46 0x7863d181e0800b 0x1dca3b0c7a30ec1 0x1e3438c47738f1a) (w 0x1de63c687788e33 0x1d123b5c76d0ed5 0x1db43a747458eda 0x1db633789728e9f))))) (q (q (q (q (w 0x212a3c6c90b055d 0x1a041d7437986f2 0x1e3e2bf89a8875f 0x14ca3c8c15f12d5) (w 0x193c3c9c6c30b22 0x19c4213842b08f6 0x1e8e0af85248f2b 0x1ea60af889b04f9)) (q (w 0x574130825f11a1 0x60a3d5c27b04fe 0x1eb614689230046 0x267a3d4c6670f51) (w 0x1a4c2aa47af8cbe 0xbe23d9c1a50f63 0x1b2c30c86ab04a6 0x162433585a90886))) (q (q (w 0x9ac2d682fc9097 0x273c143828d0a5a 0x242e2c481770ce6 0x183e2d583eb0c1d) (w 0x16ec4b5c20d0d9d 0x248c17e828a92e7 0x9fa4cfc64d0d5e 0xc3444a49a984ba)) (q (w 0x161c2ea8610912b 0x10041a28712940f 0x20b2505c43f087a 0x5d41464a0d8646) (w 0x28463378269141f 0x1faa509c5751059 0x18e44cf47eb8aea 0x25ce4b986ca933f)))) (q (q (q (w 0x133c50ac3e509fd 0x2194204800c942f 0x196432e87d89433 0x10941cc89729437) (w 0x1294336884f0d4e 0x287e2ba882a943b 0x9f24eac57b13a9 0x10b2510c15f0cce)) (q (w 0x16fc3724a238636 0x289632486970ab2 0x1ae2513c02d0511 0x28a632f85210c52) (w 0x28ae1fe83fb119d 0x13d2516c3db06e1 0x55c2914a2f87b2 0x105c058862f050e))) (q (q (w 0x2342518c665083a 0x1bda519c18b0322 0x6140e04a358d4e 0x63c2a14a3782ae) (w 0x156251cc50d0b82 0x12cc45445eb8bd6 0xf4c1ec83749477 0x11ae34f846a947b)) (q (w 0x113251fc5950bed 0x63c4c14a418c96 0x13d411085fe9487 0x291624684f48443) (w 0x291e3bc879b0b4d 0x18d2524c265053d 0x11f420b45178a2e 0x293625984f09497)))))) (q (q (q (q (q (w 0x293e34684df1469 0xa7a528c68d1469 0x19e42a04a538c66 0x295e35586ce94ab) (w 0x28ba52cc07f011d 0x12045264a2f8912 0x296e1cd8074949b 0x143452ec18f0a89)) (q (w 0x28e63418a3894bf 0xa72530c39d0d9d 0x6341504a638c5a 0x299e2c885f694cb) (w 0x1d9a534c5c10bed 0xb1c535c30903c2 0x29be24986b894db 0x1122538c2630c69))) (q (q (w 0x1a7435e4a7389ba 0x1bf253bc2e914eb 0x8643724a798d1a 0x16fc30a4a7b842e) (w 0x1e5c2d24a7d8dca 0x7cc1c28a7f8eae 0x8545318a7a9503 0x173c3714a63842e)) (q (w 0x1d7638b875c9507 0x6429242498492 0x1e163ab8784950b 0x28d2543c6ff1199) (w 0x1bfc5284a89862a 0x2a3611888d49517 0x2a3e10b82150535 0x1b0a548c2170539)))) (q (q (q (w 0xca44724a9383de 0x246c35c4a958b3e 0x200a54bc59f0702 0xfc2a24a9989be) (w 0x2a762ea88309537 0x196454fc50d0a41 0xeac1d885409543 0x2a6e01e8a9a9547)) (q (w 0xc5434684df0ded 0x200440187e30d4e 0x2a9e26f8838954b 0xc22554c3010539) (w 0x175430b4aab85a2 0x2abe286851e955b 0xa3a542c1611509 0x1df2558c66f11aa))) (q (q (w 0xe342924ab3879e 0x3dc15c4ab5870e 0x19343674ab78d2a 0x1bfc3ff4ab9851e) (w 0x147a55dc8011006 0x19bc55c4abd871a 0x27ce33c89f29573 0x12e427983a90dc5)) (q (w 0x16840f786ba957f 0x2b0e28c86349583 0x32562c91b0d75 0x1adc2924ac78062) (w 0x168446d8ac09593 0x2b2e00b81c29583 0x1c2a549c1f31525 0x2b3637b86fd0baa))))) (q (q (q (q (w 0x1b9a4c1c6791305 0x12bc2244acf8602 0x2b4e0ab852495a3 0x239256ac18f13e5) (w 0x2b4256bc381070a 0x1e842e74ad18676 0x2b6612a86148f43 0x233256dc6a10dc9)) (q (w 0x16c44424add8bb6 0x2b6256fc66f05ee 0x1bfc4354ae18b7e 0x61415c486b8cde) (w 0xe1441f4ae381a6 0x1e6c2d14ae58702 0x1e9c2e74ae78ef2 0x2bae34d86bc95d3))) (q (q (w 0x1542576c1610a45 0x2b7a577c5d90352 0x192437e4af18dfe 0x2bd618686f695e7) (w 0x2bde35386ff15be 0x7a257cc3fb082d 0x188c3744afb8616 0x1aac36946e98dd6)) (q (w 0x290c1d685448dd7 0x63c343850d0ac6 0x2bf61fb84169487 0x10a421583970671) (w 0x2c0600480c715ff 0x2822581c6ab0d99 0x2b7c52888cd046a 0x23542d886cc95bf)))) (q (q (q (w 0xc6c1b646cd83d2 0x1bcc324854e960b 0x26d64da8450960f 0x2c2625c84b30ef1) (w 0x2c2e25c84b30ef9 0xdf2525c3fb1495 0x2972586c4d709ba 0x158c56a4a5d8d0e)) (q (w 0x2c3e07b887a95ab 0x1bf2588c5930bfd 0xedc1f94b138782 0x2c5e1ee84f2962b) (w 0x2c66069833b08a1 0x2c6e51882e3123d 0x1994245859311c9 0x2c7e34d86b8963b))) (q (q (w 0x17a2513ca270515 0x29444668b21846a 0x2c96069829a9647 0x1bd2593c40d0019) (w 0x93c48081e9061e 0x12a44274b2984aa 0x1f40474b2b8b5e 0xc5c37a4b2d849e)) (q (w 0xc444d54b2f8bba 0x2cc603c808a9357 0xa3a30bcb290c2d 0x108c1474b2984da) (w 0xc7c2cf851e8847 0xe6419c4b338cbe 0x2cde0da81d2966b 0x150259cc1950541)))))))) (q (q (q (q (q (q (q (w 0xda259dc3a9074a 0x1e7c2e84b3d8676 0x2d060ab828c967f 0x23a58dc65f1635) (w 0x111a5a1c091003e 0x16fc2a14b4589aa 0x1af434b86290dfa 0xf041ad4b478cf2)) (q (w 0xdf25a5c5491693 0x168a5a6c4a3093a 0x1cb406c4b4f8f2e 0x7c03a4b51800a) (w 0x21200fc08f0122 0x8ce0a281430466 0x13e25a9c68f1265 0x129421344f789ee))) (q (q (w 0x2d562d486ca89f3 0x276258dc3231635 0x197c56249d98d26 0x2d5e1918593158b) (w 0xd6a5acc32306d9 0x11342648b5b808e 0x39c43f4b5d8896 0x1144e1487f88ae)) (q (w 0x2d7e2d5852e9387 0x2d8615a8045022d 0x1f2a5b1c0ed0895 0x13ca5b2c7c70ade) (w 0xf8427a4b6787b6 0x112c1df835a96d3 0x1f262b587c896d7 0x46a5b6c34306d1)))) (q (q (q (w 0x10fa5b7c1150086 0x34c41e4b718cf6 0x2dd6203842c96e7 0x1b9a042c085028d) (w 0x19d41454b778d42 0xabc0c2899096f3 0x26dc421830101a6 0x26461a1856b0cf6)) (q (w 0x14b25bdc5bf10d1 0x28c25bec5ad02fa 0x15ec3e54b7f8646 0x2e061ed84ec8f97) (w 0x14b2481c6651205 0x15d458d4b838a22 0x2e1634082b69637 0x1b8a5c3c4050899))) (q (q (w 0x7e453f4b898b8e 0xebe1d783b49717 0x25da1dac5c7067a 0x3e45c349778cfe) (w 0x238e471841a971b 0x22225c7c3230839 0x118c20c48898d32 0x126420b4b9188be)) (q (w 0xa7a5cac65b1727 0x19525cbc25d0cfa 0xbc2144b998a22 0x9b45634b9b884a) (w 0x18d2563c2870516 0x5442814b9d84ba 0x2e862ee86f8973f 0x2e8e37c8237028d))))) (q (q (q (q (w 0x21925d2c0bd1131 0xbbc4d44ba788b2 0xb040bb82869753 0x1a2c2ea86f29757) (w 0x101422a8854975b 0x2596264896490ab 0x176c5d7c4cf0df1 0x2ece02a836c9763)) (q (w 0xef40a34bb58226 0x1a4422643bd8a0e 0x176c27086f8976f 0x27e633689f89773) (w 0x11325ddc6a7165d 0x4425dec44b077e 0x25525dfc14f00d6 0xe5c21549558cd2))) (q (q (w 0x128c2134bc18852 0x111c027844a9787 0x3d41a88448978b 0xd462d4852c81eb) (w 0x2c863798b210ded 0x2f1e12e866304fd 0x9fc0ab80b10f29 0x11c42144bc984fa)) (q (w 0x19ac5aa4bcb88ea 0x19043258bc496ab 0x2f3e2e08888979b 0x30c136840d015d) (w 0x132c27f40af81c2 0x2c0e2d48b0297a3 0x14c25e9c2290c29 0x130c4564bd58a22)))) (q (q (q (w 0x26fe33589be915b 0x2f5e26286ad08f1 0x2f661dc83bb0df1 0x16f25d4c0b11751) (w 0x102c5e245bd841a 0x2f76180814497b7 0x2b7a5ddc6ff1775 0x55c2974adf8dfe)) (q (w 0x177e2ef861097bf 0x2ea25f0c35b088d 0x9744aa4ba98cae 0x33422a889292ab) (w 0x2f8e205844a9127 0x135e20584d70895 0xae25b0c0e916c1 0x1c141414be5862a))) (q (q (w 0x2fa634a82b897cf 0x1a9c2d486ff0d95 0x1a3c49e4beb8cd6 0x12943368424927b) (w 0x1294380884e97db 0x2fc60d282b497df 0x2fce06686750519 0x2fd6012802f022d)) (q (w 0x10ea4adc69512b5 0x19cc1464bf78cf6 0x30c1464bf984d2 0x2b725fdc67302ee) (w 0x1a3c5f24add899e 0x2ff615d828a97cb 0x2fe615d817717f1 0x2c9a5ffc84d0541)))))) (q (q (q (q (q (w 0x1a44224844b06aa 0x5dc1358288964f 0x300e34982b09803 0x153a602c3f90881) (w 0x117c1ba4c078d16 0x1a4c4744c09871a 0xc0c182889091d3 0x303601881809817)) (q (w 0x15042a2821f032d 0x304628887b2981f 0x304e05b80bf0e39 0x1c7a60ac48b123d) (w 0x22b238fc409018e 0x492456c49f0816 0x15ec4174c1785ba 0xc345a94c198ad6))) (q (q (w 0x83416b81e896a7 0x302260dc6cf0d96 0x9fc35d80170e3a 0xaba60ec27d0d7a) (w 0x102c5a24c1f81ca 0x305c0a14b458d1a 0x230634c88c09843 0x452611c2ed0d79)) (q (w 0x6c5a84c2588b6 0x9fc13d825d04c2 0x115c2244c27882a 0x16146084c2981da) (w 0x35c532816a9823 0x1d643aa87190e7e 0x30b60fc86c29857 0x30be11b83c90bd1)))) (q (q (q (w 0x30b61768c2d04f9 0x35c15080410881 0x30ce1fc89c09863 0x283a4c8c4b71321) (w 0x30a2507c675019e 0x3dc15a4c358996 0xaec0648a10986f 0x26ae34989aa9873)) (q (w 0x19ec37e84af087d 0x264e0d489929877 0x10fa428c65b10a1 0x129444948819102) (w 0x194c1464c3d8cde 0x31060be8274987f 0x310e2ea868b1265 0xda2622c2e30da5))) (q (q (w 0x11ec2764c478712 0x312e1cc83369893 0x1bf4626c64b08a1 0x31461608bbe989f) (w 0x13b2629c4991205 0x231c2e84c5586be 0x15441e08358918f 0x11ec4794c578f66)) (q (w 0x229617188a498b3 0x10b262dc0e50221 0x2c417f4c5d8c96 0x317e125897485ff) (w 0x18d2630c3b90a11 0x18ac46e4c638d3e 0x264a55fcabf074a 0x157c4f949938d26))))) (q (q (q (q (w 0x319633e82a093e7 0xcda633c67d11c1 0xfac30c4c698062 0xfc42834c6b8b5e) (w 0x2f42344c6d82aa 0x310e37f8c4298df 0x2842449c6751125 0x1c0c50b4a118576)) (q (w 0x260e2af8982942f 0x2e32581c66b1605 0x19cc6004b8d8d2a 0x2fee1608bfa9803) (w 0x28e21bcc4a106f1 0x157445c4a398ad2 0x1e8e33387a28abb 0x2a8245cc6a7133d))) (q (q (w 0x19d4580499f8abe 0x17d62fa8a809543 0x219a460c6631181 0x1c0450e48679576) (w 0x247e330891e943b 0x2392540c68f15ed 0x198454a48e58cca 0x2b5e3328ad6952b)) (q (w 0x2472531c68314c5 0x1a34591491d8c3e 0x25c6342897095ef 0x30c2580c67b1809) (w 0x199c3c84b238d12 0x28963208a248f23 0x2a5a366c66f0d99 0x19845724a978cbe)))) (q (q (q (w 0x2b060f68ac095cb 0x2ffa1dac4bd0769 0x1a044404bff8d12 0x2b363458acc9103) (w 0x155a5a3c657168d 0x2fea2a9c5530c86 0x19fc2ae455784da 0x2a862048aa08abb)) (q (w 0x2a524d4c65d1351 0xe0c56b4a95892a 0x2a5e1c18a9695af 0x2b02572c49515c9) (w 0xf441da4ac18cbe 0x2b7e3468ade876b 0x148a5fdc15f08d1 0x3016286815f0cce))) (q (q (w 0x1f8a3e4c5810f91 0x157c6024c3181ee 0x301632e827e8abf 0xb1c04b8a9b11a1) (w 0x704140827d042e 0x1a1c12e88e10542 0x7bc13e4c71831e 0x63c12e8c710382)) (q (w 0x31c4008828098e3 0x199c638c1c304ba 0x57c286818f0ac6 0x31d63c0863498e7) (w 0xd0c06a82950e3a 0x10ec21f8b85068a 0x198419183250d06 0xfe4330841707f2))))))) (q (q (q (q (q (q (w 0x31de0b38280852b 0xa8263cc7011199 0xe642214c7b831e 0x31fe1cb8c6898fb) (w 0xa72544c68f1511 0x150a640c2c70592 0x86410b8917922e 0x32161a185409907)) (q (w 0xfdc5114c878a1a 0x1952644c43b06d2 0x110a645c6a70d1e 0x1062646c5b105ee) (w 0x20e2647c62f0c3a 0x32463ef87f105be 0x324e005800701a1 0x32563af878b097d))) (q (q (w 0x147a64bc47b09e9 0x18bc30f831f0b2a 0x1a3420584509933 0x35413282a09937) (w 0x12544838416993b 0x328610f85d2993f 0xdba651c2c11849 0x329619e88f9074e)) (q (w 0x4520f6c1ed02d9 0x13d2653c0e10186 0x32a624983dd0296 0x32ae33b867d0fe5) (w 0x32b62bd85751051 0x32be1ed83dd0f75 0x32c633d867d0fcd 0x442659c5e30df9)))) (q (q (q (w 0x236c3d74cb581c6 0x3186630850291b7 0x114265bc48b09d9 0x17f265cc68d0996) (w 0x2e2265dc215043e 0x2fb265ec62b0c4a 0x7cc5234cbf88a6 0x100a660c5f70bfa)) (q (w 0x9a45fe440388c6 0xa7401e80da88c7 0x11c2244bfd853e 0x3bc5934cc38086) (w 0x1b8a077c009099a 0x2242662c69f0976 0xdf2663c4bb097a 0x2a221f6c3ed07ce))) (q (q (w 0x16dc3654cc98e02 0x18ec327842c9997 0x13cc1c184f0999b 0x189e3138926999f) (w 0x147e448831f0a3d 0x249e38c874d0331 0xad2668c5a90671 0x16142a84cd3908a)) (q (w 0x1d0a66ac511034a 0x17f266bc16b0e32 0x63c4d64cd987b6 0xa84318854299b7) (w 0x112a66fc18f19bb 0x3386206869501e2 0xa0263ec39718f9 0x193445b4ce382be))))) (q (q (q (q (w 0x19dc33c8832916f 0x278e15e89e299cb 0x2b605684750249 0x11d60758cc30225) (w 0x11224adc0ed12b5 0x335a661cb2706b6 0x339e13e827f002e 0x171c37183a70bed)) (q (w 0x106c13c85248b8f 0x33a632e83230aea 0x19dc25e833d0875 0x78c0f382f899d7) (w 0x19740b2827c99db 0x33c615d890e99df 0x33ce25a84b10ef9 0xabc44a819d11d5))) (q (q (w 0x126405e894091d7 0x32415e89de9283 0xe741c9850099eb 0x33e618e88ce99ef) (w 0x10b25f8c69317e1 0x156267dc675019e 0x1a4c66a4cfd835e 0x3406245841899ff)) (q (w 0x26a2681c04706b1 0x160c2a84d0585de 0x2b1c32989c69a0f 0x19d40668b6f0516) (w 0x342605889ba958f 0xa7229ec53d0539 0x12dc14a4d0b831e 0x63c0e242958d32)))) (q (q (q (w 0x19e412e8d0a9a1b 0x19741fc88f29a17 0x35406b88ce9a1f 0x344e18d841c9a23) (w 0x154a68ac59b1121 0xcec4964d178676 0x1a4c2ac892d8572 0x14b4606852a9a33)) (q (w 0x346e2008634981b 0x10fa68ec6dd0c69 0x3a41ac4d1f81aa 0x265602689949a43) (w 0x348e027804b0631 0x1df2692cb510881 0x349e3898485092e 0x32fa694c6270539))) (q (q (w 0x10145cd4cbf880a 0x32125cdc4a50cda 0x34ae2e088470c52 0x270260fc2bf183d) (w 0x7ec2904d2d81a6 0x5d40ea4d2f83ea 0x1a5443f4d3180d2 0x1c743bb4d33880a)) (q (w 0x222e388888a9a6b 0x26be1a580d7135d 0x5a439fc73f0ea9 0x1a6c24186b89a6f) (w 0x34ee319843a9a73 0x279e06989e71081 0x2d6e2268b5b0225 0x1e9a69ec0b716a1)))))) (q (q (q (q (q (w 0x1441ad4d3f8eb6 0x350e34c86ba9a83 0x9ea6a2c4b716cd 0x12dc2764d4782ae) (w 0x16544484d4987b6 0x8459345978b2e 0x26926a5c15101ce 0x12c1ad4d4d8636)) (q (w 0x353e2458b1a8097 0x1b8a6a8c25f04f9 0x14026a9c4b90b96 0x2be26aac4cd08a6) (w 0x1c5c3cb4af98906 0xf8e3c283e29aaf 0x1e160b0832b0a45 0x27ce0c8834b13e5))) (q (q (w 0xf5418f8abd09e9 0x356e13286349ab3 0x29126aec21b0389 0x6343894d5f87b6) (w 0x117c35c4d618eaa 0xb9c35d4d638d36 0x17243aa4d658d3a 0x35a60f788909acf)) (q (w 0x17da6b5c04f06b1 0xda26b6c5fd03e6 0x122427a4d6f863e 0x35c624884f48913) (w 0xe0c2fb4d7387b2 0xda26bac5990d72 0xc6c6bbc3a70756 0x35ee37d81469af3)))) (q (q (q (w 0x211e2e08999108d 0x327a4ccc1250285 0x35fe32b8d7d87f2 0x21fa6c0c3250e39) (w 0x5643d54d838c7a 0x942134d8584f6 0x250632e89409b0f 0x4426c4c47b1a91)) (q (w 0x21044e84d8b8f5a 0x363e31485429b1b 0x17f26c8c1311351 0x35c3894d938446) (w 0x6560ca89ae9b2b 0x365e10d82230a85 0x36665fe80050e59 0x1072582c0551609))) (q (q (w 0x14346384d9b864a 0xc8c43c4c7182be 0x36761b1841690f3 0x1c4a6cfc66b0a59) (w 0x55c2344da1817e 0xec41d385fc9b47 0x33262698cc89b4b 0x11026d3c01b038d)) (q (w 0x6343884da98756 0x36b606b871c9b57 0x2af61948abd082d 0xb4a6d7c4610c69) (w 0x36c625e843b075a 0xfe46d9c3230835 0x196c4a64db58cb6 0x196c2418aea929b))))) (q (q (q (q (w 0x63c64e88ce9b6f 0x36ce32d8db29b73 0x1fe43f18cc91005 0x71c10a819a9993) (w 0x12f46644dbb8386 0x36fe02081c29b7b 0x33126e0c5d30bed 0x7741334cc58cf6)) (q (w 0x1a5c371426782da 0x1a7435d4dc38da6 0x7140ed819a9b8b 0x66e6dd81ed02da) (w 0x18d26e3cdbd0ead 0x1d0c0cd46a58d4a 0x372638887190e8e 0x7126e5c31d06e9))) (q (q (w 0x22426e6c1c303da 0xdd26e7c2d3075a 0x12ec25e86991afa 0x196c3874dd18cb6) (w 0x26dc1118dce9ba7 0x1dac1834dcf85a6 0x326eac22306ea 0x24ca594c2071652)) (q (w 0x375e34585e3062e 0x66a6ecc2630eb1 0x1d143a7871d01aa 0xd8c1a1848506ea) (w 0x376e01f8387067a 0x1e0439d874f0335 0x376c41e4ddd8a1e 0xc941fc867b0876)))) (q (q (q (w 0x377e3538b549bb7 0x1c6e3a6871b01b1 0x3786192833d119d 0x196c20c8ddb0835) (w 0x369a6dacdb507f2 0x6b42aa4da7802a 0x2ae42c88ad29bb7 0x2ec6934ab98886)) (q (w 0x36d404b833d15a7 0x20f41fc843b007e 0x445654d278cf6 0x378e24c88009597) (w 0xfc04b80bb16a1 0x20f41fc867b0876 0x4400b81c69bcb 0x37a615e87f09bcf))) (q (q (w 0x2d42693c2771a4d 0x37ae33d843b007e 0x19ec21d865b1b39 0x1a7c6f04d9d87f2) (w 0xa5c3c0831d0c6a 0xc8c0f681c3031e 0x1d0c38e865b082e 0x19ec21d803f0e32)) (q (w 0x7b66ce883d07f2 0x349c20b80971bc1 0x20f41fc843b007e 0x196c33d82771b6a) (w 0x71414c88a9063a 0x19ec6f58d9d03da 0x25c69384170032 0xfe413b8db5107a))))))))) (q (q (q (q (q (q (q (q (w 0xfe46f541ed8cb6 0x8f43aa4d27907a 0x34f605f8d3c847b 0x9ea0f6c1ed0fa5) (w 0xdd26cec15903de 0x1b9c1d68deb8d3e 0x7cc0e34ded8dd2 0x23a409184109bdf)) (q (w 0x6a40f486ab05c2 0x16fc2ac82a7054a 0x16442db835f0bee 0xcec34985110a66) (w 0x2bea152c66b0636 0x16dc3c682a78622 0x1ff428882a50a66 0x19ac5f387ff0686))) (q (q (w 0xc6c21887e30ff6 0x9fc0ab815f05c6 0x349c04a82610502 0x20f421d80d30826) (w 0x106420d847b0cf6 0x22a204ac3f90cb6 0x56429a8de10606 0x97406a846902be)) (q (w 0x20f433d843b007e 0x196c20c841b070e 0x2543fc42a587f2 0x25dc6dd4095854a) (w 0x2f9c3aa87ff0e92 0x97c17181ef042a 0x70c3fc87fb0c5a 0x11a4140827b038e)))) (q (q (q (w 0x2540ae832b002a 0x196c20c841b08f6 0x20f41fc843b007e 0x2f40f640958cf6) (w 0x372204ac1ed012a 0x1692170c0190646 0x57c3c8827b03f6 0x11a40ae82a48823)) (q (w 0xd8c1a18dba854b 0x22a61818b768b4b 0x14d612e81590a69 0x14d2474c5b70a65) (w 0xb9c6e7453582be 0x98413f88010906 0x10ec0ae81591a4e 0x196c20c841b070e))) (q (q (w 0x373a57dc67b07f2 0x97c400848305da 0x10ec57d828104f6 0x106420d83870cf6) (w 0xfc69e83f90cb6 0x19ec41e83f90876 0x2f9e03c805295f7 0x7b457d80bd0549)) (q (w 0xb1c3734095812a 0x23d40f642a58d42 0x301a04ac09507f2 0x7b62c185d50a22) (w 0x106c1c384851bc1 0x10ec01f865b0832 0x2bee41e83f90cf6 0xd0c693c7790f05))))) (q (q (q (q (w 0x1de43524dc9867a 0x18d2352c33d1b92 0xb943524dcf8f06 0x9fc0af8979090a) (w 0xe1c57d82610502 0x10ec32d84190836 0x2546da83f90cf6 0x2bee34782b8812b)) (q (w 0x37c6121823f0ea9 0x354211ec2410479 0xd8c170424185ce 0x278414542e18686) (w 0x2d424f0c2bd04d2 0x10ec01f8d51812e 0x2566f280949be7 0xe1c6f087831b5d))) (q (q (w 0x11a420c841b02be 0x196c33d83f904ba 0xb2c3c44daf8686 0x1b2429942cb88c2) (w 0x57423444618cd6 0x1c646d746c9817e 0x372c20b4de58d92 0x35405e8de49beb)) (q (w 0x134c5024de581ae 0x37de4168829104e 0x71c1b18ad3082d 0x37ee56989029bf3) (w 0x4ea168c2d10c69 0xa5c31a814d023e 0xd8c1af8dcd0112 0x76c03b8ad3082e)))) (q (q (q (w 0x37e40b681f503ee 0x1c4c39c87330e4a 0x4ea03bc7190e86 0x8f40f781f1029a) (w 0x18d408f86a30eaa 0x37846e68187052e 0x2b4c20b8363063a 0xcf41a1878300ee)) (q (w 0x10ec6f28db50cb6 0x1ce439983f90cf6 0x35438c87430e26 0x1de04a883d01ae) (w 0x2261fc833d1bf5 0x1da08fc62d0d71 0x36d406b80d50112 0xfe433d843b1bca))) (q (q (w 0x36d405d8095107a 0x25441e843b1bca 0x1ffa03bc3f90cf6 0x25640087fb1bbe) (w 0x200a0f7c48d00ed 0x10ea04acabb012a 0x19ec32d841718aa 0x1de0f7807707f2)) (q (w 0x7be3e98ab11001 0x16dc347830d1469 0x1a9c5aa86cb0fde 0x1bfc41041f18cd6) (w 0x351c501423d8e02 0x1a8e2d4828305c6 0x3782392c03706dd 0x36fa399c31d068a)))))) (q (q (q (q (q (w 0xdc0e147398076 0x1ce639c8441007a 0x2004351c6a30ff5 0x20da558c31b1576) (w 0x2ac441a882903e2 0xfe420c841b08f6 0x7c605e8abb095e 0x1a8c414c7050ff1)) (q (w 0x11ec18d88010ffe 0x12dc05e84190836 0x1e620f8c3f903e2 0xcac13084110e26) (w 0x106420d8281156a 0x57c39c80bd02be 0xfe433d807703e2 0x332440041f18cb6))) (q (q (w 0x1e6638087f88d47 0x24f43f14ab19006 0x5645234ab58d4e 0x332654487e298ab) (w 0x1a8e1fc88f50d45 0x9fa6a3c05706dd 0x1a5c2db8c45988a 0xc4437281e90c5a)) (q (w 0xc2e33583010616 0x31562fc8c55038d 0x1b466382e50271 0x47462a8d9d047e) (w 0xf7c0a6830b028a 0x19ec660832506ce 0x11ec25e84bb095e 0x196c20c841b070e)))) (q (q (q (w 0x1fe40a887fb07f2 0x9ea08ec0e5096e 0x18d2185c15905d6 0x1704663877f04be) (w 0x1cd408e85c90db2 0x1f8c6e3877d0e46 0x106420d83870616 0x12ec25e83f90cb6)) (q (w 0x1a8c03b867b096e 0x47640080bd03e2 0x30240f8c2610e39 0x106c3c882810656) (w 0x3492351c15f0832 0x1a8c19582610756 0x57c1fc841b0502 0x4740af8739017a))) (q (q (w 0x1dc1fc867b0cb6 0x28606a80a0823b 0x18d41d885470f05 0x1e1c6d78375030e) (w 0x1c6438e85351856 0xb9409680a1000a 0x2e44591867b0d92 0x106c1c3825d04fe)) (q (w 0x5641fc865b0832 0x354220400588d2 0x1a8e33585308657 0xa7c0c786dd18e9) (w 0x2f400247358542 0x31ba002c11d00ee 0x1608e800502be 0x1a2c28885d51a0d))))) (q (q (q (q (w 0xd1402b836c823b 0xfe44bc80048f0f 0x31560c78546800b 0x11044e083630335) (w 0xc9438e809f18eb 0x1de41ba87430e9a 0x106c1c38b910cf6 0x341e1fc865b0832)) (q (w 0x6c00a874b1b75 0x27c06c8b510e5a 0xeac1d884410a82 0x106c318867b1a0e) (w 0x99a3a5c65b07f2 0xe9c6a342678e86 0x1ce413387790756 0xe1c3a580030002))) (q (q (w 0x196c20c841b1722 0x1403b83f90cf6 0x27942d2895e84cf 0x32345aa8a0302ae) (w 0x169615e831b0b52 0x1d2e36c85c11b9d 0x11024afc1f9038d 0x1c961d583a70e4a)) (q (w 0x15c6e6803d0881 0x1c943bc8743068a 0x16943ff49e58002 0x20a43ff45a58ff6) (w 0x16963e987e30b4a 0x774163806d0271 0x27431486e5060e 0x11042a0814d0316)))) (q (q (q (w 0xd7c1ef819b1b9a 0x16943a58cc106ce 0x1da43a687430e3a 0x1d5c39187370ef2) (w 0xdd43af878b097e 0x11ec33d838713ca 0x196c20d8b910832 0x196c20d832507f2)) (q (w 0x14133880107f2 0x36f4648406d80ee 0x1403b806d097a 0x22f44f8406d929a) (w 0x19cc13489df1246 0x20ac3f888391bd2 0x1d3463a409d8fbe 0x110209cc0970e86))) (q (q (w 0x641fc8b5105c2 0x1f8c4f088028337 0x27455887d30cde 0x4e40cd409d8162) (w 0x6418e89e50ef2 0x1924295413987f2 0xb8605a8ad284cf 0x2d0439c45a58f0e)) (q (w 0x1f8c1708269057a 0x4e420b87d30cde 0x2c41fc867b0cb6 0x1c8e04e84bd0976) (w 0x1a4c09c89f71061 0x544088805511ce 0x208c6f4867301ca 0x1c8c3ef882b0fe2))))))) (q (q (q (q (q (q (w 0x19ec04e84bb097a 0x1b400280770162 0x12c425a8138813b 0x1d3624684168e47) (w 0x196c33d83f90e46 0x1da616f88028e47 0x1dc03687230139 0x178c63c406d800a)) (q (w 0x20bc04ec8d50d16 0x1b2c1068df716aa 0x83633786a70d9e 0x83440e8b551041) (w 0x14aa106c6a7047a 0x14442d4823d8b06 0x8344168833106e 0x354524420d8cde))) (q (q (w 0x221c04e87fc8e47 0x20ae401809d8cde 0xeac1d88c550ff2 0x1c8a4f0c4af192a) (w 0x36044fbc2651a3a 0x70a501c3f90f06 0x327438e801b002a 0x29240c78a029493)) (q (w 0xfe44f2877906ea 0x19ec3e989e1097a 0x106c1c3847b1722 0x20041fc865b0832) (w 0x1f6c08e87dc93c3 0x37323ecc7d90fc2 0x35c0c684410076 0x602501c73d0e22)))) (q (q (q (w 0x2aa437c4b418b6e 0x31542a285bf0c62 0x53c0894c75831e 0x325222dc45b0f72) (w 0x17841be47b9892e 0x129c3fe868b18f2 0x83440187f91923 0x257c2fd420d8fb2)) (q (w 0x32843aa820d1be2 0x37341318185030e 0x1c343c0873b0c6a 0xd7c1b1871d0e26) (w 0x12fc22e8465068a 0xfe4501878b0f3e 0x6405a831b095e 0x8361fc84391382))) (q (q (w 0x4ea04acc910129 0x7040b681f703ea 0x116c0a680951be2 0xa5c6e6805500ba) (w 0x1194233863504c6 0x1e0439d84bf08ba 0x1c4c38687370f16 0x25c06b8a030e3a)) (q (w 0x8342208c7501a6 0x12bc1fc84310826 0x200c5588019082a 0x129c1be40958162) (w 0x1f4c04e813b893e 0x329402a805d08b6 0xeac2208c7501a6 0x2ac440180950746))))) (q (q (q (q (w 0x12bc1fc84310826 0x144411e40958162 0x1e0c18e8778829b 0x12ec1fc873313ee) (w 0x19ec4f08095097a 0x117c3dc41f78cb6 0x1dc4f08095082e 0x196c1fc806d0cf6)) (q (w 0x2546bb80050d66 0x19ec03b800513c2 0x25632d86b300da 0x105c04a84bd0b49) (w 0x1b44f0865b07f2 0x83603b80050d66 0x35c00c809719f1 0xfe410681f70882))) (q (q (w 0x1403689e10cf6 0x25425e84bb0d66 0x12ec6e541f780ee 0x26bc5248095097a) (w 0x1dc0fb818f0cf6 0x105a106c6b300da 0x63c4d7820d05c2 0x278404a84bd03ee)) (q (w 0x1dc33d865b07f2 0x256359806d000a 0x25425884b519f1 0x11020fbc01900ee) (w 0xfe40fb80d70e66 0x12c4359806d0cf6 0x18d20fbc077012a 0xb44352420d9556)))) (q (q (q (w 0x1c8c220831d1b92 0xfe40fb80d50132 0x1acc036867b0cb6 0x1dc04a84b1096e) (w 0x18c4111829c83ef 0x63c62a85450ba2 0xfe40fb874c847b 0xfe438780950cb6)) (q (w 0x1c8a04ac0950cb6 0x1c740c38099041a 0x27943b580191492 0x12d41ba8cf30efe) (w 0xfe418e84b1096e 0x196c00280770cf6 0x12d4002867b0272 0x5b20fbc0770962))) (q (q (w 0x7dc3a6420d83f2 0x1d4a0fbc65b07f2 0x1d0428786350592 0x358c6db820d0e76) (w 0x1b432d813908ca 0x1c9439c80030032 0x19ec1fc8077000a 0x18d41b18ddc8593)) (q (w 0x66c04b80990882 0x1433d865b07f2 0x19ec09c84650032 0x266164800500ee) (w 0xb2404c8d511b51 0xfe433d801900ee 0x174c11f85fe8133 0x2645c9419b8bee)))))) (q (q (q (q (q (w 0x26632d83f900da 0xb2606b83450881 0x185a168c67b07f2 0x17542c183f10e06) (w 0x1ff43db87ff0d16 0x168a1afc7fb1006 0x196c35c8db703f6 0x66c10681c088bb)) (q (w 0x37341b3845d1be2 0x1dc2328005052e 0x7e46f7420d84c6 0x61c3ac82f10d82) (w 0x83422083631b9a 0x1cec232863504c6 0x1e746e8878106ea 0x1c74389870d0e32))) (q (q (w 0x1e7c03b865b05a2 0x19ec1fc80051406 0xa5e1af845a841b 0xa5c6d28a771be1) (w 0x34c652805500ba 0x12f439284410e26 0x104c05a820d0756 0x19ec32d83f90862)) (q (w 0x2640fb80b100ee 0x2544008019082a 0x20041fc8b95063a 0x1a745384099812a) (w 0x2b4c38e8df483ef 0xa5e3b487e2841b 0xd7e00282d18fa6 0xd7c25d84bd0271)))) (q (q (q (w 0x196c1fc8499082e 0x4e600280770cf6 0xc221afcd2d0221 0x8f453b829d0b8a) (w 0x31542a283b10c62 0x1e7c3b28343031e 0x1dc38e8dd11406 0x26bc0028acb0932)) (q (w 0x4e404c818f193a 0x200432d83f90cf6 0x2664dd8095812a 0x264036870f13c1) (w 0x1403b865b07f2 0xfe4481806d812a 0x26635a8516812b 0x325209cc4990129))) (q (q (w 0xfe4481423d9816 0x56c1828cc688b7 0x63439c82630536 0x23da22ec0d71646) (w 0x2c46c544658a2a 0xaf407281510836 0x1f8c3fc866f04d2 0x123423287d31002)) (q (w 0x6dc002865b07f2 0x25409c806d0a2a 0x12fe246809488cb 0x27cc55e87851b71) (w 0x196c1fc850d1486 0x200228bc06d0cf6 0x143fc87d31056 0x12fc23d8139095e))))) (q (q (q (q (w 0x25422f84650a2e 0x1174170400580ee 0x1176191806c8273 0x12f404a867b0271) (w 0x117420d8077000a 0x196c036846507f2 0x316a002c095092e 0x1b615e82690f5a)) (q (w 0x1f4a03bc25d1645 0x1dc6094095817a 0x5cc2d6852e8273 0x2f43f0445d8b12) (w 0x273c171879288cb 0x21840bb8673050e 0x145e18a88ea897f 0x193437b45a581ca))) (q (q (w 0x1a3c072831510f6 0xc6c25f80948bf7 0x185e05e872e897f 0x2c41fc84bf082d) (w 0x143e188010ff6 0x116e428845b0cb6 0x282225fcb691575 0xc5c5d046a5965e)) (q (w 0xa2c360c8d50d6b 0x1a9c57886a50c8e 0x2da43ff46a58cde 0x53c3db84bf0d4a) (w 0x12fe40186b30292 0x30ec1158a8d039d 0xa3446a8647062e 0x340348175050e)))) (q (q (q (w 0x328c06980dd01c6 0x1a9c218866f097e 0x2c404a84e31006 0x143e183f90826) (w 0x23d439744bf90a2 0x12bc00283f9097e 0x2eec50444bf88b6 0x191c0b7839d0b76)) (q (w 0xa2c14388850d9e 0x1c3e33786a71756 0x1ff40a380d31865 0x28d437c868b046e) (w 0x21cc38788d5062e 0x2c400287c3095e 0x1c3e3478af4846f 0x51a04ac2370129))) (q (q (w 0x20e07180831842 0x2ac4401809510a1 0x1cba04ac4bf08b6 0x196c1fc809511e6) (w 0xfe409c4095800a 0x4e654d8c0e81c7 0x2f5211bc62d04f9 0x14fc0cc445b8b0a)) (q (w 0x8de11b86bc897f 0x28d229fc6ff0d49 0xa3446a8647062e 0x1c9661781468d4b) (w 0x7a4345830f0df2 0xc5c5d147379412 0x1d3618b86f88e83 0x1d4e34583171965)))))))) (q (q (q (q (q (q (q (w 0x1be23b4c0bd0fa1 0x1d0439b476b8b7e 0x1bfc360886a8e6f 0x1e2e24680948d83) (w 0x1c04367874111a9 0x34c40086a70cde 0x54433d83f90882 0x125c64a83ab0ff2)) (q (w 0x117c23d84af0932 0x116a3a0c78b012a 0x1eb6339879382ee 0x1f4a3dcc31b11ee) (w 0x3a444b47418e82 0x93412981e88fb3 0x1e2e3c587f89057 0x2602430cc110ff9))) (q (q (w 0x28d41898c1b0cd6 0x1a3c40086a70e02 0x11ec25783f90fc6 0x12643a080bd0f16) (w 0x12fc31a4313812a 0x18d428d816a897f 0x1c7438687890e76 0xb9409682eb0142)) (q (w 0x11a413f841b0036 0x1dc12e80bd0932 0x196c1fc87410626 0x25422f80050cf6) (w 0x19cc0bb8cf0812b 0x4b660888328143 0x200a189c31111a9 0xf043794095812a)))) (q (q (q (w 0x13c40a48c248e83 0x10c420988510162 0x1e2641e80d309c6 0x1c7428d82cb0c69) (w 0x214430b87888597 0x13841be451b800a 0x25428d461789b2 0x31dc165451b891a)) (q (w 0xb2e20d828104fe 0x2060cf808100a5 0x10ec3c5c03f1a79 0x21ce00287c290d7) (w 0x21ee21d87b913d9 0x19ec32d83f9082e 0xd0c04e8de2912f 0x11ec33d83f90876))) (q (q (w 0x21cc44b87f909a6 0x2763e980950a36 0x272040c0650101 0x2f404e48eb92da) (w 0x11ec3358cca92bf 0x2dcc28b84191302 0x1f8c40086a70f32 0x1f0c43e865b07f2)) (q (w 0xb2c66b49af800a 0x106420d801b03ea 0x20f406a846904fe 0x23ac4d7825d00ee) (w 0x19ec32d83f912be 0x27428d8095000a 0x17541298610813b 0x122c3c442cb8b0e))))) (q (q (q (q (w 0x23ae6748ac48a37 0x28324afc5c50bf9 0x26be19d8343025a 0x20b24f0c26917e1) (w 0x19400685570112 0xfc0a8811100d2 0x209406980970876 0x19ec1fc851b107a)) (q (w 0x2743e782c1012a 0x2832044c0b1000a 0x196c20b831b0f26 0x20cc04488390cde) (w 0x10ec00287cf0686 0x27404a83f90cf6 0x10ec19e82e10a37 0x19ec1fc883d01ae))) (q (q (w 0x105429142e1812a 0x2784419850d0a36 0xa3441688bf02ae 0x1fcc1348bf91872) (w 0x22441c866f05c2 0x1f3c160865b0162 0x20ca044c005013a 0xc6c1a18a0d0f5a)) (q (w 0x196c1fc841b0876 0x2743e780950cf6 0x1194044c089000a 0x19443d942e1813a) (w 0x1a8c41c446597e2 0x1444234896d02ae 0x283441987f30b0a 0x106c18d8343135e)))) (q (q (q (w 0x2243f0843b05c2 0xfe404a809d0f9e 0x226002867b0cb6 0x1c8c04ac21b0331) (w 0x22f4157409d993a 0x118c46a819d0622 0x512170c66f1422 0x1f6400680a3014a)) (q (w 0x33c4513816f054e 0xc1425f446384d2 0x12fe14f82a10dba 0x26431a853b0f05) (w 0x1b8c1528dc5059a 0xeb46ea40998d32 0xfe433d843b0dc6 0xb3406a8732859b))) (q (q (w 0x1b8c1d687790132 0x1254241841b0876 0x1a644db8851107a 0x22433d865b07f2) (w 0x2eac62987fa8133 0x146e0328cb4859b 0x2241fc89850599 0x2d410642cd9a12)) (q (w 0x1a41af420d8176 0x1ee42ab87fd001a 0xb24106841b1302 0x1f8c33d865b07f2) (w 0x12ec28d82e1041b 0x12dc3fc8151097a 0xd7e16688010112 0x19bc23183130fb1)))))) (q (q (q (q (q (w 0xc4e06180c9001a 0x1c743fe80d51381 0xdd420d83250f72 0x196c1fc8851092e) (w 0x1f8c04484bd0976 0x32400680350626 0x20041af80b10186 0x21cc3fc8151059a)) (q (w 0x12dc25780050e5e 0x1e22166c7d30112 0x1cbc0a887f9091a 0x173a189c2cd000a) (w 0x1e941b887b707be 0x15403583430446 0x10ec67582d30ef2 0x35f424184150222))) (q (q (w 0x26441e889701a6 0x196c1fc8699136e 0x1cbc04482cd0cf6 0x2661898873000a) (w 0x146c1708ceb0419 0x2241fc8897090a 0x1439780991002 0x26643982cd0626)) (q (w 0x196c1fc887b0835 0x21cc04c80b10cf6 0xdb204cc7d3059a 0x836192841b0022) (w 0x1b92166c32519f1 0xa9c60f42e18b92 0xd7e3c08c628627 0x1a4c608898d19a9)))) (q (q (q (w 0x146e5d2809888c7 0x19443ff85870f65 0xcec1a187fd17e2 0x1e260fc827c8e67) (w 0x2123c9c7051001 0x1540888c93054e 0xf341f283f106de 0x27bc22e87930a0a)) (q (w 0x1ffc15f815101ca 0x39415f87330ff6 0xcec1a188608e67 0x65c10d86e48f67) (w 0x32142a38629007a 0x110423187fd0b82 0x65e2f786d70f66 0x23dc0cb84af0e65))) (q (q (w 0xfe420983230932 0x26413b80050cf6 0x1d7c3a3847b0636 0x22425e84bb070e) (w 0x54407289ef0a36 0x2620cbc2bf095e 0x1fe20cbc1971a1e 0x1f8c0cb8089096e)) (q (w 0x146e2e485f8832f 0x65e00281970f85 0x106a232c58708c9 0x196c1fc883d10d6) (w 0x1cce0cb80990cf6 0x16242d4866b04cd 0x21844c0426796aa 0x10ec19d84150686))))) (q (q (q (q (w 0xc1a3d9c3f90cf6 0x1eca3dcc7510eca 0x1cce3f18733032e 0x19ec0cb886b1079) (w 0x1ccc1fc865b0832 0x65e00287c30132 0x18d43c08ce919dd 0x1b7418187511812)) (q (w 0xa7c3a3874f0436 0x10e41a184bf0542 0x97433d865b07f2 0xe0c1b444bf897a) (w 0x1c7416683750707 0x12fc220820d01aa 0xfe403b80050cf6 0x12ec04c865b032e))) (q (q (w 0xd7a002c089097a 0xc9419182cd0e3a 0x1d541828dec841b 0x6c0fa871d0e26) (w 0xe1c6138281054a 0x20f406a8ba5082a 0x97433d800511f2 0x22432d83f900ee)) (q (w 0xfe447981970132 0x452002c0990cb6 0x1542044c0e502a2 0x340c0eb4099931a) (w 0xd7e0078718832f 0x154220ac17304e9 0x1544d344bf8bb2 0x1cce1c283688dbb)))) (q (q (q (w 0x14b23d9c70516a9 0x7a2416c5a90b12 0x235460089cb04ea 0x9d60ea81d9044e) (w 0x24e2352c6a5050d 0x122c14a48519236 0x1a4032800c852b 0x21ae625852c90c3)) (q (w 0x21ce37285bf0aa1 0x146a13ac17704e9 0xbc625451b94f6 0xa34017c5310a5a) (w 0x7a243dc6430c8e 0xa2c143826b02de 0x22fe3308d00912f 0x150e2e281930a85))) (q (q (w 0x105a2e2c5991a29 0xea42fc48f98cc2 0x179c37e491b8bfe 0x26161e68b3c9273) (w 0x155c2c4886104e9 0x2186288882c84eb 0x65a4c6c46d0955 0x9bc42283c11056)) (q (w 0x65e0d28bf108ca 0x1572232c5bf0aa5 0x17841ac455d8686 0x51c61786fc935f) (w 0x33fc37782ae93c3 0xd1446746ef834a 0x18dc321853093cb 0x27be4c3800c93db))))))) (q (q (q (q (q (q (w 0xa824fbc2270369 0x86c5364a03830a 0x168a506c2a11413 0xc4415c4a119aae) (w 0x289e1f585088623 0x290e09c874919e5 0xd2e1a58349119d 0x5aa232c33b08c9)) (q (w 0x1bec15c473f8e7e 0x2a361f5837c94e3 0x1a0441d4aab87ca 0x14d60ae85349077) (w 0x148255ec3dd13a5 0x28d2569c50d02be 0x28d635386f5078a 0x229613d88a50f21))) (q (q (w 0x2e72578c6851909 0x2d042984af58cd2 0x2072597c66b0a56 0xd4259ec7c50aee) (w 0x275c5b243518cd6 0x2d062f1855093af 0x2492430c17710c1 0x2f46d149258162)) (q (w 0x8ae115899296cb 0x113a04cc0990aa9 0x113e0a38141098e 0xdf21dec4d10779) (w 0x26fc30886a90bae 0x14ac10281fd18fa 0x16a4288852d181a 0x1fec3ff87fd0cd6)))) (q (q (q (w 0x6dc2bb857d0ada 0xe5c42549938ab6 0x14ac0bc8337071e 0x16a43358511105a) (w 0x15ac3ff87fb0ffa 0x1f0c2ad857b0aea 0x16c4165482d9326 0x7a44888b408597)) (q (w 0x104c416484b8d16 0x185c5d6482d800a 0x2da62ba80049683 0x14445b9c56b0ff9) (w 0x16043e181770a5a 0x156c5b487fb0b52 0x20b6416866f000a 0x20b45b4c57b0ffd))) (q (q (w 0x253c3e9482d800a 0x145b4882d1052 0x253e2c08004905b 0xad406181ad0019) (w 0x9a415e88bd0516 0x21843fe4b938d26 0x142ba856b0ff6 0x253c3e1882d0cde)) (q (w 0x1842416c00516d2 0x25d2308c5b103fe 0x1a4c6694861849e 0x2a7e2b18a9e92eb) (w 0x7f660681fd0a59 0x21c25cec18508c9 0x160c5c14871861e 0x24ce2f489329707))))) (q (q (q (q (w 0x9f25d0c0e50231 0xe4c4b94ba38a6a 0x24ce51a89329757 0x1b2a51ac2d705f1) (w 0x6a41884bab9756 0x2eee02b89128623 0xc5407287251279 0x2f560ac827c8e4b)) (q (w 0x712188c6930621 0xac52d4c0180ae 0x302626a8c9a94b7 0x33d24adc45512b5) (w 0x114c5cd4c0f84d2 0x1f6615f87d89737 0x326256ec70115b9 0x1c146354c258ae2))) (q (q (w 0x30ce3448c9c984f 0xb4a61cc2c11a61 0x195c4774c3b8cee 0x1c8e344872291df) (w 0x2b7a577c69315dd 0x198c6114adf89be 0x312e3338c769847 0x3432629c685190d)) (q (w 0x1a1c62a4c5b8ada 0x1e16332878498ab 0x354a4aec66312b9 0x197c4d14c638cfe) (w 0x169615f85a49347 0x150a164c6890591 0xb0413a45438d0e 0x30563308c1484eb)))) (q (q (q (w 0x327a616c6631859 0x15dc0e04c6b8cc2 0x2416334890498eb 0x34a24dcc6851371) (w 0x1a240ca4c778d06 0x31f62668d4a832b 0x21ea005c00b0105 0x195c35e40838c6e)) (q (w 0x320e0c98c8290f7 0x272291c6650a45 0x158c56940038006 0x65e2c38196813b) (w 0x30aa2b1c6df0e95 0x198c60e46df8d12 0x2b4e2b08c528e97 0x31f24a0c2ef1281))) (q (q (w 0xdec0054c1d88ae 0x30ae3438c828017 0x272001c6890005 0xc3c366409d8cce) (w 0xf5c02d88ce98a7 0x190432682b898fb 0x65c1e08d6a9907 0x145a642ccff1822)) (q (w 0x31f41b64517809e 0x310a63ec57f06d2 0x1bfc3538dd718a6 0x2986530888498a7) (w 0x24e2643cd3f0ba5 0x47249cc4e1062e 0x19c0894c91845a 0x225e46a88969933)))))) (q (q (q (q (q (w 0x1f1e2c085750f8d 0x1ba23e5c5810f95 0x12dc46e8c77173a 0x32761c783369937) (w 0x327e32186510565 0x14445c182051819 0x310c165830c840b 0x23f442542cb8dfe)) (q (w 0x15ac413484b9056 0xae418086e8904f 0x15542a986510b7e 0x237421f833b01a6) (w 0x65a606c4b70d26 0x7245034197857e 0x19ac5c186ff023a 0xafc64241c98b52))) (q (q (w 0x39415f8c9e940f 0x14e629c843a9947 0x225a3edc56b0fb5 0x295c0f448978cde) (w 0x209a52bc66f11aa 0x8d423148278aea 0x32962bd87dc88c7 0xb82452c15f1149)) (q (w 0xb42134cb38c5a 0x32d619a8937005b 0x19b4353896b109d 0x332e12d82b892d7) (w 0x1e425a8c73916a1 0xc041704cd38aee 0x335e03f814699ab 0x8a40f44ce989a2)))) (q (q (q (w 0x6943498c568453 0x154c422892c98af 0x210437183010b7e 0x1a4c25b8c0d0c56) (w 0x118e2318cfe925b 0x11aa606cb350da5 0x1d62235c4bb07fe 0x226a677c2e505d6)) (q (w 0x226e0b38c4b064e 0x282c1ff8c250ef9 0xb8c6064cf1887e 0x2f9e0318be6981b) (w 0x300a67ac25f04fd 0x16fc18085590ca2 0x10f444088410676 0x220267cc693087e))) (q (q (w 0x199c6714b9d973a 0x12dc4208c9a99c7 0xa84020843c9937 0x21ca020c68901ae) (w 0x21ce32086490d2e 0x3462680c3bb0ab1 0x192432686971362 0x1a5c3408acf0d02)) (q (w 0xcec2df88829363 0x220e3408c1119fe 0x24b2567c32f06f9 0x340e2c38681034a) (w 0xdc41b7831f13c9 0x282c1d687a093cb 0x1e86340843d1102 0xcb2505c3350019))))) (q (q (q (q (w 0x34c4f44d078ede 0x26c60d489b093d3 0x220421f82231081 0xdf23d0c6810f42) (w 0xbe2684c4a10952 0x37cc3d04d0d85b2 0x1e8634084bb07fe 0x17fc2fe859d1acd)) (q (w 0x16763be8df107ae 0x347a687c01704f9 0x29345594d158802 0x2382559cccf09e6) (w 0x113a68cc305030e 0xc6c5f6444f80f2 0x26864d0843a9a3b 0xdf44a883c70a01))) (q (q (w 0x109c198802b07da 0xf1e22c8429080e 0xf3456783c50a01 0x11c1b8858f0ab2) (w 0x6b408980551386 0x109c18d869301d2 0xf2402943c588b2 0x118c606827e80a7)) (q (w 0xabc5f6825b0c9a 0x69415f88ab056a 0x116425286930cda 0x2b3a606c0cb0162) (w 0x21cc512858f06a6 0x144459a48738d52 0xc0443986550da6 0x6b4349866d0572)))) (q (q (q (w 0x1ec115808a90e7 0x296c0f489c30f6e 0x16dc29387c30f1e 0x194413786d3166a) (w 0x1a4c33688730c9a 0xae203dc31b094a 0x96c3168d8519aa 0x1ec171827f0f86)) (q (w 0x2fb40d680350d26 0xd4c029855880f7 0x16d466987fa80a7 0x32cc6c2422b8b22) (w 0x8ac36982e304fe 0x21f4180805306fa 0x101c45582b90212 0x1ec32586530c9e))) (q (q (w 0x303405882931006 0x197400681ad006a 0x129422c80c50196 0x1e3a03dc66d0d26) (w 0x1edc3e188ab1a3a 0x303403d8155020a 0x32c32e800d035a 0x3943ff8459018a)) (q (w 0x27ac1e2407b8cf6 0x21f43ff87cb0f1e 0x1a4c1498b61057e 0x1e3c3db422b88b2) (w 0x44c43e81550ffe 0x8ac006802517ea 0x193c32984a50526 0xc6c4fc84070812)))))))))) (q (q (q (q (q (w 0x1ec072845909f2 0x21044d086e880f7 0x1f4c03d87f88457 0xfd419d8be680f7) (w 0x14041e6838f06d2 0x23212dc31b0016 0x1a5c62243c580f2 0x17aa1fac6e70c4e)) (q (w 0x33dc3698ced1a46 0x17ae38c8cee8a4f 0x1fec1fa8c4b060a 0x34541be8acf0732) (w 0x96c25784d1098e 0x197422c84a50cda 0x2c44d4825d006a 0x37b212dc7ff0af6))) (q (q (w 0x1c744ea8cef042e 0x345421d87b70e32 0x149c1c984af078a 0xdf42c883a106fe) (w 0x1fec02986d31896 0x192c1fb864f080e 0x96c212845b0c8a 0x11a44d4815705c6)) (q (w 0x21f440187ff04ba 0x41408481b7034e 0x314065800d006a 0x19b425284590162) (w 0x3452029c67b0586 0x14d42fe87230dc2 0x1f0c172824507be 0x11a44d487ff0f6e)))) (q (q (q (w 0x1943f188030f96 0x54401a811900c2 0x1ec33d8053001a 0x32c06280b108b2) (w 0x44c012800c80a7 0x11644fc840909f2 0x1941618114820b 0x54422c8113020a)) (q (w 0x14e3e9807b00a6 0x41606280cb10b1 0xa841be81851a01 0x14043f1838f04ba) (w 0x10fc22084af0676 0x13e4252815101a6 0x101c32783f70c8a 0x19ec082845913f2))) (q (q (w 0x14e3e9805300f6 0x345439a821b0eb5 0x100406a8c330e46 0x97432e8bfb0a6a) (w 0x1ee23489a903ea 0x1ec082c0d714c9 0x1c642b1407b84ba 0xa7c391818d086a)) (q (w 0xc0c6408adb054a 0x11a45fd815d00f6 0x1fe203dc25d0cba 0xde4546405380a6) (w 0x1164252850918c2 0x14c084c1510e0a 0x16c418881e880a7 0x1b3c221864d0d56))))) (q (q (q (q (w 0xde64b48a2084b7 0x20742c8838f82be 0x288a1c9cb550d96 0x22943d4845b8162) (w 0x1ce446745098cda 0x6418f87a119d6 0x1ea413d863304c2 0x149e2c0815f1442)) (q (w 0x57c3d482ff04f5 0x158e3ad8ae885ff 0x189e05980b90e31 0x33ba39ac0530ff1) (w 0x1e8608286278c4e 0x2e0a42cc59112fd 0x1cd43fa48738cd6 0x2e462548ab905a))) (q (q (w 0x12842038424919f 0x39443b49698cda 0x26861758a6c92ff 0xbe24f5c25d18f5) (w 0x11e44b586cf0246 0x1bdc1be86450942 0x2cac30b866d1772 0xf345b644798d4e)) (q (w 0x10ac0ff86150636 0xb8c2ad89a90162 0x176c44288490c22 0x12840f4837d0b62) (w 0x1ad423c8c1b061e 0x9dc33687fd0c2e 0x11e2512cb2b0d4e 0x9dc51287e3062a)))) (q (q (q (w 0x2eb45958616944b 0x812532ca250d4e 0x2792102c5a90b06 0x13bc193833d0902) (w 0x1741ee8abd06de 0x63c4dc44ef8af2 0x116e22d87a295d3 0x2cd60c7856b1371)) (q (w 0x108e0be84230a65 0x1b341be830f1771 0x16c40ff86148d9b 0xc5c60d4bb98772) (w 0x1aa45674be78d4e 0x1552133cb5504ce 0xe642134a039406 0x1a9c336884f12e6))) (q (q (w 0x207404e881e92e7 0xe4a04ec7d70f8a 0xe4e33685090c96 0x10b43ebc31b0f45) (w 0x1b3c221864b0b22 0x2294058839305c6 0x1e8423443938cda 0x1e86340825d1a32)) (w 0x1a3c5a98bb91199 0xbb98bb6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,10847144930335655264275),(2,6980034645),(5,122059683528839),(15,62871669684270893737582734),(16,972878685320429701),(22,8117540287062857785477),(23,73753035317191154599231637),(32,423386197420032007),(37,126457663250575),(41,628950013038472994024095219799),(54,73752887536048240099328148),(59,391858251249393671),(61,2576158207668397905918094150541332),(64,891808944829415559),(65,74659729681894428019957924),(66,549707644132965457773498335366),(68,1013428675763691668),(74,10847144917140509089798),(76,628947897750361596845895303334),(78,69521647352044072953806944),(80,1031427681043259561),(85,100067639189659),(86,14161494171),(87,118209647952019),(113,15089828512194930057237),(119,1040455223477985427),(122,999917878962151559),(130,4353823444802960957447),(132,139104395993301),(142,1148550411634647206),(143,563013732344234035),(150,76775239046128054444212326),(156,5963320608758734235036160794886167),(157,139103322218702),(166,9003096605238333579460),(202,468430991934283783),(203,8892371092701952942230),(205,7423673909982550660257605707481129),(228,9408979020804251230377),(229,833265998501306502),(240,220455974060076),(246,1148550411634647238),(247,6567824606745649446964),(248,1842001388075270148),(251,37783285817029995511898167),(254,604186074354943536044875063464),(258,626471413245770012427306827944),(259,125355601207437),(262,172883050861786646432826902641103727640582),(270,531454995955310607),(272,42041906573270440252408935167459459104),(276,105015844151468),(277,4990044759106894469259077324824638),(281,67102983767830900373586054),(283,4612208486565724725284),(286,237713202851774116047855476780),(288,563013729055580196),(292,4132331908230449299472),(301,5192923329948073398537975766638742),(307,633901773564567414846898421929),(314,1139543212245295273),(317,32988905898004),(321,9445872508951536042172),(323,846777897163456660),(328,9076653869361651949718),(330,4686035998007800537143),(331,12147736630),(333,34088551759894),(337,9002984002601855197205),(338,572022030170824763),(339,12819292332),(343,855785096552431766),(347,572025880072405054),(356,47834259185671),(357,9408979020804250853545),(358,3320796782121629925382),(360,8456159284),(361,572025880072536158),(367,17114259637),(368,4686022498755535159343),(381,16912982196),(383,544758907138607916221928480809),(389,29140078370836),(390,140200551833772),(392,1040432131183337622),(393,100616858050726),(396,76774980719648480066453646),(405,4353823459647710224403),(421,31133160660864922755940356),(424,9335137996365948010660),(431,222660030251014),(442,224306412503116),(444,287234733948715482647170981924),(449,468425493705179204),(455,35062833733974057940328489),(457,2854839791214780929371402384978718050239291433),(471,38387453479846891496267846),(473,9076626847213796114495),(474,69826572378191),(478,77379554463060768196919446),(482,7674566190327542120583),(483,604182749366145644165545992325),(497,33853465129440271045066768),(502,123709689569425),(506,344406301565054563425887183043904632430612),(513,14757823148216879308818),(520,7383104138712711135507270292807700),(522,9335097462319832473769),(526,50583239688212),(529,40546241087151246373718810008516706477),(531,990910679573102740),(535,531458844581601302),(542,51682885550102),(545,1153060608667254972),(548,999917878962077846),(551,557130448407167381872397394055),(557,40545916528978666817126298683936415765),(558,1085493417432424617),(560,76473007717346079250292900),(561,76775645023141754001875113),(562,1044962118283944007),(564,30240126828564),(565,572007736318550042),(570,8191327264454791561351),(572,77380661434357070224146612),(580,436895898468458528),(607,74357830281905344559308966),(608,4649007398023202455628),(619,1108005919353659542),(631,250093207855152191854222655505),(635,76473782561664169179316385),(636,9335065929974743072916),(644,42540427859505032139101825391336529961),(647,213861857525859),(651,77076363633336894583283847),(653,38387896309805347112812591),(655,19275996696640531701782560541264691244),(657,3837377684775725727780),(659,21103888034748170514417466524844859433),(663,1062977070777794724),(666,314454301432251563378183651334),(668,35667407328750516205969490),(670,35667407319741115780227122),(671,77078356138423475257122964),(673,4169432591651031146543),(681,1071984270166769830),(683,125906229469331),(686,572019281996062807),(687,463926291520200745),(689,33854018585804027250196524),(715,34156176249234388490338350),(718,980486898678226526699266719785),(722,140200014872745),(732,73753035317191154129543332),(734,1135039063399170237),(738,37783101318059662709833774),(739,38387896309805347112812623),(751,77380144848956864486310063),(757,2250741493062791380996),(762,4575283472122811891761),(765,1153061707239063735),(775,77380144857964065217847501),(776,77380587593335931865112749),(779,17114587340),(787,274748717414916102),(849,9335097462319832662180),(850,5192928284428424274104244937982100),(856,74357940935341590908985522),(858,1153061708514443439),(864,9408979020803647176885),(868,382836208453361669),(870,5192928284428645720620215613956270),(872,9408812373322977894598),(874,35667149065308140458000406),(878,617055278336606225),(879,16617114660564635238629881849370001412),(884,69826371108926),(885,9335151509363249086651),(887,636378257737113081443870122134),(892,1153061708313116862),(893,113260906021007),(902,213856219611140),(903,9445881521098123042988),(904,216055242866692),(905,218254266122244),(906,68727664713781),(907,213858904293420),(908,222652312633348),(909,1328591578431897606),(910,224851335888900),(911,959366236768223379),(913,47832917008403),(914,77078245453459833969107104),(917,3252503),(919,12415565864),(920,3350807),(921,490949539155984452),(922,76776124638478873618284631),(923,77380661375799826956157078),(924,35667148993257142550298631),(926,3219749),(927,30225285519868054475153412),(928,77380661420849020725223623),(930,3350821),(932,3252519),(933,2535603286540910613948541442342918),(934,1153061708313116847),(935,3350823),(936,216057927548972),(937,1148555359436914863),(938,217707194990636),(939,213861052039244),(940,222105241501740),(941,224854020571180),(942,167679415926828),(943,216060075294796),(944,220458121805900),(948,819754093932625941),(949,1153061707239112815),(950,9445872477612233072813),(952,3252549),(953,3318085),(956,222657145061452),(957,14647120165776485146642),(958,217709342736460),(959,218259904036963),(960,224307217989731),(961,222108194734179),(962,3837377684775725506565),(963,468422194566078471),(964,4280135550448905371693),(965,3136266277794537988117),(966,8523251547150365327510),(967,62126970707985),(968,3984965149811403989012),(969,141303419248764),(970,4645206653715735568190285802274876),(972,141304359002208),(976,38386604780983119155372068),(977,3984965149812410720297),(980,3837377668281373466665),(981,287220224957064504802296365062),(982,1040457421158785193),(983,563017031214735420),(984,8560329705973257527462),(985,9335178533710396661980),(988,283758665985802284),(995,15302197353),(996,15436415081),(997,16107503721),(1003,7268503610982702424105),(1004,104465886945415),(1005,126455917649972),(1013,125356540239926),(1043,15436906601),(1044,141304224686176),(1045,132503634845865),(1046,16979255381),(1053,572013783833829458),(1054,51682885672982),(1055,4612208495363965493316),(1056,69825297276990),(1057,56631157776406),(1058,1071984270166614182),(1059,38387748713329811161399358),(1060,1153061708313116883),(1061,348491517758056674844917771386238482727081),(1062,51682885394454),(1063,9445881522748330311893),(1064,309520072839564499570345607236),(1065,9408852906269715611798),(1066,17114521813),(1067,69827377725500),(1068,9003042556540749717573),(1069,1237124),(1070,1035932930072174726),(1071,1013428675763421320),(1072,8892267488468502978696),(1073,4353927054535982620742),(1074,990910679573217461),(1075,8117134914162489327700),(1076,1148553160883421371),(1077,604184865318429938479120285828),(1078,1013428673481703560),(1079,9408979012007419617453),(1080,17114325164),(1081,9335137998565105508516),(1082,972878684649226336),(1083,1148519072331514006),(1084,4280113054992904642596),(1085,68727664771132),(1086,12415582248),(1087,135255031472338),(1088,572017632124526614),(1089,69823915515782242878865495),(1090,9445881522748867313852),(1091,9408979022453115945148),(1092,69827377872958),(1093,387322213545590788),(1094,30240126607365),(1095,1080945831702069300),(1096,3320765255823988736044),(1097,120960709206197),(1098,9408668240540568223894),(1099,9334881263145949929620),(1100,47834460618772),(1101,4280113054990756642821),(1102,101708449873960),(1103,105015844151461),(1104,9445872508950931939516),(1105,4280113056093489889316),(1106,633901772789241148365995319316),(1107,1013428677844189334),(1108,572022030170808375),(1109,9372085527155850346583),(1110,1139534415481462938),(1111,77380587521269540660576461),(1112,382843355278901268),(1113,1153061707440652496),(1114,572019281996005438),(1115,1153060608667254963),(1116,1148555906038276244),(1117,7932928714643804045462),(1118,12282159236),(1119,563003285440184340),(1120,69827377766453),(1121,68727664812085),(1122,522463190534496276),(1123,38085295888482371839295534),(1124,33854018585810625662386222),(1125,108308875313222),(1126,9445881522749001547998),(1127,55528894382085),(1128,2140029502323630850052),(1129,623995533130310267332200071364),(1130,139100905971886),(1131,636377652609971868687901425812),(1132,522450545815232548),(1133,309520072839564499570345345060),(1134,572010484829143110),(1135,9335097462319832735908),(1136,531458844581601318),(1137,35062833733974059618172948),(1138,3984965149814021595204),(1139,74357940746170613403664532),(1140,76473561133181838197891236),(1141,309517654655852341341196943413),(1142,572010484829167686),(1143,69827377856604),(1144,76473634987712128990462130),(1145,522468140014780469),(1146,53332018872373),(1147,15301517381),(1148,563000536661114948),(1149,62128917282848),(1150,633898146676441616215547707565),(1151,9445818464106941382829),(1152,140204578291884),(1153,55531511914578),(1154,414377898519330836),(1155,4612235521359776161861),(1156,74355948497810652302508182),(1157,76171218997790647896055956),(1158,81919790981188),(1159,9002857885867559002276),(1160,1040433780048076967),(1161,508960088904769544),(1162,554006529867948052),(1163,35667370430758767011749926),(1164,4612208495363965493268),(1165,508966138500735024),(1166,68725651431484),(1167,563000536661000252),(1168,508962288934977606),(1169,9002839869819446468756),(1170,887291047993581650),(1171,30829305680793252013326340),(1172,4280081520999218651204),(1173,53332622876704),(1174,574474000446755190730780319831),(1175,1148553160883396798),(1176,887272904441110610),(1177,633902378470275652120437309614),(1178,4353823453049633685526),(1179,8560320698775009263749),(1180,1148555360443424943),(1181,563017031214735452),(1182,1148555359906676919),(1183,563013731270230067),(1184,8389304373),(1185,8449599696438547349637),(1186,75566940623001156706558099),(1187,118211795779765),(1188,127005875298344),(1189,127004800630824),(1190,53332153114644),(1191,5839167529),(1192,7674566190327676371077),(1193,8892267485169968095374),(1194,46733271162933),(1195,68725181423666),(1196,1026884492889595986),(1197,122060220833975),(1198,563017031214342189),(1199,4169432591649823129647),(1200,554007631661555782),(1201,76171329507118304313360532),(1202,68010194893611054185111712),(1203,9002984003701568995476),(1204,1139531116745236676),(1205,9445881522747256512685),(1206,68725315903541),(1207,4353927054535982473286),(1208,4058752127208035762198),(1209,5192928284428276727193046584303764),(1210,71939646596753318401589398),(1211,572024230469492830),(1212,68725181661237),(1213,74357239914028594649227462),(1214,972895730301067411),(1215,140200082071718),(1216,125350030491668),(1217,60480052568102),(1218,114912320618564),(1219,9076694401758298259591),(1220,846777897162416149),(1221,5192920848324896149784143857320140),(1222,1008928926910283980),(1223,38387490413869084560539692),(1224,55617339782629798798172247),(1225,1153060604908216361),(1226,972878685790273671),(1227,73752444818694071368548485),(1228,67103426606785558249357454),(1229,77380144799411771631329440),(1230,9445746394417134698656),(1231,59380540940324),(1232,567488191759032366),(1233,4612194982366663966756),(1234,972894630654935133),(1235,508963937061052424),(1236,32989040254996),(1237,1040432681274720431),(1238,56631627538470),(1239,9408915964910768808070),(1240,75868618400834982125486167),(1241,121504558719036),(1242,40878264097695864795424173682114445350),(1243,69827377741886),(1244,468430992404308006),(1245,68725315903508),(1246,16913170549),(1247,9445872513900143747260),(1248,56630687973398),(1249,9076843046387410083975),(1250,68725181661204),(1251,972894631594852533),(1252,609139043659283615057878253734),(1253,1022420481855627428),(1254,108308875313160),(1255,1022418282630906004),(1256,56631157776466),(1257,468418346275381265),(1258,62129655119889),(1259,131956697530473),(1260,8523224525002509566087),(1261,4353927054535982506022),(1262,138551150108844),(1263,8449437547608159715461),(1264,5172633493308612027649046307143830),(1265,1107986125795221654),(1266,2109620689871750406034878000857092),(1267,55617339958271283173154839),(1268,828762940978290711),(1269,4353895502397200211990),(1270,1112516666678870180),(1271,74356280539203979342659716),(1272,9408668240540769550486),(1273,463926292795170823),(1274,1080961229026295973),(1275,1035927981732978822),(1276,9335065929974743187604),(1277,9076870068535266418886),(1278,73752444949314401467441285),(1279,131951059410985),(1280,77380661402831873436532908),(1281,4990047236500344243582329663406102),(1282,9445881516150925017260),(1283,8892371100950370640041),(1284,567488191758958631),(1285,1031441425877844102),(1286,311996555536158963939831808022),(1287,7859141737249454235781),(1288,33853944789819433645621292),(1289,139653278580841),(1290,77380144799411771899838671),(1291,9408924968811891458255),(1292,8117540287061850898564),(1293,15302295669),(1294,631425893449098665299034153170),(1295,138553766936681),(1296,454896551270432809),(1297,9003002017000365129797),(1298,5192928284428313629686194032533557),(1299,77380144799410672119685280),(1300,4612172464368527310884),(1301,3136320334185749331972),(1302,508963939007627272),(1303,508960089911697440),(1304,465521072037195040879723323460),(1305,31131979875570177766735876),(1306,105016045502636),(1307,752191854459879465),(1308,4685981958111746252841),(1309,572022030372397118),(1310,1837530776884428881),(1311,4169459613798752714829),(1312,9261373529272213880982),(1313,1315885541293744237812440688916409333166964759),(1314,53332018855968),(1315,37480722248671019093557292),(1316,8295797713178085907367099583741958),(1317,522470889196527684),(1318,69825498669088),(1319,1153061709319692478),(1320,9445881522747390746814),(1321,531470389923471382),(1322,495453140528414790),(1323,9445872497403442348204),(1324,7674777876553801015436),(1325,13221855373),(1326,3837386691973973729321),(1327,35667149065325183895003177),(1328,77380661434362020106969276),(1329,69822679752751),(1330,633902378470253120927019229237),(1331,1067415241476603984),(1332,4685981960860727042128),(1333,567488191557648428),(1334,567488191758975020),(1335,563017031416119393),(1336,609128766018704253260907282575),(1337,972895730905170070),(1338,563013731270230075),(1339,68727262117947),(1340,9408965508355497582782),(1341,572024230804594735),(1342,5192893616968061177324143782051902),(1343,37480832969667857997201452),(1344,9408979020803646873781),(1345,7423676388583081296061343298338862),(1346,35062833733974056664997893),(1347,9408979023553701462238),(1348,1153061709319749815),(1349,9408979020803647135934),(1350,1085491219885859022),(1351,30239858483222),(1352,4353679326866038972454),(1353,563013731270139949),(1354,563007134804648013),(1355,563007134804615245),(1356,14967038078),(1357,4353900032388126400519),(1358,9408974517205159870566),(1359,4280131070491999150116),(1360,1026939476591943827),(1361,4353900032388126990415),(1362,1153039710563565622),(1363,1135029716073300092),(1364,860252403705200678),(1365,132506252427473),(1366,77380661380308928101482672),(1367,4280131071041889673284),(1368,141304223744096),(1369,1783495277937410080),(1370,1148557009174118454),(1371,968378385771675814),(1372,42540427859497475283016244316735316036),(1373,141295700902000),(1374,468427692124217361),(1375,38387748641262869798314016),(1376,563007134804353069),(1377,302093037177446991626880040997),(1378,4612172464368527114300),(1379,7969952809929598738592),(1380,309520072507491574996653285412),(1381,468396903785209861),(1382,77078319285472674971369662),(1383,1031444175731146949),(1384,972895727079120967),(1385,60480052568151),(1386,463926291654434857),(1387,468429892288651341),(1388,77380144857966262831390865),(1389,572022031244574779),(1390,9408979023553701355727),(1391,1148557009375387829),(1392,77380144848943668064821359),(1393,9076653868811559428119),(1394,68725181653069),(1395,33853944789827131569438764),(1396,3837386689776091324457),(1397,563013731270484028),(1398,35062686146509020651134981),(1399,8892375605650314944687),(1400,495453140528414807),(1401,9408947493957323702462),(1402,36876591371247083512586293),(1403,633902378470248625024578281678),(1404,563013731203326020),(1405,9408695262138332397718),(1406,950323299224297540),(1407,73752887684684622807072900),(1408,47834460635158),(1409,9445872508951535780027),(1410,108311090102342),(1411,633902378211985201893505482950),(1412,1824027674583752780),(1413,1783495277937418316),(1414,14967038156),(1415,1148536114828992690),(1416,4612194982366664065072),(1417,77078245480477032680317118),(1418,1080987069898653895),(1419,53332622442513),(1420,9076798001593969074199),(1421,6789217039383924539477),(1422,37783101295547713162223684),(1423,563013732344234075),(1424,633902378359595187678180262094),(1425,391858251249369095),(1426,83017289097254),(1427,8523395679932774531204),(1428,4949472500775113716776848105455748),(1429,9445881522748665798861),(1430,8892267488468502978700),(1431,626467786025566774630070681732),(1432,6493974569610130817159),(1433,563007134804754509),(1434,463922444504588329),(1435,4706088535477877643381044008779910),(1436,4353895502396998729735),(1437,4353900032388126875727),(1438,1026943871617933408),(1439,14462814868921438027822),(1440,9445881521099398504652),(1441,7674638256168252850309),(1442,1148538315999994054),(1443,42374132388109497791028127430919815206),(1444,131407076188294),(1445,131407277514886),(1446,123709890928846),(1447,14315177864286972772396),(1448,19608222523852640706446539721904635908),(1449,9445881522748464226476),(1450,9445872513900143747292),(1451,4612194982366664106044),(1452,468429892288561160),(1453,4990042280206309504228330138943636),(1454,609136020865042665328319053961),(1455,8892375604549394137252),(1456,74356907728502485467431047),(1457,9076798002144061571255),(1458,90715413995573),(1459,62128917299232),(1460,1966185),(1461,609136020532996765652402487430),(1462,468430991934488644),(1463,972878685320413319),(1464,51682885648406),(1465,1884265),(1466,9003002020299101733012),(1467,572022030170832955),(1468,7859159753297432559764),(1469,1148553159809392751),(1470,73753367372096930460377261),(1471,56826302738915410263638101),(1472,62128917299292),(1473,9003096605238333579428),(1474,572025878461734974),(1475,9076770979996407218326),(1476,4686022498755535421519),(1477,37480832969667857997201445),(1478,7969961830873688367239),(1479,55531511914516),(1480,522469789684899860),(1481,9003051542850559189124),(1482,68725181661252),(1483,34088551882774),(1484,75566940623003906559590578),(1485,1139534415213011077),(1486,574473998380395573308752715798),(1487,1153045214564942040),(1488,972878686864015496),(1489,21103847341169899244127726452871413766),(1490,47834460618805),(1491,1013430876733325493),(1492,81922005327925),(1493,633901773896676373164203933905),(1494,9445881521099398504670),(1495,9445881514501254799550),(1496,9445881516150522241214),(1497,75323526398020),(1498,65287897892914877436575812),(1499,8523368657784919343254),(1500,77380661434357069821485239),(1501,508960088904769543),(1502,9076770979996205965462),(1503,828755250236260497),(1504,9002984002601856114836),(1505,8302007727800557535380),(1506,9076798002144061571207),(1507,562982942461566996),(1508,4645206653715735392532303786188850),(1509,9002997515050206584980),(1510,1130525566757953671),(1511,572025879736934462),(1512,77380661308244735987212496),(1513,77380144857966262831538351),(1514,4279914870218672152617),(1515,9408852908469007302810),(1516,1153061706366836926),(1517,9076798003793396162695),(1518,999887088542466111),(1519,1062977070777794597),(1520,609136020754362200886062203014),(1521,9076798003793396162710),(1522,1148518522240155798),(1523,9445881522748867182783),(1524,7932955736241568268438),(1525,1148557009375502556),(1527,1148557009039925461),(1528,8523224525002509721750),(1529,959367887847833764),(1530,972885833756622981),(1531,51682885648454),(1532,1031424932129874068),(1533,454893802491289620),(1534,84024698282161779601981458),(1535,423386197419933718),(1536,468400752277372935),(1537,8523251547150365376678),(1538,32988906012692),(1539,9408911461862038323398),(1540,1148538315932745878),(1541,38386715538020300621275180),(1543,125906363785349),(1544,1040457421293019305),(1545,1842018980395655174),(1546,563003285440069692),(1547,119859586490514),(1548,16108011625),(1549,77380587633871626241040558),(1550,127008694263992),(1551,104465886945446),(1552,67103426629303556386209934),(1553,563017029805056045),(1554,62129185644621),(1555,9335137996365679403184),(1556,1013431976379072695),(1557,468430989786751023),(1558,563000534513369133),(1559,131957436235919),(1560,14429642806),(1561,47832447107091),(1562,1148541614467629239),(1563,9076766459352336187558),(1564,1044934630695026821),(1565,69827377872990),(1566,1139534415213011125),(1567,9002961468658854166676),(1568,9335097462319832539309),(1569,1148557009375518910),(1571,490949539357368390),(1572,121502545199184),(1574,9261373532570748764310),(1575,631423777755100336306609701014),(1576,815244451354149009),(1577,1148557009375518901),(1578,4058752127206894788649),(1579,70126220951341721758015622),(1580,995359295028215861),(1581,463901001410486280),(1582,9261364524271848161428),(1583,7674633757517434462344),(1585,572024229798355023),(1586,30239925518358),(1587,34088551882790),(1588,116561924366501),(1589,563017029335531597),(1590,9445818456959444779153),(1591,46732935602212),(1592,287233524986002377121798103078),(1593,463926290647785513),(1594,454889953395261476),(1595,572008833883758630),(1596,9408979023553500029150),(1598,279801652587444636142385905670),(1599,121510263562405),(1600,531458295094239270),(1601,1130507972356915350),(1602,72846304058985436350439593),(1603,38085258954455229361668140),(1604,40545916528959928835857149559910826054),(1605,77078356151936474907336882),(1606,9445872508950931742893),(1607,54432000286740),(1608,9408924972111030116527),(1609,116560313360519),(1610,4649011904371877331020),(1611,121502545084448),(1612,7969714098256210960517),(1613,70126220505421030774784055),(1614,116562259910788),(1615,1022421581367271574),(1616,13503584176538181550119),(1617,124807321936041),(1618,131953475788852),(1619,7969961814929628725395),(1620,8389402641),(1621,17047142519),(1622,16107995241),(1623,131951059804241),(1624,14362787959),(1626,70126147164368727669645445),(1627,563003286044188752),(1628,9408852905719624155286),(1629,508963937866604583),(1630,572019281391935567),(1631,1139534415213011140),(1632,2515298598550983041090666382344268),(1633,67103352950438941372235908),(1634,69826371084375),(1635,38386900045993434027507756),(1636,1153061709319749686),(1637,9076653868810755031091),(1638,1022438075987951764),(1639,53332622811168),(1640,9335137999113049120900),(1641,486444288650321940),(1643,8191286718314249896081),(1644,508967238012510256),(1645,463926292795285545),(1646,35667370430758766541848598),(1647,35667370430758766541873174),(1648,999917878961954963),(1649,454892702778335252),(1650,17047535735),(1651,2353007120167293719528285115924486),(1652,8301967182756507205777),(1653,69824827506767),(1654,12685050031),(1655,222105442885678),(1656,292188005152419547238671499268),(1657,1783478785128718412),(1658,522450546083667988),(1660,4685692235692474026296764409765910),(1661,8117526774614708363397),(1662,4990062091780815668180820811907206),(1663,1071983720276615337),(1665,72846303851795110653861975),(1666,68723168157716),(1667,14315123807345938309124),(1668,139103053717710),(1669,463904850171043881),(1670,103915929829531),(1671,4279914870218671955973),(1672,27204041026120537960800260),(1673,108308070047764),(1674,531476438915145747),(1675,1071984270166507591),(1676,4686004449718382747689),(1677,36876591452319023966339091),(1680,963883583311110295),(1683,3763586205431351590988),(1685,38387748713329811161538622),(1687,4280113054993776877613),(1689,123709488275639),(1690,179771359150084),(1691,17531343052985563626119172),(1692,563013732344225877),(1693,531476438915268659),(1695,201764276387884),(1696,126457663250599),(1697,572025879938302012),(1698,572019281593294880),(1700,572019281593335895),(1702,972894627433259077),(1703,6789217039383924580437),(1706,8302025743299115614368),(1708,35062686146509022597586976),(1709,36876591452319023630835731),(1710,3837206520499544596488),(1711,62128917225504),(1712,143617668984422448746939432964),(1713,563013732344258651),(1714,563013732343963701),(1716,27203708975711765798461486),(1718,508967238012370989),(1719,468429891953074246),(1720,53331683287072),(1721,62128917159968),(1722,37783433390990833404936269),(1723,57180980633668),(1724,108308875436111),(1725,67102983902946036691419280),(1727,563017029469773901),(1729,135256373731543),(1730,35061062616829162982375430),(1731,8117540287059636330629),(1732,995365344221339735),(1734,572013783833829438),(1735,4538430527368699109414),(1736,418867754385711137),(1737,4169432579004298559535),(1738,14647106637931078631428),(1739,4353900032388126728239),(1740,292179843464115450011937980420),(1741,50583239294981),(1743,9335115478367811158180),(1744,14647097629632178044934),(1747,468412297619251205),(1749,14499388562457818710020),(1750,15089828495700107870212),(1752,4686036009552672604239),(1753,55531042127892),(1760,7423673909982550660257605707481134),(1761,5132053815797784654234915712122974),(1762,563013732343971899),(1769,53332018872340),(1771,1153061709319823535),(1772,1819484489450373164),(1773,74357498236005667501957255),(1779,468400752277233669),(1781,1837538475210555468),(1783,4021858607171692167176),(1784,1783487578738401321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ae25f6c4c51759 0xffc4e84a239446 0x20ac2ef81e89573 0x16a432486ab082a) (w 0x2b4c3fe45df8b12 0x194c50783389057 0x2e9c06682c109f2 0x99a606c4a508b2)) (q (w 0x3344b942678bbe 0x34322efc4a508b2 0x221c2038bd7174e 0x28d24b9c66d094a) (w 0xeec5ec8849174e 0x2f5e267845909fe 0x17940d583530ab1 0x2eac22c88b28357))) (q (q (w 0xd4e252866d0d4e 0x24ca5d5c6450859 0x221c4b58a3519da 0x29fa499c4a50cda) (w 0x28844cf831f1a5e 0x14342ba815f0abe 0x312e6468a56988b 0x2d4a630c18f18e1)) (q (w 0x16442df88850c22 0x267c569858b0fc6 0x264c32e853718c2 0x1f0c3fd815f04ee) (w 0x162c5a087fc8b17 0x162e59586a70cda 0x1f4c66d8c530ff9 0x1f8c30b8a808c23)))) (q (q (q (w 0x1fec3e987c30c22 0x1b322c5c58b1656 0x185c36086b50942 0x274414c88408c23) (w 0xdd235ac9b91086 0x11ac27683d5079e 0x1c4c55981270262 0x26a413e80170e3a)) (q (w 0x197412e80411a2a 0x1e8440146c18cf6 0x9743e1815f1442 0xffc2e58c448d9b) (w 0x19744e88ad30c66 0x1acc40184b71327 0x29fa540c7c30bde 0x4a41758cd308d6))) (q (q (w 0x13c41ea83cf025e 0xb8c12d847b09da 0x1ff43f180e50a4e 0x1f0c2f7866d0d66) (w 0x2a0440184b70cf6 0xdd40f88c4484b7 0x264c1c483270976 0x207c04e855f13e6)) (q (w 0x342441288ab0746 0x96c3e28b3d0726 0x162c2f786b30d9a 0x2763fd865d04ee) (w 0x2cb430a83a1003d 0x53c127807d03e3 0x13cc27783cd0f6e 0xc9c02d801c84b7))))) (q (q (q (q (w 0xd143be871302c2 0x4cc0988481067a 0x762768c890922 0x1f400e83cd03e1) (w 0x5240a587b7049e 0x323452b85d904b6 0x7a099c0cd0cda 0x60a0f8c1e3049e)) (q (w 0x9ac0f7820712a2 0x16c456c425b83d2 0x1edc03f81f104b6 0xf341ee81490bae) (w 0x12a427684f106fa 0x1ff4099847b0942 0x34543e986b3019a 0x1f0c2bb8cdb0cf6))) (q (q (w 0x2742c58803096e 0xe4e1ee87b68267 0x1b40a4814f09e6 0xe8633680cd0fc6) (w 0x200c25b81330fa6 0x2763fc858b013a 0x1b2099c3d51ae1 0x71a036c0cd029e)) (q (w 0x16c29283710bea 0xc7c3c3871902c2 0x2743fd44ef8ef2 0x1a9c5d687fc813b) (w 0xb8c2c883788a4b 0x57c33686cf109e 0x1a9c30843798d4e 0x1fc00f455f9656)))) (q (q (q (w 0x2a7c0dc89828b17 0x19ec55f45f58cb2 0x20b435988668c23 0x1bda366c5150bde) (w 0x55c18084610c86 0x974292827d1a16 0x16a444282e30cba 0x2eb4512841f0cda)) (q (w 0x12bc66484af0d4e 0x1f8c57487fc88c3 0x1184102837d1772 0x12842d4866d110a) (w 0x1f4c36688030952 0x1b362af880288c3 0x1186366858108c1 0x41468a83031745))) (q (q (w 0x2b8c42146cd84ba 0x1b343f187fd1372 0x19b413b865d040a 0xb8c32085a9116e) (w 0x1a5c37383010506 0x118425b867b16aa 0x18541f48ace8f8b 0x1edc066824f085a)) (q (w 0x93c1c948ab8296 0x22ac27983cd0c2a 0x16fc3e287d31896 0x192c34b86a90dc6) (w 0x16a433d866d16aa 0x14d2354c461096e 0x1b3413e810516ee 0x7a366c25d1a2a)))))) (q (q (q (q (q (w 0x5023e2c08f0416 0x95417c8a3505b2 0x1b343f180e50f8a 0x1b8a0a0c27705c6) (w 0x2c0c34b81e915c2 0x1fc0f88141137e 0x19741be814b0f6e 0x128425b85a90cf6)) (q (w 0x7a20a0c1490952 0x2c0c324864d0846 0x1fc0f888d5137e 0x1f4c1be814b0f6e) (w 0x13b40a483cd0282 0x11ec25084a909e2 0x12dc2d4866d0d52 0x2743e1858108c2))) (q (q (w 0x50612781e8813b 0x17da04ec09d0ff1 0x1fea211c5bf07b6 0x1f0c3e982e3071e) (w 0x118650d89d70b22 0x1f4c17185090ff5 0x1184365864b0f86 0x1ff2230c9d70cda)) (q (w 0x16fc2f185f90bea 0x17d6257874c8a13 0x2d9c06683db0039 0x2d4c3f185f51a2a) (w 0x200c42785910a12 0x295c3ff867b0cda 0x345400e45098ff6 0x3341d083db0d53)))) (q (q (q (w 0x1ffc33d866d1a8a 0x1f0c28484b70ff6 0x27423089d705ee 0x288412e8cc88743) (w 0x12dc3fd87d31006 0x2d42230c2e3095e 0x974130884d0172 0x57c510827b0c66)) (q (w 0x2d42284c7fb0fa6 0x18cc130884d0032 0x1ea40af8a2104f6 0x118428447a98d9a) (w 0x1d32230c2e30cf6 0x200a2f3c5e70c2e 0xdf446a85e71a92 0x12a43e184610ffe))) (q (q (w 0x275c1d0847b0942 0x116c45243a1813a 0xf6c41b445b8cda 0x1ce4059871c88c3) (w 0x2a141c0862f06ea 0x57c66987a30a42 0x13d425884b50cf6 0xe3c669812f09e2)) (q (w 0x29643db438f8cb2 0x13b40a4814b079a 0x53c047473989e2 0xf341f087b700fe) (w 0x191c466474d89ea 0x17dc06685bf051e 0x1ce4257874d09d2 0x80c1be838f0fa6))))) (q (q (q (q (w 0x824107847b0942 0x1b3c2c8839d0b76 0x1ffc40186a7110a 0x1f0c4eb866d0ff6) (w 0x1f4c0668a228b77 0x1b3c2c8864b08b6 0x1fec32c866d0886 0x1f0c2dd87ff1b12)) (q (w 0xe8604e89d70742 0x224222dc09d0ffd 0x86412182f9058a 0x13d42fb85ff0922) (w 0x1c7451e42f98afa 0x26a408280b90166 0x1f8c2ddc67b04ba 0x12c425a82e305f2))) (q (q (w 0xbe625786a70e1e 0x1c3e62a843919b9 0x1c3a17cc2f90fa5 0x17d43fe85bf031e) (w 0xbd466481e91bae 0x25ac427859105f2 0x200c257857d0cf6 0xbe63e1845b16ce)) (q (w 0x12c427a82e30b75 0x179c46a45bb89e2 0x16ec2fac7d306fa 0x200c27884af1992) (w 0xbe423d84a10952 0x10ea17cc7c308b6 0x18cc42687ab007e 0x17fc13f830b0432)))) (q (q (q (w 0x13ae27581310bee 0x185c5f384230df1 0x19b442785910b6a 0x962211c8030afa) (w 0x1a2c3fe45bb83fe 0xeec18088cd1a16 0x33242dd87c517b2 0x52c3db861700fe)) (q (w 0x27413b8ced06fa 0x17d425484a10292 0x108c40184a90942 0x1f0c22d82f90742) (w 0x9640a7801e85f3 0xdf43db85e700fe 0x13d41e687ff07c2 0x7c1878bd887c3))) (q (q (w 0x1edc12c81e900fe 0x5241be814b0bce 0x16d42db809d07c2 0x128423d83a1110a) (w 0xbe433686a70d9e 0x18b45c442f99006 0x1204185827f148e 0x12dc248813109d6)) (q (w 0x19ec359865d1a92 0x15f46a282e30a2a 0xe8417c87c30ffe 0x19142ac430f813a) (w 0xc6c524842d030a 0x1c4c288805b06e2 0xd0c1a285bf0ffa 0x33043be83750676))))))) (q (q (q (q (q (q (w 0x124424083b51912 0x33428a84ed08f6 0x1ff21f0c4b71a2a 0x9a415e83431356) (w 0xf8423d87e31912 0x235406683db1a92 0x19b4359830f0fa6 0x1ffc2be84b70cf6)) (q (w 0xe8417c809d0f86 0x25dc315883a861f 0x1ec13c87a08847 0x197433d84b70d9a) (w 0x1f4c1ed83e080f7 0x1ff44d887e300f6 0x1a5c355897703d2 0x1acc22186cf0b6e))) (q (q (w 0x15f425b867b0cda 0xc3c3e187ff1b12 0x1ee1d0809d05f2 0x1fe217cc5c119bd) (w 0x264c293407b80f6 0xc3e33d84b70d82 0x24446b810f084d 0x2cb403e820714b6)) (q (w 0x33417b88d5049e 0x6bc2a9424f829e 0x1fc03e807906b2 0x18242d785b1003e) (w 0x1b9a00fc6010c0e 0x370c34b85cf060a 0x1ff4127801f0da6 0x53c03687e319b6)))) (q (q (q (w 0xf743db830f0fa6 0x11ec3e1866d0862 0x1de43d283cd09e2 0x12dc66784f30c22) (w 0x2aec33d87fb149a 0x138c03d86b30bde 0x267c3148a82861f 0x76c0ad81fb1a5e)) (q (w 0xa9409b841105e6 0x1d8c3cd87a5061e 0x13c427986110ef2 0x2aec25b8a4d199e) (w 0x15dc32c86b30bde 0x138c03d87fb0f86 0x312400e41378cf6 0x24c12a8182803b))) (q (q (w 0xa3c08782070062 0x1934432842d0516 0x19b412786d30c96 0x184594415b819a) (w 0x954048808f1686 0xdf403f81f104b6 0x56c25084a90d8e 0x1ff400e83cd003e)) (q (w 0x5243fd843119b6 0x1b43f18d15019a 0x12dc336814b0f6e 0x7635985ef1576) (w 0x2aec25b85090f52 0x15dc32c86b30bde 0x4dc33d87fb0f86 0x1f4a00fc4e300f6))))) (q (q (q (q (w 0x1de43cd8411003a 0x1acc2f783d5079e 0x4a4276846b0ff6 0x4dc00f8135025e) (w 0x1acc2f78abb096e 0x1ec3fd87c30aee 0x1ffa00ec67b09c6 0x1b600e801f96ce)) (q (w 0x9ea09bc01d0ffd 0xa5a0adc1350262 0x142436b80cd0d52 0x13b423d81350e12) (w 0x138c03d867b0cda 0x1b400e89d70f86 0x1b63fd813707b6 0x2cc05c81050e25))) (q (q (w 0x4de33d8bfb04ba 0x33bc2cb825f1441 0xf6c2fe85f7047e 0x4dc3848ab50b7e) (w 0x12bc271877d0ef2 0x12dc55d84b1096a 0x16446e041378d66 0x235411086d3047e)) (q (w 0x11ec35387fd0ea6 0x2bb41a5422189ea 0x63c2a28a491866 0x196433d850d13e6) (w 0x93c1ed8220849f 0xdd43bc82970f4a 0x35cc09b87090fa6 0x12d425784e30cda)))) (q (q (q (w 0x1acc25b8abb0962 0x4dc2ca838e8443 0x139c35984b71576 0x4de271807b0442) (w 0x2c5410389f5011d 0x6bc4228553051e 0xdf403f85e10016 0x33433684a10952)) (q (w 0x1a9c3a988d505be 0x13bc1808722811f 0x66c2df87a50dfa 0x23c36985910bee) (w 0x1ff4345875311aa 0x19b43598cdb0b1e 0x1f4c3db82970d4e 0x52c27481370e12))) (q (q (w 0x1f0c32c82210292 0x12d4257801d13ae 0x1b425b8abb0962 0x1fec271807b0d66) (w 0x1b668a8dac803b 0x1c74036884d0081 0x13b2036c67b1a2a 0x13ca047c3d90922)) (q (w 0x1f40f841378c22 0x81e200844083e3 0x33bc3898d0f1b09 0x62c01e86330802) (w 0x19744dc89d11086 0x370c2df86128443 0x160c288820503fa 0x8843fe41fd8b52)))))) (q (q (q (q (q (w 0x19ec33687d303fa 0x17bc55d84b7003a 0x7f6271807b0d66 0x34c102c2bd055d) (w 0x210421e87e30602 0x27441a18185031e 0x93e55d84b71372 0x173c0e182991101)) (q (w 0x326c036830500b6 0x2bbc46a425b896e 0x5fc12d87e31726 0x160c2888b8302ae) (w 0x1e7c0fe824f0ffa 0x1d7c3be83750ef2 0x16a43e1866d149a 0x13c423d8137003a))) (q (q (w 0x2aec25b84f3079a 0x138c03d86b30bde 0x1b8c11185ce83fb 0xa5e315884104b7) (w 0x244c1b4805b0659 0x76c52342f387b6 0xbcc1a1819b0ba6 0x1d5c3af876f0f3e)) (q (w 0x2aec187c3db1982 0x1acc4168515096e 0x7f400f84b50962 0x1f0c00e84e300f6) (w 0x12dc6b98aba803f 0x1ec359801f199e 0x7e3e1858109c6 0x14cc29785110b19)))) (q (q (q (w 0x71c18d859102ae 0x91402e89d30bfe 0x6f42a2819a83fb 0xe2438885ff0f3e) (w 0x244c1b4805b00ae 0x12dc31784010866 0x268413e434b896a 0xa7c15081870376)) (q (w 0x4f21c7c65d04ba 0x1874167827d0182 0x98c6408545053a 0x1e9c3938df10336) (w 0x354524870d0e26 0x1e9414b40c18bfe 0x93c644833d0ef2 0x124413f87d3019a))) (q (q (w 0x13b423d81350262 0xffc30f86331576 0x93c11087d2827b 0x1de43be87a5052e) (w 0xffc09e83d5079e 0x44209ecabb0cf6 0x1b406687e3057a 0x15402d83750fa6)) (q (w 0xdc4240849102b6 0x326a0adc14909da 0x61449687e30532 0xc6c0ad83650386) (w 0x14445c1852b02ae 0x10fc3fe80d30b06 0x4f46758bf713a2 0x16a43ff8abb0cf6))))) (q (q (q (q (w 0x1ec33686b30ffe 0x1f0c00f801d09c6 0x15c386876e827b 0x244c179840100b6) (w 0x1204187833d0876 0xf6c276867b011e 0x4f42f787090dae 0x138c03d882d0d66)) (q (w 0x4f63e1801d0a2a 0x63c2ff81bf0181 0x16c02b838b0712 0x1c9448983690fc6) (w 0x200c29b83431382 0x614524415b8bde 0x16fc3d38559156a 0x2aec1c485f70336))) (q (q (w 0x7a20cdc68b0d66 0x16442db85f716f6 0x6fe35387530d16 0xdf400585e119f9) (w 0x1f4c46a86d30942 0x1a2c3368293071e 0x88640186a70ea6 0x24c369820b03d1)) (q (w 0xfcc11d84a10246 0x17840a285fd06fa 0x2ad407283150b7e 0x28b402a82210fc6) (w 0xcec21c83450336 0x17bc0fe87b706fe 0x6fc3a985110cda 0x1a9c1a5815b0ffa)))) (q (q (q (w 0x139c28a84b1061e 0x19ec0a487c3096a 0x12dc55d8803105a 0x13a4271807b0d66) (w 0x7409e84af003e 0x6f40608ab48247 0x14cc2ff854902ae 0xe2c1c4819b0a56)) (q (w 0x110402d80570636 0x6fc091891306d2 0x19b40ad87fd0a22 0x1a9c27384af0292) (w 0x12c4187834b1006 0x20b400e8515096a 0x1ec35984b71576 0x4f400f84e909c6))) (q (q (w 0x1f0a00ec67b0f86 0x7600e801f8b02 0xd0c31781390879 0x1204278407b93a2) (w 0xaf447340c18962 0xffc4638af08247 0x26e44e881930c5e 0x56e09a8d90827b)) (q (w 0x66e5b383db09da 0x3620dec0b91135 0x2134396843b007e 0x9fc3b0863304c2) (w 0x23c09a81310902 0x333c0368374811f 0x13c424084f3079e 0x3640de87fa81b3)))))))) (q (q (q (q (q (q (q (w 0xb0444b40d98cba 0x1b3c51a84788417 0x1a9c13b866d12d6 0x2cac30b85248443) (w 0xf541e7813d049f 0x17bc110847b09da 0x1f4a09ec8030dfe 0x4f609e88030abe)) (q (w 0x4f609e86ff1005 0x1edc42d80cd177d 0x8860db872f0fa6 0x3641ba806d001e) (w 0x4dc00e83dd149a 0x4de09e84f3199e 0x34540de85eb0d81 0x974020865d0cf6))) (q (q (w 0x1ff42c38c9b060a 0x4f435a801d0ff6 0x161c61c82208083 0x79c3fe814b1222) (w 0x33444b86b503c6 0x740db872f0fa6 0x10609b813d0082 0x210c01e84010e35)) (q (w 0x1ff44dc89d100f6 0x19ec40187e30596 0x4de020801d036e 0x2744421818513cd) (w 0x1f8c68187fd1372 0x4dc09ec1b710fa 0x82a020c041003a 0x317c06c87dd111e)))) (q (q (q (w 0xf743dd806b029e 0x10400e882d16ce 0x22da06cc4f3079a 0x2fc40498709041e) (w 0x3940a78251062a 0x20bc0d28313183e 0x3043be874900f6 0x1fbc3dd82bf00d6)) (q (w 0x19ec5b383cf07ba 0x10400e81b709c6 0x11ec27983cd199e 0x33c2060c0d909e2) (w 0x322406980d9867a 0x11ec0668c51001e 0x66c27687d30442 0x1fec3ff87b707b6))) (q (q (w 0x74336867b0296 0x34ea007c0c10082 0x23e047827f067a 0x4c409a80cd0fa6) (w 0x39403584ed0222 0x1f8c3db865907b6 0x52c3fd87ff10fa 0x3c0a481b70cf6)) (q (w 0x3e0608041003a 0x2e41fa830519dd 0x219c3e9865d0d82 0x9d43bc837500da) (w 0x19ec41686b30b52 0xf3c5b38ccf0a2a 0x13c4240847b09e6 0x2d9c33687ff0083))))) (q (q (q (q (w 0x17b2036c00f003a 0x1ac4a98c5f00fe 0x302a060c613029e 0x1b043748cc505d6) (w 0x18643098abb0b7e 0x13b41e683d5079e 0x1edc3e9825702b6 0x17bc2c485a904ea)) (q (w 0x52c007801d0d66 0x194c67d413780da 0x88423d8335141e 0x66c276872f0fa6) (w 0x52c09b87ff07b6 0x3c00e81b700da 0x219c44187fc80db 0x1d3c03d85150fc6))) (q (q (w 0xf3c23d848106ea 0x1acc27984f1199e 0x17bc0db867b105a 0x4642108866826f) (w 0x394035813d177e 0x52c43e87e30f6e 0x1acc2f781370292 0x145400e81b7105a)) (q (w 0x20da09bc06d001e 0x304462b84150a2e 0x20bc28885851106 0xafc1ba874f00f6) (w 0x2d9c1e784810fde 0x10c427984f1199e 0x23a03dc1b70cf6 0x4d4098867b0cba)))) (q (q (q (w 0x2fe2047c3db09da 0x23c3f187d3019a 0x7409b807b0ffe 0x20ca007c06d001e) (w 0x1fca036c7f3032e 0x19643fd407b825a 0x30612b80c0811f 0x3652096c0d316e1)) (q (w 0xe4389413581aa 0x26a405989e5026f 0xa8414f821b1342 0x19ec0998cf3026a) (w 0x97425884b5096e 0x4f63ff83db037a 0x1fec0db872f011e 0x231a0cdc00f003a))) (q (q (w 0x2b4c28681931ab2 0x17bc37f824f135a 0x1fec401819b034b 0x3c25884b5096e) (w 0x12d40d2419b811e 0x3c25b88030962 0x23c00787fb027a 0xc6c5d586fc811f)) (q (w 0x13d41b485bf08f6 0x1ff41ed834315a6 0x14fc3a983170ffe 0x200c06688970d4e) (w 0x66c04787d30ff6 0x12dc257801d0cda 0x87c59f408f801e 0x4f656989ad0ebe)))))) (q (q (q (q (q (w 0x299451a841f08b9 0x2aec4018479110a 0x19b441686b310ce 0x9dc28a84b7003a) (w 0x3c0cdc5a90bde 0x5419641a5811e 0xa820dec36f06d2 0x6f421c83431942)) (q (w 0x1d7c3b8879f1982 0x12c425a84b719e6 0x13d424881e787b6 0x20b435987ff07b6) (w 0x23c12e81a50a2a 0x2020d2c67b001e 0xcd4006835710b6 0x191c46b87531272))) (q (q (w 0x1a9c14686a5112e 0x200c0bb80cd0aae 0x6dc336872f0fa6 0x10c404781a50103) (w 0x3c25b84af003a 0x69637f8cc8811f 0x252c415420b895e 0xc5449e8c1f0b7e)) (q (w 0x6dc35387fb0fc6 0x12dc257801d1006 0x886047820f801e 0x93e0de877119e5) (w 0x282a165c369070e 0x1f646518533128a 0xc5434781730b6e 0x1a9c33687ef0b4a)))) (q (q (q (w 0x16fc0998cc0859f 0x1614345854f05e7 0x145435987ed0a22 0xbcc49e430f87b6) (w 0xb2c19d8343061e 0x12d441686b309ea 0xf6c35385150962 0x3c25781a5059e)) (q (w 0x69600e808f0442 0x1ef2165c2cb09e9 0xb2c1e683dd0182 0x16a4642806d0686) (w 0xafc28a882d0b12 0x10c425b87f301ca 0xcec1a1807a80db 0x1b423082ca80f7))) (q (q (w 0x12dc03d8515105a 0x740478221034a 0x35bc09e406d801e 0x2eb43fe87fb0686) (w 0x12dc25785ef0dfe 0x1b427484b1096a 0x81a03dc6a7001e 0xc7c6798713026a)) (q (w 0xd0c0ca8369064e 0x16fc51f875e811f 0xc040cc86fd0e8e 0xd14150829f0436) (w 0xa82060c4af0872 0x1d2409a8003026e 0xdbc193831f19e6 0x1ff434580c106d2))))) (q (q (q (q (w 0x12d40db87ff011e 0x7433d86a70962 0x974007806d09d2 0x1ff203dc7fb00f6) (w 0x33404788970ea6 0x19ec39787fb0fa6 0x1a9c27484af036e 0x74007806d00f6)) (q (w 0x1c44200832a80f7 0x21c02fc05f0e42 0x1ffc0f383890bfe 0xda41b780150336) (w 0x20b43598343032a 0x13a400e81b70cf6 0x1ec28a800f00da 0x10e4501408784ba))) (q (q (w 0x6fc295408f8676 0x1ffc04783690636 0x14442c281c90d16 0x19ec33680870ffa) (w 0x1b427484af003a 0x21e12e807b001e 0xda41b7801500bd 0x20202fc343032a)) (q (w 0x74218807b010e 0x200c00784b7095e 0x1bba03dc00f096e 0x1f8c3928a8901ca) (w 0x6dc43e820f0416 0x52400784af003a 0x200c353807b00da 0x15ac007c00f096e)))) (q (q (q (w 0x1ee2ba87fa80db 0x206007801d0392 0x19b42ba80410ff5 0x200c25b800f003a) (w 0x1f8c2bd87ff0102 0x106007806d0ffa 0x1fea040c57b0fdd 0x1ff2043c57504ea)) (q (w 0x15ac3f6406d80da 0x30603d800e811f 0x974234812f04f9 0x2e0c0ab87d30cba) (w 0x21c33680c10b52 0x1b400e800f0082 0x2da400740418fc6 0x281c06040418082))) (q (q (w 0x10400e843100da 0x4de2b58832810f 0xd643ec830d08c5 0x304428883c1082a) (w 0x21c03680c119fe 0x74007855b0082 0x42404e400f8862 0x1fe200ec00f1052)) (q (w 0xde44014041801e 0x1ffc3fd87d30aba 0x1ff43e58a1b094a 0x1b63e18041003a) (w 0x16d45eb897306f9 0x19b45f7888712d6 0x12bc5cf4087894a 0x116404388030846))))))) (q (q (q (q (q (q (w 0x1ff43ff809d894a 0x1b6020801d00da 0x32d41e688cb165d 0x142c22c81510a02) (w 0x12bc2ae8af10ff6 0x1ffc2e083430846 0x3c0368ab10ffa 0x129400e858d0f96)) (q (w 0x21bc5a9406d8082 0x2b4c40187e30b7e 0x1fea060c55d19b6 0x1ff43ff80c1013a) (w 0x104252801d0f86 0xc04102409d80da 0x34c31481850dca 0x1f8c4b88af10a8e))) (q (q (w 0x1ffc2e0834318aa 0x27455887c30ffa 0x1f2c007867b00da 0x1914499406d803a) (w 0x2763808a1d0bbe 0x102060c0f30571 0x157440141998212 0x6643ff87fb013a)) (q (w 0x270204ec04108b2 0x99c3d9419994a6 0x21c401419b894a 0x2740078ab10082) (w 0x25c414c8546834b 0x20a40cd41bf8b82 0xd0c0df87fe8337 0x1b404e819b0cf6)))) (q (q (q (w 0x6fe02081a5001e 0x17042a38185183d 0x19ec1a187ff0fc6 0x3c036809d0336) (w 0x1040d28301037e 0x19ec69587fe837f 0x3c036809d0336 0x15ac0d28041037e)) (q (w 0x1c041a9406d8ffa 0x36606c843c813b 0x3c084809d00a5 0x44a029c04100da) (w 0xf1c50c885b1386 0x163c3c787b702a2 0x1b4336801d0ffe 0x13e418d864f0c8a))) (q (q (w 0x2e9c3e18459019a 0x760208053094a 0x2dba04ec1ad0181 0x13e4198800d02a2) (w 0x3341608c0d1542 0x74029804108b2 0x1cd43cc8086803b 0x3e00e806d001e)) (q (w 0x23540f785290da5 0xcd4006837d0356 0x194c2048407065e 0x2e9c27c86450c96) (w 0x19b43598459019a 0x3c13b84a50a22 0x3e036801d0082 0x7667186271441))))) (q (q (q (q (w 0x8c42a683c10bd1 0x1be43258c8308a2 0x2c72020c68f0dee 0x148a029c5710646) (w 0x3504157406d8646 0x3062b68a54810f 0x51a084c48b10f5 0x54432983bd14e2)) (q (w 0x115c43f870518da 0x2d720cdc0ed0d2a 0x175c4fd41a5881a 0x6b631e84468357) (w 0x10620dfc3f708a1 0x61c6b041c9918a 0x1c4c243877c83cf 0x81e2bf8cd8840b))) (q (q (w 0x10ea105c3890b45 0x83e59d83a70c5e 0x8862c985730bf1 0x15442a78051035d) (w 0x99e3808af68463 0xd6a13ac49f173d 0x3c3fb4299978a 0xae2167c7f50597)) (q (w 0xc8c55742b980a2 0xc3e33b881a85e7 0xc4e19d85bf1391 0x1562193c2eb02d5) (w 0xedc1be432b8c9e 0xd2e12e8c64867b 0x6b213ac4c304e9 0x190452041ad8c6e)))) (q (q (q (w 0x47e310811e86a7 0x1b0a1abc2f114d9 0x2db21bcc6bf0c36 0xd3c603438b8ace) (w 0x119421d438f8bc2 0x1a9c38443a185a6 0x4721dec4430da6 0x2f521e3c1ed00a2)) (q (w 0x194c5e043d985da 0x16441bc43e18c7e 0x191c329844687eb 0x105600287f68823) (w 0xf7c0fe441f859e 0x1d6c3ce85a68843 0x108e25b84228867 0x6a43c6823512e9))) (q (q (w 0x1a6c2e2444383c6 0x116e2498a770d7a 0x11861ff84bb13a1 0x118e416800f100d) (w 0x21ca232c4d506f9 0xe1c1c144798b52 0x109c23d83788707 0xda2240c31b0a3a)) (q (w 0x2c6a248cb3b067e 0x16d4299449f8932 0x1a9c37f89be89d7 0x2dc05f8d9889df) (w 0xeac44844f984ba 0xf0c1e48c4e8a13 0x36821e4c1470d1a 0xff420c4517816e)))))) (q (q (q (q (q (w 0x8cc1e181428a47 0x52c58b42338892 0x91e3ae82468a4b 0x20fa293c30315b5) (w 0x2412294c31d0b32 0x124c1bc453f891a 0x155e23f8b1e8a93 0x156624586571231)) (q (w 0x140a2aec3910a05 0x24744e2455f893a 0x21fa2c7c4990acf 0x39c4534595880a) (w 0x137c228459788ae 0x169e23d893e8b4b 0x269224ac4950a51 0x9744ab45298162))) (q (q (w 0x16d619188ea8b63 0x16ee602862d10f5 0xba4178851b1121 0x146e3d7849b090e) (w 0x173e1ff8d630875 0x174e1ed84b109d9 0x177e26881510015 0x1ab4357884b180d)) (q (w 0x2eb42ea85870c92 0x18ac22045e78e06 0x19d45ba45e98c46 0x171417886ba8bd7) (w 0x171c28d45ed8eb6 0x146e2c9869911de 0x28822fac0cd16f1 0x25e441c4607927e)))) (q (q (q (w 0x105a304c82d07f2 0x6aa308c66510f2 0xc401641ab869e 0x1fc1f4808c805b) (w 0x11b41df8ace8063 0x1a442028b27089a 0x1a441a7897a8c2f 0x18765a6802c8c37)) (q (w 0x1ec230fc4a3144d 0x166c1bc46218a22 0x283414f46a985e2 0x1df41028aea8d57) (w 0x1afe1c0832c8d6b 0x330a360c4c317c5 0x1c0c55646c3899a 0x122c57284f48d9b))) (q (q (w 0x1136070844c8dd3 0x32377c32f1785 0x1c3e59380eb01c2 0x12a38dc33b0b2d) (w 0xd1c1b6404b8786 0x1c9e1aa8b8c8e43 0x17fa396c26303cd 0x72a39ac57f0486)) (q (w 0x1462a7855100a2 0x29c22584730ca9 0x2a432a40a38146 0x10a4215846f0c2e) (w 0x1a4433884050146 0x1a440d540a38a22 0x2600480a2814f 0x28e5a28bdb06b5))))) (q (q (q (q (w 0x2a607b869508a1 0xd620d5c69516c5 0x1b42215c1ed078e 0xeee1dd83b71092) (w 0x2ce2237c7710379 0x180436744739536 0x28dc296454f8da6 0x194c15584508c03)) (q (w 0x111c19d85408557 0x99a30bc3f70c5e 0x98c16a42678996 0x1ce63468a868d9f) (w 0x106a3a6c5db09b6 0x1d760b68325002e 0x29a3b0c31d1251 0x96c37340a78b06))) (q (q (w 0x1b8c1d6836884b7 0xf12373c4b9079e 0xec1a643c580c2 0x13b21a6c36906e2) (w 0x24a3b1c4b9079e 0xd545db476f8c16 0x9c407882b48f1b 0x32c4fe478f8d2a)) (q (w 0x1e860658d868f33 0x112a197c32f1619 0x195c6a147a38d22 0x1ea63568b208f4b) (w 0x23323d5c6ff1655 0x1a9c37b8c1b046a 0xac1cd8336846b 0xc8c2c988e28057)))) (q (q (q (w 0x83e1d2820e8f63 0x8a616b81ff0451 0xb5e1ff840118f9 0x34fa187c67b061d) (w 0x2e1412d82a50446 0x1a0434c84bb198a 0x100632f8556854b 0x10f421d862f0271)) (q (w 0xd641df8b128273 0x103e20786b08aaf 0x376a358c67316f9 0x23c23d9c69306aa) (w 0xccc27547bb8816 0x13ae339817f06fa 0x19cc0be82f7051d 0x1f1625486d28f7b))) (q (q (w 0x276204ec6930139 0x3a613482bd01d2 0x3a60748c0f0019 0x1a4c15e80df11cd) (w 0x3a23ecc0e90ce6 0x23a2074c7d90186 0x20023ecc67302fa 0x255c40c47dd9282)) (q (w 0x205a3eac8050faa 0x202e405883512da 0x227a414c32311c9 0xe449a482b84de) (w 0x11e2419c6890076 0x20de2d4814d18fe 0x19cc0bb802f1215 0xb062c382c10a22))))))))) (q (q (q (q (q (q (q (q (w 0x2e6241dc6330591 0x254150483f8ce2 0xd3c2cb4095853e 0x212e36083ec908b) (w 0x1c6447783210e65 0x17344c787590706 0x98c29e81f68643 0x66425d8321086a)) (q (w 0x6541a189b70e46 0xc820ccc6770cae 0x1b8468a89d107fe 0xd0c0ca81990606) (w 0xe1462341998cee 0xb4a0fbc38311de 0x33a2190cb850446 0x1a2468a415382a6))) (q (q (w 0x1cce3318d648a7b 0x1132426c6831151 0x1a0c293444d881a 0xeee26d83ba8a4f) (w 0x34e23e2c66d0f89 0x1a24082484f8cc2 0x21962ba8b58820b 0xf22179c66505e5)) (q (w 0x198c1ec43c989c2 0x219e2b68c5487b3 0x83a0cdc4cd0335 0x198c11b420f8d0a) (w 0x18461918610846f 0x1a92423c67f108d 0x1a1c66e46a58cde 0x199e333889a90df)))) (q (q (q (w 0xa5a079c0f3089d 0x197c30342978c4a 0x11ce3438472889f 0x2d6a303c6250c2d) (w 0x15a417c4617977a 0x146e2b7851a85f3 0x16722b7c68119f1 0x1a1402f459d8afe)) (q (w 0x10860db842080bf 0x20c20fec57f03f9 0x332c31a48738ad6 0x2224580830101a6) (w 0xfe432d867b0d32 0x22061fc8b9490f3 0x184c2a882270461 0x1c0c3568bec8463))) (q (q (w 0x2fe4492852e9107 0x16443d2488782ee 0x221e050888705c6 0x280229cc53905a5) (w 0x1542447c68f061a 0x1a2c3248901044e 0x220c55588fe844f 0x225e381855b0baa)) (q (w 0x6d442e82a90ded 0x1ab426281d303b2 0xcdc003837d004a 0x5cc30c83e507d6) (w 0x209c12985ad08ba 0x156c0f188970f92 0x134c44741b58e06 0x104c00281b50e06))))) (q (q (q (q (w 0x1f1c648890083a7 0x17542f38bad0df2 0x21c437c42a98e06 0x104c0da84d30e06) (w 0x6d4438445d800a 0x1f6a2f3c0050826 0x18660ab817718de 0x74c04788270f92)) (q (w 0x134c20981b50552 0x1c59b485d800a 0x14b419b80250c06 0x18dc321885d13da) (w 0x1c0c2ad85e71402 0xaa441387c903a6 0x1420981b509a6 0x141219bc45d0bba))) (q (q (w 0xcdc38183eb02a2 0x1864297445d89a6 0xcdc2d5845d072e 0xaa43e48827011e) (w 0x104c0da81d309a6 0x202a0dac0050ab6 0x20d20e9c4130af6 0x74c65242a98af6)) (q (w 0x32b460c882d0f5a 0x140da84310f96 0x20b444082a883a7 0x74c18d8005036a) (w 0x329449887ac836b 0x306465687cb1282 0x349c31a41d38932 0xaa432d81d2866f)))) (q (q (q (w 0x74e1fc8005105a 0x19cc3d6817710d5 0x16fc43c445d8a22 0x304467f86930676) (w 0xb3460988988bcf 0x35fc6d884bb06ea 0x142ad83f90742 0x180e33d82610c5a)) (q (w 0x10c43018a070fe1 0x180e0d38035105a 0x18662188a070fe5 0x1de23d6c431140d) (w 0x1e0c67583a10976 0x1fc434c8d7f0c6a 0x19ec30c86030f5a 0x156c1fc865b105a))) (q (q (w 0x145429b81d3000a 0x83444c4603834e 0x9743a780e30006 0xfe433d865b19d6) (w 0x83618e8ba481c7 0x1e0457a869f06ea 0xfe433d8ceb01c6 0x14dc0db8515006a)) (q (w 0x6d430481b50c06 0xb3405d88988c07 0x179c3e882650e3a 0x1de419b83750f06) (w 0x35fc1d08ceb0976 0x180c3f087df0d32 0x104c33d81a708ba 0x156c1fc865b105a)))))) (q (q (q (q (q (w 0x1c29b81b5000a 0x1f321d0c515006a 0x7c00245e78b02 0x3a43df401f8742) (w 0xdd21d0c5810f82 0x180e3d3825b0976 0x7e00f807b0009 0x21ec38681fb169d)) (q (w 0x126405d80b511de 0x74c2f780bb8d32 0x6d450986991afe 0x142ba882d143e) (w 0xcdc04f82cc8c13 0x10641b084831602 0xfe432d867b1132 0xd8600285751afe))) (q (q (w 0x1a641fc8db10c12 0x14509882d143e 0x120e33d81b50a6e 0x2c043f580d3032d) (w 0x1f1c24183450592 0x74c1fc80050862 0x160438a889c832f 0x1da2241c699000a)) (q (w 0x2c4088806908ba 0x54424189bb0826 0x142ad843118ae 0x2c040698511003e) (w 0x1c541d0445d832e 0x140cb869908ba 0x1f3c62b87f28743 0x16041a282c90742)))) (q (q (q (w 0x142ad83f90862 0x65c288801f036a 0x36c434c83608743 0x200a1b0c67b07f2) (w 0x2ec1b0445d836a 0x145429b85ef0177 0xe8422e86991afe 0x180a1b0c1d3032e)) (q (w 0x1f7c071820d1bd6 0x74c2f784130582 0x20e467585810a6e 0x1fc433d82c9036a) (w 0x144421885e718ae 0x7c002855b032e 0x7e416836107f2 0x35fc2ba82c90175))) (q (q (w 0x20b443983f90d32 0x142b5801f026e 0x2ee0da81d30bde 0x23c44389410fb5) (w 0x156c41387c90176 0x20b4439865b07f2 0x7c00281b5026e 0x1e940fc88d8803f)) (q (w 0x17b205dc65705da 0x38e1ba86990cae 0x27720cbc2f10f49 0x117c35e41b583c6) (w 0xf5424441d38d36 0x1fd400f87f683c7 0xb0654881c0841b 0x88c2f883a90ac5))))) (q (q (q (q (w 0x26dc61d84ed131e 0x1a342658bc48593 0x5dc64e823086c3 0x2e0c288869102fe) (w 0x8c63398583029a 0xe86266855d1339 0x8408c80470d85 0x39c2cb845702a2)) (q (w 0x20b4007880888bb 0xeb461d445f902a 0x4c442b43ab8756 0xe9c61d4131825e) (w 0x88c2a343ad8752 0x1afc1b6421b8436 0x131c2af448386de 0x140c1c885068913))) (q (q (w 0xa6614c81ac898f 0x19e42b6818f0da9 0x151e32e88d88a07 0x265a2aec15d0e39) (w 0x20ca2afc7990ca6 0x189c23445e7806e 0x322f6c65d11b2 0x180e03385f180c2)) (q (w 0x101e203849d174d 0x36344dc89e90879 0x27ba304c343096e 0x186613480c90186) (w 0xb32313c63d187d 0x107420c83fb07fa 0x1afe13488ba8d3f 0x115c070840d10a5)))) (q (q (q (w 0x10ce18e843281c3 0xdd4605873117f9 0x1b0e31983fb07fa 0x11ac278812910ad) (w 0xc82094c4b708fe 0x137c379446b896e 0x146e33b851a8dab 0xdc2386c6811b61)) (q (w 0x50218fc31f152e 0x18f414c414184aa 0x1c561e784f28533 0x1e741ba85a3109d) (w 0x1d3e3388b828e63 0x1da61a784c91851 0x102079c15501e5 0x1a9c385404181ee))) (q (q (w 0x1e6631f86d28f03 0x1ae2107c20f06e9 0xe1624784ed070a 0x18bc1508b190a89) (w 0x1b3a3d3c63307ee 0x1cd2350c6a10606 0x2a6c166459b8b36 0x16ae2d586128d9f)) (q (w 0xf4e1e984b509d9 0x24846d9833b037d 0x1cd61bd87a8837f 0x17dc2fe81f3048d) (w 0xbac1d48c0a83e7 0xe044d488410dc6 0x23d420e862b07f6 0x12342768677017a))))))) (q (q (q (q (q (q (w 0xfcc1dc800a848f 0x184048808b072a 0x61c160400b80f2 0xb06267899a8117) (w 0xdf21c0c387120d 0x1ac21c3c4c5099e 0x21ba1cac5110b06 0x1ab437b43a9831e)) (q (w 0x20ec08243b98d16 0x1ea638288ae87e7 0x48e31e86450245 0x44c08a806b0585) (w 0x1eb616d81e88c8b 0x1efe4208cbd1815 0x323e0c3db196d 0x10144fc8b9b018a))) (q (q (w 0x1e36075878c8f8f 0x157a3e4c8b90fa5 0x3ee33a810101f6 0x2fca080c2650e59) (w 0x1cd22afc269057a 0x82c20e472d89aa 0x64c53182248e6b 0x1f2e182821d0b9a)) (q (w 0x109a3e6c47b089d 0x109e23d86b70fae 0x1e92130c2611a35 0x19e440a47cf85de) (w 0x250440247d18cf6 0x206c00f880e8faf 0x1f7e18d8bde8fb7 0x1f860228043055d)))) (q (q (q (w 0xbb43d281f904f5 0x23bc1c282c884f7 0x215c17882e90252 0x4a624986990cae) (w 0x26da164c4631021 0x103c1be44638f72 0xcce199837c881f 0x28a43c880b1084d)) (q (w 0x212c280442782be 0xbfa3c8c4cd01ee 0x197c46d42ff8f9a 0x197c42847cd8b26) (w 0xd1421e47eb8b26 0x15c45bf40d781ae 0xa7401e84f8868b 0xa6a27cc25d053e))) (q (q (w 0x2eba080c29f0202 0x34bc28f480b8bc2 0x232423382d48a3f 0x7216ac3b10ac6) (w 0x57c12e808b020a 0xcae022832a803b 0x1f4a233c0e714e5 0x1a2400e481b9462)) (q (w 0x2b1424087cc803b 0x53c1e244818b26 0x1a261718c14878b 0x1d23e6ca3b1121) (w 0x1d6048808d0402 0x2363fa882d0fed 0x1ec44d182e31311 0x15c4191866516ae))))) (q (q (q (q (w 0x178426d88cc8403 0x9ce139840e8ae3 0x341a207c31d1815 0x1e2435d46658eae) (w 0xa6235dc66305da 0x6b631c81ad0e82 0xddc4c547418996 0x19fc29c475786f6)) (q (w 0x1e260a08b428a73 0x1f4a3d8cacf0849 0xf044664833958e 0x136e34684db0da2) (w 0x1c4c673859f0ef9 0x1a6c05980b91646 0x21ec4d483790c56 0x195c12e82ef185a))) (q (q (w 0x21ec1d289608d37 0xe9633e82ef0d36 0x335a368ca8f1b25 0x18e462e483989c2) (w 0x214628e841c9077 0x38a429c5930f9d 0x149c6ba84bd060a 0x195c6628c3b1112)) (q (w 0xfac3d4485d8d32 0x17745e986f48f53 0x21be0a78c9890d7 0x28e1bd84d50145) (w 0x1aea136c26d0fa5 0x29ec2fe48798c66 0xf5c1b848818b92 0x27c22043818702)))) (q (q (q (w 0x1c4c10d82d7066e 0x35d4110836506ce 0x29ec17088810b3a 0x1a6432b85810b92) (w 0x16c02b8677076a 0x23bc24d80e2813f 0x27e1da809f0b8a 0x78409a8767060d)) (q (w 0x10fc1b2859b0eaa 0x12ec5fb8b850642 0x16c33b809f07fe 0x38e0bd87d2813f) (w 0x1f4a0b7c16f0fa5 0xa343e9417b8512 0xa3614887d28513 0x1f4a145c28b0fa5))) (q (q (w 0xa3c3e940cd819a 0xa1e14387d2851f 0x1f4a068c27701a1 0x31c3e940c38186) (w 0x32606487d2818f 0x1f4a067c0cf0fa5 0x19d43e942918cde 0xc1e33987d285af)) (q (w 0x1f4a0bac1750fa5 0xaf43e942bb8576 0x9a613487d2857b 0x1f4a135c26b0fa5) (w 0x5dc3e942f585ea 0x5f60be87d282ef 0xb0a0bfc17f0fa5 0x9dc0c042c384ee)))))) (q (q (q (q (q (w 0xbee13b82fa8303 0x1f4a142c2850fa5 0x243c3e942f785ee 0xd9e47387d2866f) (w 0x1f4a055c2770155 0x271c3e942df85be 0xffe4a387d287af 0x1f4a21fc76d0fa5)) (q (w 0x258c3e9459d9246 0x19ce46a87d28cdf 0x1f4a33ac9f10fa5 0x272c3e9476793be) (w 0x221e4e787d28edb 0x1f4a447cadf0fa5 0x2e9c3e948979542 0x2be05787d29133))) (q (q (w 0x1f4a44dcc3d0fa5 0x1c7c3e9489f97e6 0x224e44987d28e3f 0x324a452cca70fa5) (w 0x278c3e948a784ee 0x22ae60787d29153 0x1f4a457cd4f0fa5 0x20c3e940a18142)) (q (w 0x1a9635287d28107 0x1f4a45bcc410fa5 0x17ac3e945f58bea 0x13ae27587d28bd7) (w 0x1f4a358c6b10fa5 0x9dc3ea47bd8f7a 0x1f663ec87d28fab 0x1f4a074c0e90fa5)))) (q (q (q (w 0x8c43e94407880e 0x1afe35f87d28463 0x1f4a313c6270fa5 0x127c3e946198c32) (w 0x157e2af87d2893f 0x1912091c1230fa5 0x3ec3e9427784ee 0xe561ca87d281f7)) (q (w 0x1f4a1a2c3450fa5 0x115c05142018402 0x15f412281c68147 0xeb41d5836e838f) (w 0x614189852e8c8b 0x16442fe836f0c76 0x10840e2831b02ae 0x269c0e389d507be))) (q (q (w 0x15ec2f7824500ba 0x29ec6b441c7836e 0x171c2fc8d63058e 0x35d416988890f4a) (w 0x91634c86570cee 0x1a2c37e87810df1 0x171e249869a8627 0x171c25a83a509d9)) (q (w 0x9ac32a43a58926 0x19c43d845c78d5e 0x14c2229c453080a 0x188c6c745f9910e) (w 0x79c60087188c47 0xa3615e828c8c77 0x10f232ac0cb1285 0x23ba21ecbff173a))))) (q (q (q (q (w 0x18c452e449b8936 0x6c69b469b853a 0x164c51487eb14ee 0x1ec617782368f03) (w 0x1bca3e9cc0b1111 0x1fae34686ad09aa 0x1fc245cc431059d 0x203441188191a66)) (q (w 0x1fd469982ce901b 0x203640687f90fc6 0x203640688b91001 0x4ea40cc82d1001) (w 0xf7c28287b702a6 0x1ffc2bd85fd079a 0x22ec0cd808c9177 0x1f8c04680f7099a))) (q (q (w 0x4ec22b85008337 0xf341ef87b702a6 0x1e4c3ff857b0bfa 0x3dc3fc84cd0336) (w 0x1f8c2098801011a 0x88c40687f902a2 0x54e1808305042e 0x66e0d580ed0245)) (q (w 0x203631b86470511 0xff415084731115 0x1a1c34d48bb8c66 0x1dac62a469b831e) (w 0x18423b5c69b0602 0x19a40e445798af2 0x23160ac8dee8393 0x1842463c3b71339)))) (q (q (q (w 0x2326191865f1592 0x106420e83890d85 0x23361c685a29197 0x238246ac40915fd) (w 0x87e33e821f0446 0x235e2be823f0bfa 0x233246cc26d0515 0x774120873302be)) (q (w 0x236e11f895e919b 0x16ee17784930b75 0x2bca15cc04f0571 0xfd429748e38c86) (w 0x239e32b86b887eb 0x10ea474c30d0de9 0x12d42e1834912de 0x4a625b81288877))) (q (q (w 0x2ec214cc6370531 0xec38e45c38e06 0x28ec1118c3a91d7 0x1e6c57387171612) (w 0x1adc2d187630f2e 0x87c37245a38cee 0x241e2c88a6891e3 0xe1416381fb0b45)) (q (w 0xadc084848b11de 0x106a1c2c65b0d32 0xc045cb441b87ee 0x6ae22b81aa8b47) (w 0x188a485c3fd1ab5 0x170433f88811976 0xc741ea83689103 0x244605e81c8921f)))))))) (q (q (q (q (q (q (q (w 0x19fc53d82150c45 0x24660bf800c842b 0x1142491c04b028d 0x3c634a840d01e2) (w 0xf6470803d085d 0x34d2217c62d1859 0xd341fe803b017e 0x1d84487841d145a)) (q (w 0x1d861ed8669063a 0x145e33485170d3d 0xa3a492c2bd06cd 0x2c4147490d921a) (w 0x24b62c08c009253 0x1eea253c4a71141 0xb3a055c8ad0156 0x1daa3ddc7f7105a))) (q (q (w 0x22f409148a18686 0x157c0668899005a 0x2e0a7800a8247 0x40e223810308a1) (w 0x2266182868311e1 0x71a14ac2951031 0x71e0db81fd0c6e 0x7f63be83e308dd)) (q (w 0xeb42e584bd075d 0x2c2438a8374875f 0x1d643ad8a4d0266 0xa8e15186bc87c7) (w 0x1db2050c0a10f85 0x1584179446f85c6 0xda400888ea85e7 0x26bc2aa456186e2)))) (q (q (q (w 0x18ac47348ad8aa2 0x7c3f348eb91f2 0x2d7a478c7e90fca 0x12aa199c37d0666) (w 0x1f0a1bdc37706f6 0x15ac34d41d983b2 0x29dc35487589263 0x1f0a354c0b50e32)) (q (w 0x9b4144417782ee 0x30c46c49338186 0x24d607688a891b3 0x1aa249cc65302f5) (w 0x193414546a98cc2 0x8c006428b8c72 0x1249fcb6f0236 0xf4c22d49438afa))) (q (q (w 0x195c4a3c49306f2 0x15962b2800492a7 0x1f0a09bc1370009 0xa8c5e3406580ca) (w 0xbbc2a442a38cc6 0x7560ea87c28a93 0x19d22f6c08b0bd9 0x1b5233ac0ed057a)) (q (w 0xb8236ac6a70d1a 0x1c14253415382a6 0x255e3538a60894f 0x196c27c803d0d3d) (w 0x258619d869a92bf 0x24324b1c70317a1 0x24362458c1505c6 0x169634680e70b49))))) (q (q (q (q (w 0xaaa341c6831a31 0x1a3439642ab8c8e 0x3ee07f80fa8e5b 0x15c207fc6630481) (w 0x198457c42418d16 0x20de33588368ae3 0x11aa190c6810641 0xaf430c446b8d02)) (q (w 0x1f1e22c87c68c33 0xf2051c68d0145 0x1a3c474403d8cfa 0x15a62b488da91d3) (w 0x20a22fcc3070bf1 0x18dc0d648298aea 0x1d063468740835b 0x85221dc6850875))) (q (q (w 0x1a2c45642158432 0xbe633f82f8915b 0x1e4224ac6610929 0xd241d746618d2a) (w 0x6662b581988693 0xc7a09cc6850271 0x1a1c3e5431f8aea 0xa961b982a4875f)) (q (w 0xbfa312c6250f4d 0x1eb41454427884e 0xa2e32686390b3a 0x1f0a128c2510f85) (w 0x5c43e1425384a6 0x5be0b787c282e3 0x1f0a2c4c5890f85 0x161c3e145858b0a)))) (q (q (q (w 0x95e12b87c28b0f 0x1f0a126c24d0f85 0x1ac3e1424b8496 0x1a603487c280d7) (w 0x1f0a031c0630f85 0xafc3e1417582ea 0xaee15d87c2857f 0x1f0a0cec19d0f85)) (q (w 0x6843e1419f833e 0x69e0d387c28343 0x1f0a0b9c1730f85 0x7343e1417982f2) (w 0x68e0d187c2839b 0x1f0a0e8c1d10f85 0x75c3e141cf839e 0x6ce0db81b283af))) (q (q (w 0x6c20d7c1b7035d 0x6dc0c141b1836e 0x6060db81808307 0x163212cc1b704b1) (w 0x6dc161458d836e 0xb0e33b8a7c836f 0x108232fc65f0f01 0x17bc0e344218bde)) (q (w 0x1a160ab8928838f 0x1e0617688c50f49 0x87c25a8a6d0e95 0x342c1ec86291866) (w 0x29740c78867166a 0x9742b581950686 0x8b611681ae8e97 0x17d613482bd0be9)))))) (q (q (q (q (q (w 0x184460a8279171d 0x13023c8c3230916 0x126a3d3c40111de 0x10c43dd449b8b3e) (w 0x148e32d85228b3f 0xafc034878f0019 0x1a5415f8c368f5b 0xc541e48d7a8f87)) (q (w 0x323e5c0f717ca 0x6ac56648c58346 0xc5457d8c830ca6 0x1bf42a68c2891b7) (w 0x184a494c693159a 0x1f2c12a85b307de 0xd3c086831306fa 0x2a4159854d0a96))) (q (q (w 0x1ab448081ab0896 0x6a4494864b0c9a 0x436349831511b6 0x6a618b85e30625) (w 0xace129824d03d1 0x8aa2a5c0790361 0xabc15a83010ca2 0x1a4c4a4856f01a6)) (q (w 0x1536032800c8457 0x9fc0b5c01702d5 0x1d44173825f01fe 0x164c213456f8e7a) (w 0x68c07c82ae884f 0x2e1c5de80868e7b 0x21e0768695080a 0x19bc0da81b10561)))) (q (q (q (w 0xaf413485f516c2 0x6d616b80cd0d1e 0x16fc3188aa914f1 0x63c3438c5514ba) (w 0x2c448a80cc8c63 0x762343c4810f5e 0x2c424047af84ae 0x2dac5c344819352)) (q (w 0x14440bc89368f97 0x248c22448db8b0a 0x75c13782b2922b 0x211a491c2bf0f86) (w 0xffa423c8b515a2 0x6dc0644937866a 0x1d9a4b5c1130232 0xefc6a047678192))) (q (q (w 0x3240ba8286877f 0x1f2e20287ca92db 0x24924b7c9490f59 0x5dc144492585ae) (w 0xb5c397889704da 0x7644fb81d492e7 0xad441581d692eb 0x6740f4482b855e)) (q (w 0x2254186826f055e 0x9be12981d8833b 0x11a2157c5810389 0x33d200cc01b0032) (w 0x15741ba401b85ce 0xdd62e2859901fe 0x15762cd8c870bed 0x43c387710659))))) (q (q (q (q (w 0x164c2cc83750efa 0x734499800c86eb 0x1bd20e6c06500d2 0x3252302c6050c1a) (w 0x1614310460d9af2 0x18c59846f59292 0x1dc641581d480c7 0x218c1698d970a11)) (q (w 0x19fc286898f0dca 0x59429045098d32 0x1b20b2c6630b42 0x21aa036cdb30d0a) (w 0x255c36586730722 0xe4614886a70b5e 0x19cc1be85dd0fd5 0x14863a6868d0722))) (q (q (w 0x12842d7c9110fe9 0x14845f582e308f6 0x1eac2d744a189de 0xb8c23d84a106fa) (w 0x13bc290874d17d6 0x13be47b841c8943 0x14860af80bd0a7d 0x137c06985a314a1)) (q (w 0x228c2488b8a8a7f 0x2a92179c50d05e6 0x175436a44918526 0x7a40b781d88b47) (w 0x2cd2022c19f008a 0x16be1a1876b095e 0x344be83bf19c1 0x194034810b0f5a)))) (q (q (q (w 0xf744e689668217 0x161c0d084be877f 0x17760c78916897f 0x14ac1a88c2718d1) (w 0x2d5416d86490566 0x162433585a90506 0xb6e2648a148507 0x8d20cdc6190335)) (q (w 0x1a34120813b1b06 0x236400642418996 0x8c2331c72f12da 0x2a3233fc5a901d2) (w 0x115c0518963142e 0x1b561f287568d0b 0x1d5e2c481770a5d 0x1a34265836117c1))) (q (q (w 0x183e2c1860e8f0f 0x175436688ff044d 0x7a40b985b88d9b 0x18e4357837d0bc6) (w 0x144437b83b90df2 0x34c4248cb88773 0x177414d833b0b7e 0x16e6265818f0ed6)) (q (w 0x1412022c04503a1 0x185224ec49d098a 0x152a1f5c3eb0b66 0x16b43a744c580fa) (w 0x2a8c367450582e6 0x323c20e85231722 0x1ffc1ed848d09da 0x152e33c8ab10fea))))))) (q (q (q (q (q (w 0x26d22d9c4df0e49 0x327c3e186f1030a 0x1a34328864f0a16 0x178e07682bf0cf2) (w 0x19ac2db81730a59 0x9c42068c8a8c2b 0x194034800c8d5f 0x80c10481d88d9f)) (q (w 0x1c2c35385b28407 0x2d2c15542098fc6 0x21dc587893d0e7a 0x1c2c35384df062a) (w 0x2312155c2bf01da 0x325a0b8c82b02e2 0x7fc12886d3195e 0x1a9c357817103b2))) (q (q (w 0x5c60ce82030d1a 0x178c0b8863f161d 0xafc076870b1832 0x42c0a482ab0ff2) (w 0x20bc6af88088217 0x8240a4810b103e 0x9c4367410b8fc6 0x3064085841e82e3)) (q (w 0x30c1b3410b8e16 0xc544f040df81be 0x1afa101c68f09be 0x3e615d81a301f2) (w 0x1f8c15f84df0bf5 0x10543fa410b8216 0x42c128cc190413 0xaae16f87e28217)))) (q (q (q (w 0xb7e3f280050fcd 0x10626f83150081 0x221220acd5f0ffd 0x1fec33585b70a96) (w 0x13e44d481bf05c6 0x27841808871172e 0x2a6407384150292 0x1fd43fe87ff07b6)) (q (w 0x197433e86d70d4e 0x3064085868d0862 0x20042d887f4837f 0x9443fc810b037e) (w 0x2c468987d88217 0xd14143876d0ff6 0x278443882f702de 0x1a9c20a848d0292))) (q (q (w 0x2a6434687ff0e5e 0x16920dfc0e70dae 0x50c617804b1092 0x1cdc49981e5024a) (w 0x1fec0a4830702ee 0x1cb424588af09ea 0x39c0df870b1002 0x1ffc10483db1532)) (q (w 0x1cbc60c86d70fea 0x111a085c7f90216 0x1be43258bcd1692 0x1a22092c68d0dee) (w 0x5dc2fc82870636 0x14fc3f141bf8b12 0xcec60480ed111e 0xbcc1bf890f06fa))))) (w 0x128447b87fb1496 0x17bc35986ff0e9a 0x82433c865b0216 0x9463fa87fd0ad6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,10847144930335655264275),(2,6980034645),(4,69823915677937673894011027),(5,1080987067683577991),(7,16980287575),(12,37936842579973),(13,563013729055580180),(14,3837377678726398386217),(15,15100207189),(16,972878685320429701),(21,14228693133),(22,990910679572848773),(23,73753035317191154599231637),(24,8892262976621531725960),(30,34088551882759),(32,1153061708447277239),(34,574460400068223070638363279400),(37,15436669071),(40,609138438975003871658649239729),(41,563012082607071317),(47,31435871731116694447652880),(49,6493974569610130808872),(50,9195020328),(52,9195003944),(53,9731907624),(54,4949373462546815236962265384763444),(58,62871669612198455084646532),(59,391858251249393671),(61,1867881),(64,131953610006582),(65,74659729681894428019818548),(66,549707644132965457773498335366),(67,69521204589672050697109687),(68,1013428675763691668),(69,35667148849124362691092516),(70,16980295892),(71,126456051867702),(74,727944410174865749708068012038),(76,628947897750361596845895303334),(78,1040435979809603719),(79,38388006967737494226149385),(80,1031427681042202664),(81,1148544363917959383),(83,1085494519158989007),(84,999917328870719671),(85,5132058769976014962597928430387253),(86,14161494171),(87,118207835955252),(93,572025875844210733),(96,495452590436827177),(97,10000425012),(99,117107988783156),(100,10000310324),(102,14295408692),(103,117107988668468),(104,954845044417790005),(107,51682885427207),(108,35667481097707464262074372),(111,9076897063741529677876),(112,140202833797267),(113,95118829854772),(116,127008962437172),(119,1040455223477985427),(120,999917328065290387),(121,8301890617715826237575),(122,999917878962151559),(124,968374534258720808),(125,959349742952816692),(127,68723436593188),(128,35665599322618872151064580),(129,9076798001593970114745),(130,391843407506776071),(132,563017030140862524),(133,9408920467961311559720),(134,77078319199899333644705942),(142,1148550411634647206),(143,68726725247027),(145,8302025743848871223348),(146,77380661330763833635692734),(148,69827377766487),(150,83019436843090),(152,69827377242133),(153,6510190624),(154,1787976884513071108),(155,1144040757645729877),(156,727940178971566247381821734952),(157,139103322218702),(158,311994743623349231121865490508),(160,132503634845841),(166,9003096605238333579460),(169,38387970114798789575049263),(173,51130982113313),(178,4612154448320548741165),(181,10773348923201055662101),(183,95118829191208),(184,100617327550504),(185,125905692565544),(186,90718635196456),(187,125905154768936),(188,125905155432488),(189,9002857885867223318580),(190,125905692565556),(191,125905155432500),(192,774709854475821097),(193,1026915284114505769),(202,468430991934283783),(203,69827377856557),(204,38388006958739093010702380),(205,74357129233564151653523508),(206,9408668240540165390376),(207,96218475716648),(208,127005338427432),(209,100616522227752),(210,609136020865042665324292497545),(211,127004801294376),(212,9408920468511067455663),(213,1013431976379170999),(214,77380661398322226495422679),(215,819750800901324841),(216,1035923583015108649),(217,1035927981061619753),(218,631425590848654830372735320105),(219,101717039816745),(222,97926828761958442332684358),(223,4888627746634093777859236862525480),(227,1031386442443857937),(228,414377898989232148),(229,833265998501306502),(230,9003060547847702609960),(231,6789194543930004275240),(232,8560118009300832780328),(233,563013731471810620),(234,8560118003803140194344),(235,8560118009300832550952),(236,8560118009300698333224),(240,220455974060076),(241,53332018831392),(243,17531453724441157293981700),(246,1148550411634647238),(247,6567824606745649446964),(248,8892267504412428337297),(249,279807698175818431620207411216),(251,572025879132741702),(254,18611301559204627391916473960549105680),(256,6788964831207721967668),(257,631424986754742956026634698902),(258,37782363308677425270931460),(259,508967237542346793),(260,14363033704),(261,13429734148748914237484),(262,15101247700),(263,123314270987379752888311884),(266,572014334193311791),(269,4353900032386247680047),(270,531454995955310607),(271,61026586763311),(272,4612194985665198686249),(275,77078282337941882249027756),(276,12819341489),(277,571983915489628312953298804776),(278,860287595594170409),(280,4888650045273899197649841059971124),(281,549710667369788644338594611334),(282,77380661434359821083853020),(283,563000534983155748),(286,237713202851774116047855476780),(288,9445881522747994808535),(290,4686036006805437251688),(291,4685909895568832258101),(292,4132331908230449299472),(293,97318524297256),(294,132503030849576),(295,2109618216107587199033608698953798),(296,77078356088884980746035240),(297,132503030833192),(299,132503030603816),(300,1080961229026328617),(301,906210496653208166023113195598),(304,36876591452319023966363667),(307,77078356133924276428005582),(308,12282388532),(309,12550823988),(310,12013690932),(311,72846340749789059206938664),(313,74357940935334443680751763),(314,9445872500154771898583),(315,65288709594691219395584053),(317,572025875709927444),(321,633901773564567417596147302440),(322,103916265316404),(323,846777896022474804),(324,9002839868169239298100),(325,1130504673217904692),(326,1107989974219931700),(327,9002857882567748780084),(328,16980549684),(330,572010484829167671),(331,110621398472192531379150926),(332,9039940546092263465166),(333,34088551759894),(337,4949442797771026957728874957824053),(338,314474553042879636692636508204),(339,12819292332),(340,138554572243049),(341,17113202740),(343,26391030841352),(345,132503634845736),(347,572025880072405054),(348,9076694405056833142919),(349,101717106917416),(350,12416639028),(351,12416639016),(352,77380661380305078804144288),(353,633898146602546530435076145214),(356,139103255052384),(357,16980295893),(358,3320796782121629925382),(359,16980295764),(360,8456159284),(361,572025880072536158),(362,166076406500958993480489496562583478845484),(363,16443416628),(365,77380144799410672119767247),(367,963886880704495670),(368,4686022498755535159343),(378,139100906020916),(379,139100905906228),(380,4685981958108659130390),(381,16912982069),(383,534854476883333206077973372969),(387,16443547700),(389,29140078370836),(390,140200551833772),(391,17047404663),(392,1040432131183337622),(393,77077876509571710413684926),(396,76774980719648480066453646),(399,68726255362056),(400,572025878461734959),(403,88255274455431388676268036),(405,74357719596926305678991495),(407,1031446924644491461),(409,72846340952475784269037701),(411,9002857885867558862900),(414,119860794851527),(418,56826302432668985730965556),(420,572025879065714767),(421,30240126844950),(422,98531291680774055686422596),(424,9335137996365948010660),(425,1130522268155822230),(427,567522276753776686),(431,222660030251014),(432,9408852906269715611783),(435,74357940746170611323273268),(442,1393950400650853246555230686750925424486064146),(444,68726725247036),(445,123160135106767),(448,37783433390990833002061832),(449,57180846399558),(450,314474553264285606521898516565),(451,140202833862860),(453,508963388580823108),(455,9408884439714182652111),(456,77380661434359820882386996),(457,9664471121),(458,1085494519158644788),(464,9445746394417134674080),(466,4612122915423690072104),(468,4058752127205888040982),(469,69827377619015),(470,69827377635407),(471,572013781216280623),(473,9076626847213796114495),(474,69826572378191),(476,42540468488702864658251884648648392744),(477,9445881502405955821775),(478,76473561182726933536538812),(479,4949442798375600651573530110074888),(482,114358941220999),(483,1148550411634647175),(484,9408807865323961450646),(489,508960090381541455),(491,972894631594852404),(492,562979093835259945),(496,972894631259168916),(497,4685909875775005622304),(501,77380144857960215316136109),(502,123709689569425),(505,47832447131655),(506,70126147029229946415054908),(511,118211795779636),(512,563009333828001883),(513,14757823148216879308818),(515,123709756710964),(519,314463973945725730219746582572),(520,999917878962077875),(522,131947905589280),(525,950323298754396180),(526,50583239688212),(528,9003042494414315659281),(529,572019281996030039),(531,534854476883373740126638612521),(533,9408924972111030304974),(535,563017579560869933),(537,307042076661090465467274215468),(541,4169432591650964299855),(542,70126220505419381507285014),(543,9445872477611964604468),(545,8560329682882506645654),(548,999917878962077846),(550,1108004270018969747),(551,4612140932571314167849),(553,69219305198682468769243342),(557,309520072839568999320138514478),(558,123709488218296),(559,139103657705574),(560,69825901322327),(561,38388006882153158119112748),(562,1148540514956067020),(563,118761685901510),(564,30240126828564),(565,572025878663061551),(567,1022418281489211444),(569,3837386691972967055367),(570,8191327264454791561351),(572,1139543212379906212),(576,4381527874628597679117423983648821),(577,97926828761958441661038596),(580,9445746396066469290144),(584,1153039714388787324),(586,68727060734029),(589,69827377799245),(590,77380661308244186030014624),(591,828731057691598900),(595,1139543211977056444),(607,9076883578784056729640),(608,4649007398023202455628),(610,1035919733248090153),(611,9445746397715736666272),(619,1108005919353659542),(621,77380661434343326463181007),(629,76473007717344430653481012),(631,125350500278292),(635,76473782561664169179316385),(636,35666484901452295575085077),(641,463909248217456662),(642,8892371100950303449128),(644,2576175536109455283082613892792364),(647,213861857525859),(651,14647129172425581174790),(653,69827377897573),(655,19275996696640531701782560541466116142),(656,454916894383054889),(657,50583239294995),(658,6510329873),(659,69826370822199),(660,972894630654484501),(663,1062977070777794724),(666,314454301432251563378183651334),(668,38388006931717495716503634),(670,51682885427219),(673,4169432591651031146543),(675,32989040255012),(676,68726725287989),(678,80273543823400),(679,76473782561672966346342588),(681,1071984270166769830),(683,77078245480472634096861318),(684,563009333559468052),(686,171523084407766836593014130278595991814185),(687,117110270623796),(688,15089905070640688439314),(689,33854018585804027250196524),(690,62129319895125),(691,563000536660934676),(692,508963388110790697),(695,973058654090266867435919736872),(696,68725584339012),(700,454914145603887140),(706,128108608659496),(707,132506789404712),(708,132506789388328),(709,62871780490838325389951121),(710,131957033582633),(711,68725181480980),(714,135255031472341),(715,15101255878),(717,563012081197359145),(718,9002839868169843277876),(719,2072663),(721,9445881522748665946327),(722,140202162667718),(723,995364244910735411),(725,72846562326921515114274992),(727,77380660763244850986803241),(728,68725181440053),(730,37782916828106975261376565),(732,42540468436704240904005374886506061865),(733,68725986730004),(734,1135039063399170237),(737,1148550411231813822),(738,37783101318059662709833774),(739,77078097897519442973646900),(743,37783285817035493674246214),(745,508960090381574231),(750,35667370430758767011749929),(751,15101190279),(755,47832446869511),(756,67625804152854),(757,8117553797861739757620),(758,292185283372040291613579444230),(760,80274080735364),(762,117110606323764),(768,4949492321115697447272464794386473),(769,9799082121),(770,77078245480487479785537713),(771,609133602681357481412095959123),(772,55617339782618253926080599),(774,59544245663954205842030668),(775,77380144857963515462033613),(776,468429892758446116),(778,9335097462319832473640),(779,609136020532996765649785241748),(780,1107994922022248500),(781,8523409190731657134287),(782,8302007727800624390277),(783,77380144799408472895103136),(784,8560329707622524969126),(785,554003234286264358),(786,609133602643964089856338354214),(787,950360687451996212),(792,5172633486054134205238603736866857),(797,8214633398538551623253020993798148),(802,572025879132758024),(810,1031445275444158597),(815,2535581006341135265578537592389672),(816,68010194893611052574179473),(817,1098981672164425768),(818,30226466282644251840389124),(819,468429890140667909),(823,76171329507118304111788084),(825,139100905914420),(826,1148536114761793588),(831,626470506440724837014913581108),(833,571987392802971689),(834,9408924971561006104791),(835,534854476883387255873524768828),(845,3837386676580274069545),(847,4280059003000812896262),(848,571990141984759834),(849,9335097462319832662180),(850,633902378470167534938625310772),(852,309519165370332922820027269124),(853,38085517024212031652593686),(856,8892375604550803234868),(858,8032143723117609636158139283849220),(861,563017027187785773),(863,7932928714642998607924),(864,9076811514592278274198),(865,2576158199508074935634890112557100),(868,382836208453361669),(870,633902378396466153429483135184),(871,9799016488),(872,34155991687203214269472790),(874,633901471333094497890808266959),(878,617055278336606225),(879,16617114660564635238629881849370001412),(883,38387896309800398572085316),(884,563003285440143392),(885,9335151509363249086651),(887,8449622214436684669076),(890,1040457421293019176),(892,1153061708313116862),(893,113260906021007),(902,572025877991931983),(903,1040453574210543748),(904,216055242866692),(905,218254266122244),(906,53332622827552),(907,213858904293420),(908,222652312633348),(909,15101255751),(910,224851335888900),(911,959351393092788276),(912,468430990658830343),(913,47832917008403),(914,77078245453459833969107104),(915,8523368657785120546951),(917,3252503),(919,12415565864),(920,1010196855121254340687550840876),(921,68726724976693),(922,901254202544546668358113001492),(923,77380661375799826956157078),(924,9408979020804720935127),(927,30225285519868054475153412),(928,77380661398322226696749271),(930,3350821),(932,3252519),(933,311998672632244962616758673449),(934,1148557009375387855),(935,8892393620049025999012),(936,216057927548972),(937,1148555359436914863),(938,217707194990636),(939,8892393618947298459688),(940,222105241501740),(941,224854020571180),(942,722992045481162570580858601509),(943,216060075294796),(944,18777455063629804338421861942492241973),(945,69825498677327),(947,1031425481684066356),(948,1040455223410811063),(949,633902377325937933076073472041),(950,1022420481855488052),(951,636374026570292702559656312968),(952,609136623815170812868958421032),(953,3318085),(956,222657145061452),(957,14647120165776485146642),(958,217709342736460),(959,218259904036963),(960,38388006927186405009727496),(961,222108194734179),(962,3837377684775725506565),(963,77077507516135194125549774),(964,72845455315073572302602373),(965,3136266277794537988117),(966,1040450275608510599),(967,968375087236694163),(968,4612154448320481894453),(969,141303419248764),(970,4645206653715735568190285802274876),(972,9335178530961013309619),(976,990910679572619397),(977,8523395679932775022742),(978,69827377856572),(979,2535568626033900486645018843005004),(980,9335137992517187469517),(983,72846340749784110129545256),(984,68725651185700),(985,8560329705974398378119),(988,283758665985802284),(989,2072790),(990,9335083923479846879284),(991,314470925601283958557255327788),(992,563012082338611285),(994,9335178530960543686844),(995,1139534415213011078),(996,1148555906038005812),(997,74357424381469331945603206),(998,2576158202832362653624093716627500),(999,69827377856565),(1000,15436791927),(1001,314474552969038610054706028588),(1002,9298122900023875641394),(1003,963886876879142965),(1004,9335083949869669654580),(1005,1144038014773264510),(1006,16912130101),(1007,1062977070776754213),(1008,855785096552194183),(1013,1153061708313092311),(1029,9445881510652964102334),(1030,1112490274037334068),(1036,8322211925),(1037,465521069196382937781298036788),(1043,15436906601),(1044,59380406648917),(1046,16979255381),(1049,7969952809929598566452),(1051,9335137995816192155860),(1052,9408771827179080302737),(1053,1130524467044843668),(1054,51682885672982),(1055,75566940564456010818404530),(1056,69825297276990),(1057,56631157776406),(1058,127008694264015),(1059,534855082268683806469490794558),(1060,1153061708313116883),(1061,74357239914028594581651601),(1062,69825297080375),(1063,68726725238869),(1064,4021845122214286106644),(1065,572025879736918069),(1066,17114521813),(1067,69827377725500),(1068,9003042556540749717573),(1069,1237124),(1070,38388006967750141697253431),(1071,1013428675763421320),(1072,8892267488468502978696),(1074,55531042029576),(1075,495452588557656105),(1076,1148553160883421371),(1078,1013428673481703560),(1079,972859992817410181),(1080,17114325164),(1081,138553901154409),(1082,972878684649226336),(1083,1148519072331514006),(1084,563017029201076269),(1085,68727664771132),(1086,12415582248),(1087,135255031472338),(1088,4685981958661636489263),(1089,1148550411634614491),(1091,1022418281489924148),(1092,69827377872958),(1093,387322213545590788),(1094,30240126607365),(1096,3320765255823988736044),(1097,120960709206068),(1098,9408668240540568223894),(1099,1026939476591665204),(1100,572024226576769071),(1101,1139534415213010996),(1102,101708449873960),(1103,959367887646392372),(1104,633902377325937933077214322729),(1106,7969961814928219332660),(1107,116558232870965),(1108,1107986125392363572),(1109,125906363392052),(1110,77077581330138584218648710),(1111,6788964824610383765556),(1112,382843355278901268),(1113,1153061707440652496),(1114,572019281996005438),(1115,9335097462319832473652),(1116,16979255380),(1117,19608222563471558847646971977061941252),(1118,12282159236),(1119,563003285440184340),(1120,69827377766453),(1121,68727664812085),(1123,77379554463065167384600736),(1124,4612154448319676391460),(1125,172883050861803979709144687773288577204244),(1126,901258131811768876678404022313),(1127,55528894382085),(1128,2140029502323630850052),(1129,623995533130310267332200071364),(1130,73752887684684618646315140),(1131,4169324478868675223593),(1133,1040457422299242536),(1134,572010484829143110),(1135,9335097462319832735908),(1136,531458844581601318),(1137,1148548762098712766),(1138,3984965149814021595204),(1139,68727664902236),(1140,9445881521099196784812),(1141,563009333223923780),(1142,572010484829167686),(1143,69827377856604),(1144,963886880704430134),(1145,522468140014780469),(1146,53332018872373),(1147,15301517381),(1148,563000536661114948),(1149,62128917282848),(1150,633898146676441616215547707565),(1151,9445818464106941382829),(1152,140204578291884),(1153,55531511914578),(1154,414377898519330836),(1155,8744328710220390654032),(1156,74355948497810652302508182),(1157,36876591452319023832162323),(1158,604168542421333484611220045876),(1160,50583239622709),(1161,508960088904769544),(1162,69521425955105634350530710),(1164,1031415034176127028),(1165,508966138500735024),(1166,68725651431484),(1167,563000536661000252),(1168,508962288934977606),(1169,72846340889406145347780648),(1170,9076757451601110794292),(1171,30829305680793252013326340),(1172,5172638446277362911358802996945063),(1173,53332622876704),(1174,26391030841351),(1175,1148553160883396798),(1176,463909248687333417),(1177,1098979475155214388),(1178,1108003718115483700),(1179,1031442526463107124),(1180,9002961470858078748724),(1181,563017031214735452),(1182,1148555359906676919),(1183,7969822192894410391698),(1184,8389304373),(1185,62128246136873),(1186,75566940623001156706558099),(1187,37783212016542352371318830),(1188,127005875298344),(1189,127004800630824),(1190,53332153114644),(1191,5839167529),(1192,7674566190327676371077),(1193,4612194978517433679918),(1194,46733271162933),(1196,1026884492889595986),(1197,122060220833975),(1198,563017031214342189),(1199,292181657738423710878695612469),(1200,7342272572326658105385),(1202,68010194893611054185111712),(1203,9002984003701568995476),(1204,1139531116745236676),(1205,65288709594691218590179369),(1206,846777893941313576),(1207,8523364136588206456872),(1208,4058752127208035762198),(1209,7969952787936882098216),(1210,574473698252265853157117050920),(1215,140200082071718),(1216,125350030491668),(1218,114912320618564),(1219,9076694401758298259591),(1222,1008928926910283980),(1223,38387490413869084560539692),(1224,55617339782629798798172247),(1226,972878685790273671),(1228,67103426606785558249357454),(1230,9445746394417134698656),(1232,567488191759032366),(1235,508963937061052424),(1236,32989040254996),(1241,121504558719036),(1246,16913170549),(1248,56630687973398),(1249,9076843046387410083975),(1256,56631157776466),(1258,62129655119889),(1261,4353927054535982506022),(1264,5172633493308612027649046307143830),(1269,4353895502397200211990),(1279,131951059410985),(1282,9445881516150925017260),(1284,567488191758958631),(1288,33853944789819433645621292),(1296,454896551270432809),(1301,3136320334185749331972),(1302,508963939007627272),(1303,508960089911697440),(1305,31131979875570177766735876),(1308,4685981958111746252841),(1313,1315885541293744237812440688916409333166964759),(1314,53332018855968),(1315,37480722248671019093557292),(1317,522470889196527684),(1318,69825498669088),(1319,1153061709319692478),(1327,35667149065325183895003177),(1331,1067415241476603984),(1333,567488191557648428),(1334,567488191758975020),(1335,563017031416119393),(1338,563013731270230075),(1339,68727262117947),(1340,9408965508355497582782),(1341,572024230804594735),(1349,9408979020803647135934),(1350,1085491219885859022),(1353,563013731270139949),(1354,563007134804648013),(1356,14967038078),(1358,9408974517205159870566),(1363,1135029716073300092),(1371,968378385771675814),(1372,56631157809239),(1373,141295700902000),(1374,468427692124217361),(1376,563007134804353069),(1377,302093037177446991626880040997),(1381,468396903785209861),(1382,77078319285472674971369662),(1383,1031444175731146949),(1386,463926291654434857),(1387,468429892288651341),(1390,9408979023553701355727),(1395,33853944789827131569438764),(1400,495453140528414807),(1402,36876591371247083512586293),(1406,950323299224297540),(1407,73752887684684622807072900),(1408,47834460635158),(1410,108311090102342),(1411,633902378211985201893505482950),(1412,1824027674583752780),(1413,1783495277937418316),(1414,14967038156),(1416,4612194982366664065072),(1426,83017289097254),(1433,563007134804754509),(1434,463922444504588329),(1443,42374132388109497791028127430919815206),(1458,90715413995573),(1460,1966185),(1463,972878685320413319),(1465,1884265),(1472,62128917299292),(1473,9003096605238333579428),(1475,9076770979996407218326),(1479,55531511914516),(1488,972878686864015496),(1492,81922005327925),(1494,9445881521099398504670),(1497,75323526398020),(1498,65287897892914877436575812),(1501,508960088904769543),(1502,9076770979996205965462),(1504,9002984002601856114836),(1507,562982942461566996),(1508,4645206653715735392532303786188850),(1509,9002997515050206584980),(1510,1130525566757953671),(1511,572025879736934462),(1517,9076798003793396162695),(1518,999887088542466111),(1524,7932955736241568268438),(1530,972885833756622981),(1534,84024698282161779601981458),(1537,8523251547150365376678),(1541,38386715538020300621275180),(1546,563003285440069692),(1547,119859586490514),(1548,16108011625),(1550,127008694263992),(1552,67103426629303556386209934),(1553,563017029805056045),(1554,62129185644621),(1556,1013431976379072695),(1557,468430989786751023),(1558,563000534513369133),(1560,14429642806),(1562,1148541614467629239),(1565,69827377872990),(1569,1148557009375518910),(1574,9261373532570748764310),(1575,631423777755100336306609701014),(1578,4058752127206894788649),(1580,995359295028215861),(1581,463901001410486280),(1585,572024229798355023),(1587,34088551882790),(1589,563017029335531597),(1593,463926290647785513),(1594,454889953395261476),(1595,572008833883758630),(1596,9408979023553500029150),(1600,531458295094239270),(1601,1130507972356915350),(1603,38085258954455229361668140),(1607,54432000286740),(1620,8389402641),(1621,17047142519),(1622,16107995241),(1624,14362787959),(1628,9408852905719624155286),(1629,508963937866604583),(1630,572019281391935567),(1631,1139534415213011140),(1632,2515298598550983041090666382344268),(1633,67103352950438941372235908),(1635,38386900045993434027507756),(1638,1022438075987951764),(1640,9335137999113049120900),(1645,463926292795285545),(1648,999917878961954963),(1650,17047535735),(1666,68723168157716),(1668,139103053717710),(1669,463904850171043881),(1672,27204041026120537960800260),(1675,1071984270166507591),(1680,963883583311110295),(1689,123709488275639),(1702,972894627433259077),(1706,8302025743299115614368),(1710,3837206520499544596488),(1718,508967238012370989),(1723,57180980633668),(1741,50583239294981),(1743,9335115478367811158180),(1747,468412297619251205),(1749,14499388562457818710020),(1762,563013732343971899),(1769,53332018872340),(1772,1819484489450373164),(1779,468400752277233669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc01582fb0421 0x162412985ad02e6 0x21f4076819c8057 0x1fec01585b10fc6) (w 0x15ac104810b0f22 0x1fd412888010ffa 0xbc237858e8057 0x5dc18381bf0162)) (q (w 0x1cbc45787fb0b12 0x20043fa810b0056 0x98c5fe402b84a2 0xae01587f88217) (w 0x1c0413383bb1165 0xfdc479419d88ae 0x6b411a84db08f6 0x1a3422b870104ce))) (q (q (w 0xac10688010996 0x20020dfc9410cb6 0x12c65c419d833a 0x132c4f081470c96) (w 0x221c29942118d1a 0xde4058831b0b22 0xc1c24c858f123e 0x67410087fb02ee)) (q (w 0x24e2128c7ff0e5e 0x1fec1b08177060e 0x6744b68201001a 0x1ffc39780e108ae) (w 0xac106825105c6 0x4ea0cec7f5037e 0xd6a0dfc23515ba 0x1b54128c653130e)))) (q (q (q (w 0x115c15f81ab1852 0x30a43a6825084cf 0x1c0c15f82670356 0x6fa128c68d0996) (w 0x6fe34684cb0e06 0x16c41fb875712b1 0x12b43c38397073a 0x1f8c0df88010daa)) (q (w 0x1a1412881ad08f6 0x67438184570146 0xac10684cb0cb6 0x2234516402b8fea) (w 0x11cc46840a38032 0xbac17280190a86 0x2554291841d0c5e 0x1ffc05e848d11ea))) (q (q (w 0x12420cec25d0ffa 0x6b62f786d71576 0x1020dfc74d0275 0x5bc13740418e16) (w 0xec453383bc84a3 0x99e23d847d0982 0x132c346819b1869 0x247c18d83f48337)) (q (w 0x8a40e7426f8932 0xbb439f42ad855a 0x19744d484690036 0x13cc13384f485e7) (w 0x12342774267945e 0x16143fc82fb817a 0x1fec3c8880086c3 0x292c3b08a46873b))))) (q (q (q (q (w 0x14ac276831b1aee 0x35b42fb8591091a 0x185443883130b7e 0x145429b86b30cd6) (w 0xbca189c3db0a22 0xc0427c88e11976 0xc4c38588010772 0x196c34583db0146)) (q (w 0x10c426f85150cfa 0xd84288838f0fc6 0xbec5b487ff0056 0x15ec10442fb8ff2) (w 0xbee17d83138ffe 0x3b415f896f0ee1 0x161428887b31292 0x3b415f887686c3))) (q (q (w 0xc4c17d802b1292 0x906380824085f7 0xc4e17d802b0fba 0xbee189820d05f5) (w 0x270c02782bf0ee1 0x14442c28621115a 0x2e0a189c9490d16 0x18e448081730b5a)) (q (w 0xa741808a9914f2 0x6144a5867d04ba 0x1b5c288811d097e 0xac17d85d50d16) (w 0x200455d85a282e7 0x1e441dcc5ef0dae 0x1fe40b987fb0aea 0x1cc20b9c02b05f6)))) (q (q (q (w 0xc7406a8c2d0e3a 0x1dc47c8b01064a 0xcec4a583a304ba 0x1fec0f6811d0856) (w 0x1fdc1fc85ef0aea 0x82404688010916 0xbec01581730ff2 0x1b341c78a8c80ef)) (q (w 0x1c0c2658bad0c92 0x94c1f541739106 0x192437988e9070e 0x175434589490aa2) (w 0x1f52129c7030b0e 0x9740b9801f0f76 0x5cc00f82530fce 0xac17d858700ee))) (q (q (w 0x94e171895480ef 0xa1a06ec0dd0d9d 0x5dc296802f0d8a 0xa1a17dc2910a22) (w 0x14c401783990b7a 0x16140bb83070a5a 0xc6c47543878a22 0xc1c29685310b22)) (q (w 0xdf21ddc51102ee 0x1d3437f83910fd6 0x7a413582888723 0x5dc18384bf005e) (w 0xef62c38511072a 0xbc46f84650d49 0x16140bb82fb071e 0x5ea17dc2910a22)))))) (q (q (q (q (q (w 0x3094260438f84d6 0x123427689031aee 0x1fec47b83db1496 0x196c21886d70ffe) (w 0x200439782fb195a 0xbee3fc802b00ee 0x1fec1ddc5850775 0xac3ff848b00a6)) (q (w 0xeea1f5c2fb00ee 0x1dc01583f58932 0x1cbc100441f85f6 0xbec03b841f103a) (w 0x2c1a100c3eb1042 0xe4440042fb8d16 0x107e34583eb8baa 0xeec3fd872f115d))) (q (q (w 0x80403b841f0916 0xfd4411441f8056 0x1a2c03b85d50722 0x6840eb43f58056) (w 0x127a223c587049a 0x17541c888230e5e 0x8041fa881d0d16 0x80620f802b00ee)) (q (w 0xe4610088190fed 0x122c10483bb00f5 0x80403b802b0722 0x1cbc60e42018ff2) (w 0x1fdc10080770056 0x1de3fa8201003e 0x8063a480030e25 0x281417d82b311f9)))) (q (q (q (w 0x175434584d310d2 0xbee38188830b0e 0x1bda1c8c3990b79 0xc04069833b189a) (w 0x1a3468589eb0ed6 0xa043ef841c8777 0x107e1a38bba87eb 0x1f8c10181490829)) (q (w 0x672232c6a71862 0x20b43fb84650afa 0x1f8a0cec7ff00ee 0x250c0ce87f70082) (w 0x1f04553446580ee 0x131437d446f895e 0x80c1e481471906 0x2504418420381ee))) (q (q (w 0x11bc31288f48793 0x15f40c7868d0dae 0x192c19d863088df 0x11ce346844b0892) (w 0x119403b819d08dd 0x148a1e4c19d0792 0x28c44540b7816e 0x19f42be89eb083e)) (q (w 0x205424580b71286 0x250c23283c91002 0x20d21e4c19d00ee 0x1fe40ce83c91282) (w 0x8d43038c58833b 0x1c0463c87410b7e 0x8d622b84cb0d1a 0x1fc40a883150405))))) (q (q (q (q (w 0x1dc2b682350996 0x80e4a0865b033a 0x34c23984fd0421 0x342c4f583bb0602) (w 0x19e40ce84cb0406 0x80e3fe80770ada 0x1fda0d8c22f0361 0x6760ce801f0406)) (q (w 0x1072101c48d1221 0x123429082e50866 0x35b411f8203017a 0x24f42df85fd0bee) (w 0x1dc2be87f907b6 0x80e26f87e30d4e 0x80c55380ed0219 0x4363f1819d0dae))) (q (q (w 0xdba020c6b30081 0x80e1e880570682 0x1063f180410219 0x79c46b89a118cd) (w 0x2dc0ae82e507b6 0x1234185895508d2 0x10403b86d7017a 0x42634e81088083)) (q (w 0x1043fc410d85ce 0x81e11f82068083 0x2ada020c0410ffd 0x6dc60e42119252) (w 0x194c18a8210845f 0x8bc26581ab0c96 0x1dc020819d0482 0x1dc4a187f70083)))) (q (q (q (w 0x8464a78816833b 0x10603b8041033a 0x22dc29d806d0ff5 0xc5c43885dd0ce6) (w 0x194c32789e10602 0x10542d2858d0292 0x39c31886250676 0x19e41688a99031e)) (q (w 0x1a9c34686d70ffa 0x1dc2be88010522 0x1692036c0410ff2 0x374c00683f706aa) (w 0x67605880c90186 0x1f6422285c703d1 0xda402a831b0226 0xa44346833b1226))) (q (q (w 0x2c48c422f87b6 0x10340f787bd04b2 0x144411785a50ca6 0x2e07387f91002) (w 0xd1419d83f70205 0x2c3fd89211206 0x12340a587b7033a 0x19cc1ed82670292)) (q (w 0x15f421886d70352 0xa4403687f900ee 0x2a64020868d1002 0x2a9c37c400b8dae) (w 0x40e24588fa80db 0xa8462d85f3023d 0x1aa401f803b0752 0x1dac31288bf1596))))))) (q (q (q (q (q (q (w 0xf6c2b482ab031e 0x1043fe870b0cf2 0x1acc03b857d0d1a 0xee26f800b0916) (w 0x213a081c1030015 0x17da0cec57110b2 0x13041d88d7710b2 0x1444183817d033a)) (q (w 0x1cdc02984950ff6 0x10c436b84ed01ce 0xf6c245857d0292 0x1acc03b80410e16) (w 0x137c081803b0016 0x186c1be400b8ff2 0x1f8a01dc64b0d5a 0x2c029c4570336))) (q (q (w 0x39c23941038082 0x15f422b84cb0ffa 0x305c3a980848337 0x8cc1a7864b0816) (w 0x165c43f80e710de 0x66c38780070192 0x384265868d00ee 0x10400584570206)) (q (w 0xba005c00b02a2 0x39c437402f8eda 0x2e00587fe8083 0x1fda070cde71b35) (w 0x84403b89430016 0x2e3fa80770016 0x40e33e825d0bd9 0x6c20cdc2ef12a5)))) (q (q (q (w 0x1c94641819d8092 0x22c20d4c0e5028e 0x2fe0ae80bf1b4e 0x1f8a0d8c58100ed) (w 0x2c40c87f7035a 0xa320f7c941035b 0x7bc155421181da 0x8be4a787f683df)) (q (w 0x122c60a820b06f1 0x2aec52788008417 0x20643fb82358dae 0x906180800b0bde) (w 0x2dc36480371115 0xf640f3834b055e 0x1b2412e810d016e 0x1d7404540378916))) (q (q (w 0x1e5c3ce87170e8a 0x82c48e862d0d3a 0x196c33e848b0d7a 0x122c39a85588417) (w 0x96405a863a84b3 0x5b43a187450f3a 0x82c1638a090382 0x14740458a6a82db)) (q (w 0x30541bc862d0d3a 0x19f432d848b0d7a 0x122c42885588117 0x99404b82a08417) (w 0x130428e8a4a84b3 0x24ac27a83a70f4e 0x28240e0820b025e 0x196c0b68a950116))))) (q (q (q (q (w 0xde24580e1006e 0xc243b280b50e21 0xde40fc81c1031a 0x77424580e10ace) (w 0x160401b82f103b6 0x2c2f786d70862 0x8bc12081ef00ee 0x49201bc7f900ee)) (q (w 0x132c37c85d508ae 0x2c00f87f70e06 0xde18080370117 0x49600585ef0469) (w 0x107431783630a89 0x7145a382790832 0x2fc0868a330382 0x196c33c848b016e))) (q (q (w 0x1a3403b86d705a2 0x4742c88600817f 0x1dc1ce86b90b06 0x122c359865b0016) (w 0x238c31c869705a2 0x2fc3fe85d5159a 0x1acc00586d70ff2 0x313a05fc4df024a)) (q (w 0xa6c2df833b01a6 0x1a340c785dd0d36 0x49454e86f8824b 0x1b5c55d84df1516) (w 0x19f403b800b0bde 0x43405b81e6825f 0x24320b6c48b18ce 0x1fec47b88c902ae)))) (q (q (q (w 0x1af435c85910462 0x2b3431c864d0d2e 0x3840b687fd0baa 0x2c09287f90916) (w 0x196c33e80770526 0xdc05f812f0d66 0xc543f140bf89be 0x4be02b82cc824b)) (q (w 0x8b2092c125017d 0x1ff208ec11d078e 0x2c1dc80771a16 0x1ce42df85dc8383) (w 0x19f403b88010ffa 0x2c0e083eb0016 0x23e20e0c4df0d1a 0x63c34d862506c6))) (q (q (w 0x1ca20edc48b18b6 0x18cc5fe829d1b56 0x23dc20e88f9012e 0x2c0ed87fd023a) (w 0x384149868d000a 0x19f401b81c10916 0x3840808a9900ee 0xdc36b81c10916)) (q (w 0x49433e8077017e 0x2fe00287f70ff2 0x6b424582ed046d 0x1f8a070c07702b2) (w 0x1fdc3fc80e10cea 0x38605f81eb000a 0x40600281c10fed 0x1ae2092c25d07b1)))))) (q (q (q (q (q (w 0x1ff20e0c87b03f6 0x137c0edc6b3159a 0xa740c788710fee 0x122c0e0862d0d2e) (w 0x2fc0f580370202 0x38433e8077000a 0xea05fc7f90cb6 0x1a1201dc4cb098e)) (q (w 0x1c0c35381bf175a 0x2c40080e18996 0x143fb80531282 0x16c44004053817e) (w 0x3f424f41bf81c2 0x1a3422b844b0076 0x20043818849175a 0x2c26585d501c2))) (q (q (w 0x4743fd803b837e 0x16e404587fd0526 0xdc02980770cfa 0x2fc38180050fee) (w 0x284201bc1b10016 0x29d2029c11f18d6 0x90408040bf85ce 0x85c53540e183de)) (q (w 0x2a4c364810d02da 0x14a07ec65b0916 0x14e316863304c6 0xa745358a6d0211) (w 0x2a4c0c78c2b00a6 0x14e32d867d0916 0x14343c288bb1205 0x122c3fe818f00a6)))) (q (q (q (w 0xdc00585ef0dae 0x1fe400280770cfa 0x14e0d881ef01c2 0x1fdc1808c4300d9) (w 0x17bc36b8abb0202 0x1400580530baa 0xf342d5406d835a 0x12bc26a84ed06fa)) (q (w 0xaac4a0806c81c3 0x76c34b88e68203 0x47411880e10b22 0x14dc11d8583014e) (w 0xa4c24580530baa 0x40436b80fd0fee 0x2c03b803700da 0x85c1244053800a))) (q (q (w 0x6e43198c81053a 0x18444818c15157a 0x14c3fd848b0646 0x122c080867d1526) (w 0x196c00585ef00ee 0x16043fc806d006e 0xc04045403780ee 0x2c3fb87030b72)) (q (w 0x19f403b8037003e 0x6aa029c1ef0ffa 0x132c38185d51092 0x2c01b801f0fee) (w 0x1b401d87e280db 0x1fdc0b985830ff6 0xde01b801f0016 0x1dc01b858100a5))))) (q (q (q (q (w 0x220c307837c806f 0x1fd201dc5d50e06 0xb8c3e24037806e 0x109405883991352) (w 0x14e33684a91782 0x21a036c855006d 0x1c3a03bc455057e 0x2b9c399408788aa)) (q (w 0x80c38c408b83ba 0x29dc22d80b30eb2 0xbbc24985bb0a92 0x32c00640e191ae) (w 0x11540668bc081fb 0x1fea080c2d7080a 0x12343fa410985fe 0xdbc19d80f0821b))) (q (q (w 0x1b3a078c0550d9e 0x161c4a489230f1e 0xafc0768110823f 0x5ce036880282db) (w 0x2e3c48283270391 0x139428b8001017a 0x1de45858743148a 0x5cc25984b903c6)) (q (w 0x5b20d6c7f51256 0x6438840f181e2 0x2ff427c8729083a 0x2de05b825d007a) (w 0x1a5447b83610ff9 0xcec1b780390a8a 0x107434f83f70152 0x3c40588c8f0832)))) (q (q (q (w 0x12bc33b81490cba 0x139c27487e30972 0xeca01cc1ad02e6 0x1064068884104e2) (w 0x5b404980b1004e 0x95c34a80ed00d6 0xf741e687b70ffe 0x52424684ed07b6)) (q (w 0x21f401c865d0fc6 0x56c01cc1ad02e6 0xbac20740d1835a 0x25544af841d07f6) (w 0x19f43b180bd11ea 0x56e18e86c281e3 0xe40b980d101e1 0x2dca01cc7f50862))) (q (q (w 0x1f8c34a807b06c2 0x55c35140d18072 0x107423482a90636 0x144424680bd1282) (w 0x3c62ad8c19195a 0x25041fa85a910e5 0x1974413848d017a 0x2d9423c416d8ab6)) (q (w 0x3c40b6807b1002 0x3440b988c104ba 0xdba01cc7f50072 0x2bf2068c369025e) (w 0x7ac0c040f1859a 0xcfc31480c0825f 0x70a060cc630b96 0x11420b6c0570322)))))))) (q (q (q (q (q (q (q (w 0x3c619d834701e2 0x22440c48a7b0389 0x18ac18e82e500ae 0x23d420e81c90d3e) (w 0x60625980bd0616 0xb9437182230f71 0x23d40e4862b1082 0x1d8c0c080bd0616)) (q (w 0x200c24686770cba 0x10720c0c06d0072 0x2f418588f502b6 0x123440187630cfa) (w 0xe40c0806d0862 0x6062e4820682b7 0x2b9c3b9832d0dcd 0x3fc510879b02ba))) (q (q (w 0x97c39982e7119a 0x11fc247869903ba 0x64632687988313 0x24220d6c5850a59) (w 0xb6c1be41b1854e 0x6e638287a904ea 0x1fd43fc848b1001 0x130c2648452837f)) (q (w 0xb9c17687548393 0xfec18e8ae683b7 0x77620c841d0d72 0x2a4329819d17d1) (w 0xb9439f40a98096 0x2554140889905d6 0x67612e80bd0cd2 0x1b3a054c0a9028d)))) (q (q (q (w 0x308405441e3818a 0x1a5407686c102a2 0x30a4025845719c2 0x2fd40bc85308097) (w 0x3384006863d0c9e 0x1a5426480f5177a 0x2a615f845701da 0x71208fc2bf023d)) (q (w 0xdf20bcc18b042a 0x71626481c90946 0x2ef20e4c3011229 0x24520f3c00d01d6) (w 0x7ae07384cd02a2 0x165c4ce83a10679 0x7144ad41ef82a2 0x144433881ac83f7))) (q (q (w 0x1542101c591035b 0x81e28889490b0a 0x8aa03ac07f00e9 0x5c43b8420b857e) (w 0x1a4c2c38949056a 0x31407e4171857e 0x1ce039809281fb 0x2e8210ac3e90b15)) (q (w 0xafc0a8808903c6 0x3cc04e408988b2 0x1ffc21187fc813b 0xd601a800c81e7) (w 0x170c2ed88ff0619 0x8b646a800c842f 0x8be25884b50279 0x81a101c2030f49))))) (q (q (q (q (w 0xf7c0e342078d26 0x8fc6ae82e0838f 0xd342b08776846b 0x8ee22f8830846f) (w 0x197400d8529017d 0x166c05180e08483 0x174a051c65d07b6 0x86c44440e188fe)) (q (w 0x7dc13d898f1122 0x19e42b5834908c2 0x92632e801b0686 0x18d404a843706d9) (w 0x1dfc00080190026 0x11a412e865d05e6 0x9964d481db0e92 0x4d406c86e1053d))) (q (q (w 0x22640ed82650cce 0x1a6412e885d1352 0xbbc15140d98cee 0x8d4663846284cf) (w 0x19ec32e809f0702 0xdd204fc69912ba 0x9144b8821b012e 0x118412485c1179e)) (q (w 0xd0c2b28679076a 0x201c01c8804846b 0x1f9c03687f2848b 0x1c1441b82828493) (w 0x100c1b9829684e3 0xeb412d42798ef6 0x200c03687f684f7 0x204403688248503)))) (q (q (q (w 0xa364a087f48507 0x1de214bc2cf1001 0x4cc5268b090e2a 0x26a40fa84688267) (w 0x18d404d827883eb 0xb143aa81e10efe 0x1974209850503d2 0x8f204dc6770bde)) (q (w 0xf418f84bd096e 0xa9410085e701ae 0x2f1c13281670eaa 0x226433d84690036) (w 0xdaa06bc65d0d32 0x25421b843504f6 0x400c80130c6a 0x6c3aa86df0efe))) (q (q (w 0x1e7c12e867b08d2 0x19742b787470006 0xdaa000c6991132 0xeac1d680190022) (w 0x10f412d8755026a 0x1a6444c867b109a 0x4609586a08007 0x592009c0bf05ce)) (q (w 0x6643e9401b8a1a 0x11841a181f70692 0x16fc4ed412b8ad6 0x2bc41d889d0826b) (w 0xe0c314862b040a 0x35461686bb02c6 0xd0c12e81950a8e 0xde206ac2ed0ad6)))))) (q (q (q (q (q (w 0xf5424783690712 0x1a6443c88dc82c7 0x3542f486ba82cb 0x2fa06ac34304ba) (w 0x160432e86770312 0xeac1d6836882cf 0x121c0a68ae70636 0x1f3c42b8591071a)) (q (w 0x4720a6c5ef05de 0x160c1f2880b042e 0x1d620c4c7030856 0x1604002846b02ce) (w 0x1740bc889082cf 0x16040fb81fd0116 0x57c07f85088117 0x7dc3bc81670116))) (q (q (w 0x160400284610692 0x173c107408b8686 0x1433d8a11037a 0x1d6c3ba83430cba) (w 0x3fc177816281ff 0x7f207fc3430b02 0x6c3c0816500ba 0x11841a481f70116)) (q (w 0x6e1a18581000a 0x22e2a3816b1351 0xf6633803d124d 0x197412f82e504fd) (w 0x1974561827c82bf 0x16142888d9e82cb 0x1fdc00f88b882cf 0x188c371416b8592)))) (q (q (q (w 0x320dec5cd0316 0xdc40741e180f2 0x8062178c2283fb 0x81625e8cbd0e19) (w 0x1202107c3f90a71 0x19745e4421785de 0x47c2ba881284b7 0x5c212fc827195a)) (q (w 0xd841e088171a42 0x99634982070dea 0x207c40a80a908b9 0xafc2ad825f04ca) (w 0x1a442ca40a98af6 0x9963668bac84bf 0x3f400686ef04e5 0x141420281e90f1a))) (q (q (w 0x29c22b867111b6 0x9ce3488511097e 0x54407786cf0225 0xa32077c45701ce) (w 0x130c0e2427984e6 0x1ffa043c8db010e 0x26c682427984f2 0x9743488511097e)) (q (w 0x1a6444c856f0f3e 0xa0c05d85150cba 0x26c4a082448137 0x1ec13c88210fd2) (w 0x200204dc0a90fee 0x1fe43ff827304e2 0x26e03d87f70136 0x1c14054c27503dd))))) (q (q (q (q (w 0x15ec04d87fc83df 0x3be05880ee8137 0x240c2da86b702c9 0x21fc1fb84050fea) (w 0x1a643fd87e304ba 0x1b408f8cab0d22 0xdf412984a682cb 0x97c3fa880104ea)) (q (w 0x115c3c988450fc6 0x594140411f823e 0x307208fc09b023e 0x47c3ff4165857e) (w 0x47e3fc87fd0fee 0x1f1a122c8530ff5 0x94e22b84050f1a 0x54c01e8d770479))) (q (q (w 0x121431583fd0f7e 0x10740fa8981092e 0x97433b88cf017a 0x94c3fa88f70ff6) (w 0x9140b287e31002 0x1ff408f87f70136 0x99201ec7f90502 0x110a04dc3e5099e)) (q (w 0x1bd404c85e51a42 0xafc3498949040e 0x22a04cc5110b0a 0x143c3bf873b03b6) (w 0x21fc3fa83f715ea 0x19dc34c88990176 0x22e0b287e30d22 0xdf418d841b0c35)))) (q (q (q (w 0x11a40ab88df0a62 0x19ac28884570cba 0x200433580ab01de 0x1f8c28886910b0a) (w 0x145404587f502ca 0x1ff401e87f7010e 0x5c201ec7f90502 0xbbc4d94087917a)) (q (w 0x1a40ea802d0117 0x25240b888bd1002 0x1fe422c800f10fa 0x8343ff87e30b0e) (w 0xb601e87f90862 0x7dc2f384390129 0x1e7c0018cc7063e 0x226412e87510e8e))) (q (q (w 0x19ec05d80d70d32 0x2ec3fd80d70026 0x1ec016803d0cba 0xf400785871002) (w 0x1fe4218820d0ffe 0x2243f14003807a 0x2002016c7f90027 0xc01e800f048a)) (q (w 0xf43fc801f0fea 0x7c00981fc8007 0x4e01e87f90006 0x200204ac2fb1005) (w 0x1ffc22c87fb042e 0x3c0098095195a 0x1fe400f800303fa 0x236c0434003807a))))))) (q (q (q (q (q (q (w 0x21e18d89a68027 0x44c367840904cd 0x54442d80010162 0x1f8c40086990176) (w 0x3c28a85ef0026 0x116400188db0ce2 0x1eda000c03d0ff2 0x9dc4698055010e)) (q (w 0x36405886ef0226 0x19c428885850af6 0xb43ff885b02a2 0x421886d70132) (w 0xf400787f908b2 0x3c400800311b6 0x26c01d4001807a 0xc4c04c40138e06))) (q (q (w 0x161400988028077 0x4540f181188027 0x69c0278554810f 0x4c01d87e2809f) (w 0x10c400187f90002 0x1b743db4095807a 0x2662bd82770226 0x13c1a581851159)) (q (w 0x234c18d809901a6 0x1ffc3458ba90dde 0x14442c288031002 0x4c01d84590ce2) (w 0x3c000809502a2 0xc01e87f90862 0xf43fc801f0fea 0x10143d140018ffa)))) (q (q (q (w 0x3c400400388aa 0xa041d282810027 0x1f8a01dc5370002 0x21f4401894b12fe) (w 0xe94400403b8076 0x14dc000804f801e 0x4460803a812b 0x8ac3f840998a6e)) (q (w 0x12dc04a887d0132 0x19dc29b8001001e 0x39c5de403b8076 0x1e3407e84291a12) (w 0x19b422a84050d22 0x26401d88010fee 0x200c14a87f48077 0x43fb8095806e))) (q (q (w 0x200204cc03b0a6e 0xe404c409b811a 0x26601d85370002 0x1f8a055c0371005) (w 0xdc18780990416 0x14dc00084b70076 0x2663fb803b0156 0x12dc4a6878b1079)) (q (w 0xe404c40ab91da 0xee29b80010076 0x30ac10f821b0449 0x26612e8193043a) (w 0x1c6406980191769 0x29ac3ac829f0e46 0xe3430640bb84ba 0x371405f824103a6))))) (q (q (q (q (w 0x19740a880bb05ce 0x3540ca8ba908b2 0x90206bc3430132 0x54405d8113160a) (w 0x26406b884301a6 0x2ea40ca80d50686 0x401d845916e6 0x13c3fc800f1002)) (q (w 0x13e3fb803b0fa2 0x27444e086291485 0x124c0b1891d0d7a 0xec3fe834305de) (w 0x1f445b9802d0cba 0xdf2016c04f0076 0x544244861f0582 0x1fe2027c70308b2))) (q (q (w 0xb440040898112 0x2304016c7f7001e 0x2ee06a812a8133 0xb404c80010fc6) (w 0x1d7a04cc00f1002 0x7dc09c874708c2 0x23c61d83430b96 0xec25b83a50fda)) (q (w 0x35601d87fc811f 0x35404482bf1321 0x22206ac099005a 0x26415f802d0c12) (w 0x3c06a88730476 0x52c099402d8076 0x149c6b6875903e6 0xebc2e083db0113)))) (q (q (q (w 0x1fda04cc56b04ba 0x4dc407402d805a 0x35e2cf880081ab 0x23c00080bb11e1) (w 0xb401580d501ae 0xac06a40018076 0x2022015c03b005a 0x83c104408f8156)) (q (w 0xec04784b70fea 0xac0008293005a 0x410687f88003 0x15ac3044001805a) (w 0xb4000809a8057 0x401687d68003 0x5cc000c02d0136 0x1eda047c8c1005b))) (q (q (w 0x1b3c03580c5077e 0x2ae000845500aa 0xc6c0a7839306d1 0x39c22a89670226) (w 0x25a466886d28177 0x3d41be82e31a12 0x2c406580fd1352 0x190419d80530176)) (q (w 0x101422a844b0892 0x18a05dc0e70cda 0x3f412b814f0736 0x34245e087b7084a) (w 0x12bc26e8b0d0a4a 0x2643ff80ab0176 0xec3fe840508aa 0x23c00088010cda)))))) (q (q (q (q (q (w 0x99a031c02d0fc6 0x115443f86990c6e 0x26146aa408f880a 0x32fc18d859702a2) (w 0x1fe40478801094a 0xb400080630fc6 0x64194819c805b 0x12e420e862b0d86)) (q (w 0x91c24688f503ea 0xec6728431017a 0x1f8c000806d1006 0x1b4a00cc02d0fea) (w 0xf343ff8bcd120e 0x14040dc835b0532 0x26a423d82e312ca 0x245418084f9016e))) (q (q (w 0x165c0738151099a 0x1f8c3fc880108ae 0xec0368ce50fea 0x10c400c803d005a) (w 0x421882810002 0x64016828c8033 0x6401d8b728033 0x1dc09f895a8033)) (q (w 0xec01c8455010e 0x400c80ed057e 0xec0d286ce805b 0x400c80ed0d2a) (w 0xee01687f88073 0xafc01d803910e9 0xb4000801901da 0x6422b87f88033)))) (q (q (q (w 0xf8a000c001005a 0xc2c0af87e30d06 0x46408b81490162 0x1fd200cc001036e) (w 0x14c586402d82b6 0x230422483531002 0x1d643b984830676 0x70c181815902ba)) (q (w 0x5e40c78d0b18e6 0x6402a87fd0fc6 0x39c0168413080a 0x35341b640198002) (w 0xcec02a814909e2 0x2e1c08b8115095e 0x1e3407e86910006 0x40db80e7080a))) (q (q (w 0x10c4140802d0032 0xe622a802c8033 0xae200cc7f90032 0x256c30b83e1027e) (w 0x135c1be87cb170e 0x1a540768405177a 0x57c3dc87cc8077 0xec1bf80b10616)) (q (w 0x1ff40de80c1161a 0x12bc00086770526 0x200201dc01912b6 0x2c345e0866d1182) (w 0x256c01d872701fa 0x1fe40168019080a 0x6601c84310502 0x1fe2016c0570e41))))) (q (q (q (q (w 0xc4404240198032 0x8cc0258c170ed2 0x408984750c06 0x1a543608ce102a2) (w 0x6ac329845701ce 0xf0c37d4039899a 0x8cc60b8147156e 0x7ec084403b99c2)) (q (w 0x417789410fea 0x115c07686950d82 0x2945ee403d8032 0x1ff4023800d1a16) (w 0x307442f81150042 0x422b81b70fc6 0x13340a880e70b2e 0x1fc09d404b8032))) (q (q (w 0x9c33083ed12a2 0x200400686530076 0x33840d586c1114e 0x1a546998039007a) (w 0x39c0a884cd0096 0x160400c84570b2e 0xd3c23340198002 0x104c00c8296804f)) (q (w 0x1fda01dc8c10073 0x1d3c3ff403d8032 0x55c3a580a30ffa 0x152408187fb0b22) (w 0xec01e8105003a 0x1f8c01c800104ba 0x216c04587a0803b 0x11640a881150236)))) (q (q (q (w 0x943ca87fa8077 0x216c21386ab0046 0x45408d87ff01a6 0xec4018151009e) (w 0x6dc12e81251752 0xe4000865d1962 0x6400e87f908b2 0x197435a401d8fc6)) (q (w 0x6404d40258e26 0x743eb803b803a 0x2304407404b8032 0x1fe401d804b000a) (w 0x2002025c01d006e 0x14d2029c4e302d6 0x40c05988570022 0x9740828d0505de))) (q (q (w 0x1f6c00082df007a 0x64025803b006e 0x16c3224011803a 0x187c24e837c803b) (w 0x151201dc7030582 0x1ff41a180ff0316 0x2fc10087ff0e9e 0x230c31485490b22)) (q (w 0x113c3fd87b102ae 0x19ec17787f90926 0x3c40080010cba 0x24b4012404b807a) (w 0xf4c2cc8cbb047e 0x2cc02583db0336 0x124c2dd85490172 0x3c000880105de))))))))) (q (q (q (q (q (q (q (q (w 0xea012c03d0ff2 0xee22c815507e2 0x1ff40a6812f0e9d 0x215c2c8847b0caa) (w 0x116417f87cf0036 0x401c82ef004a 0x96a00dc671007a 0x27441b686330636)) (q (w 0xf401284590686 0x6c401404b85de 0x9422c82ff0ff6 0x6e000803905de) (w 0x12bc12d85a709fd 0xdbc025831b079a 0x1edc1a1805d06da 0x1164000865d0ffa))) (q (q (w 0x624177803d004a 0x6c381803b0ff6 0x9422c82ff0032 0x6e000803905de) (w 0xee3778bcb06f9 0xea00dc01b0ffd 0x9841ba403b8ce2 0x1df404f877f03be)) (q (w 0x81411a8599090e 0xa4c34c87cf10ae 0xbfc00d80050022 0xe4177802508b2) (w 0x197401e80010cf6 0x27407e803a807b 0x134c41c81a9028a 0x1edc0aa80e5062a)))) (q (q (q (w 0x4433884211006 0x17bc01284590002 0xbfc3fd803d0036 0x9422c803905de) (w 0x160400c82090002 0x221c1a840018002 0x40bb85890e5e 0x1fc0f883188023)) (q (w 0x39c1f4832f029e 0x442c08abd0f6e 0x224c6848101019a 0x1b41ff831b1002) (w 0x20340f340118002 0x3340bb872f12e6 0x449b840508aa 0x226c00887f88033))) (q (q (w 0x32008c0011002 0x1a443c6834f089a 0x12bc0a481c88037 0x13b427a80d30bba) (w 0x1ff41ed82f90b82 0x11543f187ff1006 0x1b4672889308f6 0x443fc80010b02)) (q (w 0x342400d80191136 0x101449b88011126 0x2492008c00108aa 0x4434a802581da) (w 0x2002008c001019a 0x222008c0110596 0xe61ed85c11102 0xdf4006846d17b5))))) (q (q (q (q (w 0x224c49b880d1266 0x334397801908aa 0x4040008177060e 0xee3fb80198002) (w 0x42c486b105f9 0xf410180f2807b 0xa1c14482e304d6 0xc1c066872f110e)) (q (w 0x40bb80110d66 0x13408b403b8076 0x7fc0068065039e 0xf5c13582fd066a) (w 0xa1c31382891266 0xc1c066872f08b2 0x40bb80110d66 0xee01d87f90097))) (q (q (w 0x1ff4026c30112c1 0x53c38789150892 0x2af407387b7161a 0xffc08089370636) (w 0xec3fb858108aa 0x6c56740578002 0x10143c6800d0012 0x449b83ff08aa)) (q (w 0x54402689148013 0x7143fe80e70892 0x160422a8009080e 0xec02b87f70ff2) (w 0x4a400840098002 0xd0c0cc8c548037 0x72c68b404d8b02 0x160c573861303ee)))) (q (q (q (w 0x1343fe82a50bae 0x177c2c882e31066 0x11ec47788570382 0xa4c2f783e50a02) (w 0x4432b83a30d32 0x145426881510b02 0x334377840706fa 0x1eda026c00108b2)) (q (w 0x1ffc283842107ce 0x544268804d0e0e 0x101c377837d0b02 0x2400d87f908b2) (w 0x443598307019a 0x26000803b0dae 0x16140d683910a61 0x5dc00886b3060e))) (q (q (w 0xf43ff401b8002 0xa1c359889f04d6 0x1cbc0668177110e 0x199201dc0010022) (w 0x17c0b1836f00b2 0xf6c1a1843b0716 0x306401d80e10ffa 0xb8c3fb84130a2a)) (q (w 0x6c00c804b0ff2 0x1acc44f826b007a 0x5dc44382870022 0xee000872f019a) (w 0x1e7c3af835702c5 0x12c434d821b0ba2 0x2cd41a189db096a 0x1362c0867d031e)))))) (q (q (q (q (q (w 0x89c309859114dd 0x17541db85570d2e 0x7b41e3811d0d16 0x1ff41ca85830856) (w 0xa4c2f78803009a 0x4414084310cae 0x8fc2ae404d8002 0x1b4414d40578bfe)) (q (w 0x171412781870872 0xf4c5c080570b32 0xf6c070849314ee 0x1c2c40187ff0b5e) (w 0x14542718581009a 0x4432b86b30826 0x136004803b0502 0x62438188a10ff9))) (q (q (w 0xdf42188803099e 0x101c06684590dde 0xf2a02bc0010b02 0x1ff41ae818f026a) (w 0x9b441f40598862 0x50c00686ed015a 0x1fc066886f1072 0x42f0868b10d2)) (q (w 0xcd41fb83d680bb 0x174069885b0882 0x1642f083cb0676 0xfb4283807f0bbe) (w 0x133c21087b702aa 0x160402b88030ffe 0x116420386ef06fa 0x19f4140804d0ff2)))) (q (q (q (w 0xec0668009060e 0x61c6ec40098002 0xa2201dc29b053e 0x136000826d018e) (w 0xe2c0b180150cc9 0x10ec070834306de 0x1fbc04087ed07b6 0x9ac171803d0036)) (q (w 0x227c14388870ff2 0x33444e804b0abe 0x4435984130a2a 0x643fb800102ee) (w 0x1a540668024802b 0x1fdc3f180198002 0x243f1401b8012 0xaf401587fc804b))) (q (q (w 0x39444a402b8002 0xaf40be802b1006 0x413480e90abe 0x6e00d80250ff2) (w 0x6d423d88571005 0x17d422c82e30246 0x6c015c0010d66 0x54008802501d2)) (q (w 0x1f82004c0010012 0xaec0e881d50452 0x112008c0010346 0x43974015849a) (w 0x3403489748037 0x19cc1c781e8804b 0x7640ea843f033e 0x19ca01ec00100ca))))) (q (q (q (q (w 0x1a44b681d50342 0x24cc01e800d004a 0x1bac0f4403d8002 0x11e41ca85d9050a) (w 0x2418388370cfe 0x1eda022c0010b52 0x9465480650f5e 0x20c1de83071266)) (q (w 0x4004858902ee 0x12e000872f1002 0x19cc17a80150049 0x12c1a8876d1266) (w 0x241838083077a 0x42c4872f02ee 0x2b9c09886e8802b 0x23bc0e084b303ba))) (q (q (w 0x1fd40df83850ec6 0x1a644de84e30a2a 0x432025c0091002 0x1b6c14e40578012) (w 0x1a7a02cc62d0c46 0x2c406480c3006a 0x189420b40358002 0xe5c4c6805d8636)) (q (w 0x191c32881910a66 0x40048307051e 0x2c341bf8a2a80c7 0x292c01680f11596) (w 0x242c2a2841d082e 0x14bc321850b0636 0x243fa83070a5a 0x7c2016c001031e)))) (q (q (q (w 0xf341ee87b7029e 0xdf423b86ca80d3 0x7c410a81430c16 0x52c3db814100fa) (w 0x1a603484f50292 0x1e24030810f1985 0x53c03e807790c2 0x39c1e683dd0f6e)) (q (w 0x1f41f780768107 0x13d40a4814b0f6e 0x39c03483770106 0x8e403081b280d3) (w 0x1edc0a0807d10c2 0xc040a485bf079a 0x24ac37184ed0a4a 0x1ff40c7805918ee))) (q (q (w 0x17429940778b02 0x41838887101a 0xb0c1f784aa80bb 0x51c0a1830108e2) (w 0x52c3db814100fa 0x1b1c04184f50292 0x12bc02e806906f6 0x19cc17a802d00ee)) (q (w 0x63c02c806305ee 0x138c1838b830ffa 0x39c2d480371956 0x160402b8763006a) (w 0x400487f50cb6 0x1b841b284ec805b 0x36c1d4829b0a06 0x16c12c87110e52))))))) (q (q (q (q (q (q (w 0x63c0b681c30d3e 0x1663b185810cb6 0x1764339828b0a9d 0x1ff40228231106e) (w 0xd4016815700b2 0x1fd432d80570ec6 0x1f8c02585a9060e 0x32ac14085ef002a)) (q (w 0x560008009006e 0xe1c016c0390ff9 0x243ff857b0e5e 0x161401640358002) (w 0x1cbc2bd8035007a 0x1ffc3f1830702ee 0x25c085402d8002 0x2244605803b0e56))) (q (q (w 0x2c2458584b31196 0x1f04477859b0ec6 0x138c40081bf092a 0x1fd432d818107b6) (w 0x96444540358502 0x63c17c869f1596 0x196c3b1857d083e 0x107405a82368073)) (q (w 0x63401f829a8077 0x1b84485871301a2 0x330458587830db2 0xec192831d0ef2) (w 0x1d8c5c084b30072 0xf6c01a86b300ae 0x1c2432d802d0afa 0x138c28a87f50ffe)))) (q (q (q (w 0xdc1408cab0fc6 0x563fb80150012 0x252016c19f03a9 0x563f180150012) (w 0x24183802f050d 0x243fa402f8002 0xe600080e2806b 0xa2201fc00102f5)) (q (w 0x414340458002 0x15e00080c28097 0x33a02cc0010191 0x4136405b8002) (w 0x18e000816880bb 0xb5a034c0010521 0x418340778002 0x20e000826880fb))) (q (q (w 0x5f2042c00104d5 0x40bf40878002 0x22e00083368113 0xffa047c00106cd) (w 0x42ce40958002 0x266000866e812f 0x206a04dc0010ce5 0x43e4409d8002)) (q (w 0x28e0008896813f 0x1c7a052c001015d 0x445240ab8002 0x2be00088a8815b) (w 0x22ba059c0011155 0x416840b58002 0x2e600085ea816f 0x33205dc00109d5))))) (q (q (q (q (w 0x407440bd8002 0x30600086be817f 0x127a061c0010c31 0x42af40c58002) (w 0x32600080fa818f 0xaf2065c0011135 0x432f40cd8002 0x3460008176819f)) (q (w 0x48a069c00102e9 0x40b740d58002 0x366000893481af 0x73206dc0011265) (w 0x405040e18002 0x38e000896c8143 0x94206fc00101bd 0x433140e58002))) (q (q (w 0x3be00080f881d3 0xe1a078c0010ecd 0x408040f38002 0x6000821081eb) (w 0x9404d80650059 0x1f400d80db005e 0x115c054402d81a2 0x543fb87f90f26)) (q (w 0x1ffc01a88191002 0xb8c068826e8153 0x7641598085007e 0x6c06d802500ca) (w 0x1624068853700fa 0x1fe2012c0350152 0x5440e44065802a 0x39c266833b1262)))) (q (q (q (w 0x2a622b85370b2e 0x2a407cc0090419 0x963ff802500ca 0x135c38780890665) (w 0x160c22b80e7099a 0x943fe8691014e 0xd400f87f700ca 0x1b14017402580ca)) (q (w 0x6c0b38585007a 0x3ca017c07d01a2 0x1ffa01ec0090036 0x21d2012c7e3004a) (w 0x115c01680e101ce 0x2004032807d0036 0xb6400802f002a 0x104407580f10019))) (q (q (w 0x18a42a0833b0892 0x170445a86e5095e 0x544463845c8113 0x115c00d87070b2e) (w 0x17bc35980650dae 0x219a016c02d004a 0x1943fe85c10e36 0x2ea053c02d004a)) (q (w 0x1334013870f09ae 0x115c348851101ce 0x9e4008065014e 0x2a6121823f0eb1) (w 0x1edc4ce80e71095 0x1a4422b81510e0e 0x10842f786d70d66 0xb403e857d014e)))))) (q (q (q (q (q (w 0x9e012802700ca 0x192016c05d0019 0x2092013c02701f2 0xa0200fc037003e) (w 0x7f400a801f004e 0x7aa00fc009004e 0x16402040278602 0xbc01e40418e1e)) (q (w 0x222017c0250bde 0x20401787ed004e 0x36c01b8cab0492 0x17bc03e80d10036) (w 0x115c2188009004a 0x9e00a801f0fd2 0xbe29b81c9108d 0x1ed401780410fd9))) (q (q (w 0x13343f98457038e 0x9c2bf815101ce 0x5400f87e9004a 0x942f780090016) (w 0x2400a801f11e2 0x2cc06d800c8017 0x2c15f80d100fa 0x7e00580ef002b)) (q (w 0x142ad80110029 0x1fdc00580a101a2 0x822002c035003e 0x2421887fd0ada) (w 0x16002800b017e 0xb8c04d858f1001 0x23c04380b10116 0x3dc05780cd0362)))) (q (q (q (w 0xd400287f70d2a 0x2bfa002c00b00fa 0x25422a80e717ea 0x142028077017a) (w 0xcec56a87fc8013 0x2c34224801b0006 0x3d422a80e70012 0x1fec3f187f50fee)) (q (w 0x34c0224003800a 0x1fda004c07700b6 0xe00187f50032 0x1c5c09981270d41) (w 0x18c109873b0e86 0x5c0fc82e30136 0x1844472809d171e 0x1ec47b80b51002))) (q (q (w 0x1fe424687fb0036 0x6ec45d400b800a 0x1b0c56b83710076 0x1d8c0fc81610a32) (w 0x23dc41485791206 0x19dc246800b0aee 0xc3fc87e30ff6 0x35c0f4400b800a)) (q (w 0x15c052804b05ba 0x2662008c0e3001a 0x1240f281070816 0x340c1844908a2) (w 0x26c02c80c30116 0x36406080df011e 0x140348695019a 0x5e05a8800802b))))) (q (q (q (q (w 0x1fec07780110136 0x1a5406c8001019a 0x21044814011800a 0x7e002848d0ff6) (w 0x7c2578015002d 0x3b400083010022 0x143fd8695019a 0x1fdc00580030ff2)) (q (w 0xb4c18285628003 0x23a001c677056e 0x10c4046400b81da 0x4400800f0002) (w 0x4409480008023 0x1fec2bb82088003 0x25c0c14011800a 0x5e12581d6802b))) (q (q (w 0x1fea000c0010ff1 0x37408d401f800a 0x842a64025822a 0x54407380ad0232) (w 0x8600084570036 0x4400845703dd 0x25ac02a8864804f 0x1ff412f870f0fea)) (q (w 0x39c2cb833b14be 0x842bb84cd02a2 0x115c00f86770526 0x1fd2017c0010fee) (w 0x1f8c00c80cd018a 0x7c3ff8027005e 0x2f401240198fee 0x834012c15108b2)))) (q (q (q (w 0x6c00c84310002 0xbe2188052804f 0x2dbc08a80c90459 0x116405e81510236) (w 0x201ac00500ee 0xee00c802f805e 0xf600c8cdb003d 0x14f4001801d0e31)) (q (w 0x7c2bb8759198e 0xba416a40038032 0xc0c131884d0a4e 0x7c24d86990006) (w 0x116405e886c8007 0x12ec0b08d10803b 0xc8414d8c75097a 0xc182818714f6))) (q (q (w 0x126c01e869907e6 0xe00f80190d02 0x1f8c00185a1032d 0xe01d801f004e) (w 0x400180cd0069 0x6401384310022 0x1400a80448007 0x5600d80248023)) (q (w 0x30a41a984f71329 0x26c02c80c3001a 0x36400580df0182 0x422b869501da) (w 0x1fda005c0cd00d2 0x28e43f140198042 0x8600f80030032 0x23dc19d8bb312d5)))))))) (q (q (q (q (q (w 0x133407385970e1e 0x115c06587f502a2 0xc2b988010ffa 0x1fdc0028001003e) (w 0x2002000c0210032 0x63fb80010016 0x4001851b0ff5 0x146c00f4001800a)) (q (w 0x2c01780008017 0x8bc55c40018006 0x27c4a24003827a 0x1a3c03b80bd001a) (w 0x35c156808a8017 0xad41588043061a 0x1dc004800b0346 0x2e34782bf0106))) (q (q (w 0xfc00680430559 0xafc0418077009a 0x340cf80168033 0x17406b80d303d2) (w 0x44014017810a 0x2ccc1e78002803f 0xe000850d00be 0x247405584af0259)) (q (w 0x26417182d90dfa 0x34c00b80e9001a 0x75c0ec81e9034e 0x161c34585d501ca) (w 0x27c00187fd088e 0x3c03b80bd00d6 0x1ec3fd806d0fee 0x1ffc3db82570926)))) (q (q (q (w 0x4c654801b000a 0x7c03687f70fc6 0x2b0424980ce8007 0x164c58885f70432) (w 0xf6c3fb87fb0026 0x1b40fe80030af6 0xe0008005003e 0xc0fe80150ff1)) (q (w 0xba46e240038002 0xc3406b80188027 0x1a3c4a48c03056a 0x2615f80830012) (w 0xc00485130015 0x4002801f03fa 0xc20980368007 0x13ec4054003803e))) (q (q (w 0x184026800c8013 0x2e03b810f00ce 0x19c030802d0021 0xcaa00ac003021e) (w 0x1dc1168aff008e 0x18140284017800a 0xe6c048883b199a 0x1a2c05e83c500f2)) (q (w 0x24a00cc3ef0baa 0x48421681410736 0x6400684090156 0x2f442d811100ee) (w 0x484055401987de 0xf14049800d0282 0xdf41f78019073e 0x216c2ea868b125e))))) (q (q (q (q (w 0x9541f78072801b 0x2ac0f081428033 0xdf426c80b908e2 0x3443880190672) (w 0x36002885b017a 0x341bb83e900e9 0x340058016801b 0x2e2ea868b017a)) (q (w 0x6619880710065 0x6bc037876f0aa5 0x1d4c5d688710282 0x1364356892f10d2) (w 0x1754345835906fa 0x1e2200dc003000e 0xfa4270807f10d2 0x2c03380190036))) (q (q (w 0x2e2ea868b017a 0x1dc0068015002d 0x362ea868b017a 0x6bc48086050aa5) (w 0x6c1f788610126 0x1c2ea868b06b2 0xe4018800310e2 0x2c00680230052)) (q (w 0x32a43fe87b7029e 0x1fdc007880119b6 0x1fec3f1806d0ff2 0x1e00f80050006) (w 0x40038293016d 0x1e3ff800103fa 0x116400e886f0be1 0x1fd4027801e8017)))) (q (q (w 0xc340044007800e 0x4406a893f0c3a 0x33406f802b012e 0x1dc05e8459018e) (w 0x26001868f0106 0xa003c0070ffd 0x18a428f400d8afa 0x4c4a3893b07a6)) (q (w 0xf6c588823f0926 0x196400687f90802 0x1fdc00788010b26 0x1c0fe801f00da) (w 0x1400080030ff6 0x23 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,127),(1,40),(2,229),(3,917588),(4,1148541614333288573),(5,8301994182363233534097),(6,925801),(7,16980287575),(8,1835092),(9,68727262249019),(15,254),(27,2089172),(54,2089175),(81,125358822826131),(84,1819516375757365289),(94,1745045),(254,14228111444),(272,4612194985665198686249),(431,222660030251014),(505,47832447131655),(835,534854476883387255873524768828),(913,47832917008403),(1069,1237124),(1165,508966138500735024),(1258,62129655119889),(1279,131951059410985),(1333,567488191557648428),(1426,83017289097254),(1603,38085258954455229361668140),(1645,463926292795285545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x2c391835f10b5 0x8fc05489ff14d6 0x405e80070bde 0x2c9400540158006) (w 0x321c3db81870446 0x54110891b13aa 0x116434380a305e2 0x164c00983f3017a)) (q (w 0x1964003800d19b6 0x200400280010006 0x1fdc00881fd001e 0x43fd801f00da) (w 0x243f14003800a 0x3c40080110006 0x7f400f806d0fee 0x7a000c4130002))) (w 0x1006e 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h32 h36 h44 h60 h64 h76 h79 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4077 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1105 85),(R u57 Z2080 57),Z2887⟩,⟨(R u79 Z343 79),(R (R Z1312 u28 28) u154 154),(R u14 Z2333 14),(R u57 Z3011 57)⟩,⟨(R u76 Z600 76),Z1553,Z2483,Z3293⟩,⟨(R Z930 u81 81),(R u37 Z1906 37),(R u60 (R u36 Z2667 36) 60),Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4137,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1143 21),Z2156,(R u57 Z2918 57)⟩,⟨(R Z429 u137 137),(R (R Z1365 u28 28) u155 155),Z2361,(R u57 Z3118 57)⟩,⟨(R u79 Z656 79),(R u36 Z1725 36),(R Z2563 u178 178),Z3352⟩,⟨Z969,(R u101 Z1941 101),Z2771,Z3821⟩⟩,⟨⟨(R u1 Z104 1),Z1194,(R (R Z2194 u44 44) u171 171),(R u121 Z2935 121)⟩,⟨(R Z483 u12 12),(R u76 Z1434 76),(R Z2408 u15 15),(R Z3183 u190 190)⟩,⟨(R u79 Z771 79),(R u36 Z1772 36),(R Z2615 u179 179),Z3493⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1996 101),Z2811,Z4018⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1245 57),(R u37 Z2284 37),(R u57 Z2952 57)⟩,⟨(R u76 Z542 76),Z1496,(R u79 Z2428 79),Z3231⟩,⟨Z899,(R u36 Z1821 36),(R u36 Z2650 36),Z3560⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2031,Z2849,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u121 Z2100 121),Z2900⟩,⟨(R Z376 u136 136),Z1336,Z2340,(R u57 Z3015 57)⟩,⟨(R u76 Z605 76),(R (R Z1577 u15 15) u32 32),Z2487,(R (R Z3315 u96 96) u124 124)⟩,⟨Z942,(R u37 Z1911 37),Z2686,Z3703⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1157 85),Z2166,(R u57 Z2923 57)⟩,⟨(R u65 Z446 65),Z1376,Z2372,(R u121 Z3137 121)⟩,⟨(R u14 Z674 14),Z1729,Z2586,Z3424⟩,⟨Z980,(R u37 Z1961 37),Z2790,Z3854⟩⟩,⟨⟨(R u65 Z126 65),(R Z1206 u32 32),Z2218,(R u121 Z2939 121)⟩,⟨(R u76 Z499 76),(R u21 Z1452 21),Z2413,Z3204⟩,⟨Z777,Z1782,Z2626,Z3501⟩,⟨Z1016,(R u101 Z2000 101),Z2815,Z4027⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1265 121),(R u37 Z2296 37),(R u57 Z2956 57)⟩,⟨(R u76 Z546 76),(R u14 Z1510 14),Z2444,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z904 u17 17),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2654,Z3611⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2047,(R Z2855 u117 117),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R Z2112 u97 97),Z2907⟩,⟨Z404,Z1340,(R u14 Z2344 14),(R u121 Z3039 121)⟩,⟨(R u76 Z612 76),(R u79 Z1596 79),(R u121 Z2516 121),Z3319⟩,⟨Z946,(R u101 Z1933 101),Z2753,Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4152,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),Z2170,(R u57 Z2927 57)⟩,⟨Z459,Z1389,Z2383,(R u121 Z3150 121)⟩,⟨(R u14 Z684 14),Z1756,Z2591,Z3430⟩,⟨(R Z985 u81 81),(R u37 Z1972 37),Z2794,Z3871⟩⟩,⟨⟨(R u65 Z130 65),Z1220,Z2222,(R u121 Z2943 121)⟩,⟨(R Z510 u78 78),(R u21 Z1462 21),(R u79 Z2417 79),Z3208⟩,⟨(R u79 (R u76 Z810 76) 79),Z1809,Z2642,Z3517⟩,⟨Z1037,(R u36 Z2017 36),(R Z2830 u53 53),Z4034⟩⟩,⟨⟨Z286,(R u121 Z1277 121),(R u101 Z2311 101),(R u121 Z2980 121)⟩,⟨Z554,(R u14 Z1520 14),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3247⟩,⟨Z921,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u36 Z2659 36),Z3635⟩,⟨(R u21 Z1079 21),Z2057,Z2862,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u170 170),Z2911⟩,⟨(R u1 Z414 1),Z1358,(R u14 Z2348 14),(R u57 Z3106 57)⟩,⟨(R u76 Z616 76),(R Z1601 u96 96),Z2548,Z3325⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),Z2767,Z3813⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4167,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2188,(R u121 Z2931 121)⟩,⟨(R u14 Z476 14),Z1393,Z2390,(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R u14 Z692 14) u142 142),(R (R Z1761 u97 97) u100 100),Z2600,Z3471⟩,⟨Z990,(R u101 Z1986 101),Z2798,Z3909⟩⟩,⟨⟨(R u36 Z154 36),(R Z1230 u96 96),(R u76 Z2262 76),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1481 85),(R u79 Z2424 79),Z3225⟩,⟨Z894,(R (R Z1813 u97 97) u100 100),Z2646,Z3524⟩,⟨Z1041,Z2025,Z2839,Z4042⟩⟩,⟨⟨(R u79 Z331 79),Z1305,Z2325,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z558,(R (R Z1547 u78 78) u96 96),Z2471,Z3261⟩,⟨Z925,(R u101 Z1891 101),(R u36 Z2663 36),Z3661⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184),(R (R Z4070 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4078 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1106 85),(R Z2086 u33 33),Z2889⟩,⟨(R u79 Z344 79),(R (R Z1314 u28 28) u154 154),Z2335,(R u57 Z3012 57)⟩,⟨(R u76 Z601 76),Z1566,Z2484,Z3298⟩,⟨(R Z932 u81 81),(R u37 Z1907 37),Z2674,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4139,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),Z2161,(R u57 Z2919 57)⟩,⟨(R u65 Z434 65),(R (R Z1366 u28 28) u155 155),Z2366,(R u57 Z3124 57)⟩,⟨(R u79 Z660 79),(R u36 Z1726 36),(R Z2565 u178 178),Z3372⟩,⟨Z970,Z1958,(R Z2776 u53 53),Z3823⟩⟩,⟨⟨(R u65 Z116 65),Z1195,(R (R Z2195 u44 44) u171 171),(R u121 Z2936 121)⟩,⟨(R u76 Z488 76),(R (R Z1442 u96 96) u124 124),Z2409,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u79 Z772 79),(R u36 Z1773 36),(R Z2616 u179 179),Z3495⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1997 101),Z2812,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨Z173,(R u57 Z1248 57),(R u37 Z2287 37),(R u57 Z2953 57)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1500,Z2435,(R (R Z3232 u64 64) u191 191)⟩,⟨Z900,(R u36 Z1822 36),Z2651,Z3603⟩,⟨(R u85 Z1060 85),Z2035,Z2850,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R u121 Z2102 121),Z2902⟩,⟨Z400,Z1337,Z2341,(R u121 Z3036 121)⟩,⟨(R u76 Z609 76),(R u79 Z1591 79),Z2488,(R (R Z3316 u96 96) u124 124)⟩,⟨Z943,(R u37 Z1912 37),(R (R Z2697 u100 100) u124 124),Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1159 85),Z2167,(R u57 Z2924 57)⟩,⟨(R u65 Z449 65),Z1381,(R Z2377 u78 78),(R u121 Z3138 121)⟩,⟨(R u14 Z678 14),Z1732,Z2588,Z3425⟩,⟨Z981,(R u37 Z1969 37),Z2791,Z3866⟩⟩,⟨⟨(R u65 Z127 65),Z1214,Z2219,(R u121 Z2940 121)⟩,⟨(R u76 Z500 76),(R u21 Z1456 21),Z2414,Z3205⟩,⟨(R u14 Z792 14),Z1785,Z2630,Z3503⟩,⟨Z1020,Z2009,Z2823,Z4030⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1268 121),(R Z2299 u173 173),(R u121 Z2977 121)⟩,⟨(R u76 Z547 76),(R u14 Z1517 14),Z2450,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z906 u17 17),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u60 (R u36 Z2655 36) 60),Z3612⟩,⟨Z1076,Z2051,(R Z2856 u117 117),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,Z2117,Z2908⟩,⟨Z405,Z1341,(R u14 Z2345 14),(R u121 Z3040 121)⟩,⟨(R u76 Z613 76),Z1597,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3321⟩,⟨Z954,(R u101 Z1934 101),Z2764,Z3773⟩⟩,⟨⟨⟨Z87,Z4153,Z87,Z87⟩,(R u85 Z1169 85),Z2181,(R u57 Z2928 57)⟩,⟨(R u14 Z465 14),Z1390,Z2385,Z3158⟩,⟨(R u14 Z686 14),Z1757,Z2592,Z3445⟩,⟨(R Z986 u81 81),(R u37 Z1974 37),Z2795,Z3872⟩⟩,⟨⟨Z139,Z1221,Z2250,(R u121 Z2944 121)⟩,⟨Z512,(R u21 Z1467 21),(R u79 Z2418 79),Z3209⟩,⟨(R u79 Z812 79),Z1810,Z2643,Z3519⟩,⟨Z1038,Z2019,(R Z2832 u53 53),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨Z289,(R u121 Z1280 121),(R u101 Z2316 101),(R u121 Z2981 121)⟩,⟨(R u79 Z555 79),(R Z1522 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3258⟩,⟨Z922,(R u37 Z1879 37),Z2660,Z3639⟩,⟨(R u21 Z1080 21),(R Z2058 u100 100),Z2863,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4132,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R (R Z2141 u44 44) u170 170),(R u57 Z2915 57)⟩,⟨(R u1 Z415 1),(R (R Z1362 u28 28) u155 155),(R u14 Z2349 14),(R u57 Z3111 57)⟩,⟨(R u76 Z617 76),Z1712,Z2551,Z3326⟩,⟨(R Z962 u17 17),(R u101 Z1938 101),Z2768,Z3816⟩⟩,⟨⟨(R u1 Z92 1),Z1182,(R (R Z2191 u44 44) u171 171),(R u121 Z2932 121)⟩,⟨(R u14 Z477 14),Z1422,Z2394,(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R u14 Z695 14) u142 142),Z1765,Z2606,Z3488⟩,⟨Z992,(R u101 Z1987 101),(R Z2802 u117 117),Z3914⟩⟩,⟨⟨(R u36 Z157 36),Z1235,(R (R Z2270 u100 100) u124 124),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1482 85),Z2425,Z3226⟩,⟨Z896,(R (R Z1814 u97 97) u100 100),Z2647,Z3525⟩,⟨(R u21 Z1044 21),(R u36 Z2028 36),Z2840,Z4043⟩⟩,⟨⟨Z332,(R (R Z1309 u28 28) u154 154),Z2329,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u76 Z596 76),(R (R Z1549 u78 78) u96 96),Z2477,Z3262⟩,⟨Z926,(R u101 Z1895 101),(R u60 (R u36 Z2664 36) 60),Z3663⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R Z2882 u184 184),(R (R Z4071 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4114,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1107 85),(R u121 Z2093 121),Z2892⟩,⟨(R Z349 u69 69),Z1325,(R u14 Z2336 14),(R u57 Z3013 57)⟩,⟨(R u76 Z603 76),Z1571,Z2485,Z3304⟩,⟨Z936,(R u37 Z1908 37),Z2677,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1154 u151 151),Z2164,(R u57 Z2921 57)⟩,⟨(R u65 Z437 65),Z1369,Z2367,(R Z3129 u53 53)⟩,⟨(R (R Z669 u69 69) u78 78),(R u36 Z1727 36),(R Z2567 u178 178),Z3385⟩,⟨Z971,(R u37 Z1959 37),(R Z2777 u53 53),Z3824⟩⟩,⟨⟨(R u65 Z117 65),Z1201,Z2198,(R u121 Z2937 121)⟩,⟨(R u76 Z489 76),Z1447,Z2411,Z3199⟩,⟨(R u79 Z773 79),(R u36 Z1774 36),(R Z2618 u179 179),Z3496⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1998 101),Z2813,Z4025⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1251 57),(R u37 Z2290 37),(R u57 Z2954 57)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u14 Z1506 14),Z2437,(R (R Z3233 u64 64) u191 191)⟩,⟨Z901,(R u36 Z1825 36),(R u60 Z2652 60),Z3608⟩,⟨(R u85 Z1062 85),Z2045,Z2851,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4122,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z2903⟩,⟨Z401,Z1338,(R u14 Z2342 14),(R u121 Z3037 121)⟩,⟨(R u76 Z610 76),Z1592,(R u57 Z2490 57),Z3317⟩,⟨Z944,(R u37 Z1913 37),(R (R Z2698 u100 100) u124 124),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1166 85),Z2168,(R u57 Z2925 57)⟩,⟨(R u65 Z450 65),Z1384,(R Z2380 u78 78),(R u121 Z3143 121)⟩,⟨(R u14 Z681 14),(R Z1737 u33 33),Z2589,Z3427⟩,⟨Z982,(R u37 Z1970 37),Z2792,Z3868⟩⟩,⟨⟨(R u65 Z128 65),Z1215,Z2220,(R u121 Z2941 121)⟩,⟨(R u76 Z501 76),(R u21 Z1458 21),(R u79 Z2415 79),Z3206⟩,⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R Z1791 u33 33),Z2639,Z3505⟩,⟨Z1031,Z2011,Z2824,Z4032⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1271 121),(R u101 Z2304 101),(R u121 Z2978 121)⟩,⟨(R u76 Z548 76),Z1518,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3241⟩,⟨(R Z908 u17 17),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u60 Z2656 60),Z3613⟩,⟨(R u21 Z1077 21),Z2052,(R Z2858 u117 117),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),Z2135,Z2909⟩,⟨Z406,Z1353,Z2346,(R u121 Z3041 121)⟩,⟨(R u76 Z614 76),(R u79 Z1598 79),Z2541,Z3322⟩,⟨Z956,(R u101 Z1935 101),Z2765,Z3774⟩⟩,⟨⟨⟨Z88,Z4163,Z88,Z88⟩,(R u85 Z1170 85),Z2183,(R (R u57 Z2929 57) u185 185)⟩,⟨(R u14 Z466 14),Z1391,Z2387,Z3166⟩,⟨(R u14 Z687 14),Z1758,Z2593,Z3469⟩,⟨(R Z988 u81 81),(R Z1983 u167 167),Z2796,Z3902⟩⟩,⟨⟨Z141,Z1224,(R u76 Z2253 76),(R u121 Z2945 121)⟩,⟨Z528,(R Z1470 u157 157),Z2420,Z3210⟩,⟨(R u76 Z821 76),Z1811,Z2644,Z3521⟩,⟨Z1039,(R u36 Z2022 36),Z2837,Z4040⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1282 u81 81),(R u101 Z2320 101),(R u121 Z2982 121)⟩,⟨(R u79 Z556 79),Z1533,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3259⟩,⟨Z923,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 (R u36 Z2661 36) 60),Z3641⟩,⟨(R u21 Z1081 21),(R Z2060 u100 100),Z2875,(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4133,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1141 21),(R (R Z2143 u44 44) u170 170),(R u57 Z2916 57)⟩,⟨(R u1 Z417 1),(R (R Z1363 u28 28) u155 155),Z2356,(R u57 Z3112 57)⟩,⟨Z618,(R u36 Z1723 36),Z2560,Z3327⟩,⟨Z967,(R u101 Z1939 101),Z2769,Z3817⟩⟩,⟨⟨(R u1 Z102 1),Z1188,(R (R Z2192 u44 44) u171 171),(R u121 Z2933 121)⟩,⟨(R u14 Z478 14),(R u76 Z1423 76),Z2399,(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R u14 Z696 14) u142 142),(R u36 Z1770 36),Z2607,Z3489⟩,⟨Z995,(R u101 Z1988 101),(R Z2803 u117 117),Z3917⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1239 57),Z2276,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1487 85),(R u79 Z2426 79),Z3227⟩,⟨Z897,(R (R Z1815 u97 97) u100 100),Z2648,Z3545⟩,⟨(R u21 Z1046 21),(R u36 Z2029 36),Z2841,Z4046⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1310 u28 28) u154 154),Z2330,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u76 Z597 76),(R (R Z1550 u78 78) u96 96),Z2480,Z3263⟩,⟨Z927,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 Z2665 60),Z3665⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184),(R (R Z4072 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z2896⟩,⟨Z370,Z1335,(R u14 Z2339 14),(R u57 Z3014 57)⟩,⟨(R u76 Z604 76),(R (R Z1574 u15 15) u32 32),Z2486,(R (R Z3312 u96 96) u124 124)⟩,⟨Z941,(R u37 Z1910 37),Z2680,Z3701⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4141,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1156 85),Z2165,(R u57 Z2922 57)⟩,⟨(R u65 Z440 65),Z1372,Z2369,(R u121 Z3132 121)⟩,⟨(R u14 Z672 14),(R u36 Z1728 36),Z2579,Z3412⟩,⟨Z972,(R u37 Z1960 37),(R Z2778 u53 53),Z3825⟩⟩,⟨⟨(R u65 Z118 65),(R Z1203 u32 32),Z2217,(R u121 Z2938 121)⟩,⟨Z495,(R u21 Z1449 21),(R u79 Z2412 79),Z3200⟩,⟨(R u79 Z775 79),(R u36 Z1775 36),(R Z2619 u179 179),Z3500⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1999 101),Z2814,Z4026⟩⟩,⟨⟨(R u76 Z178 76),(R Z1256 u17 17),(R u37 Z2291 37),(R u57 Z2955 57)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1507,Z2439,(R (R Z3234 u64 64) u191 191)⟩,⟨Z903,(R u36 Z1831 36),(R u36 Z2653 36),Z3610⟩,⟨(R u85 Z1066 85),Z2046,Z2852,Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,(R u85 Z1112 85),(R u121 Z2109 121),Z2906⟩,⟨Z403,Z1339,Z2343,(R u121 Z3038 121)⟩,⟨(R u76 Z611 76),(R u79 Z1595 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3318⟩,⟨Z945,(R u101 Z1932 101),(R (R Z2699 u100 100) u124 124),Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1167 85),Z2169,(R u57 Z2926 57)⟩,⟨Z455,Z1388,Z2382,(R u121 Z3144 121)⟩,⟨(R u14 Z683 14),Z1755,Z2590,Z3428⟩,⟨(R Z983 u81 81),(R u37 Z1971 37),Z2793,Z3870⟩⟩,⟨⟨(R u65 Z129 65),Z1218,Z2221,(R u121 Z2942 121)⟩,⟨Z505,(R u21 Z1461 21),Z2416,Z3207⟩,⟨(R u79 (R u76 Z808 76) 79),Z1808,Z2641,Z3506⟩,⟨Z1036,(R u36 Z2016 36),(R Z2829 u53 53),Z4033⟩⟩,⟨⟨Z285,(R u121 Z1274 121),(R u101 Z2310 101),(R u121 Z2979 121)⟩,⟨(R u79 Z551 79),(R u14 Z1519 14),(R (R Z2457 u44 44) u176 176),Z3246⟩,⟨Z920,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u60 Z2658 60),Z3632⟩,⟨(R u21 Z1078 21),Z2053,Z2859,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4129,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R (R Z2138 u44 44) u170 170),Z2910⟩,⟨(R u1 Z408 1),Z1355,(R u14 Z2347 14),Z3105⟩,⟨(R u76 Z615 76),(R u79 Z1599 79),Z2547,Z3323⟩,⟨(R Z957 u17 17),(R u101 Z1936 101),Z2766,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4164,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),Z2185,(R u121 Z2930 121)⟩,⟨Z469,Z1392,Z2388,Z3178⟩,⟨(R u14 Z690 14),(R (R Z1760 u97 97) u100 100),Z2594,Z3470⟩,⟨Z989,(R u101 Z1985 101),Z2797,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z151 36),Z1227,(R u76 Z2256 76),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z532,(R u85 Z1475 85),(R u79 Z2421 79),Z3211⟩,⟨Z883,(R (R Z1812 u97 97) u100 100),Z2645,Z3522⟩,⟨Z1040,(R u36 Z2023 36),Z2838,Z4041⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1288,(R u101 Z2322 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u79 Z557 79),Z1544,Z2465,Z3260⟩,⟨Z924,(R u101 Z1889 101),(R u60 Z2662 60),Z3651⟩,⟨(R u21 Z1082 21),Z2064,(R (R Z2880 u64 64) u184 184),(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),Z2154,(R u57 Z2917 57)⟩,⟨(R u1 Z420 1),(R (R Z1364 u28 28) u155 155),Z2358,(R u57 Z3117 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R u36 Z1724 36),(R Z2562 u178 178),Z3328⟩,⟨Z968,(R u101 Z1940 101),Z2770,Z3820⟩⟩,⟨⟨(R u1 Z103 1),Z1189,(R (R Z2193 u44 44) u171 171),(R u121 Z2934 121)⟩,⟨Z479,(R u76 Z1428 76),(R Z2406 u15 15),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u79 Z760 79),(R u36 Z1771 36),Z2610,Z3491⟩,⟨Z1001,(R u101 Z1995 101),Z2806,Z4017⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1242 57),(R u37 Z2278 37),(R u57 Z2951 57)⟩,⟨(R u76 Z541 76),(R u85 Z1490 85),(R u79 Z2427 79),Z3228⟩,⟨Z898,(R u36 Z1819 36),(R u60 Z2649 60),Z3559⟩,⟨(R u21 Z1050 21),(R u36 Z2030 36),Z2842,Z4048⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1311 u28 28) u154 154),Z2332,(R u57 Z3010 57)⟩,⟨(R u76 Z599 76),(R (R Z1552 u78 78) u96 96),Z2482,Z3292⟩,⟨Z929,Z1905,(R u36 Z2666 36),Z3666⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184),(R (R Z4075 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
