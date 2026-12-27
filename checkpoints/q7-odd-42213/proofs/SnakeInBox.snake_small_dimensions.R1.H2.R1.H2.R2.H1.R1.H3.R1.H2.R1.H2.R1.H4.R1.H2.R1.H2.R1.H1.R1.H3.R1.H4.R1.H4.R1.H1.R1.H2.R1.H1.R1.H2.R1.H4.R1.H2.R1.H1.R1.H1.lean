import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s2506494 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416605713) (lf 6376087635) (lf 3285391)) (node (lf 113261375783055) (lf 33538661785629) (lf 123709957996704) (lf 1867876)) (node (lf 119859250954395) (lf 1026932878649892996) (lf 16040911023) (lf 119859250954395)) (node (lf 95668787273862) (lf 14966989007) (lf 572024230268092478) (lf 95668787273862))) (node (node (lf 11074084997) (lf 434227) (lf 123709890978005) (lf 116558702215196)) (node (lf 46732801122323) (lf 69823350956091) (lf 9003074085041039229092) (lf 46732801122323)) (node (lf 2214830097) (lf 127007083520135) (lf 958563) (lf 2214830097)) (node (lf 8560118009301034123428) (lf 14027448521) (lf 3350935) (lf 8560118009301034123428))) (node (node (lf 11208302727) (lf 6936804533563976614036) (lf 69825498701903) (lf 109963242962996)) (node (lf 14295408773) (lf 139650796044462) (lf 9076870068535266164902) (lf 14295408773)) (node (lf 1008911880453062800) (lf 1044945627757707400) (lf 2023635) (lf 1008911880453062800)) (node (lf 7315234853) (lf 14698586323) (lf 3326251) (lf 7315234853))) (node (node (lf 13490004103) (lf 4094124083) (lf 1144037465621479630) (lf 125357748158536)) (node (lf 10805764245) (lf 55531042054213) (lf 128108608430249) (lf 10805764245)) (node (lf 125905424130181) (lf 14027432133) (lf 16443547829) (lf 125905424130181)) (node (lf 4058562945784431820814) (lf 1098995421161226388) (lf 3244363) (lf 4058562945784431820814)))) (node (node (node (lf 1106053) (lf 106114751783081) (lf 14967070931) (lf 3219847)) (node (lf 7674638256168252850312) (lf 106115557187741) (lf 194620404039779) (lf 2080894)) (node (lf 51129505521685) (lf 56630151028807) (lf 140203773452463) (lf 51129505521685)) (node (lf 22542605918217) (lf 16040845519) (lf 1148555360443547838) (lf 22542605918217))) (node (node (lf 13221666949) (lf 417811) (lf 123709890928797) (lf 126454307012636)) (node (lf 46732801122309) (lf 4362592303) (lf 9003074085041038983332) (lf 46732801122309)) (node (lf 6509830161) (lf 963883583378350214) (lf 1007667) (lf 6509830161)) (node (lf 8560118009301034107016) (lf 15101206733) (lf 3178789) (lf 8560118009301034107016))) (node (node (lf 11208417415) (lf 9002857884217955877012) (lf 8523604059) (lf 1474612)) (node (lf 117110136283269) (lf 292768064666468384) (lf 57731273498665) (lf 117110136283269)) (node (lf 29139809902597) (lf 745551) (lf 2056371) (lf 29139809902597)) (node (lf 15906250925) (lf 14698569875) (lf 3277117) (lf 15906250925))) (node (node (lf 13490004101) (lf 12819341499) (lf 53332689952801) (lf 123159530176596)) (node (lf 828750302433935496) (lf 11953940561512800755716) (lf 15638012073) (lf 828750302433935496)) (node (lf 1026915284316102788) (lf 14832738501) (lf 16577781975) (lf 1026915284316102788)) (node (lf 16040468655) (lf 51682885648406) (lf 3178833) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 97318390276241) (lf 53332555817045) (lf 85771570872336)) (node (lf 3422724115) (lf 106115557073053) (lf 55531981545509) (lf 3422724115)) (node (lf 6936696433977169445004) (lf 56630687948871) (lf 16040730801) (lf 6936696433977169445004)) (node (lf 468400752277356552) (lf 1712209) (lf 3162371) (lf 468400752277356552))) (node (node (lf 2617319431) (lf 1482805) (lf 995415378645057692) (lf 105564391079976)) (node (lf 12147925139) (lf 8523341883) (lf 495453140528414790) (lf 12147925139)) (node (lf 53330676293661) (lf 40136939708425) (lf 549502932790951986) (lf 53330676293661)) (node (lf 1532077) (lf 14027399313) (lf 3211559) (lf 1532077))) (node (node (lf 1122313) (lf 3355754518) (lf 123710025195735) (lf 123158187999296)) (node (lf 5838659603) (lf 106115557105825) (lf 7047258153) (lf 5838659603)) (node (lf 55528894275589) (lf 1794255) (lf 9224480056518695862450) (lf 55528894275589)) (node (lf 15906349229) (lf 522468140014780436) (lf 3227973) (lf 15906349229))) (node (node (lf 13490266249) (lf 12819325083) (lf 53332622934048) (lf 125358687682646)) (node (lf 101165808402568) (lf 125908377215173) (lf 15906480301) (lf 101165808402568)) (node (lf 2751782919) (lf 5436465223) (lf 1702429936633724986) (lf 2751782919)) (node (lf 12819226767) (lf 1108007568553951430) (lf 3318163) (lf 12819226767)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 53332555767837) (lf 139647641436176)) (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 130307766132933) (lf 7748434236364146507923)) (node (lf 6375858209) (lf 118211393167559) (lf 1071986469257216176) (lf 6375858209)) (node (lf 128104447402149) (lf 53331750395921) (lf 3252619) (lf 128104447402149))) (node (node (lf 4764917767) (lf 522450545680990228) (lf 6510338139) (lf 126455112319016)) (node (lf 10537312389) (lf 1040447) (lf 9076870068535266394310) (lf 10537312389)) (node (lf 15100813469) (lf 468418346611163144) (lf 2007251) (lf 15100813469)) (node (lf 3288703013) (lf 6107603027) (lf 3195179) (lf 3288703013))) (node (node (lf 40134926016521) (lf 12416622761) (lf 140202833862863) (lf 139650862661696)) (node (lf 5838659591) (lf 869299194036617376) (lf 128108608659657) (lf 5838659591)) (node (lf 95119098552453) (lf 6241787981) (lf 7852564565) (lf 95119098552453)) (node (lf 3154436111) (lf 121510330671253) (lf 3227975) (lf 3154436111))) (node (node (lf 918828891648401540) (lf 33539064504349) (lf 123709958095056) (lf 126458870415456)) (node (lf 3959660571) (lf 117111747289221) (lf 69826438291503) (lf 3959660571)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 69827176546398) (lf 10847144907794660253702)) (node (lf 1450033) (lf 1108007568553853078) (lf 3244397) (lf 1450033))))) (node (node (node (node (lf 155653) (lf 35737416572945) (lf 14967087323) (lf 3309935)) (node (lf 113261375774854) (lf 11658630518499585654812) (lf 123709823778976) (lf 139653278580836)) (node (lf 1286173) (lf 1026937276964839556) (lf 17114718415) (lf 1286173)) (node (lf 126455515504774) (lf 16040730831) (lf 140203773386943) (lf 126455515504774))) (node (node (lf 13221568645) (lf 3959857203) (lf 123709890977949) (lf 117658213859356)) (node (lf 29139004465157) (lf 4362592303) (lf 8707908163813707907236) (lf 29139004465157)) (node (lf 4362346525) (lf 127008023109831) (lf 958547) (lf 4362346525)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 3178761) (lf 8560081976655523119240))) (node (node (lf 13355786375) (lf 9002857885867424759972) (lf 6510338127) (lf 123157382692916)) (node (lf 14295670933) (lf 1581121) (lf 9076870067985174806694) (lf 14295670933)) (node (lf 1351717) (lf 1044949476249747592) (lf 2023603) (lf 1351717)) (node (lf 7315365933) (lf 14295916691) (lf 3178801) (lf 7315365933))) (node (node (lf 9731907717) (lf 8254890043) (lf 1843297) (lf 126457259802696)) (node (lf 10805764233) (lf 46734143692805) (lf 15638241481) (lf 10805764233)) (node (lf 125906229502117) (lf 14832771277) (lf 16443416757) (lf 125906229502117)) (node (lf 11879702695) (lf 9003002017000365523092) (lf 3260747) (lf 11879702695)))) (node (node (node (lf 1204357) (lf 11879702697) (lf 14967070875) (lf 3277179)) (node (lf 7674638256168252833928) (lf 103916399665309) (lf 15504023779) (lf 7674638256168252833928)) (node (lf 51131384602653) (lf 56630687899719) (lf 16040960209) (lf 51131384602653)) (node (lf 468400752277372964) (lf 14966972559) (lf 1148555359906676926) (lf 468400752277372964))) (node (node (lf 13221798021) (lf 12550840499) (lf 123709890863261) (lf 1277980)) (node (lf 10182836931262867980292) (lf 69823350956079) (lf 1892455) (lf 10182836931262867980292)) (node (lf 6510092321) (lf 1035941177416278150) (lf 811091) (lf 6510092321)) (node (lf 483375) (lf 14027432081) (lf 3227941) (lf 483375))) (node (node (lf 13355901063) (lf 9002857885867424645268) (lf 6376054863) (lf 109964048269376)) (node (lf 7822230220957683957892) (lf 35738289045536) (lf 7047274569) (lf 7822230220957683957892)) (node (lf 55528894308389) (lf 181425459019852) (lf 1859795) (lf 55528894308389)) (node (lf 12684992677) (lf 1744981) (lf 3326269) (lf 12684992677))) (node (node (lf 110512261111941) (lf 12685107355) (lf 53332555735073) (lf 1736788)) (node (lf 87970997764232) (lf 117111747322053) (lf 200118431744044) (lf 87970997764232)) (node (lf 1026919682631049348) (lf 15906480325) (lf 8523833435) (lf 1026919682631049348)) (node (lf 12819226791) (lf 47834259308566) (lf 3178845) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 11879686313) (lf 53332555816989) (lf 105562780467216)) (node (lf 1812127763) (lf 103915996946589) (lf 4280131071041755430980) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 15906709681) (lf 8117414157133615939732)) (node (lf 97318121824421) (lf 53331750412361) (lf 3187075) (lf 97318121824421))) (node (node (lf 4764803079) (lf 33538661720085) (lf 1826911) (lf 109962437656616)) (node (lf 14295408787) (lf 8523341883) (lf 495453140528414758) (lf 14295408787)) (node (lf 53330676293649) (lf 44535120437257) (lf 2023669) (lf 53330676293649)) (node (lf 1532079) (lf 15101206673) (lf 3309863) (lf 1532079))) (node (node (lf 22541129293831) (lf 4161060886) (lf 140202833862875) (lf 125357211287616)) (node (lf 188423) (lf 869299194305118384) (lf 57731139051561) (lf 188423)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 958565) (lf 10773348923201055662084)) (node (lf 3288719399) (lf 522464291522641940) (lf 3260741) (lf 3288719399))) (node (node (lf 7379454313395251101828) (lf 1548349) (lf 53332622835744) (lf 1753174)) (node (lf 101165808386184) (lf 117111478853765) (lf 130307430383788) (lf 101165808386184)) (node (lf 6912548903) (lf 6376005711) (lf 17114816731) (lf 6912548903)) (node (lf 16040583343) (lf 999917328870719638) (lf 3309923) (lf 16040583343)))) (node (node (node (lf 4630683653) (lf 12953460881) (lf 53332555702301) (lf 92369446043676)) (node (lf 1220629) (lf 1564735) (lf 128108474179749) (lf 1220629)) (node (lf 423372451980984342) (lf 127007486189767) (lf 130857723101360) (lf 423372451980984342)) (node (lf 97318121808009) (lf 53331750363153) (lf 3260675) (lf 97318121808009))) (node (node (lf 4765048839) (lf 522446697188851732) (lf 53332690001999) (lf 1376296)) (node (lf 12147990677) (lf 140200686117051) (lf 9076870068535266394278) (lf 12147990677)) (node (lf 12953329809) (lf 468418346611146760) (lf 2007219) (lf 12953329809)) (node (lf 4094042157) (lf 5704933395) (lf 3244331) (lf 4094042157))) (node (node (lf 9740205138888510980100) (lf 12953526441) (lf 140202699612375) (lf 116561655005256)) (node (lf 14429642899) (lf 869298094524989600) (lf 128108608659625) (lf 14429642899)) (node (lf 125905692598437) (lf 7315529805) (lf 7852564533) (lf 125905692598437)) (node (lf 7449468967) (lf 1098999269653364932) (lf 3342663) (lf 7449468967))) (node (node (lf 918828892453707908) (lf 35738221977645) (lf 1013431976714698912) (lf 1835104)) (node (lf 10404369013426366930962) (lf 125907840311429) (lf 1648378493358686254) (lf 10404369013426366930962)) (node (lf 96218610196615) (lf 5302181903) (lf 69827176546366) (lf 96218610196615)) (node (lf 35737416622121) (lf 9076798001593970114710) (lf 3309933) (lf 35737416622121))))) (node (node (node (node (lf 155655) (lf 11215841098488869093392) (lf 16846135515) (lf 3252619)) (node (lf 2951623176328392572936) (lf 11658617006051033448476) (lf 1859683) (lf 1884262)) (node (lf 51129237069837) (lf 1630279) (lf 17114718383) (lf 51129237069837)) (node (lf 1384489) (lf 14966972615) (lf 1148555360443678942) (lf 1384489))) (node (node (lf 13221601413) (lf 3557187603) (lf 121510733455517) (lf 123155772080156)) (node (lf 46731190509573) (lf 532543) (lf 9003056068993060733092) (lf 46731190509573)) (node (lf 6509830173) (lf 118211393151111) (lf 958515) (lf 6509830173)) (node (lf 8560118005452542083208) (lf 123709085556937) (lf 3178773) (lf 8560118005452542083208))) (node (node (lf 10134610055) (lf 9002857885867424759956) (lf 8523620447) (lf 125356405981236)) (node (lf 99516339626117) (lf 35738289143856) (lf 1908841) (lf 99516339626117)) (node (lf 29140078370853) (lf 1044949476249731208) (lf 2056419) (lf 29140078370853)) (node (lf 11879686309) (lf 14698602707) (lf 3244337) (lf 11879686309))) (node (node (lf 92918464454789) (lf 8254906427) (lf 53332690051153) (lf 1638472)) (node (lf 12416458903) (lf 55531042086981) (lf 15638241449) (lf 12416458903)) (node (lf 125906229436549) (lf 15906513101) (lf 17114783975) (lf 125906229436549)) (node (lf 12819243183) (lf 1098999269653250196) (lf 3293515) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 12953460911) (lf 9224371956933029675162) (lf 3309947)) (node (lf 1204243) (lf 106115557138605) (lf 15436906723) (lf 1204243)) (node (lf 103914654638235) (lf 47833655336967) (lf 16040960177) (lf 103914654638235)) (node (lf 468396903785332744) (lf 16040714383) (lf 1148553160883421374) (lf 468396903785332744))) (node (node (lf 1105927) (lf 12148170899) (lf 121510330736797) (lf 139648446742556)) (node (lf 10182981046450943836164) (lf 8523358271) (lf 56631493189671) (lf 10182981046450943836164)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 811059) (lf 35736342732817)) (node (lf 163831125229612) (lf 15101206729) (lf 3309861) (lf 163831125229612))) (node (node (lf 13356032135) (lf 4161159206) (lf 8523604055) (lf 116561118134336)) (node (lf 1237015) (lf 35738154827808) (lf 7047274537) (lf 1237015)) (node (lf 55528088969221) (lf 1695949) (lf 1859763) (lf 55528088969221)) (node (lf 11611185293) (lf 51132995510293) (lf 3350935) (lf 11611185293))) (node (node (lf 11342585993) (lf 16845873339) (lf 53332622934096) (lf 139652204838996)) (node (lf 101165808402580) (lf 125907840344261) (lf 15906676941) (lf 101165808402580)) (node (lf 1368103) (lf 13758931085) (lf 8523833403) (lf 1368103)) (node (lf 11745419407) (lf 51682885550102) (lf 3277149) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 12953460909) (lf 51133398294557) (lf 116557896908816)) (node (lf 3025491222364862709779) (lf 864795044787683500) (lf 4280113054993776934948) (lf 3025491222364862709779)) (node (lf 8117414157133615890572) (lf 12027736546106405347334) (lf 130857723298000) (lf 8117414157133615890572)) (node (lf 101716168335525) (lf 44535523123217) (lf 3195139) (lf 101716168335525))) (node (node (lf 1543626759) (lf 270245118056103956) (lf 53332690034775) (lf 123156577386536)) (node (lf 117108525670547) (lf 516143) (lf 468430992672604198) (lf 117108525670547)) (node (lf 10805813393) (lf 468418346611163204) (lf 2056437) (lf 10805813393)) (node (lf 12483674284) (lf 1728595) (lf 3326247) (lf 12483674284))) (node (node (lf 40134925950983) (lf 106115288703145) (lf 123710025162959) (lf 126456722931776)) (node (lf 5838659591) (lf 869299194305118368) (lf 7047028777) (lf 5838659591)) (node (lf 10773348927599370608644) (lf 1679437) (lf 958549) (lf 10773348927599370608644)) (node (lf 4228259887) (lf 522468140014665748) (lf 3293509) (lf 4228259887))) (node (node (lf 86321394720901) (lf 35738222026805) (lf 53332488618016) (lf 139652339056726)) (node (lf 1269787) (lf 125907571875973) (lf 1957999) (lf 1269787)) (node (lf 56627600613383) (lf 7449747535) (lf 17114816699) (lf 56627600613383)) (node (lf 16040452239) (lf 1108007568553951382) (lf 3342691) (lf 16040452239)))) (node (node (node (lf 4630814725) (lf 7084346957107568115856) (lf 51132995575837) (lf 105563585773596)) (node (lf 29139004465171) (lf 4362592315) (lf 130307497435301) (lf 29139004465171)) (node (lf 423372451980984334) (lf 127008023060679) (lf 130857454665904) (lf 423372451980984334)) (node (lf 128104447385737) (lf 12396576851988690042896) (lf 3293443) (lf 128104447385737))) (node (node (lf 9597689991) (lf 522450545680875540) (lf 69825498701911) (lf 139649252048936)) (node (lf 14295474325) (lf 140200686117039) (lf 8781695141208057757862) (lf 14295474325)) (node (lf 15100813457) (lf 1044949476249747652) (lf 2056439) (lf 15100813457)) (node (lf 7315267629) (lf 5839151123) (lf 3260715) (lf 7315267629))) (node (node (lf 9731907719) (lf 105565532881064) (lf 140202699579599) (lf 117661166649416)) (node (lf 14429642887) (lf 1613893) (lf 15638257865) (lf 14429642887)) (node (lf 99517145063557) (lf 6241755205) (lf 7852433461) (lf 99517145063557)) (node (lf 4228243471) (lf 990909030104334484) (lf 3162443) (lf 4228243471))) (node (node (lf 1171471) (lf 35738221977629) (lf 123709958095008) (lf 139653010145376)) (node (lf 120407060603027) (lf 125908377182341) (lf 17114718439) (lf 120407060603027)) (node (lf 127005338443943) (lf 7449862223) (lf 69827176415294) (lf 127005338443943)) (node (lf 35737416622097) (lf 6376104027) (lf 3342701) (lf 35737416622097))))) (node (node (node (node (lf 141838207991812) (lf 11215908654132681342992) (lf 14832853147) (lf 3187075)) (node (lf 7674566190327676371080) (lf 106115557187765) (lf 6913040483) (lf 139653412798566)) (node (lf 51131384569883) (lf 47834058006599) (lf 140203773452495) (lf 51131384569883)) (node (lf 26940786663461) (lf 16040714439) (lf 1148555360443678910) (lf 26940786663461))) (node (node (lf 11074183301) (lf 483379) (lf 123709890928845) (lf 125354795368476)) (node (lf 46732801187861) (lf 8523358271) (lf 9003074083391570215076) (lf 46732801187861)) (node (lf 4362346513) (lf 127008023044231) (lf 1007699) (lf 4362346513)) (node (lf 8560118009301034123400) (lf 14027432137) (lf 3326235) (lf 8560118009301034123400))) (node (node (lf 11208351879) (lf 9002839869819446395028) (lf 6376087639) (lf 126455917625396)) (node (lf 117108525670533) (lf 35738289143840) (lf 7047274597) (lf 117108525670533)) (node (lf 55528357437477) (lf 647245) (lf 2056403) (lf 55528357437477)) (node (lf 12685025453) (lf 14430134419) (lf 3244349) (lf 12685025453))) (node (node (lf 11342520453) (lf 4501284810151336230938) (lf 53332690051105) (lf 139651399532616)) (node (lf 12416376969) (lf 55531042021381) (lf 128108474212521) (lf 12416376969)) (node (lf 810742502202318980) (lf 14027432077) (lf 17114783959) (lf 810742502202318980)) (node (lf 11879702671) (lf 1761367) (lf 3342667) (lf 11879702671)))) (node (node (node (lf 9798992004) (lf 106114751766697) (lf 1810525) (lf 3342715)) (node (lf 1543675923) (lf 106115557138589) (lf 1876069) (lf 1543675923)) (node (lf 121508719763613) (lf 56629748359175) (lf 16040927409) (lf 121508719763613)) (node (lf 468400752277372936) (lf 8781650092566125265038) (lf 9408965512754617893054) (lf 468400752277372936))) (node (node (lf 1543577607) (lf 12550824083) (lf 1008927827197264028) (lf 98967321215016)) (node (lf 10537312403) (lf 516155) (lf 61029808136231) (lf 10537312403)) (node (lf 53328528777233) (lf 1646665) (lf 679987) (lf 53328528777233)) (node (lf 1433773) (lf 123709085524113) (lf 3326245) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 4161159190) (lf 8523604047) (lf 117660629778496)) (node (lf 188435) (lf 106115691421857) (lf 7047258185) (lf 188435)) (node (lf 55528894341157) (lf 1794253) (lf 1728691) (lf 55528894341157)) (node (lf 15906218149) (lf 522468140014780484) (lf 3178821) (lf 15906218149))) (node (node (lf 13490069641) (lf 12819325107) (lf 436900847076114464) (lf 123159664394326)) (node (lf 101165137297544) (lf 112713432342661) (lf 15906676909) (lf 101165137297544)) (node (lf 3154452519) (lf 15906611405) (lf 8255135803) (lf 3154452519)) (node (lf 16040452263) (lf 122609976533143) (lf 3342685) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 12953460905) (lf 53332555767885) (lf 1179664)) (node (lf 10403111059) (lf 864795044787617948) (lf 4280131071041755185188) (lf 10403111059)) (node (lf 6375612439) (lf 12027736550504854511622) (lf 130857723297968) (lf 6375612439)) (node (lf 92919941079177) (lf 53331750395977) (lf 3227907) (lf 92919941079177))) (node (node (lf 2617434119) (lf 522450545680990244) (lf 69825498701915) (lf 125355600674856)) (node (lf 117110136283283) (lf 8523341871) (lf 495453140528185382) (lf 117110136283283)) (node (lf 12953329821) (lf 468414498119122952) (lf 2007267) (lf 12953329821)) (node (lf 1417261) (lf 5839167571) (lf 3162411) (lf 1417261))) (node (node (lf 40134925950981) (lf 12953526453) (lf 140202833862871) (lf 1572928)) (node (lf 712727) (lf 869299194305052832) (lf 15638257893) (lf 712727)) (node (lf 99517413531813) (lf 5436448837) (lf 958517) (lf 99517413531813)) (node (lf 7449485359) (lf 121510330785941) (lf 3211591) (lf 7449485359))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 123709890896033) (lf 125359358771296)) (node (lf 1946378259) (lf 125908377247941) (lf 69826438291535) (lf 1946378259)) (node (lf 6912598055) (lf 6375989319) (lf 16846119099) (lf 6912598055)) (node (lf 8781505959783715618958) (lf 1108003719927611542) (lf 3178861) (lf 8781505959783715618958)))) (node (node (node (lf 10000343173) (lf 1466419) (lf 12839366271999406604316) (lf 109961632350236)) (node (lf 46731190509587) (lf 4362592315) (lf 9003074085041039229124) (lf 46731190509587)) (node (lf 1318945) (lf 118210990497927) (lf 129757943038128) (lf 1318945)) (node (lf 6789194545579406164104) (lf 123709085573321) (lf 3326211) (lf 6789194545579406164104))) (node (node (lf 10134560903) (lf 101716973625493) (lf 6510338135) (lf 105565196386356)) (node (lf 12147925125) (lf 105565935583406) (lf 9076843046387410583718) (lf 12147925125)) (node (lf 15101075617) (lf 936859236700815496) (lf 2023651) (lf 15101075617)) (node (lf 4094009381) (lf 14430150867) (lf 3309867) (lf 4094009381))) (node (node (lf 11342520455) (lf 4228358203) (lf 1008928926708973774) (lf 123158724870216)) (node (lf 117657878806662) (lf 46734412161093) (lf 15638257833) (lf 117657878806662)) (node (lf 125906229469349) (lf 7315628109) (lf 16443547861) (lf 125906229469349)) (node (lf 7449600047) (lf 1098999269653364884) (lf 3195211) (lf 7449600047))) (node (node (lf 95667176464518) (lf 35738221912093) (lf 1013431976714698912) (lf 126459138850916)) (node (lf 102265051635858) (lf 954875284611965060) (lf 16040911055) (lf 102265051635858)) (node (lf 127004935774343) (lf 14027448519) (lf 69826371108926) (lf 127004935774343)) (node (lf 35737416605737) (lf 8255152219) (lf 3211631) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2e09182a5058d 0x906120853b0495 0xfa2062c0c502ba 0xaf40da424b876e) (w 0x149c2be42bb8576 0xa3c12b82448d1b 0x159c22e83f08d1f 0x12d429682508d23)) (q (w 0x1a5618583ec8d27 0x128e25185370951 0x6b415b816f0499 0x16642d485bb02a6) (w 0x1c2c885970b26 0x15042a385848953 0x1a66294824e8d2f 0x14bc1f4469b8afa))) (q (q (w 0xf9429c83dc8d3b 0xf96110824e87bb 0xedc1e8469f81ae 0x1a8e2b383f48d43) (w 0x1a961db80d707d5 0xfce1f9854107f1 0xf821fcc4550632 0x1aa606486a785e6)) (q (w 0x1aae12c82570c61 0x177a356c0c307bd 0xeb423c46af8c12 0x1ace18f804e8d63) (w 0x127a35ac52b0929 0xc741fb46b789ce 0x1aee110823a8d73 0xf6a1eac55507a9)))) (q (q (q (w 0x158c35646bd85d6 0x1afe18f83f28d5b 0x1afa360c2a70af9 0x131c33b46c388ae) (w 0x1b1e0ab81b48d8b 0x1aea364c20f0369 0x76412646bb8aae 0xbac1ee41d983ba)) (q (w 0x1b2e1d6848283bb 0x8d611e85250469 0xd2c2df85f10bc9 0x8b4122423d835a) (w 0xc7c0074525816e 0x6b42d085c08d9b 0x1b3e1df83de8b83 0xd0a368c52d0929))) (q (q (w 0x6d2369c34106c2 0x2d41ee46d5838a 0xb2a05ac2eb085a 0x4fc31f46d7854e) (w 0x121c24a463f8c86 0x4e409b86508c87 0x1afe22886be8db3 0xf4a2b5c56b0af9)) (q (w 0x16fc0d646db8a5e 0x9a40f582c08b7f 0x100c1b483528dbb 0x1b7e2408483070a) (w 0x3f61e480fd0819 0x3ca370c68d07d1 0x1b9609b86e38176 0x1b9e2748217034d))))) (q (q (q (q (w 0x772374c4050aa1 0x1bc07546eb885a 0x1bbe153824c8ddb 0x1bc6066809b01dd) (w 0x1292379c0b901e5 0x15dc2a846f585e2 0xd2c35785fe8aa3 0x14a4360457789f6)) (q (w 0x1abe30285968bff 0x1782360c0070b76 0x1abe1a580070d5e 0x8da363c6c7048d) (w 0x18142f046f78442 0x1bee13982c88df3 0x167a37ec2210499 0x8b404c459f8b42))) (q (q (w 0xf3c29584928b43 0x1c060a5818a8dff 0xf42381c2a70df9 0x1c162ae8419014e) (w 0x1c1e0a584d30929 0x145c1bf84f106a5 0x72428a47098a3a 0x1454279870b8a3a)) (q (w 0x1c3e2ba81b48e1b 0x1a388c2e1079d 0xf422cbc5990b2e 0x13ca2ccc23b0a5e) (w 0x1c4e28b851d06ca 0x6b238ac17d0369 0x16ec0d646c18d82 0x1c5e296824c8b77)))) (q (q (q (w 0x6d22f0c5e10695 0xa2c0da4719850e 0x9b4363428b8526 0x8440da42938a92) (w 0x157436d823a8423 0x1c6e0e582448d8f 0x15f238ec0750229 0x105c1e7471f8a52)) (q (w 0x164c2c880068e43 0x18ac20c83d08b23 0x1c8e20c84708b27 0x94a392c2dd079d) (w 0x8841284727854a 0x1cae17e84a48e53 0x21a396c4330d45 0xa9437e472f80c6))) (q (q (w 0x1cce04d83d08e63 0xfd239ac12508e1 0x1d43974737877e 0x1ce603880f28e5f) (w 0xf8238cc28d0e31 0xd9428b473b877e 0x14ac258473d8a3a 0x11541f8473f87d6)) (q (w 0xf1422883f08e83 0xb6c0e282408e87 0xa2414881b4838b 0x1d162ac83d28513) (w 0x8f23a3c4870965 0x91a3a4c4f709f2 0x1d2e05f80f30042 0x12023a6c20d05b1)))))) (q (q (q (q (q (w 0x1154240474f8746 0x108c23e47518746 0x1134344475388a2 0x7c07647558ce6) (w 0x103c1ee475781e2 0x135426686628eb3 0x7ac02481808eb7 0x1b560f286d48ebb)) (q (w 0x161a3afc0c307c1 0x1d862b284c30a8a 0x153629b854d048d 0x1d8e2b183bf0ebd) (w 0xfca2cfc59f000d 0x15a425f476588ae 0xcea3b3c48b09ae 0x6cc14b476980b2))) (q (q (w 0x15840b282468ed7 0x1c6e38d82468edb 0x37a3b7c4570d45 0x12d23b8c00b0012) (w 0x1c3c2c34773890e 0x1dde17881688eeb 0xd0a3bcc24707c2 0x11f23bdc3ad09ba)) (q (w 0x6cc14c477d8866 0x122c25c41b3835e 0x1e0601183e08eff 0x1c3a3c1c3210ef5) (w 0x1e162c685890a0a 0xba41a586f90ba1 0xa3410a82da8ba3 0x162c29e858c8df3)))) (q (q (q (w 0x199417086808b17 0x37e11680de8b1b 0x1b92347c0bb0d1d 0x157c37a46e584ae) (w 0x1cbe09a872e8deb 0x1d7a395c55f0e55 0x156c383475f8ac6 0x1c9e06b87268e0f)) (q (w 0x1a149c5350525 0x1654003459d8b3a 0x1e2cd80068b2b 0x6b22cdc5b70359) (w 0x16f40d645b78b72 0x16e62ee834a835b 0xd2a2dec5df0695 0x17941a545dd8bc6))) (q (q (w 0xd2e2f3834a8bbf 0x12222f1c5f50911 0x182c2b844898be6 0x179e30785708bcb) (w 0x166a2b8c60d0ae1 0x181c2dc459b8c0e 0x165630485948b73 0x16f22dbc6090b6d)) (q (w 0x18142d545bd8c12 0x176630285d88b57 0x1a2e9c6010ba5 0x18040d640078c02) (w 0x177630085dc835b 0x16722eac5f10ba9 0x17c42ef459d8be2 0x16be2e685ae8bbf))))) (q (q (q (q (w 0x16d22d3c5cd0b4d 0x17342e545b58b9a 0x1736296823a8b97 0x8da2f8c2a50d3d) (w 0x1e0a2f9c14b0da2 0x9f431545f580c2 0x135426886608c03 0x89411186c08c0b)) (q (w 0x138c17883448c0f 0x5a2305c3ad0c13 0x1836123871b0042 0xd122f9c55b0be5) (w 0x183e27183ad05ea 0x1b4615280d7049d 0x128411584ef052d 0x15842a68241048e))) (q (q (w 0x14523c1c4e502be 0xd4a3c3c4ed0752 0x1a7a3c4c45308b2 0xa5c122478b8572) (w 0x1e362a485750e36 0x91a3c7c2210471 0xb1a3c8c15f045a 0x13a41a14793855a)) (q (w 0x9f43c94795875a 0x137c27e85168f2f 0x1e6e0ae82468f33 0x1a023c6c5350f19) (w 0xe8c23c479d8aa6 0xf0c007479f88b2 0x19923d1c6ad0f43 0x92a3d2c681099e)))) (q (q (q (w 0x1ea622687a781ae 0x8da3d5c27d0d15 0x1aba3d6c14b0ab6 0x12523d7c3bb0772) (w 0x26c29582410286 0x1ec62ac83d5079e 0x15aa36dc6db0471 0x5cc3a3456b886e)) (q (w 0x1ece21c84708e8f 0x1eca3dac229049d 0x10441e747b38822 0x10de21b84708f6f) (w 0x6b42e447b98822 0x10da2e4c285035b 0xdb403d44378826 0x1eee13f82cc80f7))) (q (q (w 0x15fa3dec1730969 0x1a423dfc2b9088a 0x5c412847c18632 0x1f1620783d08f87) (w 0x1114159c2b30af9 0x110c23947c78ada 0xdb401283008f93 0xaa615482ca86db)) (q (w 0x15fa354c5630d51 0x13aa3e5c1d503ae 0x6f42fbc5b90bee 0x81c2cd85c28f9b) (w 0xe742dc85e8840f 0x15a418e83f0873b 0x17a60de84ea8b87 0x94a3e7c52d0969))))))) (q (q (q (q (q (q (w 0x9323e8c1d503a6 0xe425a47d383aa 0xddc1be84b08fab 0x1f66147862a8faf) (w 0x17123eac0370fa9 0x13f428e45c58b2e 0xd741af84968fb7 0x1f361af87cc8fbb)) (q (w 0x17062f485c10bf9 0x17a6150856d0af9 0x162a3efc35f0925 0x158c33547e189fa) (w 0x1f9618e84b88fc7 0xf8a3f3c4fd09ba 0xac00743e3877e 0x1fae00c818c8fd3))) (q (q (w 0x13023f6c3bf0d71 0x1bfa3f7c56709fa 0x10ba1adc35706b6 0x16fa3f8c3e106d2) (w 0x12e23f9c1fb03fe 0xc7427e83fb0a96 0x15142c747f589ba 0x1fd425c875d0fef)) (q (w 0xc742b484fd0fde 0x2dc38d87788ebb 0x1de63548563045a 0x93a3f7c5e90479) (w 0xaec3c245ff8bfe 0x83415d87748feb 0x13743ae420d842a 0x137427e873c8ebb)))) (q (q (q (w 0x170a3bac4fd041a 0xc741a145c3877e 0xc023fdc4dd0ff3 0x1ff61ef83e106d2) (w 0x1a22005c00b016e 0xee43db47ff888a 0x200627a857e8f6f 0x91a401c40f08e1)) (q (w 0x152c25f45498a92 0xc641a9480587f6 0x202605b800e900f 0xd02405c3bf0d51) (w 0x17fa369c6d30606 0x8c19e45ff854e 0xc0c19e480d8686 0x204605b83e0901f))) (q (q (w 0x94a409c03f067d 0x3a40ac3f3019a 0x140c3864817878e 0x1de03b81148e1b) (w 0xe4c19a837708e5 0xaa60fe82a89033 0x1f4615287d10595 0x11ca3e4c3930f91)) (q (w 0x60c0d147d78fae 0xa8c0bb824c9037 0xdd41b884b0903b 0x116c1f843718fae) (w 0x1f5e2b387e68963 0x1c8a3f3c3870655 0x1f4044481f8262 0x1a405f80f29043))))) (q (q (q (q (w 0xaec14681c49047 0x159427e820c838b 0x209e1708336904b 0x11ba414c4ed0a3d) (w 0x184007482b881e 0xfd41c2832a905b 0x20c62198722905f 0x1be4419c2bb05a9)) (q (w 0x92e21f824a906b 0x18e631984cb0c71 0x20de076803f01e5 0x12923bbc2f30eed) (w 0x173c17448398a9a 0x1c6c0b445cf8b22 0x11c241dc24702d3 0x158c122483d823e))) (q (q (w 0x13bc0b184a0907f 0x1c462ac871082c7 0xfda420c48b0941 0xbc41ed4843877e) (w 0x211e1d68480908b 0x10061fe840107a1 0xb6c16a82710da9 0xf6c01483de8dab)) (q (w 0x91411687e89093 0xbcc1ee484b8482 0xa941f2484d818e 0x21461fa80cd109f) (w 0x214e12c815f0481 0x21562b284fd0b09 0x1b5a42bc5690fc9 0x162a42cc203024e)))) (q (q (q (w 0x2176281885b88b2 0x217e053827d0471 0x1e42430c5550442 0x15a41fb47918ac2) (w 0x21960e7816690c7 0x1ae2433c07101dd 0x1b5412046b98ad2 0x21a617883e08dab)) (q (w 0xfda407c80d101d 0x3b2435c3f5070a 0xda41f0486d827e 0x1fc41ef486f87be) (w 0x21c619186908fe3 0xf72439c2030595 0x12c1fa4875884e 0xc941f9404b87e2))) (q (q (w 0xa9409582ca90ef 0x21ee17f84a490f3 0x69a43ec04907ed 0x21a243fc05f04b6) (w 0x5b412948698abe 0x220e1c8846c9103 0x14f629e85470095 0xcfa442c13f08f9)) (q (w 0xf72443c3a505da 0xd4a444c0c305e2 0x11e235fc3f90d7e 0x17f4275488b88ae) (w 0x21de06e88768bfb 0x1afa307c0690c1d 0x18406e831f110e 0x22361e18868910f)))))) (q (q (q (q (q (w 0x3aa447c48b0949 0xa9c162489180a2 0x114c2b9840c9127 0xe041c1858a912b) (w 0x15a418e84c0912f 0x884153824e9133 0x22761e2804a9137 0xb1a44fc3c70d71)) (q (w 0xe0419f48a18262 0x228e06e83f300c2 0x100c452c32b07e1 0x229e437842f06a2) (w 0x22a609b80bb0225 0x1b3a455c12b058d 0xe9c1a246cf8186 0x22be1e283f4915b))) (q (q (w 0x152c2528865093d 0xeb41a248658a72 0x2236059888c9163 0x128a459c06101e1) (w 0x158c12348b589de 0xa407748b78186 0xd3c23048b98046 0x22ee219847a869f)) (q (w 0x91a3cbc1230f2d 0x22f62b0815f0162 0x1c361a683a30e19 0x3a45fc69d04a1) (w 0x205a460c0b1017e 0x15a41f983f5064e 0x57c1158242902f 0x1b2610486c88487)))) (q (q (q (w 0x230e01483d90605 0xca2462c5650971 0x231e25d84bd0ad2 0x23261af83fd0695) (w 0x13023f6c5690fd9 0x8f2465c4fd0aca 0x167a158c2b1056e 0x93a466c0a10152)) (q (w 0x181c11c48cf8d3a 0x159c1e284b08c0f 0x234609484728963 0x109c35e48d38736) (w 0x3643e181528d7b 0x16fc2dd859d0b56 0x94401d83ea8f87 0x3243cd48d581b2))) (q (q (w 0x48c163479b8ac6 0x236618e876691af 0x1cd2350c5550d41 0x4f40444735888a) (w 0x122c3eb48db8766 0x237e139868a91bb 0x942470c54f048d 0xae434d48e381ae)) (q (w 0x23961df88688d37 0x162a3f2c48b0fc9 0xbfa473c4f50866 0x151c1fd436b86d6) (w 0x23ae09f82d891d3 0x1de2401c8030d59 0x13f438947798786 0x1584143824291db))))) (q (q (q (q (w 0xaec3a648ef84aa 0x1be641a86f90e32 0x3aa392c40f0e49 0xe04241474d80e2) (w 0x23c61c88472906b 0x227a3b9c4c70ee5 0xecc240489f81b6 0x157c1b648f3827a)) (q (w 0xdb61ef811507ba 0x26c35d48f584e6 0x230e1b488c291ef 0x2112367c5630d9d) (w 0xa3c45448458abe 0x90e2b082429153 0x2a45ec2591179 0x49c154400b8ac6))) (q (q (w 0x1b6e2ae86da8553 0x1bfa3bac5650ee9 0x15641ad46ff8ab2 0x12f429f84c086b7) (w 0x130611688bc897b 0x2a3a3c4c90e8d 0x155c3c7400b8786 0xd6e1ac835a8f1f)) (q (w 0x22f626684d10cfd 0xd2a47cc14b0d75 0x18e247dc411082e 0x1f5436046398eb6) (w 0x8dc0ea825f011e 0x1bf4128818b0476 0x8da360c1730442 0x884360818b0376)))) (q (q (q (w 0x4c11d46c182e6 0x1b060c682210d82 0x9420a8c1510475 0x78c10847d582e6) (w 0x57c12181a50352 0x8162e282048423 0x90e12f82610499 0x7542e2c7170965)) (q (w 0x126c18041d783ae 0x158c3af886f0056 0x17c00747178186 0x23fe22b88f291fb) (w 0x3a290c5210b99 0x32a2e6c0dd01b6 0x2022480c00d0012 0x240e1ef88098192))) (q (q (w 0x24162b383c507f5 0x241e068822904a1 0x2ae2c885a50155 0x3b2484c1b902a9) (w 0x22da485c0db0162 0x5a6061856302d2 0x229a486c13f01e5 0x1dc40cf871902fa)) (q (w 0x3cc42480ef05a2 0x150c03380090ac6 0x30c0ae8241051e 0x95c3cd854f0d52) (w 0x4be09784748f37 0x19d2424c1ef033d 0x1b82453c445087e 0x1b8606b844d0572)))))))) (q (q (q (q (q (q (q (w 0x3a487c17b033d 0x3ca43fc79b10fe 0x2a0cdc2d10336 0x57c0d3887f00e2) (w 0x66e06182570336 0x17c364890f0369 0xa34143822d001e 0x30c2b18241048e)) (q (w 0x1c4a364c79b04ae 0x57c14381b503de 0x1b240cc819302ae 0x212c3b180de82af) (w 0x3bc0248157048a 0x95c0618563032e 0x17c37341578d92 0x21bc1f0800f0602))) (q (q (w 0x158c122854f045a 0x57c3cd82570186 0x229a0cbc1570d92 0x151c2a084330b12) (w 0x6641f486728333 0x3743738717076a 0x33407982cf0cf6 0x65c0cd819d01de)) (q (w 0x95c06186c902ae 0x3c373800a8333 0x65c0cd819d0332 0x1e6c364815f02ae) (w 0x4a4308415784ae 0x7042754197824a 0x14ac29184950926 0x66e41a847c8333)))) (q (q (q (w 0x6762b3845707f5 0x7061d4842b08fd 0x2de05b87910015 0x7be024804d07e5) (w 0xfe01f804307e5 0xa1e2b4831d0e85 0xc5223ec6990af5 0xd6423844958bb6)) (q (w 0x16cc0bc452388e6 0xd408e45b38b3a 0xab445540358236 0x176e20184608237) (w 0x8f234cc4d90fc9 0x185a364c39d0402 0xd2a389c6650736 0x16442d14717919a))) (q (q (w 0xb3414e87f28b47 0x14b42594743858e 0x52c11d479184a2 0x1f9609f84828f37) (w 0x20d606e803f01d5 0x178a411c2571045 0x178e185830d119a 0x53e2ab814f046d)) (q (w 0x15a40bf8327097d 0x21fe04780aa897f 0x243e21d84350bc1 0x11ee1b7836508f5) (w 0x1aba42fc55d10bd 0x3041ee491185be 0x5b425d491385e6 0x245e14d869e922b))))) (q (q (q (q (w 0x1d7a48cc4d70975 0x20dc122884b0a9e 0xc523afc5630186 0x1e9a48dc5e10bb2) (w 0x5cc126491d8866 0x24860b9818e923f 0x11d2491c221123d 0x1aa40b449258832)) (q (w 0x1aa6060890c82d3 0x1252493c5650b0d 0x88447144958b3e 0x24a606883e891c7) (w 0x3ba495c1230dad 0xfb2496c0db0166 0x35c2ff492f81ae 0x1c7e38f824c9263))) (q (q (w 0xf3a0a7c27b029d 0x5740d24933881e 0x1f3c377493580ce 0x168c02d46ef82e6) (w 0x5cc3e7824c80b7 0x1f3e0b9871e8b47 0x60c43ec04d10f9 0x24e6153857e926f)) (q (w 0x1b8a49dc0bd01d9 0x17407846e3826a 0x1d6616e8758927b 0x1dca49fc3b507a1) (w 0x165a0bac1750626 0x11d23b9c5bb02e2 0xec2cf4941882e 0x5e42db85b09287)))) (q (q (q (w 0xaac15085be8b6f 0xaae22689308543 0x248a498c02307b9 0x15a439b49458572) (w 0x25260dc8236928f 0x1b424a5c3750479 0x1a7621f80d70d3a 0x22fa125c0d70495)) (q (w 0x30407748bf81ae 0x1bf40c38236929b 0xf920c3c221058a 0x1484383494f819a) (w 0x1b02383c14b05c2 0x24ea360c14b090e 0xb8435a493b826e 0x4ce09988728d6b))) (q (q (w 0x1aea4a8c0a90b2d 0xec0c749538286 0x124a4aac3150066 0xf3a249c3cf1192) (w 0x14c23efc2e50fbe 0x17b420f48c987fe 0xd2420f45dd8bba 0x256617283ce92af)) (q (w 0x14c24adc03b0319 0x24240c645718ae2 0x63a4aec1731242 0x173a4afc18d1212) (w 0xa0a00bc0170662 0x25860dd81ad835a 0x258e26e83ad0679 0x632400c8010979)))))) (q (q (q (q (q (w 0xc2c0b985cf003a 0xc1c3574017802e 0x98c298496585c6 0x105420e86ae92cf) (w 0x4c3f54969814a 0x4c00c81908fd7 0xace2b682b292d7 0xcf61d684e30679)) (q (w 0x52c11081450951 0x15b412f857c8953 0x13f424588c492db 0xc1c174496f89ae) (w 0x17ac2f685b90ba6 0x12222dcc35d083e 0x174e183830b0bbe 0xc1c2e985df0ae1))) (q (q (w 0x66e09c819a8ae3 0x1eea2f6c34712ad 0x122446447bb83fe 0xf4c0a5835d12ca) (w 0xedc11086bb07a2 0xcea464c30b0aaa 0x173a0c4c6fd0312 0x173e1e883d306ba)) (q (w 0x255e1ff82630bcd 0x25c605481490d75 0x179c1ac82650311 0x17bc1e683ff083e) (w 0x7540c74189814e 0x15bc3e1816f0dfa 0xf3c19882df0696 0x8841db81450312)))) (q (q (q (w 0xcc40c84189860e 0x255c14183cf0376 0xedc0c4823704c6 0x178c29880a70442) (w 0x6262e383b70442 0x8942b889670471 0xc341db85d312ca 0xb7c1868964831f)) (q (w 0xfac06a88cc844b 0xedc16f82250696 0x98e22584470142 0x3541f5803312b5) (w 0xfac068859084cb 0xd7420f85b90bd6 0x2560688094860f 0x14c41be84b70911))) (q (q (w 0x1794464834b02de 0x173c2cf84a90f86 0x41c04a80070b3a 0x100446a897104f2) (w 0xf4c1ae82210472 0x5141db855507a2 0x3441f540078d76 0x243c2e88597031e)) (q (w 0x1c183843b087a 0xf441e9840106ba 0x88446a855512e2 0x5cc24a4007876e) (w 0x98c1f58251031f 0x8841db80d70896 0x6240c743078142 0xedc06b83eb04a2))))) (q (q (q (q (w 0x2842cb88cd0442 0xc1c1e785ed089a 0x17bc05385550be2 0x25c43d38007119a) (w 0x10fc1db822111aa 0xff420f40078f4e 0xc1c1e741898fba 0x29c0a583b70312)) (q (w 0x25620c4c8cd0bde 0x62421d890f11f6 0x1aec05088cd0b2e 0x25c446a80070296) (w 0x1e9c1db85550442 0x122c27e8918800f 0x15419b41898aca 0x5cc25b418f861a))) (q (q (w 0x3de07b8094860f 0x257c17485d50b59 0xfac01780370672 0xbe000837706e6) (w 0x1544af803707d5 0x177c2e885ad061a 0x2552000c001005e 0x35448483eb0626)) (q (w 0x2944b48265031e 0x17742d685d7013e 0xf341db85df0b7a 0x112c00086ae805f) (w 0x259448d4055888e 0x1b441f581730452 0xedc06b844b0e4e 0x15411480f681ab)))) (q (q (q (w 0xb8c00b831481ef 0x16f407b85d70006 0x112c1f580010bba 0xf4c1ae840101ae) (w 0x61db855507a2 0x1ed2001c4d7093d 0xabc2b8401781a2 0x1542e88091002e)) (q (w 0xfac223844b089a 0xb5202ac01b01ae 0x24612b813f038a 0x5b40b981890d09) (w 0x19920c7c72701ef 0xb7402a82df067a 0x35c1f583050aaa 0x24202ac681076e))) (q (q (w 0xf3c017841d0fb2 0x1d540c7865700aa 0x111c32486810cf6 0xedc1f385550896) (w 0x1e9c00380010136 0xe24580028003 0x63d3843f0001 0x24416c81e90e31)) (q (w 0x1e2c58257027e 0xbe0a181f90315 0x15609b813f0c49 0x16fa003c1c5000d) (w 0x3dc34040918546 0x63e223891a81ef 0x1b420f4c2af0479 0xddc0c742d58a5a))))))) (q (q (q (q (q (q (w 0x34448383eb02e6 0x1782002c3b7000a 0x346172844b088e 0x25540ea844703d1) (w 0xfac129814706ee 0x3640b8826502ea 0x1406885d90b2e 0x1c441e782e505ce)) (q (w 0x1e9c00083b70aaa 0x4fc3be87a6800b 0x14207824b0cf6 0xb543ef40d18cae) (w 0x42aa83b70bba 0x1e9c1fe824b01a2 0x25a406a83d28003 0x400b8171083a))) (q (q (w 0xedc22582a50e4e 0x141fe80d10aaa 0x1c31a40018f4e 0x34611088d4800b) (w 0x1ccc00240d5919a 0x15541db8635027e 0xa3415d40058002 0x20ca0a3c2d905b6)) (q (w 0x51c104820f0e32 0x5d6000863a828f 0xb6416d82910575 0x1ce43888664831f) (w 0x19ec09f83d10136 0x10fc0ba8555076e 0x22c20eac17504b6 0xb740f4c07109d2)))) (q (q (q (w 0x194438883cf0c96 0x43188555076e 0x20e20eac43f03aa 0x10fc002420f8ac2) (w 0x1600084330d56 0x98c31a88470c65 0x186c09b8433087e 0xf3c002862f014e)) (q (w 0x15541db863d07a2 0x4fc00340058002 0x98e21f867a800f 0x10cc12d809b000e) (w 0x18fc0538054800f 0x1e6402f818280ab 0x13bc132c1a90342 0x191427282bb02b6))) (q (q (w 0xa4615e821704b6 0x56c27784e504c9 0x96c14482bb0c4e 0xa4405382bd042e) (w 0x10fc02a82db05b2 0x14003825b042e 0x56c45a400583aa 0x14344400789ca)) (q (w 0x352002c6570d42 0x139c1074055876e 0x356340866502be 0x1c9c00b894307d5) (w 0x111c1a582a501ae 0x6c00281d58896 0x1a842aa83b7079e 0xb7404d80d4841f))))) (q (q (q (q (w 0xedc1e782df05ca 0x4107863b0aaa 0x136c44740d58d42 0x35412c863a841f) (w 0x12b40bc40d58002 0x9d413d85be84cb 0x3542f886488523 0x4e439c4005800a)) (q (w 0xb56038879481ab 0x3ca16cc4f50b15 0xa3c36a42e580da 0x83a147c0bb1152) (w 0x195a107c56102be 0x9fc34542e7827e 0x89448d8177047a 0xec11380a507a6))) (q (q (w 0x1b4400b81d507d6 0xb9c0eac2a50e4e 0xedc09c862b083a 0x112c00283fd0aaa) (w 0xa3c32b422581ae 0x1992147c62b04b2 0x26c00987390676 0xf4c1f5803b0156)) (q (w 0xa3c1528727002e 0xedc2ee835906ba 0x96406b840f0aaa 0x9640a38656802f) (w 0x89400b841d03aa 0x112c13180d702ea 0x141fe8555076e 0xb8c1e94017887e)))) (q (q (q (w 0x5e00b86488077 0x6d20bac29f0479 0x54a0eac20b0426 0x99429842258b52) (w 0x1542ca85e70b62 0xd741e980a90142 0x9441f582b5055e 0x112c06b869f0bba)) (q (w 0x118c00283fd0002 0x8841db80d104c6 0x54a02ac0170aaa 0x179c2d485310922) (w 0xa0404a859f0b22 0xf4c00e8279020e 0x15405386bb0472 0xedc00b80d10442))) (q (q (w 0x141fe80010aaa 0xe1c2c240018d12 0x600087a6800b 0x5e09c813d0c21) (w 0x67a02ac4190c59 0x244204ac17b00be 0x6e416640d185c6 0x63708000820f)) (q (w 0x25220bdc7490afd 0x2ec06a42638376 0x996177833e81ab 0x12ea147c35d0bb9) (w 0x20f4079429f8a02 0xba603388fc85cf 0xdaa18ac36b0941 0xa625284a10052)))))) (q (q (q (q (q (w 0xcc629f8543048e 0x108c19ec42b06a5 0x13b417684a286b3 0xdae00e86da86bb) (w 0xdce299853f0949 0xc619b80310969 0x6941bbc1e30305 0xea424143eb8352)) (q (w 0xc4c18886ae87fb 0xf4c14783d08623 0x24614e8090851f 0x6b2189c2730229) (w 0x52425443ff837e 0x10ee1cd8768883f 0x12ea21ec50f0419 0x13d43df44478a12))) (q (q (w 0xf9c45387a68897 0x12260538952889b 0x15940da8715088d 0x124627f8352888f) (w 0xb3224ac4d71081 0x167414844a98262 0x12d6171859c895b 0x1ea284c0b90e39)) (q (w 0x116c4824025804a 0x14c62b4869880f7 0x24d21aec4e306b9 0x96406a456f84b2) (w 0x6f60de85c081ab 0x24820a8c55b02a1 0x15a44024571899a 0x51e12a81468b2b)))) (q (q (q (w 0x16622d4c5631205 0x14cc19845998aba 0x75e0bb81d68663 0xd4a2d6c2e10e89) (w 0xcfa1cfc3a5073e 0x1d1a2d8c0f31186 0x7ac0c445b989ea 0x170627a83068b7b)) (q (w 0x18da2e3c6050c65 0x171e30285c7099e 0x111e0ea8709088d 0x12b22e7c6c50cf1) (w 0x131c33145d38152 0x132c33f45d5899e 0x1bd22eac5d50cc2 0x6d226cc48b09b2))) (q (q (w 0x9fc2df45d783ca 0xa042df45dd84ee 0x41c11a45e384f2 0x156c3cd410784f6) (w 0x179618283368ab7 0xd4a2f3c2030321 0xb742f945eb85ee 0x52c0a287c28bdb)) (q (w 0x3f41a945ef8442 0x16442d280ac8c23 0x2b400c8236815b 0xef61de89288b23) (w 0x169615b816f0df9 0x178c04e80a30b39 0x186e11087ac8bc7 0x5a62a0854302d1))))) (q (q (q (q (w 0xc44051c0a302a1 0xc4611087d482a3 0x18960d781b10581 0x6c60d781b1057d) (w 0x233a15fc45310a9 0x11e2313c29b01ae 0x5cc471462f8752 0x18ce473873e8c63)) (q (w 0x25aa31ac1730d81 0x1d0a31bc0ad12c2 0x106c23a463d8bba 0x7ec165463f872e) (w 0x177c31ec63d0546 0x179e02c85e68c8b 0x13ea330c1250c59 0x11c227dc57903be))) (q (q (w 0x1e3a21ac4350826 0x1e3a084c10b0212 0x2cc007410b8b22 0x198e2a284c28b23) (w 0x1a6634384cb0ccd 0x190632384cb0c81 0x235a323c0c110c9 0xe9c1a946a184fa)) (q (w 0x13419446ab8742 0x2b2194c4b90976 0x3243b6408f811e 0x3261df83f0815b) (w 0xfc227fc4ff0efd 0x5bc3b946af8a72 0x3e607c82668d83 0x99e1ee864707b5)))) (q (q (q (w 0x19ac340860b0cc9 0x1340c0460b8cf6 0xfc2323c4bb0972 0xe1c28d46c58632) (w 0x1b1622a86c48dab 0xfc436dc54b0985 0xea41a946f58ad2 0x1c46053878e8e13)) (q (w 0xf92357c5330d5d 0x1024230471d8572 0x2312204c3f307ee 0x202230c5070646) (w 0x8c0d140818716 0x6221c5c161094a 0x21ba393c96f009a 0xe7229dc53b0a9e))) (q (q (w 0x153c1f841fd83fa 0xa9445547338a86 0x46e13e811a8e7f 0xb9e20783d705cd) (w 0x9721ebc2a708f9 0x254223ec0ed0e9a 0xeec1e847438142 0x11b408c84748e8b)) (q (w 0x1d2622b84808233 0x12a3a6c42907b9 0x1144025475588aa 0x15d422388c48ee7) (w 0x13f426f85450ae6 0x3041f0444790aa 0x8e405481528efb 0x88e13a8223046e))))))))) (q (q (q (q (q (q (q (q (w 0xf3a3bfc0c3107d 0x13fa2acc5590d6a 0xe241f946b58646 0x10941a94799870e) (w 0xc8c3a0479b885a 0x96443347418ad2 0x1eb61b0851a8f4f 0xff23dac5631021)) (q (w 0xa6c1f243fd884e 0xf0e1e187b48f87 0x22ba012c1cd0049 0x85c0d041cd88a2) (w 0xc744b1425584aa 0x1df6179877c8f6b 0x1d323eac42507bd 0x8c3d0474d817a))) (q (q (w 0x1d3441b80f307be 0x21ca3a6c1390852 0x36c1fb47a1824e 0xbde17b88748fbb) (w 0x20a3efc0b901d5 0x9a416041f583ea 0x7ce0f981b48583 0x7ca402c3a30e11)) (q (w 0x9a428f851d03a2 0x204644b848083e7 0x20a20c7c137031d 0x15a435a43a7874e) (w 0xe27680028d6b 0x227419548298bd6 0xe340fa432b8962 0xc062af830083eb)))) (q (q (q (w 0xe0c1bf86970d21 0xe36153857a8707 0x1ef2419c4451271 0xfca41cc3f7060a) (w 0x1a4416483d863a 0xd3e1a6834e907f 0x554171801907a5 0x5ee2f4817a82ab)) (q (w 0x1ad2390c2df0e41 0x13ec2be46b589ae 0x15f61bc833489f7 0x2106220839308d9) (w 0x12fe24584db097d 0x218a423c5670fe9 0x3043c04863864e 0x219606089308f03))) (q (q (w 0x86e09d821b0115 0xb2a43ac1bf092d 0xb2a150c2a10f96 0x9c42eb488f8376) (w 0xc7427086d2912f 0x15d40ea489d80e2 0xb220eac51d0b0a 0x5ee0bd827f0402)) (q (w 0x9fe13481c70bad 0x1542164c3c90dd1 0x15840b143c98792 0x59417d84a682c7) (w 0x180432b42fb8ac2 0x1bfa2a8c557046e 0xbac45645d785c2 0x12ec0be828a8dd3))))) (q (q (q (q (w 0xa419888530f06 0x964245856102be 0x10b41b6428b89be 0x7b40c04331826e) (w 0x7b625e838f008e 0x1422216c5630a49 0x4fc3a444bd826a 0x13fe26b84fe8a13)) (q (w 0xe9a292c3c50ee5 0xf1c3ee43a789c6 0xe0e22e83828dff 0x7ca267c4cf104d) (w 0xb842ac41f384fe 0x99e2af82668ab3 0xea264c4c90c69 0x1574111403b8152))) (q (q (w 0x7f60fe86c88447 0x22c04381e70105 0x199426586848107 0x1a142638680810f) (w 0x23bc38a825483cf 0x58e245816302be 0x95616a83050d49 0x7b2001c2ed0005)) (q (w 0x12441a9831b123a 0x9541d68001098a 0x12ec0f1864683db 0x13f434442d58a32) (w 0x13b4001853305aa 0xeb400084c503da 0x7b63d482550916 0x1a2415fc573057d)))) (q (q (q (w 0x11e20f6c7a903da 0xeb41db81e90e4a 0xb54176878885ab 0x18ec3d4868903d2) (w 0x42aa8685099a 0x134431d41e983da 0x412a81ed8d02 0x78c25d41e983d2)) (q (w 0x78e2b285450e1e 0x13f415f88050e15 0x8c40d4255898a 0x147c1d482ff0012) (w 0x84c277800702b6 0x6bc12a86390baa 0x16f43874007898a 0x111c42a858b0b8e))) (q (q (w 0xe8c1c7425589fa 0x13b40c9887a85ab 0x3c20c9c5150a3a 0x22542528477032a) (w 0x64c1d4835305fe 0x1614299853f05aa 0x124026804704e2 0x6d438780090082)) (q (w 0x1a5c1e581eb0306 0x108c2a8404d8b16 0x4e408a41838442 0xa5407f86bb0136) (w 0x19040c1889504e2 0x16141b9814302be 0xd4c17f80790ae6 0x13141d183a90766)))))) (q (q (q (q (q (w 0x1a5c12a85d50c72 0x1c48e858b0576 0x341e5800103d2 0x60c44a40ff8012) (w 0x26c09c8110822b 0x4461e584310d76 0x44423f81390aa1 0x57c3208221022a)) (q (w 0xbfc03c84a50286 0x86444b85330a7e 0x14740ea81f309da 0x131400480ff0a2a) (w 0x1a5c12a85d50c72 0x1c48e858b0576 0x1e61e5800103d2 0x14740f8821900fd))) (q (q (w 0x154203fc3a3071e 0x60c30840ff8442 0x584320800f01fe 0x175431c814302be) (w 0x3fe00081e906a6 0xe2c44b89331129 0x3fc25282dd05fe 0x15cc2c285330a7e)) (q (w 0xcb43c3807f06a6 0x1a5c15d804d00f2 0xedc2aa83e70b16 0x9542ea8639098a) (w 0x7a41e58007123a 0x132c314404d8002 0x17c432b40798c3e 0x152c3e2889480ff)))) (q (q (q (w 0x1584124809b0052 0xedc2aa807f0c82 0x140c1a985d5098a 0x9c415d891d04aa) (w 0x14140da826f04d2 0x7a41e58007009a 0x1fc32040298002 0x18e415d802902be)) (q (w 0x1c48e82550baa 0xa600081e90796 0x101c23f813f00fd 0x1aec053807881ff) (w 0x142c07f88950846 0x58432082ff093e 0x18e4262814302be 0x13428183530baa))) (q (q (w 0x150429f853304aa 0xf2c00380290f0a 0x3fe00081e9123a 0x8c28680091035) (w 0x3fc1b984a105fe 0xa43c285330a7e 0x9542ea8639098a 0x41e58007123a)) (q (w 0xa6026850503d2 0x1aea026c91d0c5e 0x50c0af8641014e 0x10ac1b480790946) (w 0x175401484ed009a 0x1c48e82550c72 0x7a400084c50796 0x83c0af8314800f))))) (q (q (q (q (w 0x18ea014c48b0ac2 0x6a2026c66509aa 0xa2c25080230a1a 0x1584107815f0052) (w 0xa612c81630916 0x1e00387a90d11 0x1ad414382ed06a5 0x6bc3b540798f6a)) (q (w 0x4461cb894081ff 0x93a08ac7d30315 0x12a0b1c26104be 0x21ca0c1c56708ae) (w 0x103c189412d825a 0x65600386728327 0x4f417241d58cd6 0x7c62c6833a83d3))) (q (q (w 0x22c20f9c0690fbd 0x2394335420f8dbe 0x1a4a12ac5550f3a 0x1bda130c4cd02e6) (w 0x242c0ea426f8aae 0x1c407182e9016e 0x161c36b868883ab 0x9b4123850f0a66)) (q (w 0x71c13f82970456 0x9042b7819f03f2 0x220416180bf02ba 0x9020e3c657054a) (w 0x1a12115c2a50df6 0x115c42a85850b72 0x24ac344878d0ace 0x80c11581650d02)))) (q (q (q (w 0x1c33981c70c76 0x4f430b811f019a 0x4e4315813f0cae 0x1a220e3c0bf01e6) (w 0xd5c2e8422b8dc2 0x1c125867a84db 0x26c05d85928497 0x9fe20784bc84e3)) (q (w 0x1b44139821f0efd 0xa2e125866b0d16 0xa56315865704b2 0x9640ab81d51219) (w 0xa5e125866b052a 0xa5c14a886d02ad 0x55e125866b04b2 0x35c34a85010d09))) (q (q (w 0x18401e866503ee 0x1ca01ec43f0082 0xb3c01e800f111a 0x914056871905a2) (w 0x92c3f1866b0c1a 0x4ec077886d0cf6 0x1c4c237403d81da 0x3c2078061015b)) (q (w 0x153c11687810d5a 0x47c09d843f007a 0x1f8c33580ed01de 0x55c436867b0496) (w 0x7de37c822a807b 0x47c3bf854f1005 0x19ec125866b087e 0x16241154295827e))))))) (q (q (q (q (q (q (w 0x21a4201840502d2 0x55c3f186ad0fe2 0xf720b4c24b0cd6 0x153c123877705ce) (w 0xa5414682cf02d2 0x55c01e843f01c6 0x19ec125866b0fc6 0x20ac3564169827e)) (q (w 0x5a438983e9076a 0x4fc09d867b087e 0x334125866b023e 0x153c3a54169807a) (w 0x1c4c097422b8f02 0x5a40fb412f8c2e 0x19ac46f875e82d3 0x1aea0fbc62b0496))) (q (q (w 0xa362ab86f70bc6 0xa56031805d001d 0x3c1e0802710d1 0xd041d0832106a6) (w 0x1364446883f068a 0x19ac2af800305e2 0x18ec26686850496 0xe26281ed009a)) (q (w 0x1a24013c44b0a61 0x1e433d848b0fae 0x1a140f680030ce6 0xe026863b099a) (w 0x1362e6828b0ce5 0x37c1e180250491 0x236c0458045001e 0x9cc30b81f90766)))) (q (q (q (w 0x19ec345812d0596 0x13407280e70d3a 0x55c33587e30c76 0x48c2e686730496) (w 0x1462012c103054a 0xd4c24d86890a06 0x1084124849d0dc2 0x1e8c11683c305ee)) (q (w 0x1bc02e82950016 0x7e409e83b301d6 0x4b416582730c2e 0x19ac15281230d16) (w 0x195c12587e30c76 0x1084356404584ae 0x10cc23c404d8782 0x195c06b82a5119e))) (q (q (w 0x30c1ee836104ae 0x22e21386cf0ce6 0x22c3a681571075 0x1b3c1ee867305f2) (w 0x30c213853b05ee 0x179c30b408b8ac6 0xc0fb8665027a 0x195c0a187770c76)) (q (w 0x5a445b871b02ae 0x30c1ee85630e9a 0x1b3c33986ad0a9e 0x96012804481af) (w 0x195c36786730186 0x11606b825904ae 0xd4c022819b0c55 0x11633d804d0116))))) (q (q (q (q (w 0x9cc3c9879f0d11 0xac0758249023e 0x195c02288650ee2 0xf742a780d704ae) (w 0x158c06186ad0d9e 0x19ec026808b06a6 0x35e1558688808b 0x146c073c1e50439)) (q (w 0x6c41f082fd09e6 0x140c479858b0d2e 0xe8c32b80d708b2 0x147424c84f281af) (w 0x6c41f080e70a36 0x140c479858b0d2e 0x92073c3a308b2 0xd4c2b180c301ae))) (q (q (w 0x195c12c804d0116 0x114214862b04ae 0xc1440a40258cf6 0x39c0b986890dde) (w 0xefc3a084550d0a 0xc15280250ce6 0x95c12c86570c76 0x22c1a985630186)) (q (w 0x39a012c67b009a 0x22c1a985630186 0x204206bc67b009a 0x116406b813f038a) (w 0x13404583530186 0x195a06bc0250cf6 0x1734339816903ee 0x30c07680f30456)))) (q (q (q (w 0x19ec02284290ac6 0x216430b40e7804a 0x39c09f813d0cae 0x19ec31d80d70d12) (w 0x39e3c9865681af 0x1a242b380050d21 0x4fc07f829301ce 0x18ac0f486170242)) (q (w 0x9cc0ab867308aa 0x3b40ea80f2800b 0x115443b884b000a 0x55c3398763077e) (w 0x114214802501ae 0x19ec026808b06a6 0xba2002c5630186 0x96439c80f3016e))) (q (q (w 0x1a3c0b440258186 0x19cc06f873f0cae 0x1d7c11582730b9a 0x30c076883701e6) (w 0x58a022c0050ac6 0x1ffc11e86a3019a 0x20641cb84330872 0x103c16e847508e2)) (q (w 0x7ec3678763077e 0x1a74165867303fe 0xc152812b0e7e 0x95c32b80250c76) (w 0x1363328045000a 0x173409986ed0c2d 0xa9434e86731016 0x11412b8657009a)))))) (q (q (q (q (q (w 0x1406180250c76 0x34c0a6859c804b 0x94c321863d019e 0x4cc30b81350c56) (w 0x1a1431d82a502e6 0x1fb43d382dd0d02 0x30c3b1825511ca 0x20fa022c11f000a)) (q (w 0x30c07788670ef2 0x19cc0018044809b 0x95c32b80050d3a 0x116012804d04b2) (w 0x11c421986a30ffd 0x19cc36783bf081e 0x1412b86570d3a 0x185a026c025023e))) (q (q (w 0x9cc21682950266 0xa9431d80050e7e 0x22e061804d01de 0x1fc40398403007d) (w 0x1b3c3b183bf0046 0x4ec09b803d0ce6 0x9400284630ac6 0x195a01ec0c301de)) (q (w 0x114026803d0116 0x2dc17480ee807b 0x11ca026c0c304b2 0x13401e408b8e26) (w 0x9cc425403d808a 0x19cc163876301ba 0x142b180c30d3a 0x39408f8657054a)))) (q (q (q (w 0x11d2022c025007a 0x173420782f30e26 0x5a433986cf0ec6 0x30c022813b0dca) (w 0x38c072811f000a 0x247a002c025007a 0x1d741e786850a5e 0x10cc221839d06ae)) (q (w 0x4ac3d9847508e2 0x4cc332824b0ce6 0x18aa012c5550c76 0x185c20c806f0dc6) (w 0x18ec15287a1004a 0xf6002866b0cca 0x2ec06285cd0f4d 0x14335824b0ce6))) (q (q (w 0x185c1088680808b 0x7f41cc835b09d2 0x9dc40f84750886 0x9cc022862b0832) (w 0xa9439f87b30596 0x1c4002866b0256 0x79a01ec03d0cca 0x6a40ae815f113a)) (q (w 0x4ac15282cb03f2 0xf4262800300e2 0x19ac12586730cca 0xa4043403d800a) (w 0xa600284c50f4a 0x50c069864302f1 0x9040d581630486 0x16d42e580bb050a))))) (q (q (q (q (w 0x206420c88fb0c56 0x8c4340858d0f62 0x614002866b0aaa 0x116139832f0052) (w 0xb41ea844301a1 0x3c1dd8419103e 0x2ec05f82710c56 0x11426088530136)) (q (w 0xb2c16381bb04e6 0x155409582a50f66 0x1f32022c0050cd6 0x16342ac84971032) (w 0x13619785550d02 0x3c0b987270d09 0x91410f822d049a 0x50c026856102ca))) (q (q (w 0x1cfc16582730482 0x18ec09582a50f66 0x19ac01e80450006 0x177a026c657000a) (w 0x18f440f863f0886 0x9c431583b90256 0x11431d804d0176 0x143358555007a)) (q (w 0x207c2e4403d8cae 0x7fc0fd873f0bd2 0x8c402286d70c76 0x195c09580050cd6) (w 0x11601e8689088a 0x1c4c05d81350225 0x11c4239862b081e 0x136002866b103e)))) (q (q (q (w 0xb1c0b181bb0b91 0xa9409582cb0fa2 0xc640fa86f4816f 0x20c397868508aa) (w 0xebc03a816d02e6 0x18ec3d0861704a6 0x2dc33d80d50272 0x37406682310206)) (q (w 0x19cc15285cd00d2 0x20e002866b0496 0x94c12782290d81 0x18ec34587bb04ee) (w 0x207a062c123054a 0x19ec01e80d58ffe 0x18ac0628259038e 0x173400880690106))) (q (q (w 0x19ac1258673019a 0x215a041c2c3000a 0xfac40681a90a22 0xc741f540d789d2) (w 0x5742a684e901ae 0x9643d380dd0b9a 0x14335824b0ce6 0x106444140d780e2)) (q (w 0x1e54274867b0686 0x10cc05d862b00e2 0x2c4007831f07e6 0x92c33980bf0b9a) (w 0x35e06b80050cd6 0x35c33282590089 0x39e29a854881bf 0x92c33985670b0d)))))))) (q (q (q (q (q (q (q (w 0x51a07fc0050cd6 0x115c33d80df059e 0x19cc2b380ff0b0a 0x3fe002866b0496) (w 0x2122089c53911c1 0x19ec06f871905a2 0x3c07780f3038e 0x90407380ff05d2)) (q (w 0x39e002866b04b2 0x43407fc40b0201 0x168448586a304d6 0x92c33980e701b6) (w 0x44c12080050cd6 0x3fc1fa40e784b2 0x91c135810d0a66 0x3bc174822d0b42))) (q (q (w 0x14335824b0ce6 0x3fe12c81130482 0x37c3ff87230fb1 0x173407181c70cf6) (w 0x92c339811f01fe 0x96412080050cd6 0x3cc48582e881bf 0x92c33980e701be)) (q (w 0x37e12c80050cd6 0xba438984c103e1 0x1994014805100da 0x39e002866b01ae) (w 0x4dc38989250c55 0x964022811f0276 0x1433580d70cca 0x11407380e8808b)))) (q (q (q (w 0x92c33985cd04b2 0x37c0ae80050cd6 0x125c20e81bc81cf 0x156436b82a904ee) (w 0x47c09c862b0d16 0x3b432b86170d12 0x19ec43681e90ede 0x1a042c683c701ce)) (q (w 0x5740af85cd001e 0x92c33980df0286 0x1994014855504b2 0xa6002866b01ae) (w 0xa406e805f01dd 0x19ac125867304b2 0x24fc0c14029800a 0x3c04d824b0ce6))) (q (q (w 0x155401480bf0162 0x11433d80050cd6 0x1a3422787ae81bf 0xf541e882df05c6) (w 0x26c06f8689055a 0x35c3328555005a 0x2c400780050cd6 0x4fc32b8029017e)) (q (w 0x1a2a06fc0450cf6 0x1a142ef84f90bba 0x1a342bd8863089e 0x39e1568527076a) (w 0x10cc0f784e50349 0x57c25f868502f6 0xab407385ad0d02 0x92c33985cd0136))))) (q (q (q (q (w 0x35c332811f05d2 0x96405f80b1001e 0x4f430b813f0cae 0x105420e80450cf6) (w 0xa405d862b01be 0xd4a06bc0050cd6 0x115c0e683250c5e 0x35c34485670eca)) (q (w 0x11433d80df081e 0x19ac12586730b9a 0x2fc058800f000a 0x1be401e40458052) (w 0xee41dd80d081af 0xba402280f081bf 0xa405f80b10b9a 0x19ac125867304b2))) (q (q (w 0x37c1e84029800a 0xde419c404587aa 0xae429383950b02 0x10cc30b83d1008a) (w 0x14401f82950136 0x155433280f101da 0x3434480290006 0x92c33980dd005a)) (q (w 0x22ca058c0050cd6 0x1d9c34240df81ba 0x257418b40ff8612 0x17842d785d90203) (w 0xb8417180ff11f6 0x1c4c21d83390b1a 0x92c3398411082e 0x40207fc6170cca)))) (q (q (q (w 0x1da419c82e105c6 0x4361c884828203 0x17842d585d90201 0x214082811c8203) (w 0x43419c810106f6 0x18ac20e84150242 0xfc05d84330572 0x185c07f867b01da)) (q (w 0x14414a80430082 0x1994058840f01e2 0xc31d823101be 0xb400686890052) (w 0x19ac125867301ba 0x1bbc3424085800a 0x18f406784b48163 0x39c09185ff07a6))) (q (q (w 0x26c05d862b089e 0xa5406e802d01d6 0x155415387a10c2e 0x92c33980290c76) (w 0xd1c00680050cd6 0x1912073c6650692 0x18ac20e84150246 0x3ac04d80bb008a)) (q (w 0x1e8430b829501ce 0xb4006863b0cca 0xa9c125867301ba 0x1a2401482570cae) (w 0x143358555010a 0x1ae42b486da801b 0x5b40b984f50d0a 0xfcc219871f0afe)))))) (q (q (q (q (q (w 0x195c153800d063e 0x19cc06e808504ae 0x14335863b0496 0x1b6a006c6890052) (w 0x1a1435c8569063a 0x15fc0b6817309ea 0xc7405840858e3e 0x21421983f3060a)) (q (w 0xc12586730106 0x1433580290c76 0x13b417d4085854e 0x3ac02884cf0d02) (w 0x22bc05f854b06a6 0x15a440b832307ea 0xfcc18286ef0d0a 0xc31d824b0ce6))) (q (q (w 0x2c6002866b0052 0x14426784d70d01 0x12ec2458680817f 0x15a427a80bf099e) (w 0x2fe028824b0ce6 0xc14261854b07ed 0x1a142b480eb017e 0x15fc0b6817309ea)) (q (w 0x19cc05884330e3e 0x18ec00688c10496 0xa9c002866b0052 0x21634480850cca) (w 0x112406280ab051d 0x1ffc297822902e2 0x93c129801106fa 0x3342e683d70bfe)))) (q (q (q (w 0x19cc11882a7010a 0xa431d86890496 0x216002866b0aaa 0x1a02010c021001d) (w 0x1db4068859f0926 0x14b4297822902e2 0x11241278253043e 0x4433282b9089e)) (q (w 0x242c06685cd107e 0x1ffc33d886d01e6 0x34460824b0ce6 0xa431d86890006) (w 0x95c002866b0aaa 0x1a6a058c0850cae 0x95c05880ed019a 0x230434480850cae))) (q (q (w 0x21606b800d801a 0x18ac1da872d103d 0x92c33980bb04e2 0x195c002866b0aaa) (w 0x1b040c640b184ae 0x55404f80a50666 0x16ac1dc84010f6e 0x6f42dd85df0bae)) (q (w 0x18f413b839303f6 0x11d408882cb0f76 0x207c20c81311142 0xdc43f409f8aaa) (w 0xb8c2e481630486 0xf3c1e881fb03fe 0x11a423282c70596 0x15c19d40a58aaa))))) (q (q (q (q (w 0x34c2f080d10b2e 0x2dc21c8443019e 0x95c32b809f014a 0x1c84118863b010a) (w 0x19ac2aa80290006 0x208408e40a5800a 0x11cc0fc80f50722 0x4ac13982cb009a)) (q (w 0x18ec09986170e7e 0x17941fd404d8052 0x1ebc1da80d100ae 0x34c21980a50886) (w 0x1ecc0268111019e 0x19cc2b3812b016e 0x195c04f832f0496 0xc006808504ae))) (q (q (w 0x1433580290c76 0xd406840578462 0xcdc09587b30726 0x3d418284330672) (w 0xf1c2d086ff0d46 0x15c0288295011a 0x195c09986170162 0x19cc2b3808504ae)) (q (w 0xc006863b0496 0xd6002866b0052 0x195c02bc2570df1 0x185c031804d010b) (w 0x19cc2e6832f11a6 0x19ac00680350496 0x110c2f0404d800a 0x165c390804d0872)))) (q (q (q (w 0x440b8852f0452 0x3342e68253049e 0x18ec1258673006a 0x1433585550052) (w 0x341528084806b 0x3a01ac67b006a 0x95c41180df1216 0x14335824b0ce6)) (q (w 0x227c2b88684809b 0x185c028883f0406 0x20c05886ed01d6 0x19940268657007a) (w 0x92c339867b006a 0xa4002866b0c76 0xf1c3b74035801a 0x2304075403d81b6))) (q (q (w 0xd401e883f0d86 0x19ac1258673001a 0x13432b8083000a 0x9cc13f83d0809b) (w 0xb1431580ab0c2e 0x155431d80c50f42 0x16743f982a50022 0x5c42978229044e)) (q (w 0x195c1528253049e 0x173402b80110c76 0x340148231019a 0x14335824b0ce6) (w 0x115c3cc858480af 0x159c02b876f0a8e 0x92c339800d006a 0x1a02031c0050cd6))))))) (q (q (q (q (q (q (w 0xa5403984cf05f6 0xa4075883500a2 0x152c0268665007a 0x11ec3b283050ede) (w 0x15c0e6806306a6 0x19cc00684570ace 0xd4002866b0496 0x3c411f84a68107)) (q (w 0xf4c021868105ba 0x20c04d88c10b5a 0x1d9402686650aaa 0x1dbc2a583b50a72) (w 0x734031835308f6 0x3422b856700ae 0x14335824b0ce6 0x84089400d806a))) (q (q (w 0x861fa803f078e 0x19cc2e680e3038d 0x34002866b0496 0x13615287a0806b) (w 0x4d433d80d50c55 0x1b5c1018617027a 0x1a1202bc11f0d12 0xc1442a86970b82)) (q (w 0x115c3b787650a8e 0x18ec006800300ae 0x19ac12586730052 0x92031c657000a) (w 0x4d43158419013e 0x15c15281330c2e 0x19ac006863b0462 0xa432b8003000a)))) (q (q (q (w 0x340728034804b 0x96012867b00c6 0x47c07788310041 0x159c09b862b04ae) (w 0x4fc33d824b0ce6 0x14335800d004a 0x10cc18f80ac8043 0x9c41da86a307ee)) (q (w 0x106409d811f1182 0x19cc2b381370c56 0x4fc33d85550496 0x14335800d004a) (w 0x99438940218042 0x117423783530722 0xd621983ef08b6 0x984342831d025d))) (q (q (w 0x1db202bc6af060a 0xce42c683050e66 0x199438980590876 0xc31d824b0ce6) (w 0x4ec30b82570052 0x34012813f0cf6 0x1622001c0050cd6 0x1ccc2a38245059e)) (q (w 0x1a12031c56707e2 0x18c182831d04c2 0x38c01a80570006 0x8406685cd01c2) (w 0x47c31d824b0ce6 0x106409d82570052 0x1433581370c56 0x34012813f0cf6))))) (q (q (q (q (w 0xc3ff84708007 0x4dc33d862b0832 0x3408f8025027e 0x16c2001c0050cd6) (w 0x2f4079400589c6 0x8617c83dc801b 0x166a012c55f0929 0xdd415840298546)) (q (w 0x1e3c34685790502 0xf5429383b906ae 0x106423680a70e0a 0x11cc0dd894a806b) (w 0x1f2c2b582b30a46 0x4ac16587931066 0x5bc08a4057855a 0x20e22c874e80c7))) (q (q (w 0xbe1ae802f074d 0xd4a042c4531109 0x1e42046c5250eaa 0x109c010409f82e6) (w 0x2ae06e8862814b 0x19cc056c24b0cd5 0x5dc0eb81e08163 0x2de15b81d909f2)) (q (w 0x15cc22d80fd0d99 0x2fe331858e8177 0x3162dd87430d75 0x772068c0cd0e39) (w 0x212c39d40d5884e 0xdbc27940d78ac6 0x137418e880c81bf 0x19d4003866c81c3)))) (q (q (q (w 0x39e2af83e281c7 0xd4a07ac01f001d 0xeb410740fd8792 0x13f42a2892681ff) (w 0xd4c3cd80208203 0x36418683ec8043 0x8ec06985d281b3 0x1574110889b046e)) (q (w 0x3340b68594820b 0x216a086c89b0e06 0x35c32441138a0e 0x4561e087d481af) (w 0x16da090c39f1019 0x8bc07e412384ea 0x120409c843081fb 0x4b61a8834d08f2))) (q (q (w 0x1baa014c29d0051 0x45c1f2412f817a 0x226208bc4750232 0xc64451411989ba) (w 0x48614381208263 0x99a02bc44500ad 0x116c195413385e2 0x8b4324413d86a2)) (q (w 0x5362af8828828f 0x14220aac1250c41 0x3743f641578706 0x58e123864882bb) (w 0x32a061c0c30c91 0x158c32440cb8462 0x5a612c864882cb 0x19220bbc2310531)))))) (q (q (q (q (q (w 0x8c412e415f82be 0x59e118816682f3 0x19220b5c23102d5 0x8c40d9417b8ec6) (w 0x2e00586488337 0x19220d5c8890c91 0x1b3c32441b39016 0x6f62d486488377)) (q (w 0x24020e2c8090c91 0x8c423e41c78462 0xe001864883ab 0xd0a099c2310265) (w 0x4fc1d686cb000a 0xabc15a85be800b 0xdac11a41d78b3a 0xefc3e041d98152))) (q (q (w 0xc7c409884283bb 0x784489859083c3 0xbac06a86bd0a66 0x1afa06ac3bf074a) (w 0x244c059800f01ba 0xbcc00741e181aa 0xf7c299808d07ba 0x23606a83bf03c2)) (q (w 0x114445780970819 0x14d4362808d06a6 0x3540f083df0a66 0x36c1fc408d877e) (w 0x234213842106a6 0xcfc01f80f4812f 0x1a9c007403f87b2 0xc6435783bf007e)))) (q (q (q (w 0x25c046845510ee 0x10842138353075a 0x116c2c2403f811a 0x194a046c5670ae6) (w 0xb64183407980f2 0x156204bc5a30536 0x34c12840d589a6 0xd8c44240f582e2)) (q (w 0x3a0f0c4570a12 0x1c0a0f2c0b9015e 0x10e42ef41e982e6 0x7b623a8471072e) (w 0x22ac37b80290449 0x77c37e40298152 0x33c0eb41df83b6 0x7c605e886883df))) (q (q (w 0x7d630084290cf5 0x7de446883f0c11 0xd4a0fec363085d 0x7dc0ffc3630742) (w 0x138c099420f8782 0xdfc1a94133841e 0x139c35b834106ca 0xf042a582f10abe)) (q (w 0x4cc0fb888d107e 0x4cc0ff81aa8267 0xd12099c3c103ee 0x65c23a41ab905a) (w 0xcbc24780610c16 0xe4420781f10796 0x138c0d583b1108a 0x4cc446855f0efa))))) (w 0x4cc3be800f05e2 0x99c55f111a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,52),(2,8301940165559004364936),(3,15100207189),(5,1026937826451808308),(6,959367886438375560),(11,123705862881296),(16,8043739796118229385349),(18,1062976521022120100),(19,8523427204579470598241),(20,19275834420027705017525155999481397269),(23,8449532134190483841062),(24,31435871780652443064893447),(26,4685909895568832241693),(29,4280027476153818587141),(30,140202833797267),(31,123709488275657),(34,35062243352582662803062790),(37,1108007568553951367),(38,4362412049),(42,9371648620262064889941),(43,8523620417),(45,2656412220204165152772),(49,468401852191678500),(59,66498484090639526938181777),(60,69823768085962437826478144),(61,1148538315932745878),(63,12885614645),(64,122607224619151),(65,140202833731744),(66,1148541614803345601),(67,15436677225),(69,900799096821628960),(70,140203706245335),(71,3099179117818564100100),(72,222105711403052),(74,6789194548878142374023),(75,9408839333890665005097),(79,495453140527947798),(81,454892702778236933),(82,1013427027905249413),(85,127008023134343),(86,1736791),(88,1753300),(90,959379434061930643),(91,572014334193319983),(93,631415919036265033522105000068),(95,631423777755140872551546732710),(97,14295408692),(98,25691813727839492241653766),(100,1108007568553976006),(101,7822122130718134927413),(104,10134478901),(106,3726656680789190975524),(107,64987621964039613358063668),(108,51682885574663),(111,130307430523052),(112,1040449725382860933),(113,1144038014773264510),(115,8449599695888791928980),(122,3355779079),(123,140194443763751),(124,4501284810151336230941),(126,74357940935334443680751763),(127,8560302670631664877704),(128,140203236548798),(130,38386531012020122845216786),(131,292763115857379348),(132,51130847731741),(133,287227478770268138104332369926),(134,574474001885821943895133003829),(136,436895898267099168),(137,1148544913673674942),(138,1098998719897116820),(139,436901396831928373),(140,1071983719337238694),(141,572010483352510493),(144,70126220946838673094656133),(145,2068966730215651793863039443591174),(150,1013431976177828047),(151,117111747322013),(152,968387732828618887),(153,15369674953),(158,9408947489558740263112),(163,12013690932),(166,8523427206229543993549),(167,454899300049502253),(168,17115859191956264694519286157690511378),(170,954848889419759649),(171,1148541614467702977),(174,1040449725718405255),(175,125905424130100),(177,9002839868169239298100),(178,16443416628),(179,774711505958502453),(180,12416524340),(181,1026915284114505781),(186,27203708975713965157236780),(187,851282595698409525),(188,105565532782645),(189,118211795779636),(193,1148541614467727495),(195,4279937393165282484265),(196,140203236565158),(199,1148524020201029789),(201,5903665250101810143293),(202,15101247573),(203,85771571437601),(204,13429698115552707969092),(205,103915594154037),(206,9408852905719624155286),(214,2361457992901016780828),(216,12886466733),(217,968391031362986036),(221,120960709206068),(222,990909030103826484),(224,1013431975707672733),(226,117107988676660),(227,954848892909838389),(230,1108009218089869462),(234,7416455896730692649013),(235,283750966988161028),(236,46733271146501),(238,1148536116775346377),(239,7449518127),(240,1148541614467686593),(241,77078282337941882249027756),(242,10537312390),(243,15436906601),(244,572013781887393833),(246,14942299599451361714208),(247,283750967323705348),(249,905311496569012357),(250,8154420200081172439093),(254,1008927827197304988),(258,121332028120386467543837097988),(259,2361444477154332344336),(262,1148553160883183793),(269,936854835097075848),(273,722987209224391705216009207848),(286,3320765255823988736044),(293,712789),(305,522446697188958253),(310,30226466269133452689842180),(311,4026966052),(324,106115557081245),(326,238716071434231814),(328,1819489987679658030),(335,9076843046387410395302),(336,122106193677446371126640672),(345,8523595835),(349,140200686117036),(351,140203236532443),(352,139650796069038),(356,74357940935342691024519315),(379,1031448024021835924),(384,9039863975001919627396),(387,495453140528185385),(392,56628405936150),(404,609138438975003871660595593416),(408,527425932905167661400579088532),(414,1013431426824650909),(421,224306412503116),(423,139653010940109),(428,123709890871453),(438,544758000333995134207485255828),(440,3837386691975785865248),(443,126455716831366),(449,140202162659535),(454,69827176546369),(467,125907840344240),(478,6308945939),(490,50583239688212),(494,120960574849172),(498,4161183766),(505,122060220711062),(510,123709353992352),(511,2361457992901016723484),(516,76775866352537745550262422),(527,38385534833790349327089670),(538,436899197472735261),(539,572010485097168925),(542,1148553160547639473),(550,139644487000149),(560,9408884439714182652111),(580,90715413979165),(596,436884902009765917),(598,19647295310230786880356356),(600,140202431144134),(612,522474188402237481),(615,454910296508121096),(637,13503588686185123004494),(639,1108012517295775942),(656,54429382639636),(657,53332622811168),(664,1071983720276877513),(670,138003609215111),(685,454892702778335252),(693,69825498669118),(696,56628070391816),(699,4095636601008770613294),(702,4095645602710534299716),(709,140203706269886),(710,125357748035653),(716,414377898519330836),(718,222652312633348),(719,224851335888900),(722,69822545518633),(723,3350811),(725,3252517),(727,3350821),(729,30829305680793252013326340),(733,217707194990636),(735,222105241501740),(737,1040453574143418569),(738,495453140528119846),(741,3350845),(742,14429642884),(743,1035953273654026336),(749,1144037465621504206),(751,222657145061452),(753,2250741493063529701382),(757,1031444175731146949),(758,7268485594932174037033),(759,215419098215602639894023913476),(760,5839003701),(761,3837377668281373466665),(762,127008694149255),(763,490941842641748012),(766,224307687555116),(768,85766269542453),(770,125357748199465),(771,287220224957064504800886964228),(775,125909182521477),(781,55529364168745),(786,17047216301),(787,12818563159),(792,56630687735849),(793,631406847849362325410199158806),(795,141571422831291403267050719721793901445126),(799,436891499951816733),(816,1144000075715584033),(837,4362567709),(842,463922444504735766),(843,140203706269907),(844,1144040762612105321),(845,8523595798),(847,5838979125),(848,35738289086493),(849,1148539965200285846),(852,8301994206005149368453),(853,14631444681),(856,123709958095049),(857,64987179143083960426365063),(858,127008962699471),(861,3557064724),(864,2140020493476518051844),(867,382843355278901268),(870,968384434159108228),(872,5839003698),(873,70126110207819738898301060),(874,1062963875161890992),(876,88521222914112),(878,139650796069031),(880,1040471),(883,7416460413525734768776),(884,1044952225297277064),(888,101164196749333),(889,828750302903599237),(891,63775701377060),(894,4161183782),(896,3837377660034230853670),(897,69823350874150),(898,436895898602479645),(899,3726625148993387438100),(900,123709689569486),(901,130857454665901),(902,1148545463630962895),(904,46733271146525),(907,27203967239144242988359686),(910,8523259926),(911,69825297104934),(913,436900846605959197),(915,140203236565127),(916,3557081110),(917,8560320698775009263749),(920,4362510374),(922,69825498677277),(923,1108007568553975958),(925,1098996520874180756),(926,130857454641328),(927,6510092348),(929,1787975784867209222),(930,522468140014272531),(931,60480052568105),(934,9003024534996757225620),(936,123709488226464),(937,1013430327111319709),(939,101165808402565),(940,117107921231941),(941,126457259827241),(944,9408911461310067622054),(947,1040457422433992870),(954,1148544912331448513),(957,1040455222471213192),(962,1148553159809417388),(963,1071984270032773325),(965,8523538485),(967,4026966036),(969,69823350931488),(971,69823350874141),(973,121510330744989),(974,1867893),(975,140202833838287),(976,35738288988177),(978,15302459497),(981,4362510365),(982,1071986467445186736),(987,522470889196527684),(988,572010485097603104),(989,292758717542432797),(990,468430992672604201),(991,8523726945),(993,12818227222),(995,8523620411),(996,53331616145440),(999,572013783833624617),(1003,1148544913740849353),(1005,1148545463832150192),(1008,140203236507838),(1010,123709823779009),(1011,1076486768202145926),(1012,108312969494662),(1013,468396903785209861),(1014,1040449725718405270),(1015,314465183056012789434441646124),(1016,73752740119739232385466516),(1018,1148553159809441964),(1019,9408947493957323702462),(1020,8560329699926614810760),(1021,1040449725382860936),(1022,73752887671172173986431108),(1023,17046446175),(1024,70126220825214540153864254),(1027,981902929958609095),(1031,70126110207823587592184006),(1035,1040453574142902404),(1036,3837359659931050475552),(1038,56629211316271),(1042,140203236270257),(1047,609136020496080754009288392838),(1051,101165808386183),(1052,609131486839519489652144488489),(1054,1040453574143320214),(1056,572010485164662857),(1057,1108003720128938134),(1059,1148539965200146604),(1062,990909029500035205),(1063,4362510358),(1064,9076798001593969025077),(1066,140204511650014),(1070,140202833731774),(1071,382841706011574301),(1072,46733606690845),(1073,1040449725516660871),(1074,120960574365829),(1077,1108003719927685270),(1079,1098995421161300116),(1080,1148544913002610895),(1082,35062833733974058477264941),(1084,6510092336),(1086,1108003719927357575),(1091,1031448024156020871),(1093,1148541614803312848),(1095,292768064733552672),(1096,87970997764105),(1097,69823350931504),(1101,69823350874134),(1103,127008023060627),(1106,609136020754357694537387278470),(1111,1108007568822427798),(1112,1044958822098567304),(1116,108314244595845),(1117,1013430876397371487),(1118,126459138875433),(1119,6308945958),(1123,589329584920792348176835461254),(1125,1148545463832068262),(1126,1842018980395655174),(1128,53332622835729),(1129,53332622778385),(1132,1040457422434017446),(1134,1148544913942175945),(1140,9261373532570748764310),(1141,1013416031782633648),(1142,9408884439714316550316),(1144,114905475432480),(1146,544758000333995118814121066557),(1147,9999654948),(1148,55528894308372),(1149,1837521980522930254),(1151,140202833797265),(1161,120960574890117),(1162,9076870068535266394151),(1163,12818505781),(1169,56629010014249),(1171,1148555359906750654),(1174,968391030222250120),(1175,6308945990),(1179,9076834030390988882087),(1181,959372835851313302),(1182,828750302433910919),(1186,69825901010985),(1187,1040453574143418518),(1190,959367885767114885),(1191,10133946421),(1193,11073396756),(1206,69825297096763),(1208,46732801286149)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506494,get4 s2506494 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506494 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x167a0d5c53f0fed 0x6e437b40338066 0x10cc1e283f083e3 0xb1a0fbc31d0ad2) (w 0xdc1f241ff911e 0x70c43a40378dfa 0x13ac3a185f88387 0x84612d863a841f)) (q (w 0x1cea10ec2af0d3d 0x1f240f6401f803e 0xcd4009803283db 0x6a431d40138676) (w 0x6a627183028067 0x18ea10bc2170c75 0x1d9c3ad415f82be 0x106430f421f8c0a))) (q (q (w 0x4ec49e42258cb6 0x2561048094844f 0x1f9202fc05f0c75 0x8a621582098752) (w 0x252115c0bd0e99 0x25600181af02d6 0x22a0d2c1a50c75 0x4fc33d87ff023e)) (q (w 0x37407882270d46 0x89c219808a845b 0x8b406e80f1023e 0x3c409f867a8117) (w 0x202045c08b01ba 0x107c027863b012a 0x1a6c38f80cf02da 0x10cc01680030572)))) (q (q (q (w 0x89c3c782790d76 0xfcc00181330136 0x374077892d0d9a 0x1ca405181ee809f) (w 0x1e3c0b682810dfa 0x88404a80810d66 0x3bc04d8227005a 0x24b436683f30266)) (q (w 0x18ea016c00301ba 0x13c341802d0ab6 0xc099809b0442 0x24b436688430ace) (w 0x18ea016c0dd01de 0x1f3c027c16d0dce 0x18b431482b90e3e 0xfcc219893b005a))) (q (q (w 0x24b436688430ace 0xb6055808b01ba 0x3a040c0cd0e51 0x151442a408b913e) (w 0x22fa04ac45d08c2 0x89e1c2876102da 0x1892047c019011d 0x88a042c421010a)) (q (w 0x105c47d823d0b5e 0x13a431d42238822 0xb1c11983d2845b 0x17ec04884970332) (w 0x44440c85df0bee 0x53c2ae82e10f6e 0x31c01040918442 0x31e1a6814c8043))))) (q (q (q (q (w 0xea09ec5670279 0x5242f7403b8aba 0x53e109863a829b 0x18ea0acc1590c75) (w 0x136c31d419989ca 0x8be26f863a8427 0x18ea118c4e10c75 0x82c31d42198432)) (q (w 0x1b6036863a8417 0x18ea038c0710c75 0x19431d406780ce 0x5f60be863a80cb) (w 0x18ea0bfc17f0c75 0x58431d415b82b6 0x1ae035863a82c3 0x18ea0b4c1690c75))) (q (q (w 0x67c31d41a18342 0x69e0d3863a833f 0x6020d1c1a30c75 0x6140b34181830a) (w 0x1ce0c2807282cf 0x59a0bcc18502f1 0x616252849f039e 0x193211ac0710681)) (q (w 0x8f6329864b0266 0x60211fc26902ed 0x144c25341eb83d6 0x85c10a818502ce) (w 0x6162aa874482cf 0x8ba10ac3ad0ff1 0x151425c84c30302 0x6d2120c85509fa)))) (q (q (q (w 0x17ca0a7c14f0416 0x52c17080d50326 0x8b41a1419389a6 0x19c354420b80e2) (w 0xb602f802c8487 0x2132122c0a90b65 0x109405d42478f36 0x2ee0ee82470962)) (q (w 0xca124c0671299 0x20bc421424d8432 0x122c0b0872a84ab 0x219418041618426) (w 0xd3c2ed83df07ba 0xefc108802c84af 0x33c256402d8012 0x9561df825484b3))) (q (q (w 0x58a00fc023003d 0x5a4005814702be 0xddc0d2400b82ca 0x1b407440238066) (w 0x58e099865e82bf 0x6e00e801b0d75 0x58a00ec0650499 0x19633c85cf0996)) (q (w 0x81a0b1c37f0da9 0x1b04380818d00a6 0xa0413c828d013a 0x186c0a5855b00c6) (w 0x1aea029c2210146 0x2760eb81490fd6 0x52c05384190b31 0x85c0ac81a28147)))))) (q (q (q (q (q (w 0x1ae035822d108e 0x62c01c814503dd 0x13d40fc8307013e 0x248c0b985150a3e) (w 0x13b43d684a68073 0x5660e5816a813f 0x1f842b9822708bd 0x19cc21f8627124e)) (q (w 0xefc43e416b89fa 0xd8c1b083da834b 0x11741a984f10a36 0x151429b82bb10aa) (w 0x2340d284c30ec2 0x13f40b583bf064e 0x5ae33588250aca 0xc2c0d2c43f125d))) (q (q (w 0x146a0ebc6730397 0x13d405e81fd02ce 0x13b443783db090a 0x17ac18287bd060e) (w 0x4f443583f706a6 0x159c1df800301ba 0x157c099866503ae 0x133433580090d02)) (q (w 0xa0b3c16b0d0a 0x7be2a981d78992 0x13f43ba808d06a5 0x7f40eb868483fb) (w 0x4cc0ee86810f3a 0xc420ebc66b0cca 0xcbc0018255019a 0x1a020fec5670d0a)))) (q (q (q (w 0x84063862b00a6 0xc2e6887106a6 0xcc2010c4d5077e 0x156c31582730136) (w 0x31c34080530c36 0xc110886b06a6 0x13f40468021077e 0x75c19784d503fa)) (q (w 0x20e2010c5670cd6 0x5cc04084870ace 0x3d41074081877e 0x1c1c24b85f30386) (w 0x135c340858d0296 0x19941aa873d09aa 0x151422e87d706a6 0x8842aa89270fc2))) (q (q (w 0x2c427e808d104a 0xd7c2fe41d78796 0x5c406a859f092e 0x1c1c37e80a90142) (w 0x16343d286650296 0x6040c481190d02 0xa6c15d82bd036e 0xc2aa84fd03ae)) (q (w 0x185a06ac3cb0162 0x50c1d5818d00b2 0x13b404f86650a36 0x151422e8353074e) (w 0x2342c3858b0a6a 0xe202cc567041a 0x199421e85110076 0xa2401784ed05ae))))) (q (q (q (q (w 0x1ec3158353026e 0x12dc29583050e0a 0x13d428285030966 0xa6c18880cd00b2) (w 0x5cc26486fd0d02 0xc06a8685099a 0xf2c05885670aaa 0x140c1c1851c805f)) (q (w 0xee2e686a28073 0xa7a02cc953033d 0x68203dc22f02fa 0x5cc2e2409f8286) (w 0x52e101857081ab 0x4f4445879f0e11 0x4b61d1812c82fb 0x159c22b81831149))) (q (q (w 0x183c443800e8303 0x22bc07280228307 0x22c43f482ef0862 0x82c038831f0d9a) (w 0xeb42b38457045a 0x702011c139007a 0x4b431583530272 0x1e1a072c66b014e)) (q (w 0x1c2c0f1418d89ae 0x6020cfc4fd0fb6 0xefc064858b070e 0x4fc16d41c188ae) (w 0x84447541e38422 0x55c09e835283fb 0x1a5c0ce415783c2 0x94c18284f5019a)))) (q (q (q (w 0x115c0b9809701aa 0x214041835281ab 0x7f41fe826902ee 0x84409f818f03c6) (w 0x672041c2170006 0x159412084c30092 0x21542a284fd0d2e 0x13c428d404988ae)) (q (w 0x12419183530752 0xd4c21382088093 0x1a12042c2bf0226 0xd4a089c689128a) (w 0x4fc3a887530452 0x68436e81fc82ef 0x8bc10b821103c6 0x56c2778024833b))) (q (q (w 0x17c033800e804b 0x7240e7803280bf 0x57e04d815e82b7 0x4e05083cd0025) (w 0x68615782b50359 0x151c29e87e707e1 0x6b62b385890b16 0x1e3c16681b90051)) (q (w 0x1482014c5550dee 0xdc417183cd02a6 0x16ac0f682231032 0x9ec13a82910b76) (w 0x1a14048881d0052 0x4ac00182210cca 0x11b2014c66b010e 0xa432b4091822e))))))) (q (q (q (q (q (q (w 0x4f407240298cf6 0x2c4014878f08ae 0x5f4096833c81cb 0x3943008457027a) (w 0x195c00180b10052 0x29c20c80448053 0xb6c08f87c90c56 0x1c4431540458aaa)) (q (w 0xdc02240e584e6 0x199407282d30536 0x8440c780030cf6 0xa40ab8029042e) (w 0x4dc37940298cd6 0xa601480b0808b 0x3340a188f703a9 0x7e41f2816d0346))) (q (q (w 0x1c443c82a50e62 0x9d40a180c481cb 0xdc163816d0346 0xa9439881f90402) (w 0x47c09a861710f2 0x1c4342881d01ca 0x31611686570442 0x31432b88610c55)) (q (w 0x1202062c67b0052 0x115c1d686b10046 0x2c43358029018a 0x1bc412840238006) (w 0x69c0a1816d0d76 0x8b411080710066 0x8c0148211042e 0x4fc07f80048047)))) (q (q (q (w 0x1611680710422 0x48a011c0230005 0x1cfc0e9803703fe 0x1cc409582a510f2) (w 0x8d417a808a8053 0x23640bf831d0462 0x12ac014867a818b 0x1c22072c6570046)) (q (w 0x21542a2819f08c2 0x65407fc2bf08ae 0x396011822f01ca 0x13f4046809506a5) (w 0x8bc39e80b1011b 0x394011821709fa 0x1cf404640958006 0x23610b84fd045e))) (q (q (w 0xad406c83bd0b65 0x36634f843f117e 0x162204ac0950cd5 0xa6c066830511d2) (w 0x159c4918311012e 0x3960508184812f 0x181a03bc13500ed 0x26c38341178e86)) (q (w 0x9640c341238326 0x1cc4152816f07ca 0xa32096c22101ea 0x272031c22100c6) (w 0x248c1888173019e 0x199204ec22101ea 0x1a020a9c09509aa 0x19ea0abc09509a2))))) (q (q (q (q (w 0x1a120b7c27d0952 0x13340a9815711ba 0x45c2dd4173812a 0x88415a82af01ea) (w 0x45e04a89710aaa 0x29c20c81850b39 0xad407a81a10b7e 0x45c12f822112e2)) (q (w 0x45e15280a7812a 0x16a07bc0f70129 0xf3417084710252 0x2840b880f70386) (w 0x9bc0c581910866 0x6dc0a287850d76 0x155404a8971022e 0x92c33981730ace))) (q (q (w 0x16e33d80030536 0x6b204bc0970005 0x78401e86530306 0x15cc1a9858b09fa) (w 0x217422b85670b12 0x195201ec0070ce6 0x13d404a874703c2 0x15cc1a9858b09fa)) (q (w 0x19cc22b85670b12 0xf601e885d000e 0x16e14d805b054a 0x195a050c8790cf5) (w 0x254491868503ae 0x16c05080f78006 0x62439381ea822f 0x2544918684828b)))) (q (q (q (w 0xfec193802e82e7 0x5cc27e86970cae 0x159c04a83e5019a 0x48c332402f8006) (w 0x11cc0cb811f0d02 0x146c1c883ab06ce 0x195c15d820d09e2 0x5b434281450232)) (q (w 0x2542b389230dfa 0x116c2c183530006 0xbe017843308ba 0x19ec050811700b6) (w 0x3da050c0010ce6 0xbe0008673005e 0x16c3d088ff0c2d 0x3de05880950142))) (q (q (w 0xaf402441178cae 0xafc08b82bb104a 0x35401e868509fa 0x405080f70ce6) (w 0x55a000c05b012a 0x1a1201ec15311ba 0x25400080a1899a 0x181418e80b081ab)) (q (w 0x1bf40b681891196 0x25400084c500b6 0x4b2000c00301aa 0x25402dc55512e2) (w 0x98c05340d58006 0xc11085550002 0xbe33d80d5005e 0x2c2053c0950142)))))) (q (q (q (q (q (w 0xbe01780a7007a 0x1c3398457012d 0x12201ec095005e 0x1260d784fd057e) (w 0x12434284cd0079 0x19cc22b8657108e 0x40fc809501aa 0x6335802f000e)) (q (w 0x13f415f818d06a5 0xfd406687c2805f 0x41df8567035a 0xefc2b38850807b) (w 0x7c07940498002 0x10bc06b800f021e 0x4f4025800b06d2 0x5ec0dd80c302d2))) (q (q (w 0x7e0b283bf0ace 0x12632b80010092 0x1ca414d816d017d 0xc8c1fd80cd07ca) (w 0x41df85670a0e 0x1b3405a8806812b 0x25e0ee82470176 0x195c31586010d15)) (q (w 0x1241f88097014f 0x12600083bf0ace 0x24dc03580db0d99 0x6bc01e873707e2) (w 0xefc2b380490fea 0x6ac463403d8002 0x93c394829b02da 0x159c05583f5019a)))) (q (q (q (w 0x88400085c3077e 0xf411784fd012a 0x51c16487f0807b 0x1b340e28097037a) (w 0x6cc02583f1091a 0x5941df85670266 0x7e000803d003e 0x19c00e814101e5)) (q (w 0xd4c00787e9022a 0x5a4438886f0016 0xefc055817b0186 0xf4046822f02ca) (w 0x2e000801f0b86 0x37c0e881e30361 0x53c01c81630332 0x140c3cf85850aea))) (q (q (w 0xfc1df81810382 0x3fa00ec5670192 0x4005801d045e 0x4b401086568017) (w 0x159c01d804b0022 0x155c00583bf0796 0x7bc0b3400b8002 0x2c001401d8d0a)) (q (w 0x7e05e80768017 0x9cc3008617081e 0x4ac16388d308e2 0x433d8657054a) (w 0x116c1a984570866 0x3a01cc00b08ba 0x24b4079803b8182 0x185c036813b007b))))) (q (q (q (q (w 0x19ec016821111a6 0x115c21980010072 0x17ac07340398016 0xe601c80028093) (w 0x47c0cb806d0079 0xefc061886e807b 0x17b4340404b82ca 0x7c02483dd04e6)) (q (w 0x5d200fc353017a 0x5bc35087bb03f6 0x840b5801c8093 0x2c22b83cb0cae) (w 0x104c024401d8002 0x1f24207801f0c56 0x185c00e812b08e2 0xd5422b843311a6))) (q (q (w 0x2c22e845b06a6 0x12c01c84d50002 0x117422d83530002 0x2c22b867b0016) (w 0x860978664803b 0xe611680710dd1 0x116c1a980010cca 0x12600e800b08ba)) (q (w 0x116c1a98021014d 0x400e800b08ba 0x1d6c06386048043 0x1dd4040868480cf) (w 0x7433281330d02 0x116c1a980210092 0x76000800b08ba 0x19c09987751179)))) (q (q (q (w 0x116c1a98001003a 0x84024800b08ba 0x116c1a980010096 0x3ea005c00b08ba) (w 0x154336401d8126 0x187c11287348043 0x12e00586888093 0xa843f74055888a)) (q (w 0xc3c01840678bbe 0x8dc294852d09f6 0xb3446683cd0372 0x11c4033827b020e) (w 0xe4c2ef86030696 0x155c08887b908e6 0x1aec1ff878e8063 0x1a6c00e811c80cf))) (q (q (w 0x864044807d0572 0x40c309806d026a 0x11c02c401d8f8e 0x3a404d80af001e) (w 0x86c04480750b9a 0x85c09b861700da 0xe443dc801d0422 0xd2c2d3803108e6)) (q (w 0x154239839b0726 0x19ac02587b90222 0x1c8c315401d8cca 0x76335801d00aa) (w 0x6fc14140318256 0x172c009878f0d76 0xadc0ef857e8027 0x33c1228066808f)))))))) (q (q (q (q (q (q (q (w 0x77c27b871f006e 0xacc3df82b90d36 0x119c159801311f6 0x12c081801388d6) (w 0x1c5a02ac031003a 0xae4033856b006e 0x11c035c39700b3 0x40c222846d0566)) (q (w 0xc402a804b1082 0x3340af40558cca 0x4a434d80670c2a 0x84402382b3023e) (w 0x7409584450c9a 0x2c02a866d0206 0x1b6005866080ab 0x1d600e8055088a))) (q (q (w 0xc411281090025 0x4e00e805500da 0x11b430f839300d5 0x1d401a82b3008e) (w 0x154018806d0026 0x7402a8155003a 0x13d448a871e8027 0x122c22287bf0572)) (q (w 0x21c2b484c50f4a 0x199a009c0130096 0x16c009401d8092 0xf341c9857c8063) (w 0x1efc3e3806700b2 0x1a24023c5a5082e 0x40c009800b0062 0x1f1c03580908063)))) (q (q (q (w 0x12c2d280499082 0x4c018805b0206 0x61c01b84ac8063 0x1562d28557054e) (w 0x11a018c0310cc9 0x2c010841900b6 0x122010c0310026 0x39402a85a50e6a)) (q (w 0x2c010868912e2 0x2c018801d0026 0x8618e8120803b 0x17a018c0b300bd) (w 0x11e07880ed015e 0x1261d083190415 0xd3427f83a1101d 0x56c28b405589ba))) (q (q (w 0x16610b84fd11da 0x8ea01dc0b30075 0x1a0202dc2370bc6 0x4cc33f406b8266) (w 0x1d6110810a80db 0x19b203bc06b0cc9 0x18cc34a407d803a 0x2c33940818616)) (q (w 0x2c32740898d12 0x2c33e408d8cb2 0xa6c08040918cde 0x1e3c0df86ba8127) (w 0x155c0f88892812b 0x2c338409784f6 0x10cc40040b38d06 0xa9c381810d02da))))) (q (q (q (q (w 0x1960328668816b 0x2ee32e800b0ccd 0x2fe316800b0c45 0x1952000c0010cd9) (w 0x1e626684d100f2 0x12404585db1225 0x2c0ae85c3042a 0x8fc0f1404980e2)) (q (w 0x84410b822b03fa 0x30e0cf88548183 0xec00782f701f9 0x941df81b50156) (w 0x1ec35a855f02c2 0x78a063c5690916 0x32610b81fd0582 0xd4c2bf83a91175))) (q (q (w 0x73409c835909ea 0x5b4066862b0976 0x884381889b10be 0x195c044866b054e) (w 0x1ad403d80c70192 0x1ee2b4800b0916 0x37402f8045001d 0x672022c04701b6)) (q (w 0x85c12181e302b2 0x1c410a40478422 0x23d403a405f845e 0x33c35081390852) (w 0x213c05382a701a6 0xf2c1df80ab0076 0x224203ac5570586 0x18ac267813903ca)))) (q (q (q (w 0x1e5c33286810cd6 0x2d40668305064e 0x17c11780751136 0x66c0f1405f8112) (w 0x2c0bb82170192 0x1a14339805f0cae 0x844022405f8cf6 0xe8c22c80c2808b)) (q (w 0x1a14109807a80eb 0x17e33d805f0ce6 0x2b402f407b8dc2 0x2b62f8805e814f) (w 0x26c05e86010f1d 0xc6c15f8352816b 0x143bd80390cb2 0x11c32c403980e2))) (q (q (w 0xca4049869e808f 0x11c2b284fd0e1a 0x41f3822f0072 0x19ec03d80ad000e) (w 0x1d4017400180be 0x1c0608658800f 0x1e2af8213004a 0x96076803101e1)) (q (w 0x19ec03d80ad000d 0x634280a70002 0x2003c2310091 0x8e2014c4ab0052) (w 0xbe2ab8237011e 0x362003c0070ce5 0x155c11b82390032 0x199425580010442)))))) (q (q (q (q (q (w 0x209448b82d28033 0x844344801904e6 0x6604480290cae 0x32018c0590d11) (w 0x844018400d826e 0x4cc03882310cae 0x1b8400cc0290032 0xe609b80448063)) (q (w 0x19ca014c0290cad 0xc43158137008a 0x76c2bb40458052 0x15ac20d87c9008f) (w 0x1efc39a81250dfa 0x126000865d0572 0xae43df80470df9 0x10dc33287c90c7e))) (q (q (w 0x844000802d007a 0xa402280490206 0x1c25580190062 0x6605880078062) (w 0x1b4c01582170065 0x1c4118831d046a 0x84400c8013018a 0x1c25580010052)) (q (w 0x199200cc685000f 0x1a62014c0190396 0x202015c0070106 0x1a2433283e50536) (w 0x4fc01280cd0056 0x84401480010cf6 0x19ea000c67300fe 0x9603f8001000a)))) (q (q (q (w 0xef421a852302a1 0x18ac21f81a5024a 0x3400c802500d6 0x1c4110807f0422) (w 0x19cc37086730002 0x38c226867a8003 0x1c00080230cda 0x12c000c6730dc2)) (q (w 0x3402b8656801b 0x7d409c836c8033 0x19ec01f80b50c56 0x226c01b802f04e6) (w 0xf2c11082a70f2e 0x6432b8001077e 0x50c3634019801a 0x16740d1801b0152))) (q (q (w 0x5b40678291045a 0x93c01b82c703f2 0xa9443c812b0e62 0x1a1c110881d00e2) (w 0x19b400380010016 0x4009800b00ae 0x47c29140238032 0x26c46681d50696)) (q (w 0xd427b8067019a 0x1f1c12780370ad6 0x4c15c84450f7e 0x88405b80190c9a) (w 0x2c01186550cb2 0x1b32011c0070002 0x7540f9820b015e 0x43158139075a))))) (q (q (q (q (w 0x8c3cb867b004b 0xe32014c89b019a 0xf4c19b8527095e 0x8cc2ce801b002a) (w 0x81200ac5570522 0x7643c982c5024e 0x19ac3328105002a 0x88405b8703012e)) (q (w 0xa9c01b83e700be 0xa4000889b019e 0x22432b80230032 0x60a00ac00107ce) (w 0x19ec0f3802501b6 0x15c0008015000e 0x15c02f84cb0cca 0x1e5c00a800107ce))) (q (q (w 0x41f380890cae 0xae402786fc802b 0x1fc200cc0710422 0x150c1ef8099080e) (w 0x24ec12a800f0a66 0xae412780cd0492 0xefc2318221000e 0x4c016803b0422)) (q (w 0x4e00a80190002 0x32011c0390001 0x66404f400d8026 0x14cc3fe828d042e) (w 0xb4124803b04aa 0x8440008007077e 0x4fc10b82da8027 0x1c4413982110cf6)))) (q (q (q (w 0x5b406680130cd6 0xae437e824f006e 0xf9c02f8221016e 0x4011862b0032) (w 0xcc24480648027 0x8440038071000a 0x18ac0438217098a 0x2240098023000e)) (q (w 0x5400083e7001a 0x18740f486288003 0x14c11e40058002 0x143c7800104fa) (w 0x26c19783cb017a 0xd0c0d4833e800f 0x10cc1a784730722 0x2bc05c86cd07e6))) (q (q (w 0x3c408f80ef0016 0x1932006c00102f2 0x6c13640138236 0x1ee423a83d50882) (w 0x4c05184190e46 0xcbc003800d000a 0x3bc04d80f1023e 0x272002c00102f2)) (q (w 0x2c0028687012a 0x40bc80ef0136 0x1e3f6800c800b 0x32c45c88f1067d) (w 0x3c408f80ef000e 0x227c3f6800102f2 0x1441e8433063a 0xcfc1c085da800b))))))) (q (q (q (q (q (q (w 0xc742e182f31226 0x1c74096808c800f 0x36c06e800f0022 0x155c1f38005019a) (w 0x251432a40058002 0x227c006c00100ae 0x140348061001e 0x2340a586188027)) (q (w 0x3c44f80130d0e 0x144037806900c2 0x400583e7000a 0x16ec3a188f8800b) (w 0x1fb413a86770cd2 0x5c433c818711b2 0x7a415380d102da 0x194404b87030b4a))) (q (q (w 0x155c1f380050122 0x1d6419b40058002 0xc14028811f08e2 0x210c07780ed0866) (w 0x2ac01d8569128e 0x15c32580d1077e 0x14006800102f2 0x7402b864c801b)) (q (w 0x2c3448005001a 0x4409640058cf6 0x3b441b80db001e 0x4e4000855702f2) (w 0x13430b400d800a 0x5e4078805d0002 0x400780dd0272 0x1400680af0172)))) (q (q (q (w 0x52447b80ec801b 0xab43d0812d002e 0x253c00085570f2e 0x140008179055a) (w 0x443d580be8023 0x107a006c00d07ce 0x1e3c35d843312da 0x3b43ab809b102e)) (q (w 0x248c06680cf0caa 0x88415c80f5049e 0x2c006865902f2 0x3423186d90002) (w 0x9e407c4005800a 0x18c067841f0ada 0x88415c80f5049e 0x2c32c80118002))) (q (q (w 0x1600680050c3a 0x10c0308041043d 0x15c343400d8002 0x10242b480138cf2) (w 0xc7c1f983430702 0x426684c50016 0x102200ac00d01ba 0x18142b483270d6a)) (q (w 0x2c00080150eb6 0x1b43ad401581ba 0x133426883bf10c6 0x5200bc0dd0002) (w 0x3bc00b81c70272 0x3606e800d01e2 0x19da00ac0a10001 0xd0417a80b300ae))))) (q (q (q (q (w 0x2c1f38013063a 0x426684d1098a 0x15c05d4017800a 0xf9c00b80198cbe) (w 0x5e000800509aa 0x1a4007889f0025 0x6400084cd0016 0x6e00084d507ce)) (q (w 0x62011c0690115 0x6c00980170116 0x133426a800b07ce 0x140008179001a) (w 0x1994010808a8027 0x13542628013002a 0x140008179001a 0x2c0138658801b))) (q (q (w 0x133432a84d10ca6 0x135432580790ca2 0x160068001000a 0x3600588d10c31) (w 0x4e00581130001 0xe2409885310605 0x57440b8409069e 0xc742b4800901ba)) (q (w 0x15406884088013 0x3c003831d0ad2 0x2c0048023113e 0x7dc00640078026) (w 0x1fec1c883b10d56 0x2401180070cfa 0x3a003c00b0026 0xeb444f85f501c2)))) (q (q (q (w 0x3aa003c0070026 0x15a4435894704ae 0x261df80ab0076 0x4dc006c0110c55) (w 0x2c00380050012 0x7c31540098026 0x294213801100e6 0x114409f835301d6)) (q (w 0x1c43589470012 0x2ac01d85690002 0x140448013077e 0xf9c04480d107ce) (w 0x33c31b802e8013 0x3d43e3806707ca 0x169411080110572 0xb0c03e801d0002))) (q (q (w 0x240058007000a 0x340bb867a8013 0x241f380050112 0x13540038664800b) (w 0x19ca002c001000a 0x195c11080050da2 0x1aec02d8636800f 0xad41de814d04de)) (q (w 0x155c34f821d087e 0x3d433982210002 0x8841e58001000a 0x19ca004c0070586) (w 0x1a12005c0050f16 0x1a7c318829b010a 0x19cc00586890002 0x1400380090cf6)))))) (q (w 0x1600280b0800f 0x135403b4007800e 0x14000800709a2 0x6) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h62 h64 h76 h91 h108 h120 h126 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506494 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1196,(R u37 Z2287 37),Z3823⟩,⟨(R (R Z350 u69 69) u79 79),Z1517,(R (R Z2486 u108 108) u128 128),(R (R Z4146 u62 62) u126 126)⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1761 u97 97),(R u120 Z2839 120),(R (R Z668 u69 69) u79 79)⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1986 101),(R (R Z3237 u59 59) u191 191),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1239 27) 57),Z2356,Z3950⟩,⟨Z469,Z1557,Z2589,Z469⟩,⟨(R u15 Z779 15),Z1801,(R u57 Z2916 57),(R u15 Z779 15)⟩,⟨Z1037,(R u120 Z2043 120),Z3328,Z1037⟩⟩,⟨⟨(R u65 Z117 65),Z1335,Z2390,Z4038⟩,⟨(R u76 Z500 76),(R (R Z1605 u79 79) u91 91),Z2645,(R u76 Z500 76)⟩,⟨(R Z827 u79 79),(R Z1868 u108 108),(R u121 Z2937 121),(R Z827 u79 79)⟩,⟨(R u21 Z1083 21),(R u121 Z2096 121),Z3525,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z176 76),(R u21 Z1452 21),(R Z2432 u79 79),Z4106⟩,⟨(R u76 Z592 76),Z1726,Z2683,(R u76 Z592 76)⟩,⟨Z925,(R u101 Z1932 101),(R u121 Z2981 121),Z925⟩,⟨(R Z1154 u151 151),(R Z2167 u108 108),Z3665,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1213,(R u101 Z2313 101),Z3868⟩,⟨Z404,Z1529,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4167 u62 62) u126 126)⟩,⟨Z684,Z1771,Z2850,Z684⟩,⟨Z992,(R u101 Z1998 101),(R Z3260 u128 128),Z992⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1251 27) 57),Z2368,Z3954⟩,⟨Z479,(R u15 Z1561 15),Z2593,Z479⟩,⟨(R u15 Z786 15),(R Z1813 u97 97),(R u57 Z2925 57),(R u15 Z786 15)⟩,⟨Z1041,(R u120 Z2051 120),Z3488,Z1041⟩⟩,⟨⟨(R u65 Z128 65),Z1339,(R u15 Z2398 15),(R (R Z4048 u62 62) u126 126)⟩,⟨Z505,(R (R Z1630 u64 64) u160 160),Z2651,Z505⟩,⟨Z897,(R u37 Z1879 37),(R u121 Z2941 121),Z897⟩,⟨(R u85 Z1106 85),(R u121 Z2109 121),Z3602,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z182 76),(R u85 Z1475 85),Z2444,Z4115⟩,⟨(R u76 Z612 76),(R Z1735 u33 33),(R u120 Z2692 120),(R u76 Z612 76)⟩,⟨(R Z932 u81 81),(R u101 Z1936 101),(R u121 Z3039 121),(R Z932 u81 81)⟩,⟨(R u85 Z1159 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3689,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z35,Z1220,Z2330,Z3896⟩,⟨(R u1 Z414 1),Z1540,Z2551,(R u1 Z414 1)⟩,⟨Z718,Z1782,(R u120 Z2895 120),Z718⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,Z3317,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1288,(R Z2380 u126 126),Z4019⟩,⟨(R u76 Z488 76),(R u27 Z1566 27),(R (R Z2615 u59 59) u179 179),(R u76 Z488 76)⟩,⟨Z793,Z1822,(R (R (R u57 Z2929 57) u59 59) u185 185),Z793⟩,⟨(R u85 Z1062 85),(R u120 Z2056 120),Z3500,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2409,Z4070⟩,⟨(R u27 Z528 27),Z1646,(R u60 Z2662 60),(R u27 Z528 27)⟩,⟨Z903,(R u101 Z1895 101),(R u121 Z2945 121),Z903⟩,⟨(R u85 Z1111 85),(R (R Z2140 u44 44) u170 170),Z3635,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u85 Z1487 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4125⟩,⟨(R (R u76 Z616 76) u108 108),Z1752,(R u120 Z2795 120),(R (R u76 Z616 76) u108 108)⟩,⟨(R u27 Z944 27),(R u37 Z1959 37),(R (R Z3129 u53 53) u62 62),(R u27 Z944 27)⟩,⟨(R u85 Z1169 85),(R Z2217 u108 108),Z3756,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),Z2342,Z3917⟩,⟨Z455,(R Z1551 u126 126),Z2579,Z455⟩,⟨(R u15 Z734 15),Z1796,(R u120 Z2908 120),(R u15 Z734 15)⟩,⟨Z1019,Z2026,Z3322,Z1019⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1311 u28 28) u154 154),(R u15 Z2386 15),Z4027⟩,⟨(R u76 Z496 76),(R u27 (R u15 Z1572 15) 27),Z2641,(R u76 Z496 76)⟩,⟨(R u76 Z816 76),(R (R Z1843 u44 44) u164 164),(R u121 Z2933 121),(R u76 Z816 76)⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),Z3519,(R u21 Z1077 21)⟩⟩,⟨⟨Z160,(R u76 Z1434 76),Z2416,Z4078⟩,⟨(R u27 Z532 27),(R Z1657 u128 128),Z2676,(R u27 Z532 27)⟩,⟨Z921,(R u37 Z1907 37),(R u57 Z2954 57),Z921⟩,⟨(R u21 Z1141 21),Z2161,Z3645,(R u21 Z1141 21)⟩⟩,⟨⟨(R Z296 u69 69),Z1506,(R (R Z2482 u108 108) u128 128),Z4134⟩,⟨(R u15 Z621 15),Z1756,Z2824,(R u15 Z621 15)⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z959 u17 17)⟩,⟨Z1182,(R Z2221 u108 108),Z3813,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1199,(R u101 Z2304 101),Z3824⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1524 u62 62),(R (R Z2487 u108 108) u128 128),Z4147⟩,⟨Z671,(R Z1763 u97 97),(R u120 Z2840 120),Z671⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1987 101),Z3257,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2359,Z3951⟩,⟨Z476,(R u27 Z1558 27),Z2590,Z476⟩,⟨(R u15 Z780 15),Z1808,(R u57 Z2917 57),(R u15 Z780 15)⟩,⟨Z1038,(R u120 Z2045 120),Z3351,Z1038⟩⟩,⟨⟨(R u65 Z118 65),Z1336,(R u15 Z2391 15),Z4041⟩,⟨(R u76 Z501 76),Z1606,Z2646,(R u76 Z501 76)⟩,⟨Z883,(R Z1869 u108 108),(R u121 Z2938 121),Z883⟩,⟨(R u21 Z1085 21),(R u121 Z2100 121),Z3545,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u21 Z1456 21),Z2435,Z4107⟩,⟨(R u76 Z596 76),Z1727,(R u120 Z2685 120),(R u76 Z596 76)⟩,⟨Z927,(R u101 Z1933 101),(R u121 Z2982 121),Z927⟩,⟨(R u85 Z1156 85),Z2168,Z3666,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1215 120),(R u101 Z2317 101),Z3870⟩,⟨Z405,Z1532,(R u121 Z2516 121),Z405⟩,⟨Z687,Z1773,(R u120 Z2888 120),Z687⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1999 101),(R Z3261 u128 128),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),Z2370,(R (R Z3959 u62 62) u126 126)⟩,⟨(R Z480 u12 12),Z1562,Z2594,(R Z480 u12 12)⟩,⟨(R u15 Z787 15),(R Z1814 u97 97),(R u57 Z2926 57),(R u15 Z787 15)⟩,⟨(R u21 Z1050 21),(R u120 Z2053 120),Z3491,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1340,(R u15 Z2400 15),Z4067⟩,⟨Z510,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u60 Z2655 60),Z510⟩,⟨Z898,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),Z898⟩,⟨(R u85 Z1107 85),Z2117,Z3604,(R u85 Z1107 85)⟩⟩,⟨⟨Z183,(R u85 Z1481 85),Z2450,(R (R Z4122 u62 62) u126 126)⟩,⟨(R (R u76 Z613 76) u108 108),Z1749,(R (R (R Z2777 u53 53) u56 56) u62 62),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z934 u81 81),(R u101 Z1937 101),(R u57 Z3117 57),(R Z934 u81 81)⟩,⟨(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3742,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1221 120),Z2333,Z3903⟩,⟨(R u1 Z417 1),Z1543,(R Z2562 u178 178),(R u1 Z417 1)⟩,⟨Z720,Z1785,(R u120 Z2898 120),Z720⟩,⟨Z1016,Z2016,Z3318,Z1016⟩⟩,⟨⟨(R u1 Z92 1),Z1305,Z2382,Z4022⟩,⟨(R u76 Z489 76),(R u15 Z1569 15),(R (R Z2616 u59 59) u179 179),(R u76 Z489 76)⟩,⟨Z797,Z1831,(R u121 Z2930 121),Z797⟩,⟨(R u85 Z1066 85),(R u120 Z2057 120),Z3505,(R u85 Z1066 85)⟩⟩,⟨⟨Z147,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2411,Z4071⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z1654 u128 128),Z2663,(R u27 (R u15 Z529 15) 27)⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 (R u57 Z2948 57) 60),(R Z906 u17 17)⟩,⟨(R u21 Z1130 21),(R (R Z2141 u44 44) u170 170),Z3637,(R u21 Z1130 21)⟩⟩,⟨⟨Z190,Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4131 u62 62) u126 126)⟩,⟨(R (R u76 Z617 76) u108 108),Z1753,(R (R Z2804 u117 117) u126 126),(R (R u76 Z617 76) u108 108)⟩,⟨(R u27 Z945 27),(R u37 Z1960 37),(R u121 Z3143 121),(R u27 Z945 27)⟩,⟨(R u85 Z1170 85),(R Z2218 u108 108),Z3773,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 Z1228 120),Z2344,Z3943⟩,⟨Z459,Z1553,Z2583,Z459⟩,⟨(R (R u15 Z747 15) u143 143),Z1797,(R (R u120 Z2909 120) u128 128),(R (R u15 Z747 15) u143 143)⟩,⟨Z1027,Z2029,Z3323,Z1027⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1312 u28 28) u154 154),Z2387,(R (R Z4032 u62 62) u126 126)⟩,⟨(R u76 Z497 76),Z1583,Z2642,(R u76 Z497 76)⟩,⟨(R u76 Z820 76),(R (R Z1844 u44 44) u164 164),(R u121 Z2934 121),(R u76 Z820 76)⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),Z3521,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z163 u12 12),(R u76 Z1437 76),Z2420,Z4103⟩,⟨(R u76 Z542 76),(R Z1658 u128 128),Z2677,(R u76 Z542 76)⟩,⟨Z922,(R u37 Z1908 37),(R u57 Z2955 57),Z922⟩,⟨(R u21 Z1142 21),(R Z2164 u108 108),Z3651,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1511,(R Z2483 u108 108),(R (R Z4139 u62 62) u126 126)⟩,⟨(R Z643 u5 5),Z1757,(R (R Z2829 u53 53) u56 56),(R Z643 u5 5)⟩,⟨Z968,(R u37 Z1971 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z968⟩,⟨Z1187,Z2222,Z3816,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1205 u56 56),(R u101 Z2310 101),Z3854⟩,⟨(R Z375 u136 136),(R Z1525 u62 62),Z2488,(R (R Z4152 u62 62) u126 126)⟩,⟨Z680,Z1765,(R u120 Z2841 120),Z680⟩,⟨Z989,(R u101 Z1995 101),(R Z3258 u128 128),Z989⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),Z2362,Z3952⟩,⟨Z477,(R u27 (R u15 Z1559 15) 27),Z2591,Z477⟩,⟨(R u15 Z781 15),Z1809,(R u57 Z2918 57),(R u15 Z781 15)⟩,⟨Z1039,Z2048,Z3412,Z1039⟩⟩,⟨⟨(R u65 Z125 65),Z1337,(R u15 Z2392 15),Z4042⟩,⟨Z502,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2647,Z502⟩,⟨Z894,(R Z1870 u108 108),(R u121 Z2939 121),Z894⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3547,(R u85 Z1103 85)⟩⟩,⟨⟨Z179,(R u21 Z1462 21),Z2437,(R (R Z4112 u62 62) u126 126)⟩,⟨(R u76 Z597 76),Z1729,(R u120 Z2686 120),(R u76 Z597 76)⟩,⟨Z929,(R u101 Z1934 101),(R u121 Z3036 121),Z929⟩,⟨(R u85 Z1157 85),(R Z2169 u108 108),Z3668,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1217 120),Z2325,Z3871⟩,⟨Z406,Z1537,(R (R (R Z2537 u81 81) u97 97) u117 117),Z406⟩,⟨Z700,Z1774,(R u120 Z2889 120),Z700⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),(R Z3262 u128 128),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z88,(R u121 Z1271 121),Z2373,Z3960⟩,⟨(R Z481 u12 12),(R u15 Z1563 15),Z2610,(R Z481 u12 12)⟩,⟨Z791,(R Z1815 u97 97),(R u57 Z2927 57),Z791⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2054 120),Z3495,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u15 Z2401 15),Z4068⟩,⟨Z512,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2656 60),Z512⟩,⟨Z899,(R u101 Z1889 101),(R u121 Z2943 121),Z899⟩,⟨(R u85 Z1108 85),Z2135,Z3613,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u85 Z1482 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4123⟩,⟨(R (R u76 Z614 76) u108 108),Z1750,(R u120 Z2791 120),(R (R u76 Z614 76) u108 108)⟩,⟨Z936,(R u101 Z1938 101),(R u57 Z3118 57),Z936⟩,⟨(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3746,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1223 120),Z2336,Z3907⟩,⟨(R Z429 u137 137),(R Z1548 u126 126),(R Z2565 u178 178),(R Z429 u137 137)⟩,⟨Z723,(R Z1788 u33 33),(R (R u120 Z2906 120) u128 128),Z723⟩,⟨Z1017,Z2018,Z3319,Z1017⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1309 u28 28) u154 154),Z2383,Z4025⟩,⟨Z492,(R u27 (R u15 Z1570 15) 27),(R (R Z2618 u59 59) u179 179),Z492⟩,⟨(R u76 Z814 76),(R (R Z1839 u44 44) u164 164),(R u121 Z2931 121),(R u76 Z814 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,Z3506,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z151,Z1431,Z2413,Z4072⟩,⟨(R u15 Z530 15),(R Z1655 u128 128),(R u60 Z2667 60),(R u15 Z530 15)⟩,⟨(R Z908 u17 17),Z1905,(R u60 (R u57 Z2949 57) 60),(R Z908 u17 17)⟩,⟨(R u21 Z1131 21),(R (R Z2143 u44 44) u170 170),Z3639,(R u21 Z1131 21)⟩⟩,⟨⟨Z284,Z1501,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4132⟩,⟨Z618,Z1754,Z2806,Z618⟩,⟨Z946,(R u37 Z1961 37),(R u121 Z3144 121),Z946⟩,⟨(R u85 Z1171 85),(R Z2219 u108 108),Z3774,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1229,Z2347,Z3946⟩,⟨Z465,(R u27 Z1554 27),Z2586,Z465⟩,⟨(R (R u15 Z748 15) u143 143),Z1799,(R (R u120 Z2910 120) u128 128),(R (R u15 Z748 15) u143 143)⟩,⟨Z1031,(R Z2034 u56 56),Z3325,Z1031⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1314 u28 28) u154 154),Z2388,Z4033⟩,⟨(R u76 Z498 76),Z1588,Z2643,(R u76 Z498 76)⟩,⟨(R u76 Z821 76),(R Z1865 u108 108),(R u121 Z2935 121),(R u76 Z821 76)⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3522,(R u21 Z1080 21)⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1442 u91 91) u124 124),Z2425,Z4104⟩,⟨(R u76 Z547 76),Z1712,(R u120 Z2679 120),(R u76 Z547 76)⟩,⟨Z923,(R u37 Z1910 37),(R u57 Z2956 57),Z923⟩,⟨(R u21 Z1143 21),(R Z2165 u108 108),Z3661,(R u21 Z1143 21)⟩⟩,⟨⟨Z300,Z1512,(R (R Z2484 u108 108) u128 128),Z4140⟩,⟨Z651,Z1758,(R u120 Z2837 120),Z651⟩,⟨Z969,(R u37 Z1972 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z969⟩,⟨Z1190,(R u37 Z2278 37),Z3817,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1206 u56 56),(R u101 Z2311 101),Z3866⟩,⟨Z401,Z1527,(R u57 Z2490 57),Z4153⟩,⟨Z681,Z1770,Z2849,Z681⟩,⟨Z990,(R u101 Z1996 101),(R Z3259 u128 128),Z990⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1248 27) 57),Z2366,Z3953⟩,⟨Z478,(R u27 Z1560 27),Z2592,Z478⟩,⟨(R u15 Z785 15),Z1811,(R u57 Z2924 57),(R u15 Z785 15)⟩,⟨Z1040,(R u120 Z2049 120),Z3449,Z1040⟩⟩,⟨⟨(R u65 Z126 65),Z1338,(R u15 Z2395 15),Z4043⟩,⟨Z503,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2649 60),Z503⟩,⟨Z896,(R u37 Z1873 37),(R u121 Z2940 121),Z896⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),Z3601,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1470 u157 157),Z2439,Z4113⟩,⟨(R u76 Z599 76),Z1732,Z2689,(R u76 Z599 76)⟩,⟨(R Z930 u81 81),(R u101 Z1935 101),(R u121 Z3037 121),(R Z930 u81 81)⟩,⟨(R u85 Z1158 85),Z2170,Z3670,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1219,Z2329,Z3872⟩,⟨(R u1 Z408 1),Z1538,Z2541,(R u1 Z408 1)⟩,⟨Z713,Z1775,(R u120 Z2892 120),Z713⟩,⟨(R (R Z1014 u28 28) u148 148),Z2009,Z3263,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1280 121),(R Z2379 u126 126),Z4017⟩,⟨(R u76 Z486 76),(R u27 (R u15 Z1565 15) 27),Z2613,(R u76 Z486 76)⟩,⟨Z792,Z1818,(R u57 Z2928 57),Z792⟩,⟨(R u85 Z1060 85),Z2055,Z3496,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u15 Z2402 15),Z4069⟩,⟨(R u27 (R u15 Z524 15) 27),Z1635,(R u60 Z2661 60),(R u27 (R u15 Z524 15) 27)⟩,⟨Z901,(R u101 Z1891 101),(R u121 Z2944 121),Z901⟩,⟨(R u85 Z1109 85),(R (R Z2138 u44 44) u170 170),Z3632,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u85 Z1484 85),(R (R Z2457 u44 44) u176 176),Z4124⟩,⟨(R (R u76 Z615 76) u108 108),Z1751,(R u120 Z2792 120),(R (R u76 Z615 76) u108 108)⟩,⟨(R u27 Z941 27),(R u101 Z1939 101),(R u57 Z3124 57),(R u27 Z941 27)⟩,⟨(R u85 Z1168 85),Z2214,Z3749,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u120 Z1226 120),Z2340,(R (R Z3916 u62 62) u126 126)⟩,⟨(R u65 Z443 65),(R Z1550 u126 126),(R Z2567 u178 178),(R u65 Z443 65)⟩,⟨(R u15 Z731 15),(R Z1791 u33 33),(R (R u120 Z2907 120) u128 128),(R u15 Z731 15)⟩,⟨Z1018,Z2022,Z3321,Z1018⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1310 u28 28) u154 154),Z2385,Z4026⟩,⟨Z495,(R u27 Z1571 27),(R (R Z2619 u59 59) u179 179),Z495⟩,⟨(R u76 Z815 76),(R (R Z1842 u44 44) u164 164),(R u121 Z2932 121),(R u76 Z815 76)⟩,⟨Z1076,(R u57 Z2067 57),Z3517,Z1076⟩⟩,⟨⟨Z157,(R u76 Z1432 76),Z2414,(R (R Z4077 u62 62) u126 126)⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z1656 u128 128),(R u120 Z2674 120),(R u27 (R u15 Z531 15) 27)⟩,⟨Z920,(R u37 Z1906 37),(R u60 (R u57 Z2950 57) 60),Z920⟩,⟨(R u21 Z1133 21),Z2150,Z3644,(R u21 Z1133 21)⟩⟩,⟨⟨Z288,Z1503,Z2476,Z4133⟩,⟨(R u15 Z619 15),Z1755,Z2823,(R u15 Z619 15)⟩,⟨(R u27 Z954 27),(R u37 Z1969 37),(R u121 Z3150 121),(R u27 Z954 27)⟩,⟨Z1180,(R Z2220 u108 108),Z3810,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1235,(R Z2353 u62 62),Z3949⟩,⟨Z466,(R u15 Z1556 15),Z2588,Z466⟩,⟨Z777,Z1800,(R (R u120 Z2911 120) u128 128),Z777⟩,⟨Z1036,Z2042,Z3327,Z1036⟩⟩,⟨⟨(R u65 Z116 65),Z1328,(R u15 Z2389 15),Z4035⟩,⟨(R u76 Z499 76),(R (R Z1600 u79 79) u91 91),Z2644,(R u76 Z499 76)⟩,⟨(R u76 Z822 76),(R Z1866 u108 108),(R u121 Z2936 121),(R u76 Z822 76)⟩,⟨(R u21 Z1081 21),(R u121 Z2093 121),Z3524,(R u21 Z1081 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u21 Z1449 21),(R Z2430 u79 79),Z4105⟩,⟨(R (R Z564 u79 79) u91 91),Z1723,(R u120 Z2680 120),(R (R Z564 u79 79) u91 91)⟩,⟨Z924,(R u37 Z1913 37),(R u121 Z2980 121),Z924⟩,⟨(R u21 Z1144 21),(R Z2166 u108 108),Z3663,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1514,(R Z2485 u128 128),Z4141⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1760 u97 97),(R u120 Z2838 120),(R (R Z665 u69 69) u79 79)⟩,⟨Z972,(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z972⟩,⟨Z1193,(R u37 Z2284 37),Z3820,Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
